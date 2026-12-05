/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF
public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Exact passes of the game language

CryptoVerif's transformations `remove_assign` and `move` as passes of the game language: total
functions `Pkg S Imp I → Option (Pkg S Imp I)`, `none` when a side condition fails, each with a
soundness theorem: a game and the game the pass returns are indistinguishable with bound `0`.

* `removeAssign x` replaces every read of the variable `x` by the term `M` of its definitions
  `x <- M` and removes them. `M` reads only draws of the first activation at the empty indices,
  `x` is defined only by `x <- M`, and `x` occurs only in terms the bodies read (not in a
  definedness test, a pattern, a condition of `find` or `get`, an argument or a guard).
* `moveDown xs` moves a binder `x <-R T` or `x <- M` of a variable of `xs` that is followed by
  `if c then P₁ else P₂`, with `c` not reading `x`, into both branches.

The soundness proofs map states: a run of a body of the game and a run of the transformed body
agree on the outcome, the events and the memory mapped by the state map (`Sim`). For
`removeAssign` the map is the erasure of `x`, with the invariant that every defined cell of `x`
holds the value of `M`, and the reads of `x` are defined in a well-formed game
(`Pkg.den_readsDefd`). For `moveDown` the map is the identity: the draw or the read of `M`
commutes with the read of `c`.

## Main results

* `Pkg.DenArrKept`, `Pkg.denArrKept_of_arrNil` — the facts over array reads of the sites hold along
  the system of a game; `Pkg.realizes_mapBody_arrKept` — `Pkg.realizes_mapBody` with them.
* `removeAssign`, `removeAssign_sound`.
* `moveDown`, `moveDown_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Realization from a simulation of the calls -/

section Realize

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Facts over array reads kept along the system of a game.** An invariant of the
configurations of the system of `G` holds at the initial configuration, gives `Pkg.DenArrInv` at
the state of the denotation, and is kept by every outcome of an unblocked call. The site facts
over array reads (`Ctx.arr`) hold only along the system, which consumes the instances it calls:
the denotation alone lets an instance run again and rewrite the arrays these facts read. A
well-formed game whose arguments are sized and whose encoding has prefix-free index lists
satisfies it (`Pkg.denArrKept`, through the configuration invariant `Pkg.ConfInv`); a game
without such facts satisfies it with the invariant `Pkg.DenInv` (`Pkg.denArrKept_of_arrNil`). -/
def Pkg.DenArrKept (G : Game S I) : Prop :=
  ∃ J : CvConf (G.game ρ enc) → Prop, J (G.game ρ enc).sys.init ∧
    (∀ c, J c → G.DenArrInv c.st.1) ∧
    ∀ c (a : CvCall I), J c → (G.game ρ enc).blocked c a = false →
      ∀ r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
        c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support,
      J ((G.game ρ enc).ans c a r).1

/-- A game whose site contexts carry no facts over array reads keeps them along its system. -/
theorem Pkg.denArrKept_of_arrNil {G : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (h : G.ArrNil) : G.DenArrKept ρ enc := by
  refine ⟨fun c => G.DenInv c.st.1, G.denInv_initSt, fun c hc => Pkg.denArrInv_of_arrNil h hc,
    fun c a hc _ r hr => ?_⟩
  · rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact Pkg.den_body_inv ρ hG (fun q => q.elim) henc hc a.1 a.2.1 a.2.2 y.1
      (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)

/-- **Realization from a simulation of the calls, with the facts over array reads.** The form of
`Pkg.realizes_mapBody` for a game that keeps its facts over array reads along its system
(`Pkg.DenArrKept`): the invariant over states is kept by the calls from states satisfying
`Pkg.DenArrInv`, and the simulation is asked only at such states. -/
theorem Pkg.realizes_mapBody_arrKept (G : Game S I) (hA : G.DenArrKept ρ enc)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt) (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → G.DenArrInv st → ((G.den ρ enc).body st o i a).Returns r →
      Inv r.1)
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      G.DenArrInv st → G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨J, hJ0, hJA, hJk⟩ := hA
  refine Pkg.realizes_mapBody_conf ρ enc G T F (fun c => J c ∧ Inv c.st.1) ⟨hJ0, h0⟩ hF0
    (fun c hc => hguard _ hc.2) (fun c a hc hb r hr => ⟨hJk c a hc.1 hb r hr, ?_⟩)
    (fun c a ι xs b hc _ hi => hstep c.st.1 a.1 a.2.1 a.2.2 ι xs b hc.2 (hJA c hc.1) hi)
  rw [PMF.support_map] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact hkeep _ _ _ _ _ hc.2 (hJA c hc.1) (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)

end Realize

/-! ## `removeAssign`: terms -/

mutual

/-- Whether a term does not test the definedness of `x`. -/
def Exp.noDef (x : Var) : Exp S → Bool
  | .var _ ix => Exp.noDefList x ix
  | .idx _ => true
  | .cell _ => true
  | .isDef y ix => y != x && Exp.noDefList x ix
  | .app _ args => Exp.noDefList x args

/-- Whether no term of a list tests the definedness of `x`. -/
def Exp.noDefList (x : Var) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.noDef x && Exp.noDefList x ms

end

mutual

/-- Whether a term reads only variables of `V`, at the empty indices, under function symbols. -/
def Exp.closedIn (V : List Var) : Exp S → Bool
  | .var y ix => V.contains y && ix.isEmpty
  | .idx _ => false
  | .cell _ => false
  | .isDef _ _ => false
  | .app _ args => Exp.closedInList V args

/-- Whether every term of a list reads only variables of `V` at the empty indices. -/
def Exp.closedInList (V : List Var) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.closedIn V && Exp.closedInList V ms

end

mutual

/-- A term reading only variables of `V` at the empty indices evaluates equally at environments
that read them equally. -/
theorem Exp.eval_closedIn {V : List Var} {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y [] = e'.read y []) :
    ∀ m : Exp S, m.closedIn V = true → m.eval e = m.eval e'
  | .var y ix, hm => by
    simp only [Exp.closedIn, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at hm
    obtain ⟨hy, rfl⟩ := hm
    simp only [Exp.eval, Exp.evalList]
    exact h y hy
  | .idx _, hm => by simp [Exp.closedIn] at hm
  | .cell _, hm => by simp [Exp.closedIn] at hm
  | .isDef _ _, hm => by simp [Exp.closedIn] at hm
  | .app f args, hm => by
    rw [Exp.eval, Exp.eval, Exp.evalList_closedIn h args (by simpa only [Exp.closedIn] using hm)]

/-- `Exp.eval_closedIn` on lists of terms. -/
theorem Exp.evalList_closedIn {V : List Var} {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y [] = e'.read y []) :
    ∀ ms : List (Exp S), Exp.closedInList V ms = true → Exp.evalList e ms = Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, hm => by
    simp only [Exp.closedInList, Bool.and_eq_true] at hm
    rw [Exp.evalList, Exp.evalList, Exp.eval_closedIn h m hm.1, Exp.evalList_closedIn h ms hm.2]

end

/-- The substitution of the term `M` for the reads of `x`. -/
def raSubst (x : Var) (M : Exp S) (y : Var) (ix : List (Exp S)) : Exp S :=
  if y = x then M else .var y ix

/-- Every defined cell of the array `x` holds the value of `M`. -/
def InvX (x : Var) (M : Exp S) (m : Mem S) : Prop :=
  ∀ w v, m.arr x w = some v → v = M.eval (m.env [])

section EvalRA

variable {x : Var} {M : Exp S} {V : List Var}

mutual

/-- A term without definedness test of `x` whose reads are defined evaluates, with `M`
substituted for `x`, at the memory with `x` erased as at the memory, where every defined cell of
`x` holds the value of `M`. -/
theorem Exp.eval_raSubst (hM : M.closedIn V = true) (hx : x ∉ V) {ML : Mem S}
    (hinv : InvX x M ML) (ι : IdxEnv) :
    ∀ m : Exp S, m.noDef x = true → m.Defd (ML.env ι) →
      (m.subst (raSubst x M) .idx).eval ((ML.erase [x]).env ι) = m.eval (ML.env ι)
  | .var y ix, hn, hd => by
    have hix := Exp.evalList_raSubst hM hx hinv ι ix (by simpa only [Exp.noDef] using hn) hd.1
    rw [Exp.subst]
    by_cases hy : y = x
    · subst hy
      simp only [raSubst, ↓reduceIte]
      have hd2 : (ML.arr y ((Exp.evalList (ML.env ι) ix).map S.valIdx)).isSome = true := hd.2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd2
      change M.eval _ = (ML.arr y _).getD S.dfltVal
      rw [hv, Option.getD_some, hinv _ _ hv]
      refine Exp.eval_closedIn (fun z hz => ?_) M hM
      have hzy : z ∉ [y] := by
        simp only [List.mem_singleton]
        rintro rfl
        exact hx hz
      simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hzy]
    · simp only [raSubst, hy, ↓reduceIte]
      rw [Exp.eval, Exp.eval, hix]
      have hyx : y ∉ [x] := by simpa using hy
      simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hyx]
  | .idx i, _, _ => by rw [Exp.subst, Exp.eval, Exp.eval]; rfl
  | .cell c, _, _ => rfl
  | .isDef y ix, hn, hd => by
    simp only [Exp.noDef, Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_raSubst hM hx hinv ι ix hn.2 hd]
    have hyx : y ∉ [x] := by simpa using hn.1
    simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hyx]
  | .app f args, hn, hd => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_raSubst hM hx hinv ι args hn hd]

/-- `Exp.eval_raSubst` on lists of terms. -/
theorem Exp.evalList_raSubst (hM : M.closedIn V = true) (hx : x ∉ V) {ML : Mem S}
    (hinv : InvX x M ML) (ι : IdxEnv) :
    ∀ ms : List (Exp S), Exp.noDefList x ms = true → Exp.DefdList (ML.env ι) ms →
      Exp.evalList ((ML.erase [x]).env ι) (Exp.substList (raSubst x M) .idx ms) =
        Exp.evalList (ML.env ι) ms
  | [], _, _ => rfl
  | m :: ms, hn, hd => by
    simp only [Exp.noDefList, Bool.and_eq_true] at hn
    rw [Exp.substList, Exp.evalList, Exp.evalList, Exp.eval_raSubst hM hx hinv ι m hn.1 hd.1,
      Exp.evalList_raSubst hM hx hinv ι ms hn.2 hd.2]

end

/-- Writes of variables other than `x` and those of `V` keep the invariant of `x`. -/
theorem invX_write_other (hM : M.closedIn V = true) {m : Mem S} (h : InvX x M m) (ĩ : List ℕ)
    (bs : List (Var × Val S)) (hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V) : InvX x M (m.write ĩ bs) := by
  intro w v hv
  have hxb : x ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').1 he
  rw [Mem.write_arr_of_not_mem m ĩ bs x w (Or.inl hxb)] at hv
  rw [h w v hv]
  refine Exp.eval_closedIn (fun y hy => ?_) M hM
  have hyb : y ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').2 (he ▸ hy)
  simp [Mem.env, Mem.write_arr_of_not_mem m ĩ bs y [] (Or.inl hyb)]

/-- A write of the value of `M` to `x` keeps the invariant of `x`. -/
theorem invX_write_x (hM : M.closedIn V = true) (hx : x ∉ V) {m : Mem S} (h : InvX x M m)
    (ĩ : List ℕ) (v : Val S) (hv : v = M.eval (m.env [])) : InvX x M (m.write ĩ [(x, v)]) := by
  have hE : M.eval ((m.write ĩ [(x, v)]).env []) = M.eval (m.env []) := by
    refine Exp.eval_closedIn (fun y hy => ?_) M hM
    have hyx : y ∉ [(x, v)].map Prod.fst := by
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      rintro rfl
      exact hx hy
    simp [Mem.env, Mem.write_arr_of_not_mem m ĩ _ y [] (Or.inl hyx)]
  intro w u hu
  rw [hE]
  by_cases hw : w = ĩ
  · subst hw
    simp only [Mem.write, Function.update_self, Option.some.injEq] at hu
    rw [← hu, hv]
  · rw [Mem.write_arr_of_not_mem m ĩ _ x w (Or.inr hw)] at hu
    exact h w u hu

/-- A memory change that keeps the arrays keeps the invariant of `x`. -/
theorem invX_of_arr_eq (hM : M.closedIn V = true) {m m' : Mem S} (h : InvX x M m)
    (he : m'.arr = m.arr) : InvX x M m' := by
  intro w v hv
  rw [he] at hv
  rw [h w v hv]
  exact Exp.eval_closedIn (fun y _ => by simp [Mem.env, he]) M hM

end EvalRA

/-! ## `removeAssign`: bodies -/

mutual

/-- A body with `M` substituted for the reads of `x` in the terms it reads, and the definitions
of `x` removed. Patterns and the conditions of `find` and `get` are kept. -/
def Body.rmA (x : Var) (M : Exp S) : Body S Imp → Body S Imp
  | .ret ms n => .ret (Exp.substList (raSubst x M) .idx ms) n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k => .sample y t (k.rmA x M)
  | .assign y m k =>
    if y = x then k.rmA x M else .assign y (m.subst (raSubst x M) .idx) (k.rmA x M)
  | .letPat p m k₁ k₂ => .letPat p (m.subst (raSubst x M) .idx) (k₁.rmA x M) (k₂.rmA x M)
  | .setCell c m k => .setCell c (m.subst (raSubst x M) .idx) (k.rmA x M)
  | .ite c k₁ k₂ => .ite (c.subst (raSubst x M) .idx) (k₁.rmA x M) (k₂.rmA x M)
  | .find bs k => .find (Branches.rmA x M bs) (k.rmA x M)
  | .event e ms k => .event e (Exp.substList (raSubst x M) .idx ms) (k.rmA x M)
  | .insert t ms k => .insert t (Exp.substList (raSubst x M) .idx ms) (k.rmA x M)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.rmA x M) (k₂.rmA x M)
  | .call xs q ms k => .call xs q (Exp.substList (raSubst x M) .idx ms) (k.rmA x M)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.rmA x M) (b₀.rmA x M)

/-- `Body.rmA` in the bodies of the branches of a `find`. -/
def Branches.rmA (x : Var) (M : Exp S) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.rmA x M) (Branches.rmA x M rest)

end

mutual

/-- The side condition of `removeAssign` on a body: `x` is defined only by `x <- M`, and occurs
only in terms the body reads, outside definedness tests. -/
def Body.raOk (x : Var) (M : Exp S) : Body S Imp → Bool
  | .ret ms _ => Exp.noDefList x ms
  | .yield => true
  | .abort _ => true
  | .sample y _ k => y != x && k.raOk x M
  | .assign y m k => (if y = x then decide (m = M) else m.noDef x) && k.raOk x M
  | .letPat p m k₁ k₂ =>
    !p.occurs x && !p.vars.contains x && m.noDef x && k₁.raOk x M && k₂.raOk x M
  | .setCell _ m k => m.noDef x && k.raOk x M
  | .ite c k₁ k₂ => c.noDef x && k₁.raOk x M && k₂.raOk x M
  | .find bs k => Branches.raOk x M bs && k.raOk x M
  | .event _ ms k => Exp.noDefList x ms && k.raOk x M
  | .insert _ ms k => Exp.noDefList x ms && k.raOk x M
  | .get _ ps c k₁ k₂ => !ps.any (Pat.occurs x) && !(Pat.varsList ps).contains x &&
      !c.occurs x && k₁.raOk x M && k₂.raOk x M
  | .call xs _ ms k => !xs.contains x && Exp.noDefList x ms && k.raOk x M
  | .hybrid _ _ b₁ b₀ => b₁.raOk x M && b₀.raOk x M

/-- The side condition of `removeAssign` on the branches of a `find`: `x` is not an index
variable and does not occur in the conditions. -/
def Branches.raOk (x : Var) (M : Exp S) : Branches S Imp → Bool
  | .nil => true
  | .cons us defd c k rest =>
    !us.any (·.1 == x) && !defd.any (fun d => d.1 == x || Exp.occursList x d.2) &&
      !c.occurs x && k.raOk x M && Branches.raOk x M rest

end

/-- `Branches.rmA` keeps the branch conditions. -/
theorem Branches.query_rmA (x : Var) (M : Exp S) :
    ∀ bs : Branches S Imp, (Branches.rmA x M bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.rmA, Branches.query, Branches.query, Branches.query_rmA x M rest]

/-- The conditions of the branches of a `find` satisfying the side condition do not read `x`,
and `x` is no index variable of them. -/
theorem Branches.raOk_query (x : Var) (M : Exp S) : ∀ bs : Branches S Imp,
    Branches.raOk x M bs = true → ∀ br ∈ bs.query,
      (∀ y, (br.2.1.any (fun d => d.1 == y || Exp.occursList y d.2) || br.2.2.occurs y) = true →
        y ≠ x) ∧ ∀ u ∈ br.1, u.1 ≠ x
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd c k rest, hok, br, hbr => by
    simp only [Branches.raOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · grind
    · exact Branches.raOk_query x M rest hok.2 br hbr

/-- The index variables of a branch of a `find` satisfying the side condition are not `x`. -/
theorem Branches.raOk_vars (x : Var) (M : Exp S) (bs : Branches S Imp)
    (hok : Branches.raOk x M bs = true) (j : ℕ) (u : Var × ParamId) (hu : u ∈ bs.vars j) :
    u.1 ≠ x := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    simp only [hq, Option.map_some, Option.getD_some] at hu
    exact (Branches.raOk_query x M bs hok br (List.mem_of_getElem? hq)).2 u hu

section SimRA

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var}

mutual

/-- **Simulation of `removeAssign` in a body.** From a memory where every defined cell of `x`
holds the value of `M`, a run of a body whose reads are defined and the run of the body with
`M` substituted for `x` from the memory with `x` erased agree on the outcome, the events and the
memory with `x` erased. -/
theorem Body.sim_rmA (hM : M.closedIn V = true) (hx : x ∉ V) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)), b.raOk x M = true → (∀ y ∈ b.defs, y ∉ V) →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    InvX x M ML → Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) (ML, e) →
    Sim ρ (Mem.erase [x]) id (b.lower ρ ι) ((b.rmA x M).lower ρ ι) (ML, e) (ML.erase [x], e)
  | .ret ms n, hok, _, ML, e, post, hinv, hs =>
    sim_read (Exp.evalList_raSubst hM hx hinv ι ms hok hs.1) (sim_pure _ rfl rfl)
  | .yield, _, _, ML, e, _, _, _ => sim_pure _ rfl rfl
  | .abort _, _, _, ML, e, _, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample y t k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    have hyV : y ∉ V := hV y (by simp [Body.defs])
    refine sim_sample fun v hv => sim_write ?_
    rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hok.1)]
    exact Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
      (invX_write_other hM hinv _ _ (by simpa using ⟨hok.1, hyV⟩))
      ((hs.2 (v, (ML, e)) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _))
  | .assign y m k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    by_cases hy : y = x
    · have hy' : x = y := hy.symm
      subst hy'
      have hm : M = m := (by simpa using hok.1 : m = M).symm
      subst hm
      have hT : Body.rmA x M (.assign x M k) = k.rmA x M := by simp [Body.rmA]
      rw [hT]
      refine sim_readL (sim_writeL ?_)
      have hv : (Exp.evalList (ML.env ι) [M]).headD S.dfltVal = M.eval (ML.env []) :=
        Exp.eval_closedIn (e := ML.env ι) (e' := ML.env []) (fun _ _ => rfl) M hM
      rw [← Mem.erase_write_of_mem [x] ι.vals
        [(x, (Exp.evalList (ML.env ι) [M]).headD S.dfltVal)] ML (by simp)]
      exact Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        (invX_write_x hM hx hinv _ _ hv) ((hs.2 _ (.ret _)).2 _ (.ret _))
    · have hT : Body.rmA x M (.assign y m k) =
          .assign y (m.subst (raSubst x M) .idx) (k.rmA x M) := by simp [Body.rmA, hy]
      rw [hT]
      have hm : m.noDef x = true := by simpa [hy] using hok.1
      have hyV : y ∉ V := hV y (by simp [Body.defs])
      refine sim_read (Exp.evalList_raSubst hM hx hinv ι [m] (by simp [Exp.noDefList, hm]) hs.1)
        (sim_write ?_)
      rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hy)]
      exact Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        (invX_write_other hM hinv _ _ (by simpa using ⟨hy, hyV⟩)) ((hs.2 _ (.ret _)).2 _ (.ret _))
  | .letPat p m k₁ k₂, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    refine sim_read (Exp.evalList_raSubst hM hx hinv ι [m] (by simp [Exp.noDefList, hm]) hs.1) ?_
    have hs2 := (hs.2 _ (.ret _)).2 _ (.ret _)
    refine sim_matchPat ?_ ?_
    · refine Pat.matchIn_congr (e := (ML.erase [x]).env ι) (e' := ML.env ι) rfl rfl p _
        fun y hy => Mem.env_congr ι
        (Mem.erase_arr_of_not_mem [x] ML y ?_)
      simp only [List.mem_singleton]
      rintro rfl
      rw [hpo] at hy
      cases hy
    · dsimp only at hs2 ⊢
      split
      · rename_i bs hbs
        rw [hbs] at hs2
        have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
          have hbp : b.1 ∈ p.vars := Pat.matchIn_vars _ p _ bs hbs ▸ List.mem_map_of_mem hb
          refine ⟨fun h => ?_, hV _ (by simp [Body.defs, hbp])⟩
          rw [h] at hbp
          simp [hbp] at hpv
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using (hb b hb').1]
        exact Body.sim_rmA hM hx ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          (invX_write_other hM hinv _ _ hb) (hs2.2 _ (.ret _))
      · rename_i hbs
        rw [hbs] at hs2
        exact Body.sim_rmA hM hx ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          hinv hs2
  | .setCell c m k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact sim_read (Exp.evalList_raSubst hM hx hinv ι [m] (by simp [Exp.noDefList, hok.1]) hs.1)
      (sim_setCell (Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e
        post (invX_of_arr_eq hM hinv rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .ite c k₁ k₂, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine sim_read (Exp.evalList_raSubst hM hx hinv ι [c] (by simp [Exp.noDefList, hok.1.1])
      hs.1) ?_
    have hs1 := hs.2 _ (.ret _)
    dsimp only at hs1 ⊢
    split_ifs at hs1 ⊢
    · exact Body.sim_rmA hM hx ι k₁ hok.1.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e
        post hinv hs1
    · exact Body.sim_rmA hM hx ι k₂ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        hinv hs1
  | .find bs k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    have hq := Branches.raOk_query x M bs hok.1
    refine sim_find ?_ fun r hr => ?_
    · change (Branches.rmA x M bs).query.dist ρ (ML.erase [x]) ι = bs.query.dist ρ ML ι
      rw [Branches.query_rmA]
      exact FindQ.dist_congr (Mem.erase_agree [x] ML) ρ bs.query ι fun br hbr y hy => by
        simpa using (hq br hbr).1 y hy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none =>
        exact Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          hinv hs1
      | some jv =>
        dsimp only at hs1 ⊢
        have hv : (Branches.rmA x M bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_rmA]
        rw [hv]
        have hb : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x ∧ b.1 ∉ V :=
          fun b hb => by
            obtain ⟨u, hu, hbu⟩ := mem_findBind hb
            rw [hbu]
            exact ⟨Branches.raOk_vars x M bs hok.1 _ u hu,
              hV _ (by simp [Body.defs, Branches.mem_vars_defs bs _ u hu])⟩
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals _ ML fun b hb' => by simpa using (hb b hb').1]
        exact Branches.sim_rmA hM hx ι bs jv.1 hok.1 (fun z hz => hV z (by simp [Body.defs, hz]))
          _ e post (invX_write_other hM hinv _ _ hb) (hs1.2 _ (.ret _))
  | .event ev ms k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact sim_read (Exp.evalList_raSubst hM hx hinv ι ms hok.1 hs.1)
      (sim_event (Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ _
        post hinv ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .insert t ms k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact sim_read (Exp.evalList_raSubst hM hx hinv ι ms hok.1 hs.1)
      (sim_insert (Body.sim_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ _
        post (invX_of_arr_eq hM hinv rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .get t ps c k₁ k₂, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hok
    refine sim_get ?_ fun r hr => ?_
    · refine getDist_congr (Mem.erase_agree [x] ML) ι t ps c fun y hy => ?_
      simp only [List.mem_singleton]
      rintro rfl
      simp [hpo, hco] at hy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none =>
        exact Body.sim_rmA hM hx ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          hinv hs1
      | some bs =>
        dsimp only at hs1 ⊢
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
        have hvs := Pat.matchList_vars _ ps ent bs hm
        have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
          have hbp : b.1 ∈ Pat.varsList ps := hvs ▸ List.mem_map_of_mem hb
          refine ⟨fun h => ?_, hV _ (by simp [Body.defs, hbp])⟩
          rw [h] at hbp
          simp [hbp] at hpv
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using (hb b hb').1]
        exact Body.sim_rmA hM hx ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          (invX_write_other hM hinv _ _ hb) (hs1.2 _ (.ret _))
  | .call _ q _ _, _, _, _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    have hs' : Prog.Safe (memH ρ) CvOp.ReadsDefd post
        (if ι.get i < ρ n then b₁.lower ρ ι else b₀.lower ρ ι) (ML, e) := hs
    split_ifs at hs' ⊢
    · exact Body.sim_rmA hM hx ι b₁ hok.1 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        hinv hs'
    · exact Body.sim_rmA hM hx ι b₀ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        hinv hs'

/-- **Simulation of `removeAssign` in the branches of a `find`.** -/
theorem Branches.sim_rmA (hM : M.closedIn V = true) (hx : x ∉ V) (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ), Branches.raOk x M bs = true →
    (∀ y ∈ bs.defs, y ∉ V) →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    InvX x M ML → Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) (ML, e) →
    Sim ρ (Mem.erase [x]) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.rmA x M bs) j) (ML, e) (ML.erase [x], e)
  | .nil, _, _, _, ML, e, _, _, _ => sim_pure _ rfl rfl
  | .cons _ _ _ k _, 0, hok, hV, ML, e, post, hinv, hs => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Body.sim_rmA hM hx ι k hok.1.2 (fun z hz => hV z (by simp [Branches.defs, hz])) ML e
      post hinv hs
  | .cons _ _ _ _ rest, j + 1, hok, hV, ML, e, post, hinv, hs => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Branches.sim_rmA hM hx ι rest j hok.2 (fun z hz => hV z (by simp [Branches.defs, hz]))
      ML e post hinv hs

end

end SimRA

/-! ## `removeAssign`: the invariant of `x` over runs -/

/-- The writes of an effect keep the invariant of `x`: either they write no variable of `V`, and
write `x` only with the value of `M`, or they do not write `x` and `x` is undefined. -/
def CvOp.XWr (x : Var) (M : Exp S) (V : List Var) : CvOp S Imp → HSt S → Prop
  | .write _ bs, s => (∀ b ∈ bs, b.1 ∉ V ∧ (b.1 = x → b.2 = M.eval (s.1.env []))) ∨
      ((∀ b ∈ bs, b.1 ≠ x) ∧ ∀ w, s.1.arr x w = none)
  | _, _ => True

section XWr

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var}

/-- Writes of variables outside `V`, of `x` only with the value of `M`, keep the invariant of
`x`. -/
theorem invX_write (hM : M.closedIn V = true) (hx : x ∉ V) (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), InvX x M m →
      (∀ b ∈ bs, b.1 ∉ V ∧ (b.1 = x → b.2 = M.eval (m.env []))) → InvX x M (m.write ĩ bs)
  | [], _, h, _ => h
  | b :: bs, m, h, hb => by
    have hb0 := hb b (by simp)
    have hE : M.eval ((m.write ĩ [b]).env []) = M.eval (m.env []) := by
      refine Exp.eval_closedIn (fun y hy => ?_) M hM
      have hyb : y ∉ [b].map Prod.fst := by
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro rfl
        exact hb0.1 hy
      simp [Mem.env, Mem.write_arr_of_not_mem m ĩ _ y [] (Or.inl hyb)]
    have h1 : InvX x M (m.write ĩ [b]) := by
      by_cases hbx : b.1 = x
      · obtain ⟨y, v⟩ := b
        simp only at hbx
        subst hbx
        exact invX_write_x hM hx h ĩ v (hb0.2 rfl)
      · exact invX_write_other hM h ĩ [b] (by simpa using ⟨hbx, hb0.1⟩)
    change InvX x M ((m.write ĩ [b]).write ĩ bs)
    exact invX_write hM hx ĩ bs _ h1 fun b' hb' => by
      rw [hE]
      exact hb b' (by simp [hb'])

/-- An effect whose writes keep the invariant of `x` keeps it. -/
theorem memH_invX (hM : M.closedIn V = true) (hx : x ∉ V) {op : CvOp S (ImpSig.empty S)}
    {s : HSt S} {r : op.Res × HSt S} (h : InvX x M s.1) (hw : CvOp.XWr x M V op s)
    (hr : (memH ρ op s).Returns r) : InvX x M r.2.1 := by
  cases op with
  | write ĩ bs =>
    rw [memH_write_eq ρ hr]
    rcases hw with hw | ⟨hw, hu⟩
    · exact invX_write hM hx ĩ bs _ h hw
    · intro w v hv
      have hxb : x ∉ bs.map Prod.fst := fun hm => by
        obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
        exact hw b hb he
      rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl hxb), hu w] at hv
      cases hv
  | _ => exact invX_of_arr_eq hM h (memH_arr_eq_of_unit ρ (fun _ _ h' => by cases h') hr)

/-- A run whose effects keep the invariant of `x` keeps it. -/
theorem Prog.invX_of_safe (hM : M.closedIn V = true) (hx : x ∉ V) {α : Type}
    {post : α → HSt S → Prop} (prog : Prog S (ImpSig.empty S) α) (s : HSt S)
    (hs : Prog.Safe (memH ρ) (CvOp.XWr x M V) post prog s) (h : InvX x M s.1) {a : α}
    {s' : HSt S} (hr : (Prog.run (memH ρ) prog s).Returns (a, s')) : InvX x M s'.1 := by
  induction prog generalizing s with
  | pure y =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
    exact h
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    exact ih r.1 r.2 (hs.2 r hr1) (memH_invX ρ hM hx h hs.1 hr1) hr2

mutual

/-- The effects of a run of a body satisfying the side condition of `removeAssign` keep the
invariant of `x`. -/
theorem Body.lower_xwr (hM : M.closedIn V = true) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)), b.raOk x M = true → (∀ y ∈ b.defs, y ∉ V) →
    ∀ s : HSt S, Prog.Safe (memH ρ) (CvOp.XWr x M V) (fun _ _ => True) (b.lower ρ ι) s
  | .ret _ _, _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .yield, _, _, _ => trivial
  | .abort _, _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .sample y t k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    refine ⟨trivial, fun _ _ => ⟨Or.inl fun b hb => ?_, fun _ _ =>
      Body.lower_xwr hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨hV y (by simp [Body.defs]), fun h => absurd h hok.1⟩
  | .assign y m k, hok, hV, s => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨Or.inl fun b hb => ?_, fun _ _ =>
      Body.lower_xwr hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨hV y (by simp [Body.defs]), fun hy => ?_⟩
    have hm : m = M := by grind
    subst hm
    exact Exp.eval_closedIn (e := s.1.env ι) (e' := s.1.env []) (fun _ _ => rfl) m hM
  | .letPat p m k₁ k₂, hok, hV, s => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨_, hpv⟩, _⟩, hk₁⟩, hk₂⟩ := hok
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r hr => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_xwr hM ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _
    · have hr := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
      refine ⟨Or.inl fun b hb => ?_, fun _ _ =>
        Body.lower_xwr hM ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
      have hbp : b.1 ∈ p.vars := Pat.matchIn_vars _ p _ bs hr.1.symm ▸ List.mem_map_of_mem hb
      refine ⟨hV _ (by simp [Body.defs, hbp]), fun h => ?_⟩
      rw [h] at hbp
      simp [hbp] at hpv
  | .setCell _ _ k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_xwr hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
  | .ite _ k₁ k₂, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun _ _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_xwr hM ι k₁ hok.1.2 (fun z hz => hV z (by simp [Body.defs, hz])) _
    · exact Body.lower_xwr hM ι k₂ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _
  | .find bs k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_xwr hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _
    · refine ⟨Or.inl fun b hb => ?_, fun _ _ => Branches.lower_xwr hM ι bs jv.1 hok.1
        (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact ⟨hV _ (by simp [Body.defs, Branches.mem_vars_defs bs _ u hu]),
        fun h => absurd h (Branches.raOk_vars x M bs hok.1 _ u hu)⟩
  | .event _ _ k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_xwr hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
  | .insert _ _ k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_xwr hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
  | .get t ps c k₁ k₂, hok, hV, s => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨_, hpv⟩, _⟩, hk₁⟩, hk₂⟩ := hok
    refine ⟨trivial, fun r hr => ?_⟩
    simp only [memH, OracleAdv.returns_rand_iff, OracleAdv.returns_ret_iff] at hr
    obtain ⟨o, ho, rfl⟩ := hr
    rcases o with _ | bs
    · exact Body.lower_xwr hM ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _
    · refine ⟨Or.inl fun b hb => ?_, fun _ _ =>
        Body.lower_xwr hM ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hbp : b.1 ∈ Pat.varsList ps := Pat.matchList_vars _ ps ent bs hm ▸ List.mem_map_of_mem hb
      refine ⟨hV _ (by simp [Body.defs, hbp]), fun h => ?_⟩
      rw [h] at hbp
      simp [hbp] at hpv
  | .call _ q _ _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    simp only [Body.lower]
    split
    · exact Body.lower_xwr hM ι b₁ hok.1 (fun z hz => hV z (by simp [Body.defs, hz])) _
    · exact Body.lower_xwr hM ι b₀ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _

/-- The effects of a run of a branch of a `find` satisfying the side condition keep the
invariant of `x`. -/
theorem Branches.lower_xwr (hM : M.closedIn V = true) (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ), Branches.raOk x M bs = true →
    (∀ y ∈ bs.defs, y ∉ V) → ∀ s : HSt S,
    Prog.Safe (memH ρ) (CvOp.XWr x M V) (fun _ _ => True) (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _, _ => trivial
  | .cons _ _ _ k _, 0, hok, hV, s => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Body.lower_xwr hM ι k hok.1.2 (fun z hz => hV z (by simp [Branches.defs, hz])) s
  | .cons _ _ _ _ rest, j + 1, hok, hV, s => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Branches.lower_xwr hM ι rest j hok.2 (fun z hz => hV z (by simp [Branches.defs, hz])) s

end

end XWr

/-! ## Guards, definitions and the draws of the first activation -/

/-- The arguments and the definitions of a declaration of a well-formed package are not drawn at
the first activation. -/
theorem Pkg.decl_not_init {P : Pkg S Imp I} (hP : P.WF) {o : I.Orc} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (hd : (o, xs, b) ∈ P.decls) (y : Var) (hy : y ∈ xs.map Prod.fst ++ b.defs) :
    y ∉ P.init.map Prod.fst := by
  obtain ⟨t, ht⟩ := P.exists_shape_of_mem_decls hd
  exact hP.initApart _ ht y hy

/-- The draws of the first activation of variables other than `x`, from a memory where `x` is
undefined, keep the invariant of `x`. -/
theorem initFold_xwr (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var} (hx : x ∉ V) :
    ∀ (l : List (Var × S.Ty)) (s : HSt S), (∀ xt ∈ l, xt.1 ∈ V) → (∀ w, s.1.arr x w = none) →
      Prog.Safe (memH ρ) (CvOp.XWr x M V) (fun _ _ => True)
        (initFold l (.pure ()) : Prog S (ImpSig.empty S) Unit) s
  | [], _, _, _ => trivial
  | xt :: l, s, hl, hu => by
    have hxt : xt.1 ≠ x := fun h => hx (h ▸ hl xt (by simp))
    refine ⟨trivial, fun r hr => ⟨Or.inr ⟨fun b hb => ?_, fun w => ?_⟩, fun r' hr' => ?_⟩⟩
    · simp only [List.mem_singleton] at hb
      subst hb
      exact hxt
    · rw [memH_sample_eq ρ hr]
      exact hu w
    · refine initFold_xwr ρ hx l _ (fun xt' h' => hl xt' (by simp [h'])) fun w => ?_
      rw [memH_write_eq ρ hr', memH_sample_eq ρ hr, Mem.write_arr_of_not_mem _ _ _ _ _
        (Or.inl (by simpa using hxt.symm))]
      exact hu w

/-! ## `removeAssign` -/

mutual

/-- The term of the first definition `x <- M` of a body. -/
def Body.assignOf (x : Var) : Body S Imp → Option (Exp S)
  | .ret .. => none
  | .yield => none
  | .abort _ => none
  | .assign y m k => if y = x then some m else k.assignOf x
  | .sample _ _ k => k.assignOf x
  | .setCell _ _ k => k.assignOf x
  | .event _ _ k => k.assignOf x
  | .insert _ _ k => k.assignOf x
  | .call _ _ _ k => k.assignOf x
  | .letPat _ _ k₁ k₂ => (k₁.assignOf x).or (k₂.assignOf x)
  | .ite _ k₁ k₂ => (k₁.assignOf x).or (k₂.assignOf x)
  | .get _ _ _ k₁ k₂ => (k₁.assignOf x).or (k₂.assignOf x)
  | .hybrid _ _ k₁ k₂ => (k₁.assignOf x).or (k₂.assignOf x)
  | .find bs k => (Branches.assignOf x bs).or (k.assignOf x)

/-- The term of the first definition `x <- M` of the branches of a `find`. -/
def Branches.assignOf (x : Var) : Branches S Imp → Option (Exp S)
  | .nil => none
  | .cons _ _ _ k rest => (k.assignOf x).or (Branches.assignOf x rest)

end

/-- The term of the first definition `x <- M` of an oracle set. -/
def OSet.assignOf (x : Var) : OSet S Imp I → Option (Exp S)
  | .nil => none
  | .par Q₁ Q₂ => (Q₁.assignOf x).or (Q₂.assignOf x)
  | .repl _ _ Q => Q.assignOf x
  | .decl _ _ b _ => b.assignOf x

/-- The term of the first definition `x <- M` of a package. -/
def Pkg.assignOf (x : Var) (P : Pkg S Imp I) : Option (Exp S) :=
  (P.oracles.assignOf x).or (P.sites.findSome? fun e => e.2.assignOf x)

/-- The side condition of `removeAssign` on a declaration: `x` is no argument, the body satisfies
`Body.raOk`, and `x` occurs in no term of the guard. -/
def raDeclOk (x : Var) (M : Exp S) (xs : List (Var × S.Ty)) (b : Body S Imp) (g : List (Exp S)) :
    Bool :=
  !xs.any (·.1 == x) && b.raOk x M && g.all fun c => !c.occurs x

/-- **CryptoVerif's `remove_assign`.** The term `M` of the first definition `x <- M` is
substituted for every read of `x`, and the definitions of `x` are removed, when `M` reads only
draws of the first activation at the empty indices, `x` is not drawn there, and every declaration
satisfies `raDeclOk`; `none` otherwise. -/
def removeAssign (x : Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.assignOf x with
  | none => none
  | some M =>
    if M.closedIn (P.init.map Prod.fst) && !(P.init.map Prod.fst).contains x &&
        P.allDecl (raDeclOk x M) then some (P.mapBody (Body.rmA x M)) else none

section RemoveAssignSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Simulation of the writes of the arguments and the body of a call for `removeAssign`.** -/
theorem sim_rmA_call {x : Var} {M : Exp S} {V : List Var} (hM : M.closedIn V = true)
    (hx : x ∉ V) (ι : IdxEnv) (bs : List (Var × Val S)) (hbs : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V)
    (b : Body S (ImpSig.empty S)) (hok : b.raOk x M = true) (hV : ∀ y ∈ b.defs, y ∉ V)
    (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop)
    (hinv : InvX x M ML)
    (hs : Prog.Safe (memH ρ) CvOp.ReadsDefd post
      (.liftBind (CvOp.write ι.vals bs) fun _ => b.lower ρ ι) (ML, e)) :
    Sim ρ (Mem.erase [x]) id (.liftBind (CvOp.write ι.vals bs) fun _ => b.lower ρ ι)
      (.liftBind (CvOp.write ι.vals bs) fun _ => (b.rmA x M).lower ρ ι) (ML, e)
      (ML.erase [x], e) := by
  refine sim_write ?_
  rw [← Mem.erase_write [x] ι.vals bs ML fun b hb => by simpa using (hbs b hb).1]
  exact Body.sim_rmA ρ hM hx ι b hok hV _ e post (invX_write_other hM hinv _ _ hbs)
    (hs.2 _ (.ret _))

/-- **Soundness of `removeAssign`.** A well-formed game whose facts over array reads are kept
along its system (`Pkg.DenArrKept`) and the game `removeAssign x` returns are indistinguishable
with bound `0`. -/
theorem removeAssign_sound {G G' : Game S I} (x : Var) (hG : G.WF) (henc : enc.ArgsSized G)
    (hA : G.DenArrKept ρ enc) (h : removeAssign x G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold removeAssign at h
  split at h
  · cases h
  rename_i M _
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hM, hx⟩, hall⟩ := hc
  have hx' : x ∉ G.init.map Prod.fst := by simpa using hx
  have hImp := ImpSig.wellSized_empty (S := S)
  -- the declaration of an instance satisfies the side condition and avoids the draws
  have hdecl : ∀ (st : DenSt S), G.DenInv st → ∀ o ĩ ι xs b,
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) →
      (∀ y ∈ xs.map Prod.fst, y ≠ x ∧ y ∉ G.init.map Prod.fst) ∧ b.raOk x M = true ∧
        ∀ y ∈ b.defs, y ∉ G.init.map Prod.fst := by
    intro st hst o ĩ ι xs b hi
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ G hall hi
    obtain ⟨-, -, hd, -⟩ := Pkg.inst?_entry ρ hG hst hi
    simp only [raDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hg
    refine ⟨fun y hy => ⟨?_, Pkg.decl_not_init hG hd y (by simp [hy])⟩, hg.1.2,
      fun y hy => Pkg.decl_not_init hG hd y (by simp [hy])⟩
    obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hy
    exact hg.1.1 xt hxt
  refine Pkg.realizes_mapBody_arrKept ρ enc G hA (Body.rmA x M) (Mem.erase [x])
    (fun st => G.DenInv st ∧ InvX x M st.mem ∧ (st.started = false → ∀ w, st.mem.arr x w = none))
    ⟨G.denInv_initSt, fun w v h => (by cases h), fun _ w => rfl⟩ ?_ ?_ ?_ ?_
  · unfold Mem.erase Pkg.initMem
    congr 1
    funext y
    split <;> rfl
  · intro st _ o ĩ vs
    refine G.guardOk_erase ρ [x] (fun av o ĩ ι g hgd c hc y hy => ?_) _ _ o ĩ vs
    obtain ⟨xs, b, hg⟩ := Pkg.allDecl_guard? ρ _ G hall hgd
    simp only [raDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
    simp only [List.mem_singleton] at hy
    exact hy ▸ hg.2 c hc
  · intro st o i a r hst _ hr
    refine ⟨Pkg.den_body_inv ρ hG hImp henc hst.1 o i a r hr, ?_⟩
    simp only [Pkg.den] at hr
    split at hr
    · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact hst.2
    · rename_i ι xs b hi
      obtain ⟨⟨out, s'⟩, hx1, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      refine ⟨?_, fun h' => by simp [DenSt.after] at h'⟩
      obtain ⟨hxs, hok, hV⟩ := hdecl st hst.1 o _ ι xs b hi
      refine Prog.invX_of_safe ρ hM hx' (post := fun _ _ => True) _ _ ?_ hst.2.1 hx1
      unfold Pkg.callProg
      refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ _ _ =>
        ⟨Or.inl fun bv hbv => ?_, fun _ _ => Body.lower_xwr ρ hM ι b hok hV _⟩
      · cases hs : st.started
        · exact initFold_xwr ρ hx' G.init _ (fun xt hxt => List.mem_map_of_mem hxt)
            (hst.2.2 hs)
        · trivial
      · have hm := (List.of_mem_zip hbv).1
        exact ⟨(hxs _ hm).2, fun h' => absurd h' (hxs _ hm).1⟩
  · intro st o i a ι xs b hst hA' hi
    obtain ⟨hxs, hok, hV⟩ := hdecl st hst.1 o _ ι xs b hi
    have hs := Pkg.den_readsDefd ρ hG hImp henc hst.1 hA' a hi
    have hbs : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), bv.1 ≠ x ∧ bv.1 ∉ G.init.map Prod.fst :=
      fun bv hbv => hxs _ (List.of_mem_zip hbv).1
    unfold Pkg.callProg at hs ⊢
    cases hstarted : st.started
    · simp only [hstarted, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      unfold Pkg.initProg at hs ⊢
      exact sim_initFold (G.init.map Prod.fst) CvOp.ReadsDefd
        (Rel := fun ML MR => MR = ML.erase [x] ∧ ∀ w, ML.arr x w = none)
        (fun ML MR y v hy hr => ⟨by
          rw [hr.1, Mem.erase_write [x] [] _ ML (by
            simp only [List.mem_singleton, forall_eq]
            rintro rfl
            exact hx' hy)], fun w => by
          rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            rintro rfl
            exact hx' hy))]
          exact hr.2 w⟩)
        (fun ML MR e hr hs' => by
          rw [hr.1]
          exact sim_rmA_call ρ hM hx' ι _ hbs b hok hV ML e _ (fun w v hv => by
            rw [hr.2 w] at hv
            cases hv) hs')
        G.init st.mem (st.mem.erase [x]) [] (fun xt hxt => List.mem_map_of_mem hxt)
        ⟨rfl, hst.2.2 hstarted⟩ hs
    · simp only [hstarted, ↓reduceIte] at hs ⊢
      exact sim_rmA_call ρ hM hx' ι _ hbs b hok hV st.mem [] _ hst.2.1 hs

end RemoveAssignSound

/-! ## `moveDown` -/

mutual

/-- A body with every binder `x <-R T` or `x <- M` of a variable of `xs` that is followed by
`if c then P₁ else P₂`, with `c` not reading `x`, moved into both branches. -/
def Body.mvD (xs : List Var) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t (.ite c k₁ k₂) =>
    if xs.contains x && !c.occurs x then
      .ite c (.sample x t (k₁.mvD xs)) (.sample x t (k₂.mvD xs))
    else .sample x t (.ite c (k₁.mvD xs) (k₂.mvD xs))
  | .sample x t k => .sample x t (k.mvD xs)
  | .assign x m (.ite c k₁ k₂) =>
    if xs.contains x && !c.occurs x then
      .ite c (.assign x m (k₁.mvD xs)) (.assign x m (k₂.mvD xs))
    else .assign x m (.ite c (k₁.mvD xs) (k₂.mvD xs))
  | .assign x m k => .assign x m (k.mvD xs)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.mvD xs) (k₂.mvD xs)
  | .setCell c m k => .setCell c m (k.mvD xs)
  | .ite c k₁ k₂ => .ite c (k₁.mvD xs) (k₂.mvD xs)
  | .find bs k => .find (Branches.mvD xs bs) (k.mvD xs)
  | .event e ms k => .event e ms (k.mvD xs)
  | .insert t ms k => .insert t ms (k.mvD xs)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.mvD xs) (k₂.mvD xs)
  | .call ys q ms k => .call ys q ms (k.mvD xs)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.mvD xs) (b₀.mvD xs)

/-- `Body.mvD` in the bodies of the branches of a `find`. -/
def Branches.mvD (xs : List Var) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.mvD xs) (Branches.mvD xs rest)

end

/-- `Branches.mvD` keeps the branch conditions. -/
theorem Branches.query_mvD (xs : List Var) :
    ∀ bs : Branches S Imp, (Branches.mvD xs bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.mvD, Branches.query, Branches.query, Branches.query_mvD xs rest]

/-- **CryptoVerif's `move`.** Every binder of a variable of `xs` followed by an `if` whose
condition does not read it is moved into both branches; `none` when no binder moves. -/
def moveDown (xs : List Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.mapBody (Body.mvD xs) = P then none else some (P.mapBody (Body.mvD xs))

section MoveDownSound

variable (ρ : ParamVal)

mutual

/-- **Simulation of `moveDown` in a body**, from equal states. -/
theorem Body.sim_mvD (xs : List Var) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (s : HSt S),
      Sim ρ id id (b.lower ρ ι) ((b.mvD xs).lower ρ ι) s s
  | .ret ms n, s => sim_read rfl (sim_pure _ rfl rfl)
  | .yield, s => sim_pure _ rfl rfl
  | .abort _, s => sim_event (sim_pure _ rfl rfl)
  | .sample x t k, s => by
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mvD]
      split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hce : ∀ v : S.Car t,
            Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c] =
              Exp.evalList (s.1.env ι) [c] := fun v =>
          Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc.2])
        have h1 : runL ρ ((Body.sample x t (.ite c k₁ k₂)).lower ρ ι) s =
            (S.dist t).bind fun v => runL ρ
              (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
                k₁.lower ρ ι else k₂.lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2) := by
          change (S.dist t).bind (fun v => runL ρ
            (if (Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c]).headD S.dfltVal =
              S.boolVal true then k₁.lower ρ ι else k₂.lower ρ ι)
            (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) = _
          simp only [hce]
        have h2 : runL ρ ((Body.ite c (.sample x t (k₁.mvD xs)) (.sample x t (k₂.mvD xs))).lower
              ρ ι) s =
            runL ρ (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
              (Body.sample x t (k₁.mvD xs)).lower ρ ι
              else (Body.sample x t (k₂.mvD xs)).lower ρ ι) s := rfl
        unfold Sim
        rw [h1, h2]
        split_ifs
        · change ((S.dist t).bind _).map _ = ((S.dist t).bind fun v =>
            runL ρ ((k₁.mvD xs).lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)).map _
          rw [PMF.map_bind, PMF.map_bind]
          congr 1
          funext v
          exact Body.sim_mvD xs ι k₁ _
        · change ((S.dist t).bind _).map _ = ((S.dist t).bind fun v =>
            runL ρ ((k₂.mvD xs).lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)).map _
          rw [PMF.map_bind, PMF.map_bind]
          congr 1
          funext v
          exact Body.sim_mvD xs ι k₂ _
      · refine sim_sample fun v _ => sim_write (sim_read rfl ?_)
        split_ifs
        · exact Body.sim_mvD xs ι k₁ _
        · exact Body.sim_mvD xs ι k₂ _
    | _ => exact sim_sample fun v _ => sim_write (Body.sim_mvD xs ι _ _)
  | .assign x m k, s => by
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mvD]
      split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        refine sim_readL (sim_writeL (sim_read
          (Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc.2])).symm ?_))
        split_ifs
        · exact sim_readR ρ (sim_writeR ρ (Body.sim_mvD xs ι k₁ _))
        · exact sim_readR ρ (sim_writeR ρ (Body.sim_mvD xs ι k₂ _))
      · refine sim_read rfl (sim_write (sim_read rfl ?_))
        split_ifs
        · exact Body.sim_mvD xs ι k₁ _
        · exact Body.sim_mvD xs ι k₂ _
    | _ => exact sim_read rfl (sim_write (Body.sim_mvD xs ι _ _))
  | .letPat p m k₁ k₂, s => by
    refine sim_read rfl (sim_matchPat rfl ?_)
    split
    · exact sim_write (Body.sim_mvD xs ι k₁ _)
    · exact Body.sim_mvD xs ι k₂ _
  | .setCell _ _ k, s => sim_read rfl (sim_setCell (Body.sim_mvD xs ι k _))
  | .ite c k₁ k₂, s => by
    refine sim_read rfl ?_
    split
    · exact Body.sim_mvD xs ι k₁ _
    · exact Body.sim_mvD xs ι k₂ _
  | .find bs k, s => by
    refine sim_find (by rw [Branches.query_mvD]) fun r _ => ?_
    cases r with
    | none => exact Body.sim_mvD xs ι k _
    | some jv =>
      dsimp only
      have hv : (Branches.mvD xs bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_mvD]
      rw [hv]
      exact sim_write (Branches.sim_mvD xs ι bs jv.1 _)
  | .event _ _ k, s => sim_read rfl (sim_event (Body.sim_mvD xs ι k _))
  | .insert _ _ k, s => sim_read rfl (sim_insert (Body.sim_mvD xs ι k _))
  | .get t ps c k₁ k₂, s => by
    refine sim_get rfl fun r _ => ?_
    cases r with
    | none => exact Body.sim_mvD xs ι k₂ _
    | some bs => exact sim_write (Body.sim_mvD xs ι k₁ _)
  | .call _ q _ _, _ => by cases q
  | .hybrid i n b₁ b₀, s => by
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_mvD xs ι b₁ _
    · exact Body.sim_mvD xs ι b₀ _

/-- **Simulation of `moveDown` in the branches of a `find`**, from equal states. -/
theorem Branches.sim_mvD (xs : List Var) (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (s : HSt S),
      Sim ρ id id (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.mvD xs bs) j) s s
  | .nil, _, _ => sim_pure _ rfl rfl
  | .cons _ _ _ k _, 0, s => Body.sim_mvD xs ι k s
  | .cons _ _ _ _ rest, j + 1, s => Branches.sim_mvD xs ι rest j s

end

/-- **Soundness of `moveDown`.** A game and the game `moveDown xs` returns are
indistinguishable with bound `0`. -/
theorem moveDown_sound (enc : ExportEnc S I) {G G' : Game S I} (xs : List Var)
    (h : moveDown xs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold moveDown at h
  split_ifs at h
  cases h
  refine Pkg.realizes_mapBody ρ enc G (Body.mvD xs) id (fun _ => True) trivial rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => trivial) fun st o i a ι ys b _ _ => ?_
  exact sim_bind_same ρ _ (fun _ s => sim_write (Body.sim_mvD ρ xs ι b _)) _

end MoveDownSound

end CatCrypt.GameLang

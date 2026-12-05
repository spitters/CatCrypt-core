/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm.UpToBad

/-!
# Collision terms: the `law` step

The runs of a `law` term off its event (`Body.gateEq_lawFalse`), the draws of a law at a slot
(`drawsAt`, `toOuterMeasure_run_drawsAt_le`), the probability of the event of a law
(`Pkg.prBad_law_le`) and the soundness of a valid `law` term over imports
(`Pkg.realizes_lawFalse`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## The runs of a `law` term off its event -/

section LawRun

mutual

/-- A closed term over `X` has the same value in two environments with the same reads of `X` at
the empty index list. -/
theorem Exp.eval_lawClosed {X : List Var} {E E' : ExpEnv S}
    (hE : ∀ y ∈ X, E.read y [] = E'.read y []) :
    ∀ e : Exp S, e.lawClosed X = true → e.eval E = e.eval E'
  | .var y [], h => by
    simp only [Exp.lawClosed, List.contains_iff_mem] at h
    exact hE y h
  | .var _ (_ :: _), h => by simp [Exp.lawClosed] at h
  | .idx _, h => by simp [Exp.lawClosed] at h
  | .cell _, h => by simp [Exp.lawClosed] at h
  | .isDef _ _, h => by simp [Exp.lawClosed] at h
  | .app f args, h => by
    simp only [Exp.lawClosed] at h
    simp only [Exp.eval, Exp.evalList_lawClosed hE args h]

/-- `Exp.eval_lawClosed` on a list of terms. -/
theorem Exp.evalList_lawClosed {X : List Var} {E E' : ExpEnv S}
    (hE : ∀ y ∈ X, E.read y [] = E'.read y []) :
    ∀ es : List (Exp S), Exp.lawClosedList X es = true → Exp.evalList E es = Exp.evalList E' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Exp.lawClosedList, Bool.and_eq_true] at h
    simp only [Exp.evalList, Exp.eval_lawClosed hE e h.1, Exp.evalList_lawClosed hE es h.2]

end

variable {X : List Var} {lhs rhs : Exp S}

/-- The test of a law depends on the arrays of its draws only. -/
theorem lawL_congr (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true) {m m' : Mem S}
    (h : ∀ y ∈ X, m.arr y = m'.arr y) : lawL lhs rhs m = lawL lhs rhs m' := by
  have hE : ∀ y ∈ X, (m.env []).read y [] = (m'.env []).read y [] := fun y hy => by
    simp only [Mem.env, h y hy]
  simp only [lawL, Exp.eval_lawClosed hE lhs hl, Exp.eval_lawClosed hE rhs hr]

/-- Off the event of a law, its test is `false()`. -/
theorem evalList_lawTest {sy : CollSyms S} (hsy : sy.ValidOn lhs rhs)
    (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true) (m : Mem S) (ι : IdxEnv)
    (hL : lawL lhs rhs m = false) :
    Exp.evalList (m.env ι) [.app sy.eqF [lhs, rhs]] =
      Exp.evalList (m.env ι) [.app sy.falseF []] := by
  have hE : ∀ y ∈ X, (m.env ι).read y [] = (m.env []).read y [] := fun _ _ => rfl
  have hq : S.interp sy.eqF [lhs.eval (m.env []), rhs.eval (m.env [])] = _ := hsy.1 (m.env [])
  simp only [lawL, decide_eq_false_iff_not] at hL
  simp only [Exp.evalList, Exp.eval, Exp.eval_lawClosed hE lhs hl,
    Exp.eval_lawClosed hE rhs hr, hq, hsy.2, hL, decide_false]

variable {ρ : ParamVal} {Imp : ImpSig S}

variable (sy : CollSyms S) {ι : IdxEnv}

/-- The result of a law keeps the branch conditions of a `find`. -/
theorem Branches.query_lawFalse :
    ∀ bs : Branches S Imp, (Branches.lawFalse sy lhs rhs bs).query = bs.query :=
  Branches.query_mapTest _ _

/-- **The runs of a body and of its result agree up to the event of the law**, from every state,
at a body defining no variable of `X`. -/
theorem Body.gateEq_lawFalse (hsy : sy.ValidOn lhs rhs) (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) {b : Body S Imp} (hb : noX X b.defs = true) (s : HSt S) :
    GateEq ρ (lawL lhs rhs) (b.lower ρ ι) ((Body.lawFalse sy lhs rhs b).lower ρ ι) s :=
  Body.gateEq_mapTest (xs := []) (fun _ _ => lawL_congr hl hr)
    (fun m ι' e hm he => by
      rw [of_decide_eq_true he]
      exact evalList_lawTest hsy hl hr m ι' hm)
    (fun _ h => absurd h List.not_mem_nil) b s (Or.inr (Body.drawTailOk_of_free hb))

/-- The result of a law keeps the definitions of a body. -/
theorem Body.defs_lawFalse (b : Body S Imp) : (Body.lawFalse sy lhs rhs b).defs = b.defs :=
  Body.defs_mapTest _ _ b

/-- The writes of the arguments of a call and its lowered body, which define no variable of `X`,
write no array of `X`. -/
theorem safeX_callTail {xs' : List (Var × S.Ty)} {vs : List (Val S)} {b : Body S Imp}
    (hxs : ∀ y ∈ xs', y.1 ∉ X) (hb : ∀ y ∈ b.defs, y ∉ X) (s : HSt S) :
    SafeX ρ X (.liftBind (CvOp.write ι.vals ((xs'.map Prod.fst).zip vs)) fun _ => b.lower ρ ι :
      Prog S Imp (Out S)) s := by
  intro y hy
  refine ⟨fun bv hbv e => ?_, fun r _ => ?_⟩
  · obtain ⟨z, hz, hze⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
    exact hxs z hz (by rw [hze, e]; exact hy)
  · refine Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
      (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)
    cases op
    case write w bs => exact fun bv hbv e => hb _ (hw.2 bv hbv) (by rw [e]; exact hy)
    all_goals trivial

/-- **The call programs of a body and of its result agree up to the event of the law**: from
every state, the runs of the writes of the arguments and the lowered body have the same image
under `gateMem (lawL lhs rhs)`. -/
theorem runMapEq_callTail (hsy : sy.ValidOn lhs rhs) (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))
    {xs' : List (Var × S.Ty)} {vs : List (Val S)} {b : Body S Imp}
    (hb : ∀ y ∈ b.defs, y ∉ X) :
    RunMapEq ρ O (gateMem (lawL lhs rhs))
      (.liftBind (CvOp.write ι.vals ((xs'.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
      (.liftBind (CvOp.write ι.vals ((xs'.map Prod.fst).zip vs)) fun _ =>
        (Body.lawFalse sy lhs rhs b).lower ρ ι) := fun _ u =>
  GateEq.liftBind (CvOp.write ι.vals ((xs'.map Prod.fst).zip vs))
    (fun r _ => Body.gateEq_lawFalse sy hsy hl hr (noX_iff.2 hb) r.2) τ O u

end LawRun

/-! ## The probability of the event of a law -/

section LawBad

/-- A step of the system of a protocol over a keyed game reaches a state satisfying `B` with
probability at most a bound on the mass of `B` after the step program, against the oracle of
every key from every state of the keyed game. -/
theorem OProt.prTrue_sys_step_le {τ E O Q A : Type} (P : OProt τ E O Q A) (K : KeyedGame Q A)
    (B : τ → Bool) (x : Option K.Key × (τ × K.State)) (e : E) (h : Heap) (ε : ℝ≥0∞)
    (hb : ∀ k σ, (OracleAdv.run (K.oracle k) (P.step x.2.1 e) σ).toOuterMeasure
      {y | B y.1.1 = true} ≤ ε) :
    prTrue (SPComp.bind ((P.sys K).step x e) fun p => SPComp.pure (B p.1.2.1)) h ≤ ε := by
  have hsome : ∀ (k : K.Key) (h' : Heap), prTrue (SPComp.bind ((P.sys K).step (some k, x.2) e)
      fun p => SPComp.pure (B p.1.2.1)) h' ≤ ε := fun k h' => by
    rw [OProt.sys_step_some]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rw [prTrue_bind_liftPMF]
    refine le_trans (le_of_eq ?_) (hb k x.2.2)
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun y => ?_
    rw [prTrue_pure]
    by_cases hy : B y.1.1 = true <;> simp [hy, Set.indicator]
  obtain ⟨_ | k, t⟩ := x
  · rw [OProt.sys_step_none, SPComp.bind_assoc]
    exact prTrue_bind_le_const _ _ _ _ fun k h' => hsome k h'
  · exact hsome k h

/-- **The environment of a slot.** At the slot `ĩ` of a memory, a variable read at any index
list is its array at `ĩ`, the default value when undefined. -/
def Mem.slotEnv (m : Mem S) (ĩ : List ℕ) : ExpEnv S :=
  { m.env [] with read := fun y _ => (m.arr y ĩ).getD S.dfltVal }

/-- Reading the draws bound after a written draw at a slot. -/
theorem ExpEnv.read_slotEnv_bindDraws_write (m : Mem S) (ĩ : List ℕ) (y : Var) (t : S.Ty)
    (w : Val S) (l : List (Var × S.Ty)) (vs : List (Val S)) (hy : y ∉ l.map Prod.fst) (z : Var) :
    (((m.write ĩ [(y, w)]).slotEnv ĩ).bindDraws l vs).read z [] =
      ((m.slotEnv ĩ).bindDraws ((y, t) :: l) (w :: vs)).read z [] := by
  by_cases hz : z = y
  · subst hz
    simp [ExpEnv.bindDraws, lookup_zip_eq_none (ms := vs) hy, Mem.slotEnv, Mem.write]
  · have hzb : (z == y) = false := beq_eq_false_iff_ne.2 hz
    cases hlk : ((l.map Prod.fst).zip vs).lookup z <;>
      simp [ExpEnv.bindDraws, hlk, hz, hzb, Mem.slotEnv, Mem.write, List.lookup_cons]

/-- Reading the draws bound after a written draw. -/
theorem ExpEnv.read_bindDraws_write (m : Mem S) (y : Var) (t : S.Ty) (w : Val S)
    (l : List (Var × S.Ty)) (vs : List (Val S)) (hy : y ∉ l.map Prod.fst) (z : Var) :
    (((m.write [] [(y, w)]).env []).bindDraws l vs).read z [] =
      ((m.env []).bindDraws ((y, t) :: l) (w :: vs)).read z [] :=
  ExpEnv.read_slotEnv_bindDraws_write m [] y t w l vs hy z

variable {ρ : ParamVal} {Imp : ImpSig S} {X : List Var} {lhs rhs : Exp S}

/-- The draws of `l`, written at the index list `ĩ`, followed by `q`. -/
def drawsAt {α : Type} (ĩ : List ℕ) (l : List (Var × S.Ty)) (q : Prog S Imp α) : Prog S Imp α :=
  l.foldr (fun (xt : Var × S.Ty) (k : Prog S Imp α) =>
    .liftBind (CvOp.sample xt.2) fun (v : S.Car xt.2) =>
    .liftBind (.write ĩ [(xt.1, ⟨xt.2, v⟩)]) fun _ => k) q

/-- **The draws of a law at a slot.** After the draws of `l` written at `ĩ`, followed by a program
writing no array of `X`, the two sides are equal at the slot `ĩ` with at most the probability of
their being equal over independent draws of `l`. -/
theorem toOuterMeasure_run_drawsAt_le (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true)
    {τ α : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (ĩ : List ℕ) (q : Prog S Imp α)
    (hq : ∀ s, SafeX ρ X q s) :
    ∀ (l : List (Var × S.Ty)), (l.map Prod.fst).Nodup → ∀ (s : HSt S) (u : τ),
      (OracleAdv.run O (Prog.run (memH ρ) (drawsAt ĩ l q) s) u).toOuterMeasure
        {w | lhs.eval (w.1.2.1.slotEnv ĩ) = rhs.eval (w.1.2.1.slotEnv ĩ)} ≤
      (drawsDist l).toOuterMeasure {vs | lhs.eval ((s.1.slotEnv ĩ).bindDraws l vs) =
        rhs.eval ((s.1.slotEnv ĩ).bindDraws l vs)}
  | [], _, s, u => by
    change (OracleAdv.run O (Prog.run (memH ρ) q s) u).toOuterMeasure _ ≤
      (PMF.pure []).toOuterMeasure _
    rw [PMF.toOuterMeasure_pure_apply]
    have hE : ∀ y ∈ X, ((s.1.slotEnv ĩ).bindDraws [] []).read y [] =
        (s.1.slotEnv ĩ).read y [] := fun _ _ => rfl
    by_cases hC : lhs.eval (s.1.slotEnv ĩ) = rhs.eval (s.1.slotEnv ĩ)
    · have hm : [] ∈ {vs : List (Val S) | lhs.eval ((s.1.slotEnv ĩ).bindDraws [] vs) =
          rhs.eval ((s.1.slotEnv ĩ).bindDraws [] vs)} := by
        simp only [Set.mem_ofPred_eq, Exp.eval_lawClosed hE lhs hl, Exp.eval_lawClosed hE rhs hr]
        exact hC
      simp only [hm, ↓reduceIte]
      calc _ ≤ (OracleAdv.run O (Prog.run (memH ρ) q s) u).toOuterMeasure
            Set.univ := PMF.toOuterMeasure_mono _ fun _ _ => Set.mem_univ _
        _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    · refine le_trans (le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
        (Set.disjoint_left.2 fun x hx hxC => hC ?_))) bot_le
      have hret := OracleAdv.returns_of_mem_support_run _ _ _ x hx
      have hE' : ∀ y ∈ X, (x.1.2.1.slotEnv ĩ).read y [] = (s.1.slotEnv ĩ).read y [] :=
        fun y hy => by
          simp only [Mem.slotEnv]
          rw [Prog.run_arr_noWr ρ y _ s (hq s y hy) hret]
      simp only [Set.mem_ofPred_eq, Exp.eval_lawClosed hE' lhs hl,
        Exp.eval_lawClosed hE' rhs hr] at hxC
      exact hxC
  | (y, t) :: l, hnd, s, u => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    change ((S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ)
        (drawsAt ĩ l q) (s.1.write ĩ [(y, ⟨t, v⟩)], s.2)) u).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_bind_apply, drawsDist, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun v => ?_
    gcongr
    rw [PMF.toOuterMeasure_map_apply]
    refine (toOuterMeasure_run_drawsAt_le hl hr O ĩ q hq l hnd.2 _ u).trans
      (le_of_eq (congrArg _ (Set.ext fun vs => ?_)))
    have hE : ∀ z ∈ X, (((s.1.write ĩ [(y, ⟨t, v⟩)]).slotEnv ĩ).bindDraws l vs).read
        z [] = ((s.1.slotEnv ĩ).bindDraws ((y, t) :: l) (⟨t, v⟩ :: vs)).read z [] :=
      fun z _ => ExpEnv.read_slotEnv_bindDraws_write s.1 ĩ y t _ l vs hnd.1 z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Exp.eval_lawClosed hE lhs hl,
      Exp.eval_lawClosed hE rhs hr]

/-- The draws of the first activation followed by a continuation are the draws at the empty
index list. -/
theorem bind_initFold {α : Type} (p : Prog S Imp Unit) (f : Unit → Prog S Imp α)
    (l : List (Var × S.Ty)) :
    PFunctor.FreeM.bind (initFold l p) f = drawsAt [] l (PFunctor.FreeM.bind p f) := by
  induction l with
  | nil => rfl
  | cons xt l ih =>
    simp only [initFold, drawsAt, List.foldr_cons] at ih ⊢
    exact congrArg _ (funext fun v => congrArg _ (funext fun _ => ih))

/-- **The draws of a law.** After the draws of `l` written at the empty index list, followed by
a program writing no array of `X`, the memory satisfies the test of a law closed over `X` with at
most the probability of its sides being equal over independent draws of `l`. -/
theorem toOuterMeasure_run_initFold_le (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) {τ α : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))
    (p : Prog S Imp Unit) (f : Unit → Prog S Imp α)
    (hq : ∀ s, SafeX ρ X (PFunctor.FreeM.bind p f) s) :
    ∀ (l : List (Var × S.Ty)), (l.map Prod.fst).Nodup → ∀ (s : HSt S) (u : τ),
      (OracleAdv.run O (Prog.run (memH ρ) (PFunctor.FreeM.bind (initFold l p) f) s)
        u).toOuterMeasure {w | lawL lhs rhs w.1.2.1 = true} ≤
      (drawsDist l).toOuterMeasure
        {vs | lhs.eval ((s.1.env []).bindDraws l vs) = rhs.eval ((s.1.env []).bindDraws l vs)} := by
  intro l hnd s u
  rw [bind_initFold]
  have hE : ∀ (m : Mem S) (vs : List (Val S)), ∀ y ∈ X,
      ((m.env []).bindDraws l vs).read y [] = ((m.slotEnv []).bindDraws l vs).read y [] :=
    fun _ _ _ _ => rfl
  have hE₀ : ∀ m : Mem S, ∀ y ∈ X, (m.env []).read y [] = (m.slotEnv []).read y [] :=
    fun _ _ _ => rfl
  refine le_trans (le_of_eq (congrArg _ (Set.ext fun w => ?_)))
    ((toOuterMeasure_run_drawsAt_le hl hr O [] _ hq l hnd s u).trans
      (le_of_eq (congrArg _ (Set.ext fun vs => ?_))))
  · simp only [Set.mem_ofPred_eq, lawL, decide_eq_true_eq,
      Exp.eval_lawClosed (hE₀ w.1.2.1) lhs hl, Exp.eval_lawClosed (hE₀ w.1.2.1) rhs hr]
  · simp only [Set.mem_ofPred_eq, Exp.eval_lawClosed (hE s.1 vs) lhs hl,
      Exp.eval_lawClosed (hE s.1 vs) rhs hr]

end LawBad

/-! ## Soundness of a `law` term -/

section LawPkg

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)
  {X : List Var} {lhs rhs : Exp S}

/-- An accepted step of the protocol of the denotation of a package runs the call program of the
called instance and moves to the state after it. -/
theorem Pkg.run_prot_step_inst {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (P : Pkg S Imp I)
    (c : CvConf (P.den ρ enc).skel) (a : CvCall I) (u : τ)
    (hb : (P.den ρ enc).skel.blocked c a = false) {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (hi : P.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b)) :
    OracleAdv.run O ((P.den ρ enc).prot.step c a) u =
      (OracleAdv.run O (Prog.run (memH ρ) (P.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) b)
        (c.st.mem, [])) u).map fun w =>
          ((P.den ρ enc).skel.ans c a (c.st.after ι w.1.1.2 w.1.2.1, w.1.1.1.map (enc.res a.1),
            w.1.2.2.map fun ev => enc.ev ev.1 ev.2), w.2) := by
  rw [CvCtx.run_prot_step_unblocked O _ c a hb u]
  have hB : (P.den ρ enc).body c.st a.1 a.2.1 a.2.2 =
      (Prog.run (memH ρ) (P.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) b)
        (c.st.mem, [])).bind fun r => .ret (c.st.after ι r.1.2 r.2.1, r.1.1.map (enc.res a.1),
          r.2.2.map fun ev => enc.ev ev.1 ev.2) := by
    simp only [Pkg.den, hi]
  rw [hB]
  erw [run_bind_ret, PMF.map_comp]
  rfl

/-- An accepted call has an instance. -/
theorem Pkg.inst?_isSome_of_unblocked (P : Pkg S Imp I) (c : CvConf (P.den ρ enc).skel)
    (a : CvCall I) (hb : (P.den ρ enc).skel.blocked c a = false) :
    (P.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome = true := by
  simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
  exact hb.1.2

/-- The side condition of a law on a declaration, as membership. -/
theorem lawDeclOk_mem {xs : List (Var × S.Ty)} {b : Body S Imp} {g : List (Exp S)}
    (h : lawDeclOk X xs b g = true) : (∀ y ∈ xs, y.1 ∉ X) ∧ ∀ y ∈ b.defs, y ∉ X := by
  simp [lawDeclOk] at h
  exact ⟨fun y hy => by grind, fun y hy => by grind⟩

/-- **The steps of a package whose declarations define no draw of `X`.** A refused step keeps
the state, an accepted step starts the package, and a step from a started state keeps the arrays
of `X`. -/
theorem Pkg.prot_step_law (P : Pkg S Imp I) (hall : P.allDecl (lawDeclOk X) = true) {τ : Type}
    (O : τ → Imp.Q → PMF (Imp.A × τ)) (c : CvConf (P.den ρ enc).skel) (a : CvCall I) (u : τ)
    (y : (CvConf (P.den ρ enc).skel × CvOut I) × τ)
    (hy : y ∈ (OracleAdv.run O ((P.den ρ enc).prot.step c a) u).support) :
    ((P.den ρ enc).skel.blocked c a = true → y.1.1.st = c.st) ∧
      ((P.den ρ enc).skel.blocked c a = false → y.1.1.st.started = true) ∧
      (c.st.started = true → y.1.1.st.started = true ∧
        ∀ z ∈ X, y.1.1.st.mem.arr z = c.st.mem.arr z) := by
  cases hb : (P.den ρ enc).skel.blocked c a with
  | true =>
    rw [CvCtx.prot_step_blocked _ c a hb, OracleAdv.run_ret, PMF.support_pure] at hy
    subst hy
    exact ⟨fun _ => rfl, (fun h => nomatch h), fun h => ⟨h, fun _ _ => rfl⟩⟩
  | false =>
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1
      (Pkg.inst?_isSome_of_unblocked ρ enc P c a hb)
    rw [Pkg.run_prot_step_inst ρ enc O P c a u hb hi, PMF.support_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨(fun h => nomatch h), fun _ => rfl, fun hst => ⟨rfl, fun z hz => ?_⟩⟩
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P hall hi
    obtain ⟨hxs, hdefs⟩ := lawDeclOk_mem hg
    have hcp : P.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) b =
        .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))) fun _ =>
          b.lower ρ ι := by
      simp only [Pkg.callProg, hst, ↓reduceIte]
      rfl
    rw [hcp] at hw
    exact Prog.run_arr_noWr ρ z _ _ (safeX_callTail hxs hdefs _ z hz)
      (OracleAdv.returns_of_mem_support_run _ _ _ w hw)

/-- The unpacked check of a `law` term. -/
theorem lawOk_iff_parts {xs : List (Var × S.Ty)} {P : Pkg S Imp I}
    (h : lawOk xs lhs rhs P = true) :
    (xs.map Prod.fst).Nodup ∧ P.init = xs ++ P.init.drop xs.length ∧
      (∀ y ∈ P.init.drop xs.length, y.1 ∉ xs.map Prod.fst) ∧
      lhs.lawClosed (xs.map Prod.fst) = true ∧ rhs.lawClosed (xs.map Prod.fst) = true ∧
      P.allDecl (lawDeclOk (xs.map Prod.fst)) = true := by
  simp only [lawOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hnd, htake⟩, hdrop⟩, hl⟩, hr⟩, hall⟩ := h
  refine ⟨hnd, ?_, fun y hy hyX => ?_, hl, hr, hall⟩
  · conv_lhs => rw [← List.take_append_drop xs.length P.init, htake]
  · have := List.all_eq_true.1 hdrop y hy
    simp [hyX] at this

/-- **A starting step reaches the event of a law with at most its probability.** From a state
that has not started, the step of the protocol of a package passing the check of a valid law
reaches a started state whose memory satisfies the test of the law with probability at most `p`. -/
theorem Pkg.toOuterMeasure_step_law_le {xs : List (Var × S.Ty)} {p : ℝ≥0∞} {P : Pkg S Imp I}
    (hok : lawOk xs lhs rhs P = true) (hv : CollTerm.LawValid xs lhs rhs p) {τ : Type}
    (O : τ → Imp.Q → PMF (Imp.A × τ)) (c : CvConf (P.den ρ enc).skel) (a : CvCall I) (u : τ)
    (hst : c.st.started = false) :
    (OracleAdv.run O ((P.den ρ enc).prot.step c a) u).toOuterMeasure
      {y | (y.1.1.st.started && lawL lhs rhs y.1.1.st.mem) = true} ≤ p := by
  obtain ⟨hnd, hinit, hdrop, hl, hr, hall⟩ := lawOk_iff_parts hok
  cases hb : (P.den ρ enc).skel.blocked c a with
  | true =>
    rw [CvCtx.prot_step_blocked _ c a hb, OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    simp [hst]
  | false =>
    obtain ⟨⟨ι, xs', b⟩, hi⟩ := Option.isSome_iff_exists.1
      (Pkg.inst?_isSome_of_unblocked ρ enc P c a hb)
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P hall hi
    obtain ⟨hxs, hdefs⟩ := lawDeclOk_mem hg
    rw [Pkg.run_prot_step_inst ρ enc O P c a u hb hi, PMF.toOuterMeasure_map_apply]
    have hcp : P.callProg ρ c.st.started ι xs' (enc.arg a.1 a.2.2) b =
        PFunctor.FreeM.bind (initFold xs (initFold (P.init.drop xs.length) (.pure ()))) fun _ =>
          .liftBind (CvOp.write ι.vals ((xs'.map Prod.fst).zip (enc.arg a.1 a.2.2))) fun _ =>
            b.lower ρ ι := by
      simp only [Pkg.callProg, hst, Bool.false_eq_true, ↓reduceIte, Pkg.initProg]
      conv_lhs => rw [hinit, initFold, List.foldr_append]
      rfl
    rw [hcp]
    refine le_trans (le_of_eq (congrArg _ (Set.ext fun w => ?_)))
      ((toOuterMeasure_run_initFold_le hl hr O _ _ (fun s y hy => ?_) xs hnd _ u).trans
        (hv _))
    · simp [CvGame.ans, CvGame.next, DenSt.after]
    · refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ s' _ =>
        safeX_callTail hxs hdefs s' y hy
      exact initFold_noWr ρ y _ s fun h => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact hdrop z hz hy

/-- **The event of a law has at most its probability.** Over every keyed game, the run of every
environment against a package passing the check of a valid law reaches a started state whose
memory satisfies the test of the law with probability at most `p`: the draws of the law are
drawn once, at the first activation, and never written again. -/
theorem Pkg.prBad_law_le {xs : List (Var × S.Ty)} {p : ℝ≥0∞} {P : Pkg S Imp I}
    (hok : lawOk xs lhs rhs P = true) (hv : CollTerm.LawValid xs lhs rhs p)
    (K : KeyedGame Imp.Q Imp.A) {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad (P.sysOver ρ enc K) (fun x => x.2.1.st.started && lawL lhs rhs x.2.1.st.mem) Z ≤ p := by
  obtain ⟨-, -, -, hl, hr, hall⟩ := lawOk_iff_parts hok
  let bad : Option K.Key × (CvConf (P.den ρ enc).skel × K.State) → Bool := fun x =>
    x.2.1.st.started && lawL lhs rhs x.2.1.st.mem
  let Φ : ℕ → Option K.Key × (CvConf (P.den ρ enc).skel × K.State) → ℝ≥0∞ := fun _ x =>
    if x.2.1.st.started then 0 else p
  let ε : ℕ → Option K.Key × (CvConf (P.den ρ enc).skel × K.State) → CvCall I → ℝ≥0∞ :=
    fun _ x a => if x.2.1.st.started || (P.den ρ enc).skel.blocked x.2.1 a then 0 else p
  have hrel := fun (x : Option K.Key × (CvConf (P.den ρ enc).skel × K.State)) (a : CvCall I) r
      (hr : IsOutcome ((P.sysOver ρ enc K).step x a) r) =>
    OProt.sys_step_rel (P.den ρ enc).prot K (fun c c' =>
      ((P.den ρ enc).skel.blocked c a = true → c'.st = c.st) ∧
      ((P.den ρ enc).skel.blocked c a = false → c'.st.started = true) ∧
      (c.st.started = true → c'.st.started = true ∧
        ∀ z ∈ xs.map Prod.fst, c'.st.mem.arr z = c.st.mem.arr z)) x a
      (fun _ σ y hy => Pkg.prot_step_law ρ enc P hall _ x.2.1 a σ y hy) r hr
  have hb := prBad_le_of_step_potential (P.sysOver ρ enc K) bad Z (fun _ _ => True) ε Φ trivial
    rfl (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun k x a h _ _ hx => by
      by_cases hs : x.2.1.st.started = true
      · refine le_trans (le_of_eq (prTrue_bind_pure_eq_zero_of_isOutcome _ _ _ fun r hr' => ?_))
          bot_le
        obtain ⟨-, -, h3⟩ := hrel x a r hr'
        obtain ⟨hs', harr⟩ := h3 hs
        simp only [bad, hs, Bool.true_and] at hx
        simp only [bad, hs', Bool.true_and]
        rw [lawL_congr hl hr harr, hx]
      · simp only [Bool.not_eq_true] at hs
        by_cases hbl : (P.den ρ enc).skel.blocked x.2.1 a = true
        · refine le_trans (le_of_eq (prTrue_bind_pure_eq_zero_of_isOutcome _ _ _
            fun r hr' => ?_)) bot_le
          obtain ⟨h1, -, -⟩ := hrel x a r hr'
          simp only [bad, h1 hbl, hs, Bool.false_and]
        · simp only [Bool.not_eq_true] at hbl
          simp only [ε, hs, hbl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact OProt.prTrue_sys_step_le (P.den ρ enc).prot K
            (fun c => c.st.started && lawL lhs rhs c.st.mem) x a h p fun k σ =>
              Pkg.toOuterMeasure_step_law_le ρ enc hok hv _ x.2.1 a σ hs)
    (fun k x a _ _ _ => by
      simp only [ε, Φ]
      split_ifs <;> simp_all)
    (fun k x a r _ _ _ hr' _ => by
      obtain ⟨h1, h2, h3⟩ := hrel x a r hr'
      by_cases hs : x.2.1.st.started = true
      · simp [ε, Φ, hs, (h3 hs).1]
      · by_cases hbl : (P.den ρ enc).skel.blocked x.2.1 a = true
        · simp only [ε, Φ, hs, hbl, Bool.or_true, ↓reduceIte, zero_add]
          split_ifs <;> simp_all
        · simp only [Bool.not_eq_true] at hbl
          simp [ε, Φ, hs, hbl, h2 hbl])
  refine hb.trans (le_of_eq ?_)
  simp only [Φ]
  rfl

/-- **Soundness of the result of a valid law over imports.** A package passing the check of a
valid law with probability `p` and the package with the tests of the law replaced by `false()`
realize each other over every keyed game with bound `p`, when `eqF` decides equality of the two
sides. -/
theorem Pkg.realizes_lawFalse (sy : CollSyms S) (hsy : sy.Valid) (heq : sy.EqOn lhs rhs)
    {xs : List (Var × S.Ty)} {p : ℝ≥0∞} {P : Pkg S Imp I} (hok : lawOk xs lhs rhs P = true)
    (hv : CollTerm.LawValid xs lhs rhs p) (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody (Body.lawFalse sy lhs rhs)).sysOver ρ enc K)
      fun _ _ => p := by
  obtain ⟨-, -, -, hl, hr, hall⟩ := lawOk_iff_parts hok
  intro ζ
  refine (Pkg.realizes_sysOver_mapBody_upToBadMem ρ enc (lawL lhs rhs) P _ K
    (fun k st o i a ι xs' b u hi => ?_) ζ).mono fun Z => Pkg.prBad_law_le ρ enc hok hv K Z
  obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P hall hi
  obtain ⟨-, hdefs⟩ := lawDeclOk_mem hg
  exact runMapEq_bind ρ (K.oracle k) (gateMem (lawL lhs rhs))
    (if st.started then .pure () else P.initProg)
    (fun _ => runMapEq_callTail sy ⟨heq, hsy.2⟩ hl hr (K.oracle k) hdefs) (st.mem, []) u

end LawPkg

end CatCrypt.GameLang

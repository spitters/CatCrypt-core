/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollOverIdeal
public import CatCryptCore.GameLang.Pass.Event
public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.NonUniform.SampleMap

/-!
# Collision elimination over imports: the keyed step and soundness

The first step of the soundness of collision elimination over imports moves the draw `r` of a
package `P` into the key of the test game: `P` over a keyed game `K` of its imports, and its
context `collCtxOver c P` over `K.sum (collReal …)`, whose test game holds `r` as its key and
answers the test `eq(r, M)`, realize each other at distance `0`
(`Pkg.realizes_collCtxOver_real`, the inlining theorem of `crypto` for contexts with other
imports).

The runs of the call programs of the two packages are equal, from a memory of `P` holding `r` and
the same memory without `r`, at the key `(k, r)` of the sum (`Body.runEqR_unCollOver`), when `r`
occurs in `P` only as the first argument of tests (`Body.collOk`). The package draws `r` at its
first activation, the context has it in the key of the test game from the start: the activations
of `P` are a delayed draw (`Sys.DelayedDraw`) of those of the context, with the conditional
distribution `condR` of `r` given a state of `P` (`delayedDraw_collReal`), and the views of the
two systems are equal.

With the middle step (`Pkg.realizes_sysOver_sum_coll`) and the keyless inline of the failing
test (`Pkg.realizes_collCtxOver_ideal`), the pass `simplifyCollOver` is sound with bound the
number of tests times the collision probability of the draw (`simplifyColl_sound_over`).

## Main results

* `Body.collOk`, `Branches.collOk`, `collDeclOk` — the side condition: `r` occurs only in tests
  `eq(r[], M)`, not in `M`, and is defined nowhere.
* `RunEqR` and its effect rules, `Body.runEqR_unCollOver` — equal runs of `P` from a memory
  holding `r` and of the context from the memory without `r`.
* `actDistK_collReal_started`, `condR`, `InvR`, `step_collReal_started`,
  `step_collReal_unstarted`, `actDistK_invR` — the keyed activations and the delayed draw of `r`.
* `Pkg.actKSys`, `Pkg.realizes_actKSys`, `delayedDraw_collReal` — the keyed system of the
  activations of a package and the delayed draw.
* `Pkg.realizes_collCtxOver_real` — the keyed step.
* `simplifyCollOver`, `simplifyColl_sound_over` — collision elimination over imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} (c : CollCert S)

/-! ## The side condition -/

mutual

/-- **The side condition of the keyed step**: the draw `r` occurs in the body only as the first
argument of a test `eq(r[], M)`, not in `M`, and the body defines no `r`. -/
def Body.collOk : Body S Imp → Bool
  | .ret ms _ => !Exp.occursList c.r ms
  | .yield => true
  | .abort _ => true
  | .sample y _ k => y != c.r && Body.collOk k
  | .assign y m k =>
    y != c.r && (match collArg? c m with
      | some a => !a.occurs c.r
      | none => !m.occurs c.r) && Body.collOk k
  | .letPat p m k₁ k₂ => !p.occurs c.r && !p.vars.contains c.r && !m.occurs c.r &&
      Body.collOk k₁ && Body.collOk k₂
  | .setCell _ m k => !m.occurs c.r && Body.collOk k
  | .ite b k₁ k₂ => !b.occurs c.r && Body.collOk k₁ && Body.collOk k₂
  | .find bs k => Branches.collOk bs && Body.collOk k
  | .event _ ms k => !Exp.occursList c.r ms && Body.collOk k
  | .insert _ ms k => !Exp.occursList c.r ms && Body.collOk k
  | .get _ ps b k₁ k₂ => !ps.any (Pat.occurs c.r) && !(Pat.varsList ps).contains c.r &&
      !b.occurs c.r && Body.collOk k₁ && Body.collOk k₂
  | .call xs _ ms k => !xs.contains c.r && !Exp.occursList c.r ms && Body.collOk k
  | .hybrid _ _ b₁ b₀ => Body.collOk b₁ && Body.collOk b₀

/-- The side condition of the keyed step in the branches of a `find`. -/
def Branches.collOk : Branches S Imp → Bool
  | .nil => true
  | .cons us defd b k rest =>
    !us.any (·.1 == c.r) && !defd.any (fun d => d.1 == c.r || Exp.occursList c.r d.2) &&
      !b.occurs c.r && Body.collOk k && Branches.collOk rest

end

/-- The term of a test is the equality of `r[]` with its compared term. -/
theorem eq_of_collArg {m a : Exp S} (h : collArg? c m = some a) :
    m = .app c.eqF [.var c.r [], a] := by
  unfold collArg? at h
  split at h
  · rename_i f x m'
    split_ifs at h with hc
    cases h
    rw [hc.1, hc.2]
  · cases h

/-! ## Equal runs against the test game at the drawn value -/

/-- A value of a function is its bind at a point mass. -/
theorem pmf_eq_pure_bind {α β : Type} (a : α) (f : α → PMF β) (b : PMF β) (h : f a = b) :
    b = (PMF.pure a).bind f := by
  rw [PMF.pure_bind, h]

section RunEq

variable (ρ : ParamVal) (K : KeyedGame Imp.Q Imp.A) (k : K.Key) (r : S.Car c.t)

/-- The test game of the draw. -/
noncomputable abbrev collG : KeyedGame (Val S) Bool :=
  collReal (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S)

/-- **Equal runs against the test game at the drawn value.** From a memory holding `r` at `r[]`,
the run of `pL` against `K` at `k`, with `r` erased from the final memory, is the run of `pR` from
the memory without `r` against the sum of `K` with the test game at the key `(k, r)`. -/
def RunEqR {α : Type} (pL : Prog S Imp α) (pR : Prog S (Imp.sum (collImp S)) α) : Prop :=
  ∀ (mL : Mem S) (e : List (S.EvName × List (Val S))) (σ : K.State),
    mL.arr c.r [] = some ⟨c.t, r⟩ →
    (OracleAdv.run (K.oracle k) (Prog.run (memH ρ) pL (mL, e)) σ).map
        (fun x => ((x.1.1, x.1.2.1.erase [c.r], x.1.2.2), (x.2, ()))) =
      OracleAdv.run ((K.sum (collG c)).oracle (k, r)) (Prog.run (memH ρ) pR (mL.erase [c.r], e))
        (σ, ())

variable {ρ K k r} {α : Type}

theorem runEqR_pure (a : α) : RunEqR c ρ K k r (.pure a) (.pure a) := fun mL e σ _ => by
  change (PMF.pure _).map _ = PMF.pure _
  exact (pmf_pure_eq_map _ _ _ rfl).symm

theorem runEqR_read {msL : List (Exp S)} {msR : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S Imp α} {kR : List (Val S) → Prog S (Imp.sum (collImp S)) α}
    (hv : ∀ mL : Mem S,
      Exp.evalList ((mL.erase [c.r]).env ι) msR = Exp.evalList (mL.env ι) msL)
    (H : ∀ vs, RunEqR c ρ K k r (kL vs) (kR vs)) :
    RunEqR c ρ K k r (.liftBind (CvOp.read msL ι) kL) (.liftBind (CvOp.read msR ι) kR) :=
  fun mL e σ hr => by
    change (OracleAdv.run _ (Prog.run (memH ρ) (kL (Exp.evalList (mL.env ι) msL)) (mL, e))
        σ).map _ =
      OracleAdv.run _ (Prog.run (memH ρ) (kR (Exp.evalList ((mL.erase [c.r]).env ι) msR))
        (mL.erase [c.r], e)) (σ, ())
    rw [hv mL]
    exact H _ mL e σ hr

theorem runEqR_write {ĩ : List ℕ} {bs : List (Var × Val S)} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collImp S)) α} (hb : ∀ b ∈ bs, b.1 ≠ c.r)
    (H : RunEqR c ρ K k r (kL ()) (kR ())) :
    RunEqR c ρ K k r (.liftBind (CvOp.write ĩ bs) kL) (.liftBind (CvOp.write ĩ bs) kR) :=
  fun mL e σ hr => by
    change (OracleAdv.run _ (Prog.run (memH ρ) (kL ()) (mL.write ĩ bs, e)) σ).map _ =
      OracleAdv.run _ (Prog.run (memH ρ) (kR ()) ((mL.erase [c.r]).write ĩ bs, e)) (σ, ())
    have hrb : c.r ∉ bs.map Prod.fst := fun h => by
      obtain ⟨b, hb', he⟩ := List.mem_map.1 h
      exact hb b hb' he
    rw [← Mem.erase_write [c.r] ĩ bs mL (by simpa using hb)]
    exact H _ e σ (by rw [Mem.write_arr_eq_of_not_mem ĩ c.r bs mL hrb]; exact hr)

theorem runEqR_setCell {cl : CellId} {v : Val S} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collImp S)) α} (H : RunEqR c ρ K k r (kL ()) (kR ())) :
    RunEqR c ρ K k r (.liftBind (CvOp.setCell cl v) kL) (.liftBind (CvOp.setCell cl v) kR) :=
  fun mL e σ hr => H ({ mL with cell := Function.update mL.cell cl v }) e σ hr

theorem runEqR_event {ev : S.EvName} {vs : List (Val S)} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collImp S)) α} (H : RunEqR c ρ K k r (kL ()) (kR ())) :
    RunEqR c ρ K k r (.liftBind (CvOp.event ev vs) kL) (.liftBind (CvOp.event ev vs) kR) :=
  fun mL e σ hr => H mL (e ++ [(ev, vs)]) σ hr

theorem runEqR_insert {t : S.TblName} {vs : List (Val S)} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collImp S)) α} (H : RunEqR c ρ K k r (kL ()) (kR ())) :
    RunEqR c ρ K k r (.liftBind (CvOp.insert t vs) kL) (.liftBind (CvOp.insert t vs) kR) :=
  fun mL e σ hr => H ({ mL with tbl := Function.update mL.tbl t (mL.tbl t ++ [vs]) }) e σ hr

theorem runEqR_matchPat {p : Pat S} {v : Val S} {ι : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S Imp α}
    {kR : Option (List (Var × Val S)) → Prog S (Imp.sum (collImp S)) α}
    (hp : ∀ mL : Mem S, Pat.matchIn ((mL.erase [c.r]).env ι) p v = Pat.matchIn (mL.env ι) p v)
    (H : ∀ o, (∀ bs, o = some bs → bs.map Prod.fst = p.vars) → RunEqR c ρ K k r (kL o) (kR o)) :
    RunEqR c ρ K k r (.liftBind (CvOp.matchPat p v ι) kL) (.liftBind (CvOp.matchPat p v ι) kR) :=
  fun mL e σ hr => by
    change (OracleAdv.run _ (Prog.run (memH ρ) (kL (Pat.matchIn (mL.env ι) p v)) (mL, e)) σ).map _ =
      OracleAdv.run _ (Prog.run (memH ρ) (kR (Pat.matchIn ((mL.erase [c.r]).env ι) p v))
        (mL.erase [c.r], e)) (σ, ())
    rw [hp mL]
    exact H _ (fun bs h => Pat.matchIn_vars _ p v bs h) mL e σ hr

theorem runEqR_sample {t : S.Ty} {kL : S.Car t → Prog S Imp α}
    {kR : S.Car t → Prog S (Imp.sum (collImp S)) α} (H : ∀ v, RunEqR c ρ K k r (kL v) (kR v)) :
    RunEqR c ρ K k r (.liftBind (CvOp.sample t) kL) (.liftBind (CvOp.sample t) kR) :=
  fun mL e σ hr => by
    change ((S.dist t).bind fun v => OracleAdv.run _ (Prog.run (memH ρ) (kL v) (mL, e)) σ).map _ =
      (S.dist t).bind fun v => OracleAdv.run _ (Prog.run (memH ρ) (kR v) (mL.erase [c.r], e))
        (σ, ())
    rw [PMF.map_bind]
    exact congrArg _ (funext fun v => H v mL e σ hr)

theorem runEqR_find {q : FindQ S} {ι : IdxEnv} {kL : Option (ℕ × List ℕ) → Prog S Imp α}
    {kR : Option (ℕ × List ℕ) → Prog S (Imp.sum (collImp S)) α}
    (hq : ∀ mL : Mem S, q.dist ρ (mL.erase [c.r]) ι = q.dist ρ mL ι)
    (H : ∀ o, RunEqR c ρ K k r (kL o) (kR o)) :
    RunEqR c ρ K k r (.liftBind (CvOp.find q ι) kL) (.liftBind (CvOp.find q ι) kR) :=
  fun mL e σ hr => by
    change ((q.dist ρ mL ι).bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kL o) (mL, e)) σ).map _ =
      (q.dist ρ (mL.erase [c.r]) ι).bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR o) (mL.erase [c.r], e)) (σ, ())
    rw [hq mL, PMF.map_bind]
    exact congrArg _ (funext fun o => H o mL e σ hr)

theorem runEqR_get {t : S.TblName} {ps : List (Pat S)} {cnd : Exp S} {ι : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S Imp α}
    {kR : Option (List (Var × Val S)) → Prog S (Imp.sum (collImp S)) α}
    (hq : ∀ mL : Mem S, getDist (mL.erase [c.r]) ι t ps cnd = getDist mL ι t ps cnd)
    (H : ∀ o, (∀ bs, o = some bs → bs.map Prod.fst = Pat.varsList ps) →
      RunEqR c ρ K k r (kL o) (kR o)) :
    RunEqR c ρ K k r (.liftBind (CvOp.get t ps cnd ι) kL) (.liftBind (CvOp.get t ps cnd ι) kR) :=
  fun mL e σ hr => by
    change ((getDist mL ι t ps cnd).bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kL o) (mL, e)) σ).map _ =
      (getDist (mL.erase [c.r]) ι t ps cnd).bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR o) (mL.erase [c.r], e)) (σ, ())
    rw [hq mL, PMF.map_bind]
    refine pmf_bind_congr_on_support _ fun o ho => H o (fun bs h => ?_) mL e σ hr
    subst h
    obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
    exact Pat.matchList_vars _ ps ent bs hm

/-- A call of an import of `K` is answered by `K` on both sides. -/
theorem runEqR_call {q : Imp.Op} {vs : List (Val S)} {kL : List (Val S) → Prog S Imp α}
    {kR : List (Val S) → Prog S (Imp.sum (collImp S)) α}
    (H : ∀ a, RunEqR c ρ K k r (kL (Imp.answer q a)) (kR (Imp.answer q a))) :
    RunEqR c ρ K k r (.liftBind (CvOp.call q vs) kL)
      (.liftBind (CvOp.call (Imp := Imp.sum (collImp S)) (.inl q) vs) kR) :=
  fun mL e σ hr => by
    change ((K.oracle k σ (Imp.query q vs)).bind fun x =>
        OracleAdv.run _ (Prog.run (memH ρ) (kL (Imp.answer q x.1)) (mL, e)) x.2).map _ =
      ((K.oracle k σ (Imp.query q vs)).map fun x => (Sum.inl x.1, (x.2, ()))).bind fun x =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR ((Imp.sum (collImp S)).answer (.inl q) x.1))
          (mL.erase [c.r], e)) x.2
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun x => H x.1 mL e x.2 hr)

/-- **The test against the drawn value.** The test `x <- eq(r[], M)` of `P`, from a memory
holding `r`, writes what the call of the test of the context answers at the key `r`. -/
theorem runEqR_test {x : Var} {M : Exp S} {ι : IdxEnv} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collImp S)) α} (hx : x ≠ c.r)
    (hM : ∀ mL : Mem S, Exp.evalList ((mL.erase [c.r]).env ι) [M] = Exp.evalList (mL.env ι) [M])
    (H : RunEqR c ρ K k r (kL ()) (kR ())) :
    RunEqR c ρ K k r
      (.liftBind (CvOp.read [.app c.eqF [.var c.r [], M]] ι) fun vs =>
        .liftBind (CvOp.write ι.vals [(x, vs.headD S.dfltVal)]) kL)
      (.liftBind (CvOp.read [M] ι) fun vs =>
        .liftBind (CvOp.call (Imp := Imp.sum (collImp S)) (.inr ()) vs) fun rs =>
          .liftBind (CvOp.write ι.vals ([x].zip rs)) kR) :=
  fun mL e σ hr => by
    have hv : (Exp.evalList (mL.env ι) [.app c.eqF [.var c.r [], M]]).headD S.dfltVal =
        S.boolVal (decide ((⟨c.t, r⟩ : Val S) = M.eval (mL.env ι))) := by
      simp only [Exp.evalList, Exp.eval, List.headD_cons]
      rw [← c.eq_interp]
      congr 2
      change (mL.arr c.r ([].map S.valIdx)).getD S.dfltVal = _
      rw [List.map_nil, hr, Option.getD_some]
    have hw : RunEqR c ρ K k r (.liftBind (CvOp.write ι.vals
        [(x, S.boolVal (decide ((⟨c.t, r⟩ : Val S) = M.eval (mL.env ι))))]) kL)
        (.liftBind (CvOp.write ι.vals
          [(x, S.boolVal (decide ((⟨c.t, r⟩ : Val S) = M.eval (mL.env ι))))]) kR) :=
      runEqR_write c (by simpa using hx) H
    have hL := hw mL e σ hr
    refine Eq.trans ?_ (hL.trans ?_)
    · change (OracleAdv.run _ (Prog.run (memH ρ) (kL ()) (mL.write ι.vals
        [(x, (Exp.evalList (mL.env ι) [.app c.eqF [.var c.r [], M]]).headD S.dfltVal)], e))
        σ).map _ = _
      rw [hv]
      rfl
    · change _ = (((collG c).oracle r () ((Exp.evalList ((mL.erase [c.r]).env ι) [M]).headD
          S.dfltVal)).map fun y => (Sum.inr y.1, (σ, y.2))).bind fun y =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR ()) ((mL.erase [c.r]).write ι.vals
          ([x].zip ((Imp.sum (collImp S)).answer (.inr ()) y.1)), e)) y.2
      rw [hM mL]
      change _ = ((PMF.pure (decide ((⟨c.t, r⟩ : Val S) = M.eval (mL.env ι)), ())).map
        fun y => (Sum.inr y.1, (σ, y.2))).bind _
      rw [PMF.pure_map]
      exact pmf_eq_pure_bind _ _ _ rfl

end RunEq

/-! ## Runs of bodies -/

section RunEqBody

variable {ρ : ParamVal} {K : KeyedGame Imp.Q Imp.A} {k : K.Key} {r : S.Car c.t}

/-- A term without `r` has the same value at a memory and at the memory without `r`. -/
theorem evalList_erase_r (ι : IdxEnv) (ms : List (Exp S)) (h : Exp.occursList c.r ms = false)
    (mL : Mem S) : Exp.evalList ((mL.erase [c.r]).env ι) ms = Exp.evalList (mL.env ι) ms :=
  Exp.evalList_congr (e := (mL.erase [c.r]).env ι) (e' := mL.env ι) rfl rfl ms fun y hy =>
    Mem.env_congr ι (Mem.erase_arr_of_not_mem _ _ _ (by
    simp only [List.mem_singleton]
    rintro rfl
    rw [h] at hy
    cases hy))

/-- `evalList_erase_r` on one term. -/
theorem evalList_erase_r₁ (ι : IdxEnv) (m : Exp S) (h : m.occurs c.r = false) (mL : Mem S) :
    Exp.evalList ((mL.erase [c.r]).env ι) [m] = Exp.evalList (mL.env ι) [m] :=
  evalList_erase_r c ι [m] (by simp [Exp.occursList, h]) mL

/-- The conditions of the branches of a `find` passing the side condition do not read `r`, and
`r` is not an index variable of them. -/
theorem Branches.collOk_query : ∀ bs : Branches S Imp, Branches.collOk c bs = true →
    ∀ br ∈ bs.query,
      (∀ y, (br.2.1.any (fun d => d.1 == y || Exp.occursList y d.2) || br.2.2.occurs y) = true →
        y ≠ c.r) ∧ ∀ u ∈ br.1, u.1 ≠ c.r
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd b kb rest, hok, br, hbr => by
    simp only [Branches.collOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · grind
    · exact Branches.collOk_query rest hok.2 br hbr

/-- The index variables of a branch of a `find` passing the side condition are not `r`. -/
theorem Branches.collOk_vars (bs : Branches S Imp) (hok : Branches.collOk c bs = true) (j : ℕ)
    (u : Var × ParamId) (hu : u ∈ bs.vars j) : u.1 ≠ c.r := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    simp only [hq, Option.map_some, Option.getD_some] at hu
    exact (Branches.collOk_query c bs hok br (List.mem_of_getElem? hq)).2 u hu

mutual

/-- **The runs of a body passing the side condition** from a memory holding `r` are the runs of
its context from the memory without `r` against the test game at `r`. -/
theorem Body.runEqR_unCollOver (ι : IdxEnv) : ∀ b : Body S Imp, Body.collOk c b = true →
    RunEqR c ρ K k r (b.lower ρ ι) ((Body.unCollOver c b).lower ρ ι)
  | .ret ms n, hok => by
    simp only [Body.collOk, Bool.not_eq_true'] at hok
    simp only [Body.unCollOver, Body.lower]
    exact runEqR_read c (evalList_erase_r c ι ms hok) fun _ => runEqR_pure c _
  | .yield, _ => runEqR_pure c _
  | .abort _, _ => by
    simp only [Body.unCollOver, Body.lower]
    exact runEqR_event c (runEqR_pure c _)
  | .sample y t kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    simp only [Body.unCollOver, Body.lower]
    exact runEqR_sample c fun _ => runEqR_write c (by simpa using hok.1)
      (Body.runEqR_unCollOver ι kb hok.2)
  | .assign y m kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hy, hm⟩, hk⟩ := hok
    rcases hca : collArg? c m with _ | a
    · simp only [hca, Bool.not_eq_true'] at hm
      simp only [Body.unCollOver, hca, Body.lower]
      exact runEqR_read c (evalList_erase_r₁ c ι m hm) fun _ =>
        runEqR_write c (by simpa using hy) (Body.runEqR_unCollOver ι kb hk)
    · simp only [hca, Bool.not_eq_true'] at hm
      have hme := eq_of_collArg c hca
      subst hme
      simp only [Body.unCollOver, hca, Body.lower]
      exact runEqR_test c (kL := fun _ => kb.lower ρ ι)
        (kR := fun _ => (Body.unCollOver c kb).lower ρ ι) hy (evalList_erase_r₁ c ι a hm)
        (Body.runEqR_unCollOver ι kb hk)
  | .letPat p m k₁ k₂, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    simp only [Body.unCollOver, Body.lower]
    refine runEqR_read c (evalList_erase_r₁ c ι m hm) fun _ => runEqR_matchPat c
      (fun mL => Pat.matchIn_congr (e := (mL.erase [c.r]).env ι) (e' := mL.env ι) rfl rfl p _
        fun y hy => Mem.env_congr ι
        (Mem.erase_arr_of_not_mem _ _ _ (by
          simp only [List.mem_singleton]
          rintro rfl
          rw [hpo] at hy
          cases hy))) fun o ho => ?_
    cases o with
    | some bs =>
      refine runEqR_write c (fun b hb he => ?_) (Body.runEqR_unCollOver ι k₁ hk₁)
      have hbp : b.1 ∈ p.vars := ho bs rfl ▸ List.mem_map_of_mem hb
      rw [he] at hbp
      simp [hbp] at hpv
    | none => exact Body.runEqR_unCollOver ι k₂ hk₂
  | .setCell cl m kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.unCollOver, Body.lower]
    exact runEqR_read c (evalList_erase_r₁ c ι m hok.1) fun _ =>
      runEqR_setCell c (Body.runEqR_unCollOver ι kb hok.2)
  | .ite cnd k₁ k₂, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.unCollOver, Body.lower]
    refine runEqR_read c (evalList_erase_r₁ c ι cnd hok.1.1) fun vs => ?_
    split
    · exact Body.runEqR_unCollOver ι k₁ hok.1.2
    · exact Body.runEqR_unCollOver ι k₂ hok.2
  | .find bs kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true] at hok
    have hq := Branches.collOk_query c bs hok.1
    simp only [Body.unCollOver, Body.lower]
    rw [Branches.query_unCollOver]
    refine runEqR_find c (fun mL => FindQ.dist_congr (Mem.erase_agree [c.r] mL) ρ bs.query ι
      fun br hbr y hy => by simpa using (hq br hbr).1 y hy) fun o => ?_
    cases o with
    | none => exact Body.runEqR_unCollOver ι kb hok.2
    | some jv =>
      have hv : (Branches.unCollOver c bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_unCollOver]
      dsimp only
      rw [hv]
      refine runEqR_write c (fun b hb => ?_) (Branches.runEqR_unCollOver ι bs jv.1 hok.1)
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact Branches.collOk_vars c bs hok.1 _ u hu
  | .event e ms kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.unCollOver, Body.lower]
    exact runEqR_read c (evalList_erase_r c ι ms hok.1) fun _ =>
      runEqR_event c (Body.runEqR_unCollOver ι kb hok.2)
  | .insert t ms kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.unCollOver, Body.lower]
    exact runEqR_read c (evalList_erase_r c ι ms hok.1) fun _ =>
      runEqR_insert c (Body.runEqR_unCollOver ι kb hok.2)
  | .get t ps cnd k₁ k₂, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hok
    simp only [Body.unCollOver, Body.lower]
    refine runEqR_get c (fun mL => getDist_congr (Mem.erase_agree [c.r] mL) ι t ps cnd
      fun y hy => ?_) fun o ho => ?_
    · simp only [List.mem_singleton]
      rintro rfl
      simp only [hco, Bool.or_false, List.any_eq_true] at hy
      obtain ⟨p, hp, hpy⟩ := hy
      exact hpo p hp hpy
    · cases o with
      | some bs =>
        refine runEqR_write c (fun b hb he => ?_) (Body.runEqR_unCollOver ι k₁ hk₁)
        have hbp : b.1 ∈ Pat.varsList ps := ho bs rfl ▸ List.mem_map_of_mem hb
        rw [he] at hbp
        simp [hbp] at hpv
      | none => exact Body.runEqR_unCollOver ι k₂ hk₂
  | .call xs q ms kb, hok => by
    simp only [Body.collOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hxs, hms⟩, hk⟩ := hok
    simp only [Body.unCollOver, Body.lower]
    refine runEqR_read c (evalList_erase_r c ι ms hms) fun _ => runEqR_call c fun _ =>
      runEqR_write c (fun b hb he => ?_) (Body.runEqR_unCollOver ι kb hk)
    have hbx := (List.of_mem_zip hb).1
    rw [he] at hbx
    simp [hbx] at hxs
  | .hybrid i n b₁ b₀, hok => by
    simp only [Body.collOk, Bool.and_eq_true] at hok
    simp only [Body.unCollOver, Body.lower]
    split
    · exact Body.runEqR_unCollOver ι b₁ hok.1
    · exact Body.runEqR_unCollOver ι b₀ hok.2

/-- `Body.runEqR_unCollOver` on the branches of a `find`. -/
theorem Branches.runEqR_unCollOver (ι : IdxEnv) : ∀ (bs : Branches S Imp) (j : ℕ),
    Branches.collOk c bs = true →
    RunEqR c ρ K k r (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.unCollOver c bs) j)
  | .nil, _, _ => runEqR_pure c _
  | .cons _ _ _ kb _, 0, hok => by
    simp only [Branches.collOk, Bool.and_eq_true] at hok
    exact Body.runEqR_unCollOver ι kb hok.1.2
  | .cons _ _ _ _ rest, j + 1, hok => by
    simp only [Branches.collOk, Bool.and_eq_true] at hok
    exact Branches.runEqR_unCollOver ι rest j hok.2

end

end RunEqBody

/-! ## Keyed activations -/

/-- Two images of a distribution and three images agree when the composites agree. -/
theorem pmf_map2_eq_map3 {α β γ β' γ' : Type} (p : PMF α) (f : α → β) (g : β → γ) (f' : α → β')
    (g' : β' → γ') (h' : γ' → γ) (H : ∀ a, g (f a) = h' (g' (f' a))) :
    (p.map f).map g = ((p.map f').map g').map h' := by
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1
  funext a
  exact H a

/-- A bind with point masses is an image. -/
theorem pmf_bind_pure_eq_map {α β : Type} (p : PMF α) (f : α → β) :
    (p.bind fun a => PMF.pure (f a)) = p.map f :=
  PMF.bind_pure_comp f p

/-- The side condition of the keyed step on a declaration: the body passes `Body.collOk`, defines no
`r`, and no argument is `r`. -/
def collDeclOk (xs : List (Var × S.Ty)) (b : Body S Imp) (_ : List (Exp S)) : Bool :=
  Body.collOk c b && !b.defs.contains c.r && !xs.any (·.1 == c.r)

section KeyedAct

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- The context erases `r` with the draws of the first activation of the package. -/
theorem erase_collCtxOver_init (P : Pkg S Imp I) {tl : List (Var × S.Ty)}
    (hinit : P.init = (c.r, c.t) :: tl) (m : Mem S) :
    (m.erase [c.r]).erase ((collCtxOver c P).init.map Prod.fst) =
      m.erase (P.init.map Prod.fst) := by
  rw [Mem.erase_erase]
  simp [collCtxOver, hinit]

/-- The instance of a package passing the side condition of the keyed step. -/
theorem collDeclOk_inst? (P : Pkg S Imp I) (hall : P.allDecl (collDeclOk c) = true)
    {av : AvailMap} {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (hi : P.inst? ρ av o ĩ = some (ι, xs, b)) :
    Body.collOk c b = true ∧ c.r ∉ b.defs ∧ ∀ x ∈ xs, x.1 ≠ c.r := by
  obtain ⟨g, hd⟩ := Pkg.allDecl_inst? ρ _ P hall hi
  simp only [collDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at hd
  exact ⟨hd.1.1, by simpa using hd.1.2, hd.2⟩

/-- **Coupled activations of the keyed step, once started.** From a memory holding `r`, the
activation of `P` over `K` at `k`, with `r` erased, is the activation of the context over the sum of
`K` with the test game at the key `(k, r)` from the memory without `r`. -/
theorem actDistK_collReal_started (P : Pkg S Imp I) (hall : P.allDecl (collDeclOk c) = true)
    {tl : List (Var × S.Ty)} (hinit : P.init = (c.r, c.t) :: tl) (k : K.Key) (r : S.Car c.t)
    (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I) (hs : s.started = true)
    (hr : m.arr c.r [] = some ⟨c.t, r⟩) :
    (P.actDistK ρ enc K k s m σ a).map
        (fun q => ((q.1.1, q.1.2.1.erase [c.r], (q.1.2.2, ())), q.2)) =
      (collCtxOver c P).actDistK ρ enc (K.sum (collG c)) (k, r) s (m.erase [c.r]) (σ, ()) a := by
  unfold Pkg.actDistK
  rw [Pkg.inst?_collCtxOver, Pkg.guard?_collCtxOver, erase_collCtxOver_init c P hinit]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp only [hsu, ↓reduceIte]
    exact (pmf_pure_eq_map _ _ _ rfl).symm
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · exact (pmf_pure_eq_map _ _ _ rfl).symm
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · exact (pmf_pure_eq_map _ _ _ rfl).symm
  simp only [Option.map_some]
  split_ifs with hok
  · obtain ⟨hb, -, hxs⟩ := collDeclOk_inst? c ρ P hall hi
    have hrun := (runEqR_write c (ĩ := ι.vals) (bs := (xs.map Prod.fst).zip (enc.arg a.1 a.2.2))
      (kL := fun _ => b.lower ρ ι) (kR := fun _ => (Body.unCollOver c b).lower ρ ι)
      (fun bv hbv he => by
        obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
        exact hxs xt hxt (hxe.trans he))
      (Body.runEqR_unCollOver c (ρ := ρ) (K := K) (k := k) (r := r) ι b hb)) m [] σ hr
    have e₁ : P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b =
        .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
          fun _ => b.lower ρ ι := by
      rw [Pkg.callProg, hs]
      rfl
    have e₂ : (collCtxOver c P).callProg ρ s.started ι xs (enc.arg a.1 a.2.2)
        (Body.unCollOver c b) =
        .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
          fun _ => (Body.unCollOver c b).lower ρ ι := by
      rw [Pkg.callProg, hs]
      rfl
    rw [e₁, e₂]
    refine Eq.trans ?_ (congrArg (PMF.map fun x : (Out S × HSt S) × (K.sum (collG c)).State =>
      ((s.after a ι (CvRet.map (enc.res a.1) x.1.1.1) x.1.1.2, x.1.2.1, x.2),
        enc.outMsg a x.1.1 x.1.2.2)) hrun)
    exact pmf_map_map_congr _ _ _ _ _ fun _ => rfl
  · exact (pmf_pure_eq_map _ _ _ rfl).symm

/-! ## The delayed draw of `r` -/

open Classical in
/-- The drawn value held at `r[]` in a memory, a value of the support of the draw otherwise. -/
noncomputable def rOf (m : Mem S) : S.Car c.t :=
  if h : ∃ v, m.arr c.r [] = some ⟨c.t, v⟩ then h.choose else (S.dist c.t).support_nonempty.some

theorem rOf_eq {m : Mem S} {v : S.Car c.t} (h : m.arr c.r [] = some ⟨c.t, v⟩) : rOf c m = v := by
  have he : ∃ v, m.arr c.r [] = some ⟨c.t, v⟩ := ⟨v, h⟩
  rw [rOf, dite_eq_left_of_eq_true (eq_true he)]
  have h' : (some ⟨c.t, he.choose⟩ : Option (Val S)) = some ⟨c.t, v⟩ :=
    he.choose_spec.symm.trans h
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj h')).2

/-- The state of the context of a state of the package: `r` erased, and the trivial state of the
test game. -/
def projR (y : TreeSt I × Mem S × K.State) : TreeSt I × Mem S × (K.sum (collG c)).State :=
  (y.1, y.2.1.erase [c.r], (y.2.2, ()))

/-- **The conditional distribution of `r`** given a state of the package: the value held once
started, a fresh draw before. -/
noncomputable def condR (y : TreeSt I × Mem S × K.State) :
    PMF (S.Car c.t × (TreeSt I × Mem S × (K.sum (collG c)).State)) :=
  if y.1.started then PMF.pure (rOf c y.2.1, projR c K y)
  else (S.dist c.t).map fun v => (v, projR c K y)

/-- **The support of a started activation of a package passing the side condition**: started,
with the array of `r` kept. -/
theorem actDistK_support_started (P : Pkg S Imp I) (hall : P.allDecl (collDeclOk c) = true)
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I) (hs : s.started = true)
    (q : (TreeSt I × Mem S × K.State) × CvOut I) (hq : q ∈ (P.actDistK ρ enc K k s m σ a).support) :
    q.1.1.started = true ∧ q.1.2.1.arr c.r = m.arr c.r := by
  unfold Pkg.actDistK at hq
  split_ifs at hq with hsu
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨hs, rfl⟩
  split at hq
  · rename_i ι xs b ιg g hi _
    split_ifs at hq with hok
    · rw [PMF.support_map] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      refine ⟨rfl, ?_⟩
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      obtain ⟨-, hdefs, hxs⟩ := collDeclOk_inst? c ρ P hall hi
      have e₁ : P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b =
          .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
            fun _ => b.lower ρ ι := by
        rw [Pkg.callProg, hs]
        rfl
      rw [e₁] at hr
      refine Prog.run_arr_noWr ρ c.r (.liftBind (CvOp.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))) fun _ => b.lower ρ ι) (m, [])
        ⟨fun bv hbv he => ?_, fun r _ => ?_⟩ hr
      · obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
        exact hxs xt hxt (hxe.trans he)
      · refine Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
          (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)
        cases op
        case write w bs => exact fun bv hbv e => hdefs (e ▸ hw.2 bv hbv)
        all_goals trivial
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨hs, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨hs, rfl⟩

/-- **The step of the delayed draw, once started.** -/
theorem step_collReal_started (P : Pkg S Imp I) (hall : P.allDecl (collDeclOk c) = true)
    {tl : List (Var × S.Ty)} (hinit : P.init = (c.r, c.t) :: tl) (k : K.Key) (s : TreeSt I)
    (m : Mem S) (σ : K.State) (a : CvCall I) (hs : s.started = true) {v : S.Car c.t}
    (hv : m.arr c.r [] = some ⟨c.t, v⟩) :
    (P.actDistK ρ enc K k s m σ a).bind (fun q => (condR c K q.1).map fun kt => (kt, q.2)) =
      (condR c K (s, m, σ)).bind fun kt =>
        ((collCtxOver c P).actDistK ρ enc (K.sum (collG c)) (k, kt.1) kt.2.1 kt.2.2.1 kt.2.2.2
          a).map fun p => ((kt.1, p.1), p.2) := by
  have hc : condR c K (s, m, σ) = PMF.pure (v, projR c K (s, m, σ)) := by
    simp only [condR, hs, ↓reduceIte, rOf_eq c hv]
  rw [hc, PMF.pure_bind]
  rw [pmf_bind_congr_on_support _ (g := fun q => PMF.pure ((v, projR c K q.1), q.2)) fun q hq => by
    obtain ⟨hst, harr⟩ := actDistK_support_started c ρ enc K P hall k s m σ a hs q hq
    have hv' : q.1.2.1.arr c.r [] = some ⟨c.t, v⟩ := by rw [harr]; exact hv
    simp only [condR, hst, ↓reduceIte, rOf_eq c hv']
    exact (PMF.pure_map _ _).trans rfl]
  refine (pmf_bind_pure_eq_map _ _).trans (Eq.trans ?_ (congrArg (PMF.map fun p =>
    ((v, p.1), p.2)) (actDistK_collReal_started c ρ enc K P hall hinit k v s m σ a hs hv)))
  exact pmf_map_eq_map_map _ _ _ _ fun _ => rfl

/-- The draws of the first activation other than `r`, followed by programs with equal runs, have
equal runs. -/
theorem runEqR_initFold {k : K.Key} {v : S.Car c.t} {α : Type} {fL : Unit → Prog S Imp α}
    {fR : Unit → Prog S (Imp.sum (collImp S)) α} (H : RunEqR c ρ K k v (fL ()) (fR ())) :
    ∀ l : List (Var × S.Ty), (∀ xt ∈ l, xt.1 ≠ c.r) →
      RunEqR c ρ K k v (PFunctor.FreeM.bind (initFold l (.pure ())) fL)
        (PFunctor.FreeM.bind (initFold l (.pure ())) fR)
  | [], _ => H
  | xt :: l, hl => runEqR_sample c fun _ => runEqR_write c (by simpa using hl xt (by simp))
      (runEqR_initFold H l fun xt' h' => hl xt' (by simp [h']))

/-- **The step of the delayed draw, before the first activation.** The first activation of `P`
draws `r`; the context has it as the key of the test game. -/
theorem step_collReal_unstarted (P : Pkg S Imp I) (hall : P.allDecl (collDeclOk c) = true)
    {tl : List (Var × S.Ty)} (hinit : P.init = (c.r, c.t) :: tl) (hnd : ∀ xt ∈ tl, xt.1 ≠ c.r)
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hs : s.started = false) :
    (P.actDistK ρ enc K k s m σ a).bind (fun q => (condR c K q.1).map fun kt => (kt, q.2)) =
      (condR c K (s, m, σ)).bind fun kt =>
        ((collCtxOver c P).actDistK ρ enc (K.sum (collG c)) (k, kt.1) kt.2.1 kt.2.2.1 kt.2.2.2
          a).map fun p => ((kt.1, p.1), p.2) := by
  have hc : condR c K (s, m, σ) = (S.dist c.t).map fun v => (v, projR c K (s, m, σ)) := by
    simp only [condR, hs, Bool.false_eq_true, ↓reduceIte]
  have hrefuse : ∀ out₀ : CvOut I,
      (PMF.pure ((s, m, σ), out₀)).bind (fun q => (condR c K q.1).map fun kt => (kt, q.2)) =
        (S.dist c.t).bind fun v => (PMF.pure ((s, m.erase [c.r], ((σ, ()) :
          (K.sum (collG c)).State)), out₀)).map fun p => ((v, p.1), p.2) := by
    intro out₀
    rw [PMF.pure_bind]
    simp only [hc, PMF.map_comp]
    refine (pmf_bind_pure_eq_map _ _).symm.trans ?_
    congr 1
    funext v
    exact (pmf_pure_eq_map _ _ _ rfl)
  rw [hc, PMF.bind_map]
  unfold Pkg.actDistK
  simp only [Function.comp_def, projR]
  rw [Pkg.inst?_collCtxOver, Pkg.guard?_collCtxOver, erase_collCtxOver_init c P hinit]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp only [hsu, ↓reduceIte]
    exact hrefuse _
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · exact hrefuse _
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · exact hrefuse _
  simp only [Option.map_some]
  split_ifs with hok
  · obtain ⟨hb, hdefs, hxs⟩ := collDeclOk_inst? c ρ P hall hi
    have hargs : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg a.1 a.2.2), bv.1 ≠ c.r := fun bv hbv he => by
      obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
      exact hxs xt hxt (hxe.trans he)
    have e₁ : P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b =
        .liftBind (CvOp.sample c.t) fun v =>
          .liftBind (CvOp.write [] [(c.r, ⟨c.t, v⟩)]) fun _ =>
            PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
              .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
                fun _ => b.lower ρ ι := by
      rw [Pkg.callProg, hs]
      simp only [Bool.false_eq_true, ↓reduceIte, Pkg.initProg, hinit]
      rfl
    have e₂ : (collCtxOver c P).callProg ρ s.started ι xs (enc.arg a.1 a.2.2)
        (Body.unCollOver c b) =
        PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
          .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
            fun _ => (Body.unCollOver c b).lower ρ ι := by
      rw [Pkg.callProg, hs]
      simp only [Bool.false_eq_true, ↓reduceIte, Pkg.initProg, collCtxOver, hinit, List.tail_cons]
    rw [e₁, e₂]
    change ((PMF.map _ ((S.dist c.t).bind fun v => OracleAdv.run (K.oracle k)
        (Prog.run (memH ρ) (PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
          .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
            fun _ => b.lower ρ ι) (m.write [] [(c.r, ⟨c.t, v⟩)], [])) σ)).bind _) = _
    rw [PMF.map_bind, PMF.bind_bind]
    refine congrArg (PMF.bind (S.dist c.t)) (funext fun v => ?_)
    have hv : (m.write [] [(c.r, ⟨c.t, v⟩)]).arr c.r [] = some ⟨c.t, v⟩ := by
      simp [Mem.write]
    have hR := runEqR_initFold c ρ K (k := k) (v := v)
      (fL := fun _ => .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
        fun _ => b.lower ρ ι)
      (fR := fun _ => .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
        fun _ => (Body.unCollOver c b).lower ρ ι)
      (runEqR_write c hargs (Body.runEqR_unCollOver c ι b hb)) tl hnd
      (m.write [] [(c.r, ⟨c.t, v⟩)]) [] σ hv
    rw [Mem.erase_write_of_mem [c.r] [] [(c.r, ⟨c.t, v⟩)] m (by simp)] at hR
    rw [pmf_bind_congr_on_support _ (g := fun q => PMF.pure ((v, projR c K q.1), q.2))
      fun q hq => by
        rw [PMF.support_map] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
        have harr := Prog.run_arr_noWr ρ c.r (PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
            .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
              fun _ => b.lower ρ ι) _ (Prog.Safe.bind _ _ _ (mid := fun _ _ => True)
          (initFold_noWr ρ c.r tl _ fun h => by
            obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 h
            exact hnd xt hxt hxe)
          fun _ s' _ => ⟨fun bv hbv he => hargs bv hbv he, fun r _ => by
            refine Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
              (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)
            cases op
            case write w bs => exact fun bv hbv e => hdefs (e ▸ hw.2 bv hbv)
            all_goals trivial⟩) hr
        have hv' : x.1.2.1.arr c.r [] = some ⟨c.t, v⟩ := by rw [harr]; exact hv
        simp only [condR, rOf_eq c hv']
        exact (PMF.pure_map _ _).trans rfl]
    rw [pmf_bind_pure_eq_map]
    refine Eq.trans ?_ (congrArg (PMF.map fun p => ((v, p.1), p.2))
      (congrArg (PMF.map fun x : (Out S × HSt S) × (K.sum (collG c)).State =>
        ((s.after a ι (CvRet.map (enc.res a.1) x.1.1.1) x.1.1.2, x.1.2.1, x.2),
          enc.outMsg a x.1.1 x.1.2.2)) hR))
    exact pmf_map2_eq_map3 _ _ _ _ _ _ fun _ => rfl
  · exact hrefuse _

/-- The invariant of the delayed draw: once started, the memory holds a value of `r`. -/
def InvR (y : TreeSt I × Mem S × K.State) : Prop :=
  y.1.started = true → ∃ v, y.2.1.arr c.r [] = some ⟨c.t, v⟩

/-- **The activations keep the invariant of the delayed draw.** -/
theorem actDistK_invR (P : Pkg S Imp I) (hall : P.allDecl (collDeclOk c) = true)
    {tl : List (Var × S.Ty)} (hinit : P.init = (c.r, c.t) :: tl) (hnd : ∀ xt ∈ tl, xt.1 ≠ c.r)
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hinv : InvR c K (s, m, σ)) (q : (TreeSt I × Mem S × K.State) × CvOut I)
    (hq : q ∈ (P.actDistK ρ enc K k s m σ a).support) : InvR c K q.1 := by
  cases hs : s.started
  · intro hst
    unfold Pkg.actDistK at hq
    split_ifs at hq with hsu
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact absurd hst (by simp [hs])
    split at hq
    · rename_i ι xs b ιg g hi _
      split_ifs at hq with hok
      · rw [PMF.support_map] at hq
        obtain ⟨x, hx, rfl⟩ := hq
        obtain ⟨-, hdefs, hxs⟩ := collDeclOk_inst? c ρ P hall hi
        have e₁ : P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b =
            .liftBind (CvOp.sample c.t) fun v =>
              .liftBind (CvOp.write [] [(c.r, ⟨c.t, v⟩)]) fun _ =>
                PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
                  .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
                    fun _ => b.lower ρ ι := by
          rw [Pkg.callProg, hs]
          simp only [Bool.false_eq_true, ↓reduceIte, Pkg.initProg, hinit]
          rfl
        rw [e₁] at hx
        change x ∈ ((S.dist c.t).bind fun v => OracleAdv.run (K.oracle k)
          (Prog.run (memH ρ) (PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
            .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
              fun _ => b.lower ρ ι) (m.write [] [(c.r, ⟨c.t, v⟩)], [])) σ).support at hx
        rw [PMF.mem_support_bind_iff] at hx
        obtain ⟨v, -, hx⟩ := hx
        have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
        have harr := Prog.run_arr_noWr ρ c.r (PFunctor.FreeM.bind (initFold tl (.pure ())) fun _ =>
            .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
              fun _ => b.lower ρ ι) _ (Prog.Safe.bind _ _ _ (mid := fun _ _ => True)
          (initFold_noWr ρ c.r tl _ fun h => by
            obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 h
            exact hnd xt hxt hxe)
          fun _ s' _ => ⟨fun bv hbv he => by
            obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
            exact hxs xt hxt (hxe.trans he), fun r _ => by
            refine Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
              (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)
            cases op
            case write w bs => exact fun bv hbv e => hdefs (e ▸ hw.2 bv hbv)
            all_goals trivial⟩) hr
        exact ⟨v, by rw [harr]; simp [Mem.write]⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact absurd hst (by simp [hs])
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact absurd hst (by simp [hs])
  · obtain ⟨v, hv⟩ := hinv hs
    obtain ⟨-, harr⟩ := actDistK_support_started c ρ enc K P hall k s m σ a hs q hq
    exact fun _ => ⟨v, by rw [harr]; exact hv⟩

end KeyedAct

/-! ## The keyed step -/

/-- A draw followed by a family of draws is a draw of pairs. -/
theorem spcomp_bind_pair {α β γ : Type} (c₁ : SPComp α) (c₂ : SPComp β) (F : α → SPComp γ)
    (G : α × β → SPComp γ) (h : ∀ a, F a = SPComp.bind c₂ fun b => G (a, b)) :
    SPComp.bind c₁ F = SPComp.bind (SPComp.bind c₁ fun a => SPComp.bind c₂ fun b =>
      SPComp.pure (a, b)) G := by
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  exact congrArg (SPComp.bind c₁) (funext h)

section KeyedStep

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- **The keyed system of the activations** of a package over a keyed game of its imports. -/
noncomputable def Pkg.actKSys {Imp' : ImpSig S} (P : Pkg S Imp' I) (K' : KeyedGame Imp'.Q Imp'.A) :
    KeyedSys K'.Key (TreeSt I × Mem S × K'.State) (CvCall I) (CvOut I) where
  init := (P.treeInit, P.initMem, K'.init)
  step k y a := liftPMF (P.actDistK ρ enc K' k y.1 y.2.1 y.2.2 a)
  step₀ _ _ := SPComp.fail
  uses _ _ := true

/-- The keyed system of the activations of a package and the system of its tree realize each
other at distance `0`. -/
theorem Pkg.realizes_actKSys {Imp' : ImpSig S} (P : Pkg S Imp' I) (K' : KeyedGame Imp'.Q Imp'.A) :
    Realizes ((P.actKSys ρ enc K').lazy K'.keyDist) (P.treeSysOver ρ enc K') fun _ _ => 0 :=
  KeyedSys.realizes_lazy_of_stepMap _ _ K'.keyDist
    (fun y => (P.tree ρ enc (y.1, .idle), y.2.1, y.2.2)) rfl (fun _ _ => rfl)
    (fun _ _ => rfl) fun k y a => (spcomp_map_liftPMF _ _).trans
      (treeKSys_step_of_act (P.treeActK_idle ρ enc K' k y.1 y.2.1 y.2.2 a)).symm

variable (P : Pkg S Imp I)

/-- **The delayed draw of `r`.** The activations of `P` over `K` at `k` are a delayed draw of the
activations of its context over the sum of `K` with the test game, at the keys `(k, v)` for the
values `v` of `r`. -/
theorem delayedDraw_collReal (hall : P.allDecl (collDeclOk c) = true) {tl : List (Var × S.Ty)}
    (hinit : P.init = (c.r, c.t) :: tl) (hnd : ∀ xt ∈ tl, xt.1 ≠ c.r) (k : K.Key) :
    Sys.DelayedDraw ((P.actKSys ρ enc K).withKey k)
      (fun v => ((collCtxOver c P).actKSys ρ enc (K.sum (collG c))).withKey (k, v))
      (S.dist c.t) (InvR c K) fun y => ofPMF (condR c K y) where
  init_inv h := by cases h
  init := by
    have hi : condR c K ((P.actKSys ρ enc K).withKey k).init =
        (S.dist c.t).map fun v => (v, (((collCtxOver c P).actKSys ρ enc
          (K.sum (collG c))).withKey (k, v)).init) := by
      simp only [condR, KeyedSys.withKey, Pkg.actKSys, projR, Pkg.initMem_erase]
      rfl
    rw [hi]
    exact ofPMF_map_eq_bind_pure _ _
  mass _ := mass_ofPMF _
  pres s e hs q hq := actDistK_invR c ρ enc K P hall hinit hnd k s.1 s.2.1 s.2.2 e hs q
    (mem_support_of_isOutcome_liftPMF hq)
  step s e hs := by
    obtain ⟨s', m, σ⟩ := s
    have key := (show ((P.actDistK ρ enc K k s' m σ e).bind fun q =>
        (condR c K q.1).map fun kt => (kt, q.2)) =
        (condR c K (s', m, σ)).bind fun kt =>
          ((collCtxOver c P).actDistK ρ enc (K.sum (collG c)) (k, kt.1) kt.2.1 kt.2.2.1 kt.2.2.2
            e).map fun p => ((kt.1, p.1), p.2) by
      cases hst : s'.started
      · exact step_collReal_unstarted c ρ enc K P hall hinit hnd k s' m σ e hst
      · obtain ⟨v, hv⟩ := hs hst
        exact step_collReal_started c ρ enc K P hall hinit k s' m σ e hst hv)
    have e₁ : SPComp.bind (liftPMF (P.actDistK ρ enc K k s' m σ e)) (fun q =>
        SPComp.map (fun kt => (kt, q.2)) (sampleFrom (ofPMF (condR c K q.1)))) =
        liftPMF ((P.actDistK ρ enc K k s' m σ e).bind fun q =>
          (condR c K q.1).map fun kt => (kt, q.2)) := by
      rw [← liftPMF_bind_liftPMF]
      congr 1
      funext q
      rw [sampleFrom_ofPMF_eq_liftPMF, spcomp_map_liftPMF]
    have e₂ : SPComp.bind (sampleFrom (ofPMF (condR c K (s', m, σ)))) (fun kt =>
        SPComp.map (fun p => ((kt.1, p.1), p.2))
          (liftPMF ((collCtxOver c P).actDistK ρ enc (K.sum (collG c)) (k, kt.1) kt.2.1 kt.2.2.1
            kt.2.2.2 e))) =
        liftPMF ((condR c K (s', m, σ)).bind fun kt =>
          ((collCtxOver c P).actDistK ρ enc (K.sum (collG c)) (k, kt.1) kt.2.1 kt.2.2.1 kt.2.2.2
            e).map fun p => ((kt.1, p.1), p.2)) := by
      rw [sampleFrom_ofPMF_eq_liftPMF, ← liftPMF_bind_liftPMF]
      congr 1
      funext kt
      rw [spcomp_map_liftPMF]
    exact e₁.trans ((congrArg liftPMF key).trans e₂.symm)

/-- **The keyed step of collision elimination over imports.** A package drawing `r` first, which
reads `r` only in tests `eq(r[], M)`, over a keyed game `K` of its imports, and its context over the
sum of `K` with the test game of `r`, realize each other at distance `0`: the draw of `r` moves into
the key of the test game. -/
theorem Pkg.realizes_collCtxOver_real (hall : P.allDecl (collDeclOk c) = true)
    {tl : List (Var × S.Ty)} (hinit : P.init = (c.r, c.t) :: tl) (hnd : ∀ xt ∈ tl, xt.1 ≠ c.r) :
    Realizes (P.sysOver ρ enc K) ((collCtxOver c P).sysOver ρ enc (K.sum (collG c)))
      fun _ _ => 0 := by
  have hkey : sampleFrom (ofPMF (K.sum (collG c)).keyDist) =
      SPComp.bind (sampleFrom (ofPMF K.keyDist)) fun k =>
        SPComp.bind (sampleFrom (ofPMF (S.dist c.t))) fun v => SPComp.pure (k, v) := by
    change sampleFrom (ofPMF (K.keyDist.bind fun k => (S.dist c.t).map fun g => (k, g))) = _
    simp only [sampleFrom_ofPMF_eq_liftPMF, ← liftPMF_bind_liftPMF, ← liftPMF_bind_pure]
  have hv : ∀ ζ : Type, (view ((P.actKSys ρ enc K).lazy K.keyDist) :
      Strat ζ (CvCall I) (CvOut I) → SPComp ζ) =
      view (((collCtxOver c P).actKSys ρ enc (K.sum (collG c))).lazy
        (K.sum (collG c)).keyDist) := fun ζ => funext fun Z => by
    rw [KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [Pkg.actKSys] at h) Z,
      KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [Pkg.actKSys] at h) Z, hkey]
    exact spcomp_bind_pair _ _ _ _ fun k =>
      (delayedDraw_collReal c ρ enc K P hall hinit hnd k).view_eq Z
  have h₁ := P.realizes_treeSysOver ρ enc K
  have h₂ := Pkg.realizes_actKSys ρ enc P K
  have h₃ := Pkg.realizes_actKSys ρ enc (collCtxOver c P) (K.sum (collG c))
  have h₄ := (collCtxOver c P).realizes_treeSysOver ρ enc (K.sum (collG c))
  have h₅ : Realizes ((P.actKSys ρ enc K).lazy K.keyDist)
      (((collCtxOver c P).actKSys ρ enc (K.sum (collG c))).lazy (K.sum (collG c)).keyDist)
      fun _ _ => 0 := fun ζ => by
    rw [hv ζ]
    exact DistC.refl _
  intro ζ
  simpa using ((((h₁ ζ).triangle (h₂ ζ).symm).triangle (h₅ ζ)).triangle (h₃ ζ)).triangle
    (h₄ ζ).symm

end KeyedStep

/-! ## Collision elimination over imports -/

/-- **CryptoVerif's collision elimination over imports.** When the package draws `r` first and
nowhere else, reads it only in tests `eq(r[], M)` with `M` not reading it, and defines it nowhere,
the package with each test replaced by `false()` and the draw of `r` removed; `none` otherwise. -/
def simplifyCollOver (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.init.head? = some (c.r, c.t) && P.init.tail.all (·.1 != c.r) && P.allDecl (collDeclOk c)
  then some (collFalseOver c P) else none

section SimplifyCollOverSound

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- **Soundness of collision elimination over imports.** If the reduction of every environment
against the protocol of the context asks at most `m ζ Z` tests, a package over every keyed game
`K` of its imports realizes its collision elimination over `K` with bound `m ζ Z` times the
collision probability of the draw. -/
theorem simplifyColl_sound_over {P P' : Pkg S Imp I} (h : simplifyCollOver c P = some P')
    (m : (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℕ)
    (hm : ∀ ζ Z, (((collCtxOver c P).den ρ enc).prot.reduction Z).IsQueryBound (m ζ Z)) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun ζ Z => (m ζ Z : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S) := by
  unfold simplifyCollOver at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hhead, htl⟩, hall⟩ := hc
  obtain ⟨xt, tl, hinit⟩ : ∃ xt tl, P.init = xt :: tl := by
    cases hP : P.init with
    | nil => rw [hP] at hhead; cases hhead
    | cons xt tl => exact ⟨xt, tl, rfl⟩
  rw [hinit, List.head?_cons, Option.some.injEq] at hhead
  subst hhead
  rw [hinit, List.tail_cons] at htl
  have h₁ := Pkg.realizes_collCtxOver_real c ρ enc K P hall hinit htl
  have h₂ := Pkg.realizes_sysOver_sum_coll ρ enc (collCtxOver c P) K (S.dist c.t)
    (fun v => (⟨c.t, v⟩ : Val S)) m hm
  have h₃ := Pkg.realizes_collCtxOver_ideal c ρ enc K P
  intro ζ
  simpa using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ)

end SimplifyCollOverSound

end CatCrypt.GameLang

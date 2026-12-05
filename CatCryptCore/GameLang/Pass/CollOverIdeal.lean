/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollOver
public import CatCryptCore.GameLang.ITreeSemInline

/-!
# Collision elimination over imports: the keyless step of the failing test

The context `collCtxOver c P` of a package `P` over imports (`Pass/CollOver.lean`) calls the test
`z <- call test(M)` where `P` has `z <- eq(r[], M)`. Over the sum `K.sum (collIdeal _)` of a keyed
game `K` of the imports and the failing test game, every test answers `false`; the context then
runs as the package `collFalseOver c P` over `K`: `P` with each test replaced by `z <- false()`
and the draw of `r` removed. This is the keyless inline of the failing side, the last step of the
soundness of collision elimination over imports.

The runs of the call programs of the two packages agree, the state of the test game being the
trivial one (`Body.runEqI_unCollOver`), so their activations are images of one distribution
(`collCtxOver_actDistK_ideal`), and the systems of their trees realize one another
(`KeyedSys.realizes_lazy_of_stepMap_key`, for the key `(k, ())` of the sum).

## Main results

* `Body.collFalse`, `collFalseOver` — the package with the tests replaced by `false()`.
* `OSet.inst?_unCollOver`, `Pkg.inst?_collCtxOver`, `Pkg.guard?_collCtxOver` — the instances and
  guards of the context.
* `RunEqI`, `Body.runEqI_unCollOver` — equal runs of the context against the sum with the failing
  test, and of the package with failing tests against `K`.
* `KeyedSys.realizes_lazy_of_stepMap_key` — lazily keyed systems with keys related by a map.
* `Pkg.realizes_collCtxOver_ideal` — the context over `K.sum (collIdeal _)` realizes
  `collFalseOver c P` over `K` at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} (c : CollCert S)

/-! ## The package with failing tests -/

mutual

/-- A body with each test `z <- eq(r[], M)` replaced by `z <- false()`. -/
def Body.collFalse : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (Body.collFalse k)
  | .assign x m k =>
    match collArg? c m with
    | some _ => .assign x (.app c.falseF []) (Body.collFalse k)
    | none => .assign x m (Body.collFalse k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.collFalse k₁) (Body.collFalse k₂)
  | .setCell cl m k => .setCell cl m (Body.collFalse k)
  | .ite b k₁ k₂ => .ite b (Body.collFalse k₁) (Body.collFalse k₂)
  | .find bs k => .find (Branches.collFalse bs) (Body.collFalse k)
  | .event e ms k => .event e ms (Body.collFalse k)
  | .insert t ms k => .insert t ms (Body.collFalse k)
  | .get t ps b k₁ k₂ => .get t ps b (Body.collFalse k₁) (Body.collFalse k₂)
  | .call xs q ms k => .call xs q ms (Body.collFalse k)
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.collFalse b₁) (Body.collFalse b₀)

/-- `Body.collFalse` on the branches of a `find`. -/
def Branches.collFalse : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd b k rest => .cons us defd b (Body.collFalse k) (Branches.collFalse rest)

end

/-- **The package with failing tests.** The first draw of the first activation removed, and each
test `z <- eq(r[], M)` replaced by `z <- false()`. -/
def collFalseOver (P : Pkg S Imp I) : Pkg S Imp I where
  init := P.init.tail
  cells := P.cells
  oracles := P.oracles.mapBody (Body.collFalse c)
  sites := P.sites.map fun e => (e.1, e.2.mapBody (Body.collFalse c))

/-! ## Instances and guards of the context -/

section Inst

variable (ρ : ParamVal)

/-- The instances of the context of an oracle set are those of the oracle set, with the tests
turned into calls. -/
theorem OSet.inst?_unCollOver : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (OSet.unCollOver c Q).inst? ρ ι o ĩ =
      (Q.inst? ρ ι o ĩ).map fun r => (r.1, r.2.1, Body.unCollOver c r.2.2)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.unCollOver, OSet.inst?, OSet.inst?, OSet.inst?_unCollOver Q₁,
      OSet.inst?_unCollOver Q₂]
    cases Q₁.inst? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.unCollOver, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_unCollOver Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.unCollOver, OSet.inst?, OSet.inst?]
    split <;> rfl

/-- The context of an oracle set keeps its guards. -/
theorem OSet.guard?_unCollOver : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (OSet.unCollOver c Q).guard? ρ ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.unCollOver, OSet.guard?, OSet.guard?, OSet.guard?_unCollOver Q₁,
      OSet.guard?_unCollOver Q₂]
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.unCollOver, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_unCollOver Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.unCollOver, OSet.guard?, OSet.guard?]

/-- The oracle sets of the sites of the context of a package. -/
theorem Pkg.oset?_collCtxOver (P : Pkg S Imp I) (st : Option Site) :
    (collCtxOver c P).oset? st = (P.oset? st).map (OSet.unCollOver c) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, collCtxOver, List.find?_map, Option.map_map]
    rfl

/-- The context of a package has its sites. -/
theorem Pkg.siteList_collCtxOver (P : Pkg S Imp I) : (collCtxOver c P).siteList = P.siteList := by
  simp [Pkg.siteList, collCtxOver, List.map_map, Function.comp_def]

/-- **The instances of the context of a package** are those of the package, with the tests turned
into calls. -/
theorem Pkg.inst?_collCtxOver (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (collCtxOver c P).inst? ρ av o ĩ =
      (P.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, Body.unCollOver c r.2.2) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_collCtxOver, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_collCtxOver]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_unCollOver c ρ Q ι o _

/-- The context of a package keeps its guards. -/
theorem Pkg.guard?_collCtxOver (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (collCtxOver c P).guard? ρ av o ĩ = P.guard? ρ av o ĩ := by
  unfold Pkg.guard?
  rw [Pkg.siteList_collCtxOver]
  congr 1
  funext sp
  rw [Pkg.oset?_collCtxOver]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.guard?_unCollOver c ρ Q ι o _

/-- The instances of the package with failing tests. -/
theorem Pkg.inst?_collFalseOver (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (collFalseOver c P).inst? ρ av o ĩ =
      (P.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, Body.collFalse c r.2.2) :=
  Pkg.inst?_mapBody (Body.collFalse c) ρ P av o ĩ

/-- The package with failing tests keeps the guards. -/
theorem Pkg.guard?_collFalseOver (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (collFalseOver c P).guard? ρ av o ĩ = P.guard? ρ av o ĩ :=
  Pkg.guard?_mapBody (Body.collFalse c) ρ P av o ĩ

end Inst

/-! ## Equal runs against the failing test -/

/-- A point mass is the image of a point mass. -/
theorem pmf_pure_eq_map {α β : Type} (f : α → β) (a : α) (b : β) (h : f a = b) :
    PMF.pure b = (PMF.pure a).map f := by
  rw [PMF.pure_map, h]

/-- An image of a distribution is an image of an image when the maps compose. -/
theorem pmf_map_eq_map_map {α β γ : Type} (p : PMF α) (f : α → γ) (g : α → β) (h : β → γ)
    (H : ∀ a, f a = h (g a)) : p.map f = (p.map g).map h := by
  rw [PMF.map_comp]
  congr 1
  funext a
  exact H a

/-- Images of images of a distribution agree when the composites agree. -/
theorem pmf_map_map_congr {α β γ δ : Type} (p : PMF α) (f : α → β) (g : β → δ) (f' : α → γ)
    (g' : γ → δ) (h : ∀ a, g (f a) = g' (f' a)) : (p.map f).map g = (p.map f').map g' := by
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext a
  exact h a

section RunEq

variable (ρ : ParamVal) (K : KeyedGame Imp.Q Imp.A) (k : K.Key)

/-- **Equal runs against the failing test.** The run of `pL` against the sum of `K` with the
failing test game at the key `(k, ())` is the run of `pR` against `K` at `k`, with the trivial
state of the test game. -/
def RunEqI {α : Type} (pL : Prog S (Imp.sum (collImp S)) α) (pR : Prog S Imp α) : Prop :=
  ∀ (h : HSt S) (σ : K.State),
    OracleAdv.run ((K.sum (collIdeal (Val S))).oracle (k, ())) (Prog.run (memH ρ) pL h) (σ, ()) =
      (OracleAdv.run (K.oracle k) (Prog.run (memH ρ) pR h) σ).map fun x => (x.1, (x.2, ()))

variable {ρ K k} {α : Type}

theorem runEqI_pure (a : α) : RunEqI ρ K k (.pure a) (.pure a) := fun h σ => by
  change PMF.pure _ = (PMF.pure _).map _
  exact pmf_pure_eq_map _ _ _ rfl

theorem runEqI_read {ms : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S (Imp.sum (collImp S)) α} {kR : List (Val S) → Prog S Imp α}
    (H : ∀ vs, RunEqI ρ K k (kL vs) (kR vs)) :
    RunEqI ρ K k (.liftBind (CvOp.read ms ι) kL) (.liftBind (CvOp.read ms ι) kR) :=
  fun h σ => H (Exp.evalList (h.1.env ι) ms) h σ

theorem runEqI_write {ĩ : List ℕ} {bs : List (Var × Val S)}
    {kL : Unit → Prog S (Imp.sum (collImp S)) α} {kR : Unit → Prog S Imp α}
    (H : RunEqI ρ K k (kL ()) (kR ())) :
    RunEqI ρ K k (.liftBind (CvOp.write ĩ bs) kL) (.liftBind (CvOp.write ĩ bs) kR) :=
  fun h σ => H (h.1.write ĩ bs, h.2) σ

theorem runEqI_setCell {cl : CellId} {v : Val S}
    {kL : Unit → Prog S (Imp.sum (collImp S)) α} {kR : Unit → Prog S Imp α}
    (H : RunEqI ρ K k (kL ()) (kR ())) :
    RunEqI ρ K k (.liftBind (CvOp.setCell cl v) kL) (.liftBind (CvOp.setCell cl v) kR) :=
  fun h σ => H ({ h.1 with cell := Function.update h.1.cell cl v }, h.2) σ

theorem runEqI_event {e : S.EvName} {vs : List (Val S)}
    {kL : Unit → Prog S (Imp.sum (collImp S)) α} {kR : Unit → Prog S Imp α}
    (H : RunEqI ρ K k (kL ()) (kR ())) :
    RunEqI ρ K k (.liftBind (CvOp.event e vs) kL) (.liftBind (CvOp.event e vs) kR) :=
  fun h σ => H (h.1, h.2 ++ [(e, vs)]) σ

theorem runEqI_insert {t : S.TblName} {vs : List (Val S)}
    {kL : Unit → Prog S (Imp.sum (collImp S)) α} {kR : Unit → Prog S Imp α}
    (H : RunEqI ρ K k (kL ()) (kR ())) :
    RunEqI ρ K k (.liftBind (CvOp.insert t vs) kL) (.liftBind (CvOp.insert t vs) kR) :=
  fun h σ => H ({ h.1 with tbl := Function.update h.1.tbl t (h.1.tbl t ++ [vs]) }, h.2) σ

theorem runEqI_matchPat {p : Pat S} {v : Val S} {ι : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S (Imp.sum (collImp S)) α}
    {kR : Option (List (Var × Val S)) → Prog S Imp α}
    (H : ∀ r, RunEqI ρ K k (kL r) (kR r)) :
    RunEqI ρ K k (.liftBind (CvOp.matchPat p v ι) kL) (.liftBind (CvOp.matchPat p v ι) kR) :=
  fun h σ => H (Pat.matchIn (h.1.env ι) p v) h σ

theorem runEqI_sample {t : S.Ty} {kL : S.Car t → Prog S (Imp.sum (collImp S)) α}
    {kR : S.Car t → Prog S Imp α} (H : ∀ v, RunEqI ρ K k (kL v) (kR v)) :
    RunEqI ρ K k (.liftBind (CvOp.sample t) kL) (.liftBind (CvOp.sample t) kR) := fun h σ => by
  change (S.dist t).bind (fun v => OracleAdv.run _ (Prog.run (memH ρ) (kL v) h) (σ, ())) =
    ((S.dist t).bind fun v => OracleAdv.run _ (Prog.run (memH ρ) (kR v) h) σ).map _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun v => H v h σ)

theorem runEqI_find {q : FindQ S} {ι : IdxEnv}
    {kL : Option (ℕ × List ℕ) → Prog S (Imp.sum (collImp S)) α}
    {kR : Option (ℕ × List ℕ) → Prog S Imp α} (H : ∀ r, RunEqI ρ K k (kL r) (kR r)) :
    RunEqI ρ K k (.liftBind (CvOp.find q ι) kL) (.liftBind (CvOp.find q ι) kR) := fun h σ => by
  change (q.dist ρ h.1 ι).bind (fun r => OracleAdv.run _ (Prog.run (memH ρ) (kL r) h) (σ, ())) =
    ((q.dist ρ h.1 ι).bind fun r => OracleAdv.run _ (Prog.run (memH ρ) (kR r) h) σ).map _
  rw [PMF.map_bind]
  exact congrArg _ (funext fun r => H r h σ)

theorem runEqI_get {t : S.TblName} {ps : List (Pat S)} {cnd : Exp S} {ι : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S (Imp.sum (collImp S)) α}
    {kR : Option (List (Var × Val S)) → Prog S Imp α} (H : ∀ r, RunEqI ρ K k (kL r) (kR r)) :
    RunEqI ρ K k (.liftBind (CvOp.get t ps cnd ι) kL) (.liftBind (CvOp.get t ps cnd ι) kR) :=
  fun h σ => by
    change (getDist h.1 ι t ps cnd).bind
        (fun r => OracleAdv.run _ (Prog.run (memH ρ) (kL r) h) (σ, ())) =
      ((getDist h.1 ι t ps cnd).bind fun r =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR r) h) σ).map _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun r => H r h σ)

/-- A call of an import of `K` is answered by `K` on both sides. -/
theorem runEqI_call {q : Imp.Op} {vs : List (Val S)}
    {kL : List (Val S) → Prog S (Imp.sum (collImp S)) α} {kR : List (Val S) → Prog S Imp α}
    (H : ∀ a, RunEqI ρ K k (kL (Imp.answer q a)) (kR (Imp.answer q a))) :
    RunEqI ρ K k (.liftBind (CvOp.call (Imp := Imp.sum (collImp S)) (.inl q) vs) kL)
      (.liftBind (CvOp.call q vs) kR) := fun h σ => by
  change ((K.oracle k σ (Imp.query q vs)).map fun r => (Sum.inl r.1, (r.2, ()))).bind
      (fun x => OracleAdv.run _ (Prog.run (memH ρ) (kL ((Imp.sum (collImp S)).answer (.inl q) x.1))
        h) x.2) =
    ((K.oracle k σ (Imp.query q vs)).bind fun x =>
      OracleAdv.run _ (Prog.run (memH ρ) (kR (Imp.answer q x.1)) h) x.2).map _
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun x => H x.1 h x.2)

/-- **The call of the failing test** answers `false`. -/
theorem runEqI_test {vs : List (Val S)}
    {pL : List (Val S) → Prog S (Imp.sum (collImp S)) α} {pR : Prog S Imp α}
    (H : RunEqI ρ K k (pL [S.boolVal false]) pR) :
    RunEqI ρ K k (.liftBind (CvOp.call (Imp := Imp.sum (collImp S)) (.inr ()) vs) pL) pR :=
  fun h σ => by
    change (((collIdeal (Val S)).oracle () () (vs.headD S.dfltVal)).map
        fun r => (Sum.inr r.1, (σ, r.2))).bind
      (fun x => OracleAdv.run _ (Prog.run (memH ρ)
        (pL ((Imp.sum (collImp S)).answer (.inr ()) x.1)) h) x.2) = _
    exact ((congrArg (fun p => PMF.bind p _) (PMF.pure_map _ _)).trans (PMF.pure_bind _ _)).trans
      (H h σ)

end RunEq

section RunEqBody

variable {ρ : ParamVal} {K : KeyedGame Imp.Q Imp.A} {k : K.Key} {α : Type}

theorem runEqI_readL {ms : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S (Imp.sum (collImp S)) α} {pR : Prog S Imp α}
    (H : ∀ vs, RunEqI ρ K k (kL vs) pR) : RunEqI ρ K k (.liftBind (CvOp.read ms ι) kL) pR :=
  fun h σ => H (Exp.evalList (h.1.env ι) ms) h σ

theorem runEqI_readR {ms : List (Exp S)} {ι : IdxEnv} {vs : List (Val S)}
    {pL : Prog S (Imp.sum (collImp S)) α} {kR : List (Val S) → Prog S Imp α}
    (hv : ∀ h : HSt S, Exp.evalList (h.1.env ι) ms = vs) (H : RunEqI ρ K k pL (kR vs)) :
    RunEqI ρ K k pL (.liftBind (CvOp.read ms ι) kR) := fun h σ => by
  have e : OracleAdv.run (K.oracle k) (Prog.run (memH ρ) (.liftBind (CvOp.read ms ι) kR) h) σ =
      OracleAdv.run (K.oracle k) (Prog.run (memH ρ) (kR (Exp.evalList (h.1.env ι) ms)) h) σ :=
    rfl
  rw [e, hv h]
  exact H h σ

/-- `Body.unCollOver` keeps the branch conditions of a `find`. -/
theorem Branches.query_unCollOver :
    ∀ bs : Branches S Imp, (Branches.unCollOver c bs).query = bs.query
  | .nil => rfl
  | .cons us defd b _ rest => by
    simp only [Branches.unCollOver, Branches.query, Branches.query_unCollOver rest]

/-- `Body.collFalse` keeps the branch conditions of a `find`. -/
theorem Branches.query_collFalse :
    ∀ bs : Branches S Imp, (Branches.collFalse c bs).query = bs.query
  | .nil => rfl
  | .cons us defd b _ rest => by
    simp only [Branches.collFalse, Branches.query, Branches.query_collFalse rest]

theorem runEqI_find_of_eq {qL qR : FindQ S} {ι : IdxEnv}
    {kL : Option (ℕ × List ℕ) → Prog S (Imp.sum (collImp S)) α}
    {kR : Option (ℕ × List ℕ) → Prog S Imp α} (hq : qL = qR)
    (H : ∀ r, RunEqI ρ K k (kL r) (kR r)) :
    RunEqI ρ K k (.liftBind (CvOp.find qL ι) kL) (.liftBind (CvOp.find qR ι) kR) := by
  subst hq
  exact runEqI_find H

mutual

/-- **The runs of a body with the tests turned into calls of the failing test** are the runs of
the body with the tests replaced by `false()`. -/
theorem Body.runEqI_unCollOver (ι : IdxEnv) : ∀ b : Body S Imp,
    RunEqI ρ K k ((Body.unCollOver c b).lower ρ ι) ((Body.collFalse c b).lower ρ ι)
  | .ret ms n => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_read fun _ => runEqI_pure _
  | .yield => runEqI_pure _
  | .abort _ => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_event (runEqI_pure _)
  | .sample x t kb => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_sample fun _ => runEqI_write (Body.runEqI_unCollOver ι kb)
  | .assign x m kb => by
    rcases hca : collArg? c m with _ | a
    · simp only [Body.unCollOver, Body.collFalse, hca, Body.lower]
      exact runEqI_read fun _ => runEqI_write (Body.runEqI_unCollOver ι kb)
    · simp only [Body.unCollOver, Body.collFalse, hca, Body.lower]
      exact runEqI_readL fun _ => runEqI_test (runEqI_readR (vs := [S.boolVal false])
        (fun _ => by simp [Exp.evalList, Exp.eval, c.false_interp])
        (runEqI_write (Body.runEqI_unCollOver ι kb)))
  | .letPat p m k₁ k₂ => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    refine runEqI_read fun _ => runEqI_matchPat fun r => ?_
    cases r with
    | some bs => exact runEqI_write (Body.runEqI_unCollOver ι k₁)
    | none => exact Body.runEqI_unCollOver ι k₂
  | .setCell cl m kb => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_read fun _ => runEqI_setCell (Body.runEqI_unCollOver ι kb)
  | .ite cnd k₁ k₂ => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    refine runEqI_read fun vs => ?_
    split
    · exact Body.runEqI_unCollOver ι k₁
    · exact Body.runEqI_unCollOver ι k₂
  | .find bs kb => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    refine runEqI_find_of_eq ((Branches.query_unCollOver c bs).trans
      (Branches.query_collFalse c bs).symm) fun r => ?_
    cases r with
    | none => exact Body.runEqI_unCollOver ι kb
    | some jv =>
      have hv₁ : (Branches.unCollOver c bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_unCollOver]
      have hv₂ : (Branches.collFalse c bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_collFalse]
      dsimp only
      rw [hv₁, hv₂]
      exact runEqI_write (Branches.runEqI_unCollOver ι bs jv.1)
  | .event e ms kb => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_read fun _ => runEqI_event (Body.runEqI_unCollOver ι kb)
  | .insert t ms kb => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_read fun _ => runEqI_insert (Body.runEqI_unCollOver ι kb)
  | .get t ps cnd k₁ k₂ => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    refine runEqI_get fun r => ?_
    cases r with
    | some bs => exact runEqI_write (Body.runEqI_unCollOver ι k₁)
    | none => exact Body.runEqI_unCollOver ι k₂
  | .call xs q ms kb => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    exact runEqI_read fun _ => runEqI_call fun _ => runEqI_write (Body.runEqI_unCollOver ι kb)
  | .hybrid i n b₁ b₀ => by
    simp only [Body.unCollOver, Body.collFalse, Body.lower]
    split
    · exact Body.runEqI_unCollOver ι b₁
    · exact Body.runEqI_unCollOver ι b₀

/-- `Body.runEqI_unCollOver` on the branches of a `find`. -/
theorem Branches.runEqI_unCollOver (ι : IdxEnv) : ∀ (bs : Branches S Imp) (j : ℕ),
    RunEqI ρ K k (Branches.lowerAt ρ ι (Branches.unCollOver c bs) j)
      (Branches.lowerAt ρ ι (Branches.collFalse c bs) j)
  | .nil, _ => runEqI_pure _
  | .cons _ _ _ kb _, 0 => Body.runEqI_unCollOver ι kb
  | .cons _ _ _ _ rest, j + 1 => Branches.runEqI_unCollOver ι rest j

end

end RunEqBody

/-! ## Coupled activations -/

section Act

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- The draws of the first activation followed by programs with equal runs have equal runs. -/
theorem runEqI_initFold {k : K.Key} {α : Type} {fL : Unit → Prog S (Imp.sum (collImp S)) α}
    {fR : Unit → Prog S Imp α} (H : RunEqI ρ K k (fL ()) (fR ())) :
    ∀ l : List (Var × S.Ty), RunEqI ρ K k (PFunctor.FreeM.bind (initFold l (.pure ())) fL)
      (PFunctor.FreeM.bind (initFold l (.pure ())) fR)
  | [] => H
  | _ :: l => runEqI_sample fun _ => runEqI_write (runEqI_initFold H l)

/-- **The call programs of the context against the failing test** run as those of the package
with failing tests. -/
theorem collCtxOver_callProg_ideal (P : Pkg S Imp I) (k : K.Key) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) :
    RunEqI ρ K k ((collCtxOver c P).callProg ρ started ι xs vs (Body.unCollOver c b))
      ((collFalseOver c P).callProg ρ started ι xs vs (Body.collFalse c b)) := by
  have hb : RunEqI ρ K k
      (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
        (Body.unCollOver c b).lower ρ ι)
      (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
        (Body.collFalse c b).lower ρ ι) :=
    runEqI_write (Body.runEqI_unCollOver c ι b)
  unfold Pkg.callProg
  cases started
  · exact runEqI_initFold ρ K hb P.init.tail
  · exact hb

/-- **Coupled activations of the context and of the package with failing tests.** The activation
of the context over the sum of `K` with the failing test game at the key `(k, ())` is the
activation of the package with failing tests over `K` at `k`, with the trivial state of the test
game. -/
theorem collCtxOver_actDistK_ideal (P : Pkg S Imp I) (k : K.Key) (s : TreeSt I) (m : Mem S)
    (σ : K.State) (a : CvCall I) :
    (collCtxOver c P).actDistK ρ enc (K.sum (collIdeal (Val S))) (k, ()) s m (σ, ()) a =
      ((collFalseOver c P).actDistK ρ enc K k s m σ a).map
        fun z => ((z.1.1, z.1.2.1, (z.1.2.2, ())), z.2) := by
  unfold Pkg.actDistK
  rw [Pkg.inst?_collCtxOver, Pkg.guard?_collCtxOver, Pkg.inst?_collFalseOver,
    Pkg.guard?_collFalseOver]
  have hinit : (collCtxOver c P).init = (collFalseOver c P).init := rfl
  rw [hinit]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp only [hsu, ↓reduceIte]
    exact pmf_pure_eq_map _ _ _ rfl
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · exact pmf_pure_eq_map _ _ _ rfl
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · exact pmf_pure_eq_map _ _ _ rfl
  simp only [Option.map_some]
  split_ifs with hok
  · refine (congrArg (PMF.map _)
      (collCtxOver_callProg_ideal c ρ K P k s.started ι xs (enc.arg a.1 a.2.2) b (m, []) σ)).trans
      ?_
    exact pmf_map_map_congr _ _ _ _ _ fun _ => rfl
  · exact pmf_pure_eq_map _ _ _ rfl

end Act

/-! ## The keyless step -/

/-- **Lazily keyed systems with keys related by a map.** When the steps of `S₁` at the key `k`
map to the steps of `S₂` at the key `φ k`, the system of `S₁` with its key drawn from `μ` realizes
the system of `S₂` with its key drawn from the image of `μ` under `φ`, at distance `0`. -/
theorem KeyedSys.realizes_lazy_of_stepMap_key {Key₁ Key₂ τ υ E O : Type}
    (S₁ : KeyedSys Key₁ τ E O) (S₂ : KeyedSys Key₂ υ E O) (μ : PMF Key₁) (φ : Key₁ → Key₂)
    (g : τ → υ) (hinit : g S₁.init = S₂.init) (hu₁ : ∀ t e, S₁.uses t e = true)
    (hu₂ : ∀ t e, S₂.uses t e = true)
    (hstep : ∀ k t e, SPComp.map (fun p => (g p.1, p.2)) (S₁.step k t e) = S₂.step (φ k) (g t) e) :
    Realizes (S₁.lazy μ) (S₂.lazy (μ.map φ)) fun _ _ => 0 := by
  refine realizes_zero_of_stepMap _ _ (fun x => (x.1.map φ, g x.2))
    (by simp only [KeyedSys.lazy, hinit, Option.map_none]) ?_
  rintro ⟨_ | k, t⟩ e
  · have h := fun k => hstep k t e
    simp only [SPComp.map] at h
    have hμ : sampleFrom (ofPMF (μ.map φ)) =
        SPComp.bind (sampleFrom (ofPMF μ)) fun k => SPComp.pure (φ k) := by
      rw [sampleFrom_ofPMF_eq_liftPMF, sampleFrom_ofPMF_eq_liftPMF, ← spcomp_map_liftPMF]
      rfl
    simp only [KeyedSys.lazy, KeyedSys.lazyStep, hu₁, hu₂, ↓reduceIte, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind, Option.map_some, Option.map_none, hμ]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]
  · have h := hstep k t e
    simp only [SPComp.map] at h
    simp only [KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
      Option.map_some]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]

section Keyless

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- **The trees of the context against the failing test.** The system of the tree of the package
with failing tests over `K` and the system of the tree of the context over the sum of `K` with the
failing test game realize each other at distance `0`. -/
theorem Pkg.realizes_treeSysOver_collIdeal (P : Pkg S Imp I) :
    Realizes ((collFalseOver c P).treeSysOver ρ enc K)
      ((collCtxOver c P).treeSysOver ρ enc (K.sum (collIdeal (Val S)))) fun _ _ => 0 := by
  let Q : KeyedSys K.Key (TreeSt I × Mem S × K.State) (CvCall I) (CvOut I) :=
    { init := ((collFalseOver c P).treeInit, (collFalseOver c P).initMem, K.init)
      step := fun k y a =>
        liftPMF ((collFalseOver c P).actDistK ρ enc K k y.1 y.2.1 y.2.2 a)
      step₀ := fun _ _ => SPComp.fail
      uses := fun _ _ => true }
  have h₁ : Realizes (Q.lazy K.keyDist) ((collFalseOver c P).treeSysOver ρ enc K)
      fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => ((collFalseOver c P).tree ρ enc (y.1, .idle), y.2.1, y.2.2)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => (spcomp_map_liftPMF _ _).trans
        (treeKSys_step_of_act ((collFalseOver c P).treeActK_idle ρ enc K k y.1 y.2.1 y.2.2 a)).symm
  have hμ : (K.sum (collIdeal (Val S))).keyDist = K.keyDist.map fun k => (k, ()) := by
    change K.keyDist.bind (fun k => (PMF.pure ()).map fun g => (k, g)) = _
    simp only [PMF.pure_map]
    rfl
  have h₂ : Realizes (Q.lazy K.keyDist)
      ((collCtxOver c P).treeSysOver ρ enc (K.sum (collIdeal (Val S)))) fun _ _ => 0 := by
    have h := KeyedSys.realizes_lazy_of_stepMap_key Q
      (treeKSys ρ (K.sum (collIdeal (Val S)))
        ((collCtxOver c P).tree ρ enc ((collCtxOver c P).treeInit, .idle))
        (collCtxOver c P).initMem) K.keyDist (fun k => (k, ()))
      (fun y => ((collCtxOver c P).tree ρ enc (y.1, .idle), y.2.1, (y.2.2, ()))) rfl
      (fun _ _ => rfl) (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act ((collCtxOver c P).treeActK_idle ρ enc
          (K.sum (collIdeal (Val S))) (k, ()) y.1 y.2.1 (y.2.2, ()) a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, collCtxOver_actDistK_ideal c ρ enc K P k]
        exact congrArg liftPMF (pmf_map_eq_map_map _ _ _ _ fun _ => rfl)
    have e : (collCtxOver c P).treeSysOver ρ enc (K.sum (collIdeal (Val S))) =
        (treeKSys ρ (K.sum (collIdeal (Val S)))
          ((collCtxOver c P).tree ρ enc ((collCtxOver c P).treeInit, .idle))
          (collCtxOver c P).initMem).lazy (K.keyDist.map fun k => (k, ())) := by
      unfold Pkg.treeSysOver GameLang.treeSysOver
      rw [hμ]
      rfl
    rw [e]
    exact h
  intro ζ
  simpa using (h₁ ζ).symm.triangle (h₂ ζ)

/-- **The keyless inline of the failing test over imports.** The context of a package over the sum
of `K` with the failing test game realizes the package with failing tests over `K` at distance
`0`. -/
theorem Pkg.realizes_collCtxOver_ideal (P : Pkg S Imp I) :
    Realizes ((collCtxOver c P).sysOver ρ enc (K.sum (collIdeal (Val S))))
      ((collFalseOver c P).sysOver ρ enc K) fun _ _ => 0 := by
  have h₁ := (collCtxOver c P).realizes_treeSysOver ρ enc (K.sum (collIdeal (Val S)))
  have h₂ := Pkg.realizes_treeSysOver_collIdeal c ρ enc K P
  have h₃ := (collFalseOver c P).realizes_treeSysOver ρ enc K
  intro ζ
  simpa using ((h₁ ζ).triangle (h₂ ζ).symm).triangle (h₃ ζ).symm

end Keyless

end CatCrypt.GameLang

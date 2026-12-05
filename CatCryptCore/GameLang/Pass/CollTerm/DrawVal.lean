/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm.TestGames

/-!
# Collision terms: the `drawVal` step

The instances of the context of a `drawVal` term, the coupled runs of a body and of its context
against a test game (`RunEqT`), the draws, the tests and the bodies, and the two outer steps
`Pkg.realizes_collTCtx_real` and `Pkg.realizes_collTCtx_ideal`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Instances of the context -/

section CtxInst

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (sy : CollSyms S) (x : Var)
  (f : Option S.Fn)

/-- Related results of a search: both searches fail, or both succeed with related results. -/
theorem findSome?_rel {α β γ : Type} (R : β → γ → Prop) (f₁ : α → Option β)
    (f₂ : α → Option γ) :
    ∀ l : List α, (∀ a ∈ l, (f₁ a = none ∧ f₂ a = none) ∨
      ∃ b c, f₁ a = some b ∧ f₂ a = some c ∧ R b c) →
      (l.findSome? f₁ = none ∧ l.findSome? f₂ = none) ∨
        ∃ b c, l.findSome? f₁ = some b ∧ l.findSome? f₂ = some c ∧ R b c
  | [], _ => .inl ⟨rfl, rfl⟩
  | a :: l, h => by
    rcases h a (by simp) with ⟨h₁, h₂⟩ | ⟨b, c, h₁, h₂, hR⟩
    · simp only [List.findSome?_cons, h₁, h₂]
      exact findSome?_rel R f₁ f₂ l fun a' ha' => h a' (by simp [ha'])
    · exact .inr ⟨b, c, by simp [h₁], by simp [h₂], hR⟩

/-- The instances of the context of an oracle set are those of the oracle set, with their bodies
mapped under the replication indices of the instance when `cur` names the indices `ι`. -/
theorem OSet.inst?_collTCtx : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (ι : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ), (Q.inst? ρ ι o ĩ = none ∧ (Q.collTCtx sy x f cur).inst? ρ ι o ĩ = none) ∨
      ∃ ι' xs b cur', Q.inst? ρ ι o ĩ = some (ι', xs, b) ∧
        (Q.collTCtx sy x f cur).inst? ρ ι o ĩ = some (ι', xs, Body.collTCtx sy x f cur' b) ∧
        (cur = ι.map Prod.fst → cur' = ι'.map Prod.fst)
  | .nil, _, _, _, _ => .inl ⟨rfl, rfl⟩
  | .par Q₁ Q₂, cur, ι, o, ĩ => by
    simp only [OSet.collTCtx, OSet.inst?]
    rcases OSet.inst?_collTCtx Q₁ cur ι o ĩ with ⟨h₁, h₂⟩ | ⟨ι', xs, b, cur', h₁, h₂, hc⟩
    · rw [h₁, h₂, Option.none_or, Option.none_or]
      exact OSet.inst?_collTCtx Q₂ cur ι o ĩ
    · rw [h₁, h₂]
      exact .inr ⟨ι', xs, b, cur', rfl, rfl, hc⟩
  | .repl i n Q, cur, ι, o, [] => .inl ⟨rfl, rfl⟩
  | .repl i n Q, cur, ι, o, v :: ĩ => by
    simp only [OSet.collTCtx, OSet.inst?]
    split_ifs
    · rcases OSet.inst?_collTCtx Q (cur ++ [i]) (ι ++ [(i, v)]) o ĩ with
        h | ⟨ι', xs, b, cur', h₁, h₂, hc⟩
      · exact .inl h
      · exact .inr ⟨ι', xs, b, cur', h₁, h₂, fun h => hc (by simp [h])⟩
    · exact .inl ⟨rfl, rfl⟩
  | .decl o' xs b g, cur, ι, o, ĩ => by
    simp only [OSet.collTCtx, OSet.inst?]
    split_ifs
    · exact .inr ⟨ι, xs, b, cur, rfl, rfl, id⟩
    · exact .inl ⟨rfl, rfl⟩

/-- The guards of the context of an oracle set are those of the oracle set. -/
theorem OSet.guard?_collTCtx : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (ι : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ), (Q.collTCtx sy x f cur).guard? ρ ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _, _ => rfl
  | .par Q₁ Q₂, cur, ι, o, ĩ => by
    simp only [OSet.collTCtx, OSet.guard?, OSet.guard?_collTCtx Q₁, OSet.guard?_collTCtx Q₂]
  | .repl i n Q, cur, ι, o, [] => rfl
  | .repl i n Q, cur, ι, o, v :: ĩ => by
    simp only [OSet.collTCtx, OSet.guard?, OSet.guard?_collTCtx Q]
  | .decl o' xs b g, cur, ι, o, ĩ => rfl

/-- The replication indices under which the context maps an oracle set of a site. -/
def curOf (P : Pkg S Imp I) : Option Site → List RepIdx
  | none => []
  | some n => (P.siteIdx n).getD []

/-- The oracle set of a site of the context. -/
theorem Pkg.oset?_collTCtx (P : Pkg S Imp I) (s : Option Site) :
    (collTCtx sy x f P).oset? s = (P.oset? s).map (OSet.collTCtx sy x f (curOf P s)) := by
  cases s with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, collTCtx, curOf, List.find?_map, Option.map_map]
    have hp : ((fun e : Site × OSet S (Imp.sum (collTImp S)) I => e.1 == n) ∘
        fun e : Site × OSet S Imp I =>
          (e.1, OSet.collTCtx sy x f ((P.siteIdx e.1).getD []) e.2)) = fun e => e.1 == n := rfl
    rw [hp]
    rcases h : List.find? (fun e => e.1 == n) P.sites with _ | e
    · grind
    · have he := List.find?_some h
      simp only [beq_iff_eq] at he
      grind

/-- The sites of the context are those of the package. -/
theorem Pkg.siteList_collTCtx (P : Pkg S Imp I) :
    (collTCtx sy x f P).siteList = P.siteList := by
  simp [Pkg.siteList, collTCtx, Function.comp_def]

/-- The guards of the context are those of the package. -/
theorem Pkg.guard?_collTCtx (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (collTCtx sy x f P).guard? ρ av o ĩ = P.guard? ρ av o ĩ := by
  unfold Pkg.guard?
  rw [Pkg.siteList_collTCtx]
  congr 1
  funext sp
  simp only [Pkg.oset?_collTCtx, Option.bind_map, Function.comp_def, OSet.guard?_collTCtx]

/-- **The instances of the context** are those of the package, with their bodies mapped, under
the replication indices of the instance when the availability names the indices of each site. -/
theorem Pkg.inst?_collTCtx (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.inst? ρ av o ĩ = none ∧ (collTCtx sy x f P).inst? ρ av o ĩ = none) ∨
      ∃ ι xs b cur, P.inst? ρ av o ĩ = some (ι, xs, b) ∧
        (collTCtx sy x f P).inst? ρ av o ĩ = some (ι, xs, Body.collTCtx sy x f cur b) ∧
        ((∀ s pre ι₀, av s pre = some ι₀ → ι₀.map Prod.fst = curOf P s) →
          cur = ι.map Prod.fst) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_collTCtx]
  refine (findSome?_rel (fun (r : IdxEnv × List (Var × S.Ty) × Body S Imp)
      (r' : IdxEnv × List (Var × S.Ty) × Body S (Imp.sum (collTImp S))) =>
      ∃ cur, r' = (r.1, r.2.1, Body.collTCtx sy x f cur r.2.2) ∧
        ((∀ s pre ι₀, av s pre = some ι₀ → ι₀.map Prod.fst = curOf P s) →
          cur = r.1.map Prod.fst)) _ _ _ fun sp _ => ?_).elim .inl
    fun ⟨r, r', h₁, h₂, cur, e, hc⟩ =>
      .inr ⟨r.1, r.2.1, r.2.2, cur, h₁, h₂.trans (congrArg some e), hc⟩
  rw [Pkg.oset?_collTCtx]
  rcases hav : av sp.1 sp.2 with _ | ι₀
  · exact .inl ⟨rfl, rfl⟩
  rcases hQ : P.oset? sp.1 with _ | Q
  · exact .inl ⟨rfl, rfl⟩
  simp only [Option.bind_some, Option.map_some]
  rcases OSet.inst?_collTCtx ρ sy x f Q (curOf P sp.1) ι₀ o (ĩ.drop sp.2.length) with
    h | ⟨ι', xs, b, cur', h₁, h₂, hc⟩
  · exact .inl h
  · exact .inr ⟨_, _, h₁, h₂, cur', rfl, fun H => hc (H _ _ _ hav).symm⟩

/-- Under the invariant of the denotation, the availability names the indices of each site. -/
theorem Pkg.avNames_of_denInv (P : Pkg S Imp I) {st : DenSt S} (hst : P.DenInv st) :
    ∀ s pre ι₀, st.avail s pre = some ι₀ → ι₀.map Prod.fst = curOf P s := by
  intro s pre ι₀ h
  cases s with
  | none => rw [hst.initAvail pre ι₀ h]; rfl
  | some n =>
    obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι₀ h
    have h' := Pkg.siteCtx_map_cur P n
    rw [hc, Option.map_some] at h'
    simp only [curOf, ← h', Option.getD_some, hcur]

end CtxInst

/-! ## Coupled runs against a test game -/

/-- A value read back at the type `t`, `none` at another type. -/
def valDec (t : S.Ty) (w : Val S) : Option (S.Car t) :=
  if h : w.1 = t then some (h ▸ w.2) else none

/-- The array of a variable read back at the type `t`: the state of the test game. -/
def decX (t : S.Ty) (a : List ℕ → Option (Val S)) : List ℕ → Option (S.Car t) :=
  fun sl => (a sl).bind (valDec t)

/-- The term `f(a)`, `a` itself when `f` is `none`. -/
def fArg : Option S.Fn → Exp S → Exp S
  | none, a => a
  | some fF, a => .app fF [a]

/-- The term of a test is the equality of `f(x[ĩ])` with its compared term. -/
theorem eq_of_testArg {sy : CollSyms S} {x : Var} {f : Option S.Fn} {m M : Exp S}
    {ix : List (Exp S)} (h : testArg? sy x f m = some (ix, M)) :
    m = .app sy.eqF [fArg f (.var x ix), M] := by
  unfold testArg? at h
  split at h
  · split_ifs at h with hg
    subst hg
    split at h
    · split_ifs at h with hy
      cases h
      subst hy
      rfl
    · split_ifs at h with hy
      cases h
      rw [hy.1, hy.2]
      rfl
    · cases h
  · cases h

/-- The values of the replication indices `cur`. -/
theorem evalList_idx_mem (m : Mem S) (ι : IdxEnv) :
    ∀ cur : List RepIdx, (Exp.evalList (m.env ι) (cur.map Exp.idx)).map S.valIdx = cur.map ι.get
  | [] => rfl
  | i :: cur => by
    simp only [List.map_cons, Exp.evalList, Exp.eval, CvSig.valIdx_idxVal, evalList_idx_mem m ι cur]
    rfl

/-- The values of a concatenation of terms. -/
theorem Exp.evalList_append (e : ExpEnv S) (l₁ l₂ : List (Exp S)) :
    Exp.evalList e (l₁ ++ l₂) = Exp.evalList e l₁ ++ Exp.evalList e l₂ := by
  simp only [Exp.evalList_eq_map, List.map_append]

section RunEqT

variable (ρ : ParamVal) (x : Var) (t : S.Ty) {Imp : ImpSig S} (K : KeyedGame Imp.Q Imp.A)
  (k : K.Key) (Gm : KeyedGame (CollTQ S) Bool) (gk : Gm.Key)
  (hS : (List ℕ → Option (Val S)) → Gm.State) (ι : IdxEnv)

/-- **Coupled runs against a test game.** From a memory, holding a value of type `t` at `x[ι]`
when `d` holds, the run of `pL` against `K` at `k`, with `x` erased from the final memory and the
state of the test game read off the final array of `x`, is the run of `pR` from the memory
without `x` against the sum of `K` with the test game at `(k, gk)`. -/
def RunEqT {α : Type} (d : Prop) (pL : Prog S Imp α) (pR : Prog S (Imp.sum (collTImp S)) α) :
    Prop :=
  ∀ (mL : Mem S) (e : List (S.EvName × List (Val S))) (σ : K.State),
    (d → ∃ v, mL.arr x ι.vals = some ⟨t, v⟩) →
    (OracleAdv.run (K.oracle k) (Prog.run (memH ρ) pL (mL, e)) σ).map
        (fun z => ((z.1.1, z.1.2.1.erase [x], z.1.2.2), (z.2, hS (z.1.2.1.arr x)))) =
      OracleAdv.run ((K.sum Gm).oracle (k, gk)) (Prog.run (memH ρ) pR (mL.erase [x], e))
        (σ, hS (mL.arr x))

variable {ρ x t K k Gm gk hS ι} {α : Type} {d : Prop}

theorem runEqT_mono {d' : Prop} {pL : Prog S Imp α} {pR : Prog S (Imp.sum (collTImp S)) α}
    (h : d → d') (H : RunEqT ρ x t K k Gm gk hS ι d pL pR) :
    RunEqT ρ x t K k Gm gk hS ι d' pL pR :=
  fun mL e σ hr => H mL e σ fun hd => hr (h hd)

theorem runEqT_pure (a : α) : RunEqT ρ x t K k Gm gk hS ι d (.pure a) (.pure a) :=
  fun mL e σ _ => by
  change (PMF.pure _).map _ = PMF.pure _
  exact (pmf_pure_eq_map _ _ _ rfl).symm

theorem runEqT_read {msL msR : List (Exp S)} {ι' : IdxEnv} {kL : List (Val S) → Prog S Imp α}
    {kR : List (Val S) → Prog S (Imp.sum (collTImp S)) α}
    (hv : ∀ mL : Mem S,
      Exp.evalList ((mL.erase [x]).env ι') msR = Exp.evalList (mL.env ι') msL)
    (H : ∀ vs, RunEqT ρ x t K k Gm gk hS ι d (kL vs) (kR vs)) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.read msL ι') kL)
      (.liftBind (CvOp.read msR ι') kR) :=
  fun mL e σ hr => by
    change (OracleAdv.run _ (Prog.run (memH ρ) (kL (Exp.evalList (mL.env ι') msL)) (mL, e))
        σ).map _ =
      OracleAdv.run _ (Prog.run (memH ρ) (kR (Exp.evalList ((mL.erase [x]).env ι') msR))
        (mL.erase [x], e)) (σ, hS (mL.arr x))
    rw [hv mL]
    exact H _ mL e σ hr

theorem runEqT_write {ĩ : List ℕ} {bs : List (Var × Val S)} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collTImp S)) α} (hb : ∀ b ∈ bs, b.1 ≠ x)
    (H : RunEqT ρ x t K k Gm gk hS ι d (kL ()) (kR ())) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.write ĩ bs) kL)
      (.liftBind (CvOp.write ĩ bs) kR) :=
  fun mL e σ hr => by
    change (OracleAdv.run _ (Prog.run (memH ρ) (kL ()) (mL.write ĩ bs, e)) σ).map _ =
      OracleAdv.run _ (Prog.run (memH ρ) (kR ()) ((mL.erase [x]).write ĩ bs, e))
        (σ, hS (mL.arr x))
    have hrb : x ∉ bs.map Prod.fst := fun h => by
      obtain ⟨b, hb', he⟩ := List.mem_map.1 h
      exact hb b hb' he
    have ha := Mem.write_arr_eq_of_not_mem ĩ x bs mL hrb
    rw [← Mem.erase_write [x] ĩ bs mL (by simpa using hb)]
    have h := H (mL.write ĩ bs) e σ (by rw [ha]; exact hr)
    rw [ha] at h
    exact h

theorem runEqT_setCell {cl : CellId} {v : Val S} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k Gm gk hS ι d (kL ()) (kR ())) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.setCell cl v) kL)
      (.liftBind (CvOp.setCell cl v) kR) :=
  fun mL e σ hr => H ({ mL with cell := Function.update mL.cell cl v }) e σ hr

theorem runEqT_event {ev : S.EvName} {vs : List (Val S)} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k Gm gk hS ι d (kL ()) (kR ())) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.event ev vs) kL)
      (.liftBind (CvOp.event ev vs) kR) :=
  fun mL e σ hr => H mL (e ++ [(ev, vs)]) σ hr

theorem runEqT_insert {tb : S.TblName} {vs : List (Val S)} {kL : Unit → Prog S Imp α}
    {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k Gm gk hS ι d (kL ()) (kR ())) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.insert tb vs) kL)
      (.liftBind (CvOp.insert tb vs) kR) :=
  fun mL e σ hr =>
    H ({ mL with tbl := Function.update mL.tbl tb (mL.tbl tb ++ [vs]) }) e σ hr

theorem runEqT_matchPat {p : Pat S} {v : Val S} {ι' : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S Imp α}
    {kR : Option (List (Var × Val S)) → Prog S (Imp.sum (collTImp S)) α}
    (hp : ∀ mL : Mem S, Pat.matchIn ((mL.erase [x]).env ι') p v = Pat.matchIn (mL.env ι') p v)
    (H : ∀ o, (∀ bs, o = some bs → bs.map Prod.fst = p.vars) →
      RunEqT ρ x t K k Gm gk hS ι d (kL o) (kR o)) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.matchPat p v ι') kL)
      (.liftBind (CvOp.matchPat p v ι') kR) :=
  fun mL e σ hr => by
    change (OracleAdv.run _ (Prog.run (memH ρ) (kL (Pat.matchIn (mL.env ι') p v)) (mL, e))
        σ).map _ =
      OracleAdv.run _ (Prog.run (memH ρ) (kR (Pat.matchIn ((mL.erase [x]).env ι') p v))
        (mL.erase [x], e)) (σ, hS (mL.arr x))
    rw [hp mL]
    exact H _ (fun bs h => Pat.matchIn_vars _ p v bs h) mL e σ hr

theorem runEqT_sample {u : S.Ty} {kL : S.Car u → Prog S Imp α}
    {kR : S.Car u → Prog S (Imp.sum (collTImp S)) α}
    (H : ∀ v, RunEqT ρ x t K k Gm gk hS ι d (kL v) (kR v)) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.sample u) kL)
      (.liftBind (CvOp.sample u) kR) :=
  fun mL e σ hr => by
    change ((S.dist u).bind fun v => OracleAdv.run _ (Prog.run (memH ρ) (kL v) (mL, e)) σ).map _ =
      (S.dist u).bind fun v => OracleAdv.run _ (Prog.run (memH ρ) (kR v) (mL.erase [x], e))
        (σ, hS (mL.arr x))
    rw [PMF.map_bind]
    exact congrArg _ (funext fun v => H v mL e σ hr)

theorem runEqT_find {q : FindQ S} {ι' : IdxEnv} {kL : Option (ℕ × List ℕ) → Prog S Imp α}
    {kR : Option (ℕ × List ℕ) → Prog S (Imp.sum (collTImp S)) α}
    (hq : ∀ mL : Mem S, q.dist ρ (mL.erase [x]) ι' = q.dist ρ mL ι')
    (H : ∀ o, RunEqT ρ x t K k Gm gk hS ι d (kL o) (kR o)) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.find q ι') kL)
      (.liftBind (CvOp.find q ι') kR) :=
  fun mL e σ hr => by
    change ((q.dist ρ mL ι').bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kL o) (mL, e)) σ).map _ =
      (q.dist ρ (mL.erase [x]) ι').bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR o) (mL.erase [x], e)) (σ, hS (mL.arr x))
    rw [hq mL, PMF.map_bind]
    exact congrArg _ (funext fun o => H o mL e σ hr)

theorem runEqT_get {tb : S.TblName} {ps : List (Pat S)} {cnd : Exp S} {ι' : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S Imp α}
    {kR : Option (List (Var × Val S)) → Prog S (Imp.sum (collTImp S)) α}
    (hq : ∀ mL : Mem S, getDist (mL.erase [x]) ι' tb ps cnd = getDist mL ι' tb ps cnd)
    (H : ∀ o, (∀ bs, o = some bs → bs.map Prod.fst = Pat.varsList ps) →
      RunEqT ρ x t K k Gm gk hS ι d (kL o) (kR o)) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.get tb ps cnd ι') kL)
      (.liftBind (CvOp.get tb ps cnd ι') kR) :=
  fun mL e σ hr => by
    change ((getDist mL ι' tb ps cnd).bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kL o) (mL, e)) σ).map _ =
      (getDist (mL.erase [x]) ι' tb ps cnd).bind fun o =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR o) (mL.erase [x], e)) (σ, hS (mL.arr x))
    rw [hq mL, PMF.map_bind]
    refine pmf_bind_congr_on_support _ fun o ho => H o (fun bs h => ?_) mL e σ hr
    subst h
    obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
    exact Pat.matchList_vars _ ps ent bs hm

/-- A call of an import of `K` is answered by `K` on both sides. -/
theorem runEqT_call {q : Imp.Op} {vs : List (Val S)} {kL : List (Val S) → Prog S Imp α}
    {kR : List (Val S) → Prog S (Imp.sum (collTImp S)) α}
    (H : ∀ a, RunEqT ρ x t K k Gm gk hS ι d (kL (Imp.answer q a)) (kR (Imp.answer q a))) :
    RunEqT ρ x t K k Gm gk hS ι d (.liftBind (CvOp.call q vs) kL)
      (.liftBind (CvOp.call (Imp := Imp.sum (collTImp S)) (.inl q) vs) kR) :=
  fun mL e σ hr => by
    change ((K.oracle k σ (Imp.query q vs)).bind fun z =>
        OracleAdv.run _ (Prog.run (memH ρ) (kL (Imp.answer q z.1)) (mL, e)) z.2).map _ =
      ((K.oracle k σ (Imp.query q vs)).map fun z => (Sum.inl z.1, (z.2, hS (mL.arr x)))).bind
        fun z => OracleAdv.run _ (Prog.run (memH ρ)
          (kR ((Imp.sum (collTImp S)).answer (.inl q) z.1)) (mL.erase [x], e)) z.2
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun z => H z.1 mL e z.2 hr)

/-- The draws of the first activation, of variables other than `x`, on both sides. -/
theorem runEqT_initFold {p : Prog S Imp α} {q : Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k Gm gk hS ι d p q) :
    ∀ l : List (Var × S.Ty), (∀ y ∈ l, y.1 ≠ x) →
      RunEqT ρ x t K k Gm gk hS ι d (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => p)
        (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => q)
  | [], _ => H
  | y :: l, h => runEqT_sample fun _ => runEqT_write (by simpa using h y (by simp))
      (runEqT_initFold H l fun y' hy' => h y' (by simp [hy']))

/-- A term without `x` has the same values at a memory and at the memory without `x`. -/
theorem evalList_erase_x (ι' : IdxEnv) (ms : List (Exp S)) (h : Exp.occursList x ms = false)
    (mL : Mem S) : Exp.evalList ((mL.erase [x]).env ι') ms = Exp.evalList (mL.env ι') ms :=
  Exp.evalList_congr (e := (mL.erase [x]).env ι') (e' := mL.env ι') rfl rfl ms fun y hy =>
    Mem.env_congr ι' (Mem.erase_arr_of_not_mem _ _ _ (by
    simp only [List.mem_singleton]
    rintro rfl
    rw [h] at hy
    cases hy))

/-- `evalList_erase_x` on one term. -/
theorem evalList_erase_x₁ (ι' : IdxEnv) (m : Exp S) (h : m.occurs x = false) (mL : Mem S) :
    Exp.evalList ((mL.erase [x]).env ι') [m] = Exp.evalList (mL.env ι') [m] :=
  evalList_erase_x ι' [m] (by simp [Exp.occursList, h]) mL

end RunEqT

/-! ## The draws and the tests -/

section DrawTest

variable {ρ : ParamVal} {x : Var} {t : S.Ty} {Imp : ImpSig S} {K : KeyedGame Imp.Q Imp.A}
  {k : K.Key} {ι : IdxEnv} {α : Type} {d : Prop}

/-- Reading back a written value. -/
theorem decX_update (a : List ℕ → Option (Val S)) (sl : List ℕ) (v : S.Car t) :
    decX t (Function.update a sl (some ⟨t, v⟩)) = Function.update (decX t a) sl (some v) := by
  funext s'
  by_cases hs : s' = sl
  · subst hs
    simp [decX, valDec]
  · simp [decX, Function.update_of_ne hs]

/-- **The draw against the test game.** The draw of `x` at the indices of the call, and the call
of the draw of the test game at the indices `cur` naming them. -/
theorem runEqT_draw (f : Option S.Fn) {c : Val S → Val S} {cur : List RepIdx}
    (hcur : cur.map ι.get = ι.vals)
    {kL : Unit → Prog S Imp α} {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k (collTReal (S.dist t) (fnVal t f) c) () (decX t) ι True (kL ())
      (kR ())) :
    RunEqT ρ x t K k (collTReal (S.dist t) (fnVal t f) c) () (decX t) ι d
      (.liftBind (CvOp.sample t) fun v => .liftBind (CvOp.write ι.vals [(x, ⟨t, v⟩)]) kL)
      (.liftBind (CvOp.read (cur.map Exp.idx) ι) fun vs =>
        .liftBind (CvOp.call (Imp := Imp.sum (collTImp S)) (.inr .draw) vs) fun rs =>
          .liftBind (CvOp.write ι.vals ([].zip rs)) kR) :=
  fun mL e σ _ => by
    change ((S.dist t).bind fun v => OracleAdv.run _ (Prog.run (memH ρ) (kL ())
        (mL.write ι.vals [(x, ⟨t, v⟩)], e)) σ).map _ =
      (((S.dist t).map fun v => (false, Function.update (decX t (mL.arr x))
          ((Exp.evalList ((mL.erase [x]).env ι) (cur.map Exp.idx)).map S.valIdx) (some v))).map
        fun y => (Sum.inr y.1, (σ, y.2))).bind fun y =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR ()) (mL.erase [x], e)) y.2
    rw [evalList_idx_mem, hcur, PMF.map_comp, PMF.bind_map]
    refine (PMF.map_bind _ _ _).trans (congrArg _ (funext fun v => ?_))
    have ha : (mL.write ι.vals [(x, ⟨t, v⟩)]).arr x =
        Function.update (mL.arr x) ι.vals (some ⟨t, v⟩) := by
      simp [Mem.write]
    have h := H (mL.write ι.vals [(x, ⟨t, v⟩)]) e σ fun _ => ⟨v, by rw [ha]; simp⟩
    rw [Mem.erase_write_of_mem [x] ι.vals _ mL (by simp), ha, decX_update] at h
    exact h

/-- The value of `f(x[ĩ])` at a memory holding `v` at `x[ι]`. -/
theorem eval_fArg (f : Option S.Fn) {cur : List RepIdx} (hcur : cur.map ι.get = ι.vals)
    {mL : Mem S} {v : S.Car t} (hv : mL.arr x ι.vals = some ⟨t, v⟩) :
    (fArg f (.var x (cur.map Exp.idx))).eval (mL.env ι) = fnVal t f v := by
  have hrd : (mL.env ι).read x (Exp.evalList (mL.env ι) (cur.map Exp.idx)) = ⟨t, v⟩ := by
    change (mL.arr x ((Exp.evalList (mL.env ι) (cur.map Exp.idx)).map S.valIdx)).getD _ = _
    rw [evalList_idx_mem, hcur, hv]
    rfl
  cases f with
  | none => exact hrd
  | some fF =>
    change S.interp fF [(mL.env ι).read x (Exp.evalList (mL.env ι) (cur.map Exp.idx))] = _
    rw [hrd]
    rfl

/-- **The test against the test game.** The test `z <- eq(f(x[ĩ]), M)` at the indices of the
call, from a memory holding `x` there, writes what the test of the test game answers. -/
theorem runEqT_test {sy : CollSyms S} (f : Option S.Fn) {c : Val S → Val S}
    (hsy : sy.EqFn t f c) {cur : List RepIdx}
    (hcur : cur.map ι.get = ι.vals) {z : Var} {M : Exp S} (hz : z ≠ x) (hM : M.occurs x = false)
    {kL : Unit → Prog S Imp α} {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k (collTReal (S.dist t) (fnVal t f) c) () (decX t) ι True (kL ())
      (kR ())) :
    RunEqT ρ x t K k (collTReal (S.dist t) (fnVal t f) c) () (decX t) ι True
      (.liftBind (CvOp.read [.app sy.eqF [fArg f (.var x (cur.map Exp.idx)), M]] ι) fun vs =>
        .liftBind (CvOp.write ι.vals [(z, vs.headD S.dfltVal)]) kL)
      (.liftBind (CvOp.read (cur.map Exp.idx ++ [M]) ι) fun vs =>
        .liftBind (CvOp.call (Imp := Imp.sum (collTImp S)) (.inr .test) vs) fun rs =>
          .liftBind (CvOp.write ι.vals ([z].zip rs)) kR) :=
  fun mL e σ hr => by
    obtain ⟨v, hv⟩ := hr trivial
    have hval : (Exp.evalList (mL.env ι) [.app sy.eqF [fArg f (.var x (cur.map Exp.idx)), M]]).headD
        S.dfltVal = S.boolVal (decide (fnVal t f v = c (M.eval (mL.env ι)))) := by
      simp only [Exp.evalList, Exp.eval, List.headD_cons]
      have hq : S.interp sy.eqF [fnVal t f v, M.eval (mL.env ι)] = _ := hsy v _
      rw [← hq, ← eval_fArg f hcur hv]
    have hw := runEqT_write (ĩ := ι.vals) (bs := [(z, S.boolVal (decide (fnVal t f v =
      c (M.eval (mL.env ι)))))]) (kL := kL) (kR := kR) (d := True) (by simpa using hz) H
    have hL := hw mL e σ hr
    refine Eq.trans ?_ (hL.trans ?_)
    · change (OracleAdv.run _ (Prog.run (memH ρ) (kL ()) (mL.write ι.vals
        [(z, (Exp.evalList (mL.env ι) [.app sy.eqF [fArg f (.var x (cur.map Exp.idx)), M]]).headD
          S.dfltVal)], e)) σ).map _ = _
      rw [hval]
      rfl
    · change _ = (((collTReal (S.dist t) (fnVal t f) c).oracle () (decX t (mL.arr x))
          (.test (((Exp.evalList ((mL.erase [x]).env ι) (cur.map Exp.idx ++ [M])).dropLast).map
            S.valIdx) ((Exp.evalList ((mL.erase [x]).env ι) (cur.map Exp.idx ++ [M])).getLastD
              S.dfltVal))).map fun y => (Sum.inr y.1, (σ, y.2))).bind fun y =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR ()) ((mL.erase [x]).write ι.vals
          ([z].zip ((Imp.sum (collTImp S)).answer (.inr .test) y.1)), e)) y.2
      have hd : decX t (mL.arr x) ι.vals = some v := by simp [decX, hv, valDec]
      have hMe : M.eval ((mL.erase [x]).env ι) = M.eval (mL.env ι) := by
        simpa [Exp.evalList] using evalList_erase_x₁ ι M hM mL
      simp only [Exp.evalList_append, hMe, Exp.evalList,
        List.dropLast_concat, List.getLastD_concat, evalList_idx_mem, hcur, collTReal, hd, collTAns,
        PMF.pure_map, PMF.pure_bind]
      rfl

/-- **The draw against the failing test game**: the call of the draw changes nothing. -/
theorem runEqT_draw_ideal {pL : Prog S Imp α} {cur : List RepIdx}
    {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k (collTIdeal S) () (fun _ => ()) ι d pL (kR ())) :
    RunEqT ρ x t K k (collTIdeal S) () (fun _ => ()) ι d pL
      (.liftBind (CvOp.read (cur.map Exp.idx) ι) fun vs =>
        .liftBind (CvOp.call (Imp := Imp.sum (collTImp S)) (.inr .draw) vs) fun rs =>
          .liftBind (CvOp.write ι.vals ([].zip rs)) kR) :=
  fun mL e σ hr => by
    refine (H mL e σ hr).trans ?_
    change _ = ((PMF.pure (false, ())).map fun y => (Sum.inr y.1, (σ, y.2))).bind fun y =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR ()) (mL.erase [x], e)) y.2
    rw [PMF.pure_map, PMF.pure_bind]
    rfl

/-- **The test against the failing test game**: `z <- false()` and the call of the test write
the same value. -/
theorem runEqT_test_ideal {sy : CollSyms S} (hsy : sy.Valid) {z : Var} {ms : List (Exp S)}
    (hz : z ≠ x) {kL : Unit → Prog S Imp α} {kR : Unit → Prog S (Imp.sum (collTImp S)) α}
    (H : RunEqT ρ x t K k (collTIdeal S) () (fun _ => ()) ι d (kL ()) (kR ())) :
    RunEqT ρ x t K k (collTIdeal S) () (fun _ => ()) ι d
      (.liftBind (CvOp.read [.app sy.falseF []] ι) fun vs =>
        .liftBind (CvOp.write ι.vals [(z, vs.headD S.dfltVal)]) kL)
      (.liftBind (CvOp.read ms ι) fun vs =>
        .liftBind (CvOp.call (Imp := Imp.sum (collTImp S)) (.inr .test) vs) fun rs =>
          .liftBind (CvOp.write ι.vals ([z].zip rs)) kR) :=
  fun mL e σ hr => by
    have hw := runEqT_write (ĩ := ι.vals) (bs := [(z, S.boolVal false)]) (kL := kL) (kR := kR)
      (by simpa using hz) H
    have hL := hw mL e σ hr
    refine Eq.trans ?_ (hL.trans ?_)
    · change (OracleAdv.run _ (Prog.run (memH ρ) (kL ()) (mL.write ι.vals
        [(z, (Exp.evalList (mL.env ι) [.app sy.falseF []]).headD S.dfltVal)], e)) σ).map _ = _
      simp only [Exp.evalList, Exp.eval, List.headD_cons, hsy.2]
      rfl
    · change _ = ((PMF.pure (false, ())).map fun y => (Sum.inr y.1, (σ, y.2))).bind fun y =>
        OracleAdv.run _ (Prog.run (memH ρ) (kR ()) ((mL.erase [x]).write ι.vals
          ([z].zip ((Imp.sum (collTImp S)).answer (.inr .test) y.1)), e)) y.2
      rw [PMF.pure_map, PMF.pure_bind]
      rfl

end DrawTest

/-! ## Coupled runs of bodies -/

section Bodies

variable {ρ : ParamVal} {Imp : ImpSig S} {K : KeyedGame Imp.Q Imp.A} {k : K.Key} {ι : IdxEnv}
  (sy : CollSyms S) (x : Var) (f : Option S.Fn) (t : S.Ty)

/-- The context keeps the branch conditions of a `find`. -/
theorem Branches.query_collTCtx (cur : List RepIdx) :
    ∀ bs : Branches S Imp, (Branches.collTCtx sy x f cur bs).query = bs.query
  | .nil => rfl
  | .cons us defd b _ rest => by
    simp only [Branches.collTCtx, Branches.query, Branches.query_collTCtx cur rest]

/-- The result keeps the branch conditions of a `find`. -/
theorem Branches.query_collTFalse :
    ∀ bs : Branches S Imp, (Branches.collTFalse sy x f bs).query = bs.query
  | .nil => rfl
  | .cons us defd b _ rest => by
    simp only [Branches.collTFalse, Branches.query, Branches.query_collTFalse rest]

/-- The conditions of the branches of a `find` passing the side condition do not read `x`, and
`x` is not an index variable of them. -/
theorem Branches.collTOk_query : ∀ bs : Branches S Imp, Branches.collTOk sy x f t bs = true →
    ∀ br ∈ bs.query,
      (∀ y, (br.2.1.any (fun d => d.1 == y || Exp.occursList y d.2) || br.2.2.occurs y) = true →
        y ≠ x) ∧ ∀ u ∈ br.1, u.1 ≠ x
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd b kb rest, hok, br, hbr => by
    simp only [Branches.collTOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · grind
    · exact Branches.collTOk_query rest hok.2 br hbr

/-- The index variables of a branch of a `find` passing the side condition are not `x`. -/
theorem Branches.collTOk_vars (bs : Branches S Imp) (hok : Branches.collTOk sy x f t bs = true)
    (j : ℕ) (u : Var × ParamId) (hu : u ∈ bs.vars j) : u.1 ≠ x := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    simp only [hq, Option.map_some, Option.getD_some] at hu
    exact (Branches.collTOk_query sy x f t bs hok br (List.mem_of_getElem? hq)).2 u hu

/-- A pattern without `x` matches alike at a memory and at the memory without `x`. -/
theorem matchIn_erase_x (ι' : IdxEnv) (p : Pat S) (v : Val S) (hp : p.occurs x = false)
    (mL : Mem S) : Pat.matchIn ((mL.erase [x]).env ι') p v = Pat.matchIn (mL.env ι') p v :=
  Pat.matchIn_congr (e := (mL.erase [x]).env ι') (e' := mL.env ι') rfl rfl p _ fun y hy =>
    Mem.env_congr ι' (Mem.erase_arr_of_not_mem _ _ _ (by
      simp only [List.mem_singleton]
      rintro rfl
      rw [hp] at hy
      cases hy))

/-- The reads of `x` allowed by the check of call-local variables in a test. -/
theorem locOk_test {cur : List RepIdx} {L : List Var} {ix : List (Exp S)} {M : Exp S}
    (h : (Exp.app sy.eqF [fArg f (.var x ix), M]).locOk [x] cur L = true) :
    x ∈ L ∧ ix = cur.map Exp.idx := by
  cases f <;> simp_all [fArg, Exp.locOk, Exp.locOkList, locRd]

mutual

/-- **The runs of a body passing the side condition** against the test game of the draws of `x`:
the body, from a memory holding `x` at the indices of the call when `x` is defined on the path,
and its context, under the replication indices `cur` naming the indices of the call. -/
theorem Body.runEqT_real {c : Val S → Val S} (hsy : sy.EqFn t f c) {cur : List RepIdx}
    (hcur : cur.map ι.get = ι.vals) :
    ∀ (b : Body S Imp) (L : List Var), Body.collTOk sy x f t b = true →
      b.locB [x] cur L = true →
      RunEqT ρ x t K k (collTReal (S.dist t) (fnVal t f) c) () (decX t) ι (x ∈ L) (b.lower ρ ι)
        ((Body.collTCtx sy x f cur b).lower ρ ι)
  | .ret ms n, L, hok, _ => by
    simp only [Body.collTOk, Bool.not_eq_true'] at hok
    simp only [Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x ι ms hok) fun _ => runEqT_pure _
  | .yield, _, _, _ => runEqT_pure _
  | .abort _, _, _, _ => by
    simp only [Body.collTCtx, Body.lower]
    exact runEqT_event (runEqT_pure _)
  | .sample y u kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hok
    simp only [Body.locB] at hloc
    have ih := Body.runEqT_real hsy hcur kb (y :: L) hok.2 hloc
    by_cases hy : y = x
    · subst hy
      have hu : u = t := hok.1.resolve_left (not_not.2 rfl)
      subst hu
      simp only [Body.collTCtx, ↓reduceIte, Body.lower]
      have h := runEqT_draw (d := y ∈ L) (kL := fun _ => Body.lower ρ ι kb)
        (kR := fun _ => Body.lower ρ ι (Body.collTCtx sy y f cur kb)) f hcur
        (runEqT_mono (fun _ => trivial) ih)
      exact h
    · simp only [Body.collTCtx, hy, ↓reduceIte, Body.lower]
      exact runEqT_sample fun _ => runEqT_write (by simpa using hy)
        (runEqT_mono (fun h => (List.mem_cons.1 h).resolve_left fun e => hy e.symm) ih)
  | .assign z m kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hz, hm⟩, hk⟩ := hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    have ih := Body.runEqT_real hsy hcur kb (z :: L) hk hloc.2
    rcases hta : testArg? sy x f m with _ | ⟨ix, M⟩
    · simp only [hta, Bool.not_eq_true'] at hm
      simp only [Body.collTCtx, hta, Body.lower]
      exact runEqT_read (evalList_erase_x₁ ι m hm) fun _ => runEqT_write (by simpa using hz)
        (runEqT_mono (fun h => (List.mem_cons.1 h).resolve_left fun e => hz e.symm) ih)
    · simp only [hta, Bool.and_eq_true, Bool.not_eq_true'] at hm
      have hme := eq_of_testArg hta
      obtain ⟨hxL, hix⟩ := locOk_test sy x f (hme ▸ hloc.1)
      subst hix
      simp only [Body.collTCtx, hta, Body.lower]
      rw [hme]
      have h := runEqT_test (kL := fun _ => Body.lower ρ ι kb)
        (kR := fun _ => Body.lower ρ ι (Body.collTCtx sy x f cur kb)) f hsy hcur hz hm.2
        (runEqT_mono (fun _ => trivial) ih)
      exact runEqT_mono (fun _ => hxL) h
  | .letPat p m k₁ k₂, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    refine runEqT_read (evalList_erase_x₁ ι m hm) fun _ =>
      runEqT_matchPat (matchIn_erase_x x ι p _ hpo) fun o ho => ?_
    cases o with
    | some bs =>
      refine runEqT_write (fun b hb he => ?_) (Body.runEqT_real hsy hcur k₁ L hk₁ hloc.1.2)
      have hbp : b.1 ∈ p.vars := ho bs rfl ▸ List.mem_map_of_mem hb
      rw [he] at hbp
      simp [hbp] at hpv
    | none => exact Body.runEqT_real hsy hcur k₂ L hk₂ hloc.2
  | .setCell cl m kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x₁ ι m hok.1) fun _ =>
      runEqT_setCell (Body.runEqT_real hsy hcur kb L hok.2 hloc.2)
  | .ite cnd k₁ k₂, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    refine runEqT_read (evalList_erase_x₁ ι cnd hok.1.1) fun vs => ?_
    split
    · exact Body.runEqT_real hsy hcur k₁ L hok.1.2 hloc.1.2
    · exact Body.runEqT_real hsy hcur k₂ L hok.2 hloc.2
  | .find bs kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true] at hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    have hq := Branches.collTOk_query sy x f t bs hok.1
    simp only [Body.collTCtx, Body.lower]
    rw [Branches.query_collTCtx]
    refine runEqT_find (fun mL => FindQ.dist_congr (Mem.erase_agree [x] mL) ρ bs.query ι
      fun br hbr y hy => by simpa using (hq br hbr).1 y hy) fun o => ?_
    cases o with
    | none => exact Body.runEqT_real hsy hcur kb L hok.2 hloc.2
    | some jv =>
      have hv : (Branches.collTCtx sy x f cur bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_collTCtx]
      dsimp only
      rw [hv]
      refine runEqT_write (fun b hb => ?_)
        (Branches.runEqT_real hsy hcur bs jv.1 L hok.1 hloc.1)
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact Branches.collTOk_vars sy x f t bs hok.1 _ u hu
  | .event ev ms kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x ι ms hok.1) fun _ =>
      runEqT_event (Body.runEqT_real hsy hcur kb L hok.2 hloc.2)
  | .insert tb ms kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x ι ms hok.1) fun _ =>
      runEqT_insert (Body.runEqT_real hsy hcur kb L hok.2 hloc.2)
  | .get tb ps cnd k₁ k₂, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    refine runEqT_get (fun mL => getDist_congr (Mem.erase_agree [x] mL) ι tb ps cnd
      fun y hy => ?_) fun o ho => ?_
    · simp only [List.mem_singleton]
      rintro rfl
      simp only [hco, Bool.or_false, List.any_eq_true] at hy
      obtain ⟨p, hp, hpy⟩ := hy
      exact hpo p hp hpy
    · cases o with
      | some bs =>
        refine runEqT_write (fun b hb he => ?_) (Body.runEqT_real hsy hcur k₁ L hk₁ hloc.1.2)
        have hbp : b.1 ∈ Pat.varsList ps := ho bs rfl ▸ List.mem_map_of_mem hb
        rw [he] at hbp
        simp [hbp] at hpv
      | none => exact Body.runEqT_real hsy hcur k₂ L hk₂ hloc.2
  | .call xs q ms kb, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hxs, hms⟩, hk⟩ := hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    refine runEqT_read (evalList_erase_x ι ms hms) fun _ => runEqT_call fun _ =>
      runEqT_write (fun b hb he => ?_) (Body.runEqT_real hsy hcur kb L hk hloc.2)
    have hbx := (List.of_mem_zip hb).1
    rw [he] at hbx
    simp [hbx] at hxs
  | .hybrid i n b₁ b₀, L, hok, hloc => by
    simp only [Body.collTOk, Bool.and_eq_true] at hok
    simp only [Body.locB, Bool.and_eq_true] at hloc
    simp only [Body.collTCtx, Body.lower]
    split
    · exact Body.runEqT_real hsy hcur b₁ L hok.1 hloc.1
    · exact Body.runEqT_real hsy hcur b₀ L hok.2 hloc.2

/-- `Body.runEqT_real` on the branches of a `find`. -/
theorem Branches.runEqT_real {c : Val S → Val S} (hsy : sy.EqFn t f c) {cur : List RepIdx}
    (hcur : cur.map ι.get = ι.vals) :
    ∀ (bs : Branches S Imp) (j : ℕ) (L : List Var), Branches.collTOk sy x f t bs = true →
      Branches.locB [x] cur L bs = true →
      RunEqT ρ x t K k (collTReal (S.dist t) (fnVal t f) c) () (decX t) ι (x ∈ L)
        (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.collTCtx sy x f cur bs) j)
  | .nil, _, _, _, _ => runEqT_pure _
  | .cons us _ _ kb _, 0, L, hok, hloc => by
    simp only [Branches.collTOk, Bool.and_eq_true] at hok
    simp only [Branches.locB, Bool.and_eq_true] at hloc
    have hus : ∀ u ∈ us, u.1 ≠ x := fun u hu he => by
      have h := hok.1.1.1.1
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
      exact h u hu he
    refine runEqT_mono (fun h => ?_) (Body.runEqT_real hsy hcur kb _ hok.1.2 hloc.1.2)
    rcases List.mem_append.1 h with h | h
    · obtain ⟨u, hu, he⟩ := List.mem_map.1 h
      exact absurd he (hus u hu)
    · exact h
  | .cons _ _ _ _ rest, j + 1, L, hok, hloc => by
    simp only [Branches.collTOk, Bool.and_eq_true] at hok
    simp only [Branches.locB, Bool.and_eq_true] at hloc
    exact Branches.runEqT_real hsy hcur rest j L hok.2 hloc.2

end

mutual

/-- **The runs of the result and of the context** against the failing test game, of a body
passing the side condition, under any replication indices `cur`. -/
theorem Body.runEqT_ideal (hsy : sy.Valid) (cur : List RepIdx) :
    ∀ b : Body S Imp, Body.collTOk sy x f t b = true →
      RunEqT ρ x t K k (collTIdeal S) () (fun _ => ()) ι False
        ((Body.collTFalse sy x f b).lower ρ ι) ((Body.collTCtx sy x f cur b).lower ρ ι)
  | .ret ms n, hok => by
    simp only [Body.collTOk, Bool.not_eq_true'] at hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x ι ms hok) fun _ => runEqT_pure _
  | .yield, _ => runEqT_pure _
  | .abort _, _ => by
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    exact runEqT_event (runEqT_pure _)
  | .sample y u kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true] at hok
    have ih := Body.runEqT_ideal hsy cur kb hok.2
    by_cases hy : y = x
    · simp only [Body.collTFalse, Body.collTCtx, hy, ↓reduceIte, Body.lower]
      have h := runEqT_draw_ideal (cur := cur)
        (kR := fun _ => Body.lower ρ ι (Body.collTCtx sy x f cur kb)) ih
      exact h
    · simp only [Body.collTFalse, Body.collTCtx, hy, ↓reduceIte, Body.lower]
      exact runEqT_sample fun _ => runEqT_write (by simpa using hy) ih
  | .assign z m kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    obtain ⟨⟨hz, hm⟩, hk⟩ := hok
    have ih := Body.runEqT_ideal hsy cur kb hk
    rcases hta : testArg? sy x f m with _ | ⟨ix, M⟩
    · simp only [hta, Bool.not_eq_true'] at hm
      simp only [Body.collTFalse, Body.collTCtx, hta, Body.lower]
      exact runEqT_read (evalList_erase_x₁ ι m hm) fun _ => runEqT_write (by simpa using hz) ih
    · simp only [Body.collTFalse, Body.collTCtx, hta, Body.lower]
      have h := runEqT_test_ideal (kL := fun _ => Body.lower ρ ι (Body.collTFalse sy x f kb))
        (kR := fun _ => Body.lower ρ ι (Body.collTCtx sy x f cur kb)) (ms := ix ++ [M]) hsy hz ih
      exact h
  | .letPat p m k₁ k₂, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    refine runEqT_read (evalList_erase_x₁ ι m hm) fun _ =>
      runEqT_matchPat (matchIn_erase_x x ι p _ hpo) fun o ho => ?_
    cases o with
    | some bs =>
      refine runEqT_write (fun b hb he => ?_) (Body.runEqT_ideal hsy cur k₁ hk₁)
      have hbp : b.1 ∈ p.vars := ho bs rfl ▸ List.mem_map_of_mem hb
      rw [he] at hbp
      simp [hbp] at hpv
    | none => exact Body.runEqT_ideal hsy cur k₂ hk₂
  | .setCell cl m kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x₁ ι m hok.1) fun _ =>
      runEqT_setCell (Body.runEqT_ideal hsy cur kb hok.2)
  | .ite cnd k₁ k₂, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    refine runEqT_read (evalList_erase_x₁ ι cnd hok.1.1) fun vs => ?_
    split
    · exact Body.runEqT_ideal hsy cur k₁ hok.1.2
    · exact Body.runEqT_ideal hsy cur k₂ hok.2
  | .find bs kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true] at hok
    have hq := Branches.collTOk_query sy x f t bs hok.1
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    rw [Branches.query_collTCtx, Branches.query_collTFalse]
    refine runEqT_find (fun mL => FindQ.dist_congr (Mem.erase_agree [x] mL) ρ bs.query ι
      fun br hbr y hy => by simpa using (hq br hbr).1 y hy) fun o => ?_
    cases o with
    | none => exact Body.runEqT_ideal hsy cur kb hok.2
    | some jv =>
      have hv : (Branches.collTCtx sy x f cur bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_collTCtx]
      have hv' : (Branches.collTFalse sy x f bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_collTFalse]
      dsimp only
      rw [hv, hv']
      refine runEqT_write (fun b hb => ?_) (Branches.runEqT_ideal hsy cur bs jv.1 hok.1)
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact Branches.collTOk_vars sy x f t bs hok.1 _ u hu
  | .event ev ms kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x ι ms hok.1) fun _ =>
      runEqT_event (Body.runEqT_ideal hsy cur kb hok.2)
  | .insert tb ms kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    exact runEqT_read (evalList_erase_x ι ms hok.1) fun _ =>
      runEqT_insert (Body.runEqT_ideal hsy cur kb hok.2)
  | .get tb ps cnd k₁ k₂, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    refine runEqT_get (fun mL => getDist_congr (Mem.erase_agree [x] mL) ι tb ps cnd
      fun y hy => ?_) fun o ho => ?_
    · simp only [List.mem_singleton]
      rintro rfl
      simp only [hco, Bool.or_false, List.any_eq_true] at hy
      obtain ⟨p, hp, hpy⟩ := hy
      exact hpo p hp hpy
    · cases o with
      | some bs =>
        refine runEqT_write (fun b hb he => ?_) (Body.runEqT_ideal hsy cur k₁ hk₁)
        have hbp : b.1 ∈ Pat.varsList ps := ho bs rfl ▸ List.mem_map_of_mem hb
        rw [he] at hbp
        simp [hbp] at hpv
      | none => exact Body.runEqT_ideal hsy cur k₂ hk₂
  | .call xs q ms kb, hok => by
    simp only [Body.collTOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hxs, hms⟩, hk⟩ := hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    refine runEqT_read (evalList_erase_x ι ms hms) fun _ => runEqT_call fun _ =>
      runEqT_write (fun b hb he => ?_) (Body.runEqT_ideal hsy cur kb hk)
    have hbx := (List.of_mem_zip hb).1
    rw [he] at hbx
    simp [hbx] at hxs
  | .hybrid i n b₁ b₀, hok => by
    simp only [Body.collTOk, Bool.and_eq_true] at hok
    simp only [Body.collTFalse, Body.collTCtx, Body.lower]
    split
    · exact Body.runEqT_ideal hsy cur b₁ hok.1
    · exact Body.runEqT_ideal hsy cur b₀ hok.2

/-- `Body.runEqT_ideal` on the branches of a `find`. -/
theorem Branches.runEqT_ideal (hsy : sy.Valid) (cur : List RepIdx) :
    ∀ (bs : Branches S Imp) (j : ℕ), Branches.collTOk sy x f t bs = true →
      RunEqT ρ x t K k (collTIdeal S) () (fun _ => ()) ι False
        (Branches.lowerAt ρ ι (Branches.collTFalse sy x f bs) j)
        (Branches.lowerAt ρ ι (Branches.collTCtx sy x f cur bs) j)
  | .nil, _, _ => runEqT_pure _
  | .cons _ _ _ kb _, 0, hok => by
    simp only [Branches.collTOk, Bool.and_eq_true] at hok
    exact Body.runEqT_ideal hsy cur kb hok.1.2
  | .cons _ _ _ _ rest, j + 1, hok => by
    simp only [Branches.collTOk, Bool.and_eq_true] at hok
    exact Branches.runEqT_ideal hsy cur rest j hok.2

end

end Bodies

/-! ## The outer steps -/

section Outer

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)
  (sy : CollSyms S) (x : Var) (t : S.Ty) (f : Option S.Fn)

/-- Erasing two lists of variables, in either order. -/
theorem Mem.erase_erase_comm (xs ys : List Var) (m : Mem S) :
    (m.erase xs).erase ys = (m.erase ys).erase xs := by
  rw [Mem.erase_erase, Mem.erase_erase]
  simp only [Mem.erase, Mem.mk.injEq, and_true]
  funext y
  simp [or_comm]

/-- A guard without `x` holds alike at a memory and at the memory without `x`. -/
theorem guardHolds_erase_x (M : Mem S) (ι' : IdxEnv) :
    ∀ g : List (Exp S), Exp.occursList x g = false →
      (M.erase [x]).guardHolds ι' g = M.guardHolds ι' g
  | [], _ => rfl
  | c :: g, hg => by
    simp only [Exp.occursList, Bool.or_eq_false_iff] at hg
    have hc : c.eval ((M.erase [x]).env ι') = c.eval (M.env ι') := by
      simpa [Exp.evalList] using evalList_erase_x₁ ι' c hg.1 M
    have ih := guardHolds_erase_x M ι' g hg.2
    simp only [Mem.guardHolds, List.all_cons, hc] at ih ⊢
    rw [ih]

/-- **Coupled activations of a package with its bodies mapped and of its context.** When the
draws of the first activation and the guards do not touch `x`, and the bodies of the instances
available at `s` mapped by `T` run as their contexts against a test game, the activation of the
context over the sum of `K` with the test game, from the memory without `x` and the state read off
the array of `x`, is the image of the activation of the mapped package. -/
theorem actDistK_collTCtx (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (Gm : KeyedGame (CollTQ S) Bool) (gk : Gm.Key) (hS : (List ℕ → Option (Val S)) → Gm.State)
    (K : KeyedGame Imp.Q Imp.A) (hinit : ∀ y ∈ P.init, y.1 ≠ x)
    (hg : ∀ av o ĩ ιg g, P.guard? ρ av o ĩ = some (ιg, g) → Exp.occursList x g = false)
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hbody : ∀ ι xs b cur, P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      ((∀ s' pre ι₀, s.avail s' pre = some ι₀ → ι₀.map Prod.fst = curOf P s') →
        cur = ι.map Prod.fst) →
      (∀ y ∈ xs, y.1 ≠ x) ∧ RunEqT ρ x t K k Gm gk hS ι False ((T b).lower ρ ι)
        ((Body.collTCtx sy x f cur b).lower ρ ι)) :
    (collTCtx sy x f P).actDistK ρ enc (K.sum Gm) (k, gk) s (m.erase [x]) (σ, hS (m.arr x)) a =
      ((P.mapBody T).actDistK ρ enc K k s m σ a).map fun z =>
        ((z.1.1, z.1.2.1.erase [x], (z.1.2.2, hS (z.1.2.1.arr x))), z.2) := by
  have hi0 : (collTCtx sy x f P).init = P.init := rfl
  have hi1 : (P.mapBody T).init = P.init := rfl
  unfold Pkg.actDistK
  rw [Pkg.inst?_mapBody, Pkg.guard?_mapBody, Pkg.guard?_collTCtx, hi0, hi1]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp [hsu, PMF.pure_map]
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases Pkg.inst?_collTCtx ρ sy x f P s.avail a.1 (enc.idx a.1 a.2.1) with
    ⟨h₁, h₂⟩ | ⟨ι, xs, b, cur, h₁, h₂, hc⟩
  · simp [h₁, h₂, PMF.pure_map]
  rcases hgd : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · simp [h₁, h₂, PMF.pure_map]
  obtain ⟨hxs, hrun⟩ := hbody ι xs b cur h₁ hc
  have hbs : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg a.1 a.2.2), bv.1 ≠ x := fun bv hbv he => by
    obtain ⟨xt, hxt, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
    exact hxs xt hxt (hxe.trans he)
  have hG : (((m.erase [x]).erase (P.init.map Prod.fst)).write ιg.vals
      ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g =
      ((m.erase (P.init.map Prod.fst)).write ιg.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g := by
    rw [Mem.erase_erase_comm, ← Mem.erase_write [x] _ _ _ (by simpa using hbs),
      guardHolds_erase_x x _ _ g (hg _ _ _ _ _ hgd)]
  simp only [h₁, h₂, Option.map_some, hG]
  split_ifs with hok
  · have hw := runEqT_write (ĩ := ι.vals) (kL := fun _ => (T b).lower ρ ι)
      (kR := fun _ => (Body.collTCtx sy x f cur b).lower ρ ι) hbs hrun
    have hC : RunEqT ρ x t K k Gm gk hS ι False
        ((P.mapBody T).callProg ρ s.started ι xs (enc.arg a.1 a.2.2) (T b))
        ((collTCtx sy x f P).callProg ρ s.started ι xs (enc.arg a.1 a.2.2)
          (Body.collTCtx sy x f cur b)) := by
      unfold Pkg.callProg Pkg.initProg
      cases s.started
      · exact runEqT_initFold hw P.init hinit
      · exact hw
    exact (congrArg (PMF.map _) (hC m [] σ fun h => h.elim).symm).trans
      (pmf_map_map_congr _ _ _ _ _ fun _ => rfl)
  · simp [PMF.pure_map]

/-- **The keyed step of a `drawVal` term.** The package over `K` and its context over the sum of
`K` with the test game of the draws of `x` realize each other at distance `0`: the array of `x`
moves into the state of the test game. -/
theorem Pkg.realizes_collTCtx_real {c : Val S → Val S} (hsy : sy.EqFn t f c) (P : Pkg S Imp I)
    (hok : drawValOk sy x f t P = true) (hImp : Imp.WellSized) (henc : enc.ArgsSized P)
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K)
      ((collTCtx sy x f P).sysOver ρ enc (K.sum (collTReal (S.dist t) (fnVal t f) c)))
      fun _ _ => 0 := by
  have hc := hok
  simp only [drawValOk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨hw, hinit⟩, -⟩, hall⟩, hl⟩ := hc
  have hP := P.wfB_sound hw
  have hg : ∀ av o ĩ ιg g, P.guard? ρ av o ĩ = some (ιg, g) → Exp.occursList x g = false := by
    intro av o ĩ ιg g hgd
    obtain ⟨xs, b, hd⟩ := Pkg.allDecl_guard? ρ _ P hall hgd
    simp only [collTDeclOk, Bool.and_eq_true, Bool.not_eq_true'] at hd
    exact hd.2
  have hμ : (K.sum (collTReal (S.dist t) (fnVal t f) c)).keyDist =
      K.keyDist.map fun k => (k, ()) := by
    change K.keyDist.bind (fun k => (PMF.pure ()).map fun g => (k, g)) = _
    simp only [PMF.pure_map]
    rfl
  have hG0 : (P.initMem.erase [x], (K.init, decX t (P.initMem.arr x))) =
      ((collTCtx sy x f P).initMem, (K.init, (collTReal (S.dist t) (fnVal t f) c).init)) := by
    rw [Pkg.initMem_erase]
    rfl
  refine Pkg.realizes_sysOver_of_act ρ enc P (collTCtx sy x f P) K
    (K.sum (collTReal (S.dist t) (fnVal t f) c)) (fun k => (k, ())) hμ
    (fun p => (p.1.erase [x], (p.2, decX t (p.1.arr x)))) rfl hG0 P.DenInv P.denInv_initSt
    (fun st o i a r hst hr => Pkg.den_body_inv ρ hP hImp henc hst o i a r hr) ?_
  intro k s m σ a hst
  have h := actDistK_collTCtx ρ enc sy x t f P id (collTReal (S.dist t) (fnVal t f) c) ()
    (decX t) K hinit hg k s m σ a
    fun ι xs b cur h₁ hc => by
      obtain ⟨g, hd⟩ := Pkg.allDecl_inst? ρ _ P hall h₁
      simp only [collTDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq] at hd
      obtain ⟨-, hn, -⟩ := Pkg.inst?_entry ρ hP hst h₁
      have hloc := Pkg.locB_inst? ρ hl hst h₁
      have hcur := IdxEnv.map_get ι hn
      have hcur' := hc (Pkg.avNames_of_denInv P hst)
      subst hcur'
      refine ⟨hd.1.2, runEqT_mono (fun h => ?_)
        (Body.runEqT_real sy x f t hsy hcur b _ hd.1.1 hloc)⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.1 h
      exact hd.1.2 y hy he
  rw [Pkg.mapBody_id] at h
  exact h

/-- **The keyless step of a `drawVal` term.** The context over the sum of `K` with the failing
test game and the result over `K` realize each other at distance `0`. -/
theorem Pkg.realizes_collTCtx_ideal (hsy : sy.Valid) (P : Pkg S Imp I)
    (hok : drawValOk sy x f t P = true) (K : KeyedGame Imp.Q Imp.A) :
    Realizes ((collTCtx sy x f P).sysOver ρ enc (K.sum (collTIdeal S)))
      ((collTFalse sy x f P).sysOver ρ enc K) fun _ _ => 0 := by
  have hc := hok
  simp only [drawValOk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨⟨-, hinit⟩, -⟩, hall⟩, -⟩ := hc
  have hg : ∀ av o ĩ ιg g, P.guard? ρ av o ĩ = some (ιg, g) → Exp.occursList x g = false := by
    intro av o ĩ ιg g hgd
    obtain ⟨xs, b, hd⟩ := Pkg.allDecl_guard? ρ _ P hall hgd
    simp only [collTDeclOk, Bool.and_eq_true, Bool.not_eq_true'] at hd
    exact hd.2
  have hμ : (K.sum (collTIdeal S)).keyDist = K.keyDist.map fun k => (k, ()) := by
    change K.keyDist.bind (fun k => (PMF.pure ()).map fun g => (k, g)) = _
    simp only [PMF.pure_map]
    rfl
  have hG0 : ((collTFalse sy x f P).initMem.erase [x], (K.init, ())) =
      ((collTCtx sy x f P).initMem, (K.init, (collTIdeal S).init)) := by
    rw [Pkg.initMem_erase]
    rfl
  have hact : ∀ k s m σ a, True →
      (collTCtx sy x f P).actDistK ρ enc (K.sum (collTIdeal S)) (k, ()) s (m.erase [x]) (σ, ())
        a = ((collTFalse sy x f P).actDistK ρ enc K k s m σ a).map fun z =>
          ((z.1.1, z.1.2.1.erase [x], (z.1.2.2, ())), z.2) := fun k s m σ a _ =>
    actDistK_collTCtx ρ enc sy x t f P (Body.collTFalse sy x f) (collTIdeal S) () (fun _ => ())
      K hinit hg k s m σ a fun ι xs b cur h₁ _ => by
        obtain ⟨g, hd⟩ := Pkg.allDecl_inst? ρ _ P hall h₁
        simp only [collTDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          beq_iff_eq] at hd
        exact ⟨hd.1.2, Body.runEqT_ideal sy x f t hsy cur b hd.1.1⟩
  have h := Pkg.realizes_sysOver_of_act ρ enc (collTFalse sy x f P) (collTCtx sy x f P) K
    (K.sum (collTIdeal S)) (fun k => (k, ())) hμ
    (fun p => ((p.1 : Mem S).erase [x], ((p.2 : K.State), ()))) rfl hG0 (fun _ => True)
    trivial (fun _ _ _ _ _ _ _ => trivial) hact
  intro ζ
  simpa using (h ζ).symm

end Outer

end CatCrypt.GameLang

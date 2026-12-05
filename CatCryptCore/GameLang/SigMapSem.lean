/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody
public import CatCryptCore.GameLang.SigMap
public import CatCryptCore.GameLang.Link
public import CatCryptCore.GameLang.CryptoPkgSide
public import CatCryptCore.Crypto.UCCoupling

/-!
# Conservative extensions of signatures

A signature map `CvSig.Map S S'` carries syntax only (`GameLang/SigMap.lean`). A **value map**
along it, `CvSig.ValMap m`, sends the values of `S` injectively to values of `S'` at the mapped
type codes, and preserves the default distributions, the interpretations of the function symbols
it maps, the Boolean, index and default values and the decoding of indices; table names are mapped
injectively. Such a map makes `S'` a conservative extension of `S`: the denotation of a game
along the signature map is the denotation of the game with its values mapped.

Pattern matching `f(p̃)` chooses arguments of `f` (`Pat.matchIn`), a choice that a value map
need not preserve, so the transport is stated for games whose patterns bind variables and test
terms only (`Pkg.noAppPat`), as the games imported from CryptoVerif's traces of `fdh.ocv` are.

## Main results

* `CvSig.ValMap` — a value map along a signature map.
* `Exp.eval_mapSig` — terms along the map evaluate to the images of their values.
* `Body.runL_lower_mapSig` — **transport of bodies**: the run of a body along the map, from the
  image of a handler state, is the image of the run of the body.
* `Pkg.runL_callProg_mapSig` — the call program of an instance along the map runs to the image
  of its run.
* `Pkg.mapSig_realizes`, `Pkg.realizes_mapSig` — **transport of games**: a game along the map and
  the game realize one another with bound `0`, at encodings of the exported interface that agree
  along the value map (`ExportEnc.Along`), for games whose patterns bind or test
  (`Body.noAppPat` at every declaration).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S S' : CvSig}

/-- **A value map along the signature map `m`**: values of `S` are sent injectively to values of
`S'` at the mapped type codes; the default distribution of a mapped type is the image of the
default distribution, a mapped function symbol interprets the images of arguments as the image
of the interpretation, Booleans, replication indices and the default value are kept, decoding an
index commutes with the map, and table names are mapped injectively. -/
structure CvSig.ValMap (m : CvSig.Map S S') where
  /-- The map of values. -/
  val : Val S → Val S'
  /-- Values are mapped at the mapped type codes. -/
  fst_val : ∀ v, (val v).1 = m.ty v.1
  /-- Values are mapped injectively. -/
  val_inj : Function.Injective val
  /-- The default distribution of a mapped type is the image of the default distribution. -/
  dist_val : ∀ t,
    (S'.dist (m.ty t)).map (Sigma.mk (m.ty t)) = (S.dist t).map fun x => val ⟨t, x⟩
  /-- A mapped function symbol interprets mapped arguments as the image of its interpretation. -/
  interp_val : ∀ f vs, S'.interp (m.fn f) (vs.map val) = val (S.interp f vs)
  /-- Booleans are kept. -/
  boolVal_val : ∀ b, val (S.boolVal b) = S'.boolVal b
  /-- Replication indices are kept. -/
  idxVal_val : ∀ n, val (S.idxVal n) = S'.idxVal n
  /-- Decoding an index commutes with the map. -/
  valIdx_val : ∀ v, S'.valIdx (val v) = S.valIdx v
  /-- The default value is kept. -/
  dfltVal_val : val S.dfltVal = S'.dfltVal
  /-- Table names are mapped injectively. -/
  tbl_inj : Function.Injective m.tbl

namespace CvSig.ValMap

variable {m : CvSig.Map S S'} (V : CvSig.ValMap m)

/-- A binding along the value map. -/
def bind (b : Var × Val S) : Var × Val S' := (b.1, V.val b.2)

/-- An event along the value map. -/
def evt (e : S.EvName × List (Val S)) : S'.EvName × List (Val S') := (m.ev e.1, e.2.map V.val)

/-- A memory along the value map: arrays and cells mapped, and the entries of a table at the
image of its name. -/
noncomputable def mem (M : Mem S) : Mem S' where
  arr x ĩ := (M.arr x ĩ).map V.val
  cell c := V.val (M.cell c)
  tbl t' := by
    classical
    exact if h : ∃ t, m.tbl t = t' then (M.tbl h.choose).map (List.map V.val) else []

/-- A handler state along the value map. -/
noncomputable def hst (s : HSt S) : HSt S' := (V.mem s.1, s.2.map V.evt)

/-- An outcome of a body along the value map. -/
def out (o : Out S) : Out S' := (o.1.map (List.map V.val), o.2)

theorem val_eq_iff (v w : Val S) : V.val v = V.val w ↔ v = w := V.val_inj.eq_iff

theorem mem_tbl (M : Mem S) (t : S.TblName) : (V.mem M).tbl (m.tbl t) = (M.tbl t).map
    (List.map V.val) := by
  have h : ∃ t', m.tbl t' = m.tbl t := ⟨t, rfl⟩
  simp only [mem, h, ↓reduceDIte]
  rw [V.tbl_inj h.choose_spec]

theorem env_read (M : Mem S) (ι : IdxEnv) (x : Var) (vs : List (Val S)) :
    ((V.mem M).env ι).read x (vs.map V.val) = V.val ((M.env ι).read x vs) := by
  simp only [Mem.env, mem, List.map_map, Function.comp_def, V.valIdx_val]
  cases M.arr x (vs.map S.valIdx) <;> simp [V.dfltVal_val]

theorem env_defd (M : Mem S) (ι : IdxEnv) (x : Var) (vs : List (Val S)) :
    ((V.mem M).env ι).defd x (vs.map V.val) = (M.env ι).defd x vs := by
  simp only [Mem.env, mem, List.map_map, Function.comp_def, V.valIdx_val, Option.isSome_map]

end CvSig.ValMap

variable {m : CvSig.Map S S'} (V : CvSig.ValMap m)

mutual

/-- **Terms along the map evaluate to the images of their values.** -/
theorem Exp.eval_mapSig (M : Mem S) (ι : IdxEnv) :
    ∀ e : Exp S, (e.mapSig m).eval ((V.mem M).env ι) = V.val (e.eval (M.env ι))
  | .var x ix => by
    simp only [Exp.mapSig, Exp.eval, Exp.evalList_mapSig M ι ix, V.env_read]
  | .idx i => by simp [Exp.mapSig, Exp.eval, V.idxVal_val, Mem.env]
  | .cell c => by simp [Exp.mapSig, Exp.eval, Mem.env, CvSig.ValMap.mem]
  | .isDef x ix => by
    simp only [Exp.mapSig, Exp.eval, Exp.evalList_mapSig M ι ix, V.env_defd, V.boolVal_val]
  | .app f args => by
    simp only [Exp.mapSig, Exp.eval, Exp.evalList_mapSig M ι args, V.interp_val]

/-- Lists of terms along the map evaluate to the images of their values. -/
theorem Exp.evalList_mapSig (M : Mem S) (ι : IdxEnv) :
    ∀ es : List (Exp S),
      Exp.evalList ((V.mem M).env ι) (Exp.mapSigList m es) = (Exp.evalList (M.env ι) es).map V.val
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.evalList, Exp.eval_mapSig M ι e, Exp.evalList_mapSig M ι es,
      List.map_cons]

end

namespace CvSig.ValMap

/-- Writes along the value map. -/
theorem mem_write (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (M : Mem S),
      V.mem (M.write ĩ bs) = (V.mem M).write ĩ (bs.map V.bind)
  | [], _ => rfl
  | b :: bs, M => by
    simp only [Mem.write, List.map_cons]
    rw [mem_write ĩ bs]
    congr 1
    simp only [mem, bind]
    congr 1
    funext x j
    by_cases hx : x = b.1
    · subst hx
      by_cases hj : j = ĩ
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    · simp [Function.update_of_ne hx]

/-- A write of a cell along the value map. -/
theorem mem_setCell (M : Mem S) (c : CellId) (v : Val S) :
    V.mem { M with cell := Function.update M.cell c v } =
      { V.mem M with cell := Function.update (V.mem M).cell c (V.val v) } := by
  simp only [mem, Mem.mk.injEq, true_and, and_true]
  funext d
  by_cases hd : d = c
  · subst hd
    simp
  · simp [Function.update_of_ne hd]

/-- An insertion into a table along the value map. -/
theorem mem_insert (M : Mem S) (t : S.TblName) (vs : List (Val S)) :
    V.mem { M with tbl := Function.update M.tbl t (M.tbl t ++ [vs]) } =
      { V.mem M with
        tbl := Function.update (V.mem M).tbl (m.tbl t)
          ((V.mem M).tbl (m.tbl t) ++ [vs.map V.val]) } := by
  simp only [mem, Mem.mk.injEq, true_and]
  funext t'
  by_cases ht : ∃ t₀, m.tbl t₀ = t'
  · obtain ⟨t₀, rfl⟩ := ht
    have h : ∃ t₁, m.tbl t₁ = m.tbl t₀ := ⟨t₀, rfl⟩
    have hc := V.tbl_inj h.choose_spec
    by_cases h0 : t₀ = t
    · subst h0
      simp [hc]
    · have hne : m.tbl t₀ ≠ m.tbl t := fun e => h0 (V.tbl_inj e)
      simp [Function.update_of_ne h0, Function.update_of_ne hne, hc]
  · have hne : t' ≠ m.tbl t := fun e => ht ⟨t, e.symm⟩
    simp [ht, Function.update_of_ne hne]

/-- The memory of the empty memory along the value map is the empty memory. -/
theorem mem_empty : V.mem (Mem.empty S) = Mem.empty S' := by
  simp only [mem, Mem.empty, Option.map_none, V.dfltVal_val, List.map_nil, dite_eq_ite, ite_self]

end CvSig.ValMap

/-! ## Patterns -/

/-- A pattern that binds a variable or tests a term: no function symbol. -/
def Pat.noApp : Pat S → Bool
  | .app .. => false
  | _ => true

/-- **Patterns along the map** match the images of values with the images of the bindings. -/
theorem Pat.matchIn_mapSig (M : Mem S) (ι : IdxEnv) (p : Pat S) (hp : p.noApp = true)
    (v : Val S) :
    Pat.matchIn ((V.mem M).env ι) (p.mapSig m) (V.val v) =
      (Pat.matchIn (M.env ι) p v).map (List.map V.bind) := by
  cases p with
  | var x t =>
    simp only [Pat.mapSig, Pat.matchIn, V.fst_val, m.ty_inj.eq_iff]
    split <;> rfl
  | eq e =>
    simp only [Pat.mapSig, Pat.matchIn, Exp.eval_mapSig, V.val_eq_iff]
    split <;> rfl
  | app f ps => simp [Pat.noApp] at hp

/-- Lists of patterns along the map match the images of values with the images of the
bindings. -/
theorem Pat.matchList_mapSig (M : Mem S) (ι : IdxEnv) :
    ∀ (ps : List (Pat S)) (vs : List (Val S)), ps.all Pat.noApp = true →
      Pat.matchList ((V.mem M).env ι) (Pat.mapSigList m ps) (vs.map V.val) =
        (Pat.matchList (M.env ι) ps vs).map (List.map V.bind)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => by simp [Pat.mapSigList, Pat.matchList]
  | p :: ps, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Pat.mapSigList, List.map_cons, Pat.matchList, Pat.matchIn_mapSig V M ι p h.1,
      Pat.matchList_mapSig M ι ps vs h.2]
    cases Pat.matchIn (M.env ι) p v <;> cases Pat.matchList (M.env ι) ps vs <;> simp

/-! ## `find` and `get` -/

section FindGet

/-- A branch condition of a `find` along the signature map. -/
def FindBr.mapSig (m : CvSig.Map S S') (br : FindBr S) : FindBr S' :=
  (br.1, Facts.mapSig m br.2.1, br.2.2.mapSig m)

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

/-- The branch conditions of branches along the map. -/
theorem Branches.query_mapSig :
    ∀ bs : Branches S Imp, (bs.mapSig m mi).query = bs.query.map (FindBr.mapSig m)
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.mapSig, Branches.query, List.map_cons, Branches.query_mapSig rest]
    rfl

/-- The index variables of a branch along the map. -/
theorem Branches.vars_mapSig (bs : Branches S Imp) (j : ℕ) :
    (bs.mapSig m mi).vars j = bs.vars j := by
  simp only [Branches.vars, Branches.query_mapSig, List.getElem?_map, Option.map_map]
  rfl

/-- The bindings of index variables along the map. -/
theorem findBind_mapSig (us : List (Var × ParamId)) (vs : List ℕ) :
    (findBind us vs : List (Var × Val S')) =
      (findBind us vs : List (Var × Val S)).map V.bind := by
  simp [findBind, CvSig.ValMap.bind, V.idxVal_val]

/-- A branch condition along the map holds at the image of a memory as it holds. -/
theorem FindBr.holds_mapSig (M : Mem S) (ι : IdxEnv) (br : FindBr S) (vs : List ℕ) :
    (FindBr.mapSig m br).holds (V.mem M) ι vs = br.holds M ι vs := by
  simp only [FindBr.holds, FindBr.mapSig, findBind_mapSig V, ← V.mem_write, Exp.eval_mapSig,
    ← V.boolVal_val, V.val_eq_iff, Facts.mapSig, List.all_map]
  congr 2
  funext d
  simp [mapFact, Exp.evalList_mapSig, V.env_defd]

/-- The candidates of a `find` depend on the index variables of its branches only. -/
theorem FindQ.cands_mapSig (ρ : ParamVal) (q : FindQ S) :
    FindQ.cands ρ (q.map (FindBr.mapSig m)) = q.cands ρ := by
  simp only [FindQ.cands, List.zipIdx_map, List.flatMap_map]
  rfl

/-- `find` over the positions of a list, read back in the list, along an equality of lists. -/
theorem cvFind_map_getElem_congr {X : Type} {l l' : List X} (h : l' = l)
    (P : Fin l.length → Bool) (P' : Fin l'.length → Bool)
    (hP : ∀ k : Fin l'.length, P' k = P (Fin.cast (congrArg List.length h) k)) :
    (cvFind P').map (Option.map fun k => l'[k]) = (cvFind P).map (Option.map fun k => l[k]) := by
  subst h
  have : P' = P := funext fun k => hP k
  subst this
  rfl

/-- **`find` along the map** draws at the image of a memory as it draws. -/
theorem FindQ.dist_mapSig (ρ : ParamVal) (q : FindQ S) (M : Mem S) (ι : IdxEnv) :
    FindQ.dist ρ (q.map (FindBr.mapSig m)) (V.mem M) ι = q.dist ρ M ι := by
  have hc := FindQ.cands_mapSig (m := m) ρ q
  unfold FindQ.dist
  refine cvFind_map_getElem_congr hc _ _ fun k => ?_
  have hk : (FindQ.cands ρ (q.map (FindBr.mapSig m)))[k] =
      (q.cands ρ)[Fin.cast (congrArg List.length hc) k] := by
    simp [hc]
  simp only [hk, List.getElem?_map]
  cases q[((q.cands ρ)[Fin.cast (congrArg List.length hc) k]).1]? <;> simp [FindBr.holds_mapSig]

/-- The matching entries of a table along the map are the images of the matching entries. -/
theorem getMatches_mapSig (M : Mem S) (ι : IdxEnv) (t : S.TblName) (ps : List (Pat S))
    (c : Exp S) (hps : ps.all Pat.noApp = true) :
    getMatches (V.mem M) ι (m.tbl t) (Pat.mapSigList m ps) (c.mapSig m) =
      (getMatches M ι t ps c).map (List.map V.bind) := by
  unfold getMatches
  rw [V.mem_tbl, List.filterMap_map, List.map_filterMap]
  congr 1
  funext ent
  simp only [Function.comp_apply, Pat.matchList_mapSig V M ι ps ent hps]
  cases Pat.matchList (M.env ι) ps ent with
  | none => rfl
  | some bs =>
    simp only [Option.map_some, ← V.mem_write, Exp.eval_mapSig, ← V.boolVal_val, V.val_eq_iff]
    split <;> rfl

/-- **`get` along the map** draws the images of the bindings it draws. -/
theorem getDist_mapSig (M : Mem S) (ι : IdxEnv) (t : S.TblName) (ps : List (Pat S))
    (c : Exp S) (hps : ps.all Pat.noApp = true) :
    getDist (V.mem M) ι (m.tbl t) (Pat.mapSigList m ps) (c.mapSig m) =
      (getDist M ι t ps c).map (Option.map (List.map V.bind)) := by
  let F : ∀ {β : Type}, List β → PMF (Option β) := fun l =>
    (cvFind fun _ : Fin l.length => true).map (Option.map fun k => l[k])
  have e₁ : getDist (V.mem M) ι (m.tbl t) (Pat.mapSigList m ps) (c.mapSig m) =
      F (getMatches (V.mem M) ι (m.tbl t) (Pat.mapSigList m ps) (c.mapSig m)) := rfl
  have e₂ : getDist M ι t ps c = F (getMatches M ι t ps c) := rfl
  rw [e₁, e₂, getMatches_mapSig V M ι t ps c hps]
  exact cvFind_map_list _ _

end FindGet

/-! ## Bodies -/

section Bodies

variable {Imp : ImpSig S}

mutual

/-- Whether the patterns of a body bind variables and test terms only. -/
def Body.noAppPat : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => Body.noAppPat k
  | .letPat p _ k₁ k₂ => p.noApp && Body.noAppPat k₁ && Body.noAppPat k₂
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => Body.noAppPat k₁ && Body.noAppPat k₂
  | .find bs k => Branches.noAppPat bs && Body.noAppPat k
  | .get _ ps _ k₁ k₂ => ps.all Pat.noApp && Body.noAppPat k₁ && Body.noAppPat k₂

/-- Whether the patterns of the bodies of branches bind variables and test terms only. -/
def Branches.noAppPat : Branches S Imp → Bool
  | .nil => true
  | .cons _ _ _ k rest => Body.noAppPat k && Branches.noAppPat rest

end

end Bodies

section Lower

variable (ρ : ParamVal) (ι : IdxEnv)

/-- The image of a result of a run along the value map. -/
noncomputable def CvSig.ValMap.res (r : (Out S × HSt S) × Unit) : (Out S' × HSt S') × Unit :=
  ((V.out r.1.1, V.hst r.1.2), ())

/-- A draw at a mapped type followed by a continuation of the value is the draw at the type
followed by the continuation of the image. -/
theorem CvSig.ValMap.dist_bind {β : Type} (t : S.Ty) (G : Val S' → PMF β) :
    (S'.dist (m.ty t)).bind (fun v => G ⟨m.ty t, v⟩) =
      (S.dist t).bind fun v => G (V.val ⟨t, v⟩) := by
  have h := congrArg (fun p => p.bind G) (V.dist_val t)
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- The run of a read followed by a continuation. -/
theorem runL_of_read {α : Type} (ms : List (Exp S)) (ι' : IdxEnv)
    (k : List (Val S) → Prog S (ImpSig.empty S) α) (st : HSt S) :
    runL ρ (.liftBind (CvOp.read ms ι') k) st = runL ρ (k (Exp.evalList (st.1.env ι') ms)) st :=
  rfl

/-- The run of a match followed by a continuation. -/
theorem runL_of_matchPat {α : Type} (p : Pat S) (v : Val S) (ι' : IdxEnv)
    (k : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α) (st : HSt S) :
    runL ρ (.liftBind (CvOp.matchPat p v ι') k) st =
      runL ρ (k (Pat.matchIn (st.1.env ι') p v)) st :=
  rfl

/-- The run of a `find` followed by a continuation. -/
theorem runL_of_find {α : Type} (q : FindQ S) (ι' : IdxEnv)
    (k : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α) (st : HSt S) :
    runL ρ (.liftBind (CvOp.find q ι') k) st =
      (q.dist ρ st.1 ι').bind fun r => runL ρ (k r) st :=
  rfl

/-- The run of a `get` followed by a continuation. -/
theorem runL_of_get {α : Type} (t : S.TblName) (ps : List (Pat S)) (c : Exp S) (ι' : IdxEnv)
    (k : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α) (st : HSt S) :
    runL ρ (.liftBind (CvOp.get t ps c ι') k) st =
      (getDist st.1 ι' t ps c).bind fun r => runL ρ (k r) st :=
  rfl

mutual

/-- **Transport of bodies.** The run of a body along the map, from the image of a handler state,
is the image of the run of the body. -/
theorem Body.runL_lower_mapSig : ∀ (b : Body S (ImpSig.empty S)), b.noAppPat = true →
    ∀ (st : HSt S) (st' : HSt S'), st' = V.hst st →
      runL ρ ((b.mapSig m (ImpSig.Map.empty m)).lower ρ ι) st' =
        (runL ρ (b.lower ρ ι) st).map V.res
  | .ret ms s, _, st, st', hst => by
    subst hst
    change PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [CvSig.ValMap.res, CvSig.ValMap.out, CvSig.ValMap.hst, Exp.evalList_mapSig, CvRet.map]
  | .yield, _, st, st', hst => by
    subst hst
    change PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [CvSig.ValMap.res, CvSig.ValMap.out, CvSig.ValMap.hst, CvRet.map]
  | .abort e, _, st, st', hst => by
    subst hst
    change PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [CvSig.ValMap.res, CvSig.ValMap.out, CvSig.ValMap.hst, CvRet.map, CvSig.ValMap.evt]
  | .sample x t k, h, st, st', hst => by
    subst hst
    change (S'.dist (m.ty t)).bind (fun v => runL ρ ((k.mapSig m (ImpSig.Map.empty m)).lower ρ ι)
        ((V.hst st).1.write ι.vals [(x, ⟨m.ty t, v⟩)], (V.hst st).2)) =
      PMF.map V.res ((S.dist t).bind fun v => runL ρ (k.lower ρ ι)
        (st.1.write ι.vals [(x, ⟨t, v⟩)], st.2))
    rw [V.dist_bind t (fun w => runL ρ ((k.mapSig m (ImpSig.Map.empty m)).lower ρ ι)
        ((V.hst st).1.write ι.vals [(x, w)], (V.hst st).2)), PMF.map_bind]
    congr 1
    funext v
    exact Body.runL_lower_mapSig k h _ _
      (by simp [CvSig.ValMap.hst, V.mem_write, CvSig.ValMap.bind])
  | .assign x e k, h, st, st', hst => by
    subst hst
    change runL ρ ((k.mapSig m (ImpSig.Map.empty m)).lower ρ ι)
        ((V.hst st).1.write ι.vals [(x, (Exp.evalList ((V.mem st.1).env ι)
          [e.mapSig m]).headD S'.dfltVal)], (V.hst st).2) =
      PMF.map V.res (runL ρ (k.lower ρ ι)
        (st.1.write ι.vals [(x, (Exp.evalList (st.1.env ι) [e]).headD S.dfltVal)], st.2))
    exact Body.runL_lower_mapSig k h _ _
      (by simp [CvSig.ValMap.hst, V.mem_write, CvSig.ValMap.bind, Exp.evalList, Exp.eval_mapSig])
  | .letPat p e k₁ k₂, h, st, st', hst => by
    subst hst
    simp only [Body.noAppPat, Bool.and_eq_true] at h
    simp only [Body.mapSig, Body.lower]
    erw [runL_of_read, runL_of_read, runL_of_matchPat, runL_of_matchPat]
    have hv : (Exp.evalList ((V.hst st).1.env ι) [e.mapSig m]).headD S'.dfltVal =
        V.val ((Exp.evalList (st.1.env ι) [e]).headD S.dfltVal) := by
      simp [CvSig.ValMap.hst, Exp.evalList, Exp.eval_mapSig]
    rw [hv]
    erw [Pat.matchIn_mapSig V st.1 ι p h.1.1]
    cases Pat.matchIn (st.1.env ι) p ((Exp.evalList (st.1.env ι) [e]).headD S.dfltVal) with
    | none => exact Body.runL_lower_mapSig k₂ h.2 st _ rfl
    | some bs =>
      exact Body.runL_lower_mapSig k₁ h.1.2 _ _ (by simp [CvSig.ValMap.hst, V.mem_write])
  | .setCell c e k, h, st, st', hst => by
    subst hst
    change runL ρ ((k.mapSig m (ImpSig.Map.empty m)).lower ρ ι)
        ({ V.mem st.1 with cell := Function.update (V.mem st.1).cell c
                                ((Exp.evalList ((V.mem st.1).env ι) [e.mapSig m]).headD
                                  S'.dfltVal) }, (V.hst st).2) =
      PMF.map V.res (runL ρ (k.lower ρ ι)
        ({ st.1 with cell := Function.update st.1.cell c
                                ((Exp.evalList (st.1.env ι) [e]).headD S.dfltVal) }, st.2))
    exact Body.runL_lower_mapSig k h _ _
      (by simp [CvSig.ValMap.hst, V.mem_setCell, Exp.evalList, Exp.eval_mapSig])
  | .ite c k₁ k₂, h, st, st', hst => by
    subst hst
    simp only [Body.noAppPat, Bool.and_eq_true] at h
    simp only [Body.mapSig, Body.lower]
    erw [runL_of_read, runL_of_read]
    have hv : ((Exp.evalList ((V.hst st).1.env ι) [c.mapSig m]).headD S'.dfltVal =
        S'.boolVal true) ↔
          ((Exp.evalList (st.1.env ι) [c]).headD S.dfltVal = S.boolVal true) := by
      simp [CvSig.ValMap.hst, Exp.evalList, Exp.eval_mapSig, ← V.boolVal_val, V.val_eq_iff]
    by_cases hc : (Exp.evalList (st.1.env ι) [c]).headD S.dfltVal = S.boolVal true
    · rw [ite_eq_left (hv.2 hc), ite_eq_left hc]
      exact Body.runL_lower_mapSig k₁ h.1 st _ rfl
    · rw [ite_eq_right (fun h' => hc (hv.1 h')), ite_eq_right hc]
      exact Body.runL_lower_mapSig k₂ h.2 st _ rfl
  | .find bs k, h, st, st', hst => by
    subst hst
    simp only [Body.noAppPat, Bool.and_eq_true] at h
    simp only [Body.mapSig, Body.lower]
    erw [runL_of_find, runL_of_find]
    change (FindQ.dist ρ _ (V.mem st.1) ι).bind _ = _
    rw [Branches.query_mapSig, FindQ.dist_mapSig, PMF.map_bind]
    congr 1
    funext r
    cases r with
    | none => exact Body.runL_lower_mapSig k h.2 st _ rfl
    | some jv =>
      exact Branches.runL_lowerAt_mapSig bs h.1 jv.1 _ _
        (by simp [CvSig.ValMap.hst, V.mem_write, Branches.vars_mapSig, findBind_mapSig V])
  | .event e ms k, h, st, st', hst => by
    subst hst
    change runL ρ ((k.mapSig m (ImpSig.Map.empty m)).lower ρ ι)
        ((V.hst st).1, (V.hst st).2 ++
          [(m.ev e, Exp.evalList ((V.mem st.1).env ι) (Exp.mapSigList m ms))]) =
      PMF.map V.res (runL ρ (k.lower ρ ι) (st.1, st.2 ++ [(e, Exp.evalList (st.1.env ι) ms)]))
    exact Body.runL_lower_mapSig k h _ _
      (by simp [CvSig.ValMap.hst, CvSig.ValMap.evt, Exp.evalList_mapSig])
  | .insert t ms k, h, st, st', hst => by
    subst hst
    change runL ρ ((k.mapSig m (ImpSig.Map.empty m)).lower ρ ι)
        ({ V.mem st.1 with tbl := Function.update (V.mem st.1).tbl (m.tbl t)
                                  ((V.mem st.1).tbl (m.tbl t) ++
                                    [Exp.evalList ((V.mem st.1).env ι)
                                      (Exp.mapSigList m ms)]) }, (V.hst st).2) =
      PMF.map V.res (runL ρ (k.lower ρ ι)
        ({ st.1 with tbl := Function.update st.1.tbl t
                                (st.1.tbl t ++ [Exp.evalList (st.1.env ι) ms]) }, st.2))
    exact Body.runL_lower_mapSig k h _ _
      (by simp [CvSig.ValMap.hst, V.mem_insert, Exp.evalList_mapSig])
  | .get t ps c k₁ k₂, h, st, st', hst => by
    subst hst
    simp only [Body.noAppPat, Bool.and_eq_true] at h
    simp only [Body.mapSig, Body.lower]
    erw [runL_of_get, runL_of_get]
    change (getDist (V.mem st.1) ι _ _ _).bind _ = _
    rw [getDist_mapSig V st.1 ι t ps c h.1.1, PMF.bind_map, PMF.map_bind]
    congr 1
    funext r
    cases r with
    | none => exact Body.runL_lower_mapSig k₂ h.2 st _ rfl
    | some bs =>
      exact Body.runL_lower_mapSig k₁ h.1.2 _ _ (by simp [CvSig.ValMap.hst, V.mem_write])
  | .call _ q _ _, _, _, _, _ => Empty.elim q
  | .hybrid i n b₁ b₀, h, st, st', hst => by
    simp only [Body.noAppPat, Bool.and_eq_true] at h
    by_cases hi : ι.get i < ρ n
    · simp only [Body.mapSig, Body.lower, ite_eq_left hi]
      exact Body.runL_lower_mapSig b₁ h.1 st st' hst
    · simp only [Body.mapSig, Body.lower, ite_eq_right hi]
      exact Body.runL_lower_mapSig b₀ h.2 st st' hst

/-- Transport of the bodies of branches. -/
theorem Branches.runL_lowerAt_mapSig :
    ∀ (bs : Branches S (ImpSig.empty S)), bs.noAppPat = true →
    ∀ (j : ℕ) (st : HSt S) (st' : HSt S'), st' = V.hst st →
      runL ρ (Branches.lowerAt ρ ι (bs.mapSig m (ImpSig.Map.empty m)) j) st' =
        (runL ρ (Branches.lowerAt ρ ι bs j) st).map V.res
  | .nil, _, _, st, st', hst => by
    subst hst
    change PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
    simp [CvSig.ValMap.res, CvSig.ValMap.out, CvSig.ValMap.hst, CvRet.map]
  | .cons _ _ _ k _, h, 0, st, st', hst => by
    simp only [Branches.noAppPat, Bool.and_eq_true] at h
    exact Body.runL_lower_mapSig k h.1 st st' hst
  | .cons _ _ _ _ rest, h, j + 1, st, st', hst => by
    simp only [Branches.noAppPat, Bool.and_eq_true] at h
    exact Branches.runL_lowerAt_mapSig rest h.2 j st st' hst

end

end Lower

end CatCrypt.GameLang

/-- Erasing variables along the value map. -/
theorem CatCrypt.GameLang.CvSig.ValMap.mem_erase {S S' : CvSig} {m : CvSig.Map S S'}
    (V : CvSig.ValMap m) (xs : List Var) (M : Mem S) : V.mem (M.erase xs) = (V.mem M).erase xs := by
  simp only [CvSig.ValMap.mem, Mem.erase, Mem.mk.injEq, and_true]
  funext x ĩ
  split <;> rfl

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S S' : CvSig} {m : CvSig.Map S S'} (V : CvSig.ValMap m)

/-! ## Packages -/

section Pkgs

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp') {I : CvIface}
  (ρ : ParamVal)

/-- The instances of an oracle set along the map are the images of its instances. -/
theorem OSet.inst?_mapSig : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.mapSig m mi id).inst? ρ ι o ĩ =
      (Q.inst? ρ ι o ĩ).map fun r => (r.1, r.2.1.map (mapTyPair m), r.2.2.mapSig m mi)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.mapSig, OSet.inst?, OSet.inst?, OSet.inst?_mapSig Q₁, OSet.inst?_mapSig Q₂]
    cases Q₁.inst? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.mapSig, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_mapSig Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    simp only [OSet.mapSig, OSet.inst?, id]
    by_cases h : o' = o ∧ ĩ = [] <;> simp [h]

/-- The guards of an oracle set along the map are the images of its guards. -/
theorem OSet.guard?_mapSig : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.mapSig m mi id).guard? ρ ι o ĩ =
      (Q.guard? ρ ι o ĩ).map fun r => (r.1, Exp.mapSigList m r.2)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.mapSig, OSet.guard?, OSet.guard?, OSet.guard?_mapSig Q₁, OSet.guard?_mapSig Q₂]
    cases Q₁.guard? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.mapSig, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_mapSig Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    simp only [OSet.mapSig, OSet.guard?, id]
    by_cases h : o' = o ∧ ĩ = [] <;> simp [h]

/-- The oracle sets of the sites of a package along the map. -/
theorem Pkg.oset?_mapSig (P : Pkg S Imp I) (st : Option Site) :
    (P.mapSig m mi id).oset? st = (P.oset? st).map (OSet.mapSig m mi id) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.mapSig, List.find?_map, Option.map_map]
    rfl

/-- The sites of a package along the map. -/
theorem Pkg.siteList_mapSig (P : Pkg S Imp I) : (P.mapSig m mi id).siteList = P.siteList := by
  simp [Pkg.siteList, Pkg.mapSig, List.map_map, Function.comp_def]

/-- The instances of a package along the map are the images of its instances. -/
theorem Pkg.inst?_mapSig (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.mapSig m mi id).inst? ρ av o ĩ =
      (P.inst? ρ av o ĩ).map fun r => (r.1, r.2.1.map (mapTyPair m), r.2.2.mapSig m mi) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_mapSig, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_mapSig]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_mapSig mi ρ Q ι o _

/-- The guards of a package along the map are the images of its guards. -/
theorem Pkg.guard?_mapSig (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.mapSig m mi id).guard? ρ av o ĩ =
      (P.guard? ρ av o ĩ).map fun r => (r.1, Exp.mapSigList m r.2) := by
  unfold Pkg.guard?
  rw [Pkg.siteList_mapSig, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_mapSig]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.guard?_mapSig mi ρ Q ι o _

/-- The argument bindings of a package along the map, at the images of the argument values, are
the images of its argument bindings. -/
theorem Pkg.argBinds_mapSig (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) :
    (P.mapSig m mi id).argBinds ρ av o ĩ (vs.map V.val) = (P.argBinds ρ av o ĩ vs).map V.bind := by
  unfold Pkg.argBinds
  rw [Pkg.inst?_mapSig]
  cases P.inst? ρ av o ĩ with
  | none => rfl
  | some r =>
    simp [mapTyPair, List.map_map, Function.comp_def, List.zip_map_right, CvSig.ValMap.bind]

/-- **Guards along the map** hold at the image of a memory and the images of the argument values
as they hold. -/
theorem Pkg.guardOk_mapSig (P : Pkg S Imp I) (M : Mem S) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (vs : List (Val S)) :
    (P.mapSig m mi id).guardOk ρ (V.mem M) av o ĩ (vs.map V.val) = P.guardOk ρ M av o ĩ vs := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_mapSig, Pkg.argBinds_mapSig]
  cases P.guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Pkg.mapSig, List.map_map, Function.comp_def, mapTyPair,
      ← V.mem_erase, ← V.mem_write, Mem.guardHolds, Exp.mapSigList_eq_map, List.all_map,
      Exp.eval_mapSig, ← V.boolVal_val, V.val_eq_iff]

/-- The initial memory of a package along the map is the image of its initial memory. -/
theorem Pkg.initMem_mapSig (P : Pkg S Imp I) : (P.mapSig m mi id).initMem = V.mem P.initMem := by
  simp only [Pkg.initMem, Pkg.mapSig, CvSig.ValMap.mem, Option.map_none, List.map_nil,
    dite_eq_ite, ite_self, Mem.mk.injEq, true_and, and_true]
  funext c
  rw [List.find?_map]
  cases h : List.find? (fun x : CellId × S.Ty × Exp S => x.1 == c) P.cells <;>
    simp [h, V.dfltVal_val, ← V.mem_empty, Exp.eval_mapSig]

end Pkgs

/-! ## Games -/

section Games

variable {I : CvIface} (ρ : ParamVal)

/-- The run of a bind of programs without imports. -/
theorem runL_freeBind {α β : Type} (p : Prog S (ImpSig.empty S) α)
    (f : α → Prog S (ImpSig.empty S) β) (st : HSt S) :
    runL ρ (PFunctor.FreeM.bind p f) st =
      (runL ρ p st).bind fun r => runL ρ (f r.1.1) r.1.2 := by
  unfold runL
  rw [Prog.run_freeBind]
  exact OracleAdv.run_bind _ _ _ _

/-- The draws of the first activation along the map. -/
theorem runL_initFold_mapSig : ∀ (l : List (Var × S.Ty)) (st : HSt S) (st' : HSt S'),
    st' = V.hst st →
      runL ρ (initFold (l.map (mapTyPair m)) (.pure ())) st' =
        (runL ρ (initFold l (.pure ())) st).map fun r => ((r.1.1, V.hst r.1.2), ())
  | [], st, st', hst => by
    subst hst
    change PMF.pure _ = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map]
  | xt :: l, st, st', hst => by
    subst hst
    change (S'.dist (m.ty xt.2)).bind (fun v => runL ρ (initFold (l.map (mapTyPair m)) (.pure ()))
        ((V.hst st).1.write [] [(xt.1, ⟨m.ty xt.2, v⟩)], (V.hst st).2)) =
      PMF.map _ ((S.dist xt.2).bind fun v => runL ρ (initFold l (.pure ()))
        (st.1.write [] [(xt.1, ⟨xt.2, v⟩)], st.2))
    rw [V.dist_bind xt.2 (fun w => runL ρ (initFold (l.map (mapTyPair m)) (.pure ()))
        ((V.hst st).1.write [] [(xt.1, w)], (V.hst st).2)), PMF.map_bind]
    congr 1
    funext v
    exact runL_initFold_mapSig l _ _
      (by simp [CvSig.ValMap.hst, V.mem_write, CvSig.ValMap.bind])

/-- **The call program of an instance along the map**, from the image of a handler state, runs
to the image of the run of the call program. -/
theorem Pkg.runL_callProg_mapSig (G : Game S I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S (ImpSig.empty S))
    (hb : b.noAppPat = true) (st : HSt S) (st' : HSt S') (hst : st' = V.hst st) :
    runL ρ ((G.mapSig m (ImpSig.Map.empty m) id).callProg ρ started ι (xs.map (mapTyPair m))
        (vs.map V.val) (b.mapSig m (ImpSig.Map.empty m))) st' =
      (runL ρ (G.callProg ρ started ι xs vs b) st).map V.res := by
  have hcont : ∀ (s : HSt S) (s' : HSt S'), s' = V.hst s →
      runL ρ (.liftBind (.write ι.vals (((xs.map (mapTyPair m)).map Prod.fst).zip (vs.map V.val)))
          fun _ => (b.mapSig m (ImpSig.Map.empty m)).lower ρ ι : Prog S' (ImpSig.empty S') _) s' =
        (runL ρ (.liftBind (.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι
          : Prog S (ImpSig.empty S) _) s).map V.res := by
    intro s s' hs
    subst hs
    refine Body.runL_lower_mapSig V ρ ι b hb _ _ ?_
    have hz : ((xs.map (mapTyPair m)).map Prod.fst).zip (vs.map V.val) =
        ((xs.map Prod.fst).zip vs).map V.bind := by
      simp [mapTyPair, List.zip_map_right, CvSig.ValMap.bind, Function.comp_def]
    simp only [CvSig.ValMap.hst, hz, V.mem_write]
  unfold Pkg.callProg
  rw [runL_freeBind, runL_freeBind]
  cases started with
  | true =>
    change (PMF.pure (((), st'), ())).bind _ = PMF.map _ ((PMF.pure (((), st), ())).bind _)
    simp only [PMF.pure_bind]
    exact hcont st st' hst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Pkg.initProg, Pkg.mapSig]
    rw [runL_initFold_mapSig V ρ G.init st st' hst, PMF.bind_map, PMF.map_bind]
    congr 1
    funext r
    exact hcont r.1.2 _ rfl

/-- **Encodings along the value map**: the encodings `enc'` of the exported interface into the
values of `S'` give the replication indices of `enc`, the images of its arguments, and read the
images of values and events as `enc` reads them. -/
structure ExportEnc.Along (enc : ExportEnc S I) (enc' : ExportEnc S' I) : Prop where
  /-- The replication indices agree. -/
  idx : ∀ o i, enc'.idx o i = enc.idx o i
  /-- The arguments are the images. -/
  arg : ∀ o a, enc'.arg o a = (enc.arg o a).map V.val
  /-- Results are read from the images as from the values. -/
  res : ∀ o vs, enc'.res o (vs.map V.val) = enc.res o vs
  /-- Events are read from the images as from the events. -/
  ev : ∀ e vs, enc'.ev (m.ev e) (vs.map V.val) = enc.ev e vs

/-- A state of the denotation along the value map. -/
noncomputable def CvSig.ValMap.denSt (st : DenSt S) : DenSt S' :=
  { mem := V.mem st.mem, avail := st.avail, started := st.started }

/-- **Transport of games.** A game whose patterns bind or test, along a signature map with a value
map, realizes the game with bound `0` at encodings along the value map. -/
theorem Pkg.mapSig_realizes (G : Game S I) (enc : ExportEnc S I) (enc' : ExportEnc S' I)
    (henc : ExportEnc.Along V enc enc') (hG : G.allDecl (fun _ b _ => b.noAppPat) = true) :
    Realizes ((G.mapSig m (ImpSig.Map.empty m) id).game ρ enc').sys (G.game ρ enc).sys
      fun _ _ => 0 := by
  refine UCCoupling.realizes_symm (CvGame.realizes_of_map_conf (fun _ => True)
    (fun s => (V.denSt s.1, s.2)) trivial ?_ ?_ (fun _ _ _ _ _ _ => trivial) ?_ ?_)
  · change (V.denSt G.initSt, ()) = ((G.mapSig m (ImpSig.Map.empty m) id).initSt, ())
    simp only [CvSig.ValMap.denSt, Pkg.initSt, Pkg.initMem_mapSig V]
  · intro c o i _
    change ((G.mapSig m (ImpSig.Map.empty m) id).inst? ρ c.st.1.avail o (enc'.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [henc.idx, Pkg.inst?_mapSig, Option.isSome_map]
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o, i, a⟩ _ _
    change PMF.map _ (PMF.map _ (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ())) =
      PMF.map _ (OracleAdv.run (noOracle Unit)
        (((G.mapSig m (ImpSig.Map.empty m) id).den ρ enc').body (V.denSt st) o i a) ())
    simp only [Pkg.den]
    rw [henc.idx, show (V.denSt st).avail = st.avail from rfl, Pkg.inst?_mapSig]
    cases hi : G.inst? ρ st.avail o (enc.idx o i) with
    | none =>
      change PMF.map _ (PMF.map _ (PMF.pure _)) = PMF.map _ (PMF.pure _)
      simp [PMF.pure_map, CvSig.ValMap.denSt]
    | some r =>
      obtain ⟨ι, xs, b⟩ := r
      obtain ⟨g, hb⟩ := Pkg.allDecl_inst? ρ _ G hG hi
      dsimp only [Option.map_some]
      erw [run_bind_ret, run_bind_ret]
      rw [henc.arg]
      change PMF.map _ (PMF.map _ (PMF.map _ (runL ρ _ _))) = PMF.map _ (PMF.map _ (runL ρ _ _))
      erw [Pkg.runL_callProg_mapSig V ρ G st.started ι xs _ b hb (st.mem, [])
        ((V.denSt st).mem, []) rfl]
      simp only [PMF.map_comp]
      congr 1
      funext x
      obtain ⟨⟨⟨ret, site⟩, mem, evs⟩, ⟨⟩⟩ := x
      simp only [Function.comp_apply, CvSig.ValMap.res, CvSig.ValMap.out, CvSig.ValMap.hst,
        List.map_map, Function.comp_def, CvSig.ValMap.evt, henc.ev]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      cases ret <;> simp [CvRet.map, henc.res]
  · intro c o i a _
    change (G.mapSig m (ImpSig.Map.empty m) id).guardOk ρ (V.mem c.st.1.mem) c.st.1.avail o
        (enc'.idx o i) (enc'.arg o a) = G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i)
        (enc.arg o a)
    rw [henc.idx, henc.arg, Pkg.guardOk_mapSig]

/-- **Transport of games, back.** A game whose patterns bind or test realizes the game along a
signature map with a value map with bound `0`, at encodings along the value map. -/
theorem Pkg.realizes_mapSig (G : Game S I) (enc : ExportEnc S I) (enc' : ExportEnc S' I)
    (henc : ExportEnc.Along V enc enc') (hG : G.allDecl (fun _ b _ => b.noAppPat) = true) :
    Realizes (G.game ρ enc).sys ((G.mapSig m (ImpSig.Map.empty m) id).game ρ enc').sys
      fun _ _ => 0 :=
  UCCoupling.realizes_symm (Pkg.mapSig_realizes V ρ G enc enc' henc hG)

end Games

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ConfInv
public import CatCryptCore.GameLang.Pass.RemoveAssignRepl
public import CatCryptCore.GameLang.Pass.Simplify

/-!
# Facts at the definitions of an array

CryptoVerif's `simplify` uses, at a read of `y[w]` whose definedness is known, the facts that hold
at the definition of `y`: the arrays defined there and the conditions of the tests and `find`s on
the path to it. A *fact at the definition* of `y` (`DefFact`) lists the replication indices `is`
of the declaration that defines `y`, the arrays `defd` defined at these indices with it and
Boolean terms `facts` with their truth values, read at the indices `is`. It holds at a memory
(`DefFact.Holds`) when at every defined cell `y[w]` the arrays of `defd` are defined at `w` and
the terms of `facts` have their truth values with `w` for `is`.

The check `Pkg.defFactOk` is decidable: `y` is no draw of the first activation and no argument; a
declaration that defines `y` is under the replication indices `is`, and at each point of its body
where `y` is written the arrays of `defd` are written before on the path at the current indices
(or required by an enclosing `find`), the facts are path facts there (`Body.dfOk`), and the rest
of the body writes neither `y` nor an array the facts read. The facts read only `y` and the arrays
of `defd` at the indices `is`, so a later call, which extends the memory, keeps their value.

`Pkg.defFact_kept` gives an invariant of the configurations of the system of a game that holds at
the start, gives `DefFact.Holds`, and is kept by every unblocked call: with the configuration
invariant `Pkg.ConfInv` (core `GameLang/ConfInv.lean`), an instance runs once and writes fresh
cells, the old cells keep their facts (`DefFact.holdsAt_mono`), and a new cell `y[w]` is written
by the running instance at a point where the check gives its facts (`Body.dfPost`).

## Main definitions

* `DefFact`, `DefFact.HoldsAt`, `DefFact.Holds` — facts at the definition of an array.
* `DefFact.wfB` — the facts read their arrays at the indices of the declaration.
* `Body.dfOk`, `Branches.dfOk` — the facts at the points where a body writes the array.
* `OSet.declCurs`, `Pkg.declCurs` — the declarations of a package with their replication indices.
* `Pkg.defFactOk` — the decidable check.

## Main results

* `DefFact.holdsAt_mono` — the facts at a defined cell are kept when the memory extends.
* `Pkg.inst?_declCurs` — an available instance runs a declaration at its replication indices.
* `Body.dfPost`, `Pkg.callProg_dfPost` — a call that writes `y` at its indices ends with the facts.
* `Pkg.defFact_step`, `Pkg.defFact_kept` — the facts hold along the system of a game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Facts at a definition -/

/-- A fact at the definition of `y`: wherever `y[w]` is defined, the arrays `defd` are defined and
the Boolean terms `facts` have their truth values, read at the replication indices `is` with the
values `w`. -/
structure DefFact (S : CvSig) where
  /-- The defined variable. -/
  y : Var
  /-- The replication indices of its declaration. -/
  is : List RepIdx
  /-- The arrays defined with it. -/
  defd : List (Var × List (Exp S))
  /-- The facts at its definition. -/
  facts : PathFacts S

namespace DefFact

variable (D : DefFact S)

/-- The fact at the cell `y[w]`: `w` has an index value per index of `is`, the arrays `defd` are
defined and the facts hold at the indices `is` with the values `w`. -/
def HoldsAt (m : Mem S) (w : List ℕ) : Prop :=
  w.length = D.is.length ∧
    (∀ d ∈ D.defd, (m.env (D.is.zip w)).defd d.1 (Exp.evalList (m.env (D.is.zip w)) d.2) = true) ∧
    D.facts.Holds (m.env (D.is.zip w))

/-- The fact holds at a memory: at every defined cell `y[w]`. -/
def Holds (m : Mem S) : Prop :=
  ∀ w v, m.arr D.y w = some v → D.HoldsAt m w

/-- The variables a fact reads: `y` and the arrays of `defd`. -/
def vars : List Var := D.y :: D.defd.map Prod.fst

/-- The facts read their arrays at the indices of the declaration: `is` is without repetition, the
arrays of `defd` are read at `is`, and the facts read only `y` and the arrays of `defd`, at
`is`. -/
def wfB : Bool :=
  decide D.is.Nodup && D.defd.all (fun d => d.2 == D.is.map Exp.idx) &&
    D.facts.all fun f => f.1.readsAt D.vars (D.is.map Exp.idx)

variable {D}

/-- The content of `DefFact.wfB`. -/
theorem wf_of_wfB (h : D.wfB = true) :
    D.is.Nodup ∧ (∀ d ∈ D.defd, d.2 = D.is.map Exp.idx) ∧
      ∀ f ∈ D.facts, f.1.readsAt D.vars (D.is.map Exp.idx) = true := by
  simp only [wfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The value of an array read at the indices `is`, with the values `w` for them. -/
theorem read_zip (hn : D.is.Nodup) {w : List ℕ} (hl : D.is.length = w.length) (m : Mem S)
    (z : Var) :
    (m.env (D.is.zip w)).read z (Exp.evalList (m.env (D.is.zip w)) (D.is.map Exp.idx)) =
      (m.arr z w).getD S.dfltVal := by
  change (m.arr z ((Exp.evalList _ _).map S.valIdx)).getD _ = _
  rw [evalList_map_idx, IdxEnv.map_get_zip _ _ hn hl]

/-- The definedness of an array read at the indices `is`, with the values `w` for them. -/
theorem defd_zip (hn : D.is.Nodup) {w : List ℕ} (hl : D.is.length = w.length) (m : Mem S)
    (z : Var) :
    (m.env (D.is.zip w)).defd z (Exp.evalList (m.env (D.is.zip w)) (D.is.map Exp.idx)) =
      (m.arr z w).isSome := by
  change (m.arr z ((Exp.evalList _ _).map S.valIdx)).isSome = _
  rw [evalList_map_idx, IdxEnv.map_get_zip _ _ hn hl]

/-- **The fact at a cell depends only on the arrays it reads, at the cell.** -/
theorem holdsAt_of_agree (hwf : D.wfB = true) {m m' : Mem S} {w : List ℕ} (h : D.HoldsAt m w)
    (ha : ∀ z ∈ D.vars, m'.arr z w = m.arr z w) : D.HoldsAt m' w := by
  obtain ⟨hn, hd, hf⟩ := wf_of_wfB hwf
  obtain ⟨hl, hdef, hfact⟩ := h
  refine ⟨hl, fun d hdm => ?_, fun cb hcb => ?_⟩
  · have e := hd d hdm
    have h1 := hdef d hdm
    rw [e, defd_zip hn hl.symm] at h1 ⊢
    rw [ha d.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hdm))]
    exact h1
  · rw [← hfact cb hcb]
    congr 1
    refine congrArg (· = S.boolVal true) (Exp.eval_readsAt (V := D.vars) (ix := D.is.map Exp.idx)
      (fun z hz => ?_) cb.1 (hf cb hcb))
    rw [read_zip hn hl.symm, read_zip hn hl.symm, ha z hz]

/-- **The facts at a defined cell are kept when the memory extends.** -/
theorem holdsAt_mono (hwf : D.wfB = true) {m m' : Mem S} (hle : Mem.Le m m') {w : List ℕ}
    (hy : (m.arr D.y w).isSome) (h : D.HoldsAt m w) : D.HoldsAt m' w := by
  obtain ⟨hn, hd, -⟩ := wf_of_wfB hwf
  refine holdsAt_of_agree hwf h fun z hz => ?_
  have hdz : (m.arr z w).isSome := by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hz
      have h1 := h.2.1 d hdm
      rwa [hd d hdm, defd_zip hn h.1.symm] at h1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hdz
  rw [hv, hle z w v hv]

end DefFact

/-! ## Declarations with their replication indices -/

/-- The declarations of an oracle set with the replication indices in scope at each, below the
indices `cur`. -/
def OSet.declCurs (cur : List RepIdx) :
    OSet S Imp I → List ((I.Orc × List (Var × S.Ty) × Body S Imp) × List RepIdx)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.declCurs cur ++ Q₂.declCurs cur
  | .repl i _ Q => Q.declCurs (cur ++ [i])
  | .decl o xs b _ => [((o, xs, b), cur)]

/-- The declarations of a package with their replication indices: those of the initial oracle
set, and those of the oracle set of each site with a context, below the indices of the site. -/
def Pkg.declCurs (P : Pkg S Imp I) :
    List ((I.Orc × List (Var × S.Ty) × Body S Imp) × List RepIdx) :=
  P.oracles.declCurs [] ++ P.sites.flatMap fun e =>
    match P.siteCtx e.1 with
    | some c => e.2.declCurs c.cur
    | none => []

/-- The instance of an oracle in an oracle set runs a declaration at the replication indices of
its scope. -/
theorem OSet.inst?_declCurs (ρ : ParamVal) : ∀ (Q : OSet S Imp I) (ιo : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ) (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S Imp),
    Q.inst? ρ ιo o ĩ = some (ι, xs, b) →
    ((o, xs, b), ι.map Prod.fst) ∈ Q.declCurs (ιo.map Prod.fst)
  | .nil, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ιo, o, ĩ, ι, xs, b, h => by
    simp only [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ιo o ĩ with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      exact List.mem_append_left _ (OSet.inst?_declCurs ρ Q₁ ιo o ĩ ι xs b h₁)
    | none =>
      rw [h₁, Option.none_or] at h
      exact List.mem_append_right _ (OSet.inst?_declCurs ρ Q₂ ιo o ĩ ι xs b h)
  | .repl i n Q, ιo, o, [], _, _, _, h => by simp [OSet.inst?] at h
  | .repl i n Q, ιo, o, v :: ĩ, ι, xs, b, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    have h' := OSet.inst?_declCurs ρ Q (ιo ++ [(i, v)]) o ĩ ι xs b h
    simpa [OSet.declCurs] using h'
  | .decl o' xs' b' g, ιo, o, ĩ, ι, xs, b, h => by
    simp only [OSet.inst?] at h
    split_ifs at h with hc
    cases h
    obtain ⟨rfl, rfl⟩ := hc
    simp [OSet.declCurs]

/-- **An available instance runs a declaration at its replication indices**: at a state of the
invariant of the denotation, the instance found by `Pkg.inst?` is a declaration of
`Pkg.declCurs` with the names of its indices. -/
theorem Pkg.inst?_declCurs (ρ : ParamVal) {P : Pkg S Imp I} {st : DenSt S} (hst : P.DenInv st)
    {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    ((o, xs, b), ι.map Prod.fst) ∈ P.declCurs := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  have hm := OSet.inst?_declCurs ρ Q ι0 o _ ι xs b hinst
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact List.mem_append_left _ hm
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have heq := List.find?_some he
    simp only [beq_iff_eq] at heq
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨e, List.mem_of_find?_eq_some he, ?_⟩)
    simp only [heq, hc]
    rwa [hcur] at hm

/-! ## The check -/

namespace DefFact

variable (D : DefFact S)

/-- The facts at a point where `y` is written: the facts are among the path facts `F`, the arrays
of `defd` among the arrays `K` known defined at the current indices, and the rest `k` of the body
writes no variable the fact reads. -/
def atDef (F : PathFacts S) (K : List Var) (k : Body S Imp) : Bool :=
  D.facts.all (fun f => decide (f ∈ F)) && D.defd.all (fun d => K.contains d.1) &&
    D.vars.all fun z => !k.defs.contains z

/-- The check after a write of the variables `Y`: the facts at the write when it writes `y`, the
check `ok` of the rest otherwise. -/
def dfStep (Y : List Var) (F : PathFacts S) (K : List Var) (ok : Bool) (k : Body S Imp) : Bool :=
  if D.y ∈ Y then D.atDef F K k else ok

end DefFact

/-- The arrays required by a branch of a `find` at the indices `is`. -/
def defdAt (is : List RepIdx) (defd : List (Var × List (Exp S))) : List Var :=
  defd.filterMap fun d => if d.2 = is.map Exp.idx then some d.1 else none

mutual

/-- **The facts at the writes of `y` in a body**, under the path facts `F` and the arrays `K`
known defined at the current indices: each write of `y` passes `DefFact.atDef`; a call does not
write `y`. -/
def Body.dfOk (D : DefFact S) : PathFacts S → List Var → Body S Imp → Bool
  | _, _, .ret _ _ => true
  | _, _, .yield => true
  | _, _, .abort _ => true
  | F, K, .sample x _ k =>
    D.dfStep [x] (F.kill [x]) ([x] ++ K) (Body.dfOk D (F.kill [x]) ([x] ++ K) k) k
  | F, K, .assign x _ k =>
    D.dfStep [x] (F.kill [x]) ([x] ++ K) (Body.dfOk D (F.kill [x]) ([x] ++ K) k) k
  | F, K, .letPat p _ k₁ k₂ =>
    D.dfStep p.vars (F.kill p.vars) (p.vars ++ K)
      (Body.dfOk D (F.kill p.vars) (p.vars ++ K) k₁) k₁ && Body.dfOk D F K k₂
  | F, K, .setCell c _ k => Body.dfOk D (F.killCell c) K k
  | F, K, .ite c k₁ k₂ => Body.dfOk D ((c, true) :: F) K k₁ && Body.dfOk D ((c, false) :: F) K k₂
  | F, K, .find bs k => Branches.dfOk D F K bs && Body.dfOk D F K k
  | F, K, .event _ _ k => Body.dfOk D F K k
  | F, K, .insert _ _ k => Body.dfOk D F K k
  | F, K, .get _ ps c k₁ k₂ =>
    D.dfStep (Pat.varsList ps) ((c, true) :: F.kill (Pat.varsList ps)) (Pat.varsList ps ++ K)
      (Body.dfOk D ((c, true) :: F.kill (Pat.varsList ps)) (Pat.varsList ps ++ K) k₁) k₁ &&
      Body.dfOk D F K k₂
  | F, K, .call xs _ _ k => !xs.contains D.y && Body.dfOk D (F.kill xs) K k
  | F, K, .hybrid _ _ b₁ b₀ => Body.dfOk D F K b₁ && Body.dfOk D F K b₀

/-- The facts at the writes of `y` in the branches of a `find`, each under its branch facts, with
its index variables and its required arrays at the indices `is` known defined. -/
def Branches.dfOk (D : DefFact S) : PathFacts S → List Var → Branches S Imp → Bool
  | _, _, .nil => true
  | F, K, .cons us defd c k rest =>
    D.dfStep (us.map Prod.fst) (brFacts F us defd c) (us.map Prod.fst ++ defdAt D.is defd ++ K)
      (Body.dfOk D (brFacts F us defd c) (us.map Prod.fst ++ defdAt D.is defd ++ K) k) k &&
      Branches.dfOk D F K rest

end

/-- **The check of a fact at the definition of `y`** in a package: the fact reads its arrays at
`is` (`DefFact.wfB`), `y` is no draw of the first activation and no argument of a declaration,
and each declaration whose body defines `y` is under the replication indices `is` and passes
`Body.dfOk` from its arguments known defined. -/
def Pkg.defFactOk (D : DefFact S) (P : Pkg S Imp I) : Bool :=
  D.wfB && !(P.init.map Prod.fst).contains D.y &&
    P.declCurs.all fun dc =>
      !(dc.1.2.1.map Prod.fst).contains D.y &&
        (!dc.1.2.2.defs.contains D.y ||
          (decide (dc.2 = D.is) && Body.dfOk D [] (dc.1.2.1.map Prod.fst) dc.1.2.2))

/-! ## Runs of a body with the facts -/

section Post

variable (ρ : ParamVal) (D : DefFact S) (ι : IdxEnv)

/-- The conclusion at the end of a call at the indices `ι`: `y` is undefined there, or the fact
holds at `y[ι]`. -/
def DefFact.Post (m : Mem S) : Prop := m.arr D.y ι.vals = none ∨ D.HoldsAt m ι.vals

variable {ρ D ι}

/-- A run whose writes are in a region keeps a property of memories that the arrays outside the
region determine. -/
theorem Prog.safe_post_region {α : Type} (R : Var → List ℕ → Prop) (Q : Mem S → Prop)
    (hQ : ∀ m m' : Mem S, (∀ z w, ¬ R z w → m'.arr z w = m.arr z w) → Q m → Q m') :
    ∀ (prog : Prog S Imp α) (s : HSt S),
      Prog.Safe (memH ρ) (fun op _ => op.WritesR R) (fun _ _ => True) prog s → Q s.1 →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => Q s'.1) prog s := by
  intro prog
  induction prog with
  | pure x => exact fun _ _ h => h
  | liftBind op k ih =>
    intro s hs h
    refine ⟨trivial, fun r hr => ih r.1 r.2 (hs.2 r hr) (hQ _ _ (fun z w hz => ?_) h)⟩
    rcases memH_arr_region ρ hr hs.1 z w with e | e
    · exact e
    · exact absurd e hz

/-- The index values of the indices `is` at indices with these names. -/
theorem DefFact.evalList_cur (hn : D.is.Nodup) (hι : ι.map Prod.fst = D.is) (m : Mem S) :
    (Exp.evalList (m.env ι) (D.is.map Exp.idx)).map S.valIdx = ι.vals := by
  rw [evalList_map_idx, ← hι, IdxEnv.map_get ι (hι ▸ hn)]

/-- Indices with the names `is` are the zip of `is` with their values. -/
theorem DefFact.zip_cur (hι : ι.map Prod.fst = D.is) : D.is.zip ι.vals = ι := by
  rw [← hι, IdxEnv.vals, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]

/-- At a point where the check of a write of `y` passes, the fact holds at `y[ι]`. -/
theorem DefFact.holdsAt_of_atDef (hwf : D.wfB = true) (hι : ι.map Prod.fst = D.is)
    {F : PathFacts S} {K : List Var} {k : Body S Imp} (h : D.atDef F K k = true) {m : Mem S}
    (hF : F.Holds (m.env ι)) (hK : ∀ z ∈ K, (m.arr z ι.vals).isSome) : D.HoldsAt m ι.vals := by
  obtain ⟨hn, hd, -⟩ := DefFact.wf_of_wfB hwf
  simp only [DefFact.atDef, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  have hl : D.is.length = ι.vals.length := by rw [← hι, IdxEnv.vals, List.length_map,
    List.length_map]
  refine ⟨hl.symm, fun d hdm => ?_, fun cb hcb => ?_⟩
  · rw [hd d hdm, DefFact.defd_zip hn hl]
    exact hK d.1 (h.1.2 d hdm)
  · rw [DefFact.zip_cur hι]
    exact hF cb (h.1.1 cb hcb)

/-- After a point where the check of a write of `y` passes, the rest of the body keeps the fact
at `y[ι]`. -/
theorem DefFact.post_of_atDef (hwf : D.wfB = true) (hι : ι.map Prod.fst = D.is)
    {F : PathFacts S} {K : List Var} {k : Body S Imp} (h : D.atDef F K k = true) (s : HSt S)
    (hF : F.Holds (s.1.env ι)) (hK : ∀ z ∈ K, (s.1.arr z ι.vals).isSome) :
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => D.Post ι s'.1) (k.lower ρ ι) s := by
  have hk : ∀ z ∈ D.vars, z ∉ k.defs := by
    intro z hz hm
    simp only [DefFact.atDef, Bool.and_eq_true, List.all_eq_true] at h
    grind
  have hs := Prog.Safe.mono (fun op _ hop => CvOp.writesR_of_writesIn
    (R := fun z w => z ∈ k.defs ∧ w = ι.vals) (fun y hy => ⟨hy, rfl⟩) op hop)
    (fun _ _ h => h) _ s (Body.lower_writes ρ ι k.defs k (fun _ h => h) s)
  refine Prog.Safe.mono (fun _ _ h => h) (fun _ _ h => Or.inr h) _ s
    (Prog.safe_post_region _ (fun m => D.HoldsAt m ι.vals) (fun m m' hmm h' =>
      DefFact.holdsAt_of_agree hwf h' fun z hz => hmm z _ fun hR => hk z hz hR.1) _ s hs
      (DefFact.holdsAt_of_atDef hwf hι h hF hK))

/-- The step of `Body.dfPost` after a write of the variables `Y` by the bindings `bs`. -/
theorem DefFact.safe_dfStep (hwf : D.wfB = true) (hι : ι.map Prod.fst = D.is) {Y : List Var}
    {bs : List (Var × Val S)} (hbY : ∀ z ∈ bs.map Prod.fst, z ∈ Y) {F : PathFacts S}
    {K : List Var} {ok : Bool} {k : Body S Imp} (hok : D.dfStep Y F K ok k = true) {s : HSt S}
    (hF : F.Holds ((s.1.write ι.vals bs).env ι))
    (hK : ∀ z ∈ K, ((s.1.write ι.vals bs).arr z ι.vals).isSome)
    (hy : s.1.arr D.y ι.vals = none)
    (IH : ok = true → ∀ s' : HSt S, F.Holds (s'.1.env ι) →
      (∀ z ∈ K, (s'.1.arr z ι.vals).isSome) → s'.1.arr D.y ι.vals = none →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => D.Post ι s'.1) (k.lower ρ ι) s') :
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => D.Post ι s'.1) (k.lower ρ ι)
      (s.1.write ι.vals bs, s.2) := by
  unfold DefFact.dfStep at hok
  split_ifs at hok with hyY
  · exact DefFact.post_of_atDef hwf hι hok _ hF hK
  · refine IH hok _ hF hK ?_
    rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => hyY (hbY _ h))]
    exact hy

mutual

/-- **A run of a body passing the check ends with the fact at `y[ι]`**, from a state where the
path facts hold, the arrays `K` are defined at `ι` and `y` is not. -/
theorem Body.dfPost (hwf : D.wfB = true) (hι : ι.map Prod.fst = D.is) :
    ∀ (b : Body S Imp) (F : PathFacts S) (K : List Var) (s : HSt S), b.dfOk D F K = true →
      F.Holds (s.1.env ι) → (∀ z ∈ K, (s.1.arr z ι.vals).isSome) →
      s.1.arr D.y ι.vals = none →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => D.Post ι s'.1) (b.lower ρ ι) s
  | .ret _ _, _, _, s, _, _, _, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      exact Or.inl hy⟩
  | .yield, _, _, _, _, _, _, hy => Or.inl hy
  | .abort _, _, _, s, _, _, _, hy => ⟨trivial, fun r hr => by
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact Or.inl hy⟩
  | .sample x t k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      rcases r with ⟨v, s1⟩
      have e := memH_sample_eq ρ hr
      simp only at e
      subst e
      refine ⟨trivial, fun r' hr' => ?_⟩
      rcases r' with ⟨u, s2⟩
      have e2 := memH_write_eq ρ hr'
      simp only at e2
      subst e2
      exact DefFact.safe_dfStep hwf hι (by simp) hok
        (PathFacts.holds_kill_write hF _ _ _ (by simp))
        (fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · exact Mem.write_isSome_of_mem _ _ _ _ (by simpa using hz)
          · exact Mem.write_isSome _ _ _ _ _ (hK z hz)) hy
        fun h s' hF' hK' hy' => Body.dfPost hwf hι k _ _ s' h hF' hK' hy'⟩
  | .assign x m k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      rcases r' with ⟨u, s2⟩
      have e2 := memH_write_eq ρ hr'
      simp only at e2
      subst e2
      exact DefFact.safe_dfStep hwf hι (by simp) hok
        (PathFacts.holds_kill_write hF _ _ _ (by simp))
        (fun z hz => by
          rcases List.mem_append.1 hz with hz | hz
          · exact Mem.write_isSome_of_mem _ _ _ _ (by simpa using hz)
          · exact Mem.write_isSome _ _ _ _ _ (hK z hz)) hy
        fun h s' hF' hK' hy' => Body.dfPost hwf hι k _ _ s' h hF' hK' hy'⟩
  | .letPat p m k₁ k₂, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := memH_matchPat_eq ρ hr'
      simp only [Body.dfOk, Bool.and_eq_true] at hok
      dsimp only
      split
      · rename_i bs hbs
        have hv := Pat.matchIn_vars _ p _ bs hbs
        refine ⟨trivial, fun r'' hr'' => ?_⟩
        rcases r'' with ⟨u, s2⟩
        have e2 := memH_write_eq ρ hr''
        simp only at e2
        subst e2
        exact DefFact.safe_dfStep hwf hι (fun z hz => hv ▸ hz) hok.1
          (PathFacts.holds_kill_write hF _ _ _ (fun z hz => hv ▸ hz))
          (fun z hz => by
            rcases List.mem_append.1 hz with hz | hz
            · exact Mem.write_isSome_of_mem _ _ _ _ (hv ▸ hz)
            · exact Mem.write_isSome _ _ _ _ _ (hK z hz)) hy
          fun h s' hF' hK' hy' => Body.dfPost hwf hι k₁ _ _ s' h hF' hK' hy'
      · exact Body.dfPost hwf hι k₂ F K _ hok.2 hF hK hy⟩
  | .setCell c m k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.dfPost hwf hι k _ K _ hok (PathFacts.holds_killCell hF c _) hK hy⟩
  | .ite c k₁ k₂, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      simp only [Body.dfOk, Bool.and_eq_true] at hok
      dsimp only
      split_ifs with h
      · refine Body.dfPost hwf hι k₁ _ K s hok.1 (fun cb hcb => ?_) hK hy
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [Exp.evalList] using h
        · exact hF cb hcb
      · refine Body.dfPost hwf hι k₂ _ K s hok.2 (fun cb hcb => ?_) hK hy
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [Exp.evalList] using h
        · exact hF cb hcb⟩
  | .find bs k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
      simp only [Body.dfOk, Bool.and_eq_true] at hok
      cases o with
      | none => exact Body.dfPost hwf hι k F K s hok.2 hF hK hy
      | some jv =>
        refine ⟨trivial, fun r' hr' => ?_⟩
        rcases r' with ⟨u, s2⟩
        have e2 := memH_write_eq ρ hr'
        simp only at e2
        subst e2
        obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ ho
        obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ _ ho
        rw [hbr, Option.some.injEq] at hbr'
        subst hbr'
        exact Branches.dfPost hwf hι bs F K jv.1 jv.2 s hok.1 hF hK hy br hbr hh hlen⟩
  | .event _ ms k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.dfPost hwf hι k F K _ hok hF hK hy⟩
  | .insert _ ms k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.dfPost hwf hι k F K _ hok hF hK hy⟩
  | .get t ps c k₁ k₂, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
      simp only [Body.dfOk, Bool.and_eq_true] at hok
      cases o with
      | none => exact Body.dfPost hwf hι k₂ F K s hok.2 hF hK hy
      | some bs =>
        obtain ⟨ent, -, hm, hc⟩ := getDist_mem_support s.1 ι t ps c bs ho
        have hv := Pat.matchList_vars _ ps ent bs hm
        refine ⟨trivial, fun r' hr' => ?_⟩
        rcases r' with ⟨u, s2⟩
        have e2 := memH_write_eq ρ hr'
        simp only at e2
        subst e2
        refine DefFact.safe_dfStep hwf hι (fun z hz => hv ▸ hz) hok.1 (fun cb hcb => ?_)
          (fun z hz => by
            rcases List.mem_append.1 hz with hz | hz
            · exact Mem.write_isSome_of_mem _ _ _ _ (hv ▸ hz)
            · exact Mem.write_isSome _ _ _ _ _ (hK z hz)) hy
          fun h s' hF' hK' hy' => Body.dfPost hwf hι k₁ _ _ s' h hF' hK' hy'
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa using hc
        · exact PathFacts.holds_kill_write hF _ _ _ (fun z hz => hv ▸ hz) cb hcb⟩
  | .call xs q ms k, F, K, s, hok, hF, hK, hy => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
      refine ⟨trivial, fun r'' hr'' => ?_⟩
      rcases r'' with ⟨u, s2⟩
      have e2 := memH_write_eq ρ hr''
      simp only at e2
      subst e2
      simp only [Body.dfOk, Bool.and_eq_true] at hok
      have hzip : ∀ z ∈ (xs.zip (Imp.answer q a)).map Prod.fst, z ∈ xs := fun z hz => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
        exact (List.of_mem_zip hp).1
      refine Body.dfPost hwf hι k _ K _ hok.2 (PathFacts.holds_kill_write hF _ _ _ hzip)
        (fun z hz => Mem.write_isSome _ _ _ _ _ (hK z hz)) ?_
      rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => ?_)]
      · exact hy
      · have := hzip _ h
        simp_all⟩
  | .hybrid i p b₁ b₀, F, K, s, hok, hF, hK, hy => by
      simp only [Body.dfOk, Bool.and_eq_true] at hok
      simp only [Body.lower]
      split
      · exact Body.dfPost hwf hι b₁ F K s hok.1 hF hK hy
      · exact Body.dfPost hwf hι b₀ F K s hok.2 hF hK hy

/-- The run of the branch `j` of a `find` chosen at the index values `vs`, from the state after
the write of its index variables. -/
theorem Branches.dfPost (hwf : D.wfB = true) (hι : ι.map Prod.fst = D.is) :
    ∀ (bs : Branches S Imp) (F : PathFacts S) (K : List Var) (j : ℕ) (vs : List ℕ) (s : HSt S),
      Branches.dfOk D F K bs = true → F.Holds (s.1.env ι) →
      (∀ z ∈ K, (s.1.arr z ι.vals).isSome) → s.1.arr D.y ι.vals = none →
      ∀ br, bs.query[j]? = some br → br.holds s.1 ι vs = true → vs.length = br.1.length →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => D.Post ι s'.1)
        (Branches.lowerAt ρ ι bs j) (s.1.write ι.vals (findBind (bs.vars j) vs), s.2)
  | .nil, _, _, _, _, _, _, _, _, _, br, hbr, _, _ => by simp [Branches.query] at hbr
  | .cons us defd c k rest, F, K, 0, vs, s, hok, hF, hK, hy, br, hbr, hh, hlen => by
      simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      simp only [Branches.dfOk, Bool.and_eq_true] at hok
      have hvars : (Branches.cons us defd c k rest).vars 0 = us := rfl
      rw [hvars]
      have hfst := findBind_fst (S := S) us vs hlen
      have hh' := hh
      simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true] at hh'
      obtain ⟨hn, hd, -⟩ := DefFact.wf_of_wfB hwf
      refine DefFact.safe_dfStep hwf hι (fun z hz => hfst ▸ hz) hok.1
        (holds_brFacts hF (us, defd, c) vs hh) (fun z hz => ?_) hy
        fun h s' hF' hK' hy' => Body.dfPost hwf hι k _ _ s' h hF' hK' hy'
      rcases List.mem_append.1 hz with hz | hz
      · rcases List.mem_append.1 hz with hz | hz
        · exact Mem.write_isSome_of_mem _ _ _ _ (hfst ▸ hz)
        · simp only [defdAt, List.mem_filterMap, Option.ite_none_right_eq_some,
            Option.some.injEq] at hz
          obtain ⟨d, hdm, hd2, rfl⟩ := hz
          have h1 := hh'.1 d hdm
          rw [hd2] at h1
          change ((_ : Mem S).arr d.1 ((Exp.evalList _ _).map S.valIdx)).isSome = true at h1
          rwa [DefFact.evalList_cur hn hι] at h1
      · exact Mem.write_isSome _ _ _ _ _ (hK z hz)
  | .cons us defd c k rest, F, K, j + 1, vs, s, hok, hF, hK, hy, br, hbr, hh, hlen => by
      simp only [Branches.dfOk, Bool.and_eq_true] at hok
      have hv : (Branches.cons us defd c k rest).vars (j + 1) = rest.vars j := by
        simp [Branches.vars, Branches.query]
      rw [hv]
      exact Branches.dfPost hwf hι rest F K j vs s hok.2 hF hK hy br
        (by simpa [Branches.query] using hbr) hh hlen

end

/-- **A call that writes `y` at its indices ends with the fact there**: a call of a declaration
whose body passes the check from its arguments, where `y` is no draw and no argument and is
undefined at the indices of the call. -/
theorem Pkg.callProg_dfPost (hwf : D.wfB = true) (hι : ι.map Prod.fst = D.is) (P : Pkg S Imp I)
    (started : Bool) (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (s : HSt S)
    (hinit : D.y ∉ P.init.map Prod.fst) (hxs : D.y ∉ xs.map Prod.fst)
    (hlen : xs.length ≤ vs.length) (hok : b.dfOk D [] (xs.map Prod.fst) = true)
    (hy : s.1.arr D.y ι.vals = none) :
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => D.Post ι s'.1)
      (P.callProg ρ started ι xs vs b) s := by
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ s => s.1.arr D.y ι.vals = none) ?_ fun _ s' hs' => ?_
  · cases started
    · exact Prog.safe_post_region _ (fun m => m.arr D.y ι.vals = none)
        (fun m m' h hm => by rw [h _ _ fun hR => hinit hR.1]; exact hm) _ s
        (Prog.Safe.mono (fun _ _ h => h) (fun _ _ _ => trivial) _ _
          (initFold_writesR ρ (fun z w => z ∈ P.init.map Prod.fst ∧ w = []) P.init
            (fun y hy => ⟨List.mem_map_of_mem hy, rfl⟩) s)) hy
    · exact hy
  · refine ⟨trivial, fun r hr => ?_⟩
    rcases r with ⟨u, s2⟩
    have e2 := memH_write_eq ρ hr
    simp only at e2
    subst e2
    have hfst : ((xs.map Prod.fst).zip vs).map Prod.fst = xs.map Prod.fst :=
      List.map_fst_zip (by simpa using hlen)
    refine Body.dfPost hwf hι b [] _ _ hok (fun _ h => by cases h)
      (fun z hz => Mem.write_isSome_of_mem _ _ _ _ (by rw [hfst]; exact hz)) ?_
    rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by rw [hfst]; exact hxs))]
    exact hs'

end Post

/-! ## The facts along the system of a game -/

section Kept

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The content of `Pkg.defFactOk`. -/
theorem Pkg.defFactOk_spec {D : DefFact S} {P : Pkg S Imp I} (hD : P.defFactOk D = true) :
    D.wfB = true ∧ D.y ∉ P.init.map Prod.fst ∧ ∀ dc ∈ P.declCurs,
      D.y ∉ dc.1.2.1.map Prod.fst ∧ (D.y ∈ dc.1.2.2.defs →
        dc.2 = D.is ∧ Body.dfOk D [] (dc.1.2.1.map Prod.fst) dc.1.2.2 = true) := by
  simp only [Pkg.defFactOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hD
  grind

variable {ρ enc}

/-- **An unblocked call keeps the fact.** -/
theorem Pkg.defFact_step {G : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {D : DefFact S} (hD : G.defFactOk D = true)
    {c : CvConf (G.game ρ enc)} (hc : G.ConfInv ρ enc c) (hH : D.Holds c.st.1.mem)
    (a : CvCall I) (hb : (G.game ρ enc).blocked c a = false)
    {r : (G.game ρ enc).State × CvRet (I.Res a.1) × List I.Ev}
    (hr : r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
      c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support) :
    D.Holds ((G.game ρ enc).ans c a r).1.st.1.mem := by
  obtain ⟨hwf, hinit, hall⟩ := Pkg.defFactOk_spec hD
  have hle := Pkg.confInv_step_le hG henc hpf hc a hb hr
  intro w v hv
  by_cases hold : (c.st.1.mem.arr D.y w).isSome
  · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hold
    exact DefFact.holdsAt_mono hwf hle hold (hH w v' hv')
  obtain ⟨o, i, x⟩ := a
  simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
  obtain ⟨⟨⟨-, hu⟩, hav⟩, -⟩ := hb
  have hav' : (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome = true := hav
  obtain ⟨⟨ι, xs, b⟩, hinst⟩ := Option.isSome_iff_exists.1 hav'
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have hret := OracleAdv.returns_of_mem_support_run _ _ _ y hy
  simp only [Pkg.den, hinst] at hret
  obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hret
  have hy1 := (OracleAdv.returns_ret_iff _ _).1 hr'
  have hst : y.1.1 = c.st.1.after ι out.2 s'.1 := by rw [hy1]
  have hmem : ((G.game ρ enc).ans c ⟨o, i, x⟩ ((y.1.1, y.2), y.1.2)).1.st.1.mem = s'.1 := by
    simp only [CvGame.ans, CvGame.next]
    rw [hst]
    rfl
  rw [hmem] at hv ⊢
  have hsafe := Pkg.callProg_safe ρ G c.st.1.started ι xs (enc.arg o x) b (c.st.1.mem, [])
  have hframe := Prog.run_arr_region ρ _ _ _ (Prog.Safe.mono (fun _ _ h => h)
    (fun _ _ _ => trivial) _ _ hsafe) hx
  rcases hframe D.y w with e | ⟨hz, -, -⟩ | ⟨hz, rfl⟩
  · rw [e] at hv
    change c.st.1.mem.arr D.y w = some v at hv
    simp [hv] at hold
  · exact absurd hz hinit
  · obtain ⟨hxs, hdef⟩ := hall _ (Pkg.inst?_declCurs ρ hc.den hinst)
    have hyb : D.y ∈ b.defs := by
      rcases List.mem_append.1 hz with h | h
      · exact absurd h hxs
      · exact h
    obtain ⟨hcur, hok⟩ := hdef hyb
    obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hG hc.den hinst
    have hfresh := hc.fresh_inst hG hpf hu hinst D.y hz
    rcases Prog.returns_of_safe _ _ (Pkg.callProg_dfPost hwf hcur G c.st.1.started xs
        (enc.arg o x) b _ hinit hxs (henc o xs b hdec x) hok hfresh) hx with h | h
    · rw [h] at hv
      cases hv
    · exact h

/-- **The fact holds along the system of a game.** A fact that passes the check
`Pkg.defFactOk` in a well-formed game with sized arguments and prefix-free indices holds at every
configuration of an invariant that holds at the start and is kept by every unblocked call. The
statement has the form of `Pkg.DenArrKept` (core `Pass/Exact.lean`). -/
theorem Pkg.defFact_kept {G : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {D : DefFact S} (hD : G.defFactOk D = true) :
    ∃ J : CvConf (G.game ρ enc) → Prop, J (G.game ρ enc).sys.init ∧
      (∀ c, J c → D.Holds c.st.1.mem) ∧
      ∀ c (a : CvCall I), J c → (G.game ρ enc).blocked c a = false →
        ∀ r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
          c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support,
        J ((G.game ρ enc).ans c a r).1 := by
  refine ⟨fun c => G.ConfInv ρ enc c ∧ D.Holds c.st.1.mem, ⟨G.confInv_init, fun w v hv => ?_⟩,
    fun c hc => hc.2, fun c a hc hb r hr => ⟨Pkg.confInv_step hG henc hpf hc.1 a hb hr,
      Pkg.defFact_step hG henc hpf hD hc.1 hc.2 a hb hr⟩⟩
  rw [(Pkg.confInv_init (ρ := ρ) (enc := enc) G).unstarted rfl] at hv
  cases hv

/-- **Several facts hold along the system of a game**, together with the configuration invariant
`Pkg.ConfInv`. -/
theorem Pkg.defFacts_kept {G : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {Ds : List (DefFact S)} (hD : ∀ D ∈ Ds, G.defFactOk D = true) :
    ∃ J : CvConf (G.game ρ enc) → Prop, J (G.game ρ enc).sys.init ∧
      (∀ c, J c → G.ConfInv ρ enc c ∧ ∀ D ∈ Ds, D.Holds c.st.1.mem) ∧
      ∀ c (a : CvCall I), J c → (G.game ρ enc).blocked c a = false →
        ∀ r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
          c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support,
        J ((G.game ρ enc).ans c a r).1 := by
  refine ⟨fun c => G.ConfInv ρ enc c ∧ ∀ D ∈ Ds, D.Holds c.st.1.mem,
    ⟨G.confInv_init, fun D _ w v hv => ?_⟩, fun c hc => hc,
    fun c a hc hb r hr => ⟨Pkg.confInv_step hG henc hpf hc.1 a hb hr,
      fun D hDm => Pkg.defFact_step hG henc hpf (hD D hDm) hc.1 (hc.2 D hDm) a hb hr⟩⟩
  rw [(Pkg.confInv_init (ρ := ρ) (enc := enc) G).unstarted rfl] at hv
  cases hv

end Kept

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.ReadsCell

/-!
# Insertion, local inlining and use of call-local assignments

CryptoVerif's `remove_assign` and `use_variable` on terms that read replication indices, cells
and call-local variables, and the insertion of an assignment, as passes of the game language.

* `insertAssign s p x M` places `x <- M` before the body at the path `p` of the oracle set of the
  site `s`. It is checked as the inverse of `dropDead [x]`, and its soundness is the symmetric
  form of `dropDead_sound`.
* `inlineLocal x` replaces every read of `x` by the term `M` of its definitions `x <- M` and
  removes them. Each read of `x` is at the current indices (`Pkg.locB [x]`) and follows a
  definition on its path with no write in between to a variable or a cell that `M` reads
  (`Body.ilB`), so the read has the value of `M`.
* `useVar x M` replaces the occurrences of `M` after a definition `x <- M` by `x` at the current
  indices. It is checked by `inlineLocal x` giving the same game before and after.

## Main results

* `insertAssign`, `insertAssign_sound`.
* `Body.ilB`, `ilDeclOk`, `Body.sim_il`, `inlineLocal`, `inlineLocal_sound`.
* `Exp.replT`, `Body.useV`, `OSet.useV`, `Pkg.useV`, `useVar`, `useVar_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Insertion of an assignment -/

/-- Encodings sized for a package with its bodies mapped are sized for the package. -/
theorem ExportEnc.argsSized_of_mapBody {enc : ExportEnc S I} {P : Pkg S Imp I}
    (T : Body S Imp → Body S Imp) (h : enc.ArgsSized (P.mapBody T)) : enc.ArgsSized P := by
  intro o xs b hd a
  refine h o xs (T b) ?_ a
  rw [Pkg.decls_mapBody]
  exact List.mem_map_of_mem (f := fun d => (d.1, d.2.1, T d.2.2)) hd

/-- The package `dropDead` returns is the package with its bodies mapped by `Body.dropD`. -/
theorem dropDead_eq {xs : List Var} {P Q : Pkg S Imp I} (h : dropDead xs P = some Q) :
    Q = P.mapBody (Body.dropD xs) := by
  unfold dropDead at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- **Insertion of an assignment.** The body at the path `p` of the oracle set of the site `s`
preceded by `x <- M`, when `dropDead [x]` removes exactly this binder; `none` otherwise. -/
def insertAssign (s : Option Site) (p : Path) (x : Var) (M : Exp S) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  match P.at? s p with
  | none => none
  | some b =>
    if dropDead [x] (P.replace s p (.assign x M b)) = some P then
      some (P.replace s p (.assign x M b))
    else none

section InsertSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `insertAssign`.** A game and the game `insertAssign` returns are
indistinguishable with bound `0`. -/
theorem insertAssign_sound {G G' : Game S I} {s : Option Site} {p : Path} {x : Var} {M : Exp S}
    (henc : enc.ArgsSized G) (h : insertAssign s p x M G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold insertAssign at h
  split at h
  · cases h
  · split_ifs at h with hd
    cases h
    have henc' := ExportEnc.argsSized_of_mapBody (Body.dropD [x]) (dropDead_eq hd ▸ henc)
    exact fun ζ => (dropDead_sound ρ enc [x] henc' hd ζ).symm

end InsertSound

/-! ## Local inlining: terms -/

/-- The side condition of `inlineLocal` on a term: no definedness test of `x`, and no read of `x`
unless the definition of `x` is valid (`act`). -/
def Exp.ilOk (x : Var) (act : Bool) (m : Exp S) : Bool := m.noDef x && (act || !m.occurs x)

/-- `Exp.ilOk` on a list of terms. -/
def Exp.ilOkList (x : Var) (act : Bool) (ms : List (Exp S)) : Bool :=
  Exp.noDefList x ms && (act || !Exp.occursList x ms)

/-- `Exp.ilOk` of a term is `Exp.ilOkList` of the singleton. -/
theorem Exp.ilOkList_singleton {x : Var} {act : Bool} {m : Exp S} (h : m.ilOk x act = true) :
    Exp.ilOkList x act [m] = true := by
  simp only [Exp.ilOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  simp [Exp.ilOkList, Exp.noDefList, Exp.occursList, h.1]
  grind

/-- Every defined read of `x` holds the value of `M` at the current indices while the definition
of `x` is valid. -/
def IlInv (x : Var) (M : Exp S) (ι : IdxEnv) (act : Bool) (m : Mem S) : Prop :=
  act = true → m.arr x ι.vals = some (M.eval (m.env ι))

section EvalIl

variable {x : Var} {M : Exp S} {cur : List RepIdx} {L : List Var} {ι : IdxEnv} {act : Bool}
  {ML : Mem S}

mutual

/-- A term passing `Exp.locOk [x]` and `Exp.ilOk x act` evaluates, with `M` substituted for `x`,
at the memory with `x` erased as at the memory, under the invariant of `x`. -/
theorem Exp.eval_il (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals)
    (hinv : IlInv x M ι act ML) :
    ∀ m : Exp S, m.locOk [x] cur L = true → m.noDef x = true → (m.occurs x = true → act = true) →
      (m.subst (raSubst x M) .idx).eval ((ML.erase [x]).env ι) = m.eval (ML.env ι)
  | .var y ix, hl, hn, ha => by
    simp only [Exp.locOk, Bool.and_eq_true] at hl
    have hix := Exp.evalList_il hMx hcur hinv ix hl.2 (by simpa only [Exp.noDef] using hn)
      fun h => ha (by simp [Exp.occurs, h])
    rw [Exp.subst]
    by_cases hy : y = x
    · subst hy
      have hact := ha (by simp [Exp.occurs])
      simp only [locRd, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hl
      obtain ⟨⟨-, rfl⟩, -⟩ := hl
      simp only [raSubst, ↓reduceIte]
      change _ = (ML.arr y ((Exp.evalList (ML.env ι) (cur.map Exp.idx)).map S.valIdx)).getD
        S.dfltVal
      rw [evalList_map_idx, hcur, hinv hact, Option.getD_some]
      refine Exp.eval_congr (e := (ML.erase [y]).env ι) (e' := ML.env ι) rfl rfl M
        fun z hz => Mem.env_congr ι (Mem.erase_arr_of_not_mem [y] ML z ?_)
      simp only [List.mem_singleton]
      rintro rfl
      rw [hMx] at hz
      cases hz
    · simp only [raSubst, hy, ↓reduceIte]
      rw [Exp.eval, Exp.eval, hix]
      have hyx : y ∉ [x] := by simpa using hy
      simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hyx]
  | .idx i, _, _, _ => by rw [Exp.subst, Exp.eval, Exp.eval]; rfl
  | .cell c, _, _, _ => rfl
  | .isDef y ix, hl, hn, ha => by
    simp only [Exp.locOk, Bool.and_eq_true] at hl
    simp only [Exp.noDef, Bool.and_eq_true, bne_iff_ne, ne_eq] at hn
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_il hMx hcur hinv ix hl.2 hn.2
      fun h => ha (by simp [Exp.occurs, h])]
    have hyx : y ∉ [x] := by simpa using hn.1
    simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hyx]
  | .app f args, hl, hn, ha => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_il hMx hcur hinv args
      (by simpa only [Exp.locOk] using hl) (by simpa only [Exp.noDef] using hn)
      fun h => ha (by simpa only [Exp.occurs] using h)]

/-- `Exp.eval_il` on lists of terms. -/
theorem Exp.evalList_il (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals)
    (hinv : IlInv x M ι act ML) :
    ∀ ms : List (Exp S), Exp.locOkList [x] cur L ms = true → Exp.noDefList x ms = true →
      (Exp.occursList x ms = true → act = true) →
      Exp.evalList ((ML.erase [x]).env ι) (Exp.substList (raSubst x M) .idx ms) =
        Exp.evalList (ML.env ι) ms
  | [], _, _, _ => rfl
  | m :: ms, hl, hn, ha => by
    simp only [Exp.locOkList, Bool.and_eq_true] at hl
    simp only [Exp.noDefList, Bool.and_eq_true] at hn
    rw [Exp.substList, Exp.evalList, Exp.evalList,
      Exp.eval_il hMx hcur hinv m hl.1 hn.1 fun h => ha (by simp [Exp.occursList, h]),
      Exp.evalList_il hMx hcur hinv ms hl.2 hn.2 fun h => ha (by simp [Exp.occursList, h])]

end

/-- `Exp.evalList_il` under `Exp.ilOkList`. -/
theorem Exp.evalList_il' (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals)
    (hinv : IlInv x M ι act ML) (L : List Var) (ms : List (Exp S))
    (hl : Exp.locOkList [x] cur L ms = true)
    (hk : Exp.ilOkList x act ms = true) :
    Exp.evalList ((ML.erase [x]).env ι) (Exp.substList (raSubst x M) .idx ms) =
      Exp.evalList (ML.env ι) ms := by
  simp only [Exp.ilOkList, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hk
  refine Exp.evalList_il (L := L) hMx hcur hinv ms hl hk.1 fun h => ?_
  rcases hk.2 with h' | h'
  · exact h'
  · rw [h'] at h
    cases h

/-- Writes of variables other than `x` keep the invariant of `x`, invalidated unless no written
variable occurs in `M`. -/
theorem IlInv.write (hinv : IlInv x M ι act ML) {act' : Bool} (ĩ : List ℕ)
    (bs : List (Var × Val S)) (hbs : ∀ b ∈ bs, b.1 ≠ x)
    (hM : act' = true → act = true ∧ ∀ b ∈ bs, M.occurs b.1 = false) :
    IlInv x M ι act' (ML.write ĩ bs) := by
  intro ha
  obtain ⟨ha, hb⟩ := hM ha
  have hxb : x ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact hbs b hb' he
  rw [Mem.write_arr_eq_of_not_mem ĩ x bs ML hxb, hinv ha]
  refine congrArg some (Exp.eval_congr (e := ML.env ι) (e' := (ML.write ĩ bs).env ι) rfl
    (by simp [Mem.env]) M fun z hz => Mem.env_congr ι ?_)
  refine (Mem.write_arr_eq_of_not_mem ĩ z bs ML fun hm => ?_).symm
  obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
  rw [← he, hb b hb'] at hz
  cases hz

/-- The definition `x <- M` makes the invariant of `x` valid. -/
theorem IlInv.write_x (hMx : M.occurs x = false) (ML : Mem S) (v : Val S)
    (hv : v = M.eval (ML.env ι)) : IlInv x M ι true (ML.write ι.vals [(x, v)]) := by
  intro _
  have hE : M.eval ((ML.write ι.vals [(x, v)]).env ι) = M.eval (ML.env ι) := by
    refine Exp.eval_congr (e := (ML.write ι.vals [(x, v)]).env ι) (e' := ML.env ι) rfl
      (by simp [Mem.env]) M fun z hz => Mem.env_congr ι ?_
    refine Mem.write_arr_eq_of_not_mem _ z _ ML ?_
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rintro rfl
    rw [hMx] at hz
    cases hz
  rw [hE, ← hv]
  simp [Mem.write]

/-- A write of a cell that `M` does not read keeps the invariant of `x`; a write of another cell
invalidates it. -/
theorem IlInv.setCell (hinv : IlInv x M ι act ML) {act' : Bool} (c : CellId) (v : Val S)
    (hM : act' = true → act = true ∧ M.readsCell c = false) :
    IlInv x M ι act' { ML with cell := Function.update ML.cell c v } := by
  intro ha
  obtain ⟨ha, hc⟩ := hM ha
  refine (hinv ha).trans (congrArg some (Exp.eval_of_readsCell (e := ML.env ι)
    (e' := Mem.env { ML with cell := Function.update ML.cell c v } ι) rfl rfl rfl
    (fun d hd => ?_) M hc))
  simp [Mem.env, Function.update_of_ne hd]

end EvalIl

/-! ## Local inlining: bodies -/

mutual

/-- **The side condition of `inlineLocal` on a body.** `act` records whether a definition
`x <- M` precedes on the path with no write since then to a variable or a cell that `M` reads.
`x` is defined only by `x <- M`, read only while `act` holds, never tested for definedness and
absent from patterns, conditions of `find` and `get`, and calls. -/
def Body.ilB (x : Var) (M : Exp S) (act : Bool) : Body S Imp → Bool
  | .ret ms _ => Exp.ilOkList x act ms
  | .yield => true
  | .abort _ => true
  | .sample y _ k => y != x && k.ilB x M (act && !M.occurs y)
  | .assign y m k =>
    if y = x then decide (m = M) && k.ilB x M true
    else m.ilOk x act && k.ilB x M (act && !M.occurs y)
  | .letPat p m k₁ k₂ => !p.occurs x && !p.vars.contains x && m.ilOk x act &&
      k₁.ilB x M (act && p.vars.all fun y => !M.occurs y) && k₂.ilB x M act
  | .setCell c m k => m.ilOk x act && k.ilB x M (act && !M.readsCell c)
  | .ite c k₁ k₂ => c.ilOk x act && k₁.ilB x M act && k₂.ilB x M act
  | .find bs k => Branches.raOk x M bs &&
      Branches.ilB x M (act && bs.query.all fun br => br.1.all fun u => !M.occurs u.1) bs &&
      k.ilB x M act
  | .event _ ms k => Exp.ilOkList x act ms && k.ilB x M act
  | .insert _ ms k => Exp.ilOkList x act ms && k.ilB x M act
  | .get _ ps c k₁ k₂ => !ps.any (Pat.occurs x) && !(Pat.varsList ps).contains x &&
      !c.occurs x && k₁.ilB x M (act && (Pat.varsList ps).all fun y => !M.occurs y) &&
      k₂.ilB x M act
  | .call .. => false
  | .hybrid _ _ b₁ b₀ => b₁.ilB x M act && b₀.ilB x M act

/-- `Body.ilB` on the bodies of the branches of a `find`. -/
def Branches.ilB (x : Var) (M : Exp S) (act : Bool) : Branches S Imp → Bool
  | .nil => true
  | .cons _ _ _ k rest => k.ilB x M act && Branches.ilB x M act rest

end

/-- An index variable of a branch of a `find` is an index variable of a branch condition. -/
theorem Branches.mem_vars_query (bs : Branches S Imp) (j : ℕ) (u : Var × ParamId)
    (hu : u ∈ bs.vars j) : ∃ br ∈ bs.query, u ∈ br.1 := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    simp only [hq, Option.map_some, Option.getD_some] at hu
    exact ⟨br, List.mem_of_getElem? hq, hu⟩

section SimIl

variable (ρ : ParamVal) {x : Var} {M : Exp S} {cur : List RepIdx} {ι : IdxEnv}

mutual

/-- **Simulation of `inlineLocal` in a body.** Under the invariant of `x`, a run of a body
passing `Body.locB [x]` and `Body.ilB` and the run of the body with `M` substituted for `x` from
the memory with `x` erased agree on the outcome, the events and the memory with `x` erased. -/
theorem Body.sim_il (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals) :
    ∀ (b : Body S (ImpSig.empty S)) (L : List Var) (act : Bool) (ML : Mem S)
      (e : List (S.EvName × List (Val S))),
    b.locB [x] cur L = true → b.ilB x M act = true → IlInv x M ι act ML →
    Sim ρ (Mem.erase [x]) id (b.lower ρ ι) ((b.rmA x M).lower ρ ι) (ML, e) (ML.erase [x], e)
  | .ret ms _, L, act, ML, e, hl, hk, hinv =>
    sim_read (Exp.evalList_il' hMx hcur hinv L ms hl hk) (sim_pure _ rfl rfl)
  | .yield, _, _, _, _, _, _, _ => sim_pure _ rfl rfl
  | .abort _, _, _, _, _, _, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample y t k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB] at hl
    simp only [Body.ilB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
    refine sim_sample fun v _ => sim_write ?_
    rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hk.1)]
    exact Body.sim_il hMx hcur k (y :: L) _ _ e hl hk.2
      (hinv.write _ _ (by simpa using hk.1) fun ha => by simp_all)
  | .assign y m k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    by_cases hy : y = x
    · simp only [Body.ilB, hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hm, hk⟩ := hk
      have hT : Body.rmA x M (.assign y m k) = k.rmA x M := by simp [Body.rmA, hy]
      rw [hT]
      refine sim_readL (sim_writeL ?_)
      rw [hy, hm]
      rw [hy] at hl
      rw [← Mem.erase_write_of_mem [x] ι.vals
        [(x, (Exp.evalList (ML.env ι) [M]).headD S.dfltVal)] ML (by simp)]
      exact Body.sim_il hMx hcur k (x :: L) true _ e hl.2 hk
        (IlInv.write_x hMx ML _ (by simp [Exp.evalList]))
    · have hT : Body.rmA x M (.assign y m k) =
          .assign y (m.subst (raSubst x M) .idx) (k.rmA x M) := by simp [Body.rmA, hy]
      rw [hT]
      simp only [Body.ilB, hy, ↓reduceIte, Bool.and_eq_true] at hk
      refine sim_read (Exp.evalList_il' hMx hcur hinv L [m] (by simp [Exp.locOkList, hl.1])
        (Exp.ilOkList_singleton hk.1)) (sim_write ?_)
      rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hy)]
      exact Body.sim_il hMx hcur k (y :: L) _ _ e hl.2 hk.2
        (hinv.write _ _ (by simpa using hy) fun ha => by simp_all)
  | .letPat p m k₁ k₂, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hk
    refine sim_read (Exp.evalList_il' hMx hcur hinv L [m] (by simp [Exp.locOkList, hl.1.1.1])
      (Exp.ilOkList_singleton hm)) ?_
    refine sim_matchPat ?_ ?_
    · refine Pat.matchIn_congr (e := (ML.erase [x]).env ι) (e' := ML.env ι) rfl rfl p _
        fun y hy => Mem.env_congr ι (Mem.erase_arr_of_not_mem [x] ML y ?_)
      simp only [List.mem_singleton]
      rintro rfl
      rw [hpo] at hy
      cases hy
    · dsimp only
      split
      · rename_i bs hbs
        have hb : ∀ b ∈ bs, b.1 ∈ p.vars := fun b hb =>
          Pat.matchIn_vars _ p _ bs hbs ▸ List.mem_map_of_mem hb
        have hbx : ∀ b ∈ bs, b.1 ≠ x := fun b hb' h => by
          have := hb b hb'
          rw [h] at this
          simp [this] at hpv
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using hbx b hb']
        refine Body.sim_il hMx hcur k₁ L _ _ e hl.1.2 hk₁ (hinv.write _ _ hbx fun ha => ?_)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ha
        exact ⟨ha.1, fun b hb' => ha.2 _ (hb b hb')⟩
      · exact Body.sim_il hMx hcur k₂ L act _ e hl.2 hk₂ hinv
  | .setCell c m k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    refine sim_read (Exp.evalList_il' hMx hcur hinv L [m] (by simp [Exp.locOkList, hl.1])
      (Exp.ilOkList_singleton hk.1)) (sim_setCell ?_)
    exact Body.sim_il hMx hcur k L _ _ e hl.2 hk.2 (hinv.setCell _ _ fun ha => by simp_all)
  | .ite c k₁ k₂, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    refine sim_read (Exp.evalList_il' hMx hcur hinv L [c] (by simp [Exp.locOkList, hl.1.1])
      (Exp.ilOkList_singleton hk.1.1)) ?_
    split
    · exact Body.sim_il hMx hcur k₁ L act _ e hl.1.2 hk.1.2 hinv
    · exact Body.sim_il hMx hcur k₂ L act _ e hl.2 hk.2 hinv
  | .find bs k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    obtain ⟨⟨hra, hbs⟩, hk⟩ := hk
    have hq := Branches.raOk_query x M bs hra
    refine sim_find ?_ fun r _ => ?_
    · change (Branches.rmA x M bs).query.dist ρ (ML.erase [x]) ι = bs.query.dist ρ ML ι
      rw [Branches.query_rmA]
      exact FindQ.dist_congr (Mem.erase_agree [x] ML) ρ bs.query ι fun br hbr y hy => by
        simpa using (hq br hbr).1 y hy
    · cases r with
      | none => exact Body.sim_il hMx hcur k L act _ e hl.2 hk hinv
      | some jv =>
        dsimp only
        have hv : (Branches.rmA x M bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_rmA]
        rw [hv]
        have hbx : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x := fun b hb => by
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          rw [hbu]
          exact Branches.raOk_vars x M bs hra _ u hu
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals _ ML fun b hb' => by simpa using hbx b hb']
        refine Branches.sim_il hMx hcur bs jv.1 L _ _ e hl.1 hbs
          (hinv.write _ _ hbx fun ha => ?_)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ha
        refine ⟨ha.1, fun b hb => ?_⟩
        obtain ⟨u, hu, hbu⟩ := mem_findBind hb
        obtain ⟨br, hbr, hub⟩ := Branches.mem_vars_query bs _ u hu
        rw [hbu]
        exact ha.2 br hbr u hub
  | .event _ ms k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    exact sim_read (Exp.evalList_il' hMx hcur hinv L ms hl.1 hk.1)
      (sim_event (Body.sim_il hMx hcur k L act _ _ hl.2 hk.2 hinv))
  | .insert _ ms k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    exact sim_read (Exp.evalList_il' hMx hcur hinv L ms hl.1 hk.1)
      (sim_insert (Body.sim_il hMx hcur k L act _ _ hl.2 hk.2 hinv))
  | .get t ps c k₁ k₂, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hk
    refine sim_get ?_ fun r hr => ?_
    · refine getDist_congr (Mem.erase_agree [x] ML) ι t ps c fun y hy => ?_
      simp only [List.mem_singleton]
      rintro rfl
      simp [hpo, hco] at hy
    · cases r with
      | none => exact Body.sim_il hMx hcur k₂ L act _ e hl.2 hk₂ hinv
      | some bs =>
        dsimp only
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
        have hvs := Pat.matchList_vars _ ps ent bs hm
        have hb : ∀ b ∈ bs, b.1 ∈ Pat.varsList ps := fun b hb =>
          hvs ▸ List.mem_map_of_mem hb
        have hbx : ∀ b ∈ bs, b.1 ≠ x := fun b hb' h => by
          have := hb b hb'
          rw [h] at this
          simp [this] at hpv
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using hbx b hb']
        refine Body.sim_il hMx hcur k₁ L _ _ e hl.1.2 hk₁ (hinv.write _ _ hbx fun ha => ?_)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ha
        exact ⟨ha.1, fun b hb' => ha.2 _ (hb b hb')⟩
  | .call _ q _ _, _, _, _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_il hMx hcur b₁ L act _ e hl.1 hk.1 hinv
    · exact Body.sim_il hMx hcur b₀ L act _ e hl.2 hk.2 hinv

/-- **Simulation of `inlineLocal` in the branches of a `find`.** -/
theorem Branches.sim_il (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (L : List Var) (act : Bool) (ML : Mem S)
      (e : List (S.EvName × List (Val S))),
    Branches.locB [x] cur L bs = true → Branches.ilB x M act bs = true → IlInv x M ι act ML →
    Sim ρ (Mem.erase [x]) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.rmA x M bs) j) (ML, e) (ML.erase [x], e)
  | .nil, _, _, _, _, _, _, _, _ => sim_pure _ rfl rfl
  | .cons _ _ _ k _, 0, L, act, ML, e, hl, hk, hinv => by
    simp only [Branches.locB, Bool.and_eq_true] at hl
    simp only [Branches.ilB, Bool.and_eq_true] at hk
    exact Body.sim_il hMx hcur k _ act ML e hl.1.2 hk.1 hinv
  | .cons _ _ _ _ rest, j + 1, L, act, ML, e, hl, hk, hinv => by
    simp only [Branches.locB, Bool.and_eq_true] at hl
    simp only [Branches.ilB, Bool.and_eq_true] at hk
    exact Branches.sim_il hMx hcur rest j L act ML e hl.2 hk.2 hinv

end

end SimIl

/-! ## Local inlining: packages -/

/-- The side condition of `inlineLocal` on a declaration: `x` is no argument, the body passes
`Body.ilB` with no valid definition at its start, and `x` occurs in no term of the guard. -/
def ilDeclOk (x : Var) (M : Exp S) (xs : List (Var × S.Ty)) (b : Body S Imp) (g : List (Exp S)) :
    Bool :=
  !xs.any (·.1 == x) && b.ilB x M false && g.all fun c => !c.occurs x

/-- **Local inlining.** Every read of `x` replaced by the term `M` of its first definition and
the definitions `x <- M` removed, when `M` does not read `x`, `x` is not drawn at the first
activation, the package is well-formed, `x` is call-local (`Pkg.locB [x]`), and every declaration
passes `ilDeclOk`; `none` otherwise. -/
def inlineLocal (x : Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.assignOf x with
  | none => none
  | some M =>
    if !M.occurs x && P.init.all (fun y => y.1 != x) && P.wfB && P.locB [x] &&
        P.allDecl (ilDeclOk x M) then
      some (P.mapBody (Body.rmA x M))
    else none

/-- The package `inlineLocal` returns is the package with its bodies mapped by `Body.rmA`. -/
theorem inlineLocal_eq {x : Var} {P Q : Pkg S Imp I} (h : inlineLocal x P = some Q) :
    ∃ M, Q = P.mapBody (Body.rmA x M) := by
  unfold inlineLocal at h
  split at h
  · cases h
  · rename_i M _
    split_ifs at h
    exact ⟨M, (Option.some.inj h).symm⟩

section InlineSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `inlineLocal`.** A game and the game `inlineLocal x` returns are
indistinguishable with bound `0`. -/
theorem inlineLocal_sound {G G' : Game S I} (x : Var) (henc : enc.ArgsSized G)
    (h : inlineLocal x G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold inlineLocal at h
  split at h
  · cases h
  rename_i M _
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hMx, hi⟩, hw⟩, hl⟩, hall⟩ := hc
  have hG := G.wfB_sound hw
  have hx' : ∀ y ∈ G.init.map Prod.fst, y ≠ x := by
    intro y hy
    obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
    simpa using List.all_eq_true.1 hi yt hyt
  have hImp := ImpSig.wellSized_empty (S := S)
  refine Pkg.realizes_mapBody ρ enc G (Body.rmA x M) (Mem.erase [x]) G.DenInv
    G.denInv_initSt (G.initMem_erase [x]) ?_ ?_ ?_
  · intro st _ o ĩ
    refine G.guardOk_erase ρ [x] (fun av o ĩ ι g hgd c hc y hy => ?_) _ _ o ĩ
    obtain ⟨xs, b, hg⟩ := Pkg.allDecl_guard? ρ _ G hall hgd
    simp only [ilDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
    simp only [List.mem_singleton] at hy
    exact hy ▸ hg.2 c hc
  · exact fun st o i a r hst hr => Pkg.den_body_inv ρ hG hImp henc hst o i a r hr
  · intro st o i a ι xs b hst hinst
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ G hall hinst
    simp only [ilDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hg
    obtain ⟨-, hn, -, -⟩ := Pkg.inst?_entry ρ hG hst hinst
    have hloc := Pkg.locB_inst? ρ hl hst hinst
    have hcur := IdxEnv.map_get ι hn
    have hcall : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))),
        Sim ρ (Mem.erase [x]) id
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => b.lower ρ ι)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => (b.rmA x M).lower ρ ι) (ML, e) (ML.erase [x], e) := by
      intro ML e
      refine sim_write ?_
      rw [← Mem.erase_write [x] ι.vals _ ML fun bv hbv => by
        have hm := (List.of_mem_zip hbv).1
        obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hm
        simpa [← he] using hg.1.1 xt hxt]
      exact Body.sim_il ρ hMx hcur b _ false _ e hloc hg.1.2 fun h => by cases h
    unfold Pkg.callProg
    cases hstarted : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Pkg.initProg
      exact sim_initFold (G.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
        (Rel := fun ML MR => MR = ML.erase [x])
        (fun ML MR y v hy hr => by
          rw [hr, Mem.erase_write [x] [] _ ML (by simpa using hx' y hy)])
        (fun ML MR e hr _ => by
          rw [hr]
          exact hcall ML e)
        G.init st.mem (st.mem.erase [x]) [] (fun xt hxt => List.mem_map_of_mem hxt) rfl
        (Prog.safe_true _ _ _)
    · simp only [↓reduceIte]
      exact hcall st.mem []

end InlineSound

/-! ## Use of a variable -/

/-- `t` when the term `e` is `M`, else `e'`. -/
def Exp.replHead (M t e e' : Exp S) : Exp S := if e = M then t else e'

mutual

/-- The term with every subterm equal to `M` replaced by `t`. -/
def Exp.replT (M t : Exp S) : Exp S → Exp S
  | .var y ix => Exp.replHead M t (.var y ix) (.var y (Exp.replTList M t ix))
  | .idx i => Exp.replHead M t (.idx i) (.idx i)
  | .cell c => Exp.replHead M t (.cell c) (.cell c)
  | .isDef y ix => Exp.replHead M t (.isDef y ix) (.isDef y (Exp.replTList M t ix))
  | .app f args => Exp.replHead M t (.app f args) (.app f (Exp.replTList M t args))

/-- `Exp.replT` on a list of terms. -/
def Exp.replTList (M t : Exp S) : List (Exp S) → List (Exp S)
  | [] => []
  | m :: ms => Exp.replT M t m :: Exp.replTList M t ms

end

mutual

/-- A body with the occurrences of `M` in the terms it reads replaced by `t` wherever a
definition `x <- M` precedes on the path with no write since then to a variable or a cell that
`M` reads, as `Body.ilB` tracks. -/
def Body.useV (x : Var) (M t : Exp S) (act : Bool) : Body S Imp → Body S Imp
  | .ret ms n => .ret (if act then Exp.replTList M t ms else ms) n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y ty k => .sample y ty (k.useV x M t (act && !M.occurs y))
  | .assign y m k =>
    if y = x then .assign y m (k.useV x M t (decide (m = M)))
    else .assign y (if act then Exp.replT M t m else m) (k.useV x M t (act && !M.occurs y))
  | .letPat p m k₁ k₂ => .letPat p (if act then Exp.replT M t m else m)
      (k₁.useV x M t (act && p.vars.all fun y => !M.occurs y)) (k₂.useV x M t act)
  | .setCell c m k =>
    .setCell c (if act then Exp.replT M t m else m) (k.useV x M t (act && !M.readsCell c))
  | .ite c k₁ k₂ =>
    .ite (if act then Exp.replT M t c else c) (k₁.useV x M t act) (k₂.useV x M t act)
  | .find bs k => .find
      (Branches.useV x M t (act && bs.query.all fun br => br.1.all fun u => !M.occurs u.1) bs)
      (k.useV x M t act)
  | .event e ms k => .event e (if act then Exp.replTList M t ms else ms) (k.useV x M t act)
  | .insert tb ms k => .insert tb (if act then Exp.replTList M t ms else ms) (k.useV x M t act)
  | .get tb ps c k₁ k₂ => .get tb ps c
      (k₁.useV x M t (act && (Pat.varsList ps).all fun y => !M.occurs y)) (k₂.useV x M t act)
  | .call ys q ms k => .call ys q ms (k.useV x M t false)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.useV x M t act) (b₀.useV x M t act)

/-- `Body.useV` in the bodies of the branches of a `find`. -/
def Branches.useV (x : Var) (M t : Exp S) (act : Bool) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.useV x M t act) (Branches.useV x M t act rest)

end

/-- `Body.useV` in the declarations of an oracle set under the replication indices `cur`, with
`x` read at the current indices. -/
def OSet.useV (x : Var) (M : Exp S) (cur : List RepIdx) : OSet S Imp I → OSet S Imp I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (Q₁.useV x M cur) (Q₂.useV x M cur)
  | .repl i n Q => .repl i n (Q.useV x M (cur ++ [i]))
  | .decl o xs b g => .decl o xs (b.useV x M (.var x (cur.map .idx)) false) g

/-- `OSet.useV` in the initial oracle set and in the oracle set of each site, under the indices
of the site. -/
def Pkg.useV (x : Var) (M : Exp S) (P : Pkg S Imp I) : Pkg S Imp I :=
  { P with
    oracles := P.oracles.useV x M []
    sites := P.sites.map fun e => (e.1, match P.siteCtx e.1 with
      | some c => e.2.useV x M c.cur
      | none => e.2) }

/-- **Use of a variable.** The occurrences of `M` after a definition `x <- M` replaced by `x` at
the current indices, when `inlineLocal x` succeeds and gives the same package before and after;
`none` otherwise. -/
def useVar (x : Var) (M : Exp S) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if (inlineLocal x P).isSome && decide (inlineLocal x (P.useV x M) = inlineLocal x P) then
    some (P.useV x M)
  else none

section UseVarSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `useVar`.** A game and the game `useVar x M` returns are indistinguishable
with bound `0`. -/
theorem useVar_sound {G G' : Game S I} (x : Var) (M : Exp S) (henc : enc.ArgsSized G)
    (h : useVar x M G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold useVar at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hc
  obtain ⟨⟨H, hH⟩, heq⟩ := hc
  rw [hH] at heq
  obtain ⟨M₁, rfl⟩ := inlineLocal_eq hH
  obtain ⟨M₂, hM₂⟩ := inlineLocal_eq heq
  have henc' : enc.ArgsSized (G.useV x M) :=
    ExportEnc.argsSized_of_mapBody (Body.rmA x M₂)
      (hM₂ ▸ ExportEnc.argsSized_mapBody _ henc)
  have h := (inlineLocal_sound ρ enc x henc hH).trans
    fun ζ => (inlineLocal_sound ρ enc x henc' heq ζ).symm
  simpa using h

end UseVarSound

end CatCrypt.GameLang

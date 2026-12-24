/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation
public import CatCryptCore.Crypto.UCDelayedDraw

/-!
# Stateless sides in the game language

A stateless side is in the restricted form of CryptoVerif's equivalence members: keys drawn at
the first activation, and for each operation its argument variables and the terms it returns,
over the arguments and the keys. A side denotes a keyed game (`Side.keyed`), whose key is the
list of its key values and whose oracle answers a call by the values of the returned terms.
`Side.toPkg` (`CryptoPkg.lean`) reads a side as a side package, and `CvEquiv.ofSides`
(`CryptoEquiv.lean`) an equivalence of the keyed games of two sides as an equivalence of side
packages.

At a call `x̃ <- call q(M̃)`, the side gives the assignments of its returned terms to `x̃`, with
the argument terms `M̃` for the argument variables (`Side.callBody`), under the side condition
`Side.callOk`; these assignments run as the writes of the answer of the side
(`Side.run_callBody`). The memories with the keys erased (`Mem.erase`) give the same values to
terms, patterns and table lookups that do not read the keys.

## Main results

* `Side`, `keyListDist`, `Side.keyMem`, `Side.answer`, `Side.keyed` — sides, the distribution
  of their keys, and their keyed games.
* `argSubst`, `Side.callBody`, `Exp.simpleIn`, `Side.callOk` — the assignments of a side at a
  call and their side condition.
* `OSet.occurs`, `Pkg.occurs` — the variables of a package.
* `Exp.eval_erase`, `Pat.matchIn_erase`, `FindQ.dist_erase`, `getDist_erase` — evaluation in a
  memory with the keys erased.
* `run_lower_assigns`, `Side.run_callBody` — the runs of assignments and of the assignments of a
  side.
* `runL_initFold_keys`, `length_of_mem_keyListDist` — draws of keys.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {S : CvSig}

/-! ## Sides of an equivalence -/

/-- A side of an equivalence over the operations `Op`, in the restricted form of CryptoVerif's
equivalence members: the keys drawn at the first activation, and for each operation the argument
variables and the returned terms. -/
structure Side (S : CvSig) (Op : Type) where
  /-- The keys, with their types. -/
  keys : List (Var × S.Ty)
  /-- The argument variables of each operation. -/
  args : Op → List Var
  /-- The returned terms of each operation. -/
  res : Op → List (Exp S)

/-- The distribution of the values of a list of keys: each drawn from the default distribution
of its type, in order. -/
noncomputable def keyListDist : List (Var × S.Ty) → PMF (List (Val S))
  | [] => PMF.pure []
  | xt :: r => (S.dist xt.2).bind fun v => (keyListDist r).map fun k => ⟨xt.2, v⟩ :: k

namespace Side

variable {Op : Type} (s : Side S Op)

/-- The key variables of a side. -/
def keyVars : List Var := s.keys.map Prod.fst

/-- The memory holding the key values `k` at the empty index list. -/
def keyMem (k : List (Val S)) : Mem S := (Mem.empty S).write [] (s.keyVars.zip k)

/-- The answer of the operation `q` on the argument values `vs` with the key values `k`: the
values of its returned terms, with the arguments and keys at the empty index list. -/
def answer (k : List (Val S)) (q : Op) (vs : List (Val S)) : List (Val S) :=
  Exp.evalList (((s.keyMem k).write [] ((s.args q).zip vs)).env []) (s.res q)

/-- **The keyed game of a side.** Its key is the list of key values, drawn by `keyListDist`;
its oracle answers a call of an operation by `Side.answer`. -/
noncomputable abbrev keyed : KeyedGame (Op × List (Val S)) (List (Val S)) where
  Key := List (Val S)
  State := Unit
  keyDist := keyListDist s.keys
  oracle k _ q := PMF.pure (s.answer k q.1 q.2, ())
  init := ()

end Side

/-! ## The assignments of a side at a call -/

/-- The substitution of the argument terms `ms` for the argument variables `as`: a read of an
argument variable becomes its argument term, every other read is kept. -/
def argSubst (as : List Var) (ms : List (Exp S)) (x : Var) (ix : List (Exp S)) : Exp S :=
  ((as.zip ms).lookup x).getD (.var x ix)

variable {Imp : ImpSig S} {I : CvIface}

/-- The call `x̃ <- call q(M̃); k` with the side `s` substituted: the assignments of the returned
terms of `q`, with `M̃` for its argument variables, to `x̃`, then `k`. -/
def Side.callBody {Imp' : ImpSig S} (s : Side S Imp.Op) (xs : List Var) (q : Imp.Op)
    (ms : List (Exp S)) (k : Body S Imp') : Body S Imp' :=
  (xs.zip ((s.res q).map (Exp.subst (argSubst (s.args q) ms) .idx))).foldr
    (fun xm b => .assign xm.1 xm.2 b) k

/-! ## Side conditions -/

mutual

/-- Whether a term reads only the variables `vs`, at the empty index list, through function
symbols. -/
def Exp.simpleIn (vs : List Var) : Exp S → Bool
  | .var x ix => ix.isEmpty && vs.contains x
  | .app _ args => Exp.simpleInList vs args
  | _ => false

/-- `Exp.simpleIn` on lists of terms. -/
def Exp.simpleInList (vs : List Var) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.simpleIn vs && Exp.simpleInList vs ms

end

/-- Whether the call `x̃ <- call q(M̃)` can take the side `s`: the variables `x̃` do not occur in
`M̃`, the argument variables of `q` are distinct and at most as many as `M̃`, and the returned
terms of `q` read only its arguments and the keys. -/
def Side.callOk (s : Side S Imp.Op) (xs : List Var) (q : Imp.Op) (ms : List (Exp S)) : Bool :=
  xs.all (fun x => !Exp.occursList x ms) && decide ((s.args q).length ≤ ms.length) &&
    decide (s.args q).Nodup && Exp.simpleInList (s.args q ++ s.keyVars) (s.res q)

/-- Whether the variable `x` occurs in an oracle set: as an argument or in a body. -/
def OSet.occurs (x : Var) : OSet S Imp I → Bool
  | .nil => false
  | .par Q₁ Q₂ => Q₁.occurs x || Q₂.occurs x
  | .repl _ _ Q => Q.occurs x
  | .decl _ xs b _ => xs.any (·.1 == x) || b.occurs x

/-- Whether the variable `x` occurs in a package: drawn at the first activation, or in an
oracle set. -/
def Pkg.occurs (x : Var) (C : Pkg S Imp I) : Bool :=
  C.init.any (·.1 == x) || C.oracles.occurs x || C.sites.any fun e => e.2.occurs x

/-! ## Memories with the keys erased -/

/-- The value of the variable `x` after writes of the values `f m` for distinct variables `as`
paired with terms `ms`: the value of its term, or the value before when it has none. -/
theorem Mem.write_zip_arr {α : Type} (f : α → Val S) (ĩ : List ℕ) (x : Var) :
    ∀ (as : List Var) (ms : List α) (m : Mem S), as.Nodup →
      (m.write ĩ (as.zip (ms.map f))).arr x ĩ =
        match (as.zip ms).lookup x with
        | some a => some (f a)
        | none => m.arr x ĩ
  | [], _, _, _ => by simp [Mem.write]
  | _ :: _, [], _, _ => by simp [Mem.write]
  | a :: as, b :: ms, m, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.zip_cons_cons, Mem.write]
    rw [Mem.write_zip_arr f ĩ x as ms _ h.2]
    by_cases hx : x = a
    · subst hx
      have hn : (as.zip ms).lookup x = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        have := (List.of_mem_zip hp).1
        simp only [bne_iff_ne, ne_eq]
        rintro rfl
        exact h.1 this
      simp [List.lookup, hn]
    · have hxa : (x == a) = false := by simpa using hx
      simp [List.lookup, hxa, Function.update_of_ne hx]

/-- After writing `g x` to each variable `x` of `xs`, the variable `x` of `xs` holds `g x`. -/
theorem Mem.write_zip_map_arr (g : Var → Val S) (ĩ : List ℕ) (x : Var) :
    ∀ (xs : List Var) (m : Mem S), x ∈ xs → (m.write ĩ (xs.zip (xs.map g))).arr x ĩ = some (g x)
  | [], _, h => by simp at h
  | y :: ys, m, h => by
    simp only [List.map_cons, List.zip_cons_cons, Mem.write]
    by_cases hx : x ∈ ys
    · exact Mem.write_zip_map_arr g ĩ x ys _ hx
    · have hxy : x = y := by simpa [hx] using h
      subst hxy
      rw [Mem.write_arr_eq_of_not_mem ĩ x _ _ (by simpa [List.map_fst_zip] using hx)]
      simp

/-- The environment of a memory with variables erased reads the other variables as before. -/
theorem Mem.env_erase_read (xs : List Var) (m : Mem S) (ι : IdxEnv) (x : Var) (hx : x ∉ xs) :
    ((m.erase xs).env ι).read x = (m.env ι).read x ∧
      ((m.erase xs).env ι).defd x = (m.env ι).defd x := by
  simp [Mem.env, Mem.erase, hx]

/-- A term in which no variable of `xs` occurs evaluates equally with `xs` erased. -/
theorem Exp.eval_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) (t : Exp S)
    (h : ∀ x ∈ xs, t.occurs x = false) : t.eval ((m.erase xs).env ι) = t.eval (m.env ι) :=
  Exp.eval_congr (e := (m.erase xs).env ι) (e' := m.env ι) rfl rfl t fun x hx =>
    Mem.env_erase_read xs m ι x fun hm => by simp [h x hm] at hx

/-- `Exp.eval_erase` on lists of terms. -/
theorem Exp.evalList_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) (ts : List (Exp S))
    (h : ∀ x ∈ xs, Exp.occursList x ts = false) :
    Exp.evalList ((m.erase xs).env ι) ts = Exp.evalList (m.env ι) ts :=
  Exp.evalList_congr (e := (m.erase xs).env ι) (e' := m.env ι) rfl rfl ts fun x hx =>
    Mem.env_erase_read xs m ι x fun hm => by simp [h x hm] at hx

mutual

/-- A pattern in which no variable of `xs` occurs matches equally with `xs` erased. -/
theorem Pat.matchIn_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) :
    ∀ (p : Pat S) (v : Val S), (∀ x ∈ xs, p.occurs x = false) →
      Pat.matchIn ((m.erase xs).env ι) p v = Pat.matchIn (m.env ι) p v
  | .var _ _, _, _ => by rw [Pat.matchIn, Pat.matchIn]
  | .eq t, _, h => by
    rw [Pat.matchIn, Pat.matchIn,
      Exp.eval_erase xs m ι t fun x hx => by simpa [Pat.occurs] using h x hx]
  | .app f ps, v, h => by
    rw [Pat.matchIn, Pat.matchIn]
    congr 1
    funext hv
    refine Pat.matchList_erase xs m ι ps _ fun x hx p hp => ?_
    have := h x hx
    simp only [Pat.occurs_app, List.any_eq_false] at this
    simpa using this ⟨p, hp⟩ (List.mem_attach _ _)

/-- `Pat.matchIn_erase` on lists of patterns. -/
theorem Pat.matchList_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) :
    ∀ (ps : List (Pat S)) (vs : List (Val S)), (∀ x ∈ xs, ∀ p ∈ ps, p.occurs x = false) →
      Pat.matchList ((m.erase xs).env ι) ps vs = Pat.matchList (m.env ι) ps vs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, h => by
    rw [Pat.matchList, Pat.matchList, Pat.matchIn_erase xs m ι p v fun x hx => h x hx p (by simp),
      Pat.matchList_erase xs m ι ps vs fun x hx q hq => h x hx q (by simp [hq])]

end

mutual

/-- The variables bound by a match of a pattern occur in it. -/
theorem Pat.occurs_of_matchIn (e : ExpEnv S) :
    ∀ (p : Pat S) (v : Val S) (bs : List (Var × Val S)), Pat.matchIn e p v = some bs →
      ∀ b ∈ bs, p.occurs b.1 = true
  | .var y t, v, bs, h, b, hb => by
    rw [Pat.matchIn] at h
    split at h
    · cases h
      simp only [List.mem_singleton] at hb
      subst hb
      simp [Pat.occurs]
    · cases h
  | .eq t, v, bs, h, b, hb => by
    rw [Pat.matchIn] at h
    split at h
    · cases h
      simp at hb
    · cases h
  | .app f ps, v, bs, h, b, hb => by
    rw [Pat.matchIn] at h
    split at h
    · obtain ⟨p, hp, hpb⟩ := Pat.occurs_of_matchList e ps _ bs h b hb
      simp only [Pat.occurs_app, List.any_eq_true]
      exact ⟨⟨p, hp⟩, List.mem_attach _ _, hpb⟩
    · cases h

/-- The variables bound by a match of a list of patterns occur in one of them. -/
theorem Pat.occurs_of_matchList (e : ExpEnv S) :
    ∀ (ps : List (Pat S)) (vs : List (Val S)) (bs : List (Var × Val S)),
      Pat.matchList e ps vs = some bs → ∀ b ∈ bs, ∃ p ∈ ps, p.occurs b.1 = true
  | [], [], bs, h, b, hb => by
    rw [Pat.matchList] at h
    cases h
    simp at hb
  | [], _ :: _, _, h, _, _ => by simp [Pat.matchList] at h
  | _ :: _, [], _, h, _, _ => by simp [Pat.matchList] at h
  | p :: ps, v :: vs, bs, h, b, hb => by
    rw [Pat.matchList] at h
    split at h
    · rename_i b₁ bs₁ h₁ h₂
      cases h
      rcases List.mem_append.1 hb with hb | hb
      · exact ⟨p, by simp, Pat.occurs_of_matchIn e p v b₁ h₁ b hb⟩
      · obtain ⟨q, hq, hqb⟩ := Pat.occurs_of_matchList e ps vs bs₁ h₂ b hb
        exact ⟨q, by simp [hq], hqb⟩
    · cases h

end

/-- The variables bound by `findBind us vs` are the index variables of `us`. -/
theorem mem_findBind_fst {us : List (Var × ParamId)} {vs : List ℕ} {b : Var × Val S}
    (hb : b ∈ findBind us vs) : ∃ u ∈ us, u.1 = b.1 := by
  obtain ⟨uv, huv, rfl⟩ := List.mem_map.1 hb
  exact ⟨uv.1, (List.of_mem_zip huv).1, rfl⟩

/-- A branch condition without the variables `xs` holds equally with `xs` erased. -/
theorem FindBr.holds_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) (br : FindBr S)
    (vs : List ℕ) (hus : ∀ u ∈ br.1, u.1 ∉ xs)
    (hd : ∀ x ∈ xs, ∀ d ∈ br.2.1, d.1 ≠ x ∧ Exp.occursList x d.2 = false)
    (hc : ∀ x ∈ xs, br.2.2.occurs x = false) :
    br.holds (m.erase xs) ι vs = br.holds m ι vs := by
  have hw : (m.erase xs).write ι.vals (findBind br.1 vs) =
      (m.write ι.vals (findBind br.1 vs)).erase xs :=
    (Mem.erase_write _ _ _ _ fun b hb => by
      obtain ⟨u, hu, hub⟩ := mem_findBind_fst hb
      exact hub ▸ hus u hu).symm
  unfold FindBr.holds
  simp only [hw]
  congr 1
  · apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true]
    refine forall₂_congr fun d hd' => ?_
    have hd₁ : d.1 ∉ xs := fun hx => (hd d.1 hx d hd').1 rfl
    rw [(Mem.env_erase_read xs _ ι d.1 hd₁).2,
      Exp.evalList_erase _ _ _ _ fun x hx => (hd x hx d hd').2]
  · rw [Exp.eval_erase _ _ _ _ hc]

/-- The distribution of a `find` without the variables `xs` is the same with `xs` erased. -/
theorem FindQ.dist_erase (ρ : ParamVal) (q : FindQ S) (xs : List Var) (m : Mem S) (ι : IdxEnv)
    (h : ∀ br ∈ q, (∀ u ∈ br.1, u.1 ∉ xs) ∧
      (∀ x ∈ xs, ∀ d ∈ br.2.1, d.1 ≠ x ∧ Exp.occursList x d.2 = false) ∧
      ∀ x ∈ xs, br.2.2.occurs x = false) :
    q.dist ρ (m.erase xs) ι = q.dist ρ m ι := by
  unfold FindQ.dist
  congr 2
  funext j
  split
  · rename_i br hbr
    have hm := h br (List.mem_of_getElem? hbr)
    exact FindBr.holds_erase xs m ι br _ hm.1 hm.2.1 hm.2.2
  · rfl

/-- The matching entries of a table without the variables `xs` in the patterns and the condition
are the same with `xs` erased. -/
theorem getMatches_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) (t : S.TblName)
    (ps : List (Pat S)) (c : Exp S) (hp : ∀ x ∈ xs, ∀ p ∈ ps, p.occurs x = false)
    (hc : ∀ x ∈ xs, c.occurs x = false) :
    getMatches (m.erase xs) ι t ps c = getMatches m ι t ps c := by
  unfold getMatches
  refine List.filterMap_congr rfl fun ent _ => ?_
  rw [Pat.matchList_erase xs m ι ps ent hp]
  split
  · rename_i bs hbs
    have hw : (m.erase xs).write ι.vals bs = (m.write ι.vals bs).erase xs :=
      (Mem.erase_write _ _ _ _ fun b hb hbx => by
        obtain ⟨p, hp', hpb⟩ := Pat.occurs_of_matchList _ ps ent bs hbs b hb
        simp [hp b.1 hbx p hp'] at hpb).symm
    rw [hw, Exp.eval_erase _ _ _ _ hc]
  · rfl

/-- The distribution of a `get` without the variables `xs` in its patterns and condition is the
same with `xs` erased. -/
theorem getDist_erase (xs : List Var) (m : Mem S) (ι : IdxEnv) (t : S.TblName)
    (ps : List (Pat S)) (c : Exp S) (hp : ∀ x ∈ xs, ∀ p ∈ ps, p.occurs x = false)
    (hc : ∀ x ∈ xs, c.occurs x = false) :
    getDist (m.erase xs) ι t ps c = getDist m ι t ps c := by
  exact congrArg (fun L : List (List (Var × Val S)) =>
    (cvFind fun _ : Fin L.length => true).map (Option.map fun k => L[k]))
    (getMatches_erase xs m ι t ps c hp hc)

/-- The bindings of a possible outcome of a `get` are those of a matching entry. -/
theorem mem_getMatches_of_support {m : Mem S} {ι : IdxEnv} {t : S.TblName} {ps : List (Pat S)}
    {c : Exp S} {bs : List (Var × Val S)} (h : some bs ∈ (getDist m ι t ps c).support) :
    bs ∈ getMatches m ι t ps c := by
  rw [getDist, PMF.support_map] at h
  obtain ⟨o, -, ho⟩ := h
  cases o with
  | none => cases ho
  | some j =>
    cases ho
    exact List.getElem_mem _

/-- The variables bound by a matching entry of a `get` occur in its patterns. -/
theorem getMatches_vars {m : Mem S} {ι : IdxEnv} {t : S.TblName} {ps : List (Pat S)}
    {c : Exp S} {bs : List (Var × Val S)} (h : bs ∈ getMatches m ι t ps c) :
    ∀ b ∈ bs, ∃ p ∈ ps, p.occurs b.1 = true := by
  unfold getMatches at h
  obtain ⟨ent, -, hent⟩ := List.mem_filterMap.1 h
  split at hent
  · rename_i bs' hbs'
    split at hent
    · cases hent
      exact Pat.occurs_of_matchList _ ps ent bs hbs'
    · cases hent
  · cases hent

/-- Writing values of the right length to distinct variables at the empty index list, the
memory reads them back. -/
theorem Mem.read_write_zip : ∀ (m : Mem S) (xs : List Var) (k : List (Val S)), xs.Nodup →
    k.length = xs.length →
      xs.map (fun x => ((m.write [] (xs.zip k)).arr x []).getD S.dfltVal) = k
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h
  | m, y :: ys, v :: k, hn, hl => by
    rw [List.nodup_cons] at hn
    simp only [List.zip_cons_cons, List.map_cons, Mem.write]
    have hy : y ∉ (ys.zip k).map Prod.fst := fun hm => by
      obtain ⟨p, hp, hpy⟩ := List.mem_map.1 hm
      exact hn.1 (hpy ▸ (List.of_mem_zip hp).1)
    rw [Mem.write_arr_eq_of_not_mem [] y _ _ hy,
      Mem.read_write_zip _ ys k hn.2 (by simpa using hl)]
    simp

/-! ## Evaluation of the returned terms of a side -/

/-- A variable of `as` has an entry in `as` zipped with a list at least as long. -/
theorem lookup_zip_isSome {α : Type} {x : Var} :
    ∀ {as : List Var} {ms : List α}, x ∈ as → as.length ≤ ms.length →
      ((as.zip ms).lookup x).isSome
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, hl => by simp at hl
  | a :: as, m :: ms, h, hl => by
    simp only [List.zip_cons_cons, List.lookup]
    by_cases hx : x = a
    · simp [hx]
    · have hxa : (x == a) = false := by simpa using hx
      simp only [hxa]
      exact lookup_zip_isSome (by simpa [hx] using h) (by simpa using hl)

/-- The entry of a variable in `as` zipped with `ms` is an element of `ms`. -/
theorem mem_of_lookup_zip {α : Type} {x : Var} {m : α} :
    ∀ {as : List Var} {ms : List α}, (as.zip ms).lookup x = some m → m ∈ ms
  | [], _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, m' :: ms, h => by
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h
      simp
    · exact List.mem_cons_of_mem _ (mem_of_lookup_zip h)

mutual

/-- A variable not among the keys and not in the argument terms does not occur in a returned
term with the argument terms substituted. -/
theorem Exp.occurs_subst_simple (as vs : List Var) (ms : List (Exp S)) (x : Var)
    (hms : Exp.occursList x ms = false) (hvs : x ∉ vs) (hl : as.length ≤ ms.length) :
    ∀ t : Exp S, t.simpleIn (as ++ vs) = true →
      (t.subst (argSubst as ms) .idx).occurs x = false
  | .var y ix, h => by
    simp only [Exp.simpleIn, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at h
    obtain ⟨rfl, hy⟩ := h
    rw [Exp.subst, Exp.substList]
    unfold argSubst
    cases hlk : (as.zip ms).lookup y with
    | some m =>
      have hm := mem_of_lookup_zip hlk
      rw [Exp.occursList_eq_any, List.any_eq_false] at hms
      simpa using hms m hm
    | none =>
      have hya : y ∉ as := fun hm => by
        have := lookup_zip_isSome hm hl
        rw [hlk] at this
        exact Bool.false_ne_true this
      have hyv : y ∈ vs := by simpa [hya] using hy
      have hyx : y ≠ x := fun he => hvs (he ▸ hyv)
      simp [Exp.occurs, Exp.occursList, hyx]
  | .app f args, h => by
    rw [Exp.simpleIn] at h
    rw [Exp.subst, Exp.occurs, Exp.occursList_subst_simple as vs ms x hms hvs hl args h]
  | .idx _, h | .cell _, h | .isDef _ _, h => by simp [Exp.simpleIn] at h

/-- `Exp.occurs_subst_simple` on lists of terms. -/
theorem Exp.occursList_subst_simple (as vs : List Var) (ms : List (Exp S)) (x : Var)
    (hms : Exp.occursList x ms = false) (hvs : x ∉ vs) (hl : as.length ≤ ms.length) :
    ∀ ts : List (Exp S), Exp.simpleInList (as ++ vs) ts = true →
      Exp.occursList x (Exp.substList (argSubst as ms) .idx ts) = false
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Exp.simpleInList, Bool.and_eq_true] at h
    rw [Exp.substList, Exp.occursList, Exp.occurs_subst_simple as vs ms x hms hvs hl t h.1,
      Exp.occursList_subst_simple as vs ms x hms hvs hl ts h.2, Bool.or_false]

end

section SideEval

variable {Op : Type} (s : Side S Op) (k : List (Val S)) (q : Op) (ms : List (Exp S))
  (e : ExpEnv S)

mutual

/-- A returned term with the argument terms substituted evaluates at an environment as the term
at the arguments and keys of the side, when the environment reads the keys as the side. -/
theorem Side.eval_subst_simple (hn : (s.args q).Nodup) (hl : (s.args q).length ≤ ms.length)
    (hk : ∀ x ∈ s.keyVars, x ∉ s.args q →
      e.read x [] = ((s.keyMem k).arr x []).getD S.dfltVal) :
    ∀ t : Exp S, t.simpleIn (s.args q ++ s.keyVars) = true →
      (t.subst (argSubst (s.args q) ms) .idx).eval e =
        t.eval (((s.keyMem k).write [] ((s.args q).zip (Exp.evalList e ms))).env [])
  | .var x ix, h => by
    simp only [Exp.simpleIn, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at h
    obtain ⟨rfl, hx⟩ := h
    rw [Exp.subst, Exp.substList, Exp.eval, Exp.evalList, Exp.evalList_eq_map e ms]
    simp only [Mem.env, List.map_nil]
    rw [Mem.write_zip_arr (Exp.eval e) [] x _ ms _ hn]
    unfold argSubst
    cases hlk : ((s.args q).zip ms).lookup x with
    | some a => simp
    | none =>
      have hxa : x ∉ s.args q := fun hm => by
        have := lookup_zip_isSome hm hl
        rw [hlk] at this
        exact Bool.false_ne_true this
      have hxk : x ∈ s.keyVars := by simpa [hxa] using hx
      simpa [Exp.eval, Exp.evalList] using hk x hxk hxa
  | .app f args, h => by
    rw [Exp.simpleIn] at h
    rw [Exp.subst, Exp.eval, Exp.eval, Side.evalList_subst_simple hn hl hk args h]
  | .idx _, h | .cell _, h | .isDef _ _, h => by simp [Exp.simpleIn] at h

/-- `Side.eval_subst_simple` on lists of terms. -/
theorem Side.evalList_subst_simple (hn : (s.args q).Nodup) (hl : (s.args q).length ≤ ms.length)
    (hk : ∀ x ∈ s.keyVars, x ∉ s.args q →
      e.read x [] = ((s.keyMem k).arr x []).getD S.dfltVal) :
    ∀ ts : List (Exp S), Exp.simpleInList (s.args q ++ s.keyVars) ts = true →
      Exp.evalList e (Exp.substList (argSubst (s.args q) ms) .idx ts) =
        Exp.evalList (((s.keyMem k).write [] ((s.args q).zip (Exp.evalList e ms))).env []) ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Exp.simpleInList, Bool.and_eq_true] at h
    rw [Exp.substList, Exp.evalList, Exp.evalList, Side.eval_subst_simple hn hl hk t h.1,
      Side.evalList_subst_simple hn hl hk ts h.2]

end

end SideEval

/-- Binds of a distribution with continuations equal on its support are equal. -/
theorem pmf_bind_congr_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-! ## Runs of the plugged and the linked programs -/

/-- Reads of variables other than `x` are the same after a write of `x`. -/
theorem Exp.eval_write_other (M : Mem S) (ι : IdxEnv) (ĩ : List ℕ) (x : Var) (v : Val S)
    (t : Exp S) (h : t.occurs x = false) : t.eval ((M.write ĩ [(x, v)]).env ι) = t.eval (M.env ι) :=
  Exp.eval_congr (e := (M.write ĩ [(x, v)]).env ι) (e' := M.env ι) rfl rfl t fun y hy => by
    have hyx : y ∉ [(x, v)].map Prod.fst := by
      rintro hm
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
      subst hm
      simp [h] at hy
    simp [Mem.env, Mem.write_arr_eq_of_not_mem ĩ y _ M hyx]

/-- The run of assignments whose terms read none of the assigned variables: the writes of the
values of the terms, then the continuation. -/
theorem run_lower_assigns {Imp' : ImpSig S} (ρ : ParamVal) (ι : IdxEnv) (K : Body S Imp') :
    ∀ (ys : List (Var × Exp S)) (M : Mem S) (evs : List (S.EvName × List (Val S))),
      (∀ y ∈ ys, ∀ y' ∈ ys, y'.2.occurs y.1 = false) →
      Prog.run (memH ρ) ((ys.foldr (fun xm b => Body.assign xm.1 xm.2 b) K).lower ρ ι) (M, evs) =
        Prog.run (memH ρ) (K.lower ρ ι)
          (M.write ι.vals (ys.map fun y => (y.1, y.2.eval (M.env ι))), evs)
  | [], _, _, _ => rfl
  | y :: ys, M, evs, h => by
    have h1 : Prog.run (memH ρ) ((Body.assign y.1 y.2
        (ys.foldr (fun xm b => Body.assign xm.1 xm.2 b) K)).lower ρ ι) (M, evs) =
        Prog.run (memH ρ) ((ys.foldr (fun xm b => Body.assign xm.1 xm.2 b) K).lower ρ ι)
          (M.write ι.vals [(y.1, y.2.eval (M.env ι))], evs) := rfl
    rw [List.foldr_cons, h1, run_lower_assigns ρ ι K ys _ evs
      fun a ha b hb => h a (by simp [ha]) b (by simp [hb])]
    have h2 : ys.map (fun y' => (y'.1, y'.2.eval
        ((M.write ι.vals [(y.1, y.2.eval (M.env ι))]).env ι))) =
        ys.map fun y' => (y'.1, y'.2.eval (M.env ι)) :=
      List.map_congr_left fun y' hy' => by
        rw [Exp.eval_write_other _ _ _ _ _ _ (h y (by simp) y' (by simp [hy']))]
    rw [h2]
    rfl

/-- **The assignments of a side at a call.** The assignments `Side.callBody` run as the writes of
the answer of the side on the values of the argument terms, then the continuation. -/
theorem Side.run_callBody {Imp' : ImpSig S} (ρ : ParamVal) (ι : IdxEnv) (s : Side S Imp.Op)
    (k : List (Val S)) (xs : List Var) (q : Imp.Op) (ms : List (Exp S)) (K : Body S Imp')
    (M : Mem S) (evs : List (S.EvName × List (Val S))) (hok : s.callOk xs q ms = true)
    (hk : ∀ x ∈ s.keyVars, x ∉ s.args q →
      (M.env ι).read x [] = ((s.keyMem k).arr x []).getD S.dfltVal)
    (hxs : ∀ x ∈ xs, x ∉ s.keyVars) :
    Prog.run (memH ρ) ((s.callBody xs q ms K).lower ρ ι) (M, evs) =
      Prog.run (memH ρ) (K.lower ρ ι)
        (M.write ι.vals (xs.zip (s.answer k q (Exp.evalList (M.env ι) ms))), evs) := by
  simp only [Side.callOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hxms, hlen⟩, hnd⟩, hsim⟩ := hok
  have hsimple : ∀ t ∈ s.res q, t.simpleIn (s.args q ++ s.keyVars) = true := by
    generalize s.res q = ts at hsim
    induction ts with
    | nil => simp
    | cons a as ih =>
      simp only [Exp.simpleInList, Bool.and_eq_true] at hsim
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hsim.1
      · exact ih hsim.2 t ht
  have hocc : ∀ y ∈ xs.zip ((s.res q).map (Exp.subst (argSubst (s.args q) ms) .idx)),
      ∀ y' ∈ xs.zip ((s.res q).map (Exp.subst (argSubst (s.args q) ms) .idx)),
        y'.2.occurs y.1 = false := by
    intro y hy y' hy'
    have hy₁ := (List.of_mem_zip hy).1
    obtain ⟨t, ht, ht'⟩ := List.mem_map.1 (List.of_mem_zip hy').2
    rw [← ht']
    exact Exp.occurs_subst_simple _ _ ms y.1 (hxms y.1 hy₁) (hxs y.1 hy₁) hlen t (hsimple t ht)
  have hval : (xs.zip ((s.res q).map (Exp.subst (argSubst (s.args q) ms) .idx))).map
      (fun y => (y.1, y.2.eval (M.env ι))) =
      xs.zip (s.answer k q (Exp.evalList (M.env ι) ms)) := by
    have hse := Side.evalList_subst_simple s k q ms (M.env ι) hnd hlen hk (s.res q) hsim
    unfold Side.answer
    rw [← hse, Exp.evalList_eq_map, Exp.substList_eq_map, List.map_map]
    generalize s.res q = ts
    clear hocc hse hsim hxs hxms hsimple
    induction xs generalizing ts with
    | nil => simp
    | cons x xs ih =>
      cases ts with
      | nil => simp
      | cons t ts => simp [ih]
  unfold Side.callBody
  rw [run_lower_assigns ρ ι K _ M evs hocc, hval]

/-- The branch conditions of branches in which no variable of `xs` occurs do not mention `xs`. -/
theorem Branches.query_noOcc {Imp : ImpSig S} (xs : List Var) :
    ∀ bs : Branches S Imp, (∀ x ∈ xs, Branches.occurs x bs = false) →
      ∀ br ∈ bs.query, (∀ u ∈ br.1, u.1 ∉ xs) ∧
        (∀ x ∈ xs, ∀ d ∈ br.2.1, d.1 ≠ x ∧ Exp.occursList x d.2 = false) ∧
        ∀ x ∈ xs, br.2.2.occurs x = false
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd c k rest, h, br, hbr => by
    have h' : ∀ x ∈ xs, us.any (·.1 == x) = false ∧
        defd.any (fun d => d.1 == x || Exp.occursList x d.2) = false ∧ c.occurs x = false ∧
          k.occurs x = false ∧ Branches.occurs x rest = false := fun x hx => by
      have := h x hx
      simp only [Branches.occurs, Bool.or_eq_false_iff] at this
      exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
    rw [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · refine ⟨fun u hu hux => ?_, fun x hx d hd => ?_, fun x hx => (h' x hx).2.2.1⟩
      · have := (h' u.1 hux).1
        simp only [List.any_eq_false, beq_iff_eq] at this
        exact this u hu rfl
      · have := (h' x hx).2.1
        simp only [List.any_eq_false, Bool.or_eq_true, beq_iff_eq, not_or] at this
        exact ⟨(this d hd).1, by simpa using (this d hd).2⟩
    · exact Branches.query_noOcc xs rest (fun x hx => (h' x hx).2.2.2.2) br hbr

/-- The index variables of a branch of a `find` are those of one of its branch conditions. -/
theorem Branches.mem_vars {Imp : ImpSig S} {bs : Branches S Imp} {j : ℕ}
    {u : Var × ParamId} (hu : u ∈ bs.vars j) : ∃ br ∈ bs.query, u ∈ br.1 := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    rw [hq] at hu
    exact ⟨br, List.mem_of_getElem? hq, hu⟩

/-! ## Draws of keys -/

/-- The state of a denotation with the arrays of the variables `xs` undefined. -/
def DenSt.erase (xs : List Var) (st : DenSt S) : DenSt S := { st with mem := st.mem.erase xs }

section CallSim

variable {ρ : ParamVal}

/-- Draws of the keys followed by a program run as a draw of the key values from
`keyListDist`, written at the empty index list, followed by the program. -/
theorem runL_initFold_keys {α : Type} (p : Prog S (ImpSig.empty S) Unit)
    (F : Prog S (ImpSig.empty S) α) :
    ∀ (l : List (Var × S.Ty)) (M : Mem S) (evs : List (S.EvName × List (Val S))),
      runL ρ (PFunctor.FreeM.bind (initFold l p) fun _ => F) (M, evs) =
        (keyListDist l).bind fun kk =>
          runL ρ (PFunctor.FreeM.bind p fun _ => F) (M.write [] ((l.map Prod.fst).zip kk), evs)
  | [], M, evs => by
    rw [keyListDist, PMF.pure_bind]
    rfl
  | xt :: l, M, evs => by
    have h1 : runL ρ (PFunctor.FreeM.bind (initFold (xt :: l) p) fun _ => F) (M, evs) =
        (S.dist xt.2).bind fun v => runL ρ (PFunctor.FreeM.bind (initFold l p) fun _ => F)
          (M.write [] [(xt.1, ⟨xt.2, v⟩)], evs) := rfl
    rw [h1, keyListDist, PMF.bind_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [runL_initFold_keys p F l, PMF.bind_map]
    rfl

end CallSim

/-- Possible key values have one value per key. -/
theorem length_of_mem_keyListDist :
    ∀ (l : List (Var × S.Ty)) {kk : List (Val S)}, kk ∈ (keyListDist l).support →
      kk.length = l.length
  | [], kk, h => by
    rw [keyListDist, PMF.support_pure, Set.mem_singleton_iff] at h
    subst h
    rfl
  | xt :: l, kk, h => by
    rw [keyListDist, PMF.mem_support_bind_iff] at h
    obtain ⟨v, -, hv⟩ := h
    rw [PMF.support_map] at hv
    obtain ⟨kk', hkk', rfl⟩ := hv
    simp [length_of_mem_keyListDist l hkk']

end CatCrypt.GameLang

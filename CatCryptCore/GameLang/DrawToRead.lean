/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgSide
public import CatCryptCore.GameLang.EraseVar
public import CatCryptCore.GameLang.InitMap

/-!
# Replicated draws as reads of a table drawn in the first activation

A game of CryptoVerif's form draws the value `y[i]` of a replicated group lazily, in the else
branch of a `find` searching earlier calls. Its eager form draws a uniform table `tab` in its
first activation and assigns to `y[i]` a term `m` that reads the entry of the table at the slot
of the instance (`Body.drawToRead`). This module proves, for every game and every list of draws
on one table, that the lazy game and its eager form realize one another with bound `0`
(`Pkg.realizes_drawsToRead`); the per-call facts of `Pkg.realizes_of_stateSlots` are proved once
here, from a decidable freshness check of the table (`Pkg.eagerArrOk`) and the semantic facts of
the reads (`TabRead`): the slot of each drawing instance, distinct for distinct instances, and the
value `m` reads at that slot.

The states of the eager game are compared with the table erased and the first activation marked
as not run (`confEraseVar`), so that every call writes the draws of the key again; the slot of an
answered call is the slot of its instance, used once the instance has been called.

## Main definitions

* `Body.drawsToRead` — the eager form of a body for a list of draws.
* `Pkg.drawEager` — the eager form of a game: its bodies in eager form and the table drawn last
  in the first activation.
* `Pkg.eagerArrOk` — the table is fresh: no draw of the first activation, no body, argument or
  guard mentions it, and no body or argument redefines a draw of the first activation.
* `TabRead` — the table as a uniform function of slots, the slot of each drawing instance and the
  value the term of each draw reads there.
* `TKey.snoc` — a typed key extended by a last draw.

## Main results

* `tkeyDist_snoc` — the draws of a key extended by a last draw.
* `Mem.write_write_self` — writing the same bindings twice is writing them once.
* `Pkg.keyedOracle_map_confEraseVar_avg` — a call of a game as the average of calls of another
  game, up to a variable.
* `Pkg.realizes_drawsToRead` — a game and its eager form realize one another with bound `0`.
* `Pkg.realizes_drawToRead` — the form for one draw.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface}

/-! ## The eager form of a body for several draws -/

section Draws

variable {Imp : ImpSig S}

/-- **The eager form of a body for a list of draws.** Each draw `(y, m)` of the list turns a body
that searches by `find` and draws `y` in its else branch into the body that assigns `m` to `y`
instead (`Body.drawToRead`); the first draw of the list that applies is taken. -/
def Body.drawsToRead (ds : List (Var × Exp S)) (b : Body S Imp) : Body S Imp :=
  ds.foldl (fun b d => b.drawToRead d.1 d.2) b

/-- The eager form for one draw. -/
theorem Body.drawsToRead_singleton (x : Var) (m : Exp S) :
    Body.drawsToRead (Imp := Imp) [(x, m)] = Body.drawToRead x m :=
  funext fun _ => rfl

/-- The eager form of a `find` whose else branch assigns is the body. -/
theorem Body.drawsToRead_find_assign (ds : List (Var × Exp S)) (bs : Branches S Imp) (y : Var)
    (m : Exp S) (k : Body S Imp) :
    Body.drawsToRead ds (.find bs (.assign y m k)) = .find bs (.assign y m k) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact ih

/-- **The eager form for one draw** is the body, or the body draws `x` in the else branch of a
`find` and the eager form assigns `m` there. -/
theorem Body.drawToRead_cases (x : Var) (m : Exp S) (b : Body S Imp) :
    b.drawToRead x m = b ∨ ∃ bs t k, b = .find bs (.sample x t k) ∧
      b.drawToRead x m = .find bs (.assign x m k) := by
  unfold Body.drawToRead
  split
  · split_ifs with h
    · subst h
      exact Or.inr ⟨_, _, _, rfl, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- **The eager form for a list of draws** is the body, or the body draws `y` in the else branch of
a `find`, for a draw `(y, m)` of the list, and the eager form assigns `m` there. -/
theorem Body.drawsToRead_cases : ∀ (ds : List (Var × Exp S)) (b : Body S Imp),
    Body.drawsToRead ds b = b ∨ ∃ bs y t k m, (y, m) ∈ ds ∧ b = .find bs (.sample y t k) ∧
      Body.drawsToRead ds b = .find bs (.assign y m k)
  | [], _ => Or.inl rfl
  | d :: ds, b => by
    change Body.drawsToRead ds (b.drawToRead d.1 d.2) = b ∨ _
    rcases Body.drawToRead_cases d.1 d.2 b with h | ⟨bs, t, k, rfl, h⟩
    · rw [h]
      rcases Body.drawsToRead_cases ds b with h' | ⟨bs, y, t, k, m, hm, rfl, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨bs, y, t, k, m, List.mem_cons_of_mem _ hm, rfl, by
          change Body.drawsToRead ds (Body.drawToRead d.1 d.2 _) = _
          rw [h, h']⟩
    · refine Or.inr ⟨bs, d.1, t, k, d.2, List.mem_cons_self .., rfl, ?_⟩
      change Body.drawsToRead ds (Body.drawToRead d.1 d.2 _) = _
      rw [h, Body.drawsToRead_find_assign]

/-- The eager form of a body defines the variables of the body. -/
theorem Body.defs_drawsToRead (ds : List (Var × Exp S)) (b : Body S Imp) :
    (Body.drawsToRead ds b).defs = b.defs := by
  rcases Body.drawsToRead_cases ds b with h | ⟨bs, y, t, k, m, -, rfl, h⟩
  · rw [h]
  · rw [h]
    simp [Body.defs]

end Draws

/-! ## Typed keys extended by a last draw -/

section Keys

/-- The typed key `k` extended by the value `v` of a last draw `p`. -/
def TKey.snoc : {xs : List (Var × S.Ty)} → TKey S xs → (p : Var × S.Ty) → S.Car p.2 →
    TKey S (xs ++ [p])
  | [], _, _, v => (v, ())
  | _ :: _, k, p, v => (k.1, TKey.snoc k.2 p v)

/-- The values of an extended typed key. -/
theorem TKey.toList_snoc : ∀ {xs : List (Var × S.Ty)} (k : TKey S xs) (p : Var × S.Ty)
    (v : S.Car p.2), (k.snoc p v).toList = k.toList ++ [⟨p.2, v⟩]
  | [], _, _, _ => rfl
  | _ :: _, k, p, v => by
    change _ :: (TKey.snoc k.2 p v).toList = _
    rw [TKey.toList_snoc k.2 p v]
    rfl

/-- **The draws of a key extended by a last draw**: the draws of the key, then the last draw. -/
theorem tkeyDist_snoc (p : Var × S.Ty) : ∀ xs : List (Var × S.Ty),
    tkeyDist (xs ++ [p]) = (tkeyDist xs).bind fun k => (S.dist p.2).map (TKey.snoc k p)
  | [] => by
    change (S.dist p.2).bind (fun v => (PMF.pure ()).map fun k => (v, k)) =
      (PMF.pure ()).bind fun k => (S.dist p.2).map (TKey.snoc (xs := []) k p)
    simp only [PMF.pure_map, PMF.pure_bind]
    exact PMF.bind_pure_comp _ _
  | xt :: xs => by
    change (S.dist xt.2).bind (fun v => (tkeyDist (xs ++ [p])).map fun k => (v, k)) =
      ((S.dist xt.2).bind fun v => (tkeyDist xs).map fun k => (v, k)).bind
        fun k => (S.dist p.2).map (TKey.snoc (xs := xt :: xs) k p)
    rw [tkeyDist_snoc p xs, PMF.bind_bind]
    congr 1
    funext v
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext k
    rw [Function.comp_apply, PMF.map_comp]
    rfl

/-- The bindings of the draws of an extended key. -/
theorem keyBinds_snoc (xs : List (Var × S.Ty)) (k : TKey S xs) (p : Var × S.Ty) (v : S.Car p.2) :
    keyBinds (xs ++ [p]) (k.snoc p v).toList = keyBinds xs k.toList ++ [(p.1, ⟨p.2, v⟩)] := by
  unfold keyBinds
  rw [TKey.toList_snoc, List.map_append, List.zip_append (by simp [TKey.length_toList])]
  rfl

/-- The variables of the bindings of the draws are variables of the draws. -/
theorem keyBinds_fst_mem {xs : List (Var × S.Ty)} {k : List (Val S)} {y : Var}
    (h : y ∈ (keyBinds xs k).map Prod.fst) : y ∈ xs.map Prod.fst := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  exact (List.of_mem_zip hb).1

end Keys

/-! ## Writes of memories -/

section MemWrite

/-- Memories with the same arrays, cells and tables are equal. -/
theorem Mem.ext_arr {m m' : Mem S} (ha : m.arr = m'.arr) (hc : m.cell = m'.cell)
    (ht : m.tbl = m'.tbl) : m = m' := by
  cases m
  cases m'
  simp_all

/-- **Writes of a variable decide its array at the written indices.** Two memories whose arrays of
`x` agree outside `ĩ` have the same array of `x` after the writes of bindings of `x` at `ĩ`. -/
theorem Mem.write_arr_congr_off (ĩ : List ℕ) (x : Var) : ∀ (bs : List (Var × Val S))
    (m m' : Mem S), x ∈ bs.map Prod.fst → (∀ w, w ≠ ĩ → m.arr x w = m'.arr x w) →
      (m.write ĩ bs).arr x = (m'.write ĩ bs).arr x
  | [], _, _, h, _ => absurd h (by simp)
  | b :: bs, m, m', hx, hw => by
    rw [Mem.write, Mem.write]
    by_cases hb : x ∈ bs.map Prod.fst
    · refine Mem.write_arr_congr_off ĩ x bs _ _ hb fun w hw' => ?_
      by_cases h : x = b.1
      · subst h
        simp [Function.update_of_ne hw', hw w hw']
      · simp [Function.update_of_ne h, hw w hw']
    · have h : x = b.1 := by
        simp only [List.map_cons, List.mem_cons] at hx
        exact hx.resolve_right hb
      subst h
      refine Mem.write_arr_congr_at _ _ _ _ _ ?_
      simp only [Function.update_self]
      funext w
      by_cases hw' : w = ĩ
      · subst hw'
        simp
      · simp [Function.update_of_ne hw', hw w hw']

/-- **Writing the same bindings twice is writing them once.** -/
theorem Mem.write_write_self (ĩ : List ℕ) (bs : List (Var × Val S)) (m : Mem S) :
    (m.write ĩ bs).write ĩ bs = m.write ĩ bs := by
  have ha : (m.write ĩ bs |>.write ĩ bs).arr = (m.write ĩ bs).arr := by
    funext x
    by_cases hx : x ∈ bs.map Prod.fst
    · exact Mem.write_arr_congr_off ĩ x bs _ _ hx fun w hw =>
        Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw)
    · exact Mem.write_arr_eq_of_not_mem _ _ _ _ hx
  exact Mem.ext_arr ha (Mem.write_cell _ _ _) (Mem.write_tbl _ _ _)

/-- **The memory of a call with the draws of the first activation fixed.** When the memory holds
the values `k` of the draws once they have run, the memory with the draws fixed is the memory with
their values written. -/
theorem DenSt.fixKey_mem_eq (xs : List (Var × S.Ty)) (k : List (Val S)) (st : DenSt S)
    (h : st.started = true → st.mem.write [] (keyBinds xs k) = st.mem) :
    (st.fixKey xs k).mem = st.mem.write [] (keyBinds xs k) := by
  unfold DenSt.fixKey
  cases hs : st.started with
  | true => exact (h hs).symm
  | false => rfl

/-- Two agreements outside the same variables compose. -/
theorem Mem.AgreeOn.trans {P : Var → Prop} {m₁ m₂ m₃ : Mem S} (h₁ : Mem.AgreeOn P m₁ m₂)
    (h₂ : Mem.AgreeOn P m₂ m₃) : Mem.AgreeOn P m₁ m₃ :=
  ⟨fun y hy => (h₁.1 y hy).trans (h₂.1 y hy), h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- A memory and the memory with `T` written agree outside `T`. -/
theorem Mem.agreeOn_write_one (T : Var) (m : Mem S) (ĩ : List ℕ) (x : Val S) :
    Mem.AgreeOn (fun y => y ∉ [T]) m (m.write ĩ [(T, x)]) :=
  ⟨fun y hy => (Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy)).symm,
    (Mem.write_cell _ _ _).symm, (Mem.write_tbl _ _ _).symm⟩

end MemWrite

/-! ## The eager form of a game -/

section Eager

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The eager form of a game** for the draws `ds` on the table `tab : tT`: the bodies in eager
form (`Body.drawsToRead`) and the table drawn last in the first activation. -/
def Pkg.drawEager (G : Game S I) (ds : List (Var × Exp S)) (tab : Var) (tT : S.Ty) : Game S I :=
  (G.mapBody (Body.drawsToRead ds)).withInit (G.init ++ [(tab, tT)])

/-- **The table is fresh.** It is no draw of the first activation and no variable of a draw;
no body mentions or defines it, no argument variable is it and no guard reads it; no body
defines a draw of the first activation and no argument variable is one. -/
def Pkg.eagerArrOk (G : Game S I) (ds : List (Var × Exp S)) (tab : Var) : Bool :=
  !(G.init.map Prod.fst).contains tab && ds.all (fun d => d.1 != tab) &&
    G.allDecl fun xs b g =>
      !b.occurs tab && !b.defs.contains tab && !(xs.map Prod.fst).contains tab &&
        g.all (fun c => !c.occurs tab) &&
        (G.init.map Prod.fst).all fun y => !b.defs.contains y && !(xs.map Prod.fst).contains y

variable {ρ} {G : Game S I} {ds : List (Var × Exp S)} {tab : Var} {tT : S.Ty}

/-- The table is no draw of the first activation of a game with a fresh table. -/
theorem Pkg.eagerArrOk_init (hok : G.eagerArrOk ds tab = true) :
    tab ∉ G.init.map Prod.fst := by
  simp only [Pkg.eagerArrOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not] at hok
  exact hok.1.1

/-- **The instances of a game with a fresh table**: the body does not mention or define the
table, the arguments are not the table, and neither defines a draw of the first activation. -/
theorem Pkg.eagerArrOk_inst (hok : G.eagerArrOk ds tab = true) {av : AvailMap} {o : I.Orc}
    {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (h : G.inst? ρ av o ĩ = some (ι, xs, b)) :
    b.occurs tab = false ∧ tab ∉ b.defs ∧ tab ∉ xs.map Prod.fst ∧
      ∀ y ∈ G.init.map Prod.fst, y ∉ b.defs ∧ y ∉ xs.map Prod.fst := by
  simp only [Pkg.eagerArrOk, Bool.and_eq_true] at hok
  obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ G hok.2 h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true] at hg
  grind

/-- **The guards of a game with a fresh table** do not read the table. -/
theorem Pkg.eagerArrOk_guard (hok : G.eagerArrOk ds tab = true) {av : AvailMap} {o : I.Orc}
    {ĩ : List ℕ} {ι : IdxEnv} {g : List (Exp S)} (h : G.guard? ρ av o ĩ = some (ι, g)) :
    ∀ c ∈ g, c.occurs tab = false := by
  simp only [Pkg.eagerArrOk, Bool.and_eq_true] at hok
  obtain ⟨xs, b, hg⟩ := Pkg.allDecl_guard? ρ _ G hok.2 h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at hg
  grind

/-- The instances of the eager form are those of the game, with their bodies in eager form. -/
theorem Pkg.inst?_drawEager (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (G.drawEager ds tab tT).inst? ρ av o ĩ =
      (G.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, Body.drawsToRead ds r.2.2) :=
  Pkg.inst?_mapBody (Body.drawsToRead ds) ρ G av o ĩ

/-- **The guards of the eager form** hold as those of the game, at every memory. -/
theorem Pkg.guardOk_drawEager (hok : G.eagerArrOk ds tab = true) (m : Mem S) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    (G.drawEager ds tab tT).guardOk ρ m av o ĩ vs = G.guardOk ρ m av o ĩ vs := by
  have h₁ : (G.drawEager ds tab tT).guardOk ρ m av o ĩ vs =
      G.guardOk ρ (m.erase [tab]) av o ĩ vs := by
    unfold Pkg.guardOk
    rw [show (G.drawEager ds tab tT).guard? ρ av o ĩ = G.guard? ρ av o ĩ from
      Pkg.guard?_mapBody (Body.drawsToRead ds) ρ G av o ĩ,
      show (G.drawEager ds tab tT).argBinds ρ av o ĩ vs = G.argBinds ρ av o ĩ vs from
      Pkg.argBinds_mapBody (Body.drawsToRead ds) ρ G av o ĩ vs]
    cases G.guard? ρ av o ĩ with
    | none => rfl
    | some r =>
      dsimp only
      rw [Mem.erase_erase]
      congr 2
      simp only [Mem.erase, Pkg.drawEager, Pkg.withInit, List.map_append, List.mem_append,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Mem.mk.injEq,
        and_true]
      funext y
      grind
  rw [h₁, Pkg.guardOk_erase ρ G [tab] (fun av o ĩ ι g hg c hc y hy => by
    rw [List.mem_singleton] at hy
    subst hy
    exact Pkg.eagerArrOk_guard hok hg c hc)]

/-- **Refusals of the eager form**: a call of the eager form is refused exactly when the call of
the game is, from configurations with the same availability, marks and abort flag, whose memories
agree outside the table. -/
theorem Pkg.blocked_drawEager (hok : G.eagerArrOk ds tab = true)
    (c : CvConf ((G.drawEager ds tab tT).game ρ enc)) (c' : CvConf (G.game ρ enc)) (a : CvCall I)
    (hav : c.st.1.avail = c'.st.1.avail) (hu : c.used = c'.used) (hs : c.stopped = c'.stopped)
    (hm : c.st.1.mem.erase [tab] = c'.st.1.mem.erase [tab]) :
    ((G.drawEager ds tab tT).game ρ enc).blocked c a = (G.game ρ enc).blocked c' a := by
  have hg : ∀ m : Mem S, ∀ av o ĩ vs,
      G.guardOk ρ (m.erase [tab]) av o ĩ vs = G.guardOk ρ m av o ĩ vs :=
    Pkg.guardOk_erase ρ G [tab] (fun av o ĩ ι g hg e he y hy => by
      rw [List.mem_singleton] at hy
      subst hy
      exact Pkg.eagerArrOk_guard hok hg e he)
  have h₁ : ((G.drawEager ds tab tT).den ρ enc).avail c.st.1 a.1 a.2.1 =
      (G.den ρ enc).avail c'.st.1 a.1 a.2.1 := by
    simp only [Pkg.den, Pkg.inst?_drawEager, Option.isSome_map, hav]
  have h₂ : ((G.drawEager ds tab tT).den ρ enc).acc c.st.1 a.1 a.2.1 a.2.2 =
      (G.den ρ enc).acc c'.st.1 a.1 a.2.1 a.2.2 := by
    simp only [Pkg.den, Pkg.guardOk_drawEager hok, hav]
    rw [← hg c.st.1.mem, hm, hg]
  simp only [CvGame.blocked, hu, hs]
  rw [h₁, h₂]

/-- **Refusals of the eager form at an erased configuration** are those at the configuration. -/
theorem Pkg.blocked_drawEager_erase (hok : G.eagerArrOk ds tab = true)
    (c : CvConf ((G.drawEager ds tab tT).game ρ enc)) (a : CvCall I) :
    ((G.drawEager ds tab tT).game ρ enc).blocked
        (confEraseVar tab (G' := G.drawEager ds tab tT) c) a =
      ((G.drawEager ds tab tT).game ρ enc).blocked c a := by
  have e : ((G.drawEager ds tab tT).game ρ enc).blocked c a =
      (G.game ρ enc).blocked (confEraseVar tab (G' := G) c) a :=
    Pkg.blocked_drawEager enc hok c _ a rfl rfl rfl (by
      simp only [confEraseVar, DenSt.eraseVar, Mem.erase_erase]
      simp [Mem.erase])
  rw [e]
  exact Pkg.blocked_drawEager enc hok _ _ a rfl rfl rfl (by
    simp only [confEraseVar, DenSt.eraseVar, Mem.erase_erase])

end Eager

/-! ## Calls as averages, up to a variable -/

section Avg

variable {ρ : ParamVal} {enc : ExportEnc S I}

/-- **A call as an average of calls, up to a variable.** An answered call of `G₁` and the
answered calls of `G₂` with the keys `k₂ v`, from configurations with the same availability,
marks, log and abort flag, at instances with the same index environment and argument variables,
whose bodies run as the average over `μ` of the bodies of `G₂` from the memories of the calls up
to `T`, have successors with `T` erased that are the average of those of `G₂`. -/
theorem Pkg.keyedOracle_map_confEraseVar_avg (T : Var) (G₁ G₂ G' : Game S I)
    (k₁ : TKey S G₁.init) {V : Type} (μ : PMF V) (k₂ : V → TKey S G₂.init)
    (c₁ : CvConf (G₁.game ρ enc)) (c₂ : CvConf (G₂.game ρ enc)) (a : CvCall I)
    (hb₁ : (G₁.game ρ enc).blocked c₁ a = false) (hb₂ : (G₂.game ρ enc).blocked c₂ a = false)
    {ι : IdxEnv} {xs : List (Var × S.Ty)} {b₁ b₂ : Body S (ImpSig.empty S)}
    (hi₁ : G₁.inst? ρ c₁.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b₁))
    (hi₂ : G₂.inst? ρ c₂.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b₂))
    (hav : c₁.st.1.avail = c₂.st.1.avail) (hu : c₁.used = c₂.used) (hl : c₁.log = c₂.log)
    (hs : c₁.stopped = c₂.stopped)
    (hsim : SimAvg ρ (Mem.erase [T]) (Mem.erase [T]) μ (b₁.lower ρ ι) (fun _ => b₂.lower ρ ι)
      ((c₁.st.1.fixKey G₁.init k₁.toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])
      (fun v => ((c₂.st.1.fixKey G₂.init (k₂ v).toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), []))) :
    ((G₁.keyedGame ρ enc).oracle k₁ c₁ a).map (Prod.map id (confEraseVar T (G' := G'))) =
      μ.bind fun v =>
        ((G₂.keyedGame ρ enc).oracle (k₂ v) c₂ a).map
          (Prod.map id (confEraseVar T (G' := G'))) := by
  have hF : ∀ (G : Game S I) (k : TKey S G.init) (c : CvConf (G.game ρ enc)),
      (Prod.map id (confEraseVar T (G' := G'))) ∘
        (fun r => (Pkg.ansOf ρ enc G c a (c.st.1.fixKey G.init k.toList) ι r).swap) =
      (fun x : Out S × HSt S =>
        (((some ⟨a.1, x.1.1.map (enc.res a.1)⟩, x.2.2.map fun ev => enc.ev ev.1 ev.2),
          (⟨({ mem := x.2.1, avail := (c.st.1.after ι x.1.2 x.2.1).avail, started := false }, ()),
            Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true),
            c.log ++ x.2.2.map fun ev => enc.ev ev.1 ev.2,
            c.stopped || (x.1.1.map (enc.res a.1)).isAbort⟩ :
              CvConf (G'.game ρ enc))))) ∘
        (fun r => (r.1.1, Mem.erase [T] r.1.2.1, r.1.2.2)) := by
    intro G k c
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, confEraseVar, DenSt.eraseVar]
    unfold DenSt.fixKey
    cases c.st.1.started <;> rfl
  have h₂ : ∀ v, ((G₂.keyedGame ρ enc).oracle (k₂ v) c₂ a).map
      (Prod.map id (confEraseVar T (G' := G'))) =
      ((runL ρ (b₂.lower ρ ι) ((c₂.st.1.fixKey G₂.init (k₂ v).toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])).map
          (fun r => (r.1.1, Mem.erase [T] r.1.2.1, r.1.2.2))).map
        (fun x : Out S × HSt S =>
        (((some ⟨a.1, x.1.1.map (enc.res a.1)⟩, x.2.2.map fun ev => enc.ev ev.1 ev.2),
          (⟨({ mem := x.2.1, avail := (c₂.st.1.after ι x.1.2 x.2.1).avail, started := false },
            ()), Function.update c₂.used a.1 (Function.update (c₂.used a.1) a.2.1 true),
            c₂.log ++ x.2.2.map fun ev => enc.ev ev.1 ev.2,
            c₂.stopped || (x.1.1.map (enc.res a.1)).isAbort⟩ :
              CvConf (G'.game ρ enc))))) := fun v => by
    rw [Pkg.keyedOracle_unblocked ρ _ _ (k₂ v) c₂ a hb₂ hi₂, PMF.map_comp, hF G₂ (k₂ v) c₂,
      PMF.map_comp]
  rw [Pkg.keyedOracle_unblocked ρ _ _ k₁ c₁ a hb₁ hi₁, PMF.map_comp, hF G₁ k₁ c₁,
    ← PMF.map_comp]
  simp only [h₂]
  unfold SimAvg at hsim
  rw [hsim, PMF.map_bind]
  congr 1
  funext v
  congr 1
  funext x
  simp only [DenSt.after, hav, hu, hl, hs]

/-- **The memories of a call of a typed keyed game, at the draws of the first activation.** After
a call, either the configuration is kept, or the first activation has run and the arrays of the
variables of `Y`, which neither the body nor the arguments of the instance define, are those of
the memory of the call with the draws fixed. -/
theorem Pkg.keyedOracle_arr_init (P : Game S I) (k : TKey S P.init) (c : CvConf (P.game ρ enc))
    (a : CvCall I) (Y : List Var)
    (hY : ∀ ι xs b, P.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      ∀ y ∈ Y, y ∉ b.defs ∧ y ∉ xs.map Prod.fst)
    (z : CvOut I × CvConf (P.game ρ enc)) (hz : z ∈ ((P.keyedGame ρ enc).oracle k c a).support) :
    z.2 = c ∨ (z.2.st.1.started = true ∧
      ∀ y ∈ Y, z.2.st.1.mem.arr y = (c.st.1.fixKey P.init k.toList).mem.arr y) := by
  rcases Pkg.keyedOracle_support P k c a z hz with ⟨-, rfl⟩ | ⟨-, ι, xs, b, r, hi, hr, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, fun y hy => ?_⟩
    obtain ⟨hd, hx⟩ := hY ι xs b hi y hy
    have hret := OracleAdv.returns_of_mem_support_run (noOracle Unit) _ () r hr
    funext w
    have h := Body.run_arr_eq ρ _ _ _ hret y w (Or.inl hd)
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after]
    rw [h]
    simp only
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (fun hx' => hx (by
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx'
      exact hpx ▸ (List.of_mem_zip hp).1))]

end Avg

/-- **A memory holding the draws of the first activation is kept by writing them.** When the
arrays of the variables of the bindings `kb` are those of `F = m.write [] kb`, writing `kb` keeps
the memory `z`. -/
theorem Mem.write_keep_of_arr (kb : List (Var × Val S)) (m z : Mem S)
    (hz : ∀ y ∈ kb.map Prod.fst, z.arr y = (m.write [] kb).arr y) : z.write [] kb = z := by
  refine Mem.ext_arr ?_ (Mem.write_cell _ _ _) (Mem.write_tbl _ _ _)
  funext y
  by_cases hy : y ∈ kb.map Prod.fst
  · rw [Mem.write_arr_congr_at _ _ _ _ _ (hz y hy), Mem.write_write_self, hz y hy]
  · exact Mem.write_arr_eq_of_not_mem _ _ _ _ hy

/-- The variables of the bindings of the draws of a typed key are the variables of the draws. -/
theorem keyBinds_map_fst {xs : List (Var × S.Ty)} (k : TKey S xs) :
    (keyBinds xs k.toList).map Prod.fst = xs.map Prod.fst := by
  unfold keyBinds
  grind [TKey.length_toList, List.map_fst_zip]

/-! ## The table and its reads -/

section Table

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The reads of a table.** The table `tab : tT` is a uniform function `tabV` of the slots
`ι` into `X`. Each instance of an oracle has at most one slot, distinct instances distinct
slots. Each instance of the game whose body draws `y` of type `t` in the else branch of a `find`
and whose eager form assigns `m` to `y` instead has a slot `j`, the type `t` is distributed as the
image `xv` of a uniform element of `X`, and `m` reads, at every memory holding the table `tabV tv`
at the empty index list, the value `xv (tv j)`. -/
structure TabRead (G : Game S I) (ds : List (Var × Exp S)) (tab : Var) (tT : S.Ty) (ι X : Type)
    [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] where
  /-- The table of a function of the slots. -/
  tabV : (ι → X) → S.Car tT
  /-- The type of the table is distributed as a uniform function of the slots. -/
  dist_tab : S.dist tT = (PMF.uniformFintype (ι → X)).map tabV
  /-- The slot of an instance. -/
  slot : (o : I.Orc) → I.Idx o → Option ι
  /-- Distinct instances have distinct slots. -/
  slot_inj : ∀ (o : I.Orc) (i : I.Idx o) (o' : I.Orc) (i' : I.Idx o') (j : ι),
    slot o i = some j → slot o' i' = some j → (⟨o, i⟩ : (o : I.Orc) × I.Idx o) = ⟨o', i'⟩
  /-- A drawing instance has a slot, and the term of its eager form reads the table there. -/
  draw : ∀ av : AvailMap, AvailMap.Wf av → ∀ (o : I.Orc) (i : I.Idx o) (ιe : IdxEnv)
    (xs : List (Var × S.Ty)) (bs : Branches S (ImpSig.empty S)) (y : Var) (t : S.Ty)
    (k : Body S (ImpSig.empty S)) (m : Exp S),
    G.inst? ρ av o (enc.idx o i) = some (ιe, xs, .find bs (.sample y t k)) →
    Body.drawsToRead ds (.find bs (.sample y t k)) = .find bs (.assign y m k) →
    ∃ j, slot o i = some j ∧ ∃ xv : X → S.Car t, S.dist t = (PMF.uniformFintype X).map xv ∧
      ∀ (mem : Mem S) (tv : ι → X), mem.arr tab [] = some ⟨tT, tabV tv⟩ →
        (Exp.evalList (mem.env ιe) [m]).headD S.dfltVal = ⟨t, xv (tv j)⟩

variable {ρ enc} {G : Game S I} {ds : List (Var × Exp S)} {tab : Var} {tT : S.Ty} {ι X : Type}
  [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

open scoped Classical in
/-- Whether the slot `j` is used at a configuration: the instance of that slot has been called. -/
noncomputable def TabRead.used (hm : TabRead ρ enc G ds tab tT ι X) {G' : CvGame I}
    (c : CvConf G') (j : ι) : Bool :=
  decide (∃ o i, hm.slot o i = some j ∧ c.used o i = true)

/-- The used slots after a call marks its instance. -/
theorem TabRead.used_update (hm : TabRead ρ enc G ds tab tT ι X) {G₁ G₂ : CvGame I}
    (c : CvConf G₁) (c' : CvConf G₂) (a : CvCall I)
    (h : c'.used = Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true)) (j : ι) :
    hm.used c' j = (hm.used c j || decide (hm.slot a.1 a.2.1 = some j)) := by
  have key : ∀ o i, c'.used o i = true ↔
      c.used o i = true ∨ (⟨o, i⟩ : (o : I.Orc) × I.Idx o) = ⟨a.1, a.2.1⟩ := by
    intro o i
    rw [h]
    by_cases ho : o = a.1
    · subst ho
      by_cases hi : i = a.2.1
      · subst hi
        simp
      · simp [hi]
    · simp only [Function.update_of_ne ho]
      constructor
      · exact Or.inl
      · rintro (h' | h')
        · exact h'
        · exact absurd (congrArg Sigma.fst h') ho
  unfold TabRead.used
  grind

/-- An unused instance of a slot leaves its slot unused. -/
theorem TabRead.used_false (hm : TabRead ρ enc G ds tab tT ι X) {G' : CvGame I} (c : CvConf G')
    (a : CvCall I) (j : ι) (hj : hm.slot a.1 a.2.1 = some j) (hu : c.used a.1 a.2.1 = false) :
    hm.used c j = false := by
  unfold TabRead.used
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro o i hi hc
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (hm.slot_inj o i a.1 a.2.1 j hi hj)
  cases eq_of_heq h
  rw [hc] at hu
  exact Bool.noConfusion hu

end Table

/-! ## The per-call facts -/

section Calls

variable {ρ : ParamVal} {enc : ExportEnc S I} {G : Game S I} {ds : List (Var × Exp S)}
  {tab : Var} {tT : S.Ty} {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- **The memory of a call of the eager form from a state whose first activation has not run**:
the draws of the game written, then the table. -/
theorem Pkg.drawEager_fixKey_mem (k : TKey S G.init) (v : S.Car tT) (st : DenSt S)
    (h : st.started = false) :
    (st.fixKey (G.drawEager ds tab tT).init
      (TKey.toList (xs := (G.drawEager ds tab tT).init) (TKey.snoc k (tab, tT) v))).mem =
      (st.mem.write [] (keyBinds G.init k.toList)).write [] [(tab, ⟨tT, v⟩)] := by
  unfold DenSt.fixKey
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  change st.mem.write [] (keyBinds (G.init ++ [(tab, tT)])
    (TKey.toList (xs := G.init ++ [(tab, tT)]) (TKey.snoc k (tab, tT) v))) = _
  rw [keyBinds_snoc, Mem.write_append]

/-- The memory of a call with the draws of the game written agrees outside the table with the
memory with the table erased and the draws of the game and the table written. -/
theorem Mem.agreeOn_erase_write_tab (tab : Var) (m : Mem S) (kb : List (Var × Val S))
    (x : Val S) :
    Mem.AgreeOn (fun y => y ∉ [tab]) (m.write [] kb)
      (((m.erase [tab]).write [] kb).write [] [(tab, x)]) :=
  ((Mem.agree_erase [tab] m).write [] kb).trans (Mem.agreeOn_write_one tab _ [] x)

/-- The table is not an argument written by a call whose argument variables do not contain it. -/
theorem not_mem_argBinds {tab : Var} {xs : List (Var × S.Ty)} (h : tab ∉ xs.map Prod.fst)
    (vs : List (Val S)) : tab ∉ ((xs.map Prod.fst).zip vs).map Prod.fst := fun h' => h (by
  obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h'
  exact hpx ▸ (List.of_mem_zip hp).1)

/-- The draw `y` of a body is the variable of its eager form, and the body does not mention the
table: the `find`, its branches and its continuation do not. -/
theorem Body.occurs_find_sample {tab y : Var} {t : S.Ty} {bs : Branches S (ImpSig.empty S)}
    {k : Body S (ImpSig.empty S)} (h : (Body.find bs (.sample y t k)).occurs tab = false) :
    bs.occurs tab = false ∧ k.occurs tab = false := by
  simp only [Body.occurs, Bool.or_eq_false_iff] at h
  exact ⟨h.1, h.2.2⟩

/-- **A first call of a slot of the game, as an average of calls of the eager form** (the fact
`hlazy` of `Pkg.realizes_of_stateSlots`). -/
theorem TabRead.lazy (hok : G.eagerArrOk ds tab = true) (hm : TabRead ρ enc G ds tab tT ι X)
    (k : TKey S G.init) (s : CvConf (G.game ρ enc)) (a : CvCall I) (j : ι) (t : ι → X)
    (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.write [] (keyBinds G.init k.toList) = s.st.1.mem)
    (hb : ((G.drawEager ds tab tT).game ρ enc).blocked
      (confEraseVar tab (G' := G.drawEager ds tab tT) s) a = false)
    (hsl : hm.slot a.1 a.2.1 = some j) :
    ((G.keyedGame ρ enc).oracle k s a).map
        (Prod.map id (confEraseVar tab (G' := G.drawEager ds tab tT))) =
      (PMF.uniformFintype X).bind fun v =>
        (((G.drawEager ds tab tT).keyedGame ρ enc).eraseStates
          (confEraseVar tab (G' := G.drawEager ds tab tT))).oracle
          (TKey.snoc k (tab, tT) (hm.tabV (Function.update t j v)))
          (confEraseVar tab (G' := G.drawEager ds tab tT) s) a := by
  have hbL : (G.game ρ enc).blocked s a = false :=
    (Pkg.blocked_drawEager enc hok (confEraseVar tab (G' := G.drawEager ds tab tT) s) s a rfl rfl
      rfl (Mem.erase_idem _ _)).symm.trans hb
  obtain ⟨⟨ι', xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 (Pkg.avail_of_unblocked ρ enc G hbL)
  have hiE : (G.drawEager ds tab tT).inst? ρ
      (confEraseVar tab (G' := G.drawEager ds tab tT) s).st.1.avail a.1 (enc.idx a.1 a.2.1) =
      some (ι', xs, Body.drawsToRead ds b) := by
    rw [Pkg.inst?_drawEager]
    exact (congrArg (Option.map _) hi).trans rfl
  obtain ⟨hocc, -, hxt, -⟩ := Pkg.eagerArrOk_inst hok hi
  simp only [KeyedGame.eraseStates]
  refine Pkg.keyedOracle_map_confEraseVar_avg tab G (G.drawEager ds tab tT)
    (G.drawEager ds tab tT) k (PMF.uniformFintype X)
    (fun v => TKey.snoc k (tab, tT) (hm.tabV (Function.update t j v))) s _ a hbL hb hi hiE
    rfl rfl rfl rfl ?_
  rw [DenSt.fixKey_mem_eq _ _ _ hk]
  simp only [Pkg.drawEager_fixKey_mem _ _ _ (show (confEraseVar tab
    (G' := G.drawEager ds tab tT) s).st.1.started = false from rfl)]
  have hag : ∀ v, Mem.AgreeOn (fun y => y ∉ [tab])
      ((s.st.1.mem.write [] (keyBinds G.init k.toList)).write ι'.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)))
      (((((s.st.1.mem.erase [tab]).write [] (keyBinds G.init k.toList)).write []
        [(tab, ⟨tT, hm.tabV (Function.update t j v)⟩)])).write ι'.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))) := fun v =>
    (Mem.agreeOn_erase_write_tab tab _ _ _).write _ _
  rcases Body.drawsToRead_cases ds b with hD | ⟨bs, y, t', kb, m, -, rfl, hD⟩
  · rw [hD]
    have hS := fun v => sim_erase_of_agree (ρ := ρ) [tab] ι' b (by simpa using hocc)
      (sL := (_, [])) (sR := (_, [])) (hag v) rfl
    unfold Sim at hS
    unfold SimAvg
    exact (PMF.bind_const _ _).symm.trans (PMF.bind_congr_support _ _ _ fun v _ => hS v)
  · rw [hD]
    obtain ⟨hbs, hkb⟩ := Body.occurs_find_sample hocc
    obtain ⟨j', hj', xv, hxv, hev⟩ := hm.draw _ hw a.1 a.2.1 ι' xs bs y t' kb m hi hD
    rw [hsl] at hj'
    cases Option.some.inj hj'
    refine simAvg_find_sample ρ tab y t' bs kb m ι' (PMF.uniformFintype X) xv hxv hbs hkb _ _ []
      hag fun v => ?_
    rw [hev _ (Function.update t j v) (Mem.arr_write_write tab _ _ _ _ (not_mem_argBinds hxt _)),
      Function.update_self]

/-- **The other calls of the game run as the calls of the eager form** at every table (the fact
`hsame` of `Pkg.realizes_of_stateSlots`). -/
theorem TabRead.same (hok : G.eagerArrOk ds tab = true) (hm : TabRead ρ enc G ds tab tT ι X)
    (k : TKey S G.init) (s : CvConf (G.game ρ enc)) (a : CvCall I) (t : ι → X)
    (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.write [] (keyBinds G.init k.toList) = s.st.1.mem)
    (hsl : ∀ j, (if ((G.drawEager ds tab tT).game ρ enc).blocked
        (confEraseVar tab (G' := G.drawEager ds tab tT) s) a then none
        else hm.slot a.1 a.2.1) = some j →
      hm.used (confEraseVar tab (G' := G.drawEager ds tab tT) s) j = true) :
    ((G.keyedGame ρ enc).oracle k s a).map
        (Prod.map id (confEraseVar tab (G' := G.drawEager ds tab tT))) =
      (((G.drawEager ds tab tT).keyedGame ρ enc).eraseStates
          (confEraseVar tab (G' := G.drawEager ds tab tT))).oracle
          (TKey.snoc k (tab, tT) (hm.tabV t))
          (confEraseVar tab (G' := G.drawEager ds tab tT) s) a := by
  simp only [KeyedGame.eraseStates]
  have hbE := Pkg.blocked_drawEager enc hok (confEraseVar tab (G' := G.drawEager ds tab tT) s)
    s a rfl rfl rfl (Mem.erase_idem _ _)
  cases hb : (G.game ρ enc).blocked s a with
  | true =>
    rw [hb] at hbE
    rw [Pkg.keyedOracle_blocked G k s a hb]
    erw [Pkg.keyedOracle_blocked _ _ _ a hbE]
    simp only [PMF.pure_map, Prod.map, id]
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    exact congrArg PMF.pure (Prod.ext rfl (confEraseVar_idem tab s).symm)
  | false =>
    rw [hb] at hbE
    obtain ⟨⟨ι', xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 (Pkg.avail_of_unblocked ρ enc G hb)
    obtain ⟨hocc, -, -, -⟩ := Pkg.eagerArrOk_inst hok hi
    have hu : s.used a.1 a.2.1 = false := by
      simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
      exact hb.1.1.2
    have hnd : Body.drawsToRead ds b = b := by
      rcases Body.drawsToRead_cases ds b with hD | ⟨bs, y, t', kb, m, -, rfl, hD⟩
      · exact hD
      · exfalso
        obtain ⟨j, hj, -⟩ := hm.draw _ hw a.1 a.2.1 ι' xs bs y t' kb m hi hD
        have h := hsl j (by simp [hbE, hj])
        have h' := hm.used_false (confEraseVar tab (G' := G.drawEager ds tab tT) s) a j hj hu
        rw [h'] at h
        exact Bool.false_ne_true h
    have hiE : (G.drawEager ds tab tT).inst? ρ
        (confEraseVar tab (G' := G.drawEager ds tab tT) s).st.1.avail a.1 (enc.idx a.1 a.2.1) =
        some (ι', xs, b) := by
      rw [Pkg.inst?_drawEager]
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hnd])
    refine Pkg.keyedOracle_map_confEraseVar tab G (G.drawEager ds tab tT) (G.drawEager ds tab tT)
      k _ s _ a hb hbE hi hiE rfl rfl rfl rfl ?_
    rw [DenSt.fixKey_mem_eq _ _ _ hk]
    erw [Pkg.drawEager_fixKey_mem k _ (confEraseVar tab (G' := G.drawEager ds tab tT) s).st.1 rfl]
    exact sim_erase_of_agree (ρ := ρ) [tab] ι' b (by simpa using hocc)
      ((Mem.agreeOn_erase_write_tab tab _ _ _).write _ _) rfl

/-- **The calls of the eager form read the table only at the slot of the call, while it is
unused** (the fact `hframe` of `Pkg.realizes_of_stateSlots`), from configurations with the table
erased. -/
theorem TabRead.frame (hok : G.eagerArrOk ds tab = true) (hm : TabRead ρ enc G ds tab tT ι X)
    (k : TKey S G.init) (s : CvConf ((G.drawEager ds tab tT).game ρ enc)) (a : CvCall I)
    (t t' : ι → X) (hs : confEraseVar tab (G' := G.drawEager ds tab tT) s = s)
    (hw : AvailMap.Wf s.st.1.avail)
    (ht : ∀ j, (if ((G.drawEager ds tab tT).game ρ enc).blocked s a then none
        else hm.slot a.1 a.2.1) = some j → hm.used s j = false → t j = t' j) :
    (((G.drawEager ds tab tT).keyedGame ρ enc).eraseStates
        (confEraseVar tab (G' := G.drawEager ds tab tT))).oracle
        (TKey.snoc k (tab, tT) (hm.tabV t)) s a =
      (((G.drawEager ds tab tT).keyedGame ρ enc).eraseStates
        (confEraseVar tab (G' := G.drawEager ds tab tT))).oracle
        (TKey.snoc k (tab, tT) (hm.tabV t')) s a := by
  have hst : s.st.1.started = false := (congrArg (fun c => c.st.1.started) hs).symm
  simp only [KeyedGame.eraseStates]
  cases hb : ((G.drawEager ds tab tT).game ρ enc).blocked s a with
  | true =>
    erw [Pkg.keyedOracle_blocked _ _ s a hb, Pkg.keyedOracle_blocked _ _ s a hb]
  | false =>
    have hav := Pkg.avail_of_unblocked ρ enc (G.drawEager ds tab tT) hb
    rw [Pkg.inst?_drawEager, Option.isSome_map] at hav
    obtain ⟨⟨ι', xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    have hiE : (G.drawEager ds tab tT).inst? ρ s.st.1.avail a.1 (enc.idx a.1 a.2.1) =
        some (ι', xs, Body.drawsToRead ds b) := by
      rw [Pkg.inst?_drawEager, hi]
      rfl
    obtain ⟨hocc, -, hxt, -⟩ := Pkg.eagerArrOk_inst hok hi
    have hu : s.used a.1 a.2.1 = false := by
      simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
      exact hb.1.1.2
    refine Pkg.keyedOracle_map_confEraseVar tab _ _ _ _ _ s s a hb hb hiE hiE rfl rfl rfl rfl ?_
    simp only [Pkg.drawEager_fixKey_mem _ _ _ hst]
    have hag := (Mem.agreeOn_write_write tab (s.st.1.mem.write [] (keyBinds G.init k.toList))
      ⟨tT, hm.tabV t⟩ ⟨tT, hm.tabV t'⟩).write ι'.vals ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))
    rcases Body.drawsToRead_cases ds b with hD | ⟨bs, y, t₀, kb, m, -, rfl, hD⟩
    · rw [hD]
      exact sim_erase_of_agree (ρ := ρ) [tab] ι' b (by simpa using hocc) hag rfl
    · rw [hD]
      obtain ⟨hbs, hkb⟩ := Body.occurs_find_sample hocc
      obtain ⟨j, hj, xv, -, hev⟩ := hm.draw _ hw a.1 a.2.1 ι' xs bs y t₀ kb m hi hD
      have htj := ht j (by simp [hb, hj]) (hm.used_false s a j hj hu)
      refine Body.sim_find_assign_eraseVar ρ tab y bs kb m ι' hbs hkb _ _ [] hag ?_
      have h₁ : ∀ e : ExpEnv S, Exp.evalList e [m] = [(Exp.evalList e [m]).headD S.dfltVal] :=
        fun e => by simp [Exp.evalList]
      refine (h₁ _).trans (Eq.trans ?_ (h₁ _).symm)
      rw [hev _ t (Mem.arr_write_write tab _ _ _ _ (not_mem_argBinds hxt _)),
        hev _ t' (Mem.arr_write_write tab _ _ _ _ (not_mem_argBinds hxt _)), htj]

/-- **The calls of the eager form do not read the erased part of a configuration** (the fact
`herase` of `Pkg.realizes_of_stateSlots`): from a configuration holding the draws of its key once
the first activation has run, and the table at no other index list than the empty one, a call and
the call from the configuration with the table erased have the same successors with the table
erased. -/
theorem Pkg.drawEager_erase (hok : G.eagerArrOk ds tab = true)
    (k : TKey S (G.drawEager ds tab tT).init) (s : CvConf ((G.drawEager ds tab tT).game ρ enc))
    (a : CvCall I)
    (hk : s.st.1.started = true →
      s.st.1.mem.write [] (keyBinds (G.drawEager ds tab tT).init k.toList) = s.st.1.mem)
    (htab : ∀ w, w ≠ [] → s.st.1.mem.arr tab w = none) :
    (((G.drawEager ds tab tT).keyedGame ρ enc).oracle k
        (confEraseVar tab (G' := G.drawEager ds tab tT) s) a).map
        (Prod.map id (confEraseVar tab (G' := G.drawEager ds tab tT))) =
      (((G.drawEager ds tab tT).keyedGame ρ enc).oracle k s a).map
        (Prod.map id (confEraseVar tab (G' := G.drawEager ds tab tT))) := by
  have hbE := Pkg.blocked_drawEager_erase enc hok s a
  cases hb : ((G.drawEager ds tab tT).game ρ enc).blocked s a with
  | true =>
    rw [hb] at hbE
    erw [Pkg.keyedOracle_blocked _ _ _ a hbE, Pkg.keyedOracle_blocked _ _ s a hb]
    simp only [PMF.pure_map, Prod.map, id]
    erw [confEraseVar_idem]
  | false =>
    rw [hb] at hbE
    obtain ⟨⟨ι', xs, b⟩, hi⟩ := Option.isSome_iff_exists.1
      (Pkg.avail_of_unblocked ρ enc (G.drawEager ds tab tT) hb)
    refine Pkg.keyedOracle_map_confEraseVar tab _ _ _ k k _ s a hbE hb hi hi rfl rfl rfl rfl ?_
    have hmem : ((confEraseVar tab (G' := G.drawEager ds tab tT) s).st.1.fixKey
        (G.drawEager ds tab tT).init k.toList).mem =
        (s.st.1.fixKey (G.drawEager ds tab tT).init k.toList).mem := by
      rw [DenSt.fixKey_mem_eq _ _ _ hk]
      change (s.st.1.mem.erase [tab]).write [] (keyBinds (G.drawEager ds tab tT).init k.toList) = _
      refine Mem.ext_arr ?_ (by simp [Mem.erase]) (by simp [Mem.erase])
      funext y
      by_cases hy : y = tab
      · subst hy
        refine Mem.write_arr_congr_off [] y _ _ _ ?_ fun w hw => ?_
        · rw [keyBinds_map_fst]
          simp [Pkg.drawEager, Pkg.withInit]
        · simp [Mem.erase, htab w hw]
      · exact Mem.write_arr_congr_at _ _ _ _ _
          (Mem.erase_arr_of_not_mem _ _ _ (by simpa using hy))
    rw [hmem]
    rfl

/-- The draws of the first activation of the eager form and the table are defined by no body and
no argument of an instance of the eager form. -/
theorem Pkg.drawEager_inst_init (hok : G.eagerArrOk ds tab = true) {av : AvailMap} {o : I.Orc}
    {ĩ : List ℕ} {ι' : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (h : (G.drawEager ds tab tT).inst? ρ av o ĩ = some (ι', xs, b)) :
    ∀ y ∈ (G.drawEager ds tab tT).init.map Prod.fst, y ∉ b.defs ∧ y ∉ xs.map Prod.fst := by
  rw [Pkg.inst?_drawEager, Option.map_eq_some_iff] at h
  obtain ⟨⟨ι₀, xs₀, b₀⟩, h₀, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨-, htd, hta, hinit⟩ := Pkg.eagerArrOk_inst hok h₀
  intro y hy
  rw [Body.defs_drawsToRead]
  simp only [Pkg.drawEager, Pkg.withInit, List.map_append, List.mem_append, List.map_cons,
    List.map_nil, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact hinit y hy
  · exact ⟨htd, hta⟩

/-- **The calls of the eager form keep its invariant**: the availability discipline, the draws of
the key in the memory once the first activation has run, and the table at no other index list
than the empty one. -/
theorem Pkg.drawEager_pres (hok : G.eagerArrOk ds tab = true)
    (k : TKey S (G.drawEager ds tab tT).init) (s : CvConf ((G.drawEager ds tab tT).game ρ enc))
    (a : CvCall I) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true →
      s.st.1.mem.write [] (keyBinds (G.drawEager ds tab tT).init k.toList) = s.st.1.mem)
    (htab : ∀ w, w ≠ [] → s.st.1.mem.arr tab w = none)
    (z : CvOut I × CvConf ((G.drawEager ds tab tT).game ρ enc))
    (hz : z ∈ (((G.drawEager ds tab tT).keyedGame ρ enc).oracle k s a).support) :
    AvailMap.Wf z.2.st.1.avail ∧
      (z.2.st.1.started = true →
        z.2.st.1.mem.write [] (keyBinds (G.drawEager ds tab tT).init k.toList) = z.2.st.1.mem) ∧
      ∀ w, w ≠ [] → z.2.st.1.mem.arr tab w = none := by
  refine ⟨Pkg.keyedOracle_wf _ k s a hw z hz, ?_⟩
  rcases Pkg.keyedOracle_arr_init _ k s a _ (fun ι' xs b h => Pkg.drawEager_inst_init hok h) z hz
    with h | ⟨-, harr⟩
  · rw [h]
    exact ⟨hk, htab⟩
  · have hF := DenSt.fixKey_mem_eq _ _ _ hk
    have htabm : tab ∈ (G.drawEager ds tab tT).init.map Prod.fst := by
      simp [Pkg.drawEager, Pkg.withInit]
    refine ⟨fun _ => Mem.write_keep_of_arr _ s.st.1.mem _ fun y hy => ?_, fun w hw => ?_⟩
    · rw [keyBinds_map_fst] at hy
      rw [harr y hy, hF]
    · rw [congrFun (harr tab htabm) w, hF, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw)]
      exact htab w hw

/-- **The calls of the game keep its invariant**: the availability discipline and the draws of
the key in the memory once the first activation has run. -/
theorem Pkg.drawLazy_pres (hok : G.eagerArrOk ds tab = true) (k : TKey S G.init)
    (s : CvConf (G.game ρ enc)) (a : CvCall I) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.write [] (keyBinds G.init k.toList) = s.st.1.mem)
    (z : CvOut I × CvConf (G.game ρ enc))
    (hz : z ∈ ((G.keyedGame ρ enc).oracle k s a).support) :
    AvailMap.Wf z.2.st.1.avail ∧
      (z.2.st.1.started = true →
        z.2.st.1.mem.write [] (keyBinds G.init k.toList) = z.2.st.1.mem) := by
  refine ⟨Pkg.keyedOracle_wf _ k s a hw z hz, ?_⟩
  rcases Pkg.keyedOracle_arr_init _ k s a _
      (fun ι' xs b h => (Pkg.eagerArrOk_inst hok h).2.2.2) z hz with h | ⟨-, harr⟩
  · rw [h]
    exact hk
  · have hF := DenSt.fixKey_mem_eq _ _ _ hk
    refine fun _ => Mem.write_keep_of_arr _ s.st.1.mem _ fun y hy => ?_
    rw [keyBinds_map_fst] at hy
    rw [harr y hy, hF]

end Calls

/-! ## The lazy game and its eager form -/

section Realize

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Replicated draws as reads of a table drawn in the first activation.** Let the table `tab`
be fresh in `G` (`Pkg.eagerArrOk`), and let its reads by the draws `ds` be described by `TabRead`:
a uniform function of the slots `ι`, a slot per drawing instance, distinct for distinct
instances, at which the term of the draw reads the value drawn. Then `G` and its eager form
(`Pkg.drawEager`: the bodies in eager form, the table drawn last in the first activation) realize
one another with bound `0`. The proof is `Pkg.realizes_of_stateSlots` with the states of the eager
form compared with the table erased (`confEraseVar`) and the slot of an answered call the slot of
its instance. -/
theorem Pkg.realizes_drawsToRead (G : Game S I) (ds : List (Var × Exp S)) (tab : Var) (tT : S.Ty)
    {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (hok : G.eagerArrOk ds tab = true) (hm : TabRead ρ enc G ds tab tT ι X) :
    Realizes (G.game ρ enc).sys ((G.drawEager ds tab tT).game ρ enc).sys (fun _ _ => 0) ∧
      Realizes ((G.drawEager ds tab tT).game ρ enc).sys (G.game ρ enc).sys (fun _ _ => 0) := by
  refine Pkg.realizes_of_stateSlots ρ enc G (G.drawEager ds tab tT) (ι := ι) (X := X)
    (fun k t => TKey.snoc k (tab, tT) (hm.tabV t)) ?_ (confEraseVar tab)
    (fun k c => AvailMap.Wf c.st.1.avail ∧
      (c.st.1.started = true →
        c.st.1.mem.write [] (keyBinds (G.drawEager ds tab tT).init k.toList) = c.st.1.mem) ∧
      ∀ w, w ≠ [] → c.st.1.mem.arr tab w = none)
    ?_ ?_ ?_
    (fun c a => if ((G.drawEager ds tab tT).game ρ enc).blocked c a then none
      else hm.slot a.1 a.2.1)
    (fun c j => hm.used c j)
    (fun _ c => confEraseVar tab (G' := G.drawEager ds tab tT) c = c ∧ AvailMap.Wf c.st.1.avail)
    (none, []) ?_ ?_ ?_ ?_ ?_
    (fun _ c => confEraseVar tab c)
    (fun k c => AvailMap.Wf c.st.1.avail ∧
      (c.st.1.started = true → c.st.1.mem.write [] (keyBinds G.init k.toList) = c.st.1.mem))
    ?_ ?_ ?_ ?_ ?_ ?_
  · change tkeyDist (G.init ++ [(tab, tT)]) = _
    rw [tkeyDist_snoc]
    congr 1
    funext k
    rw [hm.dist_tab, PMF.map_comp]
    rfl
  · exact fun _ => ⟨AvailMap.wf_initSt _, fun h => absurd h Bool.false_ne_true, fun _ _ => rfl⟩
  · intro k s a hs z hz
    exact Pkg.drawEager_pres hok k s a hs.1 hs.2.1 hs.2.2 z hz
  · intro k s a hs
    exact Pkg.drawEager_erase hok k s a hs.2.1 hs.2.2
  · exact fun _ => ⟨confEraseVar_idem tab _, AvailMap.wf_initSt (G.drawEager ds tab tT)⟩
  · intro _ t s a hs z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨confEraseVar_idem tab _, Pkg.keyedOracle_wf _ _ s a hs.2 y hy⟩
  · exact fun k s a t t' hs ht => TabRead.frame hok hm k s a t t' hs.1 hs.2 ht
  · intro _ t s a hs z hz j
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    rcases Pkg.keyedOracle_support _ _ s a y hy with ⟨hb, rfl⟩ | ⟨hb, ι', xs, b, r, -, -, rfl⟩
    · simp only [hb, ↓reduceIte, reduceCtorEq, decide_false, Bool.or_false]
      rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact hm.used_update s _ a rfl j
  · intro j
    simp [TabRead.used, confEraseVar, CvGame.sys]
  · exact fun _ => ⟨AvailMap.wf_initSt _, fun h => absurd h Bool.false_ne_true⟩
  · exact fun k s a hs z hz => Pkg.drawLazy_pres hok k s a hs.1 hs.2 z hz
  · exact fun _ s hs => ⟨confEraseVar_idem tab s, hs.1⟩
  · exact fun _ => rfl
  · intro k s a j t hs hsl hu
    cases hb : ((G.drawEager ds tab tT).game ρ enc).blocked
        (confEraseVar tab (G' := G.drawEager ds tab tT) s) a with
    | true => simp [hb] at hsl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl
      exact TabRead.lazy hok hm k s a j t hs.1 hs.2 hb hsl
  · exact fun k s a t hs hsl => TabRead.same hok hm k s a t hs.1 hs.2 hsl

/-- **A replicated draw as a read of a table drawn in the first activation**: the form of
`Pkg.realizes_drawsToRead` for one draw `x` read by `m`. -/
theorem Pkg.realizes_drawToRead (G : Game S I) (x tab : Var) (tT : S.Ty) (m : Exp S)
    {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (hok : G.eagerArrOk [(x, m)] tab = true) (hm : TabRead ρ enc G [(x, m)] tab tT ι X) :
    Realizes (G.game ρ enc).sys
      (((G.mapBody (Body.drawToRead x m)).withInit (G.init ++ [(tab, tT)])).game ρ enc).sys
      fun _ _ => 0 := by
  have h := (Pkg.realizes_drawsToRead ρ enc G [(x, m)] tab tT hok hm).1
  rwa [Pkg.drawEager, Body.drawsToRead_singleton] at h

end Realize

end CatCrypt.GameLang

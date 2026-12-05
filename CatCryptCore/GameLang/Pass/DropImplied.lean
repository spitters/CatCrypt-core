/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.GameOfOver
public import CatCryptCore.GameLang.Pass.RemoveAssignArg

/-!
# Dropping implied requirements of a `find` along the path of a body

A branch of a `find` requiring `x[ix]` and `z[ix]` loses the requirement of `x[ix]` when `z` is
defined only where `x` is (`Pkg.evOk`) at the memory in which the `find` runs. `dropT`
(`Pass/RemoveAssignArg.lean`) takes for `z` the variables the body writes nowhere. `Body.dropF`
follows the path instead: it carries the list `L` of the variables of `Z` not written at the
current indices since the start of the call, or written after `x` was, and the flag `xw` of a
write of `x` at the current indices, and drops at each `find` with the list at that point.

The invariant of a call at the indices `ĩ` is `XImpL x Z L ĩ`: a defined `z[w]` for `z` in `Z` has
`x[w]` defined, except at `w = ĩ` for `z` outside `L`. It gives `XImp x L`, the hypothesis of
`FindBr.holds_dropX`, and a write at `ĩ` keeps it with the list updated by `pendL` or `pendLs`.
Between the calls `XImp x Z` holds by `Pkg.xImp_step_over`. The simulation is stated against an
oracle for the imports, and the game form follows by `Pkg.realizes_game_of_over`.

The pass `dropImplied x` is total and independent of `removeAssignArg`, so it applies after
`removeAssignArg x (some c)` as after any other pass.

## Main definitions

* `pendL`, `pendLs` — the list and the flag after a write of one variable, of several.
* `Body.dropF`, `Branches.dropF`, `dropTF` — the bodies with the requirements dropped.
* `XImpL` — the invariant of a call.
* `dropImplied`, `PassCert.dropImplied`, `Step.dropImplied` — the pass, certificate and step.

## Main results

* `XImpL.write_one`, `XImpL.write_many` — the invariant along a write.
* `Body.simOver_dropF`, `Branches.simOver_dropF` — simulation of a body against an oracle.
* `Pkg.simOver_callProg_dropF` — simulation of the call programs.
* `Pkg.realizes_sysOver_dropF` — realization by the bodies under `dropTF` over imports.
* `dropImplied_sound_over`, `dropImplied_sound` — soundness of `dropImplied` over imports, at
  distance `0`, and on games.
* `Body.dropF_mapSig`, `dropImplied_mapSig`, `Step.mapsTo_dropImplied`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The list of usable variables along a path -/

/-- The list and the flag after a write of `y` at the current indices: after a write of `x` every
variable of `Z` is usable; a write of `y` before `x` removes `y`. -/
def pendL (x : Var) (Z L : List Var) (xw : Bool) (y : Var) : List Var × Bool :=
  if y = x then (Z, true) else (if xw then L else L.filter (· != y), xw)

/-- The list after a write of the variables `ys` at the current indices: before a write of `x`
the variables of `ys` are removed. -/
def pendLs (L : List Var) (xw : Bool) (ys : List Var) : List Var :=
  if xw then L else L.filter fun z => !ys.contains z

mutual

/-- A body with, in each branch of a `find`, the required arrays `x[ix]` dropped for which an
array of the list at that point is required at the same index terms. -/
def Body.dropF (x : Var) (Z : List Var) : List Var → Bool → Body S Imp → Body S Imp
  | _, _, .ret ms n => .ret ms n
  | _, _, .yield => .yield
  | _, _, .abort e => .abort e
  | L, xw, .sample y t k => .sample y t (k.dropF x Z (pendL x Z L xw y).1 (pendL x Z L xw y).2)
  | L, xw, .assign y m k => .assign y m (k.dropF x Z (pendL x Z L xw y).1 (pendL x Z L xw y).2)
  | L, xw, .letPat p m k₁ k₂ =>
    .letPat p m (k₁.dropF x Z (pendLs L xw p.vars) xw) (k₂.dropF x Z L xw)
  | L, xw, .setCell c m k => .setCell c m (k.dropF x Z L xw)
  | L, xw, .ite c k₁ k₂ => .ite c (k₁.dropF x Z L xw) (k₂.dropF x Z L xw)
  | L, xw, .find bs k => .find (Branches.dropF x Z L xw bs) (k.dropF x Z L xw)
  | L, xw, .event e ms k => .event e ms (k.dropF x Z L xw)
  | L, xw, .insert t ms k => .insert t ms (k.dropF x Z L xw)
  | L, xw, .get t ps c k₁ k₂ =>
    .get t ps c (k₁.dropF x Z (pendLs L xw (Pat.varsList ps)) xw) (k₂.dropF x Z L xw)
  | L, xw, .call xs q ms k => .call xs q ms (k.dropF x Z (pendLs L xw xs) xw)
  | L, xw, .hybrid i n b₁ b₀ => .hybrid i n (b₁.dropF x Z L xw) (b₀.dropF x Z L xw)

/-- `Body.dropF` in the branches of a `find`: the condition of a branch runs after the write of
its index variables. -/
def Branches.dropF (x : Var) (Z : List Var) (L : List Var) (xw : Bool) :
    Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest =>
    .cons us (dropXDefd x (pendLs L xw (us.map Prod.fst)) defd) c
      (k.dropF x Z (pendLs L xw (us.map Prod.fst)) xw) (Branches.dropF x Z L xw rest)

end

/-- `Branches.dropF` maps the required arrays of each branch condition by `dropXDefd` at the list
after the write of its index variables. -/
theorem Branches.query_dropF (x : Var) (Z L : List Var) (xw : Bool) :
    ∀ bs : Branches S Imp, (Branches.dropF x Z L xw bs).query =
      bs.query.map fun br => (br.1, dropXDefd x (pendLs L xw (br.1.map Prod.fst)) br.2.1, br.2.2)
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.dropF, Branches.query, Branches.query, Branches.query_dropF x Z L xw rest]
    rfl

/-- `Branches.dropF` keeps the index variables of the branches. -/
theorem Branches.vars_dropF (x : Var) (Z L : List Var) (xw : Bool) (bs : Branches S Imp)
    (j : ℕ) : (Branches.dropF x Z L xw bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_dropF, List.getElem?_map]
  cases bs.query[j]? <;> rfl

/-- The body with the required arrays `x[ix]` dropped that an array of `Z` implies at the point
of the `find`, from the start of a call. -/
def dropTF (x : Var) (Z : List Var) (b : Body S Imp) : Body S Imp :=
  b.dropF x Z Z false

/-- The invariant of a call at the indices `ĩ`: a defined `z[w]` for `z` in `Z` has `x[w]`
defined, except at `ĩ` for `z` outside `L`. -/
def XImpL (x : Var) (Z L : List Var) (ĩ : List ℕ) (m : Mem S) : Prop :=
  ∀ z ∈ Z, ∀ w, (m.arr z w).isSome = true → (m.arr x w).isSome = true ∨ (w = ĩ ∧ z ∉ L)

section XImpL

variable {x : Var} {Z L : List Var} {ĩ : List ℕ}

/-- The invariant gives `XImp` for the list. -/
theorem XImpL.xImp {m : Mem S} (h : XImpL x Z L ĩ m) (hL : ∀ z ∈ L, z ∈ Z) : XImp x L m := by
  grind [XImpL, XImp]

/-- `XImp` gives the invariant at the start of a call. -/
theorem XImp.xImpL {m : Mem S} (h : XImp x Z m) : XImpL x Z Z ĩ m :=
  fun z hz w hw => Or.inl (h z hz w hw)

/-- A write at `ĩ` keeps the invariant with a list `L'` each of whose variables in `Z` has `x`
defined at `ĩ` after the write, or lies in `L` and is not written. -/
theorem XImpL.write {m : Mem S} (h : XImpL x Z L ĩ m) (bs : List (Var × Val S)) {L' : List Var}
    (hL' : ∀ z ∈ Z, z ∈ L' →
      ((m.write ĩ bs).arr x ĩ).isSome = true ∨ (z ∈ L ∧ z ∉ bs.map Prod.fst)) :
    XImpL x Z L' ĩ (m.write ĩ bs) := by
  intro z hz w hw
  by_cases hwi : w = ĩ
  · subst hwi
    by_cases hzL : z ∈ L'
    · rcases hL' z hz hzL with hx | ⟨hzL0, hzb⟩
      · exact Or.inl hx
      · rw [Mem.write_arr_eq_of_not_mem _ z bs m hzb] at hw
        rcases h z hz w hw with hx | ⟨-, hn⟩
        · exact Or.inl (Mem.write_isSome _ _ _ _ _ hx)
        · exact absurd hzL0 hn
    · exact Or.inr ⟨rfl, hzL⟩
  · rw [Mem.write_arr_of_ne z ĩ w hwi] at hw
    rcases h z hz w hw with hx | ⟨hn, -⟩
    · exact Or.inl (by rw [Mem.write_arr_of_ne x ĩ w hwi]; exact hx)
    · exact absurd hn hwi

/-- A write of one variable at `ĩ` keeps the invariant with `pendL`. -/
theorem XImpL.write_one {m : Mem S} {xw : Bool} (h : XImpL x Z L ĩ m)
    (hx : xw = true → (m.arr x ĩ).isSome = true) (y : Var) (v : Val S) :
    XImpL x Z (pendL x Z L xw y).1 ĩ (m.write ĩ [(y, v)]) ∧
      ((pendL x Z L xw y).2 = true → ((m.write ĩ [(y, v)]).arr x ĩ).isSome = true) := by
  unfold pendL
  by_cases hyx : y = x
  · subst hyx
    have hd : ((m.write ĩ [(y, v)]).arr y ĩ).isSome = true :=
      Mem.write_isSome_of_mem _ _ _ _ (by simp)
    simp only [↓reduceIte]
    exact ⟨h.write _ fun _ _ _ => Or.inl hd, fun _ => hd⟩
  · simp only [hyx, ↓reduceIte]
    refine ⟨h.write _ fun z _ hzL => ?_, fun hw => Mem.write_isSome _ _ _ _ _ (hx hw)⟩
    cases xw
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hzL
      exact Or.inr ⟨hzL.1, by simpa using hzL.2⟩
    · exact Or.inl (Mem.write_isSome _ _ _ _ _ (hx rfl))

/-- A write of variables among `ys` at `ĩ` keeps the invariant with `pendLs`. -/
theorem XImpL.write_many {m : Mem S} {xw : Bool} (h : XImpL x Z L ĩ m)
    (hx : xw = true → (m.arr x ĩ).isSome = true) (bs : List (Var × Val S)) (ys : List Var)
    (hb : ∀ b ∈ bs, b.1 ∈ ys) :
    XImpL x Z (pendLs L xw ys) ĩ (m.write ĩ bs) ∧
      (xw = true → ((m.write ĩ bs).arr x ĩ).isSome = true) := by
  refine ⟨h.write _ fun z _ hzL => ?_, fun hw => Mem.write_isSome _ _ _ _ _ (hx hw)⟩
  unfold pendLs at hzL
  cases xw
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hzL
    refine Or.inr ⟨hzL.1, fun hm => ?_⟩
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    grind
  · exact Or.inl (Mem.write_isSome _ _ _ _ _ (hx rfl))

/-- The list after `pendLs` is within the list before. -/
theorem pendLs_sub (xw : Bool) (ys : List Var) : ∀ z ∈ pendLs L xw ys, z ∈ L := by
  grind [pendLs]

/-- The list after `pendL` is within `Z` when the list before is. -/
theorem pendL_sub (hL : ∀ z ∈ L, z ∈ Z) (xw : Bool) (y : Var) :
    ∀ z ∈ (pendL x Z L xw y).1, z ∈ Z := by
  grind [pendL]

end XImpL

section SimDropFOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {x : Var} {Z : List Var}
  (ι : IdxEnv)

mutual

/-- **Simulation of `Body.dropF` against an oracle**: a body and its image run alike from a memory
of the invariant `XImpL` at the list and the flag of the path, against every oracle for the
imports. -/
theorem Body.simOver_dropF (hZ : x ∉ Z) :
    ∀ (b : Body S Imp) (L : List Var) (xw : Bool) (s : HSt S), (∀ z ∈ L, z ∈ Z) →
      XImpL x Z L ι.vals s.1 → (xw = true → (s.1.arr x ι.vals).isSome = true) →
      SimOver ρ O id id (b.lower ρ ι) ((b.dropF x Z L xw).lower ρ ι) s s
  | .ret _ _, _, _, _, _, _, _ => simOver_read rfl (simOver_pure _ rfl rfl)
  | .yield, _, _, _, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, _, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample y _ k, L, xw, s, hL, h, hx => simOver_sample fun _ _ => simOver_write
      (Body.simOver_dropF hZ k _ _ _ (pendL_sub hL xw y) (h.write_one hx y _).1
        (h.write_one hx y _).2)
  | .assign y _ k, L, xw, s, hL, h, hx => simOver_read rfl (simOver_write
      (Body.simOver_dropF hZ k _ _ _ (pendL_sub hL xw y) (h.write_one hx y _).1
        (h.write_one hx y _).2))
  | .letPat p _ k₁ k₂, L, xw, s, hL, h, hx => by
    refine simOver_read rfl (simOver_matchPat rfl ?_)
    split
    · rename_i bs hbs
      have hv := Pat.matchIn_vars _ p _ bs hbs
      have hb : ∀ b ∈ bs, b.1 ∈ p.vars := fun b hb => hv ▸ List.mem_map_of_mem hb
      exact simOver_write (Body.simOver_dropF hZ k₁ _ _ _
        (fun z hz => hL z (pendLs_sub xw _ z hz))
        (h.write_many hx bs _ hb).1 (h.write_many hx bs _ hb).2)
    · exact Body.simOver_dropF hZ k₂ L xw s hL h hx
  | .setCell _ _ k, L, xw, s, hL, h, hx =>
    simOver_read rfl (simOver_setCell (Body.simOver_dropF hZ k L xw _ hL h hx))
  | .ite _ k₁ k₂, L, xw, s, hL, h, hx => by
    refine simOver_read rfl ?_
    split
    · exact Body.simOver_dropF hZ k₁ L xw s hL h hx
    · exact Body.simOver_dropF hZ k₂ L xw s hL h hx
  | .find bs k, L, xw, s, hL, h, hx => by
    refine simOver_find ?_ fun r _ => ?_
    · refine FindQ.dist_congr_holds ρ _ _ _ _ ι
        (by rw [Branches.query_dropF, List.map_map]; rfl) fun j br br' h₁ h₂ vs => ?_
      rw [Branches.query_dropF, List.getElem?_map, h₂, Option.map_some, Option.some.injEq] at h₁
      subst h₁
      have hb : ∀ b ∈ findBind (S := S) br'.1 vs, b.1 ∈ br'.1.map Prod.fst := fun b hb => by
        obtain ⟨u, hu, e⟩ := mem_findBind hb
        exact e ▸ List.mem_map_of_mem hu
      have hsub : ∀ z ∈ pendLs L xw (br'.1.map Prod.fst), z ∈ Z :=
        fun z hz => hL z (pendLs_sub xw _ z hz)
      exact FindBr.holds_dropX (fun hm => hZ (hsub x hm)) ι br'.1 br'.2.1 br'.2.2 vs
        ((h.write_many hx _ _ hb).1.xImp hsub)
    · cases r with
      | none => exact Body.simOver_dropF hZ k L xw s hL h hx
      | some jv =>
        dsimp only
        rw [Branches.vars_dropF]
        have hb : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2,
            b.1 ∈ (bs.vars jv.1).map Prod.fst := fun b hb => by
          obtain ⟨u, hu, e⟩ := mem_findBind hb
          exact e ▸ List.mem_map_of_mem hu
        exact simOver_write (Branches.simOver_dropF hZ bs jv.1 L xw _ hL
          (h.write_many hx _ _ hb).1 (h.write_many hx _ _ hb).2)
  | .event _ _ k, L, xw, s, hL, h, hx =>
    simOver_read rfl (simOver_event (Body.simOver_dropF hZ k L xw _ hL h hx))
  | .insert _ _ k, L, xw, s, hL, h, hx =>
    simOver_read rfl (simOver_insert (Body.simOver_dropF hZ k L xw _ hL h hx))
  | .get t ps c k₁ k₂, L, xw, s, hL, h, hx => by
    refine simOver_get rfl fun r hr => ?_
    cases r with
    | none => exact Body.simOver_dropF hZ k₂ L xw s hL h hx
    | some bs =>
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support s.1 ι t ps c bs hr
      have hv := Pat.matchList_vars _ ps ent bs hm
      have hb : ∀ b ∈ bs, b.1 ∈ Pat.varsList ps := fun b hb => hv ▸ List.mem_map_of_mem hb
      exact simOver_write (Body.simOver_dropF hZ k₁ _ _ _
        (fun z hz => hL z (pendLs_sub xw _ z hz))
        (h.write_many hx bs _ hb).1 (h.write_many hx bs _ hb).2)
  | .call xs q _ k, L, xw, s, hL, h, hx =>
    simOver_read rfl (simOver_call fun a => simOver_write (by
      have hb : ∀ b ∈ xs.zip (Imp.answer q a), b.1 ∈ xs := fun b hb => (List.of_mem_zip hb).1
      exact Body.simOver_dropF hZ k _ _ _ (fun z hz => hL z (pendLs_sub xw _ z hz))
        (h.write_many hx _ _ hb).1 (h.write_many hx _ _ hb).2))
  | .hybrid i n b₁ b₀, L, xw, s, hL, h, hx => by
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.simOver_dropF hZ b₁ L xw s hL h hx
    · exact Body.simOver_dropF hZ b₀ L xw s hL h hx

/-- **Simulation of `Branches.dropF` against an oracle**, from a memory of the invariant at the
list after the write of the index variables of the branch. -/
theorem Branches.simOver_dropF (hZ : x ∉ Z) :
    ∀ (bs : Branches S Imp) (j : ℕ) (L : List Var) (xw : Bool) (s : HSt S),
      (∀ z ∈ L, z ∈ Z) →
      XImpL x Z (pendLs L xw ((bs.vars j).map Prod.fst)) ι.vals s.1 →
      (xw = true → (s.1.arr x ι.vals).isSome = true) →
      SimOver ρ O id id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.dropF x Z L xw bs) j) s s
  | .nil, _, _, _, _, _, _, _ => simOver_pure _ rfl rfl
  | .cons _ _ _ k _, 0, _, xw, s, hL, h, hx =>
    Body.simOver_dropF hZ k _ xw s (fun z hz => hL z (pendLs_sub xw _ z hz)) h hx
  | .cons _ _ _ _ rest, j + 1, L, xw, s, hL, h, hx =>
    Branches.simOver_dropF hZ rest j L xw s hL h hx

end

end SimDropFOver

section RealizesOver

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) {x : Var}

/-- The call programs of a package and of its bodies under `dropTF` are simulated against an
oracle from a memory of `XImp`, at an available instance. -/
theorem Pkg.simOver_callProg_dropF {P : Pkg S Imp I} {τ : Type}
    (O : τ → Imp.Q → PMF (Imp.A × τ)) {Z : List Var} (hZ : ∀ z ∈ Z, P.evOk x z = true)
    {ι : IdxEnv} {o : I.Orc} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ P.declCurs) (started : Bool) (vs : List (Val S))
    (m1 : Mem S) (hH : XImp x Z m1) :
    SimOver ρ O id id (P.callProg ρ started ι xs vs b)
      (P.callProg ρ started ι xs vs (dropTF x Z b)) (m1, []) (m1, []) := by
  have hspec := fun z hz => Pkg.evOk_spec (hZ z hz)
  have hxZ : x ∉ Z := fun h => (hspec x h).1 rfl
  have inner : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))), XImp x Z ML →
      SimOver ρ O id id
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
          (dropTF x Z b).lower ρ ι) (ML, e) (ML, e) := by
    intro ML e hL
    exact simOver_write (Body.simOver_dropF ρ O ι hxZ b Z false _ (fun _ hz => hz)
      (hL.write _ _ fun bv hbv hbz =>
        (hspec bv.1 hbz).2.2 _ hdc |>.1 (List.of_mem_zip hbv).1).xImpL
      (fun h => by cases h))
  unfold Pkg.callProg
  cases started
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Pkg.initProg
    exact simOver_initFold (P.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
      (Rel := fun ML MR => ML = MR ∧ XImp x Z ML)
      (fun ML MR y v hy hr => ⟨by rw [hr.1], hr.2.write _ _ fun bv hbv hbz => by
        simp only [List.mem_singleton] at hbv
        subst hbv
        exact (hspec _ hbz).2.1 hy⟩)
      (fun ML MR e hr _ => by rw [← hr.1]; exact inner ML e hr.2)
      P.init m1 m1 [] (fun xt hxt => List.mem_map_of_mem hxt) ⟨rfl, hH⟩
      (Prog.safe_true (memH ρ) _ _)
  · exact inner m1 [] hH

/-- **Realization with the implied required arrays dropped along the paths, over imports.** In a
well-formed package with sized arguments and prefix-free indices, for arrays `Z` each defined only
where `x` is (`Pkg.evOk`), the package and the package whose `find`s omit the required `x[ix]`
where they require an array of the list at that point at `ix` realize each other at distance `0`
over every keyed game `K` of the imports. -/
theorem Pkg.realizes_sysOver_dropF {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) {Z : List Var}
    (hZ : ∀ z ∈ Z, P.evOk x z = true) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody (dropTF x Z)).sysOver ρ enc K) fun _ _ => 0 := by
  refine P.realizes_sysOver_mapBody_conf ρ enc K (dropTF x Z) id
    (fun s m => P.SeedInv enc s m ∧ XImp x Z m) ⟨P.seedInv_init enc, fun z _ w hw => ?_⟩ rfl
    (fun _ _ _ _ _ _ => rfl)
    (fun k s m σ a hc hsu z hz =>
      ⟨(Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hc.1 hsu hz).1,
        Pkg.xImp_step_over ρ enc K hP hImp henc hpf hZ k σ a hc.1 hc.2 hsu hz⟩)
    fun k s m a ι xs b hc hsu hi => ?_
  · rw [(P.seedInv_init enc).unstarted rfl] at hw
    cases hw
  · exact Pkg.simOver_callProg_dropF ρ (K.oracle k) hZ (Pkg.inst?_declCurs ρ hc.1.den hi) _ _ _
      hc.2

end RealizesOver

/-! ## The pass -/

/-- The variables required with `x` at the same index terms by a `find` of the package and defined
only where `x` is. -/
def Pkg.implW (x : Var) (P : Pkg S Imp I) : List Var :=
  (P.declCurs.flatMap fun dc => dc.1.2.2.xWits x).filter fun z => P.evOk x z

/-- **The pass `dropImplied x`**: every branch of a `find` requiring `x[ix]` and `z[ix]`, for `z`
defined only where `x` is and usable at the point of the `find`, loses the requirement of
`x[ix]`. -/
def dropImplied (x : Var) (P : Pkg S Imp I) : Pkg S Imp I :=
  P.mapBody (dropTF x (P.implW x))

/-- **Soundness of `dropImplied` over imports.** A well-formed package with sized arguments and
prefix-free indices whose imported operations answer with as many values as their result types,
and the package `dropImplied x` returns, realize each other at distance `0` over every keyed game
`K` of the imports. -/
theorem dropImplied_sound_over (ρ : ParamVal) (enc : ExportEnc S I)
    (K : KeyedGame Imp.Q Imp.A) (x : Var) {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) :
    Realizes (P.sysOver ρ enc K) ((dropImplied x P).sysOver ρ enc K) fun _ _ => 0 :=
  Pkg.realizes_sysOver_dropF ρ enc K hP hImp henc hpf fun _ hz => (List.mem_filter.1 hz).2

/-- **Soundness of `dropImplied`** at bound `0`, from `dropImplied_sound_over` over the empty
imports. -/
theorem dropImplied_sound (ρ : ParamVal) (enc : ExportEnc S I) (x : Var) {G : Game S I}
    (hG : G.WF) (henc : enc.ArgsSized G) (hpf : enc.IdxPrefixFree) :
    Realizes (G.game ρ enc).sys ((dropImplied x G).game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_game_of_over ρ enc
    (dropImplied_sound_over ρ enc emptyImpKeyed x hG ImpSig.wellSized_empty henc hpf)

/-- The certified pass of `dropImplied x`: hypothesis the sized encoded arguments and the
prefix-free indices, bound `0`. -/
def PassCert.dropImplied (x : Var) : PassCert S I where
  pass G := some (GameLang.dropImplied x G)
  Hyp _ enc G := enc.ArgsSized G ∧ enc.IdxPrefixFree
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ hG hH hs := by
    cases hs
    exact dropImplied_sound ρ enc x hG hH.1 hH.2

/-- **The step `dropImplied x`.** -/
def Step.dropImplied {Sd : Exp S → Exp S → PathFacts S → Prop} (x : Var) : Step S I Sd :=
  .cert (.dropImplied x)

/-! ## Along a signature map -/

section Maps

variable {S' : CvSig} (m : CvSig.Map S S') {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

mutual

/-- `Body.dropF` along a signature map. -/
theorem Body.dropF_mapSig (x : Var) (Z : List Var) :
    ∀ (L : List Var) (xw : Bool) (b : Body S Imp),
      (b.mapSig m mi).dropF x Z L xw = (b.dropF x Z L xw).mapSig m mi
  | _, _, .ret _ _ | _, _, .yield | _, _, .abort _ => rfl
  | L, xw, .sample y _ k | L, xw, .assign y _ k => by
    simp only [Body.mapSig, Body.dropF, Body.dropF_mapSig x Z _ _ k]
  | L, xw, .setCell _ _ k | L, xw, .event _ _ k | L, xw, .insert _ _ k => by
    simp only [Body.mapSig, Body.dropF, Body.dropF_mapSig x Z L xw k]
  | L, xw, .call ys _ _ k => by
    simp only [Body.mapSig, Body.dropF, Body.dropF_mapSig x Z _ xw k]
  | L, xw, .letPat p _ k₁ k₂ => by
    simp only [Body.mapSig, Body.dropF, Pat.vars_mapSig, Body.dropF_mapSig x Z _ xw k₁,
      Body.dropF_mapSig x Z L xw k₂]
  | L, xw, .get _ ps _ k₁ k₂ => by
    simp only [Body.mapSig, Body.dropF, Pat.varsList_mapSig, Body.dropF_mapSig x Z _ xw k₁,
      Body.dropF_mapSig x Z L xw k₂]
  | L, xw, .ite _ k₁ k₂ | L, xw, .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.dropF, Body.dropF_mapSig x Z L xw k₁,
      Body.dropF_mapSig x Z L xw k₂]
  | L, xw, .find bs k => by
    simp only [Body.mapSig, Body.dropF, Branches.dropF_mapSig x Z L xw bs,
      Body.dropF_mapSig x Z L xw k]

/-- `Branches.dropF` along a signature map. -/
theorem Branches.dropF_mapSig (x : Var) (Z : List Var) :
    ∀ (L : List Var) (xw : Bool) (bs : Branches S Imp),
      Branches.dropF x Z L xw (bs.mapSig m mi) = (Branches.dropF x Z L xw bs).mapSig m mi
  | _, _, .nil => rfl
  | L, xw, .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.dropF, dropXDefd_mapSig, Body.dropF_mapSig x Z _ xw k,
      Branches.dropF_mapSig x Z L xw rest]

end

/-- `dropTF` along a signature map. -/
theorem dropTF_mapSig (x : Var) (Z : List Var) (b : Body S Imp) :
    dropTF x Z (b.mapSig m mi) = (dropTF x Z b).mapSig m mi :=
  Body.dropF_mapSig m mi x Z Z false b

variable {I' : CvIface} (mo : I.Orc → I'.Orc)

/-- `Pkg.implW` along a signature map. -/
theorem Pkg.implW_mapSig (x : Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).implW x = P.implW x := by
  simp only [Pkg.implW, Pkg.evOk_mapSig, Pkg.declCurs_mapSig, List.flatMap_map, mapDecl,
    Body.xWits_mapSig]

/-- `dropImplied` along a signature map. -/
theorem dropImplied_mapSig (x : Var) (P : Pkg S Imp I) :
    dropImplied x (P.mapSig m mi mo) = (dropImplied x P).mapSig m mi mo := by
  unfold dropImplied
  rw [Pkg.implW_mapSig, Pkg.mapBody_mapSig m mi mo _ _ (dropTF_mapSig m mi x _)]

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- `dropImplied` as a step along a signature map. -/
theorem Step.mapsTo_dropImplied (x : Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.dropImplied x) (.dropImplied x) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : some (GameLang.dropImplied x G) = some G' := h
    change some (GameLang.dropImplied x _) = _
    rw [dropImplied_mapSig m _ mo, ← Option.some.inj h']

end Maps

end CatCrypt.GameLang

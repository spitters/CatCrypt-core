/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.GameLang.Pass.LinkOver

/-!
# `moveDownF`: an assignment moved below a `find`, an assignment, a test or a `let`

CryptoVerif's `move` of an assignment `x <- M` of a variable of `xs`: the assignment is moved down
its body (`Body.pushAssign`) below a following assignment `y <- M'` (with `y ≠ x`, `M'` not reading
`x` and `M` not reading `y`), into both branches of a following test or pattern match that does
not read `x` (the variables the pattern binds are not `x` and not read by `M`), and into every
branch and the else body of a following `find` whose branch conditions and required arrays do not
read `x` and whose index variables are not `x` and not read by `M` (`Branches.mvFOk`). The pass
applies the move at every assignment of a variable of `xs`, bottom-up (`Body.mvF`, a `Body.rw`);
the copies that nothing reads are removed by `dropDead`.

The moved body has the runs of the body against every oracle (`Body.leqOver_pushAssign`): an
exchange of two assignments is `Body.leqOver_swap_aa`, and in a branch of a `find` the write of the
index variables and that of `x` commute (`Mem.write_comm`), the value of `M` being the same before
and after the index variables are written. So the pass is sound over every keyed game of the
imports (`moveDownF_sound_over`), in the link of packages with the package imported
(`moveDownF_sound_link_right`) or importing (`moveDownF_sound_link`), and on games
(`moveDownF_sound`), with bound `0` and no hypothesis.

## Main definitions

* `Branches.mvFOk`, `Body.pushAssign`, `Body.mvFNode`, `Body.mvF`, `moveDownF` — the pass.
* `PassCert.moveDownF`, `Step.moveDownF` — the certified pass and the step of the checker.

## Main results

* `Body.leqOver_pushAssign`, `Body.leqOver_mvF` — the moved bodies keep the runs.
* `moveDownF_sound`, `moveDownF_sound_over`, `moveDownF_sound_link_right`,
  `moveDownF_sound_link` — soundness.
* `moveDownF_mapSig`, `Step.mapsTo_moveDownF` — the pass along a signature map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The pass -/

/-- The side condition of moving `x <- m` into the branches of a `find` over `bs`: no branch
condition reads `x`, no required array is `x` or reads it in its indices, and no index variable is
`x` or read by `m`. -/
def Branches.mvFOk (x : Var) (m : Exp S) : Branches S Imp → Bool
  | .nil => true
  | .cons us defd c _ rest =>
    !c.occurs x && !defd.any (fun d => d.1 == x || Exp.occursList x d.2) &&
      us.all (fun u => u.1 != x && !m.occurs u.1) && Branches.mvFOk x m rest

mutual

/-- The body `x <- m; b` with the assignment moved down `b`: below an assignment of another
variable that neither term reads, into both branches of a test or a pattern match that does not
read `x`, and into the branches and the else body of a `find` that passes `Branches.mvFOk`. -/
def Body.pushAssign (x : Var) (m : Exp S) : Body S Imp → Body S Imp
  | .assign y m' k =>
    if y != x && !m'.occurs x && !m.occurs y then .assign y m' (Body.pushAssign x m k)
    else .assign x m (.assign y m' k)
  | .ite c k₁ k₂ =>
    if !c.occurs x then .ite c (Body.pushAssign x m k₁) (Body.pushAssign x m k₂)
    else .assign x m (.ite c k₁ k₂)
  | .letPat p m' k₁ k₂ =>
    if !m'.occurs x && !p.occurs x && p.vars.all (fun y => y != x && !m.occurs y) then
      .letPat p m' (Body.pushAssign x m k₁) (Body.pushAssign x m k₂)
    else .assign x m (.letPat p m' k₁ k₂)
  | .find bs k =>
    if Branches.mvFOk x m bs then .find (Branches.pushAssign x m bs) (Body.pushAssign x m k)
    else .assign x m (.find bs k)
  | .ret ms n => .assign x m (.ret ms n)
  | .yield => .assign x m .yield
  | .abort e => .assign x m (.abort e)
  | .sample y t k => .assign x m (.sample y t k)
  | .setCell c m' k => .assign x m (.setCell c m' k)
  | .event e ms k => .assign x m (.event e ms k)
  | .insert t ms k => .assign x m (.insert t ms k)
  | .get t ps c k₁ k₂ => .assign x m (.get t ps c k₁ k₂)
  | .call ys q ms k => .assign x m (.call ys q ms k)
  | .hybrid i n b₁ b₀ => .assign x m (.hybrid i n b₁ b₀)

/-- `Body.pushAssign` at the head of the body of each branch of a `find`. -/
def Branches.pushAssign (x : Var) (m : Exp S) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (Body.pushAssign x m k) (Branches.pushAssign x m rest)

end

/-- The node map of `moveDownF xs`: an assignment of a variable of `xs` moved down its
continuation. -/
def Body.mvFNode (xs : List Var) : Body S Imp → Option (Body S Imp)
  | .assign x m k => if xs.contains x then some (k.pushAssign x m) else none
  | _ => none

/-- Every assignment of a variable of `xs` moved down its continuation, bottom-up. -/
def Body.mvF (xs : List Var) : Body S Imp → Body S Imp := Body.rw (Body.mvFNode xs)

/-- **CryptoVerif's `move` of assignments.** Every assignment of a variable of `xs` moved below
the assignments, tests, pattern matches and `find`s that follow it and do not read it; `none` when
no body changes. -/
def moveDownF (xs : List Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.mapBody (Body.mvF xs) = P then none else some (P.mapBody (Body.mvF xs))

/-! ## The moved bodies keep the runs -/

/-- `Branches.pushAssign` keeps the branch conditions. -/
theorem Branches.query_pushAssign (x : Var) (m : Exp S) :
    ∀ bs : Branches S Imp, (Branches.pushAssign x m bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.pushAssign, Branches.query, Branches.query, Branches.query_pushAssign x m rest]

/-- `Branches.pushAssign` keeps the index variables of the branches. -/
theorem Branches.vars_pushAssign (x : Var) (m : Exp S) (bs : Branches S Imp) (j : ℕ) :
    (Branches.pushAssign x m bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_pushAssign]

/-- The branch conditions of a `find` that passes `Branches.mvFOk x m` do not read `x`. -/
theorem Branches.mvFOk_query {x : Var} {m : Exp S} :
    ∀ {bs : Branches S Imp}, bs.mvFOk x m = true → ∀ br ∈ bs.query, ∀ y,
      (br.2.1.any (fun d => d.1 == y || Exp.occursList y d.2) || br.2.2.occurs y) = true → y ≠ x
  | .nil, _, br, hbr, _, _ => by simp [Branches.query] at hbr
  | .cons us defd c k rest, h, br, hbr, y, hy => by
    simp only [Branches.mvFOk, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · rintro rfl
      grind
    · exact Branches.mvFOk_query h.2 br hbr y hy

/-- Writes of variables a list of terms does not read keep its values. -/
theorem Exp.evalList_write_of_not_occurs (mem : Mem S) (ι : IdxEnv) (ĩ : List ℕ)
    (ts : List (Exp S)) :
    ∀ bs : List (Var × Val S), (∀ b ∈ bs, Exp.occursList b.1 ts = false) →
      Exp.evalList ((mem.write ĩ bs).env ι) ts = Exp.evalList (mem.env ι) ts := by
  intro bs
  induction bs generalizing mem with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    rw [Mem.write_cons, ih _ fun b' hb' => h b' (by simp [hb'])]
    exact Exp.evalList_write_other mem ι ĩ b.1 b.2 ts (h b (by simp))

section Sound

variable {ρ : ParamVal}

/-- Programs that simulate each other from equal states against an oracle, with the identity on
memories, have equal runs. -/
theorem ProgEqOver.of_simOver {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {α : Type}
    {p q : Prog S Imp α} (h : ∀ s, SimOver ρ O id id p q s s) : ProgEqOver ρ O p q := by
  intro s u
  have h' := h s u
  rw [← PMF.map_id (OracleAdv.run O (Prog.run (memH ρ) p s) u),
    ← PMF.map_id (OracleAdv.run O (Prog.run (memH ρ) q s) u)]
  exact h'

/-- A body that has the runs of `x <- m; k` simulates `k` from the memory after the write of `x`
and the memory before it. -/
theorem simOver_of_leqOver_assign {x : Var} {m : Exp S} {k k' : Body S Imp}
    (h : Body.LEqOver ρ (.assign x m k) k') (ι : IdxEnv) {τ : Type}
    (O : τ → Imp.Q → PMF (Imp.A × τ)) (R : HSt S) :
    SimOver ρ O id id (k.lower ρ ι) (k'.lower ρ ι)
      (R.1.write ι.vals [(x, (Exp.evalList (R.1.env ι) [m]).headD S.dfltVal)], R.2) R :=
  fun u => by
    rw [← h O ι R u]
    rfl

/-- An assignment before a test that does not read it is the assignment in both branches, against
every oracle. -/
theorem Body.leqOver_assign_ite {x : Var} (m c : Exp S) (k₁ k₂ : Body S Imp)
    (hc : c.occurs x = false) :
    Body.LEqOver ρ (.assign x m (.ite c k₁ k₂)) (.ite c (.assign x m k₁) (.assign x m k₂)) := by
  intro τ O ι
  refine ProgEqOver.of_simOver fun s => ?_
  refine simOver_readL (simOver_writeL (simOver_read
    (Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc])).symm ?_))
  split_ifs
  · exact simOver_readR (simOver_writeR fun _ => rfl)
  · exact simOver_readR (simOver_writeR fun _ => rfl)

mutual

/-- **The moved assignment keeps the runs against every oracle.** -/
theorem Body.leqOver_pushAssign (x : Var) (m : Exp S) :
    ∀ b : Body S Imp, Body.LEqOver ρ (.assign x m b) (b.pushAssign x m)
  | .assign y m' k => by
    simp only [Body.pushAssign]
    split_ifs with h
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
      exact Body.LEqOver.trans (Body.leqOver_swap_aa m m' k (Ne.symm h.1.1) h.1.2 h.2)
        fun O ι => ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ =>
          Body.leqOver_pushAssign x m k O ι
    · exact Body.LEqOver.refl _
  | .ite c k₁ k₂ => by
    simp only [Body.pushAssign]
    split_ifs with h
    · simp only [Bool.not_eq_true'] at h
      exact Body.LEqOver.trans (Body.leqOver_assign_ite m c k₁ k₂ h) fun O ι =>
        ProgEqOver.liftBind _ fun _ => ProgEqOver.ite (Body.leqOver_pushAssign x m k₁ O ι)
          (Body.leqOver_pushAssign x m k₂ O ι)
    · exact Body.LEqOver.refl _
  | .letPat p m' k₁ k₂ => by
    simp only [Body.pushAssign]
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne,
        ne_eq] at h
      intro O ι
      refine ProgEqOver.of_simOver fun s => ?_
      refine simOver_readL (simOver_writeL (simOver_read
        (Exp.evalList_write_other _ _ _ _ _ [m'] (by simp [Exp.occursList, h.1.1])).symm
        (simOver_matchPat ?_ ?_)))
      · refine Pat.matchIn_congr (e := s.1.env ι)
          (e' := (s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).env ι)
          rfl (by simp [Mem.env]) p _ fun y hy => Mem.env_congr ι ?_
        refine (Mem.write_arr_eq_of_not_mem _ _ _ _ ?_).symm
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro rfl
        rw [h.1.2] at hy
        cases hy
      · split
        · rename_i bs hbs
          refine simOver_write ?_
          have hv := Pat.matchIn_vars _ p _ bs hbs
          have hbx : ∀ b ∈ bs, b.1 ≠ x ∧ m.occurs b.1 = false := fun b hb =>
            h.2 b.1 (hv ▸ List.mem_map_of_mem hb)
          have heval : Exp.evalList ((s.1.write ι.vals bs).env ι) [m] =
              Exp.evalList (s.1.env ι) [m] :=
            Exp.evalList_write_of_not_occurs _ _ _ _ _ fun b hb => by
              simp [Exp.occursList, (hbx b hb).2]
          have hc : (s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write
              ι.vals bs = (s.1.write ι.vals bs).write ι.vals
                [(x, (Exp.evalList ((s.1.write ι.vals bs).env ι) [m]).headD S.dfltVal)] := by
            rw [heval]
            exact Mem.write_comm _ _ _ _ fun a ha b hb => by
              simp only [List.mem_singleton] at ha
              rw [ha]
              exact Ne.symm (hbx b hb).1
          change SimOver ρ O id id (k₁.lower ρ ι) ((k₁.pushAssign x m).lower ρ ι)
            ((s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write
              ι.vals bs, s.2) (s.1.write ι.vals bs, s.2)
          rw [hc]
          exact simOver_of_leqOver_assign (Body.leqOver_pushAssign x m k₁) ι O
            (s.1.write ι.vals bs, s.2)
        · exact simOver_of_leqOver_assign (Body.leqOver_pushAssign x m k₂) ι O s
    · exact Body.LEqOver.refl _
  | .find bs k => by
    simp only [Body.pushAssign]
    split_ifs with h
    · intro O ι
      refine ProgEqOver.of_simOver fun s => ?_
      refine simOver_readL (simOver_writeL (simOver_find ?_ fun r hr => ?_))
      · rw [Branches.query_pushAssign]
        refine FindQ.dist_congr (X := fun y => y ≠ x)
          ⟨fun y hy => (Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy)).symm,
            (Mem.write_cell _ _ _).symm, (Mem.write_tbl _ _ _).symm⟩ ρ _ ι
          (Branches.mvFOk_query h)
      · cases r with
        | none => exact simOver_of_leqOver_assign (Body.leqOver_pushAssign x m k) ι O s
        | some jv =>
          obtain ⟨br, hbr, -⟩ := FindQ.length_of_mem_support _ _ _ _ _ hr
          dsimp only
          rw [Branches.vars_pushAssign]
          exact simOver_write (Branches.simOver_pushAssign x m bs jv.1
            (List.getElem?_eq_some_iff.1 hbr).1 h O ι jv.2 s)
    · exact Body.LEqOver.refl _
  | .ret .. | .yield | .abort _ | .sample .. | .setCell .. | .event .. | .insert .. | .get ..
  | .call .. | .hybrid .. => Body.LEqOver.refl _

/-- **The moved assignment in a branch of a `find`.** From the memory with `x` written before the
index variables and the memory with the index variables written, the body of a branch and the
body with the assignment moved down it simulate each other. -/
theorem Branches.simOver_pushAssign (x : Var) (m : Exp S) :
    ∀ (bs : Branches S Imp) (j : ℕ), j < bs.query.length → bs.mvFOk x m = true →
      ∀ {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (ι : IdxEnv) (vs : List ℕ) (t : HSt S),
      SimOver ρ O id id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.pushAssign x m bs) j)
        ((t.1.write ι.vals [(x, (Exp.evalList (t.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
          (findBind (bs.vars j) vs), t.2)
        (t.1.write ι.vals (findBind (bs.vars j) vs), t.2)
  | .nil, _, hj, _, _, _, _, _, _ => by simp [Branches.query] at hj
  | .cons us defd c kb rest, 0, _, hok, _, O, ι, vs, t => by
    simp only [Branches.mvFOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      bne_iff_ne, ne_eq] at hok
    have hus : ∀ b ∈ findBind (S := S) us vs, b.1 ≠ x ∧ m.occurs b.1 = false := fun b hb => by
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact hok.1.2 u hu
    have heval : Exp.evalList ((t.1.write ι.vals (findBind us vs)).env ι) [m] =
        Exp.evalList (t.1.env ι) [m] :=
      Exp.evalList_write_of_not_occurs _ _ _ _ _ fun b hb => by
        simp [Exp.occursList, (hus b hb).2]
    have hc : (t.1.write ι.vals [(x, (Exp.evalList (t.1.env ι) [m]).headD S.dfltVal)]).write
        ι.vals (findBind us vs) = (t.1.write ι.vals (findBind us vs)).write ι.vals
          [(x, (Exp.evalList ((t.1.write ι.vals (findBind us vs)).env ι) [m]).headD
            S.dfltVal)] := by
      rw [heval]
      exact Mem.write_comm _ _ _ _ fun a ha b hb => by
        simp only [List.mem_singleton] at ha
        rw [ha]
        exact Ne.symm (hus b hb).1
    change SimOver ρ O id id (kb.lower ρ ι) ((kb.pushAssign x m).lower ρ ι)
      ((t.1.write ι.vals [(x, (Exp.evalList (t.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
        (findBind us vs), t.2) (t.1.write ι.vals (findBind us vs), t.2)
    rw [hc]
    exact simOver_of_leqOver_assign (Body.leqOver_pushAssign x m kb) ι O
      (t.1.write ι.vals (findBind us vs), t.2)
  | .cons _ _ _ _ rest, j + 1, hj, hok, _, O, ι, vs, t => by
    simp only [Branches.mvFOk, Bool.and_eq_true] at hok
    exact Branches.simOver_pushAssign x m rest j (by simpa [Branches.query] using hj) hok.2 O ι
      vs t

end

/-- The images of `Body.mvFNode` have the runs of the bodies against every oracle. -/
theorem Body.leqOver_mvFNode (xs : List Var) {b b' : Body S Imp} (h : b.mvFNode xs = some b') :
    Body.LEqOver ρ b b' := by
  unfold Body.mvFNode at h
  split at h
  · split_ifs at h
    cases h
    exact Body.leqOver_pushAssign _ _ _
  · cases h

/-- **`Body.mvF` keeps the runs against every oracle.** -/
theorem Body.leqOver_mvF (xs : List Var) (b : Body S Imp) : Body.LEqOver ρ b (b.mvF xs) :=
  Body.leqOver_rw (fun _ _ h => Body.leqOver_mvFNode xs h) b

/-- Bodies of games with equal runs against every oracle have equal runs. -/
theorem Body.leq_of_leqOver {b b' : Body S (ImpSig.empty S)} (h : Body.LEqOver ρ b b') :
    Body.LEq ρ b b' :=
  fun ι s => h (noOracle Unit) ι s ()

end Sound

/-! ## Soundness -/

section MoveDownFSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `moveDownF`.** A game and the game `moveDownF xs` returns are
indistinguishable with bound `0`. -/
theorem moveDownF_sound (xs : List Var) {G G' : Game S I} (h : moveDownF xs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold moveDownF at h
  split_ifs at h
  cases h
  exact Pkg.realizes_of_leq ρ enc G _ fun b => Body.leq_of_leqOver (Body.leqOver_mvF xs b)

/-- **Soundness of `moveDownF` over imports.** A package and the package `moveDownF xs` returns
realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem moveDownF_sound_over {P P' : Pkg S Imp I} (xs : List Var) (h : moveDownF xs P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold moveDownF at h
  split_ifs at h
  cases h
  exact P.realizes_sysOver_of_leqOver ρ enc _ (Body.leqOver_mvF xs) K

/-- **`moveDownF` on the importing package of a link.** The links of a package and of the package
`moveDownF xs` returns with a package `P₂` answering their imports through `N` realize each other
at distance `0`. -/
theorem moveDownF_sound_link {Imp₂ : ImpSig S} {I₂ : CvIface} {P P' : Pkg S Imp I}
    (xs : List Var) (h : moveDownF xs P = some P') {σ : Type} (enc₂ : ExportEnc S I₂)
    (P₂ : Pkg S Imp₂ I₂) (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂))
    (K : KeyedGame Imp₂.Q Imp₂.A) :
    Realizes ((Pkg.link ρ enc P enc₂ P₂ N).sys K) ((Pkg.link ρ enc P' enc₂ P₂ N).sys K)
      fun _ _ => 0 :=
  Pkg.realizes_link_of_over ρ enc (fun K' => moveDownF_sound_over ρ enc xs h K') enc₂ P₂ N K

/-- **`moveDownF` on the imported package of a link.** The links of a package `P₁` with a package
and with the package `moveDownF xs` returns, through the import encoding `N`, realize each other
at distance `0` over every keyed game of the imports of the package. -/
theorem moveDownF_sound_link_right {Imp₂ : ImpSig S} {I₂ : CvIface} {P P' : Pkg S Imp I}
    (xs : List Var) (h : moveDownF xs P = some P') (K : KeyedGame Imp.Q Imp.A) {σ : Type}
    (enc₁ : ExportEnc S I₂) (P₁ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp₂.Q Imp₂.A (CvCall I) (CvOut I)) :
    Realizes ((Pkg.link ρ enc₁ P₁ enc P N).sys K) ((Pkg.link ρ enc₁ P₁ enc P' N).sys K)
      fun _ _ => 0 := by
  unfold moveDownF at h
  split_ifs at h
  cases h
  exact P.realizes_link_right_of_leqOver ρ enc K _ (Body.leqOver_mvF xs) enc₁ P₁ N

end MoveDownFSound

/-! ## The certified pass and the step -/

/-- The certified pass of `moveDownF xs`: hypothesis `True`, bound `0` (`moveDownF_sound`). -/
def PassCert.moveDownF (xs : List Var) : PassCert S I where
  pass := GameLang.moveDownF xs
  Hyp _ _ _ := True
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ _ h := moveDownF_sound ρ enc xs h

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The step `moveDownF xs`**: CryptoVerif's `move` of the assignments of the variables `xs`. -/
def moveDownF (xs : List Var) : Step S I Sd :=
  .cert (.moveDownF xs)

/-- The checker at the step `moveDownF`: the unfolding of `Step.run` at the step. -/
theorem moveDownF_run (xs : List Var) (G : Game S I) :
    (moveDownF (Sd := Sd) xs).run G =
      (GameLang.moveDownF xs G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The bound of the step `moveDownF` is `0`: the unfolding of `Step.bound` at the step. -/
theorem moveDownF_bound (ρ : ParamVal) (enc : ExportEnc S I) (xs : List Var) (G : Game S I) :
    (moveDownF (Sd := Sd) xs).bound ρ enc G = fun _ _ => 0 :=
  rfl

end Step

/-! ## Along a signature map -/

section Maps

variable {S' : CvSig} (m : CvSig.Map S S') {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

/-- `Branches.mvFOk` along a signature map. -/
theorem Branches.mvFOk_mapSig (x : Var) (e : Exp S) :
    ∀ bs : Branches S Imp, Branches.mvFOk x (e.mapSig m) (bs.mapSig m mi) = bs.mvFOk x e
  | .nil => rfl
  | .cons _ _ _ _ rest => by
    simp only [Branches.mapSig, Branches.mvFOk, Exp.occurs_mapSig, Facts.any_mapSig,
      Branches.mvFOk_mapSig x e rest]

mutual

/-- `Body.pushAssign` along a signature map. -/
theorem Body.pushAssign_mapSig (x : Var) (e : Exp S) :
    ∀ b : Body S Imp, (b.mapSig m mi).pushAssign x (e.mapSig m) = (b.pushAssign x e).mapSig m mi
  | .assign y e' k => by
    simp only [Body.mapSig, Body.pushAssign, Exp.occurs_mapSig, Body.pushAssign_mapSig x e k]
    split_ifs <;> rfl
  | .ite c k₁ k₂ => by
    simp only [Body.mapSig, Body.pushAssign, Exp.occurs_mapSig, Body.pushAssign_mapSig x e k₁,
      Body.pushAssign_mapSig x e k₂]
    split_ifs <;> rfl
  | .letPat p e' k₁ k₂ => by
    simp only [Body.mapSig, Body.pushAssign, Exp.occurs_mapSig, Pat.occurs_mapSig,
      Pat.vars_mapSig, Body.pushAssign_mapSig x e k₁, Body.pushAssign_mapSig x e k₂]
    split_ifs <;> rfl
  | .find bs k => by
    simp only [Body.mapSig, Body.pushAssign, Branches.mvFOk_mapSig,
      Branches.pushAssign_mapSig x e bs, Body.pushAssign_mapSig x e k]
    split_ifs <;> rfl
  | .ret .. | .yield | .abort _ | .sample .. | .setCell .. | .event .. | .insert .. | .get ..
  | .call .. | .hybrid .. => rfl

/-- `Branches.pushAssign` along a signature map. -/
theorem Branches.pushAssign_mapSig (x : Var) (e : Exp S) :
    ∀ bs : Branches S Imp,
      Branches.pushAssign x (e.mapSig m) (bs.mapSig m mi) = (bs.pushAssign x e).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.pushAssign, Body.pushAssign_mapSig x e k,
      Branches.pushAssign_mapSig x e rest]

end

/-- The node map of `moveDownF` along a signature map. -/
theorem Body.mvFNode_mapSig (xs : List Var) (b : Body S Imp) :
    (b.mapSig m mi).mvFNode xs = (b.mvFNode xs).map (Body.mapSig m mi) := by
  cases b with
  | assign x e k =>
    simp only [Body.mapSig, Body.mvFNode, Body.pushAssign_mapSig]
    split_ifs <;> rfl
  | _ => rfl

variable {I' : CvIface} (mo : I.Orc → I'.Orc)

/-- **`moveDownF` along a signature map** that is injective on packages. -/
theorem moveDownF_mapSig
    (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
    (xs : List Var) (P : Pkg S Imp I) :
    moveDownF xs (P.mapSig m mi mo) = (moveDownF xs P).map (Pkg.mapSig m mi mo) := by
  have h : (P.mapSig m mi mo).mapBody (Body.mvF xs) = (P.mapBody (Body.mvF xs)).mapSig m mi mo :=
    Pkg.mapBody_mapSig m mi mo _ _ (Body.rw_mapSig m mi (Body.mvFNode_mapSig m mi xs)) P
  unfold moveDownF
  simp only [h, hinj.eq_iff]
  split_ifs <;> rfl

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- `moveDownF` as a step along a signature map that is injective on games. -/
theorem Step.mapsTo_moveDownF
    (hinj : Function.Injective
      (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
    (xs : List Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.moveDownF xs) (.moveDownF xs) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : GameLang.moveDownF xs G = some G' := h
    change GameLang.moveDownF xs _ = _
    rw [moveDownF_mapSig m _ mo hinj, h']
    rfl

end Maps

end CatCrypt.GameLang

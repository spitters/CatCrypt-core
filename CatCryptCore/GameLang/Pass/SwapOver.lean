/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports
public import CatCryptCore.GameLang.Pass.LiftIf

/-!
# `swap`, `lazify`, `moveUp` and `liftIf` over imports

The passes `swap` (EasyCrypt's exchange of two instructions), `lazify` and `moveUp` (lazy and
eager draws) and `liftIf` (CryptoVerif's `if_fun` expansion) map the bodies of a package into bodies with equal runs against every oracle
(`Body.LEqOver`), so they are sound over every keyed game of the imports
(`Pkg.realizes_sysOver_of_leqOver`).

Equal runs against every oracle are a congruence for a continuation (`Body.leqOver_setChild`) and
for a node map (`tryNode_leqOver`); a call of an imported operation is a node like the others, its
continuation run at each answer and state of the oracle. The exchanges of `Body.swapHead` exchange
draws and assignments only, which do not query the oracle: two draws commute (`PMF.bind_comm`),
and writes of distinct variables commute (`Mem.write_swap`) when neither term reads the other
variable (`Body.leqOver_swapHead`); a lazy move is a chain of exchanges and a draw moved into both
branches of a test that does not read it (`Body.leqOver_pushDraw`), and a bottom-up rewrite by
such node maps keeps the runs (`Body.leqOver_rw`). The image of an assignment under `Body.liftIfNode` writes the
same value (`Body.leqOver_liftIfNode`).

## Main results

* `ProgEqOver.ite`, `ProgEqOver.liftBind_find`, `ProgEqOver.liftBind_write` — congruences.
* `tryNode_leqOver`, `Body.leqOver_setChild` — node maps and continuations.
* `Body.leqOver_swapHead`, `Body.leqOver_swapAt` — the exchanges of `swap`.
* `Body.leqOver_rw`, `Body.leqOver_pushDraw`, `Body.leqOver_lazyNode`, `Body.leqOver_upNode` —
  bottom-up rewrites and lazy and eager draws.
* `Body.leqOver_liftIfNode`, `Body.leqOver_liftIfAt` — the expansion of `liftIf`.
* `swap_sound_over`, `lazify_sound_over`, `moveUp_sound_over`, `liftIf_sound_over` — soundness
  over every keyed game of the imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Congruence -/

section Congr

variable {ρ : ParamVal} {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {α : Type}

/-- Equal runs are a congruence for both branches of an `if`. -/
theorem ProgEqOver.ite {c : Prop} [Decidable c] {p p' q q' : Prog S Imp α}
    (h₁ : ProgEqOver ρ O p p') (h₂ : ProgEqOver ρ O q q') :
    ProgEqOver ρ O (if c then p else q) (if c then p' else q') := by
  split <;> assumption

/-- Equal runs of the continuations of `find`s with equal branch conditions. -/
theorem ProgEqOver.liftBind_find {q q' : FindQ S} (ι : IdxEnv) (hq : q = q')
    {k k' : Option (ℕ × List ℕ) → Prog S Imp α} (h : ∀ r, ProgEqOver ρ O (k r) (k' r)) :
    ProgEqOver ρ O (.liftBind (CvOp.find q ι) k) (.liftBind (CvOp.find q' ι) k') := by
  subst hq
  exact ProgEqOver.liftBind _ h

/-- Equal runs of the continuations of equal writes. -/
theorem ProgEqOver.liftBind_write (ĩ : List ℕ) {bs bs' : List (Var × Val S)} (hb : bs = bs')
    {k k' : Unit → Prog S Imp α} (h : ProgEqOver ρ O (k ()) (k' ())) :
    ProgEqOver ρ O (.liftBind (CvOp.write ĩ bs) k) (.liftBind (CvOp.write ĩ bs') k') := by
  subst hb
  exact ProgEqOver.liftBind _ fun _ => h

end Congr

/-! ## Node maps and continuations -/

section SetChild

variable {ρ : ParamVal}

/-- The image of a body under a node map whose images have equal runs against every oracle has
equal runs against every oracle. -/
theorem tryNode_leqOver {f : Body S Imp → Option (Body S Imp)}
    (hf : ∀ b b', f b = some b' → Body.LEqOver ρ b b') (b : Body S Imp) :
    Body.LEqOver ρ b (tryNode f b) := by
  unfold tryNode
  cases h : f b with
  | none => exact Body.LEqOver.refl b
  | some b' => exact hf b b' h

/-- Replacing a branch body by one with equal runs keeps the runs of every branch. -/
theorem Branches.leqOver_setChild : ∀ (bs : Branches S Imp) (n : ℕ) (c c' : Body S Imp),
    bs.child? n = some c → Body.LEqOver ρ c c' →
    ∀ {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (j : ℕ) (ι : IdxEnv),
      ProgEqOver ρ O (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (bs.setChild n c') j)
  | .nil, _, _, _, _, _, _, _, _, _ => ProgEqOver.refl _
  | .cons .., 0, _, _, hc, h, _, O, 0, ι => by
    cases hc
    exact h O ι
  | .cons .., 0, _, _, _, _, _, _, _ + 1, _ => ProgEqOver.refl _
  | .cons .., _ + 1, _, _, _, _, _, _, 0, _ => ProgEqOver.refl _
  | .cons _ _ _ _ rest, n + 1, c, c', hc, h, _, O, j + 1, ι =>
    Branches.leqOver_setChild rest n c c' hc h O j ι

/-- **Congruence for a continuation.** Replacing a continuation by one with equal runs against
every oracle keeps the runs against every oracle. -/
theorem Body.leqOver_setChild (b : Body S Imp) (n : ℕ) (c c' : Body S Imp)
    (hc : b.child? n = some c) (h : Body.LEqOver ρ c c') : Body.LEqOver ρ b (b.setChild n c') := by
  intro τ O ι
  cases b with
  | ret ms s => simp [Body.child?] at hc
  | yield => simp [Body.child?] at hc
  | abort e => simp [Body.child?] at hc
  | sample x t k =>
    rcases n with _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => h O ι
    · simp [Body.child?] at hc
  | assign x m k =>
    rcases n with _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => h O ι
    · simp [Body.child?] at hc
  | letPat p m k₁ k₂ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEqOver.liftBind _ fun _ => h O ι
        | none => exact ProgEqOver.refl _
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEqOver.refl _
        | none => exact h O ι
    · simp [Body.child?] at hc
  | setCell cl m k =>
    rcases n with _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => h O ι
    · simp [Body.child?] at hc
  | ite e k₁ k₂ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.ite (h O ι) (ProgEqOver.refl _)
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.ite (ProgEqOver.refl _) (h O ι)
    · simp [Body.child?] at hc
  | find bs k =>
    simp only [Body.child?] at hc
    simp only [Body.setChild]
    split_ifs at hc ⊢ with hn
    · cases hc
      exact ProgEqOver.liftBind _ fun r => by
        cases r with
        | none => exact h O ι
        | some jv => exact ProgEqOver.refl _
    · exact ProgEqOver.liftBind_find ι (Branches.query_setChild bs n c').symm fun r => by
        cases r with
        | none => exact ProgEqOver.refl _
        | some jv =>
          refine ProgEqOver.liftBind_write _ ?_ (Branches.leqOver_setChild bs n c c' hc h O jv.1 ι)
          unfold Branches.vars
          rw [Branches.query_setChild]
  | event e ms k =>
    rcases n with _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => h O ι
    · simp [Body.child?] at hc
  | insert t ms k =>
    rcases n with _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => h O ι
    · simp [Body.child?] at hc
  | get t ps e k₁ k₂ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEqOver.liftBind _ fun _ => h O ι
        | none => exact ProgEqOver.refl _
    · cases hc
      exact ProgEqOver.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEqOver.refl _
        | none => exact h O ι
    · simp [Body.child?] at hc
  | call xs q ms k =>
    rcases n with _ | n
    · cases hc
      exact ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ =>
        ProgEqOver.liftBind _ fun _ => h O ι
    · simp [Body.child?] at hc
  | hybrid i k b₁ b₀ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEqOver.ite (h O ι) (ProgEqOver.refl _)
    · cases hc
      exact ProgEqOver.ite (ProgEqOver.refl _) (h O ι)
    · simp [Body.child?] at hc

end SetChild

/-! ## The exchanges of `swap` -/

section Swap

variable {ρ : ParamVal}

/-- Two draws of distinct variables exchanged have equal runs against every oracle. -/
theorem Body.leqOver_swap_ss {x y : Var} (t u : S.Ty) (k : Body S Imp) (hxy : x ≠ y) :
    Body.LEqOver ρ (.sample x t (.sample y u k)) (.sample y u (.sample x t k)) := by
  intro τ O ι s σ
  change ((S.dist t).bind fun v => (S.dist u).bind fun w => OracleAdv.run O
      (Prog.run (memH ρ) (k.lower ρ ι)
        ((s.1.write ι.vals [(x, ⟨t, v⟩)]).write ι.vals [(y, ⟨u, w⟩)], s.2)) σ) =
    (S.dist u).bind fun w => (S.dist t).bind fun v => OracleAdv.run O
      (Prog.run (memH ρ) (k.lower ρ ι)
        ((s.1.write ι.vals [(y, ⟨u, w⟩)]).write ι.vals [(x, ⟨t, v⟩)], s.2)) σ
  rw [PMF.bind_comm]
  congr 1
  funext w
  congr 1
  funext v
  rw [Mem.write_swap _ _ hxy]

/-- A draw and a following assignment that does not read it, exchanged, have equal runs against
every oracle. -/
theorem Body.leqOver_swap_sa {x y : Var} (t : S.Ty) (m : Exp S) (k : Body S Imp) (hxy : x ≠ y)
    (hm : m.occurs x = false) :
    Body.LEqOver ρ (.sample x t (.assign y m k)) (.assign y m (.sample x t k)) := by
  intro τ O ι s σ
  have hx : Exp.occursList x [m] = false := by simp [Exp.occursList, hm]
  change ((S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
      ((s.1.write ι.vals [(x, ⟨t, v⟩)]).write ι.vals
        [(y, (Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [m]).headD S.dfltVal)],
        s.2)) σ) =
    (S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
      ((s.1.write ι.vals [(y, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
        [(x, ⟨t, v⟩)], s.2)) σ
  congr 1
  funext v
  rw [Exp.evalList_write_other _ _ _ _ _ _ hx, Mem.write_swap _ _ hxy]

/-- An assignment and a following draw of a variable it does not read, exchanged, have equal
runs against every oracle. -/
theorem Body.leqOver_swap_as {x y : Var} (m : Exp S) (u : S.Ty) (k : Body S Imp) (hxy : x ≠ y)
    (hm : m.occurs y = false) :
    Body.LEqOver ρ (.assign x m (.sample y u k)) (.sample y u (.assign x m k)) := by
  intro τ O ι s σ
  have hy : Exp.occursList y [m] = false := by simp [Exp.occursList, hm]
  change ((S.dist u).bind fun w => OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
      ((s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
        [(y, ⟨u, w⟩)], s.2)) σ) =
    (S.dist u).bind fun w => OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
      ((s.1.write ι.vals [(y, ⟨u, w⟩)]).write ι.vals
        [(x, (Exp.evalList ((s.1.write ι.vals [(y, ⟨u, w⟩)]).env ι) [m]).headD S.dfltVal)],
        s.2)) σ
  congr 1
  funext w
  rw [Exp.evalList_write_other _ _ _ _ _ _ hy, Mem.write_swap _ _ hxy]

/-- Two assignments of distinct variables, neither term reading the other variable, exchanged,
have equal runs against every oracle. -/
theorem Body.leqOver_swap_aa {x y : Var} (m m' : Exp S) (k : Body S Imp) (hxy : x ≠ y)
    (hm' : m'.occurs x = false) (hm : m.occurs y = false) :
    Body.LEqOver ρ (.assign x m (.assign y m' k)) (.assign y m' (.assign x m k)) := by
  intro τ O ι s σ
  have hx : Exp.occursList x [m'] = false := by simp [Exp.occursList, hm']
  have hy : Exp.occursList y [m] = false := by simp [Exp.occursList, hm]
  change OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
      ((s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
        [(y, (Exp.evalList ((s.1.write ι.vals
          [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).env ι) [m']).headD S.dfltVal)],
        s.2)) σ =
    OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
      ((s.1.write ι.vals [(y, (Exp.evalList (s.1.env ι) [m']).headD S.dfltVal)]).write ι.vals
        [(x, (Exp.evalList ((s.1.write ι.vals
          [(y, (Exp.evalList (s.1.env ι) [m']).headD S.dfltVal)]).env ι) [m]).headD S.dfltVal)],
        s.2)) σ
  rw [Exp.evalList_write_other _ _ _ _ _ _ hx, Exp.evalList_write_other _ _ _ _ _ _ hy,
    Mem.write_swap _ _ hxy]

/-- **The exchanges of `swap` over imports.** A body and the body with its first two instructions
exchanged by `Body.swapHead` have equal runs against every oracle. -/
theorem Body.leqOver_swapHead {b b' : Body S Imp} (h : b.swapHead = some b') :
    Body.LEqOver ρ b b' := by
  unfold Body.swapHead at h
  split at h <;> (try split_ifs at h with hc) <;> cases h
  · exact Body.leqOver_swap_ss _ _ _ hc
  · exact Body.leqOver_swap_sa _ _ _ hc.1 hc.2
  · exact Body.leqOver_swap_as _ _ _ hc.1 hc.2
  · exact Body.leqOver_swap_aa _ _ _ hc.1 hc.2.1 hc.2.2

/-- An exchange at a path keeps the runs against every oracle. -/
theorem Body.leqOver_swapAt : ∀ (p : Path) (b : Body S Imp), Body.LEqOver ρ b (b.swapAt p)
  | [], b => tryNode_leqOver (fun _ _ h => Body.leqOver_swapHead h) b
  | n :: p, b => by
    rw [Body.swapAt]
    split
    · rename_i c hc
      exact Body.leqOver_setChild b n c _ hc (Body.leqOver_swapAt p c)
    · exact Body.LEqOver.refl b

end Swap

/-! ## The expansion of `liftIf` -/

section LiftIf

variable {ρ : ParamVal}

/-- An assignment and its image under `Body.liftIfNode` have equal runs against every oracle. -/
theorem Body.leqOver_liftIfNode (F : IfSym S) {b b' : Body S Imp} (h : b.liftIfNode F = some b') :
    Body.LEqOver ρ b b' := by
  cases b with
  | assign x m k =>
    simp only [Body.liftIfNode] at h
    split at h
    · rename_i c t₁ t₂ _
      cases h
      intro τ O ι s σ
      have hA : (Exp.app F.fn [c, t₁, t₂]).eval (s.1.env ι) =
          if c.eval (s.1.env ι) = S.boolVal true then t₁.eval (s.1.env ι)
          else t₂.eval (s.1.env ι) := by
        simp [Exp.eval, Exp.evalList, F.interp_ite]
      have hL : OracleAdv.run O (Prog.run (memH ρ) ((Body.assign x m k).lower ρ ι) s) σ =
          OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
            (s.1.write ι.vals [(x, m.eval (s.1.env ι))], s.2)) σ := rfl
      have hR : ∀ t : Exp S, OracleAdv.run O (Prog.run (memH ρ)
          ((Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t m) k).lower ρ ι) s) σ =
          OracleAdv.run O (Prog.run (memH ρ) (k.lower ρ ι)
            (s.1.write ι.vals [(x, (Exp.replT (.app F.fn [c, t₁, t₂]) t m).eval (s.1.env ι))],
              s.2)) σ := fun _ => rfl
      have h2 : OracleAdv.run O (Prog.run (memH ρ)
          ((Body.ite c (.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₁ m) k)
            (.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₂ m) k)).lower ρ ι) s) σ =
          if c.eval (s.1.env ι) = S.boolVal true then
            OracleAdv.run O (Prog.run (memH ρ)
              ((Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₁ m) k).lower ρ ι) s) σ
          else OracleAdv.run O (Prog.run (memH ρ)
              ((Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₂ m) k).lower ρ ι) s) σ := by
        change OracleAdv.run O (Prog.run (memH ρ) (if c.eval (s.1.env ι) = S.boolVal true then
            (Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₁ m) k).lower ρ ι
            else (Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₂ m) k).lower ρ ι) s) σ = _
        split_ifs <;> rfl
      rw [h2, hL]
      split_ifs with hc
      · rw [hR, Exp.eval_replT (by simp [hA, hc])]
      · rw [hR, Exp.eval_replT (by simp [hA, hc])]
    · cases h
  | _ => simp [Body.liftIfNode] at h

/-- A lift at a path keeps the runs against every oracle. -/
theorem Body.leqOver_liftIfAt (F : IfSym S) :
    ∀ (p : Path) (b : Body S Imp), Body.LEqOver ρ b (b.liftIfAt F p)
  | [], b => tryNode_leqOver (fun _ _ h => Body.leqOver_liftIfNode F h) b
  | n :: p, b => by
    rw [Body.liftIfAt]
    split
    · rename_i c hc
      exact Body.leqOver_setChild b n c _ hc (Body.leqOver_liftIfAt F p c)
    · exact Body.LEqOver.refl b

end LiftIf

/-! ## Soundness over imports -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `swap` over imports.** A package and the package `swap p` returns realize each
other at distance `0` over every keyed game `K` of the imports. -/
theorem swap_sound_over {P P' : Pkg S Imp I} (p : Path) (h : swap p P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold swap at h
  split_ifs at h
  cases h
  exact P.realizes_sysOver_of_leqOver ρ enc _ (Body.leqOver_swapAt p) K

/-- **Soundness of `liftIf` over imports.** A package and the package `liftIf F p` returns
realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem liftIf_sound_over {P P' : Pkg S Imp I} (F : IfSym S) (p : Path)
    (h : liftIf F p P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold liftIf at h
  split_ifs at h
  cases h
  exact P.realizes_sysOver_of_leqOver ρ enc _ (Body.leqOver_liftIfAt F p) K

end Sound

/-! ## Bottom-up rewriting -/

section RwOver

variable {ρ : ParamVal} {f : Body S Imp → Option (Body S Imp)}

mutual

/-- **Soundness of a bottom-up rewrite over imports.** A rewrite by a node map whose images have
equal runs against every oracle has equal runs against every oracle. -/
theorem Body.leqOver_rw (hf : ∀ b b', f b = some b' → Body.LEqOver ρ b b') :
    ∀ b : Body S Imp, Body.LEqOver ρ b (b.rw f)
  | .ret ms s => tryNode_leqOver hf _
  | .yield => tryNode_leqOver hf _
  | .abort e => tryNode_leqOver hf _
  | .sample x t k => Body.LEqOver.trans (b₂ := .sample x t (k.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k O ι)
      (tryNode_leqOver hf _)
  | .assign x m k => Body.LEqOver.trans (b₂ := .assign x m (k.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k O ι)
      (tryNode_leqOver hf _)
  | .letPat p m k₁ k₂ => Body.LEqOver.trans (b₂ := .letPat p m (k₁.rw f) (k₂.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k₁ O ι
        | none => exact Body.leqOver_rw hf k₂ O ι) (tryNode_leqOver hf _)
  | .setCell c m k => Body.LEqOver.trans (b₂ := .setCell c m (k.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k O ι)
      (tryNode_leqOver hf _)
  | .ite c k₁ k₂ => Body.LEqOver.trans (b₂ := .ite c (k₁.rw f) (k₂.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ =>
        ProgEqOver.ite (Body.leqOver_rw hf k₁ O ι) (Body.leqOver_rw hf k₂ O ι))
      (tryNode_leqOver hf _)
  | .find bs k => Body.LEqOver.trans (b₂ := .find (Branches.rw f bs) (k.rw f))
      (fun O ι => ProgEqOver.liftBind_find ι (Branches.query_rw f bs).symm fun r => by
        cases r with
        | none => exact Body.leqOver_rw hf k O ι
        | some jv =>
          refine ProgEqOver.liftBind_write _ ?_ (Branches.leqOver_rw hf bs jv.1 O ι)
          unfold Branches.vars
          rw [Branches.query_rw]) (tryNode_leqOver hf _)
  | .event e ms k => Body.LEqOver.trans (b₂ := .event e ms (k.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k O ι)
      (tryNode_leqOver hf _)
  | .insert t ms k => Body.LEqOver.trans (b₂ := .insert t ms (k.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k O ι)
      (tryNode_leqOver hf _)
  | .get t ps c k₁ k₂ => Body.LEqOver.trans (b₂ := .get t ps c (k₁.rw f) (k₂.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k₁ O ι
        | none => exact Body.leqOver_rw hf k₂ O ι) (tryNode_leqOver hf _)
  | .call xs q ms k => Body.LEqOver.trans (b₂ := .call xs q ms (k.rw f)) (fun O ι =>
      ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ =>
        ProgEqOver.liftBind _ fun _ => Body.leqOver_rw hf k O ι) (tryNode_leqOver hf _)
  | .hybrid i n b₁ b₀ => Body.LEqOver.trans (b₂ := .hybrid i n (b₁.rw f) (b₀.rw f)) (fun O ι =>
      ProgEqOver.ite (Body.leqOver_rw hf b₁ O ι) (Body.leqOver_rw hf b₀ O ι)) (tryNode_leqOver hf _)

/-- `Body.leqOver_rw` in the branches of a `find`. -/
theorem Branches.leqOver_rw (hf : ∀ b b', f b = some b' → Body.LEqOver ρ b b') :
    ∀ (bs : Branches S Imp) (j : ℕ) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (ι : IdxEnv),
      ProgEqOver ρ O (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.rw f bs) j)
  | .nil, _, _, _, _ => ProgEqOver.refl _
  | .cons _ _ _ k _, 0, _, O, ι => Body.leqOver_rw hf k O ι
  | .cons _ _ _ _ rest, j + 1, _, O, ι => Branches.leqOver_rw hf rest j O ι

end

end RwOver

/-! ## Eager and lazy draws -/

section LazyOver

variable {ρ : ParamVal}

/-- A draw before an `if` whose condition does not read the drawn variable is the draw in both
branches, against every oracle. -/
theorem Body.leqOver_sample_ite {x : Var} (t : S.Ty) (c : Exp S) (k₁ k₂ : Body S Imp)
    (hc : c.occurs x = false) :
    Body.LEqOver ρ (.sample x t (.ite c k₁ k₂)) (.ite c (.sample x t k₁) (.sample x t k₂)) := by
  intro τ O ι s σ
  have hce : ∀ v : S.Car t, Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c] =
      Exp.evalList (s.1.env ι) [c] := fun v =>
    Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc])
  have h1 : OracleAdv.run O (Prog.run (memH ρ) ((Body.sample x t (.ite c k₁ k₂)).lower ρ ι) s)
      σ = (S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ)
        (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
          k₁.lower ρ ι else k₂.lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) σ := by
    change (S.dist t).bind (fun v => OracleAdv.run O (Prog.run (memH ρ)
      (if (Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c]).headD S.dfltVal =
        S.boolVal true then k₁.lower ρ ι else k₂.lower ρ ι)
      (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) σ) = _
    simp only [hce]
  have h2 : OracleAdv.run O (Prog.run (memH ρ)
      ((Body.ite c (.sample x t k₁) (.sample x t k₂)).lower ρ ι) s) σ =
      OracleAdv.run O (Prog.run (memH ρ)
        (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
          (Body.sample x t k₁).lower ρ ι else (Body.sample x t k₂).lower ρ ι) s) σ := rfl
  rw [h1, h2]
  split_ifs <;> rfl

/-- **A lazy move over imports.** A draw moved by `Body.pushDraw` keeps the runs against every
oracle. -/
theorem Body.leqOver_pushDraw (x : Var) (t : S.Ty) :
    ∀ b : Body S Imp, Body.LEqOver ρ (.sample x t b) (b.pushDraw x t)
  | .sample y u k => by
    rw [Body.pushDraw]
    split_ifs with h
    · exact Body.LEqOver.trans (Body.leqOver_swap_ss t u k h) fun O ι =>
        ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ =>
          Body.leqOver_pushDraw x t k O ι
    · exact Body.LEqOver.refl _
  | .assign y m k => by
    rw [Body.pushDraw]
    split_ifs with h
    · exact Body.LEqOver.trans (Body.leqOver_swap_sa t m k h.1 h.2) fun O ι =>
        ProgEqOver.liftBind _ fun _ => ProgEqOver.liftBind _ fun _ =>
          Body.leqOver_pushDraw x t k O ι
    · exact Body.LEqOver.refl _
  | .ite c k₁ k₂ => by
    rw [Body.pushDraw]
    split_ifs with h
    · exact Body.LEqOver.trans (Body.leqOver_sample_ite t c k₁ k₂ h) fun O ι =>
        ProgEqOver.liftBind _ fun _ =>
          ProgEqOver.ite (Body.leqOver_pushDraw x t k₁ O ι) (Body.leqOver_pushDraw x t k₂ O ι)
    · exact Body.LEqOver.refl _
  | .ret .. | .yield | .abort _ | .letPat .. | .setCell .. | .find .. | .event ..
  | .insert .. | .get .. | .call .. | .hybrid .. => Body.LEqOver.refl _

/-- The images of `Body.lazyNode` have equal runs against every oracle. -/
theorem Body.leqOver_lazyNode (x : Var) {b b' : Body S Imp} (h : Body.lazyNode x b = some b') :
    Body.LEqOver ρ b b' := by
  unfold Body.lazyNode at h
  split at h
  · split_ifs at h with hy
    cases h
    subst hy
    exact Body.leqOver_pushDraw _ _ _
  · cases h

/-- The images of `Body.upNode` have equal runs against every oracle. -/
theorem Body.leqOver_upNode (x : Var) {b b' : Body S Imp} (h : Body.upNode x b = some b') :
    Body.LEqOver ρ b b' := by
  unfold Body.upNode at h
  split at h <;> (try split_ifs at h) <;> first | cases h | exact Body.leqOver_swapHead h

end LazyOver

/-! ## Soundness of lazy and eager draws over imports -/

section SoundLazy

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `lazify` over imports.** A package and the package `lazify x` returns realize
each other at distance `0` over every keyed game `K` of the imports. -/
theorem lazify_sound_over {P P' : Pkg S Imp I} (x : Var) (h : lazify x P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold lazify at h
  split_ifs at h
  cases h
  exact P.realizes_sysOver_of_leqOver ρ enc _
    (Body.leqOver_rw fun _ _ h => Body.leqOver_lazyNode x h) K

/-- **Soundness of `moveUp` over imports.** A package and the package `moveUp x` returns realize
each other at distance `0` over every keyed game `K` of the imports. -/
theorem moveUp_sound_over {P P' : Pkg S Imp I} (x : Var) (h : moveUp x P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold moveUp at h
  split_ifs at h
  cases h
  exact P.realizes_sysOver_of_leqOver ρ enc _
    (Body.leqOver_rw fun _ _ h => Body.leqOver_upNode x h) K

end SoundLazy

end CatCrypt.GameLang

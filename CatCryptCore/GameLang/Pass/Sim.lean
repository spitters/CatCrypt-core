/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Checked simulation certificates

A certificate checker in the manner of EasyCrypt's `sim`, where the invariant is given rather than
inferred: `checkSim c P P'` checks that the package `P'` is the package `P` with its bodies
renamed by the variable map of the certificate `c`, and `checkSim_sound` concludes that the two
games are indistinguishable with bound `0`.

The variable map of a certificate is a list of pairs `(x, y)`, read as the map sending `x` to the
`y` of its first pair and every other variable to itself; the checker requires it to be an
involution. The simulation relates a memory `m` of the left game to the memory whose array `y` is
the array `σ y` of `m` (`renMem`). The checker requires that the map fixes the draws of the first
activation, the arguments of every declaration and the variables of every guard, and refuses
bodies with a pattern match, a `find` or a `get`.

## Main results

* `Exp.ren`, `Body.ren`, `Body.renOk` — renaming of terms and bodies, and the bodies the checker
  accepts.
* `renMem`, `Exp.eval_ren`, `renMem_write` — the memory map of a renaming and its evaluation and
  write lemmas.
* `Body.sim_ren` — a body and its renaming simulate each other from related memories.
* `SimCert`, `checkSim`, `checkSim_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Renaming -/

mutual

/-- The term with every variable `x` replaced by `σ x`. -/
def Exp.ren (σ : Var → Var) : Exp S → Exp S
  | .var x ix => .var (σ x) (Exp.renList σ ix)
  | .idx i => .idx i
  | .cell c => .cell c
  | .isDef x ix => .isDef (σ x) (Exp.renList σ ix)
  | .app f args => .app f (Exp.renList σ args)

/-- `Exp.ren` on a list of terms. -/
def Exp.renList (σ : Var → Var) : List (Exp S) → List (Exp S)
  | [] => []
  | m :: ms => m.ren σ :: Exp.renList σ ms

end

/-- The body with every variable renamed by `σ`; a pattern match, a `find` and a `get` are left
unchanged (`Body.renOk` refuses them). -/
def Body.ren (σ : Var → Var) : Body S Imp → Body S Imp
  | .ret ms s => .ret (Exp.renList σ ms) s
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample (σ x) t (k.ren σ)
  | .assign x m k => .assign (σ x) (m.ren σ) (k.ren σ)
  | .setCell c m k => .setCell c (m.ren σ) (k.ren σ)
  | .ite c k₁ k₂ => .ite (c.ren σ) (k₁.ren σ) (k₂.ren σ)
  | .event e ms k => .event e (Exp.renList σ ms) (k.ren σ)
  | .insert t ms k => .insert t (Exp.renList σ ms) (k.ren σ)
  | .call xs q ms k => .call (xs.map σ) q (Exp.renList σ ms) (k.ren σ)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.ren σ) (b₀.ren σ)
  | .letPat p m k₁ k₂ => .letPat p m k₁ k₂
  | .find bs k => .find bs k
  | .get t ps c k₁ k₂ => .get t ps c k₁ k₂

/-- Whether a body has no pattern match, `find` or `get`. -/
def Body.renOk : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => k.renOk
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.renOk && k₂.renOk
  | .letPat .. | .find .. | .get .. => false

/-- The memory map of a renaming: the array `y` is the array `σ y` of the memory. -/
def renMem (σ : Var → Var) (m : Mem S) : Mem S := { m with arr := fun y => m.arr (σ y) }

section RenMem

variable {σ : Var → Var} (hσ : ∀ x, σ (σ x) = x) (m : Mem S) (ι : IdxEnv)

omit hσ m ι in
mutual

/-- A renamed term evaluates at the renamed memory as the term at the memory. -/
theorem Exp.eval_ren (hσ : ∀ x, σ (σ x) = x) (m : Mem S) (ι : IdxEnv) :
    ∀ e : Exp S, (e.ren σ).eval ((renMem σ m).env ι) = e.eval (m.env ι)
  | .var x ix => by
    rw [Exp.ren, Exp.eval, Exp.eval, Exp.evalList_ren hσ m ι ix]
    simp only [Mem.env, renMem, hσ]
  | .idx i => rfl
  | .cell c => rfl
  | .isDef x ix => by
    rw [Exp.ren, Exp.eval, Exp.eval, Exp.evalList_ren hσ m ι ix]
    simp only [Mem.env, renMem, hσ]
  | .app f args => by
    simp only [Exp.ren, Exp.eval, Exp.evalList_ren hσ m ι args]

/-- `Exp.eval_ren` on lists of terms. -/
theorem Exp.evalList_ren (hσ : ∀ x, σ (σ x) = x) (m : Mem S) (ι : IdxEnv) :
    ∀ ms : List (Exp S),
    Exp.evalList ((renMem σ m).env ι) (Exp.renList σ ms) = Exp.evalList (m.env ι) ms
  | [] => rfl
  | e :: ms => by
    simp only [Exp.renList, Exp.evalList, Exp.eval_ren hσ m ι e, Exp.evalList_ren hσ m ι ms]

end

include hσ in
/-- A write of a variable at the memory is the write of its image at the renamed memory. -/
theorem renMem_write (ĩ : List ℕ) (x : Var) (v : Val S) :
    renMem σ (m.write ĩ [(x, v)]) = (renMem σ m).write ĩ [(σ x, v)] := by
  cases m
  simp only [Mem.write, renMem, Mem.mk.injEq, and_true]
  funext y
  simp only [Function.update]
  grind

include hσ in
/-- Writes of variables fixed by the renaming commute with the renaming. -/
theorem renMem_write_fixed (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (∀ b ∈ bs, σ b.1 = b.1) →
      renMem σ (m.write ĩ bs) = (renMem σ m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    rw [show b :: bs = [b] ++ bs from rfl, Mem.write_append, Mem.write_append,
      renMem_write_fixed ĩ bs _ fun b' hb' => h b' (by simp [hb']), renMem_write hσ m ĩ b.1 b.2,
      h b (by simp)]

end RenMem

/-! ## Simulation of a renamed body -/

section SimRen

variable (ρ : ParamVal) {σ : Var → Var} (hσ : ∀ x, σ (σ x) = x)

include hσ in
/-- **Simulation of a renamed body.** A body accepted by `Body.renOk` and its renaming simulate
each other from a memory and its renaming. -/
theorem Body.sim_ren (ι : IdxEnv) : ∀ (b : Body S (ImpSig.empty S)), b.renOk = true →
    ∀ s : HSt S, Sim ρ (renMem σ) id (b.lower ρ ι) ((b.ren σ).lower ρ ι) s (renMem σ s.1, s.2)
  | .ret ms n, _, s => sim_read (Exp.evalList_ren hσ s.1 ι ms) (sim_pure _ rfl rfl)
  | .yield, _, s => sim_pure _ rfl rfl
  | .abort _, _, s => sim_event (sim_pure _ rfl rfl)
  | .sample x t k, hb, s => sim_sample fun v _ => sim_write (by
      have h := Body.sim_ren ι k hb (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)
      rwa [renMem_write hσ] at h)
  | .assign x m k, hb, s => sim_read (Exp.evalList_ren hσ s.1 ι [m]) (sim_write (by
      have h := Body.sim_ren ι k hb
        (s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)], s.2)
      rwa [renMem_write hσ] at h))
  | .setCell _ m k, hb, s => sim_read (Exp.evalList_ren hσ s.1 ι [m]) (sim_setCell
      (Body.sim_ren ι k hb _))
  | .ite c k₁ k₂, hb, s => by
    simp only [Body.renOk, Bool.and_eq_true] at hb
    refine sim_read (Exp.evalList_ren hσ s.1 ι [c]) ?_
    split
    · exact Body.sim_ren ι k₁ hb.1 s
    · exact Body.sim_ren ι k₂ hb.2 s
  | .event _ ms k, hb, s => sim_read (Exp.evalList_ren hσ s.1 ι ms)
      (sim_event (Body.sim_ren ι k hb _))
  | .insert _ ms k, hb, s => sim_read (Exp.evalList_ren hσ s.1 ι ms)
      (sim_insert (Body.sim_ren ι k hb _))
  | .call _ q _ _, _, _ => by cases q
  | .hybrid i n b₁ b₀, hb, s => by
    simp only [Body.renOk, Bool.and_eq_true] at hb
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_ren ι b₁ hb.1 s
    · exact Body.sim_ren ι b₀ hb.2 s
  | .letPat .., hb, _ => by simp [Body.renOk] at hb
  | .find .., hb, _ => by simp [Body.renOk] at hb
  | .get .., hb, _ => by simp [Body.renOk] at hb

end SimRen

/-! ## Certificates and the checker -/

/-- A simulation certificate: a variable map, as a list of pairs `(x, y)` sending `x` to `y`. -/
structure SimCert where
  /-- The pairs of the variable map; the first pair of a variable counts. -/
  ren : List (Var × Var)
  deriving DecidableEq

/-- The variable map of a certificate: `x` to the second component of its first pair, every
other variable to itself. -/
def SimCert.app (c : SimCert) (x : Var) : Var :=
  match c.ren.find? (·.1 == x) with
  | some p => p.2
  | none => x

/-- Whether the certificate has a pair for `x`. -/
def SimCert.moves (c : SimCert) (x : Var) : Bool := c.ren.any (·.1 == x)

/-- Whether the variable map of a certificate is an involution. -/
def SimCert.invB (c : SimCert) : Bool := c.ren.all fun p => c.app (c.app p.1) == p.1

/-- A variable without a pair is fixed. -/
theorem SimCert.app_of_moves_eq_false (c : SimCert) {x : Var} (h : c.moves x = false) :
    c.app x = x := by
  unfold SimCert.app
  have : c.ren.find? (·.1 == x) = none := by
    simp only [SimCert.moves, List.any_eq_false, beq_iff_eq] at h
    simp only [List.find?_eq_none, beq_iff_eq]
    exact h
  rw [this]

/-- The variable map of a certificate passing `SimCert.invB` is an involution. -/
theorem SimCert.app_app (c : SimCert) (h : c.invB = true) (x : Var) : c.app (c.app x) = x := by
  cases hf : c.ren.find? (·.1 == x) with
  | none =>
    have hx : c.app x = x := by unfold SimCert.app; rw [hf]
    rw [hx, hx]
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    have hpx : p.1 = x := by simpa using List.find?_some hf
    simp only [SimCert.invB, List.all_eq_true, beq_iff_eq] at h
    have := h p hp
    rwa [hpx] at this

/-- The side condition of `checkSim` on a declaration: its arguments are fixed, its body passes
`Body.renOk`, and no term of its guard reads a variable with a pair. -/
def SimCert.declOk (c : SimCert) (xs : List (Var × S.Ty)) (b : Body S Imp) (g : List (Exp S)) :
    Bool :=
  xs.all (fun xt => !c.moves xt.1) && b.renOk && g.all fun e => c.ren.all fun p => !e.occurs p.1

/-- **The certificate checker.** Whether the variable map of `c` is an involution fixing the
draws of the first activation, every declaration of `P` passes `SimCert.declOk`, and `P'` is
`P` with its bodies renamed by the map. -/
def checkSim (c : SimCert) (P P' : Pkg S Imp I) : Bool :=
  c.invB && P.init.all (fun xt => !c.moves xt.1) && P.allDecl c.declOk &&
    decide (P' = P.mapBody (Body.ren c.app))

/-- Safety with trivial predicates holds of every program. -/
theorem Prog.safe_true {σ D R : Type} (h : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ))
    {α : Type} : ∀ (p : Prog S Imp α) (s : σ),
      Prog.Safe h (fun _ _ => True) (fun _ _ => True) p s
  | .pure _, _ => trivial
  | .liftBind _ k, _ => ⟨trivial, fun r _ => Prog.safe_true h (k r.1) r.2⟩

/-- **Soundness of the certificate checker.** A game and a game the checker accepts with a
certificate are indistinguishable with bound `0`. -/
theorem checkSim_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (c : SimCert)
    (h : checkSim c G G' = true) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  simp only [checkSim, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hinv, hinit⟩, hall⟩, rfl⟩ := h
  have hσ := c.app_app hinv
  have hfix : ∀ x, c.moves x = false → c.app x = x := fun _ hx => c.app_of_moves_eq_false hx
  have hinit' : ∀ xt ∈ G.init, c.app xt.1 = xt.1 := fun xt hxt =>
    hfix _ (by simpa using (List.all_eq_true.1 hinit) xt hxt)
  refine Pkg.realizes_mapBody ρ enc G (Body.ren c.app) (renMem c.app) (fun _ => True) trivial
    rfl ?_ (fun _ _ _ _ _ _ _ => trivial) ?_
  · intro st _ o ĩ vs
    unfold Pkg.guardOk
    cases hgd : G.guard? ρ st.avail o ĩ with
    | none => rfl
    | some r =>
      obtain ⟨ι, g⟩ := r
      obtain ⟨xs, b, hd⟩ := Pkg.allDecl_guard? ρ _ G hall hgd
      simp only [SimCert.declOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hd
      dsimp only
      unfold Mem.guardHolds
      refine list_all_congr _ _ _ fun e he => ?_
      rw [Exp.eval_congr
        (e := (((renMem c.app st.mem).erase (G.init.map Prod.fst)).write ι.vals
          (G.argBinds ρ st.avail o ĩ vs)).env ι)
        (e' := ((st.mem.erase (G.init.map Prod.fst)).write ι.vals
          (G.argBinds ρ st.avail o ĩ vs)).env ι)
        rfl (by simp only [Mem.env, Mem.write_cell]; rfl) e fun y hy =>
          Mem.env_congr ι (Mem.write_arr_congr_at _ _ _ _ _ ?_)]
      have hy' : c.moves y = false := by
        simp only [SimCert.moves, List.any_eq_false, beq_iff_eq]
        rintro p hp rfl
        rw [hd.2 e he p hp] at hy
        cases hy
      by_cases hyi : y ∈ G.init.map Prod.fst <;> simp [Mem.erase, renMem, hyi, hfix y hy']
  · intro st o i a ι xs b _ hi
    obtain ⟨g, hd⟩ := Pkg.allDecl_inst? ρ _ G hall hi
    simp only [SimCert.declOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hd
    have hbs : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), c.app bv.1 = bv.1 := fun bv hbv => by
      obtain ⟨xt, hxt, hx⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
      rw [← hx]
      exact hfix _ (hd.1.1 xt hxt)
    have hcall : ∀ ML : Mem S, ∀ e,
        Sim ρ (renMem c.app) id (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
          fun _ => b.lower ρ ι)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
          fun _ => (b.ren c.app).lower ρ ι) (ML, e) (renMem c.app ML, e) := by
      intro ML e
      refine sim_write ?_
      rw [← renMem_write_fixed hσ ι.vals _ ML hbs]
      exact Body.sim_ren ρ hσ ι b hd.1.2 _
    unfold Pkg.callProg
    cases hstarted : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Pkg.initProg
      exact sim_initFold (G.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
        (Rel := fun ML MR => MR = renMem c.app ML)
        (fun ML MR y v hy hr => by
          rw [hr, renMem_write_fixed hσ [] [(y, v)] ML (by
            obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hy
            simpa using hinit' xt hxt)])
        (fun ML MR e hr _ => by
          rw [hr]
          exact hcall ML e)
        G.init st.mem (renMem c.app st.mem) [] (fun xt hxt => List.mem_map_of_mem hxt) rfl
        (Prog.safe_true _ _ _)
    · simp only [↓reduceIte]
      exact hcall st.mem []

end CatCrypt.GameLang

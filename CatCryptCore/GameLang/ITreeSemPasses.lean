/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ITreeSem
public import CatCryptCore.GameLang.Pass.Swap

/-!
# Game passes through the interaction-tree semantics

The exchange pass `swap` of the game language, proved sound through the trees of packages
(`GameLang/ITreeSem.lean`) and the equations of the handler `opRun` of the effects of a game.

Two effects commute under the handler (`OpComm`) when running them in either order gives the same
distribution for every continuation. Draws commute with draws, reads and writes; reads commute with
reads, and with writes of variables they do not read; writes of distinct variables commute
(`opComm_*`). Commuting effects give programs with equal runs in either order
(`ProgEq.liftBind_comm`), and each exchange of `Body.swapHead` is a composite of four such
commutations (`Body.swapHead_leq_of_opComm`).

The exchange does not keep the lowerings of the bodies, so the trees of a package and of its
image differ: the tree emits the effects of a body one per layer, in the order of the body. The
two trees agree on activations instead. The activation of the tree of a package at a waiting seed
is the image of the run of the call program of the instance (`Pkg.treeAct_idle`, with the
distribution `Pkg.actDist` over seeds, memories and outputs). Two families of trees indexed by
seeds whose activations are images of one distribution over seeds realize each other at distance
`0` (`realizes_treeSys_of_act`). Body maps into bodies with equal runs keep `Pkg.actDist`
(`Pkg.actDist_mapBody`), so the systems of the two trees realize each other
(`Pkg.realizes_treeSys_mapBody`), and with adequacy (`Pkg.realizes_treeSys`) so do the games
(`Pkg.realizes_of_leq_tree`, `swap_sound_of_tree`).

## Main definitions

* `OpComm` — two effects commuting under the handler.
* `Pkg.actDist` — the activation of a package at a seed, a memory and a call.

## Main results

* `opRun_sample`, `opRun_read`, `opRun_write` — the handler at draws, reads and writes.
* `opComm_sample_sample`, `opComm_sample_write`, `opComm_sample_read`, `opComm_read_read`,
  `opComm_write_read`, `opComm_write_write`, `OpComm.symm` — commutation equations.
* `ProgEq.liftBind_comm`, `ProgEq.bind_right` — commuting effects and continuations.
* `Body.swapHead_leq_of_opComm`, `Body.leq_swapAt_of_opComm` — the exchanges from the equations.
* `Pkg.treeAct_idle`, `realizes_treeSys_of_act`, `Pkg.actDist_mapBody`,
  `Pkg.realizes_treeSys_mapBody`, `Pkg.realizes_of_leq_tree` — activations of trees.
* `swap_sound_of_tree` — soundness of `swap` through the trees, the statement of `swap_sound`.

## References

* Plotkin, Power, *Algebraic operations and generic effects*, Appl. Categ. Struct. 2003.
* Plotkin, Pretnar, *Handlers of algebraic effects*, ESOP 2009.
* Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, *Interaction Trees*, POPL 2020.
* Barthe, Grégoire, Zanella-Béguelin, *Formal certification of code-based cryptographic proofs*
  (the `swap` rule), POPL 2009.

Search words: interaction tree, effect handler, commutation of effects, swap, exchange,
activation, adequacy, game pass, equational theory.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## The handler at draws, reads and writes -/

section Handler

variable (ρ : ParamVal)

/-- The handler at a draw: the default distribution of the type, the state unchanged. -/
theorem opRun_sample (t : S.Ty) (h : HSt S) :
    opRun ρ (.sample t : CvOp S (ImpSig.empty S)) h = (S.dist t).bind fun v =>
      (PMF.pure (v, h) : PMF ((CvOp.sample (Imp := ImpSig.empty S) t).Res × HSt S)) := by
  simp [opRun, memH, OracleAdv.run, PMF.map_bind, PMF.pure_map]

/-- The handler at a read: the values of the terms, the state unchanged. -/
theorem opRun_read (ms : List (Exp S)) (ι : IdxEnv) (h : HSt S) :
    opRun ρ (.read ms ι : CvOp S (ImpSig.empty S)) h =
      (PMF.pure (Exp.evalList (h.1.env ι) ms, h) :
        PMF ((CvOp.read (Imp := ImpSig.empty S) ms ι).Res × HSt S)) := by
  simp [opRun, memH, OracleAdv.run, PMF.pure_map]

/-- The handler at a write: the memory written, the events unchanged. -/
theorem opRun_write (ĩ : List ℕ) (bs : List (Var × Val S)) (h : HSt S) :
    opRun ρ (.write ĩ bs : CvOp S (ImpSig.empty S)) h =
      (PMF.pure ((), (h.1.write ĩ bs, h.2)) :
        PMF ((CvOp.write (Imp := ImpSig.empty S) ĩ bs).Res × HSt S)) := by
  simp [opRun, memH, OracleAdv.run, PMF.pure_map]

/-- **Two effects commute under the handler**: running them in either order, followed by any
continuation of their results and the final state, gives the same distribution. -/
def OpComm (op₁ op₂ : CvOp S (ImpSig.empty S)) : Prop :=
  ∀ (β : Type) (h : HSt S) (f : op₁.Res → op₂.Res → HSt S → PMF β),
    ((opRun ρ op₁ h).bind fun x => (opRun ρ op₂ x.2).bind fun y => f x.1 y.1 y.2) =
      (opRun ρ op₂ h).bind fun y => (opRun ρ op₁ y.2).bind fun x => f x.1 y.1 x.2

variable {ρ}

/-- Commutation is symmetric. -/
theorem OpComm.symm {op₁ op₂ : CvOp S (ImpSig.empty S)} (hc : OpComm ρ op₁ op₂) :
    OpComm ρ op₂ op₁ :=
  fun β h f => (hc β h fun a b s => f b a s).symm

variable (ρ)

/-- Two draws commute. -/
theorem opComm_sample_sample (t u : S.Ty) : OpComm ρ (.sample t) (.sample u) := by
  intro β h f
  simp only [opRun_sample, PMF.bind_bind, PMF.pure_bind]
  exact PMF.bind_comm _ _ _

/-- A draw commutes with a write. -/
theorem opComm_sample_write (t : S.Ty) (ĩ : List ℕ) (bs : List (Var × Val S)) :
    OpComm ρ (.sample t) (.write ĩ bs) := by
  intro β h f
  simp only [opRun_sample, opRun_write, PMF.bind_bind, PMF.pure_bind]

/-- A draw commutes with a read. -/
theorem opComm_sample_read (t : S.Ty) (ms : List (Exp S)) (ι : IdxEnv) :
    OpComm ρ (.sample t) (.read ms ι) := by
  intro β h f
  simp only [opRun_sample, opRun_read, PMF.bind_bind, PMF.pure_bind]

/-- Two reads commute. -/
theorem opComm_read_read (ms ms' : List (Exp S)) (ι : IdxEnv) :
    OpComm ρ (.read ms ι) (.read ms' ι) := by
  intro β h f
  simp only [opRun_read, PMF.pure_bind]

/-- A write of a variable commutes with a read of terms that do not read it. -/
theorem opComm_write_read (ι : IdxEnv) (ĩ : List ℕ) (x : Var) (v : Val S) (ms : List (Exp S))
    (hx : Exp.occursList x ms = false) :
    OpComm ρ (.write ĩ [(x, v)]) (.read ms ι) := by
  intro β h f
  simp only [opRun_read, opRun_write, PMF.pure_bind, Exp.evalList_write_other _ _ _ _ _ _ hx]

/-- Writes of distinct variables at the same indices commute. -/
theorem opComm_write_write (ĩ : List ℕ) {x y : Var} (hxy : x ≠ y) (v w : Val S) :
    OpComm ρ (.write ĩ [(x, v)]) (.write ĩ [(y, w)]) := by
  intro β h f
  simp only [opRun_write, PMF.pure_bind, Mem.write_swap _ _ hxy]

end Handler

/-! ## Programs from the commutation equations -/

section Programs

variable {ρ : ParamVal} {α : Type}

/-- **Commuting effects give programs with equal runs in either order.** -/
theorem ProgEq.liftBind_comm {op₁ op₂ : CvOp S (ImpSig.empty S)} (hc : OpComm ρ op₁ op₂)
    (k : op₁.Res → op₂.Res → Prog S (ImpSig.empty S) α) :
    ProgEq ρ (.liftBind op₁ fun r₁ => .liftBind op₂ fun r₂ => k r₁ r₂)
      (.liftBind op₂ fun r₂ => .liftBind op₁ fun r₁ => k r₁ r₂) := by
  intro s
  have e₁ : (fun x : op₁.Res × HSt S => runL ρ (.liftBind op₂ fun r₂ => k x.1 r₂) x.2) =
      fun x => (opRun ρ op₂ x.2).bind fun y => runL ρ (k x.1 y.1) y.2 :=
    funext fun x => runL_liftBind ρ op₂ _ x.2
  have e₂ : (fun y : op₂.Res × HSt S => runL ρ (.liftBind op₁ fun r₁ => k r₁ y.1) y.2) =
      fun y => (opRun ρ op₁ y.2).bind fun x => runL ρ (k x.1 y.1) x.2 :=
    funext fun y => runL_liftBind ρ op₁ _ y.2
  erw [runL_liftBind, runL_liftBind, e₁, e₂]
  exact hc _ s fun r₁ r₂ h => runL ρ (k r₁ r₂) h

/-- Equal runs of the continuations give equal runs of a bind. -/
theorem ProgEq.bind_right {β : Type} (p : Prog S (ImpSig.empty S) β)
    {f g : β → Prog S (ImpSig.empty S) α} (h : ∀ b, ProgEq ρ (f b) (g b)) :
    ProgEq ρ (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) := by
  induction p with
  | pure b => exact h b
  | liftBind op k ih => exact ProgEq.liftBind op ih

/-- Equal runs are symmetric. -/
theorem ProgEq.symm {p q : Prog S (ImpSig.empty S) α} (h : ProgEq ρ p q) : ProgEq ρ q p :=
  fun s => (h s).symm

end Programs

/-! ## The exchanges of `swap` from the equations -/

section Swap

variable {ρ : ParamVal}

/-- Two draws of distinct variables exchanged: four commutations of draws and writes. -/
theorem Body.leq_swap_ss_of_opComm {x y : Var} (t u : S.Ty) (k : Body S (ImpSig.empty S))
    (hxy : x ≠ y) :
    Body.LEq ρ (.sample x t (.sample y u k)) (.sample y u (.sample x t k)) := by
  intro ι
  let K := k.lower ρ ι
  exact ((ProgEq.liftBind _ fun v => ProgEq.liftBind_comm (opComm_sample_write ρ u _ _).symm
      fun _ w => .liftBind (CvOp.write ι.vals [(y, ⟨u, w⟩)]) fun _ => K).trans
    ((ProgEq.liftBind_comm (opComm_sample_sample ρ t u) fun v w =>
      .liftBind (CvOp.write ι.vals [(x, ⟨t, v⟩)]) fun _ =>
        .liftBind (CvOp.write ι.vals [(y, ⟨u, w⟩)]) fun _ => K).trans
    ((ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ =>
      ProgEq.liftBind_comm (opComm_write_write ρ ι.vals hxy _ _) fun _ _ => K).trans
    (ProgEq.liftBind _ fun _ => ProgEq.liftBind_comm (opComm_sample_write ρ t _ _) fun v _ =>
      .liftBind (CvOp.write ι.vals [(x, ⟨t, v⟩)]) fun _ => K))))

/-- A draw and a following assignment that does not read it, exchanged. -/
theorem Body.leq_swap_sa_of_opComm {x y : Var} (t : S.Ty) (m : Exp S)
    (k : Body S (ImpSig.empty S)) (hxy : x ≠ y) (hm : m.occurs x = false) :
    Body.LEq ρ (.sample x t (.assign y m k)) (.assign y m (.sample x t k)) := by
  intro ι
  let K := k.lower ρ ι
  have hx : Exp.occursList x [m] = false := by simp [Exp.occursList, hm]
  exact ((ProgEq.liftBind (CvOp.sample t) fun (v : S.Car t) =>
      ProgEq.liftBind_comm (opComm_write_read ρ ι ι.vals x ⟨t, v⟩ [m] hx) fun _ vs =>
        .liftBind (CvOp.write ι.vals [(y, vs.headD S.dfltVal)]) fun _ => K).trans
    ((ProgEq.liftBind_comm (opComm_sample_read ρ t [m] ι) fun v vs =>
      .liftBind (CvOp.write ι.vals [(x, ⟨t, v⟩)]) fun _ =>
        .liftBind (CvOp.write ι.vals [(y, vs.headD S.dfltVal)]) fun _ => K).trans
    ((ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ =>
      ProgEq.liftBind_comm (opComm_write_write ρ ι.vals hxy _ _) fun _ _ => K).trans
    (ProgEq.liftBind _ fun _ => ProgEq.liftBind_comm (opComm_sample_write ρ t _ _) fun v _ =>
      .liftBind (CvOp.write ι.vals [(x, ⟨t, v⟩)]) fun _ => K))))

/-- An assignment and a following draw of a variable it does not read, exchanged. -/
theorem Body.leq_swap_as_of_opComm {x y : Var} (m : Exp S) (u : S.Ty)
    (k : Body S (ImpSig.empty S)) (hxy : x ≠ y) (hm : m.occurs y = false) :
    Body.LEq ρ (.assign x m (.sample y u k)) (.sample y u (.assign x m k)) := by
  intro ι
  let K := k.lower ρ ι
  have hy : Exp.occursList y [m] = false := by simp [Exp.occursList, hm]
  exact ((ProgEq.liftBind _ fun _ =>
      ProgEq.liftBind_comm (opComm_sample_write ρ u _ _).symm fun _ w =>
        .liftBind (CvOp.write ι.vals [(y, ⟨u, w⟩)]) fun _ => K).trans
    ((ProgEq.liftBind_comm (opComm_sample_read ρ u [m] ι).symm fun vs w =>
      .liftBind (CvOp.write ι.vals [(x, vs.headD S.dfltVal)]) fun _ =>
        .liftBind (CvOp.write ι.vals [(y, ⟨u, w⟩)]) fun _ => K).trans
    ((ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ =>
      ProgEq.liftBind_comm (opComm_write_write ρ ι.vals hxy _ _) fun _ _ => K).trans
    (ProgEq.liftBind _ fun w =>
      ProgEq.liftBind_comm (opComm_write_read ρ ι ι.vals y ⟨u, w⟩ [m] hy).symm fun vs _ =>
        .liftBind (CvOp.write ι.vals [(x, vs.headD S.dfltVal)]) fun _ => K))))

/-- Two assignments of distinct variables, neither term reading the other variable, exchanged. -/
theorem Body.leq_swap_aa_of_opComm {x y : Var} (m m' : Exp S) (k : Body S (ImpSig.empty S))
    (hxy : x ≠ y) (hm' : m'.occurs x = false) (hm : m.occurs y = false) :
    Body.LEq ρ (.assign x m (.assign y m' k)) (.assign y m' (.assign x m k)) := by
  intro ι
  let K := k.lower ρ ι
  have hx : Exp.occursList x [m'] = false := by simp [Exp.occursList, hm']
  have hy : Exp.occursList y [m] = false := by simp [Exp.occursList, hm]
  exact ((ProgEq.liftBind (CvOp.read [m] ι) fun (vs : List (Val S)) =>
      ProgEq.liftBind_comm (opComm_write_read ρ ι ι.vals x (vs.headD S.dfltVal) [m'] hx)
        fun _ vs' => .liftBind (CvOp.write ι.vals [(y, vs'.headD S.dfltVal)]) fun _ => K).trans
    ((ProgEq.liftBind_comm (opComm_read_read ρ [m] [m'] ι) fun vs vs' =>
      .liftBind (CvOp.write ι.vals [(x, vs.headD S.dfltVal)]) fun _ =>
        .liftBind (CvOp.write ι.vals [(y, vs'.headD S.dfltVal)]) fun _ => K).trans
    ((ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ =>
      ProgEq.liftBind_comm (opComm_write_write ρ ι.vals hxy _ _) fun _ _ => K).trans
    (ProgEq.liftBind _ fun vs' =>
      ProgEq.liftBind_comm
        (opComm_write_read ρ ι ι.vals y (vs'.headD S.dfltVal) [m] hy).symm fun vs _ =>
          .liftBind (CvOp.write ι.vals [(x, vs.headD S.dfltVal)]) fun _ => K))))

/-- **An exchange from the commutation equations.** A body and the body with its first two
instructions exchanged by `Body.swapHead` have equal runs. -/
theorem Body.swapHead_leq_of_opComm {b b' : Body S (ImpSig.empty S)} (h : b.swapHead = some b') :
    Body.LEq ρ b b' := by
  unfold Body.swapHead at h
  split at h <;> (try split_ifs at h with hc) <;> cases h
  · exact Body.leq_swap_ss_of_opComm _ _ _ hc
  · exact Body.leq_swap_sa_of_opComm _ _ _ hc.1 hc.2
  · exact Body.leq_swap_as_of_opComm _ _ _ hc.1 hc.2
  · exact Body.leq_swap_aa_of_opComm _ _ _ hc.1 hc.2.1 hc.2.2

/-- An exchange at a path, from the commutation equations, keeps the runs. -/
theorem Body.leq_swapAt_of_opComm :
    ∀ (p : Path) (b : Body S (ImpSig.empty S)), Body.LEq ρ b (b.swapAt p)
  | [], b => tryNode_leq (fun _ _ h => Body.swapHead_leq_of_opComm h) b
  | n :: p, b => by
    rw [Body.swapAt]
    split
    · rename_i c hc
      exact Body.leq_setChild b n c _ hc (Body.leq_swapAt_of_opComm p c)
    · exact Body.LEq.refl ρ b

end Swap

/-! ## Activations of trees -/

section Act

variable (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)

/-- **The activation of a package** at the seed `s`, the memory `m` and the call `a`: a refused
call keeps the seed and the memory and outputs nothing; an accepted call runs the call program of
the instance from `m`, and gives the seed after the call, the final memory and the output. -/
noncomputable def Pkg.actDist (s : TreeSt I) (m : Mem S) (a : CvCall I) :
    PMF ((TreeSt I × Mem S) × CvOut I) :=
  if s.stopped || s.used a.1 a.2.1 then PMF.pure ((s, m), (none, []))
  else
    match G.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1), G.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1)
    with
    | some (ι, xs, b), some (ιg, g) =>
      if ((m.erase (G.init.map Prod.fst)).write ιg.vals
          ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g then
        (runL ρ (G.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, [])).map fun x =>
          ((s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, x.1.2.1), enc.outMsg a x.1.1 x.1.2.2)
      else PMF.pure ((s, m), (none, []))
    | _, _ => PMF.pure ((s, m), (none, []))

/-- A call whose dispatch sends the empty output is refused by the tree. -/
theorem Pkg.treeAct_of_refuse (s : TreeSt I) (m : Mem S) (a : CvCall I)
    (hd : G.treeNext ρ enc (s, .dispatch a) =
      ⟨.query (.inr (.send (none, []))), fun _ => (s, .idle)⟩) :
    TreeAct ρ (G.tree ρ enc (s, .idle)) m a
      (PMF.pure ((G.tree ρ enc (s, .idle), m), ((none, []) : CvOut I))) := by
  refine ⟨fun a => G.tree ρ enc (s, .dispatch a), _, G.shape'_tree ρ enc _,
    SegRun.send (o := ((none, []) : CvOut I)) (k := fun _ => G.tree ρ enc (s, .idle)) _
      (G.shape'_tree_dispatch_refuse ρ enc s a hd), ?_⟩
  rw [PMF.pure_map]

/-- **The activation of a tree at a waiting seed** is the image of the activation of the
package under the trees at the seeds after the call. -/
theorem Pkg.treeAct_idle (s : TreeSt I) (m : Mem S) (a : CvCall I) :
    TreeAct ρ (G.tree ρ enc (s, .idle)) m a
      ((G.actDist ρ enc s m a).map fun y => ((G.tree ρ enc (y.1.1, .idle), y.1.2), y.2)) := by
  have hpure : (PMF.pure ((s, m), ((none, []) : CvOut I))).map
      (fun y => ((G.tree ρ enc (y.1.1, .idle), y.1.2), y.2)) =
      PMF.pure ((G.tree ρ enc (s, .idle), m), ((none, []) : CvOut I)) := PMF.pure_map _ _
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · have he : G.actDist ρ enc s m a = PMF.pure ((s, m), (none, [])) := by
      simp [Pkg.actDist, hsu]
    rw [he, hpure]
    exact G.treeAct_of_refuse ρ enc s m a (by simp [Pkg.treeNext, hsu])
  have hsu' : (s.stopped || s.used a.1 a.2.1) = false := by simpa using hsu
  rcases hi : G.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · have he : G.actDist ρ enc s m a = PMF.pure ((s, m), (none, [])) := by
      simp [Pkg.actDist, hsu', hi]
    rw [he, hpure]
    exact G.treeAct_of_refuse ρ enc s m a (by simp [Pkg.treeNext, hsu', hi])
  rcases hg : G.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · have he : G.actDist ρ enc s m a = PMF.pure ((s, m), (none, [])) := by
      simp [Pkg.actDist, hsu', hi, hg]
    rw [he, hpure]
    exact G.treeAct_of_refuse ρ enc s m a (by simp [Pkg.treeNext, hsu', hi, hg])
  have hdisp := G.shape'_tree_dispatch_guard ρ enc hsu' hi hg
  by_cases hok : ((m.erase (G.init.map Prod.fst)).write ιg.vals
      ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g = true
  · have he : G.actDist ρ enc s m a =
        (runL ρ (G.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, [])).map fun x =>
          ((s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, x.1.2.1),
            enc.outMsg a x.1.1 x.1.2.2) := by
      simp [Pkg.actDist, hsu', hi, hg, hok]
    have hseg := G.segRun_run ρ enc s a ι
      (G.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, []) [] rfl
    refine ⟨fun a => G.tree ρ enc (s, .dispatch a), _, G.shape'_tree ρ enc _,
      SegRun.guard _ hdisp (by simpa [hok] using hseg), ?_⟩
    rw [he, PMF.map_comp, PMF.map_comp]
    rfl
  · have he : G.actDist ρ enc s m a = PMF.pure ((s, m), (none, [])) := by
      simp [Pkg.actDist, hsu', hi, hg, hok]
    rw [he, hpure]
    refine ⟨fun a => G.tree ρ enc (s, .dispatch a),
      PMF.pure ((((none, []) : CvOut I), G.tree ρ enc (s, .idle)), (m, [])),
      G.shape'_tree ρ enc _, SegRun.guard _ hdisp ?_, ?_⟩
    · simp only [hok]
      exact SegRun.send (o := ((none, []) : CvOut I)) (k := fun _ => G.tree ρ enc (s, .idle)) _
        (G.shape'_tree ρ enc _)
    · rw [PMF.pure_map]

end Act

/-! ## Realization from activations -/

section Realize

variable (ρ : ParamVal)

/-- **Trees with coupled activations.** Two families `Φ`, `Ψ` of trees indexed by seeds `X`,
whose activations at a seed and a memory `m` (for `Ψ`, its image `F m`) are the images of one
distribution `ν` over seeds, memories and outputs, give systems that realize each other at
distance `0`. -/
theorem realizes_treeSys_of_act {X : Type} (Φ Ψ : X → GTree S I) (F : Mem S → Mem S)
    (ν : X × Mem S → CvCall I → PMF ((X × Mem S) × CvOut I)) (x₀ : X) (m₀ : Mem S)
    (hΦ : ∀ y a, TreeAct ρ (Φ y.1) y.2 a ((ν y a).map fun z => ((Φ z.1.1, z.1.2), z.2)))
    (hΨ : ∀ y a, TreeAct ρ (Ψ y.1) (F y.2) a ((ν y a).map fun z => ((Ψ z.1.1, F z.1.2), z.2))) :
    Realizes (treeSys ρ (Φ x₀) m₀) (treeSys ρ (Ψ x₀) (F m₀)) fun _ _ => 0 := by
  let Q : Sys (X × Mem S) (CvCall I) (CvOut I) :=
    { init := (x₀, m₀), step := fun y a => liftPMF (ν y a) }
  have h₁ : Realizes Q (treeSys ρ (Φ x₀) m₀) fun _ _ => 0 :=
    realizes_zero_of_stepMap _ _ (fun y => (Φ y.1, y.2)) rfl fun y a =>
      (spcomp_map_liftPMF _ _).trans (treeSys_step_of_act (hΦ y a)).symm
  have h₂ : Realizes Q (treeSys ρ (Ψ x₀) (F m₀)) fun _ _ => 0 :=
    realizes_zero_of_stepMap _ _ (fun y => (Ψ y.1, F y.2)) rfl fun y a =>
      (spcomp_map_liftPMF _ _).trans (treeSys_step_of_act (hΨ y a)).symm
  intro ζ
  simpa using (h₁ ζ).symm.triangle (h₂ ζ)

variable (enc : ExportEnc S I)

/-- The call program of an instance of a package with its bodies mapped into bodies with equal
runs has equal runs. -/
theorem Pkg.progEq_callProg_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hT : ∀ b, Body.LEq ρ b (T b))
    (started : Bool) (ι : IdxEnv) (xs : List (Var × S.Ty)) (vs : List (Val S))
    (b : Body S (ImpSig.empty S)) :
    ProgEq ρ (G.callProg ρ started ι xs vs b) ((G.mapBody T).callProg ρ started ι xs vs (T b)) :=
  ProgEq.bind_right _ fun _ => ProgEq.liftBind _ fun _ => hT b ι

/-- **Body maps into bodies with equal runs keep the activations.** -/
theorem Pkg.actDist_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hT : ∀ b, Body.LEq ρ b (T b)) :
    (G.mapBody T).actDist ρ enc = G.actDist ρ enc := by
  funext s m a
  unfold Pkg.actDist
  rw [Pkg.inst?_mapBody, Pkg.guard?_mapBody]
  rcases G.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩ <;>
    rcases G.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩ <;> try rfl
  simp only [Option.map_some]
  rw [← G.progEq_callProg_mapBody ρ T hT]
  rfl

/-- **The trees of a game and of its bodies mapped into bodies with equal runs** give systems
that realize each other at distance `0`. -/
theorem Pkg.realizes_treeSys_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hT : ∀ b, Body.LEq ρ b (T b)) :
    Realizes (treeSys ρ (G.tree ρ enc (G.treeInit, .idle)) G.initMem)
      (treeSys ρ ((G.mapBody T).tree ρ enc ((G.mapBody T).treeInit, .idle))
        (G.mapBody T).initMem) fun _ _ => 0 :=
  realizes_treeSys_of_act ρ (fun s => G.tree ρ enc (s, .idle))
    (fun s => (G.mapBody T).tree ρ enc (s, .idle)) id (fun y a => G.actDist ρ enc y.1 y.2 a)
    G.treeInit G.initMem (fun y a => G.treeAct_idle ρ enc y.1 y.2 a) fun y a => by
      have h := (G.mapBody T).treeAct_idle ρ enc y.1 y.2 a
      rw [G.actDist_mapBody ρ enc T hT] at h
      exact h

/-- **Realization from bodies with equal runs, through the trees.** A game and the game with its
bodies mapped into bodies with equal runs realize each other at distance `0`: adequacy of each
game and the coupled activations of their trees. -/
theorem Pkg.realizes_of_leq_tree (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hT : ∀ b, Body.LEq ρ b (T b)) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  have h₁ := G.realizes_treeSys ρ enc
  have h₂ := G.realizes_treeSys_mapBody ρ enc T hT
  have h₃ := (G.mapBody T).realizes_treeSys ρ enc
  intro ζ
  simpa using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ).symm

/-- **Soundness of `swap` through the trees**: the exchanges from the commutation equations of
the handler, and the coupled activations of the trees. The statement is that of core
`swap_sound`; the proof goes through the tree semantics instead of `Pkg.den`. -/
theorem swap_sound_of_tree {G G' : Game S I} (p : Path) (h : swap p G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold swap at h
  split_ifs at h
  cases h
  exact Pkg.realizes_of_leq_tree ρ enc G _ (Body.leq_swapAt_of_opComm p)

end Realize

end CatCrypt.GameLang

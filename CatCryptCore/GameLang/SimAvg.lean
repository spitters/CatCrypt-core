/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody
public import CatCryptCore.GameLang.Pass.DropBranch

/-!
# Simulation by an average of runs

A body that draws a value lazily, at a point of its run, is related to the bodies that read the
value from a table drawn before the run: the run of the left program is the average, over a value
`v` drawn from `μ`, of the runs of the right programs at `v` (`SimAvg`). The rules follow the
programs instruction by instruction, as those of `Sim` (core `GameLang/Pass/Exact.lean`): reads,
writes and `find`s the right programs do alike at every `v` (`simAvg_read`, `simAvg_write`,
`simAvg_find`, where the average commutes with the draws of the `find`), and the draw of the left
program at the value of the average (`simAvg_sample`); a simulation at every value whose right side
does not depend on the value is an average (`simAvg_of_sim`).

This is the form of a call of CryptoVerif's replicated group that draws `x[i]` lazily against the
eager form that reads `x[i]` off a uniform table: the draw in a branch of a `find` is the average,
over the entry of the table at the slot of the call, of the reads of that entry.

## Main results

* `SimAvg` — the run of a left program as an average of runs of right programs.
* `simAvg_of_sim`, `simAvg_read`, `simAvg_readL`, `simAvg_write`, `simAvg_writeL`, `simAvg_find`,
  `simAvg_sample` — its rules.
* `Branches.sim_lowerAt_erase`, `Branches.query_not_occurs` — branches of a `find` without a
  variable run alike from memories that agree outside it, and their conditions do not read it.
* `simAvg_find_sample` — a `find` whose else branch draws `x` is the average, over the value of
  the draw, of the `find` that reads `x` off a table instead.
* `Body.drawToRead`, `Body.drawToRead_find_sample` — the eager form of a body that draws in the
  else branch of its `find`.
* `Pkg.den_body_mapBody_avg` — a call of a game as the average of the calls of the game with its
  bodies mapped, from an average of its call programs (the form of `Pkg.den_body_mapBody`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

section SimAvg

variable (ρ : ParamVal)

/-- **Simulation by an average.** The run of `pL` from `sL`, with the memory mapped by `FL`, is
the average over `v` drawn from `μ` of the runs of `pR v` from `sR v`, with the memory mapped by
`FR`. -/
def SimAvg (FL FR : Mem S → Mem S) {α V : Type} (μ : PMF V) (pL : Prog S (ImpSig.empty S) α)
    (pR : V → Prog S (ImpSig.empty S) α) (sL : HSt S) (sR : V → HSt S) : Prop :=
  (runL ρ pL sL).map (fun r => (r.1.1, FL r.1.2.1, r.1.2.2)) =
    μ.bind fun v => (runL ρ (pR v) (sR v)).map (fun r => (r.1.1, FR r.1.2.1, r.1.2.2))

variable {ρ} {FL FR : Mem S → Mem S} {α V : Type} {μ : PMF V}

/-- A simulation at every value, against right programs that do not depend on it, is an
average. -/
theorem simAvg_of_sim {pL pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR pL pR sL sR) :
    SimAvg ρ FL FR μ pL (fun _ => pR) sL (fun _ => sR) := by
  unfold SimAvg
  rw [PMF.bind_const]
  exact h

/-- Average at reads with equal values at every value of the average. -/
theorem simAvg_read {msL msR : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S (ImpSig.empty S) α}
    {kR : V → List (Val S) → Prog S (ImpSig.empty S) α} {sL : HSt S} {sR : V → HSt S}
    (he : ∀ v, Exp.evalList ((sR v).1.env ι) msR = Exp.evalList (sL.1.env ι) msL)
    (h : SimAvg ρ FL FR μ (kL (Exp.evalList (sL.1.env ι) msL))
      (fun v => kR v (Exp.evalList (sL.1.env ι) msL)) sL sR) :
    SimAvg ρ FL FR μ (.liftBind (CvOp.read msL ι) kL)
      (fun v => .liftBind (CvOp.read msR ι) (kR v)) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.read msL ι) kL : Prog S (ImpSig.empty S) α) sL =
      runL ρ (kL (Exp.evalList (sL.1.env ι) msL)) sL := rfl
  have h2 : ∀ v, runL ρ (.liftBind (CvOp.read msR ι) (kR v) : Prog S (ImpSig.empty S) α) (sR v) =
      runL ρ (kR v (Exp.evalList (sL.1.env ι) msL)) (sR v) := fun v => by
    rw [← he v]
    rfl
  unfold SimAvg
  simp only [h1, h2]
  exact h

/-- Average at a read of the left program only. -/
theorem simAvg_readL {ms : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S (ImpSig.empty S) α} {pR : V → Prog S (ImpSig.empty S) α}
    {sL : HSt S} {sR : V → HSt S}
    (h : SimAvg ρ FL FR μ (kL (Exp.evalList (sL.1.env ι) ms)) pR sL sR) :
    SimAvg ρ FL FR μ (.liftBind (CvOp.read ms ι) kL) pR sL sR := h

/-- Average at writes. -/
theorem simAvg_write {ĩL ĩR : List ℕ} {bsL : List (Var × Val S)} {bsR : V → List (Var × Val S)}
    {kL : Unit → Prog S (ImpSig.empty S) α} {kR : V → Unit → Prog S (ImpSig.empty S) α}
    {sL : HSt S} {sR : V → HSt S}
    (h : SimAvg ρ FL FR μ (kL ()) (fun v => kR v ()) (sL.1.write ĩL bsL, sL.2)
      (fun v => ((sR v).1.write ĩR (bsR v), (sR v).2))) :
    SimAvg ρ FL FR μ (.liftBind (CvOp.write ĩL bsL) kL)
      (fun v => .liftBind (CvOp.write ĩR (bsR v)) (kR v)) sL sR := h

/-- Average at a write of the left program only. -/
theorem simAvg_writeL {ĩ : List ℕ} {bs : List (Var × Val S)}
    {kL : Unit → Prog S (ImpSig.empty S) α} {pR : V → Prog S (ImpSig.empty S) α}
    {sL : HSt S} {sR : V → HSt S}
    (h : SimAvg ρ FL FR μ (kL ()) pR (sL.1.write ĩ bs, sL.2) sR) :
    SimAvg ρ FL FR μ (.liftBind (CvOp.write ĩ bs) kL) pR sL sR := h

/-- **Average at `find`s.** When the right `find` has, at every value of the average, the
distribution of the left one, the average commutes with its draw. -/
theorem simAvg_find {qL qR : FindQ S} {ι : IdxEnv}
    {kL : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α}
    {kR : V → Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α} {sL : HSt S} {sR : V → HSt S}
    (hq : ∀ v, qR.dist ρ (sR v).1 ι = qL.dist ρ sL.1 ι)
    (h : ∀ r ∈ (qL.dist ρ sL.1 ι).support, SimAvg ρ FL FR μ (kL r) (fun v => kR v r) sL sR) :
    SimAvg ρ FL FR μ (.liftBind (CvOp.find qL ι) kL)
      (fun v => .liftBind (CvOp.find qR ι) (kR v)) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.find qL ι) kL : Prog S (ImpSig.empty S) α) sL =
      (qL.dist ρ sL.1 ι).bind fun r => runL ρ (kL r) sL := rfl
  have h2 : ∀ v, runL ρ (.liftBind (CvOp.find qR ι) (kR v) : Prog S (ImpSig.empty S) α) (sR v) =
      (qL.dist ρ sL.1 ι).bind fun r => runL ρ (kR v r) (sR v) := fun v => by
    rw [← hq v]
    rfl
  unfold SimAvg
  simp only [h1, h2, PMF.map_bind]
  rw [PMF.bind_comm μ]
  exact pmf_bind_congr_on_support _ h

/-- **Average at the draw of the left program.** When the type drawn by the left program is
distributed as the image of `μ` under `e`, and at every value `v` the left program continued
with `e v` simulates the right program at `v`, the left program is the average. -/
theorem simAvg_sample {t : S.Ty} (e : V → S.Car t) (hμ : S.dist t = μ.map e)
    {kL : S.Car t → Prog S (ImpSig.empty S) α} {pR : V → Prog S (ImpSig.empty S) α}
    {sL : HSt S} {sR : V → HSt S}
    (h : ∀ v ∈ μ.support, Sim ρ FL FR (kL (e v)) (pR v) sL (sR v)) :
    SimAvg ρ FL FR μ (.liftBind (CvOp.sample t) kL) pR sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.sample t) kL : Prog S (ImpSig.empty S) α) sL =
      (S.dist t).bind fun v => runL ρ (kL v) sL := rfl
  unfold SimAvg
  rw [h1, PMF.map_bind, hμ, PMF.bind_map]
  exact pmf_bind_congr_on_support _ h

end SimAvg

section FindDraw

variable (ρ : ParamVal)

/-- **The branches of a `find` without `T` run alike up to `T`** from memories that agree outside
`T`. -/
theorem Branches.sim_lowerAt_erase (T : Var) (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)), bs.occurs T = false → ∀ (j : ℕ) {sL sR : HSt S},
      Mem.AgreeOn (fun y => y ∉ [T]) sL.1 sR.1 → sL.2 = sR.2 →
      Sim ρ (Mem.erase [T]) (Mem.erase [T]) (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι bs j) sL sR
  | .nil, _, _, _, _, ha, he => sim_pure _ (Mem.erase_eq_of_agree ha) he
  | .cons us defd c k rest, hbs, 0, _, _, ha, he => by
    simp only [Branches.occurs, Bool.or_eq_false_iff] at hbs
    exact sim_erase_of_agree (ρ := ρ) [T] ι k (by simpa using hbs.1.2) ha he
  | .cons us defd c k rest, hbs, j + 1, _, _, ha, he => by
    simp only [Branches.occurs, Bool.or_eq_false_iff] at hbs
    exact Branches.sim_lowerAt_erase T ι rest hbs.2 j ha he

/-- The conditions of the branches of a `find` without `T` do not read `T`. -/
theorem Branches.query_not_occurs (T : Var) :
    ∀ (bs : Branches S (ImpSig.empty S)), bs.occurs T = false → ∀ br ∈ bs.query, ∀ y,
      (br.2.1.any (fun d => d.1 == y || Exp.occursList y d.2) || br.2.2.occurs y) = true →
        y ∉ [T]
  | .nil, _, _, h, _, _ => absurd h List.not_mem_nil
  | .cons us defd c k rest, hbs, br, hbr, y, hy => by
    simp only [Branches.occurs, Bool.or_eq_false_iff] at hbs
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · rintro hyT
      rw [List.mem_singleton] at hyT
      subst hyT
      simp only [Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · rw [hbs.1.1.1.2] at hy
        exact Bool.false_ne_true hy
      · rw [hbs.1.1.2] at hy
        exact Bool.false_ne_true hy
    · exact Branches.query_not_occurs T rest hbs.2 br hbr y hy

/-- **A `find` whose else branch draws, as an average of reads of a table.** Let the branches
`bs` and the continuation `k` not mention `T`, let the right memories at every value `v` agree
with the left memory outside `T`, and let the term `atT` read at them the value `e v`, whose image
of `μ` is the distribution of the type drawn. The `find` of `bs` that draws `x` in its else branch
and continues with `k` is the average over `μ` of the `find` that assigns `atT` to `x` instead,
up to `T`. It is the call of a replicated group of CryptoVerif that draws `x[i]` when no earlier
call recorded the value, against the call that reads `x[i]` off a table drawn before. -/
theorem simAvg_find_sample (T x : Var) (t : S.Ty) (bs : Branches S (ImpSig.empty S))
    (k : Body S (ImpSig.empty S)) (atT : Exp S) (ι : IdxEnv) {V : Type} (μ : PMF V)
    (e : V → S.Car t) (hμ : S.dist t = μ.map e) (hbs : bs.occurs T = false)
    (hk : k.occurs T = false) (mL : Mem S) (mR : V → Mem S)
    (ev : List (S.EvName × List (Val S)))
    (hag : ∀ v, Mem.AgreeOn (fun y => y ∉ [T]) mL (mR v))
    (hat : ∀ v, (Exp.evalList ((mR v).env ι) [atT]).headD S.dfltVal = ⟨t, e v⟩) :
    SimAvg ρ (Mem.erase [T]) (Mem.erase [T]) μ ((Body.find bs (.sample x t k)).lower ρ ι)
      (fun _ => (Body.find bs (.assign x atT k)).lower ρ ι) (mL, ev) (fun v => (mR v, ev)) := by
  simp only [Body.lower]
  refine simAvg_find (fun v => (FindQ.dist_congr (hag v) ρ bs.query ι
    (Branches.query_not_occurs T bs hbs)).symm) fun r _ => ?_
  rcases r with _ | jv
  · refine simAvg_sample e hμ fun v _ => ?_
    refine sim_readR ρ ?_
    rw [hat v]
    exact sim_write (sim_erase_of_agree (ρ := ρ) [T] ι k (by simpa using hk)
      (Mem.AgreeOn.write (hag v) _ _) rfl)
  · have hsim : ∀ v, Sim ρ (Mem.erase [T]) (Mem.erase [T])
        (.liftBind (CvOp.write ι.vals (findBind (bs.vars jv.1) jv.2)) fun _ =>
          Branches.lowerAt ρ ι bs jv.1)
        (.liftBind (CvOp.write ι.vals (findBind (bs.vars jv.1) jv.2)) fun _ =>
          Branches.lowerAt ρ ι bs jv.1) (mL, ev) (mR v, ev) := fun v =>
      sim_write (Branches.sim_lowerAt_erase ρ T ι bs hbs jv.1 (Mem.AgreeOn.write (hag v) _ _) rfl)
    unfold SimAvg
    exact (PMF.bind_const μ _).symm.trans (PMF.bind_congr_support _ _ _ fun v _ => hsim v)

/-- **The call program of a `find` that draws in its else branch, as an average.** The form of
`simAvg_find_sample` for the call programs of a started game: the arguments are written, then
the `find` of `bs` draws `x` in its else branch, against the call programs that assign `atT` to
`x` instead, from memories that agree outside `T` and at which `atT`, after the arguments are
written, reads `e v`. -/
theorem simAvg_callProg_find_sample {I : CvIface} (G G' : Game S I) (T x : Var) (t : S.Ty)
    (bs : Branches S (ImpSig.empty S)) (k : Body S (ImpSig.empty S)) (atT : Exp S) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) {V : Type} (μ : PMF V) (e : V → S.Car t)
    (hμ : S.dist t = μ.map e) (hbs : bs.occurs T = false) (hk : k.occurs T = false)
    (mL : Mem S) (mR : V → Mem S) (hag : ∀ v, Mem.AgreeOn (fun y => y ∉ [T]) mL (mR v))
    (hat : ∀ v, (Exp.evalList (((mR v).write ι.vals ((xs.map Prod.fst).zip vs)).env ι)
      [atT]).headD S.dfltVal = ⟨t, e v⟩) :
    SimAvg ρ (Mem.erase [T]) (Mem.erase [T]) μ
      (G.callProg ρ true ι xs vs (.find bs (.sample x t k)))
      (fun _ => G'.callProg ρ true ι xs vs (.find bs (.assign x atT k))) (mL, [])
      (fun v => (mR v, [])) :=
  simAvg_write (simAvg_find_sample ρ T x t bs k atT ι μ e hμ hbs hk _ _ []
    (fun v => Mem.AgreeOn.write (hag v) _ _) hat)

end FindDraw

section DrawToRead

variable {Imp : ImpSig S}

/-- **The eager form of a lazily drawing body.** A body that searches earlier calls by `find`
and draws `x` in its else branch reads `x` off the term `m` instead (CryptoVerif's replicated
group with its draw moved into a table read by `m`); every other body is kept. -/
def Body.drawToRead (x : Var) (m : Exp S) : Body S Imp → Body S Imp
  | .find bs (.sample y t k) => if y = x then .find bs (.assign x m k) else .find bs (.sample y t k)
  | b => b

/-- The eager form of a `find` that draws `x` in its else branch. -/
theorem Body.drawToRead_find_sample (x : Var) (m : Exp S) (bs : Branches S Imp) (t : S.Ty)
    (k : Body S Imp) :
    (Body.find bs (.sample x t k)).drawToRead x m = .find bs (.assign x m k) := by
  simp [Body.drawToRead]

end DrawToRead

section DenAvg

variable (ρ : ParamVal) {I : CvIface} (enc : ExportEnc S I)

/-- **A call of a game as an average of calls of the game with its bodies mapped.** The form of
`Pkg.den_body_mapBody` for `SimAvg`: when the call programs of the instance of the call are, from
the memory of the state, the average over `μ` of the call programs of the mapped bodies from the
memories `mR v`, the call of the game, with the memory of its final state mapped by `FL`, is the
average of the calls of the mapped game from the state with the memory `mR v`, with the memory of
the final state mapped by `FR`. -/
theorem Pkg.den_body_mapBody_avg (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (FL FR : Mem S → Mem S) {V : Type}
    (μ : PMF V) (st : DenSt S) (mR : V → Mem S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (hnone : ∀ v, FL st.mem = FR (mR v))
    (hstep : ∀ ι xs b, G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      SimAvg ρ FL FR μ (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (fun _ => G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, [])
        (fun v => (mR v, []))) :
    (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).map
        (fun y => ((({ y.1.1 with mem := FL y.1.1.mem } : DenSt S), y.2), y.1.2)) =
      μ.bind fun v => (OracleAdv.run (noOracle Unit)
        (((G.mapBody T).den ρ enc).body { st with mem := mR v } o i a) ()).map
        (fun y => ((({ y.1.1 with mem := FR y.1.1.mem } : DenSt S), y.2), y.1.2)) := by
  simp only [Pkg.den]
  simp only [Pkg.inst?_mapBody]
  cases hi : G.inst? ρ st.avail o (enc.idx o i) with
  | none =>
    change PMF.map _ (PMF.pure _) = μ.bind fun v => PMF.map _ (PMF.pure _)
    simp only [PMF.pure_map]
    refine (PMF.bind_const μ _).symm.trans (PMF.bind_congr_support _ _ _ fun v _ => ?_)
    simp [hnone v]
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    dsimp only [Option.map_some]
    refine (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).trans ?_
    rw [PMF.map_comp]
    refine Eq.trans ?_ (PMF.bind_congr_support _ _ _ fun v _ =>
      (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).symm)
    simp only [PMF.map_comp]
    have h := congrArg (PMF.map fun z : Out S × Mem S × List (S.EvName × List (Val S)) =>
      ((st.after ι z.1.2 z.2.1, ()), CvRet.map (enc.res o) z.1.1,
        z.2.2.map fun ev => enc.ev ev.1 ev.2)) (hstep ι xs b hi)
    unfold SimAvg runL at h
    rw [PMF.map_comp, PMF.map_bind] at h
    simp only [PMF.map_comp] at h
    exact h

end DenAvg

end CatCrypt.GameLang

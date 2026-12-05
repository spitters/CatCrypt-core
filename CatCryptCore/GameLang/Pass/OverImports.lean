/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ITreeSemInline
public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Game passes over imports

A pass of the game language maps the bodies of a package. For a game (a package without imports)
its soundness is a simulation of the runs of the call programs against the oracle without queries
(`Sim`, `Pkg.realizes_mapBody`, core `GameLang/Pass/Exact.lean`). A package with imports runs its
call programs against the oracle of a keyed game `K` of the imports, and its denotation over `K`
is `Pkg.sysOver`.

`SimOver ρ O FL FR pL pR sL sR` is the simulation against the oracle `O` with a state of its own:
the runs of `pL` from `sL` and of `pR` from `sR` against `O`, from every state of `O`, agree on the
result, the memory mapped by `FL` and `FR`, the events and the final state of `O`. It is a
congruence for each effect of a body (`simOver_read`, `simOver_write`, `simOver_sample`, ...), and
at a call of an imported operation both runs ask the same query, so the simulation continues at
each answer and each state of `O` (`simOver_call`).

**Soundness over imports.** When the call programs of a package and of the package with its
bodies mapped by `T` are simulated against the oracle of `K` at every key, from a memory and its
image under `F`, on the states of an invariant kept by the calls, the two packages over `K`
realize each other at distance `0` (`Pkg.realizes_sysOver_mapBody`). The proof is the argument of
`swap_sound_of_tree` over the keyed game: the activations of the two packages over `K`
(`Pkg.actDistK`) are images of one distribution (`Pkg.actDistK_mapBody`), on the states of the
invariant (`Pkg.inv_of_mem_actDistK`), so the systems of their trees over `K` realize each other,
and adequacy (`Pkg.realizes_treeSysOver`) carries this to the packages. A map of bodies that keeps
the runs against every oracle (`Body.LEqOver`) is the instance with `F` the identity
(`Pkg.realizes_sysOver_of_leqOver`).

## Main definitions

* `SimOver` — simulation of two programs against an oracle with a state.
* `ProgEqOver`, `Body.LEqOver` — programs and bodies with equal runs against an oracle.

## Main results

* `simOver_pure`, `simOver_read`, `simOver_write`, `simOver_sample`, `simOver_call`, ... — the
  simulation at the effects.
* `simOver_initFold`, `simOver_bind_same` — the draws of the first activation and a common prefix.
* `Pkg.actDistK_mapBody`, `Pkg.inv_of_mem_actDistK` — coupled activations over a keyed game and the
  invariant along them.
* `Pkg.realizes_sysOver_mapBody` — soundness over imports of a map of bodies simulated against the
  oracles of `K`.
* `Pkg.realizes_sysOver_of_leqOver` — soundness over imports of a map of bodies that keeps the runs
  against every oracle.

## References

* Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, *Interaction Trees*, POPL 2020.
* Barthe, Grégoire, Zanella-Béguelin, *Formal certification of code-based cryptographic proofs*,
  POPL 2009.

Search words: game pass, imports, keyed game, oracle, simulation, soundness over imports,
coupled activations, adequacy.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Simulation against an oracle -/

section SimOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))

/-- **Simulation against an oracle.** The runs of `pL` from `sL` and of `pR` from `sR` against the
oracle `O`, from every state of `O`, agree on the result, the memory mapped by `FL` and `FR`, the
events and the final state of `O`. -/
def SimOver (FL FR : Mem S → Mem S) {α : Type} (pL pR : Prog S Imp α) (sL sR : HSt S) : Prop :=
  ∀ u : τ, (OracleAdv.run O (Prog.run (memH ρ) pL sL) u).map
      (fun r => ((r.1.1, FL r.1.2.1, r.1.2.2), r.2)) =
    (OracleAdv.run O (Prog.run (memH ρ) pR sR) u).map
      (fun r => ((r.1.1, FR r.1.2.1, r.1.2.2), r.2))

variable {ρ O} {FL FR : Mem S → Mem S} {α : Type}

/-- The run of an effect followed by a continuation against an oracle. -/
theorem run_prog_liftBind (op : CvOp S Imp) (k : op.Res → Prog S Imp α) (s : HSt S) (u : τ) :
    OracleAdv.run O (Prog.run (memH ρ) (.liftBind op k) s) u =
      (OracleAdv.run O (memH ρ op s) u).bind fun x =>
        OracleAdv.run O (Prog.run (memH ρ) (k x.1.1) x.1.2) x.2 :=
  OracleAdv.run_bind O (memH ρ op s) _ u

/-- Simulation at returned values. -/
theorem simOver_pure (a : α) {sL sR : HSt S} (h : FL sL.1 = FR sR.1) (he : sL.2 = sR.2) :
    SimOver ρ O FL FR (.pure a) (.pure a) sL sR := by
  intro u
  change PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
  rw [PMF.pure_map, PMF.pure_map]
  simp [h, he]

/-- Simulation at reads with equal values. -/
theorem simOver_read {msL msR : List (Exp S)} {ι : IdxEnv}
    {kL kR : List (Val S) → Prog S Imp α} {sL sR : HSt S}
    (he : Exp.evalList (sR.1.env ι) msR = Exp.evalList (sL.1.env ι) msL)
    (h : SimOver ρ O FL FR (kL (Exp.evalList (sL.1.env ι) msL))
      (kR (Exp.evalList (sL.1.env ι) msL)) sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.read msL ι) kL) (.liftBind (CvOp.read msR ι) kR) sL sR := by
  have h1 : Prog.run (memH ρ) (.liftBind (CvOp.read msL ι) kL : Prog S Imp α) sL =
      Prog.run (memH ρ) (kL (Exp.evalList (sL.1.env ι) msL)) sL := rfl
  have h2 : Prog.run (memH ρ) (.liftBind (CvOp.read msR ι) kR : Prog S Imp α) sR =
      Prog.run (memH ρ) (kR (Exp.evalList (sR.1.env ι) msR)) sR := rfl
  intro u
  rw [h1, h2, he]
  exact h u

/-- Simulation at a read of the left program only. -/
theorem simOver_readL {ms : List (Exp S)} {ι : IdxEnv} {kL : List (Val S) → Prog S Imp α}
    {pR : Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O FL FR (kL (Exp.evalList (sL.1.env ι) ms)) pR sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.read ms ι) kL) pR sL sR := h

/-- Simulation at a read of the right program only. -/
theorem simOver_readR {ms : List (Exp S)} {ι : IdxEnv} {kR : List (Val S) → Prog S Imp α}
    {pL : Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O FL FR pL (kR (Exp.evalList (sR.1.env ι) ms)) sL sR) :
    SimOver ρ O FL FR pL (.liftBind (CvOp.read ms ι) kR) sL sR := h

/-- Simulation at writes. -/
theorem simOver_write {ĩL ĩR : List ℕ} {bsL bsR : List (Var × Val S)}
    {kL kR : Unit → Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O FL FR (kL ()) (kR ()) (sL.1.write ĩL bsL, sL.2) (sR.1.write ĩR bsR, sR.2)) :
    SimOver ρ O FL FR (.liftBind (CvOp.write ĩL bsL) kL) (.liftBind (CvOp.write ĩR bsR) kR)
      sL sR := h

/-- Simulation at a write of the left program only. -/
theorem simOver_writeL {ĩ : List ℕ} {bs : List (Var × Val S)} {kL : Unit → Prog S Imp α}
    {pR : Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O FL FR (kL ()) pR (sL.1.write ĩ bs, sL.2) sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.write ĩ bs) kL) pR sL sR := h

/-- Simulation at a write of the right program only. -/
theorem simOver_writeR {ĩ : List ℕ} {bs : List (Var × Val S)} {kR : Unit → Prog S Imp α}
    {pL : Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O FL FR pL (kR ()) sL (sR.1.write ĩ bs, sR.2)) :
    SimOver ρ O FL FR pL (.liftBind (CvOp.write ĩ bs) kR) sL sR := h

/-- Simulation at a write of a cell. -/
theorem simOver_setCell {c : CellId} {v : Val S} {kL kR : Unit → Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O FL FR (kL ()) (kR ()) ({ sL.1 with cell := Function.update sL.1.cell c v }, sL.2)
      ({ sR.1 with cell := Function.update sR.1.cell c v }, sR.2)) :
    SimOver ρ O FL FR (.liftBind (CvOp.setCell c v) kL) (.liftBind (CvOp.setCell c v) kR)
      sL sR := h

/-- Simulation at an event. -/
theorem simOver_event {e : S.EvName} {vs : List (Val S)} {kL kR : Unit → Prog S Imp α}
    {sL sR : HSt S}
    (h : SimOver ρ O FL FR (kL ()) (kR ()) (sL.1, sL.2 ++ [(e, vs)]) (sR.1, sR.2 ++ [(e, vs)])) :
    SimOver ρ O FL FR (.liftBind (CvOp.event e vs) kL) (.liftBind (CvOp.event e vs) kR) sL sR := h

/-- Simulation at an insertion into a table. -/
theorem simOver_insert {t : S.TblName} {vs : List (Val S)} {kL kR : Unit → Prog S Imp α}
    {sL sR : HSt S}
    (h : SimOver ρ O FL FR (kL ()) (kR ())
      ({ sL.1 with tbl := Function.update sL.1.tbl t (sL.1.tbl t ++ [vs]) }, sL.2)
      ({ sR.1 with tbl := Function.update sR.1.tbl t (sR.1.tbl t ++ [vs]) }, sR.2)) :
    SimOver ρ O FL FR (.liftBind (CvOp.insert t vs) kL) (.liftBind (CvOp.insert t vs) kR)
      sL sR := h

/-- Simulation at matches with equal results. -/
theorem simOver_matchPat {pL pR : Pat S} {vL vR : Val S} {ι : IdxEnv}
    {kL kR : Option (List (Var × Val S)) → Prog S Imp α} {sL sR : HSt S}
    (he : Pat.matchIn (sR.1.env ι) pR vR = Pat.matchIn (sL.1.env ι) pL vL)
    (h : SimOver ρ O FL FR (kL (Pat.matchIn (sL.1.env ι) pL vL))
      (kR (Pat.matchIn (sL.1.env ι) pL vL)) sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.matchPat pL vL ι) kL)
      (.liftBind (CvOp.matchPat pR vR ι) kR) sL sR := by
  have h1 : Prog.run (memH ρ) (.liftBind (CvOp.matchPat pL vL ι) kL : Prog S Imp α) sL =
      Prog.run (memH ρ) (kL (Pat.matchIn (sL.1.env ι) pL vL)) sL := rfl
  have h2 : Prog.run (memH ρ) (.liftBind (CvOp.matchPat pR vR ι) kR : Prog S Imp α) sR =
      Prog.run (memH ρ) (kR (Pat.matchIn (sR.1.env ι) pR vR)) sR := rfl
  intro u
  rw [h1, h2, he]
  exact h u

/-- Simulation at draws. -/
theorem simOver_sample {t : S.Ty} {kL kR : S.Car t → Prog S Imp α} {sL sR : HSt S}
    (h : ∀ v ∈ (S.dist t).support, SimOver ρ O FL FR (kL v) (kR v) sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.sample t) kL) (.liftBind (CvOp.sample t) kR) sL sR := by
  intro u
  have h1 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.sample t) kL : Prog S Imp α) sL) u =
      (S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ) (kL v) sL) u := rfl
  have h2 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.sample t) kR : Prog S Imp α) sR) u =
      (S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ) (kR v) sR) u := rfl
  rw [h1, h2, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ fun v hv => h v hv u

/-- Simulation at a draw of the left program only, whose value the simulation does not use. -/
theorem simOver_sampleL {t : S.Ty} {kL : S.Car t → Prog S Imp α} {pR : Prog S Imp α}
    {sL sR : HSt S} (h : ∀ v ∈ (S.dist t).support, SimOver ρ O FL FR (kL v) pR sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.sample t) kL) pR sL sR := by
  intro u
  have h1 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.sample t) kL : Prog S Imp α) sL) u =
      (S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ) (kL v) sL) u := rfl
  rw [h1, PMF.map_bind, pmf_bind_congr_on_support _ fun v hv => h v hv u, PMF.bind_const]

/-- Simulation at `find`s with equal distributions. -/
theorem simOver_find {qL qR : FindQ S} {ι : IdxEnv}
    {kL kR : Option (ℕ × List ℕ) → Prog S Imp α} {sL sR : HSt S}
    (hq : qR.dist ρ sR.1 ι = qL.dist ρ sL.1 ι)
    (h : ∀ r ∈ (qL.dist ρ sL.1 ι).support, SimOver ρ O FL FR (kL r) (kR r) sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.find qL ι) kL) (.liftBind (CvOp.find qR ι) kR) sL sR := by
  intro u
  have h1 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.find qL ι) kL : Prog S Imp α) sL)
      u = (qL.dist ρ sL.1 ι).bind fun r => OracleAdv.run O (Prog.run (memH ρ) (kL r) sL) u := rfl
  have h2 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.find qR ι) kR : Prog S Imp α) sR)
      u = (qR.dist ρ sR.1 ι).bind fun r => OracleAdv.run O (Prog.run (memH ρ) (kR r) sR) u := rfl
  rw [h1, h2, hq, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ fun r hr => h r hr u

/-- Simulation at `get`s with equal distributions. -/
theorem simOver_get {t : S.TblName} {ps : List (Pat S)} {c : Exp S} {ι : IdxEnv}
    {kL kR : Option (List (Var × Val S)) → Prog S Imp α} {sL sR : HSt S}
    (hq : getDist sR.1 ι t ps c = getDist sL.1 ι t ps c)
    (h : ∀ r ∈ (getDist sL.1 ι t ps c).support, SimOver ρ O FL FR (kL r) (kR r) sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.get t ps c ι) kL) (.liftBind (CvOp.get t ps c ι) kR)
      sL sR := by
  intro u
  have h1 : OracleAdv.run O
      (Prog.run (memH ρ) (.liftBind (CvOp.get t ps c ι) kL : Prog S Imp α) sL) u =
      (getDist sL.1 ι t ps c).bind fun r => OracleAdv.run O (Prog.run (memH ρ) (kL r) sL) u := rfl
  have h2 : OracleAdv.run O
      (Prog.run (memH ρ) (.liftBind (CvOp.get t ps c ι) kR : Prog S Imp α) sR) u =
      (getDist sR.1 ι t ps c).bind fun r => OracleAdv.run O (Prog.run (memH ρ) (kR r) sR) u := rfl
  rw [h1, h2, hq, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ fun r hr => h r hr u

/-- **Simulation at a call of an imported operation.** Both programs ask the same query of the
oracle; the simulation continues at each answer, from each state of the oracle. -/
theorem simOver_call {q : Imp.Op} {vs : List (Val S)} {kL kR : List (Val S) → Prog S Imp α}
    {sL sR : HSt S} (h : ∀ a, SimOver ρ O FL FR (kL (Imp.answer q a)) (kR (Imp.answer q a)) sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.call q vs) kL) (.liftBind (CvOp.call q vs) kR) sL sR := by
  intro u
  have h1 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.call q vs) kL : Prog S Imp α) sL)
      u = (O u (Imp.query q vs)).bind fun x =>
        OracleAdv.run O (Prog.run (memH ρ) (kL (Imp.answer q x.1)) sL) x.2 := rfl
  have h2 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.call q vs) kR : Prog S Imp α) sR)
      u = (O u (Imp.query q vs)).bind fun x =>
        OracleAdv.run O (Prog.run (memH ρ) (kR (Imp.answer q x.1)) sR) x.2 := rfl
  rw [h1, h2, PMF.map_bind, PMF.map_bind]
  congr 1
  funext x
  exact h x.1 x.2

/-- Simulation of the draws of the first activation followed by simulating programs, from
memories related by a relation kept by the writes of the draws. -/
theorem simOver_initFold {β : Type} {PL PR : Prog S Imp β} {Rel : Mem S → Mem S → Prop}
    (Y : List Var) (P : CvOp S Imp → HSt S → Prop) {post : β → HSt S → Prop}
    (hw : ∀ ML MR (y : Var) (v : Val S), y ∈ Y → Rel ML MR →
      Rel (ML.write [] [(y, v)]) (MR.write [] [(y, v)]))
    (hF : ∀ ML MR e, Rel ML MR → Prog.Safe (memH ρ) P post PL (ML, e) →
      SimOver ρ O FL FR PL PR (ML, e) (MR, e)) :
    ∀ (l : List (Var × S.Ty)) (ML MR : Mem S) (e : List (S.EvName × List (Val S))),
      (∀ xt ∈ l, xt.1 ∈ Y) → Rel ML MR →
      Prog.Safe (memH ρ) P post (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PL) (ML, e) →
      SimOver ρ O FL FR (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PL)
        (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PR) (ML, e) (MR, e)
  | [], ML, MR, e, _, hr, hs => hF ML MR e hr hs
  | xt :: l, ML, MR, e, hl, hr, hs => by
    refine simOver_sample fun v hv => simOver_write ?_
    exact simOver_initFold Y P hw hF l _ _ e (fun xt' h' => hl xt' (by simp [h']))
      (hw ML MR xt.1 ⟨xt.2, v⟩ (hl xt (by simp)) hr)
      ((hs.2 (v, (ML, e)) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _))

variable (ρ O) in
/-- Simulation from equal states of two programs with a common prefix, whose continuations are
simulated from equal states. -/
theorem simOver_bind_same {β : Type} (p : Prog S Imp α) {f g : α → Prog S Imp β}
    (hfg : ∀ a s, SimOver ρ O id id (f a) (g a) s s) :
    ∀ s, SimOver ρ O id id (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) s s := by
  induction p with
  | pure a => exact hfg a
  | liftBind op k ih =>
    intro s u
    change (OracleAdv.run O ((memH ρ op s).bind fun r =>
        Prog.run (memH ρ) (PFunctor.FreeM.bind (k r.1) f) r.2) u).map _ =
      (OracleAdv.run O ((memH ρ op s).bind fun r =>
        Prog.run (memH ρ) (PFunctor.FreeM.bind (k r.1) g) r.2) u).map _
    rw [OracleAdv.run_bind, OracleAdv.run_bind, PMF.map_bind, PMF.map_bind]
    congr 1
    funext y
    exact ih y.1.1 y.1.2 y.2

end SimOver

/-! ## Equal runs against an oracle -/

section ProgEqOver

variable (ρ : ParamVal)

/-- Two programs with equal runs against the oracle `O` from every handler state and every state
of `O`. -/
def ProgEqOver {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {α : Type} (p q : Prog S Imp α) :
    Prop :=
  ∀ s u, OracleAdv.run O (Prog.run (memH ρ) p s) u = OracleAdv.run O (Prog.run (memH ρ) q s) u

/-- **Bodies with equal runs against every oracle**: their lowerings have equal runs against
every oracle with a state, at every replication indices. -/
def Body.LEqOver (b b' : Body S Imp) : Prop :=
  ∀ {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) ι, ProgEqOver ρ O (b.lower ρ ι) (b'.lower ρ ι)

variable {ρ} {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {α : Type}

/-- Equal runs are reflexive. -/
theorem ProgEqOver.refl (p : Prog S Imp α) : ProgEqOver ρ O p p := fun _ _ => rfl

/-- Equal runs are transitive. -/
theorem ProgEqOver.trans {p q r : Prog S Imp α} (h₁ : ProgEqOver ρ O p q)
    (h₂ : ProgEqOver ρ O q r) : ProgEqOver ρ O p r := fun s u => (h₁ s u).trans (h₂ s u)

/-- Equal runs are a congruence for the continuation of an effect. -/
theorem ProgEqOver.liftBind (op : CvOp S Imp) {k k' : op.Res → Prog S Imp α}
    (h : ∀ r, ProgEqOver ρ O (k r) (k' r)) :
    ProgEqOver ρ O (.liftBind op k) (.liftBind op k') := by
  intro s u
  rw [run_prog_liftBind, run_prog_liftBind]
  congr 1
  funext x
  exact h x.1.1 x.1.2 x.2

/-- Equal runs are a congruence for the continuation of a bind. -/
theorem ProgEqOver.bind_right {β : Type} (p : Prog S Imp β) {f g : β → Prog S Imp α}
    (h : ∀ b, ProgEqOver ρ O (f b) (g b)) :
    ProgEqOver ρ O (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) := by
  induction p with
  | pure b => exact h b
  | liftBind op k ih => exact ProgEqOver.liftBind op ih

/-- Programs with equal runs simulate each other from equal states. -/
theorem ProgEqOver.simOver {p q : Prog S Imp α} (h : ProgEqOver ρ O p q) (s : HSt S) :
    SimOver ρ O id id p q s s := fun u => by rw [h s u]

/-- `Body.LEqOver` is reflexive. -/
theorem Body.LEqOver.refl (b : Body S Imp) : Body.LEqOver ρ b b :=
  fun _ _ => ProgEqOver.refl _

/-- `Body.LEqOver` is transitive. -/
theorem Body.LEqOver.trans {b₁ b₂ b₃ : Body S Imp} (h₁ : Body.LEqOver ρ b₁ b₂)
    (h₂ : Body.LEqOver ρ b₂ b₃) : Body.LEqOver ρ b₁ b₃ :=
  fun O ι => (h₁ O ι).trans (h₂ O ι)

end ProgEqOver

/-! ## Coupled activations over a keyed game -/

section Act

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) (P : Pkg S Imp I)

/-- The state of the denotation of a package at a seed of its tree and a memory. -/
def TreeSt.denSt (s : TreeSt I) (m : Mem S) : DenSt S := ⟨m, s.avail, s.started⟩

/-- **Coupled activations of a package and of its bodies mapped.** When the call programs of the
instances available at the seed `s` are simulated against the oracle of `K` with the key `k`,
from the memory `m` and its image under `F`, and the guards hold equally at `m` and its image, the
activation of the package with its bodies mapped from `F m` is the image under `F` of the
activation of the package from `m`. -/
theorem Pkg.actDistK_mapBody (T : Body S Imp → Body S Imp) (F : Mem S → Mem S) (k : K.Key)
    (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hguard : ∀ o ĩ vs, P.guardOk ρ (F m) s.avail o ĩ vs = P.guardOk ρ m s.avail o ĩ vs)
    (hstep : ∀ ι xs b, P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) F id (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b)
        (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) (T b)) (m, []) (F m, [])) :
    (P.mapBody T).actDistK ρ enc K k s (F m) σ a =
      (P.actDistK ρ enc K k s m σ a).map fun z => ((z.1.1, F z.1.2.1, z.1.2.2), z.2) := by
  have hinit : (P.mapBody T).init = P.init := rfl
  unfold Pkg.actDistK
  rw [Pkg.inst?_mapBody, Pkg.guard?_mapBody, hinit]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp [hsu, PMF.pure_map]
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · simp [PMF.pure_map]
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · simp [PMF.pure_map]
  have hgd : (((F m).erase (P.init.map Prod.fst)).write ιg.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g =
      ((m.erase (P.init.map Prod.fst)).write ιg.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g := by
    have h := hguard a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2)
    simp only [Pkg.guardOk, Pkg.argBinds, hg, hi] at h
    exact h
  simp only [Option.map_some, hgd]
  split_ifs with hok
  · have h := congrArg (PMF.map fun x : (Out S × Mem S × List (S.EvName × List (Val S))) × K.State =>
      ((s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, x.1.2.1, x.2),
        enc.outMsg a x.1.1 x.1.2.2)) (hstep ι xs b hi σ)
    rw [PMF.map_comp, PMF.map_comp] at h
    rw [PMF.map_comp]
    exact h.symm
  · simp [PMF.pure_map]

/-- **The invariant along the activations.** An invariant of the states of the denotation kept by
the bodies of the instances holds at every seed and memory an activation over `K` reaches from a
seed and a memory where it holds. -/
theorem Pkg.inv_of_mem_actDistK (Inv : DenSt S → Prop)
    (hkeep : ∀ st o i a r, Inv st → ((P.den ρ enc).body st o i a).Returns r → Inv r.1)
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hinv : Inv (s.denSt m)) (z : (TreeSt I × Mem S × K.State) × CvOut I)
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) : Inv (z.1.1.denSt z.1.2.1) := by
  unfold Pkg.actDistK at hz
  split_ifs at hz with hsu
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hinv
  split at hz
  · rename_i ι xs b ιg g hi _
    split_ifs at hz with hok
    · rw [PMF.support_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      have hbody : ((P.den ρ enc).body (s.denSt m) a.1 a.2.1 a.2.2).Returns
          ((s.denSt m).after ι x.1.1.2 x.1.2.1, x.1.1.1.map (enc.res a.1),
            x.1.2.2.map fun ev => enc.ev ev.1 ev.2) := by
        simp only [Pkg.den, TreeSt.denSt, hi]
        exact (OracleAdv.returns_bind_iff _ _ _).2 ⟨x.1, hr, (OracleAdv.returns_ret_iff _ _).2 rfl⟩
      have h := hkeep _ _ _ _ _ hinv hbody
      have he : (s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2).denSt x.1.2.1 =
          (s.denSt m).after ι x.1.1.2 x.1.2.1 := by
        rcases x.1.1.2 with _ | st <;> rfl
      exact he ▸ h
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hinv
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hinv

end Act

/-! ## Soundness over imports -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness over imports of a map of bodies.** A package and the package with its bodies
mapped by `T` realize each other at distance `0` over every keyed game `K` of the imports when,
on the states of an invariant `Inv` kept by the bodies, the call programs of the two packages are
simulated against the oracle of `K` at every key from a memory and its image under `F`, the
guards hold equally at a memory and its image, and `F` keeps the initial memory. -/
theorem Pkg.realizes_sysOver_mapBody (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (F : Mem S → Mem S) (Inv : DenSt S → Prop) (h0 : Inv P.initSt) (hF0 : F P.initMem = P.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      P.guardOk ρ (F st.mem) st.avail o ĩ vs = P.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((P.den ρ enc).body st o i a).Returns r → Inv r.1)
    (K : KeyedGame Imp.Q Imp.A)
    (hstep : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) F id (P.callProg ρ st.started ι xs (enc.arg o a) b)
        (P.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K) fun _ _ => 0 := by
  classical
  let Y := {y : TreeSt I × Mem S × K.State // Inv (y.1.denSt y.2.1)}
  have h0' : Inv (P.treeInit.denSt P.initMem) := h0
  let y₀ : Y := ⟨(P.treeInit, P.initMem, K.init), h0'⟩
  let lift : TreeSt I × Mem S × K.State → Y := fun y => if h : Inv (y.1.denSt y.2.1) then ⟨y, h⟩
    else y₀
  have hlift : ∀ k (y : Y) a, ∀ z ∈ (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).support,
      (lift z.1).1 = z.1 := by
    intro k y a z hz
    have h := P.inv_of_mem_actDistK ρ enc K Inv hkeep k _ _ _ a y.2 z hz
    simp only [lift]
    split
    · rfl
    · exact absurd h ‹_›
  let Q : KeyedSys K.Key Y (CvCall I) (CvOut I) :=
    { init := y₀
      step := fun k y a =>
        liftPMF ((P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map fun z => (lift z.1, z.2))
      step₀ := fun _ _ => SPComp.fail
      uses := fun _ _ => true }
  have hmap : ∀ {β : Type} (g : TreeSt I × Mem S × K.State → β) k (y : Y) a,
      (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g (lift z.1).1, z.2)) =
        (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g z.1, z.2)) := by
    intro β g k y a
    rw [PMF.map, PMF.map]
    exact pmf_bind_congr_on_support _ fun z hz => by
      simp only [Function.comp_apply, hlift k y a z hz]
  have h₁ : Realizes (Q.lazy K.keyDist) (P.treeSysOver ρ enc K) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => (P.tree ρ enc (y.1.1, .idle), y.1.2.1, y.1.2.2)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act (P.treeActK_idle ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp]
        exact congrArg liftPMF (hmap (fun y => (P.tree ρ enc (y.1, .idle), y.2.1, y.2.2)) k y a)
  have h₂ : Realizes (Q.lazy K.keyDist) ((P.mapBody T).treeSysOver ρ enc K) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => ((P.mapBody T).tree ρ enc (y.1.1, .idle), F y.1.2.1, y.1.2.2))
      (by
        change ((P.mapBody T).tree ρ enc (P.treeInit, .idle), F P.initMem, K.init) = _
        rw [hF0]
        rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act ((P.mapBody T).treeActK_idle ρ enc K k y.1.1 (F y.1.2.1)
          y.1.2.2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp, P.actDistK_mapBody ρ enc K T F k y.1.1 y.1.2.1
          y.1.2.2 a (hguard _ y.2) (fun ι xs b hi => hstep k _ a.1 a.2.1 a.2.2 ι xs b y.2 hi), PMF.map_comp]
        exact congrArg liftPMF (hmap (fun y => ((P.mapBody T).tree ρ enc (y.1, .idle), F y.2.1,
          y.2.2)) k y a)
  have h₃ := P.realizes_treeSysOver ρ enc K
  have h₄ := (P.mapBody T).realizes_treeSysOver ρ enc K
  intro ζ
  simpa using (((h₃ ζ).triangle (h₁ ζ).symm).triangle (h₂ ζ)).triangle (h₄ ζ).symm

/-- **Soundness over imports of a map of bodies that keeps the runs.** A package and the package
with its bodies mapped by `T` into bodies with equal runs against every oracle realize each other
at distance `0` over every keyed game of the imports. -/
theorem Pkg.realizes_sysOver_of_leqOver (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (hT : ∀ b, Body.LEqOver ρ b (T b)) (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K) fun _ _ => 0 :=
  P.realizes_sysOver_mapBody ρ enc T id (fun _ => True) trivial rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => trivial) K fun k _ _ _ _ ι _ b _ _ =>
      (ProgEqOver.bind_right _ fun _ => ProgEqOver.liftBind _ fun _ =>
        hT b (K.oracle k) ι).simOver _

end Sound

end CatCrypt.GameLang

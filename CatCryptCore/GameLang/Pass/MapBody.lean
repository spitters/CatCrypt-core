/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# Packages with their bodies mapped, and the simulation of their runs

A body transformation `T` of the game language maps every declaration of a package. A game and
the game with its bodies mapped are indistinguishable with bound `0` when the call programs of
the two games are simulated (`Sim`): the runs agree on the outcome, the events and the memory
mapped by a state map. The statements use no well-formedness check.

## Main results

* `OSet.mapBody`, `Pkg.mapBody`, `Pkg.inst?_mapBody`, `Pkg.guardOk_mapBody` — packages with their
  bodies transformed, and their instances and guards.
* `OSet.allDecl`, `Pkg.allDecl` — every declaration of a package satisfies a predicate.
* `Sim` and its effect rules — runs of programs of games and their simulation.
* `Pkg.realizes_mapBody` — a body transformation simulated from related states realizes the game
  with bound `0`; `Pkg.realizes_mapBody_conf` — the same on the configurations of an invariant,
  needed only at unblocked calls.
* `Pkg.guardOk_erase` — erasing variables that occur in no guard keeps the guards.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Packages with their bodies mapped -/

/-- An oracle set with every body of a declaration mapped by `T`; the guards are kept. -/
def OSet.mapBody (T : Body S Imp → Body S Imp) : OSet S Imp I → OSet S Imp I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (Q₁.mapBody T) (Q₂.mapBody T)
  | .repl i n Q => .repl i n (Q.mapBody T)
  | .decl o xs b g => .decl o xs (T b) g

/-- A package with every body of a declaration mapped by `T`. -/
def Pkg.mapBody (T : Body S Imp → Body S Imp) (P : Pkg S Imp I) : Pkg S Imp I where
  init := P.init
  cells := P.cells
  oracles := P.oracles.mapBody T
  sites := P.sites.map fun e => (e.1, e.2.mapBody T)

/-- Whether every declaration of an oracle set satisfies `p` at its arguments, body and guard. -/
def OSet.allDecl (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool) :
    OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.allDecl p && Q₂.allDecl p
  | .repl _ _ Q => Q.allDecl p
  | .decl _ xs b g => p xs b g

/-- Whether every declaration of a package satisfies `p`. -/
def Pkg.allDecl (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool) (P : Pkg S Imp I) :
    Bool :=
  P.oracles.allDecl p && P.sites.all fun e => e.2.allDecl p

section MapBody

variable (T : Body S Imp → Body S Imp) (ρ : ParamVal)

/-- The instances of an oracle set with its bodies mapped are those of the oracle set, with
their bodies mapped. -/
theorem OSet.inst?_mapBody : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.mapBody T).inst? ρ ι o ĩ = (Q.inst? ρ ι o ĩ).map fun r => (r.1, r.2.1, T r.2.2)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.mapBody, OSet.inst?, OSet.inst?, OSet.inst?_mapBody Q₁, OSet.inst?_mapBody Q₂]
    cases Q₁.inst? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.mapBody, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_mapBody Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.mapBody, OSet.inst?, OSet.inst?]
    split <;> rfl

/-- Mapping the bodies keeps the guards of an oracle set. -/
theorem OSet.guard?_mapBody : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.mapBody T).guard? ρ ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.mapBody, OSet.guard?, OSet.guard?, OSet.guard?_mapBody Q₁, OSet.guard?_mapBody Q₂]
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.mapBody, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_mapBody Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.mapBody, OSet.guard?, OSet.guard?]

/-- The oracle sets of the sites of a package with its bodies mapped. -/
theorem Pkg.oset?_mapBody (P : Pkg S Imp I) (st : Option Site) :
    (P.mapBody T).oset? st = (P.oset? st).map (OSet.mapBody T) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.mapBody, List.find?_map, Option.map_map]
    rfl

/-- The sites of a package with its bodies mapped. -/
theorem Pkg.siteList_mapBody (P : Pkg S Imp I) : (P.mapBody T).siteList = P.siteList := by
  simp [Pkg.siteList, Pkg.mapBody, List.map_map, Function.comp_def]

/-- The instances of a package with its bodies mapped are those of the package, with their
bodies mapped. -/
theorem Pkg.inst?_mapBody (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.mapBody T).inst? ρ av o ĩ = (P.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, T r.2.2) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_mapBody, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_mapBody]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_mapBody T ρ Q ι o _

/-- Mapping the bodies keeps the guards of a package. -/
theorem Pkg.guard?_mapBody (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.mapBody T).guard? ρ av o ĩ = P.guard? ρ av o ĩ := by
  unfold Pkg.guard?
  rw [Pkg.siteList_mapBody]
  congr 1
  funext sp
  rw [Pkg.oset?_mapBody]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.guard?_mapBody T ρ Q ι o _

/-- Mapping the bodies keeps the bindings of the argument variables. -/
theorem Pkg.argBinds_mapBody (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) : (P.mapBody T).argBinds ρ av o ĩ vs = P.argBinds ρ av o ĩ vs := by
  unfold Pkg.argBinds
  rw [Pkg.inst?_mapBody]
  cases P.inst? ρ av o ĩ <;> rfl

/-- Mapping the bodies keeps whether a guard holds. -/
theorem Pkg.guardOk_mapBody (P : Pkg S Imp I) (m : Mem S) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (vs : List (Val S)) :
    (P.mapBody T).guardOk ρ m av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_mapBody, Pkg.argBinds_mapBody]
  rfl

end MapBody

section AllDecl

variable (ρ : ParamVal) (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)

/-- The instance of an oracle set all of whose declarations satisfy `p` satisfies `p`. -/
theorem OSet.allDecl_inst? : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ)
    {ι' : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp},
    Q.allDecl p = true → Q.inst? ρ ι o ĩ = some (ι', xs, b) → ∃ g, p xs b g = true
  | .nil, _, _, _, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι, o, ĩ, _, _, _, hp, h => by
    simp only [OSet.allDecl, Bool.and_eq_true] at hp
    rw [OSet.inst?] at h
    cases h' : Q₁.inst? ρ ι o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      exact OSet.allDecl_inst? Q₂ ι o ĩ hp.2 h
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      exact OSet.allDecl_inst? Q₁ ι o ĩ hp.1 h'
  | .repl i n Q, ι, o, v :: ĩ, _, _, _, hp, h => by
    rw [OSet.inst?] at h
    split at h
    · exact OSet.allDecl_inst? Q _ o ĩ hp h
    · cases h
  | .repl _ _ _, _, _, [], _, _, _, _, h => by cases h
  | .decl o' xs' b' g, ι, o, ĩ, _, _, _, hp, h => by
    rw [OSet.inst?] at h
    split at h
    · cases h
      exact ⟨g, hp⟩
    · cases h

/-- The guard of an instance of an oracle set all of whose declarations satisfy `p` is the guard
of a declaration satisfying `p`. -/
theorem OSet.allDecl_guard? : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ)
    {ι' : IdxEnv} {g : List (Exp S)},
    Q.allDecl p = true → Q.guard? ρ ι o ĩ = some (ι', g) → ∃ xs b, p xs b g = true
  | .nil, _, _, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι, o, ĩ, _, _, hp, h => by
    simp only [OSet.allDecl, Bool.and_eq_true] at hp
    rw [OSet.guard?] at h
    cases h' : Q₁.guard? ρ ι o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      exact OSet.allDecl_guard? Q₂ ι o ĩ hp.2 h
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      exact OSet.allDecl_guard? Q₁ ι o ĩ hp.1 h'
  | .repl i n Q, ι, o, v :: ĩ, _, _, hp, h => by
    rw [OSet.guard?] at h
    split at h
    · exact OSet.allDecl_guard? Q _ o ĩ hp h
    · cases h
  | .repl _ _ _, _, _, [], _, _, _, h => by cases h
  | .decl o' xs' b' g', ι, o, ĩ, _, _, hp, h => by
    rw [OSet.guard?] at h
    split at h
    · cases h
      exact ⟨xs', b', hp⟩
    · cases h

/-- Every oracle set of a site of a package all of whose declarations satisfy `p` satisfies it. -/
theorem Pkg.allDecl_oset? (P : Pkg S Imp I) (hp : P.allDecl p = true) (s : Option Site)
    (Q : OSet S Imp I) (h : P.oset? s = some Q) : Q.allDecl p = true := by
  simp only [Pkg.allDecl, Bool.and_eq_true, List.all_eq_true] at hp
  cases s with
  | none =>
    simp only [Pkg.oset?, Option.some.injEq] at h
    exact h ▸ hp.1
  | some n =>
    simp only [Pkg.oset?, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact hp.2 e (List.mem_of_find?_eq_some he)

/-- The instance of a package all of whose declarations satisfy `p` satisfies `p`. -/
theorem Pkg.allDecl_inst? (P : Pkg S Imp I) (hp : P.allDecl p = true) {av : AvailMap}
    {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ av o ĩ = some (ι, xs, b)) : ∃ g, p xs b g = true := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  exact OSet.allDecl_inst? ρ p Q _ _ _ (P.allDecl_oset? p hp _ Q hQ) hi

/-- The guard of an instance of a package all of whose declarations satisfy `p` is the guard of
a declaration satisfying `p`. -/
theorem Pkg.allDecl_guard? (P : Pkg S Imp I) (hp : P.allDecl p = true) {av : AvailMap}
    {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {g : List (Exp S)}
    (h : P.guard? ρ av o ĩ = some (ι, g)) : ∃ xs b, p xs b g = true := by
  unfold Pkg.guard? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  exact OSet.allDecl_guard? ρ p Q _ _ _ (P.allDecl_oset? p hp _ Q hQ) hi

end AllDecl

/-! ## Erased memories -/

/-- The memory with the arrays of `X` erased reads every other variable as the memory. -/
theorem Mem.erase_arr_of_not_mem (X : List Var) (m : Mem S) (y : Var) (hy : y ∉ X) :
    (m.erase X).arr y = m.arr y := by
  simp [Mem.erase, hy]

/-- Memories agreeing outside `X`, on the cells and on the tables have equal erasures. -/
theorem Mem.erase_eq_of_agree {X : List Var} {m m' : Mem S}
    (h : Mem.AgreeOn (fun y => y ∉ X) m m') : m.erase X = m'.erase X := by
  obtain ⟨ha, hc, ht⟩ := h
  simp only [Mem.erase, hc, ht, Mem.mk.injEq, and_true]
  funext y
  by_cases hy : y ∈ X
  · simp [hy]
  · simp [hy, ha y hy]

/-- A memory agrees with its erasure outside the erased variables. -/
theorem Mem.agree_erase (X : List Var) (m : Mem S) :
    Mem.AgreeOn (fun y => y ∉ X) m (m.erase X) :=
  ⟨fun y hy => (Mem.erase_arr_of_not_mem X m y hy).symm, rfl, rfl⟩

/-- A memory with variables erased agrees with the memory outside them. -/
theorem Mem.erase_agree (X : List Var) (m : Mem S) :
    Mem.AgreeOn (fun y => y ∉ X) (m.erase X) m :=
  ⟨fun y hy => Mem.erase_arr_of_not_mem X m y hy, rfl, rfl⟩

/-! ## Runs of programs of games and their simulation -/

section Sim

variable (ρ : ParamVal)

/-- **Simulation.** The runs of `pL` from `sL` and of `pR` from `sR` agree on the result, the
memory mapped by `FL` and `FR`, and the events. -/
def Sim (FL FR : Mem S → Mem S) {α : Type} (pL pR : Prog S (ImpSig.empty S) α)
    (sL sR : HSt S) : Prop :=
  (runL ρ pL sL).map (fun r => (r.1.1, FL r.1.2.1, r.1.2.2)) =
    (runL ρ pR sR).map (fun r => (r.1.1, FR r.1.2.1, r.1.2.2))

variable {ρ} {FL FR : Mem S → Mem S} {α : Type}

/-- Simulation at returned values. -/
theorem sim_pure (a : α) {sL sR : HSt S} (h : FL sL.1 = FR sR.1) (he : sL.2 = sR.2) :
    Sim ρ FL FR (.pure a) (.pure a) sL sR := by
  change PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
  rw [PMF.pure_map, PMF.pure_map]
  simp [h, he]

/-- Simulation at reads with equal values. -/
theorem sim_read {msL msR : List (Exp S)} {ι : IdxEnv}
    {kL kR : List (Val S) → Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (he : Exp.evalList (sR.1.env ι) msR = Exp.evalList (sL.1.env ι) msL)
    (h : Sim ρ FL FR (kL (Exp.evalList (sL.1.env ι) msL)) (kR (Exp.evalList (sL.1.env ι) msL))
      sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.read msL ι) kL) (.liftBind (CvOp.read msR ι) kR) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.read msL ι) kL : Prog S (ImpSig.empty S) α) sL =
      runL ρ (kL (Exp.evalList (sL.1.env ι) msL)) sL := rfl
  have h2 : runL ρ (.liftBind (CvOp.read msR ι) kR : Prog S (ImpSig.empty S) α) sR =
      runL ρ (kR (Exp.evalList (sR.1.env ι) msR)) sR := rfl
  unfold Sim
  rw [h1, h2, he]
  exact h

/-- Simulation at a read of the left program only. -/
theorem sim_readL {ms : List (Exp S)} {ι : IdxEnv} {kL : List (Val S) → Prog S (ImpSig.empty S) α}
    {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR (kL (Exp.evalList (sL.1.env ι) ms)) pR sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.read ms ι) kL) pR sL sR := h

/-- Simulation at writes. -/
theorem sim_write {ĩL ĩR : List ℕ} {bsL bsR : List (Var × Val S)}
    {kL kR : Unit → Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) (kR ()) (sL.1.write ĩL bsL, sL.2) (sR.1.write ĩR bsR, sR.2)) :
    Sim ρ FL FR (.liftBind (CvOp.write ĩL bsL) kL) (.liftBind (CvOp.write ĩR bsR) kR) sL sR := h

/-- Simulation at a write of the left program only. -/
theorem sim_writeL {ĩ : List ℕ} {bs : List (Var × Val S)} {kL : Unit → Prog S (ImpSig.empty S) α}
    {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) pR (sL.1.write ĩ bs, sL.2) sR) :
    Sim ρ FL FR (.liftBind (CvOp.write ĩ bs) kL) pR sL sR := h

/-- Simulation at a write of a cell. -/
theorem sim_setCell {c : CellId} {v : Val S} {kL kR : Unit → Prog S (ImpSig.empty S) α}
    {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) (kR ()) ({ sL.1 with cell := Function.update sL.1.cell c v }, sL.2)
      ({ sR.1 with cell := Function.update sR.1.cell c v }, sR.2)) :
    Sim ρ FL FR (.liftBind (CvOp.setCell c v) kL) (.liftBind (CvOp.setCell c v) kR) sL sR := h

/-- Simulation at an event. -/
theorem sim_event {e : S.EvName} {vs : List (Val S)} {kL kR : Unit → Prog S (ImpSig.empty S) α}
    {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) (kR ()) (sL.1, sL.2 ++ [(e, vs)]) (sR.1, sR.2 ++ [(e, vs)])) :
    Sim ρ FL FR (.liftBind (CvOp.event e vs) kL) (.liftBind (CvOp.event e vs) kR) sL sR := h

/-- Simulation at an insertion into a table. -/
theorem sim_insert {t : S.TblName} {vs : List (Val S)} {kL kR : Unit → Prog S (ImpSig.empty S) α}
    {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) (kR ())
      ({ sL.1 with tbl := Function.update sL.1.tbl t (sL.1.tbl t ++ [vs]) }, sL.2)
      ({ sR.1 with tbl := Function.update sR.1.tbl t (sR.1.tbl t ++ [vs]) }, sR.2)) :
    Sim ρ FL FR (.liftBind (CvOp.insert t vs) kL) (.liftBind (CvOp.insert t vs) kR) sL sR := h

/-- Simulation at matches with equal results. -/
theorem sim_matchPat {pL pR : Pat S} {vL vR : Val S} {ι : IdxEnv}
    {kL kR : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (he : Pat.matchIn (sR.1.env ι) pR vR = Pat.matchIn (sL.1.env ι) pL vL)
    (h : Sim ρ FL FR (kL (Pat.matchIn (sL.1.env ι) pL vL)) (kR (Pat.matchIn (sL.1.env ι) pL vL))
      sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.matchPat pL vL ι) kL) (.liftBind (CvOp.matchPat pR vR ι) kR)
      sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.matchPat pL vL ι) kL : Prog S (ImpSig.empty S) α) sL =
      runL ρ (kL (Pat.matchIn (sL.1.env ι) pL vL)) sL := rfl
  have h2 : runL ρ (.liftBind (CvOp.matchPat pR vR ι) kR : Prog S (ImpSig.empty S) α) sR =
      runL ρ (kR (Pat.matchIn (sR.1.env ι) pR vR)) sR := rfl
  unfold Sim
  rw [h1, h2, he]
  exact h

/-- `PMF.bind` of functions agreeing on the support. -/
theorem pmf_bind_congr_on_support {β γ : Type} (p : PMF β) {f g : β → PMF γ}
    (h : ∀ b ∈ p.support, f b = g b) : p.bind f = p.bind g := by
  ext c
  simp only [PMF.bind_apply]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ p.support
  · rw [h b hb]
  · simp [PMF.apply_eq_zero_iff p b |>.2 hb]

/-- Simulation at draws. -/
theorem sim_sample {t : S.Ty} {kL kR : S.Car t → Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : ∀ v ∈ (S.dist t).support, Sim ρ FL FR (kL v) (kR v) sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.sample t) kL) (.liftBind (CvOp.sample t) kR) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.sample t) kL : Prog S (ImpSig.empty S) α) sL =
      (S.dist t).bind fun v => runL ρ (kL v) sL := rfl
  have h2 : runL ρ (.liftBind (CvOp.sample t) kR : Prog S (ImpSig.empty S) α) sR =
      (S.dist t).bind fun v => runL ρ (kR v) sR := rfl
  unfold Sim
  rw [h1, h2, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ h

/-- Simulation at a draw of the left program only, whose value the simulation does not use. -/
theorem sim_sampleL {t : S.Ty} {kL : S.Car t → Prog S (ImpSig.empty S) α}
    {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : ∀ v ∈ (S.dist t).support, Sim ρ FL FR (kL v) pR sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.sample t) kL) pR sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.sample t) kL : Prog S (ImpSig.empty S) α) sL =
      (S.dist t).bind fun v => runL ρ (kL v) sL := rfl
  unfold Sim
  rw [h1, PMF.map_bind, pmf_bind_congr_on_support _ h, PMF.bind_const]

/-- Simulation at `find`s with equal distributions. -/
theorem sim_find {qL qR : FindQ S} {ι : IdxEnv}
    {kL kR : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (hq : qR.dist ρ sR.1 ι = qL.dist ρ sL.1 ι)
    (h : ∀ r ∈ (qL.dist ρ sL.1 ι).support, Sim ρ FL FR (kL r) (kR r) sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.find qL ι) kL) (.liftBind (CvOp.find qR ι) kR) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.find qL ι) kL : Prog S (ImpSig.empty S) α) sL =
      (qL.dist ρ sL.1 ι).bind fun r => runL ρ (kL r) sL := rfl
  have h2 : runL ρ (.liftBind (CvOp.find qR ι) kR : Prog S (ImpSig.empty S) α) sR =
      (qR.dist ρ sR.1 ι).bind fun r => runL ρ (kR r) sR := rfl
  unfold Sim
  rw [h1, h2, hq, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ h

/-- Simulation at `get`s with equal distributions. -/
theorem sim_get {t : S.TblName} {ps : List (Pat S)} {c : Exp S} {ι : IdxEnv}
    {kL kR : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (hq : getDist sR.1 ι t ps c = getDist sL.1 ι t ps c)
    (h : ∀ r ∈ (getDist sL.1 ι t ps c).support, Sim ρ FL FR (kL r) (kR r) sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.get t ps c ι) kL) (.liftBind (CvOp.get t ps c ι) kR) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.get t ps c ι) kL : Prog S (ImpSig.empty S) α) sL =
      (getDist sL.1 ι t ps c).bind fun r => runL ρ (kL r) sL := rfl
  have h2 : runL ρ (.liftBind (CvOp.get t ps c ι) kR : Prog S (ImpSig.empty S) α) sR =
      (getDist sR.1 ι t ps c).bind fun r => runL ρ (kR r) sR := rfl
  unfold Sim
  rw [h1, h2, hq, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ h

/-- Simulation of the draws of the first activation followed by simulating programs, from
memories related by a relation kept by the writes of the draws. -/
theorem sim_initFold {β : Type} {PL PR : Prog S (ImpSig.empty S) β} {Rel : Mem S → Mem S → Prop}
    (Y : List Var) (P : CvOp S (ImpSig.empty S) → HSt S → Prop) {post : β → HSt S → Prop}
    (hw : ∀ ML MR (y : Var) (v : Val S), y ∈ Y → Rel ML MR →
      Rel (ML.write [] [(y, v)]) (MR.write [] [(y, v)]))
    (hF : ∀ ML MR e, Rel ML MR → Prog.Safe (memH ρ) P post PL (ML, e) →
      Sim ρ FL FR PL PR (ML, e) (MR, e)) :
    ∀ (l : List (Var × S.Ty)) (ML MR : Mem S) (e : List (S.EvName × List (Val S))),
      (∀ xt ∈ l, xt.1 ∈ Y) → Rel ML MR →
      Prog.Safe (memH ρ) P post (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PL) (ML, e) →
      Sim ρ FL FR (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PL)
        (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PR) (ML, e) (MR, e)
  | [], ML, MR, e, _, hr, hs => hF ML MR e hr hs
  | xt :: l, ML, MR, e, hl, hr, hs => by
    refine sim_sample fun v hv => sim_write ?_
    exact sim_initFold Y P hw hF l _ _ e (fun xt' h' => hl xt' (by simp [h']))
      (hw ML MR xt.1 ⟨xt.2, v⟩ (hl xt (by simp)) hr)
      ((hs.2 (v, (ML, e)) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _))

end Sim

section SimExtra

variable (ρ : ParamVal)

/-- Simulation from equal states of two programs with a common prefix, whose continuations are
simulated from equal states. -/
theorem sim_bind_same {α β : Type} (p : Prog S (ImpSig.empty S) α)
    {f g : α → Prog S (ImpSig.empty S) β} (hfg : ∀ a s, Sim ρ id id (f a) (g a) s s) :
    ∀ s, Sim ρ id id (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) s s := by
  induction p with
  | pure a => exact hfg a
  | liftBind op k ih =>
    intro s
    unfold Sim runL
    change (OracleAdv.run (noOracle Unit) ((memH ρ op s).bind fun r =>
        Prog.run (memH ρ) (PFunctor.FreeM.bind (k r.1) f) r.2) ()).map _ =
      (OracleAdv.run (noOracle Unit) ((memH ρ op s).bind fun r =>
        Prog.run (memH ρ) (PFunctor.FreeM.bind (k r.1) g) r.2) ()).map _
    refine (congrArg (PMF.map _) (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ())).trans ?_
    refine Eq.trans ?_
      (congrArg (PMF.map _) (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ())).symm
    simp only [PMF.map_bind]
    congr 1
    funext y
    exact ih y.1.1 y.1.2

/-- Simulation at a read of the right program only. -/
theorem sim_readR {FL FR : Mem S → Mem S} {α : Type} {ms : List (Exp S)} {ι : IdxEnv}
    {kR : List (Val S) → Prog S (ImpSig.empty S) α} {pL : Prog S (ImpSig.empty S) α}
    {sL sR : HSt S} (h : Sim ρ FL FR pL (kR (Exp.evalList (sR.1.env ι) ms)) sL sR) :
    Sim ρ FL FR pL (.liftBind (CvOp.read ms ι) kR) sL sR := h

/-- Simulation at a write of the right program only. -/
theorem sim_writeR {FL FR : Mem S → Mem S} {α : Type} {ĩ : List ℕ} {bs : List (Var × Val S)}
    {kR : Unit → Prog S (ImpSig.empty S) α} {pL : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR pL (kR ()) sL (sR.1.write ĩ bs, sR.2)) :
    Sim ρ FL FR pL (.liftBind (CvOp.write ĩ bs) kR) sL sR := h

end SimExtra

/-- A write of a variable a term does not read keeps the values of the term. -/
theorem Exp.evalList_write_other (m : Mem S) (ι : IdxEnv) (ĩ : List ℕ) (x : Var) (v : Val S)
    (ts : List (Exp S)) (h : Exp.occursList x ts = false) :
    Exp.evalList ((m.write ĩ [(x, v)]).env ι) ts = Exp.evalList (m.env ι) ts :=
  Exp.evalList_congr (e := (m.write ĩ [(x, v)]).env ι) (e' := m.env ι) rfl rfl ts fun y hy => by
    have hyx : y ∉ [(x, v)].map Prod.fst := by
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      rintro rfl
      rw [h] at hy
      cases hy
    exact Mem.env_congr ι (funext fun w => Mem.write_arr_of_not_mem m ĩ _ y w (Or.inl hyx))

/-- The empty import signature is well sized. -/
theorem ImpSig.wellSized_empty : (ImpSig.empty S).WellSized := fun q => by cases q

/-! ## Realization from a simulation of the calls -/

section Realize

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- A call of the denotation of a game, with the memory of its final state mapped by `FL`, is the
call of the game with its bodies mapped by `T` from the state with its memory mapped by `F`, with
the memory of its final state mapped by `FR`, when the call programs of the two games are
simulated under `FL` and `FR` from a memory and its image under `F`, and `FL` and `FR` agree on
the memory of the state and its image. -/
theorem Pkg.den_body_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F FL FR : Mem S → Mem S)
    (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) (hnone : FL st.mem = FR (F st.mem))
    (hstep : ∀ ι xs b, G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ FL FR (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).map
        (fun y => ((({ y.1.1 with mem := FL y.1.1.mem } : DenSt S), y.2), y.1.2)) =
      (OracleAdv.run (noOracle Unit)
        (((G.mapBody T).den ρ enc).body { st with mem := F st.mem } o i a) ()).map
        (fun y => ((({ y.1.1 with mem := FR y.1.1.mem } : DenSt S), y.2), y.1.2)) := by
  simp only [Pkg.den]
  rw [Pkg.inst?_mapBody]
  have hav : ({ st with mem := F st.mem } : DenSt S).avail = st.avail := rfl
  rw [hav]
  cases hi : G.inst? ρ st.avail o (enc.idx o i) with
  | none =>
    change PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map, PMF.pure_map]
    simp [hnone]
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    dsimp only [Option.map_some]
    refine (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _) (run_bind_ret _ _ _ ())).symm
    rw [PMF.map_comp, PMF.map_comp]
    have h := congrArg (PMF.map fun z : Out S × Mem S × List (S.EvName × List (Val S)) =>
      ((st.after ι z.1.2 z.2.1, ()), CvRet.map (enc.res o) z.1.1,
        z.2.2.map fun ev => enc.ev ev.1 ev.2)) (hstep ι xs b hi)
    unfold Sim runL at h
    rw [PMF.map_comp, PMF.map_comp] at h
    exact h

/-- **Realization from a simulation of the calls.** A game and the game with its bodies mapped by
`T` are indistinguishable with bound `0` when, on the states of an invariant kept by the calls,
the call programs of the two games are simulated from a memory and its image under `F`, the
guards hold equally at a memory and its image, and `F` keeps the initial memory. -/
theorem Pkg.realizes_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt) (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf (fun c => Inv c.st.1)
    (fun s => (({ s.1 with mem := F s.1.mem } : DenSt S), s.2)) h0 ?_ ?_ ?_ ?_ ?_
  · change (({ G.initSt with mem := F G.initMem } : DenSt S), ()) = ((G.mapBody T).initSt, ())
    rw [hF0]
    rfl
  · intro c o i _
    change ((G.mapBody T).inst? ρ c.st.1.avail o (enc.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  · intro c a hc _ r hr
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact hkeep _ _ _ _ _ hc (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ a hc _
    have h := Pkg.den_body_mapBody ρ enc G T F F id st a.1 a.2.1 a.2.2 rfl
      fun ι xs b hi => hstep st a.1 a.2.1 a.2.2 ι xs b hc hi
    change PMF.map _ (PMF.map _ _) = PMF.map _ _
    rw [PMF.map_comp]
    exact h
  · intro c o i a hc
    change (G.mapBody T).guardOk ρ (F c.st.1.mem) c.st.1.avail o (enc.idx o i) (enc.arg o a) =
      G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [Pkg.guardOk_mapBody, hguard _ hc]

/-- **Realization from a simulation of the calls, on configurations.** A game and the game with
its bodies mapped by `T` are indistinguishable with bound `0` when, on the configurations of an
invariant kept by the unblocked calls, the call programs of the two games at an unblocked call
are simulated from a memory and its image under `F`, the guards hold equally at a memory and its
image, and `F` keeps the initial memory. -/
theorem Pkg.realizes_mapBody_conf (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (Inv : CvConf (G.game ρ enc) → Prop) (h0 : Inv (G.game ρ enc).sys.init)
    (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ c, Inv c → ∀ o ĩ vs,
      G.guardOk ρ (F c.st.1.mem) c.st.1.avail o ĩ vs =
        G.guardOk ρ c.st.1.mem c.st.1.avail o ĩ vs)
    (hkeep : ∀ c (a : CvCall I), Inv c → (G.game ρ enc).blocked c a = false →
      ∀ r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
        c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support,
      Inv ((G.game ρ enc).ans c a r).1)
    (hstep : ∀ c (a : CvCall I) ι xs b, Inv c → (G.game ρ enc).blocked c a = false →
      G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) b)
        (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) (T b)) (c.st.1.mem, [])
        (F c.st.1.mem, [])) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf Inv
    (fun s => (({ s.1 with mem := F s.1.mem } : DenSt S), s.2)) h0 ?_ ?_ ?_ ?_ ?_
  · change (({ G.initSt with mem := F G.initMem } : DenSt S), ()) = ((G.mapBody T).initSt, ())
    rw [hF0]
    rfl
  · intro c o i _
    change ((G.mapBody T).inst? ρ c.st.1.avail o (enc.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  · exact hkeep
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ a hc hb
    have h := Pkg.den_body_mapBody ρ enc G T F F id st a.1 a.2.1 a.2.2 rfl
      fun ι xs b hi => hstep _ a ι xs b hc hb hi
    change PMF.map _ (PMF.map _ _) = PMF.map _ _
    rw [PMF.map_comp]
    exact h
  · intro c o i a hc
    change (G.mapBody T).guardOk ρ (F c.st.1.mem) c.st.1.avail o (enc.idx o i) (enc.arg o a) =
      G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [Pkg.guardOk_mapBody, hguard _ hc]

end Realize

/-- Erasing variables that occur in no guard keeps whether a guard holds. -/
theorem Pkg.guardOk_erase (ρ : ParamVal) (P : Pkg S Imp I) (X : List Var)
    (hg : ∀ (av : AvailMap) o ĩ ι g, P.guard? ρ av o ĩ = some (ι, g) →
      ∀ c ∈ g, ∀ y ∈ X, c.occurs y = false)
    (m : Mem S) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    P.guardOk ρ (m.erase X) av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
  unfold Pkg.guardOk
  cases hgd : P.guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    dsimp only
    rw [Mem.erase_erase]
    unfold Mem.guardHolds
    refine list_all_congr _ _ _ fun c hc => ?_
    rw [Exp.eval_congr
      (e := ((m.erase (X ++ P.init.map Prod.fst)).write ι.vals (P.argBinds ρ av o ĩ vs)).env ι)
      (e' := ((m.erase (P.init.map Prod.fst)).write ι.vals (P.argBinds ρ av o ĩ vs)).env ι)
      rfl (by simp [Mem.env, Mem.erase]) c fun y hy =>
        Mem.env_congr ι (Mem.write_arr_congr_at _ _ _ _ _ ?_)]
    have hyX : y ∉ X := fun hyX => by
      rw [hg av o ĩ ι g hgd c hc y hyX] at hy
      cases hy
    by_cases hyi : y ∈ P.init.map Prod.fst <;> simp [Mem.erase, hyi, hyX]

end CatCrypt.GameLang

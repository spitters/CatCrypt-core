/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody
public import CatCryptCore.GameLang.Pass.Swap
public import CatCryptCore.CryptoVerif.UpToBad
public import CatCryptCore.CryptoVerif.Event
public import CatCryptCore.Crypto.UCFeedbackLaws
public import CatCryptCore.Tactics.AutoDispatchExt

/-!
# The pass `insertEvent` of the game language

CryptoVerif's `insert_event`: the subbody `k` at a position of a declaration becomes
`if c then event_abort e else k`. The pass `insertEvent` is a total function
`Pkg S Imp I → Option (Pkg S Imp I)`; its soundness theorem `insertEvent_sound` bounds the
distance between a game and the game it returns by the probability that the run of the returned
game executes the event `e` (`prBad` of `CvGame.evBad`).

The proof is up to bad. The game `G₂` is the game with `if c then (z <- c; k) else k` at the
position, for a variable `z` that occurs nowhere in the game: it records in the array of `z` that
the test held, and is otherwise the original game.

* Before the test holds, the runs of the returned game and of `G₂` agree; after it, the returned
  game has executed `e` and `G₂` has defined `z`. Both are bad states of the bad predicate
  "`e` is in the log or `z` is defined", so `insert_event` (`CryptoVerif/UpToBad.lean`) bounds
  the distance between the returned game and `G₂` (`AgreeBad`, `gateO`).
* `G₂` and the game are indistinguishable with bound `0`: the runs agree on the memory with `z`
  erased (`AgreeEr`, `Pkg.realizes_mapBody`).
* In the returned game `z` stays undefined, so the bad probability is that of `e` alone
  (`prBad_congr_inv`).

## Main results

* `insEv`, `insFlag`, `Body.modAt`, `Pkg.freshVar`, `Pkg.freshB`, `insertEvent`.
* `Body.lower_replace_rel` — a relation between programs, closed under effects that read no
  array of `z` with related continuations and reflexive on bodies without `z`, relates the bodies
  with related subbodies at a path.
* `AgreeBad`, `AgreeEr` — runs of programs agreeing up to the bad outcomes, and on the memory
  with `z` erased.
* `prBad_congr_inv` — `prBad` depends on the bad predicate only on the states of an invariant.
* `insertEvent_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The pass -/

/-- `if c then event_abort e else k`. -/
def insEv (e : S.EvName) (c : Exp S) (k : Body S Imp) : Body S Imp := .ite c (.abort e) k

/-- `if c then (z <- c; k) else k`: the body `k`, recording in the array of `z` that the test
`c` held. -/
def insFlag (z : Var) (c : Exp S) (k : Body S Imp) : Body S Imp := .ite c (.assign z c k) k

/-- A body equal to `b₀` with its subbody `k` at the path `q` replaced by `f k`; every other body
is kept, and so is `b₀` when the path leads nowhere. -/
def Body.modAt (b₀ : Body S Imp) (q : Path) (f : Body S Imp → Body S Imp) (b : Body S Imp) :
    Body S Imp :=
  if b = b₀ then
    match b₀.at? q with
    | some k => b₀.replace q (f k)
    | none => b
  else b

/-- A variable above every variable a package draws, takes as argument or defines. -/
def Pkg.freshVar (P : Pkg S Imp I) : Var := P.allDefs.foldr max 0 + 1

/-- Whether the variable `z` is not drawn at the first activation, and is in no declaration an
argument, a variable occurring in the body or defined by it, or a variable of the guard. -/
def Pkg.freshB (z : Var) (P : Pkg S Imp I) : Bool :=
  !(P.init.map Prod.fst).contains z &&
    P.allDecl fun xs b g => !(xs.map Prod.fst).contains z && !b.occurs z &&
      !b.defs.contains z && !Exp.occursList z g

/-- **CryptoVerif's `insert_event`.** In the declaration body `b₀` at the path `p` of the oracle
set of the site `s`, the subbody `k` at the path `q` becomes `if c then event_abort e else k`;
every declaration with the body `b₀` is changed alike. `none` when there is no subbody at `p` or
at `q`, or when the variable `Pkg.freshVar` occurs in the package or in the result. -/
def insertEvent (e : S.EvName) (c : Exp S) (s : Option Site) (p q : Path) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  match P.at? s p with
  | none => none
  | some b₀ =>
    if (b₀.at? q).isSome && P.freshB P.freshVar &&
        (P.mapBody (b₀.modAt q (insEv e c))).freshB P.freshVar then
      some (P.mapBody (b₀.modAt q (insEv e c)))
    else none

/-! ## Paths: children, replacement and occurrences -/

/-- A branch body of a `find` of branches without `z` has no `z`. -/
theorem Branches.occurs_child? (z : Var) : ∀ (bs : Branches S Imp) (n : ℕ) (c : Body S Imp),
    bs.child? n = some c → Branches.occurs z bs = false → c.occurs z = false
  | .nil, _, _, h, _ => by simp [Branches.child?] at h
  | .cons .., 0, c, h, hb => by
    simp only [Branches.child?, Option.some.injEq] at h
    subst h
    simp_all [Branches.occurs]
  | .cons _ _ _ _ rest, n + 1, c, h, hb => by
    simp only [Branches.child?] at h
    exact Branches.occurs_child? z rest n c h (by simp_all [Branches.occurs])

/-- A continuation of a body without `z` has no `z`. -/
theorem Body.occurs_child? (z : Var) (b : Body S Imp) (n : ℕ) (c : Body S Imp)
    (h : b.child? n = some c) (hb : b.occurs z = false) : c.occurs z = false := by
  cases b with
  | find bs k =>
    simp only [Body.child?] at h
    split_ifs at h
    · cases h
      simp_all [Body.occurs]
    · exact Branches.occurs_child? z bs n c h (by simp_all [Body.occurs])
  | _ => rcases n with _ | _ | n <;> simp_all [Body.child?, Body.occurs]

/-- A subbody of a body without `z` has no `z`. -/
theorem Body.occurs_at? (z : Var) : ∀ (q : Path) (b k : Body S Imp), b.at? q = some k →
    b.occurs z = false → k.occurs z = false
  | [], b, k, h, hb => by
    simp only [Body.at?, Option.some.injEq] at h
    exact h ▸ hb
  | n :: q, b, k, h, hb => by
    simp only [Body.at?, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, hk⟩ := h
    exact Body.occurs_at? z q c k hk (Body.occurs_child? z b n c hc hb)

/-- Replacing a branch body by itself keeps the branches. -/
theorem Branches.setChild_self : ∀ (bs : Branches S Imp) (n : ℕ) (c : Body S Imp),
    bs.child? n = some c → bs.setChild n c = bs
  | .nil, _, _, h => by simp [Branches.child?] at h
  | .cons .., 0, c, h => by
    simp only [Branches.child?, Option.some.injEq] at h
    subst h
    rfl
  | .cons us defd c' k rest, n + 1, c, h => by
    simp only [Branches.child?] at h
    simp only [Branches.setChild, Branches.setChild_self rest n c h]

/-- Replacing a continuation by itself keeps the body. -/
theorem Body.setChild_self (b : Body S Imp) (n : ℕ) (c : Body S Imp) (h : b.child? n = some c) :
    b.setChild n c = b := by
  cases b with
  | find bs k =>
    simp only [Body.child?] at h
    simp only [Body.setChild]
    split_ifs at h ⊢ with hn
    · cases h
      rfl
    · rw [Branches.setChild_self bs n c h]
  | _ => rcases n with _ | _ | n <;> simp_all [Body.child?, Body.setChild]

/-- Replacing a subbody by itself keeps the body. -/
theorem Body.replace_self : ∀ (q : Path) (b k : Body S Imp), b.at? q = some k → b.replace q k = b
  | [], b, k, h => by
    simp only [Body.at?, Option.some.injEq] at h
    simp [Body.replace, h]
  | n :: q, b, k, h => by
    simp only [Body.at?, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, hk⟩ := h
    simp only [Body.replace, hc, Body.replace_self q c k hk, Body.setChild_self b n c hc]

/-- A branch body with `z` makes `z` occur in the branches. -/
theorem Branches.occurs_setChild (z : Var) : ∀ (bs : Branches S Imp) (n : ℕ) (c : Body S Imp),
    (bs.child? n).isSome → c.occurs z = true → Branches.occurs z (bs.setChild n c) = true
  | .nil, _, _, h, _ => by simp [Branches.child?] at h
  | .cons .., 0, c, _, hc => by simp [Branches.setChild, Branches.occurs, hc]
  | .cons _ _ _ _ rest, n + 1, c, h, hc => by
    simp only [Branches.child?] at h
    simp [Branches.setChild, Branches.occurs, Branches.occurs_setChild z rest n c h hc]

/-- A continuation with `z` makes `z` occur in the body. -/
theorem Body.occurs_setChild (z : Var) (b : Body S Imp) (n : ℕ) (c : Body S Imp)
    (h : (b.child? n).isSome) (hc : c.occurs z = true) : (b.setChild n c).occurs z = true := by
  cases b with
  | find bs k =>
    simp only [Body.child?] at h
    simp only [Body.setChild]
    split_ifs at h ⊢
    · simp [Body.occurs, hc]
    · simp [Body.occurs, Branches.occurs_setChild z bs n c h hc]
  | _ => rcases n with _ | _ | n <;> simp_all [Body.child?, Body.setChild, Body.occurs]

/-- A replacing body with `z` at an existing path makes `z` occur in the body. -/
theorem Body.occurs_replace (z : Var) : ∀ (q : Path) (b X : Body S Imp), (b.at? q).isSome →
    X.occurs z = true → (b.replace q X).occurs z = true
  | [], _, _, _, hX => hX
  | n :: q, b, X, h, hX => by
    cases hc : b.child? n with
    | none => simp [Body.at?, hc] at h
    | some c =>
      simp only [Body.at?, hc, Option.bind_some] at h
      simp only [Body.replace, hc]
      exact Body.occurs_setChild z b n _ (by simp [hc]) (Body.occurs_replace z q c X h hX)

/-- Replacing a branch body keeps the index variables of the branches. -/
theorem Branches.vars_setChild (bs : Branches S Imp) (n : ℕ) (c : Body S Imp) :
    (bs.setChild n c).vars = bs.vars := by
  funext j
  simp only [Branches.vars, Branches.query_setChild]

/-! ## Relations between lowered bodies along a path -/

section PathRel

variable (ρ : ParamVal) (ι : IdxEnv) (z : Var)
  (R : Prog S (ImpSig.empty S) (Out S) → Prog S (ImpSig.empty S) (Out S) → Prop)
  (hop : ∀ (op : CvOp S (ImpSig.empty S)) (kL kR : op.Res → Prog S (ImpSig.empty S) (Out S)),
    op.ReadsIn (· ≠ z) → (∀ r, R (kL r) (kR r)) → R (.liftBind op kL) (.liftBind op kR))
  (hrefl : ∀ k : Body S (ImpSig.empty S), k.occurs z = false → R (k.lower ρ ι) (k.lower ρ ι))

include hrefl in
/-- The branch bodies of branches without `z` are related to themselves. -/
theorem Branches.lowerAt_refl : ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ),
    Branches.occurs z bs = false → R (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι bs j)
  | .nil, _, _ => hrefl .yield rfl
  | .cons _ _ _ k _, 0, hb => by
    simp only [Branches.lowerAt]
    exact hrefl k (by simp_all [Branches.occurs])
  | .cons _ _ _ _ rest, j + 1, hb => by
    simp only [Branches.lowerAt]
    exact Branches.lowerAt_refl rest j (by simp_all [Branches.occurs])

include hrefl in
/-- Branches without `z` with related `n`-th branch bodies have related branch bodies. -/
theorem Branches.lowerAt_setChild_rel : ∀ (bs : Branches S (ImpSig.empty S)) (n : ℕ)
    (c₁ c₂ : Body S (ImpSig.empty S)), Branches.occurs z bs = false →
    R (c₁.lower ρ ι) (c₂.lower ρ ι) → ∀ j,
      R (Branches.lowerAt ρ ι (bs.setChild n c₁) j) (Branches.lowerAt ρ ι (bs.setChild n c₂) j)
  | .nil, _, _, _, _, _, _ => hrefl .yield rfl
  | .cons .., 0, _, _, _, h, 0 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact h
  | .cons _ _ _ _ rest, 0, _, _, hb, _, j + 1 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact Branches.lowerAt_refl ρ ι z R hrefl rest j (by simp_all [Branches.occurs])
  | .cons _ _ _ k _, n + 1, _, _, hb, _, 0 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact hrefl k (by simp_all [Branches.occurs])
  | .cons _ _ _ _ rest, n + 1, c₁, c₂, hb, h, j + 1 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact Branches.lowerAt_setChild_rel rest n c₁ c₂ (by simp_all [Branches.occurs]) h j

include hop hrefl in
/-- A body without `z` with related `n`-th continuations has related lowerings. -/
theorem Body.lower_setChild_rel (b : Body S (ImpSig.empty S)) (n : ℕ)
    (c₁ c₂ : Body S (ImpSig.empty S)) (hb : b.occurs z = false)
    (h : R (c₁.lower ρ ι) (c₂.lower ρ ι)) :
    R ((b.setChild n c₁).lower ρ ι) ((b.setChild n c₂).lower ρ ι) := by
  have rd : ∀ ms : List (Exp S), Exp.occursList z ms = false →
      (CvOp.read ms ι : CvOp S (ImpSig.empty S)).ReadsIn (· ≠ z) := by
    intro ms hms y hy hyz
    subst hyz
    simp_all
  cases b with
  | ret ms s => exact hrefl _ hb
  | yield => exact hrefl _ hb
  | abort e => exact hrefl _ hb
  | sample x t k =>
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ trivial fun v => hop _ _ _ trivial fun _ => h
    · exact hrefl _ hb
  | assign x m k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1.2])) fun v =>
        hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | letPat p m k₁ k₂ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1.1.2])) fun v =>
        hop _ _ _ (fun y hy hyz => by subst hyz; simp_all) fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => h
      | none => exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1.1.2])) fun v =>
        hop _ _ _ (fun y hy hyz => by subst hyz; simp_all) fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => hrefl _ hb.1.2
      | none => exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | setCell c m k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1])) fun v =>
        hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | ite c k₁ k₂ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [c] (by simp [Exp.occursList, hb.1.1])) fun v => ?_
      split_ifs
      · exact h
      · exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [c] (by simp [Exp.occursList, hb.1.1])) fun v => ?_
      split_ifs
      · exact hrefl _ hb.1.2
      · exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | find bs k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    have hq : (CvOp.find bs.query ι : CvOp S (ImpSig.empty S)).ReadsIn (· ≠ z) :=
      fun br hbr y hy hyz => by
        subst hyz
        rw [Branches.occurs_of_mem_query bs br hbr y hy] at hb
        simp at hb
    simp only [Body.setChild]
    split_ifs
    · simp only [Body.lower]
      refine hop _ _ _ hq fun r => ?_
      cases r with
      | some jv =>
        exact hop _ _ _ trivial fun _ => Branches.lowerAt_refl ρ ι z R hrefl bs _ hb.1
      | none => exact h
    · have e₁ := Branches.query_setChild bs n c₁
      have e₂ := Branches.query_setChild bs n c₂
      simp only [Body.lower]
      generalize (bs.setChild n c₁).query = q₁ at e₁ ⊢
      generalize (bs.setChild n c₂).query = q₂ at e₂ ⊢
      subst e₁ e₂
      refine hop _ _ _ hq fun r => ?_
      cases r with
      | some jv =>
        rw [Branches.vars_setChild, Branches.vars_setChild]
        exact hop _ _ _ trivial fun _ =>
          Branches.lowerAt_setChild_rel ρ ι z R hrefl bs n c₁ c₂ hb.1 h _
      | none => exact hrefl _ hb.2
  | event e ms k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd ms hb.1) fun v => hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | insert t ms k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd ms hb.1) fun v => hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | get t ps c k₁ k₂ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    have hg : (CvOp.get t ps c ι : CvOp S (ImpSig.empty S)).ReadsIn (· ≠ z) :=
      fun y hy hyz => by subst hyz; simp_all
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ hg fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => h
      | none => exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ hg fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => hrefl _ hb.1.2
      | none => exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | call xs q ms k => exact q.elim
  | hybrid i n' b₁ b₀ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      split_ifs
      · exact h
      · exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      split_ifs
      · exact hrefl _ hb.1
      · exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])

include hop hrefl in
/-- **Relation along a path.** A body without `z` with related replacing bodies at a path has
related lowerings. -/
theorem Body.lower_replace_rel : ∀ (q : Path) (b c₁ c₂ : Body S (ImpSig.empty S)),
    b.occurs z = false → R (c₁.lower ρ ι) (c₂.lower ρ ι) →
      R ((b.replace q c₁).lower ρ ι) ((b.replace q c₂).lower ρ ι)
  | [], _, _, _, _, h => h
  | n :: q, b, c₁, c₂, hb, h => by
    cases hc : b.child? n with
    | none =>
      simp only [Body.replace, hc]
      exact hrefl b hb
    | some c =>
      simp only [Body.replace, hc]
      exact Body.lower_setChild_rel ρ ι z R hop hrefl b n _ _ hb
        (Body.lower_replace_rel q c c₁ c₂ (Body.occurs_child? z b n c hc hb) h)

end PathRel

/-! ## Runs agreeing up to the bad outcomes -/

/-- Whether some array cell of `z` is defined. -/
noncomputable def Mem.flag (z : Var) (m : Mem S) : Bool :=
  @decide (∃ w, (m.arr z w).isSome = true) (Classical.propDecidable _)

/-- No array cell of `z` is defined exactly when the flag of `z` is unset. -/
theorem Mem.flag_eq_false {z : Var} {m : Mem S} : m.flag z = false ↔ ∀ w, m.arr z w = none := by
  simp [Mem.flag]

section Gate

variable (ρ : ParamVal) (z : Var) (ev₀ : I.Ev) (enc : ExportEnc S I)

/-- A bad outcome of a run: its events contain `ev₀` under `enc`, or an array cell of `z` is
defined. -/
noncomputable def badO {α : Type} (r : α × HSt S) : Bool :=
  decide (ev₀ ∈ r.2.2.map fun ev => enc.ev ev.1 ev.2) || r.2.1.flag z

/-- An outcome of a run of a game program, `none` when it is bad. -/
noncomputable def gateO {α : Type} (r : (α × HSt S) × Unit) : Option (α × HSt S) :=
  if badO z ev₀ enc r.1 then none else some r.1

/-- **Agreement up to bad outcomes.** From every state, the runs of `pL` and `pR` have the same
distribution of outcomes that are not bad. -/
def AgreeBad {α : Type} (pL pR : Prog S (ImpSig.empty S) α) : Prop :=
  ∀ s, (runL ρ pL s).map (gateO z ev₀ enc) = (runL ρ pR s).map (gateO z ev₀ enc)

/-- Agreement up to bad outcomes at an effect followed by agreeing continuations. -/
theorem agreeBad_liftBind {α : Type} (op : CvOp S (ImpSig.empty S))
    {kL kR : op.Res → Prog S (ImpSig.empty S) α} (h : ∀ r, AgreeBad ρ z ev₀ enc (kL r) (kR r)) :
    AgreeBad ρ z ev₀ enc (.liftBind op kL) (.liftBind op kR) := by
  intro s
  unfold runL
  change PMF.map _ (OracleAdv.run (noOracle Unit) ((memH ρ op s).bind fun r =>
      Prog.run (memH ρ) (kL r.1) r.2) ()) =
    PMF.map _ (OracleAdv.run (noOracle Unit) ((memH ρ op s).bind fun r =>
      Prog.run (memH ρ) (kR r.1) r.2) ())
  refine (congrArg (PMF.map _) (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ())).trans ?_
  refine Eq.trans ?_
    (congrArg (PMF.map _) (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ())).symm
  simp only [PMF.map_bind]
  congr 1
  funext x
  exact h x.1.1 x.1.2

/-- Agreement up to bad outcomes of a common prefix followed by agreeing continuations. -/
theorem agreeBad_bind {α β : Type} (p : Prog S (ImpSig.empty S) α)
    {f g : α → Prog S (ImpSig.empty S) β} (h : ∀ a, AgreeBad ρ z ev₀ enc (f a) (g a)) :
    AgreeBad ρ z ev₀ enc (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) := by
  induction p with
  | pure a => exact h a
  | liftBind op k ih => exact agreeBad_liftBind ρ z ev₀ enc op ih

/-- A distribution of bad outcomes only has no outcome that is not bad. -/
theorem map_gateO_of_bad {α : Type} (p : PMF ((α × HSt S) × Unit))
    (h : ∀ x ∈ p.support, badO z ev₀ enc x.1 = true) :
    p.map (gateO z ev₀ enc) = PMF.pure none := by
  calc p.map (gateO z ev₀ enc) = p.bind fun _ => PMF.pure none :=
        pmf_bind_congr_on_support p fun x hx => by simp [gateO, h x hx]
    _ = PMF.pure none := PMF.bind_const _ _

/-- **The inserted test, up to bad outcomes.** `if c then event_abort e else k` and
`if c then (z <- c; k) else k` agree up to the outcomes bad for the event `e`. -/
theorem agreeBad_insEv (ι : IdxEnv) (e : S.EvName) (c : Exp S) (k : Body S (ImpSig.empty S)) :
    AgreeBad ρ z (enc.ev e []) enc ((insEv e c k).lower ρ ι) ((insFlag z c k).lower ρ ι) := by
  simp only [insEv, insFlag, Body.lower]
  refine agreeBad_liftBind ρ z _ enc _ fun vs => ?_
  split_ifs
  · intro s
    rw [map_gateO_of_bad, map_gateO_of_bad]
    · intro x hx
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain ⟨r', hr3, hr4⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr2
      have e1 := memH_read_eq ρ hr1
      have e2 := memH_write_eq ρ hr3
      have hz := Body.run_isSome ρ k ι r'.2 hr4 z ι.vals (by
        rw [e2, e1]
        exact Mem.write_isSome_of_mem _ _ _ _ (by simp))
      simp only [badO, Mem.flag, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨_, hz⟩
    · intro x hx
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr1
      rw [(OracleAdv.returns_ret_iff _ _).1 hr2]
      simp [badO]
  · intro s
    rfl

end Gate

/-! ## Runs agreeing on the memory with `z` erased -/

/-- Related oracle programs followed by continuations whose runs have equal images at related
outputs have runs with equal images. -/
theorem rel_run_bind_map_eq {D R α β γ δ ε σ : Type} (O : σ → D → PMF (R × σ))
    {E : α → β → Prop} {A : OracleAdv D R α} {B : OracleAdv D R β}
    {f : α → OracleAdv D R γ} {g : β → OracleAdv D R δ} {F : γ × σ → ε} {G : δ × σ → ε}
    (h : OracleAdv.Rel E A B)
    (hfg : ∀ a b, E a b → ∀ s, (OracleAdv.run O (f a) s).map F = (OracleAdv.run O (g b) s).map G)
    (s : σ) : (OracleAdv.run O (A.bind f) s).map F = (OracleAdv.run O (B.bind g) s).map G := by
  induction h generalizing s with
  | ret a b hab => exact hfg a b hab s
  | rand p k₁ k₂ _ ih => simp only [OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k₁ k₂ _ ih => simp only [OracleAdv.bind, OracleAdv.run_query, PMF.map_bind, ih]

section Erase

variable (ρ : ParamVal) (z : Var)

/-- **Agreement on the memory with `z` erased.** From states agreeing outside `z` with the same
events, the runs of `pL` and `pR` agree on the outcome, the events and the memory with `z`
erased. -/
def AgreeEr {α : Type} (pL pR : Prog S (ImpSig.empty S) α) : Prop :=
  ∀ sL sR : HSt S, Mem.AgreeOn (· ≠ z) sL.1 sR.1 → sL.2 = sR.2 →
    Sim ρ (Mem.erase [z]) (Mem.erase [z]) pL pR sL sR

/-- Agreement on the memory with `z` erased at an effect that reads no array of `z`, followed by
agreeing continuations. -/
theorem agreeEr_liftBind {α : Type} (op : CvOp S (ImpSig.empty S)) (hop : op.ReadsIn (· ≠ z))
    {kL kR : op.Res → Prog S (ImpSig.empty S) α} (h : ∀ r, AgreeEr ρ z (kL r) (kR r)) :
    AgreeEr ρ z (.liftBind op kL) (.liftBind op kR) := by
  intro sL sR ha he
  unfold Sim runL
  change PMF.map _ (OracleAdv.run (noOracle Unit) ((memH ρ op sL).bind fun r =>
      Prog.run (memH ρ) (kL r.1) r.2) ()) =
    PMF.map _ (OracleAdv.run (noOracle Unit) ((memH ρ op sR).bind fun r =>
      Prog.run (memH ρ) (kR r.1) r.2) ())
  refine rel_run_bind_map_eq _ (memH_rel ρ _ op sL sR hop ⟨ha, he⟩) (fun a b hab s => ?_) ()
  obtain ⟨h1, h2, h3⟩ := hab
  rw [← h1]
  exact h a.1 a.2 b.2 h2 h3

/-- A body without `z` agrees with itself on the memory with `z` erased. -/
theorem agreeEr_refl (ι : IdxEnv) (k : Body S (ImpSig.empty S)) (hk : k.occurs z = false) :
    AgreeEr ρ z (k.lower ρ ι) (k.lower ρ ι) := by
  intro sL sR ha he
  have hr := Body.run_congr ρ k ι (· ≠ z) (fun x hx hxz => by subst hxz; simp [hk] at hx) sL sR
    ⟨ha, he⟩
  have hE : ∀ a b : Out S × HSt S,
      (a.1 = b.1 ∧ (Mem.AgreeOn (· ≠ z) a.2.1 b.2.1 ∧ a.2.2 = b.2.2)) →
      (a.1, a.2.1.erase [z], a.2.2) = (b.1, b.2.1.erase [z], b.2.2) := by
    rintro a b ⟨h1, h2, h3⟩
    rw [h1, h3, Mem.erase_eq_of_agree (X := [z])
      ⟨fun y hy => h2.1 y (by simpa using hy), h2.2.1, h2.2.2⟩]
  have := OracleAdv.Rel.run_map_eq (noOracle Unit) hE hr ()
  have e : ∀ p : PMF ((Out S × HSt S) × Unit),
      p.map (fun r => (r.1.1, r.1.2.1.erase [z], r.1.2.2)) =
        (p.map fun x => ((x.1.1, x.1.2.1.erase [z], x.1.2.2), x.2)).map Prod.fst := fun p => by
    rw [PMF.map_comp]
    rfl
  unfold Sim runL
  rw [e, e, this]

/-- Agreement on the memory with `z` erased of the draws of the first activation of variables
other than `z`, followed by agreeing continuations. -/
theorem agreeEr_initFold {β : Type} {f g : Unit → Prog S (ImpSig.empty S) β}
    (h : AgreeEr ρ z (f ()) (g ())) : ∀ l : List (Var × S.Ty),
      AgreeEr ρ z (PFunctor.FreeM.bind (initFold l (.pure ())) f)
        (PFunctor.FreeM.bind (initFold l (.pure ())) g)
  | [] => h
  | xt :: l => agreeEr_liftBind ρ z (.sample xt.2) trivial fun v =>
      agreeEr_liftBind ρ z (.write [] [(xt.1, ⟨xt.2, v⟩)]) trivial fun _ => agreeEr_initFold h l

/-- **The recorded test, on the memory with `z` erased.** `if c then (z <- c; k) else k` agrees
with `k` when `k` has no `z`. -/
theorem agreeEr_insFlag (ι : IdxEnv) (c : Exp S) (k : Body S (ImpSig.empty S))
    (hk : k.occurs z = false) : AgreeEr ρ z ((insFlag z c k).lower ρ ι) (k.lower ρ ι) := by
  intro sL sR ha he
  simp only [insFlag, Body.lower]
  refine sim_readL ?_
  split_ifs
  · refine sim_readL (sim_writeL ?_)
    refine agreeEr_refl ρ z ι k hk _ sR ⟨fun y hy => ?_, ha.2.1, ha.2.2⟩ he
    funext w
    change (sL.1.write ι.vals [(z, _)]).arr y w = _
    rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simpa using hy))]
    exact congrFun (ha.1 y hy) w
  · exact agreeEr_refl ρ z ι k hk sL sR ha he

/-- Agreement on the memory with `z` erased gives the simulation with the right memory unmapped,
when the outcomes of the right run have no defined array cell of `z`. -/
theorem sim_id_of_agreeEr {α : Type} {pL pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ (Mem.erase [z]) (Mem.erase [z]) pL pR sL sR)
    (hR : ∀ x ∈ (runL ρ pR sR).support, ∀ w, x.1.2.1.arr z w = none) :
    Sim ρ (Mem.erase [z]) id pL pR sL sR := by
  unfold Sim at h ⊢
  rw [h]
  refine pmf_bind_congr_on_support _ fun x hx => ?_
  have hm : x.1.2.1.erase [z] = x.1.2.1 := by
    unfold Mem.erase
    congr 1
    funext y
    by_cases hy : y = z
    · subst hy
      funext w
      simp [hR x hx w]
    · simp [hy]
  simp only [Function.comp_apply, hm, id]

end Erase

/-! ## Runs writing no array of `z` -/

/-- An effect writes no array cell of `z`. -/
def CvOp.NoWr (z : Var) : CvOp S Imp → Prop
  | .write _ bs => ∀ b ∈ bs, b.1 ≠ z
  | _ => True

section NoWr

variable (ρ : ParamVal) (z : Var)

/-- An effect of the memory handler writing no array cell of `z` keeps the array of `z`. -/
theorem memH_arr_noWr {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hr : (memH ρ op s).Returns r) (hw : op.NoWr z) : r.2.1.arr z = s.1.arr z := by
  cases op
  case write ĩ bs =>
    rw [memH_write_eq ρ hr]
    funext w
    refine Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => ?_)
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    exact hw b hb e
  all_goals
    obtain ⟨bs, hbs, e⟩ := memH_arr ρ hr (ĩ := []) (X := []) trivial
    rw [e]
    funext w
    refine Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => ?_)
    obtain ⟨b, hb, _⟩ := List.mem_map.1 h
    exact absurd (hbs b hb) (by simp)

/-- A run whose effects write no array cell of `z` keeps the array of `z`. -/
theorem Prog.run_arr_noWr {α : Type} (prog : Prog S Imp α) (s : HSt S)
    (hs : Prog.Safe (memH ρ) (fun op _ => op.NoWr z) (fun _ _ => True) prog s) {x : α × HSt S}
    (hr : (Prog.run (memH ρ) prog s).Returns x) : x.2.1.arr z = s.1.arr z := by
  induction prog generalizing s with
  | pure a => rw [(OracleAdv.returns_ret_iff _ _).1 hr]
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    rw [ih r.1 r.2 (hs.2 r hr1) hr2, memH_arr_noWr ρ z hr1 hs.1]

/-- The draws of the first activation of variables other than `z` write no array cell of
`z`. -/
theorem initFold_noWr : ∀ (l : List (Var × S.Ty)) (s : HSt S), z ∉ l.map Prod.fst →
    Prog.Safe (memH ρ) (fun op _ => op.NoWr z) (fun _ _ => True)
      (initFold l (.pure ()) : Prog S Imp Unit) s
  | [], _, _ => trivial
  | xt :: l, _, h => ⟨trivial, fun _ _ => ⟨fun b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      rintro rfl
      simp at h, fun r' _ => initFold_noWr l r'.2 fun h' => h (by simp [h'])⟩⟩

/-- A call of a declaration whose arguments and definitions are not `z`, in a package that does
not draw `z`, keeps the array of `z`. -/
theorem Pkg.callProg_arr (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp)
    (hi : z ∉ P.init.map Prod.fst) (hx : z ∉ xs.map Prod.fst) (hb : z ∉ b.defs) (s : HSt S)
    {x : Out S × HSt S} (hr : (Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) s).Returns x) :
    x.2.1.arr z = s.1.arr z := by
  refine Prog.run_arr_noWr ρ z _ s ?_ hr
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_
    fun _ _ _ => ⟨fun bv hbv e => ?_, fun r _ => ?_⟩
  · cases started
    · exact initFold_noWr ρ z P.init s hi
    · trivial
  · exact hx (e ▸ (List.of_mem_zip hbv).1)
  · refine Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
      (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)
    cases op
    case write w bs => exact fun bv hbv e => hb (e ▸ hw.2 bv hbv)
    all_goals trivial

end NoWr

/-! ## Bad probabilities on an invariant -/

/-- From a state of an invariant, runs with bad predicates agreeing on the invariant are
equal. -/
theorem loop_congr_inv {τ E O ζ : Type} (Y : Sys τ E O) (Inv : τ → Prop)
    (hpres : ∀ t e, Inv t → ∀ q, IsOutcome (Y.step t e) q → Inv q.1) {bad bad' : τ → Bool}
    (hb : ∀ t, Inv t → bad t = bad' t) (Z : Strat ζ E O) :
    ∀ (n : ℕ) (c : ζ × τ × Bool), Inv c.2.1 → loop Y bad Z n c = loop Y bad' Z n c := by
  intro n
  induction n with
  | zero => intro c _; rfl
  | succ n ih =>
    intro c hc
    simp only [loop]
    congr 1
    funext a
    refine bind_congr_isOutcome fun p hp => ?_
    have hq := hpres _ _ hc p hp
    rw [hb _ hq]
    congr 1
    funext z'
    exact ih _ hq

/-- **`prBad` on an invariant.** For an invariant holding initially and kept by the steps, the
bad probability depends on the bad predicate only on the states of the invariant. -/
theorem prBad_congr_inv {τ E O ζ : Type} (Y : Sys τ E O) (Inv : τ → Prop) (h0 : Inv Y.init)
    (hpres : ∀ t e, Inv t → ∀ q, IsOutcome (Y.step t e) q → Inv q.1) {bad bad' : τ → Bool}
    (hb : ∀ t, Inv t → bad t = bad' t) (Z : Env (Strat ζ E O) ζ) :
    prBad Y bad Z = prBad Y bad' Z := by
  unfold prBad run
  rw [hb _ h0, loop_congr_inv Y Inv hpres hb Z.input _ _ h0]

/-- Steps given by a distribution, discarded at bad successors, are equal when the
distributions agree on the outcomes whose successors are not bad. -/
theorem bind_goodK_liftPMF {β δ τ α : Type} (X₁ X₂ : PMF β) (F₁ : β → δ) (F₂ : δ → τ × α)
    (bad : τ → Bool) (badB : β → Bool) (hbad : ∀ r, bad (F₂ (F₁ r)).1 = badB r)
    (h : X₁.map (fun r => if badB r then none else some r) =
      X₂.map (fun r => if badB r then none else some r)) :
    SPComp.bind (SPComp.map F₂ (SPComp.map F₁ (liftPMF X₁))) (goodK bad) =
      SPComp.bind (SPComp.map F₂ (SPComp.map F₁ (liftPMF X₂))) (goodK bad) := by
  have e : ∀ X : PMF β, SPComp.bind (SPComp.map F₂ (SPComp.map F₁ (liftPMF X))) (goodK bad) =
      SPComp.bind (liftPMF (X.map fun r => if badB r then none else some r)) fun o =>
        match o with
        | none => SPComp.fail
        | some r => SPComp.pure (F₂ (F₁ r)) := by
    intro X
    rw [← liftPMF_bind_pure]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
    funext r
    simp only [goodK, hbad]
    split <;> rfl
  rw [e, e, h]

/-! ## Packages with their bodies mapped twice -/

/-- Mapping the bodies of an oracle set twice maps them by the composite. -/
theorem OSet.mapBody_comp (T T' : Body S Imp → Body S Imp) :
    ∀ Q : OSet S Imp I, (Q.mapBody T).mapBody T' = Q.mapBody (T' ∘ T)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapBody, OSet.mapBody_comp T T' Q₁, OSet.mapBody_comp T T' Q₂]
  | .repl i n Q => by simp only [OSet.mapBody, OSet.mapBody_comp T T' Q]
  | .decl .. => rfl

/-- Mapping the bodies of a package twice maps them by the composite. -/
theorem Pkg.mapBody_comp (T T' : Body S Imp → Body S Imp) (P : Pkg S Imp I) :
    (P.mapBody T).mapBody T' = P.mapBody (T' ∘ T) := by
  simp only [Pkg.mapBody, OSet.mapBody_comp, List.map_map, Function.comp_def]

/-- An oracle set whose declarations satisfy `p` is kept by a map of bodies fixing the bodies
of declarations satisfying `p`. -/
theorem OSet.mapBody_of_allDecl (T : Body S Imp → Body S Imp)
    (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)
    (hT : ∀ xs b g, p xs b g = true → T b = b) :
    ∀ Q : OSet S Imp I, Q.allDecl p = true → Q.mapBody T = Q
  | .nil, _ => rfl
  | .par Q₁ Q₂, h => by
    simp only [OSet.allDecl, Bool.and_eq_true] at h
    simp only [OSet.mapBody, OSet.mapBody_of_allDecl T p hT Q₁ h.1,
      OSet.mapBody_of_allDecl T p hT Q₂ h.2]
  | .repl i n Q, h => by
    simp only [OSet.mapBody, OSet.mapBody_of_allDecl T p hT Q h]
  | .decl o xs b g, h => by simp only [OSet.mapBody, hT xs b g h]

/-- A package whose declarations satisfy `p` is kept by a map of bodies fixing the bodies of
declarations satisfying `p`. -/
theorem Pkg.mapBody_of_allDecl (T : Body S Imp → Body S Imp)
    (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)
    (hT : ∀ xs b g, p xs b g = true → T b = b) (P : Pkg S Imp I) (h : P.allDecl p = true) :
    P.mapBody T = P := by
  simp only [Pkg.allDecl, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨init, cells, oracles, sites⟩ := P
  simp only [Pkg.mapBody, OSet.mapBody_of_allDecl T p hT oracles h.1, Pkg.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id sites]
  exact List.map_congr_left fun e he => by
    rw [OSet.mapBody_of_allDecl T p hT e.2 (h.2 e he)]
    rfl

/-- An instance of a package for which `z` is fresh: `z` is not drawn, not an argument, and
does not occur in the body nor is defined by it. -/
theorem Pkg.freshB_inst (ρ : ParamVal) {P : Pkg S Imp I} {z : Var} (h : P.freshB z = true)
    {av : AvailMap} {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (hi : P.inst? ρ av o ĩ = some (ι, xs, b)) :
    z ∉ P.init.map Prod.fst ∧ z ∉ xs.map Prod.fst ∧ b.occurs z = false ∧ z ∉ b.defs := by
  simp only [Pkg.freshB, Bool.and_eq_true] at h
  obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P h.2 hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
  simp only [Bool.not_eq_true'] at h
  grind

/-- A guard of a package for which `z` is fresh does not read `z`. -/
theorem Pkg.freshB_guard (ρ : ParamVal) {P : Pkg S Imp I} {z : Var} (h : P.freshB z = true)
    {av : AvailMap} {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {g : List (Exp S)}
    (hg : P.guard? ρ av o ĩ = some (ι, g)) : ∀ c ∈ g, c.occurs z = false := by
  simp only [Pkg.freshB, Bool.and_eq_true] at h
  obtain ⟨xs, b, hp⟩ := Pkg.allDecl_guard? ρ _ P h.2 hg
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  intro c hc
  grind only [Exp.occursList_eq_any, = List.any_eq]

/-! ## Soundness -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The insertion and the recorded test at a declaration body agree up to bad outcomes. -/
theorem agreeBad_modAt (z : Var) (e : S.EvName) (c : Exp S) (b₀ k : Body S (ImpSig.empty S))
    (q : Path) (hk : b₀.at? q = some k) (ι : IdxEnv) (b : Body S (ImpSig.empty S))
    (hb : b.occurs z = false) :
    AgreeBad ρ z (enc.ev e []) enc ((b₀.modAt q (insEv e c) b).lower ρ ι)
      ((b₀.modAt q (insFlag z c) b).lower ρ ι) := by
  simp only [Body.modAt, hk]
  split_ifs with hbb
  · subst hbb
    exact Body.lower_replace_rel ρ ι z (AgreeBad ρ z (enc.ev e []) enc)
      (fun op _ _ _ h => agreeBad_liftBind ρ z _ enc op h) (fun _ _ _ => rfl) q b _ _ hb
      (agreeBad_insEv ρ z enc ι e c k)
  · intro s
    rfl

/-- The recorded test at a declaration body agrees with the body on the memory with `z`
erased. -/
theorem agreeEr_modAt (z : Var) (c : Exp S) (b₀ k : Body S (ImpSig.empty S)) (q : Path)
    (hk : b₀.at? q = some k) (ι : IdxEnv) (b : Body S (ImpSig.empty S))
    (hb : b.occurs z = false) :
    AgreeEr ρ z ((b₀.modAt q (insFlag z c) b).lower ρ ι) (b.lower ρ ι) := by
  simp only [Body.modAt, hk]
  split_ifs with hbb
  · subst hbb
    have h := Body.lower_replace_rel ρ ι z (AgreeEr ρ z)
      (fun op _ _ hop h => agreeEr_liftBind ρ z op hop h) (agreeEr_refl ρ z ι) q b _ _ hb
      (agreeEr_insFlag ρ z ι c k (Body.occurs_at? z q b k hk hb))
    rwa [Body.replace_self q b k hk] at h
  · exact agreeEr_refl ρ z ι b hb

/-- A call of the denotation of a package for which `z` is fresh keeps the array of `z`. -/
theorem Pkg.den_body_arr (P : Game S I) {z : Var} (hP : P.freshB z = true) (st : DenSt S)
    (o : I.Orc) (i : I.Idx o) (a : I.Arg o) {r : DenSt S × CvRet (I.Res o) × List I.Ev}
    (hr : ((P.den ρ enc).body st o i a).Returns r) : r.1.mem.arr z = st.mem.arr z := by
  simp only [Pkg.den] at hr
  split at hr
  · rw [(OracleAdv.returns_ret_iff _ _).1 hr]
  · rename_i ι xs b hi
    obtain ⟨x, hx1, hx2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    rw [(OracleAdv.returns_ret_iff _ _).1 hx2]
    obtain ⟨h1, h2, -, h4⟩ := Pkg.freshB_inst ρ hP hi
    exact Pkg.callProg_arr ρ z P _ ι xs _ b h1 h2 h4 _ hx1

/-- Distributions agreeing up to bad outcomes have equal images under a map that is constant on
the bad outcomes and injective on the others. -/
theorem map_eq_of_gateO (z : Var) (ev₀ : I.Ev) {β : Type} [Inhabited β]
    {p₁ p₂ : PMF ((Out S × HSt S) × Unit)} (F : (Out S × HSt S) × Unit → β)
    (hF : ∀ x y, gateO z ev₀ enc x = gateO z ev₀ enc y → F x = F y)
    (h : p₁.map (gateO z ev₀ enc) = p₂.map (gateO z ev₀ enc)) : p₁.map F = p₂.map F := by
  classical
  let F' : Option (Out S × HSt S) → β := fun o =>
    if hx : ∃ x, gateO z ev₀ enc x = o then F hx.choose else default
  have e : F = F' ∘ gateO z ev₀ enc := by
    funext x
    have hx : ∃ y, gateO z ev₀ enc y = gateO z ev₀ enc x := ⟨x, rfl⟩
    simp only [Function.comp, F', hx, ↓reduceDIte]
    exact (hF _ _ hx.choose_spec).symm
  rw [e, ← PMF.map_comp, ← PMF.map_comp, h]

/-- **Calls up to bad outcomes.** Two packages with the bodies of the instances of `G` mapped
by `T₁` and `T₂`, whose call programs agree up to bad outcomes, have calls with the same
distribution of outcomes whose successor states are not bad. -/
theorem den_gate (G : Game S I) (T₁ T₂ : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (z : Var) (ev₀ : I.Ev) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (h : ∀ ι xs b, G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      AgreeBad ρ z ev₀ enc ((G.mapBody T₁).callProg ρ st.started ι xs (enc.arg o a) (T₁ b))
        ((G.mapBody T₂).callProg ρ st.started ι xs (enc.arg o a) (T₂ b))) :
    PMF.map (fun r : (DenSt S × Unit) × CvRet (I.Res o) × List I.Ev =>
        if (decide (ev₀ ∈ r.2.2) || r.1.1.mem.flag z) = true then none else some r)
      (PMF.map (fun x => ((x.1.1, x.2), x.1.2))
        (OracleAdv.run (noOracle Unit) (((G.mapBody T₁).den ρ enc).body st o i a) ())) =
    PMF.map (fun r : (DenSt S × Unit) × CvRet (I.Res o) × List I.Ev =>
        if (decide (ev₀ ∈ r.2.2) || r.1.1.mem.flag z) = true then none else some r)
      (PMF.map (fun x => ((x.1.1, x.2), x.1.2))
        (OracleAdv.run (noOracle Unit) (((G.mapBody T₂).den ρ enc).body st o i a) ())) := by
  simp only [Pkg.den, Pkg.inst?_mapBody]
  cases hi : G.inst? ρ st.avail o (enc.idx o i) with
  | none => rfl
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    simp only [Option.map_some, PMF.map_comp]
    refine (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).symm
    rw [PMF.map_comp, PMF.map_comp]
    refine map_eq_of_gateO enc z ev₀ (β := Option ((DenSt S × Unit) × CvRet (I.Res o) × List I.Ev))
      _ (fun x y hxy => ?_) (h ι xs b hi (st.mem, []))
    obtain ⟨x1, ⟨⟩⟩ := x
    obtain ⟨y1, ⟨⟩⟩ := y
    have key : ∀ w : Out S × HSt S, (decide (ev₀ ∈ List.map (fun ev => enc.ev ev.1 ev.2) w.2.2) ||
        Mem.flag z (st.after ι w.1.2 w.2.1).mem) = badO z ev₀ enc w := fun w => rfl
    simp only [Function.comp_apply, key]
    unfold gateO at hxy
    by_cases hx : badO z ev₀ enc x1 = true <;> by_cases hy : badO z ev₀ enc y1 = true <;>
      simp_all

/-- **Soundness of `insertEvent`, at a fresh variable.** -/
theorem insertEvent_core (G : Game S I) (b₀ k : Body S (ImpSig.empty S)) (q : Path)
    (e : S.EvName) (c : Exp S) (z : Var) (hk : b₀.at? q = some k) (hG : G.freshB z = true)
    (hG' : (G.mapBody (b₀.modAt q (insEv e c))).freshB z = true) :
    Realizes (G.game ρ enc).sys ((G.mapBody (b₀.modAt q (insEv e c))).game ρ enc).sys
      fun _ Z => prBad ((G.mapBody (b₀.modAt q (insEv e c))).game ρ enc).sys
        (((G.mapBody (b₀.modAt q (insEv e c))).game ρ enc).evBad (enc.ev e [])) Z := by
  set G' := G.mapBody (b₀.modAt q (insEv e c)) with hG'def
  set G₂ := G.mapBody (b₀.modAt q (insFlag z c)) with hG₂def
  set ev₀ := enc.ev e [] with hev₀
  let bad : CvConf (G'.game ρ enc) → Bool := fun cf =>
    (G'.game ρ enc).evBad ev₀ cf || cf.st.1.mem.flag z
  have hagree : ∀ cf a, bad cf = false →
      SPComp.bind ((G'.game ρ enc).sys.step cf a) (goodK bad) =
        SPComp.bind (((G'.game ρ enc).sysOf (G₂.game ρ enc).call).step cf a) (goodK bad) := by
    rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ a hcf
    simp only [bad, Bool.or_eq_false_iff] at hcf
    simp only [CvGame.sysOf, CvGame.sys, CvGame.kernel]
    split_ifs with hb
    · rfl
    · refine bind_goodK_liftPMF _ _ _ _ bad (fun r => decide (ev₀ ∈ r.2.2) || r.1.1.mem.flag z)
        (fun r => ?_) ?_
      · simp [bad, CvGame.evBad, CvGame.next]
        grind [CvGame.evBad, CvGame.next]
      · refine den_gate ρ enc G _ _ z ev₀ st a.1 a.2.1 a.2.2 fun ι xs b hi => ?_
        obtain ⟨-, -, h3, -⟩ := Pkg.freshB_inst ρ hG hi
        exact agreeBad_bind ρ z ev₀ enc _ fun _ => agreeBad_liftBind ρ z ev₀ enc _ fun _ =>
          agreeBad_modAt ρ enc z e c b₀ k q hk ι b h3
  have h1 : Realizes (G'.game ρ enc).sys ((G'.game ρ enc).withCall (G₂.game ρ enc).call).sys
      fun _ Z => prBad (G'.game ρ enc).sys bad Z :=
    insert_event _ _ bad (fun _ _ _ _ => liftPMF_noFail _) (fun _ _ _ _ => liftPMF_noFail _)
      hagree
  have hEq : (G'.game ρ enc).withCall (G₂.game ρ enc).call = G₂.game ρ enc := by
    simp only [CvGame.withCall]
    congr 1
    · funext s o i
      simp only [Pkg.den, hG'def, hG₂def, Pkg.inst?_mapBody, Option.isSome_map]
    · funext s o i a
      simp only [Pkg.den, hG'def, hG₂def, Pkg.guardOk_mapBody]
  have hGd := hG
  simp only [Pkg.freshB, Bool.and_eq_true] at hGd
  have hTb : ∀ b : Body S (ImpSig.empty S), b.occurs z = false →
      (fun b' => if b' = b₀.replace q (insFlag z c k) then b₀ else b')
        (b₀.modAt q (insFlag z c) b) = b := by
    intro b hbo
    by_cases hbb : b = b₀
    · subst hbb
      simp [Body.modAt, hk]
    · simp only [Body.modAt, hbb, ↓reduceIte]
      split_ifs with hb2
      · have := Body.occurs_replace z q b₀ (insFlag z c k) (by simp [hk])
          (by simp [insFlag, Body.occurs])
        rw [← hb2, hbo] at this
        exact absurd this Bool.false_ne_true
      · rfl
  have hT : G₂.mapBody (fun b' => if b' = b₀.replace q (insFlag z c k) then b₀ else b') = G := by
    rw [hG₂def, Pkg.mapBody_comp]
    refine Pkg.mapBody_of_allDecl _ _ (fun xs b g hp => ?_) G hGd.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact hTb b hp.1.1.2
  have h2 : Realizes (G₂.game ρ enc).sys (G.game ρ enc).sys fun _ _ => 0 := by
    refine hT ▸ Pkg.realizes_mapBody ρ enc G₂ _ (Mem.erase [z]) (fun _ => True) trivial ?_ ?_
      (fun _ _ _ _ _ _ _ => trivial) ?_
    · unfold Mem.erase Pkg.initMem
      congr 1
      funext y
      split <;> rfl
    · intro st _ o ĩ vs
      refine G₂.guardOk_erase ρ [z] (fun av o ĩ ι g hgd c' hc y hy => ?_) _ _ o ĩ vs
      rw [hG₂def, Pkg.guard?_mapBody] at hgd
      simp only [List.mem_singleton] at hy
      subst hy
      exact Pkg.freshB_guard ρ hG hgd c' hc
    · intro st o i a ι xs b₂ _ hi
      rw [hG₂def, Pkg.inst?_mapBody, Option.map_eq_some_iff] at hi
      obtain ⟨⟨ι', xs', b⟩, hib, he⟩ := hi
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨h1, h2', h3', h4⟩ := Pkg.freshB_inst ρ hG hib
      have hTb' := hTb b h3'
      dsimp only at hTb'
      rw [hTb']
      have hbody := agreeEr_modAt ρ z c b₀ k q hk ι' b h3'
      have hcall : AgreeEr ρ z
          (G₂.callProg ρ st.started ι' xs' (enc.arg o a) (b₀.modAt q (insFlag z c) b))
          (G₂.callProg ρ st.started ι' xs' (enc.arg o a) b) := by
        unfold Pkg.callProg
        cases st.started
        · exact agreeEr_initFold ρ z (agreeEr_liftBind ρ z (.write _ _) trivial fun _ => hbody) _
        · exact agreeEr_liftBind ρ z (.write _ _) trivial fun _ => hbody
      refine sim_id_of_agreeEr ρ z (hcall _ _ ⟨fun y hy => ?_, rfl, rfl⟩ rfl) fun x hx w => ?_
      · exact (Mem.erase_arr_of_not_mem [z] st.mem y (by simpa using hy)).symm
      · rw [Pkg.callProg_arr ρ z G₂ st.started ι' xs' (enc.arg o a) b h1 h2' h4 _
          (OracleAdv.returns_of_mem_support_run _ _ _ _ hx)]
        simp [Mem.erase]
  have h3 : ∀ (ζ : Type) (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ),
      prBad (G'.game ρ enc).sys bad Z =
        prBad (G'.game ρ enc).sys ((G'.game ρ enc).evBad ev₀) Z := by
    intro ζ Z
    refine prBad_congr_inv _ (fun cf => ∀ w, cf.st.1.mem.arr z w = none) (fun _ => rfl) ?_ ?_ Z
    · intro cf a hcf q' hq
      by_cases hb : (G'.game ρ enc).blocked cf a = true
      · rw [sys_step_blocked _ cf a hb] at hq
        rw [← isOutcome_pure hq]
        exact hcf
      · rw [pGame_step_attach cf a (by simpa using hb)] at hq
        obtain ⟨x, -, hx⟩ := isOutcome_bind hq
        rw [← isOutcome_pure hx]
        obtain ⟨y, hy, hxy⟩ := (PMF.mem_support_map_iff _ _ _).1 x.2
        intro w
        rw [← hxy]
        change y.1.1.mem.arr z w = none
        rw [Pkg.den_body_arr ρ enc G' hG' _ _ _ _ (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)]
        exact hcf w
    · intro cf hcf
      simp [bad, Mem.flag_eq_false.2 hcf]
  rw [hEq] at h1
  intro ζ
  refine (((h1 ζ).triangle (h2 ζ)).symm).mono fun Z => ?_
  simp [h3]

/-- **Soundness of `insertEvent`.** A game and the game `insertEvent e c s p q` returns are
indistinguishable with bound the probability that the run of the returned game executes the
event `e`. -/
theorem insertEvent_sound {G G' : Game S I} (e : S.EvName) (c : Exp S) (s : Option Site)
    (p q : Path) (h : insertEvent e c s p q G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ Z => prBad (G'.game ρ enc).sys ((G'.game ρ enc).evBad (enc.ev e [])) Z := by
  unfold insertEvent at h
  split at h
  · cases h
  · rename_i b₀ _
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hq, hG⟩, hG'⟩ := hc
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
    exact insertEvent_core ρ enc G b₀ k q e c _ hk hG hG'

end Sound

end CatCrypt.GameLang

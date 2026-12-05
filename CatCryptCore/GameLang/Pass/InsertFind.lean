/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports
public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.Event

/-!
# Insertion of a `find` and of a pattern match

CryptoVerif's `insert` of a `find` or of a `let` pattern match whose branches continue with the
same body, as passes of the game language: the analogues of `insertTest` (core
`GameLang/Pass/InsertTest.lean`) for instructions that bind variables. `insertFind s p q` replaces
the body `b` at the path `p` of the oracle set of the site `s` by
`find (ū ≤ Ñ suchthat defined(…) && c then b) orfind … else b`, every branch of the branch
conditions `q` continuing with `b`; `insertLet s p pat m` replaces it by
`let pat = m in b else b`. The inserted instruction binds the index variables of its branches, or
the variables of its pattern, which later passes read (`simplify` with the branch facts, the
replacement of terms).

Both passes are checked by their inverse, the bottom-up rewrite by `Body.bindSame X`, which
replaces each `find` and each pattern match whose branches all continue with one body, binding
variables of `X` only, by that body; the variables `X` bound by the inserted instruction must be
fresh in the package (`Pkg.freshB`).

**Soundness over imports.** The runs of a body and of its image under the rewrite agree on the
memory with `X` erased, from memories agreeing outside `X`, against every oracle
(`Body.agreeEraseOver_rw`): an inserted instruction runs on the left only, and its draw of a
candidate or its match is a distribution whose every outcome continues with the same body after
writes of variables of `X` only. With the memory map erasing `X`, the package with the insertion
and its image realize each other at distance `0` over every keyed game of the imports
(`Pkg.realizes_sysOver_mapBody`), and the form for games follows at the oracle without queries
(`Pkg.realizes_mapBody`).

## Main definitions

* `Branches.ofQuery`, `insFind`, `insLet` — the inserted instructions.
* `Body.bindSame` — the node map of the inverse.
* `insertBind`, `insertFind`, `insertLet` — the passes.
* `AgreeEraseOver` — runs agreeing on the memory with a list of variables erased, against an
  oracle.

## Main results

* `Body.agreeEraseOver_rw` — a body and its rewrite by `Body.bindSame X` agree on the memory with
  `X` erased against every oracle.
* `insertBind_sound_over`, `insertFind_sound_over`, `insertLet_sound_over` — soundness over every
  keyed game of the imports, at bound `0`.
* `insertBind_sound`, `insertFind_sound`, `insertLet_sound` — soundness for games, at bound `0`.

## References

* Blanchet, *A computationally sound mechanized prover for security protocols*, IEEE TDSC 2008
  (the `insert` transformation).

Search words: insert find, insert let, inserted pattern match, game transformation, fresh
variables, erasure, soundness over imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The inserted instructions and the inverse -/

/-- The branches of the branch conditions `q`, each continuing with `k`. -/
def Branches.ofQuery (k : Body S Imp) : FindQ S → Branches S Imp
  | [] => .nil
  | br :: q => .cons br.1 br.2.1 br.2.2 k (Branches.ofQuery k q)

/-- The index variables bound by the branch conditions of a `find`. -/
def FindQ.vars (q : FindQ S) : List Var := q.flatMap fun br => br.1.map Prod.fst

/-- `find` over the branch conditions `q`, every branch and the else branch continuing with
`k`. -/
def insFind (q : FindQ S) (k : Body S Imp) : Body S Imp := .find (Branches.ofQuery k q) k

/-- `let pat = m in k else k`. -/
def insLet (pat : Pat S) (m : Exp S) (k : Body S Imp) : Body S Imp := .letPat pat m k k

/-- Whether every branch continues with `k` and binds index variables of `X` only. -/
def Branches.sameCont (X : List Var) (k : Body S Imp) : Branches S Imp → Bool
  | .nil => true
  | .cons us _ _ k' rest =>
    us.all (fun u => X.contains u.1) && decide (k' = k) && Branches.sameCont X k rest

/-- **The node map of the inverse of `insertFind` and `insertLet`.** A `find` whose branches and
else branch continue with `k`, binding index variables of `X` only, becomes `k`; so does a pattern
match with equal branches binding variables of `X` only. -/
def Body.bindSame (X : List Var) : Body S Imp → Option (Body S Imp)
  | .find bs k => if bs.sameCont X k then some k else none
  | .letPat p _ k₁ k₂ => if k₁ = k₂ ∧ p.vars.all (X.contains ·) then some k₁ else none
  | _ => none

/-- **Insertion of a binding instruction.** The body `b` at the path `p` of the oracle set of the
site `s` replaced by `f b`, when the variables `X` are fresh in the package and the rewrite by
`Body.bindSame X` maps the result back to the package; `none` otherwise. -/
def insertBind (X : List Var) (f : Body S Imp → Body S Imp) (s : Option Site) (p : Path)
    (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.at? s p with
  | none => none
  | some b =>
    if X.all (P.freshB ·) &&
        decide ((P.replace s p (f b)).mapBody (Body.rw (Body.bindSame X)) = P) then
      some (P.replace s p (f b))
    else none

/-- **CryptoVerif's `insert` of a `find`.** The body `b` at the path `p` of the oracle set of the
site `s` replaced by a `find` over the branch conditions `q` whose branches and else branch
continue with `b`; the index variables of `q` are fresh. -/
def insertFind (s : Option Site) (p : Path) (q : FindQ S) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  insertBind q.vars (insFind q) s p P

/-- **CryptoVerif's `insert` of a pattern match.** The body `b` at the path `p` of the oracle set
of the site `s` replaced by `let pat = m in b else b`; the variables of `pat` are fresh. -/
def insertLet (s : Option Site) (p : Path) (pat : Pat S) (m : Exp S) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  insertBind pat.vars (insLet pat m) s p P

/-! ## Branches whose bodies continue alike -/

/-- Whether the variable `x` occurs in a body of a branch of a `find`. -/
def Branches.bodiesOcc (x : Var) : Branches S Imp → Bool
  | .nil => false
  | .cons _ _ _ k rest => k.occurs x || Branches.bodiesOcc x rest

/-- A variable occurring in no part of the branches occurs in none of their bodies. -/
theorem Branches.bodiesOcc_eq_false (x : Var) :
    ∀ bs : Branches S Imp, Branches.occurs x bs = false → bs.bodiesOcc x = false
  | .nil, _ => rfl
  | .cons _ _ _ _ rest, h => by
    simp only [Branches.occurs, Bool.or_eq_false_iff] at h
    simp [Branches.bodiesOcc, h.1.2, Branches.bodiesOcc_eq_false x rest h.2]

/-- Branches continuing with `k` have bodies without the variables `k` does not mention. -/
theorem Branches.bodiesOcc_of_sameCont {X : List Var} {k : Body S Imp} (x : Var)
    (hk : k.occurs x = false) :
    ∀ bs : Branches S Imp, bs.sameCont X k = true → bs.bodiesOcc x = false
  | .nil, _ => rfl
  | .cons _ _ _ _ rest, h => by
    simp only [Branches.sameCont, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Branches.bodiesOcc, h.1.2, hk, Branches.bodiesOcc_of_sameCont x hk rest h.2]

/-- A branch of branches continuing with `k`, below their number, continues with `k`. -/
theorem Branches.lowerAt_of_sameCont (ρ : ParamVal) (ι : IdxEnv) {X : List Var}
    {k : Body S Imp} :
    ∀ (bs : Branches S Imp) (j : ℕ), bs.sameCont X k = true → j < bs.query.length →
      Branches.lowerAt ρ ι bs j = k.lower ρ ι
  | .nil, _, _, hj => by simp [Branches.query] at hj
  | .cons _ _ _ _ rest, 0, h, _ => by
    simp only [Branches.sameCont, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Branches.lowerAt, h.1.2]
  | .cons _ _ _ _ rest, j + 1, h, hj => by
    simp only [Branches.sameCont, Bool.and_eq_true] at h
    simp only [Branches.query, List.length_cons, Nat.add_lt_add_iff_right] at hj
    exact Branches.lowerAt_of_sameCont ρ ι rest j h.2 hj

/-- The index variables of a branch of branches continuing with `k` are in `X`. -/
theorem Branches.vars_of_sameCont {X : List Var} {k : Body S Imp} :
    ∀ (bs : Branches S Imp) (j : ℕ), bs.sameCont X k = true → ∀ u ∈ bs.vars j, u.1 ∈ X
  | .nil, j, _, u, hu => by simp [Branches.vars, Branches.query] at hu
  | .cons us _ _ _ rest, 0, h, u, hu => by
    simp only [Branches.sameCont, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
    simp only [Branches.vars, Branches.query, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at hu
    exact h.1.1 u hu
  | .cons _ _ _ _ rest, j + 1, h, u, hu => by
    simp only [Branches.sameCont, Bool.and_eq_true] at h
    simp only [Branches.vars, Branches.query, List.getElem?_cons_succ] at hu
    exact Branches.vars_of_sameCont rest j h.2 u hu

/-- `Branches.rw` keeps the index variables of each branch. -/
theorem Branches.vars_rw (f : Body S Imp → Option (Body S Imp)) (bs : Branches S Imp) (j : ℕ) :
    (Branches.rw f bs).vars j = bs.vars j := by
  simp only [Branches.vars, Branches.query_rw]

/-- The bindings of the index variables of a `find` bind those variables. -/
theorem findBind_fst_mem (us : List (Var × ParamId)) (vs : List ℕ) :
    ∀ b ∈ (findBind us vs : List (Var × Val S)), b.1 ∈ us.map Prod.fst := by
  intro b hb
  simp only [findBind, List.mem_map] at hb
  obtain ⟨uv, huv, rfl⟩ := hb
  exact List.mem_map_of_mem (List.of_mem_zip huv).1

/-! ## Runs agreeing on the memory with variables erased, against an oracle -/

section EraseOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (X : List Var)

/-- **Agreement on the memory with `X` erased against an oracle.** From states agreeing outside
`X` with the same events, the runs of `pL` and `pR` against `O` agree on the outcome, the events,
the memory with `X` erased and the state of the oracle. -/
def AgreeEraseOver {α : Type} (pL pR : Prog S Imp α) : Prop :=
  ∀ sL sR : HSt S, Mem.AgreeOn (· ∉ X) sL.1 sR.1 → sL.2 = sR.2 →
    SimOver ρ O (Mem.erase X) (Mem.erase X) pL pR sL sR

variable {ρ O X}

/-- Agreement at returned values. -/
theorem agreeEraseOver_pure {α : Type} (a : α) :
    AgreeEraseOver ρ O X (.pure a : Prog S Imp α) (.pure a) :=
  fun _ _ ha he => simOver_pure a (Mem.erase_eq_of_agree ha) he

/-- Agreement at an effect reading no array of `X`, followed by agreeing continuations. -/
theorem agreeEraseOver_liftBind {α : Type} (op : CvOp S Imp) (hop : op.ReadsIn (· ∉ X))
    {kL kR : op.Res → Prog S Imp α} (h : ∀ r, AgreeEraseOver ρ O X (kL r) (kR r)) :
    AgreeEraseOver ρ O X (.liftBind op kL) (.liftBind op kR) := by
  intro sL sR ha he u
  change PMF.map _ (OracleAdv.run O ((memH ρ op sL).bind fun r =>
      Prog.run (memH ρ) (kL r.1) r.2) u) =
    PMF.map _ (OracleAdv.run O ((memH ρ op sR).bind fun r =>
      Prog.run (memH ρ) (kR r.1) r.2) u)
  refine rel_run_bind_map_eq O (memH_rel ρ _ op sL sR hop ⟨ha, he⟩) (fun a b hab s => ?_) u
  obtain ⟨h1, h2, h3⟩ := hab
  rw [← h1]
  exact h a.1 a.2 b.2 h2 h3 s

/-- Agreement at writes of equal bindings, followed by agreeing continuations. -/
theorem agreeEraseOver_write_eq {α : Type} {ĩ : List ℕ} {bsL bsR : List (Var × Val S)}
    {kL kR : Unit → Prog S Imp α} (hb : bsL = bsR) (h : AgreeEraseOver ρ O X (kL ()) (kR ())) :
    AgreeEraseOver ρ O X (.liftBind (CvOp.write ĩ bsL) kL) (.liftBind (CvOp.write ĩ bsR) kR) := by
  subst hb
  exact agreeEraseOver_liftBind _ (by trivial) fun _ => h

/-- Agreement at a read of the left program only. -/
theorem agreeEraseOver_readL {α : Type} {ms : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S Imp α} {pR : Prog S Imp α}
    (h : ∀ vs, AgreeEraseOver ρ O X (kL vs) pR) :
    AgreeEraseOver ρ O X (.liftBind (CvOp.read ms ι) kL) pR :=
  fun sL sR ha he => simOver_readL (h _ sL sR ha he)

/-- Agreement at a write of the left program only, of variables of `X`. -/
theorem agreeEraseOver_writeL {α : Type} {ĩ : List ℕ} {bs : List (Var × Val S)}
    {kL : Unit → Prog S Imp α} {pR : Prog S Imp α} (hbs : ∀ b ∈ bs, b.1 ∈ X)
    (h : AgreeEraseOver ρ O X (kL ()) pR) :
    AgreeEraseOver ρ O X (.liftBind (CvOp.write ĩ bs) kL) pR := by
  intro sL sR ha he
  refine simOver_writeL (h _ sR ⟨fun y hy => ?_, ?_, ?_⟩ he)
  · rw [Mem.write_arr_eq_of_not_mem ĩ y bs sL.1 fun hm => ?_]
    · exact ha.1 y hy
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact hy (hbs b hb)
  · simp [ha.2.1]
  · simp [ha.2.2]

/-- Agreement at a match of the left program only. -/
theorem agreeEraseOver_matchPatL {α : Type} {p : Pat S} {v : Val S} {ι : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S Imp α} {pR : Prog S Imp α}
    (h : ∀ r, (∀ bs, r = some bs → bs.map Prod.fst = p.vars) → AgreeEraseOver ρ O X (kL r) pR) :
    AgreeEraseOver ρ O X (.liftBind (CvOp.matchPat p v ι) kL) pR := by
  intro sL sR ha he u
  have h1 : Prog.run (memH ρ) (.liftBind (CvOp.matchPat p v ι) kL : Prog S Imp α) sL =
      Prog.run (memH ρ) (kL (Pat.matchIn (sL.1.env ι) p v)) sL := rfl
  rw [h1]
  exact h _ (fun bs hb => Pat.matchIn_vars _ p v bs hb) sL sR ha he u

/-- Agreement at a `find` of the left program only, whose every candidate continues alike. -/
theorem agreeEraseOver_findL {α : Type} {q : FindQ S} {ι : IdxEnv}
    {kL : Option (ℕ × List ℕ) → Prog S Imp α} {pR : Prog S Imp α}
    (h : ∀ r, (∀ jv, r = some jv → jv.1 < q.length) → AgreeEraseOver ρ O X (kL r) pR) :
    AgreeEraseOver ρ O X (.liftBind (CvOp.find q ι) kL) pR := by
  intro sL sR ha he u
  have h1 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.find q ι) kL : Prog S Imp α) sL)
      u = (q.dist ρ sL.1 ι).bind fun r => OracleAdv.run O (Prog.run (memH ρ) (kL r) sL) u := rfl
  rw [h1, PMF.map_bind, pmf_bind_congr_on_support _ fun r hr =>
    h r (fun jv hjv => by
      obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support ρ q sL.1 ι jv (hjv ▸ hr)
      exact (List.getElem?_eq_some_iff.1 hbr).1) sL sR ha he u, PMF.bind_const]

/-- Agreement of the draws of the first activation, followed by agreeing continuations. -/
theorem agreeEraseOver_initFold {β : Type} {f g : Unit → Prog S Imp β}
    (h : AgreeEraseOver ρ O X (f ()) (g ())) : ∀ l : List (Var × S.Ty),
      AgreeEraseOver ρ O X (PFunctor.FreeM.bind (initFold l (.pure ())) f)
        (PFunctor.FreeM.bind (initFold l (.pure ())) g)
  | [] => h
  | xt :: l => agreeEraseOver_liftBind (.sample xt.2) (by trivial) fun _ =>
      agreeEraseOver_liftBind (.write [] [(xt.1, ⟨xt.2, _⟩)]) (by trivial) fun _ =>
        agreeEraseOver_initFold h l

/-- Agreement on the memory with `X` erased gives the simulation with the right memory unmapped,
when the outcomes of the right run have no defined array cell of `X`. -/
theorem simOver_id_of_agreeEraseOver {α : Type} {pL pR : Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O (Mem.erase X) (Mem.erase X) pL pR sL sR)
    (hR : ∀ u, ∀ x ∈ (OracleAdv.run O (Prog.run (memH ρ) pR sR) u).support, ∀ y ∈ X, ∀ w,
      x.1.2.1.arr y w = none) :
    SimOver ρ O (Mem.erase X) id pL pR sL sR := by
  intro u
  rw [h u]
  refine pmf_bind_congr_on_support _ fun x hx => ?_
  have hm : x.1.2.1.erase X = x.1.2.1 := by
    unfold Mem.erase
    congr 1
    funext y
    by_cases hy : y ∈ X
    · funext w
      simp [hy, hR u x hx y hy w]
    · simp [hy]
  simp only [Function.comp_apply, hm, id]

/-- A read of terms without `X` reads no array of `X`. -/
theorem readsIn_read_of {ms : List (Exp S)} {ι : IdxEnv}
    (h : ∀ x ∈ X, Exp.occursList x ms = false) :
    (CvOp.read ms ι : CvOp S Imp).ReadsIn (· ∉ X) := fun x hx hxX => by
  rw [h x hxX] at hx
  cases hx

end EraseOver

/-! ## The rewrite by `Body.bindSame` -/

section Rw

variable {ρ : ParamVal} {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {X : List Var}

mutual

/-- **The inverse of the insertion against an oracle.** A body and its bottom-up rewrite by
`Body.bindSame X`, without the variables `X`, agree on the memory with `X` erased against every
oracle. -/
theorem Body.agreeEraseOver_rw (ι : IdxEnv) :
    ∀ b : Body S Imp, (∀ x ∈ X, (b.rw (Body.bindSame X)).occurs x = false) →
      AgreeEraseOver ρ O X (b.lower ρ ι) ((b.rw (Body.bindSame X)).lower ρ ι)
  | .ret ms s, h => by
    have h' : ∀ x ∈ X, Exp.occursList x ms = false := h
    exact agreeEraseOver_liftBind _ (readsIn_read_of h') fun _ => agreeEraseOver_pure _
  | .yield, _ => agreeEraseOver_pure _
  | .abort e, _ => agreeEraseOver_liftBind _ (by trivial) fun _ => agreeEraseOver_pure _
  | .sample y t k, h => by
    have hk : ∀ x ∈ X, (k.rw (Body.bindSame X)).occurs x = false := fun x hx => by
      have := h x hx
      simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
        Bool.or_eq_false_iff] at this
      exact this.2
    exact agreeEraseOver_liftBind _ (by trivial) fun _ => agreeEraseOver_liftBind _ (by trivial) fun _ =>
      Body.agreeEraseOver_rw ι k hk
  | .assign y m k, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => by
        simp [Exp.occursList, (h' x hx).1.2]) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_rw ι k fun x hx => (h' x hx).2
  | .letPat p m k₁ k₂, h => by
    by_cases hc : k₁.rw (Body.bindSame X) = k₂.rw (Body.bindSame X) ∧
        p.vars.all (X.contains ·) = true
    · have hrw : (Body.letPat p m k₁ k₂).rw (Body.bindSame X) = k₁.rw (Body.bindSame X) := by
        simp only [Body.rw, tryNode, Body.bindSame]
        split_ifs
        rfl
      rw [hrw] at h ⊢
      have hp : ∀ y ∈ p.vars, y ∈ X := by
        have := hc.2
        simp only [List.all_eq_true, List.contains_iff_mem] at this
        exact this
      refine agreeEraseOver_readL fun _ => agreeEraseOver_matchPatL fun r hr => ?_
      cases r with
      | some bs =>
        exact agreeEraseOver_writeL (fun b hb => hp b.1 (by
          rw [← hr bs rfl]
          exact List.mem_map_of_mem hb)) (Body.agreeEraseOver_rw ι k₁ h)
      | none =>
        rw [hc.1] at h ⊢
        exact Body.agreeEraseOver_rw ι k₂ h
    · have hrw : (Body.letPat p m k₁ k₂).rw (Body.bindSame X) =
          .letPat p m (k₁.rw (Body.bindSame X)) (k₂.rw (Body.bindSame X)) := by
        simp only [Body.rw, tryNode, Body.bindSame]
        split_ifs
        rfl
      rw [hrw] at h ⊢
      have h' := fun x hx => h x hx
      simp only [Body.occurs, Bool.or_eq_false_iff] at h'
      refine agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => by
        simp [Exp.occursList, (h' x hx).1.1.2]) fun _ =>
          agreeEraseOver_liftBind _ (by
            intro x hx hxX
            rw [(h' x hxX).1.1.1] at hx
            cases hx) fun r => ?_
      cases r with
      | some bs =>
        exact agreeEraseOver_liftBind _ (by trivial) fun _ =>
          Body.agreeEraseOver_rw ι k₁ fun x hx => (h' x hx).1.2
      | none => exact Body.agreeEraseOver_rw ι k₂ fun x hx => (h' x hx).2
  | .setCell c m k, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => by
        simp [Exp.occursList, (h' x hx).1]) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_rw ι k fun x hx => (h' x hx).2
  | .ite c k₁ k₂, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    refine agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => by
        simp [Exp.occursList, (h' x hx).1.1]) fun vs => ?_
    split_ifs
    · exact Body.agreeEraseOver_rw ι k₁ fun x hx => (h' x hx).1.2
    · exact Body.agreeEraseOver_rw ι k₂ fun x hx => (h' x hx).2
  | .find bs k, h => by
    by_cases hc : (Branches.rw (Body.bindSame X) bs).sameCont X (k.rw (Body.bindSame X)) = true
    · have hrw : (Body.find bs k).rw (Body.bindSame X) = k.rw (Body.bindSame X) := by
        simp [Body.rw, tryNode, Body.bindSame, hc]
      rw [hrw] at h ⊢
      refine agreeEraseOver_findL fun r hr => ?_
      cases r with
      | some jv =>
        have hj := hr jv rfl
        refine agreeEraseOver_writeL (fun b hb => ?_) ?_
        · obtain ⟨u, hu, he⟩ := List.mem_map.1 (findBind_fst_mem _ _ b hb)
          rw [← he]
          exact Branches.vars_of_sameCont _ jv.1 hc u (by rw [Branches.vars_rw]; exact hu)
        · have hl := Branches.lowerAt_of_sameCont ρ ι _ jv.1 hc
            (by rw [Branches.query_rw]; exact hj)
          rw [← hl]
          exact Branches.agreeEraseOver_rw ι bs jv.1 fun x hx =>
            Branches.bodiesOcc_of_sameCont x (h x hx) _ hc
      | none => exact Body.agreeEraseOver_rw ι k h
    · have hrw : (Body.find bs k).rw (Body.bindSame X) =
          .find (Branches.rw (Body.bindSame X) bs) (k.rw (Body.bindSame X)) := by
        simp [Body.rw, tryNode, Body.bindSame, hc]
      rw [hrw] at h ⊢
      have h' := fun x hx => h x hx
      simp only [Body.occurs, Bool.or_eq_false_iff] at h'
      have hq : (CvOp.find bs.query ι : CvOp S Imp).ReadsIn (· ∉ X) :=
        fun br hbr y hy hyX => by
          rw [← Branches.query_rw (Body.bindSame X)] at hbr
          have h1 := Branches.occurs_of_mem_query _ br hbr y hy
          rw [(h' y hyX).1] at h1
          cases h1
      have e := Branches.query_rw (Body.bindSame X) bs
      simp only [Body.lower]
      generalize (Branches.rw (Body.bindSame X) bs).query = q at e ⊢
      subst e
      refine agreeEraseOver_liftBind _ hq fun r => ?_
      cases r with
      | some jv =>
        exact agreeEraseOver_write_eq (by rw [Branches.vars_rw])
          (Branches.agreeEraseOver_rw ι bs jv.1 fun x hx =>
            Branches.bodiesOcc_eq_false x _ (h' x hx).1)
      | none => exact Body.agreeEraseOver_rw ι k fun x hx => (h' x hx).2
  | .event e ms k, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => (h' x hx).1) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_rw ι k fun x hx => (h' x hx).2
  | .insert t ms k, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => (h' x hx).1) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_rw ι k fun x hx => (h' x hx).2
  | .get t ps c k₁ k₂, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    refine agreeEraseOver_liftBind _ (by
      intro x hx hxX
      simp [(h' x hxX).1.1.1, (h' x hxX).1.1.2] at hx) fun r => ?_
    cases r with
    | some bs =>
      exact agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_rw ι k₁ fun x hx => (h' x hx).1.2
    | none => exact Body.agreeEraseOver_rw ι k₂ fun x hx => (h' x hx).2
  | .call xs q ms k, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    exact agreeEraseOver_liftBind _ (readsIn_read_of fun x hx => (h' x hx).1.2) fun _ =>
      agreeEraseOver_liftBind _ (by trivial) fun _ => agreeEraseOver_liftBind _ (by trivial) fun _ =>
        Body.agreeEraseOver_rw ι k fun x hx => (h' x hx).2
  | .hybrid i n b₁ b₀, h => by
    have h' := fun x hx => h x hx
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.occurs,
      Bool.or_eq_false_iff] at h'
    simp only [Body.rw, tryNode, Body.bindSame, Option.getD_none, Body.lower]
    split_ifs
    · exact Body.agreeEraseOver_rw ι b₁ fun x hx => (h' x hx).1
    · exact Body.agreeEraseOver_rw ι b₀ fun x hx => (h' x hx).2

/-- The branch bodies of branches and of their rewrite by `Body.bindSame X`, whose bodies have no
variable of `X`, agree on the memory with `X` erased against every oracle. -/
theorem Branches.agreeEraseOver_rw (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ),
      (∀ x ∈ X, (Branches.rw (Body.bindSame X) bs).bodiesOcc x = false) →
      AgreeEraseOver ρ O X (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.rw (Body.bindSame X) bs) j)
  | .nil, _, _ => agreeEraseOver_pure _
  | .cons _ _ _ k _, 0, h => Body.agreeEraseOver_rw ι k fun x hx => by
    have := h x hx
    simp only [Branches.rw, Branches.bodiesOcc, Bool.or_eq_false_iff] at this
    exact this.1
  | .cons _ _ _ _ rest, j + 1, h => Branches.agreeEraseOver_rw ι rest j fun x hx => by
    have := h x hx
    simp only [Branches.rw, Branches.bodiesOcc, Bool.or_eq_false_iff] at this
    exact this.2

end

end Rw

/-! ## The call programs -/

section Calls

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The call programs of a package and of its rewrite.** When the rewrite by `Body.bindSame X`
maps the package `P'` to a package `P` for which every variable of `X` is fresh, the call program
of an instance of `P'` and that of its rewritten body are simulated against every oracle, from a
memory and the memory with `X` erased. -/
theorem Pkg.simOver_callProg_bindSame {P P' : Pkg S Imp I} {X : List Var}
    (hT : P'.mapBody (Body.rw (Body.bindSame X)) = P) (hX : ∀ y ∈ X, P.freshB y = true)
    {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (a : I.Arg o) (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S Imp)
    (hi : P'.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b)) :
    SimOver ρ O (Mem.erase X) id (P'.callProg ρ st.started ι xs (enc.arg o a) b)
      (P'.callProg ρ st.started ι xs (enc.arg o a) (b.rw (Body.bindSame X)))
      (st.mem, []) (st.mem.erase X, []) := by
  have hiP : P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b.rw (Body.bindSame X)) := by
    rw [← hT, Pkg.inst?_mapBody, hi]
    rfl
  have hfr := fun y hy => Pkg.freshB_inst ρ (hX y hy) hiP
  have hinit : P'.init = P.init := by rw [← hT]; rfl
  have hbody := Body.agreeEraseOver_rw (ρ := ρ) (O := O) ι b fun x hx => (hfr x hx).2.2.1
  have hcall : AgreeEraseOver ρ O X (P'.callProg ρ st.started ι xs (enc.arg o a) b)
      (P'.callProg ρ st.started ι xs (enc.arg o a) (b.rw (Body.bindSame X))) := by
    unfold Pkg.callProg
    cases st.started
    · exact agreeEraseOver_initFold
        (agreeEraseOver_liftBind (.write _ _) (by trivial) fun _ => hbody) _
    · exact agreeEraseOver_liftBind (.write _ _) (by trivial) fun _ => hbody
  refine simOver_id_of_agreeEraseOver (hcall _ _ (Mem.agree_erase X st.mem) rfl)
    fun u x hx y hy w => ?_
  have h := (hfr y hy)
  rw [Pkg.callProg_arr ρ y P' st.started ι xs (enc.arg o a) _ (hinit ▸ h.1) h.2.1 h.2.2.2 _
    (OracleAdv.returns_of_mem_support_run _ _ _ _ hx)]
  simp [Mem.erase, hy]

/-- The rewrite of a package by `Body.bindSame X` keeps its guards. -/
theorem Pkg.guardOk_erase_bindSame {P P' : Pkg S Imp I} {X : List Var}
    (hT : P'.mapBody (Body.rw (Body.bindSame X)) = P) (hX : ∀ y ∈ X, P.freshB y = true)
    (m : Mem S) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    P'.guardOk ρ (m.erase X) av o ĩ vs = P'.guardOk ρ m av o ĩ vs := by
  refine P'.guardOk_erase ρ X (fun av o ĩ ι g hgd c hc y hy => ?_) m av o ĩ vs
  have hg : P.guard? ρ av o ĩ = some (ι, g) := by rw [← hT, Pkg.guard?_mapBody, hgd]
  exact Pkg.freshB_guard ρ (hX y hy) hg c hc

end Calls

/-! ## Soundness -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The package `insertBind` returns maps to the package under the rewrite by `Body.bindSame X`,
and the variables of `X` are fresh in the package. -/
theorem insertBind_spec {X : List Var} {f : Body S Imp → Body S Imp} {s : Option Site} {p : Path}
    {P P' : Pkg S Imp I} (h : insertBind X f s p P = some P') :
    P'.mapBody (Body.rw (Body.bindSame X)) = P ∧ ∀ y ∈ X, P.freshB y = true := by
  unfold insertBind at h
  split at h
  · cases h
  · split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.2, hc.1⟩

/-- **Soundness of `insertBind` over imports.** A package and the package `insertBind X f s p`
returns realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem insertBind_sound_over {X : List Var} {f : Body S Imp → Body S Imp} {s : Option Site}
    {p : Path} {P P' : Pkg S Imp I} (h : insertBind X f s p P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  obtain ⟨hT, hX⟩ := insertBind_spec h
  have hr := P'.realizes_sysOver_mapBody ρ enc (Body.rw (Body.bindSame X)) (Mem.erase X)
    (fun _ => True) trivial (P'.initMem_erase X)
    (fun st _ o ĩ vs => Pkg.guardOk_erase_bindSame ρ hT hX st.mem st.avail o ĩ vs)
    (fun _ _ _ _ _ _ _ => trivial) K fun kk st o i a ι xs b _ hi =>
      Pkg.simOver_callProg_bindSame ρ enc hT hX (K.oracle kk) st o i a ι xs b hi
  rw [hT] at hr
  exact fun ζ => (hr ζ).symm

/-- A simulation against the oracle without queries is a simulation of games. -/
theorem SimOver.sim {α : Type} {FL FR : Mem S → Mem S} {pL pR : Prog S (ImpSig.empty S) α}
    {sL sR : HSt S} (h : SimOver ρ (noOracle Unit) FL FR pL pR sL sR) :
    Sim ρ FL FR pL pR sL sR := by
  have h' := congrArg (PMF.map Prod.fst) (h ())
  simp only [PMF.map_comp] at h'
  exact h'

/-- **Soundness of `insertBind` for games.** A game and the game `insertBind X f s p` returns are
indistinguishable with bound `0`. -/
theorem insertBind_sound {X : List Var} {f : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)}
    {s : Option Site} {p : Path} {G G' : Game S I} (h : insertBind X f s p G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨hT, hX⟩ := insertBind_spec h
  have hr := G'.realizes_mapBody ρ enc (Body.rw (Body.bindSame X)) (Mem.erase X)
    (fun _ => True) trivial (G'.initMem_erase X)
    (fun st _ o ĩ vs => Pkg.guardOk_erase_bindSame ρ hT hX st.mem st.avail o ĩ vs)
    (fun _ _ _ _ _ _ _ => trivial) fun st o i a ι xs b _ hi =>
      SimOver.sim ρ (Pkg.simOver_callProg_bindSame ρ enc hT hX (noOracle Unit) st o i a ι xs b hi)
  rw [hT] at hr
  exact fun ζ => (hr ζ).symm

/-- **Soundness of `insertFind` over imports**, at bound `0`. -/
theorem insertFind_sound_over {s : Option Site} {p : Path} {q : FindQ S} {P P' : Pkg S Imp I}
    (h : insertFind s p q P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 :=
  insertBind_sound_over ρ enc h K

/-- **Soundness of `insertLet` over imports**, at bound `0`. -/
theorem insertLet_sound_over {s : Option Site} {p : Path} {pat : Pat S} {m : Exp S}
    {P P' : Pkg S Imp I} (h : insertLet s p pat m P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 :=
  insertBind_sound_over ρ enc h K

/-- **Soundness of `insertFind` for games.** A game and the game `insertFind s p q` returns are
indistinguishable with bound `0`. -/
theorem insertFind_sound {s : Option Site} {p : Path} {q : FindQ S} {G G' : Game S I}
    (h : insertFind s p q G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 :=
  insertBind_sound ρ enc h

/-- **Soundness of `insertLet` for games.** A game and the game `insertLet s p pat m` returns are
indistinguishable with bound `0`. -/
theorem insertLet_sound {s : Option Site} {p : Path} {pat : Pat S} {m : Exp S} {G G' : Game S I}
    (h : insertLet s p pat m G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 :=
  insertBind_sound ρ enc h

end Sound

end CatCrypt.GameLang

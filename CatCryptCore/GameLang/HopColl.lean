/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Hop
public import CatCryptCore.GameLang.Pass.CollTerm
public import CatCryptCore.GameLang.Pass.Success

/-!
# Graded hops found by search

The candidates of the graded passes `simplifyColls` and `insertEvent`, in the pattern of
`GameLang/Hop.lean`: the candidates are read from a game, the kernel evaluates which candidate
maps the first game to the second, and the bound is a function of the candidate.

## Main definitions

* `Body.samplesTy`, `testHead?`, `Body.tests` — the typed draws and the heads of the equality
  tests of a body.
* `DrawCand`, `Pkg.drawCands`, `collHit`, `drawHit` — the candidates `drawVal x t f` of a game
  and the first one that maps a game to another.
* `LawCand`, `Pkg.lawCands` — the same for the tests between closed terms over the draws of the
  first activation.
* `CollCert.ofInit` — the certificate of `simplifyColl` at the first draw of a game.
* `Body.evSites`, `OSet.evSites`, `Step.eventCands` — the nodes `if c then event_abort e` of
  the result game, and the candidates `insertEvent e c s p q` they give.

## Main results

* `hopCollTerm_sound`, `hopColl_sound`, `hopLaw_sound` — a hit realizes at the count of its
  term times its probability.
* `OracleAdv.isQueryBound_of_isSlotBound`, `hopCollInit_sound` — a bound per slot bounds all
  queries by its sum, and `simplifyColl` realizes at the call bound of its context.
* `hopEvent_sound`, `hopEventFel_sound`, `hopEventSeq_sound` — an event candidate realizes at the
  probability of its event, at a bound by instances, and at the bound of a sequence from the
  result game to a game without the event.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Candidates of `simplifyColls`: draws against tests -/

mutual

/-- The variables and types of the `sample` nodes of a body. -/
def Body.samplesTy : Body S Imp → List (Var × S.Ty)
  | .ret .. | .yield | .abort _ => []
  | .sample x t k => (x, t) :: k.samplesTy
  | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.samplesTy
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.samplesTy ++ k₂.samplesTy
  | .find bs k => Branches.samplesTy bs ++ k.samplesTy

/-- The variables and types of the `sample` nodes of the branch bodies of a `find`. -/
def Branches.samplesTy : Branches S Imp → List (Var × S.Ty)
  | .nil => []
  | .cons _ _ _ k rest => k.samplesTy ++ Branches.samplesTy rest

end

/-- The head of a test `eq(x[ĩ], M)` or `eq(f(x[ĩ]), M)`: the variable and the function symbol. -/
def testHead? (sy : CollSyms S) : Exp S → Option (Var × Option S.Fn)
  | .app e [a, _] =>
    if e = sy.eqF then
      match a with
      | .var y _ => some (y, none)
      | .app g [.var y _] => some (y, some g)
      | _ => none
    else none
  | _ => none

mutual

/-- The heads of the tests assigned in a body. -/
def Body.tests (sy : CollSyms S) : Body S Imp → List (Var × Option S.Fn)
  | .ret .. | .yield | .abort _ => []
  | .assign _ m k => (testHead? sy m).toList ++ k.tests sy
  | .sample _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.tests sy
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.tests sy ++ k₂.tests sy
  | .find bs k => Branches.tests sy bs ++ k.tests sy

/-- The heads of the tests assigned in the branch bodies of a `find`. -/
def Branches.tests (sy : CollSyms S) : Branches S Imp → List (Var × Option S.Fn)
  | .nil => []
  | .cons _ _ _ k rest => k.tests sy ++ Branches.tests sy rest

end

/-- A candidate `drawVal x t f`: the draw, its type and the function symbol of the tests. -/
abbrev DrawCand (S : CvSig) := Var × S.Ty × Option S.Fn

/-- The collision term of a candidate. -/
def DrawCand.term (d : DrawCand S) : CollTerm S := .drawVal d.1 d.2.1 d.2.2

/-- **The draw candidates** of a package: each draw of a body with each head of a test of that
draw. -/
def Pkg.drawCands (sy : CollSyms S) (P : Pkg S Imp I) : List (DrawCand S) :=
  (P.decls.flatMap fun d => d.2.2.samplesTy).eraseDups.flatMap fun xt =>
    (((P.decls.flatMap fun d => d.2.2.tests sy).eraseDups).filter (·.1 == xt.1)).map fun yf =>
      (xt.1, xt.2, yf.2)

/-- The first of a list of candidates whose term maps the package `P` to `P'`. -/
def collHit {α : Type} (sy : CollSyms S) (term : α → CollTerm S) (cands : List α)
    (P P' : Pkg S Imp I) : Option α :=
  cands.find? fun a => decide (simplifyCollTerm sy (term a) P = some P')

/-- The first draw candidate that maps `P` to `P'`. -/
def drawHit (sy : CollSyms S) (P P' : Pkg S Imp I) : Option (DrawCand S) :=
  collHit sy DrawCand.term (P.drawCands sy) P P'

/-- A candidate `law xs lhs rhs p` without its probability. -/
abbrev LawCand (S : CvSig) := List (Var × S.Ty) × Exp S × Exp S

/-- The collision term of a law candidate at the probability `p`. -/
def LawCand.term (p : Exp S → Exp S → ℝ≥0∞) (l : LawCand S) : CollTerm S :=
  .law l.1 l.2.1 l.2.2 (p l.2.1 l.2.2)

mutual

/-- The pairs of terms compared by the tests assigned in a body. -/
def Body.eqTests (sy : CollSyms S) : Body S Imp → List (Exp S × Exp S)
  | .ret .. | .yield | .abort _ => []
  | .assign _ m k =>
    (match m with
      | .app e [a, b] => if e = sy.eqF then [(a, b)] else []
      | _ => []) ++ k.eqTests sy
  | .sample _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k =>
    k.eqTests sy
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.eqTests sy ++ k₂.eqTests sy
  | .find bs k => Branches.eqTests sy bs ++ k.eqTests sy

/-- The pairs of terms compared by the tests assigned in the branch bodies of a `find`. -/
def Branches.eqTests (sy : CollSyms S) : Branches S Imp → List (Exp S × Exp S)
  | .nil => []
  | .cons _ _ _ k rest => k.eqTests sy ++ Branches.eqTests sy rest

end

/-- **The law candidates** of a package: the draws of the first activation with each test
between two closed terms over them. -/
def Pkg.lawCands (sy : CollSyms S) (P : Pkg S Imp I) : List (LawCand S) :=
  (((P.decls.flatMap fun d => d.2.2.eqTests sy).eraseDups).filter fun ab =>
    ab.1.lawClosed (P.init.map Prod.fst) && ab.2.lawClosed (P.init.map Prod.fst)).map fun ab =>
      (P.init, ab.1, ab.2)

section CollSound

variable (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] (sy : CollSyms S)

/-- **Soundness of the collision search.** If `a` is the first candidate whose term maps `G` to
`G'`, the two games are indistinguishable with bound the count of the term times its
probability. -/
theorem hopCollTerm_sound {α : Type} (term : α → CollTerm S) (cands : List α) (hsy : sy.Valid)
    {G G' : Game S I} (henc : enc.ArgsSized G) {a : α} (h : collHit sy term cands G G' = some a)
    (hv : (term a).Valid) (he : (term a).EqValid sy) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ _ => ((term a).count ρ enc sy G : ℝ≥0∞) * (term a).prob := by
  have hp : simplifyCollTerm sy (term a) G = some G' :=
    of_decide_eq_true
      (List.find?_some (p := fun a => decide (simplifyCollTerm sy (term a) G = some G')) h)
  have hs := simplifyColls_sound ρ enc sy hsy [term a] (by simpa using hv) (by simpa using he)
    henc (G' := G') (by simp [simplifyColls, hp])
  intro ζ
  simpa [collBound, hp] using hs ζ

/-- **Soundness of the draw search**: the bound is the call bound of the tests of the draw times
the collision probability of its type under the function of the tests. -/
theorem hopColl_sound (hsy : sy.Valid) {G G' : Game S I} (henc : enc.ArgsSized G)
    {d : DrawCand S} (h : drawHit sy G G' = some d)
    (he : ∃ c : Val S → Val S, sy.EqFn d.2.1 d.2.2 c) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ =>
      ((collTCtx sy d.1 d.2.2 G).callBound ρ enc (.inr CollTOp.test) : ℝ≥0∞) *
        collProb (S.dist d.2.1) (fnVal d.2.1 d.2.2) :=
  hopCollTerm_sound ρ enc sy DrawCand.term _ hsy henc h trivial he

omit [Fintype I.Orc] in
/-- **Soundness of the law search**: the bound is the probability `p lhs rhs` of the law, whose
statement is a hypothesis. -/
theorem hopLaw_sound [Finite I.Orc] (p : Exp S → Exp S → ℝ≥0∞) (hsy : sy.Valid)
    {G G' : Game S I} (henc : enc.ArgsSized G) {l : LawCand S}
    (h : collHit sy (LawCand.term p) (G.lawCands sy) G G' = some l)
    (hv : CollTerm.LawValid l.1 l.2.1 l.2.2 (p l.2.1 l.2.2)) (he : sy.EqOn l.2.1 l.2.2) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => p l.2.1 l.2.2 := by
  have : Fintype I.Orc := Fintype.ofFinite _
  have hs := hopCollTerm_sound ρ enc sy (LawCand.term p) _ hsy henc h hv he
  intro ζ
  simpa [LawCand.term, CollTerm.count, CollTerm.prob] using hs ζ

end CollSound

/-! ## The pass `simplifyColl` at the call bound of its context -/

/-- A bound per slot over finitely many slots gives the bound of all queries by its sum. -/
theorem _root_.CatCrypt.Crypto.OracleAdv.isQueryBound_of_isSlotBound {Q A α σ : Type}
    [Fintype σ] [DecidableEq σ] (slot : Q → σ) (q : σ → ℕ) {B : OracleAdv Q A α}
    (h : B.IsSlotBound slot q) :
    B.IsQueryBound (∑ s, q s) := by
  refine OracleAdv.isQueryBound_of_isQueryBoundBy_one ?_
  induction B generalizing q with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b q fun s => h s b
  | query x k ih =>
    have h1 := (h (slot x)).1
    simp only [↓reduceIte] at h1
    have hsum : ∑ s, q s =
        ∑ s, Function.update q (slot x) (q (slot x) - 1) s + 1 := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (slot x)), Finset.sdiff_singleton_eq_erase]
      omega
    refine ⟨by grind, fun a => ?_⟩
    rw [hsum, Nat.add_sub_cancel]
    refine ih a _ fun s => ?_
    have h2 := (h s).2 a
    by_cases hs : slot x = s
    · subst hs
      simpa using h2
    · simpa [hs, Function.update_of_ne (Ne.symm hs)] using h2

/-- A bound per slot over one slot is a bound of all queries. -/
theorem _root_.CatCrypt.Crypto.OracleAdv.isQueryBound_of_isSlotBound_unique {Q A α σ : Type}
    [Unique σ] (slot : Q → σ) (q : σ → ℕ) {B : OracleAdv Q A α} (h : B.IsSlotBound slot q) :
    B.IsQueryBound (q default) := by
  classical
  simpa using OracleAdv.isQueryBound_of_isSlotBound slot q h

/-- **The certificate of `simplifyColl` at a game**: the first draw of the first activation,
with symbols that decide equality at all values. -/
def CollCert.ofInit (sy : CollSyms S)
    (hE : ∀ a b : Val S, S.interp sy.eqF [a, b] = S.boolVal (decide (a = b)))
    (hF : S.interp sy.falseF [] = S.boolVal false) (G : Game S I) : Option (CollCert S) :=
  G.init.head?.map fun d => ⟨d.1, d.2, sy.eqF, sy.falseF, hE, hF⟩

/-- **Soundness of `simplifyColl` at the call bound of its context**: the number of tests is
the call bound of the test operation, so the step has no hypothesis on the reduction. -/
theorem hopCollInit_sound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] (c : CollCert S)
    {G G' : Game S I} (h : simplifyColl c G = some G') :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ =>
      ((collCtx c G).callBound ρ enc () : ℝ≥0∞) *
        collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S) := by
  refine simplifyColl_sound c ρ enc h (fun _ _ => (collCtx c G).callBound ρ enc ()) fun ζ Z => ?_
  have hs := (collCtx c G).isSlotBound_reduction ρ Prod.fst enc (fun _ _ => rfl) Z
  exact OracleAdv.isQueryBound_of_isSlotBound_unique (σ := Unit) Prod.fst _ hs

/-! ## Candidates of `insertEvent`, read from the result game -/

mutual

/-- The nodes `if c then event_abort e else k` of a body: the path of each and its test. -/
def Body.evSites (e : S.EvName) : Body S Imp → List (Path × Exp S)
  | .ret .. | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => (k.evSites e).map fun x => (0 :: x.1, x.2)
  | .ite c k₁ k₂ =>
    (match k₁ with
      | .abort e' => if e' = e then [([], c)] else []
      | _ => []) ++
      (k₁.evSites e).map (fun x => (0 :: x.1, x.2)) ++
      (k₂.evSites e).map fun x => (1 :: x.1, x.2)
  | .letPat _ _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    (k₁.evSites e).map (fun x => (0 :: x.1, x.2)) ++ (k₂.evSites e).map fun x => (1 :: x.1, x.2)
  | .find bs k => Branches.evSites e bs 0 ++ (k.evSites e).map fun x => (bs.length :: x.1, x.2)

/-- `Body.evSites` on the branch bodies of a `find`, the first branch numbered `i`. -/
def Branches.evSites (e : S.EvName) : Branches S Imp → ℕ → List (Path × Exp S)
  | .nil, _ => []
  | .cons _ _ _ k rest, i =>
    (k.evSites e).map (fun x => (i :: x.1, x.2)) ++ Branches.evSites e rest (i + 1)

end

/-- `Body.evSites` on an oracle set: the path of the declaration, the path in its body and the
test. -/
def OSet.evSites (e : S.EvName) : OSet S Imp I → List (Path × Path × Exp S)
  | .nil => []
  | .par Q₁ Q₂ => (Q₁.evSites e).map (fun x => (0 :: x.1, x.2)) ++
      (Q₂.evSites e).map fun x => (1 :: x.1, x.2)
  | .repl _ _ Q => (Q.evSites e).map fun x => (0 :: x.1, x.2)
  | .decl _ _ b _ => (b.evSites e).map fun x => ([], x.1, x.2)

/-- **The event candidates** towards a game `G'`: `insertEvent e c s p q` at each node
`if c then event_abort e` of `G'`. -/
def Step.eventCands (e : S.EvName) (G' : Game S I) : List (Step S I) :=
  ((none, G'.oracles) :: G'.sites.map fun s => (some s.1, s.2)).flatMap fun sQ =>
    (sQ.2.evSites e).map fun x => .insertEvent e x.2.2 sQ.1 x.1 x.2.1

section EventSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The pass of an event candidate that maps `G` to `G'` is `insertEvent` at the event `e`. -/
theorem Step.eventCands_pass {e : S.EvName} {G G' : Game S I}
    (h : (Step.eventCands e G').any (fun st => decide (st.pass G = some G')) = true) :
    ∃ c s p q, GameLang.insertEvent e c s p q G = some G' := by
  obtain ⟨st, hm, hp⟩ := List.any_eq_true.1 h
  have hp : st.pass G = some G' := of_decide_eq_true hp
  simp only [Step.eventCands, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨sQ, -, x, -, rfl⟩ := hm
  exact ⟨_, _, _, _, hp⟩

/-- **Soundness of the event search.** If an event candidate maps `G` to `G'`, the two games are
indistinguishable with bound the probability of the event in `G'`. -/
theorem hopEvent_sound (e : S.EvName) {G G' : Game S I}
    (h : (Step.eventCands e G').any (fun st => decide (st.pass G = some G')) = true) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ Z => prBad (G'.game ρ enc).sys ((G'.game ρ enc).evBad (enc.ev e [])) Z := by
  obtain ⟨c, s, p, q, hp⟩ := Step.eventCands_pass h
  exact insertEvent_sound ρ enc e c s p q hp

/-- **Soundness of the event search with the failure event lemma**: the bound by instances
`εAt` is an input, and its hypothesis is stated at the result game alone. -/
theorem hopEventFel_sound (e : S.EvName) {G G' : Game S I}
    (h : (Step.eventCands e G').any (fun st => decide (st.pass G = some G')) = true)
    (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
    (hε : ∀ (k : ℕ) (cf : CvConf (G'.game ρ enc)) (a : CvCall I) (hp : Heap),
      (G'.game ρ enc).sys.ReachAt ((G'.game ρ enc).evBad (enc.ev e [])) k cf →
      (G'.game ρ enc).evBad (enc.ev e []) cf = false → (G'.game ρ enc).blocked cf a = false →
      prTrue (SPComp.bind ((G'.game ρ enc).call cf.st a.1 a.2.1 a.2.2) fun r =>
        SPComp.pure (decide (enc.ev e [] ∈ r.2.2))) hp ≤ εAt a.1 a.2.1) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ =>
      ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2 := by
  obtain ⟨c, s, p, q, hp⟩ := Step.eventCands_pass h
  exact insertEventFel_sound ρ enc e c s p q hp εAt hε

/-- **The event of a game bounded by a sequence to a game without it.** -/
theorem Seq.event_of_not_hasEvent (ss : List (Step S I)) {G H : Game S I} (hG : G.WF)
    (hH : Seq.Hyp ρ enc ss G) (hr : Seq.run ss G = some H) {e : S.EvName}
    (hE : H.hasEvent e = false) (henc : ∀ e' args, enc.ev e' args = enc.ev e [] → e' = e) :
    CvEventBound (G.game ρ enc) (enc.ev e []) fun ζ Z =>
      Seq.bound ρ enc ss G (ζ × Bool) (watchEnv Z (cvWatch (enc.ev e []))) := by
  have h := Seq.event ρ enc ss hG hH hr (Pkg.eventBound_of_not_hasEvent ρ enc H hE henc)
  simpa using h

/-- **Soundness of the event search at the bound of a sequence**: the probability of the
inserted event is the bound of a sequence from the result game to a game without the event. -/
theorem hopEventSeq_sound (e : S.EvName) {G G' H : Game S I}
    (h : (Step.eventCands e G').any (fun st => decide (st.pass G = some G')) = true)
    (ss : List (Step S I)) (hG' : G'.WF) (hH : Seq.Hyp ρ enc ss G')
    (hr : Seq.run ss G' = some H) (hE : H.hasEvent e = false)
    (henc : ∀ e' args, enc.ev e' args = enc.ev e [] → e' = e) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun ζ Z =>
      Seq.bound ρ enc ss G' (ζ × Bool) (watchEnv Z (cvWatch (enc.ev e []))) :=
  fun ζ => (hopEvent_sound ρ enc e h ζ).mono fun Z =>
    Seq.event_of_not_hasEvent ρ enc ss hG' hH hr hE henc ζ Z

end EventSound

end CatCrypt.GameLang

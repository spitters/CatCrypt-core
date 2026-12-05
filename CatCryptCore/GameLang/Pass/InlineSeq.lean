/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Inline
public import CatCryptCore.GameLang.Seq
public import CatCryptCore.Crypto.OracleAdversaryDist

/-!
# Packages without imported operations as games, and sequences after `inline`

A package whose import signature has no operations has no call in its bodies. `Pkg.toGame`
retypes it as a game, a package over the empty import signature. The package over any keyed game
of its imports realizes the game at distance `0` (`Pkg.toGame_den`): the denotation of the package
is the denotation of the game with the empty program substituted for the queries
(`Pkg.den_body_toGame`), and an oracle program without queries runs alike against every oracle.

`inline` removes an import; when it removes the only operation of a package, the inlined package
is a game, and a checked game sequence (`Seq.run`) starts from it. The package linked with the
stateless import then realizes the last game of the sequence at the bound of the sequence
(`inline_then_seq`).

## Main results

* `Body.toGame`, `OSet.toGame`, `Pkg.toGame` — the retyping of a package without imported
  operations as a game.
* `Pkg.den_body_toGame`, `Pkg.prot_step_toGame` — the bodies and the steps of the protocol of the
  package are those of the game, with the empty program substituted for the queries.
* `Pkg.toGame_den` — the package over a keyed game realizes the game at distance `0`.
* `inline_then_seq` — a game sequence from the inlined package of a package with one import.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The imports without `q` have no operation when `q` is the only operation. -/
instance ImpSig.isEmpty_erase [Subsingleton Imp.Op] (q : Imp.Op) : IsEmpty (Imp.erase q).Op :=
  ⟨fun o => o.2 (Subsingleton.elim _ _)⟩

/-- The program answering the queries of the empty import signature over the imports `Imp`; the
empty signature has no query. -/
def noQuery (Imp : ImpSig S) (d : (ImpSig.empty S).Q) : OracleAdv Imp.Q Imp.A (ImpSig.empty S).A :=
  Empty.elim d

/-! ## The retyping -/

section Retype

variable [IsEmpty Imp.Op]

mutual

/-- A body over imports without operations as a body of a game. -/
def Body.toGame : Body S Imp → Body S (ImpSig.empty S)
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t k.toGame
  | .assign x m k => .assign x m k.toGame
  | .letPat p m k₁ k₂ => .letPat p m k₁.toGame k₂.toGame
  | .setCell c m k => .setCell c m k.toGame
  | .ite c k₁ k₂ => .ite c k₁.toGame k₂.toGame
  | .find bs k => .find (Branches.toGame bs) k.toGame
  | .event e ms k => .event e ms k.toGame
  | .insert t ms k => .insert t ms k.toGame
  | .get t ps c k₁ k₂ => .get t ps c k₁.toGame k₂.toGame
  | .call _ o _ _ => isEmptyElim o
  | .hybrid i n b₁ b₀ => .hybrid i n b₁.toGame b₀.toGame

/-- `Body.toGame` on the branches of a `find`. -/
def Branches.toGame : Branches S Imp → Branches S (ImpSig.empty S)
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c k.toGame (Branches.toGame rest)

end

/-- `Body.toGame` on the bodies of an oracle set. -/
def OSet.toGame : OSet S Imp I → OSet S (ImpSig.empty S) I
  | .nil => .nil
  | .par Q₁ Q₂ => .par Q₁.toGame Q₂.toGame
  | .repl i n Q => .repl i n Q.toGame
  | .decl o xs b g => .decl o xs b.toGame g

/-- **A package without imported operations as a game**: the same draws, cells, oracle sets and
sites, over the empty import signature. -/
def Pkg.toGame (P : Pkg S Imp I) : Game S I where
  init := P.init
  cells := P.cells
  oracles := P.oracles.toGame
  sites := P.sites.map fun e => (e.1, e.2.toGame)

/-- The retyping keeps the branch conditions of a `find`. -/
theorem Branches.query_toGame :
    ∀ bs : Branches S Imp, (Branches.toGame bs).query = bs.query
  | .nil => rfl
  | .cons us defd c _ rest => by
    simp only [Branches.toGame, Branches.query, Branches.query_toGame rest]

/-- The retyping keeps the index variables of the branches of a `find`. -/
theorem Branches.vars_toGame (bs : Branches S Imp) (j : ℕ) :
    (Branches.toGame bs).vars j = bs.vars j := by
  simp only [Branches.vars, Branches.query_toGame]

end Retype

/-! ## Runs -/

section Run

variable [IsEmpty Imp.Op] (ρ : ParamVal)

mutual

/-- **The run of a body without calls** is the run of its retyping as a body of a game, with the
empty program substituted for the queries. -/
theorem Body.run_toGame (ι : IdxEnv) : ∀ (b : Body S Imp) (s : HSt S),
    Prog.run (memH ρ) (b.lower ρ ι) s =
      OracleAdv.subst (noQuery Imp) (Prog.run (memH ρ) (b.toGame.lower ρ ι) s)
  | .ret .., s => by simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind]; rfl
  | .yield, s => by simp only [Body.toGame, Body.lower, Prog.run]; rfl
  | .abort _, s => by simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind]; rfl
  | .sample x t k, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand,
      Body.run_toGame ι k]
  | .assign x m k, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_toGame ι k]
  | .setCell c m k, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_toGame ι k]
  | .event e ms k, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_toGame ι k]
  | .insert t ms k, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_toGame ι k]
  | .letPat p m k₁ k₂, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind]
    split <;> simp only [Prog.run, memH, OracleAdv.bind, Body.run_toGame ι k₁,
      Body.run_toGame ι k₂]
  | .ite c k₁ k₂, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind]
    split <;> simp only [Body.run_toGame ι k₁, Body.run_toGame ι k₂]
  | .hybrid i n k₁ k₂, s => by
    simp only [Body.toGame, Body.lower]
    split <;> simp only [Body.run_toGame ι k₁, Body.run_toGame ι k₂]
  | .get t ps c k₁ k₂, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand]
    congr 1
    funext r
    cases r <;> simp only [Prog.run, memH, OracleAdv.bind, Body.run_toGame ι k₁,
      Body.run_toGame ι k₂]
  | .find bs k, s => by
    simp only [Body.toGame, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand,
      Branches.query_toGame]
    congr 1
    funext r
    cases r <;> simp only [Prog.run, memH, OracleAdv.bind, Branches.run_toGame ι bs,
      Body.run_toGame ι k, Branches.vars_toGame]
  | .call _ o _ _, _ => isEmptyElim o

/-- `Body.run_toGame` in the branches of a `find`. -/
theorem Branches.run_toGame (ι : IdxEnv) : ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S),
    Prog.run (memH ρ) (Branches.lowerAt ρ ι bs j) s =
      OracleAdv.subst (noQuery Imp) (Prog.run (memH ρ) (Branches.lowerAt ρ ι bs.toGame j) s)
  | .nil, _, s => by simp only [Branches.toGame, Branches.lowerAt, Prog.run]; rfl
  | .cons _ _ _ k _, 0, s => by
    simp only [Branches.toGame, Branches.lowerAt, Body.run_toGame ι k]
  | .cons _ _ _ _ rest, j + 1, s => by
    simp only [Branches.toGame, Branches.lowerAt, Branches.run_toGame ι rest j]

end

/-- The instances of the retyped oracle set are those of the oracle set, retyped. -/
theorem OSet.inst?_toGame : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    Q.toGame.inst? ρ ι o ĩ = (Q.inst? ρ ι o ĩ).map fun r => (r.1, r.2.1, r.2.2.toGame)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.toGame, OSet.inst?, OSet.inst?, OSet.inst?_toGame Q₁, OSet.inst?_toGame Q₂]
    cases Q₁.inst? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.toGame, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_toGame Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.toGame, OSet.inst?, OSet.inst?]
    split <;> rfl

/-- The retyping keeps the guards of an oracle set. -/
theorem OSet.guard?_toGame : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    Q.toGame.guard? ρ ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.toGame, OSet.guard?, OSet.guard?, OSet.guard?_toGame Q₁, OSet.guard?_toGame Q₂]
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.toGame, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_toGame Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.toGame, OSet.guard?, OSet.guard?]

/-- The oracle sets of the sites of the retyped package are those of the package, retyped. -/
theorem Pkg.oset?_toGame (P : Pkg S Imp I) (st : Option Site) :
    P.toGame.oset? st = (P.oset? st).map OSet.toGame := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.toGame, List.find?_map, Option.map_map]
    rfl

/-- The retyping keeps the sites of a package. -/
theorem Pkg.siteList_toGame (P : Pkg S Imp I) : P.toGame.siteList = P.siteList := by
  simp [Pkg.siteList, Pkg.toGame, List.map_map, Function.comp_def]

/-- The instances of the retyped package are those of the package, retyped. -/
theorem Pkg.inst?_toGame (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    P.toGame.inst? ρ av o ĩ = (P.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, r.2.2.toGame) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_toGame, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_toGame]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_toGame ρ Q ι o _

/-- The retyping keeps the guards of a package. -/
theorem Pkg.guardOk_toGame (P : Pkg S Imp I) (m : Mem S) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (vs : List (Val S)) :
    P.toGame.guardOk ρ m av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
  have ha : P.toGame.argBinds ρ av o ĩ vs = P.argBinds ρ av o ĩ vs := by
    unfold Pkg.argBinds
    rw [Pkg.inst?_toGame]
    cases P.inst? ρ av o ĩ <;> rfl
  have hg : P.toGame.guard? ρ av o ĩ = P.guard? ρ av o ĩ := by
    unfold Pkg.guard?
    rw [Pkg.siteList_toGame]
    congr 1
    funext sp
    rw [Pkg.oset?_toGame]
    cases av sp.1 sp.2 with
    | none => rfl
    | some ι =>
      cases P.oset? sp.1 with
      | none => rfl
      | some Q => exact OSet.guard?_toGame ρ Q ι o _
  unfold Pkg.guardOk
  rw [hg, ha]
  rfl

omit [IsEmpty Imp.Op] in
/-- The draws of the first activation run alike in the package and in its game. -/
theorem run_initFold_toGame : ∀ (l : List (Var × S.Ty)) (s : HSt S),
    Prog.run (memH ρ) (initFold (Imp := Imp) l (.pure ())) s =
      OracleAdv.subst (noQuery Imp)
        (Prog.run (memH ρ) (initFold (Imp := ImpSig.empty S) l (.pure ())) s)
  | [], s => rfl
  | xt :: l, s => by
    simp only [initFold, List.foldr_cons] at *
    simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand]
    congr 1
    funext b
    exact run_initFold_toGame l _

/-- **The call program of a package without imported operations** runs as the call program of its
game, with the empty program substituted for the queries. -/
theorem Pkg.run_callProg_toGame (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (s : HSt S) :
    Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) s =
      OracleAdv.subst (noQuery Imp)
        (Prog.run (memH ρ) (P.toGame.callProg ρ started ι xs vs b.toGame) s) := by
  unfold Pkg.callProg
  rw [Prog.run_freeBind, Prog.run_freeBind, OracleAdv.subst_bind]
  have hI : Prog.run (memH ρ) (if started then .pure () else P.initProg) s =
      OracleAdv.subst (noQuery Imp)
        (Prog.run (memH ρ) (if started then .pure () else P.toGame.initProg) s) := by
    cases started
    · exact run_initFold_toGame ρ P.init s
    · rfl
  rw [hI]
  congr 1
  funext r
  simp only [Prog.run, memH, OracleAdv.bind, Body.run_toGame ρ ι b]

/-- **The bodies of a package without imported operations** are the bodies of its game, with the
empty program substituted for the queries. -/
theorem Pkg.den_body_toGame (enc : ExportEnc S I) (P : Pkg S Imp I) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) :
    (P.den ρ enc).body st o i a =
      OracleAdv.subst (noQuery Imp) ((P.toGame.den ρ enc).body st o i a) := by
  simp only [Pkg.den]
  rw [Pkg.inst?_toGame]
  cases h : P.inst? ρ st.avail o (enc.idx o i) with
  | none => rfl
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    simp only [Option.map_some]
    rw [OracleAdv.subst_bind, Pkg.run_callProg_toGame ρ P _ ι xs _ b]
    rfl

/-- The retyping keeps the available instances of the denotation. -/
theorem Pkg.den_avail_toGame (enc : ExportEnc S I) (P : Pkg S Imp I) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) : (P.toGame.den ρ enc).avail st o i = (P.den ρ enc).avail st o i := by
  simp only [Pkg.den, Pkg.inst?_toGame, Option.isSome_map]

/-- The retyping keeps the argument check of the denotation. -/
theorem Pkg.den_acc_toGame (enc : ExportEnc S I) (P : Pkg S Imp I) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) :
    (P.toGame.den ρ enc).acc st o i a = (P.den ρ enc).acc st o i a := by
  simp only [Pkg.den, Pkg.guardOk_toGame]

/-- A configuration of the denotation of the game of a package as one of the package. -/
def Pkg.toGameConf (enc : ExportEnc S I) (P : Pkg S Imp I)
    (c : CvConf (P.toGame.den ρ enc).skel) : CvConf (P.den ρ enc).skel :=
  ⟨c.st, c.used, c.log, c.stopped⟩

/-- **A step of the protocol of a package without imported operations** is a step of the
protocol of its game, with the empty program substituted for the queries. -/
theorem Pkg.prot_step_toGame (enc : ExportEnc S I) (P : Pkg S Imp I)
    (c : CvConf (P.toGame.den ρ enc).skel) (a : CvCall I) :
    (P.den ρ enc).prot.step (P.toGameConf ρ enc c) a =
      OracleAdv.subst (noQuery Imp) (((P.toGame.den ρ enc).prot.step c a).bind
        fun p => .ret (P.toGameConf ρ enc p.1, p.2)) := by
  have hb : (P.den ρ enc).skel.blocked (P.toGameConf ρ enc c) a =
      (P.toGame.den ρ enc).skel.blocked c a := by
    simp only [CvGame.blocked, Pkg.toGameConf]
    rw [Pkg.den_avail_toGame ρ enc P c.st a.1 a.2.1,
      Pkg.den_acc_toGame ρ enc P c.st a.1 a.2.1 a.2.2]
  simp only [CvCtx.prot, hb]
  split
  · rfl
  · refine (congrArg (fun A => OracleAdv.bind A _)
      (Pkg.den_body_toGame ρ enc P c.st a.1 a.2.1 a.2.2)).trans ?_
    rw [OracleAdv.bind_assoc]
    simp only [OracleAdv.bind_ret, OracleAdv.subst_bind, OracleAdv.subst_ret]
    rfl

end Run

/-! ## The package over a keyed game and its game -/

/-- Two keyed games without queries have advantage `0` against every adversary. -/
theorem KeyedGame.advantage_empty (G₀ G₁ : KeyedGame Empty Empty) (B : OracleAdv Empty Empty Bool) :
    KeyedGame.advantage G₀ G₁ B = 0 := by
  have h : ∀ G : KeyedGame Empty Empty, G.accept B = B.dist true := by
    intro G
    simp only [KeyedGame.accept, OracleAdv.run_map_fst_eq_dist, PMF.bind_const]
  simp only [KeyedGame.advantage, h, absDiff_self]

/-- **The game of a package without imported operations.** The package over any keyed game `K`
of its imports realizes its game at distance `0`. -/
theorem Pkg.toGame_den [IsEmpty Imp.Op] (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P.toGame.game ρ enc).sys fun _ _ => 0 := by
  have h₁ := OProt.link_ofImpl_realizes (P.toGame.den ρ enc).prot (noQuery Imp)
    (P.den ρ enc).prot (P.toGameConf ρ enc) rfl (fun c a => P.prot_step_toGame ρ enc c a) K
  have h₂ := OProt.link_realizes (P.toGame.den ρ enc).prot (OProt.ofImpl (noQuery Imp)) K
  have h₃ := Realizes.ofOracleGame (P.toGame.den ρ enc).prot
    (K.over (OProt.ofImpl (noQuery Imp))) (keylessGame (noOracle Unit) ())
  have h₄ := CvCtx.realizes_over (P.toGame.den ρ enc) (noOracle Unit) ()
  have h := ((Realizes.trans (fun ζ => (h₁ ζ).symm) h₂).trans h₃).trans h₄
  refine Realizes.mono h fun ζ Z => ?_
  simp only [zero_add, add_zero]
  exact (KeyedGame.advantage_empty _ _ _).le

/-! ## Sequences after `inline` -/

/-- **A game sequence after `inline`.** If `inline` removes the only operation of the package
`P`, and a checked sequence `ss` runs from the inlined package, as a game, to `G'`, then `P`
linked with the stateless import `f` over any keyed game `K` of the imports realizes `G'` at the
bound of the sequence. -/
theorem inline_then_seq (ρ : ParamVal) (enc : ExportEnc S I) {q : Imp.Op} (D : CallDec Imp q)
    (f : Side S Imp.Op) {P : Pkg S Imp I} {P' : Pkg S (Imp.erase q) I}
    [IsEmpty (Imp.erase q).Op] (h : inline q f P = some P') (ss : List (Step S I))
    {G' : Game S I} (hG : P'.toGame.WF) (hH : Seq.Hyp ρ enc ss P'.toGame)
    (hr : Seq.run ss P'.toGame = some G') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (((P.den ρ enc).prot.link (OProt.ofImpl (D.impl f))).sys K) (G'.game ρ enc).sys
      (Seq.bound ρ enc ss P'.toGame) := by
  have h₁ := inline_sound ρ enc D f h K
  have h₂ := P'.toGame_den ρ enc K
  have h₃ := Seq.sound ρ enc ss hG hH hr
  refine Realizes.mono ((h₁.trans h₂).trans h₃) fun ζ Z => ?_
  simp only [zero_add, le_refl]

end CatCrypt.GameLang

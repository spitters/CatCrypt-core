/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.Pass.LocalOver
public import CatCryptCore.GameLang.Pass.EraseOver
public import CatCryptCore.GameLang.Pass.GameOfOver

/-!
# Naming the calls of a primitive

The matchers of the contexts of a `crypto` step (`Body.matchCall`, `matchCtx`, and `assignCtx`
of `Pass/CollRep.lean`) read the call of an operation of an equivalence off an assignment or a
return of variables, so a call nested in a term gives no context. `nameCallsSteps isCall x₀ G` is
the list of steps that names each such call: for each maximal subterm `M` that `isCall` accepts
of a term a body of `G` reads, `insertAssign s p x M` before the node of the term, at a fresh
variable `x` from `x₀` on, followed by `useVar x M`. The list is a proposal outside the trusted
base: the steps check themselves, and each has bound `0` (`nameCallsSteps_bound`), so a game and
the game the list returns are indistinguishable with bound `0` (`nameCalls_sound`).

The terms read are those of returns, assignments (other than an assignment of an accepted term,
which is already named), patterns, cell writes, conditions of `if`, events and inserts. Calls in
the conditions of a `find` or a `get`, which are evaluated at each candidate, in guards and in the
arguments of imported calls are not named. The nodes are visited in preorder and the steps run
in the reverse order, so that an insertion leaves the paths of the nodes still to be named
unchanged.

## Main results

* `Exp.callsOf`, `Body.nameSites`, `OSet.nameSites`, `Pkg.nameSites` — the accepted maximal
  subterms of the terms of a package, with their sites and paths.
* `nameCallsSteps` — the proposal.
* `nameCallsSteps_mem`, `nameCallsSteps_bound` — its steps are `insertAssign` and `useVar` steps,
  of bound `0`.
* `Seq.bound_eq_zero_of_steps` — the bound of a sequence of steps of bound `0`.
* `nameCalls_sound_over` — the soundness of the proposal at bound `0` over every keyed game of an
  import signature, for packages with imported operations (`nameCallsRun` is the run of the steps
  without the checks of `Pkg.wfB`).
* `nameCalls_sound` — the soundness at bound `0` of games, from `nameCalls_sound_over` by
  `Pkg.realizes_game_of_over`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

mutual

/-- The maximal subterms of a term that `isCall` accepts, from left to right. -/
def Exp.callsOf (isCall : Exp S → Bool) : Exp S → List (Exp S)
  | .var x ix => if isCall (.var x ix) then [.var x ix] else Exp.callsOfList isCall ix
  | .idx i => if isCall (.idx i) then [.idx i] else []
  | .cell c => if isCall (.cell c) then [.cell c] else []
  | .isDef _ _ => []
  | .app f as => if isCall (.app f as) then [.app f as] else Exp.callsOfList isCall as

/-- `Exp.callsOf` on a list of terms. -/
def Exp.callsOfList (isCall : Exp S → Bool) : List (Exp S) → List (Exp S)
  | [] => []
  | m :: ms => Exp.callsOf isCall m ++ Exp.callsOfList isCall ms

end

/-- The accepted maximal subterms of the terms `ms` of the node at the path `p`. -/
def nameAt (isCall : Exp S → Bool) (p : Path) (ms : List (Exp S)) : List (Path × Exp S) :=
  (Exp.callsOfList isCall ms).map fun M => (p, M)

mutual

/-- The accepted maximal subterms of the terms a body reads, each with the path of its node, in
preorder; the body is at the path `p`. -/
def Body.nameSites (isCall : Exp S → Bool) (p : Path) : Body S Imp → List (Path × Exp S)
  | .ret ms _ => nameAt isCall p ms
  | .yield => []
  | .abort _ => []
  | .sample _ _ k => Body.nameSites isCall (p ++ [0]) k
  | .assign _ m k =>
    (if isCall m then [] else nameAt isCall p [m]) ++ Body.nameSites isCall (p ++ [0]) k
  | .letPat _ m k₁ k₂ => nameAt isCall p [m] ++ Body.nameSites isCall (p ++ [0]) k₁ ++
      Body.nameSites isCall (p ++ [1]) k₂
  | .setCell _ m k => nameAt isCall p [m] ++ Body.nameSites isCall (p ++ [0]) k
  | .ite c k₁ k₂ => nameAt isCall p [c] ++ Body.nameSites isCall (p ++ [0]) k₁ ++
      Body.nameSites isCall (p ++ [1]) k₂
  | .find bs k => Branches.nameSites isCall p 0 bs ++ Body.nameSites isCall (p ++ [bs.length]) k
  | .event _ ms k => nameAt isCall p ms ++ Body.nameSites isCall (p ++ [0]) k
  | .insert _ ms k => nameAt isCall p ms ++ Body.nameSites isCall (p ++ [0]) k
  | .get _ _ _ k₁ k₂ => Body.nameSites isCall (p ++ [0]) k₁ ++ Body.nameSites isCall (p ++ [1]) k₂
  | .call _ _ _ k => Body.nameSites isCall (p ++ [0]) k
  | .hybrid _ _ b₁ b₀ => Body.nameSites isCall (p ++ [0]) b₁ ++ Body.nameSites isCall (p ++ [1]) b₀

/-- `Body.nameSites` on the branch bodies of a `find` at the path `p`, the first at child `n`. -/
def Branches.nameSites (isCall : Exp S → Bool) (p : Path) (n : ℕ) :
    Branches S Imp → List (Path × Exp S)
  | .nil => []
  | .cons _ _ _ k rest =>
    Body.nameSites isCall (p ++ [n]) k ++ Branches.nameSites isCall p (n + 1) rest

end

/-- `Body.nameSites` on the declarations of an oracle set at the path `p`, with the paths of
`OSet.at?`. -/
def OSet.nameSites (isCall : Exp S → Bool) (p : Path) : OSet S Imp I → List (Path × Exp S)
  | .nil => []
  | .par Q₁ Q₂ => OSet.nameSites isCall (p ++ [0]) Q₁ ++ OSet.nameSites isCall (p ++ [1]) Q₂
  | .repl _ _ Q => OSet.nameSites isCall (p ++ [0]) Q
  | .decl _ _ b _ => b.nameSites isCall p

/-- The accepted maximal subterms of the terms of a package, with the site and the path of their
node: the initial oracle set, then the oracle set of each site. -/
def Pkg.nameSites (isCall : Exp S → Bool) (P : Pkg S Imp I) : List (Option Site × Path × Exp S) :=
  (P.oracles.nameSites isCall []).map (fun e => (none, e)) ++
    P.sites.flatMap fun e => (e.2.nameSites isCall []).map fun q => (some e.1, q)

/-- **The steps that name the calls of a primitive**: for the `i`-th accepted maximal subterm `M`
of `G` (`Pkg.nameSites`, without repetitions), at the site `s` and the path `p` of its node,
`insertAssign s p (x₀ + i) M` followed by `useVar (x₀ + i) M`, in the reverse order of the
nodes. The list is a proposal checked by the steps themselves. -/
def nameCallsSteps (isCall : Exp S → Bool) (x₀ : Var) (G : Pkg S Imp I) : List (Step S I) :=
  let ns := (G.nameSites isCall).eraseDups
  ((List.range ns.length).zip ns).reverse.flatMap fun e =>
    [.insertAssign e.2.1 e.2.2.1 (x₀ + e.1) e.2.2.2, .useVar (x₀ + e.1) e.2.2.2]

/-- The steps of `nameCallsSteps` are `insertAssign` and `useVar` steps. -/
theorem nameCallsSteps_mem (isCall : Exp S → Bool) (x₀ : Var) (G : Pkg S Imp I) {st : Step S I}
    (h : st ∈ nameCallsSteps isCall x₀ G) :
    (∃ s p x M, st = .insertAssign s p x M) ∨ ∃ x M, st = .useVar x M := by
  simp only [nameCallsSteps, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  grind

/-- **The steps of `nameCallsSteps` have bound `0`** at every game. -/
theorem nameCallsSteps_bound (ρ : ParamVal) (enc : ExportEnc S I) (isCall : Exp S → Bool)
    (x₀ : Var) (G H : Game S I) {st : Step S I} (h : st ∈ nameCallsSteps isCall x₀ G) :
    st.bound ρ enc H = fun _ _ => 0 := by
  rcases nameCallsSteps_mem isCall x₀ G h with ⟨s, p, x, M, rfl⟩ | ⟨x, M, rfl⟩ <;> rfl

/-- A sequence of steps of bound `0` at every game has bound `0`. -/
theorem Seq.bound_eq_zero_of_steps {Sd : Exp S → Exp S → PathFacts S → Prop} (ρ : ParamVal)
    (enc : ExportEnc S I) :
    ∀ (ss : List (Step S I Sd)), (∀ st ∈ ss, ∀ H, st.bound ρ enc H = fun _ _ => 0) →
      ∀ G, Seq.bound ρ enc ss G = fun _ _ => 0
  | [], _, _ => rfl
  | st :: ss, h, G => by
    simp only [Seq.bound]
    split
    · next G' _ =>
      rw [h st List.mem_cons_self, Seq.bound_eq_zero_of_steps ρ enc ss
        (fun st' hst' => h st' (List.mem_cons_of_mem _ hst')) G']
      simp
    · rfl

/-- The run of a list of `insertAssign` and `useVar` steps on a package with imported
operations, without the checks of `Pkg.wfB`; any other step gives `none`. -/
def nameCallsRun : List (Step S I) → Pkg S Imp I → Option (Pkg S Imp I)
  | [], P => some P
  | .insertAssign s p x M :: ss, P => (insertAssign s p x M P).bind (nameCallsRun ss)
  | .useVar x M :: ss, P => (useVar x M P).bind (nameCallsRun ss)
  | _ :: _, _ => none

section Over

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- `insertAssign` keeps the argument bounds of an encoding. -/
theorem insertAssign_argsSized {P P' : Pkg S Imp I} {s : Option Site} {p : Path} {x : Var}
    {M : Exp S} (henc : enc.ArgsSized P) (h : insertAssign s p x M P = some P') :
    enc.ArgsSized P' := by
  unfold insertAssign at h
  split at h
  · cases h
  · split_ifs at h with hd
    cases h
    exact ExportEnc.argsSized_of_mapBody (Body.dropD [x]) (dropDead_eq hd ▸ henc)

/-- `useVar` keeps the argument bounds of an encoding. -/
theorem useVar_argsSized {P P' : Pkg S Imp I} {x : Var} {M : Exp S}
    (henc : enc.ArgsSized P) (h : useVar x M P = some P') : enc.ArgsSized P' := by
  unfold useVar at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hc
  obtain ⟨⟨H, hH⟩, heq⟩ := hc
  rw [hH] at heq
  obtain ⟨M₁, rfl⟩ := inlineLocal_eq hH
  obtain ⟨M₂, hM₂⟩ := inlineLocal_eq heq
  exact ExportEnc.argsSized_of_mapBody (Body.rmA x M₂)
    (hM₂ ▸ ExportEnc.argsSized_mapBody _ henc)

/-- **Soundness of `insertAssign` over imports.** A package whose imported operations answer with
as many values as their result types, and the package `insertAssign` returns, realize each other
at distance `0` over every keyed game `K` of the imports. -/
theorem insertAssign_sound_over (K : KeyedGame Imp.Q Imp.A) {P P' : Pkg S Imp I}
    {s : Option Site} {p : Path} {x : Var} {M : Exp S} (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (h : insertAssign s p x M P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold insertAssign at h
  split at h
  · cases h
  · split_ifs at h with hd
    cases h
    have henc' := ExportEnc.argsSized_of_mapBody (Body.dropD [x]) (dropDead_eq hd ▸ henc)
    exact fun ζ => (dropDead_sound_over ρ enc K [x] hImp henc' hd ζ).symm

/-- **Soundness of a list of `insertAssign` and `useVar` steps over imports.** -/
theorem nameCallsRun_sound_over (K : KeyedGame Imp.Q Imp.A) (hImp : Imp.WellSized) :
    ∀ (ss : List (Step S I)),
      (∀ st ∈ ss, (∃ s p x M, st = .insertAssign s p x M) ∨ ∃ x M, st = .useVar x M) →
      ∀ {P P' : Pkg S Imp I}, enc.ArgsSized P → nameCallsRun ss P = some P' →
        Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0
  | [], _, P, P', _, h => by
    simp only [nameCallsRun, Option.some.injEq] at h
    subst h
    exact fun ζ => DistC.refl _
  | st :: ss, hss, P, P', henc, h => by
    have hss' : ∀ st' ∈ ss, (∃ s p x M, st' = .insertAssign s p x M) ∨ ∃ x M, st' = .useVar x M :=
      fun st' h' => hss st' (List.mem_cons_of_mem _ h')
    rcases hss st List.mem_cons_self with ⟨s, p, x, M, rfl⟩ | ⟨x, M, rfl⟩
    · simp only [nameCallsRun, Option.bind_eq_some_iff] at h
      obtain ⟨P₁, h₁, h₂⟩ := h
      simpa using (insertAssign_sound_over ρ enc K hImp henc h₁).trans
        (nameCallsRun_sound_over K hImp ss hss' (insertAssign_argsSized enc henc h₁) h₂)
    · simp only [nameCallsRun, Option.bind_eq_some_iff] at h
      obtain ⟨P₁, h₁, h₂⟩ := h
      simpa using (useVar_sound_over ρ enc x M hImp henc h₁ K).trans
        (nameCallsRun_sound_over K hImp ss hss' (useVar_argsSized enc henc h₁) h₂)

/-- **Soundness of the naming of the calls over imports.** A package with sized arguments whose
imported operations answer with as many values as their result types, and the package the steps
of `nameCallsSteps` return, realize each other at distance `0` over every keyed game `K` of the
imports. -/
theorem nameCalls_sound_over (K : KeyedGame Imp.Q Imp.A) (isCall : Exp S → Bool) (x₀ : Var)
    {P P' : Pkg S Imp I} (hImp : Imp.WellSized) (henc : enc.ArgsSized P)
    (h : nameCallsRun (nameCallsSteps isCall x₀ P) P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 :=
  nameCallsRun_sound_over ρ enc K hImp _ (fun _ hst => nameCallsSteps_mem isCall x₀ P hst) henc h

end Over

/-- The checker of a list of `insertAssign` and `useVar` steps on a game returns the result of
`nameCallsRun`. -/
theorem nameCallsRun_of_run :
    ∀ (ss : List (Step S I)),
      (∀ st ∈ ss, (∃ s p x M, st = .insertAssign s p x M) ∨ ∃ x M, st = .useVar x M) →
      ∀ {G G' : Game S I}, Seq.run ss G = some G' → nameCallsRun ss G = some G'
  | [], _, G, G', h => by simpa only [Seq.run, nameCallsRun] using h
  | st :: ss, hss, G, G', h => by
    simp only [Seq.run, Option.bind_eq_some_iff] at h
    obtain ⟨G₁, h₁, h₂⟩ := h
    have hp := (Step.run_eq_some h₁).1
    have h₃ := nameCallsRun_of_run ss (fun st' h' => hss st' (List.mem_cons_of_mem _ h')) h₂
    rcases hss st List.mem_cons_self with ⟨s, p, x, M, rfl⟩ | ⟨x, M, rfl⟩
    · exact Option.bind_eq_some_iff.2 ⟨G₁, hp, h₃⟩
    · exact Option.bind_eq_some_iff.2 ⟨G₁, hp, h₃⟩

/-- **Soundness of the naming of the calls**: a well-formed game and the game `nameCallsSteps`
returns are indistinguishable with bound `0`, under the hypotheses of the steps. -/
theorem nameCalls_sound (ρ : ParamVal) (enc : ExportEnc S I) (isCall : Exp S → Bool) (x₀ : Var)
    {G G' : Game S I} (_hG : G.WF) (hH : Seq.Hyp ρ enc (nameCallsSteps isCall x₀ G) G)
    (h : Seq.run (nameCallsSteps isCall x₀ G) G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  have hr := nameCallsRun_of_run _ (fun _ hst => nameCallsSteps_mem isCall x₀ G hst) h
  by_cases hnil : nameCallsSteps isCall x₀ G = []
  · rw [hnil] at h
    simp only [Seq.run, Option.some.injEq] at h
    subst h
    exact fun ζ => DistC.refl _
  · obtain ⟨st, ss, hcons⟩ := List.exists_cons_of_ne_nil hnil
    have henc : enc.ArgsSized G := by
      have hH' := hH
      rw [hcons] at hH'
      have hm : st ∈ nameCallsSteps isCall x₀ G := by rw [hcons]; exact List.mem_cons_self
      rcases nameCallsSteps_mem isCall x₀ G hm with ⟨s, p, x, M, rfl⟩ | ⟨x, M, rfl⟩ <;>
        exact hH'.1
    exact Pkg.realizes_game_of_over ρ enc
      (nameCalls_sound_over ρ enc emptyImpKeyed isCall x₀ ImpSig.wellSized_empty henc hr)

end CatCrypt.GameLang

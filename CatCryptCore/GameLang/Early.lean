/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation

/-!
# The early-sampling fragment of the game language

A package is in the early-sampling fragment when every draw is in `init`: no body of its oracle
sets draws (`Pkg.EarlyB`, a Boolean check closed by `decide`). The draws of the first activation
of a game are then a key: the game has the views of the lazily keyed system that draws the list
of the values of its initial draws from `initDist` at the first call that runs them, and answers
each call with the initial draws fixed to that list.

The oracle `Pkg.keyedOracle` with the initial draws fixed to a key is defined for every game; it
draws only where the bodies of the game draw (`find`, `get`, and `sample` outside the fragment).
For a game of the fragment the bodies draw only through `find` and `get`
(`Pkg.inst?_hasSample`).

## Main results

* `Pkg.EarlyB`, `Pkg.inst?_hasSample` — the early-sampling fragment and its meaning: every
  available instance has a body without draws.
* `initDist`, `keyBinds`, `DenSt.fixKey` — the distribution of the values of the initial draws,
  their bindings, and a denotation state with the initial draws fixed to given values.
* `Pkg.run_initProg_bind` — running the initial draws is drawing their values from `initDist`
  and writing them.
* `Body.detRun`, `Body.run_lower_of_detRun`, `Pkg.run_body_of_detRun` — the deterministic run
  of a body without draws, `find`, `get` or calls, and the run of such a body, and of the body of
  a call from a state whose initial draws have run, as the point mass at its result.
* `Pkg.gameBody`, `Pkg.keyedOracle`, `Pkg.keyedOf` — the body of a call of a game as a
  distribution, the oracle with the initial draws fixed to a key, and the keyed system of a game,
  whose key is drawn at the first call that runs the initial draws.
* `Pkg.realizes_lazy_game` — the lazily keyed system realizes the game at distance 0.

The keyed game of a game, with a typed key, and the weld `Pkg.game_keyed` are in
`CatCryptCore.GameLang.EarlyTyped`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The fragment -/

/-- **The early-sampling fragment.** No body of the initial oracle set or of the oracle set of
a site draws: every draw of the package is in `init`. -/
def Pkg.EarlyB (P : Pkg S Imp I) : Bool :=
  !P.oracles.hasSample && P.sites.all fun e => !e.2.hasSample

/-- The body of an instance of an oracle set without draws has no draw. -/
theorem OSet.inst?_hasSample (ρ : ParamVal) (Q : OSet S Imp I) (hQ : Q.hasSample = false)
    (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ) {ι' : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (h : Q.inst? ρ ι o ĩ = some (ι', xs, b)) : b.hasSample = false := by
  induction Q generalizing ι ĩ with
  | nil => simp [OSet.inst?] at h
  | par Q₁ Q₂ ih₁ ih₂ =>
    simp only [OSet.hasSample, Bool.or_eq_false_iff] at hQ
    simp only [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ι o ĩ with
    | none => rw [h₁, Option.none_or] at h; exact ih₂ hQ.2 ι ĩ h
    | some r => rw [h₁, Option.some_or] at h; exact ih₁ hQ.1 ι ĩ (h₁.trans h)
  | repl i n Q ih =>
    rcases ĩ with _ | ⟨v, ĩ⟩
    · simp [OSet.inst?] at h
    · simp only [OSet.inst?] at h
      split_ifs at h
      exact ih hQ _ ĩ h
  | decl o' xs' b' g =>
    simp only [OSet.inst?] at h
    split_ifs at h
    cases h
    exact hQ

/-- An oracle set of a package of the fragment has no draw. -/
theorem Pkg.oset?_hasSample (P : Pkg S Imp I) (hP : P.EarlyB = true) {s : Option Site}
    {Q : OSet S Imp I} (h : P.oset? s = some Q) : Q.hasSample = false := by
  simp only [Pkg.EarlyB, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hP
  cases s with
  | none =>
    simp only [Pkg.oset?, Option.some.injEq] at h
    subst h
    exact hP.1
  | some s =>
    simp only [Pkg.oset?, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    simpa using hP.2 e (List.mem_of_find?_eq_some he)

/-- **Meaning of the fragment.** In a package of the fragment, every available instance has a
body without draws. -/
theorem Pkg.inst?_hasSample (ρ : ParamVal) (P : Pkg S Imp I) (hP : P.EarlyB = true)
    (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (h : P.inst? ρ av o ĩ = some (ι, xs, b)) : b.hasSample = false := by
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  exact OSet.inst?_hasSample ρ Q (P.oset?_hasSample hP hQ) ι₀ o _ hi

/-! ## The initial draws as a key -/

/-- The distribution of the values of the draws `xs`, in order. -/
noncomputable def initDist : List (Var × S.Ty) → PMF (List (Val S))
  | [] => PMF.pure []
  | xt :: xs => (S.dist xt.2).bind fun v => (initDist xs).map fun k => ⟨xt.2, v⟩ :: k

/-- The bindings of the variables of the draws `xs` to the values `k`. -/
def keyBinds (xs : List (Var × S.Ty)) (k : List (Val S)) : List (Var × Val S) :=
  (xs.map Prod.fst).zip k

/-- The state `st` with the draws `xs` of the first activation taken to have the values `k`:
`st` itself when they have run, otherwise the state whose memory has them written at the empty
index list and which records them as run. -/
def DenSt.fixKey (xs : List (Var × S.Ty)) (k : List (Val S)) (st : DenSt S) : DenSt S :=
  if st.started then st else { st with mem := st.mem.write [] (keyBinds xs k), started := true }

/-- Fixing the initial draws keeps the availability. -/
@[simp] theorem DenSt.fixKey_avail (xs : List (Var × S.Ty)) (k : List (Val S)) (st : DenSt S) :
    (st.fixKey xs k).avail = st.avail := by
  unfold DenSt.fixKey
  split <;> rfl

/-- **The initial draws as a draw of their values.** Running the draws of the first activation
of `P` and then `g` against the memory handler is drawing their values from `initDist` and
running `g` on the memory with the values written. -/
theorem Pkg.run_initProg_bind {σ : Type} (ρ : ParamVal) (P : Pkg S Imp I)
    (orc : σ → Imp.Q → PMF (Imp.A × σ)) {α : Type} (g : Unit → Prog S Imp α) (m : Mem S)
    (ev : List (S.EvName × List (Val S))) (u : σ) :
    OracleAdv.run orc (Prog.run (memH ρ) (PFunctor.FreeM.bind P.initProg g) (m, ev)) u =
      (initDist P.init).bind fun k =>
        OracleAdv.run orc (Prog.run (memH ρ) (g ()) (m.write [] (keyBinds P.init k), ev)) u := by
  unfold Pkg.initProg initFold
  generalize P.init = xs
  induction xs generalizing m with
  | nil => simp [initDist, keyBinds, Mem.write]
  | cons xt xs ih =>
    simp only [List.foldr, PFunctor.FreeM.bind, Prog.run, memH, OracleAdv.bind,
      OracleAdv.run_rand]
    simp only [ih, initDist, PMF.bind_bind, PMF.bind_map]
    rfl

section Body

variable {σ : Type} (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
  (orc : σ → Imp.Q → PMF (Imp.A × σ))

/-- The body of an available instance ends in a state whose initial draws have run. -/
theorem Pkg.run_body_map_fixKey (k : List (Val S)) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (x : I.Arg o) (u : σ) (hav : (P.inst? ρ st.avail o (enc.idx o i)).isSome = true) :
    (OracleAdv.run orc ((P.den ρ enc).body st o i x) u).map
        (fun y => ((y.1.1.fixKey P.init k, y.1.2), y.2)) =
      OracleAdv.run orc ((P.den ρ enc).body st o i x) u := by
  obtain ⟨⟨ι, xs, b⟩, h⟩ := Option.isSome_iff_exists.1 hav
  simp only [Pkg.den, h]
  rw [OracleAdv.run_bind, PMF.map_bind]
  congr 1
  funext y
  rw [OracleAdv.run_ret, PMF.pure_map]
  rfl

/-- **The first call as a draw of the key.** The body of an available instance from a state
whose initial draws have not run is the average over the key of the body from the state with the
initial draws fixed to the key. -/
theorem Pkg.run_body_eq_bind (st : DenSt S) (o : I.Orc) (i : I.Idx o) (x : I.Arg o) (u : σ)
    (hs : st.started = false) (hav : (P.inst? ρ st.avail o (enc.idx o i)).isSome = true) :
    OracleAdv.run orc ((P.den ρ enc).body st o i x) u =
      (initDist P.init).bind fun k =>
        OracleAdv.run orc ((P.den ρ enc).body (st.fixKey P.init k) o i x) u := by
  obtain ⟨⟨ι, xs, b⟩, h⟩ := Option.isSome_iff_exists.1 hav
  have h' : ∀ k, P.inst? ρ (st.fixKey P.init k).avail o (enc.idx o i) = some (ι, xs, b) :=
    fun k => by rw [DenSt.fixKey_avail]; exact h
  simp only [Pkg.den, h, h', Pkg.callProg, hs, Bool.false_eq_true, ite_false]
  rw [OracleAdv.run_bind]
  refine (congrArg (fun p => PMF.bind p _) (P.run_initProg_bind ρ orc _ st.mem [] u)).trans ?_
  rw [PMF.bind_bind]
  congr 1
  funext k
  simp only [DenSt.fixKey, hs, Bool.false_eq_true, ite_false, ite_true]
  rw [OracleAdv.run_bind]
  rfl

end Body

/-! ## Reads of written memories -/

/-- Writes at the indices `ĩ` that all give `x` the value `v`, at least one of them, define
`x[ĩ]` as `v`. -/
theorem Mem.write_arr_of_forall_eq (ĩ : List ℕ) (x : Var) (v : Val S) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (∃ b ∈ bs, b.1 = x) →
      (∀ b ∈ bs, b.1 = x → b.2 = v) → (m.write ĩ bs).arr x ĩ = some v
  | [], _, h, _ => by simp at h
  | b :: bs, m, h, hv => by
    rw [Mem.write]
    by_cases hl : ∃ b' ∈ bs, b'.1 = x
    · exact Mem.write_arr_of_forall_eq ĩ x v bs _ hl fun b' hb' => hv b' (by simp [hb'])
    · have hb : b.1 = x := by
        obtain ⟨b', hb', hfa⟩ := h
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hfa
        · exact absurd ⟨b', hb', hfa⟩ hl
      rw [Mem.write_arr_eq_of_not_mem ĩ x bs _ fun hm => by
        obtain ⟨b', hb', hfa⟩ := List.mem_map.1 hm
        exact hl ⟨b', hb', hfa⟩]
      subst hb
      simp [hv b (by simp) rfl]

/-! ## Bodies without draws as point masses -/

/-- **The deterministic run of a body** at the replication indices `ι` from the handler state
`s`: the outcome and the final memory and events, as the memory handler computes them; `none`
when the body reaches a draw, a `find`, a `get` or a call of an imported oracle. -/
noncomputable def Body.detRun (ρ : ParamVal) (ι : IdxEnv) :
    Body S Imp → HSt S → Option (Out S × HSt S)
  | .ret ms n, s => some ((.ret (Exp.evalList (s.1.env ι) ms), some n), s)
  | .yield, s => some ((.yield, none), s)
  | .abort e, s => some ((.abort, none), (s.1, s.2 ++ [(e, [])]))
  | .sample .., _ => none
  | .assign x m k, s =>
    k.detRun ρ ι (s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)], s.2)
  | .letPat p m k₁ k₂, s =>
    match Pat.matchIn (s.1.env ι) p ((Exp.evalList (s.1.env ι) [m]).headD S.dfltVal) with
    | some bs => k₁.detRun ρ ι (s.1.write ι.vals bs, s.2)
    | none => k₂.detRun ρ ι s
  | .setCell c m k, s =>
    let v := (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal
    k.detRun ρ ι ({ s.1 with cell := Function.update s.1.cell c v }, s.2)
  | .ite c k₁ k₂, s =>
    if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then k₁.detRun ρ ι s
    else k₂.detRun ρ ι s
  | .find .., _ => none
  | .event e ms k, s => k.detRun ρ ι (s.1, s.2 ++ [(e, Exp.evalList (s.1.env ι) ms)])
  | .insert t ms k, s =>
    let vs := s.1.tbl t ++ [Exp.evalList (s.1.env ι) ms]
    k.detRun ρ ι ({ s.1 with tbl := Function.update s.1.tbl t vs }, s.2)
  | .get .., _ => none
  | .call .., _ => none
  | .hybrid i n b₁ b₀, s => if ι.get i < ρ n then b₁.detRun ρ ι s else b₀.detRun ρ ι s

/-- Unfolding lemma of `Body.detRun` at an assignment. -/
theorem Body.detRun_assign (ρ : ParamVal) (ι : IdxEnv) (x : Var) (M : Exp S) (k : Body S Imp)
    (s : HSt S) :
    (Body.assign x M k).detRun ρ ι s =
      k.detRun ρ ι (s.1.write ι.vals [(x, M.eval (s.1.env ι))], s.2) :=
  rfl

/-- Unfolding lemma of `Body.detRun` at a cell write. -/
theorem Body.detRun_setCell (ρ : ParamVal) (ι : IdxEnv) (c : CellId) (M : Exp S)
    (k : Body S Imp) (s : HSt S) :
    (Body.setCell c M k).detRun ρ ι s =
      k.detRun ρ ι ({ s.1 with cell := Function.update s.1.cell c (M.eval (s.1.env ι)) }, s.2) :=
  rfl

/-- Unfolding lemma of `Body.detRun` at a conditional. -/
theorem Body.detRun_ite (ρ : ParamVal) (ι : IdxEnv) (M : Exp S) (k₁ k₂ : Body S Imp)
    (s : HSt S) :
    (Body.ite M k₁ k₂).detRun ρ ι s =
      if M.eval (s.1.env ι) = S.boolVal true then k₁.detRun ρ ι s else k₂.detRun ρ ι s :=
  rfl

/-- Unfolding lemma of `Body.detRun` at an event. -/
theorem Body.detRun_event (ρ : ParamVal) (ι : IdxEnv) (e : S.EvName) (ms : List (Exp S))
    (k : Body S Imp) (s : HSt S) :
    (Body.event e ms k).detRun ρ ι s =
      k.detRun ρ ι (s.1, s.2 ++ [(e, ms.map fun M => M.eval (s.1.env ι))]) := by
  rw [Body.detRun, Exp.evalList_eq_map]

/-- Unfolding lemma of `Body.detRun` at a `return`. -/
theorem Body.detRun_ret (ρ : ParamVal) (ι : IdxEnv) (ms : List (Exp S)) (n : Site) (s : HSt S) :
    (Body.ret ms n : Body S Imp).detRun ρ ι s =
      some ((.ret (ms.map fun M => M.eval (s.1.env ι)), some n), s) := by
  rw [Body.detRun, Exp.evalList_eq_map]

/-- **A body without draws is a point mass.** When the deterministic run of a body ends with
the outcome and handler state `r`, running its lowering against the memory handler is the point
mass at `r`, with the oracle state unchanged. -/
theorem Body.run_lower_of_detRun {σ : Type} (ρ : ParamVal) (orc : σ → Imp.Q → PMF (Imp.A × σ))
    (ι : IdxEnv) :
    ∀ (b : Body S Imp) (s : HSt S) (r : Out S × HSt S) (u : σ), b.detRun ρ ι s = some r →
      OracleAdv.run orc (Prog.run (memH ρ) (b.lower ρ ι) s) u = PMF.pure (r, u)
  | .ret ms n, s, r, u, h => by
    simp only [Body.detRun, Option.some.injEq] at h
    subst h
    exact OracleAdv.run_ret _ _ _
  | .yield, s, r, u, h => by
    simp only [Body.detRun, Option.some.injEq] at h
    subst h
    exact OracleAdv.run_ret _ _ _
  | .abort e, s, r, u, h => by
    simp only [Body.detRun, Option.some.injEq] at h
    subst h
    exact OracleAdv.run_ret _ _ _
  | .sample .., _, _, _, h => by simp [Body.detRun] at h
  | .find .., _, _, _, h => by simp [Body.detRun] at h
  | .get .., _, _, _, h => by simp [Body.detRun] at h
  | .call .., _, _, _, h => by simp [Body.detRun] at h
  | .assign _ _ k, _, r, u, h => Body.run_lower_of_detRun ρ orc ι k _ r u h
  | .setCell _ _ k, _, r, u, h => Body.run_lower_of_detRun ρ orc ι k _ r u h
  | .event _ _ k, _, r, u, h => Body.run_lower_of_detRun ρ orc ι k _ r u h
  | .insert _ _ k, _, r, u, h => Body.run_lower_of_detRun ρ orc ι k _ r u h
  | .letPat p m k₁ k₂, s, r, u, h => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind]
    simp only [Body.detRun] at h
    cases hbs : Pat.matchIn (s.1.env ι) p ((Exp.evalList (s.1.env ι) [m]).headD S.dfltVal) with
    | none =>
      simp only [hbs] at h ⊢
      exact Body.run_lower_of_detRun ρ orc ι k₂ _ r u h
    | some bs =>
      simp only [hbs] at h ⊢
      exact Body.run_lower_of_detRun ρ orc ι k₁ _ r u h
  | .ite c k₁ k₂, s, r, u, h => by
    change OracleAdv.run orc (Prog.run (memH ρ)
      (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then k₁.lower ρ ι
        else k₂.lower ρ ι) s) u = _
    simp only [Body.detRun] at h
    split_ifs at h ⊢
    · exact Body.run_lower_of_detRun ρ orc ι k₁ _ r u h
    · exact Body.run_lower_of_detRun ρ orc ι k₂ _ r u h
  | .hybrid i n b₁ b₀, s, r, u, h => by
    simp only [Body.lower]
    simp only [Body.detRun] at h
    split_ifs at h ⊢
    · exact Body.run_lower_of_detRun ρ orc ι b₁ _ r u h
    · exact Body.run_lower_of_detRun ρ orc ι b₀ _ r u h

/-- **The body of a call without draws is a point mass.** From a state whose initial draws have
run, the body of the instance `(ι, xs, b)` of a call whose deterministic run, after the writes of
the arguments, ends with the outcome and handler state `r` is the point mass at the state after
the call, the decoded result and the decoded events. -/
theorem Pkg.run_body_of_detRun {σ : Type} (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (orc : σ → Imp.Q → PMF (Imp.A × σ)) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (x : I.Arg o) (u : σ) (hs : st.started = true) {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (hi : P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b))
    {r : Out S × HSt S}
    (hr : b.detRun ρ ι (st.mem.write ι.vals ((xs.map Prod.fst).zip (enc.arg o x)), []) = some r) :
    OracleAdv.run orc ((P.den ρ enc).body st o i x) u =
      PMF.pure ((st.after ι r.1.2 r.2.1, r.1.1.map (enc.res o),
        r.2.2.map fun ev => enc.ev ev.1 ev.2), u) := by
  simp only [Pkg.den, hi, Pkg.callProg, hs, ite_true]
  rw [OracleAdv.run_bind]
  have h := Body.run_lower_of_detRun ρ orc ι b _ r u hr
  refine (congrArg (fun p => PMF.bind p _) h).trans ?_
  rw [PMF.pure_bind, OracleAdv.run_ret]

/-! ## The keyed game of a game -/

section Keyed

variable (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)

/-- The body of a call `a` of the game of `G` from the state `s`, as a distribution of the next
state, the end of the call and its events. -/
noncomputable def Pkg.gameBody (s : DenSt S × Unit) (a : CvCall I) :
    PMF ((DenSt S × Unit) × CvRet (I.Res a.1) × List I.Ev) :=
  (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body s.1 a.1 a.2.1 a.2.2) s.2).map
    fun x => ((x.1.1, x.2), x.1.2)

/-- The oracle of the game of `G` with the draws of the first activation fixed to the key `k`:
a step of the system of the game, whose body runs from the state with the initial draws fixed
to `k`. -/
noncomputable def Pkg.keyedOracle (k : List (Val S)) (c : CvConf (G.game ρ enc))
    (a : CvCall I) : PMF (CvOut I × CvConf (G.game ρ enc)) :=
  if (G.game ρ enc).blocked c a then PMF.pure ((none, []), c)
  else (G.gameBody ρ enc (c.st.1.fixKey G.init k, c.st.2) a).map fun r =>
    (((G.game ρ enc).ans c a r).2, ((G.game ρ enc).ans c a r).1)

/-- The keyed system of a game: with the key it steps as the forwarding protocol over the oracle
`Pkg.keyedOracle` with that key; without it as the system of the game. A call reads the key when
it is answered and the initial draws have not run. -/
noncomputable def Pkg.keyedOf :
    KeyedSys (List (Val S)) (Unit × CvConf (G.game ρ enc)) (CvCall I) (CvOut I) where
  init := ((), (G.game ρ enc).sys.init)
  step k := OProt.oracle.plugStep (G.keyedOracle ρ enc k)
  step₀ t a := SPComp.map (fun p => (((), p.1), p.2)) ((G.game ρ enc).sys.step t.2 a)
  uses t a := !(G.game ρ enc).blocked t.2 a && !t.2.st.1.started

/-- A configuration of the game of `G` with the initial draws fixed to `k`. -/
def Pkg.confFix (k : List (Val S)) (c : CvConf (G.game ρ enc)) : CvConf (G.game ρ enc) :=
  { c with st := (c.st.1.fixKey G.init k, c.st.2) }

/-- An answered call is available. -/
theorem Pkg.avail_of_unblocked {c : CvConf (G.game ρ enc)} {a : CvCall I}
    (hb : (G.game ρ enc).blocked c a = false) :
    (G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true := by
  simp [CvGame.blocked, Pkg.den] at hb
  grind

/-- Fixing the initial draws keeps the refused calls. -/
@[simp] theorem Pkg.blocked_confFix (k : List (Val S)) (c : CvConf (G.game ρ enc))
    (a : CvCall I) :
    (G.game ρ enc).blocked (G.confFix ρ enc k c) a = (G.game ρ enc).blocked c a := by
  have hm : ∀ av o ĩ vs, G.guardOk ρ (c.st.1.fixKey G.init k).mem av o ĩ vs =
      G.guardOk ρ c.st.1.mem av o ĩ vs := by
    intro av o ĩ vs
    unfold DenSt.fixKey
    cases hs : c.st.1.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact G.guardOk_write_init ρ _ [] _ (fun b hb => by
        unfold keyBinds at hb
        exact (List.of_mem_zip hb).1) av o ĩ vs
    · simp only [↓reduceIte]
  simp [CvGame.blocked, Pkg.confFix, Pkg.den, hm]

/-- A step of the game at an answered call, as the lift of its body. -/
theorem Pkg.game_step_unblocked (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (hb : (G.game ρ enc).blocked c a = false) :
    (G.game ρ enc).sys.step c a =
      liftPMF ((G.gameBody ρ enc c.st a).map ((G.game ρ enc).ans c a)) :=
  pGame_step_unblocked c a hb

/-- The body of an available call ends in a state whose initial draws have run. -/
theorem Pkg.gameBody_map_fixKey (k : List (Val S)) (s : DenSt S × Unit) (a : CvCall I)
    (hav : (G.inst? ρ s.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true) :
    (G.gameBody ρ enc s a).map (fun r => ((r.1.1.fixKey G.init k, r.1.2), r.2)) =
      G.gameBody ρ enc s a := by
  have hD : PMF.map (fun y => ((y.1.1.fixKey G.init k, y.1.2), y.2))
      (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body s.1 a.1 a.2.1 a.2.2) s.2) =
      OracleAdv.run (noOracle Unit) ((G.den ρ enc).body s.1 a.1 a.2.1 a.2.2) s.2 :=
    G.run_body_map_fixKey ρ enc (noOracle Unit) k s.1 a.1 a.2.1 a.2.2 s.2 hav
  unfold Pkg.gameBody
  refine (PMF.map_comp _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (PMF.map _) hD)
  erw [PMF.map_comp]
  rfl

/-- **The first call as a draw of the key.** The body of an available call from a state whose
initial draws have not run is the average over the key of the body from the state with the
initial draws fixed to the key. -/
theorem Pkg.gameBody_eq_bind (s : DenSt S × Unit) (a : CvCall I) (hs : s.1.started = false)
    (hav : (G.inst? ρ s.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true) :
    G.gameBody ρ enc s a =
      (initDist G.init).bind fun k => G.gameBody ρ enc (s.1.fixKey G.init k, s.2) a := by
  unfold Pkg.gameBody
  exact (congrArg (PMF.map _)
    (G.run_body_eq_bind ρ enc (noOracle Unit) s.1 a.1 a.2.1 a.2.2 s.2 hs hav)).trans
    (PMF.map_bind _ _ _)

/-- The forwarding protocol over a stateful oracle steps as the lift of the oracle. -/
theorem oracle_plugStep {Q A σ : Type} (orc : σ → Q → PMF (A × σ)) (s : σ) (q : Q) :
    OProt.oracle.plugStep orc ((), s) q = liftPMF ((orc s q).map fun r => (((), r.2), r.1)) := by
  simp only [OProt.plugStep, OProt.oracle, OracleAdv.run_query, OracleAdv.run_ret,
    sampleFrom_ofPMF_eq_liftPMF, liftPMF_bind_pure, PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

/-- A step of the keyed system with the key `k`, with its state read with the initial draws fixed
to `k`, is the step of the game from the configuration with the initial draws fixed to `k`. -/
theorem Pkg.keyedOf_step_map (k : List (Val S)) (c : CvConf (G.game ρ enc)) (a : CvCall I) :
    SPComp.map (fun p => (G.confFix ρ enc k p.1.2, p.2)) ((G.keyedOf ρ enc).step k ((), c) a) =
      (G.game ρ enc).sys.step (G.confFix ρ enc k c) a := by
  change SPComp.map _ (OProt.oracle.plugStep (G.keyedOracle ρ enc k) ((), c) a) = _
  rw [oracle_plugStep, map_liftPMF]
  by_cases hb : (G.game ρ enc).blocked c a = true
  · rw [sys_step_blocked _ _ a (by rwa [G.blocked_confFix]), liftPMF_pure]
    simp only [Pkg.keyedOracle, hb, ite_true, PMF.pure_map]
  · have hb' : (G.game ρ enc).blocked c a = false := by simpa using hb
    have hav : (G.inst? ρ (c.st.1.fixKey G.init k).avail a.1 (enc.idx a.1 a.2.1)).isSome =
        true :=
      (congrArg (fun av => (G.inst? ρ av a.1 (enc.idx a.1 a.2.1)).isSome)
        (DenSt.fixKey_avail G.init k c.st.1)).trans (G.avail_of_unblocked ρ enc hb')
    rw [G.game_step_unblocked ρ enc _ a (by rw [G.blocked_confFix]; exact hb')]
    simp only [Pkg.keyedOracle, hb', Bool.false_eq_true, ite_false, PMF.map_comp]
    refine Eq.trans ?_ (congrArg (fun p => liftPMF (PMF.map _ p))
      (G.gameBody_map_fixKey ρ enc k (c.st.1.fixKey G.init k, c.st.2) a hav))
    unfold Pkg.gameBody
    repeat erw [PMF.map_comp]
    rfl

/-- The calls that do not read the key step without it. -/
theorem Pkg.keyedOf_step_of_not_uses (k : List (Val S)) (t : Unit × CvConf (G.game ρ enc))
    (a : CvCall I) (hu : (G.keyedOf ρ enc).uses t a = false) :
    (G.keyedOf ρ enc).step k t a = (G.keyedOf ρ enc).step₀ t a := by
  rcases t with ⟨⟨⟩, c⟩
  change OProt.oracle.plugStep (G.keyedOracle ρ enc k) ((), c) a =
    SPComp.map (fun p => (((), p.1), p.2)) ((G.game ρ enc).sys.step c a)
  rw [oracle_plugStep]
  by_cases hb : (G.game ρ enc).blocked c a = true
  · rw [sys_step_blocked _ _ a hb, liftPMF_pure]
    simp only [Pkg.keyedOracle, hb, ite_true, PMF.pure_map, map_liftPMF]
  · have hb' : (G.game ρ enc).blocked c a = false := by simpa using hb
    have hs : c.st.1.started = true := by simpa [Pkg.keyedOf, hb'] using hu
    have hf : DenSt.fixKey G.init k c.st.1 = c.st.1 := ite_eq_left hs
    rw [G.game_step_unblocked ρ enc c a hb', map_liftPMF]
    simp only [Pkg.keyedOracle, hb', Bool.false_eq_true, ite_false]
    erw [hf]
    unfold Pkg.gameBody
    repeat erw [PMF.map_comp]
    rfl

/-- **The lazily keyed system realizes the game.** The system that draws the key from
`initDist` at the first call that runs the initial draws realizes the game at distance 0. -/
theorem Pkg.realizes_lazy_game :
    Realizes ((G.keyedOf ρ enc).lazy (initDist G.init)) (G.game ρ enc).sys fun _ _ => 0 := by
  refine realizes_zero_of_stepMap _ _
    (fun t => t.1.elim t.2.2 fun k => G.confFix ρ enc k t.2.2) rfl ?_
  rintro ⟨_ | k, ⟨⟩, c⟩ a
  · cases hu : (G.keyedOf ρ enc).uses ((), c) a
    · rw [KeyedSys.lazy_step_none_of_not_uses _ _ hu]
      simp only [Pkg.keyedOf, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, Option.elim]
      exact SPComp.bind_pure _
    · have hb : (G.game ρ enc).blocked c a = false ∧ c.st.1.started = false := by
        simpa [Pkg.keyedOf] using hu
      have hF := fun k => G.keyedOf_step_map ρ enc k c a
      rw [KeyedSys.lazy_step_none_of_uses _ _ hu]
      simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, Option.elim] at hF ⊢
      simp only [hF]
      rw [sampleFrom_ofPMF_eq_liftPMF, G.game_step_unblocked ρ enc c a hb.1,
        G.gameBody_eq_bind ρ enc _ a hb.2 (G.avail_of_unblocked ρ enc hb.1)]
      erw [PMF.map_bind, ← liftPMF_bind_liftPMF]
      congr 1
      funext k
      rw [G.game_step_unblocked ρ enc _ a (by rw [G.blocked_confFix]; exact hb.1)]
      rfl
  · have hF := G.keyedOf_step_map ρ enc k c a
    simp only [KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind, Option.elim] at hF ⊢
    exact hF

end Keyed

end CatCrypt.GameLang

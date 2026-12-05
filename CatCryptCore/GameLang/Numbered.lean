/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link
public import CatCryptCore.GameLang.EarlyTyped
public import CatCryptCore.Crypto.UCOracleGamePotential

/-!
# Replication of packages by a numbering protocol, and the call bound of a context

A CryptoVerif instance answers once. A package `L` exporting the slot interface
`slotIface S Op q`, whose oracle `o` has the replication indices `Fin (q o)`, is used as an oracle
answering every call of `o` by the numbering protocol `OProt.number q dflt`: it keeps one counter
per operation, sends the `n`-th call of `o` to the instance `n` while `n < q o`, and answers
`dflt` without a query afterwards. The replicated package `!_q L` is the keyed game of `L` seen
through the numbering (`Pkg.repl`); `q` is a grade read off the adversary's query bound.

The cut `OracleAdv.cap q slot d B` answers `d` without a query once the slot of a query has had
`q` queries; the numbering does the same, so the reduction through the numbering does not see the
cut (`OProt.simRed_number_cap`), and an adversary within `q` is its own cut
(`OracleAdv.cap_eq_of_isSlotBound`). Every query of the reduction through the numbering is at a
fresh index (`OProt.number_fresh`).

The call bound `Pkg.callBound ρ enc C op` of a context `C` sums, over the exported instances,
the calls of the imported operation `op` of the bodies that an instance can run; each instance
answers once, so every reduction against the protocol of the context asks at most that many
queries of `op` (`Pkg.isSlotBound_reduction`), whatever the number of activations. The proof
is the potential form of `OProt.isQueryBound_reduce`, `OProt.isQueryBoundBy_reduce_pot`
(`CatCryptCore.Crypto.UCOracleGamePotential`), at the potential "calls of the unused instances"
(`Pkg.callPot`).

## Main results

* `OracleAdv.IsSlotBound`, `OracleAdv.cap`, `OracleAdv.cap_eq_of_isSlotBound`,
  `OracleAdv.cap_eq_of_isQueryBound` — query bounds per slot and the cut at a bound.
* `OProt.mapQA`, `OProt.reduction_mapQA` — a protocol with its queries and answers renamed.
* `slotIface`, `slotEnc`, `slotImp`, `OProt.number`, `Pkg.repl` — the slot interface, the
  numbering protocol and replication.
* `OProt.simRed_number_cap`, `OProt.number_fresh` — the numbering ignores the cut and numbers
  the calls of each slot by fresh indices.
* `Body.callsOf`, `Pkg.callBound`, `Pkg.isSlotBound_reduction`, `Pkg.callBound_par` — the call
  bound of a context and its addition over parallel contexts.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace OracleAdv

variable {Q A σ α β : Type} [DecidableEq σ]

/-! ## Query bounds per slot and the cut -/

/-- `IsSlotBound slot q B`: on every path of `B`, at most `q s` queries have the slot `s`. -/
def IsSlotBound (slot : Q → σ) (q : σ → ℕ) (B : OracleAdv Q A α) : Prop :=
  ∀ s, B.IsQueryBoundBy (fun d => if slot d = s then 1 else 0) (q s)

/-- **The cut at a bound per slot.** The adversary `B` with every query beyond the budget of its
slot answered `d` without a query; `q` is the remaining budget of each slot. -/
def cap (q : σ → ℕ) (slot : Q → σ) (d : A) : OracleAdv Q A α → OracleAdv Q A α
  | ret a => ret a
  | rand p k => rand p fun b => cap q slot d (k b)
  | query x k =>
    if 0 < q (slot x) then
      query x fun a => cap (Function.update q (slot x) (q (slot x) - 1)) slot d (k a)
    else cap q slot d (k d)

/-- **An adversary within the bound is its own cut.** -/
theorem cap_eq_of_isSlotBound {slot : Q → σ} {q : σ → ℕ} (d : A) {B : OracleAdv Q A α}
    (h : B.IsSlotBound slot q) : B.cap q slot d = B := by
  induction B generalizing q with
  | ret a => rfl
  | rand p k ih => simp only [cap, fun b => ih b fun s => h s b]
  | query x k ih =>
    have h1 := (h (slot x)).1
    simp only [↓reduceIte] at h1
    simp only [cap, show 0 < q (slot x) by omega, ↓reduceIte]
    congr 1
    funext a
    refine ih a fun s => ?_
    have h2 := (h s).2 a
    by_cases hs : slot x = s
    · subst hs
      simpa using h2
    · simpa [hs, Function.update_of_ne (Ne.symm hs)] using h2

/-- A query bound `n` is a bound per slot at every budget of at least `n`. -/
theorem isSlotBound_of_isQueryBound {slot : Q → σ} {q : σ → ℕ} {B : OracleAdv Q A α} {n : ℕ}
    (h : B.IsQueryBound n) (hn : ∀ s, n ≤ q s) : B.IsSlotBound slot q := fun s =>
  (isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) h).mono (hn s)

/-- **An adversary with at most `n` queries is its own cut** at every budget of at least `n`. -/
theorem cap_eq_of_isQueryBound {slot : Q → σ} {q : σ → ℕ} (d : A) {B : OracleAdv Q A α}
    {n : ℕ} (h : B.IsQueryBound n) (hn : ∀ s, n ≤ q s) : B.cap q slot d = B :=
  cap_eq_of_isSlotBound d (isSlotBound_of_isQueryBound h hn)

/-! ## Numbered queries -/

/-- `IsNumbered slot idx cnt B`: every query `x` of `B` has the index `idx x` equal to the number
of earlier queries of its slot, counted from `cnt`. Two queries of one slot on a path have
distinct indices, and every index of a slot is below the count it reaches. -/
def IsNumbered (slot : Q → σ) (idx : Q → ℕ) : (σ → ℕ) → OracleAdv Q A α → Prop
  | _, ret _ => True
  | cnt, rand _ k => ∀ b, IsNumbered slot idx cnt (k b)
  | cnt, query x k => idx x = cnt (slot x) ∧
      ∀ a, IsNumbered slot idx (Function.update cnt (slot x) (cnt (slot x) + 1)) (k a)

/-- A numbered adversary followed by a return is numbered. -/
theorem isNumbered_bind_ret {slot : Q → σ} {idx : Q → ℕ} {cnt : σ → ℕ} {B : OracleAdv Q A α}
    (h : B.IsNumbered slot idx cnt) (g : α → β) :
    (B.bind fun a => ret (g a)).IsNumbered slot idx cnt := by
  induction B generalizing cnt with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b (h b)
  | query x k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩

end OracleAdv

/-! ## Renaming the queries and answers of a protocol -/

namespace UCTransparent.OProt

open CatCrypt.Core CatCrypt.Prob

variable {τ E O Q A Q' A' ζ : Type}

/-- The protocol `P` with every query `x` asked as `f x` and every answer decoded by `g`. -/
def mapQA (f : Q → Q') (g : A' → A) (P : OProt τ E O Q A) : OProt τ E O Q' A' where
  init := P.init
  step t e := (P.step t e).subst fun x => .query (f x) fun a => .ret (g a)

/-- `reduce` of the renamed protocol is the renaming of `reduce`. -/
theorem reduce_mapQA (f : Q → Q') (g : A' → A) (P : OProt τ E O Q A) (Z : Strat ζ E O)
    (dist : ζ → SPComp Bool) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (h : CatCrypt.Core.Heap),
      (P.mapQA f g).reduce Z dist n z t h =
        (P.reduce Z dist n z t h).subst fun x => .query (f x) fun a => .ret (g a) := by
  intro n
  induction n with
  | zero =>
    intro z t h
    simp only [reduce, OracleAdv.subst_rand]
    congr 1
    funext o
    rcases o with _ | ⟨b, _⟩ <;> rfl
  | succ n ih =>
    intro z t h
    simp only [reduce, OracleAdv.subst_rand]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [mapQA, OracleAdv.subst_bind, OracleAdv.subst_rand]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact ih z₂ p.1 h₂

/-- **The reduction of a renamed protocol** is the reduction with every query renamed and every
answer decoded. -/
theorem reduction_mapQA (f : Q → Q') (g : A' → A) (P : OProt τ E O Q A)
    (Z : UCConcrete.Env (Strat ζ E O) ζ) :
    (P.mapQA f g).reduction Z =
      (P.reduction Z).subst fun x => .query (f x) fun a => .ret (g a) :=
  reduce_mapQA f g P Z.input Z.dist _ _ _ _

end UCTransparent.OProt

end CatCrypt.Crypto

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## The slot interface and the numbering protocol -/

section Slot

variable (S : CvSig) (Op : Type) [DecidableEq Op]

/-- **The slot interface** at the grade `q`: one oracle per operation, with the replication
indices `Fin (q o)`, value lists as arguments and results, and events with their arguments. -/
abbrev slotIface (q : Op → ℕ) : CvIface where
  Orc := Op
  Idx o := Fin (q o)
  fin _ := inferInstance
  decOrc := inferInstance
  decIdx _ := inferInstance
  Arg _ := List (Val S)
  Res _ := List (Val S)
  Ev := S.EvName × List (Val S)
  decEv := inferInstance

/-- The encodings of the slot interface: the instance `j` at the index list `[j]`, the
arguments and results as they are, and the events with their arguments. -/
def slotEnc (q : Op → ℕ) : ExportEnc S (slotIface S Op q) where
  idx _ j := [j.val]
  arg _ x := x
  res _ vs := vs
  ev e vs := (e, vs)

/-- The import signature of the un-indexed slot interface: a query is an operation with its
argument values, an answer is a list of values. -/
def slotImp (argTy resTy : Op → List S.Ty) : ImpSig S where
  Op := Op
  argTy := argTy
  resTy := resTy
  Q := Op × List (Val S)
  A := List (Val S)
  query o xs := (o, xs)
  answer _ a := a

variable {S Op}

/-- The values of an output of the slot interface: the returned values of an answered call,
otherwise `dflt`. -/
def numDecode {q : Op → ℕ} (dflt : List (Val S)) : CvOut (slotIface S Op q) → List (Val S)
  | (some ⟨_, .ret r⟩, _) => r
  | _ => dflt

/-- **The numbering protocol.** The state counts the calls of each operation. The event `(o, x)`
at the count `n` of `o` is the call of the instance `n` of `o` on `x` while `n < q o`, whose
answer is decoded by `numDecode` and which increments the count; beyond, it is answered `dflt`
without a query. -/
def _root_.CatCrypt.Crypto.UCTransparent.OProt.number (q : Op → ℕ) (dflt : List (Val S)) :
    OProt (Op → ℕ) (Op × List (Val S)) (List (Val S)) (CvCall (slotIface S Op q))
      (CvOut (slotIface S Op q)) where
  init _ := 0
  step cnt e :=
    if h : cnt e.1 < q e.1 then
      .query ⟨e.1, ⟨cnt e.1, h⟩, e.2⟩ fun out =>
        .ret (Function.update cnt e.1 (cnt e.1 + 1), numDecode dflt out)
    else .ret (cnt, dflt)

/-- **Replication** `!_q L`: the keyed game of the package `L` over the slot interface, seen
through the numbering protocol. -/
noncomputable abbrev Pkg.repl {q : Op → ℕ} (ρ : ParamVal) (dflt : List (Val S))
    (L : Game S (slotIface S Op q)) : KeyedGame (Op × List (Val S)) (List (Val S)) :=
  (L.keyedGame ρ (slotEnc S Op q)).over (OProt.number q dflt)

/-- A call beyond the grade of its slot is answered `dflt` without a query, and leaves the counts
and the configuration of the package. -/
theorem Pkg.repl_oracle_of_le {q : Op → ℕ} (ρ : ParamVal) (dflt : List (Val S))
    (L : Game S (slotIface S Op q)) (k : (L.repl ρ dflt).Key)
    (s : (L.repl ρ dflt).State) (e : Op × List (Val S)) (h : q e.1 ≤ s.1 e.1) :
    (L.repl ρ dflt).oracle k s e = PMF.pure (dflt, s) := by
  simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number,
    show ¬ s.1 e.1 < q e.1 by omega, ↓reduceDIte, OracleAdv.bind_ret, OracleAdv.run_ret,
    PMF.pure_map]
  rfl

/-- The simulator of the numbering on a query: the step of the numbering with the result and
the state swapped. -/
theorem simulate_number_query {α : Type} (q : Op → ℕ) (dflt : List (Val S)) (cnt : Op → ℕ)
    (e : Op × List (Val S)) (k : List (Val S) → OracleAdv (Op × List (Val S)) (List (Val S)) α) :
    OracleAdv.simulate (OProt.number q dflt).impl (.query e k) cnt =
      if h : cnt e.1 < q e.1 then
        .query ⟨e.1, ⟨cnt e.1, h⟩, e.2⟩ fun out =>
          OracleAdv.simulate (OProt.number q dflt).impl (k (numDecode dflt out))
            (Function.update cnt e.1 (cnt e.1 + 1))
      else OracleAdv.simulate (OProt.number q dflt).impl (k dflt) cnt := by
  simp only [OracleAdv.simulate, OProt.impl, OProt.number]
  split <;> rfl

/-- The simulation by the numbering of the cut of `B`, at the budget `q - cnt`, is the simulation
of `B` from the counts `cnt`. -/
theorem simulate_number_cap {α : Type} (q : Op → ℕ) (dflt : List (Val S))
    (B : OracleAdv (Op × List (Val S)) (List (Val S)) α) :
    ∀ (cnt r : Op → ℕ), (∀ o, r o = q o - cnt o) →
      OracleAdv.simulate (OProt.number q dflt).impl (B.cap r Prod.fst dflt) cnt =
        OracleAdv.simulate (OProt.number q dflt).impl B cnt := by
  induction B with
  | ret a => intro cnt r _; rfl
  | rand p k ih =>
    intro cnt r hr
    simp only [OracleAdv.cap, OracleAdv.simulate, ih _ cnt r hr]
  | query e k ih =>
    intro cnt r hr
    rw [simulate_number_query]
    by_cases h : cnt e.1 < q e.1
    · have hpos : 0 < r e.1 := by rw [hr]; omega
      simp only [OracleAdv.cap, hpos, ↓reduceIte, simulate_number_query, h, ↓reduceDIte]
      congr 1
      funext out
      refine ih _ _ _ fun o => ?_
      by_cases ho : o = e.1
      · subst ho
        simp only [Function.update_self, hr]
        omega
      · simp only [Function.update_of_ne ho, hr]
    · have hz : ¬ 0 < r e.1 := by rw [hr]; omega
      simp only [OracleAdv.cap, hz, ↓reduceIte, h, ↓reduceDIte]
      exact ih _ cnt r hr

/-- **The numbering ignores the cut.** The reduction through the numbering of the cut of `B` at
`q` is the reduction of `B`: beyond `q` both answer `dflt` without a query. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.OProt.simRed_number_cap (q : Op → ℕ)
    (dflt : List (Val S)) (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) :
    (OProt.number q dflt).simRed (B.cap q Prod.fst dflt) = (OProt.number q dflt).simRed B := by
  simp only [OProt.simRed]
  rw [simulate_number_cap q dflt B _ q fun o => by simp [OProt.number]]

/-- **Fresh indices.** Every query of the simulation of `B` by the numbering from the counts
`cnt` is at the index equal to the number of earlier calls of its operation, counted from
`cnt`, and below the grade: two calls of one slot never reach the same instance. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.OProt.number_fresh {α : Type} (q : Op → ℕ)
    (dflt : List (Val S)) (B : OracleAdv (Op × List (Val S)) (List (Val S)) α) :
    ∀ cnt : Op → ℕ, (OracleAdv.simulate (OProt.number q dflt).impl B cnt).IsNumbered
      (fun c => c.1) (fun c => c.2.1.val) cnt := by
  induction B with
  | ret a => intro cnt; trivial
  | rand p k ih => intro cnt; exact fun b => ih b cnt
  | query e k ih =>
    intro cnt
    rw [simulate_number_query]
    split
    · exact ⟨rfl, fun out => ih _ _⟩
    · exact ih _ cnt

/-- **Fresh indices of the reduction through the numbering**: its calls of each slot are at the
indices `0, 1, 2, …` in order. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.OProt.number_fresh_simRed (q : Op → ℕ)
    (dflt : List (Val S)) (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) :
    ((OProt.number q dflt).simRed B).IsNumbered (fun c => c.1) (fun c => c.2.1.val)
      fun _ => 0 :=
  OracleAdv.isNumbered_bind_ret (OProt.number_fresh q dflt B _) _

/-- **A package exporting through the numbering.** An event `e` of the package `P` exported
through the numbering, while the count of its operation is below the grade, is the call of the
instance numbered by that count, with the count incremented and the output decoded. -/
theorem Pkg.exportProt_number_step {q : Op → ℕ} {Imp₂ : ImpSig S} (ρ : ParamVal)
    (argTy resTy : Op → List S.Ty) (dflt : List (Val S)) (P : Pkg S Imp₂ (slotIface S Op q))
    (cnt : Op → ℕ) (c : CvConf (P.den ρ (slotEnc S Op q)).skel) (e : Op × List (Val S))
    (h : cnt e.1 < q e.1) :
    (P.exportProt (Imp := slotImp S Op argTy resTy) ρ (slotEnc S Op q)
        (OProt.number q dflt)).step (cnt, c) e =
      ((P.den ρ (slotEnc S Op q)).prot.step c ⟨e.1, ⟨cnt e.1, h⟩, e.2⟩).bind fun p =>
        .ret ((Function.update cnt e.1 (cnt e.1 + 1), p.1), numDecode dflt p.2) := by
  simp only [Pkg.exportProt, OProt.link, OProt.number, h, ↓reduceDIte, OracleAdv.simulate,
    OProt.impl, OracleAdv.bind_assoc, OracleAdv.bind_ret]
  rfl

end Slot

/-! ## The call bound of a context -/

section CallBound

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

mutual

/-- The calls of the imported operation `op` of a body on its worst path: a branching takes the
maximum of its branches, and a call of `op` counts one. -/
def Body.callsOf (op : Imp.Op) : Body S Imp → ℕ
  | .ret _ _ => 0
  | .yield => 0
  | .abort _ => 0
  | .sample _ _ k => Body.callsOf op k
  | .assign _ _ k => Body.callsOf op k
  | .letPat _ _ k₁ k₂ => max (Body.callsOf op k₁) (Body.callsOf op k₂)
  | .setCell _ _ k => Body.callsOf op k
  | .ite _ k₁ k₂ => max (Body.callsOf op k₁) (Body.callsOf op k₂)
  | .find bs k => max (Branches.callsOf op bs) (Body.callsOf op k)
  | .event _ _ k => Body.callsOf op k
  | .insert _ _ k => Body.callsOf op k
  | .get _ _ _ k₁ k₂ => max (Body.callsOf op k₁) (Body.callsOf op k₂)
  | .call _ q _ k => (if q = op then 1 else 0) + Body.callsOf op k
  | .hybrid _ _ k₁ k₀ => max (Body.callsOf op k₁) (Body.callsOf op k₀)

/-- The calls of the imported operation `op` of the branches of a `find`: their maximum. -/
def Branches.callsOf (op : Imp.Op) : Branches S Imp → ℕ
  | .nil => 0
  | .cons _ _ _ k rest => max (Body.callsOf op k) (Branches.callsOf op rest)

end

/-- The calls of `op` of the instance of the oracle `o` at the remaining replication indices `r`
of an oracle set: the calls of the bodies of the declarations of `o` that the indices reach,
summed over the branches of a parallel composition. -/
def OSet.callsAt (ρ : ParamVal) (op : Imp.Op) : OSet S Imp I → I.Orc → List ℕ → ℕ
  | .nil, _, _ => 0
  | .par Q₁ Q₂, o, r => OSet.callsAt ρ op Q₁ o r + OSet.callsAt ρ op Q₂ o r
  | .repl _ n Q, o, v :: r => if v < ρ n then OSet.callsAt ρ op Q o r else 0
  | .repl .., _, [] => 0
  | .decl o' _ b _, o, r => if o' = o ∧ r = [] then b.callsOf op else 0

/-- The calls of `op` of the instance of the oracle `o` at the replication indices `ĩ` of a
package: the calls of every oracle set of the package, the initial one and those of the sites,
at every split of `ĩ` into the indices of a return and the remaining indices. -/
def Pkg.instCalls (ρ : ParamVal) (P : Pkg S Imp I) (op : Imp.Op) (o : I.Orc) (ĩ : List ℕ) : ℕ :=
  ((P.oracles :: P.sites.map Prod.snd).map fun Q =>
    (ĩ.inits.map fun pre => Q.callsAt ρ op o (ĩ.drop pre.length)).sum).sum

/-- **The call bound of a context**: the calls of the imported operation `op` summed over the
exported instances. Each instance answers once, so it bounds the calls of `op` of a whole run
(`Pkg.isSlotBound_reduction`). -/
def Pkg.callBound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] (P : Pkg S Imp I)
    (op : Imp.Op) : ℕ :=
  ∑ x : (o : I.Orc) × I.Idx o, P.instCalls ρ op x.1 (enc.idx x.1 x.2)

/-- Two packages over one interface in parallel: the draws, cells and sites of both, and the
parallel composition of their initial oracle sets. -/
def Pkg.par (P₁ P₂ : Pkg S Imp I) : Pkg S Imp I where
  init := P₁.init ++ P₂.init
  cells := P₁.cells ++ P₂.cells
  oracles := .par P₁.oracles P₂.oracles
  sites := P₁.sites ++ P₂.sites

/-- **Contraction**: the call bound of two contexts in parallel is the sum of their call
bounds. -/
theorem Pkg.callBound_par (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (P₁ P₂ : Pkg S Imp I) (op : Imp.Op) :
    (P₁.par P₂).callBound ρ enc op = P₁.callBound ρ enc op + P₂.callBound ρ enc op := by
  simp only [Pkg.callBound, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pkg.instCalls, Pkg.par, OSet.callsAt, List.map_cons, List.map_append,
    List.sum_cons, List.sum_append, List.sum_map_add]
  omega

/-- The body of an instance of an oracle set has at most the calls that `OSet.callsAt` counts. -/
theorem OSet.callsOf_le_callsAt (ρ : ParamVal) (op : Imp.Op) (Q : OSet S Imp I) :
    ∀ (ι : IdxEnv) (o : I.Orc) (r : List ℕ) (x : IdxEnv × List (Var × S.Ty) × Body S Imp),
      Q.inst? ρ ι o r = some x → x.2.2.callsOf op ≤ Q.callsAt ρ op o r := by
  induction Q with
  | nil => intro ι o r x h; simp [OSet.inst?] at h
  | par Q₁ Q₂ ih₁ ih₂ =>
    intro ι o r x h
    simp only [OSet.inst?, Option.or_eq_some_iff] at h
    simp only [OSet.callsAt]
    rcases h with h | ⟨_, h⟩
    · exact (ih₁ ι o r x h).trans (Nat.le_add_right _ _)
    · exact (ih₂ ι o r x h).trans (Nat.le_add_left _ _)
  | repl i n Q ih =>
    intro ι o r x h
    cases r with
    | nil => simp [OSet.inst?] at h
    | cons v r =>
      simp only [OSet.inst?] at h
      simp only [OSet.callsAt]
      split at h
      · simp only [*, ↓reduceIte]
        exact ih _ o r x h
      · simp at h
  | decl o' xs b g =>
    intro ι o r x h
    simp only [OSet.inst?] at h
    simp only [OSet.callsAt]
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [*, and_self, ↓reduceIte, le_refl]
    · simp at h

/-- The body of the instance of a package at the indices `ĩ` has at most `Pkg.instCalls` calls
of `op`, whatever the availability. -/
theorem Pkg.callsOf_le_instCalls (ρ : ParamVal) (P : Pkg S Imp I) (op : Imp.Op) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) (x : IdxEnv × List (Var × S.Ty) × Body S Imp)
    (h : P.inst? ρ av o ĩ = some x) : x.2.2.callsOf op ≤ P.instCalls ρ op o ĩ := by
  unfold Pkg.inst? at h
  obtain ⟨sp, hmem, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι, -, Q, hQ, hx⟩ := hsp
  simp only [List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨s, -, pre, hpre, rfl⟩ := hmem
  have hQmem : Q ∈ P.oracles :: P.sites.map Prod.snd := by
    cases s with
    | none => simp_all [Pkg.oset?]
    | some s =>
      simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
      obtain ⟨e, he, rfl⟩ := hQ
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_find?_eq_some he))
  refine (OSet.callsOf_le_callsAt ρ op Q ι o _ x hx).trans ?_
  refine le_trans ?_ (List.le_sum_of_mem (List.mem_map_of_mem hQmem))
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun pre =>
    Q.callsAt ρ op o (ĩ.drop pre.length)) hpre)

variable (ρ : ParamVal) (slot : Imp.Q → Imp.Op) (op : Imp.Op)

/-- The draws of the first activation ask no query. -/
theorem isQueryBoundBy_run_initFold (l : List (Var × S.Ty)) (s : HSt S) :
    (Prog.run (memH ρ) (initFold (Imp := Imp) l (.pure ())) s).IsQueryBoundBy
      (fun d => if slot d = op then 1 else 0) 0 := by
  induction l generalizing s with
  | nil => trivial
  | cons xt l ih => exact fun v => ih _

mutual

/-- **Calls of a lowered body**: its run against the memory handler asks at most
`Body.callsOf op` queries of the operation `op`. -/
theorem Body.isQueryBoundBy_run_lower (hslot : ∀ o vs, slot (Imp.query o vs) = o)
    (ι : IdxEnv) : ∀ (b : Body S Imp) (s : HSt S),
      (Prog.run (memH ρ) (b.lower ρ ι) s).IsQueryBoundBy
        (fun d => if slot d = op then 1 else 0) (b.callsOf op)
  | .ret _ _, _ => trivial
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample _ _ k, _ => fun _ => Body.isQueryBoundBy_run_lower hslot ι k _
  | .assign _ _ k, _ => Body.isQueryBoundBy_run_lower hslot ι k _
  | .letPat p m k₁ k₂, s => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Body.callsOf]
    split
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₁ _).mono (le_max_left _ _)
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₂ _).mono (le_max_right _ _)
  | .setCell _ _ k, _ => Body.isQueryBoundBy_run_lower hslot ι k _
  | .ite c k₁ k₂, s => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Body.callsOf]
    split
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₁ _).mono (le_max_left _ _)
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₂ _).mono (le_max_right _ _)
  | .find bs k, s => by
    intro r
    simp only [Body.callsOf]
    rcases r with _ | jv
    · exact (Body.isQueryBoundBy_run_lower hslot ι k _).mono (le_max_right _ _)
    · exact (Branches.isQueryBoundBy_run_lowerAt hslot ι bs jv.1 _).mono (le_max_left _ _)
  | .event _ _ k, _ => Body.isQueryBoundBy_run_lower hslot ι k _
  | .insert _ _ k, _ => Body.isQueryBoundBy_run_lower hslot ι k _
  | .get t ps c k₁ k₂, s => by
    intro r
    simp only [Body.callsOf]
    rcases r with _ | bs
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₂ _).mono (le_max_right _ _)
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₁ _).mono (le_max_left _ _)
  | .call xs q ms k, s => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Body.callsOf]
    refine ⟨by simp only [hslot]; split <;> omega, fun a => ?_⟩
    simp only [hslot, Nat.add_sub_cancel_left]
    exact Body.isQueryBoundBy_run_lower hslot ι k _
  | .hybrid i n k₁ k₀, s => by
    simp only [Body.lower, Body.callsOf]
    split
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₁ _).mono (le_max_left _ _)
    · exact (Body.isQueryBoundBy_run_lower hslot ι k₀ _).mono (le_max_right _ _)

/-- Calls of a lowered branch of a `find`: at most `Branches.callsOf op`. -/
theorem Branches.isQueryBoundBy_run_lowerAt (hslot : ∀ o vs, slot (Imp.query o vs) = o)
    (ι : IdxEnv) : ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S),
      (Prog.run (memH ρ) (bs.lowerAt ρ ι j) s).IsQueryBoundBy
        (fun d => if slot d = op then 1 else 0) (bs.callsOf op)
  | .nil, _, _ => trivial
  | .cons _ _ _ k _, 0, _ =>
    (Body.isQueryBoundBy_run_lower hslot ι k _).mono (le_max_left _ _)
  | .cons _ _ _ _ rest, n + 1, _ =>
    (Branches.isQueryBoundBy_run_lowerAt hslot ι rest n _).mono (le_max_right _ _)

end

/-- The body of an exported instance of the denotation of a package asks at most
`Pkg.instCalls` queries of `op`. -/
theorem Pkg.isQueryBoundBy_den_body (enc : ExportEnc S I) (P : Pkg S Imp I)
    (hslot : ∀ o vs, slot (Imp.query o vs) = o) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (a : I.Arg o) :
    ((P.den ρ enc).body st o i a).IsQueryBoundBy (fun d => if slot d = op then 1 else 0)
      (P.instCalls ρ op o (enc.idx o i)) := by
  simp only [Pkg.den]
  split
  · trivial
  · rename_i ι xs b hinst
    have hb := Pkg.callsOf_le_instCalls ρ P op st.avail o _ _ hinst
    refine ((OracleAdv.isQueryBoundBy_bind (a := b.callsOf op) (b := 0) ?_
      fun _ => ?_).mono ?_)
    · simp only [Pkg.callProg, Prog.run_freeBind]
      have h := OracleAdv.isQueryBoundBy_bind (a := 0) (b := b.callsOf op)
        (A := Prog.run (memH ρ) (if st.started = true then .pure () else P.initProg) (st.mem, []))
        (f := fun r => Prog.run (memH ρ) (.liftBind (CvOp.write ι.vals
          ((xs.map Prod.fst).zip (enc.arg o a))) fun _ => b.lower ρ ι) r.2) ?_
        fun r => Body.isQueryBoundBy_run_lower ρ slot op hslot ι b _
      · simpa using h
      · split
        · trivial
        · exact isQueryBoundBy_run_initFold ρ slot op _ _
    · trivial
    · simpa using hb

/-- **The potential of a configuration**: the calls of `op` of the exported instances not yet
used. -/
def Pkg.callPot (enc : ExportEnc S I) [Fintype I.Orc] (P : Pkg S Imp I)
    (c : CvConf (P.den ρ enc).skel) : ℕ :=
  ∑ x : (o : I.Orc) × I.Idx o,
    if c.used x.1 x.2 then 0 else P.instCalls ρ op x.1 (enc.idx x.1 x.2)

/-- An answered call at an unused instance spends the calls of that instance from the
potential. -/
theorem Pkg.callPot_ans (enc : ExportEnc S I) [Fintype I.Orc] (P : Pkg S Imp I)
    (c : CvConf (P.den ρ enc).skel) (a : CvCall I) (hu : c.used a.1 a.2.1 = false)
    (r : DenSt S × CvRet (I.Res a.1) × List I.Ev) :
    P.callPot ρ op enc (((P.den ρ enc).skel.ans c a r).1) +
        P.instCalls ρ op a.1 (enc.idx a.1 a.2.1) = P.callPot ρ op enc c := by
  have hne : ∀ x : (o : I.Orc) × I.Idx o, x ≠ ⟨a.1, a.2.1⟩ →
      Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true) x.1 x.2 =
        c.used x.1 x.2 := by
    rintro ⟨o, j⟩ hx
    by_cases ho : o = a.1
    · subst ho
      have hj : j ≠ a.2.1 := fun h => hx (by rw [h])
      simp [Function.update_of_ne hj]
    · simp [Function.update_of_ne ho]
  simp only [Pkg.callPot, CvGame.ans, CvGame.next]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a.1, a.2.1⟩ : (o : I.Orc) × I.Idx o)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a.1, a.2.1⟩ : (o : I.Orc) × I.Idx o))]
  have hne' : ∀ x ∈ Finset.univ.erase (⟨a.1, a.2.1⟩ : (o : I.Orc) × I.Idx o),
      (if Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true) x.1 x.2 = true
        then 0 else P.instCalls ρ op x.1 (enc.idx x.1 x.2)) =
      (if c.used x.1 x.2 = true then 0 else P.instCalls ρ op x.1 (enc.idx x.1 x.2)) :=
    fun x hx => by simp only [hne x (Finset.ne_of_mem_erase hx)]
  erw [Finset.sum_congr rfl hne']
  simp only [Function.update_self, hu, Bool.false_eq_true, ↓reduceIte]
  omega

/-- A step of the protocol of the denotation of a package asks queries of `op` plus the
potential of the next configuration at most the potential of the configuration. -/
theorem Pkg.prot_step_callPot (enc : ExportEnc S I) [Fintype I.Orc] (P : Pkg S Imp I)
    (hslot : ∀ o vs, slot (Imp.query o vs) = o) (c : CvConf (P.den ρ enc).skel)
    (a : CvCall I) :
    ((P.den ρ enc).prot.step c a).IsQueryBoundByRet (fun d => if slot d = op then 1 else 0)
      (fun p => P.callPot ρ op enc p.1) (P.callPot ρ op enc c) := by
  simp only [CvCtx.prot]
  split
  · exact le_refl _
  · rename_i hb
    have hu : c.used a.1 a.2.1 = false := by
      simp only [CvGame.blocked, Bool.or_eq_true, not_or] at hb
      simpa using hb.1.1.2
    have hle := Pkg.callPot_ans ρ op enc P c a hu
    exact OracleAdv.isQueryBoundByRet_bind_ret
      (Pkg.isQueryBoundBy_den_body ρ slot op enc P hslot c.st a.1 a.2.1 a.2.2)
      (by
        have h := Finset.single_le_sum (f := fun x : (o : I.Orc) × I.Idx o =>
          if c.used x.1 x.2 then 0 else P.instCalls ρ op x.1 (enc.idx x.1 x.2))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨a.1, a.2.1⟩)
        simpa [hu, Pkg.callPot] using h) fun r => (hle r).le

/-- **The call bound bounds every run.** The reduction of every environment against the protocol
of the denotation of a context asks at most `C.callBound ρ enc op` queries of each imported
operation `op`, at every number of activations: each exported instance answers once. -/
theorem Pkg.isSlotBound_reduction (enc : ExportEnc S I) [Fintype I.Orc] (P : Pkg S Imp I)
    (hslot : ∀ o vs, slot (Imp.query o vs) = o) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    ((P.den ρ enc).prot.reduction Z).IsSlotBound slot (P.callBound ρ enc) := fun op => by
  have h := OProt.isQueryBoundBy_reduce_pot _ Z.input Z.dist _ (P.callPot ρ op enc)
    (fun c a => P.prot_step_callPot ρ slot op enc hslot c a) Z.input.rounds Z.input.init
    (P.den ρ enc).prot.init Z.heap
  have hinit : P.callPot ρ op enc (P.den ρ enc).prot.init = P.callBound ρ enc op := by
    simp [Pkg.callPot, Pkg.callBound, CvCtx.prot, CvGame.sys]
  rw [hinit] at h
  exact h

end CallBound

end CatCrypt.GameLang

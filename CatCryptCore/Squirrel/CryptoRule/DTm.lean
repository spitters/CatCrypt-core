/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Equiv

/-!
# Simulator terms of bi-deduction

The derivations of the bi-deduction judgment of Baelde, Koutsos and Sauvage (CCS 2024, Fig. 6)
over SquirrelLogic: a simulator term computes a message from the names it samples itself, the
input of the action instance, the outputs of earlier instances and the answers of oracle calls
to one side of a game equivalence. The same term is run against both sides; its value on a
side is the value of the term in which every call is replaced by the template of that side.

## Main results

* `DTm` — simulator terms, one constructor per rule: `name` (Name), `cst`, `bool`, `fn`,
  `hash`, `pair`, `fst`, `snd`, `eq` (function application), `input` (the input of the
  instance), `ite` (If-then-else), `call` (Oracle), `letv`/`slot` (Transitivity and
  Dup: a shared value and the reading of a shared value), `prev` (the output of an earlier
  instance, read in the history).
* `DTm.sim` — the oracle program of a term; `DTm.calls` — a bound on its oracle calls along
  every path (`DTm.isQueryBound_sim`).
* `DTm.val`, `DTm.post`, `DTm.Pre` — the value a term computes against a side, the game state
  after it and the precondition under which every call answers its template.
* `DTm.run_sim` — under `Pre`, running the program against the side's game returns `val` and
  moves the game to `post`.
* `DTm.proj`, `DTm.eval_proj` — the protocol term a term without `prev` denotes on a side,
  and its value.
* `DTm.SimNames`, `DTm.sim_set` — the term samples no name the side owns, so its program does
  not read the side's key.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-- Simulator terms: the derivations of bi-deduction over the query interface `I` and the
actions `A`. Each constructor is a rule of CCS 2024's Fig. 6. -/
inductive DTm (I : GameIface N F) (A : ActSig) where
  /-- Name: the simulator samples the name `s[i]`. -/
  | name (s : N.Sym) (i : N.Idx s)
  /-- A constant datum. -/
  | cst (d : F.D)
  /-- A Boolean constant. -/
  | bool (b : Bool)
  /-- The input of the action instance. -/
  | input
  /-- A function symbol applied to a term. -/
  | fn (f : F.Fn) (t : DTm I A)
  /-- The hash `h(t, k)`. -/
  | hash (h : F.Hs) (t k : DTm I A)
  /-- A pair. -/
  | pair (t u : DTm I A)
  /-- First projection. -/
  | fst (t : DTm I A)
  /-- Second projection. -/
  | snd (t : DTm I A)
  /-- The Boolean `t = u`. -/
  | eq (t u : DTm I A)
  /-- If-then-else on a computed Boolean. -/
  | ite (c t e : DTm I A)
  /-- Oracle: the call of `o` at the offset `ix` with the computed arguments `args`. -/
  | call (o : I.Orc) (ix : I.Ix o) (args : Fin (I.arity o) → DTm I A)
  /-- Transitivity: compute `d`, push its value on the slots and continue with `body`. -/
  | letv (d body : DTm I A)
  /-- Dup: the value in slot `n`, the `n`-th newest shared value. -/
  | slot (n : ℕ)
  /-- The output of the earlier instance `(a, i)`, read in the history. -/
  | prev (a : A.Act) (i : A.Ix a)

namespace DTm

/-! ## Sequencing the arguments of a call -/

/-- The programs `f 0, …, f (n - 1)` run in order, returning the family of their results. -/
def seqArgs {Q R M : Type} : (n : ℕ) → (Fin n → OracleAdv Q R M) → OracleAdv Q R (Fin n → M)
  | 0, _ => .ret Fin.elim0
  | n + 1, f => (f 0).bind fun m =>
      (seqArgs n fun j => f j.succ).bind fun ms => .ret (Fin.cons m ms)

/-- The state transformers `g 0, …, g (n - 1)` composed in order. -/
def postSeq {σ : Type} : (n : ℕ) → (Fin n → σ → σ) → σ → σ
  | 0, _, s => s
  | n + 1, g, s => postSeq n (fun j => g j.succ) (g 0 s)

/-- The preconditions `p j` hold in order: `p j` at the state reached by `g 0, …, g (j - 1)`. -/
def preSeq {σ : Type} : (n : ℕ) → (Fin n → σ → Prop) → (Fin n → σ → σ) → σ → Prop
  | 0, _, _, _ => True
  | n + 1, p, g, s => p 0 s ∧ preSeq n (fun j => p j.succ) (fun j => g j.succ) (g 0 s)

/-- Running the programs in order: if each `f j` returns `v j` and moves the state by `g j`
under `p j`, then `seqArgs n f` returns `v` and moves the state by `postSeq n g`. -/
theorem run_seqArgs {Q R M S : Type} (O : S → Q → PMF (R × S)) :
    ∀ (n : ℕ) (f : Fin n → OracleAdv Q R M) (v : Fin n → M) (g : Fin n → S → S)
      (p : Fin n → S → Prop),
      (∀ j s, p j s → OracleAdv.run O (f j) s = PMF.pure (v j, g j s)) →
      ∀ s, preSeq n p g s → OracleAdv.run O (seqArgs n f) s = PMF.pure (v, postSeq n g s)
  | 0, f, v, g, p, _, s, _ => by
    have hv : (Fin.elim0 : Fin 0 → M) = v := funext fun j => j.elim0
    simp [seqArgs, postSeq, hv]
  | n + 1, f, v, g, p, hf, s, hp => by
    have hv : (Fin.cons (v 0) (fun j => v j.succ) : Fin (n + 1) → M) = v := Fin.cons_self_tail v
    simp only [seqArgs, OracleAdv.run_bind, hf 0 s hp.1, PMF.pure_bind,
      run_seqArgs O n (fun j => f j.succ) (fun j => v j.succ) (fun j => g j.succ)
        (fun j => p j.succ) (fun j s h => hf j.succ s h) _ hp.2, OracleAdv.run_ret, postSeq, hv]

/-- The queries of `seqArgs` are at most the sum of the queries of the programs. -/
theorem isQueryBound_seqArgs {Q R M : Type} :
    ∀ (n : ℕ) (f : Fin n → OracleAdv Q R M) (c : Fin n → ℕ),
      (∀ j, (f j).IsQueryBound (c j)) → (seqArgs n f).IsQueryBound (∑ j, c j)
  | 0, _, _, _ => trivial
  | n + 1, f, c, hf => by
    have h := OracleAdv.isQueryBound_bind (hf 0) fun m =>
      OracleAdv.isQueryBound_bind (isQueryBound_seqArgs n (fun j => f j.succ) (fun j => c j.succ)
        fun j => hf j.succ) (n := 0)
        (f := fun ms => (OracleAdv.ret (Fin.cons m ms) : OracleAdv Q R (Fin (n + 1) → M)))
        fun _ => trivial
    refine h.mono ?_
    simp [Fin.sum_univ_succ]

/-- A program followed by a return asks the queries of the program. -/
theorem isQueryBound_bind_ret {Q R α β : Type} {B : OracleAdv Q R α} {m : ℕ} (g : α → β)
    (hB : B.IsQueryBound m) : (B.bind fun a => .ret (g a)).IsQueryBound m := by
  simpa using OracleAdv.isQueryBound_bind hB (n := 0) (f := fun a => .ret (g a)) fun _ => trivial

variable {I : GameIface N F} {A : ActSig}

/-! ## The program of a term -/

open Classical in
/-- The oracle program of a simulator term at the simulator's valuation `ν`, the history `h`,
the input `inp` and the slots `env`. -/
noncomputable def sim (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) :
    List (SqMsg F) → DTm I A → OracleAdv I.Q I.A (SqMsg F)
  | _, name s i => .ret (.name s (ν s i))
  | _, cst d => .ret (.dat d)
  | _, bool b => .ret (.bool b)
  | _, input => .ret inp
  | env, fn f t => (sim ν h inp env t).bind fun m => .ret (F.fn f m)
  | env, hash g t k => (sim ν h inp env t).bind fun m =>
      (sim ν h inp env k).bind fun m' => .ret (F.hash g m m')
  | env, pair t u => (sim ν h inp env t).bind fun m =>
      (sim ν h inp env u).bind fun m' => .ret (.pair m m')
  | env, fst t => (sim ν h inp env t).bind fun m => .ret m.fst
  | env, snd t => (sim ν h inp env t).bind fun m => .ret m.snd
  | env, eq t u => (sim ν h inp env t).bind fun m =>
      (sim ν h inp env u).bind fun m' => .ret (.bool (decide (m = m')))
  | env, ite c t e => (sim ν h inp env c).bind fun b =>
      if b.isTrue then sim ν h inp env t else sim ν h inp env e
  | env, call o ix args => (seqArgs _ fun j => sim ν h inp env (args j)).bind fun ms =>
      .query (I.query o ix ms) fun r => .ret (I.read r)
  | env, letv d body => (sim ν h inp env d).bind fun m => sim ν h inp (m :: env) body
  | env, slot n => .ret (env.getD n .empty)
  | _, prev a i => .ret (histRead h (.output a i))

/-- Oracle calls of a term: an upper bound along every path. -/
def calls : DTm I A → ℕ
  | name _ _ => 0
  | cst _ => 0
  | bool _ => 0
  | input => 0
  | fn _ t => t.calls
  | hash _ t k => t.calls + k.calls
  | pair t u => t.calls + u.calls
  | fst t => t.calls
  | snd t => t.calls
  | eq t u => t.calls + u.calls
  | ite c t e => c.calls + max t.calls e.calls
  | call _ _ args => (∑ j, (args j).calls) + 1
  | letv d body => d.calls + body.calls
  | slot _ => 0
  | prev _ _ => 0

/-- The program of a term asks at most `calls` queries. -/
theorem isQueryBound_sim (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A) :
    ∀ env, (d.sim ν h inp env).IsQueryBound d.calls := by
  induction d with
  | ite c t e ihc iht ihe =>
    intro env
    refine OracleAdv.isQueryBound_bind (ihc env) fun b => ?_
    split
    · exact (iht env).mono (le_max_left _ _)
    · exact (ihe env).mono (le_max_right _ _)
  | call o ix args ih =>
    intro env
    exact OracleAdv.isQueryBound_bind
      (isQueryBound_seqArgs _ _ _ fun j => ih j env) fun _ _ => trivial
  | letv d body ihd ihb =>
    intro env
    exact OracleAdv.isQueryBound_bind (ihd env) fun m => ihb (m :: env)
  | fn f t ih => intro env; exact isQueryBound_bind_ret _ (ih env)
  | fst t ih => intro env; exact isQueryBound_bind_ret _ (ih env)
  | snd t ih => intro env; exact isQueryBound_bind_ret _ (ih env)
  | hash g t k iht ihk =>
    intro env
    exact OracleAdv.isQueryBound_bind (iht env) fun _ => isQueryBound_bind_ret _ (ihk env)
  | pair t u iht ihu =>
    intro env
    exact OracleAdv.isQueryBound_bind (iht env) fun _ => isQueryBound_bind_ret _ (ihu env)
  | eq t u iht ihu =>
    intro env
    exact OracleAdv.isQueryBound_bind (iht env) fun _ => isQueryBound_bind_ret _ (ihu env)
  | _ => intro _; trivial

/-! ## Value, state and precondition on a side -/

variable (S : EquivSide I)

open Classical in
/-- The value a term computes against the side `S`: a call answers the value of the side's
template at the arguments. -/
noncomputable def val (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) :
    List (SqMsg F) → DTm I A → SqMsg F
  | _, name s i => .name s (ν s i)
  | _, cst d => .dat d
  | _, bool b => .bool b
  | _, input => inp
  | env, fn f t => F.fn f (val ν h inp env t)
  | env, hash g t k => F.hash g (val ν h inp env t) (val ν h inp env k)
  | env, pair t u => .pair (val ν h inp env t) (val ν h inp env u)
  | env, fst t => (val ν h inp env t).fst
  | env, snd t => (val ν h inp env t).snd
  | env, eq t u => .bool (decide (val ν h inp env t = val ν h inp env u))
  | env, ite c t e => if (val ν h inp env c).isTrue then val ν h inp env t else val ν h inp env e
  | env, call o ix args => (S.tmpl o ix).eval ν .empty fun j => val ν h inp env (args j)
  | env, letv d body => val ν h inp (val ν h inp env d :: env) body
  | env, slot n => env.getD n .empty
  | _, prev a i => histRead h (.output a i)

/-- The game state after the calls of a term against the side `S`. -/
noncomputable def post (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) :
    List (SqMsg F) → DTm I A → S.game.State → S.game.State
  | _, name _ _, s => s
  | _, cst _, s => s
  | _, bool _, s => s
  | _, input, s => s
  | env, fn _ t, s => post ν h inp env t s
  | env, hash _ t k, s => post ν h inp env k (post ν h inp env t s)
  | env, pair t u, s => post ν h inp env u (post ν h inp env t s)
  | env, fst t, s => post ν h inp env t s
  | env, snd t, s => post ν h inp env t s
  | env, eq t u, s => post ν h inp env u (post ν h inp env t s)
  | env, ite c t e, s =>
      if (val S ν h inp env c).isTrue then post ν h inp env t (post ν h inp env c s)
      else post ν h inp env e (post ν h inp env c s)
  | env, call o ix args, s =>
      S.next (S.lens.get ν) (postSeq _ (fun j => post ν h inp env (args j)) s) o ix
        fun j => val S ν h inp env (args j)
  | env, letv d body, s => post ν h inp (val S ν h inp env d :: env) body (post ν h inp env d s)
  | _, slot _, s => s
  | _, prev _ _, s => s

/-- The precondition of a term against the side `S`: every call it makes, at the state its
earlier calls reach, satisfies the side's `pre` (the Hoare triples of the Oracle rule). -/
def Pre (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) :
    List (SqMsg F) → DTm I A → S.game.State → Prop
  | _, name _ _, _ => True
  | _, cst _, _ => True
  | _, bool _, _ => True
  | _, input, _ => True
  | env, fn _ t, s => Pre ν h inp env t s
  | env, hash _ t k, s => Pre ν h inp env t s ∧ Pre ν h inp env k (post S ν h inp env t s)
  | env, pair t u, s => Pre ν h inp env t s ∧ Pre ν h inp env u (post S ν h inp env t s)
  | env, fst t, s => Pre ν h inp env t s
  | env, snd t, s => Pre ν h inp env t s
  | env, eq t u, s => Pre ν h inp env t s ∧ Pre ν h inp env u (post S ν h inp env t s)
  | env, ite c t e, s => Pre ν h inp env c s ∧
      if (val S ν h inp env c).isTrue then Pre ν h inp env t (post S ν h inp env c s)
      else Pre ν h inp env e (post S ν h inp env c s)
  | env, call o ix args, s =>
      preSeq _ (fun j => Pre ν h inp env (args j)) (fun j => post S ν h inp env (args j)) s ∧
        S.pre (S.lens.get ν) (postSeq _ (fun j => post S ν h inp env (args j)) s) o ix
          fun j => val S ν h inp env (args j)
  | env, letv d body, s => Pre ν h inp env d s ∧
      Pre ν h inp (val S ν h inp env d :: env) body (post S ν h inp env d s)
  | _, slot _, _ => True
  | _, prev _ _, _ => True

/-- **The program computes the value.** Under `Pre`, the program of a term run against the
game of the side `S` with the key of `ν` returns `val` and moves the game to `post`. -/
theorem run_sim (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A) :
    ∀ env s, d.Pre S ν h inp env s →
      OracleAdv.run (S.game.oracle (S.lens.get ν)) (d.sim ν h inp env) s =
        PMF.pure (d.val S ν h inp env, d.post S ν h inp env s) := by
  induction d with
  | ite c t e ihc iht ihe =>
    intro env s hp
    simp only [Pre] at hp
    simp only [sim, val, post, OracleAdv.run_bind, ihc env s hp.1, PMF.pure_bind]
    split_ifs at hp ⊢
    · exact iht env _ hp.2
    · exact ihe env _ hp.2
  | call o ix args ih =>
    intro env s hp
    simp only [Pre] at hp
    rw [sim, OracleAdv.run_bind, run_seqArgs _ _ _ (fun j => val S ν h inp env (args j))
      (fun j => post S ν h inp env (args j)) (fun j => Pre S ν h inp env (args j))
      (fun j s hs => ih j env s hs) s hp.1, PMF.pure_bind]
    simp only [OracleAdv.run_query, OracleAdv.run_ret]
    have := S.coh ν _ o ix _ hp.2
    rw [PMF.map] at this
    simpa [val, post, Function.comp_def] using this
  | letv d body ihd ihb =>
    intro env s hp
    simp only [Pre] at hp
    simp only [sim, val, post, OracleAdv.run_bind, ihd env s hp.1, PMF.pure_bind]
    exact ihb _ _ hp.2
  | _ =>
    intro env s hp
    simp_all [sim, val, post, Pre, OracleAdv.run_bind, PMF.pure_bind]

/-- Preconditions that hold at every state hold in order. -/
theorem preSeq_of_forall {σ : Type} :
    ∀ (n : ℕ) (p : Fin n → σ → Prop) (g : Fin n → σ → σ), (∀ j s, p j s) → ∀ s, preSeq n p g s
  | 0, _, _, _, _ => trivial
  | n + 1, p, g, hp, s =>
    ⟨hp 0 s, preSeq_of_forall n (fun j => p j.succ) (fun j => g j.succ) (fun j => hp j.succ) _⟩

/-- Against a side whose oracle computes its template at every key, state and call, every term
satisfies its precondition. -/
theorem pre_of_forall (hS : ∀ k s o ix args, S.pre k s o ix args) (ν : NameVal N)
    (h : SqHist F A) (inp : SqMsg F) (d : DTm I A) : ∀ env s, d.Pre S ν h inp env s := by
  induction d with
  | call o ix args ih =>
    intro env s
    exact ⟨preSeq_of_forall _ _ _ (fun j => ih j env) s, hS _ _ _ _ _⟩
  | ite c t e ihc iht ihe =>
    intro env s
    refine ⟨ihc env s, ?_⟩
    split
    · exact iht env _
    · exact ihe env _
  | _ => intro env s; simp_all [Pre]

/-! ## The protocol term of a term without `prev` -/

/-- A term without `prev` nodes. -/
def PrevFree : DTm I A → Prop
  | name _ _ => True
  | cst _ => True
  | bool _ => True
  | input => True
  | fn _ t => t.PrevFree
  | hash _ t k => t.PrevFree ∧ k.PrevFree
  | pair t u => t.PrevFree ∧ u.PrevFree
  | fst t => t.PrevFree
  | snd t => t.PrevFree
  | eq t u => t.PrevFree ∧ u.PrevFree
  | ite c t e => c.PrevFree ∧ t.PrevFree ∧ e.PrevFree
  | call _ _ args => ∀ j, (args j).PrevFree
  | letv d body => d.PrevFree ∧ body.PrevFree
  | slot _ => True
  | prev _ _ => False

/-- The protocol term over the variables `V` a term denotes on the side `S`, with the slots
holding the terms `env`: a call becomes the side's template at the argument terms. A `prev`
node, and a slot out of range, become a term whose value is the empty message. -/
def proj {V : Type} : List (STm N F V) → DTm I A → STm N F V
  | _, name s i => .name s i
  | _, cst d => .cst d
  | _, bool b => .bool b
  | _, input => .input
  | env, fn f t => .fn f (proj env t)
  | env, hash g t k => .hash g (proj env t) (proj env k)
  | env, pair t u => .pair (proj env t) (proj env u)
  | env, fst t => .fst (proj env t)
  | env, snd t => .snd (proj env t)
  | env, eq t u => .eq (proj env t) (proj env u)
  | env, ite c t e => .ite (proj env c) (proj env t) (proj env e)
  | env, call o ix args => (S.tmpl o ix).bind fun j => proj env (args j)
  | env, letv d body => proj (proj env d :: env) body
  | env, slot n => env.getD n (.fst (.bool false))
  | _, prev _ _ => .fst (.bool false)

/-- The templates of the side `S` do not read the input. -/
def TmplInputFree : Prop :=
  ∀ o ix (ν : NameVal N) (inp : SqMsg F) (ρ : Fin (I.arity o) → SqMsg F),
    (S.tmpl o ix).eval ν inp ρ = (S.tmpl o ix).eval ν .empty ρ

/-- **The value of a term without `prev` is the value of its protocol term**, at the values
`ρ` of the variables of the protocol terms. -/
theorem eval_proj {V : Type} (hS : TmplInputFree S) (ν : NameVal N) (h : SqHist F A)
    (inp : SqMsg F) (ρ : V → SqMsg F) (d : DTm I A) (hd : d.PrevFree) :
    ∀ envT : List (STm N F V),
      (d.proj S envT).eval ν inp ρ =
        d.val S ν h inp (envT.map fun t => t.eval ν inp ρ) := by
  induction d with
  | call o ix args ih =>
    intro envT
    simp only [PrevFree] at hd
    simp only [proj, val, STm.eval_bind, hS o ix ν inp, ih _ (hd _)]
  | letv d body ihd ihb =>
    intro envT
    simp only [PrevFree] at hd
    simp only [proj, val]
    rw [ihb hd.2, List.map_cons, ihd hd.1]
  | slot n =>
    intro envT
    simp only [proj, val]
    grind [STm.eval, Msg.fst]
  | _ =>
    intro envT
    simp_all [proj, val, PrevFree, STm.eval]

/-! ## Names the simulator samples -/

/-- Constraint Fun of CCS 2024's Fig. 5 for one side: every `name` node is a name the side's
game does not own. -/
def SimNames : DTm I A → Prop
  | name s i => S.lens.owns s i = false
  | cst _ => True
  | bool _ => True
  | input => True
  | fn _ t => SimNames t
  | hash _ t k => SimNames t ∧ SimNames k
  | pair t u => SimNames t ∧ SimNames u
  | fst t => SimNames t
  | snd t => SimNames t
  | eq t u => SimNames t ∧ SimNames u
  | ite c t e => SimNames c ∧ SimNames t ∧ SimNames e
  | call _ _ args => ∀ j, SimNames (args j)
  | letv d body => SimNames d ∧ SimNames body
  | slot _ => True
  | prev _ _ => True

/-- **The program does not read the side's key.** A term that samples no name the side owns
has the same program at a valuation and at the valuation with the side's key replaced. -/
theorem sim_set (ν : NameVal N) (κ : S.game.Key) (h : SqHist F A) (inp : SqMsg F)
    (d : DTm I A) (hd : d.SimNames S) :
    ∀ env, d.sim (S.lens.set ν κ) h inp env = d.sim ν h inp env := by
  induction d with
  | name s i =>
    intro env
    simp only [SimNames] at hd
    simp only [sim, S.lens.set_other ν κ s i hd]
  | _ =>
    intro env
    simp_all [sim, SimNames]

end DTm

end CatCrypt.Crypto.SquirrelLogic

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Budget
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# Sides with a relabelling of queries and answers

A package over a slot interface whose slots are not the slots `⟨o, ix⟩` of a raw interface is a
side of an equivalence over the raw interface once each raw query is relabelled into a query of
the package's slot interface and each answer is read back (`EquivSide.ofMap`): the game is the
replication of the package, relabelled by `KeyedGame.relabel`. Its oracle computes no template.

For the side of a slot specification (`EquivSide.ofTmpl`), a call at the argument values of
messages under the precondition answers the one-element list of the template's value
(`SlotSpec.repl_oracle_argVals`). When the arguments are always admitted and the condition is
always true, the replication accepts every adversary whose queries are calls (`wfSlot`) within
the call bounds as a keyed game of answers fixed by the key accepts the relabelled adversary
(`SlotSpec.accept_repl_argVals`).

The queries of the reduction against a simulator are calls of its interface: every cost that is
zero at the calls bounds them by zero (`SimProto.isQueryBoundBy_reduction_zero`).

## Main results

* `KeyedGame.relabel`, `KeyedGame.accept_relabel` — a keyed game with relabelled queries and
  answers.
* `OracleAdv.mapQueryAnswer_eq_subst` — a relabelling of an adversary as a substitution.
* `EquivSide.ofMap` — the side of a package behind a relabelling.
* `SlotSpec.repl_oracle_argVals`, `SlotSpec.accept_repl_argVals` — calls of the replicated package
  of a slot specification with arguments.
* `DTm.isQueryBoundBy_sim_zero`, `SimProto.isQueryBoundBy_reduction_zero` — the queries of a
  simulator are calls.
* `DTm.preP_of_forall`, `SimProto.stepPreP_of_forall` — preconditions at a predicate that always
  holds.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent.KeyedGame

variable {Q A Q' A' : Type}

/-- **A keyed game with relabelled queries and answers**: the game `K` with each query `x` asked
as `f x` and each answer read through `g`. -/
noncomputable def relabel (K : KeyedGame Q' A') (f : Q → Q') (g : A' → A) : KeyedGame Q A where
  Key := K.Key
  State := K.State
  keyDist := K.keyDist
  oracle k s x := (K.oracle k s (f x)).map fun p => (g p.1, p.2)
  init := K.init

/-- The relabelled game accepts every adversary as the game accepts the relabelled
adversary. -/
theorem accept_relabel (K : KeyedGame Q' A') (f : Q → Q') (g : A' → A)
    (B : OracleAdv Q A Bool) :
    (K.relabel f g).accept B = K.accept (OracleAdv.mapQueryAnswer f g B) := by
  unfold accept relabel
  simp only [OracleAdv.run_mapQueryAnswer]

end CatCrypt.Crypto.UCTransparent.KeyedGame

namespace CatCrypt.Crypto.OracleAdv

/-- A relabelling is the substitution of each query `d` by the query `g d` with its answer read
through `h`. -/
theorem mapQueryAnswer_eq_subst {D D' R R' α : Type} (g : D → D') (h : R' → R)
    (B : OracleAdv D R α) :
    mapQueryAnswer g h B = B.subst fun d => .query (g d) fun r => .ret (h r) := by
  induction B with
  | ret a => rfl
  | rand p k ih => simp only [subst_rand, mapQueryAnswer, ih]
  | query d k ih =>
    simp only [subst_query, mapQueryAnswer, OracleAdv.bind, ih]

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N}

/-! ### The side of a relabelled package -/

section OfMap

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type} {Op : Type}
  [DecidableEq Op]

/-- **The side of a package behind a relabelling**: the replication of the package `L` over the
slot interface of the slots `Op` at the grade `q`, with each raw query `x` asked as `f x` and
each answer read through `g`, the lens `lens` of its initial draws and the templates `tmpl`; no
call satisfies the precondition. -/
noncomputable def EquivSide.ofMap {q : Op → ℕ}
    (L : Game (sqSigX N F X) (slotIface (sqSigX N F X) Op q)) (ρ : ParamVal)
    (f : ((o : Orc) × Ix o) × List (Val (sqSigX N F X)) → Op × List (Val (sqSigX N F X)))
    (g : List (Val (sqSigX N F X)) → List (Val (sqSigX N F X)))
    (lens : NameLens N (TKey (sqSigX N F X) L.init))
    (key_eq : tkeyDist L.init = (nameDist N).map lens.get)
    (tmpl : (o : Orc) → Ix o → STm N F (Fin (arity o))) :
    EquivSide (GameIface.raw X Orc arity Ix) where
  game := (L.repl ρ []).relabel f g
  lens := lens
  key_eq := key_eq
  tmpl := tmpl
  pre _ _ _ _ _ := False
  next _ s _ _ _ := s
  coh _ _ _ _ _ h := h.elim

end OfMap

/-! ### Calls of a slot specification with arguments -/

section Args

variable (X : SqExt N F) {Orc : Type} (arity : Orc → ℕ) {Ix : Orc → Type}

open Classical in
/-- The slot of a raw query whose values are the values of messages, one for each argument of
its oracle; `none` at every other raw query. -/
noncomputable def wfSlot (x : ((o : Orc) × Ix o) × List (Val (sqSigX N F X))) :
    Option ((o : Orc) × Ix o) :=
  if ∃ args : Fin (arity x.1.1) → SqMsg F, x.2 = SlotSpec.argVals X args then some x.1 else none

/-- The budget of the slots of `wfSlot` at the call bounds `q`: none for the raw queries that are
not calls. -/
def wfBudget (q : ((o : Orc) × Ix o) → ℕ) : Option ((o : Orc) × Ix o) → ℕ
  | none => 0
  | some op => q op

/-- A raw query with a slot is the call of its slot at the values of messages. -/
theorem eq_of_wfSlot_eq_some {x : ((o : Orc) × Ix o) × List (Val (sqSigX N F X))}
    {op : (o : Orc) × Ix o} (h : wfSlot X arity x = some op) :
    ∃ args : Fin (arity op.1) → SqMsg F, x = (op, SlotSpec.argVals X args) := by
  simp only [wfSlot] at h
  split_ifs at h with hx
  obtain ⟨args, hargs⟩ := hx
  cases h
  exact ⟨args, Prod.ext rfl hargs⟩

/-- The call of a slot at the values of messages has that slot. -/
theorem wfSlot_argVals (op : (o : Orc) × Ix o) (args : Fin (arity op.1) → SqMsg F) :
    wfSlot X arity (op, SlotSpec.argVals X args) = some op := by
  simp only [wfSlot]
  simp_all

end Args

namespace SlotSpec

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]
  (T : SlotSpec X Orc arity Ix) (ρ : ParamVal) (nq : ((o : Orc) × Ix o) → ParamId)

/-- **One call of the replicated package at the values of messages.** Under `pre` at the key of
`ν`, the call of the slot `⟨o, ix⟩` at the values of the messages `args` answers the one-element
list of the template at `ν` and moves to `next`. -/
theorem repl_oracle_argVals (hρ : ∀ op, T.q op.1 ≤ ρ (nq op)) (ν : NameVal N) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F)
    (hpre : T.pre ρ nq (T.lens.get ν) s o ix args) :
    ((T.pkg nq).repl ρ []).oracle (T.lens.get ν) s (⟨o, ix⟩, argVals X args) =
      PMF.pure ([msgVal ((T.tmpl o ix).eval ν .empty args)],
        T.next ρ nq (T.lens.get ν) s o ix args) := by
  obtain ⟨cnt, c⟩ := s
  obtain ⟨h, hst, hused, hav, hkey, hok, hcond⟩ := hpre
  dsimp only at h hst hused hav hkey hcond
  let op : (o : Orc) × Ix o := ⟨o, ix⟩
  let k := T.lens.get ν
  let a : CvCall (slotIface (sqSigX N F X) ((o : Orc) × Ix o) T.grade) :=
    ⟨op, ⟨cnt op, h⟩, argVals X args⟩
  have hv : cnt op < ρ (nq op) := lt_of_lt_of_le h (hρ op)
  have hi := T.pkg_inst? ρ nq c.st.1.avail hav op (cnt op) hv
  have hb : ((T.pkg nq).game ρ (slotEnc _ _ T.grade)).blocked c a = false := by
    have hg := T.pkg_guardOk ρ nq c.st.1.mem c.st.1.avail hav op (cnt op) hv
    simpa [CvGame.blocked, Pkg.den, hst, a, hi, hg, slotEnc] using hused
  have hgr : cnt op < T.grade op := h
  have hrepl : ((T.pkg nq).repl ρ []).oracle k (cnt, c) (op, argVals X args) =
      (((T.pkg nq).keyedGame ρ (slotEnc _ _ T.grade)).oracle k c a).map fun z =>
        (numDecode [] z.1, (Function.update cnt op (cnt op + 1), z.2)) := by
    simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number, hgr,
      ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  obtain ⟨M', hM', hdet⟩ := T.detRun_body ρ o ix [(0, cnt ⟨o, ix⟩)]
    (T.callMem (T.lens.get ν) c.st.1 (cnt ⟨o, ix⟩) args) [] hcond
  have hrun := Body.run_lower_of_detRun ρ (noOracle Unit) [(0, cnt ⟨o, ix⟩)] (T.body o ix) _ _ ()
    hdet
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  unfold runL
  erw [hrun]
  erw [PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · have hret : (T.ret o ix).eval (M'.env [(0, cnt ⟨o, ix⟩)]) =
        msgVal ((T.tmpl o ix).eval ν .empty args) := by
      refine T.ret_eval o ix ν args M' (cnt ⟨o, ix⟩) hok (fun j => ?_) (fun j => ?_)
      · rw [hM']
        exact (T.callMem_key _ _ _ args j).trans ((hkey j).trans (T.keyMem_arr ν j))
      · rw [hM']
        exact T.callMem_arg _ _ _ args j
    simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode, CvRet.map, hret,
      slotEnc]
  · simp only [next, h, ↓reduceDIte, hdet]
    rfl

/-- **The replication within the call bounds, at calls, as a keyed game of answers fixed by the
key.** Let the arguments of every slot be admitted and its condition true at every environment,
let `κ` send the typed keys to the keys of `K'` with the key distribution of `K'` the image of the
initial draws, and let the oracle of `K'` answer `ans κ q` at the key `κ` and keep its state. If
the answer of the decoded call `dec (⟨o, ix⟩, argVals X args)` read through `encA` is the template
of the slot at every valuation, the replication accepts every adversary whose queries are calls
within the call bounds as `K'` accepts the adversary with its queries decoded by `dec` and its
answers encoded as one message. -/
theorem accept_repl_argVals (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (hok : ∀ o ix args, T.argOk o ix args)
    (hcond : ∀ o ix e, (T.cond o ix).eval e = (sqSigX N F X).boolVal true)
    {Q' A' : Type} (K' : KeyedGame Q' A') (ans : K'.Key → Q' → A')
    (horc : ∀ κ s q, K'.oracle κ s q = PMF.pure (ans κ q, s))
    (κ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → K'.Key)
    (hκ : K'.keyDist = (tkeyDist (nameKeys X 0 T.names)).map κ)
    (dec : ((o : Orc) × Ix o) × List (Val (sqSigX N F X)) → Q') (encA : A' → SqMsg F)
    (hans : ∀ ν o ix args, encA (ans (κ (T.lens.get ν)) (dec (⟨o, ix⟩, argVals X args))) =
      (T.tmpl o ix).eval ν .empty args)
    (B : OracleAdv (((o : Orc) × Ix o) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool)
    (hB : B.IsSlotBound (wfSlot X arity) (wfBudget T.grade)) :
    ((T.pkg nq).repl ρ []).accept B =
      K'.accept (OracleAdv.mapQueryAnswer dec (fun a => [msgVal (encA a)]) B) := by
  unfold KeyedGame.accept
  rw [hκ, PMF.bind_map]
  congr 2
  funext k
  obtain ⟨ν, rfl⟩ : ∃ ν, T.lens.get ν = k :=
    ⟨T.lens.set (fun _ _ => Classical.arbitrary _) k, T.lens.get_set _ _⟩
  change _ = PMF.map Prod.fst (OracleAdv.run (K'.oracle (κ (T.lens.get ν)))
    (OracleAdv.mapQueryAnswer dec (fun a => [msgVal (encA a)]) B) K'.init)
  rw [OracleAdv.run_mapQueryAnswer]
  let Inv : (Option ((o : Orc) × Ix o) → ℕ) → T.St ρ nq → Prop := fun r s =>
    r none = 0 ∧ (∀ op, s.1 op + r (some op) ≤ T.q op.1) ∧ T.Reach ρ nq (T.lens.get ν) s
  have hcall : ∀ r s d, Inv r s → 0 < r (wfSlot X arity d) →
      ∃ o ix args, d = (⟨o, ix⟩, argVals X args) ∧ 0 < r (some ⟨o, ix⟩) ∧
        T.pre ρ nq (T.lens.get ν) s o ix args := by
    intro r s d hs hpos
    cases hw : wfSlot X arity d with
    | none => rw [hw, hs.1] at hpos; omega
    | some op =>
      obtain ⟨args, rfl⟩ := eq_of_wfSlot_eq_some X arity hw
      rw [hw] at hpos
      have h1 := hs.2.1 op
      exact ⟨op.1, op.2, args, rfl, hpos, T.pre_of_preU ρ nq _ s op.1 op.2 args hs.2.2
        (by grind) ⟨hok _ _ _, hcond _ _ _⟩⟩
  have h := OracleAdv.run_map_state_budget (wfSlot X arity)
    (((T.pkg nq).repl ρ []).oracle (T.lens.get ν))
    (fun t d => (K'.oracle (κ (T.lens.get ν)) t (dec d)).map
      fun x => ([msgVal (encA x.1)], x.2))
    (fun _ => K'.init) Inv ?hstep ?hpres B (wfBudget T.grade) ((T.pkg nq).repl ρ []).init hB
    ⟨rfl, fun op => by change 0 + T.q op.1 ≤ T.q op.1; omega, T.reach_init ρ nq _⟩
  · rw [← h, PMF.map_comp]
    rfl
  case hstep =>
    intro r s d hs hpos
    obtain ⟨o, ix, args, rfl, -, hp⟩ := hcall r s d hs hpos
    rw [T.repl_oracle_argVals ρ nq hρ ν s o ix args hp, horc]
    simp only [PMF.pure_map, Prod.map, id, hans]
  case hpres =>
    intro r s d hs hpos z hz
    obtain ⟨o, ix, args, rfl, hpos', hp⟩ := hcall r s d hs hpos
    rw [T.repl_oracle_argVals ρ nq hρ ν s o ix args hp, PMF.support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rw [wfSlot_argVals]
    have hnext : (T.next ρ nq (T.lens.get ν) s o ix args).1 =
        Function.update s.1 ⟨o, ix⟩ (s.1 ⟨o, ix⟩ + 1) := by
      obtain ⟨h, -, -, -, -, -, hc⟩ := hp
      obtain ⟨M', -, hdet⟩ := T.detRun_body ρ o ix [(0, s.1 ⟨o, ix⟩)]
        (T.callMem _ s.2.st.1 (s.1 ⟨o, ix⟩) args) [] hc
      simp only [next, h, ↓reduceDIte, hdet]
    refine ⟨by simp [hs.1], fun op => ?_, T.reach_next ρ nq _ s o ix args hp hs.2.2⟩
    rw [hnext]
    have h1 := hs.2.1 op
    by_cases hop : op = ⟨o, ix⟩
    · subst hop
      simp only [Function.update_self] at h1 hpos' ⊢
      omega
    · simp only [Function.update_of_ne hop]
      grind

end SlotSpec

/-! ### The queries of a simulator are calls -/

namespace DTm

variable {I : GameIface N F} {A : ActSig}

/-- A program of cost zero followed by continuations of cost zero costs zero. -/
theorem isQueryBoundBy_bind_zero {Q R α β : Type} {c : Q → ℕ} {B : OracleAdv Q R α}
    {f : α → OracleAdv Q R β} (hB : B.IsQueryBoundBy c 0) (hf : ∀ a, (f a).IsQueryBoundBy c 0) :
    (B.bind f).IsQueryBoundBy c 0 :=
  (OracleAdv.isQueryBoundBy_bind hB hf).mono (by omega)

/-- Sequenced programs whose queries cost zero cost zero. -/
theorem isQueryBoundBy_seqArgs_zero {Q R M : Type} (c : Q → ℕ) :
    ∀ (n : ℕ) (f : Fin n → OracleAdv Q R M), (∀ j, (f j).IsQueryBoundBy c 0) →
      (seqArgs n f).IsQueryBoundBy c 0
  | 0, _, _ => trivial
  | n + 1, f, hf => by
    simp only [seqArgs]
    refine isQueryBoundBy_bind_zero (hf 0) fun _ => isQueryBoundBy_bind_zero
      (isQueryBoundBy_seqArgs_zero c n _ fun j => hf j.succ) fun _ => ?_
    trivial

/-- **The queries of the program of a term are calls**: a cost that is zero at the query of every
call bounds the program by zero. -/
theorem isQueryBoundBy_sim_zero (c : I.Q → ℕ) (hc : ∀ o ix ms, c (I.query o ix ms) = 0)
    (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A) :
    ∀ env, (d.sim ν h inp env).IsQueryBoundBy c 0 := by
  induction d with
  | call o ix args ih =>
    intro env
    refine isQueryBoundBy_bind_zero (isQueryBoundBy_seqArgs_zero c _ _ fun j => ih j env)
      fun ms => ⟨(hc o ix ms).le, fun _ => ?_⟩
    trivial
  | ite b t e ihb iht ihe =>
    intro env
    refine isQueryBoundBy_bind_zero (ihb env) fun m => ?_
    split
    · exact iht env
    · exact ihe env
  | letv d body ihd ihb =>
    intro env
    exact isQueryBoundBy_bind_zero (ihd env) fun m => ihb (m :: env)
  | fn f t ih =>
    intro env
    refine isQueryBoundBy_bind_zero (ih env) fun _ => ?_
    trivial
  | fst t ih =>
    intro env
    refine isQueryBoundBy_bind_zero (ih env) fun _ => ?_
    trivial
  | snd t ih =>
    intro env
    refine isQueryBoundBy_bind_zero (ih env) fun _ => ?_
    trivial
  | hash g t k iht ihk =>
    intro env
    refine isQueryBoundBy_bind_zero (iht env) fun _ => isQueryBoundBy_bind_zero (ihk env)
      fun _ => ?_
    trivial
  | pair t u iht ihu =>
    intro env
    refine isQueryBoundBy_bind_zero (iht env) fun _ => isQueryBoundBy_bind_zero (ihu env)
      fun _ => ?_
    trivial
  | eq t u iht ihu =>
    intro env
    refine isQueryBoundBy_bind_zero (iht env) fun _ => isQueryBoundBy_bind_zero (ihu env)
      fun _ => ?_
    trivial
  | _ => intro env; trivial

/-- A term meets the precondition at a predicate that always holds. -/
theorem preP_of_forall (S : EquivSide I)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (hp : ∀ k s o ix args, p k s o ix args) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)
    (d : DTm I A) : ∀ env s, d.PreP S p ν h inp env s := by
  induction d with
  | call o ix args ih =>
    intro env s
    exact ⟨preSeq_of_forall _ _ _ (fun j => ih j env) s, hp _ _ _ _ _⟩
  | ite c t e ihc iht ihe =>
    intro env s
    refine ⟨ihc env s, ?_⟩
    split
    · exact iht env _
    · exact ihe env _
  | _ => intro env s; simp_all [PreP]

end DTm

namespace SimProto

variable {I : GameIface N F} {A : ActSig}

/-- The program of one activation asks only calls. -/
theorem isQueryBoundBy_prog_zero (D : SimProto I A) (c : I.Q → ℕ)
    (hc : ∀ o ix ms, c (I.query o ix ms) = 0) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    (D.prog ν h e).IsQueryBoundBy c 0 := by
  unfold prog
  split
  · refine DTm.isQueryBoundBy_bind_zero (DTm.isQueryBoundBy_sim_zero c hc ν h e.inp _ [])
      fun x => ?_
    split
    · refine DTm.isQueryBoundBy_bind_zero (DTm.isQueryBoundBy_sim_zero c hc ν h e.inp _ [])
        fun _ => ?_
      trivial
    · trivial
  · trivial

/-- **The queries of the reduction are calls.** A cost that is zero at the query of every call
bounds the reduction of every environment against the simulator by zero. -/
theorem isQueryBoundBy_reduction_zero (D : SimProto I A) (c : I.Q → ℕ)
    (hc : ∀ o ix ms, c (I.query o ix ms) = 0) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (D.oprot.reduction Z).IsQueryBoundBy c 0 := by
  refine OProt.isQueryBoundBy_reduce_pot D.oprot Z.input Z.dist c (fun _ => 0) ?_ _ _ _ _
  rintro ⟨_ | ν, h⟩ e
  · exact fun ν => OracleAdv.isQueryBoundByRet_bind_ret (D.isQueryBoundBy_prog_zero c hc ν h e)
      le_rfl fun _ => le_rfl
  · exact OracleAdv.isQueryBoundByRet_bind_ret (D.isQueryBoundBy_prog_zero c hc ν h e)
      le_rfl fun _ => le_rfl

/-- An activation meets the precondition at a predicate that always holds. -/
theorem stepPreP_of_forall (D : SimProto I A) (S : EquivSide I)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (hp : ∀ k s o ix args, p k s o ix args) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    D.StepPreP S p ν h e :=
  ⟨DTm.preP_of_forall S p hp ν h e.inp _ [] _,
    fun _ => DTm.preP_of_forall S p hp ν h e.inp _ [] _⟩

end SimProto

end CatCrypt.Crypto.SquirrelLogic

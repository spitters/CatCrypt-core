/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.ROSecret
public import CatCryptCore.Squirrel.State.IntCtxtAD
public import CatCryptCore.Squirrel.State.HoldsTransfer
public import CatCryptCore.Squirrel.State.Reach

/-!
# INT-CTXT at random-oracle answers

Ciphertext integrity of a deterministic authenticated encryption whose keys are answers of a
random oracle. In the protocol `P.withRO d` the site `j` of the action `b` answers with the names
of the key symbol `a.k = d.ans (inl b) j` of the spot `a`, which the table cell holds as values.
If a table value that is a name of `a.k` is read only by the message-key sites `mk`, whose values
occur only as keys of the encryptions and decryptions of `a`, then every successful decryption
under a name of `a.k` is at a ciphertext that an earlier encryption under that name produced,
except with the error `δ` of the formula that no executed hash query outputs a name of `a.k`, plus
the INT-CTXT advantage of an explicit reduction.

The reduction draws the names and runs the environment against the protocol with the names of
`a.k` kept symbolic (`NameSig.symb`, `SymMsg`): the name `k[y]` has the value `inr y`. The
symbolic signature `FunSig.symbK` reads the functions and hashes at lowered arguments, except an
encryption or a decryption of `a` under a symbolic name `k[y]`, which is the INT-CTXT query
`enc y` or `dec y` (`STm.evalO`, `STm.runDet_evalO`). The typing `STm.mkTy` keeps the symbolic
names where the symbolic run reads them correctly: a message-key site has a label that refines a
shape of `labs h`, every other site a label apart from them, so that only a message-key site finds
a table entry whose value is a name of `a.k` (`SqProtoS.site_sim`, `SqProtoS.roize_sim`). Along
every history the real store is the reading of the symbolic store
(`SqProtoS.storeOf_symStoreK`), so that the conditions and outputs of the symbolic run are those
of the real run. Only a hash query that finds a name of `a.k` has a symbolic output, which the
reduction cannot read; until such a query the real steps and the steps of the reduction agree
(`SqProtoS.stepSys_agree_simSys`), and the rule pays for the query by the formula `qryFml`.

## Main results

* `FunSig.symbK`, `STm.evalO`, `STm.runDet_evalO` — the symbolic signature at the keys `κ` and the
  evaluation over the INT-CTXT oracle, which computes it against the oracle at `κ`.
* `STm.mkTy`, `SqProtoS.instMkTy`, `SqProtoS.MkTyped`, `SqProtoS.KSites` — the typing of the
  message keys and the message-key sites of the key symbol.
* `SqProtoS.roize_sim`, `SqProtoS.inst_sim` — the threaded terms of a typed instance stand for
  their symbolic values.
* `SqProtoS.storeOf_symStoreK`, `SqProtoS.vals_sim` — the real store is the reading of the
  symbolic store, and the conditions and outputs are those of the symbolic run.
* `SqProtoS.stepO`, `SqProtoS.recRo`, `SqProtoS.roFml` — the step over the oracle, its record and
  the local formula: every successful decryption under a name of `a.k` that the step of an
  instance computes is at a ciphertext that an encryption under that name produced before.
* `qryFml`, `SqProtoS.holds_qryFmlS` — no executed hash query outputs a name of `a.k`, and the
  symbolic outputs are then clean.
* `SqProtoS.intCtxtRoRedFrom`, `SqProtoS.intCtxtRoRed` — the reduction.
* `intctxt_ro_ruleS` — `roFml` holds in `P.withRO d` with error
  `δ + IntCtxt_Advantage a.sch (P.intCtxtRoRed d a Z)`, `δ` the error of `qryFml`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

/-! ## Symbolic message keys -/

namespace SymMsg

variable {D : Type}

/-- The index `y` of the symbolic name `k[y]`, `none` at every other message. -/
def keyIdx (k : N.Sym) : SymMsg N D → Option (N.Idx k)
  | .name s (.inr y) => if h : s = k then some (h ▸ y) else none
  | _ => none

/-- The message that a symbolic message stands for as a key at the values `κ` of the names of
`k`: the name `k[y]` with the value `κ y` at the symbolic name `k[y]`, the lowering otherwise. -/
def keyReal (k : N.Sym) (κ : N.Idx k → N.Val k) (m : SymMsg N D) : Msg N D :=
  ((keyIdx k m).map fun y => .name k (κ y)).getD (lower m)

/-- A clean message or a symbolic name of `k`. -/
def KeyOK (k : N.Sym) (m : SymMsg N D) : Prop :=
  clean m = true ∨ ∃ y, m = .name k (.inr y)

/-- The symbolic name `k[y]` has the index `y`. -/
@[simp] theorem keyIdx_name (k : N.Sym) (y : N.Idx k) :
    keyIdx k (.name k (.inr y) : SymMsg N D) = some y := by
  simp [keyIdx]

/-- A clean message has no index. -/
theorem keyIdx_of_clean (k : N.Sym) {m : SymMsg N D} (h : clean m = true) : keyIdx k m = none := by
  rcases m with ⟨s, v | v⟩ | _ | _ | _ | _ <;> simp_all [keyIdx, clean]

/-- At the values of the names of `k` at `ν`, a clean message or a symbolic name of `k` stands
for its value as a key. -/
theorem real_eq_keyReal (ν : NameVal N) (k : N.Sym) {m : SymMsg N D} (h : KeyOK k m) :
    real ν m = keyReal k (ν k) m := by
  rcases h with h | ⟨y, rfl⟩
  · simp [keyReal, keyIdx_of_clean k h, real_of_clean ν h]
  · simp [keyReal, real]

end SymMsg

/-! ## The symbolic signature of an encryption spot -/

/-- The symbolic valuation of a spot: the names of the key symbol are symbolic. -/
def AdSpot.symVal (a : AdSpot N F) (ν : NameVal N) : NameVal N.symb :=
  NameVal.symb (fun s => decide (s = a.k)) ν

open Classical in
/-- **The symbolic signature of a spot at the keys `κ`**: the functions and hashes of `F` at the
lowered arguments, except that an encryption or a decryption of the spot under a symbolic name
`k[y]` takes the key `k[y]` with the value `κ y`. -/
noncomputable abbrev FunSig.symbK (F : FunSig N) (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) :
    FunSig N.symb where
  D := F.D
  Fn := F.Fn
  Hs := F.Hs
  fn f m := SymMsg.lift (F.fn f (SymMsg.lower m))
  hash h m w := SymMsg.lift (F.hash h (SymMsg.lower m)
    (if h = a.henc ∨ h = a.hdec then SymMsg.keyReal a.k κ w else SymMsg.lower w))

/-- The inclusion of a signature into the symbolic signature of a spot. -/
def SqSigMap.symbK (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) :
    SqSigMap N F N.symb (F.symbK a κ) where
  sym s := s
  idx _ i := i
  dat c := c
  fn f := f
  hs h := h

/-- Unfolding lemma of `SqSigMap.symbK` at a name symbol. -/
@[simp] theorem SqSigMap.symbK_sym (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (s : N.Sym) :
    (SqSigMap.symbK a κ).sym s = s := rfl
/-- Unfolding lemma of `SqSigMap.symbK` at an index. -/
@[simp] theorem SqSigMap.symbK_idx (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (s : N.Sym)
    (i : N.Idx s) : (SqSigMap.symbK a κ).idx s i = i := rfl
/-- Unfolding lemma of `SqSigMap.symbK` at a datum. -/
@[simp] theorem SqSigMap.symbK_dat (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (c : F.D) :
    (SqSigMap.symbK a κ).dat c = c := rfl
/-- Unfolding lemma of `SqSigMap.symbK` at a function symbol. -/
@[simp] theorem SqSigMap.symbK_fn (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (f : F.Fn) :
    (SqSigMap.symbK a κ).fn f = f := rfl
/-- Unfolding lemma of `SqSigMap.symbK` at a hash symbol. -/
@[simp] theorem SqSigMap.symbK_hs (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (h : F.Hs) :
    (SqSigMap.symbK a κ).hs h = h := rfl

namespace STm

variable {V : Type}

open Classical in
/-- **Evaluation over the INT-CTXT oracle with symbolic keys**, at the symbolic valuation `ν`, the
input `inp` and the values `ρ` of the variables: an encryption `enc(x, w)` or a decryption
`dec(c, w)` of the spot whose key `w` is a symbolic name `k[y]` is asked as the query `enc y () x`
or `dec y c`, every other function and hash is applied to the lowered arguments. -/
noncomputable def evalO (a : AdSpot N F) (ν : NameVal N.symb) (inp : SymMsg N F.D)
    (ρ : V → SymMsg N F.D) : STm N F V → OracleAdv a.Q (SqIcAns F) (SymMsg N F.D)
  | name s i => .ret (.name s (ν s i))
  | cst c => .ret (.dat c)
  | bool b => .ret (.bool b)
  | fn f t => (t.evalO a ν inp ρ).bind fun v => .ret (SymMsg.lift (F.fn f (SymMsg.lower v)))
  | hash h t u => (t.evalO a ν inp ρ).bind fun v => (u.evalO a ν inp ρ).bind fun w =>
      if h = a.henc ∨ h = a.hdec then
        match SymMsg.keyIdx a.k w with
        | some y =>
          if h = a.henc then
            .query (.enc y () (SymMsg.lower v)) fun r =>
              .ret (SymMsg.lift (r.elim id fun _ => .empty))
          else .query (.dec y (SymMsg.lower v)) fun r =>
            .ret (SymMsg.lift (r.elim (fun _ => .empty) fun o => o.getD a.fail))
        | none => .ret (SymMsg.lift (F.hash h (SymMsg.lower v) (SymMsg.lower w)))
      else .ret (SymMsg.lift (F.hash h (SymMsg.lower v) (SymMsg.lower w)))
  | pair t u => (t.evalO a ν inp ρ).bind fun v => (u.evalO a ν inp ρ).bind fun w =>
      .ret (.pair v w)
  | fst t => (t.evalO a ν inp ρ).bind fun v => .ret v.fst
  | snd t => (t.evalO a ν inp ρ).bind fun v => .ret v.snd
  | ite c t u => (c.evalO a ν inp ρ).bind fun v =>
      if v.isTrue then t.evalO a ν inp ρ else u.evalO a ν inp ρ
  | eq t u => (t.evalO a ν inp ρ).bind fun v => (u.evalO a ν inp ρ).bind fun w =>
      .ret (.bool (decide (v = w)))
  | input => .ret inp
  | var x => .ret (ρ x)

/-- **Evaluation against the real INT-CTXT oracle.** Against the oracle at the keys `κ`, the
evaluation over the oracle returns the value of the term over the symbolic signature at `κ`. -/
theorem runDet_evalO (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N.symb)
    (inp : SymMsg N F.D) (ρ : V → SymMsg N F.D) :
    ∀ (t : STm N F V) (s : IcRec (N.Idx a.k) (SqMsg F)), ∃ s',
      runDet (icStep a.sch κ fun _ => ()) (t.evalO a ν inp ρ) s =
        some ((t.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ, s') := by
  intro t
  induction t with
  | name s i => exact fun s₀ => ⟨s₀, rfl⟩
  | cst c => exact fun s₀ => ⟨s₀, rfl⟩
  | bool b => exact fun s₀ => ⟨s₀, rfl⟩
  | input => exact fun s₀ => ⟨s₀, rfl⟩
  | var x => exact fun s₀ => ⟨s₀, rfl⟩
  | fn f t ih =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := ih s₀
    exact ⟨s₁, by simp [evalO, runDet_bind, h₁, runDet, mapSig, eval]⟩
  | fst t ih =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := ih s₀
    exact ⟨s₁, by simp [evalO, runDet_bind, h₁, runDet, mapSig, eval]⟩
  | snd t ih =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := ih s₀
    exact ⟨s₁, by simp [evalO, runDet_bind, h₁, runDet, mapSig, eval]⟩
  | pair t u iht ihu =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := iht s₀
    obtain ⟨s₂, h₂⟩ := ihu s₁
    exact ⟨s₂, by simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval]⟩
  | eq t u iht ihu =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := iht s₀
    obtain ⟨s₂, h₂⟩ := ihu s₁
    exact ⟨s₂, by simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval]⟩
  | ite c t u ihc iht ihu =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := ihc s₀
    by_cases hc : ((c.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ).isTrue = true
    · obtain ⟨s₂, h₂⟩ := iht s₁
      exact ⟨s₂, by simp [evalO, runDet_bind, h₁, h₂, mapSig, eval, hc]⟩
    · obtain ⟨s₂, h₂⟩ := ihu s₁
      exact ⟨s₂, by simp [evalO, runDet_bind, h₁, h₂, mapSig, eval, hc]⟩
  | hash h t u iht ihu =>
    intro s₀
    obtain ⟨s₁, h₁⟩ := iht s₀
    obtain ⟨s₂, h₂⟩ := ihu s₁
    by_cases hh : h = a.henc ∨ h = a.hdec
    · cases hk : SymMsg.keyIdx a.k ((u.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ) with
      | none =>
        refine ⟨s₂, ?_⟩
        simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval, hh, hk,
          SymMsg.keyReal]
      | some y =>
        by_cases he : h = a.henc
        · subst he
          simp only [evalO, runDet_bind, h₁, h₂, Option.bind_some, ite_true, hk]
          simp [runDet, mapSig, eval, hk, SymMsg.keyReal, icStep, AdSpot.sch]
        · have hd : h = a.hdec := hh.resolve_left he
          subst hd
          simp only [evalO, runDet_bind, h₁, h₂, Option.bind_some, hk, he, ite_false]
          simp [runDet, mapSig, eval, hk, he, SymMsg.keyReal, icStep, AdSpot.getD_dec]
    · refine ⟨s₂, ?_⟩
      simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval, hh]

/-- **Evaluation of a term without names of the key symbol.** A term in which no name of `k`
occurs evaluates over the symbolic signature, at lifted input and variables, to the lift of its
value. -/
theorem eval_mapSig_symbK_lift (a : AdSpot N F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (t : STm N F V) (ht : ∀ y, t.occurs a.k y = false) :
    (t.mapSig (SqSigMap.symbK a (ν a.k))).eval (a.symVal ν) (SymMsg.lift inp)
        (fun x => SymMsg.lift (ρ x)) = SymMsg.lift (t.eval ν inp ρ) := by
  have hk' : ∀ m : SqMsg F, SymMsg.keyReal a.k (ν a.k) (SymMsg.lift m) = m := fun m => by
    simp [SymMsg.keyReal, SymMsg.keyIdx_of_clean a.k (SymMsg.clean_lift m)]
  induction t with
  | name s y =>
    have hs : s ≠ a.k := fun h => by subst h; simp [occurs] at ht
    simp [mapSig, eval, AdSpot.symVal, NameVal.symb, hs, SymMsg.lift]
  | fn f t ih =>
    simp only [mapSig, eval, SqSigMap.symbK_fn]
    rw [ih fun y => by simpa [occurs] using ht y]
    simp
  | hash h t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff] at ht
    simp only [mapSig, eval, SqSigMap.symbK_hs]
    rw [iht fun y => (ht y).1, ihu fun y => (ht y).2]
    simp [hk']
  | pair t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff] at ht
    simp only [mapSig, eval]
    rw [iht fun y => (ht y).1, ihu fun y => (ht y).2]
    rfl
  | fst t ih =>
    simp only [mapSig, eval]
    rw [ih fun y => by simpa [occurs] using ht y]
    cases t.eval ν inp ρ <;> rfl
  | snd t ih =>
    simp only [mapSig, eval]
    rw [ih fun y => by simpa [occurs] using ht y]
    cases t.eval ν inp ρ <;> rfl
  | ite c t u ihc iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff] at ht
    simp only [mapSig, eval]
    rw [ihc fun y => (ht y).1.1, iht fun y => (ht y).1.2, ihu fun y => (ht y).2,
      SymMsg.isTrue_lift]
    split <;> rfl
  | eq t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff] at ht
    simp only [mapSig, eval]
    rw [iht fun y => (ht y).1, ihu fun y => (ht y).2]
    exact congrArg (fun b => (SymMsg.lift (.bool b) : SymMsg N F.D))
      (decide_eq_decide.mpr SymMsg.lift_injective.eq_iff)
  | _ => rfl

/-- **The symbolic value of a term at the valuation `ν`**: its value over the symbolic signature at
the keys `ν a.k`, at the symbolic valuation, the lifted input and the symbolic values `ρ` of the
variables. -/
noncomputable def evalSym {W : Type} (a : AdSpot N F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : W → SymMsg N F.D) (u : STm N F W) : SymMsg N F.D :=
  (u.mapSig (SqSigMap.symbK a (ν a.k))).eval (a.symVal ν) (SymMsg.lift inp) ρ

section EvalS

variable {W : Type} (a : AdSpot N F) (ν : NameVal N) (inp : SqMsg F) (ρ : W → SymMsg N F.D)

/-- Unfolding lemma of `evalSym` at a name. -/
theorem evalSym_name (s : N.Sym) (y : N.Idx s) :
    evalSym a ν inp ρ (.name s y) = .name s (a.symVal ν s y) := rfl

/-- Unfolding lemma of `evalSym` at a function symbol. -/
theorem evalSym_fn (f : F.Fn) (t : STm N F W) :
    evalSym a ν inp ρ (.fn f t) = SymMsg.lift (F.fn f (SymMsg.lower (evalSym a ν inp ρ t))) := rfl

open Classical in
/-- Unfolding lemma of `evalSym` at a hash symbol. -/
theorem evalSym_hash (h : F.Hs) (t u : STm N F W) :
    evalSym a ν inp ρ (.hash h t u) = SymMsg.lift (F.hash h (SymMsg.lower (evalSym a ν inp ρ t))
      (if h = a.henc ∨ h = a.hdec then SymMsg.keyReal a.k (ν a.k) (evalSym a ν inp ρ u)
        else SymMsg.lower (evalSym a ν inp ρ u))) := rfl

/-- Unfolding lemma of `evalSym` at a pair. -/
theorem evalSym_pair (t u : STm N F W) :
    evalSym a ν inp ρ (.pair t u) = .pair (evalSym a ν inp ρ t) (evalSym a ν inp ρ u) := rfl

/-- Unfolding lemma of `evalSym` at a first projection. -/
theorem evalSym_fst (t : STm N F W) : evalSym a ν inp ρ (.fst t) = (evalSym a ν inp ρ t).fst := rfl

/-- Unfolding lemma of `evalSym` at a second projection. -/
theorem evalSym_snd (t : STm N F W) : evalSym a ν inp ρ (.snd t) = (evalSym a ν inp ρ t).snd := rfl

open Classical in
/-- Unfolding lemma of `evalSym` at a conditional. -/
theorem evalSym_ite (c t u : STm N F W) :
    evalSym a ν inp ρ (.ite c t u) =
      if (evalSym a ν inp ρ c).isTrue then evalSym a ν inp ρ t else evalSym a ν inp ρ u := rfl

open Classical in
/-- Unfolding lemma of `evalSym` at an equality test. -/
theorem evalSym_eq (t u : STm N F W) :
    evalSym a ν inp ρ (.eq t u) = .bool (decide (evalSym a ν inp ρ t = evalSym a ν inp ρ u)) := rfl

end EvalS

end STm

/-! ## The typing of the message keys -/

namespace STm

variable {V : Type}

/-- **The type of a term with message keys** of an instance of the action `b`, from the site
number `n`: `some (τ, n')`, with `n'` the site number after the term as `roize` numbers the
sites, when the term is typed, and `τ` whether its value may be a name of the key symbol. A site
of an oracle symbol `h` has clean arguments; a message-key site (`mk b n`) has a label that refines
a shape of `labs h` and may be a name of the key symbol, every other site has a label apart from
every shape of `labs h` and is clean. The key of an encryption or a decryption of the spot `a` may
be a name of the key symbol; every other argument is clean. -/
def mkTy [DecidableEq F.Hs] (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool)
    (labs : F.Hs → List LabShape) (b : A.Act) : STm N F V → ℕ → Option (Bool × ℕ)
  | name _ _, n => some (false, n)
  | cst _, n => some (false, n)
  | bool _, n => some (false, n)
  | fn _ t, n => (t.mkTy d a mk labs b n).bind fun r => if r.1 then none else some (false, r.2)
  | hash h t u, n => (t.mkTy d a mk labs b n).bind fun r₁ =>
      (u.mkTy d a mk labs b r₁.2).bind fun r₂ =>
        if d.isRO h then
          if !r₁.1 && !r₂.1 && (if mk b r₂.2 then (labs h).any fun L => t.labShape.refines L
              else (labs h).all fun L => t.labShape.apart L) then some (mk b r₂.2, r₂.2 + 1)
          else none
        else if !r₁.1 && (!r₂.1 || decide (h = a.henc) || decide (h = a.hdec)) then
          some (false, r₂.2)
        else none
  | pair t u, n => (t.mkTy d a mk labs b n).bind fun r₁ => (u.mkTy d a mk labs b r₁.2).bind
      fun r₂ => if r₁.1 || r₂.1 then none else some (false, r₂.2)
  | fst t, n => (t.mkTy d a mk labs b n).bind fun r => if r.1 then none else some (false, r.2)
  | snd t, n => (t.mkTy d a mk labs b n).bind fun r => if r.1 then none else some (false, r.2)
  | ite c t u, n => (c.mkTy d a mk labs b n).bind fun r₁ => (t.mkTy d a mk labs b r₁.2).bind
      fun r₂ => (u.mkTy d a mk labs b r₂.2).bind fun r₃ =>
        if r₁.1 || r₂.1 || r₃.1 then none else some (false, r₃.2)
  | eq t u, n => (t.mkTy d a mk labs b n).bind fun r₁ => (u.mkTy d a mk labs b r₁.2).bind
      fun r₂ => if r₁.1 || r₂.1 then none else some (false, r₂.2)
  | input, n => some (false, n)
  | var _, n => some (false, n)

end STm

namespace SqProtoS

/-- The types of the updates of the cells of the list `L` at the instance `(b, i)`, threaded as
in `roUpds`: the site number after them, when every update is clean. -/
def updsMkTy [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape) (b : A.Act) (i : A.Ix b) :
    List (CRef C) → ℕ → Option ℕ
  | [], n => some n
  | r :: rs, n =>
    match P.upd b i r with
    | none => updsMkTy P d a mk labs b i rs n
    | some u => (u.mkTy d a mk labs b n).bind fun r₁ =>
        if r₁.1 then none else updsMkTy P d a mk labs b i rs r₁.2

/-- The types of the condition, the output and the updates of the instance `(b, i)`, threaded as
in `roThread`, all clean. -/
noncomputable def instMkTy [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape) (b : A.Act)
    (i : A.Ix b) : Option ℕ :=
  ((P.cond b i).mkTy d a mk labs b 0).bind fun c => if c.1 then none else
    ((P.out b i).mkTy d a mk labs b c.2).bind fun o => if o.1 then none else
      P.updsMkTy d a mk labs b i (Finset.univ : Finset (CRef C)).toList o.2

/-- **Message keys read only by message-key sites.** In `P.withRO d` the names of the key symbol
of `a` are answers of message-key sites only, and the values of the message-key sites are used
only as keys of the encryptions and decryptions of `a`: the answer symbols do not occur in `P`,
and every instance is typed by `instMkTy`. -/
structure MkTyped [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape) : Prop where
  /-- The answer symbols do not occur in `P`. -/
  ansFree : P.AnsFree d
  /-- Every instance is typed. -/
  typed : ∀ b i, (P.instMkTy d a mk labs b i).isSome = true

/-- The key symbol of `a` is the answer symbol of message-key sites only: a site whose answer
symbol is the key symbol is a message-key site, no answer of a hash query is a name of it, and it
is the answer symbol of a site. -/
def KSites (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool) : Prop :=
  (∀ b n (hn : n < d.nsite), d.ans (.inl b) ⟨n, hn⟩ = a.k → mk b n = true) ∧
    (∀ n (hn : n < d.nsite), d.ans (.inr ()) ⟨n, hn⟩ ≠ a.k) ∧ ∃ b j, d.ans (.inl b) j = a.k

/-- The answer symbol of a message-key site `(b, j)` is the answer symbol of message-key sites
only. -/
theorem kSites_of_ans (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (b : A.Act)
    (j : Fin d.nsite) (hk : a.k = d.ans (.inl b) j) (hmk : mk b j = true) : KSites d a mk := by
  refine ⟨fun b' n hn h => ?_, fun n hn h => ?_, b, j, hk.symm⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (d.ans_inj (h.trans hk))
    obtain rfl := Sum.inl_injective h1
    have : n = j := congrArg Fin.val h2
    subst this
    exact hmk
  · exact Sum.inl_ne_inr (Prod.mk.inj (d.ans_inj (h.trans hk))).1.symm

/-- No name of the key symbol occurs in a term without answer names. -/
theorem occurs_key_eq_false {d : ROSpot N F A q} {a : AdSpot N F} {mk : A.Act → ℕ → Bool}
    (hks : KSites d a mk) {V : Type} (t : STm N F V) (ht : ∀ b j y, t.occurs (d.ans b j) y = false)
    (y : N.Idx a.k) : t.occurs a.k y = false := by
  obtain ⟨b, j, hb⟩ := hks.2.2
  have : ∀ (s : N.Sym) (y : N.Idx s), s = d.ans (.inl b) j → t.occurs s y = false := by
    rintro s y rfl
    exact ht _ _ y
  exact this _ y hb.symm

/-- **The table invariant of the symbolic run.** Every entry has a clean key and a clean value or
a symbolic name of the key symbol; an entry with a symbolic name has the key of a message-key
site: the tag of an oracle symbol `h` and a label fitting a shape of `labs h`. No value is a
clean name of the key symbol, and an entry whose value is a name of the answer symbol of the
site `j` of the action `b` has the key of an oracle symbol `h` with a label that fits a shape of
`labs h` when `mk b j` holds and fits none of them otherwise. -/
def MkTblInv (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool)
    (labs : F.Hs → List LabShape) (ν : NameVal N)
    (l : List (SymMsg N F.D × SymMsg N F.D)) : Prop :=
  ∀ x ∈ l, SymMsg.clean x.1 = true ∧ (SymMsg.clean x.2 = true ∨ (∃ y, x.2 = .name a.k (.inr y)) ∧
    ∃ h, d.isRO h = true ∧ ∃ lab kc, x.1 = .pair (SymMsg.lift ((d.tag h).eval ν .empty Empty.elim))
      (.pair lab kc) ∧ ∃ L ∈ labs h, LabShape.fits L lab) ∧
    (∀ v, x.2 ≠ .name a.k (.inl v)) ∧
    ∀ (b : A.Act) (j : Fin d.nsite) (v : N.symb.Val (d.ans (.inl b) j)),
      x.2 = .name (d.ans (.inl b) j) v → ∃ h, d.isRO h = true ∧ ∃ lab kc,
        x.1 = .pair (SymMsg.lift ((d.tag h).eval ν .empty Empty.elim)) (.pair lab kc) ∧
        (mk b j = true → ∃ L ∈ labs h, LabShape.fits L lab) ∧
        (mk b j = false → ∀ L ∈ labs h, ¬ LabShape.fits L lab)

/-- The reading of a symbolic table of the symbolic signature of a spot. -/
theorem real_tblMsgK (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N)
    (l : List (SymMsg N F.D × SymMsg N F.D)) :
    SymMsg.real ν (tblMsg (F := F.symbK a κ) l) = tblMsg (F := F) (l.map (SymMsg.realE ν)) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [tblMsg, SymMsg.real, ih, SymMsg.realE]

open Classical in
/-- The symbolic value of an upsert on a symbolic table. -/
theorem evalSym_tblUpsert {W : Type} (a : AdSpot N F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : W → SymMsg N F.D) (n : ℕ) (T K v : STm N F W) (l : List (SymMsg N F.D × SymMsg N F.D))
    (hT : STm.evalSym a ν inp ρ T = tblMsg (F := F.symbK a (ν a.k)) l) :
    STm.evalSym a ν inp ρ (STm.tblUpsert n T K v) =
      if ∃ e ∈ l.take n, e.1 = STm.evalSym a ν inp ρ K then tblMsg (F := F.symbK a (ν a.k)) l
      else tblMsg (F := F.symbK a (ν a.k))
        ((STm.evalSym a ν inp ρ K, STm.evalSym a ν inp ρ v) :: l) := by
  unfold STm.evalSym at hT ⊢
  rw [STm.mapSig_tblUpsert]
  exact STm.eval_tblUpsert_take (F := F.symbK a (ν a.k)) _ _ _ n _ _ _ l hT

open Classical in
/-- The symbolic value of a lookup on a symbolic table. -/
theorem evalSym_tblVal {W : Type} (a : AdSpot N F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : W → SymMsg N F.D) (n : ℕ) (T K : STm N F W) (l : List (SymMsg N F.D × SymMsg N F.D))
    (hT : STm.evalSym a ν inp ρ T = tblMsg (F := F.symbK a (ν a.k)) l) :
    STm.evalSym a ν inp ρ (STm.tblVal n T K) =
      (((l.take n).find? fun e => decide (e.1 = STm.evalSym a ν inp ρ K)).map Prod.snd).getD
        (.bool false) := by
  unfold STm.evalSym at hT ⊢
  rw [STm.mapSig_tblVal]
  exact STm.eval_tblVal_take (F := F.symbK a (ν a.k)) _ _ _ _ n _ l hT

/-- **A simulated table term** at the valuation `ν`, the input `inp` and the symbolic values `ρ`
of the cells: its symbolic value is a table of the invariant, and its value at the reading of the
cells is the reading of its symbolic value. -/
def TblSim {W : Type} (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool)
    (labs : F.Hs → List LabShape) (ν : NameVal N) (inp : SqMsg F) (ρ : W → SymMsg N F.D)
    (T : STm N F W) : Prop :=
  (∃ l, STm.evalSym a ν inp ρ T = tblMsg (F := F.symbK a (ν a.k)) l ∧
    MkTblInv d a mk labs ν l) ∧
    T.eval ν inp (fun r => SymMsg.real ν (ρ r)) = SymMsg.real ν (STm.evalSym a ν inp ρ T)

/-- **A simulated term** at the valuation `ν`, the input `inp` and the symbolic values `ρ` of the
cells: its value at the reading of the cells is the reading of its symbolic value, which is clean
or a symbolic name of the key symbol, and clean when `τ` is `false`. -/
def ValSim {W : Type} (a : AdSpot N F) (ν : NameVal N) (inp : SqMsg F) (ρ : W → SymMsg N F.D)
    (τ : Bool) (v : STm N F W) : Prop :=
  v.eval ν inp (fun r => SymMsg.real ν (ρ r)) = SymMsg.real ν (STm.evalSym a ν inp ρ v) ∧
    SymMsg.KeyOK a.k (STm.evalSym a ν inp ρ v) ∧
    (τ = false → SymMsg.clean (STm.evalSym a ν inp ρ v) = true)

open Classical in
/-- **A simulated lookup-or-insert.** On a simulated table term `T`, at a key `K` with a clean
symbolic value that it stands for and a value `v` that stands for its value, the upsert of
depth `n` is a simulated table term when the new entry satisfies the invariant, and the lookup of
depth `n + 1` after it stands for its value, which satisfies a predicate `G` of the clean messages
that holds at `v` and at the entries of `T` with the key `K`. -/
theorem site_sim {W : Type} (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool)
    (labs : F.Hs → List LabShape)
    (ν : NameVal N) (inp : SqMsg F) (ρ : W → SymMsg N F.D) (n : ℕ) (T K v : STm N F W)
    (l : List (SymMsg N F.D × SymMsg N F.D))
    (hTl : STm.evalSym a ν inp ρ T = tblMsg (F := F.symbK a (ν a.k)) l)
    (hinv : MkTblInv d a mk labs ν l)
    (hTr : T.eval ν inp (fun r => SymMsg.real ν (ρ r)) = SymMsg.real ν (STm.evalSym a ν inp ρ T))
    (hKc : SymMsg.clean (STm.evalSym a ν inp ρ K) = true)
    (hKr : K.eval ν inp (fun r => SymMsg.real ν (ρ r)) = SymMsg.real ν (STm.evalSym a ν inp ρ K))
    (hvr : v.eval ν inp (fun r => SymMsg.real ν (ρ r)) = SymMsg.real ν (STm.evalSym a ν inp ρ v))
    (hnew : MkTblInv d a mk labs ν [(STm.evalSym a ν inp ρ K, STm.evalSym a ν inp ρ v)])
    (G : SymMsg N F.D → Prop) (hG : ∀ m, SymMsg.clean m = true → G m)
    (hGv : G (STm.evalSym a ν inp ρ v)) (hGl : ∀ x ∈ l, x.1 = STm.evalSym a ν inp ρ K → G x.2) :
    TblSim d a mk labs ν inp ρ (STm.tblUpsert n T K v) ∧
      (STm.tblVal (n + 1) (STm.tblUpsert n T K v) K).eval ν inp
          (fun r => SymMsg.real ν (ρ r)) =
        SymMsg.real ν (STm.evalSym a ν inp ρ (STm.tblVal (n + 1) (STm.tblUpsert n T K v) K)) ∧
      G (STm.evalSym a ν inp ρ (STm.tblVal (n + 1) (STm.tblUpsert n T K v) K)) := by
  have hfaith : ∀ (L : List (SymMsg N F.D × SymMsg N F.D)), MkTblInv d a mk labs ν L →
      SymMsg.KeyFaith (F := F) ν L (STm.evalSym a ν inp ρ K) := fun L hL x hx he =>
    SymMsg.real_inj_of_clean ν (hL x hx).1 hKc he
  obtain ⟨l', hUs, hinv', hl'⟩ : ∃ l', STm.evalSym a ν inp ρ (STm.tblUpsert n T K v) =
      tblMsg (F := F.symbK a (ν a.k)) l' ∧ MkTblInv d a mk labs ν l' ∧
      ((∃ e ∈ l.take n, e.1 = STm.evalSym a ν inp ρ K) ∧ l' = l ∨
        (¬ ∃ e ∈ l.take n, e.1 = STm.evalSym a ν inp ρ K) ∧
          l' = (STm.evalSym a ν inp ρ K, STm.evalSym a ν inp ρ v) :: l) := by
    rw [evalSym_tblUpsert a ν inp ρ n T K v l hTl]
    by_cases hc : ∃ e ∈ l.take n, e.1 = STm.evalSym a ν inp ρ K
    · exact ⟨l, ite_eq_left hc, hinv, Or.inl ⟨hc, rfl⟩⟩
    · refine ⟨_, ite_eq_right hc, fun x hx => ?_, Or.inr ⟨hc, rfl⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnew _ List.mem_cons_self
      · exact hinv x hx
  have hTr' : T.eval ν inp (fun r => SymMsg.real ν (ρ r)) = tblMsg (l.map (SymMsg.realE ν)) := by
    rw [hTr, hTl, real_tblMsgK]
  have hUr : (STm.tblUpsert n T K v).eval ν inp (fun r => SymMsg.real ν (ρ r)) =
      tblMsg (l'.map (SymMsg.realE ν)) := by
    rw [STm.eval_tblUpsert_take _ _ _ n _ _ _ _ hTr']
    have hiff : (∃ e ∈ (l.map (SymMsg.realE (F := F) ν)).take n,
        e.1 = K.eval ν inp (fun r => SymMsg.real ν (ρ r))) ↔
        ∃ e ∈ l.take n, e.1 = STm.evalSym a ν inp ρ K := by
      rw [← List.map_take, hKr]
      exact SymMsg.exists_realE_iff (SymMsg.keyFaith_take (hfaith l hinv) n)
    rcases hl' with ⟨hc, rfl⟩ | ⟨hc, rfl⟩
    · exact ite_eq_left (hiff.mpr hc)
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), hKr, hvr]
      rfl
  have hfind := SymMsg.find?_realE (SymMsg.keyFaith_take (hfaith l' hinv') (n + 1))
  have hVs := evalSym_tblVal a ν inp ρ (n + 1) (STm.tblUpsert n T K v) K l' hUs
  refine ⟨⟨⟨l', hUs, hinv'⟩, by rw [hUr, hUs, real_tblMsgK]⟩, ?_, ?_⟩
  · rw [STm.eval_tblVal_take _ _ _ _ (n + 1) _ _ hUr, hVs]
    simp only [hKr]
    rw [← List.map_take, hfind]
    have hro : ∀ o : Option (SymMsg N F.D × SymMsg N F.D),
        ((o.map (SymMsg.realE (F := F) ν)).map Prod.snd).getD (.bool false) =
          SymMsg.real ν ((o.map Prod.snd).getD (.bool false)) := fun o => by
      cases o <;> rfl
    exact hro _
  · rw [hVs]
    have hGo : ∀ o : Option (SymMsg N F.D × SymMsg N F.D),
        (∀ e, o = some e → e ∈ l' ∧ e.1 = STm.evalSym a ν inp ρ K) →
          G ((o.map Prod.snd).getD (.bool false)) := by
      rintro (_ | e) ho
      · exact hG _ rfl
      · obtain ⟨hmem, he1⟩ := ho e rfl
        change G e.2
        rcases hl' with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact hGl e hmem he1
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hGv
          · exact hGl e hmem he1
    exact hGo _ fun e hf => ⟨List.mem_of_mem_take (List.mem_of_find?_eq_some hf),
      by simpa using List.find?_some hf⟩

/-- The symbolic value of a tag is the lift of its value. -/
theorem evalSym_tag (d : ROSpot N F A q) (a : AdSpot N F) (htag : d.TagConst) (ν : NameVal N)
    (h : F.Hs) {W : Type} (inp : SqMsg F) (ρ : W → SymMsg N F.D) :
    STm.evalSym a ν inp ρ ((d.tag h).bind (Empty.elim : Empty → STm N F W)) =
      SymMsg.lift ((d.tag h).eval ν .empty Empty.elim) := by
  unfold STm.evalSym
  rw [STm.mapSig_bind, STm.eval_bind]
  have he : (fun x : Empty => ((Empty.elim x : STm N F W).mapSig
      (SqSigMap.symbK a (ν a.k))).eval (a.symVal ν) (SymMsg.lift inp) ρ) =
      fun x => SymMsg.lift ((Empty.elim : Empty → SqMsg F) x) := funext fun x => x.elim
  rw [he, STm.eval_mapSig_symbK_lift a ν inp Empty.elim (d.tag h)
    (fun y => d.tag_occ h a.k y), htag]

/-- **The answer of a site.** The answer of the instance `x` at the site `n` stands for its
value, is clean or a symbolic name of the key symbol, and is clean unless the site is a
message-key site of an action instance. -/
theorem siteAns_sim (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool)
    (hks : KSites d a mk) (ν : NameVal N) (x : ((b : A.Act) × A.Ix b) ⊕ Fin q) (n : ℕ)
    {W : Type} (inp : SqMsg F) (ρ : W → SymMsg N F.D) :
    (d.siteAns (V := W) x n).eval ν inp (fun r => SymMsg.real ν (ρ r)) =
        SymMsg.real ν (STm.evalSym a ν inp ρ (d.siteAns x n)) ∧
      SymMsg.KeyOK a.k (STm.evalSym a ν inp ρ (d.siteAns x n)) ∧
      (SymMsg.clean (STm.evalSym a ν inp ρ (d.siteAns x n)) = false →
        ∃ b i, x = .inl ⟨b, i⟩ ∧ mk b n = true) := by
  have hname : ∀ (s : N.Sym) (y : N.Idx s), s = a.k →
      SymMsg.KeyOK a.k (.name s (.inr y) : SymMsg N F.D) := by
    rintro s y rfl
    exact Or.inr ⟨y, rfl⟩
  unfold ROSpot.siteAns
  split
  · rename_i hn
    by_cases hs : d.ans (ActSig.instAct x) ⟨n, hn⟩ = a.k
    · simp only [STm.evalSym, STm.mapSig, STm.eval, SqSigMap.symbK_sym, SqSigMap.symbK_idx,
        AdSpot.symVal, NameVal.symb, hs, decide_true, ↓reduceIte, SymMsg.real, SymMsg.clean,
        true_and]
      refine ⟨hname _ _ hs, fun _ => ?_⟩
      rcases x with ⟨b, i⟩ | k
      · exact ⟨b, i, rfl, hks.1 b n hn hs⟩
      · exact absurd hs (hks.2.1 n hn)
    · simp [STm.evalSym, STm.mapSig, STm.eval, AdSpot.symVal, NameVal.symb, hs, SymMsg.real,
        SymMsg.clean, SymMsg.KeyOK]
  · simp [STm.evalSym, STm.mapSig, STm.eval, SymMsg.real, SymMsg.clean, SymMsg.KeyOK]

/-- The answer of a site is not a clean name of the key symbol. -/
theorem evalSym_siteAns_ne_inl (d : ROSpot N F A q) (a : AdSpot N F) (ν : NameVal N)
    (x : ((b : A.Act) × A.Ix b) ⊕ Fin q) (n : ℕ) {W : Type} (inp : SqMsg F)
    (ρ : W → SymMsg N F.D) (w : N.Val a.k) :
    STm.evalSym a ν inp ρ (d.siteAns x n) ≠ .name a.k (.inl w) := by
  have key : ∀ (s : N.Sym) (y : N.Idx s),
      (.name s (a.symVal ν s y) : SymMsg N F.D) ≠ .name a.k (.inl w) := by
    intro s y h
    by_cases hs : s = a.k
    · subst hs
      simp [AdSpot.symVal, NameVal.symb] at h
    · exact hs (Msg.name.inj h).1
  unfold ROSpot.siteAns
  split
  · exact key _ _
  · intro h
    cases h

/-- An answer of the instance `x` at the site `n` that is a name has the answer symbol of the
action of `x` at `n`. -/
theorem evalSym_siteAns_eq_name (d : ROSpot N F A q) (a : AdSpot N F) (ν : NameVal N)
    (x : ((b : A.Act) × A.Ix b) ⊕ Fin q) (n : ℕ) {W : Type} (inp : SqMsg F)
    (ρ : W → SymMsg N F.D) (s : N.Sym) (v : N.symb.Val s)
    (h : STm.evalSym a ν inp ρ (d.siteAns x n) = .name s v) :
    ∃ hn : n < d.nsite, d.ans (ActSig.instAct x) ⟨n, hn⟩ = s := by
  unfold ROSpot.siteAns at h
  split at h
  · exact ⟨‹_›, (Msg.name.inj h).1⟩
  · cases h

/-- The shape of a term fits the symbolic value of its thread. -/
theorem fits_labShape_evalSym (d : ROSpot N F A q) (a : AdSpot N F) {W : Type}
    (site : ℕ → STm N F W) (ν : NameVal N) (inp : SqMsg F) (ρ : W → SymMsg N F.D)
    (t : STm N F W) (st : ℕ × STm N F W) :
    LabShape.fits t.labShape (STm.evalSym a ν inp ρ (t.roize d site st).1) := by
  induction t generalizing st with
  | bool b => rfl
  | pair t u iht ihu => exact ⟨_, _, rfl, iht st, ihu _⟩
  | _ => trivial

open Classical in
/-- **The simulated thread of a typed term.** From a site number and a simulated table term, the
thread of a typed term of the instance `(b, i)` reaches the site number of its type, a simulated
table term, and a term that its symbolic value stands for, of its type. -/
theorem roize_sim [DecidableEq F.Hs] (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape) (htag : d.TagConst)
    (hks : KSites d a mk) (ν : NameVal N) (b : A.Act) (i : A.Ix b) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SymMsg N F.D) (hρ : ∀ r, SymMsg.clean (ρ (CellSig.embRef r)) = true)
    (t : STm N F (CRef C)) :
    ∀ (st : ℕ × STm N F (CRef C.withTbl)) (τ : Bool) (n : ℕ),
      (∀ y, t.occurs a.k y = false) → t.mkTy d a mk labs b st.1 = some (τ, n) →
      TblSim d a mk labs ν inp ρ st.2 →
      ((liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st).2.1 = n ∧
        TblSim d a mk labs ν inp ρ ((liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st).2.2 ∧
        ValSim a ν inp ρ τ ((liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st).1 := by
  induction t with
  | name s y =>
    intro st τ n h0 hty hT
    simp only [STm.mkTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    have hs : s ≠ a.k := by
      rintro rfl
      have := h0 y
      simp [STm.occurs] at this
    refine ⟨rfl, hT, ?_⟩
    simp [ValSim, liftC, STm.bind, STm.roize, STm.evalSym_name, STm.eval, AdSpot.symVal,
      NameVal.symb, hs, SymMsg.real, SymMsg.KeyOK, SymMsg.clean]
  | cst c =>
    intro st τ n _ hty hT
    simp only [STm.mkTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, hT, rfl, Or.inl rfl, fun _ => rfl⟩
  | bool c =>
    intro st τ n _ hty hT
    simp only [STm.mkTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, hT, rfl, Or.inl rfl, fun _ => rfl⟩
  | input =>
    intro st τ n _ hty hT
    simp only [STm.mkTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, hT, (SymMsg.real_lift ν inp).symm, Or.inl (SymMsg.clean_lift inp),
      fun _ => SymMsg.clean_lift inp⟩
  | var r =>
    intro st τ n _ hty hT
    simp only [STm.mkTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, hT, rfl, Or.inl (hρ r), fun _ => hρ r⟩
  | fn f t ih =>
    intro st τ n h0 hty hT
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₀, n₀⟩, ht, hr⟩ := hty
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Bool.not_eq_true] at hc
    subst hc
    obtain ⟨c1, T1, V1, -, C1⟩ := ih st false n₀ (fun y => by simpa [STm.occurs] using h0 y) ht hT
    refine ⟨c1, T1, ?_, Or.inl (SymMsg.clean_lift _), fun _ => SymMsg.clean_lift _⟩
    simp only [liftC_fn, STm.roize, STm.eval, STm.evalSym_fn, SymMsg.real_lift, V1,
      SymMsg.real_of_clean ν (C1 rfl)]
  | fst t ih =>
    intro st τ n h0 hty hT
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₀, n₀⟩, ht, hr⟩ := hty
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Bool.not_eq_true] at hc
    subst hc
    obtain ⟨c1, T1, V1, -, C1⟩ := ih st false n₀ (fun y => by simpa [STm.occurs] using h0 y) ht hT
    have hc := SymMsg.clean_fst (C1 rfl)
    refine ⟨c1, T1, ?_, Or.inl hc, fun _ => hc⟩
    simp only [liftC_fst, STm.roize, STm.eval, STm.evalSym_fst, V1, SymMsg.real_fst]
  | snd t ih =>
    intro st τ n h0 hty hT
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₀, n₀⟩, ht, hr⟩ := hty
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Bool.not_eq_true] at hc
    subst hc
    obtain ⟨c1, T1, V1, -, C1⟩ := ih st false n₀ (fun y => by simpa [STm.occurs] using h0 y) ht hT
    have hc := SymMsg.clean_snd (C1 rfl)
    refine ⟨c1, T1, ?_, Or.inl hc, fun _ => hc⟩
    simp only [liftC_snd, STm.roize, STm.eval, STm.evalSym_snd, V1, SymMsg.real_snd]
  | pair t u iht ihu =>
    intro st τ n h0 hty hT
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, n₁⟩, ht, ⟨τ₂, n₂⟩, hu, hr⟩ := hty
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨c1, T1, V1, -, C1⟩ := iht st false n₁ (fun y => (h0 y).1) ht hT
    obtain ⟨c2, T2, V2, -, C2⟩ := ihu _ false n₂ (fun y => (h0 y).2) (by rw [c1]; exact hu) T1
    have hc : SymMsg.clean (STm.evalSym a ν inp ρ
        ((liftC (.pair t u)).roize d (d.siteAns (.inl ⟨b, i⟩)) st).1) = true := by
      simp [liftC_pair, STm.roize, STm.evalSym_pair, SymMsg.clean, C1 rfl, C2 rfl]
    refine ⟨c2, T2, ?_, Or.inl hc, fun _ => hc⟩
    simp only [liftC_pair, STm.roize, STm.eval, STm.evalSym_pair, V1, V2, SymMsg.real]
  | eq t u iht ihu =>
    intro st τ n h0 hty hT
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, n₁⟩, ht, ⟨τ₂, n₂⟩, hu, hr⟩ := hty
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨c1, T1, V1, -, C1⟩ := iht st false n₁ (fun y => (h0 y).1) ht hT
    obtain ⟨c2, T2, V2, -, C2⟩ := ihu _ false n₂ (fun y => (h0 y).2) (by rw [c1]; exact hu) T1
    refine ⟨c2, T2, ?_, Or.inl rfl, fun _ => rfl⟩
    simp only [liftC_eq, STm.roize, STm.eval, STm.evalSym_eq, V1, V2, SymMsg.real]
    exact congrArg Msg.bool (decide_eq_decide.mpr
      ⟨SymMsg.real_inj_of_clean ν (C1 rfl) (C2 rfl), fun h => h ▸ rfl⟩)
  | ite c t u ihc iht ihu =>
    intro st τ n h0 hty hT
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, n₁⟩, hc', ⟨τ₂, n₂⟩, ht, ⟨τ₃, n₃⟩, hu, hr⟩ := hty
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
    obtain ⟨c1, T1, V1, -, -⟩ := ihc st false n₁ (fun y => (h0 y).1.1) hc' hT
    obtain ⟨c2, T2, V2, -, C2⟩ := iht _ false n₂ (fun y => (h0 y).1.2) (by rw [c1]; exact ht) T1
    obtain ⟨c3, T3, V3, -, C3⟩ := ihu _ false n₃ (fun y => (h0 y).2) (by rw [c2]; exact hu) T2
    have hcl : SymMsg.clean (STm.evalSym a ν inp ρ
        ((liftC (.ite c t u)).roize d (d.siteAns (.inl ⟨b, i⟩)) st).1) = true := by
      simp only [liftC_ite, STm.roize, STm.evalSym_ite]
      split
      · exact C2 rfl
      · exact C3 rfl
    refine ⟨c3, T3, ?_, Or.inl hcl, fun _ => hcl⟩
    simp only [liftC_ite, STm.roize, STm.eval, STm.evalSym_ite, V1, SymMsg.isTrue_real]
    split
    · exact V2
    · exact V3
  | hash h t u iht ihu =>
    intro st τ n h0 hty hT
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0
    simp only [STm.mkTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, n₁⟩, ht, ⟨τ₂, n₂⟩, hu, hr⟩ := hty
    have hfit := fits_labShape_evalSym d a (d.siteAns (.inl ⟨b, i⟩)) ν inp ρ (liftC t) st
    rw [labShape_liftC] at hfit
    obtain ⟨c1, T1, V1⟩ := iht st τ₁ n₁ (fun y => (h0 y).1) ht hT
    obtain ⟨c2, T2, V2⟩ := ihu _ τ₂ n₂ (fun y => (h0 y).2) (by rw [c1]; exact hu) T1
    by_cases hro : d.isRO h = true
    · simp only [hro, ↓reduceIte] at hr
      rw [Option.ite_none_right_eq_some] at hr
      obtain ⟨hc, hr⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨⟨rfl, rfl⟩, hlab⟩ := hc
      rw [liftC_hash, STm.roize_hash_ro d _ h (liftC t) (liftC u) st hro]
      generalize (liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st = rt at c1 T1 V1 c2 T2 V2 hfit ⊢
      generalize (liftC u).roize d (d.siteAns (.inl ⟨b, i⟩)) rt.2 = rk at c2 T2 V2 ⊢
      subst c2
      obtain ⟨⟨l, hTl, hinv⟩, hTr⟩ := T2
      have hKs : STm.evalSym a ν inp ρ (STm.roKey d h rt.1 rk.1) =
          .pair (SymMsg.lift ((d.tag h).eval ν .empty Empty.elim))
            (.pair (STm.evalSym a ν inp ρ rt.1) (STm.evalSym a ν inp ρ rk.1)) := by
        simp only [STm.roKey, STm.evalSym_pair, evalSym_tag d a htag]
      have hKc : SymMsg.clean (STm.evalSym a ν inp ρ (STm.roKey d h rt.1 rk.1)) = true := by
        rw [hKs]
        simp [SymMsg.clean, V1.2.2 rfl, V2.2.2 rfl]
      have hKr : (STm.roKey d h rt.1 rk.1).eval ν inp (fun r => SymMsg.real ν (ρ r)) =
          SymMsg.real ν (STm.evalSym a ν inp ρ (STm.roKey d h rt.1 rk.1)) := by
        rw [hKs]
        simp only [STm.roKey, STm.eval]
        rw [eval_tag d htag ν ν h inp _, V1.1, V2.1]
        simp [SymMsg.real]
      obtain ⟨hvr, hvk, hvc⟩ := siteAns_sim d a mk hks ν (.inl ⟨b, i⟩) rk.2.1 inp ρ
      have hnew : MkTblInv d a mk labs ν [(STm.evalSym a ν inp ρ (STm.roKey d h rt.1 rk.1),
          STm.evalSym a ν inp ρ (d.siteAns (.inl ⟨b, i⟩) rk.2.1))] := by
        intro x hx
        rw [List.mem_singleton] at hx
        subst hx
        refine ⟨hKc, ?_, fun w => evalSym_siteAns_ne_inl d a ν _ _ inp ρ w,
          fun b' j v hv => ?_⟩
        · rcases hvk with hcl | ⟨y, hy⟩
          · exact Or.inl hcl
          · right
            obtain ⟨b', i', hx', hm⟩ := hvc (by rw [hy]; rfl)
            cases hx'
            rw [hm] at hlab
            simp only [↓reduceIte, List.any_eq_true] at hlab
            obtain ⟨L, hL, hr⟩ := hlab
            exact ⟨⟨y, hy⟩, h, hro, _, _, hKs, L, hL, LabShape.fits_of_refines _ _ hr _ hfit⟩
        · obtain ⟨hn, hs⟩ := evalSym_siteAns_eq_name d a ν _ _ inp ρ _ _ hv
          obtain ⟨h1, h2⟩ := Prod.mk.inj (d.ans_inj hs)
          obtain rfl : b = b' := Sum.inl_injective h1
          have hj : (j : ℕ) = rk.2.1 := congrArg Fin.val h2.symm
          rw [hj]
          refine ⟨h, hro, _, _, hKs, fun hm => ?_, fun hm => ?_⟩
          · rw [hm] at hlab
            simp only [↓reduceIte, List.any_eq_true] at hlab
            obtain ⟨L, hL, hr⟩ := hlab
            exact ⟨L, hL, LabShape.fits_of_refines _ _ hr _ hfit⟩
          · rw [hm] at hlab
            simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hlab
            exact fun L hL hf => LabShape.not_fits_of_apart _ _ (hlab L hL) _ hfit hf
      have hGl : ∀ x ∈ l, x.1 = STm.evalSym a ν inp ρ (STm.roKey d h rt.1 rk.1) →
          SymMsg.KeyOK a.k x.2 ∧ (mk b rk.2.1 = false → SymMsg.clean x.2 = true) := by
        intro x hx hx1
        obtain ⟨-, hx2, -, -⟩ := hinv x hx
        rcases hx2 with hcl | ⟨⟨y, hy⟩, h', hro', lab, kc, hkey, L, hL, hfL⟩
        · exact ⟨Or.inl hcl, fun _ => hcl⟩
        · refine ⟨Or.inr ⟨y, hy⟩, fun hm => ?_⟩
          exfalso
          rw [hx1, hKs] at hkey
          obtain ⟨htg, hrest⟩ := Msg.pair.inj hkey
          obtain ⟨hlab', -⟩ := Msg.pair.inj hrest
          have hh : h = h' := d.tag_inj h h' hro hro' ν (SymMsg.lift_injective htg)
          subst hh
          rw [hm] at hlab
          simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hlab
          exact LabShape.not_fits_of_apart _ _ (hlab L hL) _ hfit (by rw [hlab']; exact hfL)
      have hGv : SymMsg.KeyOK a.k (STm.evalSym a ν inp ρ (d.siteAns (.inl ⟨b, i⟩) rk.2.1)) ∧
          (mk b rk.2.1 = false →
            SymMsg.clean (STm.evalSym a ν inp ρ (d.siteAns (.inl ⟨b, i⟩) rk.2.1)) = true) := by
        refine ⟨hvk, fun hm => ?_⟩
        by_contra hcl
        obtain ⟨b', i', hx', hm'⟩ := hvc (by simpa using hcl)
        cases hx'
        rw [hm] at hm'
        exact absurd hm' Bool.false_ne_true
      obtain ⟨hU, hV, hG⟩ := site_sim d a mk labs ν inp ρ d.cap rk.2.2 (STm.roKey d h rt.1 rk.1)
        (d.siteAns (.inl ⟨b, i⟩) rk.2.1) l hTl hinv hTr hKc hKr hvr hnew
        (fun m => SymMsg.KeyOK a.k m ∧ (mk b rk.2.1 = false → SymMsg.clean m = true))
        (fun m hm => ⟨Or.inl hm, fun _ => hm⟩) hGv hGl
      exact ⟨rfl, hU, hV, hG.1, hG.2⟩
    · simp only [hro, Bool.false_eq_true, ↓reduceIte] at hr
      split_ifs at hr with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hc2⟩ := hc
      have hroz : (liftC (.hash h t u)).roize d (d.siteAns (.inl ⟨b, i⟩)) st =
          (.hash h ((liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st).1
            ((liftC u).roize d (d.siteAns (.inl ⟨b, i⟩))
              ((liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st).2).1,
            ((liftC u).roize d (d.siteAns (.inl ⟨b, i⟩))
              ((liftC t).roize d (d.siteAns (.inl ⟨b, i⟩)) st).2).2) := by
        simp [liftC_hash, STm.roize, hro]
      rw [hroz]
      refine ⟨c2, T2, ?_, Or.inl (SymMsg.clean_lift _), fun _ => SymMsg.clean_lift _⟩
      simp only [STm.eval, STm.evalSym_hash, SymMsg.real_lift, V1.1, V2.1,
        SymMsg.real_of_clean ν (V1.2.2 rfl)]
      split_ifs with hh
      · rw [SymMsg.real_eq_keyReal ν a.k V2.2.1]
      · rcases hc2 with (h2 | h2) | h2
        · rw [SymMsg.real_of_clean ν (V2.2.2 h2)]
        · exact absurd (Or.inl h2) hh
        · exact absurd (Or.inr h2) hh

/-- **The invariant of the symbolic cells**: the cells of `P` are clean and the table cell is a
table of the invariant. -/
def CellsInv (d : ROSpot N F A q) (a : AdSpot N F) (mk : A.Act → ℕ → Bool)
    (labs : F.Hs → List LabShape) (ν : NameVal N) (ρ : CRef C.withTbl → SymMsg N F.D) : Prop :=
  (∀ r, SymMsg.clean (ρ (CellSig.embRef r)) = true) ∧
    ∃ l, ρ C.roTbl = tblMsg (F := F.symbK a (ν a.k)) l ∧ MkTblInv d a mk labs ν l

/-- **The simulated thread of the typed updates.** -/
theorem roUpds_sim [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape) (htag : d.TagConst)
    (hks : KSites d a mk) (ν : NameVal N) (b : A.Act) (i : A.Ix b) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SymMsg N F.D) (hρ : ∀ r, SymMsg.clean (ρ (CellSig.embRef r)) = true)
    (hans : ∀ r u, P.upd b i r = some u → ∀ y, u.occurs a.k y = false) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) (n : ℕ),
      P.updsMkTy d a mk labs b i L st.1 = some n → TblSim d a mk labs ν inp ρ st.2 →
      (P.roUpds d b i L st).2.1 = n ∧ TblSim d a mk labs ν inp ρ (P.roUpds d b i L st).2.2 ∧
        ∀ r t, (P.roUpds d b i L st).1 r = some t → ValSim a ν inp ρ false t := by
  intro L
  induction L with
  | nil =>
    intro st n hty hT
    simp only [updsMkTy, Option.some.injEq] at hty
    subst hty
    exact ⟨rfl, hT, fun r t ht => by simp [roUpds_nil] at ht⟩
  | cons r rs ih =>
    intro st n hty hT
    cases hu : P.upd b i r with
    | none =>
      simp only [updsMkTy, hu] at hty
      simp only [roUpds_cons, hu]
      exact ih st n hty hT
    | some u =>
      simp only [updsMkTy, hu, Option.bind_eq_some_iff] at hty
      obtain ⟨⟨τ, n₁⟩, hty1, hrest⟩ := hty
      cases τ
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrest
        obtain ⟨c1, T1, V1⟩ := roize_sim d a mk labs htag hks ν b i inp ρ hρ u st false n₁
          (hans r u hu) hty1 hT
        obtain ⟨c2, T2, V2⟩ := ih _ n (by rw [c1]; exact hrest) T1
        simp only [roUpds_cons, hu]
        refine ⟨c2, T2, fun r' t ht => ?_⟩
        by_cases hr : r' = r
        · subst hr
          simp only [ite_true, Option.some.injEq] at ht
          subst ht
          exact V1
        · simp only [hr, ite_false] at ht
          exact V2 r' t ht
      · simp at hrest

/-- **The simulated thread of a typed instance**: its condition, output and updates are simulated
terms, clean, and its final table term is a simulated table term. -/
theorem thread_sim [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    (b : A.Act) (i : A.Ix b) (inp : SqMsg F) (ρ : CRef C.withTbl → SymMsg N F.D)
    (hρ : CellsInv d a mk labs ν ρ) :
    ValSim a ν inp ρ false (P.roThread d b i).1.1 ∧
      ValSim a ν inp ρ false (P.roThread d b i).1.2.1 ∧
      (∀ r t, (P.roThread d b i).1.2.2 r = some t → ValSim a ν inp ρ false t) ∧
      TblSim d a mk labs ν inp ρ (P.roThread d b i).2.2 := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hP.typed b i)
  simp only [instMkTy, Option.bind_eq_some_iff] at hn
  obtain ⟨⟨τc, nc⟩, hc, hr⟩ := hn
  cases τc
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨τo, no⟩, ho, hu⟩ := hr
    cases τo
    · simp only [Bool.false_eq_true, ↓reduceIte] at hu
      obtain ⟨l, hl, hinv⟩ := hρ.2
      have hT0 : TblSim d a mk labs ν inp ρ (.var C.roTbl) := ⟨⟨l, hl, hinv⟩, rfl⟩
      obtain ⟨c1, T1, V1⟩ := roize_sim d a mk labs htag hks ν b i inp ρ hρ.1 (P.cond b i)
        (0, .var C.roTbl) false nc (occurs_key_eq_false hks _ (hP.ansFree.cond b i)) hc hT0
      obtain ⟨c2, T2, V2⟩ := roize_sim d a mk labs htag hks ν b i inp ρ hρ.1 (P.out b i) _
        false no (occurs_key_eq_false hks _ (hP.ansFree.out b i)) (by rw [c1]; exact ho) T1
      obtain ⟨-, T3, V3⟩ := roUpds_sim P d a mk labs htag hks ν b i inp ρ hρ.1
        (fun r u hu => occurs_key_eq_false hks _ (fun b' j y => hP.ansFree.upd b i r u b' j y hu))
        _ _ n (by rw [c2]; exact hu) T2
      rw [roThread_eq]
      exact ⟨V1, V2, V3, T3⟩
    · simp at hu
  · simp at hr

/-- **The simulated instance.** The condition, the output and the updates of an instance of
`P.withRO d` are simulated: the condition and the updates of the cells of `P` are clean, the
output of an instance of `P` is clean, and the update of the table cell is a simulated table
term. -/
theorem inst_sim [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    (b : (A.withRO q).Act) (i : (A.withRO q).Ix b) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SymMsg N F.D) (hρ : CellsInv d a mk labs ν ρ) :
    ValSim a ν inp ρ false ((P.withRO d).cond b i) ∧
      ValSim a ν inp ρ b.isRight ((P.withRO d).out b i) ∧
      (∀ r t, (P.withRO d).upd b i (CellSig.embRef r) = some t → ValSim a ν inp ρ false t) ∧
      ∀ t, (P.withRO d).upd b i C.roTbl = some t → TblSim d a mk labs ν inp ρ t := by
  rcases b with b | u
  · obtain ⟨V1, V2, V3, T3⟩ := thread_sim P d a mk labs hP htag hks ν b i inp ρ hρ
    refine ⟨V1, V2, fun r t ht => V3 r t ht, fun t ht => ?_⟩
    obtain rfl : (P.roThread d b i).2.2 = t := Option.some.inj ht
    exact T3
  · cases u
    obtain ⟨l, hl, hinv⟩ := hρ.2
    obtain ⟨hvr, hvk, hvc⟩ := siteAns_sim d a mk hks ν (.inr i) 0 inp ρ
    have hvcl : SymMsg.clean (STm.evalSym a ν inp ρ (d.siteAns (.inr i) 0)) = true := by
      by_contra hc
      obtain ⟨b', i', hx, -⟩ := hvc (by simpa using hc)
      cases hx
    obtain ⟨hU, hV, hG⟩ := site_sim d a mk labs ν inp ρ d.cap (.var C.roTbl) .input
      (d.siteAns (.inr i) 0) l hl hinv rfl (SymMsg.clean_lift inp) (SymMsg.real_lift ν inp).symm
      hvr (fun x hx => by
        rw [List.mem_singleton] at hx
        subst hx
        refine ⟨SymMsg.clean_lift inp, Or.inl hvcl,
          fun w => evalSym_siteAns_ne_inl d a ν _ _ inp ρ w, fun b' j v hv => ?_⟩
        obtain ⟨_, hs⟩ := evalSym_siteAns_eq_name d a ν _ _ inp ρ _ _ hv
        exact absurd (Prod.mk.inj (d.ans_inj hs)).1 Sum.inr_ne_inl)
      (SymMsg.KeyOK a.k) (fun m hm => Or.inl hm) hvk (fun x hx _ => by
        rcases (hinv x hx).2.1 with hc | ⟨hy, -⟩
        · exact Or.inl hc
        · exact Or.inr hy)
    refine ⟨⟨rfl, Or.inl rfl, fun _ => rfl⟩, ⟨hV, hG, fun h => by cases h⟩,
      (fun r t ht => by cases ht), fun t ht => ?_⟩
    obtain rfl : roQuery d i = t := Option.some.inj ht
    exact hU

/-! ## The symbolic store -/

/-- The protocol at the random oracle over the symbolic signature of the spot at the keys
`ν a.k`. -/
noncomputable abbrev symProto (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) : SqProtoS N.symb (F.symbK a (ν a.k)) (A.withRO q) C.withTbl :=
  (P.withRO d).mapSig (SqSigMap.symbK a (ν a.k))

/-- **The symbolic store** after a history: the store of `symProto` at the symbolic valuation
along the history with lifted inputs. -/
noncomputable def symStoreK (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (h : SqHist F (A.withRO q)) : SqStore (F.symbK a (ν a.k)) C.withTbl :=
  (P.symProto d a ν).storeOf (a.symVal ν) (h.map liftEntry)

/-- The symbolic value of an initial term is the lift of its value. -/
theorem init_symb (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk) (ν : NameVal N)
    (r : CRef C.withTbl) :
    (((P.withRO d).init r).mapSig (SqSigMap.symbK a (ν a.k))).eval (a.symVal ν) .empty
        Empty.elim = SymMsg.lift (((P.withRO d).init r).eval ν .empty Empty.elim) := by
  have h := STm.eval_mapSig_symbK_lift a ν (.empty : SqMsg F) Empty.elim ((P.withRO d).init r)
    (by
      rcases r with ⟨c | u, x⟩
      · exact occurs_key_eq_false hks _ (fun b j y => hP.init ⟨c, x⟩ b j y)
      · intro y
        rfl)
  have he : (fun x : Empty => SymMsg.lift ((Empty.elim : Empty → SqMsg F) x)) =
      (Empty.elim : Empty → SymMsg N F.D) := funext fun x => x.elim
  rw [he] at h
  exact h

/-- The value of a cell stands for the value of the symbolic cell. -/
theorem cellVal_sim (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk) (ν : NameVal N)
    (w : SqStore F C.withTbl) (ws : SqStore (F.symbK a (ν a.k)) C.withTbl)
    (hw : ∀ r, w r = (ws r).map (SymMsg.real ν)) :
    (P.withRO d).cellVal ν w =
      fun r => SymMsg.real ν ((P.symProto d a ν).cellVal (a.symVal ν) ws r) := by
  funext r
  unfold cellVal
  rw [hw r]
  cases ws r with
  | none =>
    simp only [Option.map_none, Option.getD_none, symProto, SqProtoS.mapSig]
    rw [init_symb P d a mk hP hks ν r, SymMsg.real_lift]
  | some m => rfl

/-- **The updates of a step, read symbolically.** At a store standing for a symbolic store of the
invariant, the updated store stands for the updated symbolic store, which satisfies the
invariant. -/
theorem updStore_sim [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    (w : SqStore F C.withTbl) (ws : SqStore (F.symbK a (ν a.k)) C.withTbl)
    (hw : ∀ r, w r = (ws r).map (SymMsg.real ν))
    (hinv : CellsInv d a mk labs ν ((P.symProto d a ν).cellVal (a.symVal ν) ws))
    (b : (A.withRO q).Act) (i : (A.withRO q).Ix b) (inp : SqMsg F) :
    (∀ r, (P.withRO d).updStore ν w b i inp r =
        ((P.symProto d a ν).updStore (a.symVal ν) ws b i (SymMsg.lift inp) r).map
          (SymMsg.real ν)) ∧
      CellsInv d a mk labs ν ((P.symProto d a ν).cellVal (a.symVal ν)
        ((P.symProto d a ν).updStore (a.symVal ν) ws b i (SymMsg.lift inp))) := by
  have hcv := cellVal_sim P d a mk hP.ansFree hks ν w ws hw
  obtain ⟨-, -, Hemb, Htbl⟩ := inst_sim P d a mk labs hP htag hks ν b i inp _ hinv
  refine ⟨fun r => ?_, fun r => ?_, ?_⟩
  · rcases r with ⟨c | u, x⟩
    · cases hu : (P.withRO d).upd b i ⟨.inl c, x⟩ with
      | none => simp [updStore, SqProtoS.mapSig, hu, hw]
      | some t =>
        simp only [updStore, SqProtoS.mapSig, hu, Option.map_some]
        rw [hcv]
        exact congrArg some (Hemb ⟨c, x⟩ t hu).1
    · cases u
      cases x
      cases hu : (P.withRO d).upd b i ⟨.inr (), ()⟩ with
      | none => simp [updStore, SqProtoS.mapSig, hu, hw]
      | some t =>
        simp only [updStore, SqProtoS.mapSig, hu, Option.map_some]
        rw [hcv]
        exact congrArg some (Htbl t hu).2
  · rw [cellVal_updStore]
    cases hu : (P.withRO d).upd b i (CellSig.embRef r) with
    | none =>
      simp only [SqProtoS.mapSig, hu, Option.map_none]
      exact hinv.1 r
    | some t =>
      simp only [SqProtoS.mapSig, hu, Option.map_some]
      exact (Hemb r t hu).2.2 rfl
  · rw [cellVal_updStore]
    cases hu : (P.withRO d).upd b i C.roTbl with
    | none =>
      simp only [SqProtoS.mapSig, hu, Option.map_none]
      exact hinv.2
    | some t =>
      simp only [SqProtoS.mapSig, hu, Option.map_some]
      exact (Htbl t hu).1

/-- **The real store stands for the symbolic store.** Along every history, the store of
`P.withRO d` is the reading of the symbolic store, which satisfies the invariant. -/
theorem storeOf_symStoreK [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N) :
    ∀ h : SqHist F (A.withRO q),
      (∀ r, (P.withRO d).storeOf ν h r = (P.symStoreK d a ν h r).map (SymMsg.real ν)) ∧
        CellsInv d a mk labs ν ((P.symProto d a ν).cellVal (a.symVal ν) (P.symStoreK d a ν h))
  | [] => by
    refine ⟨fun _ => rfl, fun r => ?_, [], ?_, fun x hx => by simp at hx⟩
    · change SymMsg.clean ((((P.withRO d).init (CellSig.embRef r)).mapSig
        (SqSigMap.symbK a (ν a.k))).eval (a.symVal ν) .empty Empty.elim) = true
      rw [init_symb P d a mk hP.ansFree hks ν]
      exact SymMsg.clean_lift _
    · rfl
  | x :: h => by
    obtain ⟨ih1, ih2⟩ := storeOf_symStoreK P d a mk labs hP htag hks ν h
    have hst : P.symStoreK d a ν (x :: h) = if x.exec then
        (P.symProto d a ν).updStore (a.symVal ν) (P.symStoreK d a ν h) x.act x.ix
          (SymMsg.lift x.inp) else P.symStoreK d a ν h := rfl
    rw [hst]
    by_cases hx : x.exec = true
    · simp only [storeOf, hx, ↓reduceIte]
      exact updStore_sim P d a mk labs hP htag hks ν _ _ ih1 ih2 x.act x.ix x.inp
    · simp only [storeOf, hx, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih1, ih2⟩

/-- **The condition and the output of a step, read symbolically.** After every history, the
condition of an instance is its symbolic condition, and its output is the reading of its
symbolic output, which is clean or a symbolic name of the key symbol, and clean at an instance
of `P`. -/
theorem vals_sim [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    (h : SqHist F (A.withRO q)) (b : (A.withRO q).Act) (i : (A.withRO q).Ix b)
    (inp : SqMsg F) :
    (P.withRO d).condVal ν ((P.withRO d).storeOf ν h) b i inp =
        (P.symProto d a ν).condVal (a.symVal ν) (P.symStoreK d a ν h) b i (SymMsg.lift inp) ∧
      (P.withRO d).outVal ν ((P.withRO d).storeOf ν h) b i inp =
        SymMsg.real ν ((P.symProto d a ν).outVal (a.symVal ν) (P.symStoreK d a ν h) b i
          (SymMsg.lift inp)) ∧
      SymMsg.KeyOK a.k ((P.symProto d a ν).outVal (a.symVal ν) (P.symStoreK d a ν h) b i
        (SymMsg.lift inp)) ∧
      (b.isRight = false → SymMsg.clean ((P.symProto d a ν).outVal (a.symVal ν)
        (P.symStoreK d a ν h) b i (SymMsg.lift inp)) = true) := by
  obtain ⟨h1, h2⟩ := storeOf_symStoreK P d a mk labs hP htag hks ν h
  have hcv := cellVal_sim P d a mk hP.ansFree hks ν _ _ h1
  obtain ⟨V1, V2, -, -⟩ := inst_sim P d a mk labs hP htag hks ν b i inp _ h2
  refine ⟨?_, ?_, V2.2.1, V2.2.2⟩
  · unfold condVal
    rw [hcv, V1.1, SymMsg.isTrue_real]
    rfl
  · unfold outVal
    rw [hcv, V2.1]
    rfl

/-! ## Steps over the INT-CTXT oracle -/

/-- The cells of a symbolic store at the valuation `ν`: the assigned value, or the lift of the
initial value. -/
noncomputable def symCell (P : SqProtoS N F A C) (d : ROSpot N F A q) (ν : NameVal N)
    (ws : SqStore F.symb C.withTbl) (r : CRef C.withTbl) : SymMsg N F.D :=
  (ws r).getD (SymMsg.lift (((P.withRO d).init r).eval ν .empty Empty.elim))

/-- The updates of `(b, i)` over the oracle, for the cells of the list `L`. -/
noncomputable def updO (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (ws : SqStore F.symb C.withTbl) (b : (A.withRO q).Act)
    (i : (A.withRO q).Ix b) (inp : SqMsg F) :
    List (CRef C.withTbl) → OracleAdv a.Q (SqIcAns F) (SqStore F.symb C.withTbl)
  | [] => .ret ws
  | r :: L => (P.updO d a ν ws b i inp L).bind fun ws' => match (P.withRO d).upd b i r with
    | some t => (t.evalO a (a.symVal ν) (SymMsg.lift inp) (P.symCell d ν ws)).bind fun v =>
        .ret (Function.update ws' r (some v))
    | none => .ret ws'

open Classical in
/-- **One activation over the INT-CTXT oracle** at the valuation `ν`: the step of `P.withRO d`
at the symbolic store, with the terms evaluated by `STm.evalO`; the output is the lowering of the
symbolic output. -/
noncomputable def stepO (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (t : SqHist F (A.withRO q) × SqStore F.symb C.withTbl)
    (e : SqEv F (A.withRO q)) :
    OracleAdv a.Q (SqIcAns F) ((SqHist F (A.withRO q) × SqStore F.symb C.withTbl) × SqOut F) :=
  if (P.withRO d).Enabled t.1 e.act e.ix then
    (((P.withRO d).cond e.act e.ix).evalO a (a.symVal ν) (SymMsg.lift e.inp)
        (P.symCell d ν t.2)).bind fun c =>
      if histExec t.1 && c.isTrue then
        (((P.withRO d).out e.act e.ix).evalO a (a.symVal ν) (SymMsg.lift e.inp)
            (P.symCell d ν t.2)).bind fun o =>
          (P.updO d a ν t.2 e.act e.ix e.inp Finset.univ.toList).bind fun w =>
            .ret ((⟨e.act, e.ix, e.inp, true, SymMsg.lower o⟩ :: t.1, w), (true, SymMsg.lower o))
      else .ret ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2), (false, .empty))
  else .ret (t, (false, .empty))

open Classical in
/-- **The symbolic step** at the valuation `ν`: the step `stepKS` of `symProto` at the symbolic
store, with the lowered symbolic output in the history. -/
noncomputable def stepSym (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (t : SqHist F (A.withRO q) × SqStore F.symb C.withTbl)
    (e : SqEv F (A.withRO q)) : (SqHist F (A.withRO q) × SqStore F.symb C.withTbl) × SqOut F :=
  if (P.withRO d).Enabled t.1 e.act e.ix then
    ((⟨e.act, e.ix, e.inp,
        histExec t.1 && (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix (SymMsg.lift e.inp),
        if histExec t.1 && (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix
          (SymMsg.lift e.inp) then
          SymMsg.lower ((P.symProto d a ν).outVal (a.symVal ν) t.2 e.act e.ix (SymMsg.lift e.inp))
        else .empty⟩ :: t.1,
      if histExec t.1 && (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix
        (SymMsg.lift e.inp) then
        (P.symProto d a ν).updStore (a.symVal ν) t.2 e.act e.ix (SymMsg.lift e.inp)
      else t.2),
      (histExec t.1 && (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix (SymMsg.lift e.inp),
        if histExec t.1 && (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix
          (SymMsg.lift e.inp) then
          SymMsg.lower ((P.symProto d a ν).outVal (a.symVal ν) t.2 e.act e.ix (SymMsg.lift e.inp))
        else .empty))
  else (t, (false, .empty))

/-- The symbolic valuation does not read the names of the key symbol. -/
theorem symVal_hide (a : AdSpot N F) (ν : NameVal N) : a.symVal (a.hide ν) = a.symVal ν := by
  funext s y
  by_cases hs : s = a.k
  · subst hs
    simp [AdSpot.symVal, NameVal.symb]
  · simp [AdSpot.symVal, NameVal.symb, hs, a.hide_of_ne ν hs]

/-- At the hidden valuation, the cells of a symbolic store are those of `symProto`. -/
theorem symCell_hide (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk) (ν : NameVal N)
    (ws : SqStore F.symb C.withTbl) :
    P.symCell d (a.hide ν) ws = (P.symProto d a ν).cellVal (a.symVal ν) ws := by
  funext r
  have hinit : ((P.withRO d).init r).eval (a.hide ν) .empty Empty.elim =
      ((P.withRO d).init r).eval ν .empty Empty.elim := by
    refine STm.eval_congr _ _ _ fun s y hy => ?_
    have hs : s ≠ a.k := by
      rintro rfl
      rcases r with ⟨c | u, x⟩
      · rw [occurs_key_eq_false hks ((P.withRO d).init ⟨.inl c, x⟩)
          (fun b j y => hP.init ⟨c, x⟩ b j y) y] at hy
        exact Bool.false_ne_true hy
      · simp [withRO, STm.occurs] at hy
    exact congrFun (a.hide_of_ne ν hs) y
  simp only [symCell, cellVal, symProto, SqProtoS.mapSig, hinit,
    init_symb P d a mk hP hks ν r]

open Classical in
/-- The updates over the oracle against the real oracle: for a list without repetition, the
symbolic store with the cells of the list updated. -/
theorem runDet_updO (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk) (ν : NameVal N)
    (ws : SqStore F.symb C.withTbl) (b : (A.withRO q).Act) (i : (A.withRO q).Ix b)
    (inp : SqMsg F) :
    ∀ L : List (CRef C.withTbl), L.Nodup → ∀ s, ∃ s', runDet (icStep a.sch (ν a.k) fun _ => ())
      (P.updO d a (a.hide ν) ws b i inp L) s =
        some (fun r => if r ∈ L then (P.symProto d a ν).updStore (a.symVal ν) ws b i
          (SymMsg.lift inp) r else ws r, s') := by
  intro L
  induction L with
  | nil => intro _ s; exact ⟨s, by simp [updO, runDet]⟩
  | cons r L ih =>
    intro hL s
    obtain ⟨hr, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨s₁, h₁⟩ := ih hL s
    cases hu : (P.withRO d).upd b i r with
    | none =>
      refine ⟨s₁, ?_⟩
      simp only [updO, runDet_bind, h₁, Option.bind_some, hu, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [hr, updStore, SqProtoS.mapSig, hu]
      · simp [hr']
    | some t =>
      obtain ⟨s₂, h₂⟩ := STm.runDet_evalO a (ν a.k) (a.symVal (a.hide ν)) (SymMsg.lift inp)
        (P.symCell d (a.hide ν) ws) t s₁
      refine ⟨s₂, ?_⟩
      simp only [updO, runDet_bind, h₁, Option.bind_some, hu, h₂, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [updStore, SqProtoS.mapSig, hu, symVal_hide, symCell_hide P d a mk hP hks ν]
      · simp [hr']

open Classical in
/-- **A step against the real INT-CTXT oracle** is the symbolic step. -/
theorem runDet_stepO (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk) (ν : NameVal N)
    (t : SqHist F (A.withRO q) × SqStore F.symb C.withTbl) (e : SqEv F (A.withRO q))
    (s : IcRec (N.Idx a.k) (SqMsg F)) :
    ∃ s', runDet (icStep a.sch (ν a.k) fun _ => ()) (P.stepO d a (a.hide ν) t e) s =
      some (P.stepSym d a ν t e, s') := by
  unfold stepO stepSym
  by_cases he : (P.withRO d).Enabled t.1 e.act e.ix
  · simp only [he, ↓reduceIte]
    obtain ⟨s₁, h₁⟩ := STm.runDet_evalO a (ν a.k) (a.symVal (a.hide ν)) (SymMsg.lift e.inp)
      (P.symCell d (a.hide ν) t.2) _ s
    rw [runDet_bind, h₁, Option.bind_some]
    simp only [symVal_hide, symCell_hide P d a mk hP hks ν] at h₁ ⊢
    have hX : ((((P.withRO d).cond e.act e.ix).mapSig (SqSigMap.symbK a (ν a.k))).eval
        (a.symVal ν) (SymMsg.lift e.inp) ((P.symProto d a ν).cellVal (a.symVal ν) t.2)).isTrue =
        (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix (SymMsg.lift e.inp) := rfl
    rw [hX]
    by_cases hb : (histExec t.1 && (P.symProto d a ν).condVal (a.symVal ν) t.2 e.act e.ix
      (SymMsg.lift e.inp)) = true
    · obtain ⟨s₂, h₂⟩ := STm.runDet_evalO a (ν a.k) (a.symVal ν) (SymMsg.lift e.inp)
        ((P.symProto d a ν).cellVal (a.symVal ν) t.2) ((P.withRO d).out e.act e.ix) s₁
      obtain ⟨s₃, h₃⟩ := runDet_updO P d a mk hP hks ν t.2 e.act e.ix e.inp
        Finset.univ.toList (Finset.nodup_toList _) s₂
      refine ⟨s₃, ?_⟩
      simp only [hb, ↓reduceIte, runDet_bind, h₂, Option.bind_some, h₃, runDet]
      simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte, outVal]
      rfl
    · refine ⟨s₁, ?_⟩
      simp [hb, runDet]
  · exact ⟨s, by simp [he, runDet]⟩

/-! ## The record and the formulas -/

/-- The record of the INT-CTXT oracle after a history at the valuation `ν`, the newest entry
first: each entry replays the program of its step at the symbolic store of the history before
it. -/
noncomputable def recRo (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) : SqHist F (A.withRO q) → IcRec (N.Idx a.k) (SqMsg F)
  | [] => ([], false)
  | x :: h => ((runDet (icStep a.sch (ν a.k) fun _ => ())
      (P.stepO d a (a.hide ν) (h, P.symStoreK d a ν h) ⟨x.act, x.ix, x.inp⟩)
        (P.recRo d a ν h)).map Prod.snd).getD (P.recRo d a ν h)

/-- **The local formula of INT-CTXT at oracle answers.** At the instance `x` with the history
`pre` before it, every decryption `dec(c, k[y])` under a name of the key symbol that the step of
`x` computes at the symbolic store and that succeeds is at a ciphertext `c` that an encryption
under `k[y]` produced before it: in an earlier instance, or earlier at `x`. -/
noncomputable def roFml (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (pre : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  !(((runDet (icStep a.sch (ν a.k) fun _ => ())
      (P.stepO d a (a.hide ν) (pre, P.symStoreK d a ν pre) ⟨x.act, x.ix, x.inp⟩)
        ((P.recRo d a ν pre).1, false)).map fun y => y.2.2).getD false)

/-- The flag of the record after an entry is the flag before it or the failure of the formula
at the entry. -/
theorem recRo_cons_flag (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (x : Entry (A.withRO q) (SqMsg F)) (h : SqHist F (A.withRO q)) :
    (P.recRo d a ν (x :: h)).2 = ((P.recRo d a ν h).2 || !P.roFml d a ν h x) := by
  have hf := runDet_icStep_flag a.sch (ν a.k) (fun _ => ())
    (P.stepO d a (a.hide ν) (h, P.symStoreK d a ν h) ⟨x.act, x.ix, x.inp⟩) (P.recRo d a ν h).1
    (P.recRo d a ν h).2
  rw [Prod.mk.eta] at hf
  simp only [recRo, roFml, hf, Bool.not_not]
  cases runDet (icStep a.sch (ν a.k) fun _ => ())
    (P.stepO d a (a.hide ν) (h, P.symStoreK d a ν h) ⟨x.act, x.ix, x.inp⟩)
      ((P.recRo d a ν h).1, false) <;> simp

/-- A history falsifying the formula at some entry has a set flag. -/
theorem recRo_of_locBadH (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) : ∀ h : SqHist F (A.withRO q),
      locBadH (P.roFml d a) (some ν, h) = true → (P.recRo d a ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    rw [recRo_cons_flag, Bool.or_eq_true]
    simp only [locBadH, List.any_cons, Bool.or_eq_true, List.any_eq_true] at H
    rcases H with H | ⟨y, hy, H⟩
    · rw [histBefore_cons_self] at H
      exact Or.inr H
    · by_cases hyx : y = x
      · subst hyx
        rw [histBefore_cons_self] at H
        exact Or.inr H
      · rw [histBefore_cons_of_ne h hyx] at H
        refine Or.inl (ih ?_)
        simp only [locBadH, List.any_eq_true]
        exact ⟨y, hy, H⟩

/-- **The formula of the symbolic outputs**: the symbolic output of an executed instance is
clean. -/
noncomputable def qryFmlS (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (pre : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  !(x.exec && !SymMsg.clean ((P.symProto d a ν).outVal (a.symVal ν) (P.symStoreK d a ν pre)
    x.act x.ix (SymMsg.lift x.inp)))

end SqProtoS

open Classical in
/-- **No hash query outputs a name of `k`**: the output of an executed hash query of
`A.withRO q` is not a name of the symbol `k`. -/
noncomputable def qryFml {A : ActSig} (k : N.Sym) (_ν : NameVal N) (_pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  match x.act with
  | .inl _ => true
  | .inr _ => !decide (x.exec = true ∧ ∃ v, x.out = .name k v)

namespace SqProtoS

/-- **The hash queries read no message key.** If no executed hash query outputs a name of the
key symbol, the symbolic outputs are clean, with the same error. -/
theorem holds_qryFmlS [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk)
    {δ : SqBound F (A.withRO q)} (hq : SqHoldsHS (P.withRO d) (qryFml a.k) δ) :
    SqHoldsHS (P.withRO d) (P.qryFmlS d a) δ := by
  refine SqHoldsHS.weaken_reach hq fun ν pre x hR hφ => ?_
  obtain ⟨-, -, hx⟩ := hR.cons_inv x pre rfl
  obtain ⟨-, hout, hok, hcl⟩ := vals_sim P d a mk labs hP htag hks ν pre x.act x.ix x.inp
  by_contra hc
  have hc' : (x.exec && !SymMsg.clean ((P.symProto d a ν).outVal (a.symVal ν)
      (P.symStoreK d a ν pre) x.act x.ix (SymMsg.lift x.inp))) = true := by
    simpa [qryFmlS] using hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc'
  obtain ⟨hex, hnc⟩ := hc'
  rcases hok with hok | ⟨y, hy⟩
  · rw [hok] at hnc
    exact Bool.noConfusion hnc
  · rcases x with ⟨b | u, i, inp, ex, out⟩
    · exact absurd (hcl rfl) (by rw [hnc]; exact Bool.false_ne_true)
    · simp only at hex hout hy
      subst hex
      have hxe := congrArg Entry.exec hx
      have hxo := congrArg Entry.out hx
      simp only [stepEntry] at hxe hxo
      rw [← hxe] at hxo
      simp only [↓reduceIte] at hxo
      simp only [qryFml, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_exists] at hφ
      exact hφ trivial _ (by rw [hxo, hout, hy]; rfl)

/-! ## The reduction -/

/-- The protocol over the INT-CTXT oracle: its state is a valuation, the history and the
symbolic store, each step runs `stepO` at the valuation of the state, and `ν` is the initial
valuation. -/
noncomputable def oprotRo (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) :
    OProt (NameVal N × (SqHist F (A.withRO q) × StoreBox F.symb C.withTbl))
      (SqEv F (A.withRO q)) (SqOut F) a.Q (SqIcAns F) where
  init := (ν, ([], ⟨fun _ => none⟩))
  step t e := (P.stepO d a t.1 (t.2.1, t.2.2.get) e).bind fun p =>
    .ret ((t.1, (p.1.1, ⟨p.1.2⟩)), p.2)

/-- `reduce` reads the protocol over the oracle only through its steps, which do not depend on
the initial valuation. -/
theorem reduce_oprotRo (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν ν' : NameVal N) {ζ : Type} (Z : Strat ζ (SqEv F (A.withRO q)) (SqOut F))
    (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.oprotRo d a ν).reduce Z dist n z t h = (P.oprotRo d a ν').reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [oprotRo]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_oprotRo P d a ν ν' Z dist n z₂ p.1 h₂

/-- The reduction from the initial states `init`: it draws the names `ν` and runs the
environment `Z` against the protocol over the INT-CTXT oracle from the state `init ν`; its
output is `true` unless `Z` fails. -/
noncomputable def intCtxtRoRedFrom (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F (A.withRO q)) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F (A.withRO q) × StoreBox F.symb C.withTbl)) :
    OracleAdv a.Q (SqIcAns F) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.oprotRo d a (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
      Z.input.rounds Z.input.init (init ν) Z.heap

/-- **The INT-CTXT reduction at oracle answers**: it draws the names, hides those of the key
symbol, and runs the environment `Z` against the protocol at the random oracle over the INT-CTXT
oracle, with the names of the key symbol symbolic; its output is `true` unless `Z` fails. -/
noncomputable def intCtxtRoRed (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F (A.withRO q)) (SqOut F)) ζ) :
    OracleAdv a.Q (SqIcAns F) Bool :=
  P.intCtxtRoRedFrom d a Z fun ν => (P.oprotRo d a (a.hide ν)).init

/-- The flags of the protocol over the real INT-CTXT oracle, averaged over the valuations, are at
most the INT-CTXT advantage of the reduction. -/
theorem sum_prBad_plug_le (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F (A.withRO q)) (SqOut F)) ζ) :
    ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad ((P.oprotRo d a (a.hide ν)).plug (icOracle a.sch (ν a.k) fun _ => ()) ([], false))
          (fun st => st.2.2) Z ≤
      IntCtxt_Advantage a.sch (P.intCtxtRoRed d a Z) := by
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : IcRec (N.Idx a.k) (SqMsg F) => s.2) rfl
      (fun s q x hx hs => icOracle_stick _ _ _ s q x hx hs) Z) _).trans (le_of_eq ?_)
  simp_rw [P.reduce_oprotRo d a (a.hide _) (Classical.arbitrary _)]
  refine (SqProto.sum_update_eq a.k (Classical.arbitrary _)
    fun κ ν₁ => ((OracleAdv.run (icOracle a.sch κ fun _ => ())
      ((P.oprotRo d a (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
        Z.input.rounds Z.input.init (ν₁, ([], ⟨fun _ => none⟩)) Z.heap)
        ([], false)).map fun x => x.2.2) true).trans ?_
  rw [intCtxt_Advantage_unit]
  simp only [intCtxtRoRed, intCtxtRoRedFrom, AdSpot.hide, OracleAdv.run_rand,
    PMF.map_bind, PMF.bind_apply, PMF.uniformFintype_apply, tsum_fintype, oprotRo]

/-! ## The simulation -/

/-- The symbolic step at the store of the history, as a system over the histories and stores of
`P.withRO d`: the history of the symbolic step with the store of `P.withRO d` after it. -/
noncomputable def simSys (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) :
    Sys (SqHist F (A.withRO q) × SqStore F C.withTbl) (SqEv F (A.withRO q)) (SqOut F) where
  init := ([], fun _ => none)
  step t e := SPComp.pure (((P.stepSym d a ν (t.1, P.symStoreK d a ν t.1) e).1.1,
      (P.withRO d).storeOf ν (P.stepSym d a ν (t.1, P.symStoreK d a ν t.1) e).1.1),
    (P.stepSym d a ν (t.1, P.symStoreK d a ν t.1) e).2)

/-- The symbolic step from the symbolic store of a history reaches the symbolic store of the
history after it. -/
theorem stepSym_symStoreK (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (h : SqHist F (A.withRO q)) (e : SqEv F (A.withRO q)) :
    (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.2 =
      P.symStoreK d a ν (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1 := by
  unfold stepSym
  split <;> rfl

/-- **The simulation against the real INT-CTXT oracle.** At the valuation `ν`, the run of the
symbolic steps with the flag of the record has the bad event of the protocol over the real
INT-CTXT oracle at the hidden valuation, with the record as the oracle state. -/
theorem prBad_simSys_eq_plug (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk) (ν : NameVal N)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F (A.withRO q)) (SqOut F)) ζ) :
    prBad (P.simSys d a ν) (fun t => (P.recRo d a ν t.1).2) Z =
      prBad ((P.oprotRo d a (a.hide ν)).plug (icOracle a.sch (ν a.k) fun _ => ()) ([], false))
        (fun st => st.2.2) Z := by
  refine prBad_eq_of_stepMap (P.simSys d a ν)
    ((P.oprotRo d a (a.hide ν)).plug (icOracle a.sch (ν a.k) fun _ => ()) ([], false))
    (fun t => ((a.hide ν, (t.1, (⟨P.symStoreK d a ν t.1⟩ : StoreBox F.symb C.withTbl))),
        P.recRo d a ν t.1)) (fun t => (P.recRo d a ν t.1).2) (fun st => st.2.2) rfl ?_
    (fun _ => rfl) Z
  rintro ⟨h, w⟩ e
  obtain ⟨s', hs⟩ := P.runDet_stepO d a mk hP hks ν (h, P.symStoreK d a ν h) e (P.recRo d a ν h)
  have hrun : OracleAdv.run (icOracle a.sch (ν a.k) fun _ => ())
      ((P.oprotRo d a (a.hide ν)).step (a.hide ν, (h, ⟨P.symStoreK d a ν h⟩)) e)
        (P.recRo d a ν h) =
      PMF.pure (((a.hide ν, ((P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1,
        ⟨(P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.2⟩)),
        (P.stepSym d a ν (h, P.symStoreK d a ν h) e).2), s') := by
    apply run_pure_of_runDet
    simp only [oprotRo, runDet_bind, hs, Option.bind_some, runDet]
  have hrec : P.recRo d a ν (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1 = s' := by
    have hev : (⟨e.act, e.ix, e.inp⟩ : SqEv F (A.withRO q)) = e := rfl
    by_cases he : (P.withRO d).Enabled h e.act e.ix
    · simp only [stepSym, he, ↓reduceIte, recRo, hev, hs, Option.map_some, Option.getD_some]
    · have e1 : (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1 = h := by simp [stepSym, he]
      have e2 : P.stepO d a (a.hide ν) (h, P.symStoreK d a ν h) e =
          .ret ((h, P.symStoreK d a ν h), (false, .empty)) := by simp [stepO, he]
      rw [e2] at hs
      simp only [runDet, Option.some.injEq, Prod.mk.injEq] at hs
      rw [e1, ← hs.2]
  simp [simSys, OProt.plugStep, hrun, sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind, hrec,
    stepSym_symStoreK]

open Classical in
/-- **The real step and the symbolic step agree** at the store of a history, unless both new
histories have an entry whose symbolic output is not clean. -/
theorem stepKS_eq_simSys [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    (h : SqHist F (A.withRO q)) (e : SqEv F (A.withRO q)) :
    (P.withRO d).stepKS ν (h, (P.withRO d).storeOf ν h) e =
        (((P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1,
          (P.withRO d).storeOf ν (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1),
          (P.stepSym d a ν (h, P.symStoreK d a ν h) e).2) ∨
      locBadH (P.qryFmlS d a)
          (some ν, ((P.withRO d).stepKS ν (h, (P.withRO d).storeOf ν h) e).1.1) = true ∧
        locBadH (P.qryFmlS d a) (some ν, (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1) =
          true := by
  obtain ⟨hc, ho, -, -⟩ := vals_sim P d a mk labs hP htag hks ν h e.act e.ix e.inp
  unfold stepKS stepSym
  by_cases he : (P.withRO d).Enabled h e.act e.ix
  · simp only [he, ↓reduceIte]
    rw [hc]
    by_cases hx : (histExec h && (P.symProto d a ν).condVal (a.symVal ν) (P.symStoreK d a ν h)
      e.act e.ix (SymMsg.lift e.inp)) = true
    · by_cases hcl : SymMsg.clean ((P.symProto d a ν).outVal (a.symVal ν) (P.symStoreK d a ν h)
        e.act e.ix (SymMsg.lift e.inp)) = true
      · left
        simp only [hx, ↓reduceIte, ho, SymMsg.real_of_clean ν hcl]
        simp [storeOf]
      · right
        constructor <;> simp [locBadH, qryFmlS, hx, hcl]
    · left
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      simp [storeOf]
  · left
    simp [he]

/-- **The real steps and the symbolic steps agree until a symbolic output is not clean**: from a
state with the store of its history and a good bad predicate, the steps of `stepSys` and of
`simSys` agree after the transitions into bad states are discarded, for every bad predicate that
holds when a symbolic output is not clean and fails only at the store of the history. -/
theorem stepSys_agree_simSys [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    (B : SqHist F (A.withRO q) × SqStore F C.withTbl → Bool)
    (hqb : ∀ t, locBadH (P.qryFmlS d a) (some ν, t.1) = true → B t = true)
    (hsb : ∀ t, B t = false → t.2 = (P.withRO d).storeOf ν t.1)
    (t : SqHist F (A.withRO q) × SqStore F C.withTbl) (e : SqEv F (A.withRO q))
    (ht : B t = false) :
    SPComp.bind (((P.withRO d).stepSys ν).step t e) (goodK B) =
      SPComp.bind ((P.simSys d a ν).step t e) (goodK B) := by
  rcases t with ⟨h, w⟩
  have hw : w = (P.withRO d).storeOf ν h := hsb _ ht
  subst hw
  rw [SqProtoS.stepSys_step]
  simp only [simSys]
  rcases P.stepKS_eq_simSys d a mk labs hP htag hks ν h e with heq | ⟨hb1, hb2⟩
  · rw [heq]
  · have hB1 := hqb ((P.withRO d).stepKS ν (h, (P.withRO d).storeOf ν h) e).1 hb1
    have hB2 := hqb ((P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1,
      (P.withRO d).storeOf ν (P.stepSym d a ν (h, P.symStoreK d a ν h) e).1.1) hb2
    simp only [SPComp.pure_bind, goodK, hB1, hB2, ↓reduceIte]

open Classical in
/-- **The bound at a valuation.** The bad event of `roFml` in the steps of `P.withRO d` at `ν`
is at most that of the flag of the protocol over the real INT-CTXT oracle plus that of
`qryFmlS`. -/
theorem prBad_roFml_le [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk) (ν : NameVal N)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F (A.withRO q)) (SqOut F)) ζ) :
    prBad ((P.withRO d).stepSys ν) (fun t => locBadH (P.roFml d a) (some ν, t.1)) Z ≤
      prBad ((P.oprotRo d a (a.hide ν)).plug (icOracle a.sch (ν a.k) fun _ => ()) ([], false))
          (fun st => st.2.2) Z +
        prBad ((P.withRO d).stepSys ν) (fun t => locBadH (P.qryFmlS d a) (some ν, t.1)) Z := by
  set S := (P.withRO d).stepSys ν
  set T := P.simSys d a ν
  have hS0 : prBad S (fun t => !decide (t.2 = (P.withRO d).storeOf ν t.1)) Z = 0 :=
    DetFunc.prBad_eq_zero_of_inv S _ ((P.withRO d).stepKS ν) (fun _ _ => rfl)
      (fun t => t.2 = (P.withRO d).storeOf ν t.1) rfl
      (fun t e ht => by
        rcases t with ⟨h, w⟩
        simp only at ht
        subst ht
        exact (P.withRO d).stepKS_storeOf ν h e)
      (fun t ht => by simp [ht]) Z
  have hT0 : prBad T (fun t => !decide (t.2 = (P.withRO d).storeOf ν t.1)) Z = 0 :=
    DetFunc.prBad_eq_zero_of_inv T _ (fun t e => (((P.stepSym d a ν (t.1, P.symStoreK d a ν t.1)
      e).1.1, (P.withRO d).storeOf ν (P.stepSym d a ν (t.1, P.symStoreK d a ν t.1) e).1.1),
      (P.stepSym d a ν (t.1, P.symStoreK d a ν t.1) e).2)) (fun _ _ => rfl)
      (fun t => t.2 = (P.withRO d).storeOf ν t.1) rfl (fun _ _ _ => rfl)
      (fun t ht => by simp [ht]) Z
  have e1 := prBad_eq_of_goodK_eq S T
    (fun t => locBadH (P.roFml d a) (some ν, t.1) ||
      (locBadH (P.qryFmlS d a) (some ν, t.1) || !decide (t.2 = (P.withRO d).storeOf ν t.1))) rfl
    (fun _ _ => SPComp.pure_noFail _) (fun _ _ => SPComp.pure_noFail _)
    (P.stepSys_agree_simSys d a mk labs hP htag hks ν _ (fun t h => by simp [h])
      (fun t h => by simp at h; exact h.2.2)) Z
  have e2 := prBad_eq_of_goodK_eq S T
    (fun t => locBadH (P.qryFmlS d a) (some ν, t.1) ||
      !decide (t.2 = (P.withRO d).storeOf ν t.1)) rfl
    (fun _ _ => SPComp.pure_noFail _) (fun _ _ => SPComp.pure_noFail _)
    (P.stepSys_agree_simSys d a mk labs hP htag hks ν _ (fun t h => by simp [h])
      (fun t h => by simp at h; exact h.2)) Z
  have h1 : prBad T (fun t => locBadH (P.roFml d a) (some ν, t.1)) Z ≤
      prBad ((P.oprotRo d a (a.hide ν)).plug (icOracle a.sch (ν a.k) fun _ => ()) ([], false))
        (fun st => st.2.2) Z :=
    (prBad_mono T (fun t h => P.recRo_of_locBadH d a ν t.1 h) Z).trans
      (le_of_eq (P.prBad_simSys_eq_plug d a mk hP.ansFree hks ν Z))
  have h2 : prBad T (fun t => locBadH (P.qryFmlS d a) (some ν, t.1) ||
      !decide (t.2 = (P.withRO d).storeOf ν t.1)) Z ≤
      prBad S (fun t => locBadH (P.qryFmlS d a) (some ν, t.1)) Z := by
    rw [← e2]
    refine (prBad_or_le S _ _ Z).trans (le_of_eq ?_)
    rw [hS0, add_zero]
  calc prBad S (fun t => locBadH (P.roFml d a) (some ν, t.1)) Z
      ≤ prBad S (fun t => locBadH (P.roFml d a) (some ν, t.1) ||
          (locBadH (P.qryFmlS d a) (some ν, t.1) ||
            !decide (t.2 = (P.withRO d).storeOf ν t.1))) Z :=
        prBad_mono S (fun t h => by simp [h]) Z
    _ = prBad T (fun t => locBadH (P.roFml d a) (some ν, t.1) ||
          (locBadH (P.qryFmlS d a) (some ν, t.1) ||
            !decide (t.2 = (P.withRO d).storeOf ν t.1))) Z := e1
    _ ≤ prBad T (fun t => locBadH (P.roFml d a) (some ν, t.1)) Z +
          prBad T (fun t => locBadH (P.qryFmlS d a) (some ν, t.1) ||
            !decide (t.2 = (P.withRO d).storeOf ν t.1)) Z := prBad_or_le T _ _ Z
    _ ≤ _ := add_le_add h1 h2

end SqProtoS

open Classical in
/-- **INT-CTXT at random-oracle answers.** Let the site `j` of the action `b` of `P.withRO d`
answer with the names of the key symbol of `a`, `a.k = d.ans (inl b) j`, a message-key site of
`mk`, and let `P` be typed by `mk` and `labs` (`MkTyped`): the answer symbols do not occur in `P`,
only the message-key sites read a table entry whose value is a name of `a.k`, and their values are
used only as keys of the encryptions and decryptions of `a`. If the tags of the oracle read no
input and no executed hash query outputs a name of `a.k` except with error `δ` (`qryFml`), then at
every instance every successful decryption under a name of `a.k` is at a ciphertext that an
encryption under that name produced before it (`roFml`), except with error `δ` plus the INT-CTXT
advantage of the reduction `intCtxtRoRed` against the deterministic scheme `a.sch`. -/
theorem intctxt_ro_ruleS [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape) (b : A.Act)
    (j : Fin d.nsite) (hk : a.k = d.ans (.inl b) j) (hmk : mk b j = true)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) {δ : SqBound F (A.withRO q)}
    (hq : SqHoldsHS (P.withRO d) (qryFml a.k) δ) :
    SqHoldsHS (P.withRO d) (P.roFml d a) fun ζ Z =>
      δ ζ Z + IntCtxt_Advantage a.sch (P.intCtxtRoRed d a Z) := by
  have hks := SqProtoS.kSites_of_ans d a mk b j hk hmk
  have hqS := SqProtoS.holds_qryFmlS P d a mk labs hP htag hks hq
  intro ζ Z
  rw [(P.withRO d).prBad_sysS_eq (fun s => locBadH (P.roFml d a) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  have hδ := hqS ζ Z
  rw [(P.withRO d).prBad_sysS_eq (fun s => locBadH (P.qryFmlS d a) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z] at hδ
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (P.prBad_roFml_le d a mk labs hP htag hks ν Z) _).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [add_comm]
  exact add_le_add hδ (P.sum_prBad_plug_le d a Z)

end CatCrypt.Crypto.SquirrelLogic

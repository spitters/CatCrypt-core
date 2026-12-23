/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.IntCtxt

/-!
# The INT-CTXT rule for deterministic authenticated encryption with associated data

Ciphertext integrity of a deterministic authenticated encryption `enc(⟨m, ad⟩, k[i])` whose
plaintext carries the associated data, over protocols with cells. In a protocol in which the
names of symbol `k` occur only as the keys of encryptions `enc(x, k[i])` and decryptions
`dec(c, k[i])`, every successful decryption is at a ciphertext that an earlier encryption under
the same key produced, except with the multi-key INT-CTXT advantage (`IntCtxt_Advantage`) of an
explicit reduction against the scheme of the spot, whose randomness type is `Unit`. The argument
of an encryption is any term in position form, so the pair `⟨m, ad⟩` of a message and its
associated data is one instance.

## Main results

* `AdSpot`, `AdSpot.sch` — the encryption, decryption and failure of a function signature with a
  key symbol, and its scheme, deterministic (`Unit` randomness).
* `STm.AdPos`, `SqProtoS.AdPos` — the position condition.
* `STm.evalAd`, `SqProtoS.stepAd`, `STm.runDet_evalAd`, `SqProtoS.runDet_stepAd` — evaluation and
  steps with every encryption and decryption under `k` asked of the oracle; against the real
  oracle they compute the value and the step at the valuation.
* `SqProtoS.recAd`, `SqProtoS.adFml` — the record of a history and the local formula.
* `SqProtoS.oprotAd`, `SqProtoS.prBad_withKey_eq_oprotAd` — the protocol over the oracle and the
  bad event of the record at a valuation as the bad event of the oracle state.
* `SqProtoS.intCtxtAdRedFrom`, `SqProtoS.intCtxtAdRed` — the reduction from given initial states
  and its instance: it draws the names, with a fixed value for those of `k`, and runs the
  environment against the protocol over the oracle.
* `intCtxt_Advantage_unit` — the game at the randomness type `Unit` draws the keys only.
* `intctxt_ad_ruleS` — `adFml` holds with error `IntCtxt_Advantage d.sch (P.intCtxtAdRed d Z)`.
* `Examples.AdTest.adProto_ctxt` — a test: a sender of `enc(⟨m, ad⟩, k)` and a receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-- An encryption spot with associated data: the name symbol `k` of the keys, the hash symbols of
the encryption `enc(x, k[i])`, with `x = ⟨m, ad⟩` the message and its associated data, and of the
decryption `dec(c, k[i])`, and the failure message of the decryption. -/
structure AdSpot (N : NameSig) (F : FunSig N) where
  /-- Key names. -/
  k : N.Sym
  /-- Encryption: plaintext `x`, key `k[i]`. -/
  henc : F.Hs
  /-- Decryption: ciphertext `c`, key `k[i]`. -/
  hdec : F.Hs
  /-- Failure of the decryption. -/
  fail : SqMsg F

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {V : Type}

namespace AdSpot

variable (d : AdSpot N F)

open Classical in
/-- The deterministic scheme of a spot: `enc κ () x = enc(x, κ)`, and `dec κ c = dec(c, κ)`,
`none` at the failure message. -/
noncomputable def sch : SEncScheme (N.Val d.k) Unit (SqMsg F) (SqMsg F) where
  enc κ _ x := F.hash d.henc x (.name d.k κ)
  dec κ c := if F.hash d.hdec c (.name d.k κ) = d.fail then none
    else some (F.hash d.hdec c (.name d.k κ))

/-- Queries of the INT-CTXT game of a spot. -/
abbrev Q := IcQuery (N.Idx d.k) Unit (SqMsg F) (SqMsg F)

/-- The valuation `ν` with fixed values for the names of `k`. -/
noncomputable def hide (ν : NameVal N) : NameVal N :=
  Function.update ν d.k (Classical.arbitrary _)

/-- Hiding keeps the names of the other symbols. -/
theorem hide_of_ne (ν : NameVal N) {s : N.Sym} (hk : s ≠ d.k) : d.hide ν s = ν s := by
  simp [hide, Function.update_of_ne hk]

/-- The value of a decryption is the decryption of the scheme with the failure as default. -/
theorem getD_dec (κ : N.Val d.k) (c : SqMsg F) :
    (d.sch.dec κ c).getD d.fail = F.hash d.hdec c (.name d.k κ) := by
  unfold sch
  grind

end AdSpot

namespace STm

open Classical in
/-- **The position condition of a spot with associated data**: the names of `k` occur only as
keys of the encryptions and decryptions of the spot. -/
noncomputable def AdPos (d : AdSpot N F) : STm N F V → Bool
  | name s _ => !decide (s = d.k)
  | cst _ => true
  | bool _ => true
  | fn _ t => t.AdPos d
  | hash h t u => match u.keyIdx d.k with
    | some _ => (decide (h = d.henc) || decide (h = d.hdec)) && t.AdPos d
    | none => t.AdPos d && u.AdPos d
  | pair t u => t.AdPos d && u.AdPos d
  | fst t => t.AdPos d
  | snd t => t.AdPos d
  | ite c t e => c.AdPos d && t.AdPos d && e.AdPos d
  | eq t u => t.AdPos d && u.AdPos d
  | input => true
  | var _ => true

open Classical in
/-- Evaluation with every encryption `enc(x, k[i])` asked as the query `enc i () x` and every
decryption `dec(c, k[i])` as the query `dec i c`, at the valuation `ν`, the input `inp` and the
valuation `ρ` of the variables. -/
noncomputable def evalAd (d : AdSpot N F) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → OracleAdv d.Q (SqIcAns F) (SqMsg F)
  | name s i => .ret (.name s (ν s i))
  | cst c => .ret (.dat c)
  | bool b => .ret (.bool b)
  | fn f t => (t.evalAd d ν inp ρ).bind fun v => .ret (F.fn f v)
  | hash h t u => match u.keyIdx d.k with
    | some i => (t.evalAd d ν inp ρ).bind fun v =>
        if h = d.henc then .query (.enc i () v) fun a => .ret (a.elim id fun _ => .empty)
        else .query (.dec i v) fun a => .ret (a.elim (fun _ => .empty) fun o => o.getD d.fail)
    | none => (t.evalAd d ν inp ρ).bind fun v =>
        (u.evalAd d ν inp ρ).bind fun w => .ret (F.hash h v w)
  | pair t u => (t.evalAd d ν inp ρ).bind fun v =>
      (u.evalAd d ν inp ρ).bind fun w => .ret (.pair v w)
  | fst t => (t.evalAd d ν inp ρ).bind fun v => .ret v.fst
  | snd t => (t.evalAd d ν inp ρ).bind fun v => .ret v.snd
  | ite c t e => (c.evalAd d ν inp ρ).bind fun b =>
      if b.isTrue then t.evalAd d ν inp ρ else e.evalAd d ν inp ρ
  | eq t u => (t.evalAd d ν inp ρ).bind fun v =>
      (u.evalAd d ν inp ρ).bind fun w => .ret (.bool (decide (v = w)))
  | input => .ret inp
  | var x => .ret (ρ x)

/-- **Evaluation against the real INT-CTXT oracle.** For a term in position form, the
deterministic run of `evalAd` at the hidden valuation against the oracle at the keys `ν k`
returns the value of the term at `ν`. -/
theorem runDet_evalAd (d : AdSpot N F) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    ∀ t : STm N F V, t.AdPos d = true → ∀ s, ∃ s', runDet (icStep d.sch (ν d.k) fun _ => ())
      (t.evalAd d (d.hide ν) inp ρ) s = some (t.eval ν inp ρ, s') := by
  intro t
  induction t with
  | name s i =>
    intro h s₀
    refine ⟨s₀, ?_⟩
    simp only [AdPos, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp [evalAd, runDet, eval, d.hide_of_ne ν h]
  | cst c => exact fun _ s₀ => ⟨s₀, rfl⟩
  | bool b => exact fun _ s₀ => ⟨s₀, rfl⟩
  | input => exact fun _ s₀ => ⟨s₀, rfl⟩
  | var x => exact fun _ s₀ => ⟨s₀, rfl⟩
  | fn f t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalAd, runDet_bind, h₁, runDet, eval]⟩
  | fst t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalAd, runDet_bind, h₁, runDet, eval]⟩
  | snd t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalAd, runDet_bind, h₁, runDet, eval]⟩
  | pair t u iht ihu =>
    intro h s₀
    simp only [AdPos, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu h.2 s₁
    exact ⟨s₂, by simp [evalAd, runDet_bind, h₁, h₂, runDet, eval]⟩
  | eq t u iht ihu =>
    intro h s₀
    simp only [AdPos, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu h.2 s₁
    exact ⟨s₂, by simp [evalAd, runDet_bind, h₁, h₂, runDet, eval]⟩
  | ite c t e ihc iht ihe =>
    intro h s₀
    simp only [AdPos, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := ihc h.1.1 s₀
    by_cases hc : (c.eval ν inp ρ).isTrue = true
    · obtain ⟨s₂, h₂⟩ := iht h.1.2 s₁
      exact ⟨s₂, by simp [evalAd, runDet_bind, h₁, h₂, eval, hc]⟩
    · obtain ⟨s₂, h₂⟩ := ihe h.2 s₁
      exact ⟨s₂, by simp [evalAd, runDet_bind, h₁, h₂, eval, hc]⟩
  | hash h t u iht ihu =>
    intro hP s₀
    cases hk : u.keyIdx d.k with
    | none =>
      simp only [AdPos, hk, Bool.and_eq_true] at hP
      obtain ⟨s₁, h₁⟩ := iht hP.1 s₀
      obtain ⟨s₂, h₂⟩ := ihu hP.2 s₁
      exact ⟨s₂, by simp [evalAd, hk, runDet_bind, h₁, h₂, runDet, eval]⟩
    | some i =>
      obtain rfl := eq_name_of_keyIdx hk
      simp only [AdPos, hk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hP
      obtain ⟨hh, ht⟩ := hP
      obtain ⟨s₁, h₁⟩ := iht ht s₀
      by_cases he : h = d.henc
      · subst he
        refine ⟨((i, F.hash d.henc (t.eval ν inp ρ) (.name d.k (ν d.k i))) :: s₁.1, s₁.2), ?_⟩
        simp only [evalAd, hk, ite_true, runDet_bind, h₁, Option.bind_some]
        simp [runDet, eval, icStep, AdSpot.sch]
      · have hd : h = d.hdec := hh.resolve_left he
        subst hd
        refine ⟨(icStep d.sch (ν d.k) (fun _ : Unit => ()) s₁ (.dec i (t.eval ν inp ρ))).2, ?_⟩
        simp only [evalAd, hk, he, ite_false, runDet_bind, h₁, Option.bind_some]
        simp [runDet, eval, icStep, AdSpot.getD_dec]

end STm

/-! ## Protocols over the INT-CTXT oracle -/

namespace SqProtoS

/-- The position condition of a spot with associated data in a protocol: the initial terms read
no name of `k`, and the conditions, outputs and update terms are in position form. -/
def AdPos (P : SqProtoS N F A C) (d : AdSpot N F) : Prop :=
  (∀ c s, (P.init c).occurs d.k s = false) ∧
    (∀ a i, (P.cond a i).AdPos d = true) ∧ (∀ a i, (P.out a i).AdPos d = true) ∧
    ∀ a i c t, P.upd a i c = some t → t.AdPos d = true

/-- The cells read their initial terms equally at the hidden valuation. -/
theorem cellVal_hideAd (P : SqProtoS N F A C) (d : AdSpot N F) (hP : P.AdPos d) (ν : NameVal N)
    (w : SqStore F C) : P.cellVal (d.hide ν) w = P.cellVal ν w := by
  funext c
  simp only [cellVal]
  congr 1
  refine STm.eval_congr _ _ _ fun s y hy => ?_
  have hk : s ≠ d.k := fun h => by subst h; simp [hP.1 c y] at hy
  rw [d.hide_of_ne ν hk]

/-- The updates of `(a, i)` over the oracle, for the cells of the list `L`. -/
noncomputable def updAL (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N)
    (w : SqStore F C) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    List (CRef C) → OracleAdv d.Q (SqIcAns F) (SqStore F C)
  | [] => .ret w
  | r :: L => (P.updAL d ν w a i inp L).bind fun w' => match P.upd a i r with
    | some t => (t.evalAd d ν inp (P.cellVal ν w)).bind fun v =>
        .ret (Function.update w' r (some v))
    | none => .ret w'

open Classical in
/-- The updates over the oracle against the real oracle: for a list without repetition, the
store with the cells of the list updated. -/
theorem runDet_updAL (P : SqProtoS N F A C) (d : AdSpot N F) (hP : P.AdPos d) (ν : NameVal N)
    (w : SqStore F C) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    ∀ L : List (CRef C), L.Nodup → ∀ s, ∃ s', runDet (icStep d.sch (ν d.k) fun _ => ())
      (P.updAL d (d.hide ν) w a i inp L) s =
        some (fun r => if r ∈ L then P.updStore ν w a i inp r else w r, s') := by
  intro L
  induction L with
  | nil => intro _ s; exact ⟨s, by simp [updAL, runDet]⟩
  | cons r L ih =>
    intro hL s
    obtain ⟨hr, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨s₁, h₁⟩ := ih hL s
    cases hu : P.upd a i r with
    | none =>
      refine ⟨s₁, ?_⟩
      simp only [updAL, runDet_bind, h₁, Option.bind_some, hu, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [hr, updStore, hu]
      · simp [hr']
    | some t =>
      obtain ⟨s₂, h₂⟩ := STm.runDet_evalAd d ν inp (P.cellVal ν w) t (hP.2.2.2 a i r t hu) s₁
      refine ⟨s₂, ?_⟩
      simp only [updAL, runDet_bind, h₁, Option.bind_some, hu, cellVal_hideAd P d hP, h₂, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [updStore, hu]
      · simp [hr']

open Classical in
/-- One activation over the INT-CTXT oracle at the valuation `ν`: `stepKS` with the terms
evaluated by `STm.evalAd`, the condition first, then, when `exec` holds, the output and the
updates. -/
noncomputable def stepAd (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    OracleAdv d.Q (SqIcAns F) ((SqHist F A × SqStore F C) × SqOut F) :=
  if P.Enabled t.1 e.act e.ix then
    ((P.cond e.act e.ix).evalAd d ν e.inp (P.cellVal ν t.2)).bind fun c =>
      if histExec t.1 && c.isTrue then
        ((P.out e.act e.ix).evalAd d ν e.inp (P.cellVal ν t.2)).bind fun o =>
          (P.updAL d ν t.2 e.act e.ix e.inp Finset.univ.toList).bind fun w =>
            .ret ((⟨e.act, e.ix, e.inp, true, o⟩ :: t.1, w), (true, o))
      else .ret ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2), (false, .empty))
  else .ret (t, (false, .empty))

open Classical in
/-- **A step against the real INT-CTXT oracle** is the step at the valuation. -/
theorem runDet_stepAd (P : SqProtoS N F A C) (d : AdSpot N F) (hP : P.AdPos d) (ν : NameVal N)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) (s : IcRec (N.Idx d.k) (SqMsg F)) :
    ∃ s', runDet (icStep d.sch (ν d.k) fun _ => ()) (P.stepAd d (d.hide ν) t e) s =
      some (P.stepKS ν t e, s') := by
  unfold stepAd stepKS
  by_cases he : P.Enabled t.1 e.act e.ix
  · simp only [he, ite_true]
    obtain ⟨s₁, h₁⟩ := STm.runDet_evalAd d ν e.inp (P.cellVal (d.hide ν) t.2) _
      (hP.2.1 e.act e.ix) s
    rw [runDet_bind, h₁, Option.bind_some]
    simp only [cellVal_hideAd P d hP, condVal, outVal] at h₁ ⊢
    by_cases hb : (histExec t.1 && ((P.cond e.act e.ix).eval ν e.inp (P.cellVal ν t.2)).isTrue)
      = true
    · obtain ⟨s₂, h₂⟩ := STm.runDet_evalAd d ν e.inp (P.cellVal ν t.2) _
        (hP.2.2.1 e.act e.ix) s₁
      obtain ⟨s₃, h₃⟩ := P.runDet_updAL d hP ν t.2 e.act e.ix e.inp Finset.univ.toList
        (Finset.nodup_toList _) s₂
      refine ⟨s₃, ?_⟩
      simp only [hb, ite_true, runDet_bind, h₂, Option.bind_some, h₃, runDet]
      simp [Finset.mem_toList]
    · refine ⟨s₁, ?_⟩
      simp only [Bool.not_eq_true] at hb
      simp [hb, runDet]
  · exact ⟨s, by simp [he, runDet]⟩

/-! ## The record and the formula -/

/-- The record of the INT-CTXT oracle after a history at the valuation `ν`, the newest entry
first: each entry replays the program of its step. -/
noncomputable def recAd (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N) :
    SqHist F A → IcRec (N.Idx d.k) (SqMsg F)
  | [] => ([], false)
  | x :: h => ((runDet (icStep d.sch (ν d.k) fun _ => ())
      (P.stepAd d (d.hide ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) (P.recAd d ν h)).map
        Prod.snd).getD (P.recAd d ν h)

/-- **The local formula of the INT-CTXT rule with associated data.** At the executed instance
`x` with the history `pre` before it, every decryption `dec(c, k[i])` computed by its step that
succeeds is at a ciphertext `c` that an encryption under `k[i]` produced before it: in an earlier
instance, or earlier at `x`. -/
noncomputable def adFml (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N)
    (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  !(((runDet (icStep d.sch (ν d.k) fun _ => ())
      (P.stepAd d (d.hide ν) (pre, P.storeOf ν pre) ⟨x.act, x.ix, x.inp⟩)
        ((P.recAd d ν pre).1, false)).map fun y => y.2.2).getD false)

/-- The flag of the record after an entry is the flag before it or the failure of the formula
at the entry. -/
theorem recAd_cons_flag (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N)
    (x : Entry A (SqMsg F)) (h : SqHist F A) :
    (P.recAd d ν (x :: h)).2 = ((P.recAd d ν h).2 || !P.adFml d ν h x) := by
  have hf := runDet_icStep_flag d.sch (ν d.k) (fun _ => ())
    (P.stepAd d (d.hide ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) (P.recAd d ν h).1
    (P.recAd d ν h).2
  rw [Prod.mk.eta] at hf
  simp only [recAd, adFml, hf, Bool.not_not]
  cases runDet (icStep d.sch (ν d.k) fun _ => ())
    (P.stepAd d (d.hide ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) ((P.recAd d ν h).1, false) <;>
    simp

/-- A history falsifying the formula at some entry has a set flag. -/
theorem recAd_of_locBadH (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (P.adFml d) (some ν, h) = true → (P.recAd d ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    rw [recAd_cons_flag, Bool.or_eq_true]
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

/-! ## The reduction -/

/-- The protocol over the INT-CTXT oracle: its state is a valuation, the history and the store,
each step runs `stepAd` at the valuation of the state, and `ν` is the initial valuation. -/
noncomputable def oprotAd (P : SqProtoS N F A C) (d : AdSpot N F) (ν : NameVal N) :
    OProt (NameVal N × (SqHist F A × StoreBox F C)) (SqEv F A) (SqOut F) d.Q (SqIcAns F) where
  init := (ν, ([], ⟨fun _ => none⟩))
  step t e := (P.stepAd d t.1 (t.2.1, t.2.2.get) e).bind fun p =>
    .ret ((t.1, (p.1.1, ⟨p.1.2⟩)), p.2)

/-- `reduce` reads the protocol over the oracle only through its steps, which do not depend on
the initial valuation. -/
theorem reduce_oprotAd (P : SqProtoS N F A C) (d : AdSpot N F) (ν ν' : NameVal N) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.oprotAd d ν).reduce Z dist n z t h = (P.oprotAd d ν').reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [oprotAd]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_oprotAd P d ν ν' Z dist n z₂ p.1 h₂

/-- At the valuation `ν`, the run of the steps `stepKS` of the protocol with the flag of its record
has the views of the protocol over the real INT-CTXT oracle at the hidden valuation, with the
record as the oracle state. -/
theorem prBad_withKey_eq_oprotAd (P : SqProtoS N F A C) (d : AdSpot N F) (hP : P.AdPos d)
    (ν : NameVal N) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => (P.recAd d ν t.1).2) Z =
      prBad ((P.oprotAd d (d.hide ν)).plug (icOracle d.sch (ν d.k) fun _ => ()) ([], false))
        (fun st => st.2.2) Z := by
  rw [prBad_eq_flagEnv _ _ rfl, prBad_eq_flagEnv _ _ rfl]
  congr 2
  refine view_eq_of_stepMap_on _ _ (fun t => t.2 = P.storeOf ν t.1)
    (fun t => ((d.hide ν, (t.1, ⟨t.2⟩)), P.recAd d ν t.1)) rfl rfl ?_ ?_ _
  · rintro ⟨h, w⟩ e ht
    refine ⟨Unit, SPComp.pure (), fun _ => ((P.stepKS ν (h, w) e).1,
      ((P.stepKS ν (h, w) e).2, (P.recAd d ν (P.stepKS ν (h, w) e).1.1).2)), ?_, fun _ => ?_⟩
    · simp [withBad, stepSys, SPComp.map, SPComp.pure_bind]
    · dsimp only at ht ⊢
      subst ht
      exact P.stepKS_storeOf ν h e
  · rintro ⟨h, w⟩ ⟨a, i, inp⟩ ht
    dsimp only at ht
    subst ht
    obtain ⟨s', hs⟩ := P.runDet_stepAd d hP ν (h, P.storeOf ν h) ⟨a, i, inp⟩ (P.recAd d ν h)
    have hrun : OracleAdv.run (icOracle d.sch (ν d.k) fun _ => ())
        (P.stepAd d (d.hide ν) (h, P.storeOf ν h) ⟨a, i, inp⟩) (P.recAd d ν h) =
        PMF.pure (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩, s') := run_pure_of_runDet _ hs
    have hrun' : OracleAdv.run (icOracle d.sch (ν d.k) fun _ => ())
        ((P.oprotAd d (d.hide ν)).step (d.hide ν, (h, ⟨P.storeOf ν h⟩)) ⟨a, i, inp⟩)
          (P.recAd d ν h) =
        PMF.pure (((d.hide ν, ((P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1,
          ⟨(P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.2⟩)),
          (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).2), s') := by
      simp only [oprotAd, OracleAdv.run_bind, hrun, PMF.pure_bind, OracleAdv.run_ret]
    have hrec : P.recAd d ν (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 = s' := by
      by_cases he : P.Enabled h a i
      · have e1 : (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 =
            ⟨a, i, inp, histExec h && P.condVal ν (P.storeOf ν h) a i inp,
              if histExec h && P.condVal ν (P.storeOf ν h) a i inp then
                P.outVal ν (P.storeOf ν h) a i inp else .empty⟩ :: h := by
          simp [stepKS, he]
        rw [e1]
        simp [recAd, hs]
      · have e1 : (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 = h := by simp [stepKS, he]
        have e2 : P.stepAd d (d.hide ν) (h, P.storeOf ν h) ⟨a, i, inp⟩ =
            .ret ((h, P.storeOf ν h), (false, .empty)) := by simp [stepAd, he]
        rw [e2] at hs
        simp only [runDet, Option.some.injEq, Prod.mk.injEq] at hs
        rw [e1, ← hs.2]
    simp [withBad, stepSys, OProt.plugStep, hrun', sampleFrom_ofPMF_pure,
      SPComp.map, SPComp.pure_bind, hrec]

/-- The reduction from the initial states `init`: it draws the names `ν` and runs the
environment `Z` against the protocol over the INT-CTXT oracle from the state `init ν`; its
output is `true` unless `Z` fails. -/
noncomputable def intCtxtAdRedFrom (P : SqProtoS N F A C) (d : AdSpot N F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × StoreBox F C)) :
    OracleAdv d.Q (SqIcAns F) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.oprotAd d (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
      Z.input.rounds Z.input.init (init ν) Z.heap

/-- **The INT-CTXT reduction with associated data**: it draws the names, hides those of `k`, and
runs the environment `Z` against the protocol over the INT-CTXT oracle; its output is `true`
unless `Z` fails. -/
noncomputable def intCtxtAdRed (P : SqProtoS N F A C) (d : AdSpot N F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : OracleAdv d.Q (SqIcAns F) Bool :=
  P.intCtxtAdRedFrom d Z fun ν => (P.oprotAd d (d.hide ν)).init

end SqProtoS

/-- **The INT-CTXT game at the randomness type `Unit`** draws the keys only. -/
theorem intCtxt_Advantage_unit {K M Ct I : Type} [Fintype I] [DecidableEq I] [Fintype K]
    [Nonempty K] (Sch : SEncScheme K Unit M Ct)
    (B : OracleAdv (IcQuery I Unit M Ct) (IcAns M Ct) Bool) :
    IntCtxt_Advantage Sch B = ((PMF.uniformFintype (I → K)).bind fun κ =>
      (OracleAdv.run (icOracle Sch κ fun _ => ()) B ([], false)).map fun x => x.2.2) true := by
  have hu : PMF.uniformFintype (Unit → Unit) = PMF.pure fun _ => () := by
    ext ρ
    simp [PMF.uniformFintype_apply, Subsingleton.elim ρ (fun _ => ())]
  simp only [IntCtxt_Advantage, hu, PMF.pure_bind]

open Classical in
/-- **The INT-CTXT rule with associated data.** If the names of `k` occur in `P` only as keys of
the encryptions and decryptions of `d`, and no initial term reads them, then at every executed
instance every successful decryption is at a ciphertext produced before it under its key
(`adFml`), except with probability at most the INT-CTXT advantage of the reduction
`intCtxtAdRed` against the deterministic scheme `d.sch`. -/
theorem intctxt_ad_ruleS (P : SqProtoS N F A C) (d : AdSpot N F) (hP : P.AdPos d) :
    SqHoldsHS P (P.adFml d) fun _ Z => IntCtxt_Advantage d.sch (P.intCtxtAdRed d Z) := by
  intro ζ Z
  rw [P.prBad_sysS_eq (fun s => locBadH (P.adFml d) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_mono _ (fun t ht => P.recAd_of_locBadH d ν t.1 ht) Z) _).trans ?_
  simp_rw [P.prBad_withKey_eq_oprotAd d hP _ Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : IcRec (N.Idx d.k) (SqMsg F) => s.2) rfl
      (fun s q x hx hs => icOracle_stick _ _ _ s q x hx hs) Z) _).trans (le_of_eq ?_)
  simp_rw [P.reduce_oprotAd d (d.hide _) (Classical.arbitrary _)]
  refine (SqProto.sum_update_eq d.k (Classical.arbitrary _)
    fun κ ν₁ => ((OracleAdv.run (icOracle d.sch κ fun _ => ())
      ((P.oprotAd d (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
        Z.input.rounds Z.input.init (ν₁, ([], ⟨fun _ => none⟩)) Z.heap)
        ([], false)).map fun x => x.2.2) true).trans ?_
  rw [intCtxt_Advantage_unit]
  simp only [SqProtoS.intCtxtAdRed, SqProtoS.intCtxtAdRedFrom, AdSpot.hide, OracleAdv.run_rand,
    PMF.map_bind, PMF.bind_apply, PMF.uniformFintype_apply, tsum_fintype, SqProtoS.oprotAd]

/-! ## A test: a sender and a receiver of `enc(⟨m, ad⟩, k)` -/

namespace Examples.AdTest

/-- Name symbols: the key and the messages. -/
inductive ASym
  | key
  | msg
  deriving DecidableEq

/-- The two name symbols. -/
instance ASym.fintype : Fintype ASym :=
  ⟨{.key, .msg}, fun x => by cases x <;> simp⟩

/-- Index types: one key, and the messages `m[j]` of the `n` sender sessions. -/
abbrev aIdx (n : ℕ) : ASym → Type
  | .key => Unit
  | .msg => Fin n

/-- The index types are finite. -/
instance aIdx.fintype (n : ℕ) (s : ASym) : Fintype (aIdx n s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance aIdx.decEq (n : ℕ) (s : ASym) : DecidableEq (aIdx n s) := by
  cases s <;> infer_instance

/-- The names with `n` sender sessions and values in `W`. -/
noncomputable abbrev aNames (n : ℕ) (W : Type) [Fintype W] [Nonempty W] : NameSig where
  Sym := ASym
  Idx := aIdx n
  Val _ := W

/-- Actions: a sender session and the receiver. -/
inductive AAct
  | send
  | recv
  deriving DecidableEq

/-- The two actions. -/
instance AAct.fintype : Fintype AAct :=
  ⟨{.send, .recv}, fun x => by cases x <;> simp⟩

/-- Index types of the actions: the sender sessions are indexed by `Fin n`. -/
abbrev aIx (n : ℕ) : AAct → Type
  | .send => Fin n
  | .recv => Unit

/-- The index types of the actions are finite. -/
instance aIx.fintype (n : ℕ) (a : AAct) : Fintype (aIx n a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance aIx.decEq (n : ℕ) (a : AAct) : DecidableEq (aIx n a) := by
  cases a <;> infer_instance

/-- The actions. -/
abbrev aActs (n : ℕ) : ActSig where
  Act := AAct
  Ix := aIx n

variable {n : ℕ} {W : Type} [Fintype W] [Nonempty W] {G : FunSig (aNames n W)}
  (henc hdec : G.Hs) (fail : SqMsg G) (ad : G.D)

/-- The spot of the key `key` with the symbols `henc`, `hdec` and the failure `fail`. -/
abbrev spot : AdSpot (aNames n W) G := ⟨ASym.key, henc, hdec, fail⟩

/-- **A sender and a receiver.** Sender session `j` outputs `enc(⟨m[j], ad⟩, key)`; the receiver
accepts an input whose decryption carries the associated data `ad`, and outputs its message. -/
def adProto : SqProtoS (aNames n W) G (aActs n) CellSig.empty where
  init r := r.1.elim
  cond a _ := match a with
    | .send => .bool true
    | .recv => .eq (.snd (.hash hdec .input (.name ASym.key ()))) (.cst ad)
  out a i := match a, i with
    | .send, j => .hash henc (.pair (.name ASym.msg j) (.cst ad)) (.name ASym.key ())
    | .recv, _ => .fst (.hash hdec .input (.name ASym.key ()))
  upd _ _ _ := none
  dep _ _ _ _ := false

/-- The key occurs in the protocol only as the key of encryptions and decryptions. -/
theorem adProto_adPos : (adProto (n := n) (W := W) henc hdec ad).AdPos (spot henc hdec fail) := by
  refine ⟨fun c => c.1.elim, fun a i => ?_, fun a i => ?_, fun _ _ _ _ h => by simp [adProto] at h⟩
  · cases a <;> simp [adProto, spot, STm.AdPos, STm.keyIdx]
  · cases a <;> simp [adProto, spot, STm.AdPos, STm.keyIdx]

/-- **INT-CTXT at the receiver.** Every successful decryption at an executed instance is at a
ciphertext that a sender session produced before it, except with the INT-CTXT advantage of the
reduction against the deterministic scheme of the spot. -/
theorem adProto_ctxt :
    SqHoldsHS (adProto (n := n) (W := W) henc hdec ad)
      ((adProto henc hdec ad).adFml (spot henc hdec fail)) fun _ Z =>
        IntCtxt_Advantage (spot henc hdec fail).sch
          ((adProto henc hdec ad).intCtxtAdRed (spot henc hdec fail) Z) :=
  intctxt_ad_ruleS _ _ (adProto_adPos henc hdec fail ad)

end Examples.AdTest

end CatCrypt.Crypto.SquirrelLogic

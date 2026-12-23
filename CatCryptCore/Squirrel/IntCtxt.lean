/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Semantics
public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Crypto.TraceEqLaws
public import CatCryptCore.Crypto.OracleIntCtxt
public import CatCryptCore.Crypto.OracleAdvDet

/-!
# The INT-CTXT rule of Squirrel's logic over protocols with cells

Ciphertext integrity of a symmetric encryption with explicit randomness, Squirrel's
`senc(m, r, k)`, as a reachability rule: in a protocol in which the names of symbol `k` occur
only as the keys of encryptions `senc(⟨m, r[j]⟩, k[i])` and decryptions `sdec(c, k[i])`, and the
names of symbol `r` only as the randomness of those encryptions, every successful decryption is
at a ciphertext that an earlier encryption under the same key produced, except with the INT-CTXT
advantage of an explicit reduction. The game's decryption oracle detects the event, so no index
is guessed and the bound carries no factor.

## Main results

* `SEncScheme`, `IcQuery`, `icStep`, `icOracle` — schemes `enc : K → R → M → Ct`,
  `dec : K → Ct → Option M`, the queries `enc i j m` (under the key `κ i` with the randomness
  `ρ j`) and `dec i c`, and the oracle, whose state is the list of the ciphertexts produced under
  each key index and the flag of a successful decryption at another ciphertext.
* `IntCtxt_Advantage Sch B` — the multi-key INT-CTXT advantage: uniform keys `κ` and randomness
  `ρ`, and the probability that the flag is set at the end of the run of `B`.
* `EncSpot`, `EncSpot.sch` — the encryption, decryption and failure of a function signature, and
  its scheme; `STm.EncPos`, `SqProtoS.EncPos` — the position condition.
* `STm.evalE`, `SqProtoS.stepE` — evaluation and steps with every encryption and decryption under
  `k` asked to the oracle; `STm.runDet_evalE`, `SqProtoS.runDet_stepE` — against the real oracle
  they compute the value and the step at the valuation.
* `SqProtoS.recOf`, `SqProtoS.ctxtFml` — the record of a history and the local formula of the
  rule: the decryptions computed at an executed instance succeed only at recorded ciphertexts.
* `SqProtoS.oprotE`, `SqProtoS.prBad_withKey_eq` — the protocol over the oracle, whose state
  carries the valuation, the history and the store (`StoreBox`), and the bad event of the record
  at a valuation as the bad event of the oracle state against the real oracle.
* `SqProtoS.intCtxtRedFrom`, `SqProtoS.intCtxtRed` — the reduction from given initial states,
  and the reduction: it draws the names, with fixed values for those of `k` and `r`, and runs the
  environment against the protocol over the oracle.
* `sum_update2_eq` — averaging over the valuations splits off the names of two symbols.
* `intctxt_ruleS` — `ctxtFml` holds with error `IntCtxt_Advantage d.sch (P.intCtxtRed d Z)`.

The game is stated for an arbitrary scheme with explicit randomness; its decryption oracle
returns the decryption of every query.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## The multi-key INT-CTXT game -/

export CatCrypt.Crypto.IntCtxt (SEncScheme IcQuery IcAns IcRec icStep icOracle IntCtxt_Advantage)

variable {K R M Ct I J : Type}

/-- The flag of the oracle state is a disjunction: the query from a state with a set flag is the
query from the state with the flag cleared, with the flag set. -/
theorem icStep_flag (Sch : SEncScheme K R M Ct) (κ : I → K) (ρ : J → R) (L : List (I × Ct))
    (b : Bool) (q : IcQuery I J M Ct) :
    icStep Sch κ ρ (L, b) q = ((icStep Sch κ ρ (L, false) q).1,
      (icStep Sch κ ρ (L, false) q).2.1, b || (icStep Sch κ ρ (L, false) q).2.2) := by
  cases q <;> simp [icStep]

/-- The deterministic run against the INT-CTXT oracle from a state with flag `b` is the run from
the state with the flag cleared, with `b` added to the final flag. -/
theorem runDet_icStep_flag (Sch : SEncScheme K R M Ct) (κ : I → K) (ρ : J → R) {α : Type} :
    ∀ (B : OracleAdv (IcQuery I J M Ct) (IcAns M Ct) α) (L : List (I × Ct)) (b : Bool),
      runDet (icStep Sch κ ρ) B (L, b) =
        (runDet (icStep Sch κ ρ) B (L, false)).map fun x => (x.1, x.2.1, b || x.2.2) := by
  intro B
  induction B with
  | ret a => intro L b; simp [runDet]
  | rand p k ih => intro L b; rfl
  | query q k ih =>
    intro L b
    simp only [runDet]
    rw [icStep_flag]
    have h := ih (icStep Sch κ ρ (L, false) q).1 (icStep Sch κ ρ (L, false) q).2.1
      (icStep Sch κ ρ (L, false) q).2.2
    rw [Prod.mk.eta] at h
    rw [h, ih]
    simp [Option.map_map, Function.comp_def, Bool.or_assoc]

/-- A set flag stays set. -/
theorem icOracle_stick (Sch : SEncScheme K R M Ct) (κ : I → K) (ρ : J → R) (s : IcRec I Ct)
    (q : IcQuery I J M Ct) (x : IcAns M Ct × IcRec I Ct) (hx : x ∈ (icOracle Sch κ ρ s q).support)
    (hs : s.2 = true) : x.2.2 = true := by
  simp only [icOracle, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  cases q <;> simp [icStep, hs]

/-! ## Encryption sites -/

/-- An encryption spot of a function signature: the name symbols `k` of the keys and `r` of the
randomness, the hash symbols of the encryption `senc(⟨m, r[j]⟩, k[i])` and the decryption
`sdec(c, k[i])`, and the failure message of the decryption. -/
structure EncSpot (N : NameSig) (F : FunSig N) where
  /-- Key names. -/
  k : N.Sym
  /-- Randomness names. -/
  r : N.Sym
  /-- Keys and randomness are distinct symbols. -/
  hkr : k ≠ r
  /-- Encryption: message `⟨m, r[j]⟩`, key `k[i]`. -/
  henc : F.Hs
  /-- Decryption: message `c`, key `k[i]`. -/
  hdec : F.Hs
  /-- Failure of the decryption. -/
  fail : SqMsg F

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {V : Type}

namespace EncSpot

variable (d : EncSpot N F)

open Classical in
/-- The scheme of an encryption spot: `enc κ ρ m = senc(⟨m, ρ⟩, κ)`, and `dec κ c = sdec(c, κ)`,
`none` at the failure message. -/
noncomputable def sch : SEncScheme (N.Val d.k) (N.Val d.r) (SqMsg F) (SqMsg F) where
  enc κ ρ m := F.hash d.henc (.pair m (.name d.r ρ)) (.name d.k κ)
  dec κ c := if F.hash d.hdec c (.name d.k κ) = d.fail then none
    else some (F.hash d.hdec c (.name d.k κ))

/-- Queries of the INT-CTXT game of an encryption spot. -/
abbrev Q := IcQuery (N.Idx d.k) (N.Idx d.r) (SqMsg F) (SqMsg F)

/-- The valuation `ν` with fixed values for the names of `k` and `r`. -/
noncomputable def hide (ν : NameVal N) : NameVal N :=
  Function.update (Function.update ν d.k (Classical.arbitrary _)) d.r (Classical.arbitrary _)

/-- Hiding keeps the names of the other symbols. -/
theorem hide_of_ne (ν : NameVal N) {s : N.Sym} (hk : s ≠ d.k) (hr : s ≠ d.r) :
    d.hide ν s = ν s := by
  simp [hide, Function.update_of_ne hk, Function.update_of_ne hr]

/-- The value of a decryption is the decryption of the scheme with the failure as default. -/
theorem getD_dec (κ : N.Val d.k) (c : SqMsg F) :
    (d.sch.dec κ c).getD d.fail = F.hash d.hdec c (.name d.k κ) := by
  unfold sch
  grind

end EncSpot

/-- Answers of the INT-CTXT game of an encryption spot. -/
abbrev SqIcAns (F : FunSig N) := IcAns (SqMsg F) (SqMsg F)

namespace STm

/-- The index `j` of a term `⟨m, r[j]⟩`. -/
def randIdx (r : N.Sym) : STm N F V → Option (N.Idx r)
  | pair _ u => u.keyIdx r
  | _ => none

open Classical in
/-- The position condition and the argument condition of an encryption spot: the first component
states that the names of `k` occur only as keys of encryptions and decryptions and those of `r`
only as the randomness of encryptions; the second that the term is an encryption argument
`⟨m, r[j]⟩` with `m` satisfying the first. -/
noncomputable def encSpotCheck (d : EncSpot N F) : STm N F V → Bool × Bool
  | name s _ => (!decide (s = d.k) && !decide (s = d.r), false)
  | cst _ => (true, false)
  | bool _ => (true, false)
  | fn _ t => ((t.encSpotCheck d).1, false)
  | hash h t u => (match u.keyIdx d.k with
      | some _ => if h = d.henc then (t.encSpotCheck d).2 else decide (h = d.hdec) && (t.encSpotCheck d).1
      | none => (t.encSpotCheck d).1 && (u.encSpotCheck d).1, false)
  | pair t u => ((t.encSpotCheck d).1 && (u.encSpotCheck d).1, (t.encSpotCheck d).1 && (u.keyIdx d.r).isSome)
  | fst t => ((t.encSpotCheck d).1, false)
  | snd t => ((t.encSpotCheck d).1, false)
  | ite c t e => ((c.encSpotCheck d).1 && (t.encSpotCheck d).1 && (e.encSpotCheck d).1, false)
  | eq t u => ((t.encSpotCheck d).1 && (u.encSpotCheck d).1, false)
  | input => (true, false)
  | var _ => (true, false)

/-- The position condition of an encryption spot (`encSpotCheck`). -/
noncomputable def EncPos (d : EncSpot N F) (t : STm N F V) : Bool := (t.encSpotCheck d).1

open Classical in
/-- Evaluation with every encryption `senc(⟨m, r[j]⟩, k[i])` asked as the query `enc i j m` and
every decryption `sdec(c, k[i])` as the query `dec i c`, at the valuation `ν`, the input `inp`
and the valuation `ρ` of the variables. -/
noncomputable def evalE (d : EncSpot N F) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → OracleAdv d.Q (SqIcAns F) (SqMsg F)
  | name s i => .ret (.name s (ν s i))
  | cst c => .ret (.dat c)
  | bool b => .ret (.bool b)
  | fn f t => (t.evalE d ν inp ρ).bind fun v => .ret (F.fn f v)
  | hash h t u => match u.keyIdx d.k with
    | some i => if h = d.henc then
        (match t.randIdx d.r with
          | some j => (t.evalE d ν inp ρ).bind fun v =>
              .query (.enc i j v.fst) fun a => .ret (a.elim id fun _ => .empty)
          | none => .ret .empty)
      else (t.evalE d ν inp ρ).bind fun c =>
        .query (.dec i c) fun a => .ret (a.elim (fun _ => .empty) fun o => o.getD d.fail)
    | none => (t.evalE d ν inp ρ).bind fun v =>
        (u.evalE d ν inp ρ).bind fun w => .ret (F.hash h v w)
  | pair t u => (t.evalE d ν inp ρ).bind fun v =>
      (u.evalE d ν inp ρ).bind fun w => .ret (.pair v w)
  | fst t => (t.evalE d ν inp ρ).bind fun v => .ret v.fst
  | snd t => (t.evalE d ν inp ρ).bind fun v => .ret v.snd
  | ite c t e => (c.evalE d ν inp ρ).bind fun b =>
      if b.isTrue then t.evalE d ν inp ρ else e.evalE d ν inp ρ
  | eq t u => (t.evalE d ν inp ρ).bind fun v =>
      (u.evalE d ν inp ρ).bind fun w => .ret (.bool (decide (v = w)))
  | input => .ret inp
  | var x => .ret (ρ x)

/-- **Evaluation against the real INT-CTXT oracle.** For a term in position form, the
deterministic run of `evalE` at the hidden valuation against the oracle at the keys `ν k` and
the randomness `ν r` returns the value of the term at `ν`. The second component states the same
of the first component of a pair. -/
theorem runDet_evalE (d : EncSpot N F) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    ∀ t : STm N F V,
      (t.EncPos d = true → ∀ s, ∃ s', runDet (icStep d.sch (ν d.k) (ν d.r))
        (t.evalE d (d.hide ν) inp ρ) s = some (t.eval ν inp ρ, s')) ∧
      (∀ m w, t = pair m w → m.EncPos d = true → ∀ s, ∃ s', runDet (icStep d.sch (ν d.k) (ν d.r))
        (m.evalE d (d.hide ν) inp ρ) s = some (m.eval ν inp ρ, s')) := by
  intro t
  induction t with
  | name s i =>
    refine ⟨fun h s₀ => ⟨s₀, ?_⟩, fun _ _ h => by cases h⟩
    simp only [EncPos, encSpotCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp [evalE, runDet, eval, d.hide_of_ne ν h.1 h.2]
  | cst c => exact ⟨fun _ s₀ => ⟨s₀, rfl⟩, fun _ _ h => by cases h⟩
  | bool b => exact ⟨fun _ s₀ => ⟨s₀, rfl⟩, fun _ _ h => by cases h⟩
  | input => exact ⟨fun _ s₀ => ⟨s₀, rfl⟩, fun _ _ h => by cases h⟩
  | var x => exact ⟨fun _ s₀ => ⟨s₀, rfl⟩, fun _ _ h => by cases h⟩
  | fn f t ih =>
    refine ⟨fun h s₀ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨s₁, h₁⟩ := ih.1 h s₀
    exact ⟨s₁, by simp [evalE, runDet_bind, h₁, runDet, eval]⟩
  | fst t ih =>
    refine ⟨fun h s₀ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨s₁, h₁⟩ := ih.1 h s₀
    exact ⟨s₁, by simp [evalE, runDet_bind, h₁, runDet, eval]⟩
  | snd t ih =>
    refine ⟨fun h s₀ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨s₁, h₁⟩ := ih.1 h s₀
    exact ⟨s₁, by simp [evalE, runDet_bind, h₁, runDet, eval]⟩
  | pair t u iht ihu =>
    refine ⟨fun h s₀ => ?_, fun m w hmw hm s₀ => ?_⟩
    · simp only [EncPos, encSpotCheck, Bool.and_eq_true] at h
      obtain ⟨s₁, h₁⟩ := iht.1 h.1 s₀
      obtain ⟨s₂, h₂⟩ := ihu.1 h.2 s₁
      exact ⟨s₂, by simp [evalE, runDet_bind, h₁, h₂, runDet, eval]⟩
    · obtain ⟨rfl, rfl⟩ := pair.inj hmw
      exact iht.1 hm s₀
  | eq t u iht ihu =>
    refine ⟨fun h s₀ => ?_, fun _ _ h => by cases h⟩
    simp only [EncPos, encSpotCheck, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht.1 h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu.1 h.2 s₁
    exact ⟨s₂, by simp [evalE, runDet_bind, h₁, h₂, runDet, eval]⟩
  | ite c t e ihc iht ihe =>
    refine ⟨fun h s₀ => ?_, fun _ _ h => by cases h⟩
    simp only [EncPos, encSpotCheck, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := ihc.1 h.1.1 s₀
    by_cases hc : (c.eval ν inp ρ).isTrue = true
    · obtain ⟨s₂, h₂⟩ := iht.1 h.1.2 s₁
      exact ⟨s₂, by simp [evalE, runDet_bind, h₁, h₂, eval, hc]⟩
    · obtain ⟨s₂, h₂⟩ := ihe.1 h.2 s₁
      exact ⟨s₂, by simp [evalE, runDet_bind, h₁, h₂, eval, hc]⟩
  | hash h t u iht ihu =>
    refine ⟨fun hP s₀ => ?_, fun _ _ h => by cases h⟩
    cases hk : u.keyIdx d.k with
    | none =>
      simp only [EncPos, encSpotCheck, hk, Bool.and_eq_true] at hP
      obtain ⟨s₁, h₁⟩ := iht.1 hP.1 s₀
      obtain ⟨s₂, h₂⟩ := ihu.1 hP.2 s₁
      exact ⟨s₂, by simp [evalE, hk, runDet_bind, h₁, h₂, runDet, eval]⟩
    | some i =>
      obtain rfl := eq_name_of_keyIdx hk
      by_cases hh : h = d.henc
      · subst hh
        simp only [EncPos, encSpotCheck, hk, ite_true] at hP
        cases t with
        | pair m w =>
          simp only [encSpotCheck, Bool.and_eq_true, Option.isSome_iff_exists] at hP
          obtain ⟨hm, j, hj⟩ := hP
          obtain rfl := eq_name_of_keyIdx hj
          obtain ⟨s₁, h₁⟩ := iht.2 m _ rfl hm s₀
          simp only [evalE, hk, randIdx, hj, ite_true, runDet_bind, h₁,
            Option.bind_some, runDet]
          simp [icStep, EncSpot.sch, eval, Msg.fst]
        | _ => simp [encSpotCheck] at hP
      · simp only [EncPos, encSpotCheck, hk, hh, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hP
        obtain ⟨rfl, ht⟩ := hP
        obtain ⟨s₁, h₁⟩ := iht.1 ht s₀
        simp [evalE, hk, hh, runDet_bind, h₁, runDet, eval, icStep, EncSpot.getD_dec]

end STm

/-! ## Protocols over the INT-CTXT oracle -/

namespace SqProtoS

/-- The position condition of an encryption spot in a protocol: the initial terms read no name
of `k` or `r`, and the conditions, outputs and update terms are in position form. -/
def EncPos (P : SqProtoS N F A C) (d : EncSpot N F) : Prop :=
  (∀ c s, (P.init c).occurs d.k s = false) ∧ (∀ c s, (P.init c).occurs d.r s = false) ∧
    (∀ a i, (P.cond a i).EncPos d = true) ∧ (∀ a i, (P.out a i).EncPos d = true) ∧
    ∀ a i c t, P.upd a i c = some t → t.EncPos d = true

/-- The cells read their initial terms equally at the hidden valuation. -/
theorem cellVal_hide (P : SqProtoS N F A C) (d : EncSpot N F) (hP : P.EncPos d) (ν : NameVal N)
    (w : SqStore F C) : P.cellVal (d.hide ν) w = P.cellVal ν w := by
  funext c
  simp only [cellVal]
  congr 1
  refine STm.eval_congr _ _ _ fun s y hy => ?_
  have hk : s ≠ d.k := fun h => by subst h; simp [hP.1 c y] at hy
  have hr : s ≠ d.r := fun h => by subst h; simp [hP.2.1 c y] at hy
  rw [d.hide_of_ne ν hk hr]

/-- The updates of `(a, i)` over the oracle, for the cells of the list `L`. -/
noncomputable def updEL (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N)
    (w : SqStore F C) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    List (CRef C) → OracleAdv d.Q (SqIcAns F) (SqStore F C)
  | [] => .ret w
  | r :: L => (P.updEL d ν w a i inp L).bind fun w' => match P.upd a i r with
    | some t => (t.evalE d ν inp (P.cellVal ν w)).bind fun v => .ret (Function.update w' r (some v))
    | none => .ret w'

open Classical in
/-- The updates over the oracle against the real oracle: for a list without repetition, the
store with the cells of the list updated. -/
theorem runDet_updEL (P : SqProtoS N F A C) (d : EncSpot N F) (hP : P.EncPos d) (ν : NameVal N)
    (w : SqStore F C) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    ∀ L : List (CRef C), L.Nodup → ∀ s, ∃ s', runDet (icStep d.sch (ν d.k) (ν d.r))
      (P.updEL d (d.hide ν) w a i inp L) s =
        some (fun r => if r ∈ L then P.updStore ν w a i inp r else w r, s') := by
  intro L
  induction L with
  | nil => intro _ s; exact ⟨s, by simp [updEL, runDet]⟩
  | cons r L ih =>
    intro hL s
    obtain ⟨hr, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨s₁, h₁⟩ := ih hL s
    cases hu : P.upd a i r with
    | none =>
      refine ⟨s₁, ?_⟩
      simp only [updEL, runDet_bind, h₁, Option.bind_some, hu, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [hr, updStore, hu]
      · simp [hr']
    | some t =>
      obtain ⟨s₂, h₂⟩ := (STm.runDet_evalE d ν inp (P.cellVal ν w) t).1
        (hP.2.2.2.2 a i r t hu) s₁
      refine ⟨s₂, ?_⟩
      simp only [updEL, runDet_bind, h₁, Option.bind_some, hu, cellVal_hide P d hP, h₂, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [updStore, hu]
      · simp [hr']

open Classical in
/-- One activation over the INT-CTXT oracle at the valuation `ν`: `stepKS` with the terms
evaluated by `STm.evalE`, the condition first, then, when `exec` holds, the output and the
updates. -/
noncomputable def stepE (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    OracleAdv d.Q (SqIcAns F) ((SqHist F A × SqStore F C) × SqOut F) :=
  if P.Enabled t.1 e.act e.ix then
    ((P.cond e.act e.ix).evalE d ν e.inp (P.cellVal ν t.2)).bind fun c =>
      if histExec t.1 && c.isTrue then
        ((P.out e.act e.ix).evalE d ν e.inp (P.cellVal ν t.2)).bind fun o =>
          (P.updEL d ν t.2 e.act e.ix e.inp Finset.univ.toList).bind fun w =>
            .ret ((⟨e.act, e.ix, e.inp, true, o⟩ :: t.1, w), (true, o))
      else .ret ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2), (false, .empty))
  else .ret (t, (false, .empty))

open Classical in
/-- **A step against the real INT-CTXT oracle** is the step at the valuation. -/
theorem runDet_stepE (P : SqProtoS N F A C) (d : EncSpot N F) (hP : P.EncPos d) (ν : NameVal N)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) (s : IcRec (N.Idx d.k) (SqMsg F)) :
    ∃ s', runDet (icStep d.sch (ν d.k) (ν d.r)) (P.stepE d (d.hide ν) t e) s =
      some (P.stepKS ν t e, s') := by
  unfold stepE stepKS
  by_cases he : P.Enabled t.1 e.act e.ix
  · simp only [he, ite_true]
    obtain ⟨s₁, h₁⟩ := (STm.runDet_evalE d ν e.inp (P.cellVal (d.hide ν) t.2) _).1
      (hP.2.2.1 e.act e.ix) s
    rw [runDet_bind, h₁, Option.bind_some]
    simp only [cellVal_hide P d hP, condVal, outVal] at h₁ ⊢
    by_cases hb : (histExec t.1 && ((P.cond e.act e.ix).eval ν e.inp (P.cellVal ν t.2)).isTrue)
      = true
    · obtain ⟨s₂, h₂⟩ := (STm.runDet_evalE d ν e.inp (P.cellVal ν t.2) _).1
        (hP.2.2.2.1 e.act e.ix) s₁
      obtain ⟨s₃, h₃⟩ := P.runDet_updEL d hP ν t.2 e.act e.ix e.inp Finset.univ.toList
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
noncomputable def recOf (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N) :
    SqHist F A → IcRec (N.Idx d.k) (SqMsg F)
  | [] => ([], false)
  | x :: h => ((runDet (icStep d.sch (ν d.k) (ν d.r))
      (P.stepE d (d.hide ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) (P.recOf d ν h)).map
        Prod.snd).getD (P.recOf d ν h)

/-- **The local formula of the INT-CTXT rule.** At the executed instance `x` with the history
`pre` before it, every decryption `sdec(c, k[i])` computed by its step that succeeds is at a
ciphertext `c` that an encryption under `k[i]` produced before it: in an earlier instance, or
earlier at `x`. -/
noncomputable def ctxtFml (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N)
    (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  !(((runDet (icStep d.sch (ν d.k) (ν d.r))
      (P.stepE d (d.hide ν) (pre, P.storeOf ν pre) ⟨x.act, x.ix, x.inp⟩)
        ((P.recOf d ν pre).1, false)).map fun y => y.2.2).getD false)

/-- The flag of the record after an entry is the flag before it or the failure of the formula
at the entry. -/
theorem recOf_cons_flag (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N)
    (x : Entry A (SqMsg F)) (h : SqHist F A) :
    (P.recOf d ν (x :: h)).2 = ((P.recOf d ν h).2 || !P.ctxtFml d ν h x) := by
  have hf := runDet_icStep_flag d.sch (ν d.k) (ν d.r)
    (P.stepE d (d.hide ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) (P.recOf d ν h).1
    (P.recOf d ν h).2
  rw [Prod.mk.eta] at hf
  simp only [recOf, ctxtFml, hf, Bool.not_not]
  cases runDet (icStep d.sch (ν d.k) (ν d.r))
    (P.stepE d (d.hide ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) ((P.recOf d ν h).1, false) <;>
    simp

/-- A history falsifying the formula at some entry has a set flag. -/
theorem recOf_of_locBadH (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (P.ctxtFml d) (some ν, h) = true → (P.recOf d ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    rw [recOf_cons_flag, Bool.or_eq_true]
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

/-- A store as the field of a structure, the form in which the reduction keeps it. -/
structure StoreBox (F : FunSig N) (C : CellSig) where
  /-- The store. -/
  get : SqStore F C

/-- The protocol over the INT-CTXT oracle: its state is a valuation, the history and the store,
each step runs `stepE` at the valuation of the state, and `ν` is the initial valuation. -/
noncomputable def oprotE (P : SqProtoS N F A C) (d : EncSpot N F) (ν : NameVal N) :
    OProt (NameVal N × (SqHist F A × StoreBox F C)) (SqEv F A) (SqOut F) d.Q (SqIcAns F) where
  init := (ν, ([], ⟨fun _ => none⟩))
  step t e := (P.stepE d t.1 (t.2.1, t.2.2.get) e).bind fun p =>
    .ret ((t.1, (p.1.1, ⟨p.1.2⟩)), p.2)

/-- `reduce` reads the protocol over the oracle only through its steps, which do not depend on
the initial valuation. -/
theorem reduce_oprotE (P : SqProtoS N F A C) (d : EncSpot N F) (ν ν' : NameVal N) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.oprotE d ν).reduce Z dist n z t h = (P.oprotE d ν').reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [oprotE]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_oprotE P d ν ν' Z dist n z₂ p.1 h₂

/-- At the valuation `ν`, the run of the protocol with the flag of its record has the views of
the protocol over the real INT-CTXT oracle at the hidden valuation, with the record as the
oracle state. -/
theorem prBad_withKey_eq (P : SqProtoS N F A C) (d : EncSpot N F) (hP : P.EncPos d)
    (ν : NameVal N) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => (P.recOf d ν t.1).2) Z =
      prBad ((P.oprotE d (d.hide ν)).plug (icOracle d.sch (ν d.k) (ν d.r)) ([], false))
        (fun st => st.2.2) Z := by
  rw [prBad_eq_flagEnv _ _ rfl, prBad_eq_flagEnv _ _ rfl]
  congr 2
  refine view_eq_of_stepMap_on _ _ (fun t => t.2 = P.storeOf ν t.1)
    (fun t => ((d.hide ν, (t.1, ⟨t.2⟩)), P.recOf d ν t.1)) rfl rfl ?_ ?_ _
  · rintro ⟨h, w⟩ e ht
    refine ⟨Unit, SPComp.pure (), fun _ => ((P.stepKS ν (h, w) e).1,
      ((P.stepKS ν (h, w) e).2, (P.recOf d ν (P.stepKS ν (h, w) e).1.1).2)), ?_, fun _ => ?_⟩
    · simp [withBad, SqProtoS.stepSys, SPComp.map, SPComp.pure_bind]
    · dsimp only at ht ⊢
      subst ht
      exact P.stepKS_storeOf ν h e
  · rintro ⟨h, w⟩ ⟨a, i, inp⟩ ht
    dsimp only at ht
    subst ht
    obtain ⟨s', hs⟩ := P.runDet_stepE d hP ν (h, P.storeOf ν h) ⟨a, i, inp⟩ (P.recOf d ν h)
    have hrun : OracleAdv.run (icOracle d.sch (ν d.k) (ν d.r))
        (P.stepE d (d.hide ν) (h, P.storeOf ν h) ⟨a, i, inp⟩) (P.recOf d ν h) =
        PMF.pure (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩, s') := run_pure_of_runDet _ hs
    have hrun' : OracleAdv.run (icOracle d.sch (ν d.k) (ν d.r))
        ((P.oprotE d (d.hide ν)).step (d.hide ν, (h, ⟨P.storeOf ν h⟩)) ⟨a, i, inp⟩)
          (P.recOf d ν h) =
        PMF.pure (((d.hide ν, ((P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1,
          ⟨(P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.2⟩)),
          (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).2), s') := by
      simp only [oprotE, OracleAdv.run_bind, hrun, PMF.pure_bind, OracleAdv.run_ret]
    have hrec : P.recOf d ν (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 = s' := by
      by_cases he : P.Enabled h a i
      · have e1 : (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 =
            ⟨a, i, inp, histExec h && P.condVal ν (P.storeOf ν h) a i inp,
              if histExec h && P.condVal ν (P.storeOf ν h) a i inp then
                P.outVal ν (P.storeOf ν h) a i inp else .empty⟩ :: h := by
          simp [stepKS, he]
        rw [e1]
        simp [recOf, hs]
      · have e1 : (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 = h := by simp [stepKS, he]
        have e2 : P.stepE d (d.hide ν) (h, P.storeOf ν h) ⟨a, i, inp⟩ =
            .ret ((h, P.storeOf ν h), (false, .empty)) := by simp [stepE, he]
        rw [e2] at hs
        simp only [runDet, Option.some.injEq, Prod.mk.injEq] at hs
        rw [e1, ← hs.2]
    simp [withBad, SqProtoS.stepSys, OProt.plugStep, hrun', sampleFrom_ofPMF_pure,
      SPComp.map, SPComp.pure_bind, hrec]

/-- The reduction from the initial states `init`: it draws the names `ν` and runs the
environment `Z` against the protocol over the INT-CTXT oracle from the state `init ν`; its
output is `true` unless `Z` fails. -/
noncomputable def intCtxtRedFrom (P : SqProtoS N F A C) (d : EncSpot N F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × StoreBox F C)) :
    OracleAdv d.Q (SqIcAns F) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.oprotE d (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
      Z.input.rounds Z.input.init (init ν) Z.heap

/-- **The INT-CTXT reduction**: it draws the names, hides those of `k` and `r`, and runs the
environment `Z` against the protocol over the INT-CTXT oracle; its output is `true` unless `Z`
fails. -/
noncomputable def intCtxtRed (P : SqProtoS N F A C) (d : EncSpot N F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : OracleAdv d.Q (SqIcAns F) Bool :=
  P.intCtxtRedFrom d Z fun ν => (P.oprotE d (d.hide ν)).init

end SqProtoS

/-- Averaging over the valuations is averaging over the names of the distinct symbols `k` and
`r` and over the valuations with those names set to `a` and `b`. -/
theorem sum_update2_eq (k r : N.Sym) (hkr : k ≠ r) (a : N.Idx k → N.Val k)
    (b : N.Idx r → N.Val r) (Y : (N.Idx k → N.Val k) → (N.Idx r → N.Val r) → NameVal N → ℝ≥0∞) :
    ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        Y (ν k) (ν r) (Function.update (Function.update ν k a) r b) =
      ∑ κ : N.Idx k → N.Val k, (Fintype.card (N.Idx k → N.Val k) : ℝ≥0∞)⁻¹ *
        ∑ ρ : N.Idx r → N.Val r, (Fintype.card (N.Idx r → N.Val r) : ℝ≥0∞)⁻¹ *
          ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
            Y κ ρ (Function.update (Function.update ν k a) r b) := by
  have h1 := SqProto.sum_update_eq k a fun κ ν₁ => Y κ (ν₁ r) (Function.update ν₁ r b)
  simp only [Function.update_of_ne hkr.symm] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun κ _ => congrArg _ ?_
  have h2 := SqProto.sum_update_eq r b fun ρ ν₁ => Y κ ρ (Function.update ν₁ k a)
  simp only [Function.update_comm hkr.symm] at h2
  exact h2

open Classical in
/-- **The INT-CTXT rule.** If the names of `k` occur in `P` only as keys of the encryptions and
decryptions of `d`, those of `r` only as the randomness of those encryptions, and no initial term
reads them, then at every executed instance every successful decryption is at a ciphertext
produced before it under its key (`ctxtFml`), except with probability at most the INT-CTXT
advantage of the reduction `intCtxtRed` against the scheme `d.sch`. -/
theorem intctxt_ruleS (P : SqProtoS N F A C) (d : EncSpot N F) (hP : P.EncPos d) :
    SqHoldsHS P (P.ctxtFml d) fun _ Z => IntCtxt_Advantage d.sch (P.intCtxtRed d Z) := by
  intro ζ Z
  rw [P.prBad_sysS_eq (fun s => locBadH (P.ctxtFml d) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_mono _ (fun t ht => P.recOf_of_locBadH d ν t.1 ht) Z) _).trans ?_
  simp_rw [P.prBad_withKey_eq d hP _ Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : IcRec (N.Idx d.k) (SqMsg F) => s.2) rfl
      (fun s q x hx hs => icOracle_stick _ _ _ s q x hx hs) Z) _).trans (le_of_eq ?_)
  simp_rw [P.reduce_oprotE d (d.hide _) (Classical.arbitrary _)]
  refine (sum_update2_eq d.k d.r d.hkr (Classical.arbitrary _) (Classical.arbitrary _)
    fun κ ρ ν₁ => ((OracleAdv.run (icOracle d.sch κ ρ)
      ((P.oprotE d (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
        Z.input.rounds Z.input.init (ν₁, ([], ⟨fun _ => none⟩)) Z.heap)
        ([], false)).map fun x => x.2.2) true).trans ?_
  simp only [IntCtxt_Advantage, SqProtoS.intCtxtRed, SqProtoS.intCtxtRedFrom, EncSpot.hide,
    OracleAdv.run_rand,
    PMF.map_bind, PMF.bind_apply, PMF.uniformFintype_apply, tsum_fintype, SqProtoS.oprotE]

end CatCrypt.Crypto.SquirrelLogic

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUFSig
public import CatCryptCore.Squirrel.State.RO

/-!
# The `euf` rule for signatures over protocols with cells

The signature rule of `CatCrypt.Crypto.SquirrelLogic.EUFSig` for protocols with cells, with the
verification site of the spot either a function symbol `verify(⟨s, ⟨m, p⟩⟩)` or a hash symbol
`ver(⟨m, s⟩, p)` (`VerSite`). In a protocol in which the names of `k` occur only as keys of the
signatures `sign(m, k[i])` and arguments of the public key `pk(k[i])`, and not in the initial
terms of the cells, every successful verification under the public key of `k[i]` at an executed
instance is at a message signed under `k[i]` before it, except with the sum over the key indices
of the EUF-CMA advantage of an explicit reduction against the deterministic scheme of the spot.

## Main results

* `VerSite`, `SigSpotS`, `SigSpotS.sch` — the verification site, the spot and its deterministic
  scheme.
* `STm.SigPosS`, `SqProtoS.SigPosS` — the position condition.
* `STm.evalSS`, `SqProtoS.stepSS`, `STm.runDet_evalSS`, `SqProtoS.runDet_stepSS` — evaluation and
  steps with the signatures under `k[i₀]` asked of the oracle and the verifications under its
  public key checked; against the real oracle they compute the value and the step.
* `SqProtoS.recSig`, `SqProtoS.sigFmlS` — the record of a history and the local formula.
* `SqProtoS.oprotSS`, `SqProtoS.prBad_withKey_eq_oprotSS` — the protocol over the oracle and the
  bad event of the record as the bad event of the oracle state.
* `SqProtoS.eufSigRedSFrom`, `SqProtoS.eufSigRedS` — the EUF-CMA reduction: the forger
  `SigCheck.fsim` of the check adversary `SqProtoS.eufSigAdvS`.
* `euf_sig_ruleS` — `sigFmlS` holds with error
  `∑ i₀, eufcmaAdvantage d.sch.toSigScheme (toEUFAdversary (P.eufSigRedS d i₀ Z))`.
* `STm.sigPosS_roize`, `SqProtoS.withRO_sigPosS` — the position condition at the random oracle,
  when the signature is not an oracle symbol and no answer is a signing key.
* `STm.sigPosS_mapSig`, `SqProtoS.sigPosS_mapSig` — the position condition along a map of
  signatures.
* `STm.SignsOK`, `STm.runDet_evalSS_signed`, `SqProtoS.recSig_signed` — signatures under `k[i₀]`
  of accepted messages only, and the signed messages of the record.
* `STm.signsOK_roize`, `SqProtoS.withRO_signsOK` — signed messages at the random oracle.
* `Examples.SigTestS.sigProto_auth` — a test: signed nonces with a hash verification.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Signatures EUFCheck
open scoped ENNReal

/-- The verification site of a signature spot: a function symbol `f`, read as
`f(⟨s, ⟨m, p⟩⟩)`, or a hash symbol `h`, read as `h(⟨m, s⟩, p)`, for the signature `s` of `m`
under the public key `p`. -/
inductive VerSite (N : NameSig) (F : FunSig N) where
  /-- Verification `f(⟨s, ⟨m, p⟩⟩)`. -/
  | fn (f : F.Fn)
  /-- Verification `h(⟨m, s⟩, p)`. -/
  | hash (h : F.Hs)

/-- A signature spot over protocols with cells: the name symbol `k` of the signing keys, the
public key `pk(k[i])`, the signature `sign(m, k[i])` and the verification site. -/
structure SigSpotS (N : NameSig) (F : FunSig N) where
  /-- Signing keys. -/
  k : N.Sym
  /-- Public key of a signing key. -/
  fpk : F.Fn
  /-- Signature: message `m`, key `k[i]`. -/
  hsig : F.Hs
  /-- Verification site. -/
  site : VerSite N F

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {V : Type}

namespace SigSpotS

variable (d : SigSpotS N F)

/-- The public key of the signing key `v`. -/
noncomputable def pk (v : N.Val d.k) : SqMsg F := F.fn d.fpk (.name d.k v)

/-- The signature of `m` under the signing key `v`. -/
noncomputable def sgn (v : N.Val d.k) (m : SqMsg F) : SqMsg F := F.hash d.hsig m (.name d.k v)

/-- Verification of the signature `s` of `m` under the public key `p` at the site of the spot. -/
noncomputable def ver (p m s : SqMsg F) : Bool :=
  match d.site with
  | .fn f => (F.fn f (.pair s (.pair m p))).isTrue
  | .hash h => (F.hash h (.pair m s) p).isTrue

/-- **The scheme of a signature spot**: the keys are the values of the names of `k`, signing is
`sgn` and verification `ver`. -/
noncomputable def sch : PSigScheme (SqMsg F) (SqMsg F) (N.Val d.k) (SqMsg F) where
  KR := N.Val d.k
  keygen v := (d.pk v, v)
  sign v m := PMF.pure (d.sgn v m)
  verify := d.ver

/-- The scheme of a signature spot is deterministic. -/
noncomputable instance : d.sch.Deterministic := ⟨d.sgn, fun _ _ => rfl⟩

open Classical in
/-- The oracle step of the signing key `v`: signing by `sgn v`, checks by `ver (pk v)`. -/
noncomputable def ostep (v : N.Val d.k) :
    Rec (SqMsg F) → RFCheck.Query (SqMsg F) (SqMsg F) → Option (SqMsg F) × Rec (SqMsg F) :=
  SigCheck.step (d.sgn v) (d.ver (d.pk v))

open Classical in
/-- The oracle of the signing key `v`. -/
noncomputable def orc (v : N.Val d.k) :
    Rec (SqMsg F) → RFCheck.Query (SqMsg F) (SqMsg F) → PMF (Option (SqMsg F) × Rec (SqMsg F)) :=
  SigCheck.oracle (d.sgn v) (d.ver (d.pk v))

/-- The valuation `ν` with a fixed value for the name `k[i₀]`. -/
noncomputable def hide (i₀ : N.Idx d.k) (ν : NameVal N) : NameVal N :=
  Function.update ν d.k (Function.update (ν d.k) i₀ (Classical.arbitrary _))

/-- Hiding keeps the names of the other symbols. -/
theorem hide_of_ne (i₀ : N.Idx d.k) (ν : NameVal N) {s : N.Sym} (hs : s ≠ d.k) :
    d.hide i₀ ν s = ν s := by
  simp [hide, Function.update_of_ne hs]

/-- Hiding keeps the other names of `k`. -/
theorem hide_k_of_ne (i₀ : N.Idx d.k) (ν : NameVal N) {i : N.Idx d.k} (hi : i ≠ i₀) :
    d.hide i₀ ν d.k i = ν d.k i := by
  simp [hide, Function.update_of_ne hi]

/-- Averaging over the valuations is averaging over the name `k[i₀]` and over the valuations
with `k[i₀]` hidden. -/
theorem sum_hide_eq (i₀ : N.Idx d.k) (Y : N.Val d.k → NameVal N → ℝ≥0∞) :
    ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ * Y (ν d.k i₀) (d.hide i₀ ν) =
      ∑ v : N.Val d.k, (Fintype.card (N.Val d.k) : ℝ≥0∞)⁻¹ *
        ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ * Y v (d.hide i₀ ν) := by
  let e : NameVal N × N.Val d.k ≃ NameVal N × N.Val d.k :=
    { toFun := fun p => (Function.update p.1 d.k (Function.update (p.1 d.k) i₀ p.2), p.1 d.k i₀)
      invFun := fun p => (Function.update p.1 d.k (Function.update (p.1 d.k) i₀ p.2), p.1 d.k i₀)
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  set cV := (Fintype.card (N.Val d.k) : ℝ≥0∞)⁻¹
  set cN := (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹
  have h1 : ∑ v : N.Val d.k, cV * ∑ ν : NameVal N, cN * Y v (d.hide i₀ ν) =
      ∑ p : NameVal N × N.Val d.k, cV * (cN * Y p.2 (d.hide i₀ p.1)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have h2 := (Equiv.sum_comp e fun p => cV * (cN * Y p.2 (d.hide i₀ p.1))).symm
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, hide, Function.update_idem, Function.update_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

end SigSpotS

namespace STm

open Classical in
/-- **The position condition of a signature spot**: the names of `k` occur only as keys of the
signatures `sign(m, k[i])` and as arguments of the public key `pk(k[i])`. -/
noncomputable def SigPosS (d : SigSpotS N F) : STm N F V → Bool
  | name s _ => !decide (s = d.k)
  | cst _ => true
  | bool _ => true
  | fn f t => match t.keyIdx d.k with
    | some _ => decide (f = d.fpk)
    | none => t.SigPosS d
  | hash h t u => t.SigPosS d && match u.keyIdx d.k with
    | some _ => decide (h = d.hsig)
    | none => u.SigPosS d
  | pair t u => t.SigPosS d && u.SigPosS d
  | fst t => t.SigPosS d
  | snd t => t.SigPosS d
  | ite c t e => c.SigPosS d && t.SigPosS d && e.SigPosS d
  | eq t u => t.SigPosS d && u.SigPosS d
  | input => true
  | var _ => true

open Classical in
/-- Evaluation with the signatures under `k[i₀]` asked of the oracle and the verifications under
the public key `p` checked: `sign(m, k[i₀])` is the signing query `m`, `pk(k[i₀])` is `p`, and a
verification at the site of the spot, `f(⟨s, ⟨m, p⟩⟩)` or `h(⟨m, s⟩, p)`, is the check `(m, s)`;
at the valuation `ν`, the input `inp` and the valuation `ρ` of the variables. -/
noncomputable def evalSS (d : SigSpotS N F) (i₀ : N.Idx d.k) (p : SqMsg F) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → OracleAdv (SigQ F) (Option (SqMsg F)) (SqMsg F)
  | name s i => .ret (.name s (ν s i))
  | cst c => .ret (.dat c)
  | bool b => .ret (.bool b)
  | fn f t => match t.keyIdx d.k with
    | some i => if i = i₀ then .ret p else .ret (F.fn f (.name d.k (ν d.k i)))
    | none => (t.evalSS d i₀ p ν inp ρ).bind fun x =>
        if d.site = .fn f ∧ x = .pair x.fst (.pair x.snd.fst p) then
          .query (.inr (x.snd.fst, x.fst)) fun _ => .ret (F.fn f x)
        else .ret (F.fn f x)
  | hash h t u => (t.evalSS d i₀ p ν inp ρ).bind fun m => match u.keyIdx d.k with
    | some i => if i = i₀ then .query (.inl m) fun o => .ret (o.getD .empty)
        else .ret (F.hash h m (.name d.k (ν d.k i)))
    | none => (u.evalSS d i₀ p ν inp ρ).bind fun w =>
        if d.site = .hash h ∧ w = p ∧ m = .pair m.fst m.snd then
          .query (.inr (m.fst, m.snd)) fun _ => .ret (F.hash h m w)
        else .ret (F.hash h m w)
  | pair t u => (t.evalSS d i₀ p ν inp ρ).bind fun v =>
      (u.evalSS d i₀ p ν inp ρ).bind fun w => .ret (.pair v w)
  | fst t => (t.evalSS d i₀ p ν inp ρ).bind fun v => .ret v.fst
  | snd t => (t.evalSS d i₀ p ν inp ρ).bind fun v => .ret v.snd
  | ite c t e => (c.evalSS d i₀ p ν inp ρ).bind fun b =>
      if b.isTrue then t.evalSS d i₀ p ν inp ρ else e.evalSS d i₀ p ν inp ρ
  | eq t u => (t.evalSS d i₀ p ν inp ρ).bind fun v =>
      (u.evalSS d i₀ p ν inp ρ).bind fun w => .ret (.bool (decide (v = w)))
  | input => .ret inp
  | var x => .ret (ρ x)

/-- **Evaluation against the real signature oracle.** For a term in position form, the
deterministic run of `evalSS` at the valuation with `k[i₀]` hidden, with the public key of
`ν k i₀`, against the oracle of `ν k i₀` returns the value of the term at `ν`. -/
theorem runDet_evalSS (d : SigSpotS N F) (i₀ : N.Idx d.k) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    ∀ t : STm N F V, t.SigPosS d = true → ∀ s, ∃ s', runDet (d.ostep (ν d.k i₀))
      (t.evalSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) inp ρ) s = some (t.eval ν inp ρ, s') := by
  intro t
  induction t with
  | name s i =>
    intro h s₀
    refine ⟨s₀, ?_⟩
    simp only [SigPosS, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp [evalSS, runDet, eval, d.hide_of_ne i₀ ν h]
  | cst c => exact fun _ s₀ => ⟨s₀, rfl⟩
  | bool b => exact fun _ s₀ => ⟨s₀, rfl⟩
  | input => exact fun _ s₀ => ⟨s₀, rfl⟩
  | var x => exact fun _ s₀ => ⟨s₀, rfl⟩
  | fst t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalSS, runDet_bind, h₁, runDet, eval]⟩
  | snd t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalSS, runDet_bind, h₁, runDet, eval]⟩
  | pair t u iht ihu =>
    intro h s₀
    simp only [SigPosS, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu h.2 s₁
    exact ⟨s₂, by simp [evalSS, runDet_bind, h₁, h₂, runDet, eval]⟩
  | eq t u iht ihu =>
    intro h s₀
    simp only [SigPosS, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu h.2 s₁
    exact ⟨s₂, by simp [evalSS, runDet_bind, h₁, h₂, runDet, eval]⟩
  | ite c t e ihc iht ihe =>
    intro h s₀
    simp only [SigPosS, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := ihc h.1.1 s₀
    by_cases hc : (c.eval ν inp ρ).isTrue = true
    · obtain ⟨s₂, h₂⟩ := iht h.1.2 s₁
      exact ⟨s₂, by simp [evalSS, runDet_bind, h₁, h₂, eval, hc]⟩
    · obtain ⟨s₂, h₂⟩ := ihe h.2 s₁
      exact ⟨s₂, by simp [evalSS, runDet_bind, h₁, h₂, eval, hc]⟩
  | fn f t ih =>
    intro h s₀
    cases hk : t.keyIdx d.k with
    | some i =>
      obtain rfl := eq_name_of_keyIdx hk
      simp only [SigPosS, hk, decide_eq_true_eq] at h
      subst h
      by_cases hi : i = i₀
      · subst hi
        exact ⟨s₀, by simp [evalSS, hk, runDet, eval, SigSpotS.pk]⟩
      · exact ⟨s₀, by simp [evalSS, hk, hi, runDet, eval, d.hide_k_of_ne i₀ ν hi]⟩
    | none =>
      simp only [SigPosS, hk] at h
      obtain ⟨s₁, h₁⟩ := ih h s₀
      by_cases hc : d.site = .fn f ∧ t.eval ν inp ρ = .pair (t.eval ν inp ρ).fst
          (.pair (t.eval ν inp ρ).snd.fst (d.pk (ν d.k i₀)))
      · refine ⟨(d.ostep (ν d.k i₀) s₁
          (.inr ((t.eval ν inp ρ).snd.fst, (t.eval ν inp ρ).fst))).2, ?_⟩
        simp only [evalSS, hk, runDet_bind, h₁, Option.bind_some]
        split_ifs with h'
        · simp [runDet, eval]
        · exact absurd hc h'
      · refine ⟨s₁, ?_⟩
        simp only [evalSS, hk, runDet_bind, h₁, Option.bind_some]
        split_ifs with h'
        · exact absurd h' hc
        · simp [runDet, eval]
  | hash h t u iht ihu =>
    intro hP s₀
    cases hk : u.keyIdx d.k with
    | none =>
      simp only [SigPosS, hk, Bool.and_eq_true] at hP
      obtain ⟨s₁, h₁⟩ := iht hP.1 s₀
      obtain ⟨s₂, h₂⟩ := ihu hP.2 s₁
      by_cases hc : d.site = .hash h ∧ u.eval ν inp ρ = d.pk (ν d.k i₀) ∧
          t.eval ν inp ρ = .pair (t.eval ν inp ρ).fst (t.eval ν inp ρ).snd
      · refine ⟨(d.ostep (ν d.k i₀) s₂
          (.inr ((t.eval ν inp ρ).fst, (t.eval ν inp ρ).snd))).2, ?_⟩
        simp only [evalSS, hk, runDet_bind, h₁, h₂, Option.bind_some]
        split_ifs with h'
        · simp [runDet, eval]
        · exact absurd hc h'
      · refine ⟨s₂, ?_⟩
        simp only [evalSS, hk, runDet_bind, h₁, h₂, Option.bind_some]
        split_ifs with h'
        · exact absurd h' hc
        · simp [runDet, eval]
    | some i =>
      obtain rfl := eq_name_of_keyIdx hk
      simp only [SigPosS, hk, Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨ht, rfl⟩ := hP
      obtain ⟨s₁, h₁⟩ := iht ht s₀
      by_cases hi : i = i₀
      · subst hi
        refine ⟨Rec.reveal (t.eval ν inp ρ) s₁, ?_⟩
        simp only [evalSS, hk, ite_true, runDet_bind, h₁, Option.bind_some]
        simp [runDet, eval, SigSpotS.ostep, SigCheck.step, SigSpotS.sgn]
      · exact ⟨s₁, by simp [evalSS, hk, hi, runDet_bind, h₁, runDet, eval,
          d.hide_k_of_ne i₀ ν hi]⟩

end STm

/-! ## Protocols with cells over the signature oracle -/

namespace SqProtoS

/-- The position condition of a signature spot in a protocol with cells: the initial terms read
no name of `k`, and the conditions, outputs and update terms are in position form. -/
def SigPosS (P : SqProtoS N F A C) (d : SigSpotS N F) : Prop :=
  (∀ c s, (P.init c).occurs d.k s = false) ∧
    (∀ a i, (P.cond a i).SigPosS d = true) ∧ (∀ a i, (P.out a i).SigPosS d = true) ∧
    ∀ a i c t, P.upd a i c = some t → t.SigPosS d = true

/-- The cells read their initial terms equally at the valuation with `k[i₀]` hidden. -/
theorem cellVal_hideS (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) (w : SqStore F C) :
    P.cellVal (d.hide i₀ ν) w = P.cellVal ν w := by
  funext c
  simp only [cellVal]
  congr 1
  refine STm.eval_congr _ _ _ fun s y hy => ?_
  have hk : s ≠ d.k := fun h => by subst h; simp [hP.1 c y] at hy
  rw [d.hide_of_ne i₀ ν hk]

/-- The updates of `(a, i)` over the signature oracle, for the cells of the list `L`. -/
noncomputable def updSL (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (p : SqMsg F) (ν : NameVal N) (w : SqStore F C) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    List (CRef C) → OracleAdv (SigQ F) (Option (SqMsg F)) (SqStore F C)
  | [] => .ret w
  | r :: L => (P.updSL d i₀ p ν w a i inp L).bind fun w' => match P.upd a i r with
    | some t => (t.evalSS d i₀ p ν inp (P.cellVal ν w)).bind fun v =>
        .ret (Function.update w' r (some v))
    | none => .ret w'

open Classical in
/-- The updates over the signature oracle against the real oracle: for a list without
repetition, the store with the cells of the list updated. -/
theorem runDet_updSL (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) (w : SqStore F C) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    ∀ L : List (CRef C), L.Nodup → ∀ s, ∃ s', runDet (d.ostep (ν d.k i₀))
      (P.updSL d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) w a i inp L) s =
        some (fun r => if r ∈ L then P.updStore ν w a i inp r else w r, s') := by
  intro L
  induction L with
  | nil => intro _ s; exact ⟨s, by simp [updSL, runDet]⟩
  | cons r L ih =>
    intro hL s
    obtain ⟨hr, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨s₁, h₁⟩ := ih hL s
    cases hu : P.upd a i r with
    | none =>
      refine ⟨s₁, ?_⟩
      simp only [updSL, runDet_bind, h₁, Option.bind_some, hu, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [hr, updStore, hu]
      · simp [hr']
    | some t =>
      obtain ⟨s₂, h₂⟩ := STm.runDet_evalSS d i₀ ν inp (P.cellVal ν w) t (hP.2.2.2 a i r t hu) s₁
      refine ⟨s₂, ?_⟩
      simp only [updSL, runDet_bind, h₁, Option.bind_some, hu, cellVal_hideS P d hP, h₂, runDet]
      congr 2
      funext r'
      by_cases hr' : r' = r
      · subst hr'
        simp [updStore, hu]
      · simp [hr']

open Classical in
/-- One activation over the signature oracle of `k[i₀]` with the public key `p`: `stepKS` with
the terms evaluated by `STm.evalSS`, the condition first, then, when `exec` holds, the output and
the updates. -/
noncomputable def stepSS (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (p : SqMsg F) (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    OracleAdv (SigQ F) (Option (SqMsg F)) ((SqHist F A × SqStore F C) × SqOut F) :=
  if P.Enabled t.1 e.act e.ix then
    ((P.cond e.act e.ix).evalSS d i₀ p ν e.inp (P.cellVal ν t.2)).bind fun c =>
      if histExec t.1 && c.isTrue then
        ((P.out e.act e.ix).evalSS d i₀ p ν e.inp (P.cellVal ν t.2)).bind fun o =>
          (P.updSL d i₀ p ν t.2 e.act e.ix e.inp Finset.univ.toList).bind fun w =>
            .ret ((⟨e.act, e.ix, e.inp, true, o⟩ :: t.1, w), (true, o))
      else .ret ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2), (false, .empty))
  else .ret (t, (false, .empty))

open Classical in
/-- **A step against the real signature oracle** is the step at the valuation. -/
theorem runDet_stepSS (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A)
    (s : Rec (SqMsg F)) :
    ∃ s', runDet (d.ostep (ν d.k i₀)) (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) t e) s =
      some (P.stepKS ν t e, s') := by
  unfold stepSS stepKS
  by_cases he : P.Enabled t.1 e.act e.ix
  · simp only [he, ite_true]
    obtain ⟨s₁, h₁⟩ := STm.runDet_evalSS d i₀ ν e.inp (P.cellVal (d.hide i₀ ν) t.2) _
      (hP.2.1 e.act e.ix) s
    rw [runDet_bind, h₁, Option.bind_some]
    simp only [cellVal_hideS P d hP, condVal, outVal] at h₁ ⊢
    by_cases hb : (histExec t.1 && ((P.cond e.act e.ix).eval ν e.inp (P.cellVal ν t.2)).isTrue)
      = true
    · obtain ⟨s₂, h₂⟩ := STm.runDet_evalSS d i₀ ν e.inp (P.cellVal ν t.2) _
        (hP.2.2.1 e.act e.ix) s₁
      obtain ⟨s₃, h₃⟩ := P.runDet_updSL d hP i₀ ν t.2 e.act e.ix e.inp Finset.univ.toList
        (Finset.nodup_toList _) s₂
      refine ⟨s₃, ?_⟩
      simp only [hb, ite_true, runDet_bind, h₂, Option.bind_some, h₃, runDet]
      simp [Finset.mem_toList]
    · refine ⟨s₁, ?_⟩
      simp only [Bool.not_eq_true] at hb
      simp [hb, runDet]
  · exact ⟨s, by simp [he, runDet]⟩

/-! ## The record and the formula -/

/-- The record of the signature oracle of `k[i₀]` after a history at the valuation `ν`, the
newest entry first: each entry replays the program of its step. -/
noncomputable def recSig (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (ν : NameVal N) : SqHist F A → Rec (SqMsg F)
  | [] => ([], false)
  | x :: h => ((runDet (d.ostep (ν d.k i₀))
      (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩)
        (P.recSig d i₀ ν h)).map Prod.snd).getD (P.recSig d i₀ ν h)

/-- The local formula of the signature rule at the key index `i₀`: the step of the entry `x`
after the history `pre` sets no flag, so every verification under the public key of `k[i₀]`
computed by it that succeeds is at a message signed under `k[i₀]` before it. -/
noncomputable def sigFmlAtS (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (ν : NameVal N) (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  !(((runDet (d.ostep (ν d.k i₀))
      (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) (pre, P.storeOf ν pre) ⟨x.act, x.ix, x.inp⟩)
        ((P.recSig d i₀ ν pre).1, false)).map fun y => y.2.2).getD false)

open Classical in
/-- **The local formula of the signature rule for protocols with cells.** At the executed
instance `x` with the history `pre` before it, for every key index `i`, every verification under
the public key of `k[i]` computed by its step that succeeds is at a message signed under `k[i]`
before it: in an earlier instance, or earlier at `x`. -/
noncomputable def sigFmlS (P : SqProtoS N F A C) (d : SigSpotS N F) (ν : NameVal N)
    (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  decide (∀ i₀, P.sigFmlAtS d i₀ ν pre x = true)

open Classical in
/-- The flag of the record after an entry is the flag before it or the failure of the formula
at the entry. -/
theorem recSig_cons_flag (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (ν : NameVal N) (x : Entry A (SqMsg F)) (h : SqHist F A) :
    (P.recSig d i₀ ν (x :: h)).2 = ((P.recSig d i₀ ν h).2 || !P.sigFmlAtS d i₀ ν h x) := by
  have hf := SigCheck.runDet_step_flag (d.sgn (ν d.k i₀)) (d.ver (d.pk (ν d.k i₀)))
    (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩)
    (P.recSig d i₀ ν h).1 (P.recSig d i₀ ν h).2
  rw [Prod.mk.eta] at hf
  simp only [recSig, sigFmlAtS, SigSpotS.ostep, hf, Bool.not_not]
  cases runDet (SigCheck.step (d.sgn (ν d.k i₀)) (d.ver (d.pk (ν d.k i₀))))
    (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩)
    ((P.recSig d i₀ ν h).1, false) <;> simp

/-- A history falsifying the formula at some entry has a set flag at some key index. -/
theorem recSig_of_locBadH (P : SqProtoS N F A C) (d : SigSpotS N F) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (P.sigFmlS d) (some ν, h) = true →
      ∃ i₀, (P.recSig d i₀ ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    simp only [locBadH, List.any_cons, Bool.or_eq_true, List.any_eq_true] at H
    have hx : P.sigFmlS d ν h x = false → ∃ i₀, (P.recSig d i₀ ν (x :: h)).2 = true := by
      intro hf
      simp only [sigFmlS, decide_eq_false_iff_not, not_forall, Bool.not_eq_true] at hf
      obtain ⟨i₀, hi⟩ := hf
      exact ⟨i₀, by rw [recSig_cons_flag, hi]; simp⟩
    rcases H with H | ⟨y, hy, H⟩
    · rw [histBefore_cons_self] at H
      exact hx (by simpa using H)
    · by_cases hyx : y = x
      · subst hyx
        rw [histBefore_cons_self] at H
        exact hx (by simpa using H)
      · rw [histBefore_cons_of_ne h hyx] at H
        obtain ⟨i₀, hi⟩ := ih (by simp only [locBadH, List.any_eq_true]; exact ⟨y, hy, H⟩)
        exact ⟨i₀, by rw [recSig_cons_flag, hi]; simp⟩

/-! ## The reduction -/

/-- The protocol over the signature oracle of `k[i₀]` with the public key `p`: its state is a
valuation, the history and the store, each step runs `stepSS` at the valuation of the state, and
`ν` is the initial valuation. -/
noncomputable def oprotSS (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (p : SqMsg F) (ν : NameVal N) :
    OProt (NameVal N × (SqHist F A × StoreBox F C)) (SqEv F A) (SqOut F) (SigQ F)
      (Option (SqMsg F)) where
  init := (ν, ([], ⟨fun _ => none⟩))
  step t e := (P.stepSS d i₀ p t.1 (t.2.1, t.2.2.get) e).bind fun q =>
    .ret ((t.1, (q.1.1, ⟨q.1.2⟩)), q.2)

/-- `reduce` reads the protocol over the oracle only through its steps, which do not depend on
the initial valuation. -/
theorem reduce_oprotSS (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k) (p : SqMsg F)
    (ν ν' : NameVal N) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.oprotSS d i₀ p ν).reduce Z dist n z t h =
      (P.oprotSS d i₀ p ν').reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [oprotSS]
      congr 1
      funext q
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_oprotSS P d i₀ p ν ν' Z dist n z₂ q.1 h₂

/-- At the valuation `ν`, the run of the steps `stepKS` of the protocol with the flag of its record
at `k[i₀]` has the views of the protocol over the real signature oracle of `ν k i₀` at the
valuation with `k[i₀]` hidden, with the record as the oracle state. -/
theorem prBad_withKey_eq_oprotSS (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => (P.recSig d i₀ ν t.1).2) Z =
      prBad ((P.oprotSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν)).plug (d.orc (ν d.k i₀))
        ([], false)) (fun st => st.2.2) Z := by
  rw [prBad_eq_flagEnv _ _ rfl, prBad_eq_flagEnv _ _ rfl]
  congr 2
  refine view_eq_of_stepMap_on _ _ (fun t => t.2 = P.storeOf ν t.1)
    (fun t => ((d.hide i₀ ν, (t.1, ⟨t.2⟩)), P.recSig d i₀ ν t.1)) rfl rfl ?_ ?_ _
  · rintro ⟨h, w⟩ e ht
    refine ⟨Unit, SPComp.pure (), fun _ => ((P.stepKS ν (h, w) e).1,
      ((P.stepKS ν (h, w) e).2, (P.recSig d i₀ ν (P.stepKS ν (h, w) e).1.1).2)), ?_,
      fun _ => ?_⟩
    · simp [withBad, stepSys, SPComp.map, SPComp.pure_bind]
    · dsimp only at ht ⊢
      subst ht
      exact P.stepKS_storeOf ν h e
  · rintro ⟨h, w⟩ ⟨a, i, inp⟩ ht
    dsimp only at ht
    subst ht
    obtain ⟨s', hs⟩ := P.runDet_stepSS d hP i₀ ν (h, P.storeOf ν h) ⟨a, i, inp⟩
      (P.recSig d i₀ ν h)
    have hrun : OracleAdv.run (d.orc (ν d.k i₀))
        (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) (h, P.storeOf ν h) ⟨a, i, inp⟩)
          (P.recSig d i₀ ν h) =
        PMF.pure (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩, s') := run_pure_of_runDet _ hs
    have hrun' : OracleAdv.run (d.orc (ν d.k i₀))
        ((P.oprotSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν)).step
          (d.hide i₀ ν, (h, ⟨P.storeOf ν h⟩)) ⟨a, i, inp⟩) (P.recSig d i₀ ν h) =
        PMF.pure (((d.hide i₀ ν, ((P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1,
          ⟨(P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.2⟩)),
          (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).2), s') := by
      simp only [oprotSS, OracleAdv.run_bind, hrun, PMF.pure_bind, OracleAdv.run_ret]
    have hrec : P.recSig d i₀ ν (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 = s' := by
      by_cases he : P.Enabled h a i
      · have e1 : (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 =
            ⟨a, i, inp, histExec h && P.condVal ν (P.storeOf ν h) a i inp,
              if histExec h && P.condVal ν (P.storeOf ν h) a i inp then
                P.outVal ν (P.storeOf ν h) a i inp else .empty⟩ :: h := by
          simp [stepKS, he]
        rw [e1]
        simp [recSig, hs]
      · have e1 : (P.stepKS ν (h, P.storeOf ν h) ⟨a, i, inp⟩).1.1 = h := by simp [stepKS, he]
        have e2 : P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) (h, P.storeOf ν h) ⟨a, i, inp⟩ =
            .ret ((h, P.storeOf ν h), (false, .empty)) := by simp [stepSS, he]
        rw [e2] at hs
        simp only [runDet, Option.some.injEq, Prod.mk.injEq] at hs
        rw [e1, ← hs.2]
    simp [withBad, stepSys, OProt.plugStep, hrun', sampleFrom_ofPMF_pure,
      SPComp.map, SPComp.pure_bind, hrec]

/-- The check adversary from the initial states `init`: it draws the names `ν` and runs the
environment `Z` against the protocol over the signature oracle of `k[i₀]` with the public key
`p` from the state `init ν`; its output is `true` unless `Z` fails. -/
noncomputable def eufSigAdvSFrom (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × StoreBox F C)) (p : SqMsg F) :
    OracleAdv (SigQ F) (Option (SqMsg F)) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.oprotSS d i₀ p (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
      Z.input.rounds Z.input.init (init ν) Z.heap

/-- **The check adversary of the signature rule** at `k[i₀]` with the public key `p`: it draws
the names, hides `k[i₀]`, and runs the environment `Z` against the protocol over the signature
oracle; its output is `true` unless `Z` fails. -/
noncomputable def eufSigAdvS (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (p : SqMsg F) :
    OracleAdv (SigQ F) (Option (SqMsg F)) Bool :=
  P.eufSigAdvSFrom d i₀ Z (fun ν => (d.hide i₀ ν, ([], ⟨fun _ => none⟩))) p

open Classical in
/-- The EUF-CMA reduction from the initial states `init`: on the public key `p`, the forger
`SigCheck.fsim` of the check adversary `eufSigAdvSFrom`. -/
noncomputable def eufSigRedSFrom (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × (SqHist F A × StoreBox F C)) (p : SqMsg F) :
    OracleAdv (SqMsg F) (SqMsg F) (SqMsg F × SqMsg F) :=
  SigCheck.fsim (d.ver p) (.empty, .empty) (P.eufSigAdvSFrom d i₀ Z init p) []

/-- **The EUF-CMA reduction of the signature rule for protocols with cells** at `k[i₀]`: on the
public key `p`, the forger `SigCheck.fsim` of the check adversary `eufSigAdvS`. -/
noncomputable def eufSigRedS (P : SqProtoS N F A C) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (p : SqMsg F) :
    OracleAdv (SqMsg F) (SqMsg F) (SqMsg F × SqMsg F) :=
  P.eufSigRedSFrom d i₀ Z (fun ν => (d.hide i₀ ν, ([], ⟨fun _ => none⟩))) p

/-- At the valuation `ν`, the bad event of `sigFmlS` has probability at most the sum over the
key indices of the probability that the record sets its flag. -/
theorem prBad_sigFmlS_le (P : SqProtoS N F A C) (d : SigSpotS N F) (ν : NameVal N) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => locBadH (P.sigFmlS d) (some ν, t.1)) Z ≤
      ∑ i₀ : N.Idx d.k, prBad (P.stepSys ν) (fun t => (P.recSig d i₀ ν t.1).2) Z := by
  refine prBad_finset_le _ Finset.univ _ _ (fun t ht => ?_) Z
  obtain ⟨i₀, hi⟩ := P.recSig_of_locBadH d ν t.1 ht
  exact ⟨i₀, Finset.mem_univ _, hi⟩

open Classical in
/-- At the key index `i₀`, the average over the valuations of the probability that the record
sets its flag is at most the EUF-CMA advantage of `eufSigRedS`. -/
theorem sum_prBad_le_eufcmaS (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad (P.stepSys ν) (fun t => (P.recSig d i₀ ν t.1).2) Z ≤
      eufcmaAdvantage d.sch.toSigScheme (toEUFAdversary (P.eufSigRedS d i₀ Z)) := by
  simp_rw [P.prBad_withKey_eq_oprotSS d hP i₀ _ Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : Rec (SqMsg F) => s.2) rfl
      (fun s q x hx hs => SigCheck.oracle_stick _ _ s q x hx hs) Z) _).trans ?_
  simp_rw [P.reduce_oprotSS d i₀ _ (d.hide i₀ _) (Classical.arbitrary _)]
  refine (le_of_eq (d.sum_hide_eq i₀ fun v ν₁ => ((OracleAdv.run (d.orc v)
      ((P.oprotSS d i₀ (d.pk v) (Classical.arbitrary _)).reduce Z.input
        (fun _ => SPComp.pure true) Z.input.rounds Z.input.init (ν₁, ([], ⟨fun _ => none⟩))
          Z.heap) ([], false)).map fun x => x.2.2) true)).trans ?_
  refine (le_of_eq ?_).trans
    (SigCheck.flag_le_eufcma d.sch (.empty, .empty) (P.eufSigAdvS d i₀ Z))
  simp only [eufSigAdvS, eufSigAdvSFrom, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply,
    PMF.uniformFintype_apply, tsum_fintype, oprotSS]
  rfl

end SqProtoS

open Classical in
/-- **The signature rule for protocols with cells.** If the names of `k` occur in `P` only as
keys of the signatures `sign(m, k[i])` and as arguments of the public key `pk(k[i])` of the spot
`d`, and no initial term reads them, then at every executed instance every successful
verification at the site of `d` under the public key of `k[i]` is at a message signed under
`k[i]` before it (`sigFmlS`), except with probability at most the sum over the key indices `i₀`
of the EUF-CMA advantage of `eufSigRedS` against the scheme `d.sch`. -/
theorem euf_sig_ruleS (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d) :
    SqHoldsHS P (P.sigFmlS d) fun _ Z => ∑ i₀ : N.Idx d.k,
      eufcmaAdvantage d.sch.toSigScheme (toEUFAdversary (P.eufSigRedS d i₀ Z)) := by
  intro ζ Z
  rw [P.prBad_sysS_eq (fun s => locBadH (P.sigFmlS d) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right (P.prBad_sigFmlS_le d ν Z) _).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i₀ _ => by
    simpa only [Finset.mul_sum] using P.sum_prBad_le_eufcmaS d hP i₀ Z

/-! ## Signature positions at the random oracle -/

namespace STm

variable {q : ℕ}

/-- A term without a name of `k` has no key index at `k`. -/
theorem keyIdx_eq_none_of_occurs (k : N.Sym) (t : STm N F V) (ht : ∀ y, t.occurs k y = false) :
    t.keyIdx k = none := by
  cases t with
  | name s i =>
    by_cases hs : s = k
    · subst hs
      have := ht i
      simp [occurs] at this
    · simp [keyIdx, hs]
  | _ => rfl

/-- A term in which no name of the signing keys occurs is in position form. -/
theorem sigPosS_of_occurs (sd : SigSpotS N F) (t : STm N F V)
    (ht : ∀ y, t.occurs sd.k y = false) : t.SigPosS sd = true := by
  induction t with
  | name s i =>
    simp only [SigPosS, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro rfl
    have := ht i
    simp [occurs] at this
  | fn f t ih =>
    simp only [SigPosS, keyIdx_eq_none_of_occurs sd.k t ht]
    exact ih ht
  | hash h t u iht ihu =>
    have hu : ∀ y, u.occurs sd.k y = false := fun y => by
      have := ht y
      simp only [occurs, Bool.or_eq_false_iff] at this
      exact this.2
    simp only [SigPosS, keyIdx_eq_none_of_occurs sd.k u hu, Bool.and_eq_true]
    refine ⟨iht fun y => ?_, ihu hu⟩
    have := ht y
    simp only [occurs, Bool.or_eq_false_iff] at this
    exact this.1
  | _ => simp_all [SigPosS, occurs]

/-- The key index of a term along a renaming of its variables. -/
theorem keyIdx_bind_var {W : Type} (k : N.Sym) (f : V → W) (t : STm N F V) :
    (t.bind fun r => .var (f r)).keyIdx k = t.keyIdx k := by
  cases t <;> rfl

/-- The position form along a renaming of the variables. -/
theorem sigPosS_bind_var {W : Type} (sd : SigSpotS N F) (f : V → W) (t : STm N F V) :
    (t.bind fun r => .var (f r)).SigPosS sd = t.SigPosS sd := by
  induction t with
  | fn g t ih => simp only [bind, SigPosS, keyIdx_bind_var, ih]
  | hash h t u iht ihu => simp only [bind, SigPosS, keyIdx_bind_var, iht, ihu]
  | _ => simp_all [bind, SigPosS]

/-- Lookups are in position form when their table and key are. -/
theorem sigPosS_tblFound (sd : SigSpotS N F) :
    ∀ (n : ℕ) (c k : STm N F V), c.SigPosS sd = true → k.SigPosS sd = true →
      (tblFound n c k).SigPosS sd = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := sigPosS_tblFound sd n (.snd (.snd c)) k (by simpa [SigPosS] using hc) hk
    simp [tblFound, SigPosS, hc, hk, this]

/-- The values of lookups are in position form when their table and key are. -/
theorem sigPosS_tblVal (sd : SigSpotS N F) :
    ∀ (n : ℕ) (c k : STm N F V), c.SigPosS sd = true → k.SigPosS sd = true →
      (tblVal n c k).SigPosS sd = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := sigPosS_tblVal sd n (.snd (.snd c)) k (by simpa [SigPosS] using hc) hk
    simp [tblVal, SigPosS, hc, hk, this]

/-- Upserts are in position form when their table, key and value are. -/
theorem sigPosS_tblUpsert (sd : SigSpotS N F) (n : ℕ) (c k v : STm N F V)
    (hc : c.SigPosS sd = true) (hk : k.SigPosS sd = true) (hv : v.SigPosS sd = true) :
    (tblUpsert n c k v).SigPosS sd = true := by
  simp [tblUpsert, tblIns, SigPosS, hc, hk, hv, sigPosS_tblFound sd n c k hc hk]

/-- `roize` keeps a literal name and makes no other term a name. -/
theorem keyIdx_roize (d : ROSpot N F A q) (site : ℕ → STm N F V) (k : N.Sym) (t : STm N F V)
    (st : ℕ × STm N F V) : (t.roize d site st).1.keyIdx k = t.keyIdx k := by
  cases t with
  | hash h t u =>
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t u st hro]
      rfl
    · simp only [roize, hro, Bool.false_eq_true, ite_false]
      rfl
  | _ => rfl

/-- **Signature positions through `roize`.** When the signature symbol is not an oracle symbol,
no tag and no answer is a name of the signing keys, a term and a table term in position form
give a result and a final table term in position form. -/
theorem sigPosS_roize (d : ROSpot N F A q) (sd : SigSpotS N F) (hsig : d.isRO sd.hsig = false)
    (site : ℕ → STm N F V) (hs : ∀ j, (site j).SigPosS sd = true) (t : STm N F V) :
    ∀ st : ℕ × STm N F V, t.SigPosS sd = true → st.2.SigPosS sd = true →
      (t.roize d site st).1.SigPosS sd = true ∧ (t.roize d site st).2.2.SigPosS sd = true := by
  have htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F V)).SigPosS sd = true :=
    fun h => sigPosS_of_occurs sd _ fun y =>
      occurs_bind_eq_false _ y _ (fun x => x.elim) _ (d.tag_occ h _ y)
  induction t with
  | hash h t u iht ihu =>
    intro st ht hst
    by_cases hro : d.isRO h = true
    · have hne : h ≠ sd.hsig := fun he => by rw [he, hsig] at hro; exact absurd hro (by simp)
      have hu : u.keyIdx sd.k = none := by
        cases hk : u.keyIdx sd.k with
        | none => rfl
        | some _ => simp [SigPosS, hk, hne] at ht
      simp only [SigPosS, hu, Bool.and_eq_true] at ht
      obtain ⟨h1, h2⟩ := iht st ht.1 hst
      obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
      rw [roize_hash_ro d site h t u st hro]
      have hkey : (roKey d h (t.roize d site st).1 (u.roize d site (t.roize d site st).2).1).SigPosS
          sd = true := by simp [roKey, SigPosS, htag, h1, h3]
      have hup := sigPosS_tblUpsert sd d.cap _ _ (site (u.roize d site (t.roize d site st).2).2.1)
        h4 hkey (hs _)
      exact ⟨sigPosS_tblVal sd _ _ _ hup hkey, hup⟩
    · simp only [SigPosS, Bool.and_eq_true] at ht
      obtain ⟨h1, h2⟩ := iht st ht.1 hst
      simp only [roize, hro, Bool.false_eq_true, ite_false, SigPosS, keyIdx_roize,
        Bool.and_eq_true]
      cases hk : u.keyIdx sd.k with
      | none =>
        rw [hk] at ht
        obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
        exact ⟨⟨h1, h3⟩, h4⟩
      | some y =>
        rw [hk] at ht
        obtain rfl := eq_name_of_keyIdx hk
        exact ⟨⟨h1, ht.2⟩, h2⟩
  | fn f t ih =>
    intro st ht hst
    cases hk : t.keyIdx sd.k with
    | none =>
      simp only [SigPosS, hk] at ht
      obtain ⟨h1, h2⟩ := ih st ht hst
      simp only [roize, SigPosS, keyIdx_roize, hk]
      exact ⟨h1, h2⟩
    | some y =>
      simp only [SigPosS, hk] at ht
      rw [eq_name_of_keyIdx hk]
      simp only [roize, SigPosS, keyIdx]
      exact ⟨by simpa using ht, hst⟩
  | pair t u iht ihu =>
    intro st ht hst
    simp only [SigPosS, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, SigPosS, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | fst t ih => exact fun st ht hst => ih st ht hst
  | snd t ih => exact fun st ht hst => ih st ht hst
  | ite c t e ihc iht ihe =>
    intro st ht hst
    simp only [SigPosS, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ihc st ht.1.1 hst
    obtain ⟨h3, h4⟩ := iht _ ht.1.2 h2
    obtain ⟨h5, h6⟩ := ihe _ ht.2 h4
    simp only [roize, SigPosS, Bool.and_eq_true]
    exact ⟨⟨⟨h1, h3⟩, h5⟩, h6⟩
  | eq t u iht ihu =>
    intro st ht hst
    simp only [SigPosS, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, SigPosS, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | _ => exact fun st ht hst => ⟨ht, hst⟩

end STm

namespace SqProtoS

variable {q : ℕ}

/-- An answer of the oracle is in position form when no answer symbol is the symbol of the
signing keys. -/
theorem sigPosS_siteAns (d : ROSpot N F A q) (sd : SigSpotS N F) (hans : ∀ b j, d.ans b j ≠ sd.k)
    {V : Type} (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ) :
    (d.siteAns (V := V) x j).SigPosS sd = true := by
  unfold ROSpot.siteAns
  split
  · simp [STm.SigPosS, hans]
  · rfl

/-- A lifted term is in position form exactly when the term is. -/
theorem sigPosS_liftC (sd : SigSpotS N F) (t : STm N F (CRef C)) :
    (liftC t).SigPosS sd = t.SigPosS sd :=
  STm.sigPosS_bind_var sd CellSig.embRef t

/-- The updates of `roUpds` and their final table term are in position form when the updates of
the instance and the table term before them are. -/
theorem sigPosS_roUpds (P : SqProtoS N F A C) (d : ROSpot N F A q) (sd : SigSpotS N F)
    (hsig : d.isRO sd.hsig = false) (hans : ∀ b j, d.ans b j ≠ sd.k) (a : A.Act) (i : A.Ix a)
    (hu : ∀ r u, P.upd a i r = some u → u.SigPosS sd = true) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)), st.2.SigPosS sd = true →
      (∀ r t, (P.roUpds d a i L st).1 r = some t → t.SigPosS sd = true) ∧
      (P.roUpds d a i L st).2.2.SigPosS sd = true := by
  intro L
  induction L with
  | nil => exact fun st hst => ⟨fun r t ht => by simp [roUpds_nil] at ht, hst⟩
  | cons r rs ih =>
    intro st hst
    cases hur : P.upd a i r with
    | none => simpa [roUpds_cons, hur] using ih st hst
    | some u =>
      obtain ⟨h1, h2⟩ := STm.sigPosS_roize d sd hsig _ (fun j => sigPosS_siteAns d sd hans _ j)
        (liftC u) st (by rw [sigPosS_liftC]; exact hu r u hur) hst
      obtain ⟨h3, h4⟩ := ih _ h2
      simp only [roUpds_cons, hur]
      refine ⟨fun r' t ht => ?_, h4⟩
      by_cases hr : r' = r
      · simp only [hr, ite_true, Option.some.injEq] at ht
        subst ht
        exact h1
      · simp only [hr, ite_false] at ht
        exact h3 r' t ht

/-- **Signature positions at the random oracle.** If the names of the signing keys occur in `P`
only in position form, the signature symbol is not an oracle symbol and no answer symbol is the
symbol of the signing keys, they occur in `P.withRO d` only in position form. -/
theorem withRO_sigPosS (P : SqProtoS N F A C) (d : ROSpot N F A q) (sd : SigSpotS N F)
    (hP : P.SigPosS sd) (hsig : d.isRO sd.hsig = false) (hans : ∀ b j, d.ans b j ≠ sd.k) :
    (P.withRO d).SigPosS sd := by
  obtain ⟨hinit, hc, ho, hu⟩ := hP
  have hthr : ∀ a i, (P.roThread d a i).1.1.SigPosS sd = true ∧
      (P.roThread d a i).1.2.1.SigPosS sd = true ∧
      (∀ r t, (P.roThread d a i).1.2.2 r = some t → t.SigPosS sd = true) ∧
      (P.roThread d a i).2.2.SigPosS sd = true := by
    intro a i
    have hs := fun j => sigPosS_siteAns (V := CRef C.withTbl) d sd hans (.inl ⟨a, i⟩) j
    obtain ⟨c1, c2⟩ := STm.sigPosS_roize d sd hsig _ hs (liftC (P.cond a i)) (0, .var C.roTbl)
      (by rw [sigPosS_liftC]; exact hc a i) rfl
    obtain ⟨o1, o2⟩ := STm.sigPosS_roize d sd hsig _ hs (liftC (P.out a i)) _
      (by rw [sigPosS_liftC]; exact ho a i) c2
    obtain ⟨u1, u2⟩ := sigPosS_roUpds P d sd hsig hans a i (fun r u h => hu a i r u h) _ _ o2
    exact ⟨c1, o1, u1, u2⟩
  have hq : ∀ k : Fin q, (roQuery (C := C) d k).SigPosS sd = true := fun k =>
    STm.sigPosS_tblUpsert sd _ _ _ _ rfl rfl (sigPosS_siteAns d sd hans _ _)
  refine ⟨fun r s => ?_, fun a i => ?_, fun a i => ?_, fun a i r t ht => ?_⟩
  · rcases r with ⟨c | u, x⟩
    · exact hinit ⟨c, x⟩ s
    · rfl
  · rcases a with a | u
    · exact (hthr a i).1
    · rfl
  · rcases a with a | u
    · exact (hthr a i).2.1
    · exact STm.sigPosS_tblVal sd _ _ _ (hq i) rfl
  · rcases a with a | u
    · rcases r with ⟨c | w, x⟩
      · exact (hthr a i).2.2.1 ⟨c, x⟩ t ht
      · change some (P.roThread d a i).2.2 = some t at ht
        obtain rfl := Option.some.inj ht
        exact (hthr a i).2.2.2
    · rcases r with ⟨c | w, x⟩
      · exact absurd ht (by simp [withRO])
      · change some (roQuery d i) = some t at ht
        obtain rfl := Option.some.inj ht
        exact hq i

end SqProtoS

/-! ## Signature positions along a map of signatures -/

namespace STm

variable {N' : NameSig} {F' : FunSig N'}

/-- Along a map injective on symbols, a mapped term is a name of the image of `k` exactly when the
term is a name of `k`. -/
theorem keyIdx_mapSig_isSome (σ : SqSigMap N F N' F') (hσ : Function.Injective σ.sym) (k : N.Sym)
    (t : STm N F V) : ((t.mapSig σ).keyIdx (σ.sym k)).isSome = (t.keyIdx k).isSome := by
  cases t with
  | name s i =>
    by_cases hs : s = k
    · subst hs
      simp [mapSig, keyIdx]
    · have hs' : σ.sym s ≠ σ.sym k := fun h => hs (hσ h)
      simp [mapSig, keyIdx, hs, hs']
  | _ => rfl

/-- **Signature positions along a map of signatures.** Along a map injective on symbols, function
and hash symbols, a term is in position form at the image of a spot exactly when it is in position
form at the spot. -/
theorem sigPosS_mapSig (σ : SqSigMap N F N' F') (sd : SigSpotS N F) (sd' : SigSpotS N' F')
    (hk : sd'.k = σ.sym sd.k) (hpk : sd'.fpk = σ.fn sd.fpk) (hsg : sd'.hsig = σ.hs sd.hsig)
    (hsym : Function.Injective σ.sym) (hfn : Function.Injective σ.fn)
    (hhs : Function.Injective σ.hs) (t : STm N F V) :
    (t.mapSig σ).SigPosS sd' = t.SigPosS sd := by
  have hkey : ∀ u : STm N F V, ((u.mapSig σ).keyIdx sd'.k).isSome = (u.keyIdx sd.k).isSome :=
    fun u => by rw [hk]; exact keyIdx_mapSig_isSome σ hsym sd.k u
  induction t with
  | name s i => simp only [mapSig, SigPosS, hk, hsym.eq_iff]
  | fn f t ih =>
    simp only [mapSig, SigPosS]
    have := hkey t
    cases h : t.keyIdx sd.k <;> cases h' : (t.mapSig σ).keyIdx sd'.k <;>
      simp_all [hfn.eq_iff]
  | hash h t u iht ihu =>
    simp only [mapSig, SigPosS, iht]
    have := hkey u
    cases h1 : u.keyIdx sd.k <;> cases h2 : (u.mapSig σ).keyIdx sd'.k <;>
      (try rw [hsg]) <;> first | (congr 1; exact decide_eq_decide.mpr hhs.eq_iff) | simp_all
  | _ => simp_all [mapSig, SigPosS]

end STm

/-- The position condition along a map of signatures injective on symbols, function and hash
symbols, at the image of the spot, when the mapped initial terms read no signing key. -/
theorem SqProtoS.sigPosS_mapSig {N' : NameSig} {F' : FunSig N'} (σ : SqSigMap N F N' F')
    (P : SqProtoS N F A C) (sd : SigSpotS N F) (sd' : SigSpotS N' F') (hk : sd'.k = σ.sym sd.k)
    (hpk : sd'.fpk = σ.fn sd.fpk) (hsg : sd'.hsig = σ.hs sd.hsig)
    (hsym : Function.Injective σ.sym) (hfn : Function.Injective σ.fn)
    (hhs : Function.Injective σ.hs) (hP : P.SigPosS sd)
    (hinit : ∀ c s, ((P.init c).mapSig σ).occurs sd'.k s = false) : (P.mapSig σ).SigPosS sd' := by
  have hm := fun t : STm N F (CRef C) => STm.sigPosS_mapSig σ sd sd' hk hpk hsg hsym hfn hhs t
  refine ⟨hinit, fun a i => ?_, fun a i => ?_, fun a i c t ht => ?_⟩
  · exact (hm _).trans (hP.2.1 a i)
  · exact (hm _).trans (hP.2.2.1 a i)
  · simp only [SqProtoS.mapSig, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact (hm _).trans (hP.2.2.2 a i c u hu)

/-! ## The signed messages of the record -/

namespace STm

open Classical in
/-- Every signature under `k[i₀]` in the term signs a message accepted by `ok`. -/
noncomputable def SignsOK (d : SigSpotS N F) (i₀ : N.Idx d.k) (ok : STm N F V → Bool) :
    STm N F V → Bool
  | name _ _ => true
  | cst _ => true
  | bool _ => true
  | fn _ t => t.SignsOK d i₀ ok
  | hash _ t u => t.SignsOK d i₀ ok && u.SignsOK d i₀ ok && match u.keyIdx d.k with
    | some i => !decide (i = i₀) || ok t
    | none => true
  | pair t u => t.SignsOK d i₀ ok && u.SignsOK d i₀ ok
  | fst t => t.SignsOK d i₀ ok
  | snd t => t.SignsOK d i₀ ok
  | ite c t e => c.SignsOK d i₀ ok && t.SignsOK d i₀ ok && e.SignsOK d i₀ ok
  | eq t u => t.SignsOK d i₀ ok && u.SignsOK d i₀ ok
  | input => true
  | var _ => true

open Classical in
/-- **The signed messages of an evaluation.** Against the oracle of `ν k i₀`, the evaluation of a
term in position form whose signatures under `k[i₀]` sign messages accepted by `ok` signs only
values of accepted messages: from a record whose signed messages satisfy `M` it ends at one whose
signed messages satisfy `M`, when the value of every accepted message satisfies `M`. -/
theorem runDet_evalSS_signed (d : SigSpotS N F) (i₀ : N.Idx d.k) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (ok : STm N F V → Bool) (M : SqMsg F → Prop)
    (hok : ∀ t, ok t = true → M (t.eval ν inp ρ)) :
    ∀ t : STm N F V, t.SigPosS d = true → t.SignsOK d i₀ ok = true →
      ∀ (s : Rec (SqMsg F)) x s', (∀ m ∈ s.1, M m) →
        runDet (d.ostep (ν d.k i₀)) (t.evalSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) inp ρ) s =
          some (x, s') → ∀ m ∈ s'.1, M m := by
  have hret : ∀ {α : Type} (a : α) (s : Rec (SqMsg F)) x s', (∀ m ∈ s.1, M m) →
      runDet (d.ostep (ν d.k i₀)) (OracleAdv.ret a) s = some (x, s') → ∀ m ∈ s'.1, M m := by
    intro α a s x s' hs h
    simp only [runDet, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hs
  intro t
  induction t with
  | fn f t ih =>
    intro hp ho st x st' hs h
    cases hk : t.keyIdx d.k with
    | some i =>
      simp only [evalSS, hk] at h
      split_ifs at h
      · exact hret _ st x st' hs h
      · exact hret _ st x st' hs h
    | none =>
      simp only [SigPosS, hk] at hp
      simp only [SignsOK] at ho
      simp only [evalSS, hk, runDet_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨y, s1⟩, h1, h2⟩ := h
      have hs1 := ih hp ho st y s1 hs h1
      split_ifs at h2
      · simp only [runDet, SigSpotS.ostep, SigCheck.step, Option.some.injEq, Prod.mk.injEq] at h2
        rw [← h2.2]
        exact hs1
      · exact hret _ s1 x st' hs1 h2
  | hash h t u iht ihu =>
    intro hp ho st x st' hs hr
    simp only [SigPosS, Bool.and_eq_true] at hp
    simp only [SignsOK, Bool.and_eq_true] at ho
    simp only [evalSS, runDet_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨y, s1⟩, h1, h2⟩ := hr
    have hs1 := iht hp.1 ho.1.1 st y s1 hs h1
    obtain ⟨s1', h1'⟩ := runDet_evalSS d i₀ ν inp ρ t hp.1 st
    have hy : y = t.eval ν inp ρ := by
      rw [h1'] at h1
      exact (Prod.mk.inj (Option.some.inj h1)).1.symm
    cases hk : u.keyIdx d.k with
    | some i =>
      simp only [hk] at h2 ho
      split_ifs at h2 with hi
      · subst hi
        simp only [runDet, SigSpotS.ostep, SigCheck.step, Rec.reveal, Option.some.injEq,
          Prod.mk.injEq] at h2
        rw [← h2.2]
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · rw [hy]
          exact hok t (by simpa using ho.2)
        · exact hs1 m hm
      · exact hret _ s1 x st' hs1 h2
    | none =>
      simp only [hk] at h2 hp
      simp only [runDet_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨w, s2⟩, h3, h4⟩ := h2
      have hs2 := ihu hp.2 ho.1.2 s1 w s2 hs1 h3
      split_ifs at h4
      · simp only [runDet, SigSpotS.ostep, SigCheck.step, Option.some.injEq,
          Prod.mk.injEq] at h4
        rw [← h4.2]
        exact hs2
      · exact hret _ s2 x st' hs2 h4
  | pair t u iht ihu =>
    intro hp ho st x st' hs hr
    simp only [SigPosS, Bool.and_eq_true] at hp
    simp only [SignsOK, Bool.and_eq_true] at ho
    simp only [evalSS, runDet_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨y, s1⟩, h1, ⟨w, s2⟩, h3, h4⟩ := hr
    exact hret _ s2 x st' (ihu hp.2 ho.2 s1 w s2 (iht hp.1 ho.1 st y s1 hs h1) h3) h4
  | fst t ih =>
    intro hp ho st x st' hs hr
    simp only [evalSS, runDet_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨y, s1⟩, h1, h2⟩ := hr
    exact hret _ s1 x st' (ih hp ho st y s1 hs h1) h2
  | snd t ih =>
    intro hp ho st x st' hs hr
    simp only [evalSS, runDet_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨y, s1⟩, h1, h2⟩ := hr
    exact hret _ s1 x st' (ih hp ho st y s1 hs h1) h2
  | ite c t e ihc iht ihe =>
    intro hp ho st x st' hs hr
    simp only [SigPosS, Bool.and_eq_true] at hp
    simp only [SignsOK, Bool.and_eq_true] at ho
    simp only [evalSS, runDet_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨y, s1⟩, h1, h2⟩ := hr
    have hs1 := ihc hp.1.1 ho.1.1 st y s1 hs h1
    split_ifs at h2
    · exact iht hp.1.2 ho.1.2 s1 x st' hs1 h2
    · exact ihe hp.2 ho.2 s1 x st' hs1 h2
  | eq t u iht ihu =>
    intro hp ho st x st' hs hr
    simp only [SigPosS, Bool.and_eq_true] at hp
    simp only [SignsOK, Bool.and_eq_true] at ho
    simp only [evalSS, runDet_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨y, s1⟩, h1, ⟨w, s2⟩, h3, h4⟩ := hr
    exact hret _ s2 x st' (ihu hp.2 ho.2 s1 w s2 (iht hp.1 ho.1 st y s1 hs h1) h3) h4
  | name s i => exact fun _ _ st x st' hs h => hret _ st x st' hs h
  | cst c => exact fun _ _ st x st' hs h => hret _ st x st' hs h
  | bool b => exact fun _ _ st x st' hs h => hret _ st x st' hs h
  | input => exact fun _ _ st x st' hs h => hret _ st x st' hs h
  | var v => exact fun _ _ st x st' hs h => hret _ st x st' hs h

end STm

namespace SqProtoS

open Classical in
/-- The updates over the signature oracle sign only values of accepted messages. -/
theorem runDet_updSL_signed (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) (ok : STm N F (CRef C) → Bool) (M : SqMsg F → Prop)
    (hok : ∀ inp ρ t, ok t = true → M (t.eval ν inp ρ)) (w : SqStore F C) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) (hu : ∀ r t, P.upd a i r = some t → t.SignsOK d i₀ ok = true) :
    ∀ (L : List (CRef C)) (s : Rec (SqMsg F)) x s', (∀ m ∈ s.1, M m) →
      runDet (d.ostep (ν d.k i₀))
          (P.updSL d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) w a i inp L) s = some (x, s') →
        ∀ m ∈ s'.1, M m := by
  intro L
  induction L with
  | nil =>
    intro s x s' hs h
    simp only [updSL, runDet, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hs
  | cons r L ih =>
    intro s x s' hs h
    simp only [updSL, runDet_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨w', s1⟩, h1, h2⟩ := h
    have hs1 := ih s w' s1 hs h1
    cases hr : P.upd a i r with
    | none =>
      simp only [hr, runDet, Option.some.injEq, Prod.mk.injEq] at h2
      rw [← h2.2]
      exact hs1
    | some t =>
      simp only [hr, runDet_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨v, s2⟩, h3, h4⟩ := h2
      have hs2 := STm.runDet_evalSS_signed d i₀ ν inp (P.cellVal (d.hide i₀ ν) w) ok M
        (fun t ht => hok _ _ t ht) t (hP.2.2.2 a i r t hr) (hu r t hr) s1 v s2 hs1 h3
      simp only [runDet, Option.some.injEq, Prod.mk.injEq] at h4
      rw [← h4.2]
      exact hs2

open Classical in
/-- A step over the signature oracle signs only values of accepted messages. -/
theorem runDet_stepSS_signed (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) (ok : STm N F (CRef C) → Bool) (M : SqMsg F → Prop)
    (hok : ∀ inp ρ t, ok t = true → M (t.eval ν inp ρ))
    (hc : ∀ a i, (P.cond a i).SignsOK d i₀ ok = true)
    (ho : ∀ a i, (P.out a i).SignsOK d i₀ ok = true)
    (hu : ∀ a i r t, P.upd a i r = some t → t.SignsOK d i₀ ok = true)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    ∀ (s : Rec (SqMsg F)) y s', (∀ m ∈ s.1, M m) →
      runDet (d.ostep (ν d.k i₀)) (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) t e) s =
        some (y, s') → ∀ m ∈ s'.1, M m := by
  intro s y s' hs h
  unfold stepSS at h
  split_ifs at h with he
  · simp only [runDet_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c, s1⟩, h1, h2⟩ := h
    have hs1 := STm.runDet_evalSS_signed d i₀ ν e.inp _ ok M (fun t ht => hok _ _ t ht) _
      (hP.2.1 _ _) (hc _ _) s c s1 hs h1
    split_ifs at h2
    · simp only [runDet_bind, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨o, s2⟩, h3, ⟨w, s3⟩, h4, h5⟩ := h2
      have hs2 := STm.runDet_evalSS_signed d i₀ ν e.inp _ ok M (fun t ht => hok _ _ t ht) _
        (hP.2.2.1 _ _) (ho _ _) s1 o s2 hs1 h3
      have hs3 := P.runDet_updSL_signed d hP i₀ ν ok M hok t.2 e.act e.ix e.inp (hu e.act e.ix) _
        s2 w s3 hs2 h4
      simp only [runDet, Option.some.injEq, Prod.mk.injEq] at h5
      rw [← h5.2]
      exact hs3
    · simp only [runDet, Option.some.injEq, Prod.mk.injEq] at h2
      rw [← h2.2]
      exact hs1
  · simp only [runDet, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hs

open Classical in
/-- **The signed messages of the record.** In a protocol in position form whose conditions,
outputs and updates sign under `k[i₀]` only messages accepted by `ok`, every message signed in the
record of a history satisfies `M`, when the value of every accepted message at every input and
every valuation of the cells does. -/
theorem recSig_signed (P : SqProtoS N F A C) (d : SigSpotS N F) (hP : P.SigPosS d)
    (i₀ : N.Idx d.k) (ν : NameVal N) (ok : STm N F (CRef C) → Bool) (M : SqMsg F → Prop)
    (hok : ∀ inp ρ t, ok t = true → M (t.eval ν inp ρ))
    (hc : ∀ a i, (P.cond a i).SignsOK d i₀ ok = true)
    (ho : ∀ a i, (P.out a i).SignsOK d i₀ ok = true)
    (hu : ∀ a i r t, P.upd a i r = some t → t.SignsOK d i₀ ok = true) :
    ∀ h : SqHist F A, ∀ m ∈ (P.recSig d i₀ ν h).1, M m := by
  intro h
  induction h with
  | nil => simp [recSig]
  | cons x h ih =>
    simp only [recSig]
    cases hr : runDet (d.ostep (ν d.k i₀)) (P.stepSS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν)
        (h, P.storeOf ν h) ⟨x.act, x.ix, x.inp⟩) (P.recSig d i₀ ν h) with
    | none => exact ih
    | some r =>
      obtain ⟨y, s'⟩ := r
      exact P.runDet_stepSS_signed d hP i₀ ν ok M hok hc ho hu _ _ _ y s' ih hr

end SqProtoS

/-! ## Signed messages at the random oracle -/

namespace STm

variable {q : ℕ}

/-- A term without a name of the signing keys signs nothing under them. -/
theorem signsOK_of_occurs (d : SigSpotS N F) (i₀ : N.Idx d.k) (ok : STm N F V → Bool)
    (t : STm N F V) (ht : ∀ y, t.occurs d.k y = false) : t.SignsOK d i₀ ok = true := by
  induction t with
  | fn f t ih => exact ih ht
  | hash h t u iht ihu =>
    have h1 : ∀ y, t.occurs d.k y = false := fun y => by
      have := ht y
      simp only [occurs, Bool.or_eq_false_iff] at this
      exact this.1
    have h2 : ∀ y, u.occurs d.k y = false := fun y => by
      have := ht y
      simp only [occurs, Bool.or_eq_false_iff] at this
      exact this.2
    simp [SignsOK, iht h1, ihu h2, keyIdx_eq_none_of_occurs d.k u h2]
  | _ => simp_all [SignsOK, occurs]

/-- The signed messages along a renaming of the variables. -/
theorem signsOK_bind_var {W : Type} (d : SigSpotS N F) (i₀ : N.Idx d.k) (ok : STm N F W → Bool)
    (f : V → W) (t : STm N F V) :
    (t.bind fun r => .var (f r)).SignsOK d i₀ ok =
      t.SignsOK d i₀ (fun u => ok (u.bind fun r => .var (f r))) := by
  induction t with
  | hash h t u iht ihu => simp only [bind, SignsOK, keyIdx_bind_var, iht, ihu]
  | _ => simp_all [bind, SignsOK]

/-- Lookups sign what their table and key sign. -/
theorem signsOK_tblFound (d : SigSpotS N F) (i₀ : N.Idx d.k) (ok : STm N F V → Bool) :
    ∀ (n : ℕ) (c k : STm N F V), c.SignsOK d i₀ ok = true → k.SignsOK d i₀ ok = true →
      (tblFound n c k).SignsOK d i₀ ok = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := signsOK_tblFound d i₀ ok n (.snd (.snd c)) k (by simpa [SignsOK] using hc) hk
    simp [tblFound, SignsOK, hc, hk, this]

/-- The values of lookups sign what their table and key sign. -/
theorem signsOK_tblVal (d : SigSpotS N F) (i₀ : N.Idx d.k) (ok : STm N F V → Bool) :
    ∀ (n : ℕ) (c k : STm N F V), c.SignsOK d i₀ ok = true → k.SignsOK d i₀ ok = true →
      (tblVal n c k).SignsOK d i₀ ok = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := signsOK_tblVal d i₀ ok n (.snd (.snd c)) k (by simpa [SignsOK] using hc) hk
    simp [tblVal, SignsOK, hc, hk, this]

/-- Upserts sign what their table, key and value sign. -/
theorem signsOK_tblUpsert (d : SigSpotS N F) (i₀ : N.Idx d.k) (ok : STm N F V → Bool) (n : ℕ)
    (c k v : STm N F V) (hc : c.SignsOK d i₀ ok = true) (hk : k.SignsOK d i₀ ok = true)
    (hv : v.SignsOK d i₀ ok = true) : (tblUpsert n c k v).SignsOK d i₀ ok = true := by
  simp [tblUpsert, tblIns, SignsOK, hc, hk, hv, signsOK_tblFound d i₀ ok n c k hc hk]

/-- **Signed messages through `roize`.** When `roize` keeps the accepted messages accepted and no
tag and no answer is a name of the signing keys, a term and a table term that sign only accepted
messages give a result and a final table term that do. -/
theorem signsOK_roize (ro : ROSpot N F A q) (d : SigSpotS N F) (i₀ : N.Idx d.k)
    (ok : STm N F V → Bool) (site : ℕ → STm N F V) (hs : ∀ j, (site j).SignsOK d i₀ ok = true)
    (hok : ∀ t st, ok t = true → ok (t.roize ro site st).1 = true) (t : STm N F V) :
    ∀ st : ℕ × STm N F V, t.SignsOK d i₀ ok = true → st.2.SignsOK d i₀ ok = true →
      (t.roize ro site st).1.SignsOK d i₀ ok = true ∧
        (t.roize ro site st).2.2.SignsOK d i₀ ok = true := by
  have htag : ∀ h, ((ro.tag h).bind (Empty.elim : Empty → STm N F V)).SignsOK d i₀ ok = true :=
    fun h => signsOK_of_occurs d i₀ ok _ fun y =>
      occurs_bind_eq_false _ y _ (fun x => x.elim) _ (ro.tag_occ h _ y)
  induction t with
  | hash h t u iht ihu =>
    intro st ht hst
    simp only [SignsOK, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.1.2 h2
    by_cases hro : ro.isRO h = true
    · rw [roize_hash_ro ro site h t u st hro]
      have hkey : (roKey ro h (t.roize ro site st).1
          (u.roize ro site (t.roize ro site st).2).1).SignsOK d i₀ ok = true := by
        simp [roKey, SignsOK, htag, h1, h3]
      have hup := signsOK_tblUpsert d i₀ ok ro.cap _ _
        (site (u.roize ro site (t.roize ro site st).2).2.1) h4 hkey (hs _)
      exact ⟨signsOK_tblVal d i₀ ok _ _ _ hup hkey, hup⟩
    · simp only [roize, hro, Bool.false_eq_true, ite_false, SignsOK, keyIdx_roize,
        Bool.and_eq_true]
      refine ⟨⟨⟨h1, h3⟩, ?_⟩, h4⟩
      have h5 := ht.2
      cases hk : u.keyIdx d.k with
      | none => rfl
      | some y =>
        rw [hk] at h5
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h5 ⊢
        exact h5.imp_right (hok t st)
  | fn f t ih => exact fun st ht hst => ih st ht hst
  | pair t u iht ihu =>
    intro st ht hst
    simp only [SignsOK, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, SignsOK, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | fst t ih => exact fun st ht hst => ih st ht hst
  | snd t ih => exact fun st ht hst => ih st ht hst
  | ite c t e ihc iht ihe =>
    intro st ht hst
    simp only [SignsOK, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ihc st ht.1.1 hst
    obtain ⟨h3, h4⟩ := iht _ ht.1.2 h2
    obtain ⟨h5, h6⟩ := ihe _ ht.2 h4
    simp only [roize, SignsOK, Bool.and_eq_true]
    exact ⟨⟨⟨h1, h3⟩, h5⟩, h6⟩
  | eq t u iht ihu =>
    intro st ht hst
    simp only [SignsOK, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, SignsOK, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | _ => exact fun st ht hst => ⟨ht, hst⟩

end STm

namespace SqProtoS

variable {q : ℕ}

/-- An answer of the oracle signs nothing. -/
theorem signsOK_siteAns (ro : ROSpot N F A q) (d : SigSpotS N F) (i₀ : N.Idx d.k) {V : Type}
    (ok : STm N F V → Bool) (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ) :
    (ro.siteAns (V := V) x j).SignsOK d i₀ ok = true := by
  unfold ROSpot.siteAns
  split <;> rfl

/-- The updates of `roUpds` and their final table term sign only accepted messages when the lifted
updates of the instance and the table term before them do. -/
theorem signsOK_roUpds (P : SqProtoS N F A C) (ro : ROSpot N F A q) (d : SigSpotS N F)
    (i₀ : N.Idx d.k) (ok : STm N F (CRef C.withTbl) → Bool) (a : A.Act) (i : A.Ix a)
    (hok : ∀ t st, ok t = true → ok (t.roize ro (ro.siteAns (.inl ⟨a, i⟩)) st).1 = true)
    (hu : ∀ r u, P.upd a i r = some u → (liftC u).SignsOK d i₀ ok = true) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)), st.2.SignsOK d i₀ ok = true →
      (∀ r t, (P.roUpds ro a i L st).1 r = some t → t.SignsOK d i₀ ok = true) ∧
      (P.roUpds ro a i L st).2.2.SignsOK d i₀ ok = true := by
  intro L
  induction L with
  | nil => exact fun st hst => ⟨fun r t ht => by simp [roUpds_nil] at ht, hst⟩
  | cons r rs ih =>
    intro st hst
    cases hur : P.upd a i r with
    | none => simpa [roUpds_cons, hur] using ih st hst
    | some u =>
      obtain ⟨h1, h2⟩ := STm.signsOK_roize ro d i₀ ok _ (fun j => signsOK_siteAns ro d i₀ ok _ j)
        hok (liftC u) st (hu r u hur) hst
      obtain ⟨h3, h4⟩ := ih _ h2
      simp only [roUpds_cons, hur]
      refine ⟨fun r' t ht => ?_, h4⟩
      by_cases hr : r' = r
      · simp only [hr, ite_true, Option.some.injEq] at ht
        subst ht
        exact h1
      · simp only [hr, ite_false] at ht
        exact h3 r' t ht

/-- **Signed messages at the random oracle.** When the lifted conditions, outputs and updates of
`P` sign under `k[i₀]` only accepted messages and `roize` keeps the accepted messages accepted, the
conditions, outputs and updates of `P.withRO ro` sign only accepted messages. -/
theorem withRO_signsOK (P : SqProtoS N F A C) (ro : ROSpot N F A q) (d : SigSpotS N F)
    (i₀ : N.Idx d.k) (ok : STm N F (CRef C.withTbl) → Bool)
    (hok : ∀ x t st, ok t = true → ok (t.roize ro (ro.siteAns x) st).1 = true)
    (hc : ∀ a i, (liftC (P.cond a i)).SignsOK d i₀ ok = true)
    (ho : ∀ a i, (liftC (P.out a i)).SignsOK d i₀ ok = true)
    (hu : ∀ a i r u, P.upd a i r = some u → (liftC u).SignsOK d i₀ ok = true) :
    (∀ a i, ((P.withRO ro).cond a i).SignsOK d i₀ ok = true) ∧
      (∀ a i, ((P.withRO ro).out a i).SignsOK d i₀ ok = true) ∧
      ∀ a i r t, (P.withRO ro).upd a i r = some t → t.SignsOK d i₀ ok = true := by
  have hthr : ∀ a i, (P.roThread ro a i).1.1.SignsOK d i₀ ok = true ∧
      (P.roThread ro a i).1.2.1.SignsOK d i₀ ok = true ∧
      (∀ r t, (P.roThread ro a i).1.2.2 r = some t → t.SignsOK d i₀ ok = true) ∧
      (P.roThread ro a i).2.2.SignsOK d i₀ ok = true := by
    intro a i
    have hs := fun j => signsOK_siteAns (V := CRef C.withTbl) ro d i₀ ok (.inl ⟨a, i⟩) j
    obtain ⟨c1, c2⟩ := STm.signsOK_roize ro d i₀ ok _ hs (hok _) (liftC (P.cond a i))
      (0, .var C.roTbl) (hc a i) rfl
    obtain ⟨o1, o2⟩ := STm.signsOK_roize ro d i₀ ok _ hs (hok _) (liftC (P.out a i)) _
      (ho a i) c2
    obtain ⟨u1, u2⟩ := signsOK_roUpds P ro d i₀ ok a i (hok _) (fun r u h => hu a i r u h) _ _ o2
    exact ⟨c1, o1, u1, u2⟩
  have hq : ∀ k : Fin q, (roQuery (C := C) ro k).SignsOK d i₀ ok = true := fun k =>
    STm.signsOK_tblUpsert d i₀ ok _ _ _ _ rfl rfl (signsOK_siteAns ro d i₀ ok _ _)
  refine ⟨fun a i => ?_, fun a i => ?_, fun a i r t ht => ?_⟩
  · rcases a with a | u
    · exact (hthr a i).1
    · rfl
  · rcases a with a | u
    · exact (hthr a i).2.1
    · exact STm.signsOK_tblVal d i₀ ok _ _ _ (hq i) rfl
  · rcases a with a | u
    · rcases r with ⟨c | w, x⟩
      · exact (hthr a i).2.2.1 ⟨c, x⟩ t ht
      · change some (P.roThread ro a i).2.2 = some t at ht
        obtain rfl := Option.some.inj ht
        exact (hthr a i).2.2.2
    · rcases r with ⟨c | w, x⟩
      · exact absurd ht (by simp [withRO])
      · change some (roQuery ro i) = some t at ht
        obtain rfl := Option.some.inj ht
        exact hq i

end SqProtoS

/-! ## A test: a signer and a verifier with a hash verification -/

namespace Examples.SigTestS

open Examples.SigAuth (SSym sNames SAct sActs)

variable {m : ℕ} {W : Type} [Fintype W] [Nonempty W] {G : FunSig (sNames m W)}
  (fpk : G.Fn) (hsig hver : G.Hs)

/-- The spot of the key `key` with the public key `fpk`, the signature `hsig` and the hash
verification `hver`. -/
abbrev spot : SigSpotS (sNames m W) G := ⟨SSym.key, fpk, hsig, .hash hver⟩

/-- **Signed nonces with a hash verification.** Signer session `j` outputs `⟨n[j], sign(n[j],
key)⟩`, the action `pub` outputs the public key, and the verifier accepts an input `⟨m, s⟩` when
`ver(⟨m, s⟩, pk(key))` holds; no cell. -/
def sigProto : SqProtoS (sNames m W) G (sActs m) CellSig.empty where
  init r := r.1.elim
  cond a _ := match a with
    | .acc => .hash hver .input (.fn fpk (.name SSym.key ()))
    | _ => .bool true
  out a i := match a, i with
    | .sig, j => .pair (.name SSym.nonce j) (.hash hsig (.name SSym.nonce j) (.name SSym.key ()))
    | .pub, _ => .fn fpk (.name SSym.key ())
    | .acc, _ => .bool true
  upd _ _ _ := none
  dep _ _ _ _ := false

/-- The key occurs in the protocol only as the key of signatures and the argument of the public
key. -/
theorem sigProto_sigPos :
    (sigProto (m := m) (W := W) fpk hsig hver).SigPosS (spot fpk hsig hver) := by
  refine ⟨fun c => c.1.elim, fun a i => ?_, fun a i => ?_, fun _ _ _ _ h => by simp [sigProto] at h⟩
  · cases a <;> simp [sigProto, spot, STm.SigPosS, STm.keyIdx]
  · cases a <;> simp [sigProto, spot, STm.SigPosS, STm.keyIdx]

open Classical in
/-- **Authentication of the verifier.** Every successful hash verification under the public key
at an executed instance is at a message signed before it, except with the EUF-CMA advantage of
the reduction against the scheme of the spot. -/
theorem sigProto_auth :
    SqHoldsHS (sigProto (m := m) (W := W) fpk hsig hver)
      ((sigProto fpk hsig hver).sigFmlS (spot fpk hsig hver)) fun _ Z => ∑ i₀ : Unit,
        eufcmaAdvantage (spot fpk hsig hver).sch.toSigScheme
          (toEUFAdversary ((sigProto fpk hsig hver).eufSigRedS (spot fpk hsig hver) i₀ Z)) :=
  euf_sig_ruleS _ _ (sigProto_sigPos fpk hsig hver)

end Examples.SigTestS

end CatCrypt.Crypto.SquirrelLogic

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.IntCtxt
public import CatCryptCore.Crypto.Signatures.EUFCMAPMF

/-!
# The `euf` rule of Squirrel's logic for signatures

A signature spot of a function signature (`SigSpot`) names the signing keys `k`, the public key
`pk(k[i])`, the signature `sign(m, k[i])` and the verification `verify(⟨s, ⟨m, p⟩⟩)`; it defines a
deterministic signature scheme `SigSpot.sch` whose keys are the values of the names of `k`. In a
protocol in which the names of `k` occur only as keys of signatures and arguments of the public
key (`SqProto.SigPos`), the formula `SqProto.sigFml` states that at an executed instance every
successful verification under the public key of `k[i]` is at a message signed under `k[i]`
before it. Its bad event is bounded by the sum over the key indices `i₀` of the EUF-CMA advantage
of the reduction `SqProto.eufSigRed`: it embeds the challenger's public key at `k[i₀]`, draws the
other names, answers the signatures under `k[i₀]` by the signing oracle, computes the
verifications itself and outputs the first successful verification at a message not signed under
`k[i₀]`. Verification is public, so no verification is guessed.

## Main results

* `SigCheck.step`, `SigCheck.oracle` — signing queries and verification checks against a
  deterministic signing function; the state is the record of `EUFCheck` over messages.
* `SigCheck.fsim` — the forger: it forwards signing queries and outputs the first successful
  check at a message not signed.
* `SigCheck.run_flag_le_fsim`, `SigCheck.flag_le_eufcma` — the flag of the record has probability
  at most the EUF-CMA advantage of `fsim`.
* `SigSpot`, `SigSpot.sch`, `STm.SigPos`, `SqProto.SigPos` — the spot, its scheme and the position
  condition.
* `STm.evalS`, `SqProto.stepS`, `STm.runDet_evalS`, `SqProto.runDet_stepS` — evaluation with the
  signatures under `k[i₀]` asked of the oracle and the verifications under its public key checked;
  against the real oracle it computes the value at the valuation.
* `SqProto.recOf`, `SqProto.sigFml` — the record of a history and the local formula.
* `SqProto.eufSigAdvFrom`, `SqProto.eufSigRedFrom` — the check adversary and the EUF-CMA
  reduction from given initial states; `SqProto.eufSigAdv`, `SqProto.eufSigRed` — their instances
  at the initial states with `k[i₀]` hidden. Their time certificate is in `EUFSigTimed`.
* `SigSpot.sum_hide_eq`, `prBad_finset_le` — averaging over the valuations splits off one name;
  the union bound for `prBad` over a finite set.
* `euf_sig_rule` — `sigFml` holds with error
  `∑ i₀, eufcmaAdvantage d.sch.toSigScheme (toEUFAdversary (P.eufSigRed d i₀ Z))`.
* `Examples.SigAuth.authProto_auth` — signed-nonce authentication: the verifier accepts `⟨m, s⟩`
  only if a signer session output `m` before it, by `euf_sig_rule`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Signatures EUFCheck
open scoped ENNReal

/-! ## Signing queries and verification checks -/

namespace SigCheck

open RFCheck (Query)

variable {M PK SK Sig α : Type} [DecidableEq M]

/-- One query against the signing function `sgn` and the verification `ver`: a signing query
`inl m` answers `sgn m` and records `m` as signed; a check `inr (m, σ)` answers `σ` when it
verifies and nothing otherwise, and sets the flag when it verifies at a message not signed. -/
def step (sgn : M → Sig) (ver : M → Sig → Bool) (s : Rec M) : Query M Sig → Option Sig × Rec M
  | .inl m => (some (sgn m), s.reveal m)
  | .inr q => (if ver q.1 q.2 then some q.2 else none, s.check q.1 (ver q.1 q.2))

/-- The oracle of `step`. -/
noncomputable def oracle (sgn : M → Sig) (ver : M → Sig → Bool) (s : Rec M) (q : Query M Sig) :
    PMF (Option Sig × Rec M) :=
  PMF.pure (step sgn ver s q)

/-- **The forger.** It forwards the signing queries, records their messages in `rev`, answers a
check by the verification `ver`, and outputs the first check that verifies at a message not in
`rev`; `x₀` when there is none. -/
noncomputable def fsim (ver : M → Sig → Bool) (x₀ : M × Sig) :
    OracleAdv (Query M Sig) (Option Sig) α → List M → OracleAdv M Sig (M × Sig)
  | .ret _, _ => .ret x₀
  | .rand p c, rev => .rand p fun b => fsim ver x₀ (c b) rev
  | .query (.inl m) c, rev => .query m fun σ => fsim ver x₀ (c (some σ)) (m :: rev)
  | .query (.inr q) c, rev =>
    if ver q.1 q.2 then
      if q.1 ∈ rev then fsim ver x₀ (c (some q.2)) rev else .ret q
    else fsim ver x₀ (c none) rev

/-- The step from a record with flag `b` is the step from the record with the flag cleared,
with `b` added to the flag. -/
theorem step_flag (sgn : M → Sig) (ver : M → Sig → Bool) (L : List M) (b : Bool)
    (q : Query M Sig) :
    step sgn ver (L, b) q = ((step sgn ver (L, false) q).1, (step sgn ver (L, false) q).2.1,
      b || (step sgn ver (L, false) q).2.2) := by
  cases q <;> simp [step, Rec.reveal, Rec.check]

/-- The deterministic run from a record with flag `b` is the run from the record with the flag
cleared, with `b` added to the final flag. -/
theorem runDet_step_flag (sgn : M → Sig) (ver : M → Sig → Bool) :
    ∀ (B : OracleAdv (Query M Sig) (Option Sig) α) (L : List M) (b : Bool),
      runDet (step sgn ver) B (L, b) =
        (runDet (step sgn ver) B (L, false)).map fun x => (x.1, x.2.1, b || x.2.2) := by
  intro B
  induction B with
  | ret a => intro L b; simp [runDet]
  | rand p k ih => intro L b; rfl
  | query q k ih =>
    intro L b
    simp only [runDet]
    rw [step_flag]
    have h := ih (step sgn ver (L, false) q).1 (step sgn ver (L, false) q).2.1
      (step sgn ver (L, false) q).2.2
    rw [Prod.mk.eta] at h
    rw [h, ih]
    simp [Option.map_map, Function.comp_def, Bool.or_assoc]

/-- A set flag stays set. -/
theorem oracle_stick (sgn : M → Sig) (ver : M → Sig → Bool) (s : Rec M) (q : Query M Sig)
    (x : Option Sig × Rec M) (hx : x ∈ (oracle sgn ver s q).support) (hs : s.2 = true) :
    x.2.2 = true := by
  simp only [oracle, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  cases q <;> simp [step, Rec.reveal, Rec.check, hs]

/-- **The flag and the forger.** Against a deterministic scheme, from a record with the signed
messages `rev` and the flag cleared, the flag is set with probability at most the probability
that the forger, run against the signing oracle whose list has the messages of `rev`, outputs a
pair that verifies at a message not in the list. -/
theorem run_flag_le_fsim (S : PSigScheme M PK SK Sig) [hS : S.Deterministic] (sk : SK)
    (pk : PK) (x₀ : M × Sig) :
    ∀ (B : OracleAdv (Query M Sig) (Option Sig) α) (rev : List M) (log : List (M × Sig)),
      (∀ x, x ∈ rev ↔ x ∈ log.map Prod.fst) →
        ((OracleAdv.run (oracle (hS.dsign sk) (S.verify pk)) B (rev, false)).map
            fun x => x.2.2) true ≤
          ((OracleAdv.run (signOracle S sk) (fsim (S.verify pk) x₀ B rev) log).map
            fun x => S.verify pk x.1.1 x.1.2 && !(x.2.map Prod.fst).contains x.1.1) true := by
  intro B
  induction B with
  | ret a => intro rev log _; simp [fsim, PMF.pure_map]
  | rand p c ih =>
    intro rev log hl
    simp only [fsim, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b rev log hl
  | query q c ih =>
    intro rev log hl
    rcases q with m | ⟨m, σ⟩
    · simp only [fsim, OracleAdv.run_query, oracle, step, PMF.pure_bind, signOracle_det,
        Rec.reveal]
      refine ih _ (m :: rev) (log ++ [(m, hS.dsign sk m)]) ?_
      intro x
      simp [hl, or_comm]
    · simp only [OracleAdv.run_query, oracle, step, PMF.pure_bind]
      by_cases hv : S.verify pk m σ = true
      · by_cases hm : m ∈ rev
        · have hs : Rec.check m true (rev, false) = (rev, false) := by
            simp [Rec.check, hm]
          simp only [fsim, hv, hm, ite_true]
          rw [hs]
          exact ih _ rev log hl
        · refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
          have hlog : m ∉ log.map Prod.fst := fun h => hm ((hl m).mpr h)
          simp only [fsim, hv, hm, ite_true, ite_false, OracleAdv.run_ret, PMF.pure_map]
          simp [hlog]
      · have hs : Rec.check m false (rev, false) = (rev, false) := by
          simp [Rec.check]
        simp only [fsim, hv, Bool.false_eq_true, ite_false]
        rw [hs]
        exact ih _ rev log hl

/-- **The flag bound.** Over the key coins of a deterministic scheme, an adversary `B` that reads
the public key sets the flag of the record against the signing function and the verification of
the key pair with probability at most the EUF-CMA advantage of the forger of `B`. -/
theorem flag_le_eufcma (S : PSigScheme M PK SK Sig) [hS : S.Deterministic] (x₀ : M × Sig)
    (B : PK → OracleAdv (Query M Sig) (Option Sig) α) :
    ((PMF.uniformFintype S.KR).bind fun kr =>
        (OracleAdv.run (oracle (hS.dsign (S.keygen kr).2) (S.verify (S.keygen kr).1))
          (B (S.keygen kr).1) ([], false)).map fun x => x.2.2) true ≤
      eufcmaAdvantage S.toSigScheme
        (toEUFAdversary fun pk => fsim (S.verify pk) x₀ (B pk) []) := by
  rw [eufcmaAdvantage_toEUFAdversary, eufDist, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun kr => by
    gcongr
    exact run_flag_le_fsim S _ _ x₀ _ [] [] (fun _ => by simp)

end SigCheck

/-! ## Signature spots -/

/-- A signature spot of a function signature: the name symbol `k` of the signing keys, the
public key `pk(k[i])`, the signature `sign(m, k[i])` and the verification
`verify(⟨s, ⟨m, p⟩⟩)`. -/
structure SigSpot (N : NameSig) (F : FunSig N) where
  /-- Signing keys. -/
  k : N.Sym
  /-- Public key of a signing key. -/
  fpk : F.Fn
  /-- Signature: message `m`, key `k[i]`. -/
  hsig : F.Hs
  /-- Verification of `⟨s, ⟨m, p⟩⟩`. -/
  fver : F.Fn

variable {N : NameSig} {F : FunSig N} {A : ActSig} {V : Type}

namespace SigSpot

variable (d : SigSpot N F)

/-- The public key of the signing key `v`. -/
noncomputable def pk (v : N.Val d.k) : SqMsg F := F.fn d.fpk (.name d.k v)

/-- The signature of `m` under the signing key `v`. -/
noncomputable def sgn (v : N.Val d.k) (m : SqMsg F) : SqMsg F := F.hash d.hsig m (.name d.k v)

/-- Verification of the signature `s` of `m` under the public key `p`. -/
noncomputable def ver (p m s : SqMsg F) : Bool := (F.fn d.fver (.pair s (.pair m p))).isTrue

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

end SigSpot

/-- Queries of the signature oracle of a spot: signing queries and checks. -/
abbrev SigQ (F : FunSig N) := RFCheck.Query (SqMsg F) (SqMsg F)

namespace STm

open Classical in
/-- **The position condition of a signature spot**: the names of `k` occur only as keys of the
signatures `sign(m, k[i])` and as arguments of the public key `pk(k[i])`. -/
noncomputable def SigPos (d : SigSpot N F) : STm N F V → Bool
  | name s _ => !decide (s = d.k)
  | cst _ => true
  | bool _ => true
  | fn f t => match t.keyIdx d.k with
    | some _ => decide (f = d.fpk)
    | none => t.SigPos d
  | hash h t u => t.SigPos d && match u.keyIdx d.k with
    | some _ => decide (h = d.hsig)
    | none => u.SigPos d
  | pair t u => t.SigPos d && u.SigPos d
  | fst t => t.SigPos d
  | snd t => t.SigPos d
  | ite c t e => c.SigPos d && t.SigPos d && e.SigPos d
  | eq t u => t.SigPos d && u.SigPos d
  | input => true
  | var _ => true

open Classical in
/-- Evaluation with the signatures under `k[i₀]` asked of the oracle and the verifications under
the public key `p` checked: `sign(m, k[i₀])` is the signing query `m`, `pk(k[i₀])` is `p`, and a
verification `verify(x)` whose argument is `⟨s, ⟨m, p⟩⟩` is the check `(m, s)`; at the valuation
`ν`, the input `inp` and the valuation `ρ` of the variables. -/
noncomputable def evalS (d : SigSpot N F) (i₀ : N.Idx d.k) (p : SqMsg F) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) : STm N F V → OracleAdv (SigQ F) (Option (SqMsg F)) (SqMsg F)
  | name s i => .ret (.name s (ν s i))
  | cst c => .ret (.dat c)
  | bool b => .ret (.bool b)
  | fn f t => match t.keyIdx d.k with
    | some i => if i = i₀ then .ret p else .ret (F.fn f (.name d.k (ν d.k i)))
    | none => (t.evalS d i₀ p ν inp ρ).bind fun x =>
        if f = d.fver ∧ x = .pair x.fst (.pair x.snd.fst p) then
          .query (.inr (x.snd.fst, x.fst)) fun _ => .ret (F.fn f x)
        else .ret (F.fn f x)
  | hash h t u => (t.evalS d i₀ p ν inp ρ).bind fun m => match u.keyIdx d.k with
    | some i => if i = i₀ then .query (.inl m) fun o => .ret (o.getD .empty)
        else .ret (F.hash h m (.name d.k (ν d.k i)))
    | none => (u.evalS d i₀ p ν inp ρ).bind fun w => .ret (F.hash h m w)
  | pair t u => (t.evalS d i₀ p ν inp ρ).bind fun v =>
      (u.evalS d i₀ p ν inp ρ).bind fun w => .ret (.pair v w)
  | fst t => (t.evalS d i₀ p ν inp ρ).bind fun v => .ret v.fst
  | snd t => (t.evalS d i₀ p ν inp ρ).bind fun v => .ret v.snd
  | ite c t e => (c.evalS d i₀ p ν inp ρ).bind fun b =>
      if b.isTrue then t.evalS d i₀ p ν inp ρ else e.evalS d i₀ p ν inp ρ
  | eq t u => (t.evalS d i₀ p ν inp ρ).bind fun v =>
      (u.evalS d i₀ p ν inp ρ).bind fun w => .ret (.bool (decide (v = w)))
  | input => .ret inp
  | var x => .ret (ρ x)

/-- **Evaluation against the real signature oracle.** For a term in position form, the
deterministic run of `evalS` at the valuation with `k[i₀]` hidden, with the public key of
`ν k i₀`, against the oracle of `ν k i₀` returns the value of the term at `ν`. -/
theorem runDet_evalS (d : SigSpot N F) (i₀ : N.Idx d.k) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    ∀ t : STm N F V, t.SigPos d = true → ∀ s, ∃ s', runDet (d.ostep (ν d.k i₀))
      (t.evalS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) inp ρ) s = some (t.eval ν inp ρ, s') := by
  intro t
  induction t with
  | name s i =>
    intro h s₀
    refine ⟨s₀, ?_⟩
    simp only [SigPos, Bool.not_eq_true', decide_eq_false_iff_not] at h
    simp [evalS, runDet, eval, d.hide_of_ne i₀ ν h]
  | cst c => exact fun _ s₀ => ⟨s₀, rfl⟩
  | bool b => exact fun _ s₀ => ⟨s₀, rfl⟩
  | input => exact fun _ s₀ => ⟨s₀, rfl⟩
  | var x => exact fun _ s₀ => ⟨s₀, rfl⟩
  | fst t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalS, runDet_bind, h₁, runDet, eval]⟩
  | snd t ih =>
    intro h s₀
    obtain ⟨s₁, h₁⟩ := ih h s₀
    exact ⟨s₁, by simp [evalS, runDet_bind, h₁, runDet, eval]⟩
  | pair t u iht ihu =>
    intro h s₀
    simp only [SigPos, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu h.2 s₁
    exact ⟨s₂, by simp [evalS, runDet_bind, h₁, h₂, runDet, eval]⟩
  | eq t u iht ihu =>
    intro h s₀
    simp only [SigPos, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := iht h.1 s₀
    obtain ⟨s₂, h₂⟩ := ihu h.2 s₁
    exact ⟨s₂, by simp [evalS, runDet_bind, h₁, h₂, runDet, eval]⟩
  | ite c t e ihc iht ihe =>
    intro h s₀
    simp only [SigPos, Bool.and_eq_true] at h
    obtain ⟨s₁, h₁⟩ := ihc h.1.1 s₀
    by_cases hc : (c.eval ν inp ρ).isTrue = true
    · obtain ⟨s₂, h₂⟩ := iht h.1.2 s₁
      exact ⟨s₂, by simp [evalS, runDet_bind, h₁, h₂, eval, hc]⟩
    · obtain ⟨s₂, h₂⟩ := ihe h.2 s₁
      exact ⟨s₂, by simp [evalS, runDet_bind, h₁, h₂, eval, hc]⟩
  | fn f t ih =>
    intro h s₀
    cases hk : t.keyIdx d.k with
    | some i =>
      obtain rfl := eq_name_of_keyIdx hk
      simp only [SigPos, hk, decide_eq_true_eq] at h
      subst h
      by_cases hi : i = i₀
      · subst hi
        exact ⟨s₀, by simp [evalS, hk, runDet, eval, SigSpot.pk]⟩
      · exact ⟨s₀, by simp [evalS, hk, hi, runDet, eval, d.hide_k_of_ne i₀ ν hi]⟩
    | none =>
      simp only [SigPos, hk] at h
      obtain ⟨s₁, h₁⟩ := ih h s₀
      by_cases hc : f = d.fver ∧ t.eval ν inp ρ = .pair (t.eval ν inp ρ).fst
          (.pair (t.eval ν inp ρ).snd.fst (d.pk (ν d.k i₀)))
      · refine ⟨(d.ostep (ν d.k i₀) s₁
          (.inr ((t.eval ν inp ρ).snd.fst, (t.eval ν inp ρ).fst))).2, ?_⟩
        simp only [evalS, hk, runDet_bind, h₁, Option.bind_some]
        split_ifs with h'
        · simp [runDet, eval]
        · exact absurd hc h'
      · refine ⟨s₁, ?_⟩
        simp only [evalS, hk, runDet_bind, h₁, Option.bind_some]
        split_ifs with h'
        · exact absurd h' hc
        · simp [runDet, eval]
  | hash h t u iht ihu =>
    intro hP s₀
    cases hk : u.keyIdx d.k with
    | none =>
      simp only [SigPos, hk, Bool.and_eq_true] at hP
      obtain ⟨s₁, h₁⟩ := iht hP.1 s₀
      obtain ⟨s₂, h₂⟩ := ihu hP.2 s₁
      exact ⟨s₂, by simp [evalS, hk, runDet_bind, h₁, h₂, runDet, eval]⟩
    | some i =>
      obtain rfl := eq_name_of_keyIdx hk
      simp only [SigPos, hk, Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨ht, rfl⟩ := hP
      obtain ⟨s₁, h₁⟩ := iht ht s₀
      by_cases hi : i = i₀
      · subst hi
        refine ⟨Rec.reveal (t.eval ν inp ρ) s₁, ?_⟩
        simp only [evalS, hk, ite_true, runDet_bind, h₁, Option.bind_some]
        simp [runDet, eval, SigSpot.ostep, SigCheck.step, SigSpot.sgn]
      · exact ⟨s₁, by simp [evalS, hk, hi, runDet_bind, h₁, runDet, eval,
          d.hide_k_of_ne i₀ ν hi]⟩

end STm

/-! ## Protocols over the signature oracle -/

namespace SqProto

/-- The position condition of a signature spot in a protocol: the conditions and outputs are in
position form (`STm.SigPos`). -/
def SigPos (P : SqProto N F A) (d : SigSpot N F) : Prop :=
  ∀ a i, (P.cond a i).SigPos d = true ∧ (P.out a i).SigPos d = true

open Classical in
/-- One activation over the signature oracle of `k[i₀]` with the public key `p`: `stepK` with
the terms evaluated by `STm.evalS`. -/
noncomputable def stepS (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) (p : SqMsg F)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    OracleAdv (SigQ F) (Option (SqMsg F)) (SqHist F A × SqOut F) :=
  if P.Enabled h e.act e.ix then
    ((P.cond e.act e.ix).evalS d i₀ p ν e.inp Empty.elim).bind fun c =>
      if histExec h && c.isTrue then
        ((P.out e.act e.ix).evalS d i₀ p ν e.inp Empty.elim).bind fun o =>
          .ret (⟨e.act, e.ix, e.inp, true, o⟩ :: h, (true, o))
      else .ret (⟨e.act, e.ix, e.inp, false, .empty⟩ :: h, (false, .empty))
  else .ret (h, (false, .empty))

/-- The program of an entry over the signature oracle: its condition, then, when its `exec` value
is true, its output. -/
noncomputable def entS (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) (p : SqMsg F)
    (ν : NameVal N) (x : Entry A (SqMsg F)) : OracleAdv (SigQ F) (Option (SqMsg F)) Unit :=
  ((P.cond x.act x.ix).evalS d i₀ p ν x.inp Empty.elim).bind fun _ =>
    if x.exec then ((P.out x.act x.ix).evalS d i₀ p ν x.inp Empty.elim).bind fun _ => .ret ()
    else .ret ()

/-- The record of the signature oracle of `k[i₀]` after a history at the valuation `ν`, the
newest entry first: each entry runs its program `entS`. -/
noncomputable def recOf (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) (ν : NameVal N) :
    SqHist F A → Rec (SqMsg F)
  | [] => ([], false)
  | x :: h => ((runDet (d.ostep (ν d.k i₀)) (P.entS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) x)
      (P.recOf d i₀ ν h)).map Prod.snd).getD (P.recOf d i₀ ν h)

/-- The local formula of the signature rule at the key index `i₀`: the program of the entry `x`
after the history `pre` sets no flag, so every verification under the public key of `k[i₀]`
computed at `x` that succeeds is at a message signed under `k[i₀]` before it. -/
noncomputable def sigFmlAt (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k)
    (ν : NameVal N) (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  !(((runDet (d.ostep (ν d.k i₀)) (P.entS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) x)
      ((P.recOf d i₀ ν pre).1, false)).map fun y => y.2.2).getD false)

open Classical in
/-- **The local formula of the signature rule.** At the executed instance `x` with the history
`pre` before it, for every key index `i`, every verification `verify(⟨s, ⟨m, pk(k[i])⟩⟩)`
computed at `x` that succeeds is at a message `m` signed under `k[i]` before it: in an earlier
instance, or earlier at `x`. -/
noncomputable def sigFml (P : SqProto N F A) (d : SigSpot N F) (ν : NameVal N)
    (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  decide (∀ i₀, P.sigFmlAt d i₀ ν pre x = true)

open Classical in
/-- The flag of the record after an entry is the flag before it or the failure of the formula
at the entry. -/
theorem recOf_cons_flag (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) (ν : NameVal N)
    (x : Entry A (SqMsg F)) (h : SqHist F A) :
    (P.recOf d i₀ ν (x :: h)).2 = ((P.recOf d i₀ ν h).2 || !P.sigFmlAt d i₀ ν h x) := by
  have hf : runDet (d.ostep (ν d.k i₀)) (P.entS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) x)
      ((P.recOf d i₀ ν h).1, (P.recOf d i₀ ν h).2) =
      (runDet (d.ostep (ν d.k i₀)) (P.entS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) x)
        ((P.recOf d i₀ ν h).1, false)).map fun y => (y.1, y.2.1, (P.recOf d i₀ ν h).2 || y.2.2) :=
    SigCheck.runDet_step_flag _ _ _ _ _
  rw [Prod.mk.eta] at hf
  simp only [recOf, sigFmlAt, hf, Bool.not_not]
  cases runDet (d.ostep (ν d.k i₀)) (P.entS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) x)
    ((P.recOf d i₀ ν h).1, false) <;> simp

/-- A history falsifying the formula at some entry has a set flag at some key index. -/
theorem recOf_of_locBadH (P : SqProto N F A) (d : SigSpot N F) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (P.sigFml d) (some ν, h) = true →
      ∃ i₀, (P.recOf d i₀ ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    simp only [locBadH, List.any_cons, Bool.or_eq_true, List.any_eq_true] at H
    have hx : P.sigFml d ν h x = false → ∃ i₀, (P.recOf d i₀ ν (x :: h)).2 = true := by
      intro hf
      simp only [sigFml, decide_eq_false_iff_not, not_forall, Bool.not_eq_true] at hf
      obtain ⟨i₀, hi⟩ := hf
      exact ⟨i₀, by rw [recOf_cons_flag, hi]; simp⟩
    rcases H with H | ⟨y, hy, H⟩
    · rw [histBefore_cons_self] at H
      exact hx (by simpa using H)
    · by_cases hyx : y = x
      · subst hyx
        rw [histBefore_cons_self] at H
        exact hx (by simpa using H)
      · rw [histBefore_cons_of_ne h hyx] at H
        obtain ⟨i₀, hi⟩ := ih (by simp only [locBadH, List.any_eq_true]; exact ⟨y, hy, H⟩)
        exact ⟨i₀, by rw [recOf_cons_flag, hi]; simp⟩

open Classical in
/-- **A step against the real signature oracle.** From the record of the history, the run of
`stepS` at the valuation with `k[i₀]` hidden is the step at the valuation, with the record of
the new history. -/
theorem runDet_stepS (P : SqProto N F A) (d : SigSpot N F) (hP : P.SigPos d) (i₀ : N.Idx d.k)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    runDet (d.ostep (ν d.k i₀)) (P.stepS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) h e)
        (P.recOf d i₀ ν h) = some (P.stepK ν h e, P.recOf d i₀ ν (P.stepK ν h e).1) := by
  unfold stepS stepK
  by_cases he : P.Enabled h e.act e.ix
  · obtain ⟨s₁, h₁⟩ := STm.runDet_evalS d i₀ ν e.inp Empty.elim _ (hP e.act e.ix).1
      (P.recOf d i₀ ν h)
    obtain ⟨s₂, h₂⟩ := STm.runDet_evalS d i₀ ν e.inp Empty.elim _ (hP e.act e.ix).2 s₁
    cases histExec h <;>
      cases hc : ((P.cond e.act e.ix).eval ν e.inp Empty.elim).isTrue <;>
      simp [he, hc, condVal, outVal, recOf, entS, runDet_bind, h₁, h₂, runDet]
  · simp [he, runDet]

/-! ## The reduction -/

/-- The protocol over the signature oracle of `k[i₀]` with the public key `p`: its state is a
valuation and the history, each step runs `stepS` at the valuation of the state, and `ν` is the
initial valuation. -/
noncomputable def oprotS (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) (p : SqMsg F)
    (ν : NameVal N) :
    OProt (NameVal N × SqHist F A) (SqEv F A) (SqOut F) (SigQ F) (Option (SqMsg F)) where
  init := (ν, [])
  step t e := (P.stepS d i₀ p t.1 t.2 e).bind fun q => .ret ((t.1, q.1), q.2)

/-- `reduce` reads the protocol over the oracle only through its steps, which do not depend on
the initial valuation. -/
theorem reduce_oprotS (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) (p : SqMsg F)
    (ν ν' : NameVal N) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F))
    (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.oprotS d i₀ p ν).reduce Z dist n z t h =
      (P.oprotS d i₀ p ν').reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [oprotS]
      congr 1
      funext q
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_oprotS P d i₀ p ν ν' Z dist n z₂ q.1 h₂

/-- At the valuation `ν`, the run of the protocol with the flag of its record at `k[i₀]` has the
views of the protocol over the real signature oracle of `ν k i₀` at the valuation with `k[i₀]`
hidden, with the record as the oracle state. -/
theorem prBad_withKey_eq_oprotS (P : SqProto N F A) (d : SigSpot N F) (hP : P.SigPos d)
    (i₀ : N.Idx d.k) (ν : NameVal N) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.keyed.withKey ν) (fun h => (P.recOf d i₀ ν h).2) Z =
      prBad ((P.oprotS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν)).plug (d.orc (ν d.k i₀)) ([], false))
        (fun st => st.2.2) Z := by
  rw [prBad_eq_flagEnv _ _ rfl, prBad_eq_flagEnv _ _ rfl]
  congr 2
  refine view_eq_of_stepMap _ _ (fun h => ((d.hide i₀ ν, h), P.recOf d i₀ ν h)) rfl ?_ _
  intro h e
  have hs := run_pure_of_runDet _ (P.runDet_stepS d hP i₀ ν h e)
  have hs' : OracleAdv.run (d.orc (ν d.k i₀))
      (P.stepS d i₀ (d.pk (ν d.k i₀)) (d.hide i₀ ν) h e) (P.recOf d i₀ ν h) =
      PMF.pure (P.stepK ν h e, P.recOf d i₀ ν (P.stepK ν h e).1) := hs
  simp [withBad, KeyedSys.withKey, SqProto.keyed, OProt.plugStep, oprotS, OracleAdv.run_bind,
    hs', sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind]

/-- The check adversary from the initial states `init`: it draws the names `ν` and runs the
environment `Z` against the protocol over the signature oracle of `k[i₀]` with the public key
`p` from the state `init ν`; its output is `true` unless `Z` fails. -/
noncomputable def eufSigAdvFrom (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × SqHist F A) (p : SqMsg F) :
    OracleAdv (SigQ F) (Option (SqMsg F)) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.oprotS d i₀ p (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
      Z.input.rounds Z.input.init (init ν) Z.heap

/-- **The check adversary of the signature rule** at `k[i₀]` with the public key `p`: it draws
the names, hides `k[i₀]`, and runs the environment `Z` against the protocol over the signature
oracle; its output is `true` unless `Z` fails. -/
noncomputable def eufSigAdv (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (p : SqMsg F) :
    OracleAdv (SigQ F) (Option (SqMsg F)) Bool :=
  P.eufSigAdvFrom d i₀ Z (fun ν => (d.hide i₀ ν, [])) p

open Classical in
/-- The EUF-CMA reduction from the initial states `init`: on the public key `p`, the forger
`SigCheck.fsim` of the check adversary `eufSigAdvFrom`. -/
noncomputable def eufSigRedFrom (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × SqHist F A) (p : SqMsg F) :
    OracleAdv (SqMsg F) (SqMsg F) (SqMsg F × SqMsg F) :=
  SigCheck.fsim (d.ver p) (.empty, .empty) (P.eufSigAdvFrom d i₀ Z init p) []

/-- **The EUF-CMA reduction of the signature rule** at `k[i₀]`: on the public key `p`, the forger
`SigCheck.fsim` of the check adversary `eufSigAdv`. -/
noncomputable def eufSigRed (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (p : SqMsg F) :
    OracleAdv (SqMsg F) (SqMsg F) (SqMsg F × SqMsg F) :=
  P.eufSigRedFrom d i₀ Z (fun ν => (d.hide i₀ ν, [])) p

end SqProto

/-- Averaging over the valuations is averaging over the name `k[i₀]` and over the valuations with
`k[i₀]` hidden. -/
theorem SigSpot.sum_hide_eq (d : SigSpot N F) (i₀ : N.Idx d.k)
    (Y : N.Val d.k → NameVal N → ℝ≥0∞) :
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
  simp only [e, Equiv.coe_fn_mk, SigSpot.hide, Function.update_idem, Function.update_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- **Union bound over a finite set** for `prBad`: a bad event contained in the union of the
events `b i`, `i ∈ s`, has probability at most the sum of theirs. -/
theorem prBad_finset_le {τ E O ζ ι : Type} (S : Sys τ E O) (s : Finset ι) (b : ι → τ → Bool)
    (bad : τ → Bool) (hb : ∀ t, bad t = true → ∃ i ∈ s, b i t = true)
    (Z : Env (Strat ζ E O) ζ) :
    prBad S bad Z ≤ ∑ i ∈ s, prBad S (b i) Z := by
  classical
  induction s using Finset.induction_on generalizing bad with
  | empty =>
    have h0 : prBad S bad Z ≤ prBad S (fun _ => false) Z :=
      prBad_mono S (fun t ht => by simpa using hb t ht) Z
    simpa [prBad_false] using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (prBad_mono S (bad' := fun t => b a t || decide (∃ i ∈ s, b i t = true))
      (fun t ht => by simpa using hb t ht) Z).trans ?_
    exact (prBad_or_le S _ _ Z).trans
      (add_le_add le_rfl (ih _ fun t ht => by simpa using ht))

namespace SqProto

/-- At the valuation `ν`, the bad event of `sigFml` has probability at most the sum over the key
indices of the probability that the record sets its flag. -/
theorem prBad_sigFml_le (P : SqProto N F A) (d : SigSpot N F) (ν : NameVal N) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.keyed.withKey ν) (fun h => locBadH (P.sigFml d) (some ν, h)) Z ≤
      ∑ i₀ : N.Idx d.k, prBad (P.keyed.withKey ν) (fun h => (P.recOf d i₀ ν h).2) Z := by
  refine prBad_finset_le _ Finset.univ _ _ (fun h hh => ?_) Z
  obtain ⟨i₀, hi⟩ := P.recOf_of_locBadH d ν h hh
  exact ⟨i₀, Finset.mem_univ _, hi⟩

open Classical in
/-- At the key index `i₀`, the average over the valuations of the probability that the record
sets its flag is at most the EUF-CMA advantage of `eufSigRed`. -/
theorem sum_prBad_le_eufcma (P : SqProto N F A) (d : SigSpot N F) (hP : P.SigPos d)
    (i₀ : N.Idx d.k) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad (P.keyed.withKey ν) (fun h => (P.recOf d i₀ ν h).2) Z ≤
      eufcmaAdvantage d.sch.toSigScheme (toEUFAdversary (P.eufSigRed d i₀ Z)) := by
  simp_rw [P.prBad_withKey_eq_oprotS d hP i₀ _ Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : Rec (SqMsg F) => s.2) rfl
      (fun s q x hx hs => SigCheck.oracle_stick _ _ s q x hx hs) Z) _).trans ?_
  simp_rw [P.reduce_oprotS d i₀ _ (d.hide i₀ _) (Classical.arbitrary _)]
  refine (le_of_eq (d.sum_hide_eq i₀ fun v ν₁ => ((OracleAdv.run (d.orc v)
      ((P.oprotS d i₀ (d.pk v) (Classical.arbitrary _)).reduce Z.input (fun _ => SPComp.pure true)
        Z.input.rounds Z.input.init (ν₁, []) Z.heap) ([], false)).map fun x => x.2.2) true)).trans
    ?_
  refine (le_of_eq ?_).trans (SigCheck.flag_le_eufcma d.sch (.empty, .empty) (P.eufSigAdv d i₀ Z))
  simp only [eufSigAdv, eufSigAdvFrom, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply,
    PMF.uniformFintype_apply, tsum_fintype, oprotS]
  rfl

end SqProto

open Classical in
/-- **The signature rule (`euf` for signatures).** If the names of `k` occur in `P` only as keys
of the signatures `sign(m, k[i])` and as arguments of the public key `pk(k[i])` of the spot `d`,
then at every executed instance every successful verification under the public key of `k[i]` is
at a message signed under `k[i]` before it (`sigFml`), except with probability at most the sum
over the key indices `i₀` of the EUF-CMA advantage of `eufSigRed` against the scheme `d.sch`. -/
theorem euf_sig_rule (P : SqProto N F A) (d : SigSpot N F) (hP : P.SigPos d) :
    SqHoldsH P (P.sigFml d) fun _ Z => ∑ i₀ : N.Idx d.k,
      eufcmaAdvantage d.sch.toSigScheme (toEUFAdversary (P.eufSigRed d i₀ Z)) := by
  intro ζ Z
  rw [P.prBad_sys_eq _ (fun o => by cases o <;> rfl) Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right (P.prBad_sigFml_le d ν Z) _).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i₀ _ => by
    simpa only [Finset.mul_sum] using P.sum_prBad_le_eufcma d hP i₀ Z

/-! ## A signed-nonce authentication -/

namespace Examples.SigAuth

/-- Name symbols: the signing key and the signer's nonces. -/
inductive SSym
  | key
  | nonce
  deriving DecidableEq

/-- The two name symbols. -/
instance SSym.fintype : Fintype SSym :=
  ⟨{.key, .nonce}, fun x => by cases x <;> simp⟩

/-- Index types: one signing key, and the nonces `n[j]` of the `m` signer sessions. -/
abbrev sIdx (m : ℕ) : SSym → Type
  | .key => Unit
  | .nonce => Fin m

/-- The index types are finite. -/
instance sIdx.fintype (m : ℕ) (s : SSym) : Fintype (sIdx m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance sIdx.decEq (m : ℕ) (s : SSym) : DecidableEq (sIdx m s) := by
  cases s <;> infer_instance

/-- The names with `m` signer sessions and values in `V`. -/
noncomputable abbrev sNames (m : ℕ) (V : Type) [Fintype V] [Nonempty V] : NameSig where
  Sym := SSym
  Idx := sIdx m
  Val _ := V

/-- Actions: a signer session, the publication of the public key, and the verifier. -/
inductive SAct
  | sig
  | pub
  | acc
  deriving DecidableEq

/-- The three actions. -/
instance SAct.fintype : Fintype SAct :=
  ⟨{.sig, .pub, .acc}, fun x => by cases x <;> simp⟩

/-- Index types of the actions: the signer sessions are indexed by `Fin m`. -/
abbrev sIx (m : ℕ) : SAct → Type
  | .sig => Fin m
  | .pub => Unit
  | .acc => Unit

/-- The index types of the actions are finite. -/
instance sIx.fintype (m : ℕ) (a : SAct) : Fintype (sIx m a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance sIx.decEq (m : ℕ) (a : SAct) : DecidableEq (sIx m a) := by
  cases a <;> infer_instance

/-- The actions. -/
abbrev sActs (m : ℕ) : ActSig where
  Act := SAct
  Ix := sIx m

variable {m : ℕ} {V : Type} [Fintype V] [Nonempty V] {F : FunSig (sNames m V)}
  (fpk fver : F.Fn) (hsig : F.Hs)

/-- The signature spot of the key `key` with the symbols `fpk`, `hsig`, `fver`. -/
abbrev spot : SigSpot (sNames m V) F := ⟨SSym.key, fpk, hsig, fver⟩

/-- The verifier's condition: `verify(⟨snd(input), ⟨fst(input), pk(key)⟩⟩)`. -/
def accCond : STm (sNames m V) F Empty :=
  .fn fver (.pair (.snd .input) (.pair (.fst .input) (.fn fpk (.name SSym.key ()))))

/-- The output of signer session `j`: `⟨n[j], sign(n[j], key)⟩`. -/
def sigOut (j : Fin m) : STm (sNames m V) F Empty :=
  .pair (.name SSym.nonce j) (.hash hsig (.name SSym.nonce j) (.name SSym.key ()))

/-- **Signed-nonce authentication.** Signer session `j` outputs its nonce with its signature, the
action `pub` outputs the public key, and the verifier accepts an input `⟨m, s⟩` when `s` verifies
for `m` under the public key. -/
def authProto : SqProto (sNames m V) F (sActs m) where
  cond a _ := match a with
    | .acc => accCond fpk fver
    | _ => .bool true
  out a i := match a, i with
    | .sig, j => sigOut hsig j
    | .pub, _ => .fn fpk (.name SSym.key ())
    | .acc, _ => .bool true
  dep _ _ _ _ := false

open Classical in
/-- The authentication of the verifier: when it accepts the input `x.inp`, some signer session
`j` executed before it, and the first component of the input is the nonce `n[j]`. -/
noncomputable def authFml (ν : NameVal (sNames m V)) (pre : SqHist F (sActs m))
    (x : Entry (sActs m) (SqMsg F)) : Bool :=
  decide (x.act = SAct.acc → (authProto fpk fver hsig).condVal ν x.act x.ix x.inp = true →
    ∃ y ∈ pre, ∃ j : Fin m, y.key = ⟨SAct.sig, j⟩ ∧ y.exec = true ∧
      x.inp.fst = .name SSym.nonce (ν SSym.nonce j))

/-- The key `key` occurs in the protocol only as the key of signatures and the argument of the
public key. -/
theorem authProto_sigPos :
    (authProto (m := m) (V := V) fpk fver hsig).SigPos (spot fpk fver hsig) := by
  intro a i
  cases a <;> simp [authProto, accCond, sigOut, spot, STm.SigPos, STm.keyIdx]

open Classical in
/-- The signed messages of the record after a history are the nonces of its executed signer
sessions. -/
theorem mem_recOf (ν : NameVal (sNames m V)) (msg : SqMsg F) :
    ∀ pre : SqHist F (sActs m),
      msg ∈ ((authProto fpk fver hsig).recOf (spot fpk fver hsig) () ν pre).1 →
        ∃ y ∈ pre, ∃ j : Fin m, y.key = ⟨SAct.sig, j⟩ ∧ y.exec = true ∧
          msg = .name SSym.nonce (ν SSym.nonce j) := by
  intro pre
  induction pre with
  | nil => simp [SqProto.recOf]
  | cons y pre ih =>
    intro hm
    have ih' : msg ∈ ((authProto fpk fver hsig).recOf (spot fpk fver hsig) () ν pre).1 →
        ∃ y' ∈ y :: pre, ∃ j : Fin m, y'.key = ⟨SAct.sig, j⟩ ∧ y'.exec = true ∧
          msg = .name SSym.nonce (ν SSym.nonce j) := fun h => by
      obtain ⟨y', hy', j, h1, h2, h3⟩ := ih h
      exact ⟨y', List.mem_cons_of_mem _ hy', j, h1, h2, h3⟩
    obtain ⟨act, ix, inp, ex, out⟩ := y
    cases act with
    | sig =>
      cases ex with
      | false =>
        refine ih' ?_
        simpa [SqProto.recOf, SqProto.entS, authProto, STm.evalS, runDet] using hm
      | true =>
        have hm' : msg = .name SSym.nonce (ν SSym.nonce ix) ∨
            msg ∈ ((authProto fpk fver hsig).recOf (spot fpk fver hsig) () ν pre).1 := by
          simpa [SqProto.recOf, SqProto.entS, authProto, sigOut, STm.evalS, STm.keyIdx,
            runDet_bind, runDet, SigSpot.ostep, SigCheck.step, Rec.reveal, SigSpot.hide] using hm
        rcases hm' with rfl | hm
        · exact ⟨_, List.mem_cons_self, ix, rfl, rfl, rfl⟩
        · exact ih' hm
    | pub =>
      refine ih' ?_
      simpa [SqProto.recOf, SqProto.entS, authProto, STm.evalS, STm.keyIdx, runDet] using hm
    | acc =>
      refine ih' ?_
      simpa [SqProto.recOf, SqProto.entS, authProto, accCond, STm.evalS, STm.keyIdx, runDet_bind,
        runDet, SigSpot.ostep, SigCheck.step, Rec.check, Msg.fst.eq_1, Msg.snd.eq_1] using hm

open Classical in
/-- The formula of the signature rule gives the authentication of the verifier. -/
theorem authFml_of_sigFml (ν : NameVal (sNames m V)) (pre : SqHist F (sActs m))
    (x : Entry (sActs m) (SqMsg F))
    (hx : (authProto fpk fver hsig).sigFml (spot fpk fver hsig) ν pre x = true) :
    authFml fpk fver hsig ν pre x = true := by
  obtain ⟨act, ix, inp, ex, out⟩ := x
  simp only [authFml, decide_eq_true_eq]
  rintro (rfl : act = SAct.acc) hcond
  have h0 : (authProto fpk fver hsig).sigFmlAt (spot fpk fver hsig) () ν pre
      ⟨SAct.acc, ix, inp, ex, out⟩ = true := of_decide_eq_true hx ()
  have hmem : inp.fst ∈ ((authProto fpk fver hsig).recOf (spot fpk fver hsig) () ν pre).1 := by
    by_contra hn
    have hc : (authProto fpk fver hsig).cond SAct.acc ix = accCond fpk fver := rfl
    have ho : (authProto fpk fver hsig).out SAct.acc ix = .bool true := rfl
    simp only [SqProto.condVal, hc, accCond, STm.eval] at hcond
    simp [SqProto.sigFmlAt, SqProto.entS, hc, ho, accCond, STm.evalS, STm.keyIdx, runDet_bind,
      runDet, SigSpot.ostep, SigCheck.step, Rec.check, hn, SigSpot.ver, SigSpot.pk,
      Msg.fst.eq_1, Msg.snd.eq_1] at h0
    grind
  exact mem_recOf fpk fver hsig ν _ pre hmem

open Classical in
/-- **Authentication by the signature rule.** The verifier accepts an input whose first
component is not the nonce of an earlier executed signer session with probability at most the
EUF-CMA advantage of `eufSigRed` against the scheme of the spot. -/
theorem authProto_auth :
    SqHoldsH (authProto (m := m) (V := V) fpk fver hsig) (authFml fpk fver hsig) fun _ Z =>
      ∑ i₀ : Unit, eufcmaAdvantage (spot fpk fver hsig).sch.toSigScheme
        (toEUFAdversary ((authProto fpk fver hsig).eufSigRed (spot fpk fver hsig) i₀ Z)) :=
  SqHoldsH.mono (authFml_of_sigFml fpk fver hsig)
    (euf_sig_rule _ _ (authProto_sigPos fpk fver hsig))

end Examples.SigAuth

end CatCrypt.Crypto.SquirrelLogic

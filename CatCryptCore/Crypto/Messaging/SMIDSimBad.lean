/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMID
public import CatCryptCore.Crypto.UCFeedbackLaws
public import CatCryptCore.Crypto.OracleFlagCount
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Simulations of schemes with immediate decryption up to a bad event

The module is a proof step with no numbered counterpart in ACD19 (Alwen, Coretti and Dodis,
EUROCRYPT 2019).

`SMIDScheme.Sim` (`CatCryptCore.Crypto.Messaging.SMID`) asks the algorithms of two schemes to
agree at all related party states. `SMIDScheme.SimUpTo` asks the same only at the party states
of game states of `M` satisfying an invariant `I`, which holds initially and which every call
of the oracle other than a receive at a stale public value keeps, asks the receive step to
agree only at a public value `T` that is fresh for the receiving state `x` at the bookkeeping
`σ` of the game (`fresh σ x T`), and asks the key lookup to agree only at a header that the
game resolves to an epoch of the receiver.
Every simulation is such a simulation, at `fresh := fun _ _ _ => True` and `I := fun _ => True`
(`SMIDScheme.Sim.toSimUpTo`).

The bad event is a receive query at a public value in transit that is not fresh for the
receiver (`smIDBadRecv`); `smIDBadRecvGame M fresh ΔFS ΔPCS b A` is the probability that the
game over `M` with the modes `idealC = idealD = b` sets it. Along a simulation up to the bad
event (`SMIDScheme.SimUpTo.idAdvantage_le`)

  `Adv_id(M', A) ≤ Adv_id(M, A.comap …) + Pr[bad, b = true] + Pr[bad, b = false]`.

The proof couples the runs of the two games step by step while the bad event has not occurred
(`OracleAdv.run_coupling_until_bad`), and independently after it.

For a scheme that records the keys of the received public values (`SMIDScheme.RecordsRecv`) and
whose opened public values are those of a CKA with unpredictable public values
(`CKAMsgUnpredictable C δ`), the freshness `fun _ x T => key T ∉ rpubs x` fails at a receive
with probability at most `N * N * δ` against an adversary with at most `N` queries
(`smIDBadRecvGame_le`): only opening an epoch makes the public value in transit stale for the
receiver, with probability at most `δ` times the length of its record, and each record grows by
one value per receive. With a starting record `r₀ T₀` of at most `k` values at the public value
`T₀` of the initialisation, which the bookkeeping keeps as its first opened epoch
(`smIDInitRec`), the freshness `fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ` fails with
probability at most `N * (N + k) * δ` (`smIDBadRecvGame_le_init_once`): the count of a state
is the length of the two records plus `k`, which bounds the record of each party together with
the starting record. The Diffie–Hellman CKA
over a key space has unpredictable public values with `δ = 1 / |Sk|` when `x ↦ g ^ decE x` is
injective (`dhCKAOf_msgUnpredictable`).

## Main definitions

* `OracleAdv.flagAt` — an oracle with a sticky flag set by the calls at a bad state and query
* `SMIDScheme.SimUpTo` — a simulation up to an invariant and a freshness condition
* `smIDBadRecv`, `smIDBadRecvGame` — the receive at a public value that is not fresh
* `CKAMsgUnpredictable` — the public values of a CKA are unpredictable with `δ`
* `SMIDScheme.RecordsRecv`, `smStale`, `smRecvCount` — the record of received public values
* `smIDInitRec` — the starting record at the public value of the initialisation

## Main results

* `OracleAdv.run_coupling_until_bad` — runs coupled until a bad event
* `SMIDScheme.Sim.toSimUpTo` — every simulation is a simulation up to the bad event
* `smID_simUpTo_step` — the coupled oracle calls of a simulation up to the bad event
* `SMIDScheme.SimUpTo.advantage_smIDGame_le`, `SMIDScheme.SimUpTo.idAdvantage_le` — the
  transfer of the games and of the advantage up to the bad event
* `OracleAdv.run_flagWhen_le_count_mul` — a bad flag along a count
* `smIDOracleAt_pubs` — the calls of the game extend the opened epochs at the front
* `smSchemeOracle_ratchet_stale_le_other`, `smIDOracleAt_stale_le_of_length` — a call makes
  the game state stale with probability at most `δ` times the length of a record
* `smIDBadRecvGame_le_of_ratchet_init_once`, `smIDBadRecvGame_le_of_ratchet_init`,
  `smIDBadRecvGame_le_of_ratchet`, `smIDBadRecvGame_le_init_once`, `smIDBadRecvGame_le_init`,
  `smIDBadRecvGame_le` — the probability of a receive at a stale public value
* `dhCKAOf_msgUnpredictable` — the public values of `dhCKAOf G decE`
-/

set_option autoImplicit false

@[expose] public section

/-! ## Runs coupled until a bad event -/

namespace CatCrypt.Crypto.OracleAdv

variable {S S' D D' R R' α : Type}

/-- The oracle `O` with a sticky flag that every call at a query `d` from a state `s` with
`bad s d` sets. -/
noncomputable def flagAt (bad : S → D → Bool) (O : S → D → PMF (R × S)) :
    S × Bool → D → PMF (R × (S × Bool)) :=
  fun st d => (O st.1 d).map fun y => (y.1, (y.2, st.2 || bad st.1 d))

/-- Forgetting the flag maps a run of `flagAt bad O` to the run of `O`. -/
theorem run_flagAt_map (bad : S → D → Bool) (O : S → D → PMF (R × S)) (A : OracleAdv D R α)
    (s : S) (b : Bool) :
    (run (flagAt bad O) A (s, b)).map (Prod.map id Prod.fst) = run O A s :=
  run_map_state (flagAt bad O) O Prod.fst
    (fun st d => by simp only [flagAt, PMF.map_comp, Function.comp_def]; exact PMF.map_id _)
    A (s, b)

/-- A run of `flagAt bad O` started with the flag set ends with the flag set. -/
theorem run_flagAt_support_true (bad : S → D → Bool) (O : S → D → PMF (R × S))
    (A : OracleAdv D R α) (st : S × Bool) (hst : st.2 = true) :
    ∀ x ∈ (run (flagAt bad O) A st).support, x.2.2 = true :=
  run_support_inv _ (fun st => st.2 = true) (fun st d x hst hx => by
    simp only [flagAt, PMF.support_map, Set.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp [hst]) A st hst

/-- The independent coupling of two distributions. -/
theorem exists_coupling_indep {X Y : Type} (p : PMF X) (q : PMF Y) :
    ∃ μ : PMF (X × Y), μ.map Prod.fst = p ∧ μ.map Prod.snd = q ∧
      ∀ z ∈ μ.support, z.1 ∈ p.support := by
  have hc1 : ∀ x : X, (q.map fun y => (x, y)).map Prod.fst = PMF.pure x := fun x => by
    rw [PMF.map_comp]; exact PMF.map_const q x
  have hc2 : ∀ x : X, (q.map fun y => (x, y)).map Prod.snd = q := fun x => by
    rw [PMF.map_comp]; exact PMF.map_id q
  refine ⟨p.bind fun x => q.map fun y => (x, y), ?_, ?_, ?_⟩
  · rw [PMF.map_bind]; simp only [hc1, PMF.bind_pure]
  · rw [PMF.map_bind]; simp only [hc2, PMF.bind_const]
  · intro z hz
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
    obtain ⟨x, hx, y, -, rfl⟩ := hz
    exact hx

/-- **Runs coupled until a bad event.** Let every call of `O'` at a query `d` from a state
related to a state `s` of `O` at which `g d` is not bad be coupled with the call of `O` at
`g d`, along the relation of the states and with the answers of `O` relabelled by `e`. Then the
run of `A` against `O'` and the run of `A` with relabelled queries and answers against `O`,
flagged at the bad calls, are coupled so that their outputs agree whenever the flag is clear. -/
theorem run_coupling_until_bad (O : S → D → PMF (R × S)) (O' : S' → D' → PMF (R' × S'))
    (g : D' → D) (e : R → R') (bad : S → D → Bool) (Rel : S' → S → Prop)
    (hO : ∀ s' s d, Rel s' s → bad s (g d) = false → ∃ ν : PMF ((R × S) × S'),
      ν.map Prod.fst = O s (g d) ∧ ν.map (fun z => (e z.1.1, z.2)) = O' s' d ∧
      ∀ z ∈ ν.support, Rel z.2 z.1.2)
    (A : OracleAdv D' R' α) (s' : S') (s : S) (f : Bool) (hs : f = false → Rel s' s) :
    ∃ μ : PMF ((α × (S × Bool)) × (α × S')),
      μ.map Prod.fst = run (flagAt bad O) (A.mapQueryAnswer g e) (s, f) ∧
      μ.map Prod.snd = run O' A s' ∧
      ∀ z ∈ μ.support, z.1.2.2 = false → z.1.1 = z.2.1 := by
  induction A generalizing s' s f with
  | ret a =>
    refine ⟨PMF.pure ((a, (s, f)), (a, s')), ?_, ?_, ?_⟩
    · simp [mapQueryAnswer, PMF.pure_map]
    · simp [PMF.pure_map]
    · intro z hz _
      rw [PMF.mem_support_pure_iff] at hz
      subst hz
      rfl
  | rand p k ih =>
    choose μ h1 h2 h3 using fun b => ih b s' s f hs
    refine ⟨p.bind μ, ?_, ?_, ?_⟩
    · simp only [mapQueryAnswer, run_rand, PMF.map_bind, h1]
    · simp only [run_rand, PMF.map_bind, h2]
    · intro z hz
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨b, -, hz⟩ := hz
      exact h3 b z hz
  | query d k ih =>
    cases hf : (f || bad s (g d)) with
    | true =>
      obtain ⟨μ, h1, h2, h3⟩ := exists_coupling_indep
        (run (flagAt bad O) ((query d k).mapQueryAnswer g e) (s, f)) (run O' (query d k) s')
      refine ⟨μ, h1, h2, fun z hz hz2 => ?_⟩
      have hx := h3 z hz
      simp only [mapQueryAnswer, run_query, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      have hy2 : y.2.2 = true := by
        simp only [flagAt, PMF.support_map, Set.mem_image] at hy
        obtain ⟨w, -, rfl⟩ := hy
        exact hf
      have := run_flagAt_support_true bad O _ y.2 hy2 z.1 hx
      simp_all
    | false =>
      have hf0 : f = false := by simp_all
      have hb0 : bad s (g d) = false := by simp_all
      obtain ⟨ν, hν1, hν2, hν3⟩ := hO s' s d (hs hf0) hb0
      have hk : ∀ r s₁' s₁, ∃ μ : PMF ((α × (S × Bool)) × (α × S')),
          μ.map Prod.fst = run (flagAt bad O) ((k r).mapQueryAnswer g e) (s₁, false) ∧
          μ.map Prod.snd = run O' (k r) s₁' ∧
          (Rel s₁' s₁ → ∀ z ∈ μ.support, z.1.2.2 = false → z.1.1 = z.2.1) := by
        intro r s₁' s₁
        by_cases hr : Rel s₁' s₁
        · obtain ⟨μ, h1, h2, h3⟩ := ih r s₁' s₁ false (fun _ => hr)
          exact ⟨μ, h1, h2, fun _ => h3⟩
        · obtain ⟨μ, h1, h2, -⟩ := exists_coupling_indep
            (run (flagAt bad O) ((k r).mapQueryAnswer g e) (s₁, false)) (run O' (k r) s₁')
          exact ⟨μ, h1, h2, fun h => absurd h hr⟩
      choose μk hk1 hk2 hk3 using hk
      refine ⟨ν.bind fun z => μk (e z.1.1) z.2 z.1.2, ?_, ?_, ?_⟩
      · have hstep : flagAt bad O (s, f) (g d) =
            (ν.map Prod.fst).map fun y => (y.1, (y.2, false)) := by
          rw [hν1]
          simp only [flagAt, hf]
        simp only [mapQueryAnswer, run_query, PMF.map_bind, hk1, hstep, PMF.bind_map]
        rfl
      · simp only [run_query, PMF.map_bind, hk2]
        rw [← hν2, PMF.bind_map]
        rfl
      · intro z hz
        rw [PMF.mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        exact hk3 _ _ _ (hν3 w hw) z hz

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## The corruption game at related states -/

section Step

variable {St Pub Rand W Ct Leak St' Pub' Ct' Leak' : Type} [Fintype Rand] [Nonempty Rand]

/-- **The oracles of the corruption game are coupled at related states.** From related game
states at which the algorithms of `M'` and `M` agree on the party states (opening an epoch,
receiving the public value in transit for a receive query `q`, sending, corruption) and the
ideal ciphertexts agree, the call of the oracle over `M'` is coupled with the call over `M`. -/
theorem smSchemeOracle_coupling {M' : SMScheme St' Pub' Rand W Ct' Leak'}
    {M : SMScheme St Pub Rand W Ct Leak} {ρ : St' → St → Prop} {encP : Pub → Pub'}
    {encC : Ct → Ct'} {encL : Leak → Leak'} (ΔFS ΔPCS t : ℕ) (ideal : Bool)
    (s' : SMSchemeSt St' Pub') (s : SMSchemeSt St Pub) (hs : SMSchemeSt.Related ρ encP s' s)
    (q : SMQuery W)
    (hrat : ∀ p r, ρ (M'.ratchet (s'.ck.st p) r).1 (M.ratchet (s.ck.st p) r).1 ∧
      (M'.ratchet (s'.ck.st p) r).2 = encP (M.ratchet (s.ck.st p) r).2)
    (hrecv : ∀ p, q = .recv p → s.ck.canRecv p = true →
      ρ (M'.recv (s'.ck.st p) (encP s.ck.msg)) (M.recv (s.ck.st p) s.ck.msg))
    (hsend : ∀ p m, Option.Rel (fun y' y => ρ y'.1 y.1 ∧ y'.2 = encC y.2)
      (M'.send (s'.ck.st p) m) (M.send (s.ck.st p) m))
    (hexp : ∀ p, M'.expose (s'.ck.st p) = encL (M.expose (s.ck.st p)))
    (hideal : M'.idealCt = M.idealCt.map encC) :
    ∃ ν : PMF ((SMSchemeAns Pub Ct Leak × SMSchemeSt St Pub) × SMSchemeSt St' Pub'),
      ν.map Prod.fst = smSchemeOracle M ΔFS ΔPCS t ideal s q ∧
      ν.map (fun z => (SMSchemeAns.map encP encC encL z.1.1, z.2)) =
        smSchemeOracle M' ΔFS ΔPCS t ideal s' q ∧
      ∀ z ∈ ν.support, SMSchemeSt.Related ρ encP z.2 z.1.2 := by
  have hcs : ∀ p, s'.ck.canSend p = s.ck.canSend p := fun p => by
    simp only [CKAGameSt.canSend]; rw [hs.t]
  have hcr : ∀ p, s'.ck.canRecv p = s.ck.canRecv p := fun p => by
    simp only [CKAGameSt.canRecv]; rw [hs.t]
  cases q with
  | ratchet p =>
    simp only [smSchemeOracle, hcs]
    by_cases hc : s.ck.canSend p = true
    · simp only [hc, ite_true]
      have := coupling_bind (SMSchemeAns.map encP encC encL) (SMSchemeSt.Related ρ encP)
        (PMF.uniformFintype Rand)
        (fun r => (SMSchemeAns.msg (M.ratchet (s.ck.st p) r).2,
          (⟨s.ck.sent p (M.ratchet (s.ck.st p) r).1 (M.ratchet (s.ck.st p) r).2, s.done⟩ :
            SMSchemeSt St Pub)))
        (fun r => ⟨s'.ck.sent p (M'.ratchet (s'.ck.st p) r).1 (M'.ratchet (s'.ck.st p) r).2,
          s'.done⟩) fun r => by
          obtain ⟨h1, h2⟩ := hrat p r
          refine ⟨fun q => ?_, ?_, ?_, hs.done⟩
          · by_cases hq : q = p
            · subst hq; simpa using h1
            · simpa [hq] using hs.st q
          · funext q; simp [hs.t]
          · simpa using h2
      obtain ⟨ν, h1, h2, h3⟩ := this
      refine ⟨ν, h1, h2.trans ?_, h3⟩
      refine congrArg _ (funext fun r => ?_)
      simp only [SMSchemeAns.map, (hrat p r).2]
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact coupling_pure _ _ _ _ _ hs
  | recv p =>
    simp only [smSchemeOracle, hcr]
    by_cases hc : s.ck.canRecv p = true
    · simp only [hc, ite_true, hs.msg]
      refine coupling_pure _ _ _ _ _ ⟨fun q => ?_, ?_, by simpa using hs.msg, hs.done⟩
      · by_cases hq : q = p
        · subst hq; simpa using hrecv q rfl hc
        · simpa [hq] using hs.st q
      · funext q; simp [hs.t]
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact coupling_pure _ _ _ _ _ hs
  | send p m =>
    simp only [smSchemeOracle, hs.t]
    by_cases hc : (ckaSender (s.ck.t p) == p) = true
    · simp only [hc, ite_true]
      have hr := hsend p m
      cases h1 : M'.send (s'.ck.st p) m <;> cases h2 : M.send (s.ck.st p) m <;>
        rw [h1, h2] at hr <;> cases hr
      · exact coupling_pure _ _ _ _ _ hs
      · rename_i y' y hy
        dsimp only
        rw [hy.2, hs.done]
        exact coupling_pure _ _ _ _ _ (hs.upd p hy.1 _)
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact coupling_pure _ _ _ _ _ hs
  | chall p m =>
    simp only [smSchemeOracle, hs.t, hs.done]
    by_cases hc : (!s.done && (ckaSender (s.ck.t p) == p) && (s.ck.t p == t)) = true
    · simp only [hc, ite_true]
      have hr := hsend p m
      cases h1 : M'.send (s'.ck.st p) m <;> cases h2 : M.send (s.ck.st p) m <;>
        rw [h1, h2] at hr <;> cases hr
      · exact coupling_pure _ _ _ _ _ hs
      · rename_i y' y hy
        dsimp only
        have hμ : (if ideal then M'.idealCt else PMF.pure y'.2) =
            (if ideal then M.idealCt else PMF.pure y.2).map encC := by
          split_ifs
          · exact hideal
          · rw [hy.2, PMF.pure_map]
        rw [hμ, PMF.bind_map]
        exact coupling_bind _ _ _ (fun c => (SMSchemeAns.ct c, s.upd p y.1 true))
          (fun _ => s'.upd p y'.1 true) fun _ => hs.upd p hy.1 true
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact coupling_pure _ _ _ _ _ hs
  | corrupt p =>
    simp only [smSchemeOracle]
    have hac : ckaAllowCorr ΔFS ΔPCS t s'.ck p = ckaAllowCorr ΔFS ΔPCS t s.ck p := by
      simp only [ckaAllowCorr]; rw [hs.t]
    rw [hac]
    by_cases hc : ckaAllowCorr ΔFS ΔPCS t s.ck p = true
    · simp only [hc, ite_true, hexp p]
      exact coupling_pure _ _ _ _ _ hs
    · simp only [hc, Bool.false_eq_true, ite_false]
      exact coupling_pure _ _ _ _ _ hs

end Step

/-! ## Simulations up to a bad event -/

section SimUpTo

variable {St Pub Rand W Ct Leak Hdr K St' Pub' Ct' Leak' Hdr' K' : Type} [Fintype Rand]
  [Nonempty Rand] [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct]

open Classical in
/-- **A receive at a stale public value**: the query `d` from the game state `s` is a receive
by a party that may receive, at a public value in transit that is not fresh for its state at
the bookkeeping of `s`. -/
noncomputable def smIDBadRecv (fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop)
    (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) : SMIDQuery W Hdr Ct → Bool
  | .sm (.recv p) => s.1.ck.canRecv p && !decide (fresh s.2 (s.1.ck.st p) s.1.ck.msg)
  | _ => false

/-- **A simulation of schemes with immediate decryption up to a bad event.** The fields of
`SMIDScheme.Sim`, with the conditions on party states required only at the party states of a
game state `s` of `M` satisfying the invariant `I` (which holds initially and which every call
of the oracle over `M` keeps that is not a receive at a stale public value, `smIDBadRecv`), the
receive step required only at a public value `T` that is
fresh for the receiving state at the bookkeeping of the game, `fresh s.2 x T`, and the key lookup
required only at a header whose ratchet key the game resolves to an epoch of the receiver
(`SMIDAux.epochOf`). -/
structure SMIDScheme.SimUpTo (M' : SMIDScheme St' Pub' Rand W Ct' Leak' Hdr' K')
    (M : SMIDScheme St Pub Rand W Ct Leak Hdr K) (ρ : St' → St → Prop) (κ : K' → K → Prop)
    (encP : Pub → Pub') (encC : Ct ≃ Ct') (encL : Leak → Leak') (encI : St → St')
    (encH : Hdr ≃ Hdr') (fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop)
    (I : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Prop) : Prop where
  /-- The initialisation of `M'` is the encoded initialisation of `M`. -/
  init : M'.init = SPComp.bind M.init fun i => SPComp.pure (encP i.1, encI i.2.1, encI i.2.2)
  /-- The encoded initial states of each outcome of the initialisation of `M` are related. -/
  init_rel : ∀ i : Pub × St × St, UCTransparent.IsOutcome M.init i →
    ρ (encI i.2.1) i.2.1 ∧ ρ (encI i.2.2) i.2.2
  /-- Opening an epoch. -/
  ratchet : ∀ s p x' r, I s → ρ x' (s.1.ck.st p) →
    ρ (M'.ratchet x' r).1 (M.ratchet (s.1.ck.st p) r).1 ∧
      (M'.ratchet x' r).2 = encP (M.ratchet (s.1.ck.st p) r).2
  /-- Receiving a fresh public value. -/
  recv : ∀ s p x' T, I s → ρ x' (s.1.ck.st p) → fresh s.2 (s.1.ck.st p) T →
    ρ (M'.recv x' (encP T)) (M.recv (s.1.ck.st p) T)
  /-- Sending. -/
  send : ∀ s p x' m, I s → ρ x' (s.1.ck.st p) →
    Option.Rel (fun y' y => ρ y'.1 y.1 ∧ y'.2 = encC y.2) (M'.send x' m)
      (M.send (s.1.ck.st p) m)
  /-- Corruption. -/
  expose : ∀ s p x', I s → ρ x' (s.1.ck.st p) → M'.expose x' = encL (M.expose (s.1.ck.st p))
  /-- The ideal ciphertexts. -/
  idealCt : M'.idealCt = M.idealCt.map encC
  /-- The headers. -/
  hdr : ∀ s p x', I s → ρ x' (s.1.ck.st p) → M'.hdr x' = encH (M.hdr (s.1.ck.st p))
  /-- The ratchet key of an encoded header. -/
  hdrPub : ∀ h T, M'.hdrPub (encH h) = encP T ↔ M.hdrPub h = T
  /-- The position of an encoded header. -/
  hdrPos : ∀ h, M'.hdrPos (encH h) = M.hdrPos h
  /-- The key lookup of a header that the game resolves to an epoch of the receiver. -/
  rkey : ∀ s p x' h e, I s → ρ x' (s.1.ck.st p) →
    s.2.epochOf (ckaShadow s.1.ck) p (M.hdrPub h) = some e →
    Option.Rel (fun y' y => ρ y'.1 y.1 ∧ κ y'.2 y.2) (M'.rkey x' (encH h))
      (M.rkey (s.1.ck.st p) h)
  /-- The decryption. -/
  decrypt : ∀ k' k h ad c, κ k' k → M'.decrypt k' (encH h) ad (encC c) = M.decrypt k h ad c
  /-- The invariant holds at each outcome of the initialisation of `M`. -/
  inv_init : ∀ i : Pub × St × St, UCTransparent.IsOutcome M.init i →
    I (SMSchemeSt.init i, SMIDAux.init i.1)
  /-- Every call of the oracle over `M` that is not a receive at a stale public value keeps the
  invariant. -/
  inv_step : ∀ ΔFS ΔPCS t idealC idealD s d, I s → smIDBadRecv fresh s d = false →
    ∀ z ∈ (smIDOracleAt M ΔFS ΔPCS t idealC idealD s d).support, I z.2

/-- **Every simulation is a simulation up to the bad event**, with every public value fresh and
the trivial invariant. -/
theorem SMIDScheme.Sim.toSimUpTo {M' : SMIDScheme St' Pub' Rand W Ct' Leak' Hdr' K'}
    {M : SMIDScheme St Pub Rand W Ct Leak Hdr K} {ρ : St' → St → Prop} {κ : K' → K → Prop}
    {encP : Pub → Pub'} {encC : Ct ≃ Ct'} {encL : Leak → Leak'} {encI : St → St'}
    {encH : Hdr ≃ Hdr'} (h : M'.Sim M ρ κ encP encC encL encI encH) :
    M'.SimUpTo M ρ κ encP encC encL encI encH (fun _ _ _ => True) (fun _ => True) where
  init := h.init
  init_rel _ _ := ⟨h.init_rel _, h.init_rel _⟩
  ratchet _ _ x' r _ hx := h.ratchet x' _ r hx
  recv _ _ x' T _ hx _ := h.recv x' _ T hx
  send _ _ x' m _ hx := h.send x' _ m hx
  expose _ _ x' _ hx := h.expose x' _ hx
  idealCt := h.idealCt
  hdr _ _ x' _ hx := h.hdr x' _ hx
  hdrPub := h.hdrPub
  hdrPos := h.hdrPos
  rkey _ _ x' hd _ _ hx _ := h.rkey x' _ hd hx
  decrypt := h.decrypt
  inv_init _ _ := trivial
  inv_step _ _ _ _ _ _ _ _ _ _ _ := trivial

/-- **The game of a receive at a stale public value**: the game over `M` with the modes
`idealC = idealD = b`, with a flag set at the first receive at a public value that is not
fresh (`smIDBadRecv`), outputting the flag. -/
noncomputable def smIDBadRecvGame (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) :
    SPComp Bool :=
  SPComp.bind (liftPMF A.tStar) fun t => SPComp.bind M.init fun i =>
    liftPMF ((OracleAdv.run (OracleAdv.flagAt (smIDBadRecv fresh)
      (smIDOracleAt M ΔFS ΔPCS t b fun _ => b)) (A.play t i.1)
        ((SMSchemeSt.init i, SMIDAux.init i.1), false)).map fun x => x.2.2)

variable [DecidableEq Pub'] [DecidableEq Hdr'] [DecidableEq Ct']

/-- **The deliveries of a simulation up to the bad event agree** from related game states
satisfying the invariant. -/
theorem smIDDeliver_simUpTo {M' : SMIDScheme St' Pub' Rand W Ct' Leak' Hdr' K'}
    {M : SMIDScheme St Pub Rand W Ct Leak Hdr K} {ρ : St' → St → Prop} {κ : K' → K → Prop}
    {encP : Pub → Pub'} {encC : Ct ≃ Ct'} {encL : Leak → Leak'} {encI : St → St'}
    {encH : Hdr ≃ Hdr'} {fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop}
    {I : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Prop}
    (h : M'.SimUpTo M ρ κ encP encC encL encI encH fresh I) (ΔFS ΔPCS : ℕ)
    (idealD : ℕ → Bool) (s' : SMSchemeSt St' Pub' × SMIDAux W Pub' Hdr' Ct')
    (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) (hs : SMIDRel ρ encP encH encC s' s)
    (hI : I s) (p : CKAParty) (hd : Hdr) (ad : W) (c : Ct) :
    (smIDDeliver M' ΔFS ΔPCS idealD s' p (encH hd) ad (encC c)).1 =
        (smIDDeliver M ΔFS ΔPCS idealD s p hd ad c).1 ∧
      SMIDRel ρ encP encH encC (smIDDeliver M' ΔFS ΔPCS idealD s' p (encH hd) ad (encC c)).2
        (smIDDeliver M ΔFS ΔPCS idealD s p hd ad c).2 := by
  have hr := fun e => h.rkey s p (s'.1.ck.st p) hd e hI (hs.1.st p)
  rcases s' with ⟨s1', x'⟩
  rcases s with ⟨s1, x⟩
  obtain ⟨hs1, hx⟩ := hs
  dsimp only at hs1 hx hr
  subst hx
  have hsh : ckaShadow s1'.ck = ckaShadow s1.ck := by simp only [ckaShadow, hs1.t]
  have hE : (x.map encP encH encC).epochOf (ckaShadow s1.ck) p (M'.hdrPub (encH hd)) =
      x.epochOf (ckaShadow s1.ck) p (M.hdrPub hd) :=
    SMIDAux.epochOf_map _ _ _ _ _ _ _ _ fun U => by rw [eq_comm, h.hdrPub, eq_comm]
  simp only [smIDDeliver, hsh, hE, h.hdrPos, SMIDAux.safe_map]
  cases he : x.epochOf (ckaShadow s1.ck) p (M.hdrPub hd) with
  | none => exact ⟨rfl, hs1, rfl⟩
  | some e =>
    have hr := hr e he
    dsimp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e (M.hdrPos hd) = true
    · simp only [hsafe, ↓reduceIte]
      cases h1 : M'.rkey (s1'.ck.st p) (encH hd) <;> cases h2 : M.rkey (s1.ck.st p) hd <;>
        rw [h1, h2] at hr <;> cases hr
      · exact ⟨rfl, hs1, rfl⟩
      · rename_i y' y hy
        have hm : (if idealD e then
              ((x.map encP encH encC).findEntry e (encH hd) ad (encC c)).map SMIDLogEntry.pt
            else M'.decrypt y'.2 (encH hd) ad (encC c)) =
            (if idealD e then (x.findEntry e hd ad c).map SMIDLogEntry.pt
            else M.decrypt y.2 hd ad c) := by
          rw [SMIDAux.findEntry_map encP encH.injective encC.injective,
            h.decrypt _ _ _ _ _ hy.2]
        dsimp only
        rw [hm]
        cases (if idealD e then (x.findEntry e hd ad c).map SMIDLogEntry.pt
            else M.decrypt y.2 hd ad c) with
        | none => exact ⟨rfl, hs1, rfl⟩
        | some m =>
          refine ⟨rfl, ?_, ?_⟩
          · dsimp only
            rw [hs1.done]
            exact hs1.upd p hy.1 _
          · exact (SMIDAux.mark_map encP encH.injective encC.injective x e hd ad c).symm
    · simp only [hsafe, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hs1, rfl⟩

/-- **The oracles of a simulation up to the bad event are coupled.** From related game states
satisfying the invariant, each call of the oracle over `M'` whose decoded query is not a
receive at a stale public value is coupled with the call over `M` at the decoded query, along
the relation of game states and the invariant, with the answers of `M` encoded. -/
theorem smID_simUpTo_step {M' : SMIDScheme St' Pub' Rand W Ct' Leak' Hdr' K'}
    {M : SMIDScheme St Pub Rand W Ct Leak Hdr K} {ρ : St' → St → Prop} {κ : K' → K → Prop}
    {encP : Pub → Pub'} {encC : Ct ≃ Ct'} {encL : Leak → Leak'} {encI : St → St'}
    {encH : Hdr ≃ Hdr'} {fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop}
    {I : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Prop}
    (h : M'.SimUpTo M ρ κ encP encC encL encI encH fresh I) (ΔFS ΔPCS t : ℕ)
    (idealC : Bool) (idealD : ℕ → Bool) (s' : SMSchemeSt St' Pub' × SMIDAux W Pub' Hdr' Ct')
    (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) (hs : SMIDRel ρ encP encH encC s' s ∧ I s)
    (d : SMIDQuery W Hdr' Ct')
    (hb : smIDBadRecv fresh s (d.map encH.symm encC.symm) = false) :
    ∃ ν : PMF ((SMIDAns Pub Hdr Ct Leak W × (SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct)) ×
        (SMSchemeSt St' Pub' × SMIDAux W Pub' Hdr' Ct')),
      ν.map Prod.fst =
        smIDOracleAt M ΔFS ΔPCS t idealC idealD s (d.map encH.symm encC.symm) ∧
      ν.map (fun z => (SMIDAns.map encP encH encC encL z.1.1, z.2)) =
        smIDOracleAt M' ΔFS ΔPCS t idealC idealD s' d ∧
      ∀ z ∈ ν.support, SMIDRel ρ encP encH encC z.2 z.1.2 ∧ I z.1.2 := by
  obtain ⟨hs, hI⟩ := hs
  suffices hν : ∃ ν : PMF ((SMIDAns Pub Hdr Ct Leak W ×
      (SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct)) ×
        (SMSchemeSt St' Pub' × SMIDAux W Pub' Hdr' Ct')),
      ν.map Prod.fst =
        smIDOracleAt M ΔFS ΔPCS t idealC idealD s (d.map encH.symm encC.symm) ∧
      ν.map (fun z => (SMIDAns.map encP encH encC encL z.1.1, z.2)) =
        smIDOracleAt M' ΔFS ΔPCS t idealC idealD s' d ∧
      ∀ z ∈ ν.support, SMIDRel ρ encP encH encC z.2 z.1.2 by
    obtain ⟨ν, h1, h2, h3⟩ := hν
    refine ⟨ν, h1, h2, fun z hz => ⟨h3 z hz, ?_⟩⟩
    refine h.inv_step ΔFS ΔPCS t idealC idealD s (d.map encH.symm encC.symm) hI hb z.1 ?_
    rw [← h1, PMF.support_map]
    exact ⟨z, hz, rfl⟩
  have hsh : ckaShadow s'.1.ck = ckaShadow s.1.ck := by simp only [ckaShadow, hs.1.t]
  cases d with
  | sm q =>
    simp only [SMIDQuery.map] at hb
    have hg : smIDGate s'.2 (ckaShadow s'.1.ck) q = smIDGate s.2 (ckaShadow s.1.ck) q := by
      rw [hsh, hs.2]; cases q <;> simp only [smIDGate, SMIDAux.storeClear_map]
    simp only [SMIDQuery.map, smIDOracleAt, hg]
    by_cases hc : smIDGate s.2 (ckaShadow s.1.ck) q = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨ν, h1, h2, h3⟩ := smSchemeOracle_coupling (M' := M'.toSMScheme)
        (M := M.toSMScheme) ΔFS ΔPCS t idealC s'.1 s.1 hs.1 q
        (fun p r => h.ratchet s p _ r hI (hs.1.st p))
        (fun p hq hcr => h.recv s p _ _ hI (hs.1.st p) (by
          subst hq
          simpa [smIDBadRecv, hcr] using hb))
        (fun p m => h.send s p _ m hI (hs.1.st p)) (fun p => h.expose s p _ hI (hs.1.st p))
        h.idealCt
      have hhd : M'.hdr (s'.1.ck.st q.party) = encH (M.hdr (s.1.ck.st q.party)) :=
        h.hdr s q.party _ hI (hs.1.st _)
      refine ⟨ν.map fun z => ((SMIDAns.sm (z.1.1.withHdr (M.hdr (s.1.ck.st q.party))),
          (z.1.2, s.2.upd M.hdrPos (ckaShadow s.1.ck) q
            (z.1.1.withHdr (M.hdr (s.1.ck.st q.party))))),
          (z.2, (s.2.upd M.hdrPos (ckaShadow s.1.ck) q
            (z.1.1.withHdr (M.hdr (s.1.ck.st q.party)))).map encP encH encC)), ?_, ?_, ?_⟩
      · rw [← h1, PMF.map_comp, PMF.map_comp]; rfl
      · rw [← h2, PMF.map_comp, PMF.map_comp, hhd, hs.2, hsh]
        congr 1
        funext z
        simp only [Function.comp_apply, SMIDAns.map, SMSchemeAns.withHdr_map,
          SMIDAux.upd_map encP encH encC encL M.hdrPos M'.hdrPos h.hdrPos]
      · intro z hz
        rw [PMF.support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact ⟨h3 w hw, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact coupling_pure _ _ _ _ _ hs
  | deliver p h' ad c' =>
    obtain ⟨hd, rfl⟩ : ∃ hd, h' = encH hd := ⟨encH.symm h', (encH.apply_symm_apply h').symm⟩
    obtain ⟨c, rfl⟩ : ∃ c, c' = encC c := ⟨encC.symm c', (encC.apply_symm_apply c').symm⟩
    obtain ⟨hr1, hr2⟩ := smIDDeliver_simUpTo h ΔFS ΔPCS idealD s' s hs hI p hd ad c
    simp only [SMIDQuery.map, smIDOracleAt, Equiv.symm_apply_apply]
    obtain ⟨ν, h1, h2, h3⟩ := coupling_pure (SMIDAns.map encP encH encC encL)
      (SMIDRel ρ encP encH encC) (SMIDAns.dec (smIDDeliver M ΔFS ΔPCS idealD s p hd ad c).1)
      (smIDDeliver M ΔFS ΔPCS idealD s p hd ad c).2 _ hr2
    refine ⟨ν, by rw [h1]; rfl, ?_, h3⟩
    rw [h2]
    simp only [Prod.map, SMIDAns.map, hr1, id_eq]

/-- **Transfer of the game up to the bad event.** Along a simulation up to the bad event, the
game over `M'` against `A` and the game over `M` against `A` with the deliveries decoded and the
answers encoded, both with the modes `idealC = idealD = b`, are distinguished with at most the
probability of a receive at a stale public value in the game over `M`. -/
theorem SMIDScheme.SimUpTo.advantage_smIDGame_le
    {M' : SMIDScheme St' Pub' Rand W Ct' Leak' Hdr' K'}
    {M : SMIDScheme St Pub Rand W Ct Leak Hdr K} {ρ : St' → St → Prop} {κ : K' → K → Prop}
    {encP : Pub → Pub'} {encC : Ct ≃ Ct'} {encL : Leak → Leak'} {encI : St → St'}
    {encH : Hdr ≃ Hdr'} {fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop}
    {I : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Prop}
    (h : M'.SimUpTo M ρ κ encP encC encL encI encH fresh I) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub' W Hdr' Ct' Leak') :
    Advantage (smIDGame M' ΔFS ΔPCS b b A)
        (smIDGame M ΔFS ΔPCS b b (A.comap encP encC encL encH)) ≤
      prTrue (smIDBadRecvGame M fresh ΔFS ΔPCS b (A.comap encP encC encL encH)) Heap.empty := by
  have hc : ∀ (t : ℕ) (i : Pub × St × St), ∃ μ : PMF ((Bool ×
      ((SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) × Bool)) ×
      (Bool × (SMSchemeSt St' Pub' × SMIDAux W Pub' Hdr' Ct'))),
      (UCTransparent.IsOutcome M.init i →
        μ.map Prod.fst = OracleAdv.run (OracleAdv.flagAt (smIDBadRecv fresh)
          (smIDOracleAt M ΔFS ΔPCS t b fun _ => b)) ((A.comap encP encC encL encH).play t i.1)
            ((SMSchemeSt.init i, SMIDAux.init i.1), false) ∧
        μ.map Prod.snd = OracleAdv.run (smIDOracleAt M' ΔFS ΔPCS t b fun _ => b)
          (A.play t (encP i.1))
            (SMSchemeSt.init (encP i.1, encI i.2.1, encI i.2.2), SMIDAux.init (encP i.1))) ∧
      ∀ z ∈ μ.support, z.1.2.2 = false → z.1.1 = z.2.1 := by
    intro t i
    by_cases hi : UCTransparent.IsOutcome M.init i
    · obtain ⟨μ, h1, h2, h3⟩ := OracleAdv.run_coupling_until_bad _ _ _ _ _
        (fun s' s => SMIDRel ρ encP encH encC s' s ∧ I s)
        (fun s' s d hs hb => smID_simUpTo_step h ΔFS ΔPCS t b _ s' s hs d hb) _
        (SMSchemeSt.init (encP i.1, encI i.2.1, encI i.2.2), SMIDAux.init (encP i.1))
        (SMSchemeSt.init i, SMIDAux.init i.1) false
        (fun _ => ⟨⟨⟨fun p => by
          cases p
          · exact (h.init_rel i hi).1
          · exact (h.init_rel i hi).2, rfl, rfl, rfl⟩, rfl⟩, h.inv_init i hi⟩)
      exact ⟨μ, fun _ => ⟨h1, h2⟩, h3⟩
    · exact ⟨PMF.pure ((false, ((SMSchemeSt.init i, SMIDAux.init i.1), false)),
        (false, (SMSchemeSt.init (encP i.1, encI i.2.1, encI i.2.2), SMIDAux.init (encP i.1)))),
        fun h' => absurd h' hi, fun z hz _ => by
          rw [PMF.support_pure, Set.mem_singleton_iff] at hz
          subst hz; rfl⟩
  choose μ hμ hμ3 using hc
  have hG' : smIDGame M' ΔFS ΔPCS b b A =
      SPComp.bind (liftPMF (A.comap encP encC encL encH).tStar) fun t =>
        SPComp.bind M.init fun i =>
          liftPMF (((μ t i).map fun z => (z.2.1, ((), z.1.2.2))).map Prod.fst) := by
    simp only [smIDGame, smIDGameAt, h.init, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun t =>
      UCTransparent.bind_congr_isOutcome fun i hi => congrArg _ ?_)
    rw [← ((hμ t i) hi).2]
    simp only [PMF.map_comp]
    rfl
  have hG : smIDGame M ΔFS ΔPCS b b (A.comap encP encC encL encH) =
      SPComp.bind (liftPMF (A.comap encP encC encL encH).tStar) fun t =>
        SPComp.bind M.init fun i =>
          liftPMF (((μ t i).map fun z => (z.1.1, ((), z.1.2.2))).map Prod.fst) := by
    simp only [smIDGame, smIDGameAt]
    refine congrArg _ (funext fun t =>
      UCTransparent.bind_congr_isOutcome fun i hi => congrArg _ ?_)
    rw [← OracleAdv.run_flagAt_map (smIDBadRecv fresh) _ _ _ false, ← ((hμ t i) hi).1]
    simp only [PMF.map_comp]
    rfl
  have hB : smIDBadRecvGame M fresh ΔFS ΔPCS b (A.comap encP encC encL encH) =
      SPComp.bind (liftPMF (A.comap encP encC encL encH).tStar) fun t =>
        SPComp.bind M.init fun i =>
          liftPMF (((μ t i).map fun z => (z.1.1, ((), z.1.2.2))).map fun x => x.2.2) := by
    simp only [smIDBadRecvGame]
    refine congrArg _ (funext fun t =>
      UCTransparent.bind_congr_isOutcome fun i hi => congrArg _ ?_)
    rw [← ((hμ t i) hi).1]
    simp only [PMF.map_comp]
    rfl
  rw [hG', hG, hB]
  refine advantage_bind_liftPMF_le_flag _ _ _ _ fun t i a u => ?_
  simp only [PMF.map_apply]
  refine tsum_congr fun z => ?_
  by_cases hz : z ∈ (μ t i).support
  · cases hf : z.1.2.2
    · rw [hμ3 t i z hz hf]
    · simp
  · simp [(PMF.apply_eq_zero_iff _ _).2 hz]

/-- **The advantage transfers up to the bad event.** Along a simulation up to the bad event,
the advantage against `M'` is at most the advantage against `M` at the relabelled adversary and
the probabilities of a receive at a stale public value in the real and in the ideal game over
`M`. -/
theorem SMIDScheme.SimUpTo.idAdvantage_le {M' : SMIDScheme St' Pub' Rand W Ct' Leak' Hdr' K'}
    {M : SMIDScheme St Pub Rand W Ct Leak Hdr K} {ρ : St' → St → Prop} {κ : K' → K → Prop}
    {encP : Pub → Pub'} {encC : Ct ≃ Ct'} {encL : Leak → Leak'} {encI : St → St'}
    {encH : Hdr ≃ Hdr'} {fresh : SMIDAux W Pub Hdr Ct → St → Pub → Prop}
    {I : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Prop}
    (h : M'.SimUpTo M ρ κ encP encC encL encI encH fresh I) (ΔFS ΔPCS : ℕ)
    (A : SMIDAdv Pub' W Hdr' Ct' Leak') :
    M'.idAdvantage ΔFS ΔPCS A ≤ M.idAdvantage ΔFS ΔPCS (A.comap encP encC encL encH) +
      prTrue (smIDBadRecvGame M fresh ΔFS ΔPCS true (A.comap encP encC encL encH)) Heap.empty +
      prTrue (smIDBadRecvGame M fresh ΔFS ΔPCS false (A.comap encP encC encL encH))
        Heap.empty := by
  have h0 := h.advantage_smIDGame_le ΔFS ΔPCS false A
  have h1 := h.advantage_smIDGame_le ΔFS ΔPCS true A
  unfold SMIDScheme.idAdvantage
  have t1 := advantage_triangle (smIDGame M' ΔFS ΔPCS false false A)
    (smIDGame M ΔFS ΔPCS false false (A.comap encP encC encL encH))
    (smIDGame M' ΔFS ΔPCS true true A)
  have t2 := advantage_triangle (smIDGame M ΔFS ΔPCS false false (A.comap encP encC encL encH))
    (smIDGame M ΔFS ΔPCS true true (A.comap encP encC encL encH))
    (smIDGame M' ΔFS ΔPCS true true A)
  rw [CatCrypt.Relational.advantage_symm
    (smIDGame M ΔFS ΔPCS true true (A.comap encP encC encL encH))] at t2
  calc _ ≤ _ := t1
    _ ≤ _ := add_le_add h0 (t2.trans (add_le_add_right h1 _))
    _ = _ := by ring

end SimUpTo

end CatCrypt.Crypto.Messaging

/-! ## A bad flag along a count -/

namespace CatCrypt.Crypto.OracleAdv

open scoped ENNReal

/-- **A bad flag along a count.** Let every call increase the count `Ψ` by at most one, and let
a call from `s` make a bad transition with probability at most `Ψ s * ε`. An adversary with at
most `n` queries started at `s` with `Ψ s + n ≤ M` sets the flag with probability at most
`n * (M * ε)`. -/
theorem run_flagWhen_le_count_mul {σ D R α : Type} (O : σ → D → PMF (R × σ))
    (bad : σ → D → R × σ → Prop) [∀ s d x, Decidable (bad s d x)] (Ψ : σ → ℕ) (ε : ℝ≥0∞)
    (hΨ : ∀ s d, ∀ x ∈ (O s d).support, Ψ x.2 ≤ Ψ s + 1)
    (hbad : ∀ s d, (O s d).toOuterMeasure {x | bad s d x} ≤ Ψ s * ε)
    (A : OracleAdv D R α) (n M : ℕ) (hA : A.IsQueryBound n) (s : σ) (hM : Ψ s + n ≤ M) :
    (run (flagWhen bad O) A (s, false)).toOuterMeasure {y | y.2.2 = true} ≤ n * (M * ε) := by
  refine (run_flagWhen_le_sum_of_inv O bad (fun _ => True) Ψ 1 (fun L => (L : ℝ≥0∞) * ε)
    (fun _ _ h => by dsimp only; gcongr) (fun s d _ x hx => ⟨trivial, hΨ s d x hx⟩)
    (fun s d _ => hbad s d) A n hA s trivial).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range n, (M : ℝ≥0∞) * ε := Finset.sum_le_sum fun i hi => by
        have := Finset.mem_range.mp hi
        gcongr
        exact_mod_cast (by omega : Ψ s + i * 1 ≤ M)
    _ = n * (M * ε) := by simp

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCryptCore.Examples.CyclicGroupDDH
open scoped ENNReal

/-! ## Unpredictable public values of a CKA -/

section Unpredictable

variable {StC Msg Key Rand : Type} [Fintype Rand] [Nonempty Rand]

/-- **The public values of a CKA are unpredictable with `δ`**: for every state `x` and every
value `T`, the public value of a send from `x` with uniform coins equals `T` with probability
at most `δ`. -/
def CKAMsgUnpredictable (C : CKADef StC Msg Key) [CKACoins C Rand] (δ : ℝ≥0∞) : Prop :=
  ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure
    {r | (CKACoins.sendR (C := C) x r).2.1 = T} ≤ δ

/-- **A union bound over a list of values.** If `f r` equals each value with probability at most
`δ` over uniform `r`, it lies in the list `L` with probability at most `L.length * δ`. -/
theorem uniform_mem_list_le {P₀ : Type} (f : Rand → P₀) (δ : ℝ≥0∞)
    (hf : ∀ T, (PMF.uniformFintype Rand).toOuterMeasure {r | f r = T} ≤ δ) (L : List P₀) :
    (PMF.uniformFintype Rand).toOuterMeasure {r | f r ∈ L} ≤ L.length * δ := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hsub : {r | f r ∈ b :: L} ⊆ {r | f r = b} ∪ {r | f r ∈ L} := by
      intro r hr
      simpa using hr
    refine (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_union_le _ _).trans ?_)
    calc _ ≤ δ + L.length * δ := add_le_add (hf b) ih
      _ = _ := by simp only [List.length_cons]; push_cast; ring

end Unpredictable

/-- **The public values of the Diffie–Hellman CKA over a key space are unpredictable** with
`1 / |Sk|`, for an injective map `x ↦ g ^ decE x` from the secret keys to the group. -/
theorem dhCKAOf_msgUnpredictable (G : Type) [CG : CyclicGroup G] {Sk : Type} [Fintype Sk]
    [Nonempty Sk] (decE : Sk → CG.Exp) (hinj : Function.Injective fun x => CG.pow (decE x)) :
    CKAMsgUnpredictable (dhCKAOf G decE) (Fintype.card Sk : ℝ≥0∞)⁻¹ := by
  intro x T
  have hs : {r | (CKACoins.sendR (C := dhCKAOf G decE) x r).2.1 = T}.Subsingleton := by
    intro a ha b hb
    exact hinj (ha.trans hb.symm)
  rcases hs.eq_empty_or_singleton with h | ⟨a, h⟩
  · rw [h]; simp
  · rw [h, PMF.toOuterMeasure_apply_singleton]
    simp [PMF.uniformFintype]

/-! ## The probability of a receive at a stale public value -/

section BadRecv

variable {St Pub Rand W Ct Leak Hdr K P₀ : Type} [Fintype Rand] [Nonempty Rand]
  [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct]

/-- **A scheme records the received public values** in `rpubs`, through the key `key` of each
public value: receiving `T` adds `key T`, and opening an epoch, sending and the key lookup keep
the record. -/
structure SMIDScheme.RecordsRecv (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (key : Pub → P₀) (rpubs : St → List P₀) : Prop where
  /-- Opening an epoch keeps the record. -/
  ratchet : ∀ x r, rpubs (M.ratchet x r).1 = rpubs x
  /-- Receiving `T` adds `key T`. -/
  recv : ∀ x T, rpubs (M.recv x T) = key T :: rpubs x
  /-- Sending keeps the record. -/
  send : ∀ x m y, M.send x m = some y → rpubs y.1 = rpubs x
  /-- The key lookup keeps the record. -/
  rkey : ∀ x h y, M.rkey x h = some y → rpubs y.1 = rpubs x

/-- A party that may receive holds the key of the public value in transit in its record. -/
def smStale (key : Pub → P₀) (rpubs : St → List P₀) (s : SMSchemeSt St Pub) : Prop :=
  ∃ p, s.ck.canRecv p = true ∧ key s.ck.msg ∈ rpubs (s.ck.st p)

/-- The total length of the records of the two parties. -/
def smRecvCount (rpubs : St → List P₀) (s : SMSchemeSt St Pub) : ℕ :=
  (rpubs (s.ck.st .A)).length + (rpubs (s.ck.st .B)).length

omit [Fintype Rand] [Nonempty Rand] [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr]
  [DecidableEq Ct] in
/-- A move of a party to a state with the same record keeps staleness and the count. -/
theorem smStale_upd (key : Pub → P₀) (rpubs : St → List P₀) (s : SMSchemeSt St Pub)
    (p : CKAParty) (x : St) (d : Bool) (hx : rpubs x = rpubs (s.ck.st p)) :
    (smStale key rpubs (s.upd p x d) ↔ smStale key rpubs s) ∧
      smRecvCount rpubs (s.upd p x d) = smRecvCount rpubs s := by
  have hq : ∀ q, rpubs (Function.update s.ck.st p x q) = rpubs (s.ck.st q) := fun q => by
    by_cases h : q = p
    · subst h; simp [hx]
    · simp [Function.update_of_ne h]
  simp only [smStale, smRecvCount, SMSchemeSt.upd, CKAGameSt.canRecv, hq]
  grind

omit [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct] in
/-- **The calls of the corruption game over a scheme that records the received public values**
raise the count by at most one, and a call that does not open an epoch does not make the game
state stale. -/
theorem smSchemeOracle_recordsRecv {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} (hM : M.RecordsRecv key rpubs) (ΔFS ΔPCS t : ℕ)
    (ideal : Bool) (s : SMSchemeSt St Pub) (q : SMQuery W)
    (y : SMSchemeAns Pub Ct Leak × SMSchemeSt St Pub)
    (hy : y ∈ (smSchemeOracle M.toSMScheme ΔFS ΔPCS t ideal s q).support) :
    smRecvCount rpubs y.2 ≤ smRecvCount rpubs s + 1 ∧
      ((∀ p, q ≠ .ratchet p) → smStale key rpubs y.2 → smStale key rpubs s) := by
  cases q with
  | ratchet p =>
    refine ⟨?_, fun h => absurd rfl (h p)⟩
    simp only [smSchemeOracle] at hy
    split_ifs at hy
    · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
        at hy
      obtain ⟨r, -, rfl⟩ := hy
      cases p <;> simp [smRecvCount, CKAGameSt.sent, Function.update, hM.ratchet]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Nat.le_succ _
  | recv p =>
    simp only [smSchemeOracle] at hy
    split_ifs at hy with hc
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨?_, fun _ ⟨q, hq, _⟩ => ?_⟩
      · cases p <;> simp [smRecvCount, CKAGameSt.recvd, Function.update, hM.recv]
        all_goals omega
      · simp only [CKAGameSt.canRecv, CKAGameSt.recvd, beq_iff_eq] at hc hq
        cases p <;> cases q <;> simp_all [Function.update]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨Nat.le_succ _, fun _ h => h⟩
  | send p m =>
    simp only [smSchemeOracle] at hy
    split_ifs at hy
    · split at hy
      · rename_i x hx
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        have h := smStale_upd key rpubs s p x.1 s.done (hM.send _ _ _ hx)
        exact ⟨h.2.le.trans (Nat.le_succ _), fun _ => h.1.1⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨Nat.le_succ _, fun _ h => h⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨Nat.le_succ _, fun _ h => h⟩
  | chall p m =>
    simp only [smSchemeOracle] at hy
    split at hy
    · split at hy
      · rename_i x hx
        simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff]
          at hy
        obtain ⟨c, -, rfl⟩ := hy
        have h := smStale_upd key rpubs s p x.1 true (hM.send _ _ _ hx)
        exact ⟨h.2.le.trans (Nat.le_succ _), fun _ => h.1.1⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨Nat.le_succ _, fun _ h => h⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨Nat.le_succ _, fun _ h => h⟩
  | corrupt p =>
    simp only [smSchemeOracle, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨Nat.le_succ _, fun _ h => h⟩

omit [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct] in
/-- **Opening an epoch makes the game state stale** with probability at most the length of the
record of the other party times the unpredictability `δ` of the public values. -/
theorem smSchemeOracle_ratchet_stale_le_other {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞}
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (s : SMSchemeSt St Pub) (p : CKAParty) :
    (smSchemeOracle M.toSMScheme ΔFS ΔPCS t ideal s (.ratchet p)).toOuterMeasure
        {y | ¬ smStale key rpubs s ∧ smStale key rpubs y.2} ≤
      (rpubs (s.ck.st p.other)).length * δ := by
  simp only [smSchemeOracle]
  split_ifs with hc
  · rw [show ∀ (f : Rand → SMSchemeAns Pub Ct Leak × SMSchemeSt St Pub),
        ((PMF.uniformFintype Rand).bind fun r => PMF.pure (f r)) =
          (PMF.uniformFintype Rand).map f from fun f => PMF.bind_pure_comp f _,
      PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.measure_mono ?_).trans (uniform_mem_list_le
      (fun r => key (M.ratchet (s.ck.st p) r).2) δ (hδ _) (rpubs (s.ck.st p.other)))
    intro r hr
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, smStale, CKAGameSt.sent,
      CKAGameSt.canRecv] at hr ⊢
    obtain ⟨-, q, hq, hm⟩ := hr
    simp only [CKAGameSt.canSend, Bool.and_eq_true, beq_iff_eq] at hc
    cases p <;> cases q <;> simp_all [Function.update] <;> omega
  · classical
    simp [PMF.toOuterMeasure_pure_apply]

omit [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct] in
/-- **Opening an epoch makes the game state stale** with probability at most the count times
the unpredictability `δ` of the public values. -/
theorem smSchemeOracle_ratchet_stale_le {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞}
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (s : SMSchemeSt St Pub) (p : CKAParty) :
    (smSchemeOracle M.toSMScheme ΔFS ΔPCS t ideal s (.ratchet p)).toOuterMeasure
        {y | ¬ smStale key rpubs s ∧ smStale key rpubs y.2} ≤ smRecvCount rpubs s * δ :=
  (smSchemeOracle_ratchet_stale_le_other hδ ΔFS ΔPCS t ideal s p).trans (by
    gcongr
    cases p <;> simp [smRecvCount])

omit [Fintype Rand] [Nonempty Rand] in
/-- A delivery leaves the scheme state unchanged or moves the receiving party to the state of a
key lookup. -/
theorem smIDDeliver_fst_cases (M : SMIDScheme St Pub Rand W Ct Leak Hdr K) (ΔFS ΔPCS : ℕ)
    (idealD : ℕ → Bool) (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) (p : CKAParty) (h : Hdr)
    (ad : W) (c : Ct) :
    (smIDDeliver M ΔFS ΔPCS idealD s p h ad c).2.1 = s.1 ∨
      ∃ y, M.rkey (s.1.ck.st p) h = some y ∧
        (smIDDeliver M ΔFS ΔPCS idealD s p h ad c).2.1 = s.1.upd p y.1 s.1.done := by
  unfold smIDDeliver
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, ‹_›, rfl⟩

/-- **The calls of the game with immediate decryption** over a scheme that records the
received public values raise the count by at most one, and make the game state stale with
probability at most the count times `δ`. -/
theorem smIDOracleAt_recordsRecv {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞} (hM : M.RecordsRecv key rpubs)
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (ΔFS ΔPCS t : ℕ) (idealC : Bool) (idealD : ℕ → Bool)
    (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) (d : SMIDQuery W Hdr Ct) :
    (∀ x ∈ (smIDOracleAt M ΔFS ΔPCS t idealC idealD s d).support,
      smRecvCount rpubs x.2.1 ≤ smRecvCount rpubs s.1 + 1 ∧
        (smStale key rpubs x.2.1 → smStale key rpubs s.1 ∨ ∃ p, d = .sm (.ratchet p))) ∧
      (smIDOracleAt M ΔFS ΔPCS t idealC idealD s d).toOuterMeasure
        {x | ¬ smStale key rpubs s.1 ∧ smStale key rpubs x.2.1} ≤ smRecvCount rpubs s.1 * δ := by
  have h1 : ∀ x ∈ (smIDOracleAt M ΔFS ΔPCS t idealC idealD s d).support,
      smRecvCount rpubs x.2.1 ≤ smRecvCount rpubs s.1 + 1 ∧
        (smStale key rpubs x.2.1 → smStale key rpubs s.1 ∨ ∃ p, d = .sm (.ratchet p)) := by
    intro x hx
    cases d with
    | sm q =>
      simp only [smIDOracleAt] at hx
      split at hx
      · simp only [PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        obtain ⟨hc, hs⟩ := smSchemeOracle_recordsRecv hM ΔFS ΔPCS t idealC s.1 q y hy
        refine ⟨hc, fun hst => ?_⟩
        by_cases hq : ∃ p, q = .ratchet p
        · obtain ⟨p, rfl⟩ := hq
          exact Or.inr ⟨p, rfl⟩
        · exact Or.inl (hs (fun p h => hq ⟨p, h⟩) hst)
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨Nat.le_succ _, Or.inl⟩
    | deliver p h ad c =>
      simp only [smIDOracleAt, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rcases smIDDeliver_fst_cases M ΔFS ΔPCS idealD s p h ad c with he | ⟨y, hy, he⟩
      · simp only [Prod.map, id_eq, he]
        exact ⟨Nat.le_succ _, Or.inl⟩
      · have hu := smStale_upd key rpubs s.1 p y.1 s.1.done (hM.rkey _ _ _ hy)
        simp only [Prod.map, id_eq, he]
        exact ⟨hu.2.le.trans (Nat.le_succ _), fun h => Or.inl (hu.1.1 h)⟩
  refine ⟨h1, ?_⟩
  by_cases hd : ∃ p, d = .sm (.ratchet p)
  · obtain ⟨p, rfl⟩ := hd
    simp only [smIDOracleAt, smIDGate, ite_true]
    rw [PMF.toOuterMeasure_map_apply]
    exact smSchemeOracle_ratchet_stale_le hδ ΔFS ΔPCS t idealC s.1 p
  · refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro x hx hx'
    rcases (h1 x hx).2 hx'.2 with h | h
    · exact hx'.1 h
    · exact hd h

/-- **A call of the game with immediate decryption makes the game state stale** with
probability at most `m * δ`, for `m` a bound on the length of the record of each party. -/
theorem smIDOracleAt_stale_le_of_length {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞} (hM : M.RecordsRecv key rpubs)
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (ΔFS ΔPCS t : ℕ) (idealC : Bool) (idealD : ℕ → Bool)
    (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) (d : SMIDQuery W Hdr Ct) (m : ℕ)
    (hm : ∀ q, (rpubs (s.1.ck.st q)).length ≤ m) :
    (smIDOracleAt M ΔFS ΔPCS t idealC idealD s d).toOuterMeasure
      {x | ¬ smStale key rpubs s.1 ∧ smStale key rpubs x.2.1} ≤ m * δ := by
  have h1 := (smIDOracleAt_recordsRecv hM hδ ΔFS ΔPCS t idealC idealD s d).1
  by_cases hd : ∃ p, d = .sm (.ratchet p)
  · obtain ⟨p, rfl⟩ := hd
    simp only [smIDOracleAt, smIDGate, ite_true]
    rw [PMF.toOuterMeasure_map_apply]
    refine (smSchemeOracle_ratchet_stale_le_other hδ ΔFS ΔPCS t idealC s.1 p).trans ?_
    gcongr
    exact hm _
  · refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro x hx hx'
    rcases (h1 x hx).2 hx'.2 with h | h
    · exact hx'.1 h
    · exact hd h

/-- The starting record at the bookkeeping `σ`: `r₀` at the public value of the first opened
epoch, which is the public value of the initialisation. -/
def smIDInitRec (r₀ : Pub → List P₀) (σ : SMIDAux W Pub Hdr Ct) : List P₀ :=
  (σ.pubs.getLast?.map fun q => r₀ q.2).getD []

omit [Fintype Rand] [Nonempty Rand] [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr]
  [DecidableEq Ct] in
/-- The starting record of a bookkeeping whose opened epochs end with the epoch `0` at `T₀` is
`r₀ T₀`. -/
theorem smIDInitRec_of_pubs (r₀ : Pub → List P₀) (σ : SMIDAux W Pub Hdr Ct) (T₀ : Pub)
    (l : List (ℕ × Pub)) (h : σ.pubs = l ++ [(0, T₀)]) : smIDInitRec r₀ σ = r₀ T₀ := by
  simp [smIDInitRec, h]

omit [Fintype Rand] [Nonempty Rand] [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr]
  [DecidableEq Ct] in
/-- The empty starting record. -/
theorem smIDInitRec_nil (σ : SMIDAux W Pub Hdr Ct) :
    smIDInitRec (fun _ => ([] : List P₀)) σ = [] := by
  simp only [smIDInitRec]
  cases σ.pubs.getLast? <;> rfl

/-- **The calls of the game extend the opened epochs at the front.** -/
theorem smIDOracleAt_pubs (M : SMIDScheme St Pub Rand W Ct Leak Hdr K) (ΔFS ΔPCS t : ℕ)
    (idealC : Bool) (idealD : ℕ → Bool) (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct)
    (d : SMIDQuery W Hdr Ct) :
    ∀ x ∈ (smIDOracleAt M ΔFS ΔPCS t idealC idealD s d).support,
      ∃ l, x.2.2.pubs = l ++ s.2.pubs := by
  intro x hx
  cases d with
  | sm q =>
    simp only [smIDOracleAt] at hx
    split at hx
    · simp only [PMF.support_map, Set.mem_image] at hx
      obtain ⟨⟨a, st⟩, -, rfl⟩ := hx
      cases q <;> cases a <;> first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨[], rfl⟩
  | deliver p h ad c =>
    simp only [smIDOracleAt, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨[], ?_⟩
    unfold smIDDeliver
    repeat' split
    all_goals rfl

/-- **The probability of a receive at a stale public value from a starting record, the record
counted once**, for a scheme whose opened public values are unpredictable with `δ` and which
records the received public values: with the starting record `r₀ T₀` of at most `k` values at
the public value `T₀` of the initialisation, an adversary with at most `N` queries receives at a
public value whose key the receiver has recorded or which lies in the starting record with
probability at most `N * (N + k) * δ`. -/
theorem smIDBadRecvGame_le_of_ratchet_init_once {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞} (hM : M.RecordsRecv key rpubs)
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (r₀ : Pub → List P₀) {k : ℕ} (hk : ∀ T, (r₀ T).length ≤ k)
    (μ : PMF (Pub × St × St)) (hinit : M.init = liftPMF μ)
    (hμ : ∀ i ∈ μ.support, rpubs i.2.1 = [] ∧ rpubs i.2.2 = []) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    prTrue (smIDBadRecvGame M (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ) ΔFS ΔPCS b A)
      Heap.empty ≤ N * (N + k) * δ := by
  classical
  have hrun : ∀ t (i : Pub × St × St), i ∈ μ.support →
      ((OracleAdv.run (OracleAdv.flagAt
        (smIDBadRecv (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ))
        (smIDOracleAt M ΔFS ΔPCS t b fun _ => b)) (A.play t i.1)
          ((SMSchemeSt.init i, SMIDAux.init i.1), false)).map fun x => x.2.2) true ≤
        N * (N + k) * δ := by
    intro t i hi
    set rp : St → List P₀ := fun x => rpubs x ++ r₀ i.1 with hrp
    have hM' : M.RecordsRecv key rp :=
      ⟨fun x r => by simp only [hrp, hM.ratchet], fun x T => by simp only [hrp, hM.recv,
        List.cons_append], fun x m y hy => by simp only [hrp, hM.send x m y hy],
        fun x h y hy => by simp only [hrp, hM.rkey x h y hy]⟩
    have hfa : OracleAdv.flagAt (smIDBadRecv (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ))
        (smIDOracleAt M ΔFS ΔPCS t b fun _ => b) =
        OracleAdv.flagWhen (fun s d _ =>
          smIDBadRecv (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ) s d = true)
          (smIDOracleAt M ΔFS ΔPCS t b fun _ => b) := by
      funext st d
      simp only [OracleAdv.flagAt, OracleAdv.flagWhen, Bool.decide_eq_true]
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hfa]
    have hle := OracleAdv.run_flagWhen_le_of_inv (smIDOracleAt M ΔFS ΔPCS t b fun _ => b)
      (fun s d _ => smIDBadRecv (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ) s d = true)
      (fun s _ x => ¬ smStale key rp s.1 ∧ smStale key rp x.2.1)
      (fun s => ¬ smStale key rp s.1 ∧ ∃ l, s.2.pubs = l ++ [(0, i.1)]) ?_ (A.play t i.1)
      (SMSchemeSt.init i, SMIDAux.init i.1) ?_
    · have hcount := OracleAdv.run_flagWhen_le_count_mul
        (smIDOracleAt M ΔFS ΔPCS t b fun _ => b)
        (fun s _ x => ¬ smStale key rp s.1 ∧ smStale key rp x.2.1)
        (fun s => smRecvCount rpubs s.1 + k) δ
        (fun s d x hx => by
          have := ((smIDOracleAt_recordsRecv hM hδ ΔFS ΔPCS t b _ s d).1 x hx).1
          omega)
        (fun s d => smIDOracleAt_stale_le_of_length hM' hδ ΔFS ΔPCS t b _ s d _ fun q => by
          have := hk i.1
          cases q <;> simp only [hrp, List.length_append, smRecvCount] <;> omega)
        (A.play t i.1) N (N + k) (hA t i.1) (SMSchemeSt.init i, SMIDAux.init i.1)
        (by
          simp only [smRecvCount, SMSchemeSt.init, CKAGameSt.init, (hμ i hi).1,
            (hμ i hi).2, List.length_nil]
          omega)
      rw [mul_assoc]
      exact hle.trans (hcount.trans_eq (by push_cast; rfl))
    · rintro s d ⟨hs, l, hl⟩ x hx
      have hpx := smIDOracleAt_pubs M ΔFS ΔPCS t b (fun _ => b) s d x hx
      by_cases hx' : smStale key rp x.2.1
      · exact Or.inl ⟨hs, hx'⟩
      · refine Or.inr ⟨fun hb => hs ?_, hx', ?_⟩
        · cases d with
          | sm q =>
            cases q with
            | recv p =>
              simp only [smIDBadRecv, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, not_not, smIDInitRec_of_pubs r₀ s.2 i.1 l hl] at hb
              exact ⟨p, hb.1, by simpa only [hrp] using hb.2⟩
            | _ => simp [smIDBadRecv] at hb
          | deliver => simp [smIDBadRecv] at hb
        · obtain ⟨l', hl'⟩ := hpx
          exact ⟨l' ++ l, by rw [hl', hl, List.append_assoc]⟩
    · refine ⟨?_, [], rfl⟩
      rintro ⟨p, hp, -⟩
      cases p <;> simp [SMSchemeSt.init, CKAGameSt.init, CKAGameSt.canRecv] at hp
  unfold smIDBadRecvGame
  simp only [hinit, liftPMF_bind_liftPMF, prTrue_liftPMF, PMF.bind_apply]
  calc _ ≤ ∑' t, A.tStar t * (N * (N + k) * δ) := ENNReal.tsum_le_tsum fun t => by
        gcongr
        calc _ ≤ ∑' i, μ i * (N * (N + k) * δ) := ENNReal.tsum_le_tsum fun i => by
              by_cases hi : i ∈ μ.support
              · gcongr
                exact hrun t i hi
              · simp [(PMF.apply_eq_zero_iff _ _).2 hi]
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **The probability of a receive at a stale public value from a starting record**, for a
scheme whose opened public values are unpredictable with `δ` and which records the received
public values: with the starting record `r₀ T₀` of at most `k` values at the public value `T₀`
of the initialisation, an adversary with at most `N` queries receives at a public value whose
key the receiver has recorded or which lies in the starting record with probability at most
`N * (N + 2 * k) * δ`. -/
theorem smIDBadRecvGame_le_of_ratchet_init {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞} (hM : M.RecordsRecv key rpubs)
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (r₀ : Pub → List P₀) {k : ℕ} (hk : ∀ T, (r₀ T).length ≤ k)
    (μ : PMF (Pub × St × St)) (hinit : M.init = liftPMF μ)
    (hμ : ∀ i ∈ μ.support, rpubs i.2.1 = [] ∧ rpubs i.2.2 = []) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    prTrue (smIDBadRecvGame M (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ) ΔFS ΔPCS b A)
      Heap.empty ≤ N * (N + 2 * k) * δ :=
  (smIDBadRecvGame_le_of_ratchet_init_once hM hδ r₀ hk μ hinit hμ ΔFS ΔPCS b A hA).trans
    (by gcongr; norm_cast; omega)

/-- **The probability of a receive at a stale public value**, for a scheme whose opened public
values are unpredictable with `δ` and which records the received public values: an adversary
with at most `N` queries receives at a public value whose key the receiver has recorded with
probability at most `N * N * δ`. -/
theorem smIDBadRecvGame_le_of_ratchet {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} {δ : ℝ≥0∞} (hM : M.RecordsRecv key rpubs)
    (hδ : ∀ x T, (PMF.uniformFintype Rand).toOuterMeasure {r | key (M.ratchet x r).2 = T} ≤ δ)
    (μ : PMF (Pub × St × St)) (hinit : M.init = liftPMF μ)
    (hμ : ∀ i ∈ μ.support, rpubs i.2.1 = [] ∧ rpubs i.2.2 = []) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    prTrue (smIDBadRecvGame M (fun _ x T => key T ∉ rpubs x) ΔFS ΔPCS b A) Heap.empty ≤
      N * N * δ := by
  have h := smIDBadRecvGame_le_of_ratchet_init hM hδ (fun _ => []) (k := 0) (fun _ => le_rfl)
    μ hinit hμ ΔFS ΔPCS b A hA
  simpa only [smIDInitRec_nil, List.append_nil, Nat.cast_zero, mul_zero, add_zero] using h

/-- **The probability of a receive at a stale public value from a starting record**, for a
scheme whose opened public values are those of a CKA `C` with unpredictable public values
(`CKAMsgUnpredictable C δ`) at the same coins, and which records the received public values:
with the starting record `r₀ T₀` of at most `k` values at the public value `T₀` of the
initialisation, an adversary with at most `N` queries receives at a public value whose key the
receiver has recorded or which lies in the starting record with probability at most
`N * (N + 2 * k) * δ`. -/
theorem smIDBadRecvGame_le_init {StC KeyC : Type} {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} (hM : M.RecordsRecv key rpubs)
    (C : CKADef StC P₀ KeyC) [CKACoins C Rand] (ckaOf : St → StC) {δ : ℝ≥0∞}
    (hδ : CKAMsgUnpredictable C δ)
    (hlink : ∀ x r, key (M.ratchet x r).2 = (CKACoins.sendR (C := C) (ckaOf x) r).2.1)
    (r₀ : Pub → List P₀) {k : ℕ} (hk : ∀ T, (r₀ T).length ≤ k)
    (μ : PMF (Pub × St × St)) (hinit : M.init = liftPMF μ)
    (hμ : ∀ i ∈ μ.support, rpubs i.2.1 = [] ∧ rpubs i.2.2 = []) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    prTrue (smIDBadRecvGame M (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ) ΔFS ΔPCS b A)
      Heap.empty ≤ N * (N + 2 * k) * δ :=
  smIDBadRecvGame_le_of_ratchet_init hM (fun x T => by simpa only [hlink] using hδ (ckaOf x) T)
    r₀ hk μ hinit hμ ΔFS ΔPCS b A hA

/-- **The probability of a receive at a stale public value from a starting record, the record
counted once**, for a scheme whose opened public values are those of a CKA `C` with
unpredictable public values (`CKAMsgUnpredictable C δ`) at the same coins, and which records the
received public values: with the starting record `r₀ T₀` of at most `k` values at the public
value `T₀` of the initialisation, an adversary with at most `N` queries receives at a public
value whose key the receiver has recorded or which lies in the starting record with probability
at most `N * (N + k) * δ`. -/
theorem smIDBadRecvGame_le_init_once {StC KeyC : Type}
    {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} (hM : M.RecordsRecv key rpubs)
    (C : CKADef StC P₀ KeyC) [CKACoins C Rand] (ckaOf : St → StC) {δ : ℝ≥0∞}
    (hδ : CKAMsgUnpredictable C δ)
    (hlink : ∀ x r, key (M.ratchet x r).2 = (CKACoins.sendR (C := C) (ckaOf x) r).2.1)
    (r₀ : Pub → List P₀) {k : ℕ} (hk : ∀ T, (r₀ T).length ≤ k)
    (μ : PMF (Pub × St × St)) (hinit : M.init = liftPMF μ)
    (hμ : ∀ i ∈ μ.support, rpubs i.2.1 = [] ∧ rpubs i.2.2 = []) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    prTrue (smIDBadRecvGame M (fun σ x T => key T ∉ rpubs x ++ smIDInitRec r₀ σ) ΔFS ΔPCS b A)
      Heap.empty ≤ N * (N + k) * δ :=
  smIDBadRecvGame_le_of_ratchet_init_once hM
    (fun x T => by simpa only [hlink] using hδ (ckaOf x) T) r₀ hk μ hinit hμ ΔFS ΔPCS b A hA

/-- **The probability of a receive at a stale public value**, for a scheme whose opened public
values are those of a CKA `C` with unpredictable public values (`CKAMsgUnpredictable C δ`) at
the same coins, and which records the received public values: an adversary with at most `N`
queries receives at a public value whose key the receiver has recorded with probability at most
`N * N * δ`. -/
theorem smIDBadRecvGame_le {StC KeyC : Type} {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {key : Pub → P₀} {rpubs : St → List P₀} (hM : M.RecordsRecv key rpubs)
    (C : CKADef StC P₀ KeyC) [CKACoins C Rand] (ckaOf : St → StC) {δ : ℝ≥0∞}
    (hδ : CKAMsgUnpredictable C δ)
    (hlink : ∀ x r, key (M.ratchet x r).2 = (CKACoins.sendR (C := C) (ckaOf x) r).2.1)
    (μ : PMF (Pub × St × St)) (hinit : M.init = liftPMF μ)
    (hμ : ∀ i ∈ μ.support, rpubs i.2.1 = [] ∧ rpubs i.2.2 = []) (ΔFS ΔPCS : ℕ) (b : Bool)
    (A : SMIDAdv Pub W Hdr Ct Leak) {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    prTrue (smIDBadRecvGame M (fun _ x T => key T ∉ rpubs x) ΔFS ΔPCS b A) Heap.empty ≤
      N * N * δ :=
  smIDBadRecvGame_le_of_ratchet hM (fun x T => by simpa only [hlink] using hδ (ckaOf x) T) μ
    hinit hμ ΔFS ΔPCS b A hA

end BadRecv

end CatCrypt.Crypto.Messaging

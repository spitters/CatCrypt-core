/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.SignedDH

/-!
# Invariants of the signed Diffie–Hellman challenger

Every transition of `sdhOracle e sgn` is `stepResult e g d σ'` for some optional
signature `σ'` (`sdhOracle_support`). On these transitions:

* `Reach e.sh` holds for every reachable state: an initiator in slot `k` holds
  the share `e.sh k` as `X`, a responder in slot `k` holds `e.sh k` as `Y`, a
  session accepted exactly in the states `initDone X Y` and `respDone X Y` with
  identifier `(X, Y)`, and only accepted sessions are revealed;
* the table has at most `e.ns` sessions.

For a pair of slots `i` (initiator) and `r` (responder), `pairE i r g` holds when
session `i` finished with `(X, Y)`, session `r` answered `X` with `Y`, and the
tested session is `i` or `r`. `possible e.sh i r g` is a condition on the state
that every transition can only turn from `true` to `false`
(`possible_of_step`), and that every reachable fresh state with `pairE i r`
satisfies (`possible_of_fresh_pairE`).

## Main definitions

* `stepResult` — the deterministic part of a transition
* `SessOK`, `Reach` — the reachability invariant
* `pairE` — the matching of slots `i` and `r` around the tested session
* `possIb`, `possRb`, `possible` — the monotone condition for the pair `(i, r)`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

variable {Pty : Type} [DecidableEq Pty] {cg : CyclicGroupDef} {PK SK Sig : Type}
  [Inhabited Sig] {S : PSigScheme (SigMsg Pty cg.G) PK SK Sig}

local notation "SP" => sdhProtocol cg S

/-- The deterministic part of the transition on query `d` given the signature
`σ'` of the signing request, if any. -/
def stepResult (e : Env cg S) (g : GState SP) : Query SP → Option Sig → Reply SP × GState SP
  | .newSession o p r, _ => newFin e g o p r
  | .send k m, σ' => sendFin e g k m σ'
  | .reveal k, _ => revealFin e g k
  | .corrupt p, _ => corruptFin e g p
  | .test k, _ => testFin e g k

/-- Every outcome of a transition is a `stepResult`. -/
theorem sdhOracle_support (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig)
    (g : GState SP) (d : Query SP) (x : Reply SP × GState SP)
    (hx : x ∈ (sdhOracle e sgn g d).support) : ∃ σ', x = stepResult e g d σ' := by
  cases d with
  | send k m =>
    simp only [sdhOracle] at hx
    split at hx
    · simp only [PMF.mem_support_pure_iff] at hx
      exact ⟨none, hx⟩
    · simp only [PMF.support_map, Set.mem_image] at hx
      obtain ⟨σ, -, rfl⟩ := hx
      exact ⟨some σ, rfl⟩
  | newSession o p r =>
    simp only [sdhOracle, PMF.mem_support_pure_iff] at hx
    exact ⟨none, hx⟩
  | reveal k =>
    simp only [sdhOracle, PMF.mem_support_pure_iff] at hx
    exact ⟨none, hx⟩
  | corrupt p =>
    simp only [sdhOracle, PMF.mem_support_pure_iff] at hx
    exact ⟨none, hx⟩
  | test k =>
    simp only [sdhOracle, PMF.mem_support_pure_iff] at hx
    exact ⟨none, hx⟩

/-! ## Reachability -/

/-- The invariant of the session in slot `k` for shares `sh`. -/
def SessOK (sh : ℕ → cg.G) (k : ℕ) (s : Session SP) : Prop :=
  (s.revealed = true → s.status.sid?.isSome = true) ∧
  match s.role, (s.st : St cg.G) with
  | .init, .initWait X => X = sh k ∧ s.status.sid? = none
  | .init, .initDone X Y => X = sh k ∧ s.status.sid? = some (X, Y)
  | .resp, .respWait1 => s.status.sid? = none
  | .resp, .respWait3 _ Y => Y = sh k ∧ s.status.sid? = none
  | .resp, .respDone X Y => Y = sh k ∧ s.status.sid? = some (X, Y)
  | _, _ => False

/-- Every session satisfies `SessOK`. -/
def Reach (sh : ℕ → cg.G) (g : GState SP) : Prop :=
  ∀ k s, g.sessions[k]? = some s → SessOK sh k s

omit [DecidableEq Pty] in
theorem reach_init (sh : ℕ → cg.G) : Reach sh (GState.init SP) := by
  intro k s h
  simp [GState.init] at h

theorem getElem?_set_some {α : Type} {l : List α} {k j : ℕ} {a s : α}
    (h : (l.set k a)[j]? = some s) : (j = k ∧ s = a ∧ k < l.length) ∨ (j ≠ k ∧ l[j]? = some s) := by
  rw [List.getElem?_set] at h
  by_cases hj : k = j
  · subst hj
    by_cases hl : k < l.length
    · simp only [ite_true, hl] at h
      exact Or.inl ⟨rfl, (Option.some.inj h).symm, hl⟩
    · simp [hl] at h
  · simp only [hj, ite_false] at h
    exact Or.inr ⟨Ne.symm hj, h⟩

omit [DecidableEq Pty] in
theorem sessOK_stepOut (sh : ℕ → cg.G) (e : Env cg S) (hsh : e.sh = sh) (k : ℕ)
    (s : Session SP) (hs : SessOK sh k s) (hr : s.status.isRunning = true) (m : Msg cg.G Sig)
    (σ' : Option Sig) (c : Bool) :
    SessOK sh k (S := S)
      { s with st := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').1,
               status := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').2.2,
               peerCorrupt := c } := by
  subst hsh
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  obtain ⟨hrv, hst⟩ := hs
  cases status with
  | accepted sid => simp [Status.isRunning] at hr
  | rejected => simp [Status.isRunning] at hr
  | running =>
    have hrv' : rv = false := by
      cases rv
      · rfl
      · simp at hrv
    subst hrv'
    refine ⟨fun h => by simp at h, ?_⟩
    cases role <;> cases st <;> cases m <;>
      simp_all [stepOut] <;> (try split_ifs) <;> simp_all

/-- Every transition preserves `Reach` and the bound `e.ns` on the table length. -/
theorem reach_stepResult (e : Env cg S) (g : GState SP) (hg : Reach e.sh g) (d : Query SP)
    (σ' : Option Sig) :
    Reach e.sh (stepResult e g d σ').2 ∧
      (g.sessions.length ≤ e.ns → (stepResult e g d σ').2.sessions.length ≤ e.ns) := by
  cases d with
  | newSession o p r =>
    simp only [stepResult, newFin]
    split_ifs with h
    · refine ⟨fun k s hk => ?_, fun _ => by simp; omega⟩
      rw [List.getElem?_append] at hk
      split_ifs at hk with hk'
      · exact hg k s hk
      · simp only [List.getElem?_singleton] at hk
        split_ifs at hk with hk''
        · obtain rfl := Option.some.inj hk
          have hk3 : k = g.sessions.length := by omega
          subst hk3
          refine ⟨fun h => by simp at h, ?_⟩
          cases r
          · exact ⟨rfl, rfl⟩
          · rfl
    · exact ⟨hg, id⟩
  | send k m =>
    simp only [stepResult, sendFin]
    cases hk : g.sessions[k]? with
    | none => exact ⟨hg, id⟩
    | some s =>
      simp only
      split_ifs with hr
      · refine ⟨fun j s' hj => ?_, fun h => by simpa using h⟩
        rcases getElem?_set_some hj with ⟨rfl, rfl, -⟩ | ⟨-, hj'⟩
        · exact sessOK_stepOut e.sh e rfl j s (hg j s hk) hr m σ' _
        · exact hg j s' hj'
      · exact ⟨hg, id⟩
  | reveal k =>
    simp only [stepResult, revealFin]
    cases hk : g.sessions[k]? with
    | none => exact ⟨hg, id⟩
    | some s =>
      simp only
      split
      · rename_i sid hs
        refine ⟨fun j s' hj => ?_, fun h => by simpa using h⟩
        rcases getElem?_set_some hj with ⟨rfl, rfl, -⟩ | ⟨-, hj'⟩
        · obtain ⟨-, h2⟩ := hg j s hk
          exact ⟨fun _ => by simp [hs], h2⟩
        · exact hg j s' hj'
      · exact ⟨hg, id⟩
  | corrupt p => exact ⟨hg, id⟩
  | test k =>
    simp only [stepResult, testFin]
    split
    · split
      · exact ⟨hg, id⟩
      · exact ⟨hg, id⟩
    · exact ⟨hg, id⟩

/-! ## The monotone condition for a pair of slots -/

/-- A predicate on an optional session that holds for an absent session. -/
def optB {α : Type} (f : α → Bool) : Option α → Bool
  | none => true
  | some s => f s

/-- The condition on the session in slot `i` for the pair `(i, r)`: an initiator
that is running with its first message, or finished on the share of slot `r`
without being revealed. -/
def possIb (sh : ℕ → cg.G) (r : ℕ) (s : Session SP) : Bool :=
  match s.role, (s.st : St cg.G) with
  | .init, .initWait _ => s.status.isRunning
  | .init, .initDone _ Y => decide (Y = sh r) && !s.revealed
  | _, _ => false

/-- The condition on the session in slot `r` for the pair `(i, r)`: a responder
that is running before its first message, or answered the share of slot `i`
without accepting, or accepted on the share of slot `i` without being revealed. -/
def possRb (sh : ℕ → cg.G) (i : ℕ) (s : Session SP) : Bool :=
  match s.role, (s.st : St cg.G) with
  | .resp, .respWait1 => s.status.isRunning
  | .resp, .respWait3 X _ => decide (X = sh i) && s.status.sid?.isNone
  | .resp, .respDone X _ => decide (X = sh i) && !s.revealed
  | _, _ => false

/-- The test is absent or on slot `i` or `r`, and the sessions in slots `i` and
`r` satisfy `possIb` and `possRb`. -/
def possible (sh : ℕ → cg.G) (i r : ℕ) (g : GState SP) : Bool :=
  optB (fun k => decide (k = i) || decide (k = r)) g.tested &&
    optB (possIb sh r) g.sessions[i]? && optB (possRb sh i) g.sessions[r]?

theorem optB_set {α : Type} (f : α → Bool) (l : List α) (k j : ℕ) (s s' : α)
    (hk : l[k]? = some s) (hf : f s' = true → f s = true)
    (h : optB f (l.set k s')[j]? = true) : optB f l[j]? = true := by
  rw [List.getElem?_set] at h
  by_cases hkj : k = j
  · subst hkj
    have hl : k < l.length := (List.getElem?_eq_some_iff.mp hk).1
    simp only [ite_true, hl, optB] at h
    rw [hk]
    exact hf h
  · simpa [hkj] using h

theorem optB_append {α : Type} (f : α → Bool) (l : List α) (x : α) (j : ℕ)
    (h : optB f (l ++ [x])[j]? = true) : optB f l[j]? = true := by
  by_cases hj : j < l.length
  · rwa [List.getElem?_append_left hj] at h
  · rw [List.getElem?_eq_none (by omega)]
    rfl

omit [DecidableEq Pty] in
theorem possIb_stepOut (sh : ℕ → cg.G) (r : ℕ) (e : Env cg S) (k : ℕ) (s : Session SP)
    (hr : s.status.isRunning = true) (m : Msg cg.G Sig) (σ' : Option Sig) (c : Bool)
    (h : possIb sh r (S := S)
      { s with st := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').1,
               status := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').2.2,
               peerCorrupt := c } = true) : possIb sh r s = true := by
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  cases role <;> cases st <;> cases m <;> simp_all [stepOut, possIb]

omit [DecidableEq Pty] in
theorem possRb_stepOut (sh : ℕ → cg.G) (i : ℕ) (e : Env cg S) (k : ℕ) (s : Session SP)
    (hr : s.status.isRunning = true) (m : Msg cg.G Sig) (σ' : Option Sig) (c : Bool)
    (h : possRb sh i (S := S)
      { s with st := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').1,
               status := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').2.2,
               peerCorrupt := c } = true) : possRb sh i s = true := by
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  cases status with
  | running =>
    cases role <;> cases st <;> cases m <;>
      simp_all [stepOut, possRb] <;> (try split_ifs at h) <;> simp_all
  | accepted sid => simp [Status.isRunning] at hr
  | rejected => simp [Status.isRunning] at hr

omit [DecidableEq Pty] in
theorem possIb_reveal (sh : ℕ → cg.G) (r : ℕ) (s : Session SP) (sid : cg.G × cg.G)
    (hs : s.status = .accepted sid) : possIb sh r (S := S) { s with revealed := true } = false := by
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  subst hs
  cases role <;> cases st <;> simp [possIb, Status.isRunning]

omit [DecidableEq Pty] in
theorem possRb_reveal (sh : ℕ → cg.G) (i : ℕ) (s : Session SP) (sid : cg.G × cg.G)
    (hs : s.status = .accepted sid) : possRb sh i (S := S) { s with revealed := true } = false := by
  obtain ⟨o, p, role, st, status, rv, pc⟩ := s
  subst hs
  cases role <;> cases st <;> simp [possRb, Status.isRunning, Status.sid?]

/-- `possible` can only turn from `true` to `false` along a transition. -/
theorem possible_of_stepResult (e : Env cg S) (i r : ℕ) (g : GState SP) (d : Query SP)
    (σ' : Option Sig) (h : possible e.sh i r (stepResult e g d σ').2 = true) :
    possible e.sh i r g = true := by
  unfold possible at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨ht, hi⟩, hr⟩ := h
  cases d with
  | newSession o p role =>
    simp only [stepResult, newFin] at ht hi hr
    split_ifs at ht hi hr
    · exact ⟨⟨ht, optB_append _ _ _ _ hi⟩, optB_append _ _ _ _ hr⟩
    · exact ⟨⟨ht, hi⟩, hr⟩
  | send k m =>
    simp only [stepResult, sendFin] at ht hi hr
    cases hk : g.sessions[k]? with
    | none => simp only [hk] at ht hi hr; exact ⟨⟨ht, hi⟩, hr⟩
    | some s =>
      simp only [hk] at ht hi hr
      split_ifs at ht hi hr with hrun
      · exact ⟨⟨ht, optB_set _ _ _ _ _ _ hk (possIb_stepOut e.sh r e k s hrun m σ' _) hi⟩,
          optB_set _ _ _ _ _ _ hk (possRb_stepOut e.sh i e k s hrun m σ' _) hr⟩
      · exact ⟨⟨ht, hi⟩, hr⟩
  | reveal k =>
    simp only [stepResult, revealFin] at ht hi hr
    cases hk : g.sessions[k]? with
    | none => simp only [hk] at ht hi hr; exact ⟨⟨ht, hi⟩, hr⟩
    | some s =>
      simp only [hk] at ht hi hr
      cases hs : s.status with
      | accepted sid =>
        simp only [hs] at ht hi hr
        refine ⟨⟨ht, optB_set _ _ _ _ _ _ hk (fun h' => ?_) hi⟩,
          optB_set _ _ _ _ _ _ hk (fun h' => ?_) hr⟩
        · have h2 := possIb_reveal e.sh r s sid hs
          simp only [hs] at h2
          rw [h2] at h'
          exact absurd h' (by simp)
        · have h2 := possRb_reveal e.sh i s sid hs
          simp only [hs] at h2
          rw [h2] at h'
          exact absurd h' (by simp)
      | running => simp only [hs] at ht hi hr; exact ⟨⟨ht, hi⟩, hr⟩
      | rejected => simp only [hs] at ht hi hr; exact ⟨⟨ht, hi⟩, hr⟩
  | corrupt p => exact ⟨⟨ht, hi⟩, hr⟩
  | test k =>
    simp only [stepResult, testFin] at ht hi hr
    cases htn : g.tested with
    | some t => simp only [htn] at ht hi hr; exact ⟨⟨ht, hi⟩, hr⟩
    | none =>
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · cases hk : g.sessions[k]? with
        | none => simp only [htn, hk] at hi; exact hi
        | some s =>
          cases hs : s.status <;> simp only [htn, hk, hs] at hi <;> exact hi
      · cases hk : g.sessions[k]? with
        | none => simp only [htn, hk] at hr; exact hr
        | some s =>
          cases hs : s.status <;> simp only [htn, hk, hs] at hr <;> exact hr

/-! ## Matching slots around the tested session -/

/-- Slot `i` holds an initiator that finished with `(X, Y)`, slot `r` holds a
responder that answered `X` with `Y`, and the tested session is `i` or `r`. -/
def pairE (i r : ℕ) (g : GState SP) : Prop :=
  ∃ si sr X Y, g.sessions[i]? = some si ∧ g.sessions[r]? = some sr ∧ si.role = .init ∧
    sr.role = .resp ∧ (si.st : St cg.G) = .initDone X Y ∧
    ((sr.st : St cg.G) = .respWait3 X Y ∨ (sr.st : St cg.G) = .respDone X Y) ∧
    (g.tested = some i ∨ g.tested = some r)

omit [DecidableEq Pty] in
/-- In a fresh state, the tested session and every accepted session with its
identifier are unrevealed. -/
theorem fresh_unrevealed (mode : FreshMode) (g : GState SP) (hf : fresh mode g = true) :
    ∃ k s sid, g.tested = some k ∧ g.sessions[k]? = some s ∧ s.status = .accepted sid ∧
      s.revealed = false ∧ s.peerCorrupt = false ∧
      ∀ s' ∈ g.sessions, s'.status.sid? = some sid → s'.revealed = false := by
  unfold fresh at hf
  split at hf
  · exact absurd hf (by simp)
  · rename_i k hk
    split at hf
    · exact absurd hf (by simp)
    · rename_i s hs
      split at hf
      · rename_i sid hsid
        unfold freshSession at hf
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          List.all_eq_true] at hf
        obtain ⟨⟨⟨⟨hrv, hall⟩, hpc⟩, -⟩, -⟩ := hf
        refine ⟨k, s, sid, hk, hs, hsid, hrv, hpc, fun s' hs' hsid' => ?_⟩
        have := hall s' hs'
        simpa [hsid'] using this
      · exact absurd hf (by simp)

omit [DecidableEq Pty] in
/-- A reachable fresh state with matching slots `i` and `r` satisfies `possible`. -/
theorem possible_of_fresh_pairE (sh : ℕ → cg.G) (mode : FreshMode) (i r : ℕ)
    (g : GState SP) (hg : Reach sh g) (hE : pairE i r g) (hf : fresh mode g = true) :
    possible sh i r g = true := by
  obtain ⟨si, sr, X, Y, hi, hr, hir, hrr, hsi, hsr, ht⟩ := hE
  obtain ⟨k, s, sid, hk, hs, hsid, hrv, -, hall⟩ := fresh_unrevealed mode g hf
  have hoki := hg i si hi
  have hokr := hg r sr hr
  obtain ⟨-, hoki⟩ := hoki
  obtain ⟨-, hokr⟩ := hokr
  simp only [hir, hsi] at hoki
  obtain ⟨hX, hsidi⟩ := hoki
  have hmi : si ∈ g.sessions := List.mem_of_getElem? hi
  have hmr : sr ∈ g.sessions := List.mem_of_getElem? hr
  unfold possible
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases ht with ht | ht <;> simp [ht, optB]
  · -- the initiator
    rcases hsr with hsr | hsr <;> simp only [hrr, hsr] at hokr <;> obtain ⟨hY, hsidr⟩ := hokr
    · rcases ht with ht | ht
      · rw [ht] at hk
        obtain rfl := Option.some.inj hk
        rw [hi] at hs
        obtain rfl := Option.some.inj hs
        simp [optB, hi, possIb, hir, hsi, hY, hrv]
      · rw [ht] at hk
        obtain rfl := Option.some.inj hk
        rw [hr] at hs
        obtain rfl := Option.some.inj hs
        rw [hsid] at hsidr
        exact absurd hsidr (by simp [Status.sid?])
    · have hsid' : sid = (X, Y) := by
        rcases ht with ht | ht
        · rw [ht] at hk; obtain rfl := Option.some.inj hk
          rw [hi] at hs; obtain rfl := Option.some.inj hs
          rw [hsid] at hsidi; exact Option.some.inj hsidi
        · rw [ht] at hk; obtain rfl := Option.some.inj hk
          rw [hr] at hs; obtain rfl := Option.some.inj hs
          rw [hsid] at hsidr; exact Option.some.inj hsidr
      subst hsid'
      have := hall si hmi hsidi
      simp [optB, hi, possIb, hir, hsi, hY, this]
  · rcases hsr with hsr | hsr <;> simp only [hrr, hsr] at hokr <;> obtain ⟨hY, hsidr⟩ := hokr
    · simp [optB, hr, possRb, hrr, hsr, hX, hsidr]
    · have hsid' : sid = (X, Y) := by
        rcases ht with ht | ht
        · rw [ht] at hk; obtain rfl := Option.some.inj hk
          rw [hi] at hs; obtain rfl := Option.some.inj hs
          rw [hsid] at hsidi; exact Option.some.inj hsidi
        · rw [ht] at hk; obtain rfl := Option.some.inj hk
          rw [hr] at hs; obtain rfl := Option.some.inj hs
          rw [hsid] at hsidr; exact Option.some.inj hsidr
      subst hsid'
      have := hall sr hmr hsidr
      simp [optB, hr, possRb, hrr, hsr, hX, this]

end CatCrypt.Crypto.AKE.SignedDH

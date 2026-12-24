/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Parties

/-!
# Synchronization of Viaduct choreographies

The synchronization judgment `Δ ⊩ s` of Acay, Gancher, Recto and Myers, "Secure Synthesis of
Distributed Cryptographic Applications" (CSF 2024, §V-D2, Fig. 10): every external action
(`input`, `output`, `endorse`, `declassify`) is followed, for every later outputting action
(`output`, `declassify`) in program order, by a high-integrity communication path from the
party of the earlier action to the party of the output. A context `Δ` maps each ordered pair
of parties to the integrity of the paths between them: the integrity of a path is the
disjunction of the integrity labels of its parties (each party on it can be malicious), and
several paths combine by conjunction.

The rules of Fig. 10, with `reset`, `sync` and `synched` as in the paper:

* Sync-External: an external action at `h` checks the continuation under `reset(Δ, h)`, and
  an outputting one also requires `synched(Δ, h)` (`SyncJ.input`, `SyncJ.output`,
  `SyncJ.relabel`).
* Sync-Internal: a local computation leaves `Δ` unchanged (`SyncJ.internal`).
* Sync-Communicate: `h₁ ↝ h₂` checks the continuation under `sync(Δ, h₁ ↝ h₂)`
  (`SyncJ.communicate`).
* Sync-Select and Sync-If: a conditional decided at `p` sends a selection to each party of
  `selTargets` (as its projection does), each a `sync(Δ, p ↝ t)`, and then checks both
  branches (`SyncJ.ite`).
* Sync-Skip (`SyncJ.nil`, `SyncJ.skip`).

Departures from the paper. The paper's conditional has no continuation (it is in tail
position); a `CStmt.ite` has one, which runs after either branch, so the judgment is stated on
a stack of statements still to run, and the conditional checks `s₁` then `s` and `s₂` then
`s`. Selections are not statements of `CStmt`; the conditional's rule performs the selections
that `CStmt.project` sends. Parties are real and idealized hosts, and the integrity of a
party is the integrity of its label (`PartyLabeling.label`); the paper's `1` (no path) is the
integrity formula `PForm.bot`.

Soundness is stated on action traces (`STrace`, one per choice of branches) and on executions
of the projected processes abstracted to their causal structure (`ValidExec`): each honest
party performs its parts of the actions of the trace in program order, and the receiver of a
communication from an honest sender receives after the send (a malicious sender's messages
can be injected at any time). The bridge from `Config.steps` of `CStmt.project` to
`ValidExec` is not stated here.

The synchronization pass `syncInsert` inserts, before every outputting action at `h`, a
message of a constant from every other party of a list `U` to `h` (the paper's Fig. 2b
inserts one such message, `Alice.0 ↝ Bob._`); its output is synchronized whenever `U`
contains the parties the choreography names. Each synchronization message binds a variable of
its own, counted from a base above the variables of the choreography (`syncInsertN` threads the
counter), and carries the label `syncLabel`: public, with the integrity of either end. The
minimal pass `syncMin` computes the context of the judgment along the choreography and inserts,
before an outputting action at `h`, a message only from each party whose path to `h` lacks the
integrity that `Synched` requires.

## Main definitions

* `SyncCtx`, `SyncCtx.reset`, `SyncCtx.sync`, `SyncCtx.Synched`: Fig. 10's contexts and
  operations; `SyncCtx.synchedB`, the Boolean check of `Synched` over a list of parties.
* `SyncJ P Δ ks`: the judgment `Δ ⊩ ks` on a stack of statements; `Synced P s`: `Δ ⊩ s`
  for some `Δ`.
* `syncChk`, `syncedB`: the Boolean check of the judgment, in continuation-passing style.
* `SAct`, `STrace`: the external actions and communications of a run, in program order.
* `SPath`: an honest communication path in a trace from an action to a later position.
* `ValidExec`: the causal constraints on an execution of the projected processes.
* `SyncCtx.Quiet`: a row of a context that is never compromised.
* `syncLabel`, `syncMsgs`, `syncInsertN`, `syncInsert`: the synchronization pass.
* `SyncCtx.meet`, `syncPick`, `syncMinN`, `syncMin`: the minimal synchronization pass.

## Main results

* `SyncCtx.synchedB_iff`, `syncChk_iff`, `syncedB_iff`: the Boolean checks decide the
  judgment, when the list of parties enumerates them.
* `SyncJ.mono`, `synced_iff_top`: the judgment is monotone in the context, so `Synced`
  is the judgment at the context of maximal integrity.
* `SyncJ.outOrdered`: in every trace of a synchronized choreography, every external action of
  an honest party is joined to every later output of an honest party by an honest
  communication path.
* `SPath.happensBefore`: an honest path orders the actions of every valid execution.
* `synced_external_order`: in every valid execution of a trace of a synchronized
  choreography, under every attack, an output at an honest party happens only after every
  earlier external action, in program order, of an honest party.
* `syncInsert_synced_of_parties`, `syncInsert_synced`: the synchronization pass produces
  synchronized choreographies.
* `syncJ_syncMinN`, `syncMin_synced`: so does the minimal synchronization pass.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

variable {LL : LocalLang} {H K C : Type}

/-! ### Synchronization contexts -/

/-- A synchronization context: the integrity of the communication paths from the first party
to the second, as an integrity formula. -/
abbrev SyncCtx (H K : Type) : Type := Party H K → Party H K → PForm H

/-- Whether a relabelling is an outputting action: a declassification is, an endorsement is
an input action. -/
def RelabelKind.outputting : RelabelKind → Bool
  | .declassify => true
  | .endorse => false

namespace SyncCtx

/-- The context in which every pair of parties has a path of maximal integrity. -/
def top : SyncCtx H K := fun _ _ => .top

/-- The order of contexts: `Δ'` has at least the integrity of `Δ` on every pair. -/
def LE (Δ Δ' : SyncCtx H K) : Prop := ∀ a b, (Δ a b).le (Δ' a b)

/-- The order of synchronization contexts is reflexive. -/
theorem LE.refl (Δ : SyncCtx H K) : LE Δ Δ := fun _ _ => PForm.le_refl _

/-- The order of synchronization contexts is transitive. -/
theorem LE.trans {Δ₁ Δ₂ Δ₃ : SyncCtx H K} (h₁₂ : LE Δ₁ Δ₂) (h₂₃ : LE Δ₂ Δ₃) : LE Δ₁ Δ₃ :=
  fun a b => PForm.le_trans (h₁₂ a b) (h₂₃ a b)

/-- Every synchronization context lies below the top context. -/
theorem le_top (Δ : SyncCtx H K) : LE Δ top := fun _ _ _ h => h.elim

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)

/-- `reset(Δ, h) = Δ[h, * := 1][h, h := 𝕃(h)]`: after an external action at `h`, no path
leaves `h` except the trivial one. -/
def reset (Δ : SyncCtx H K) (h : Party H K) : SyncCtx H K :=
  fun a b => if a = h then (if b = h then (P.label h).integ else .bot) else Δ a b

/-- `sync(Δ, h₁ ↝ h₂) = Δ[*, h₂ := Δ(*, h₂) ∧ (Δ(*, h₁) ∨ 𝕃(h₂))]`: a path to `h₁`
extends to `h₂` through the communication, and the paths to `h₂` stay. -/
def sync (Δ : SyncCtx H K) (h₁ h₂ : Party H K) : SyncCtx H K :=
  fun a b => if b = h₂ then .and (Δ a h₂) (.or (Δ a h₁) (P.label h₂).integ) else Δ a b

/-- The selections of a conditional decided at `p`, one `sync` per receiver, in order. -/
def syncAll (Δ : SyncCtx H K) (p : Party H K) : List (Party H K) → SyncCtx H K
  | [] => Δ
  | t :: ts => syncAll (sync P Δ p t) p ts

/-- `synched(Δ, h) = ∀ h', Δ(h', h) ⊑ 𝕃(h') ∨ 𝕃(h)`: when neither `h'` nor `h` is malicious,
some path from `h'` to `h` has only honest parties. -/
def Synched (Δ : SyncCtx H K) (h : Party H K) : Prop :=
  ∀ h', (PForm.or (P.label h').integ (P.label h).integ).le (Δ h' h)

/-- Boolean check of `Synched` over the parties of `U`. -/
def synchedB (U : List (Party H K)) (Δ : SyncCtx H K) (h : Party H K) : Bool :=
  U.all fun h' => (PForm.or (P.label h').integ (P.label h).integ).leB (Δ h' h)

omit [DecidableEq K] in
/-- When `U` contains every party, the Boolean check `synchedB` decides `Synched`. -/
theorem synchedB_iff {U : List (Party H K)} (hU : ∀ p, p ∈ U) (Δ : SyncCtx H K)
    (h : Party H K) : synchedB P U Δ h = true ↔ Synched P Δ h := by
  simp [synchedB, Synched, PForm.leB_iff, hU]

/-- `reset` is monotone in the synchronization context. -/
theorem reset_mono {Δ Δ' : SyncCtx H K} (hΔ : LE Δ Δ') (h : Party H K) :
    LE (reset P Δ h) (reset P Δ' h) := by
  intro a b
  simp only [reset]
  split_ifs
  · exact PForm.le_refl _
  · exact PForm.le_refl _
  · exact hΔ a b

/-- `sync` is monotone in the synchronization context. -/
theorem sync_mono {Δ Δ' : SyncCtx H K} (hΔ : LE Δ Δ') (h₁ h₂ : Party H K) :
    LE (sync P Δ h₁ h₂) (sync P Δ' h₁ h₂) := by
  intro a b
  simp only [sync]
  split_ifs
  · intro S hS
    simp only [PForm.compromised] at hS ⊢
    exact ⟨hΔ _ _ S hS.1, hS.2.imp_left (hΔ _ _ S)⟩
  · exact hΔ a b

/-- `syncAll` is monotone in the synchronization context. -/
theorem syncAll_mono {Δ Δ' : SyncCtx H K} (hΔ : LE Δ Δ') (p : Party H K)
    (ts : List (Party H K)) : LE (syncAll P Δ p ts) (syncAll P Δ' p ts) := by
  induction ts generalizing Δ Δ' with
  | nil => exact hΔ
  | cons t ts ih => exact ih (sync_mono P hΔ p t)

omit [DecidableEq H] [DecidableEq K] in
/-- A party synchronized in a context is synchronized in every larger context. -/
theorem synched_mono {Δ Δ' : SyncCtx H K} (hΔ : LE Δ Δ') {h : Party H K}
    (hs : Synched P Δ h) : Synched P Δ' h :=
  fun h' => PForm.le_trans (hs h') (hΔ h' h)

end SyncCtx

/-! ### Quiet rows -/

section Quiet

variable [DecidableEq H] [DecidableEq K]

/-- The row of `a` in the context `Δ` is never compromised. -/
def SyncCtx.Quiet (Δ : SyncCtx H K) (a : Party H K) : Prop :=
  ∀ b (S : H → Prop), ¬ (Δ a b).compromised S

/-- `reset` at a party of the same label is the same under two labellings. -/
theorem SyncCtx.reset_congr {P P' : PartyLabeling H K} (Δ : SyncCtx H K) {h : Party H K}
    (hh : P'.label h = P.label h) : SyncCtx.reset P' Δ h = SyncCtx.reset P Δ h := by
  grind [SyncCtx.reset]

/-- `sync` towards a party of the same label is the same under two labellings. -/
theorem SyncCtx.sync_congr {P P' : PartyLabeling H K} (Δ : SyncCtx H K) (h₁ : Party H K)
    {h₂ : Party H K} (hh : P'.label h₂ = P.label h₂) :
    SyncCtx.sync P' Δ h₁ h₂ = SyncCtx.sync P Δ h₁ h₂ := by
  grind [SyncCtx.sync]

/-- `syncAll` towards parties of the same label is the same under two labellings. -/
theorem SyncCtx.syncAll_congr {P P' : PartyLabeling H K} (p : Party H K)
    (ts : List (Party H K)) :
    ∀ (Δ : SyncCtx H K), (∀ t ∈ ts, P'.label t = P.label t) →
      SyncCtx.syncAll P' Δ p ts = SyncCtx.syncAll P Δ p ts := by
  induction ts with
  | nil => exact fun _ _ => rfl
  | cons t ts ih =>
    intro Δ ht
    simp only [SyncCtx.syncAll]
    rw [SyncCtx.sync_congr Δ p (ht t List.mem_cons_self)]
    exact ih _ fun u hu => ht u (List.mem_cons_of_mem _ hu)

/-- `reset` at another party keeps a quiet row quiet. -/
theorem SyncCtx.Quiet.reset (P : PartyLabeling H K) {Δ : SyncCtx H K} {a h : Party H K}
    (hq : SyncCtx.Quiet Δ a) (ha : a ≠ h) : SyncCtx.Quiet (SyncCtx.reset P Δ h) a := by
  intro b S
  simpa [SyncCtx.reset, ha] using hq b S

/-- `sync` keeps a quiet row quiet. -/
theorem SyncCtx.Quiet.sync (P : PartyLabeling H K) {Δ : SyncCtx H K} {a : Party H K}
    (hq : SyncCtx.Quiet Δ a) (h₁ h₂ : Party H K) : SyncCtx.Quiet (SyncCtx.sync P Δ h₁ h₂) a := by
  intro b S
  simp only [SyncCtx.sync]
  split_ifs with hb
  · subst hb
    exact fun hc => hq _ S hc.1
  · exact hq b S

/-- `syncAll` keeps a quiet row quiet. -/
theorem SyncCtx.Quiet.syncAll (P : PartyLabeling H K) {a : Party H K} (p : Party H K)
    (ts : List (Party H K)) :
    ∀ {Δ : SyncCtx H K}, SyncCtx.Quiet Δ a → SyncCtx.Quiet (SyncCtx.syncAll P Δ p ts) a := by
  induction ts with
  | nil => exact fun hq => hq
  | cons t ts ih => exact fun hq => ih (hq.sync P p t)

omit [DecidableEq H] [DecidableEq K] in
/-- Every row of the context of maximal integrity is quiet. -/
theorem SyncCtx.quiet_top (a : Party H K) : SyncCtx.Quiet SyncCtx.top a :=
  fun _ _ h => h.elim

omit [DecidableEq H] [DecidableEq K] in
/-- A quiet row stays quiet in a context of at least the same integrity. -/
theorem SyncCtx.Quiet.mono {Δ Δ' : SyncCtx H K} (hΔ : SyncCtx.LE Δ Δ') {a : Party H K}
    (hq : SyncCtx.Quiet Δ a) : SyncCtx.Quiet Δ' a :=
  fun b S hc => hq b S (hΔ a b S hc)

end Quiet

/-! ### The judgment -/

section Judgment

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)

/-- The synchronization judgment `Δ ⊩ ks` (Fig. 10) on a stack of statements still to run,
the head first. -/
inductive SyncJ : SyncCtx H K → List (CStmt LL H K C) → Prop
  /-- Sync-Skip, at the end of the run. -/
  | nil (Δ : SyncCtx H K) : SyncJ Δ []
  /-- Sync-Skip, at the end of a branch or of the statement on top of the stack. -/
  | skip {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} : SyncJ Δ ks → SyncJ Δ (.skip :: ks)
  /-- Sync-Internal. -/
  | internal {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} {p : Party H K} {x : Var}
      {l : Label H} {e : Expr LL} {s : CStmt LL H K C} :
      SyncJ Δ (s :: ks) → SyncJ Δ (.letAt p x l e s :: ks)
  /-- Sync-Communicate. -/
  | communicate {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} {x : Var} {l : Label H}
      {p q : Party H K} {c : C} {s : CStmt LL H K C} :
      SyncJ (SyncCtx.sync P Δ p q) (s :: ks) → SyncJ Δ (.comm x l p q c s :: ks)
  /-- Sync-External at an input. -/
  | input {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} {x : Var} {l : Label H} {h : H}
      {s : CStmt LL H K C} :
      SyncJ (SyncCtx.reset P Δ (.host h)) (s :: ks) → SyncJ Δ (.input x l h s :: ks)
  /-- Sync-External at an output. -/
  | output {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} {x : Var} {h : H}
      {s : CStmt LL H K C} :
      SyncCtx.Synched P Δ (.host h) → SyncJ (SyncCtx.reset P Δ (.host h)) (s :: ks) →
      SyncJ Δ (.output x h s :: ks)
  /-- Sync-External at an endorsement (an input action) or a declassification (an outputting
  action). -/
  | relabel {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} {p : Party H K} {x : Var}
      {l : Label H} {k : RelabelKind} {y : Var} {s : CStmt LL H K C} :
      (k.outputting = true → SyncCtx.Synched P Δ p) → SyncJ (SyncCtx.reset P Δ p) (s :: ks) →
      SyncJ Δ (.relabel p x l k y s :: ks)
  /-- Sync-Select for each selection message, then Sync-If; each branch is followed by the
  continuation. -/
  | ite {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} {p : Party H K} {x : Var}
      {s₁ s₂ s : CStmt LL H K C} :
      SyncJ (SyncCtx.syncAll P Δ p (selTargets p s₁ s₂)) (s₁ :: s :: ks) →
      SyncJ (SyncCtx.syncAll P Δ p (selTargets p s₁ s₂)) (s₂ :: s :: ks) →
      SyncJ Δ (.ite p x s₁ s₂ s :: ks)

/-- A choreography is synchronized when `Δ ⊩ s` for some context `Δ`. -/
def Synced (s : CStmt LL H K C) : Prop := ∃ Δ, SyncJ P Δ [s]

/-- The judgment is monotone in the context. -/
theorem SyncJ.mono {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} (hJ : SyncJ P Δ ks) :
    ∀ {Δ'}, SyncCtx.LE Δ Δ' → SyncJ P Δ' ks := by
  induction hJ with
  | nil => exact fun _ => .nil _
  | skip _ ih => exact fun h => .skip (ih h)
  | internal _ ih => exact fun h => .internal (ih h)
  | communicate _ ih => exact fun h => .communicate (ih (SyncCtx.sync_mono P h _ _))
  | input _ ih => exact fun h => .input (ih (SyncCtx.reset_mono P h _))
  | output hs _ ih =>
    exact fun h => .output (SyncCtx.synched_mono P h hs) (ih (SyncCtx.reset_mono P h _))
  | relabel hs _ ih =>
    exact fun h => .relabel (fun ho => SyncCtx.synched_mono P h (hs ho))
      (ih (SyncCtx.reset_mono P h _))
  | ite _ _ ih₁ ih₂ =>
    exact fun h => .ite (ih₁ (SyncCtx.syncAll_mono P h _ _)) (ih₂ (SyncCtx.syncAll_mono P h _ _))

/-- `Synced` is the judgment at the context of maximal integrity. -/
theorem synced_iff_top (s : CStmt LL H K C) : Synced P s ↔ SyncJ P SyncCtx.top [s] :=
  ⟨fun ⟨_, hJ⟩ => hJ.mono P (SyncCtx.le_top _), fun h => ⟨_, h⟩⟩

/-- The Boolean check of the judgment over the parties of `U`, with the check `k` of the rest
of the stack as a continuation. -/
def syncChk (U : List (Party H K)) :
    CStmt LL H K C → (SyncCtx H K → Bool) → SyncCtx H K → Bool
  | .skip, k, Δ => k Δ
  | .letAt _ _ _ _ s, k, Δ => syncChk U s k Δ
  | .comm _ _ p q _ s, k, Δ => syncChk U s k (SyncCtx.sync P Δ p q)
  | .input _ _ h s, k, Δ => syncChk U s k (SyncCtx.reset P Δ (.host h))
  | .output _ h s, k, Δ =>
      SyncCtx.synchedB P U Δ (.host h) && syncChk U s k (SyncCtx.reset P Δ (.host h))
  | .relabel p _ _ kd _ s, k, Δ =>
      (!kd.outputting || SyncCtx.synchedB P U Δ p) && syncChk U s k (SyncCtx.reset P Δ p)
  | .ite p _ s₁ s₂ s, k, Δ =>
      syncChk U s₁ (syncChk U s k) (SyncCtx.syncAll P Δ p (selTargets p s₁ s₂)) &&
        syncChk U s₂ (syncChk U s k) (SyncCtx.syncAll P Δ p (selTargets p s₁ s₂))

/-- The Boolean check of `Synced`, at the context of maximal integrity. -/
def syncedB (U : List (Party H K)) (s : CStmt LL H K C) : Bool :=
  syncChk P U s (fun _ => true) SyncCtx.top

/-- When `U` contains every party and `k` decides the judgment on `ks`, `syncChk` decides the
judgment on `s :: ks`. -/
theorem syncChk_iff {U : List (Party H K)} (hU : ∀ p, p ∈ U) (s : CStmt LL H K C) :
    ∀ {ks : List (CStmt LL H K C)} {k : SyncCtx H K → Bool},
      (∀ Δ, k Δ = true ↔ SyncJ P Δ ks) →
      ∀ Δ, syncChk P U s k Δ = true ↔ SyncJ P Δ (s :: ks) := by
  induction s with
  | skip =>
    intro ks k hk Δ
    rw [syncChk, hk]
    exact ⟨.skip, fun h => by cases h; assumption⟩
  | letAt p x l e s ih =>
    intro ks k hk Δ
    rw [syncChk, ih hk]
    exact ⟨.internal, fun h => by cases h; assumption⟩
  | comm x l p q c s ih =>
    intro ks k hk Δ
    rw [syncChk, ih hk]
    exact ⟨.communicate, fun h => by cases h; assumption⟩
  | input x l h s ih =>
    intro ks k hk Δ
    rw [syncChk, ih hk]
    exact ⟨.input, fun h => by cases h; assumption⟩
  | output x h s ih =>
    intro ks k hk Δ
    rw [syncChk, Bool.and_eq_true, ih hk, SyncCtx.synchedB_iff P hU]
    exact ⟨fun h => .output h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | relabel p x l kd y s ih =>
    intro ks k hk Δ
    rw [syncChk, Bool.and_eq_true, ih hk]
    have hb : ((!kd.outputting || SyncCtx.synchedB P U Δ p) = true) ↔
        (kd.outputting = true → SyncCtx.Synched P Δ p) := by
      cases kd <;> simp [RelabelKind.outputting, SyncCtx.synchedB_iff P hU]
    rw [hb]
    exact ⟨fun h => .relabel h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro ks k hk Δ
    rw [syncChk, Bool.and_eq_true, ih₁ (ih hk), ih₂ (ih hk)]
    exact ⟨fun h => .ite h.1 h.2, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩

/-- The Boolean check decides `Synced` when `U` enumerates the parties. -/
theorem syncedB_iff {U : List (Party H K)} (hU : ∀ p, p ∈ U) (s : CStmt LL H K C) :
    syncedB P U s = true ↔ Synced P s := by
  rw [synced_iff_top, syncedB,
    syncChk_iff P hU s (ks := []) (fun Δ => ⟨fun _ => .nil Δ, fun _ => rfl⟩)]

end Judgment

/-! ### Traces and honest paths -/

/-- The actions of a run that synchronization concerns: an external action at a party
(outputting or not) and a communication, including a selection. -/
inductive SAct (H K : Type) where
  | ext (p : Party H K) (out : Bool)
  | comm (p q : Party H K)

/-- The parties that take part in an action. -/
def SAct.actors : SAct H K → List (Party H K)
  | .ext p _ => [p]
  | .comm p q => [p, q]

section Traces

variable [DecidableEq H] [DecidableEq K]

/-- The actions of a run of a stack of statements, in program order, for one choice of the
branch of each conditional. -/
inductive STrace : List (CStmt LL H K C) → List (SAct H K) → Prop
  | nil : STrace [] []
  | skip {ks : List (CStmt LL H K C)} {t : List (SAct H K)} :
      STrace ks t → STrace (.skip :: ks) t
  | letAt {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {p : Party H K} {x : Var}
      {l : Label H} {e : Expr LL} {s : CStmt LL H K C} :
      STrace (s :: ks) t → STrace (.letAt p x l e s :: ks) t
  | comm {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {x : Var} {l : Label H}
      {p q : Party H K} {c : C} {s : CStmt LL H K C} :
      STrace (s :: ks) t → STrace (.comm x l p q c s :: ks) (.comm p q :: t)
  | input {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {x : Var} {l : Label H} {h : H}
      {s : CStmt LL H K C} :
      STrace (s :: ks) t → STrace (.input x l h s :: ks) (.ext (.host h) false :: t)
  | output {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {x : Var} {h : H}
      {s : CStmt LL H K C} :
      STrace (s :: ks) t → STrace (.output x h s :: ks) (.ext (.host h) true :: t)
  | relabel {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {p : Party H K} {x : Var}
      {l : Label H} {k : RelabelKind} {y : Var} {s : CStmt LL H K C} :
      STrace (s :: ks) t → STrace (.relabel p x l k y s :: ks) (.ext p k.outputting :: t)
  | iteL {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {p : Party H K} {x : Var}
      {s₁ s₂ s : CStmt LL H K C} :
      STrace (s₁ :: s :: ks) t →
      STrace (.ite p x s₁ s₂ s :: ks) ((selTargets p s₁ s₂).map (SAct.comm p) ++ t)
  | iteR {ks : List (CStmt LL H K C)} {t : List (SAct H K)} {p : Party H K} {x : Var}
      {s₁ s₂ s : CStmt LL H K C} :
      STrace (s₂ :: s :: ks) t →
      STrace (.ite p x s₁ s₂ s :: ks) ((selTargets p s₁ s₂).map (SAct.comm p) ++ t)

end Traces

/-- An honest communication path in the trace `u` from the external action of `a` at
position `i` to the party `b`, whose messages are all at positions before `n`: the trivial
path at `a`, or a path to `p` extended by a communication from `p` to an honest `q`. -/
inductive SPath (hon : Party H K → Prop) (u : List (SAct H K)) (a : Party H K) (i : ℕ) :
    Party H K → ℕ → Prop
  | base (o : Bool) {n : ℕ} : hon a → u[i]? = some (.ext a o) → i ≤ n → SPath hon u a i a n
  | step {p q : Party H K} {k n : ℕ} : SPath hon u a i p k → u[k]? = some (.comm p q) →
      hon q → k < n → SPath hon u a i q n

namespace SPath

variable {hon : Party H K → Prop} {u : List (SAct H K)} {a : Party H K} {i : ℕ}

/-- The party at which an honest communication path ends is honest. -/
theorem hon_end {b : Party H K} {n : ℕ} (hp : SPath hon u a i b n) : hon b := by
  cases hp with
  | base _ ha _ _ => exact ha
  | step _ _ hq _ => exact hq

/-- An honest communication path remains a path under a larger bound on the message positions. -/
theorem mono {b : Party H K} {n n' : ℕ} (hp : SPath hon u a i b n) (hn : n ≤ n') :
    SPath hon u a i b n' := by
  cases hp with
  | base o ha hi hin => exact .base o ha hi (hin.trans hn)
  | step hp hk hq hkn => exact .step hp hk hq (lt_of_lt_of_le hkn hn)

/-- An honest communication path remains a path when the trace is extended. -/
theorem append {b : Party H K} {n : ℕ} (hp : SPath hon u a i b n) (v : List (SAct H K)) :
    SPath hon (u ++ v) a i b n := by
  induction hp with
  | base o ha hi hin =>
    refine .base o ha ?_ hin
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
    exact hi
  | step _ hk hq hkn ih =>
    refine .step ih ?_ hq hkn
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]
    exact hk

end SPath

/-- A position of `u ++ [x]` is a position of `u` or the last one. -/
theorem getElem?_append_singleton_eq {u : List (SAct H K)} {x y : SAct H K} {i : ℕ}
    (h : (u ++ [x])[i]? = some y) : u[i]? = some y ∨ (i = u.length ∧ x = y) := by
  rcases lt_trichotomy i u.length with hi | hi | hi
  · left
    rwa [List.getElem?_append_left hi] at h
  · right
    subst hi
    exact ⟨rfl, by simpa using h⟩
  · have : (u ++ [x])[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp [this] at h

/-- The honest parties under the corruption `S` of hosts: those whose label's integrity is not
compromised. -/
def Honest (P : PartyLabeling H K) (S : H → Prop) (p : Party H K) : Prop :=
  ¬ (P.label p).integ.compromised S

/-- The invariant of the soundness proof: whenever `Δ(a, b)` is not compromised, every
external action of `a` in `u` reaches `b` by an honest path. -/
def SyncInv (P : PartyLabeling H K) (S : H → Prop) (Δ : SyncCtx H K) (u : List (SAct H K)) :
    Prop :=
  ∀ a b i o, ¬ (Δ a b).compromised S → u[i]? = some (.ext a o) →
    SPath (Honest P S) u a i b u.length

/-- Every external action of an honest party in `u` reaches every later output of an honest
party by an honest path. -/
def OutOrdered (hon : Party H K → Prop) (u : List (SAct H K)) : Prop :=
  ∀ a b i j o, i < j → u[i]? = some (.ext a o) → u[j]? = some (.ext b true) → hon a → hon b →
    SPath hon u a i b j

section Soundness

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K) (S : H → Prop)

omit [DecidableEq H] [DecidableEq K] in
/-- The soundness invariant holds of every context for the empty trace. -/
theorem syncInv_nil (Δ : SyncCtx H K) : SyncInv P S Δ [] := by
  intro a b i o _ hi
  simp at hi

omit [DecidableEq H] [DecidableEq K] in
/-- The empty trace satisfies the output-ordering property. -/
theorem outOrdered_nil (hon : Party H K → Prop) : OutOrdered hon [] := by
  intro a b i j o _ hi
  simp at hi

/-- Extending the trace by a communication and the context by the corresponding `sync` preserves
the soundness invariant. -/
theorem syncInv_sync {Δ : SyncCtx H K} {u : List (SAct H K)} (hI : SyncInv P S Δ u)
    (p q : Party H K) : SyncInv P S (SyncCtx.sync P Δ p q) (u ++ [.comm p q]) := by
  intro a b i o hc hi
  have hi' : u[i]? = some (.ext a o) := by
    rcases getElem?_append_singleton_eq hi with h | ⟨_, h⟩
    · exact h
    · cases h
  have hlen : (u ++ [SAct.comm p q]).length = u.length + 1 := by simp
  rw [hlen]
  simp only [SyncCtx.sync] at hc
  split_ifs at hc with hb
  · subst hb
    simp only [PForm.compromised, not_and_or, not_or] at hc
    rcases hc with hc | ⟨hc, hq⟩
    · exact ((hI a b i o hc hi').append _).mono (by omega)
    · exact .step ((hI a p i o hc hi').append _) (by simp) hq (by omega)
  · exact ((hI a b i o hc hi').append _).mono (by omega)

omit [DecidableEq H] [DecidableEq K] in
/-- Appending a communication to a trace preserves the output-ordering property. -/
theorem outOrdered_comm {hon : Party H K → Prop} {u : List (SAct H K)} (hO : OutOrdered hon u)
    (p q : Party H K) : OutOrdered hon (u ++ [.comm p q]) := by
  intro a b i j o hij hi hj ha hb
  rcases getElem?_append_singleton_eq hj with hj' | ⟨_, h⟩
  · have hjl : j < u.length := (List.getElem?_eq_some_iff.1 hj').1
    have hi' : u[i]? = some (.ext a o) := by
      rwa [List.getElem?_append_left (by omega)] at hi
    exact (hO a b i j o hij hi' hj' ha hb).append _
  · cases h

/-- Extending the trace by an external action at `h` and resetting the context at `h` preserves
the soundness invariant. -/
theorem syncInv_reset {Δ : SyncCtx H K} {u : List (SAct H K)} (hI : SyncInv P S Δ u)
    (h : Party H K) (o : Bool) : SyncInv P S (SyncCtx.reset P Δ h) (u ++ [.ext h o]) := by
  intro a b i o' hc hi
  have hlen : (u ++ [SAct.ext h o]).length = u.length + 1 := by simp
  have hil : i < u.length + 1 := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simpa using this
  rw [hlen]
  simp only [SyncCtx.reset] at hc
  by_cases ha : a = h
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp only [ite_true] at hc
      exact .base o' hc hi (by omega)
    · simp [hb, PForm.compromised] at hc
  · rw [ite_eq_right ha] at hc
    rcases getElem?_append_singleton_eq hi with hi' | ⟨_, he⟩
    · exact ((hI a b i o' hc hi').append _).mono (by omega)
    · cases he
      exact absurd rfl ha

omit [DecidableEq H] [DecidableEq K] in
/-- Appending an external action preserves the output-ordering property, given the invariant and,
for an output, that the party is synchronized. -/
theorem outOrdered_ext {Δ : SyncCtx H K} {u : List (SAct H K)} (hO : OutOrdered (Honest P S) u)
    (hI : SyncInv P S Δ u) (h : Party H K) (o : Bool) (hs : o = true → SyncCtx.Synched P Δ h) :
    OutOrdered (Honest P S) (u ++ [.ext h o]) := by
  intro a b i j o' hij hi hj ha hb
  rcases getElem?_append_singleton_eq hj with hj' | ⟨hjl, he⟩
  · have hjl : j < u.length := (List.getElem?_eq_some_iff.1 hj').1
    have hi' : u[i]? = some (.ext a o') := by
      rwa [List.getElem?_append_left (by omega)] at hi
    exact (hO a b i j o' hij hi' hj' ha hb).append _
  · have hi' : u[i]? = some (.ext a o') := by
      rwa [List.getElem?_append_left (by omega)] at hi
    simp only [SAct.ext.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hc : ¬ (Δ a h).compromised S := by
      intro hc
      have h1 := hs rfl a S hc
      simp only [PForm.compromised] at h1
      rcases h1 with h1 | h1
      · exact ha h1
      · exact hb h1
    subst hjl
    exact (hI a h i o' hc hi').append _

/-- Extending the trace by the selections of a conditional and the context by `syncAll` preserves
the soundness invariant and the output-ordering property. -/
theorem syncInv_syncAll {Δ : SyncCtx H K} {u : List (SAct H K)} (hI : SyncInv P S Δ u)
    (hO : OutOrdered (Honest P S) u) (p : Party H K) (ts : List (Party H K)) :
    SyncInv P S (SyncCtx.syncAll P Δ p ts) (u ++ ts.map (SAct.comm p)) ∧
      OutOrdered (Honest P S) (u ++ ts.map (SAct.comm p)) := by
  induction ts generalizing Δ u with
  | nil => simpa using ⟨hI, hO⟩
  | cons t ts ih =>
    have := ih (syncInv_sync P S hI p t) (outOrdered_comm hO p t)
    simpa [SyncCtx.syncAll] using this

/-- Soundness of the judgment on traces: from an invariant prefix `u`, every trace of a
synchronized stack extends `u` to a trace whose outputs are ordered. -/
theorem SyncJ.outOrdered {Δ : SyncCtx H K} {ks : List (CStmt LL H K C)} (hJ : SyncJ P Δ ks) :
    ∀ {u t : List (SAct H K)}, STrace ks t → SyncInv P S Δ u →
      OutOrdered (Honest P S) u → OutOrdered (Honest P S) (u ++ t) := by
  induction hJ with
  | nil =>
    intro u t ht _ hO
    cases ht
    simpa using hO
  | skip _ ih =>
    intro u t ht hI hO
    cases ht with
    | skip ht => exact ih ht hI hO
  | internal _ ih =>
    intro u t ht hI hO
    cases ht with
    | letAt ht => exact ih ht hI hO
  | communicate _ ih =>
    intro u t ht hI hO
    cases ht with
    | comm ht =>
      simpa using ih ht (syncInv_sync P S hI _ _) (outOrdered_comm hO _ _)
  | input _ ih =>
    intro u t ht hI hO
    cases ht with
    | input ht =>
      simpa using ih ht (syncInv_reset P S hI _ _)
        (outOrdered_ext P S hO hI _ _ (fun h => by cases h))
  | output hs _ ih =>
    intro u t ht hI hO
    cases ht with
    | output ht =>
      simpa using ih ht (syncInv_reset P S hI _ _) (outOrdered_ext P S hO hI _ _ (fun _ => hs))
  | relabel hs _ ih =>
    intro u t ht hI hO
    cases ht with
    | relabel ht =>
      simpa using ih ht (syncInv_reset P S hI _ _) (outOrdered_ext P S hO hI _ _ hs)
  | @ite Δ ks p x s₁ s₂ s _ _ ih₁ ih₂ =>
    intro u t ht hI hO
    cases ht with
    | iteL ht =>
      have h := syncInv_syncAll P S hI hO p (selTargets p s₁ s₂)
      simpa using ih₁ ht h.1 h.2
    | iteR ht =>
      have h := syncInv_syncAll P S hI hO p (selTargets p s₁ s₂)
      simpa using ih₂ ht h.1 h.2

end Soundness

/-! ### Executions of the projected processes -/

/-- An execution of the projected processes on the trace `u`, as the sequence of the parts of
actions the parties perform: `(k, r)` is the part of party `r` in the action at position `k`
(for a communication, the send of its sender or the receive of its receiver). The constraints
are those of the projection: an honest party performs its parts in program order, and the
receive of a communication from an honest sender happens after the send. -/
structure ValidExec (hon : Party H K → Prop) (u : List (SAct H K)) (ex : List (ℕ × Party H K)) :
    Prop where
  /-- Program order at an honest party. -/
  prog : ∀ {τ k k' : ℕ} {r : Party H K} {act : SAct H K}, ex[τ]? = some (k, r) → hon r →
    k' < k → u[k']? = some act → r ∈ act.actors → ∃ τ' < τ, ex[τ']? = some (k', r)
  /-- A message of an honest sender is received after it is sent. -/
  recv : ∀ {τ k : ℕ} {p q : Party H K}, ex[τ]? = some (k, q) → u[k]? = some (.comm p q) →
    hon p → ∃ τ' < τ, ex[τ']? = some (k, p)

/-- An honest path orders the execution: once `b` performs a part at a position from `n` on,
the action of `a` at position `i` has happened. -/
theorem SPath.happensBefore {hon : Party H K → Prop} {u : List (SAct H K)}
    {ex : List (ℕ × Party H K)} (hex : ValidExec hon u ex) {a b : Party H K} {i n : ℕ}
    (hp : SPath hon u a i b n) :
    ∀ {τ m : ℕ}, ex[τ]? = some (m, b) → n ≤ m → ∃ τ' ≤ τ, ex[τ']? = some (i, a) := by
  induction hp with
  | base o ha hi hin =>
    intro τ m hτ hm
    rcases Nat.lt_or_ge i m with him | him
    · obtain ⟨τ', hτ', h'⟩ := hex.prog hτ ha him hi (by simp [SAct.actors])
      exact ⟨τ', hτ'.le, h'⟩
    · have : m = i := by omega
      subst this
      exact ⟨τ, le_rfl, hτ⟩
  | step hp hk hq hkn ih =>
    intro τ m hτ hm
    obtain ⟨τ₁, hτ₁, h₁⟩ := hex.prog hτ hq (by omega) hk (by simp [SAct.actors])
    obtain ⟨τ₂, hτ₂, h₂⟩ := hex.recv h₁ hk hp.hon_end
    obtain ⟨τ', hτ', h'⟩ := ih h₂ le_rfl
    exact ⟨τ', by omega, h'⟩

section Order

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)

/-- **External actions in program order.** In every execution of a trace of a synchronized
choreography that satisfies the constraints of the projection, under every attack `A`, an
output at a party whose label is trusted happens only after every external action at a
trusted party that precedes it in program order. -/
theorem synced_external_order (A : Attack H) {s : CStmt LL H K C} (hs : Synced P s)
    {t : List (SAct H K)} (ht : STrace [s] t) {ex : List (ℕ × Party H K)}
    (hex : ValidExec (fun p => ¬ Label.isUntrusted A (P.label p)) t ex)
    {a b : Party H K} {i j τ : ℕ} {o : Bool} (hij : i < j)
    (hi : t[i]? = some (.ext a o)) (hj : t[j]? = some (.ext b true))
    (ha : ¬ Label.isUntrusted A (P.label a)) (hb : ¬ Label.isUntrusted A (P.label b))
    (hτ : ex[τ]? = some (j, b)) : ∃ τ' < τ, ex[τ']? = some (i, a) := by
  obtain ⟨Δ, hJ⟩ := hs
  have hO := hJ.outOrdered P (· ∈ A.malicious) ht (syncInv_nil P _ Δ) (outOrdered_nil _)
  simp only [List.nil_append] at hO
  have hp := hO a b i j o hij hi hj ha hb
  obtain ⟨τ', hτ', h'⟩ := hp.happensBefore hex hτ le_rfl
  refine ⟨τ', lt_of_le_of_ne hτ' ?_, h'⟩
  rintro rfl
  rw [hτ] at h'
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  omega

end Order

/-! ### The synchronization pass -/

/-- The label of a synchronization message from `p` to `q`: public, with the integrity of
either end. -/
def syncLabel (P : PartyLabeling H K) (p q : Party H K) : Label H :=
  ⟨.bot, .or (P.label p).integ (P.label q).integ⟩

section Insert

variable [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)

/-- Messages to `h` from every party of `hs` other than `h`: the party at position `i` of
`hs` computes the constant `e₀` into the variable `z + i` and sends it to `h` over the channel
annotated `c`, at the label `syncLabel`. -/
def syncMsgs (z : Var) (e₀ : Expr LL) (c : Party H K → Party H K → C) (h : Party H K) :
    List (Party H K) → CStmt LL H K C → CStmt LL H K C
  | [], k => k
  | h' :: hs, k =>
      if h' = h then syncMsgs (z + 1) e₀ c h hs k
      else .letAt h' z (syncLabel P h' h) e₀
        (.comm z (syncLabel P h' h) h' h (c h' h) (syncMsgs (z + 1) e₀ c h hs k))

/-- The synchronization pass from the variable counter `z`: before every outputting action at
`h`, a message to `h` from every other party of `U`; each block of messages uses the
`U.length` variables from the current counter on, and the result carries the next counter. -/
def syncInsertN (U : List (Party H K)) (e₀ : Expr LL) (c : Party H K → Party H K → C) :
    CStmt LL H K C → Var → CStmt LL H K C × Var
  | .skip, z => (.skip, z)
  | .letAt p x l e s, z =>
      let r := syncInsertN U e₀ c s z
      (.letAt p x l e r.1, r.2)
  | .comm x l p q c' s, z =>
      let r := syncInsertN U e₀ c s z
      (.comm x l p q c' r.1, r.2)
  | .input x l h s, z =>
      let r := syncInsertN U e₀ c s z
      (.input x l h r.1, r.2)
  | .output x h s, z =>
      let r := syncInsertN U e₀ c s (z + U.length)
      (syncMsgs P z e₀ c (.host h) U (.output x h r.1), r.2)
  | .relabel p x l .declassify y s, z =>
      let r := syncInsertN U e₀ c s (z + U.length)
      (syncMsgs P z e₀ c p U (.relabel p x l .declassify y r.1), r.2)
  | .relabel p x l .endorse y s, z =>
      let r := syncInsertN U e₀ c s z
      (.relabel p x l .endorse y r.1, r.2)
  | .ite p x s₁ s₂ s, z =>
      let r₁ := syncInsertN U e₀ c s₁ z
      let r₂ := syncInsertN U e₀ c s₂ r₁.2
      let r := syncInsertN U e₀ c s r₂.2
      (.ite p x r₁.1 r₂.1 r.1, r.2)

/-- The synchronization pass: before every outputting action at `h`, a message to `h` from
every other party of `U`, each in a variable of its own counted from `z` (chosen above every
variable of the choreography). -/
def syncInsert (U : List (Party H K)) (z : Var) (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (s : CStmt LL H K C) : CStmt LL H K C :=
  (syncInsertN P U e₀ c s z).1

/-- Every party has a path to itself of at least its own integrity. -/
def SyncCtx.Diag (Δ : SyncCtx H K) : Prop := ∀ a, (P.label a).integ.le (Δ a a)

omit [DecidableEq H] [DecidableEq K] in
/-- The top context satisfies the diagonal condition. -/
theorem SyncCtx.diag_top : SyncCtx.Diag P SyncCtx.top := fun _ _ h => h.elim

/-- `reset` preserves the diagonal condition. -/
theorem SyncCtx.diag_reset {Δ : SyncCtx H K} (hD : SyncCtx.Diag P Δ) (h : Party H K) :
    SyncCtx.Diag P (SyncCtx.reset P Δ h) := by
  intro a
  simp only [SyncCtx.reset]
  split_ifs with h1
  · subst h1
    exact PForm.le_refl _
  · exact hD a

/-- `sync` preserves the diagonal condition. -/
theorem SyncCtx.diag_sync {Δ : SyncCtx H K} (hD : SyncCtx.Diag P Δ) (p q : Party H K) :
    SyncCtx.Diag P (SyncCtx.sync P Δ p q) := by
  intro a
  simp only [SyncCtx.sync]
  split_ifs with h1
  · subst h1
    intro S hS
    simp only [PForm.compromised] at hS
    exact hD a S hS.1
  · exact hD a

/-- `syncAll` preserves the diagonal condition. -/
theorem SyncCtx.diag_syncAll {Δ : SyncCtx H K} (hD : SyncCtx.Diag P Δ) (p : Party H K)
    (ts : List (Party H K)) : SyncCtx.Diag P (SyncCtx.syncAll P Δ p ts) := by
  induction ts generalizing Δ with
  | nil => exact hD
  | cons t ts ih => exact ih (SyncCtx.diag_sync P hD p t)

/-- On a context satisfying the diagonal condition, `sync` only raises the entries of the
context. -/
theorem SyncCtx.le_sync (Δ : SyncCtx H K) (p q : Party H K) :
    SyncCtx.LE Δ (SyncCtx.sync P Δ p q) := by
  intro a b S hS
  simp only [SyncCtx.sync] at hS
  split_ifs at hS with h1
  · subst h1
    simp only [PForm.compromised] at hS
    exact hS.1
  · exact hS

/-- After `sync p q`, the entry from `p` to `q` is at least the disjunction of the integrity of
`p` and of `q`. -/
theorem SyncCtx.sync_synched_entry {Δ : SyncCtx H K} (hD : SyncCtx.Diag P Δ) (p q : Party H K) :
    (PForm.or (P.label p).integ (P.label q).integ).le (SyncCtx.sync P Δ p q p q) := by
  intro S hS
  simp only [SyncCtx.sync, ite_true, PForm.compromised] at hS ⊢
  rcases hS with ⟨-, h | h⟩
  · exact Or.inl (hD p S h)
  · exact Or.inr h

/-- If the judgment holds on the continuation for every larger diagonal context in which the
senders are synchronized with `h`, it holds for the messages to `h` followed by the continuation. -/
theorem syncJ_syncMsgs (z : Var) (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (h : Party H K) (k : CStmt LL H K C) (ks : List (CStmt LL H K C)) (hs : List (Party H K)) :
    ∀ Δ, SyncCtx.Diag P Δ →
      (∀ Δ', SyncCtx.Diag P Δ' → SyncCtx.LE Δ Δ' →
        (∀ h' ∈ hs, h' ≠ h → (PForm.or (P.label h').integ (P.label h).integ).le (Δ' h' h)) →
        SyncJ P Δ' (k :: ks)) →
      SyncJ P Δ (syncMsgs P z e₀ c h hs k :: ks) := by
  induction hs generalizing z with
  | nil =>
    intro Δ hD hk
    exact hk Δ hD (SyncCtx.LE.refl Δ) (by simp)
  | cons h' hs ih =>
    intro Δ hD hk
    unfold syncMsgs
    split_ifs with he
    · refine ih (z + 1) Δ hD fun Δ' hD' hle hall => hk Δ' hD' hle fun h'' hm hne => ?_
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd he hne
      · exact hall h'' hm hne
    · refine .internal (.communicate (ih (z + 1) _ (SyncCtx.diag_sync P hD h' h) ?_))
      intro Δ' hD' hle hall
      refine hk Δ' hD' ((SyncCtx.le_sync P Δ h' h).trans hle) fun h'' hm hne => ?_
      rcases List.mem_cons.1 hm with rfl | hm
      · exact PForm.le_trans (SyncCtx.sync_synched_entry P hD h'' h) (hle h'' h)
      · exact hall h'' hm hne

omit [DecidableEq H] [DecidableEq K] in
/-- `Synched` at `h` holds in a context of at least the integrity of the parties' own on the
diagonal, whose rows outside `U` are quiet, and in which every other party of `U` has a
path to `h` of the integrity of the two ends. -/
theorem SyncCtx.synched_of_quiet {U : List (Party H K)} {Δ : SyncCtx H K} {h : Party H K}
    (hD : SyncCtx.Diag P Δ) (hQ : ∀ a ∉ U, SyncCtx.Quiet Δ a)
    (hall : ∀ h' ∈ U, h' ≠ h → (PForm.or (P.label h').integ (P.label h).integ).le (Δ h' h)) :
    SyncCtx.Synched P Δ h := by
  intro h'
  by_cases he : h' = h
  · subst he
    intro S hS
    exact Or.inl (hD _ S hS)
  · by_cases hm : h' ∈ U
    · exact hall h' hm he
    · exact fun S hS => absurd hS (hQ h' hm _ S)

/-- The synchronization pass yields the judgment at every context with the diagonal property
whose rows outside `U` are quiet, when `U` contains the parties of the choreography. -/
theorem syncJ_syncInsertN {U : List (Party H K)} (e₀ : Expr LL)
    (c : Party H K → Party H K → C) (s : CStmt LL H K C) :
    ∀ z : Var, (∀ p ∈ s.parties, p ∈ U) → ∀ ks : List (CStmt LL H K C),
      (∀ Δ, SyncCtx.Diag P Δ → (∀ a ∉ U, SyncCtx.Quiet Δ a) → SyncJ P Δ ks) →
      ∀ Δ, SyncCtx.Diag P Δ → (∀ a ∉ U, SyncCtx.Quiet Δ a) →
        SyncJ P Δ ((syncInsertN P U e₀ c s z).1 :: ks) := by
  induction s with
  | skip => intro _ _ ks hks Δ hD hQ; exact .skip (hks Δ hD hQ)
  | letAt p x l e s ih =>
    intro z hU ks hks Δ hD hQ
    exact .internal (ih z (fun r hr => hU r (by simp [CStmt.parties, hr])) ks hks Δ hD hQ)
  | comm x l p q c' s ih =>
    intro z hU ks hks Δ hD hQ
    exact .communicate (ih z (fun r hr => hU r (by simp [CStmt.parties, hr])) ks hks _
      (SyncCtx.diag_sync P hD p q) fun a ha => (hQ a ha).sync P p q)
  | input x l h s ih =>
    intro z hU ks hks Δ hD hQ
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    exact .input (ih z (fun r hr => hU r (by simp [CStmt.parties, hr])) ks hks _
      (SyncCtx.diag_reset P hD _) fun a ha => (hQ a ha).reset P (by grind))
  | output x h s ih =>
    intro z hU ks hks Δ hD hQ
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    refine syncJ_syncMsgs P z e₀ c (.host h) _ ks U Δ hD fun Δ' hD' hle hall => ?_
    have hQ' : ∀ a ∉ U, SyncCtx.Quiet Δ' a := fun a ha => (hQ a ha).mono hle
    exact .output (SyncCtx.synched_of_quiet P hD' hQ' hall)
      (ih _ (fun r hr => hU r (by simp [CStmt.parties, hr])) ks hks _
        (SyncCtx.diag_reset P hD' _) fun a ha => (hQ' a ha).reset P (by grind))
  | relabel p x l kd y s ih =>
    intro z hU ks hks Δ hD hQ
    have hp : p ∈ U := hU _ (by simp [CStmt.parties])
    have hs : ∀ r ∈ s.parties, r ∈ U := fun r hr => hU r (by simp [CStmt.parties, hr])
    cases kd with
    | declassify =>
      refine syncJ_syncMsgs P z e₀ c p _ ks U Δ hD fun Δ' hD' hle hall => ?_
      have hQ' : ∀ a ∉ U, SyncCtx.Quiet Δ' a := fun a ha => (hQ a ha).mono hle
      exact .relabel (fun _ => SyncCtx.synched_of_quiet P hD' hQ' hall)
        (ih _ hs ks hks _ (SyncCtx.diag_reset P hD' _) fun a ha =>
          (hQ' a ha).reset P (by grind))
    | endorse =>
      exact .relabel (by simp [RelabelKind.outputting])
        (ih z hs ks hks _ (SyncCtx.diag_reset P hD _) fun a ha => (hQ a ha).reset P (by grind))
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro z hU ks hks Δ hD hQ
    have hk := ih ((syncInsertN P U e₀ c s₂ (syncInsertN P U e₀ c s₁ z).2).2)
      (fun r hr => hU r (by simp [CStmt.parties, hr])) ks hks
    exact .ite
      (ih₁ z (fun r hr => hU r (by simp [CStmt.parties, hr])) _ hk _
        (SyncCtx.diag_syncAll P hD _ _) fun a ha => SyncCtx.Quiet.syncAll P _ _ (hQ a ha))
      (ih₂ _ (fun r hr => hU r (by simp [CStmt.parties, hr])) _ hk _
        (SyncCtx.diag_syncAll P hD _ _) fun a ha => SyncCtx.Quiet.syncAll P _ _ (hQ a ha))

/-- The synchronization pass produces synchronized choreographies, when `U` contains the
parties the choreography names. -/
theorem syncInsert_synced_of_parties {U : List (Party H K)} (z : Var) (e₀ : Expr LL)
    (c : Party H K → Party H K → C) (s : CStmt LL H K C) (hU : ∀ p ∈ s.parties, p ∈ U) :
    Synced P (syncInsert P U z e₀ c s) :=
  ⟨_, syncJ_syncInsertN P e₀ c s z hU [] (fun Δ _ _ => .nil Δ) _ (SyncCtx.diag_top P)
    fun a _ => SyncCtx.quiet_top a⟩

/-- The synchronization pass produces synchronized choreographies, when `U` enumerates the
parties. -/
theorem syncInsert_synced {U : List (Party H K)} (hU : ∀ p, p ∈ U) (z : Var) (e₀ : Expr LL)
    (c : Party H K → Party H K → C) (s : CStmt LL H K C) :
    Synced P (syncInsert P U z e₀ c s) :=
  syncInsert_synced_of_parties P z e₀ c s fun p _ => hU p

/-! ### The minimal synchronization pass -/

/-- The pointwise meet of two contexts: a pair is compromised when it is compromised in either. -/
def SyncCtx.meet (Δ₁ Δ₂ : SyncCtx H K) : SyncCtx H K := fun a b => .or (Δ₁ a b) (Δ₂ a b)

/-- The senders, among `hs` in order, of the messages to `h` that `Synched` at `h` needs, and
the context after them: a party other than `h` sends when its path to `h` in the current
context is below the integrity of the two ends. -/
def syncPick (h : Party H K) :
    List (Party H K) → SyncCtx H K → List (Party H K) × SyncCtx H K
  | [], Δ => ([], Δ)
  | h' :: hs, Δ =>
      if h' = h ∨ (PForm.or (P.label h').integ (P.label h).integ).le (Δ h' h) then
        syncPick h hs Δ
      else
        let r := syncPick h hs (SyncCtx.sync P Δ h' h)
        (h' :: r.1, r.2)

/-- The minimal synchronization pass from the context `Δ` and the variable counter `z`: before
every outputting action at `h`, a message to `h` from each party of `U` whose path to `h` in
the context of the judgment is not of the integrity of the two ends (`syncPick`). The
branches of a conditional start from the context before its selections, and its continuation
from the meet of the contexts at the ends of the branches. The result carries the context at
the end and the next counter. -/
def syncMinN (U : List (Party H K)) (e₀ : Expr LL) (c : Party H K → Party H K → C) :
    CStmt LL H K C → SyncCtx H K → Var → CStmt LL H K C × SyncCtx H K × Var
  | .skip, Δ, z => (.skip, Δ, z)
  | .letAt p x l e s, Δ, z =>
      let r := syncMinN U e₀ c s Δ z
      (.letAt p x l e r.1, r.2)
  | .comm x l p q c' s, Δ, z =>
      let r := syncMinN U e₀ c s (SyncCtx.sync P Δ p q) z
      (.comm x l p q c' r.1, r.2)
  | .input x l h s, Δ, z =>
      let r := syncMinN U e₀ c s (SyncCtx.reset P Δ (.host h)) z
      (.input x l h r.1, r.2)
  | .output x h s, Δ, z =>
      let m := syncPick P (.host h) U Δ
      let r := syncMinN U e₀ c s (SyncCtx.reset P m.2 (.host h)) (z + m.1.length)
      (syncMsgs P z e₀ c (.host h) m.1 (.output x h r.1), r.2)
  | .relabel p x l .declassify y s, Δ, z =>
      let m := syncPick P p U Δ
      let r := syncMinN U e₀ c s (SyncCtx.reset P m.2 p) (z + m.1.length)
      (syncMsgs P z e₀ c p m.1 (.relabel p x l .declassify y r.1), r.2)
  | .relabel p x l .endorse y s, Δ, z =>
      let r := syncMinN U e₀ c s (SyncCtx.reset P Δ p) z
      (.relabel p x l .endorse y r.1, r.2)
  | .ite p x s₁ s₂ s, Δ, z =>
      let r₁ := syncMinN U e₀ c s₁ Δ z
      let r₂ := syncMinN U e₀ c s₂ Δ r₁.2.2
      let r := syncMinN U e₀ c s (SyncCtx.meet r₁.2.1 r₂.2.1) r₂.2.2
      (.ite p x r₁.1 r₂.1 r.1, r.2)

/-- The minimal synchronization pass from the context of maximal integrity, with the
synchronization variables counted from `z` (chosen above every variable of the
choreography). -/
def syncMin (U : List (Party H K)) (z : Var) (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (s : CStmt LL H K C) : CStmt LL H K C :=
  (syncMinN P U e₀ c s SyncCtx.top z).1

omit [DecidableEq H] [DecidableEq K] in
/-- The meet is below its first argument. -/
theorem SyncCtx.meet_le_left (Δ₁ Δ₂ : SyncCtx H K) : SyncCtx.LE (SyncCtx.meet Δ₁ Δ₂) Δ₁ :=
  fun _ _ _ h => Or.inl h

omit [DecidableEq H] [DecidableEq K] in
/-- The meet is below its second argument. -/
theorem SyncCtx.meet_le_right (Δ₁ Δ₂ : SyncCtx H K) : SyncCtx.LE (SyncCtx.meet Δ₁ Δ₂) Δ₂ :=
  fun _ _ _ h => Or.inr h

omit [DecidableEq H] [DecidableEq K] in
/-- The meet of two contexts with the diagonal property has it. -/
theorem SyncCtx.diag_meet {Δ₁ Δ₂ : SyncCtx H K} (h₁ : SyncCtx.Diag P Δ₁)
    (h₂ : SyncCtx.Diag P Δ₂) : SyncCtx.Diag P (SyncCtx.meet Δ₁ Δ₂) := by
  intro a S hS
  rcases hS with hS | hS
  · exact h₁ a S hS
  · exact h₂ a S hS

omit [DecidableEq H] [DecidableEq K] in
/-- A row quiet in two contexts is quiet in their meet. -/
theorem SyncCtx.Quiet.meet {Δ₁ Δ₂ : SyncCtx H K} {a : Party H K} (h₁ : SyncCtx.Quiet Δ₁ a)
    (h₂ : SyncCtx.Quiet Δ₂ a) : SyncCtx.Quiet (SyncCtx.meet Δ₁ Δ₂) a := by
  intro b S hS
  rcases hS with hS | hS
  · exact h₁ b S hS
  · exact h₂ b S hS

/-- Selections raise the context. -/
theorem SyncCtx.le_syncAll (Δ : SyncCtx H K) (p : Party H K) (ts : List (Party H K)) :
    SyncCtx.LE Δ (SyncCtx.syncAll P Δ p ts) := by
  induction ts generalizing Δ with
  | nil => exact SyncCtx.LE.refl Δ
  | cons t ts ih => exact (SyncCtx.le_sync P Δ p t).trans (ih _)

/-- `syncPick` raises the context. -/
theorem syncPick_le (h : Party H K) (hs : List (Party H K)) :
    ∀ Δ, SyncCtx.LE Δ (syncPick P h hs Δ).2 := by
  induction hs with
  | nil => exact fun Δ => SyncCtx.LE.refl Δ
  | cons h' hs ih =>
    intro Δ
    unfold syncPick
    split_ifs
    · exact ih Δ
    · exact (SyncCtx.le_sync P Δ h' h).trans (ih _)

/-- `syncPick` keeps the diagonal property and quiet rows. -/
theorem syncPick_inv (h : Party H K) (hs : List (Party H K)) :
    ∀ Δ, SyncCtx.Diag P Δ → SyncCtx.Diag P (syncPick P h hs Δ).2 ∧
      ∀ a, SyncCtx.Quiet Δ a → SyncCtx.Quiet (syncPick P h hs Δ).2 a := by
  induction hs with
  | nil => exact fun Δ hD => ⟨hD, fun _ hq => hq⟩
  | cons h' hs ih =>
    intro Δ hD
    unfold syncPick
    split_ifs
    · exact ih Δ hD
    · obtain ⟨hD', hQ'⟩ := ih _ (SyncCtx.diag_sync P hD h' h)
      exact ⟨hD', fun a hq => hQ' a (hq.sync P h' h)⟩

/-- After `syncPick`, every party of `hs` other than `h` has a path to `h` of the integrity of
the two ends. -/
theorem syncPick_entry (h : Party H K) (hs : List (Party H K)) :
    ∀ Δ, SyncCtx.Diag P Δ → ∀ h' ∈ hs, h' ≠ h →
      (PForm.or (P.label h').integ (P.label h).integ).le ((syncPick P h hs Δ).2 h' h) := by
  induction hs with
  | nil => intro _ _ h' hm; cases hm
  | cons h₀ hs ih =>
    intro Δ hD h' hm hne
    unfold syncPick
    split_ifs with hc
    · rcases List.mem_cons.1 hm with rfl | hm
      · rcases hc with hc | hc
        · exact absurd hc hne
        · exact PForm.le_trans hc (syncPick_le P h hs Δ h' h)
      · exact ih Δ hD h' hm hne
    · rcases List.mem_cons.1 hm with rfl | hm
      · exact PForm.le_trans (SyncCtx.sync_synched_entry P hD h' h)
          (syncPick_le P h hs _ h' h)
      · exact ih _ (SyncCtx.diag_sync P hD h₀ h) h' hm hne

/-- The messages of `syncPick` yield the judgment at the context before them, from the
judgment of the continuation at the context after them. -/
theorem syncJ_syncMsgs_syncPick (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (h : Party H K) (k : CStmt LL H K C) (ks : List (CStmt LL H K C)) (hs : List (Party H K)) :
    ∀ z Δ, SyncJ P (syncPick P h hs Δ).2 (k :: ks) →
      SyncJ P Δ (syncMsgs P z e₀ c h (syncPick P h hs Δ).1 k :: ks) := by
  induction hs with
  | nil => intro z Δ hk; exact hk
  | cons h' hs ih =>
    intro z Δ hk
    unfold syncPick at hk ⊢
    split_ifs at hk ⊢ with hc
    · exact ih z Δ hk
    · have hne : h' ≠ h := fun he => hc (Or.inl he)
      simp only [syncMsgs, hne, ite_false]
      exact .internal (.communicate (ih (z + 1) _ hk))

/-- The minimal synchronization pass keeps the diagonal property and the quiet rows outside
`U`, when `U` contains the parties of the choreography. -/
theorem syncMinN_inv {U : List (Party H K)} (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (s : CStmt LL H K C) :
    ∀ Δ z, (∀ p ∈ s.parties, p ∈ U) → SyncCtx.Diag P Δ → (∀ a ∉ U, SyncCtx.Quiet Δ a) →
      SyncCtx.Diag P (syncMinN P U e₀ c s Δ z).2.1 ∧
        ∀ a ∉ U, SyncCtx.Quiet (syncMinN P U e₀ c s Δ z).2.1 a := by
  induction s with
  | skip => intro Δ z _ hD hQ; exact ⟨hD, hQ⟩
  | letAt p x l e s ih =>
    intro Δ z hU hD hQ
    exact ih Δ z (fun r hr => hU r (by simp [CStmt.parties, hr])) hD hQ
  | comm x l p q c' s ih =>
    intro Δ z hU hD hQ
    exact ih _ z (fun r hr => hU r (by simp [CStmt.parties, hr]))
      (SyncCtx.diag_sync P hD p q) fun a ha => (hQ a ha).sync P p q
  | input x l h s ih =>
    intro Δ z hU hD hQ
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    exact ih _ z (fun r hr => hU r (by simp [CStmt.parties, hr]))
      (SyncCtx.diag_reset P hD _) fun a ha => (hQ a ha).reset P (by grind)
  | output x h s ih =>
    intro Δ z hU hD hQ
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    obtain ⟨hD', hQ'⟩ := syncPick_inv P (.host h) U Δ hD
    exact ih _ _ (fun r hr => hU r (by simp [CStmt.parties, hr]))
      (SyncCtx.diag_reset P hD' _) fun a ha => (hQ' a (hQ a ha)).reset P (by grind)
  | relabel p x l kd y s ih =>
    intro Δ z hU hD hQ
    have hp : p ∈ U := hU _ (by simp [CStmt.parties])
    have hs : ∀ r ∈ s.parties, r ∈ U := fun r hr => hU r (by simp [CStmt.parties, hr])
    cases kd with
    | declassify =>
      obtain ⟨hD', hQ'⟩ := syncPick_inv P p U Δ hD
      exact ih _ _ hs (SyncCtx.diag_reset P hD' _) fun a ha =>
        (hQ' a (hQ a ha)).reset P (by grind)
    | endorse =>
      exact ih _ z hs (SyncCtx.diag_reset P hD _) fun a ha => (hQ a ha).reset P (by grind)
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro Δ z hU hD hQ
    obtain ⟨hD₁, hQ₁⟩ := ih₁ Δ z (fun r hr => hU r (by simp [CStmt.parties, hr])) hD hQ
    obtain ⟨hD₂, hQ₂⟩ := ih₂ Δ (syncMinN P U e₀ c s₁ Δ z).2.2
      (fun r hr => hU r (by simp [CStmt.parties, hr])) hD hQ
    exact ih _ _ (fun r hr => hU r (by simp [CStmt.parties, hr]))
      (SyncCtx.diag_meet P hD₁ hD₂) fun a ha => (hQ₁ a ha).meet (hQ₂ a ha)

/-- The minimal synchronization pass yields the judgment at every context with the diagonal
property whose rows outside `U` are quiet, from the judgment of the continuation at the context
at its end, when `U` contains the parties of the choreography. -/
theorem syncJ_syncMinN {U : List (Party H K)} (e₀ : Expr LL) (c : Party H K → Party H K → C)
    (s : CStmt LL H K C) :
    ∀ Δ z, (∀ p ∈ s.parties, p ∈ U) → SyncCtx.Diag P Δ → (∀ a ∉ U, SyncCtx.Quiet Δ a) →
      ∀ ks : List (CStmt LL H K C), SyncJ P (syncMinN P U e₀ c s Δ z).2.1 ks →
        SyncJ P Δ ((syncMinN P U e₀ c s Δ z).1 :: ks) := by
  induction s with
  | skip => intro Δ z _ _ _ ks hks; exact .skip hks
  | letAt p x l e s ih =>
    intro Δ z hU hD hQ ks hks
    exact .internal (ih Δ z (fun r hr => hU r (by simp [CStmt.parties, hr])) hD hQ ks hks)
  | comm x l p q c' s ih =>
    intro Δ z hU hD hQ ks hks
    exact .communicate (ih _ z (fun r hr => hU r (by simp [CStmt.parties, hr]))
      (SyncCtx.diag_sync P hD p q) (fun a ha => (hQ a ha).sync P p q) ks hks)
  | input x l h s ih =>
    intro Δ z hU hD hQ ks hks
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    exact .input (ih _ z (fun r hr => hU r (by simp [CStmt.parties, hr]))
      (SyncCtx.diag_reset P hD _) (fun a ha => (hQ a ha).reset P (by grind)) ks hks)
  | output x h s ih =>
    intro Δ z hU hD hQ ks hks
    have hh : Party.host h ∈ U := hU _ (by simp [CStmt.parties])
    obtain ⟨hD', hQ'⟩ := syncPick_inv P (.host h) U Δ hD
    have hQ'' : ∀ a ∉ U, SyncCtx.Quiet (syncPick P (.host h) U Δ).2 a :=
      fun a ha => hQ' a (hQ a ha)
    refine syncJ_syncMsgs_syncPick P e₀ c (.host h) _ ks U z Δ ?_
    exact .output (SyncCtx.synched_of_quiet P hD' hQ'' (syncPick_entry P _ U Δ hD))
      (ih _ _ (fun r hr => hU r (by simp [CStmt.parties, hr]))
        (SyncCtx.diag_reset P hD' _) (fun a ha => (hQ'' a ha).reset P (by grind)) ks hks)
  | relabel p x l kd y s ih =>
    intro Δ z hU hD hQ ks hks
    have hp : p ∈ U := hU _ (by simp [CStmt.parties])
    have hs : ∀ r ∈ s.parties, r ∈ U := fun r hr => hU r (by simp [CStmt.parties, hr])
    cases kd with
    | declassify =>
      obtain ⟨hD', hQ'⟩ := syncPick_inv P p U Δ hD
      have hQ'' : ∀ a ∉ U, SyncCtx.Quiet (syncPick P p U Δ).2 a :=
        fun a ha => hQ' a (hQ a ha)
      refine syncJ_syncMsgs_syncPick P e₀ c p _ ks U z Δ ?_
      exact .relabel (fun _ => SyncCtx.synched_of_quiet P hD' hQ'' (syncPick_entry P _ U Δ hD))
        (ih _ _ hs (SyncCtx.diag_reset P hD' _) (fun a ha => (hQ'' a ha).reset P (by grind))
          ks hks)
    | endorse =>
      exact .relabel (by simp [RelabelKind.outputting])
        (ih _ z hs (SyncCtx.diag_reset P hD _) (fun a ha => (hQ a ha).reset P (by grind))
          ks hks)
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro Δ z hU hD hQ ks hks
    have hU₁ : ∀ r ∈ s₁.parties, r ∈ U := fun r hr => hU r (by simp [CStmt.parties, hr])
    have hU₂ : ∀ r ∈ s₂.parties, r ∈ U := fun r hr => hU r (by simp [CStmt.parties, hr])
    have hUs : ∀ r ∈ s.parties, r ∈ U := fun r hr => hU r (by simp [CStmt.parties, hr])
    obtain ⟨hD₁, hQ₁⟩ := syncMinN_inv P e₀ c s₁ Δ z hU₁ hD hQ
    obtain ⟨hD₂, hQ₂⟩ := syncMinN_inv P e₀ c s₂ Δ (syncMinN P U e₀ c s₁ Δ z).2.2 hU₂ hD hQ
    have hk := ih _ (syncMinN P U e₀ c s₂ Δ (syncMinN P U e₀ c s₁ Δ z).2.2).2.2 hUs
      (SyncCtx.diag_meet P hD₁ hD₂) (fun a ha => (hQ₁ a ha).meet (hQ₂ a ha)) ks hks
    exact .ite
      ((ih₁ Δ z hU₁ hD hQ _ (hk.mono P (SyncCtx.meet_le_left _ _))).mono P
        (SyncCtx.le_syncAll P Δ p _))
      ((ih₂ Δ _ hU₂ hD hQ _ (hk.mono P (SyncCtx.meet_le_right _ _))).mono P
        (SyncCtx.le_syncAll P Δ p _))

/-- The minimal synchronization pass produces synchronized choreographies, when `U` contains
the parties the choreography names. -/
theorem syncMin_synced {U : List (Party H K)} (z : Var) (e₀ : Expr LL)
    (c : Party H K → Party H K → C) (s : CStmt LL H K C) (hU : ∀ p ∈ s.parties, p ∈ U) :
    Synced P (syncMin P U z e₀ c s) :=
  ⟨_, syncJ_syncMinN P e₀ c s _ z hU (SyncCtx.diag_top P) (fun a _ => SyncCtx.quiet_top a) []
    (.nil _)⟩

end Insert

end CatCrypt.SecureSynthesis

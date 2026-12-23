/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProg

/-!
# Fiat–Shamir signers in the QROM: the `chall₂`/`chall₃` attempts of a protocol signer

The signers `attProgA` and `attProgB` of a protocol signing round, their bridges to the
programming signer of `SignProg`, and the sparsity of the fibres of the entries they program
(the hop that replaces the programmed answers by deferred attempts).

## Main definitions

* `attProgA`, `sigA` — the signer with the first entry programmed and the next by a deferred
  attempt
* `attProgB`, `sigB` — the signer with two entries programmed and the later ones by a list
  attempt over the counters

## Main results

* `searchProgSys_sigD_eq_sigA` — the system of `sigD` equals the system of `sigA`
* `searchProgSys_sigA_eq_sigB` — the system of `sigA` equals the system of `sigB` when the
  counter points do not depend on the counter values
* `attProgA_sparse`, `attProgB_sparse` — the sparsity of the attempts
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)
open CatCrypt.Quantum.QROM.SignChall1

noncomputable section

namespace CatCrypt.Quantum.QROM.SignProg
/-! ## Reads of the last entries as one obtain step -/

section Fill

variable {m n : ℕ} (G : Protocol)

/-- The values `v` with the last `j` entries replaced by the decoded values `vs`, in the order in
which `readsS` reads them. -/
def fillC (eY : G.Ch ≃ Fin n) : (j : ℕ) → (Fin G.μ → G.Ch) → (Fin j → Fin n) → Fin G.μ → G.Ch
  | 0, v, _ => v
  | j + 1, v, vs =>
    if h : G.μ - (j + 1) < G.μ then
      fillC eY j (Function.update v ⟨G.μ - (j + 1), h⟩ (eY.symm (vs 0))) (Fin.tail vs)
    else v

variable [NeZero n]

/-- **The reads of the last entries are one obtain step at a family** when the points of these
entries do not depend on the values read among them. -/
theorem exec_readsS_ret {d : ℕ} {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit) (μ : G.Msg)
    (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (g : (Fin G.μ → G.Ch) → α)
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    {β : Type} (ω : β) (j : ℕ) (hj : j ≤ G.μ) (v : Fin G.μ → G.Ch) (pts : Fin j → Fin m)
    (hpts : ∀ (v' : Fin G.μ → G.Ch) (t : Fin j),
      (∀ i : Fin G.μ, i.val < G.μ - j → v' i = v i) →
      eX (G.key x w' μ r v' ⟨G.μ - j + t, by omega⟩) = pts t) :
    (readsS G x w' μ r eX eY (fun v => .ret (g v)) j v).exec att srch obt =
      (obtAll (readAt d) ω j pts).bind fun vs => SubInstrument.pure (g (fillC G eY j v vs)) := by
  induction j generalizing v with
  | zero => simp [readsS, obtAll, fillC, SearchProg.exec]
  | succ j ih =>
    have h : G.μ - (j + 1) < G.μ := by omega
    simp only [readsS, fillC, h, ↓reduceDIte, SearchProg.exec, obtAll, readAt,
      SubInstrument.bind_assoc, SubInstrument.pure_bind]
    have h0 : eX (G.key x w' μ r v ⟨G.μ - (j + 1), h⟩) = pts 0 :=
      hpts v 0 (fun _ _ => rfl)
    rw [h0]
    congr 1
    funext c
    simp only [Fin.cons_zero, Fin.tail_cons]
    refine ih (by omega) _ (Fin.tail pts) fun v' t hv' => ?_
    have key := hpts v' t.succ fun i hi => by
      rw [hv' i (by omega), Function.update_of_ne]
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    exact Eq.trans (congrArg (fun i => eX (G.key x w' μ r v' i)) (Fin.ext (by simp; omega))) key

/-- The run of the reads of the last entries followed by a return does not depend on the coin
type, the attempts, the searches and the obtain steps. -/
theorem exec_readsS_ret_irrel {d : ℕ} {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (x : G.Stmt)
    (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (g : (Fin G.μ → G.Ch) → α)
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (att' : (μ : Ω' → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω' → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω' × Fin n))
    (srch' : (μ : Ω' → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω' → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω' × Option (ℕ × Fin n)))
    (obt' : Fin m → Ω' →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω' × Fin n))
    (j : ℕ) (v : Fin G.μ → G.Ch) :
    (readsS G x w' μ r eX eY (fun v => .ret (g v)) j v).exec att srch obt =
      (readsS G x w' μ r eX eY (fun v => .ret (g v)) j v).exec att' srch' obt' := by
  induction j generalizing v with
  | zero => simp [readsS, SearchProg.exec]
  | succ j ih =>
    simp only [readsS]
    split_ifs <;> simp [SearchProg.exec, ih]

end Fill

/-! ## The attempts of the two steps -/

section Attempts

variable {m n c a T : ℕ} (G : Protocol) [NeZero n] [NeZero G.μ]

/-- The attempt of the first step: draw the coins and the value `ω.2` of `chall₁`, read the entries
before `chall₁`, write `ω.2` at the point of `chall₁`, obtain the entry of `chall₂` by a deferred
attempt and read the last `b` entries. -/
def attProgA (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (μ : G.Msg)
    (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β) :
    SearchProg m n (G.Rand × Fin n) β :=
  .read (eX (G.key x w' μ r₀ (vals₀ G) 0)) fun y₀ =>
    .attemptD (cardLaw (G.Rand × Fin n)) (cardLaw_sum _)
      (fun ω => rwEntries G x w' μ ω.1 eX eY (1 + b + 1)
        (fun v => .write (eX (G.key x w' μ ω.1 v ⟨G.μ - (1 + b + 1), by omega⟩)) ω.2
          (.ret (encV G eY v)))
        (G.μ - 1 - (1 + b + 1)) (Function.update (vals₀ G) 0 (eY.symm y₀)))
      (fun ω c => eX (G.key x w' μ ω.1 (Function.update ((encV G eY).symm c)
        ⟨G.μ - (1 + b + 1), by omega⟩ (eY.symm ω.2)) ⟨G.μ - (b + 1), by omega⟩))
      fun ω c y => readsS G x w' μ ω.1 eX eY (fun v => .ret (f (G.sign x w' μ ω.1 v))) b
        (Function.update (Function.update ((encV G eY).symm c) ⟨G.μ - (1 + b + 1), by omega⟩
          (eY.symm ω.2)) ⟨G.μ - (b + 1), by omega⟩ (eY.symm y))

/-- The signer of the first step, with the attempts `attProgA`. -/
def sigA (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : 1 + b + 1 < G.μ)
    (r₀ : G.Rand) (s : SignerState c a) (y : Fin c) :
    SearchProg m n (G.Rand × Fin n) (SignerState c a × Fin a) :=
  signerRound eQ eA (fun μ f => attProgA G x w' eX eY μ b hb r₀ f) .ret none s y

/-- The values of an attempt of the second step: the decoded values `c` with `ω.1.2` at
`chall₁` and `ω.2` at `chall₂`. -/
def baseB (eY : G.Ch ≃ Fin n) (b : ℕ) (hb : 1 + b + 1 < G.μ) (ω : (G.Rand × Fin n) × Fin n)
    (c : Fin (n ^ G.μ)) : Fin G.μ → G.Ch :=
  Function.update (Function.update ((encV G eY).symm c) ⟨G.μ - (1 + b + 1), by omega⟩
    (eY.symm ω.1.2)) ⟨G.μ - (b + 1), by omega⟩ (eY.symm ω.2)

/-- The attempt of the second step: draw the coins and the values `ω.1.2` of `chall₁` and
`ω.2` of `chall₂`, read the entries before `chall₁`, write both values, obtain the last `b`
entries by one deferred attempt at their points and return `f` of the answer. -/
def attProgB (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (μ : G.Msg)
    (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β) :
    SearchProg m n ((G.Rand × Fin n) × Fin n) β :=
  .read (eX (G.key x w' μ r₀ (vals₀ G) 0)) fun y₀ =>
    .attemptL (cardLaw ((G.Rand × Fin n) × Fin n)) (cardLaw_sum _)
      (fun ω => rwEntries G x w' μ ω.1.1 eX eY (1 + b + 1)
        (fun v => .write (eX (G.key x w' μ ω.1.1 v ⟨G.μ - (1 + b + 1), by omega⟩)) ω.1.2
          (.write (eX (G.key x w' μ ω.1.1 (Function.update v ⟨G.μ - (1 + b + 1), by omega⟩
            (eY.symm ω.1.2)) ⟨G.μ - (b + 1), by omega⟩)) ω.2 (.ret (encV G eY v))))
        (G.μ - 1 - (1 + b + 1)) (Function.update (vals₀ G) 0 (eY.symm y₀)))
      b (fun ω c t => eX (G.key x w' μ ω.1.1 (baseB G eY b hb ω c) ⟨G.μ - b + t, by omega⟩))
      fun ω c vs => .ret (f (G.sign x w' μ ω.1.1 (fillC G eY b (baseB G eY b hb ω c) vs)))

/-- The signer of the second step, with the attempts `attProgB`. -/
def sigB (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : 1 + b + 1 < G.μ)
    (r₀ : G.Rand) (s : SignerState c a) (y : Fin c) :
    SearchProg m n ((G.Rand × Fin n) × Fin n) (SignerState c a × Fin a) :=
  signerRound eQ eA (fun μ f => attProgB G x w' eX eY μ b hb r₀ f) .ret none s y

end Attempts

/-! ## The bridges -/

section Bridges

variable {m n c a T : ℕ} (G : Protocol) [NeZero n] [NeZero G.μ]

/-- The programming run of `attProgD` is the reading run of `attProgA`. -/
theorem exec_attProgD_attProgA (d : ℕ) (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) :
    (attProgD G x w' eX eY μ (1 + b) hb r₀ f).exec (progAtt d) (grindProg d) (progAt d) =
      (attProgA G x w' eX eY μ b hb r₀ f).exec (signAtt d) (grindSign d) (readAt d) := by
  have hE : ∀ (r : G.Rand) (v : Fin G.μ → G.Ch),
      SearchProg.exec (progAtt d) (grindProg d) (progAt d)
        (SignProg.toSearch (entriesS G x w' μ r eX eY
          (fun v => SignProg.ret (f (G.sign x w' μ r v))) (1 + b) v)) =
      (frameLeft (readOp (eX (G.key x w' μ r v ⟨G.μ - (b + 1), by omega⟩))) (Fin d)).bind
        fun c => (readsS G x w' μ r eX eY
          (fun v => SearchProg.ret (Ω := G.Rand) (f (G.sign x w' μ r v))) b
          (Function.update v ⟨G.μ - (b + 1), by omega⟩ (eY.symm (truncEntry n c)))).exec
            (signAtt d) (grindSign d) (readAt d) := by
    intro r v
    rw [show 1 + b = b + 1 by omega]
    have h : G.μ - (b + 1) < G.μ := by omega
    simp only [entriesS, h, ↓reduceDIte, SignProg.toSearch, SearchProg.exec]
    congr 1
    funext c
    exact exec_entriesS_readsS G x w' μ r eX eY _ _ _ _ _ _ _ _
      (fun v => by simp [SignProg.toSearch, SearchProg.exec]) b _
  unfold attProgA attProgD
  simp only [SearchProg.exec, defAtt, SubInstrument.bind_assoc, SubInstrument.pure_bind, hE]
  congr 1
  funext c
  rw [sampleLaw_cardLaw_prod_bind]
  congr 1
  funext r
  simp only [exec_rwEntries, cardLaw_fin, progAt, readAt, RWProg.exec, SubInstrument.bind_assoc,
    SubInstrument.pure_bind, Equiv.apply_symm_apply]
  rw [sampleLaw_bind_comm]
  refine congrArg (SubInstrument.bind _) (funext fun a => ?_)
  refine congrArg (SubInstrument.bind _) (funext fun a₁ => ?_)
  refine congrArg (SubInstrument.bind _) (funext fun _ => ?_)
  refine congrArg (SubInstrument.bind _) (funext fun _ => ?_)
  exact exec_readsS_ret_irrel G x w' μ r eX eY _ _ _ _ _ _ _ b _

/-- **Bridge of the first step**: the programming challenger of `sigD` is the reading challenger
of `sigA`. -/
theorem searchProgSys_sigD_eq_sigA {w : ℕ} (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ)
    (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) (s₀ : SignerState c a) :
    searchProgSys (w := w) s₀ (sigD G x w' eX eY eQ eA (1 + b) hb r₀) =
      searchSignSys (w := w) s₀ (sigA G x w' eX eY eQ eA b hb r₀) := by
  simp only [searchProgSys, searchSignSys]
  congr 1
  funext s e
  cases e with
  | query => rfl
  | round y =>
    simp only [searchSignerStep]
    congr 1
    unfold sigD sigA signerRound
    split
    · rfl
    · split
      · rfl
      · exact exec_attProgD_attProgA G _ x w' eX eY _ b hb r₀ _

/-- The programming run of `attProgA` is the reading run of `attProgB` when the points of the last
`b` entries do not depend on the values among them. -/
theorem exec_attProgA_attProgB (d : ℕ) (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand)
    (hcausal : ∀ r (v v' : Fin G.μ → G.Ch) (t : Fin b),
      (∀ i : Fin G.μ, i.val < G.μ - b → v' i = v i) →
        G.key x w' μ r v' ⟨G.μ - b + t, by omega⟩ =
          G.key x w' μ r v ⟨G.μ - b + t, by omega⟩)
    {β : Type} (f : Option G.Sig → β) :
    (attProgA G x w' eX eY μ b hb r₀ f).exec (progAtt d) (grindProg d) (progAt d) =
      (attProgB G x w' eX eY μ b hb r₀ f).exec (signAtt d) (grindSign d) (readAt d) := by
  unfold attProgA attProgB
  simp only [SearchProg.exec, defAtt, defAttL, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  congr 1
  funext c
  simp only [sampleLaw_cardLaw_prod_bind, exec_rwEntries, cardLaw_fin, progAt, RWProg.exec,
    SubInstrument.bind_assoc, SubInstrument.pure_bind, Equiv.apply_symm_apply]
  congr 1
  funext r
  congr 1
  funext v₁
  simp only [sampleLaw_bind_comm]
  refine congrArg (SubInstrument.bind _) (funext fun a => ?_)
  refine congrArg (SubInstrument.bind _) (funext fun _ => ?_)
  refine congrArg (SubInstrument.bind _) (funext fun y => ?_)
  refine congrArg (SubInstrument.bind _) (funext fun _ => ?_)
  exact exec_readsS_ret G x w' μ r eX eY _ _ _ _ ((r, v₁), y) b (by omega) _ _
    (fun v' t hv' => congrArg eX (hcausal r _ v' t hv'))

/-- **Bridge of the second step**: the programming challenger of `sigA` is the reading challenger
of `sigB`. -/
theorem searchProgSys_sigA_eq_sigB {w : ℕ} (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ)
    (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand)
    (hcausal : ∀ μ r (v v' : Fin G.μ → G.Ch) (t : Fin b),
      (∀ i : Fin G.μ, i.val < G.μ - b → v' i = v i) →
        G.key x w' μ r v' ⟨G.μ - b + t, by omega⟩ =
          G.key x w' μ r v ⟨G.μ - b + t, by omega⟩)
    (s₀ : SignerState c a) :
    searchProgSys (w := w) s₀ (sigA G x w' eX eY eQ eA b hb r₀) =
      searchSignSys (w := w) s₀ (sigB G x w' eX eY eQ eA b hb r₀) := by
  simp only [searchProgSys, searchSignSys]
  congr 1
  funext s e
  cases e with
  | query => rfl
  | round y =>
    simp only [searchSignerStep]
    congr 1
    unfold sigA sigB signerRound
    split
    · rfl
    · split
      · rfl
      · exact exec_attProgA_attProgB G _ x w' eX eY _ b hb r₀ (hcausal _) _

end Bridges

/-! ## Operations, counts and sparsity of the attempts -/

section Counts

variable {m n : ℕ} (G : Protocol)

/-- The reads of `rwEntries` add at most one operation per entry left to those of the
continuation. -/
theorem rwEntries_ops_le (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {β : Type} (b : ℕ) (k : (Fin G.μ → G.Ch) → RWProg m n β) (o : ℕ)
    (hk : ∀ v, (k v).ops ≤ o) : ∀ j v, (rwEntries G x w' μ r eX eY b k j v).ops ≤ j + o := by
  intro j
  induction j with
  | zero => simpa [rwEntries, rwKey] using hk
  | succ j ih =>
    intro v
    simp only [rwEntries, rwKey]
    split_ifs
    · refine (Nat.succ_le_succ (Finset.sup_le fun _ _ => ih _)).trans ?_
      omega
    · grind

/-- The reads of `rwEntries` avoid a set that contains no point of an entry before the last `b`
when the continuation avoids it. -/
theorem rwEntries_avoids (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {β : Type} (F : Finset (Fin m)) (b : ℕ) (hb : b < G.μ)
    (k : (Fin G.μ → G.Ch) → RWProg m n β)
    (hF : ∀ v (i : Fin G.μ), i.val < G.μ - b → eX (G.key x w' μ r v i) ∉ F)
    (hk : ∀ v, (k v).Avoids F) : ∀ j v, (rwEntries G x w' μ r eX eY b k j v).Avoids F := by
  intro j
  induction j with
  | zero => simpa [rwEntries, rwKey] using hk
  | succ j ih =>
    intro v
    simp only [rwEntries, rwKey]
    split_ifs
    · refine ⟨hF _ _ ?_, fun _ => ih _⟩
      simp only
      omega
    · exact hk v

/-- The reads of the last entries followed by a return make at most one operation per entry. -/
theorem readsS_ret_ops_le {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit) (μ : G.Msg)
    (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (g : (Fin G.μ → G.Ch) → α) :
    ∀ j v, (readsS (Ω := Ω) G x w' μ r eX eY (fun v => .ret (g v)) j v).ops ≤ j := by
  intro j
  induction j with
  | zero => simp [readsS, SearchProg.ops]
  | succ j ih =>
    intro v
    simp only [readsS]
    split_ifs
    · exact Nat.succ_le_succ (Finset.sup_le fun _ _ => ih _)
    · simp [SearchProg.ops]

/-- The reads of the last entries followed by a return make no attempt, no search and no
deferred attempt. -/
theorem readsS_ret_counts {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit) (μ : G.Msg)
    (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (g : (Fin G.μ → G.Ch) → α) (j : ℕ) (v : Fin G.μ → G.Ch) :
    (readsS (Ω := Ω) G x w' μ r eX eY (fun v => .ret (g v)) j v).attCount = 0 ∧
      (readsS (Ω := Ω) G x w' μ r eX eY (fun v => .ret (g v)) j v).searchCount = 0 ∧
      (readsS (Ω := Ω) G x w' μ r eX eY (fun v => .ret (g v)) j v).defCount = 0 := by
  induction j generalizing v with
  | zero => simp [readsS, SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount]
  | succ j ih =>
    simp only [readsS]
    split_ifs
    · simp [SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount, ih]
    · simp [SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount]

/-- The reads of the last entries followed by a return are sparse. -/
theorem readsS_ret_sparse {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit) (μ : G.Msg)
    (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (g : (Fin G.μ → G.Ch) → α) (εa εs εd : ℝ≥0) (j : ℕ) (v : Fin G.μ → G.Ch) :
    (readsS (Ω := Ω) G x w' μ r eX eY (fun v => .ret (g v)) j v).Sparse εa εs εd := by
  induction j generalizing v with
  | zero => simp [readsS, SearchProg.Sparse]
  | succ j ih =>
    simp only [readsS]
    split_ifs
    · simp [SearchProg.Sparse, ih]
    · simp [SearchProg.Sparse]

/-- The reads of the last entries followed by a return of `g` return only values of `g`. -/
theorem readsS_ret_yields {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit) (μ : G.Msg)
    (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (g : (Fin G.μ → G.Ch) → α) (j : ℕ) (v : Fin G.μ → G.Ch) (o : α)
    (h : (readsS (Ω := Ω) G x w' μ r eX eY (fun v => .ret (g v)) j v).Yields o) :
    ∃ v', o = g v' := by
  induction j generalizing v with
  | zero => exact ⟨v, h⟩
  | succ j ih =>
    simp only [readsS] at h
    split_ifs at h
    · grind [SearchProg.Yields]
    · exact ⟨v, h⟩

variable [NeZero n] [NeZero G.μ]

/-- The attempt `attProgA` makes at most `G.μ` operations. -/
theorem attProgA_ops_le (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) : (attProgA G x w' eX eY μ b hb r₀ f).ops ≤ G.μ := by
  simp only [attProgA, SearchProg.ops]
  refine Nat.add_le_of_le_sub (by omega) (Finset.sup_le fun y₀ _ => ?_)
  refine Nat.add_le_of_le_sub (by omega) ((Nat.add_le_add
    (Finset.sup_le (a := G.μ - 1 - (1 + b + 1) + 1) fun ω _ => ?_)
    (Finset.sup_le (a := b) fun p _ => ?_)).trans ?_)
  · exact rwEntries_ops_le G x w' μ ω.1 eX eY _ _ 1 (fun _ => by simp [RWProg.ops]) _ _
  · exact readsS_ret_ops_le G x w' μ p.1.1 eX eY _ b _
  · omega

/-- The attempt `attProgA` makes one deferred attempt and no other attempt or search. -/
theorem attProgA_counts (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) :
    (attProgA G x w' eX eY μ b hb r₀ f).attCount = 0 ∧
      (attProgA G x w' eX eY μ b hb r₀ f).searchCount = 0 ∧
      (attProgA G x w' eX eY μ b hb r₀ f).defCount ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [attProgA, SearchProg.attCount, readsS_ret_counts]
  · simp [attProgA, SearchProg.searchCount, readsS_ret_counts]
  · simp [attProgA, SearchProg.defCount, readsS_ret_counts]

/-- The attempt `attProgA` returns only values of `f`. -/
theorem attProgA_yields (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) (o : β) (h : (attProgA G x w' eX eY μ b hb r₀ f).Yields o) :
    ∃ s, o = f s := by
  simp only [attProgA, SearchProg.Yields] at h
  obtain ⟨_, ω, _, _, h⟩ := h
  obtain ⟨v, hv⟩ := readsS_ret_yields G x w' μ ω.1 eX eY _ b _ o h
  exact ⟨_, hv⟩

/-- **The attempt `attProgA` is sparse** when a fibre `fib ω` of the coins contains the point of
the entry of the deferred attempt, contains each point with probability at most `εd` and no point
of an entry before it. -/
theorem attProgA_sparse (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) (εa εs εd : ℝ≥0) (fib : G.Rand × Fin n → Finset (Fin m))
    (hpt : ∀ ω v, eX (G.key x w' μ ω.1 (Function.update v ⟨G.μ - (1 + b + 1), by omega⟩
      (eY.symm ω.2)) ⟨G.μ - (b + 1), by omega⟩) ∈ fib ω)
    (hε : ∀ z, ∑ ω, (cardLaw (G.Rand × Fin n) ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ εd)
    (hav : ∀ ω v (i : Fin G.μ), i.val < G.μ - (b + 1) → eX (G.key x w' μ ω.1 v i) ∉ fib ω) :
    (attProgA G x w' eX eY μ b hb r₀ f).Sparse εa εs εd := by
  intro _
  refine ⟨fib, fun ω _ => hpt ω _, hε, fun ω => ?_, fun ω _ _ => ?_⟩
  · refine rwEntries_avoids G x w' μ ω.1 eX eY (fib ω) (1 + b + 1) (by omega) _
      (fun v i hi => hav ω v i (by omega)) (fun v => ?_) _ _
    exact ⟨hav ω v _ (show G.μ - (1 + b + 1) < G.μ - (b + 1) by omega), trivial⟩
  · exact readsS_ret_sparse G x w' μ ω.1 eX eY _ εa εs εd b _

/-- The attempt `attProgB` makes at most `G.μ` operations. -/
theorem attProgB_ops_le (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) : (attProgB G x w' eX eY μ b hb r₀ f).ops ≤ G.μ := by
  simp only [attProgB, SearchProg.ops]
  refine Nat.add_le_of_le_sub (by omega) (Finset.sup_le fun y₀ _ => ?_)
  refine (Nat.add_le_add_right (Nat.add_le_add
    (Finset.sup_le (a := G.μ - 1 - (1 + b + 1) + 2) fun ω _ => ?_)
    (Finset.sup_le (a := 0) fun p _ => ?_)) b).trans ?_
  · exact rwEntries_ops_le G x w' μ ω.1.1 eX eY _ _ 2 (fun _ => by simp [RWProg.ops]) _ _
  · simp
  · omega

/-- The attempt `attProgB` makes one deferred attempt and no other attempt or search. -/
theorem attProgB_counts (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) :
    (attProgB G x w' eX eY μ b hb r₀ f).attCount = 0 ∧
      (attProgB G x w' eX eY μ b hb r₀ f).searchCount = 0 ∧
      (attProgB G x w' eX eY μ b hb r₀ f).defCount ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [attProgB, SearchProg.attCount]
  · simp [attProgB, SearchProg.searchCount]
  · simp [attProgB, SearchProg.defCount]

/-- The attempt `attProgB` returns only values of `f`. -/
theorem attProgB_yields (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) (o : β) (h : (attProgB G x w' eX eY μ b hb r₀ f).Yields o) :
    ∃ s, o = f s := by
  simp only [attProgB, SearchProg.Yields] at h
  obtain ⟨_, _, _, _, h⟩ := h
  exact ⟨_, h⟩

/-- **The attempt `attProgB` is sparse** when a fibre `fib ω` of the coins contains the points
of the last `b` entries, contains each point with probability at most `εd` and no point of an
entry before them. -/
theorem attProgB_sparse (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : 1 + b + 1 < G.μ) (r₀ : G.Rand) {β : Type}
    (f : Option G.Sig → β) (εa εs εd : ℝ≥0) (fib : (G.Rand × Fin n) × Fin n → Finset (Fin m))
    (hpt : ∀ ω c (t : Fin b),
      eX (G.key x w' μ ω.1.1 (baseB G eY b hb ω c) ⟨G.μ - b + t, by omega⟩) ∈ fib ω)
    (hε : ∀ z, ∑ ω, (cardLaw ((G.Rand × Fin n) × Fin n) ω : ℝ) *
      (if z ∈ fib ω then 1 else 0) ≤ εd)
    (hav : ∀ ω v (i : Fin G.μ), i.val < G.μ - b → eX (G.key x w' μ ω.1.1 v i) ∉ fib ω) :
    (attProgB G x w' eX eY μ b hb r₀ f).Sparse εa εs εd := by
  intro _
  refine ⟨fib, fun ω c t t' h => ?_, hpt, hε, fun ω => ?_, fun _ _ _ => trivial⟩
  · have hi := G.key_inj x w' μ ω.1.1 _ _ _ (eX.injective h)
    exact Fin.ext (by grind)
  · refine rwEntries_avoids G x w' μ ω.1.1 eX eY (fib ω) (1 + b + 1) (by omega) _
      (fun v i hi => hav ω v i (by omega)) (fun v => ?_) _ _
    exact ⟨hav ω v _ (show G.μ - (1 + b + 1) < G.μ - b by omega),
      hav ω _ _ (show G.μ - (b + 1) < G.μ - b by omega), trivial⟩

end Counts

end CatCrypt.Quantum.QROM.SignProg

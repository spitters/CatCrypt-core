/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignChall1
public import CatCryptCore.Quantum.QROM.SignProgSearch
public import CatCryptCore.Quantum.QROM.SignProgSplit

/-!
# Fiat–Shamir signers in the QROM: the reads of entries and the round hop

Signers of a Fiat–Shamir protocol whose attempts read the entries of the challenge vector in
order and make one deferred attempt, with the hop of such a signer to its programming challenger.

## Main definitions

* `rwEntries`, `readsS` — the reads of entries with a read-program continuation and as a signer
  program over any coin type

## Main results

* `sampleLaw_cardLaw_prod_bind` — a uniform draw on a product is two nested uniform draws
* `signerRound_hop` — the hop of a signer whose attempts make one deferred attempt

## References

* [Grilo, Hövelmanns, Hülsing, Majenz — Tight Adaptive Reprogramming in the QROM,
  ASIACRYPT 2021]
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

/-! ## Uniform draws on a product -/

section Prod

variable {X Y A B β : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype A]
  [DecidableEq A] [Fintype B]

/-- **A uniform draw on a product is two nested uniform draws.** -/
theorem sampleLaw_cardLaw_prod_bind (k : X × Y → SubInstrument A B β) :
    ((sampleLaw (cardLaw (X × Y)) (cardLaw_sum _) : SubInstrument A A (X × Y)).bind k) =
      (sampleLaw (cardLaw X) (cardLaw_sum X)).bind fun x =>
        (sampleLaw (cardLaw Y) (cardLaw_sum Y)).bind fun y => k (x, y) := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [SubInstrument.bind, SubInstrument.bind, DSubInstrument.branch_bind_apply,
    DSubInstrument.branch_bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  simp only [sampleLaw_branch, SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype]
  simp only [cardLaw, Fintype.card_prod, map_smul, smul_smul, mul_inv, Nat.cast_mul,
    NNReal.coe_mul, Complex.ofReal_mul, mul_comm]

/-- The uniform law on `Fin n` is `unifLaw n`. -/
theorem cardLaw_fin (n : ℕ) : cardLaw (Fin n) = unifLaw n := by
  funext v
  simp [cardLaw, unifLaw]

end Prod

/-! ## Reads with a continuation -/

section Reads

variable {m n c a T : ℕ} (G : Protocol)

/-- The reads of `μ'` entries over an abstract point function `key`, as a read program with the
continuation `k`: with `j` entries left before the last `b`, the entry `μ' - (j + b)` is read
at the point `key v` of that entry from the values `v` before it. -/
def rwKey {μ' : ℕ} {Ch' : Type} (key : (Fin μ' → Ch') → Fin μ' → Fin m) (eY : Ch' ≃ Fin n)
    {β : Type} (b : ℕ) (k : (Fin μ' → Ch') → RWProg m n β) :
    ℕ → (Fin μ' → Ch') → RWProg m n β
  | 0, v => k v
  | j + 1, v =>
    if h : μ' - (j + b + 1) < μ' then
      .read (key v ⟨μ' - (j + b + 1), h⟩) fun y =>
        rwKey key eY b k j (Function.update v ⟨μ' - (j + b + 1), h⟩ (eY.symm y))
    else k v

/-- Two unfoldings of `rwKey` at `j + 2` entries left over a nonempty vector. -/
theorem rwKey_succ {μ' : ℕ} {Ch' : Type} (key : (Fin μ' → Ch') → Fin μ' → Fin m)
    (eY : Ch' ≃ Fin n) {β : Type} (b : ℕ) (k : (Fin μ' → Ch') → RWProg m n β) (j : ℕ)
    (v : Fin μ' → Ch') (hμ : 0 < μ') :
    rwKey key eY b k (j + 2) v =
      .read (key v ⟨μ' - (j + 1 + b + 1), by omega⟩) fun y =>
        .read (key (Function.update v ⟨μ' - (j + 1 + b + 1), by omega⟩ (eY.symm y))
            ⟨μ' - (j + b + 1), by omega⟩) fun y' =>
          rwKey key eY b k j
            (Function.update (Function.update v ⟨μ' - (j + 1 + b + 1), by omega⟩ (eY.symm y))
              ⟨μ' - (j + b + 1), by omega⟩ (eY.symm y')) := by
  simp [rwKey, show μ' - (j + 1 + b + 1) < μ' by omega, show μ' - (j + b + 1) < μ' by omega]

/-- The reads of the entries of the attempt of `μ` with the coins `r` as a read program with the
continuation `k`: with `j` entries left before the last `b`, the entry `G.μ - (j + b)` is read
at its point from the values before it. -/
def rwEntries (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {β : Type} (b : ℕ) (k : (Fin G.μ → G.Ch) → RWProg m n β) :
    ℕ → (Fin G.μ → G.Ch) → RWProg m n β :=
  rwKey (fun v i => eX (G.key x w' μ r v i)) eY b k

/-- The reads of the last entries of the attempt of `μ` with the coins `r` as a signer program
over the coin type `Ω`, followed by `k`: with `j` entries left, the entry `G.μ - j` is read. -/
def readsS {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (k : (Fin G.μ → G.Ch) → SearchProg m n Ω α) : ℕ → (Fin G.μ → G.Ch) → SearchProg m n Ω α
  | 0, v => k v
  | j + 1, v =>
    if h : G.μ - (j + 1) < G.μ then
      .read (eX (G.key x w' μ r v ⟨G.μ - (j + 1), h⟩)) fun y =>
        readsS x w' μ r eX eY k j (Function.update v ⟨G.μ - (j + 1), h⟩ (eY.symm y))
    else k v

variable [NeZero n]

/-- Running `rwEntries` is running `entriesR` and then the continuation at the decoded values. -/
theorem exec_rwEntries {d : ℕ} (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {β : Type} (b : ℕ)
    (k : (Fin G.μ → G.Ch) → RWProg m n β) (j : ℕ) (v : Fin G.μ → G.Ch) :
    (rwEntries G x w' μ r eX eY b k j v).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d)) =
      ((entriesR G x w' μ r eX eY b j v).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).bind fun c =>
          (k ((encV G eY).symm c)).exec (fun x => frameLeft (readOp x) (Fin d))
            (fun x v => frameLeft (writeOp x v) (Fin d)) := by
  induction j generalizing v with
  | zero => simp [rwEntries, rwKey, entriesR, RWProg.exec]
  | succ j ih =>
    simp only [rwEntries, rwKey, entriesR] at ih ⊢
    split_ifs <;> simp [RWProg.exec, SubInstrument.bind_assoc, ih]

/-- The reads of `entriesS` mapped to signer programs with searches run as `readsS`, whatever the
coin type and the attempts, searches and obtain steps. -/
theorem exec_entriesS_readsS {d : ℕ} {Ω : Type} [Fintype Ω] (x : G.Stmt) (w' : G.Wit)
    (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (att : (μ : G.Rand → ℝ≥0) → (∑ ω, μ ω = 1) → (G.Rand → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (G.Rand × Fin n))
    (srch : (μ : G.Rand → ℝ≥0) → (∑ ω, μ ω = 1) → (G.Rand → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (G.Rand × Option (ℕ × Fin n)))
    (obt : Fin m → G.Rand →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (G.Rand × Fin n))
    (att' : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch' : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt' : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α) (k' : (Fin G.μ → G.Ch) → SearchProg m n Ω α)
    (hk : ∀ v, (k v).toSearch.exec att srch obt = (k' v).exec att' srch' obt') (j : ℕ)
    (v : Fin G.μ → G.Ch) :
    (entriesS G x w' μ r eX eY k j v).toSearch.exec att srch obt =
      (readsS G x w' μ r eX eY k' j v).exec att' srch' obt' := by
  induction j generalizing v with
  | zero => simpa [entriesS, readsS] using hk v
  | succ j ih =>
    simp only [entriesS, readsS]
    split_ifs <;> simp [SignProg.toSearch, SearchProg.exec, ih, hk]

end Reads

/-! ## The generic hop of a signer with one deferred attempt per signing call -/

section Hop

variable {m n c a T w : ℕ} [NeZero n] {Msg β ζ Ω : Type} [Fintype Ω]

/-- **The hop of a signer whose attempts make one deferred attempt.** Let every attempt make at
most `M` operations, no attempt and no search, at most one deferred attempt, return only answers
of its continuation and be sparse with `εd`. Then the acceptance probabilities of an environment
against the reading and the programming challengers of the signer with `k` signing calls differ
by at most `k · 2 √((T' + k M) εd)`. -/
theorem signerRound_hop (eQ : Msg × Fin T ≃ Fin c) (eA : β ≃ Fin a) (none' : β) (M : ℕ)
    (att : Msg → (β → SignerState c a × Fin a) → SearchProg m n Ω (SignerState c a × Fin a))
    (εd : ℝ≥0) (hops : ∀ μ f, (att μ f).ops ≤ M)
    (hcnt : ∀ μ f, (att μ f).attCount = 0 ∧ (att μ f).searchCount = 0 ∧ (att μ f).defCount ≤ 1)
    (hy : ∀ μ f o, (att μ f).Yields o → ∃ s, o = f s) (hsp : ∀ μ f, (att μ f).Sparse 0 0 εd)
    (k : ℕ) (Z : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    absDiff (viewAcc (searchSignSys (w := w) ((fun _ => none), k)
          (fun s y => signerRound eQ eA att .ret none' s y)) Z)
        (viewAcc (searchProgSys (w := w) ((fun _ => none), k)
          (fun s y => signerRound eQ eA att .ret none' s y)) Z) ≤
      k * reprogCost εd (Z.strat.rounds + k * M) := by
  have key : ∀ (s : SignerState c a) (y : Fin c) (r : SignerState c a × Fin a),
      (signerRound eQ eA att .ret none' s y).Yields r →
      (signerRound eQ eA att .ret none' s y).ops + r.1.2 * M ≤ s.2 * M ∧
      (signerRound eQ eA att .ret none' s y).attCount = 0 ∧
      (signerRound eQ eA att .ret none' s y).searchCount = 0 ∧
      (signerRound eQ eA att .ret none' s y).defCount + r.1.2 ≤ s.2 := by
    intro s y r hr
    rcases hs : s.1 y with _ | b'
    · by_cases h0 : s.2 = 0
      · simp only [signerRound, hs, h0, ↓reduceIte, SearchProg.Yields] at hr ⊢
        subst hr
        simp [SearchProg.ops, SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount,
          h0]
      · simp only [signerRound, hs, h0, ↓reduceIte] at hr ⊢
        obtain ⟨o, ho⟩ := hy _ _ _ hr
        subst ho
        have e1 : (s.2 - 1) * M + M = s.2 * M := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        have h1 := hops (eQ.symm y).1
          (fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o))
        have h2 := hcnt (eQ.symm y).1
          (fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o))
        refine ⟨by grind, h2.1, h2.2.1, by grind⟩
    · simp only [signerRound, hs, SearchProg.Yields] at hr ⊢
      subst hr
      simp [SearchProg.ops, SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount]
  refine (searchSignToProg_le _ _ 0 0 εd ?_ (fun s => s.2 * M) (fun _ => 0) (fun _ => 0)
    (fun s => s.2) ?_ ?_ ?_ ?_ Z).trans ?_
  · intro s y
    unfold signerRound
    split
    · simp [SearchProg.Sparse]
    · split_ifs
      · simp [SearchProg.Sparse]
      · exact hsp _ _
  · exact fun s y r hr => (key s y r hr).1
  · exact fun s y r hr => ((key s y r hr).2.1).le.trans (by omega)
  · exact fun s y r hr => ((key s y r hr).2.2.1).le.trans (by omega)
  · exact fun s y r hr => (key s y r hr).2.2.2
  · simp

end Hop


end CatCrypt.Quantum.QROM.SignProg

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.AdaptiveReprogramFiber
public import CatCryptCore.Quantum.QROM.SignProgSearch
public import CatCryptCore.Quantum.QROM.ProtocolStratView
public import CatCryptCore.Quantum.QROM.StratLazy
public import CatCryptCore.Quantum.QROM.QSysReach

/-!
# Fiat–Shamir signers in the QROM: the abort attempt and the signer with entry `0` read first

Definitions for the step of a Fiat–Shamir proof in the QROM in which a challenge entry is
written after an abort test (quantum-list unpredictability).

The attempt interpreter `abortAtt` draws a sample `ω`, measures whether the database entry at
the point `pt ω` is present, rejects when it is, and otherwise writes a fresh uniform value there
(`progAt`). The challenger `abortSys` runs a signer with these attempts from the empty database.

The signer program `attProg₁` of a protocol reads entry `0` first and puts its attempt at entry
`1`. When the point of entry `0` does not depend on the coins, the reading run of `attProg₁`
equals the reading run of `protoAttProg` (`exec_map_attProg₁`): drawing the coins commutes with
the read of entry `0`.

## Main definitions

* `abortAtt` — the attempt that aborts on a present entry and programs a fresh one
* `abortSys` — the challenger whose signer runs `abortAtt` in its attempts
* `attProg₁`, `sig₁` — the attempt and the signer with entry `0` read before the attempt
* `attProgD`, `sigD` — the attempt and the signer with entry `0` read first and a deferred
  attempt at a later entry

## Main results

* `exec_map_attProg₁` — the reading runs of `attProg₁` and `protoAttProg` agree
* `exec_sig₁` — the reading runs of `sig₁` and `protoSigner` agree
* `exec_sigD`, `searchSignSys_sigD` — the reading runs of `sigD` and `protoSigner` agree
* `protoSign_le_sigD` — Sign against the programming challenger of `sigD`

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

noncomputable section

namespace CatCrypt.Quantum.QROM.SignChall1

/-! ## The abort attempt -/

section Abort

variable {m n : ℕ}

/-- The Kraus operators of the test of the entry `x`: `true` keeps the databases whose entry `x`
is `⊥`, `false` keeps the others. -/
def abortK (d : ℕ) (x : Fin m) (b : Bool) :
    Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ :=
  if b then projOff (entrySet (n := n) d x) else 1 - projOff (entrySet (n := n) d x)

/-- The two Kraus operators of the test of an entry are complete. -/
theorem abortK_complete (d : ℕ) (x : Fin m) :
    ∑ b, (abortK (n := n) d x b)ᴴ * abortK d x b = 1 := by
  simp [abortK, Matrix.conjTranspose_sub, projOff_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    projOff_mul_self]

/-- The abort test of the entry `x`: it continues when the entry `x` is `⊥` and rejects
otherwise. -/
def abortTest (d : ℕ) (x : Fin m) :
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) Unit :=
  (SubInstrument.ofKraus (abortK (n := n) d x) (abortK_complete d x)).bind fun b =>
    if b then SubInstrument.pure () else SubInstrument.fail

variable [NeZero n] {Ω : Type} [Fintype Ω]

/-- **The abort attempt.** Draw `ω` from `μ`, reject when the database entry at `pt ω` is
present (the branch outside the projector `projOff (entrySet d (pt ω))`), and otherwise write a
fresh uniform value at `pt ω` (`progAt`). -/
def abortAtt (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pt : Ω → Fin m) :
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n) :=
  (sampleLaw μ hμ).bind fun ω => (abortTest d (pt ω)).bind fun _ => progAt d (pt ω) ω

variable {w c a : ℕ} {σ : Type}

/-- **The aborting challenger.** The compressed challenger whose signer runs the abort attempt
`abortAtt` in its attempts, from the empty database. -/
def abortSys (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step := signerStep (abortAtt (m * n * w)) sig

end Abort

/-! ## The signer with entry `0` read first -/

section Read

variable {m n c a T : ℕ} (G : Protocol)

/-- Mapping the result of `entriesS` maps its continuation. -/
theorem map_entriesS (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α β : Type} (f : α → β) (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α)
    (j : ℕ) (v : Fin G.μ → G.Ch) :
    (entriesS G x w' μ r eX eY k j v).map f =
      entriesS G x w' μ r eX eY (fun v => (k v).map f) j v := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    simp only [entriesS]
    split
    · simp only [SignProg.map, ih]
    · rfl

/-- The signing attempt of the message `μ` with entry `0` read before the coins are drawn: it
reads entry `0` at its point for the coins `r₀`, draws the coins `r` uniformly and obtains the
value of entry `1` at its point, reads the other entries and returns the answer. -/
def attProg₁ (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (μ : G.Msg)
    (h2 : 1 < G.μ) (r₀ : G.Rand) : SignProg m n G.Rand (Option G.Sig) :=
  .read (eX (G.key x w' μ r₀ (vals₀ G) ⟨0, by omega⟩)) fun y₀ =>
    .attempt (cardLaw G.Rand) (cardLaw_sum G.Rand)
      (fun r => eX (G.key x w' μ r (Function.update (vals₀ G) ⟨0, by omega⟩ (eY.symm y₀))
        ⟨1, h2⟩))
      fun r y₁ => entriesS G x w' μ r eX eY (fun v => .ret (G.sign x w' μ r v)) (G.μ - 2)
        (Function.update (Function.update (vals₀ G) ⟨0, by omega⟩ (eY.symm y₀)) ⟨1, h2⟩
          (eY.symm y₁))

/-- The signer of `G` with fresh coins at the key `(x, w')` whose attempts read entry `0`
first (`attProg₁`), as the rounds of an adaptive signer. -/
def sig₁ (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (h2 : 1 < G.μ) (r₀ : G.Rand)
    (s : SignerState c a) (y : Fin c) : SignProg m n G.Rand (SignerState c a × Fin a) :=
  signerRound eQ eA (fun μ f => (attProg₁ G x w' eX eY μ h2 r₀).map f) .ret none s y

variable [NeZero n] [NeZero G.μ]

/-- **The reading runs of `attProg₁` and `protoAttProg` agree** when the point of entry `0`
does not depend on the coins: drawing the coins commutes with the read of entry `0`. -/
theorem exec_map_attProg₁ (d : ℕ) (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (μ : G.Msg) (h2 : 1 < G.μ) (r₀ : G.Rand)
    (hconst : ∀ r, G.key x w' μ r (vals₀ G) 0 = G.key x w' μ r₀ (vals₀ G) 0)
    {β : Type} (f : Option G.Sig → β) :
    ((attProg₁ G x w' eX eY μ h2 r₀).map f).exec (signAtt d) =
      ((protoAttProg G x w' eX eY μ).map f).exec (signAtt d) := by
  obtain ⟨j, hj⟩ : ∃ j, G.μ - 1 = j + 1 := ⟨G.μ - 2, by omega⟩
  have hj2 : G.μ - 2 = j := by omega
  have hlt : G.μ - (j + 1) < G.μ := by omega
  have hidx : (⟨G.μ - (j + 1), hlt⟩ : Fin G.μ) = ⟨1, h2⟩ := by
    ext
    simp only
    omega
  have h0 : (⟨0, by omega⟩ : Fin G.μ) = 0 := rfl
  have hpt : (fun r => eX (G.key x w' μ r (vals₀ G) 0)) =
      fun _ => eX (G.key x w' μ r₀ (vals₀ G) 0) := funext fun r => congrArg eX (hconst r)
  simp only [attProg₁, protoAttProg, hpt, hj, hj2, h0, entriesS, dite_eq_left hlt, hidx,
    SignProg.map, map_entriesS, SignProg.exec, signAtt, readAt, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  exact (sampleLaw_bind_comm _ _ _ _).symm

/-- **The reading runs of `sig₁` and `protoSigner` agree** when the point of entry `0` of
every message does not depend on the coins. -/
theorem exec_sig₁ (d : ℕ) (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (h2 : 1 < G.μ) (r₀ : G.Rand)
    (hconst : ∀ μ r, G.key x w' μ r (vals₀ G) 0 = G.key x w' μ r₀ (vals₀ G) 0)
    (s : SignerState c a) (y : Fin c) :
    (sig₁ G x w' eX eY eQ eA h2 r₀ s y).exec (signAtt d) =
      (protoSigner G x w' eX eY eQ eA s y).exec (signAtt d) := by
  unfold sig₁ protoSigner signerRound
  split
  · rfl
  · split
    · rfl
    · exact exec_map_attProg₁ G d x w' eX eY _ h2 r₀ (hconst _) _

end Read

/-! ## The signer with the µ entry read first and a deferred attempt -/

section Deferred

variable {m n c a T : ℕ} (G : Protocol)

/-- The values of an attempt encoded by `eY` as an index. -/
def encV (eY : G.Ch ≃ Fin n) : (Fin G.μ → G.Ch) ≃ Fin (n ^ G.μ) :=
  (Equiv.arrowCongr (Equiv.refl _) eY).trans finFunctionFinEquiv

/-- The reads of the entries of the attempt of the message `μ` with the coins `r` as a read
program: with `j` entries left before the last `b`, the entry `G.μ - (j + b)` is read at its
point from the values before it; the program returns the encoded values. -/
def entriesR (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (b : ℕ) : ℕ → (Fin G.μ → G.Ch) → RWProg m n (Fin (n ^ G.μ))
  | 0, v => .ret (encV G eY v)
  | j + 1, v =>
    if h : G.μ - (j + b + 1) < G.μ then
      .read (eX (G.key x w' μ r v ⟨G.μ - (j + b + 1), h⟩)) fun y =>
        entriesR x w' μ r eX eY b j (Function.update v ⟨G.μ - (j + b + 1), h⟩ (eY.symm y))
    else .ret (encV G eY v)

variable [NeZero n] [NeZero G.μ]

/-- Running the read program `entriesR` and then the reads of the last `b` entries at the
decoded values is the run of the reads of the last `j + b` entries. -/
theorem exec_entriesR {d : ℕ} (att : (μ : G.Rand → ℝ≥0) → (∑ ω, μ ω = 1) → (G.Rand → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (G.Rand × Fin n))
    (srch : (μ : G.Rand → ℝ≥0) → (∑ ω, μ ω = 1) → (G.Rand → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (G.Rand × Option (ℕ × Fin n)))
    (obt : Fin m → G.Rand →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (G.Rand × Fin n))
    (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    {α : Type} (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α) (b j : ℕ) (v : Fin G.μ → G.Ch) :
    ((entriesR G x w' μ r eX eY b j v).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).bind
      (fun c => (entriesS G x w' μ r eX eY k b ((encV G eY).symm c)).toSearch.exec att srch obt) =
      (entriesS G x w' μ r eX eY k (j + b) v).toSearch.exec att srch obt := by
  induction j generalizing v with
  | zero => simp [entriesR, RWProg.exec]
  | succ j ih =>
    have h : G.μ - (j + b + 1) < G.μ := by
      have := NeZero.pos G.μ
      omega
    rw [show j + 1 + b = (j + b) + 1 by omega]
    simp only [entriesR, entriesS, h, ↓reduceDIte, RWProg.exec, SignProg.toSearch, SearchProg.exec,
      SubInstrument.bind_assoc, ih]

/-- The signing attempt of the message `μ` with the entry `0` read first at its point for the
coins `r₀`, and the entry `G.μ - (b + 1)` obtained by a deferred attempt: draw the coins `r`,
read the entries before it (`entriesR`), obtain its value, read the last `b` entries and return
`f` of the answer. -/
def attProgD (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (μ : G.Msg)
    (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β) :
    SearchProg m n G.Rand β :=
  .read (eX (G.key x w' μ r₀ (vals₀ G) 0)) fun y₀ =>
    .attemptD (cardLaw G.Rand) (cardLaw_sum G.Rand)
      (fun r => entriesR G x w' μ r eX eY (b + 1) (G.μ - 1 - (b + 1))
        (Function.update (vals₀ G) 0 (eY.symm y₀)))
      (fun r c => eX (G.key x w' μ r ((encV G eY).symm c) ⟨G.μ - (b + 1), by omega⟩))
      fun r c y => (entriesS G x w' μ r eX eY (fun v => .ret (f (G.sign x w' μ r v))) b
        (Function.update ((encV G eY).symm c) ⟨G.μ - (b + 1), by omega⟩ (eY.symm y))).toSearch

/-- **The reading runs of `attProgD` and `protoAttProg` agree** when the point of entry `0`
does not depend on the coins. -/
theorem exec_attProgD (d : ℕ) (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (μ : G.Msg) (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand)
    (hconst : ∀ r, G.key x w' μ r (vals₀ G) 0 = G.key x w' μ r₀ (vals₀ G) 0)
    {β : Type} (f : Option G.Sig → β) :
    (attProgD G x w' eX eY μ b hb r₀ f).exec (signAtt d) (grindSign d) (readAt d) =
      ((protoAttProg G x w' eX eY μ).map f).exec (signAtt d) := by
  have hpos : G.μ - (b + 1) < G.μ := by omega
  have hsplit : G.μ - 1 = (G.μ - 1 - (b + 1)) + (b + 1) := by omega
  have hpt := funext fun r => congrArg eX (hconst r)
  rw [← SignProg.exec_toSearch (signAtt d) (grindSign d) (readAt d)]
  simp only [protoAttProg, SignProg.map, map_entriesS, SignProg.toSearch]
  rw [hpt, hsplit]
  simp only [attProgD, SearchProg.exec, signAtt, readAt, defAtt, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  rw [sampleLaw_bind_comm]
  congr 1
  funext c
  congr 1
  funext r
  rw [← exec_entriesR]
  congr 1
  funext c'
  simp only [entriesS, hpos, ↓reduceDIte, SignProg.toSearch, SearchProg.exec]

/-- The signer of `G` with fresh coins whose attempts read entry `0` first and obtain the
entry `G.μ - (b + 1)` by a deferred attempt (`attProgD`), as the rounds of an adaptive
signer. -/
def sigD (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : b + 1 < G.μ)
    (r₀ : G.Rand) (s : SignerState c a) (y : Fin c) :
    SearchProg m n G.Rand (SignerState c a × Fin a) :=
  signerRound eQ eA (fun μ f => attProgD G x w' eX eY μ b hb r₀ f) .ret none s y

/-- **The reading runs of `sigD` and `protoSigner` agree** when the point of entry `0` of
every message does not depend on the coins. -/
theorem exec_sigD (d : ℕ) (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : b + 1 < G.μ)
    (r₀ : G.Rand) (hconst : ∀ μ r, G.key x w' μ r (vals₀ G) 0 = G.key x w' μ r₀ (vals₀ G) 0)
    (s : SignerState c a) (y : Fin c) :
    (sigD G x w' eX eY eQ eA b hb r₀ s y).exec (signAtt d) (grindSign d) (readAt d) =
      (protoSigner G x w' eX eY eQ eA s y).exec (signAtt d) := by
  unfold sigD protoSigner signerRound
  split
  · rfl
  · split
    · rfl
    · exact exec_attProgD G d x w' eX eY _ b hb r₀ (hconst _) _

/-- **The reading challenger of `sigD` is Sign** for `G`. -/
theorem searchSignSys_sigD {w : ℕ} (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ)
    (hb : b + 1 < G.μ) (r₀ : G.Rand)
    (hconst : ∀ μ r, G.key x w' μ r (vals₀ G) 0 = G.key x w' μ r₀ (vals₀ G) 0) (k : ℕ) :
    searchSignSys (w := w) ((fun _ => none), k) (sigD G x w' eX eY eQ eA b hb r₀) =
      protoSignSys (wd := w) G x w' eX eY eQ eA k := by
  rw [protoSignSys, ← searchSignSys_toSearch]
  simp only [searchSignSys]
  congr 1
  funext s e
  cases e <;> simp only [searchSignerStep, SignProg.exec_toSearch,
    exec_sigD G _ x w' eX eY eQ eA b hb r₀ hconst]


omit [NeZero n] [NeZero G.μ] in
/-- The image of a signer program among the programs with searches has its operations. -/
theorem ops_toSearch {Ω α : Type} [Fintype Ω] (p : SignProg m n Ω α) :
    p.toSearch.ops = p.ops := by
  induction p with
  | ret a => rfl
  | read x k ih => simp only [SignProg.toSearch, SearchProg.ops, SignProg.ops, ih]
  | write x v k ih => simp only [SignProg.toSearch, SearchProg.ops, SignProg.ops, ih]
  | attempt μ hμ pt k ih => simp only [SignProg.toSearch, SearchProg.ops, SignProg.ops, ih]

omit [NeZero n] [NeZero G.μ] in
/-- The image of a signer program among the programs with searches has no search. -/
theorem searchCount_toSearch {Ω α : Type} [Fintype Ω] (p : SignProg m n Ω α) :
    p.toSearch.searchCount = 0 := by
  induction p with
  | ret a => rfl
  | read x k ih => simp [SignProg.toSearch, SearchProg.searchCount, ih]
  | write x v k ih => simp [SignProg.toSearch, SearchProg.searchCount, ih]
  | attempt μ hμ pt k ih => simp [SignProg.toSearch, SearchProg.searchCount, ih]

omit [NeZero n] [NeZero G.μ] in
/-- The image of a signer program among the programs with searches has no deferred attempt. -/
theorem defCount_toSearch {Ω α : Type} [Fintype Ω] (p : SignProg m n Ω α) :
    p.toSearch.defCount = 0 := by
  induction p with
  | ret a => rfl
  | read x k ih => simp [SignProg.toSearch, SearchProg.defCount, ih]
  | write x v k ih => simp [SignProg.toSearch, SearchProg.defCount, ih]
  | attempt μ hμ pt k ih => simp [SignProg.toSearch, SearchProg.defCount, ih]

omit [NeZero n] [NeZero G.μ] in
/-- The image of a sparse signer program is sparse. -/
theorem sparse_toSearch {Ω α : Type} [Fintype Ω] (εa εs εd : ℝ≥0) (p : SignProg m n Ω α)
    (hp : p.Sparse εa) : p.toSearch.Sparse εa εs εd := by
  induction p with
  | ret a => simp [SignProg.toSearch, SearchProg.Sparse]
  | read x k ih => simp_all [SignProg.toSearch, SearchProg.Sparse, SignProg.Sparse]
  | write x v k ih => simp_all [SignProg.toSearch, SearchProg.Sparse, SignProg.Sparse]
  | attempt μ hμ pt k ih => simp_all [SignProg.toSearch, SearchProg.Sparse, SignProg.Sparse]

omit [NeZero n] [NeZero G.μ] in
/-- The image of a signer program returns only what the program returns. -/
theorem yields_toSearch {Ω α : Type} [Fintype Ω] (p : SignProg m n Ω α) (r : α)
    (h : p.toSearch.Yields r) : p.Yields r := by
  induction p with
  | ret a => exact h
  | read x k ih => grind [SignProg.toSearch, SearchProg.Yields, SignProg.Yields]
  | write x v k ih => grind [SignProg.toSearch, SearchProg.Yields, SignProg.Yields]
  | attempt μ hμ pt k ih => grind [SignProg.toSearch, SearchProg.Yields, SignProg.Yields]

omit [NeZero n] [NeZero G.μ] in
/-- The reads of `entriesS` make no attempt when the continuation makes none. -/
theorem attCount_entriesS (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α) (hk : ∀ v, (k v).toSearch.attCount = 0) :
    ∀ j v, (entriesS G x w' μ r eX eY k j v).toSearch.attCount = 0 := by
  intro j
  induction j with
  | zero => simpa [entriesS] using hk
  | succ j ih =>
    intro v
    simp only [entriesS]
    split_ifs <;> simp [SignProg.toSearch, SearchProg.attCount, ih, hk]

omit [NeZero n] [NeZero G.μ] in
/-- The read program `entriesR` makes at most one operation per entry. -/
theorem entriesR_ops_le (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (b : ℕ) :
    ∀ j v, (entriesR G x w' μ r eX eY b j v).ops ≤ j := by
  intro j
  induction j with
  | zero => simp [entriesR, RWProg.ops]
  | succ j ih =>
    intro v
    simp only [entriesR]
    split_ifs
    · exact Nat.succ_le_succ (Finset.sup_le fun _ _ => ih _)
    · simp [RWProg.ops]

omit [NeZero n] [NeZero G.μ] in
/-- The read program `entriesR` avoids a set that contains no point of an entry before the last
`b`. -/
theorem entriesR_avoids (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (F : Finset (Fin m)) (b : ℕ) (hb : b < G.μ)
    (hF : ∀ v (i : Fin G.μ), i.val < G.μ - b → eX (G.key x w' μ r v i) ∉ F) :
    ∀ j v, (entriesR G x w' μ r eX eY b j v).Avoids F := by
  intro j
  induction j with
  | zero => simp [entriesR, RWProg.Avoids]
  | succ j ih =>
    intro v
    simp only [entriesR]
    split_ifs
    · refine ⟨hF _ _ ?_, fun _ => ih _⟩
      simp only
      omega
    · simp [RWProg.Avoids]

omit [NeZero n] in
/-- The attempt `attProgD` makes at most `G.μ` operations. -/
theorem attProgD_ops_le (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β) :
    (attProgD G x w' eX eY μ b hb r₀ f).ops ≤ G.μ := by
  simp only [attProgD, SearchProg.ops]
  rw [← Nat.lt_iff_add_one_le, Finset.sup_lt_iff (Nat.pos_of_ne_zero (by omega))]
  intro v _
  have hR := Finset.sup_le (f := fun ω : G.Rand => (entriesR G x w' μ ω eX eY (b + 1)
    (G.μ - 1 - (b + 1)) (Function.update (vals₀ G) 0 (eY.symm v))).ops) (a := G.μ - 1 - (b + 1))
    (s := Finset.univ) fun ω _ => entriesR_ops_le G x w' μ ω eX eY (b + 1) _ _
  have hS := Finset.sup_le (s := Finset.univ) (a := b)
    (f := fun p : G.Rand × Fin (n ^ G.μ) × Fin n =>
      (entriesS G x w' μ p.1 eX eY (fun v ↦ SignProg.ret (f (G.sign x w' μ p.1 v))) b
        (Function.update ((encV G eY).symm p.2.1) ⟨G.μ - (b + 1), by omega⟩
          (eY.symm p.2.2))).toSearch.ops)
    fun p _ => by
      rw [ops_toSearch]
      exact entriesS_ops_le G x w' μ p.1 eX eY _ (fun _ => rfl) b _
  omega
omit [NeZero n] in
/-- The attempt `attProgD` makes one deferred attempt and no other attempt or search. -/
theorem attProgD_counts (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β) :
    (attProgD G x w' eX eY μ b hb r₀ f).attCount = 0 ∧
      (attProgD G x w' eX eY μ b hb r₀ f).searchCount = 0 ∧
      (attProgD G x w' eX eY μ b hb r₀ f).defCount ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [attProgD, SearchProg.attCount, attCount_entriesS, SignProg.toSearch]
  · simp [attProgD, SearchProg.searchCount, searchCount_toSearch]
  · simp [attProgD, SearchProg.defCount, defCount_toSearch, Finset.sup_le_iff]

omit [NeZero n] in
/-- The attempt `attProgD` returns only values of `f`. -/
theorem attProgD_yields (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β)
    (o : β) (h : (attProgD G x w' eX eY μ b hb r₀ f).Yields o) : ∃ s, o = f s := by
  simp only [attProgD, SearchProg.Yields] at h
  obtain ⟨y₀, r, c, y, h⟩ := h
  have h' := yields_toSearch _ _ h
  have h'' : ((entriesS G x w' μ r eX eY (fun v => .ret (G.sign x w' μ r v)) b
      (Function.update ((encV G eY).symm c) ⟨G.μ - (b + 1), by omega⟩ (eY.symm y))).map f).Yields
        o := by
    rw [map_entriesS]
    exact h'
  obtain ⟨s, -, hs⟩ := SignProg.yields_map _ _ _ h''
  exact ⟨s, hs⟩

omit [NeZero n] in
/-- **The attempt `attProgD` is sparse** when a fibre `fib r` of the coins contains the point of
the deferred entry, contains each point with probability at most `εd` and no point of an entry
before it. -/
theorem attProgD_sparse (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β)
    (εa εs εd : ℝ≥0) (fib : G.Rand → Finset (Fin m))
    (hpt : ∀ r v, eX (G.key x w' μ r v ⟨G.μ - (b + 1), by omega⟩) ∈ fib r)
    (hε : ∀ z, ∑ r, (cardLaw G.Rand r : ℝ) * (if z ∈ fib r then 1 else 0) ≤ εd)
    (hav : ∀ r v (i : Fin G.μ), i.val < G.μ - (b + 1) → eX (G.key x w' μ r v i) ∉ fib r) :
    (attProgD G x w' eX eY μ b hb r₀ f).Sparse εa εs εd :=
  fun _ => ⟨fib, fun r _ => hpt r _, hε,
    fun r => entriesR_avoids G x w' μ r eX eY _ (b + 1) hb (hav r) _ _,
    fun r _ _ => sparse_toSearch εa εs εd _
      (entriesS_sparse G x w' μ r eX eY (fun v => .ret (f (G.sign x w' μ r v))) εa
        (fun _ => trivial) _ _)⟩

/-- **Sign against the programming challenger of `sigD`.** Let the point of entry `0` not depend
on the coins, and let a fibre `fib r` of the coins contain the point of entry `G.μ - (b + 1)`,
contain each point with probability at most `εd`, and contain no point of an earlier entry.
Then the acceptance probabilities of an environment with `T'` activations against Sign with `k`
signing calls and against the programming challenger of `sigD` differ by at most
`k · 2 √((T' + k G.μ) εd)`. -/
theorem protoSign_le_sigD {w : ℕ} {ζ : Type} (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ)
    (hb : b + 1 < G.μ) (r₀ : G.Rand)
    (hconst : ∀ μ r, G.key x w' μ r (vals₀ G) 0 = G.key x w' μ r₀ (vals₀ G) 0) (k : ℕ)
    (εd : ℝ≥0) (fib : G.Rand → Finset (Fin m))
    (hpt : ∀ μ r v, eX (G.key x w' μ r v ⟨G.μ - (b + 1), by omega⟩) ∈ fib r)
    (hε : ∀ z, ∑ r, (cardLaw G.Rand r : ℝ) * (if z ∈ fib r then 1 else 0) ≤ εd)
    (hav : ∀ μ r v (i : Fin G.μ), i.val < G.μ - (b + 1) → eX (G.key x w' μ r v i) ∉ fib r)
    (Z : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    absDiff (viewAcc (protoSignSys (wd := w) G x w' eX eY eQ eA k) Z)
        (viewAcc (searchProgSys (w := w) ((fun _ => none), k)
          (sigD G x w' eX eY eQ eA b hb r₀)) Z) ≤
      k * reprogCost εd (Z.strat.rounds + k * G.μ) := by
  rw [← searchSignSys_sigD G x w' eX eY eQ eA b hb r₀ hconst k]
  have key : ∀ (s : SignerState c a) (y : Fin c) (r : SignerState c a × Fin a),
      (sigD G x w' eX eY eQ eA b hb r₀ s y).Yields r →
      (sigD G x w' eX eY eQ eA b hb r₀ s y).ops + r.1.2 * G.μ ≤ s.2 * G.μ ∧
      (sigD G x w' eX eY eQ eA b hb r₀ s y).attCount = 0 ∧
      (sigD G x w' eX eY eQ eA b hb r₀ s y).searchCount = 0 ∧
      (sigD G x w' eX eY eQ eA b hb r₀ s y).defCount + r.1.2 ≤ s.2 := by
    intro s y r hr
    rcases hs : s.1 y with _ | b'
    · by_cases h0 : s.2 = 0
      · simp only [sigD, signerRound, hs, h0, ↓reduceIte, SearchProg.Yields] at hr ⊢
        subst hr
        simp [SearchProg.ops, SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount,
          h0]
      · simp only [sigD, signerRound, hs, h0, ↓reduceIte] at hr ⊢
        obtain ⟨o, ho⟩ := attProgD_yields G x w' eX eY _ b hb r₀ _ _ hr
        subst ho
        have hops := attProgD_ops_le G x w' eX eY (eQ.symm y).1 b hb r₀
          (fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o))
        have hcnt := attProgD_counts G x w' eX eY (eQ.symm y).1 b hb r₀
          (fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o))
        have e1 : (s.2 - 1) * G.μ + G.μ = s.2 * G.μ := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        refine ⟨by grind, hcnt.1, hcnt.2.1, by grind⟩
    · simp only [sigD, signerRound, hs, SearchProg.Yields] at hr ⊢
      subst hr
      simp [SearchProg.ops, SearchProg.attCount, SearchProg.searchCount, SearchProg.defCount]
  refine (searchSignToProg_le _ _ 0 0 εd ?_ (fun s => s.2 * G.μ) (fun _ => 0) (fun _ => 0)
    (fun s => s.2) ?_ ?_ ?_ ?_ Z).trans ?_
  · intro s y
    unfold sigD signerRound
    split
    · simp [SearchProg.Sparse]
    · split_ifs
      · simp [SearchProg.Sparse]
      · exact attProgD_sparse G x w' eX eY _ b hb r₀ _ 0 0 εd fib (hpt _) hε (hav _)
  · exact fun s y r hr => (key s y r hr).1
  · exact fun s y r hr => ((key s y r hr).2.1).le.trans (by omega)
  · exact fun s y r hr => ((key s y r hr).2.2.1).le.trans (by omega)
  · exact fun s y r hr => (key s y r hr).2.2.2
  · simp

end Deferred

end CatCrypt.Quantum.QROM.SignChall1

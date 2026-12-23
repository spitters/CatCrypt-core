/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.MRGenFinalHIter
public import CatCryptCore.Quantum.QROM.MRGenFinalQuery
public import CatCryptCore.Quantum.QROM.FSAbortsAdaptive
public import CatCryptCore.Quantum.QROM.SigGameV

/-!
# The quantum EUF-CMA game of a Fiat–Shamir protocol as a reactive system

The verifier of the signature scheme `protoSig G` of a `FiatShamirROM.Protocol` reads the hash at
`G.V` chained points. The general multi-round adversary of a `QSigAdv` followed by `V` final
queries (`iterGen`) computes these reads; its acceptance probability with a test of the values
held in the ancillas is the test that reads the oracle (`prOutMRGen_withFinalB_readChain_eq`). As an
environment of the QROM interface (`protoStrat`), its acceptance against the fixed challenger of
the oracle and the signing table is the winning probability of the game
(`prForgeV_protoSig_eq_viewAcc`), and the advantage `qEUFCMAAdvantageV (protoSig G)` is its
average over keys, coin tables and oracles (`qEUFCMAAdvantageV_protoSig_eq_viewAcc`).

The real system of the protocol (`protoRealSys`) is the compressed challenger over the round
alphabet `Fin (c + c')`: a round `i < c` signs the message of the tag `eQ.symm i` with the coins of
the coin table at that tag, reading the oracle at the entries of the attempt, and records the
message; a round `c + j` verifies the pair `dV j`, reading the oracle at the `V` points of the
verifier, and answers whether the verifier accepts and the message was not signed.

The signer with fresh coins (`protoSigner`) draws the coins at an attempt whose oracle value is
the one of entry `0` and reads the other entries. Its reading and programming challengers differ
by at most `μ k · 2 √((T + μ k) ε)` for an environment with `T` activations, `k` signing calls
and entry-`0` points of probability at most `ε` (`protoSignToProg_le`).

The lifting lemmas relate classical facts about signer programs to the views of every
environment: equal runs give equal compressed challengers (`chalRW_congr`,
`viewAcc_cmpSys_congr`); two systems whose steps are close, with a potential that bounds the
remaining distance, have close views (`absDiff_viewAcc_le_potential`); and the average over
oracles is at most the average over a set of good oracles plus the weight of the others
(`avg_viewAcc_chalRW_le_good`).

## Main definitions

* `iterGen` — a general multi-round adversary followed by `V` final queries
* `protoStrat` — the environment of a `QSigAdv` against `protoSig G`
* `readValsK`, `entriesK`, `protoRW`, `protoRealSys` — the real system of the protocol
* `SignProg.map`, `SignProg.expect`, `SignProg.ReadOnly` — the result map, the classical
  expectation at a function and the programs without `write`
* `entriesS`, `protoAttProg`, `protoSigner`, `protoSignSys`, `protoProgSys` — the signer with
  fresh coins and its reading and programming challengers
* `SignProg.runC`, `rndSys` — the classical run of a signer program against a function and the
  classical challenger of a function with fresh coins
* `signAttP`, `execP`, `purSignSys` — the attempt, the run of a signer program and the reading
  challenger on the decompressed database

## Main results

* `prOutMRGen_withFinalB_readChain_eq` — `V` final queries compute the test at `V` chained points
* `prForgeV_protoSig_eq_viewAcc`, `qEUFCMAAdvantageV_protoSig_eq_viewAcc` — the game as the view
  of `protoStrat` against fixed challengers
* `viewAcc_protoRealSys_eq_avg` — the real system as the average of its classical challengers
* `protoSignToProg_le` — Sign to Prog for the protocol signer
* `SignProg.exists_runC_eq_sampleLaw`, `runC_bind_eq_sampleLaw` — the classical run of a signer
  program as a finite law
* `qview_signSys_eq_sample`, `viewAcc_signSys_eq_avg_rndSys` — for a signer without `write`, the
  reading challenger against the average over a uniform function of the classical challengers
  with fresh coins
* `fsSigner_eq_signerRound` — the Fiat–Shamir-with-aborts signer as `signerRound` of its attempts
* `chalRW_congr`, `viewAcc_cmpSys_congr`, `absDiff_viewAcc_le_potential`,
  `avg_le_avg_good_add`, `avg_viewAcc_chalRW_le_good` — the lifting lemmas

## References

* [Barbosa, Barthe, Doczkal, Don, Fehr, Grégoire, Huang, Hülsing, Lee, Wu — Fixing and
  Mechanizing the Security Proof of Fiat-Shamir with Aborts and Dilithium, CRYPTO 2023, ePrint
  2023/246], Section 4
* [Zhandry — How to Record Quantum Queries, and Applications to Quantum Indifferentiability,
  CRYPTO 2019]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Final queries of a general multi-round adversary -/

section IterGen

variable {m n : ℕ} [NeZero m] [NeZero n] {w q k c a : ℕ}

/-- `B` followed by `V` final queries: query `i + 1` is at the point `key k acc` of the original
index `k` and the values `acc` read by the queries before. The final projector is that of the
last query at the constant test `false`; `withFinalB` replaces it. -/
def iterGen (B : QAdvMRGen m n w q k c a) (key : Fin (m * n * w) → List (Fin n) → Fin m) :
    (V : ℕ) → QAdvMRGen m n (wIter m n w V) (q + V) k c a
  | 0 => B
  | V + 1 => (iterGen B key V).withFinalQuery (fun j => key (iterOrig V j) (iterAcc V j))
      fun _ _ => false

/-- **A final test at `V` chained points as `V` final queries.** The test
`g i (readChain H (key i) V [])` of `B` has the acceptance probability of `iterGen B key V` with the
projector of `g` at the original index and the values held in the ancillas. -/
theorem prOutMRGen_withFinalB_readChain_eq (B : QAdvMRGen m n w q k c a)
    (key : Fin (m * n * w) → List (Fin n) → Fin m) (H : Fin m → Fin n) (f : Fin c → Fin a) :
    ∀ (V : ℕ) (g : Fin (m * n * w) → List (Fin n) → Bool),
      prOutMRGen (B.withFinalB fun i => g i (readChain H (key i) V [])) H f =
        prOutMRGen ((iterGen B key V).withFinalB fun j => g (iterOrig V j) (iterAcc V j)) H f := by
  intro V
  induction V with
  | zero => intro g; rfl
  | succ V ih =>
    intro g
    simp only [readChain_succ]
    refine (ih fun i l => g i (l ++ [H (key i l)])).trans ?_
    exact (prOutMRGen_withFinalQuery_eq (iterGen B key V)
      (fun j => key (iterOrig V j) (iterAcc V j))
      (fun j θ => g (iterOrig V j) (iterAcc V j ++ [θ])) H f).symm

end IterGen

/-! ## The game as the view of an environment -/

section Bridge

variable {m n : ℕ} [NeZero m] [NeZero n] {w q k c a T : ℕ} [NeZero c]

/-- The environment of the forger `A` of `protoSig G` at the public key `x`: its general
multi-round adversary with the round outcomes recorded, followed by `G.V` final queries at the
points of the verifier, with the winning test of the original index and the values read. -/
def protoStrat (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (A : QSigAdv m n w q k c a T G.Msg G.Stmt G.Sig) (x : G.Stmt) :
    QStratAcc (List (MRInstr (m * n * wIter m n (ancW c k w) G.V) c a)) (QROMEvent c)
      (QROMOut a) (m * n * wIter m n (ancW c k w) G.V) :=
  ((iterGen (recordGen (A.run x) fun _ => true) (protoVKey G eX eY A x) G.V).withFinalB
    fun j => protoVTest G eY eQ A x (iterOrig G.V j) (iterAcc G.V j)).toStrat

/-- **The winning probability as a view.** At a key pair, an oracle table and a coin table, the
winning probability of `A` against `protoSig G` is the acceptance probability of `protoStrat`
against the fixed challenger of the oracle and the signing table. -/
theorem prForgeV_protoSig_eq_viewAcc (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a)
    (A : QSigAdv m n w q k c a T G.Msg G.Stmt G.Sig) (ks : G.Stmt × (G.Stmt × G.Wit))
    (H : Fin m → Fin n) (R : G.Msg × Fin T → G.Rand) :
    prForgeV (protoSig G) eX eY eQ eA A ks H R =
      viewAcc (fixedSys H fun i =>
          eA (G.signFn (hashOf eX eY H) ks.2.1 ks.2.2 (eQ.symm i).1 (R (eQ.symm i))))
        (protoStrat G eX eY eQ A ks.1) := by
  have hrec : ∀ g, recordGen (A.run ks.1) g = (recordGen (A.run ks.1) fun _ => true).withFinalB g :=
    fun _ => rfl
  rw [prForgeV_protoSig_eq_prOut_iterQAdv,
    ← prOut_withFinalB_readChain_eq _ _ H G.V (protoVTest G eY eQ A ks.1),
    prOut_withFinalB_toQAdv_eq, hrec,
    prOutMRGen_withFinalB_readChain_eq _ _ H _ G.V (protoVTest G eY eQ A ks.1),
    prOutMRGen_eq_view]
  rfl

/-- **The quantum EUF-CMA advantage of `protoSig G` as a view.** The advantage is the average,
over the key pair, a uniform coin table and a uniform oracle table, of the acceptance
probability of `protoStrat` against the fixed challenger of the oracle and the signing table. -/
theorem qEUFCMAAdvantageV_protoSig_eq_viewAcc (G : Protocol) [Fintype G.Msg]
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (eA : Option G.Sig ≃ Fin a) (A : QSigAdv m n w q k c a T G.Msg G.Stmt G.Sig) :
    qEUFCMAAdvantageV (protoSig G) eX eY eQ eA A =
      ∑' ks, (protoSig G).keygen ks * ∑ R : G.Msg × Fin T → G.Rand,
        (Fintype.card (G.Msg × Fin T → G.Rand) : ℝ≥0∞)⁻¹ *
          ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
            viewAcc (fixedSys H fun i =>
                eA (G.signFn (hashOf eX eY H) ks.2.1 ks.2.2 (eQ.symm i).1 (R (eQ.symm i))))
              (protoStrat G eX eY eQ A ks.1) := by
  unfold qEUFCMAAdvantageV
  refine tsum_congr fun ks => congrArg _ (Finset.sum_congr rfl fun R _ => congrArg _
    (Finset.sum_congr rfl fun H _ => congrArg _ ?_))
  exact prForgeV_protoSig_eq_viewAcc G eX eY eQ eA A ks H R

end Bridge

/-! ## The real system of a protocol -/

section RealSys

variable {m n c c' a T : ℕ} [NeZero n] {w : ℕ}

/-- The values of the oracle at `V` points after the values `acc`, each point computed by `key`
from the values read before it, read by `V` operations `read`, followed by `k`. -/
def readValsK {α : Type} (key : List (Fin n) → Fin m) (k : List (Fin n) → RWProg m n α) :
    ℕ → List (Fin n) → RWProg m n α
  | 0, acc => k acc
  | V + 1, acc => .read (key acc) fun v => readValsK key k V (acc ++ [v])

omit [NeZero n] in
/-- The run of `readValsK` against `H` continues with the values of `readChain`. -/
theorem run_readValsK {α : Type} (key : List (Fin n) → Fin m) (k : List (Fin n) → RWProg m n α)
    (H : Fin m → Fin n) :
    ∀ (V : ℕ) (acc : List (Fin n)),
      (readValsK key k V acc).run H = (k (readChain H key V acc)).run H := by
  intro V
  induction V with
  | zero => intro acc; rfl
  | succ V ih => intro acc; simp [readValsK, RWProg.run, readChain, ih]

variable (G : Protocol)

/-- The entries of the attempt of the message `μ` with the coins `r` read by operations `read`,
followed by `k` at the values: with `j` entries left, the entry `G.μ - j` is read at its point
from the values before it. -/
def entriesK (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α : Type} (k : (Fin G.μ → G.Ch) → RWProg m n α) :
    ℕ → (Fin G.μ → G.Ch) → RWProg m n α
  | 0, v => k v
  | j + 1, v =>
    if h : G.μ - (j + 1) < G.μ then
      .read (eX (G.key x w' μ r v ⟨G.μ - (j + 1), h⟩)) fun y =>
        entriesK x w' μ r eX eY k j (Function.update v ⟨G.μ - (j + 1), h⟩ (eY.symm y))
    else k v

/-- The signer and verifier of the real system of `G` at the key `(x, w')` and the coin table
`R`, with the list of signed messages as state. A round `i < c` reads the entries of the attempt of
the tag `eQ.symm i` with the coins `R (eQ.symm i)`, answers the encoded signature and records the
message; a round `c + j` reads the `V` points of the verifier of the pair `dV j` and answers `bA`
of whether the verifier accepts and the message is not among the signed ones. -/
def protoRW (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (dV : Fin c' → G.Msg × G.Sig)
    (bA : Bool → Fin a) (R : G.Msg × Fin T → G.Rand) (s : List G.Msg) (y : Fin (c + c')) :
    RWProg m n (List G.Msg × Fin a) :=
  Fin.addCases (motive := fun _ => RWProg m n (List G.Msg × Fin a))
    (fun i => entriesK G x w' (eQ.symm i).1 (R (eQ.symm i)) eX eY
      (fun v => .ret ((eQ.symm i).1 :: s, eA (G.sign x w' (eQ.symm i).1 (R (eQ.symm i)) v)))
      G.μ fun _ => Classical.arbitrary G.Ch)
    (fun j => readValsK (fun l => eX (G.vkey x (dV j).1 (dV j).2 (l.map eY.symm)))
      (fun l => .ret (s, bA (G.verify x (dV j).1 (dV j).2 (l.map eY.symm) &&
        decide ((dV j).1 ∉ s)))) G.V [])
    y

/-- **The real system of `G`** at the key `(x, w')` and the coin table `R`: the compressed
challenger of `protoRW` over the round alphabet `Fin (c + c')`, with no message signed at the
start. -/
def protoRealSys (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (dV : Fin c' → G.Msg × G.Sig)
    (bA : Bool → Fin a) (R : G.Msg × Fin T → G.Rand) :
    QSys (Fin ((n + 1) ^ m)) (List G.Msg) (QROMEvent (c + c')) (QROMOut a) (m * n * w) :=
  cmpSys [] (protoRW G x w' eX eY eQ eA dV bA R)

omit [NeZero n] in
/-- A verification round of `protoRW` reads the verifier's points; its answer is `bA` of the
conjunction of the verifier's acceptance and the freshness of the message. -/
theorem protoRW_run_verify (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (dV : Fin c' → G.Msg × G.Sig)
    (bA : Bool → Fin a) (R : G.Msg × Fin T → G.Rand) (s : List G.Msg) (j : Fin c')
    (H : Fin m → Fin n) :
    (protoRW G x w' eX eY eQ eA dV bA R s (Fin.natAdd c j)).run H =
      ((s, bA (G.verifyFn (hashOf eX eY H) x (dV j).1 (dV j).2 && decide ((dV j).1 ∉ s))), H) := by
  simp only [protoRW, Fin.addCases_right, run_readValsK]
  simp [RWProg.run, Protocol.verifyFn, readVals_hashOf]

/-- The view of an environment against the real system is the average, over a uniform oracle,
of its view against the classical challenger of the oracle. -/
theorem viewAcc_protoRealSys_eq_avg {ζ : Type} (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a)
    (dV : Fin c' → G.Msg × G.Sig) (bA : Bool → Fin a) (R : G.Msg × Fin T → G.Rand)
    (Z : QStratAcc ζ (QROMEvent (c + c')) (QROMOut a) (m * n * w)) :
    viewAcc (protoRealSys (w := w) G x w' eX eY eQ eA dV bA R) Z =
      ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ *
        viewAcc (chalRW (w := w) [] (protoRW G x w' eX eY eQ eA dV bA R) H) Z :=
  view_cmpSys_eq_avg _ _ Z

end RealSys

/-! ## Signer programs: result map and classical expectation -/

namespace SignProg

variable {m n : ℕ} {Ω : Type} [Fintype Ω] {α β : Type}

/-- The program with its result mapped by `f`. -/
def map (f : α → β) : SignProg m n Ω α → SignProg m n Ω β
  | ret a => ret (f a)
  | read x k => read x fun v => (k v).map f
  | write x v k => write x v (k.map f)
  | attempt μ hμ pt k => attempt μ hμ pt fun ω v => (k ω v).map f

/-- The program has no operation `write`. -/
def ReadOnly : SignProg m n Ω α → Prop
  | ret _ => True
  | read _ k => ∀ v, (k v).ReadOnly
  | write _ _ _ => False
  | attempt _ _ _ k => ∀ ω v, (k ω v).ReadOnly

/-- The expectation of `g` at the result of the program run classically against `H`: `read` and
an attempt read `H`, an attempt draws its sample from its law, and `write` updates `H`. -/
def expect (g : α → ℝ≥0∞) : SignProg m n Ω α → (Fin m → Fin n) → ℝ≥0∞
  | ret a, _ => g a
  | read x k, H => (k (H x)).expect g H
  | write x v k, H => k.expect g (Function.update H x v)
  | attempt μ _ pt k, H => ∑ ω, (μ ω : ℝ≥0∞) * (k ω (H (pt ω))).expect g H

/-- Mapping the result does not change the number of operations. -/
@[simp]
theorem ops_map (f : α → β) (p : SignProg m n Ω α) : (p.map f).ops = p.ops := by
  induction p with
  | ret a => rfl
  | read x k ih => simp [map, ops, ih]
  | write x v k ih => simp [map, ops, ih]
  | attempt μ hμ pt k ih => simp [map, ops, ih]

/-- Mapping the result keeps sparsity. -/
theorem sparse_map (f : α → β) (ε : ℝ≥0) (p : SignProg m n Ω α) (hp : p.Sparse ε) :
    (p.map f).Sparse ε := by
  induction p with
  | ret a => simp_all [map, Sparse]
  | read x k ih => simp_all [map, Sparse]
  | write x v k ih => simp_all [map, Sparse]
  | attempt μ hμ pt k ih => simp_all [map, Sparse]

/-- A result of the mapped program is the image of a result of the program. -/
theorem yields_map (f : α → β) (p : SignProg m n Ω α) (b : β) (h : (p.map f).Yields b) :
    ∃ a, p.Yields a ∧ b = f a := by
  induction p with
  | ret a => grind [map, Yields]
  | read x k ih => grind [map, Yields]
  | write x v k ih => grind [map, Yields]
  | attempt μ hμ pt k ih => grind [map, Yields]

/-- Mapping the result keeps a program without `write` without `write`. -/
theorem readOnly_map (f : α → β) (p : SignProg m n Ω α) (hp : p.ReadOnly) : (p.map f).ReadOnly := by
  induction p with
  | ret a => simp [map, ReadOnly]
  | read x k ih => simp_all [map, ReadOnly]
  | write x v k ih => simp_all [ReadOnly]
  | attempt μ hμ pt k ih => simp_all [map, ReadOnly]

end SignProg

/-! ## The signer with fresh coins and Sign to Prog -/

section Fresh

variable {m n c a T wd : ℕ} [NeZero n]

variable (G : Protocol)

/-- The entries of the attempt of the message `μ` with the coins `r` read by operations `read` of
a signer program, followed by `k` at the values: with `j` entries left, the entry `G.μ - j` is
read at its point from the values before it. -/
def entriesS (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α : Type} (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α) :
    ℕ → (Fin G.μ → G.Ch) → SignProg m n G.Rand α
  | 0, v => k v
  | j + 1, v =>
    if h : G.μ - (j + 1) < G.μ then
      .read (eX (G.key x w' μ r v ⟨G.μ - (j + 1), h⟩)) fun y =>
        entriesS x w' μ r eX eY k j (Function.update v ⟨G.μ - (j + 1), h⟩ (eY.symm y))
    else k v

/-- The default values of an attempt before its entries are obtained. -/
def vals₀ : Fin G.μ → G.Ch := fun _ => Classical.arbitrary G.Ch

variable [NeZero G.μ]

/-- The signing attempt of the message `μ` with fresh coins as a signer program: it draws the
coins `r` uniformly and obtains the value of entry `0` at its point, reads the other entries, and
returns the answer of the attempt. -/
def protoAttProg (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) : SignProg m n G.Rand (Option G.Sig) :=
  .attempt (cardLaw G.Rand) (cardLaw_sum G.Rand) (fun r => eX (G.key x w' μ r (vals₀ G) 0))
    fun r y => entriesS G x w' μ r eX eY (fun v => .ret (G.sign x w' μ r v)) (G.μ - 1)
      (Function.update (vals₀ G) 0 (eY.symm y))

/-- The signer of `G` with fresh coins at the key `(x, w')`, as the rounds of an adaptive signer
(`signerRound`): a repeated tag is answered from the record. -/
def protoSigner (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (s : SignerState c a)
    (y : Fin c) : SignProg m n G.Rand (SignerState c a × Fin a) :=
  signerRound eQ eA (fun μ f => (protoAttProg G x w' eX eY μ).map f) .ret none s y

/-- **Sign** for `G`: the reading challenger of `protoSigner` with `k` signing calls. -/
def protoSignSys (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (k : ℕ) :
    QSys (Fin ((n + 1) ^ m)) (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * wd) :=
  signSys ((fun _ => none), k) (protoSigner G x w' eX eY eQ eA)

/-- **Prog** for `G`: the programming challenger of `protoSigner` with `k` signing calls. -/
def protoProgSys (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (k : ℕ) :
    QSys (Fin ((n + 1) ^ m)) (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * wd) :=
  progSys ((fun _ => none), k) (protoSigner G x w' eX eY eQ eA)

omit [NeZero n] [NeZero G.μ] in
/-- The reads of `entriesS` add at most one operation per entry left. -/
theorem entriesS_ops_le (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α : Type} (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α)
    (hk : ∀ v, (k v).ops = 0) : ∀ j v, (entriesS G x w' μ r eX eY k j v).ops ≤ j := by
  intro j
  induction j with
  | zero => intro v; simp [entriesS, hk]
  | succ j ih =>
    intro v
    simp only [entriesS]
    split_ifs
    · simp only [SignProg.ops]
      exact Nat.succ_le_succ (Finset.sup_le fun _ _ => ih _)
    · simp [hk]

omit [NeZero n] [NeZero G.μ] in
/-- `entriesS` has no attempt, so it is sparse when its continuation is. -/
theorem entriesS_sparse (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α : Type} (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α) (ε : ℝ≥0)
    (hk : ∀ v, (k v).Sparse ε) : ∀ j v, (entriesS G x w' μ r eX eY k j v).Sparse ε := by
  intro j
  induction j with
  | zero => simpa [entriesS] using hk
  | succ j ih =>
    intro v
    simp only [entriesS]
    split_ifs
    · simpa [SignProg.Sparse] using fun _ => ih _
    · simp_all

omit [NeZero n] in
/-- The attempt of `protoAttProg` and the reads of its other entries make at most `G.μ`
operations. -/
theorem protoAttProg_ops_le (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) : (protoAttProg G x w' eX eY μ).ops ≤ G.μ := by
  have hμ := NeZero.pos G.μ
  simp only [protoAttProg, SignProg.ops]
  have hs := Finset.sup_le (s := Finset.univ) (f := fun p : G.Rand × Fin n =>
    (entriesS G x w' μ p.1 eX eY (fun v => .ret (G.sign x w' μ p.1 v)) (G.μ - 1)
      (Function.update (vals₀ G) 0 (eY.symm p.2))).ops) fun p _ =>
    entriesS_ops_le G x w' μ p.1 eX eY _ (fun _ => rfl) (G.μ - 1) _
  omega

omit [NeZero n] in
/-- `protoAttProg` is sparse when the point of entry `0` has probability at most `ε` at every
point. -/
theorem protoAttProg_sparse (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (ε : ℝ≥0)
    (hε : ∀ z, ∑ r, (cardLaw G.Rand r : ℝ) *
      (if eX (G.key x w' μ r (vals₀ G) 0) = z then 1 else 0) ≤ ε) :
    (protoAttProg G x w' eX eY μ).Sparse ε :=
  ⟨hε, fun r _ => entriesS_sparse G x w' μ r eX eY
    (fun v => .ret (G.sign x w' μ r v)) ε (fun _ => trivial) _ _⟩

/-- **Sign to Prog for the protocol signer.** If the point of entry `0` of an attempt has
probability at most `ε` at every point for every message, the acceptance probabilities of an
environment with `T'` activations against Sign and Prog with `k` signing calls differ by at
most `μ k · 2 √((T' + μ k) ε)`, `μ` the number of entries of an attempt. -/
theorem protoSignToProg_le {ζ : Type} (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (k : ℕ)
    (ε : ℝ≥0) (hε : ∀ μ z, ∑ r, (cardLaw G.Rand r : ℝ) *
      (if eX (G.key x w' μ r (vals₀ G) 0) = z then 1 else 0) ≤ ε)
    (Z : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * wd)) :
    absDiff (viewAcc (protoSignSys (wd := wd) G x w' eX eY eQ eA k) Z)
        (viewAcc (protoProgSys (wd := wd) G x w' eX eY eQ eA k) Z) ≤
      ((G.μ * k : ℕ) : ℝ≥0∞) * reprogCost ε (Z.strat.rounds + G.μ * k) := by
  refine signToProg_le (w := wd) _ _ ε ?_ (fun s : SignerState c a => G.μ * s.2) ?_ Z
  · intro s y
    unfold protoSigner signerRound
    split
    · exact trivial
    · split_ifs
      · exact trivial
      · exact SignProg.sparse_map _ ε _ (protoAttProg_sparse G x w' eX eY _ ε (hε _))
  · intro s y r hr
    rcases hs : s.1 y with _ | b
    · by_cases h0 : s.2 = 0
      · simp only [protoSigner, signerRound, hs, h0, ↓reduceIte, SignProg.Yields] at hr ⊢
        subst hr
        simp [SignProg.ops, h0]
      · simp only [protoSigner, signerRound, hs, h0, ↓reduceIte] at hr ⊢
        obtain ⟨o, -, ho⟩ := SignProg.yields_map _ _ r hr
        subst ho
        have hops := protoAttProg_ops_le G x w' eX eY (eQ.symm y).1
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [SignProg.ops_map, hj]
        simp only [Nat.succ_sub_one]
        grind
    · simp only [protoSigner, signerRound, hs, SignProg.Yields] at hr ⊢
      subst hr
      simp [SignProg.ops]

end Fresh

/-! ## Lifting classical facts about signer programs to views -/

section Lifting

variable {m n w c a : ℕ} [NeZero n] {σ ζ : Type}

/-- Signer programs with equal runs give equal classical challengers. -/
theorem chalRW_congr (s₀ : σ) (sig sig' : σ → Fin c → RWProg m n (σ × Fin a))
    (h : ∀ s y H, (sig s y).run H = (sig' s y).run H) (H : Fin m → Fin n) :
    chalRW (w := w) s₀ sig H = chalRW s₀ sig' H := by
  simp only [chalRW, h]

/-- Signer programs with equal runs give compressed challengers with equal views. -/
theorem viewAcc_cmpSys_congr (s₀ : σ) (sig sig' : σ → Fin c → RWProg m n (σ × Fin a))
    (h : ∀ s y H, (sig s y).run H = (sig' s y).run H)
    (Z : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (cmpSys (w := w) s₀ sig) Z = viewAcc (cmpSys (w := w) s₀ sig') Z := by
  rw [view_cmpSys_eq_avg, view_cmpSys_eq_avg]
  simp only [chalRW_congr s₀ sig sig' h]

omit [NeZero n] in
/-- **Close steps with a potential.** If, at every state `t` and event `e`, the distance of the
steps of `R` and `I` plus the potential `V k` at every state that `I` reaches is at most
`V (k + 1) t`, the acceptance probabilities of an environment with `T` activations against the
two systems with the same start differ by at most `V T` at the initial state. -/
theorem absDiff_viewAcc_le_potential {H τ E O : Type} [Fintype H] [DecidableEq H] {d : ℕ}
    (R I : QSys H τ E O d) (Z : QStratAcc ζ E O d) (V : ℕ → τ → ℝ≥0∞)
    (hV : ∀ k t e, sidist (R.step t e) (I.step t e) +
      ⨆ (p : τ × O) (_ : (I.step t e).branch p ≠ 0), V k p.1 ≤ V (k + 1) t)
    (hinit : R.init = I.init) (hreg : R.initReg = I.initReg) :
    absDiff (viewAcc R Z) (viewAcc I Z) ≤ V Z.strat.rounds R.init := by
  refine (absDiff_viewAcc_le_sidist R I Z).trans ?_
  exact sidist_qview_le_graded R I Z.strat (fun _ => Set.univ) (fun N _ _ => N)
    (fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun k _ t => V k t)
    (fun k _ t e => le_trans (add_le_add (sidistOn_le_sidist _ _ _) le_rfl) (hV k t e))
    hinit hreg 0 trivial

omit [NeZero n] in
/-- A weighted sum of values at most `1` is at most its part over the set `S` plus the weight of
the complement of `S`. -/
theorem avg_le_avg_good_add {ι : Type} [Fintype ι] [DecidableEq ι] (p f : ι → ℝ≥0∞)
    (S : Finset ι) (hf : ∀ i, f i ≤ 1) :
    ∑ i, p i * f i ≤ ∑ i ∈ S, p i * f i + ∑ i ∈ Sᶜ, p i := by
  rw [← Finset.sum_add_sum_compl S]
  gcongr with i
  exact mul_le_of_le_one_right' (hf i)

/-- The average over oracles of the view against the classical challengers is at most the average
over the good oracles `S` plus the weight of the others. -/
theorem avg_viewAcc_chalRW_le_good (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (Z : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (S : Finset (Fin m → Fin n)) :
    ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ * viewAcc (chalRW (w := w) s₀ sig H) Z ≤
      ∑ H ∈ S, ((n : ℝ≥0∞) ^ m)⁻¹ * viewAcc (chalRW (w := w) s₀ sig H) Z +
        ∑ _H ∈ Sᶜ, ((n : ℝ≥0∞) ^ m)⁻¹ :=
  avg_le_avg_good_add _ _ S fun _ => CPComp.prTrue_le_one _ _

end Lifting

/-! ## A reading signer with fresh coins against the classical challengers of a uniform function -/

open _root_.Quantum

namespace SignProg

variable {m n d : ℕ} {Ω : Type} [Fintype Ω] {α : Type}

/-- The classical run of a signer program against the function `H` on a register of dimension
`d`: `read` and an attempt read `H`, an attempt draws its sample from its law, and `write`
updates `H`. -/
def runC (H : Fin m → Fin n) : SignProg m n Ω α → CPComp d α
  | ret a => CPComp.qpure a
  | read x k => runC H (k (H x))
  | write x v k => runC (Function.update H x v) k
  | attempt μ hμ pt k => (sampleLaw μ hμ).bind fun ω => runC H (k ω (H (pt ω)))

omit [Fintype Ω] in
/-- The weights of a law `μ` followed by the laws `ν ω` sum to `1` on the dependent pairs. -/
theorem sigmaLaw_sum {Ω' : Ω → Type} [Fintype Ω] [∀ ω, Fintype (Ω' ω)] (μ : Ω → ℝ≥0)
    (hμ : ∑ ω, μ ω = 1) (ν : ∀ ω, Ω' ω → ℝ≥0) (hν : ∀ ω, ∑ ω', ν ω ω' = 1) :
    ∑ q : (ω : Ω) × Ω' ω, μ q.1 * ν q.1 q.2 = 1 := by
  simp only [Fintype.sum_sigma, ← Finset.mul_sum, hν, mul_one, hμ]

/-- A law followed by laws that depend on its sample is one law on the dependent pairs. -/
theorem sampleLaw_bind_sampleLaw {A B γ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {Ω' : Ω → Type} [∀ ω, Fintype (Ω' ω)] (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (ν : ∀ ω, Ω' ω → ℝ≥0) (hν : ∀ ω, ∑ ω', ν ω ω' = 1) (G : ∀ ω, Ω' ω → SubInstrument A B γ) :
    (sampleLaw μ hμ).bind (fun ω => (sampleLaw (ν ω) (hν ω)).bind (G ω)) =
      (sampleLaw _ (sigmaLaw_sum μ hμ ν hν)).bind fun q => G q.1 q.2 := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  rw [sampleLaw_bind_branch, sampleLaw_bind_branch, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sampleLaw_bind_branch, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [smul_smul, NNReal.coe_mul, Complex.ofReal_mul]

/-- **The classical run is a finite law.** The run of a program against `H` is a classical law
on a finite type followed by a function `F` of the sample, and the expectation of the program
against `H` is the average of `F` under that law. -/
theorem exists_runC_eq_sampleLaw (H : Fin m → Fin n) (p : SignProg m n Ω α) :
    ∃ (Ω' : Type) (_ : Fintype Ω') (ν : Ω' → ℝ≥0) (hν : ∑ ω, ν ω = 1) (F : Ω' → α),
      (∀ g, p.expect g H = ∑ ω, (ν ω : ℝ≥0∞) * g (F ω)) ∧
      ∀ {γ : Type} (K : α → CPComp d γ),
        SubInstrument.bind (p.runC H) K = (sampleLaw ν hν).bind fun ω => K (F ω) := by
  induction p generalizing H with
  | ret a =>
    refine ⟨Unit, inferInstance, fun _ => 1, by simp, fun _ => a, fun g => by simp [expect],
      fun K => ?_⟩
    rw [sampleLaw_bind_const]
    exact SubInstrument.pure_bind _ _
  | read x k ih => simpa only [runC, expect] using ih (H x) H
  | write x v k ih => simpa only [runC, expect] using ih (Function.update H x v)
  | attempt μ hμ pt k ih =>
    choose Ω' hF ν hν F hexp hrun using fun ω => ih ω (H (pt ω)) H
    refine ⟨(ω : Ω) × Ω' ω, inferInstance, fun q => μ q.1 * ν q.1 q.2, sigmaLaw_sum μ hμ ν hν,
      fun q => F q.1 q.2, fun g => ?_, fun K => ?_⟩
    · simp only [expect, hexp, Fintype.sum_sigma, Finset.mul_sum, ENNReal.coe_mul, mul_assoc]
    · simp only [runC, SubInstrument.bind_assoc, hrun]
      exact sampleLaw_bind_sampleLaw μ hμ ν hν _

end SignProg

section FreshAvg

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω : Type} [Fintype Ω]

/-- The classical challenger of a signer whose attempts draw fresh coins, at the function `H`:
a query applies the standard oracle of `H`, and a round runs the signer program classically
against `H` (`SignProg.runC`). -/
def rndSys (H : Fin m → Fin n) (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) :
    QSys Unit σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := ()
  step s e := relabel (Equiv.prodPUnit _).symm (match e with
    | .query => CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (s, .done)
    | .round y => CPComp.qbind ((sig s y).runC H) fun r => CPComp.qpure (r.1, .answer r.2))

open CatCrypt.Quantum.OpenSystem (frameLeft)

/-- A signing attempt on the decompressed database: it draws `ω` from `μ` and reads the
standard database at the point `pt ω`. -/
def signAttP (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pt : Ω → Fin m) :
    SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Ω × Fin n) :=
  (sampleLaw μ hμ).bind fun ω => (frameLeft (readOpP (pt ω)) (Fin (m * n * w))).bind fun c =>
    SubInstrument.pure (ω, truncEntry n c)

/-- The run of a signer program on the decompressed database: `read` and `write` are the
operations on the standard database, and an attempt is `signAttP`. -/
def execP {α : Type} : SignProg m n Ω α →
    SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) α
  | .ret a => SubInstrument.pure a
  | .read x k => (frameLeft (readOpP x) (Fin (m * n * w))).bind fun c => execP (k (truncEntry n c))
  | .write x v k => (frameLeft (writeOpP x v) (Fin (m * n * w))).bind fun _ => execP k
  | .attempt μ hμ pt k => (signAttP μ hμ pt).bind fun r => execP (k r.1 r.2)

/-- Sampling followed by decompression-conjugate continuations is decompression-conjugate. -/
theorem decConj_sampleLaw {α : Type} (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    {Y Y' : Ω → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α} (h : ∀ ω, DecConj (Y ω) (Y' ω)) :
    DecConj ((sampleLaw μ hμ).bind Y) ((sampleLaw μ hμ).bind Y') := by
  have hY : Y' = fun ω => (decompL m n w).bind fun _ => (Y ω).bind fun r =>
      (decompL m n w).bind fun _ => SubInstrument.pure r := funext h
  unfold DecConj
  rw [hY, sampleLaw_bind_comm]
  simp only [SubInstrument.bind_assoc]

omit [NeZero n] in
/-- Sampling followed by continuations that commute with dephasing commutes with dephasing. -/
theorem dephComm_sampleLaw {α : Type} (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    {Y : Ω → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) α}
    (h : ∀ ω, DephComm (Fin (m * n * w)) _ (Y ω)) :
    DephComm (Fin (m * n * w)) _ ((sampleLaw μ hμ).bind Y) := by
  rw [← sampleLaw_frame (A := Fin (m * n * w)) μ hμ (Fin ((n + 1) ^ m))]
  exact DephComm.bind (dephComm_frame _) h

/-- The decompressed attempt is the compressed attempt conjugated by decompression. -/
theorem signAttP_decConj (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pt : Ω → Fin m) :
    DecConj (m := m) (n := n) (w := w) (signAttP μ hμ pt) (signAtt (m * n * w) μ hμ pt) :=
  decConj_sampleLaw μ hμ fun ω => DecConj.bind (readOp_decConj (pt ω)) fun _ => decConj_pure _

/-- The decompressed run of a signer program is its compressed run conjugated by
decompression. -/
theorem execP_decConj {α : Type} (p : SignProg m n Ω α) :
    DecConj (m := m) (n := n) (w := w) (execP (w := w) p) (p.exec (signAtt (m * n * w))) := by
  induction p with
  | ret r => exact decConj_pure r
  | read x k ih => exact DecConj.bind (readOp_decConj x) fun c => ih (truncEntry n c)
  | write x v k ih => exact DecConj.bind (writeOp_decConj x v) fun _ => ih
  | attempt μ hμ pt k ih => exact DecConj.bind (signAttP_decConj μ hμ pt) fun r => ih r.1 r.2

/-- The decompressed run of a program without `write` commutes with dephasing the database. -/
theorem execP_dephComm {α : Type} (p : SignProg m n Ω α) (hp : p.ReadOnly) :
    DephComm (Fin (m * n * w)) _ (execP (w := w) p) := by
  induction p with
  | ret r => exact DephComm.pure r
  | read x k ih => exact DephComm.bind (readOpP_dephComm x) fun c => ih _ (hp _)
  | write x v k ih => exact hp.elim
  | attempt μ hμ pt k ih =>
    exact DephComm.bind (dephComm_sampleLaw μ hμ fun ω =>
      DephComm.bind (readOpP_dephComm (pt ω)) fun _ => DephComm.pure _) fun r => ih r.1 r.2 (hp _ _)

/-- The reading challenger on the decompressed database. -/
def purSignSys (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step s e := match e with
    | .query => (stdQuery m n w).bind fun _ => SubInstrument.pure (s, .done)
    | .round y => (execP (sig s y)).bind fun r => SubInstrument.pure (r.1, .answer r.2)

/-- The joint run of an environment with the decompressed reading challenger is its run with the
reading challenger conjugated by decompression. -/
theorem qloop_decConj_sign (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ),
      DecConj (qloop (purSignSys (w := w) s₀ sig) Z k q)
        (qloop (signSys (w := w) s₀ sig) Z k q) := by
  intro k
  induction k with
  | zero => intro q; exact decConj_pure q
  | succ k ih =>
    intro q
    rw [qloop, qloop]
    refine DecConj.bind (decConj_frame _) fun e => DecConj.bind ?_
      fun p => DecConj.bind (decConj_frame _) fun z => ih (z, p.1)
    rcases e with ⟨z', _ | y⟩
    · exact DecConj.bind query_decConj fun _ => decConj_pure _
    · exact DecConj.bind (execP_decConj _) fun _ => decConj_pure _

/-- For a signer without `write`, the joint run with the decompressed reading challenger
commutes with dephasing the database. -/
theorem qloop_dephComm_sign (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ),
      DephComm (Fin (m * n * w)) _ (qloop (purSignSys (w := w) s₀ sig) Z k q) := by
  intro k
  induction k with
  | zero => intro q; exact DephComm.pure q
  | succ k ih =>
    intro q
    rw [qloop]
    refine DephComm.bind (dephComm_frame _) fun e => ?_
    refine DephComm.bind ?_ fun p => DephComm.bind (dephComm_frame _) fun z => ih (z, p.1)
    rcases e with ⟨z', _ | y⟩
    · exact DephComm.bind stdQuery_dephComm fun _ => DephComm.pure _
    · exact DephComm.bind (execP_dephComm _ (hro _ _)) fun _ => DephComm.pure _

omit [NeZero n] in
/-- Preparing a basis state commutes with sampling. -/
theorem appendBasis_sampleLaw {β C : Type} [Fintype C] (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (D : Fin ((n + 1) ^ m))
    (g : Ω → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m)) C β) :
    (appendBasis D).bind (fun _ => (sampleLaw μ hμ).bind g) =
      (sampleLaw μ hμ).bind fun ω => (appendBasis D).bind fun _ => g ω := by
  rw [sampleLaw_bind_comm]

/-- From the database of `H`, the decompressed run of a program without `write` is its
classical run against `H`, and the database stays that of `H`. -/
theorem appendBasis_execP {α β C : Type} [Fintype C] (p : SignProg m n Ω α)
    (hp : p.ReadOnly) (H : Fin m → Fin n)
    (g : α → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m)) C β) :
    (appendBasis (dbOf m n H)).bind (fun _ => (execP (w := w) p).bind g) =
      SubInstrument.bind (p.runC H) fun r => (appendBasis (dbOf m n H)).bind fun _ => g r := by
  induction p with
  | ret r => simp only [execP, SignProg.runC, CPComp.qpure, SubInstrument.pure_bind]
  | read x k ih =>
    rw [execP, SubInstrument.bind_assoc, readOpP,
      appendBasis_frameLeft_ofKraus _ _ _ _ _ (readP_conj_dbOf H x)]
    simp only [truncEntry_castSucc, SignProg.runC]
    exact ih (H x) (hp _)
  | write x v k ih => exact hp.elim
  | attempt μ hμ pt k ih =>
    simp only [execP, signAttP, SignProg.runC, SubInstrument.bind_assoc]
    rw [appendBasis_sampleLaw]
    refine congrArg (SubInstrument.bind _) (funext fun ω => ?_)
    rw [readOpP, appendBasis_frameLeft_ofKraus _ _ _ _ _ (readP_conj_dbOf H (pt ω))]
    simp only [truncEntry_castSucc, SubInstrument.pure_bind]
    exact ih ω (H (pt ω)) (hp _ _)

/-- A step of the decompressed reading challenger from the database of `H` is the step of the
classical challenger of `H` followed by the database of `H`. -/
theorem purSignSys_step_sim (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (u : σ) (e : QROMEvent c) :
    (appendBasis (dbOf m n H)).bind (fun _ => (purSignSys (w := w) s₀ sig).step u e) =
      (relabel (Equiv.prodPUnit (Fin (m * n * w))) ((rndSys (w := w) H s₀ sig).step u e)).bind
        fun p => (appendBasis (dbOf m n H)).bind fun _ => SubInstrument.pure (p.1, p.2) := by
  have hC : relabel (Equiv.prodPUnit (Fin (m * n * w))) ((rndSys (w := w) H s₀ sig).step u e) =
      match e with
      | .query => CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
          CPComp.qpure (u, QROMOut.done)
      | .round y => CPComp.qbind ((sig u y).runC H) fun r => CPComp.qpure (r.1, .answer r.2) := by
    rw [rndSys, relabel_relabel, Equiv.symm_trans_self, relabel_refl]
  rw [hC]
  cases e with
  | query =>
    change (appendBasis _).bind (fun _ => (stdQuery m n w).bind fun _ =>
      SubInstrument.pure (u, QROMOut.done)) = _
    rw [appendBasis_stdQuery, dbFun_dbOf]
    simp only [CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  | round y =>
    change (appendBasis _).bind (fun _ => (execP (sig u y)).bind fun r =>
      SubInstrument.pure (r.1, QROMOut.answer r.2)) = _
    rw [appendBasis_execP _ (hro u y)]
    simp only [CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- The view against the classical challenger of `H` is the run of the decompressed reading
challenger from the database of `H`, with the database discarded. -/
theorem qview_rndSys (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qview (rndSys (w := w) H s₀ sig) Z =
      (appendBasis (dbOf m n H)).bind fun _ =>
        (qloop (purSignSys (w := w) s₀ sig) Z Z.rounds (Z.init, s₀)).bind fun q =>
          discardRight.bind fun _ => SubInstrument.pure q.1 := by
  have hsim := qloop_sim (purSignSys (w := w) s₀ sig) (rndSys (w := w) H s₀ sig) Z
    (fun _ => dbOf m n H) id (fun u e => purSignSys_step_sim s₀ sig hro H u e) Z.rounds Z.init s₀
  have h2 := congrArg (fun X => X.bind fun q => discardRight.bind fun _ =>
    SubInstrument.pure (A := Fin (m * n * w)) q.1) hsim
  simp only [id, SubInstrument.bind_assoc, SubInstrument.pure_bind,
    appendBasis_bind_discardRight] at h2
  have h3 := appendBasis_unit_discard (relabel (Equiv.prodPUnit (Fin (m * n * w)))
    (qloop (rndSys (w := w) H s₀ sig) Z Z.rounds (Z.init, s₀)))
    (fun q => SubInstrument.pure q.1)
  rw [relabel_relabel, Equiv.self_trans_symm, relabel_refl] at h3
  rw [h2, ← h3]
  rfl

/-- **The reading challenger samples a random function.** For a signer without `write`, the
view of an environment against the reading challenger is the view against the classical
challenger of a uniformly random function with fresh coins. -/
theorem qview_signSys_eq_sample (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qview (signSys (w := w) s₀ sig) Z =
      (CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind fun H =>
        qview (rndSys (w := w) H s₀ sig) Z := by
  simp only [qview_rndSys s₀ sig hro]
  rw [← appendBasis_decompL_discardRight (w := w) (fun r => (appendBasis r).bind fun _ =>
    (qloop (purSignSys (w := w) s₀ sig) Z Z.rounds (Z.init, s₀)).bind fun q =>
      discardRight.bind fun _ => SubInstrument.pure q.1)]
  have hD := qloop_dephComm_sign (w := w) s₀ sig hro Z Z.rounds (Z.init, s₀)
  unfold DephComm at hD
  have hY : ((qloop (purSignSys (w := w) s₀ sig) Z Z.rounds (Z.init, s₀)).bind fun q =>
        discardRight.bind fun _ => SubInstrument.pure q.1) =
      (frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).bind fun _ =>
        (qloop (purSignSys (w := w) s₀ sig) Z Z.rounds (Z.init, s₀)).bind fun q =>
          discardRight.bind fun _ => SubInstrument.pure q.1 := by
    calc _ = (qloop (purSignSys (w := w) s₀ sig) Z Z.rounds (Z.init, s₀)).bind (fun q =>
          (frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).bind fun _ =>
            discardRight.bind fun _ => SubInstrument.pure q.1) := by
          simp only [dephase_bind_discardRight]
      _ = _ := by
          rw [← SubInstrument.bind_assoc, hD]
          simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
  unfold qview
  change (appendBasis (dbEmptyIdx m n)).bind (fun _ =>
    (qloop (signSys (w := w) s₀ sig) Z Z.rounds (Z.init, s₀)).bind fun q =>
      discardRight.bind fun _ => SubInstrument.pure q.1) = _
  rw [qloop_decConj_sign s₀ sig Z Z.rounds (Z.init, s₀)]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, decompL_bind_discardRight]
  conv_lhs => rw [hY, frameLeft_dephase_eq]
  simp only [SubInstrument.bind_assoc]

/-- **The reading challenger samples a random function.** For a signer without `write`, the
acceptance probability of an environment against the reading challenger is the average, over a
uniform function `H`, of its acceptance probability against the classical challenger of `H`
with fresh coins. -/
theorem viewAcc_signSys_eq_avg_rndSys (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a))
    (hro : ∀ s y, (sig s y).ReadOnly) (Z : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (signSys (w := w) s₀ sig) Z =
      ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ * viewAcc (rndSys (w := w) H s₀ sig) Z := by
  have h := CPComp.prTrue_sample_uniform_bind (d := m * n * w) (α := Fin m → Fin n)
    (fun H => CPComp.qbind (qview (rndSys (w := w) H s₀ sig) Z.strat) Z.post) Z.init
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  unfold viewAcc
  rw [qview_signSys_eq_sample s₀ sig hro, ← h]
  simp only [CPComp.qbind, CPComp.bind_eq_qbind, SubInstrument.bind_assoc]

omit [NeZero n] in
/-- A program whose result law against `H` is the law of `out ω` at uniform `ω` runs as a
uniform draw of `ω` followed by `out ω`. -/
theorem runC_bind_eq_sampleLaw {d : ℕ} {Co β γ : Type} [Fintype Co] [Nonempty Co]
    (p : SignProg m n Ω β) (H : Fin m → Fin n) (out : Co → β)
    (hout : ∀ g, p.expect g H = ∑ ω, (cardLaw Co ω : ℝ≥0∞) * g (out ω))
    (K : β → CPComp d γ) :
    CPComp.qbind (p.runC H) K =
      (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω => K (out ω) := by
  obtain ⟨Ω', _, ν, hν, F, hexp, hrun⟩ := p.exists_runC_eq_sampleLaw (d := d) H
  change SubInstrument.bind (p.runC H) K = _
  rw [hrun]
  exact sampleLaw_bind_comp_eq ν hν _ (cardLaw_sum Co) F out
    (fun g => (hexp g).symm.trans (hout g)) K

end FreshAvg

section FSBridge

variable {m n : ℕ} {Msg : Type} (P : Sigma)

/-- The attempts of the Fiat–Shamir-with-aborts signer with a returning continuation are the
attempts with the identity continuation, mapped. -/
theorem fsAttProg_ret_eq_map (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (μ : Msg) {α : Type} (f : Option (P.Ch × P.Resp) → α) (κ : ℕ) :
    fsAttProg P x w eX eY μ (fun o => .ret (f o)) κ =
      (fsAttProg P x w eX eY μ .ret κ).map f := by
  induction κ with
  | zero => rfl
  | succ κ ih => simp only [fsAttProg, SignProg.map, ih]; grind [SignProg.map]

/-- The attempts of the Fiat–Shamir-with-aborts signer do not write the oracle. -/
theorem fsAttProg_readOnly (x : P.Stmt) (w : P.Wit) (eX : Msg × P.Com ≃ Fin m)
    (eY : P.Ch ≃ Fin n) (μ : Msg) (κ : ℕ) :
    (fsAttProg P x w eX eY μ .ret κ).ReadOnly := by
  induction κ with
  | zero => trivial
  | succ κ ih => intro r v; grind [SignProg.ReadOnly]

/-- The Fiat–Shamir-with-aborts signer is `signerRound` of its attempts, mapped. -/
theorem fsSigner_eq_signerRound {c a T : ℕ} (x : P.Stmt) (w : P.Wit)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a) (κ : ℕ) :
    fsSigner P x w eX eY eQ eA κ =
      signerRound eQ eA (fun μ f => (fsAttProg P x w eX eY μ .ret κ).map f) .ret none := by
  funext s y
  simp only [fsSigner, fsAttProg_ret_eq_map]

end FSBridge

end CatCrypt.Quantum.QROM

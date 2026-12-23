/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStratRead

/-!
# The strategy game of a Fiat–Shamir protocol as a view of the reading challenger

For a Fiat–Shamir protocol `G`, the forger's strategy followed by the reads of the verifier is
the environment `cmaEnv`. The protocol signer only reads the oracle (`protoSigner_readOnly`), so
the winning probability of a strategy in the game of `protoSig G` with fresh coins is the
acceptance of `cmaEnv` against the reading challenger (`prForgeStrat_protoSig_eq_viewAcc`), and
the strategy advantage is the key average of the view against `protoSignSys`
(`qEUFCMAStrat_protoSig_eq_signSys`).

## Main definitions

* `cmaEnv` — the forger followed by the reads of the verifier

## Main results

* `protoSigner_readOnly` — the protocol signer only reads the oracle
* `prForgeStrat_protoSig_eq_viewAcc` — the game as a view of the reading challenger
* `avg_rndSys_protoSigner_eq_signSys`, `qEUFCMAStrat_protoSig_eq_signSys` — the strategy
  advantage as a key average of views against `protoSignSys`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The strategy game of a protocol as a view of the reading challenger -/

section Generic

variable {m n w c a T : ℕ} [NeZero n] [NeZero w] {ζ : Type} (G : Protocol)

/-- The forger `Z` of the strategy game of `protoSig G` at the statement `x` as an environment
whose acceptance does not read the oracle table: the logged strategy, the measurement of the
forgery beside the log, `G.V` reads of the oracle at the points of the verifier, and the test
of the verifier on the values read together with the freshness of the message. -/
def cmaEnv (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (forge : ζ → CPComp (m * n * w) (G.Msg × G.Sig)) (x : G.Stmt) :
    QStratAcc (ReadSt (ζ × List (Fin c)) ((G.Msg × G.Sig) × List (Fin c)) n) (QROMEvent c)
      (QROMOut a) (m * n * w) :=
  ⟨readStrat (loggedStrat Z)
      (fun s => CPComp.qbind (forge s.1) fun f => CPComp.qpure (f, s.2))
      (fun g l => eX (G.vkey x g.1.1 g.1.2 (l.map eY.symm))) G.V, ρ,
    readPost (fun s => CPComp.qbind (forge s.1) fun f => CPComp.qpure (f, s.2))
      fun g l => G.verify x g.1.1 g.1.2 (l.map eY.symm) &&
        decide (∀ y ∈ g.2, (eQ.symm y).1 ≠ g.1.1)⟩

/-- Unfolding lemma of `cmaEnv`: the environment `cmaEnv` has the activations of the forger and
the reads of the verifier. -/
theorem cmaEnv_rounds (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (forge : ζ → CPComp (m * n * w) (G.Msg × G.Sig)) (x : G.Stmt) :
    (cmaEnv G eX eY eQ Z ρ forge x).strat.rounds = Z.rounds + G.V := by
  rfl

variable [NeZero G.μ]

omit [NeZero n] [NeZero G.μ] in
/-- The entries of an attempt read the oracle without writing it when the continuation does not
write. -/
theorem entriesS_readOnly (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) {α : Type} (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α)
    (hk : ∀ v, (k v).ReadOnly) (j : ℕ) (v : Fin G.μ → G.Ch) :
    (entriesS G x w' μ r eX eY k j v).ReadOnly := by
  induction j generalizing v with
  | zero => exact hk v
  | succ j ih =>
    unfold entriesS
    split
    · intro y
      exact ih _
    · exact hk v

omit [NeZero n] in
/-- The attempt of `G` with fresh coins has no operation `write`. -/
theorem protoAttProg_readOnly (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (μ : G.Msg) : (protoAttProg G x w' eX eY μ).ReadOnly := by
  intro r y
  exact entriesS_readOnly G x w' μ r eX eY (fun v => .ret (G.sign x w' μ r v))
    (fun v => trivial) _ _

omit [NeZero n] in
/-- The signer of `G` with fresh coins has no operation `write`. -/
theorem protoSigner_readOnly (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (s : SignerState c a) (y : Fin c) :
    (protoSigner G x w' eX eY eQ eA s y).ReadOnly := by
  unfold protoSigner signerRound
  split
  · trivial
  · split
    · trivial
    · exact SignProg.readOnly_map _ _ (protoAttProg_readOnly G x w' eX eY _)

/-- **The winning probability as a view.** At a key pair and an oracle, the winning probability
of a strategy against `protoSig G` is the acceptance of `cmaEnv` against the classical
challenger of the protocol signer with fresh coins. -/
theorem prForgeStrat_protoSig_eq_viewAcc (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a)
    (Z : G.Stmt → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : G.Stmt → DensityMatrix (m * n * w))
    (forge : G.Stmt → ζ → CPComp (m * n * w) (G.Msg × G.Sig)) (k : ℕ)
    (ks : G.Stmt × (G.Stmt × G.Wit)) (H : Fin m → Fin n) :
    prForgeStrat (protoSig G) eX eY eQ eA Z ρ forge k ks H =
      viewAcc (rndSys (w := w) H ((fun _ => none), k)
          (protoSigner G ks.2.1 ks.2.2 eX eY eQ eA))
        (cmaEnv G eX eY eQ (Z ks.1) (ρ ks.1) (forge ks.1) ks.1) := by
  rw [rndSys_protoSigner_eq_freshSys]
  unfold prForgeStrat cmaEnv forgeAcc
  rw [viewAcc_readStrat (freshSys (w := w) H (protoSig G) eX eY eQ eA ks.2 k)
    (coinStep (w := w) H eQ eA ((protoSig G).sign (hashOf eX eY H) ks.2)) (fun _ _ => rfl) H
    (fun _ => rfl)]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, forgeWins, protoSig_verify_hashOf]

omit [NeZero w] in
/-- The average over a uniform oracle of the views against the classical challengers of the
protocol signer is the view against the reading challenger. -/
theorem avg_rndSys_protoSigner_eq_signSys {ζ' : Type} (x : G.Stmt) (w' : G.Wit)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (eA : Option G.Sig ≃ Fin a) (k : ℕ)
    (E : QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        viewAcc (rndSys (w := w) H ((fun _ => none), k) (protoSigner G x w' eX eY eQ eA)) E =
      viewAcc (protoSignSys (wd := w) G x w' eX eY eQ eA k) E := by
  unfold protoSignSys
  rw [viewAcc_signSys_eq_avg_rndSys _ _ (protoSigner_readOnly G x w' eX eY eQ eA)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- **The strategy game as a view of the reading challenger.** -/
theorem qEUFCMAStrat_protoSig_eq_signSys (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a)
    (Z : G.Stmt → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : G.Stmt → DensityMatrix (m * n * w))
    (forge : G.Stmt → ζ → CPComp (m * n * w) (G.Msg × G.Sig)) (k : ℕ) :
    qEUFCMAStrat (protoSig G) eX eY eQ eA Z ρ forge k =
      ∑' ks, (protoSig G).keygen ks *
        viewAcc (protoSignSys (wd := w) G ks.2.1 ks.2.2 eX eY eQ eA k)
          (cmaEnv G eX eY eQ (Z ks.1) (ρ ks.1) (forge ks.1) ks.1) := by
  simp only [qEUFCMAStrat, prForgeStrat_protoSig_eq_viewAcc, avg_rndSys_protoSigner_eq_signSys]

end Generic

end CatCrypt.Quantum.QROM

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameV
public import CatCryptCore.Quantum.QROM.KEMAdvDilate
public import CatCryptCore.Quantum.QROM.RecordRoundsFinal
public import CatCryptCore.Quantum.QROM.MRGenFinalQuery

/-!
# The unitary normal form of a general EUF-CMA forger

A general forger \`A : QSigAdvGen m n w q k c a Msg PK Sig\` has, at each public key, a general
multi-round adversary \`QAdvMRGen\` (local operations completely positive and trace preserving,
any initial state), and reads its forgery from a basis state of its work register. Its game
\`qEUFCMAAdvantageGen\` averages, as \`qEUFCMAAdvantageV\` does, over the key pair, the coin table
and the oracle table the probability \`prForgeGen\`: the sum over the messages \`μ\` of the
probability that the run accepts a forgery on \`μ\` that verifies and that no round outcome
asks for a signature on \`μ\` (\`prOutAvoidMRGen\`).

The normal form \`A.normalForm : QSigAdv\` runs \`normalForm (A.run pk)\` (purification and
dilation, \`KEMAdvDilate\`) and reads the forgery of a basis state of the flattened register at
the register part \`nfBase\` of its work register.

## Main definitions

* \`padBase\`, \`dilBase\`, \`nfBase\` — the register part of an index of the register extended
  by the ancillas of the purification and of the dilation steps
* \`QAdvMR.withFinalB\` — a multi-round adversary with a diagonal final projector
* \`QSigAdvGen\`, \`QSigAdvGen.normalForm\` — the general forger and its unitary normal form
* \`prForgeGen\`, \`qEUFCMAAdvantageGen\` — the EUF-CMA game of a general forger

## Main results

* \`normalForm_final\` — the normal form tensors a diagonal final projector with \`1\`
* \`normalForm_withFinalB\` — the normal form commutes with replacing the final projector by a
  diagonal one
* \`prForgeV_normalForm\`, \`qEUFCMAAdvantageV_normalForm\` — the game of the normal form is the
  game of the general forger
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The register part of an index of the normal form -/

section Base

variable {m n : ℕ}

/-- The register part of an index of the register extended by an ancilla along \`padE\`. -/
def padBase {W D W' : ℕ} (hW : W * D = W') (i : Fin (m * n * W')) : Fin (m * n * W) :=
  ((finProdEquiv (m * n * W) D).symm ((padE m n hW).symm i)).1

/-- A diagonal projector tensored with \`1\` along \`padE\` is the diagonal projector of its
predicate at the register part. -/
theorem kr_padE_diagB {W D W' : ℕ} (hW : W * D = W') (g : Fin (m * n * W) → Bool) :
    kr (padE m n hW) (diagB g) (1 : Matrix (Fin D) (Fin D) ℂ) =
      diagB fun i => g (padBase hW i) := by
  rw [← diagB_true, kr_diagB]
  simp [padBase]

/-- The register part of an index after the dilation steps at the positions of \`l\`. -/
def dilBase {α : Type} {r : ℕ} (g : ℕ → ℕ) (hg : ∀ t, g t * r = g (t + 1)) :
    (l : List α) → Fin (m * n * g l.length) → Fin (m * n * g 0)
  | [], i => i
  | _ :: l, i => dilBase g hg l (padBase (hg l.length) i)

variable (m n) in
/-- The register part \`Fin (m * n * w)\` of an index of the register of \`normalForm\`. -/
def nfBase (w q k : ℕ) (i : Fin (m * n * (w * nfDim m n w q k))) : Fin (m * n * w) :=
  padBase (dilW_zero (w * (m * n * w)) (m * n * w * (m * n * w)))
    (dilBase (dilW (w * (m * n * w)) (m * n * w * (m * n * w))) (dilW_succ _ _) (segPos k q)
      (Fin.cast (congrArg (m * n * ·) (dilW_nfDim m n w q k)).symm i))

end Base

/-! ## Diagonal final projectors of the normal form -/

section Final

variable {m n w q k c a : ℕ}

/-- \`A\` with the final projector \`diagB g\`. -/
def QAdvMR.withFinalB (A : QAdvMR m n w q k c a) (g : Fin (m * n * w) → Bool) :
    QAdvMR m n w q k c a where
  seg := A.seg
  rounds := A.rounds
  init := A.init
  final := diagB g
  final_conjTranspose := diagB_conjTranspose g
  final_mul_self := diagB_mul_self g

/-- Two multi-round adversaries with the same segments, rounds, initial state and final
projector are equal. -/
theorem QAdvMR.ext_fields {A B : QAdvMR m n w q k c a} (h₁ : A.seg = B.seg)
    (h₂ : A.rounds = B.rounds) (h₃ : A.init = B.init) (h₄ : A.final = B.final) : A = B := by
  cases A
  cases B
  simp_all

/-- Purification tensors a diagonal final projector with \`1\`. -/
theorem QAdvMRK.final_purify_diagB {W W' r : ℕ} (hW : W * (m * n * W) = W')
    (B : QAdvMRK m n W r q k c a) (g : Fin (m * n * W) → Bool) (hB : B.final = diagB g) :
    (B.purify hW).final = diagB fun i => g (padBase hW i) := by
  rw [show (B.purify hW).final = kr (padE m n hW) B.final 1 from rfl, hB, kr_padE_diagB]

/-- The dilation steps tensor a diagonal final projector with \`1\`. -/
theorem QAdvMRK.final_dilL_diagB {r : ℕ} [NeZero r] (g : ℕ → ℕ) (hg : ∀ t, g t * r = g (t + 1))
    (B : QAdvMRK m n (g 0) r q k c a) (G : Fin (m * n * g 0) → Bool) (hB : B.final = diagB G) :
    ∀ l, (B.dilL g hg l).final = diagB fun i => G (dilBase g hg l i)
  | [] => hB
  | p :: l => by
    rw [show (B.dilL g hg (p :: l)).final = kr (padE m n (hg l.length)) (B.dilL g hg l).final 1
      from rfl, QAdvMRK.final_dilL_diagB g hg B G hB l, kr_padE_diagB]
    rfl

/-- The dilation steps of two adversaries with the same local operations, rounds and initial
state have the same local operations, rounds and initial state. -/
private theorem QAdvMRK.dilL_congr {r : ℕ} [NeZero r] (g : ℕ → ℕ) (hg : ∀ t, g t * r = g (t + 1))
    (B B' : QAdvMRK m n (g 0) r q k c a) (h₁ : B'.op = B.op) (h₂ : B'.rounds = B.rounds)
    (h₃ : B'.init = B.init) :
    ∀ l, (B'.dilL g hg l).op = (B.dilL g hg l).op ∧ (B'.dilL g hg l).rounds =
      (B.dilL g hg l).rounds ∧ (B'.dilL g hg l).init = (B.dilL g hg l).init
  | [] => ⟨h₁, h₂, h₃⟩
  | p :: l => by
    obtain ⟨e₁, e₂, e₃⟩ := QAdvMRK.dilL_congr g hg B B' h₁ h₂ h₃ l
    refine ⟨?_, ?_, ?_⟩ <;> simp only [QAdvMRK.dilL, QAdvMRK.step, e₁, e₂, e₃]

/-- A cast of the work register commutes with a diagonal final projector. -/
theorem castMR_withFinalB {w₁ w₂ : ℕ} (h : w₁ = w₂) (B : QAdvMR m n w₁ q k c a)
    (G : Fin (m * n * w₁) → Bool) :
    castMR h (B.withFinalB G) =
      (castMR h B).withFinalB fun i => G (Fin.cast (congrArg (m * n * ·) h).symm i) := by
  subst h
  rfl

/-- A cast of the work register carries a diagonal final projector along the cast. -/
private theorem castMR_final_diagB {w₁ w₂ : ℕ} (h : w₁ = w₂) (B : QAdvMR m n w₁ q k c a)
    (G : Fin (m * n * w₁) → Bool) (hB : B.final = diagB G) :
    (castMR h B).final = diagB fun i => G (Fin.cast (congrArg (m * n * ·) h).symm i) := by
  subst h
  exact hB

variable [NeZero m] [NeZero n]

omit [NeZero m] [NeZero n] in
/-- The normal form of \`A\` with the final projector \`diagB g\` has the final projector
\`diagB g\` read at the register part \`nfBase\`. -/
theorem normalForm_final (A : QAdvMRGen m n w q k c a) (g : Fin (m * n * w) → Bool) :
    (normalForm (A.withFinalB g)).final = diagB fun i => g (nfBase m n w q k i) := by
  have := neZero_of_densityMatrix (A.withFinalB g).init
  have h1 : ((QAdvMRK.ofGen (A.withFinalB g)).purify (dilW_zero _ _)).final =
      diagB fun i => g (padBase (dilW_zero (w * (m * n * w)) (m * n * w * (m * n * w))) i) :=
    QAdvMRK.final_purify_diagB _ _ g rfl
  have h2 := QAdvMRK.final_dilL_diagB (dilW (w * (m * n * w)) (m * n * w * (m * n * w)))
    (dilW_succ _ _) _ _ h1 (segPos k q)
  unfold normalForm
  exact castMR_final_diagB (dilW_nfDim m n w q k) (QAdvMRK.toMR _) _ h2

omit [NeZero m] [NeZero n] in
/-- The normal form commutes with replacing the final projector by a diagonal one. -/
theorem normalForm_withFinalB (A : QAdvMRGen m n w q k c a) (g : Fin (m * n * w) → Bool) :
    normalForm (A.withFinalB g) = (normalForm A).withFinalB fun i => g (nfBase m n w q k i) := by
  have := neZero_of_densityMatrix (A.withFinalB g).init
  have h0 := neZero_of_densityMatrix A.init
  have hB := QAdvMRK.dilL_congr (dilW (w * (m * n * w)) (m * n * w * (m * n * w)))
    (dilW_succ _ _) ((QAdvMRK.ofGen A).purify (dilW_zero _ _))
    ((QAdvMRK.ofGen (A.withFinalB g)).purify (dilW_zero _ _)) rfl rfl rfl (segPos k q)
  obtain ⟨e₁, e₂, e₃⟩ := hB
  have h1 : ((QAdvMRK.ofGen (A.withFinalB g)).purify (dilW_zero _ _)).final =
      diagB fun i => g (padBase (dilW_zero (w * (m * n * w)) (m * n * w * (m * n * w))) i) :=
    QAdvMRK.final_purify_diagB _ _ g rfl
  have h2 := QAdvMRK.final_dilL_diagB (dilW (w * (m * n * w)) (m * n * w * (m * n * w)))
    (dilW_succ _ _) _ _ h1 (segPos k q)
  unfold normalForm
  refine Eq.trans ?_ (castMR_withFinalB (dilW_nfDim m n w q k) (QAdvMRK.toMR _)
    (fun j => g (padBase (dilW_zero (w * (m * n * w)) (m * n * w * (m * n * w)))
      (dilBase (dilW (w * (m * n * w)) (m * n * w * (m * n * w))) (dilW_succ _ _)
        (segPos k q) j))))
  congr 1
  refine QAdvMR.ext_fields ?_ ?_ ?_ ?_
  · simp only [QAdvMRK.toMR, QAdvMR.withFinalB, e₁]
  · simp only [QAdvMRK.toMR, QAdvMR.withFinalB, e₂]
  · simp only [QAdvMRK.toMR, QAdvMR.withFinalB, e₃]
  · exact h2

end Final

/-! ## Weighted splits of a diagonal test -/

section Split

variable {m n w q : ℕ} [NeZero n]

/-- A diagonal test whose indicator is the sum of the indicators of the tests \`Gs t\` accepts
with the sum of their acceptance probabilities. -/
private theorem prOut_withFinalB_eq_sum {ι : Type} [Fintype ι] (B : QAdv m n w q)
    (G : Fin (m * n * w) → Bool) (Gs : ι → Fin (m * n * w) → Bool)
    (hG : ∀ i, (if G i then (1 : ℝ) else 0) = ∑ t, if Gs t i then 1 else 0) (H : Fin m → Fin n) :
    prOut (B.withFinalB G) H = ∑ t, prOut (B.withFinalB (Gs t)) H := by
  have hs := prOutW_sum B Finset.univ (fun _ => 1) (fun t i => if Gs t i then 1 else 0) H
  have hv : (fun i => if G i then (1 : ℝ) else 0) =
      ∑ t, (fun _ : ι => (1 : ℝ)) t • fun i => if Gs t i then (1 : ℝ) else 0 := by
    funext i
    simp [Finset.sum_apply, hG]
  have hn : ∀ t ∈ (Finset.univ : Finset ι),
      0 ≤ prOutW B (fun i => if Gs t i then (1 : ℝ) else 0) H := fun t _ =>
    prOutW_nonneg B (fun i => by dsimp only; split_ifs <;> simp) H
  simp only [prOut_withFinalB_eq_prOutW, ← ENNReal.ofReal_sum_of_nonneg hn, hv, hs, one_mul]

end Split

/-! ## Adversaries without signing rounds -/

section Zero

variable {m n w q c a : ℕ}

/-- Without rounds the recorded adversary is the adversary with the final projector `diagB G`. -/
theorem recordMR_zero [NeZero c] (B : QAdvMR m n w q 0 c a) (G : Fin (m * n * w) → Bool) :
    recordMR B G = B.withFinalB G := by
  refine QAdvMR.ext_fields ?_ rfl rfl rfl
  exact Fin.cons_self_tail B.seg

variable [NeZero n]

/-- Without rounds no round outcome lies in `Y`, so the run accepts and avoids `Y` with the
probability with which it accepts. -/
theorem prOutAvoidMRGen_zero (A : QAdvMRGen m n w q 0 c a) (H : Fin m → Fin n)
    (f : Fin c → Fin a) (Y : Finset (Fin c)) : prOutAvoidMRGen A H f Y = prOutMRGen A H f := by
  rw [prOutMRGen_eq_ofReal]
  rfl

/-- Without rounds a diagonal final test of the flattened adversary accepts with the probability
of the adversary with that final projector. -/
theorem prOut_withFinalB_toQAdv_zero [NeZero c] (B : QAdvMR m n w q 0 c a) (f : Fin c → Fin a)
    (G : Fin (m * n * w) → Bool) (H : Fin m → Fin n) :
    prOut ((toQAdv B f).withFinalB G) H = prOutMR (B.withFinalB G) H f := by
  exact (prOut_withFinalB_toQAdv_eq B f G H).trans ((prOutMRGen_toGen _ H f).trans
    (congrArg (prOutMR · H f) (recordMR_zero B G)))

end Zero

/-! ## General forgers and their game -/

section Game

variable {m n w q k c a T : ℕ} {Msg PK SK Sig X Y : Type}

/-- A general EUF-CMA forger: per public key a general multi-round adversary, and the forgery
read from a basis state of its work register. -/
structure QSigAdvGen (m n w q k c a : ℕ) (Msg PK Sig : Type) where
  /-- The general multi-round adversary at a public key. -/
  run : PK → QAdvMRGen m n w q k c a
  /-- The forgery read from a basis state of the work register. -/
  forge : Fin (m * n * w) → Msg × Sig

/-- The unitary normal form of a general forger: \`normalForm\` of its adversary at each public
key, the forgery read at the register part \`nfBase\` of the register of a basis state of the
flattened register. -/
def QSigAdvGen.normalForm (A : QSigAdvGen m n w q k c a Msg PK Sig) :
    QSigAdv m n (w * nfDim m n w q k) q k c a T Msg PK Sig where
  run pk := QROM.normalForm (A.run pk)
  pure pk := normalForm_init_pure (A.run pk)
  forge i := A.forge (nfBase m n w q k (ancDigits m n c k i).1)

variable [NeZero m] [NeZero n] [NeZero c] [DecidableEq Msg] [Fintype Msg]

/-- The winning probability of a general forger at a key pair, an oracle table and a coin
table: the sum over the messages \`μ\` of the probability that the run, with the signing table
as round function, ends in a forgery on \`μ\` that verifies under \`H\`, on the branches on which
no round outcome asks for a signature on \`μ\`. -/
def prForgeGen (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a) (A : QSigAdvGen m n w q k c a Msg PK Sig)
    (ks : PK × SK) (H : Fin m → Fin n) (R : Msg × Fin T → S.Coins) : ℝ≥0∞ :=
  ∑ μ : Msg, prOutAvoidMRGen ((A.run ks.1).withFinalB fun b =>
      S.verify (hashOf eX eY H) ks.1 (A.forge b).1 (A.forge b).2 && decide ((A.forge b).1 = μ)) H
    (fun i => eA (S.sign (hashOf eX eY H) ks.2 (eQ.symm i).1 (R (eQ.symm i))))
    (Finset.univ.filter fun y => (eQ.symm y).1 = μ)

/-- The quantum EUF-CMA advantage of a general forger: \`prForgeGen\` averaged over the key pair,
a uniform coin table and a uniform oracle table. -/
def qEUFCMAAdvantageGen (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdvGen m n w q k c a Msg PK Sig) : ℝ≥0∞ :=
  ∑' ks, S.keygen ks * ∑ R, (Fintype.card (Msg × Fin T → S.Coins) : ℝ≥0∞)⁻¹ *
    ∑ H, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * prForgeGen S eX eY eQ eA A ks H R

omit [NeZero m] in
/-- Without signing rounds, at every key pair, oracle table and coin table the normal form wins
with the probability of the general forger. -/
theorem prForgeV_normalForm_zero (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdvGen m n w q 0 c a Msg PK Sig) (ks : PK × SK) (H : Fin m → Fin n)
    (R : Msg × Fin T → S.Coins) :
    prForgeV S eX eY eQ eA (A.normalForm (T := T)) ks H R = prForgeGen S eX eY eQ eA A ks H R := by
  let f : Fin c → Fin a := fun i =>
    eA (S.sign (hashOf eX eY H) ks.2 (eQ.symm i).1 (R (eQ.symm i)))
  let g : Msg → Fin (m * n * w) → Bool := fun μ b =>
    S.verify (hashOf eX eY H) ks.1 (A.forge b).1 (A.forge b).2 && decide ((A.forge b).1 = μ)
  have hsplit : prForgeV S eX eY eQ eA (A.normalForm (T := T)) ks H R =
      ∑ μ, prOut ((toQAdv (normalForm (A.run ks.1)) f).withFinalB
        fun i => g μ (nfBase m n w q 0 i)) H := by
    unfold prForgeV
    refine prOut_withFinalB_eq_sum _ _ _ (fun i => ?_) H
    rw [show (A.normalForm (T := T)).forge i = A.forge (nfBase m n w q 0 i) from rfl]
    by_cases hv : S.verify (hashOf eX eY H) ks.1 (A.forge (nfBase m n w q 0 i)).1
      (A.forge (nfBase m n w q 0 i)).2 = true <;> simp [g, hv]
  have hterm : ∀ μ, prOut ((toQAdv (normalForm (A.run ks.1)) f).withFinalB
      fun i => g μ (nfBase m n w q 0 i)) H = prOutAvoidMRGen ((A.run ks.1).withFinalB (g μ)) H f
        (Finset.univ.filter fun y => (eQ.symm y).1 = μ) := by
    intro μ
    exact (prOut_withFinalB_toQAdv_zero _ f _ H).trans ((congrArg (prOutMR · H f)
      (normalForm_withFinalB (A.run ks.1) (g μ)).symm).trans
      ((prOutMR_normalForm _ H f).trans (prOutAvoidMRGen_zero _ H f _).symm))
  rw [hsplit, prForgeGen]
  exact Finset.sum_congr rfl fun μ _ => hterm μ

omit [NeZero m] in
/-- Without signing rounds the quantum EUF-CMA advantage of the normal form is the advantage of
the general forger. -/
theorem qEUFCMAAdvantageV_normalForm_zero (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (A : QSigAdvGen m n w q 0 c a Msg PK Sig) :
    qEUFCMAAdvantageV S eX eY eQ eA (A.normalForm (T := T)) =
      qEUFCMAAdvantageGen S eX eY eQ eA A := by
  simp only [qEUFCMAAdvantageV, qEUFCMAAdvantageGen, prForgeV_normalForm_zero]

end Game

end CatCrypt.Quantum.QROM

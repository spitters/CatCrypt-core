/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvOver
public import CatCryptCore.Quantum.QROM.QuantumOWCPATimed
public import CatCryptCore.Crypto.MLKEM.PRFMLWETimed

/-!
# Time certificates over a reference gate set for the reductions that absorb the oracle

The reductions `tReduction`, `qRedEncF` and `qRedExtF` run a circuit of the adversary with its
oracle absorbed (`absorbOracle`). Their time theorems `tReduction.timeBound`,
`qRedEncF.timeBound` and `qRedExtF.timeBound` count the absorbed oracle as one gate of weight
one per call. Over a reference gate set `S₀` that holds, for each oracle table, a word of cost
at most `1 + h` for the oracle unitary, each call costs `1 + h`: the step time over `S₀` of a
circuit of the reduction is the constant of the time theorem plus `q * h` for `q` oracle calls
(`QAdv.StepTimeOver.absorb`). At `h = 0` the bounds are the bounds of the time theorems.

## Main results

* `tReduction.stepTimeOver` — step time `T + 1 + q * h` over `S₀`
* `qRedEncF.stepTimeOver` — step time
  `T + Fc + Va + Mv + Mt + 4 * Ss + 2 * Ra + Vd + En + Ms + 21 + Q * h` over `S₀`
* `qRedExtF.stepTimeOver` — step time `T + Fc + Ra + En + Ms + 7 + Q * h` over `S₀`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.QROM

open CatCrypt.Complexity.HandlerCost

/-- **Time of `tReduction` over a reference set.** If every circuit of the adversary has step
time `T` over `S₀` and `S₀` has a word of cost at most `1 + h` for each oracle unitary, every
circuit of the reduction has step time `T + 1 + q * h` over `S₀`. At `h = 0` the bound is the
bound `T + 1` of `tReduction.timeBound`. -/
theorem tReduction.stepTimeOver {m n w q : ℕ} {PK M C R : Type} [Fintype M] [Fintype R]
    [Nonempty R] (eM : M ≃ Fin m) (eR : R ≃ Fin n) [NeZero n] (A : TAdv m n w q PK C)
    (run : PK → C → Fin m → QAdvT m n (m * w) q) (runCost : PK → C → Fin m → ℕ) (T h : ℕ)
    (S₀ : GateSet (m * n * (m * w)))
    (hT : ∀ pk cst x, QAdv.StepTimeOver S₀ (runCost pk cst x) (run pk cst x).erase T)
    (v : (Fin m → Fin n) → List S₀.G)
    (hv : ∀ G, S₀.eval (v G) = oracleU m n (m * w) G) (hc : ∀ G, S₀.cost (v G) ≤ 1 + h)
    (G : Fin m → Fin n) (pk : PK) (cst : C) (x : Fin m) :
    QAdv.StepTimeOver S₀ ((tReduction.timed eM eR A run runCost).runCost G pk cst x)
      ((tReduction.timed eM eR A run runCost).run G pk cst x).erase (T + 1 + q * h) := by
  obtain ⟨t, ht, hA⟩ := hT pk cst x
  refine ⟨t + q * h, ?_, ?_⟩
  · simp only [tReduction.timed, tReduction.run.tree.timed]
    omega
  · simp only [tReduction.timed, tReduction.run.tree.timed, QAdvT.erase_absorb]
    exact hA.absorb G (hv G) (hc G)

end CatCrypt.Quantum.QROM

namespace CatCrypt.Crypto.MLKEM.PRFMLWE

open CatCrypt.Quantum.QROM CatCrypt.Complexity.HandlerCost

open CatCrypt.Crypto.MLKEM.PRFAuxHop (QIndAuxPrfAdv) in
/-- **Time of `qRedEncF` over a reference set.** If every circuit of the costed adversary has
step time `T` over `S₀`, the compression and the operations of the scheme cost at most `Fc`,
`Va`, `Mv`, `Mt`, `Ss`, `Ra`, `Vd`, `En`, the message choice at most `Ms`, and `S₀` has a
word of cost at most `1 + h` for each oracle unitary, then every circuit of the first hop has
step time `T + Fc + Va + Mv + Mt + 4 * Ss + 2 * Ra + Vd + En + Ms + 21 + Q * h` over `S₀`. -/
theorem qRedEncF.stepTimeOver {Sd Nc SK C KS K Hash Z Φ ι : Type} {m₁ m₂ m₃ n W Q : ℕ}
    [Fintype Φ] [Nonempty Φ] [Fintype Sd] [Nonempty Sd] [DecidableEq Z] [DecidableEq Hash]
    [NeZero n] (P : MLWE_PKE_Scheme.Params) (f : MLWE_PKE_Basic.CT P.toBasic → C)
    (fCost : MLWE_PKE_Basic.CT P.toBasic → ℕ) (g : C → MLWE_PKE_Basic.CT P.toBasic)
    (gCost : C → ℕ) (eD : Sd × Nc ≃ Fin m₃) (kg : Φ → KS → MLWE_PKE_Basic.PK P.toBasic × SK)
    (kgCost : Φ → KS → ℕ) (enc : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → C)
    (encCost : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → ℕ)
    (dec : SK → C → Option P.PT) (decCost : SK → C → ℕ) (eK : (Nc → Fin n) → KS)
    (eKCost : (Nc → Fin n) → ℕ) (hpk : MLWE_PKE_Basic.PK P.toBasic → Hash)
    (hpkCost : MLWE_PKE_Basic.PK P.toBasic → ℕ) (eG : P.PT × Hash ≃ Fin m₁)
    (eJ : Z × C ≃ Fin m₂) (eKR : K × Sd ≃ Fin n) {ΩG ΩJ ΩH ΩT ΩF : Type}
    (ΦG : ΩG → Fin m₁ → Fin n) (ΦGCost : ΩG → Fin m₁ → ℕ) (ΦJ : ΩJ → Fin m₂ → Fin n)
    (ΦJCost : ΩJ → Fin m₂ → ℕ) (ΦH : ΩH → C → K) (ΦHCost : ΩH → C → ℕ)
    (ΦT : ΩT → C → Fin n) (ΦTCost : ΩT → C → ℕ) (ΦF : ΩF → Fin m₃ → Fin n)
    (ΦFCost : ΩF → Fin m₃ → ℕ)
    (B : QIndAuxPrfAdv ι m₁ m₂ m₃ n W Q (MLWE_PKE_Basic.PK P.toBasic) C K P.PT) (b : Bool)
    (prog : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → QAdvT (m₁ + m₂ + m₃) n W Q)
    (progCost : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → ℕ)
    (vec_addCost : P.Vec → P.Vec → ℕ) (mat_vec_mulCost : P.Mat → P.Vec → ℕ)
    (mat_transposeCost : P.Mat → ℕ) (sampleShortCost : P.Seed → ℕ)
    (ring_addCost : P.R → P.R → ℕ) (vec_dotCost : P.Vec → P.Vec → ℕ)
    (m_encodeCost : P.PT → ℕ) (msgsCost : MLWE_PKE_Basic.PK P.toBasic → ι → ℕ)
    (T Fc Va Mv Mt Ss Ra Vd En Ms h : ℕ) (S₀ : GateSet ((m₁ + m₂ + m₃) * n * W))
    (hT : ∀ pk c t i, QAdv.StepTimeOver S₀ (progCost pk c t i) (prog pk c t i).erase T)
    (hF : ∀ u, fCost u ≤ Fc) (hVa : ∀ u v, vec_addCost u v ≤ Va)
    (hMv : ∀ u v, mat_vec_mulCost u v ≤ Mv) (hMt : ∀ u, mat_transposeCost u ≤ Mt)
    (hSs : ∀ u, sampleShortCost u ≤ Ss) (hRa : ∀ u v, ring_addCost u v ≤ Ra)
    (hVd : ∀ u v, vec_dotCost u v ≤ Vd) (hEn : ∀ u, m_encodeCost u ≤ En)
    (hMs : ∀ pk i, msgsCost pk i ≤ Ms) (v : (Fin (m₁ + m₂ + m₃) → Fin n) → List S₀.G)
    (hv : ∀ G, S₀.eval (v G) = oracleU (m₁ + m₂ + m₃) n W G)
    (hc : ∀ G, S₀.cost (v G) ≤ 1 + h) (pk : MLWE_PKE_Basic.PK P.toBasic)
    (s : ι × P.Seed × Z × ΩG × ΩJ × ΩH × ΩT × ΩF) :
    QAdv.StepTimeOver S₀
      (qRedEncF.tree.timed P f fCost g gCost eD kg kgCost enc encCost dec decCost eK eKCost hpk
        hpkCost eG eJ eKR ΦG ΦGCost ΦJ ΦJCost ΦH ΦHCost ΦT ΦTCost ΦF ΦFCost B b pk s prog
        progCost vec_addCost mat_vec_mulCost mat_transposeCost sampleShortCost ring_addCost
        vec_dotCost m_encodeCost msgsCost).1
      (qRedEncF.tree.timed P f fCost g gCost eD kg kgCost enc encCost dec decCost eK eKCost hpk
        hpkCost eG eJ eKR ΦG ΦGCost ΦJ ΦJCost ΦH ΦHCost ΦT ΦTCost ΦF ΦFCost B b pk s prog
        progCost vec_addCost mat_vec_mulCost mat_transposeCost sampleShortCost ring_addCost
        vec_dotCost m_encodeCost msgsCost).2.erase
      (T + Fc + Va + Mv + Mt + 4 * Ss + 2 * Ra + Vd + En + Ms + 21 + Q * h) := by
  simp only [qRedEncF.tree.timed, QAdvT.erase_absorb]
  refine (hT _ _ _ _).absorb _ (hv _) (hc _) fun t ht => ?_
  grind

open CatCrypt.Crypto.MLKEM.PRFAuxHop (QIndAuxPrfAdv) in
/-- **Time of `qRedExtF` over a reference set.** If every circuit of the costed adversary has
step time `T` over `S₀`, the compression, the ring addition, the message encoding and the
message choice cost at most `Fc`, `Ra`, `En` and `Ms`, and `S₀` has a word of cost at most
`1 + h` for each oracle unitary, then every circuit of the second hop has step time
`T + Fc + Ra + En + Ms + 7 + Q * h` over `S₀`. -/
theorem qRedExtF.stepTimeOver {Sd Nc SK C KS K Hash Z Φ ι : Type} {m₁ m₂ m₃ n W Q : ℕ}
    [Fintype Φ] [Nonempty Φ] [Fintype Sd] [Nonempty Sd] [DecidableEq Z] [DecidableEq Hash]
    [NeZero n] (P : MLWE_PKE_Scheme.Params) (f : MLWE_PKE_Basic.CT P.toBasic → C)
    (fCost : MLWE_PKE_Basic.CT P.toBasic → ℕ) (eD : Sd × Nc ≃ Fin m₃)
    (kg : Φ → KS → MLWE_PKE_Basic.PK P.toBasic × SK) (kgCost : Φ → KS → ℕ)
    (enc : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → C)
    (encCost : MLWE_PKE_Basic.PK P.toBasic → P.PT → (Nc → Fin n) → ℕ)
    (dec : SK → C → Option P.PT) (decCost : SK → C → ℕ) (eK : (Nc → Fin n) → KS)
    (eKCost : (Nc → Fin n) → ℕ) (hpk : MLWE_PKE_Basic.PK P.toBasic → Hash)
    (hpkCost : MLWE_PKE_Basic.PK P.toBasic → ℕ) (eG : P.PT × Hash ≃ Fin m₁)
    (eJ : Z × C ≃ Fin m₂) (eKR : K × Sd ≃ Fin n) {ΩG ΩJ ΩH ΩT ΩF : Type}
    (ΦG : ΩG → Fin m₁ → Fin n) (ΦGCost : ΩG → Fin m₁ → ℕ) (ΦJ : ΩJ → Fin m₂ → Fin n)
    (ΦJCost : ΩJ → Fin m₂ → ℕ) (ΦH : ΩH → C → K) (ΦHCost : ΩH → C → ℕ)
    (ΦT : ΩT → C → Fin n) (ΦTCost : ΩT → C → ℕ) (ΦF : ΩF → Fin m₃ → Fin n)
    (ΦFCost : ΩF → Fin m₃ → ℕ)
    (B : QIndAuxPrfAdv ι m₁ m₂ m₃ n W Q (MLWE_PKE_Basic.PK P.toBasic) C K P.PT) (b : Bool)
    (prog : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → QAdvT (m₁ + m₂ + m₃) n W Q)
    (progCost : MLWE_PKE_Basic.PK P.toBasic → C → (C → K) → ι → ℕ)
    (ring_addCost : P.R → P.R → ℕ) (m_encodeCost : P.PT → ℕ)
    (msgsCost : MLWE_PKE_Basic.PK P.toBasic → ι → ℕ) (T Fc Ra En Ms h : ℕ)
    (S₀ : GateSet ((m₁ + m₂ + m₃) * n * W))
    (hT : ∀ pk c t i, QAdv.StepTimeOver S₀ (progCost pk c t i) (prog pk c t i).erase T)
    (hF : ∀ u, fCost u ≤ Fc) (hRa : ∀ u v, ring_addCost u v ≤ Ra)
    (hEn : ∀ u, m_encodeCost u ≤ En) (hMs : ∀ pk i, msgsCost pk i ≤ Ms)
    (v : (Fin (m₁ + m₂ + m₃) → Fin n) → List S₀.G)
    (hv : ∀ G, S₀.eval (v G) = oracleU (m₁ + m₂ + m₃) n W G)
    (hc : ∀ G, S₀.cost (v G) ≤ 1 + h)
    (x : P.Mat × P.Vec × P.Vec × P.R) (s : ι × Z × ΩG × ΩJ × ΩH × ΩT × ΩF) :
    QAdv.StepTimeOver S₀
      (qRedExtF.tree.timed P f fCost eD kg kgCost enc encCost dec decCost eK eKCost hpk hpkCost
        eG eJ eKR ΦG ΦGCost ΦJ ΦJCost ΦH ΦHCost ΦT ΦTCost ΦF ΦFCost B b x s prog progCost
        ring_addCost m_encodeCost msgsCost).1
      (qRedExtF.tree.timed P f fCost eD kg kgCost enc encCost dec decCost eK eKCost hpk hpkCost
        eG eJ eKR ΦG ΦGCost ΦJ ΦJCost ΦH ΦHCost ΦT ΦTCost ΦF ΦFCost B b x s prog progCost
        ring_addCost m_encodeCost msgsCost).2.erase
      (T + Fc + Ra + En + Ms + 7 + Q * h) := by
  simp only [qRedExtF.tree.timed, QAdvT.erase_absorb]
  refine (hT _ _ _ _).absorb _ (hv _) (hc _) fun t ht => ?_
  grind

end CatCrypt.Crypto.MLKEM.PRFMLWE

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.IncrKEMCPA
public import CatCryptCore.Crypto.Messaging.MLKEMBraidMLKEM
public import CatCryptCore.Crypto.MLKEM.FIPS203FromMLWE
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# Split CPA security of incremental ML-KEM in the random-oracle model

The split CPA game of `IncrKEM.splitCPAReal`, `IncrKEM.splitCPAIdeal` for incremental ML-KEM
`mlkemIncrKEM P hpk g j`, with FIPS 203's oracles `G` and `J` lazily sampled as in the two-oracle
IND-CCA game `KEM.Games.rom2INDCCAGame`, and its advantage bounded by the IND-CCA advantage of
`fips203 (toScheme P) hpk` and then by module-LWE at the ML-KEM-768 noise parameters.

* `SplitROMCPAAdversary P SS Hash Z qRO` — an adversary on the split view
  `((hdr, ct1, k), (ekv, ct2))` with oracle access to `G` and `J`, asking at most `qRO` queries.
* `mlkemEncaps1RO P hpk hdr` — `encaps1` of `mlkemIncrKEM` as an oracle program: it draws the
  message `m`, queries `G` at `(m, h)` and runs `encaps1` with `G` answered by that value.
* `splitROMCPAGame P hpk A b` — the split CPA game, real key for `b = true` and uniform key for
  `b = false`; `splitROMCPAAdvantage P hpk A` is its advantage.
* `splitCPARed P hpk A` — the two-oracle IND-CCA adversary against `fips203 (toScheme P) hpk`
  that makes no decapsulation query: it rearranges the view by `mlkemSplitView` and runs `A`
  with its queries asked of the random oracles.

## Main results

* `run_splitCPARed` — the reduction against the IND-CCA oracle runs `A` against the random
  oracles.
* `splitROMCPAAdvantage_eq` — the split CPA advantage of `A` is the IND-CCA advantage of
  `splitCPARed P hpk A`.
* `splitROMCPA_le_mlkem768` — the split CPA advantage is bounded by the module-LWE terms of
  `FIPS203FromMLWE.fips203_indcca_at_mlkem768Noise` at `splitCPARed P hpk A`, under its
  correctness hypothesis `hWorst`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.MLKEMBraidCPA

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.MLKEM
open CatCrypt.Crypto.KEM.Games (ro2Oracle rom2CCAOracle rom2INDCCAGame rom2INDCCAAdvantage)
open CatCrypt.Crypto.KEM.FIPS203 (fips203 gQ)
open MLWE_PKE_Basic (PK CT MLWE_Ext_advantage)
open MLWE_PKE_Scheme (toScheme)
open FIPS203FromMLWE (redC1 redC2 redD1 redD2)
open CatCrypt.Crypto.MLKEM.CorrectnessBounds (decryptionFailureProb mlkem768Noise)
open scoped ENNReal

variable (P : MLWE_PKE_Scheme.Params) (SS Hash Z : Type) [Fintype SS] [Nonempty SS]
  [Fintype Z] [Nonempty Z] [DecidableEq Hash] [DecidableEq Z] [Nonempty Hash]

/-- The oracle queries of FIPS 203: `G` at `(m, h)` and `J` at `(z, c)`. -/
abbrev ROQuery : Type := (P.PT × Hash) ⊕ (Z × CT P.toBasic)

/-- The oracle answers of FIPS 203: `G` answers `(K, r)` and `J` answers a key. -/
abbrev ROAnswer : Type := (SS × P.Seed) ⊕ SS

/-- A split CPA adversary in the random-oracle model against incremental ML-KEM: on the split
view `((hdr, ct1, k), (ekv, ct2))` an oracle program on `G` and `J` asking at most `qRO`
queries. -/
structure SplitROMCPAAdversary (qRO : ℕ) : Type 1 where
  /-- The adversary on the split view. -/
  run : (MLKEMWire P Hash × MLKEMWire P Hash × SS) × (MLKEMWire P Hash × MLKEMWire P Hash) →
    OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) Bool
  /-- The random-oracle query bound. -/
  isQueryBound : ∀ v, (run v).IsQueryBound qRO

variable {P SS Hash Z}

/-- `encaps1` of incremental ML-KEM as an oracle program: draw the message `m`, query `G` at
`(m, h)` for the header `(A, h)`, and run `encaps1` of `mlkemIncrKEM` with `G` answered by the
value of that query (`encaps1` queries `G` only there). -/
noncomputable def mlkemEncaps1RO (hpk : PK P.toBasic → Hash) (hdr : MLKEMWire P Hash) :
    OracleAdv (ROQuery P Hash Z) (ROAnswer P SS)
      (MLKEMWire P Hash × (P.Seed × P.PT) × SS) :=
  .rand (PMF.uniformFintype P.PT) fun m =>
    (gQ (Z := Z) (C := CT P.toBasic) (m, hdr.toHdr.2)).bind fun kr =>
      .ret ((mlkemIncrKEM P hpk (fun _ => kr) (fun _ : Z × CT P.toBasic => kr.1)).encaps1 hdr m)

/-- Incremental ML-KEM at fixed oracle functions that are never queried: key generation and
`encaps2` of `mlkemIncrKEM` make no oracle query. -/
noncomputable def mlkemIncrKEMNoRO (hpk : PK P.toBasic → Hash) :=
  mlkemIncrKEM P hpk (fun _ => Classical.arbitrary (SS × P.Seed))
    (fun _ : Z × CT P.toBasic => Classical.arbitrary SS)

/-- The split CPA game of incremental ML-KEM in the random-oracle model: key generation of
`mlkemIncrKEM`, `encaps1` against the lazily sampled oracles from the empty tables, `encaps2`
on its state and the vector, and the adversary against the oracles from the resulting tables
on the split view with the real key (`b = true`) or a uniform key (`b = false`). -/
noncomputable def splitROMCPAGame (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) (b : Bool) : PMF Bool :=
  (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).kgCoins.bind fun rk =>
    (OracleAdv.run ro2Oracle
        (mlkemEncaps1RO (Z := Z) hpk ((mlkemIncrKEMNoRO (SS := SS) hpk).keyGen rk).2.1)
        (emptyTable, emptyTable)).bind fun x =>
      (PMF.uniformFintype SS).bind fun k₁ =>
        (OracleAdv.run ro2Oracle
          (A.run ((((mlkemIncrKEMNoRO (SS := SS) hpk).keyGen rk).2.1, x.1.1,
              if b then x.1.2.2 else k₁),
            (((mlkemIncrKEMNoRO (SS := SS) hpk).keyGen rk).2.2,
              (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).encaps2 x.1.2.1
                ((mlkemIncrKEMNoRO (SS := SS) hpk).keyGen rk).2.2)))
          x.2).map Prod.fst

/-- The split CPA advantage of incremental ML-KEM in the random-oracle model. -/
noncomputable def splitROMCPAAdvantage (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) : ℝ≥0∞ :=
  Advantage (liftPMF (splitROMCPAGame hpk A true)) (liftPMF (splitROMCPAGame hpk A false))

/-- The split view of the public key `(A, t)`, the ciphertext `(u, v)` and the key `k`, as
wire values: `((hdr (A, hpk pk), ct1 u, k), (vec t, ct2 v))`. -/
def mlkemSplitView (hpk : PK P.toBasic → Hash) (pk : PK P.toBasic) (c : CT P.toBasic) (k : SS) :
    (MLKEMWire P Hash × MLKEMWire P Hash × SS) × (MLKEMWire P Hash × MLKEMWire P Hash) :=
  IncrKEM.splitView ((.hdr pk.1 (hpk pk), .vec pk.2), (.ct1 c.1, .ct2 c.2), k)

/-- The answer of the IND-CCA oracle read as a random-oracle answer; a decapsulation answer,
which the reduction never receives, is read as an arbitrary value. -/
noncomputable def roAnswerOf : (ROAnswer P SS) ⊕ Option SS → ROAnswer P SS :=
  Sum.elim id fun _ => .inr (Classical.arbitrary SS)

/-- The reduction from the split CPA game to the two-oracle IND-CCA game of
`fips203 (toScheme P) hpk`: rearrange the view by `mlkemSplitView`, run `A`, and ask each of its
queries of the random oracles. It makes no decapsulation query. -/
noncomputable def splitCPARed (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) :
    FIPS203FromMLWE.Adversary P SS Hash Z qRO 0 where
  run pk c k := OracleAdv.mapQueryAnswer Sum.inl roAnswerOf (A.run (mlkemSplitView hpk pk c k))
  isQueryBoundRO _ _ _ :=
    OracleAdv.isQueryBoundBy_mapQueryAnswer_of_isQueryBound _ _
      (cost' := Sum.elim (fun _ => 1) fun _ => 0) (fun _ => le_rfl) (A.isQueryBound _)
  isQueryBoundD _ _ _ :=
    OracleAdv.isQueryBoundBy_mapQueryAnswer_zero _ _
      (cost' := Sum.elim (fun _ => 0) fun _ => 1) (fun _ => rfl) _

omit [Nonempty Hash] in
/-- Against the IND-CCA oracle, the reduction runs `A` against the random oracles. -/
theorem run_splitCPARed (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) (sk : P.Vec × PK P.toBasic × Z)
    (cstar : CT P.toBasic) (pk : PK P.toBasic) (c : CT P.toBasic) (k : SS)
    (T : (P.PT × Hash → Option (SS × P.Seed)) × (Z × CT P.toBasic → Option SS)) :
    OracleAdv.run (rom2CCAOracle (fips203 (toScheme P) hpk) sk cstar)
        ((splitCPARed hpk A).run pk c k) T =
      OracleAdv.run ro2Oracle (A.run (mlkemSplitView hpk pk c k)) T := by
  simp only [splitCPARed, OracleAdv.run_mapQueryAnswer, rom2CCAOracle, PMF.map_comp]
  congr 1
  funext s d
  simp only [Function.comp_def, roAnswerOf, Sum.elim_inl, id_eq]
  exact PMF.map_id _

/-- The split CPA game is the two-oracle IND-CCA game of `fips203 (toScheme P) hpk` at the
reduction `splitCPARed`. -/
theorem splitROMCPAGame_eq (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) (b : Bool) :
    splitROMCPAGame hpk A b = rom2INDCCAGame (fips203 (toScheme P) hpk) (splitCPARed hpk A) b := by
  simp only [rom2INDCCAGame, run_splitCPARed]
  let G : PK P.toBasic → PMF Bool := fun pk =>
    (OracleAdv.run ro2Oracle ((fips203 (Z := Z) (toScheme P) hpk).encaps pk)
        (emptyTable, emptyTable)).bind fun x =>
      (PMF.uniformFintype SS).bind fun k₁ =>
        PMF.map Prod.fst (OracleAdv.run ro2Oracle
          (A.run (mlkemSplitView hpk pk x.1.2 (if b = true then x.1.1 else k₁))) x.2)
  let pkOf : (P.Mat × P.KeySeed) × Z → PK P.toBasic := fun rk =>
    (rk.1.1, P.vec_add (P.mat_vec_mul rk.1.1 (P.sampleKey rk.1.2).1) (P.sampleKey rk.1.2).2)
  have hR : ((fips203 (K := SS) (Z := Z) (toScheme P) hpk).keygen.bind fun ks => G ks.1) =
      ((fips203 (K := SS) (Z := Z) (toScheme P) hpk).keygen.map Prod.fst).bind G := by
    rw [PMF.bind_map]; rfl
  have hK : (fips203 (K := SS) (Z := Z) (toScheme P) hpk).keygen.map Prod.fst =
      (PMF.uniformFintype ((P.Mat × P.KeySeed) × Z)).map pkOf := by
    simp [fips203, toScheme, pkOf, PMF.uniform_prod_eq_bind, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, PMF.map_comp, Function.comp_def]
  have hL : splitROMCPAGame hpk A b =
      (PMF.uniformFintype ((P.Mat × P.KeySeed) × Z)).bind fun rk => G (pkOf rk) := by
    simp only [splitROMCPAGame, G, pkOf]
    congr 1
    funext rk
    simp [mlkemEncaps1RO, fips203, gQ, mlkemIncrKEMNoRO, mlkemIncrKEM, mlkemSplitView,
      IncrKEM.splitView, OracleAdv.run_bind, PMF.bind_bind, PMF.pure_bind, MLKEMWire.toHdr,
      MLKEMWire.toVec, IncrementalEncaps.encaps1, IncrementalEncaps.encaps2, toScheme]
  change splitROMCPAGame hpk A b =
    ((fips203 (K := SS) (Z := Z) (toScheme P) hpk).keygen.bind fun ks => G ks.1)
  rw [hR, hK, PMF.bind_map]
  exact hL

/-- The split CPA advantage of `A` is the two-oracle IND-CCA advantage of `splitCPARed`. -/
theorem splitROMCPAAdvantage_eq (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) :
    splitROMCPAAdvantage hpk A =
      rom2INDCCAAdvantage (fips203 (toScheme P) hpk) (splitCPARed hpk A) := by
  simp only [splitROMCPAAdvantage, rom2INDCCAAdvantage, splitROMCPAGame_eq]

/-- **Split CPA security of incremental ML-KEM in the random-oracle model at the ML-KEM-768
noise parameters.** The split CPA advantage of `A` is bounded by the bound of
`FIPS203FromMLWE.fips203_indcca_at_mlkem768Noise` at `splitCPARed hpk A`, whose module-LWE and
extended module-LWE terms are those of the reductions `redC1`, `redC2`, `redD1`, `redD2`.
The parameter record `P` is free: the theorem holds for every MLWE PKE parameter record,
and `768` names the noise parameters `mlkem768Noise` of the correctness term only.
`toScheme P` has no ciphertext compression. -/
theorem splitROMCPA_le_mlkem768 (hpk : PK P.toBasic → Hash) {qRO : ℕ}
    (A : SplitROMCPAAdversary P SS Hash Z qRO) (δ_c : ℝ≥0∞)
    (hWorst : (toScheme P).corrWorst ≤ decryptionFailureProb mlkem768Noise δ_c) :
    splitROMCPAAdvantage hpk A ≤
      (MLWE.advantage P.toBasic.toParams (redC1 P hpk (splitCPARed hpk A) true) +
          MLWE_Ext_advantage P.toBasic (redC2 P hpk (splitCPARed hpk A) true) +
          MLWE_Ext_advantage P.toBasic (redC2 P hpk (splitCPARed hpk A) false) +
          MLWE.advantage P.toBasic.toParams (redC1 P hpk (splitCPARed hpk A) false) +
          (Fintype.card P.PT : ℝ≥0∞)⁻¹ + (256 : ℝ≥0∞) * δ_c) +
        ((qRO + qRO + 1 : ℕ) : ℝ≥0∞) * ((256 : ℝ≥0∞) * δ_c) + (256 : ℝ≥0∞) * δ_c +
        ((qRO + qRO + 1 : ℕ) : ℝ≥0∞) *
          (MLWE.advantage P.toBasic.toParams (redD1 P hpk (splitCPARed hpk A) true) +
            MLWE_Ext_advantage P.toBasic (redD2 P hpk (splitCPARed hpk A) true) +
            MLWE_Ext_advantage P.toBasic (redD2 P hpk (splitCPARed hpk A) false) +
            MLWE.advantage P.toBasic.toParams (redD1 P hpk (splitCPARed hpk A) false) +
            (Fintype.card P.PT : ℝ≥0∞)⁻¹ + (256 : ℝ≥0∞) * δ_c) +
        (qRO : ℝ≥0∞) / Fintype.card Z + (256 : ℝ≥0∞) * δ_c := by
  rw [splitROMCPAAdvantage_eq]
  exact FIPS203FromMLWE.fips203_indcca_at_mlkem768Noise P hpk _ δ_c hWorst

end CatCrypt.Crypto.Messaging.MLKEMBraidCPA

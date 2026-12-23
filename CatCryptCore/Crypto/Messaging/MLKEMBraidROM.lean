/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleFixedRO
public import CatCryptCore.Crypto.Messaging.MLKEMBraidSecure
public import CatCryptCore.Crypto.Messaging.MLKEMBraidMLKEMCPA

/-!
# The ML-KEM Braid in the random-oracle model

The SCKA game of the ML-KEM Braid over incremental ML-KEM `mlkemIncrKEM P hpk g j`, with FIPS
203's oracle functions `G = g` and `J = j` drawn uniformly as the key of the game and the
adversary given oracle access to them (`OracleFixedRO.fixedROGame`). The single-epoch hop of the
Braid is lifted to this game: the split CPA reduction and the KDF reduction of epoch `j` become
oracle programs that ask `G` and `J` for the values the Braid simulator reads, so the split CPA
term is the advantage `splitROMCPAAdvantage` of the random-oracle split CPA game of
`MLKEMBraidMLKEMCPA`, which `splitROMCPA_le_mlkem768` bounds by module-LWE.

## Main definitions

* `braidROMGame`, `braidROMHyb` — the typed SCKA game of the Braid and its relabelled hybrids
  over `mlkemIncrKEM P hpk g j` for a uniform pair `(g, j)`, with oracle access to `g` and `j`.
* `braidROPts`, `braidROImpl` — the points of `G` and `J` that a call of the Braid simulator of
  epoch `j` reads, and one call of that simulator as a program on the oracles.
* `braidSimRunRO` — the adversary run against the Braid simulator, as a program on the oracles.
* `braidRedRO`, `braidKdfRedRO` — the split CPA reduction and the KDF reduction of epoch `j` in
  the random-oracle model.
* `braidROMFail` — the failure probability of incremental ML-KEM averaged over the oracles.

## Main results

* `braidROImpl_isQueryBoundBy`, `braidSimRunRO_isQueryBound` — a call of the simulator asks at
  most `braidROCost` oracle queries, so the reductions ask at most the charged queries of `B`.
* `braidSimRunRO_fixed` — with the oracles fixed to `f`, the simulator program is the Braid
  simulator over `mlkemIncrKEM P hpk f.1 f.2` against `B` with `f` fixed.
* `splitROMCPAGame_braidRedRO_real`, `splitROMCPAGame_braidRedRO_ideal`, `braidKdfRedRO_eq` —
  the random-oracle games at the lifted reductions are the averages over the oracles of the
  games at the reductions of the fixed-oracle hop.
* `braidROMHyb_bound_accept`, `braidROM_hop_le` — the hybrid at the epoch bound and the
  single-epoch hop in the random-oracle model.
* `mlkemBraid_rom_advantage_le_of_hybZero` — the advantage of the Braid in the random-oracle
  model, from the bound between the game and the relabelled hybrid `0`.
* `braidROMFail_le_corrWorst` — the averaged failure probability is at most the worst-case
  correctness error of the MLWE encryption scheme.

## References

* J. Auerbach, Y. Dodis, D. Jost, S. Katsumata, R. Schmidt, *Triple Ratchet and its
  Post-Quantum Variant*, USENIX Security 2025 (the SCKA game and the hybrid over epochs).
* M. Bellare, P. Rogaway, *The Security of Triple Encryption and a Framework for Code-Based
  Game-Playing Proofs*, EUROCRYPT 2006 (lazy sampling of a random oracle).
* D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki-Okamoto
  Transformation*, TCC 2017 (correctness of the FO KEM).
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Messaging.MLKEMBraidCPA CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.MLKEM
open CatCrypt.Crypto.OracleFixedRO
open CatCrypt.Crypto.KEM.Games (ro2Oracle)
open CatCrypt.Crypto.KEM.FIPS203 (gQ jQ fixedRO2)
open MLWE_PKE_Basic (PK CT MLWE_Ext_advantage)
open MLWE_PKE_Scheme (toScheme)
open FIPS203FromMLWE (redC1 redC2 redD1 redD2)
open CatCrypt.Crypto.MLKEM.CorrectnessBounds (decryptionFailureProb mlkem768Noise)
open scoped ENNReal

namespace CatCrypt.Crypto.Messaging.MLKEMBraidROM

/-! ## The Braid over incremental ML-KEM with the oracles `G` and `J` -/

section Braid

variable (P : MLWE_PKE_Scheme.Params) {SS Hash Z Ch Key : Type} [Fintype SS] [Nonempty SS]
  [Fintype Z] [Nonempty Z] [DecidableEq Z] [DecidableEq Hash] [Nonempty Hash] [Fintype Hash]
  [DecidableEq Ch] [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)]
  [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)]

variable (SS Hash Z) in
/-- The pairs of oracle functions `(G, J)` of FIPS 203. -/
abbrev ROFun : Type := (P.PT × Hash → SS × P.Seed) × (Z × CT P.toBasic → SS)

variable (Hash Z Ch) in
/-- The states of the Braid over incremental ML-KEM. -/
abbrev BSt : Type :=
  BraidState (P.Vec × PK P.toBasic × Z) (P.Seed × P.PT) (MLKEMWire P Hash) Ch

variable (Z) in
/-- The coins of a send of the Braid over incremental ML-KEM. -/
abbrev BCo : Type := ((P.Mat × P.KeySeed) × Z) × P.PT

variable (Hash Z Ch Key) in
/-- The interface of the SCKA game of the Braid over incremental ML-KEM. -/
abbrev BIface (q : ℕ) : CvIface :=
  sckaIface Unit (BSt P Hash Z Ch) (BraidMsg Ch) Key (BCo P Z) q

variable (Hash Z Ch Key) in
/-- The states of the typed SCKA game of the Braid over incremental ML-KEM. -/
abbrev BTSt (q : ℕ) : Type :=
  SckaTSt Unit (BSt P Hash Z Ch) (BraidMsg Ch) Key (BCo P Z) q

/-- The pair `(G, J)` as one function on the queries of FIPS 203. -/
def roFun (f : ROFun P SS Hash Z) : ROQuery P Hash Z → ROAnswer P SS := Sum.map f.1 f.2

variable (hpk : PK P.toBasic → Hash) (E : ErasureCode (MLKEMWire P Hash) Ch)
  (kdf : SS → ℕ → Key) (q : ℕ)

/-- The initial state of the typed SCKA game. -/
def bInit : BTSt P Hash Z Ch Key q := ⟨fun _ _ => false, false, sckaData0⟩

/-- **The SCKA game of the Braid in the random-oracle model**: the typed SCKA game of
`mlkemBraid (mlkemIncrKEM P hpk g j) E kdf` for a uniform pair `(g, j)`, with the adversary's
random-oracle queries answered by `g` and `j`. -/
noncomputable def braidROMGame (ideal : Bool) :
    KeyedGame (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) :=
  fixedROGame (PMF.uniformFintype (ROFun P SS Hash Z)) (roFun P)
    (fun f => (sckaTKeyed (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q ideal).oracle ())
    (bInit P q)

/-- The relabelled hybrid `i` of the SCKA game of the Braid in the random-oracle model. -/
noncomputable def braidROMHyb (i : ℕ) (ideal : Bool) :
    KeyedGame (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) :=
  fixedROGame (PMF.uniformFintype (ROFun P SS Hash Z)) (roFun P)
    (fun f =>
      (sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q i ideal).oracle ())
    (bInit P q)

variable (SS Hash Z) in
/-- The failure probability of incremental ML-KEM averaged over the oracles. -/
noncomputable def braidROMFail : ℝ≥0∞ :=
  ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
    (mlkemIncrKEM P hpk f.1 f.2).splitFailProb

omit [Inhabited (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Seed × P.PT)] in
/-- The relabelled hybrid `i` in the random-oracle model accepts with the average over the
oracles of the acceptance of the hybrid `i` over `mlkemIncrKEM P hpk f.1 f.2` with `f` fixed. -/
theorem braidROMHyb_accept (i : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) :
    (braidROMHyb P hpk E kdf q i ideal).accept B =
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        (sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q i ideal).accept
          (fixRO (roFun P f) B) := by
  refine (fixedROGame_accept _ _ _ _ B).trans ?_
  rw [PMF.bind_apply]
  refine tsum_congr fun f => ?_
  simp [KeyedGame.accept, sckaTKeyedHybR, sckaTKeyedHybRc, bInit]

/-! ### One call of the Braid simulator as a program on the oracles -/

/-- The points of `G` and `J` that a call of the simulator of epoch `j` reads at the coins `r`:
a send from `headerReceived` reads `G` at the message and the header hash (`encaps1`); a receive
of a `ct2` chunk in `ekSentCt1Received` reads `G` at the decrypted message and `J` at the
rejection seed and the ciphertext (`decaps`). States of epoch `j` read no point. -/
noncomputable def braidROPts (j : ℕ) : (o : SckaOrc) → sckaArg o →
    SckaData (BSt P Hash Z Ch) (BraidMsg Ch) Key → BCo P Z →
    Option (P.PT × Hash) × Option (Z × CT P.toBasic)
  | .send Pt, _, d, r =>
    match d.st Pt with
    | .headerReceived e h => if e = j then (none, none) else (some (r.2, h.toHdr.2), none)
    | _ => (none, none)
  | .recv Pt, n, d, _ =>
    match msgAt (d.msgs Pt.other) n with
    | some (ρ, _) =>
      match d.st Pt, ρ.body with
      | .ekSentCt1Received e dk _ ct1 _ dec, .chunk .ct2 i c =>
        if e = j then (none, none)
        else
          (((toScheme P).dec dk.1 (ct1.toVec, (E.decode (addChunk dec i c)).toRing)).map
              fun m => (m, hpk dk.2.1),
            some (dk.2.2, (ct1.toVec, (E.decode (addChunk dec i c)).toRing)))
      | _, _ => (none, none)
    | none => (none, none)
  | _, _, _, _ => (none, none)

variable (SS Z) in
/-- A query to `G` at a point, or no query. -/
noncomputable def gAt : Option (P.PT × Hash) →
    OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) (SS × P.Seed)
  | none => .ret (Classical.arbitrary _)
  | some d => gQ (Z := Z) (C := CT P.toBasic) d

variable (SS Hash) in
/-- A query to `J` at a point, or no query. -/
noncomputable def jAt : Option (Z × CT P.toBasic) →
    OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) SS
  | none => .ret (Classical.arbitrary _)
  | some d => jQ (M := P.PT) (Hash := Hash) (R := P.Seed) d

/-- **One call of the Braid simulator of epoch `j` on the view `v`, as a program on the
oracles.** A random-oracle query is forwarded. An SCKA call draws the coins of a send, reads the
points of `braidROPts`, and runs the body of the relabelled hybrid `j` of `braidSim` over
incremental ML-KEM with the oracles answered by the values read. -/
noncomputable def braidROImpl (j : ℕ) (ideal : Bool) (v : BraidView (MLKEMWire P Hash) Key)
    (s : BTSt P Hash Z Ch Key q) :
    CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z →
      OracleAdv (ROQuery P Hash Z) (ROAnswer P SS)
        ((CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) × BTSt P Hash Z Ch Key q)
  | .inr d => .query d fun a => .ret (.inr a, s)
  | .inl a =>
    if s.stopped || s.used a.1 a.2.1 || !s.avail q a.1 then .ret (.inl (none, []), s)
    else
      .rand (mlkemBraid (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk) E kdf).coins fun r =>
        (gAt P SS Z (braidROPts P hpk E j a.1 a.2.2 s.data r).1).bind fun kr =>
          (jAt P SS Hash (braidROPts P hpk E j a.1 a.2.2 s.data r).2).bind fun kj =>
            .rand (sckaTBodyHybRc
                (braidSim (mlkemIncrKEM P hpk (fun _ => kr) (fun _ => kj)) E kdf j v)
                (fun _ _ _ => PMF.pure r) j ideal a.1 a.2.2 s.data) fun x =>
              .ret (.inl (some ⟨a.1, x.1⟩, x.2.2),
                { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
                  stopped := s.stopped || x.1.isAbort
                  data := x.2.1 })

/-- The adversary `B` run against the Braid simulator of epoch `j` on the view `v`, as a program
on the oracles; it outputs `true` when `B` does and epoch `j` is not exposed. -/
noncomputable def braidSimRunRO (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool)
    (v : BraidView (MLKEMWire P Hash) Key) :
    OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) Bool :=
  (OracleAdv.simulate (braidROImpl P hpk E kdf q j ideal v) B (bInit P q)).bind fun z =>
    .ret (z.1 && !decide (j ∈ z.2.data.exposed))

variable (Hash Z Ch Key) in
/-- The random-oracle queries charged to a call: one for a random-oracle query, one for a send
(`G` in `encaps1`), two for a receive (`G` and `J` in `decaps`). -/
def braidROCost : CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z → ℕ
  | .inl a => match a.1 with
    | .send _ => 1
    | .recv _ => 2
    | _ => 0
  | .inr _ => 1

omit [Fintype SS] [Fintype Z] [Nonempty Z] [DecidableEq Z] [DecidableEq Hash] [Nonempty Hash]
  [Fintype Hash] [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)]
  [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- A query to `G` at a point asks one query, and no point asks none. -/
theorem gAt_isQueryBoundBy (o : Option (P.PT × Hash)) :
    (gAt P SS Z o).IsQueryBoundBy (fun _ => 1) (o.elim 0 fun _ => 1) := by
  cases o <;> simp [gAt, gQ, OracleAdv.IsQueryBoundBy]

omit [Fintype SS] [Fintype Z] [Nonempty Z] [DecidableEq Z] [DecidableEq Hash] [Nonempty Hash]
  [Fintype Hash] [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)]
  [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- A query to `J` at a point asks one query, and no point asks none. -/
theorem jAt_isQueryBoundBy (o : Option (Z × CT P.toBasic)) :
    (jAt P SS Hash o).IsQueryBoundBy (fun _ => 1) (o.elim 0 fun _ => 1) := by
  cases o <;> simp [jAt, jQ, OracleAdv.IsQueryBoundBy]

omit [DecidableEq Z] [DecidableEq Hash] [Fintype SS] [Fintype Hash] in
/-- A call of the simulator asks at most `braidROCost` queries. -/
theorem braidROImpl_isQueryBoundBy (j : ℕ) (ideal : Bool)
    (v : BraidView (MLKEMWire P Hash) Key) (s : BTSt P Hash Z Ch Key q)
    (d : CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z) :
    (braidROImpl (SS := SS) P hpk E kdf q j ideal v s d).IsQueryBoundBy (fun _ => 1)
      (braidROCost P Hash Z Ch Key q d) := by
  rcases d with ⟨o, k, x⟩ | d
  · simp only [braidROImpl]
    split_ifs
    · trivial
    · intro r
      refine (OracleAdv.isQueryBoundBy_bind (gAt_isQueryBoundBy P _) fun _ =>
        OracleAdv.isQueryBoundBy_bind (b := 0) (jAt_isQueryBoundBy P _)
          fun _ => by exact fun _ => trivial).mono ?_
      rcases o with _ | Pt | Pt | _ | Pt
      · simp [braidROPts, braidROCost]
      · simp only [braidROPts, braidROCost]
        split <;> grind
      · simp only [braidROCost]
        generalize braidROPts P hpk E j (.recv Pt) x s.data r = p
        rcases p with ⟨_ | _, _ | _⟩ <;> simp
      · simp [braidROPts, braidROCost]
      · simp [braidROPts, braidROCost]
  · exact ⟨le_rfl, fun _ => trivial⟩

omit [DecidableEq Z] [DecidableEq Hash] [Fintype SS] [Fintype Hash] in
/-- The simulated adversary asks at most the charged queries of `B`. -/
theorem braidSimRunRO_isQueryBound (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) {n : ℕ}
    (hB : B.IsQueryBoundBy (braidROCost P Hash Z Ch Key q) n)
    (v : BraidView (MLKEMWire P Hash) Key) :
    (braidSimRunRO P hpk E kdf q j ideal B v).IsQueryBound n := by
  rw [OracleAdv.isQueryBound_iff_isQueryBoundBy_one, ← Nat.add_zero n]
  exact OracleAdv.isQueryBoundBy_bind
    (OracleAdv.isQueryBoundBy_simulate _ _ _
      (braidROImpl_isQueryBoundBy P hpk E kdf q j ideal v) hB _) fun _ => trivial

/-- **The split CPA reduction of epoch `j` in the random-oracle model.** On a split CPA view,
the adversary `B` against the Braid simulator of epoch `j` with that view and the epoch key
derived by `kdf`, with the oracle queries of `B` and of the simulator asked of `G` and `J`.
Its time certificate is a recorded exception: `derive_reduction` does not derive it, also after
`derive_timed_structure` gives `SplitROMCPAAdversary` a costed mirror. -/
noncomputable def braidRedRO (j : ℕ)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) {n : ℕ}
    (hB : B.IsQueryBoundBy (braidROCost P Hash Z Ch Key q) n) :
    SplitROMCPAAdversary P SS Hash Z n where
  run x := braidSimRunRO P hpk E kdf q j false B (viewKdf kdf j x)
  isQueryBound _ := braidSimRunRO_isQueryBound P hpk E kdf q j false B hB _

/-- **The KDF reduction of epoch `j` in the random-oracle model.** On a key `k`, it draws a key
pair, runs `encaps1` and then `B` against the Braid simulator of epoch `j` on that view with the
epoch key `k`, all against oracles it samples lazily from the empty tables. Its time certificate
is a recorded exception: `derive_reduction` reports an unpriced computation. -/
noncomputable def braidKdfRedRO (j : ℕ)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) (k : Key) : SPComp Bool :=
  liftPMF ((OracleAdv.run ro2Oracle
    (.rand (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).kgCoins fun rk =>
      (mlkemEncaps1RO (SS := SS) (Z := Z) hpk
          ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.1).bind fun x =>
        braidSimRunRO P hpk E kdf q j false B
          ((((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.1, x.1, k),
            (((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.2,
              (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).encaps2 x.2.1
                ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.2)))
    (emptyTable, emptyTable)).map Prod.fst)

/-! ### Locality of the Braid in the oracles -/

omit [Fintype SS] [Fintype Z] [Nonempty Z] [DecidableEq Z] [DecidableEq Hash] [Nonempty Hash]
  [Fintype Hash] [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)]
  [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- A query to `G` at a point against fixed oracle functions answers the function at the point,
and no point answers an arbitrary value. -/
theorem run_fixedRO2_gAt_bind {β : Type} (g : P.PT × Hash → SS × P.Seed)
    (jf : Z × CT P.toBasic → SS) (o : Option (P.PT × Hash))
    (k : SS × P.Seed → OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) β) :
    OracleAdv.run (fixedRO2 g jf) ((gAt P SS Z o).bind k) () =
      OracleAdv.run (fixedRO2 g jf) (k (o.elim (Classical.arbitrary _) g)) () := by
  cases o <;> simp [gAt, OracleAdv.run_bind, PMF.pure_bind]

omit [Fintype SS] [Fintype Z] [Nonempty Z] [DecidableEq Z] [DecidableEq Hash] [Nonempty Hash]
  [Fintype Hash] [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)]
  [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- A query to `J` at a point against fixed oracle functions answers the function at the point,
and no point answers an arbitrary value. -/
theorem run_fixedRO2_jAt_bind {β : Type} (g : P.PT × Hash → SS × P.Seed)
    (jf : Z × CT P.toBasic → SS) (o : Option (Z × CT P.toBasic))
    (k : SS → OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) β) :
    OracleAdv.run (fixedRO2 g jf) ((jAt P SS Hash o).bind k) () =
      OracleAdv.run (fixedRO2 g jf) (k (o.elim (Classical.arbitrary _) jf)) () := by
  cases o <;> simp [jAt, OracleAdv.run_bind, PMF.pure_bind]

omit [Fintype SS] [Nonempty SS] [DecidableEq Z] [DecidableEq Hash] [Fintype Hash] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)] [Inhabited P.PT]
  [DecidableEq (P.Vec × PK P.toBasic × Z)] [DecidableEq (P.Seed × P.PT)]
  [DecidableEq (MLKEMWire P Hash)] in
/-- A send of the Braid simulator over incremental ML-KEM reads `G` only at the point of
`braidROPts`: two pairs of oracle functions that agree there give the same send. -/
theorem braidSim_send_congr (j : ℕ) (v : BraidView (MLKEMWire P Hash) Key)
    (g₁ g₂ : P.PT × Hash → SS × P.Seed) (j₁ j₂ : Z × CT P.toBasic → SS) (Pt : SCKAParty)
    (st : BSt P Hash Z Ch) (r : BCo P Z)
    (h : ∀ e hd, st = .headerReceived e hd → e ≠ j →
      g₁ (r.2, hd.toHdr.2) = g₂ (r.2, hd.toHdr.2)) :
    (braidSim (mlkemIncrKEM P hpk g₁ j₁) E kdf j v).send Pt st r =
      (braidSim (mlkemIncrKEM P hpk g₂ j₂) E kdf j v).send Pt st r := by
  simp only [braidSim, braidSimF]
  split_ifs with hep
  · rfl
  · cases st with
    | headerReceived e hd =>
      simp [braidSend, mlkemIncrKEM, IncrementalEncaps.encaps1, h e hd rfl hep]
    | _ => rfl

omit [Fintype SS] [Nonempty SS] [DecidableEq Z] [DecidableEq Hash] [Fintype Hash] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)] [Inhabited P.PT]
  [DecidableEq (P.Vec × PK P.toBasic × Z)] [DecidableEq (P.Seed × P.PT)]
  [DecidableEq (MLKEMWire P Hash)] in
/-- A receive of the Braid simulator over incremental ML-KEM reads the oracles only through the
decapsulation of a completed second ciphertext: two pairs of oracle functions on which that
decapsulation agrees give the same receive. -/
theorem braidSim_recv_congr (j : ℕ) (v : BraidView (MLKEMWire P Hash) Key)
    (g₁ g₂ : P.PT × Hash → SS × P.Seed) (j₁ j₂ : Z × CT P.toBasic → SS) (Pt : SCKAParty)
    (st : BSt P Hash Z Ch) (ρ : BraidMsg Ch)
    (h : ∀ e dk ekv ct1 k dec i c, st = .ekSentCt1Received e dk ekv ct1 k dec →
      ρ.body = .chunk .ct2 i c → e ≠ j →
      mlkemDecapsFixed P hpk g₁ j₁ dk (ct1.toVec, (E.decode (addChunk dec i c)).toRing) =
        mlkemDecapsFixed P hpk g₂ j₂ dk (ct1.toVec, (E.decode (addChunk dec i c)).toRing)) :
    (braidSim (mlkemIncrKEM P hpk g₁ j₁) E kdf j v).recv Pt st ρ =
      (braidSim (mlkemIncrKEM P hpk g₂ j₂) E kdf j v).recv Pt st ρ := by
  simp only [braidSim, braidSimF]
  split_ifs with hep
  · rfl
  · rcases ρ with ⟨e', b⟩
    cases st with
    | ekSentCt1Received e dk ekv ct1 k dec =>
      rcases b with _ | ⟨_ | _ | _ | _ | _, i, c⟩
      all_goals try rfl
      simp only [braidRecv, braidRecvAt, ct2Step, mlkemIncrKEM]
      rw [h e dk ekv ct1 k dec i c rfl rfl hep]
    | _ => rcases b with _ | ⟨_ | _ | _ | _ | _, i, c⟩ <;> rfl

omit [DecidableEq Z] [DecidableEq Hash] [Fintype SS] [Fintype Hash] in
/-- **Locality of the Braid simulator in the oracles.** The body of a call of the relabelled
hybrid `j` of the Braid simulator over incremental ML-KEM with the oracle functions constant at
the values of `f` at the points of `braidROPts` is the body over `mlkemIncrKEM P hpk f.1 f.2`. -/
theorem sckaTBodyHybRc_braidSim_pts (j : ℕ) (ideal : Bool) (v : BraidView (MLKEMWire P Hash) Key)
    (f : ROFun P SS Hash Z) (r : BCo P Z) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData (BSt P Hash Z Ch) (BraidMsg Ch) Key) :
    sckaTBodyHybRc (braidSim (mlkemIncrKEM P hpk
        (fun _ => (braidROPts P hpk E j o x d r).1.elim (Classical.arbitrary _) f.1)
        (fun _ => (braidROPts P hpk E j o x d r).2.elim (Classical.arbitrary _) f.2)) E kdf j v)
      (fun _ _ _ => PMF.pure r) j ideal o x d =
    sckaTBodyHybRc (braidSim (mlkemIncrKEM P hpk f.1 f.2) E kdf j v)
      (fun _ _ _ => PMF.pure r) j ideal o x d := by
  rcases o with _ | Pt | Pt | _ | Pt
  · rfl
  · simp only [sckaTBodyHybRc, sckaTSendHybRc, PMF.pure_bind]
    rw [braidSim_send_congr P hpk E kdf j v _ f.1 _ f.2 Pt (d.st Pt) r ?_]
    · rfl
    · intro e hd hst hne
      simp [braidROPts, hst, hne]
  · simp only [sckaTBodyHybRc, sckaTRecvCopy]
    split
    · rfl
    · rename_i ρ ts hm
      rw [braidSim_recv_congr P hpk E kdf j v _ f.1 _ f.2 Pt (d.st Pt) ρ ?_]
      · rfl
      · intro e dk ekv ct1 k dec i c hst hb hne
        simp only [braidROPts, hm, hst, hb, hne, ite_false]
        rfl
  · rfl
  · rfl

omit [DecidableEq Z] [DecidableEq Hash] [Fintype SS] [Fintype Hash] in
/-- One call of the simulator program against fixed oracle functions `f` is one call of the
relabelled hybrid `j` of the Braid simulator over `mlkemIncrKEM P hpk f.1 f.2`, with the
random-oracle queries answered by `f`. -/
theorem simOracle_braidROImpl (j : ℕ) (ideal : Bool) (v : BraidView (MLKEMWire P Hash) Key)
    (f : ROFun P SS Hash Z) (s : BTSt P Hash Z Ch Key q)
    (d : CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z) :
    (withFun (S := BTSt P Hash Z Ch Key q)
        ((sckaTKeyedHybR (braidSim (mlkemIncrKEM P hpk f.1 f.2) E kdf j v) q j ideal).oracle ())
        (roFun P f) s d).map (Prod.map id fun s : BTSt P Hash Z Ch Key q => (s, ())) =
      OracleAdv.simOracle (braidROImpl P hpk E kdf q j ideal v) (fixedRO2 f.1 f.2) (s, ()) d := by
  rcases d with ⟨o, k, x⟩ | d
  · simp only [withFun, Sum.elim_inl, OracleAdv.simOracle, braidROImpl]
    by_cases hb : (s.stopped || s.used o k || !s.avail q o) = true
    · simp [hb, sckaTKeyedHybR, sckaTKeyedHybRc, PMF.pure_map]
    · rw [ite_eq_right hb]
      erw [sckaTKeyedHybRc_oracle_bind _ q
        (mlkemBraid (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk) E kdf).coins _
        (fun r _ _ _ => PMF.pure r) j ideal s ⟨o, k, x⟩ fun _ _ _ => (PMF.bind_pure _).symm]
      simp only [OracleAdv.run_rand, PMF.map_bind, run_fixedRO2_gAt_bind,
        run_fixedRO2_jAt_bind]
      refine (PMF.map_comp _ _ _).trans ((PMF.map_bind _ _ _).trans
        (congrArg (PMF.bind _) (funext fun r => ?_)))
      simp only [sckaTKeyedHybRc, ite_eq_right hb, OracleAdv.run_ret, PMF.map_comp]
      have h := sckaTBodyHybRc_braidSim_pts P hpk E kdf j ideal v f r o x s.data
      refine Eq.trans ?_ (congrArg (fun μ => PMF.bind μ _) h).symm
      simp only [PMF.pure_map]
      rfl
  · cases d <;> simp [withFun, OracleAdv.simOracle, braidROImpl, roFun, fixedRO2, PMF.pure_map,
      OracleAdv.run_query, PMF.pure_bind]

omit [Fintype SS] [DecidableEq Z] [DecidableEq Hash] [Fintype Hash]
  [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)] [Inhabited P.PT]
  [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- `encaps1` as an oracle program against fixed oracle functions `f`, followed by `Y`: a uniform
message `m` and `Y` at `encaps1` of `mlkemIncrKEM P hpk f.1 f.2` on `m`. -/
theorem run_fixedRO2_mlkemEncaps1RO_bind {β : Type} (f : ROFun P SS Hash Z)
    (hdr : MLKEMWire P Hash)
    (Y : MLKEMWire P Hash × (P.Seed × P.PT) × SS → OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) β) :
    OracleAdv.run (fixedRO2 f.1 f.2) ((mlkemEncaps1RO (SS := SS) (Z := Z) hpk hdr).bind Y) () =
      (PMF.uniformFintype P.PT).bind fun m =>
        OracleAdv.run (fixedRO2 f.1 f.2) (Y ((mlkemIncrKEM P hpk f.1 f.2).encaps1 hdr m)) () := by
  simp only [mlkemEncaps1RO, OracleAdv.bind, OracleAdv.run_rand, OracleAdv.bind_assoc,
    OracleAdv.run_bind, KEM.FIPS203.run_gQ_fixed, PMF.pure_bind]
  rfl

omit [Nonempty Z] [Nonempty Hash] [DecidableEq ((P.Mat × P.KeySeed) × Z)]
  [Inhabited ((P.Mat × P.KeySeed) × Z)] [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)]
  [Inhabited (P.Vec × PK P.toBasic × Z)] [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)]
  [DecidableEq (MLKEMWire P Hash)] in
/-- A run against the lazily sampled oracles from the empty tables, continued by a second run
from the reached tables, is the run of the composed program against a uniform pair of oracle
functions. -/
theorem run_ro2Oracle_bind_eq_uniform {β γ : Type}
    (X : OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) β)
    (Y : β → OracleAdv (ROQuery P Hash Z) (ROAnswer P SS) γ) :
    (OracleAdv.run ro2Oracle X (emptyTable, emptyTable)).bind
        (fun x => (OracleAdv.run ro2Oracle (Y x.1) x.2).map Prod.fst) =
      (PMF.uniformFintype (ROFun P SS Hash Z)).bind fun f =>
        (OracleAdv.run (fixedRO2 f.1 f.2) (X.bind Y) ()).map Prod.fst := by
  have h := run_ro2Oracle_map_fst_eq_uniform (X.bind Y)
  rw [OracleAdv.run_bind, PMF.map_bind] at h
  exact h

/-! ### Hops -/

omit [DecidableEq Z] [DecidableEq Hash] [Fintype SS] [Fintype Hash] in
/-- With the oracles fixed to `f`, the simulator program is the Braid simulator of
`mlkemIncrKEM P hpk f.1 f.2` against `B` with `f` fixed. -/
theorem braidSimRunRO_fixed (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool)
    (v : BraidView (MLKEMWire P Hash) Key) (f : ROFun P SS Hash Z) :
    (OracleAdv.run (fixedRO2 f.1 f.2) (braidSimRunRO P hpk E kdf q j ideal B v) ()).map Prod.fst =
      braidSimDist (mlkemIncrKEM P hpk f.1 f.2) E kdf q j ideal (fixRO (roFun P f) B) v := by
  have h1 := OracleAdv.run_map_state _ _ _ (simOracle_braidROImpl P hpk E kdf q j ideal v f) B
    (bInit P q)
  have h2 := run_withFun (S := BTSt P Hash Z Ch Key q)
    ((sckaTKeyedHybR (braidSim (mlkemIncrKEM P hpk f.1 f.2) E kdf j v) q j ideal).oracle ())
    (roFun P f) B (bInit P q)
  refine Eq.trans ?_ (rfl : (OracleAdv.run (S := BTSt P Hash Z Ch Key q)
    ((sckaTKeyedHybR (braidSim (mlkemIncrKEM P hpk f.1 f.2) E kdf j v) q j ideal).oracle ())
    (fixRO (roFun P f) B) (bInit P q)).map (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) = _)
  unfold braidSimRunRO
  rw [OracleAdv.run_bind, OracleAdv.run_simulate, ← h1, h2]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, OracleAdv.run_ret, Function.comp_def,
    PMF.pure_map]
  rfl

/-- The real split CPA game at `braidRedRO` is the average over the oracles of the real split
CPA game of `mlkemIncrKEM P hpk f.1 f.2` at `braidRed`. -/
theorem splitROMCPAGame_braidRedRO_real (j : ℕ)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) {n : ℕ}
    (hB : B.IsQueryBoundBy (braidROCost P Hash Z Ch Key q) n) :
    splitROMCPAGame hpk (braidRedRO P hpk E kdf q j B hB) true true =
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        prTrue ((mlkemIncrKEM P hpk f.1 f.2).splitCPAReal.bind
          (braidRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
          Heap.empty := by
  simp only [splitROMCPAGame, braidRedRO, ite_true, PMF.bind_const]
  conv_lhs =>
    enter [1, 2, rk]
    rw [run_ro2Oracle_bind_eq_uniform P _ fun y : MLKEMWire P Hash × (P.Seed × P.PT) × SS =>
      braidSimRunRO P hpk E kdf q j false B
      (viewKdf kdf j ((((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.1, y.1, y.2.2),
        ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.2,
        (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).encaps2 y.2.1
          ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.2))]
  simp only [run_fixedRO2_mlkemEncaps1RO_bind, PMF.map_bind, braidSimRunRO_fixed]
  rw [PMF.bind_comm, PMF.bind_apply]
  refine tsum_congr fun f => congrArg _ ?_
  simp only [splitCPAReal_eq_liftPMF]
  unfold braidRed
  simp only [liftPMF_bind_liftPMF, prTrue_liftPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rfl

/-- The ideal split CPA game at `braidRedRO` is the average over the oracles of the ideal
split CPA game of `mlkemIncrKEM P hpk f.1 f.2` at `braidRed`. -/
theorem splitROMCPAGame_braidRedRO_ideal (j : ℕ)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) {n : ℕ}
    (hB : B.IsQueryBoundBy (braidROCost P Hash Z Ch Key q) n) :
    splitROMCPAGame hpk (braidRedRO P hpk E kdf q j B hB) false true =
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        prTrue ((mlkemIncrKEM P hpk f.1 f.2).splitCPAIdeal.bind
          (braidRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
          Heap.empty := by
  simp only [splitROMCPAGame, braidRedRO, Bool.false_eq_true, ite_false]
  conv_lhs =>
    enter [1, 2, rk]
    rw [PMF.bind_comm]
    enter [2, k]
    rw [run_ro2Oracle_bind_eq_uniform P _ fun y : MLKEMWire P Hash × (P.Seed × P.PT) × SS =>
      braidSimRunRO P hpk E kdf q j false B
      (viewKdf kdf j ((((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.1, y.1, k),
        ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.2,
        (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).encaps2 y.2.1
          ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).2.2))]
  simp only [run_fixedRO2_mlkemEncaps1RO_bind, PMF.map_bind, braidSimRunRO_fixed]
  conv_lhs =>
    enter [1, 2, rk]
    rw [PMF.bind_comm (PMF.uniformFintype SS)]
  rw [PMF.bind_comm, PMF.bind_apply]
  refine tsum_congr fun f => congrArg _ ?_
  simp only [splitCPAIdeal_eq_liftPMF]
  unfold braidRed
  simp only [liftPMF_bind_liftPMF, prTrue_liftPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  conv_lhs =>
    enter [1, 2, rk]
    rw [PMF.bind_comm (PMF.uniformFintype SS)]
  rfl

/-- The KDF reduction in the random-oracle model on a key drawn from `D` is the average over
the oracles of `braidKdfRed` of `mlkemIncrKEM P hpk f.1 f.2`. -/
theorem braidKdfRedRO_eq (j : ℕ)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) (D : PMF Key) :
    prTrue ((liftPMF D).bind (braidKdfRedRO P hpk E kdf q j B)) Heap.empty =
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        prTrue ((liftPMF D).bind
          (braidKdfRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
          Heap.empty := by
  unfold braidKdfRedRO braidKdfRed
  simp only [liftPMF_bind_liftPMF, prTrue_liftPMF, OracleAdv.run_rand, PMF.map_bind,
    run_ro2Oracle_map_fst_eq_uniform, run_fixedRO2_mlkemEncaps1RO_bind, braidSimRunRO_fixed]
  conv_lhs =>
    enter [1, 2, k]
    rw [PMF.bind_comm (mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).kgCoins]
  rw [PMF.bind_comm D, PMF.bind_apply]
  refine tsum_congr fun f => congrArg _ ?_
  simp only [splitCPAIdeal_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, viewSetKey, viewKdf, PMF.bind_const]
  rfl

omit [Inhabited (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Seed × P.PT)] in
/-- The real and the ideal relabelled hybrid at the epoch bound accept alike, and the ideal
hybrids do not depend on the index. -/
theorem braidROMHyb_bound_accept
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) :
    (braidROMHyb P hpk E kdf q (braidEpochBound q) false).accept B =
      (braidROMHyb P hpk E kdf q 0 true).accept B := by
  rw [braidROMHyb_accept, braidROMHyb_accept]
  refine tsum_congr fun f => ?_
  rw [sckaTKeyedHybR_bound_accept_free, sckaTKeyedHybR_ideal_accept _ _ (braidEpochBound q)]

/-- **The single-epoch hop in the random-oracle model.** The advantage of `B` between the
relabelled hybrids `j` and `j + 1` in the random-oracle model is at most the split CPA advantage
of `braidRedRO j B`, the KDF advantage of `braidKdfRedRO j B` and twice the averaged failure
probability. -/
theorem braidROM_hop_le (j : ℕ)
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) {n : ℕ}
    (hB : B.IsQueryBoundBy (braidROCost P Hash Z Ch Key q) n) :
    KeyedGame.advantage (braidROMHyb P hpk E kdf q j false)
        (braidROMHyb P hpk E kdf q (j + 1) false) B ≤
      splitROMCPAAdvantage hpk (braidRedRO P hpk E kdf q j B hB) +
        AdvantageA (liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j))
          (liftPMF (PMF.uniformFintype Key)) (braidKdfRedRO P hpk E kdf q j B) +
        2 * braidROMFail P SS Hash Z hpk := by
  have hR := splitROMCPAGame_braidRedRO_real P hpk E kdf q j B hB
  have hI := splitROMCPAGame_braidRedRO_ideal P hpk E kdf q j B hB
  have hK := braidKdfRedRO_eq P hpk E kdf q j B
  have hacc : ∀ i, (braidROMHyb P hpk E kdf q i false).accept B =
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q i
            false).oracle ()) (fixRO (roFun P f) B)
          (sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q i false).init).map
          (fun z => (z.1, decide (j ∈ z.2.data.exposed))) (true, true) +
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        braidHybDist (mlkemIncrKEM P hpk f.1 f.2) E kdf q i j false (fixRO (roFun P f) B) true := by
    intro i
    rw [braidROMHyb_accept, ← tsum_add]
    refine tsum_congr fun f => ?_
    rw [← mul_add]
    congr 1
    unfold KeyedGame.accept braidHybDist
    change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q i
        false).oracle k) (fixRO (roFun P f) B)
        (sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q i false).init).map
          Prod.fst) true = _
    rw [PMF.pure_bind]
    exact pmf_map_fst_split (S := BTSt P Hash Z Ch Key q) _ fun s => decide (j ∈ s.data.exposed)
  have hexp : ∀ f : ROFun P SS Hash Z,
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q (j + 1)
          false).oracle ()) (fixRO (roFun P f) B)
        (sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q (j + 1) false).init).map
        (fun z => (z.1, decide (j ∈ z.2.data.exposed))) (true, true) =
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q j
          false).oracle ()) (fixRO (roFun P f) B)
        (sckaTKeyedHybR (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q j false).init).map
        (fun z => (z.1, decide (j ∈ z.2.data.exposed))) (true, true) := fun f =>
    (sckaTKeyedHybR_exposed (mlkemBraid (mlkemIncrKEM P hpk f.1 f.2) E kdf) q j false
      (fixRO (roFun P f) B) true).symm
  have h1 := (absDiff_tsum_mul_le (PMF.uniformFintype (ROFun P SS Hash Z))
    (fun f => braidHybDist (mlkemIncrKEM P hpk f.1 f.2) E kdf q j j false
      (fixRO (roFun P f) B) true)
    (fun f => prTrue ((mlkemIncrKEM P hpk f.1 f.2).splitCPAReal.bind
      (braidRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
      Heap.empty)).trans
    (tsum_le_tsum fun f => mul_le_mul_of_nonneg_left
      (braidHybDist_real_le (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B))
      bot_le)
  have h5 := (absDiff_tsum_mul_le (PMF.uniformFintype (ROFun P SS Hash Z))
    (fun f => braidHybDist (mlkemIncrKEM P hpk f.1 f.2) E kdf q (j + 1) j false
      (fixRO (roFun P f) B) true)
    (fun f => prTrue ((liftPMF (PMF.uniformFintype Key)).bind
      (braidKdfRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
      Heap.empty)).trans
    (tsum_le_tsum fun f => mul_le_mul_of_nonneg_left
      (braidHybDist_succ_le (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B))
      bot_le)
  have h3 : ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        prTrue ((mlkemIncrKEM P hpk f.1 f.2).splitCPAIdeal.bind
          (braidRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
          Heap.empty =
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
        prTrue ((liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j)).bind
          (braidKdfRed (mlkemIncrKEM P hpk f.1 f.2) E kdf q j false (fixRO (roFun P f) B)))
          Heap.empty :=
    tsum_congr fun f => by rw [braidRed_ideal_eq]
  rw [absDiff_comm] at h5
  unfold KeyedGame.advantage splitROMCPAAdvantage AdvantageA Advantage
  rw [hacc j, hacc (j + 1), tsum_congr fun f => congrArg _ (hexp f), prTrue_liftPMF,
    prTrue_liftPMF, hR, hI, hK, hK, h3]
  unfold braidROMFail
  have chain : ∀ a b c d e F : ℝ≥0∞, absDiff a b ≤ F → absDiff d e ≤ F →
      absDiff a e ≤ absDiff b c + absDiff c d + 2 * F := by
    intro a b c d e F hab hde
    have t1 : absDiff a e ≤ absDiff a b + absDiff b e := abs_diff_triangle a b e
    have t2 : absDiff b e ≤ absDiff b c + absDiff c e := abs_diff_triangle b c e
    have t3 : absDiff c e ≤ absDiff c d + absDiff d e := abs_diff_triangle c d e
    calc absDiff a e ≤ F + (absDiff b c + (absDiff c d + F)) :=
          t1.trans (add_le_add hab (t2.trans (add_le_add le_rfl
            (t3.trans (add_le_add le_rfl hde)))))
      _ = absDiff b c + absDiff c d + 2 * F := by ring
  exact (absDiff_add_left_le _ _ _).trans (chain _ _ _ _ _ _ h1 h5)

/-- **Security of the ML-KEM Braid over incremental ML-KEM in the random-oracle model, from the
bound at the hybrid `0`.** If the game and the relabelled hybrid `0` in the random-oracle model
accept within `2 · q` times the averaged failure probability, the advantage of `B`, with `n`
charged oracle queries, between the real and the ideal SCKA game is at most the sum over the
epochs `j` below the epoch bound of the split CPA advantage of `braidRedRO j B` in the
random-oracle model and the KDF advantage of `braidKdfRedRO j B`, plus
`(2 · braidEpochBound q + 4 · q)` times the averaged failure probability. The premise is a
statistical fact about the Braid, not a hardness assumption. -/
theorem mlkemBraid_rom_advantage_le_of_hybZero
    (B : OracleAdv (CvCall (BIface P Hash Z Ch Key q) ⊕ ROQuery P Hash Z)
      (CvOut (BIface P Hash Z Ch Key q) ⊕ ROAnswer P SS) Bool) {n : ℕ}
    (hB : B.IsQueryBoundBy (braidROCost P Hash Z Ch Key q) n)
    (h0 : ∀ ideal, absDiff ((braidROMGame P hpk E kdf q ideal).accept B)
        ((braidROMHyb P hpk E kdf q 0 ideal).accept B) ≤
      (2 * q : ℕ) * braidROMFail P SS Hash Z hpk) :
    KeyedGame.advantage (braidROMGame P hpk E kdf q false) (braidROMGame P hpk E kdf q true) B ≤
      ∑ j ∈ Finset.range (braidEpochBound q),
        (splitROMCPAAdvantage hpk (braidRedRO P hpk E kdf q j B hB) +
          AdvantageA (liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j))
            (liftPMF (PMF.uniformFintype Key)) (braidKdfRedRO P hpk E kdf q j B)) +
        (2 * braidEpochBound q + 4 * q : ℕ) * braidROMFail P SS Hash Z hpk := by
  have hN := braidROMHyb_bound_accept P hpk E kdf q B
  have hH := (KeyedGame.advantage_hybrid (fun i => braidROMHyb P hpk E kdf q i false) B
    (braidEpochBound q)).trans
    (Finset.sum_le_sum fun j _ => braidROM_hop_le P hpk E kdf q j B hB)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hH
  unfold KeyedGame.advantage at hH ⊢
  rw [hN] at hH
  have h0f := h0 false
  have h0t := h0 true
  rw [absDiff_comm] at h0t
  set S := ∑ j ∈ Finset.range (braidEpochBound q),
    (splitROMCPAAdvantage hpk (braidRedRO P hpk E kdf q j B hB) +
      AdvantageA (liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j))
        (liftPMF (PMF.uniformFintype Key)) (braidKdfRedRO P hpk E kdf q j B))
  set δ := braidROMFail P SS Hash Z hpk
  have htri := (abs_diff_triangle ((braidROMGame P hpk E kdf q false).accept B)
    ((braidROMHyb P hpk E kdf q 0 false).accept B)
    ((braidROMGame P hpk E kdf q true).accept B)).trans (add_le_add le_rfl
      (abs_diff_triangle ((braidROMHyb P hpk E kdf q 0 false).accept B)
        ((braidROMHyb P hpk E kdf q 0 true).accept B)
        ((braidROMGame P hpk E kdf q true).accept B)))
  unfold absDiff at h0f h0t hH ⊢
  calc _ ≤ _ := htri
    _ ≤ (2 * q : ℕ) * δ + ((S + (braidEpochBound q : ℝ≥0∞) * (2 * δ)) + (2 * q : ℕ) * δ) := by
        gcongr
    _ = S + (2 * braidEpochBound q + 4 * q : ℕ) * δ := by
        push_cast
        ring

omit [Fintype SS] [DecidableEq Z] [DecidableEq Hash] [Fintype Hash]
  [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)] [Inhabited P.PT]
  [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- Decapsulation of incremental ML-KEM at fixed oracle functions is correct on the coins `rk`
and `m` when the MLWE encryption of `m` under the seed `(g (m, h)).2` decrypts to `m`, `h` being
the hash of the public key. -/
theorem mlkemIncrKEM_splitGood_of_dec (g : P.PT × Hash → SS × P.Seed) (jf : Z × CT P.toBasic → SS)
    (rk : (P.Mat × P.KeySeed) × Z) (m : P.PT)
    (h : (toScheme P).dec ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).1.1
      ((toScheme P).enc ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).1.2.1 m
        (g (m, hpk ((mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk).keyGen rk).1.2.1)).2) = some m) :
    (mlkemIncrKEM P hpk g jf).SplitGood rk m := by
  simp only [IncrKEM.SplitGood, mlkemIncrKEM, mlkemIncrKEMNoRO, mlkemDecapsFixed,
    IncrementalEncaps.encaps1, IncrementalEncaps.encaps2, MLKEMWire.toVec, MLKEMWire.toRing,
    MLKEMWire.toHdr] at h ⊢
  simp only [toScheme, Option.some.injEq] at h ⊢
  simp [h]

omit [DecidableEq ((P.Mat × P.KeySeed) × Z)] [Inhabited ((P.Mat × P.KeySeed) × Z)]
  [Inhabited P.PT] [DecidableEq (P.Vec × PK P.toBasic × Z)] [Inhabited (P.Vec × PK P.toBasic × Z)]
  [DecidableEq (P.Seed × P.PT)] [Inhabited (P.Seed × P.PT)] [DecidableEq (MLKEMWire P Hash)] in
/-- The averaged failure probability is at most the worst-case correctness error of the
MLWE encryption scheme. -/
theorem braidROMFail_le_corrWorst :
    braidROMFail P SS Hash Z hpk ≤ (toScheme P).corrWorst := by
  classical
  set N := mlkemIncrKEMNoRO (SS := SS) (Z := Z) hpk
  let fl : P.PT → (P.Mat × P.KeySeed) × Z → P.Seed → ℝ≥0∞ := fun m rk r =>
    if (toScheme P).dec (N.keyGen rk).1.1 ((toScheme P).enc (N.keyGen rk).1.2.1 m r) = some m
    then 0 else 1
  have hfail : ∀ f : ROFun P SS Hash Z, (mlkemIncrKEM P hpk f.1 f.2).splitFailProb ≤
      ∑' rk, PMF.uniformFintype ((P.Mat × P.KeySeed) × Z) rk *
        ∑' m, PMF.uniformFintype P.PT m * fl m rk (f.1 (m, hpk (N.keyGen rk).1.2.1)).2 := by
    intro f
    rw [IncrKEM.splitFailProb, PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun rk => mul_le_mul_of_nonneg_left ?_ bot_le
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun m => ?_
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, fl]
    by_cases hd : (toScheme P).dec (N.keyGen rk).1.1
        ((toScheme P).enc (N.keyGen rk).1.2.1 m (f.1 (m, hpk (N.keyGen rk).1.2.1)).2) = some m
    · have hg := mlkemIncrKEM_splitGood_of_dec P hpk f.1 f.2 rk m hd
      simp [hg]
    · rw [ite_eq_right hd, mul_one]
      split_ifs
      · exact zero_le
      · exact le_of_eq rfl
  have hmarg : ∀ (m : P.PT) (rk : (P.Mat × P.KeySeed) × Z),
      ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
          fl m rk (f.1 (m, hpk (N.keyGen rk).1.2.1)).2 =
        (toScheme P).failProb (N.keyGen rk).1.2.1 (N.keyGen rk).1.1 m := by
    intro m rk
    set x : P.PT × Hash := (m, hpk (N.keyGen rk).1.2.1)
    have hseed : (PMF.uniformFintype (ROFun P SS Hash Z)).map (fun f => (f.1 x).2) =
        PMF.uniformFintype P.Seed := by
      refine (PMF.map_uniform_prod_fst (A := P.PT × Hash → SS × P.Seed)
        (B := Z × CT P.toBasic → SS) (fun g => (g x).2)).trans ?_
      have h1 := PMF.map_uniform_comp_injective (D := P.PT × Hash) (I := Unit)
        (R := SS × P.Seed) (enc := fun _ => x) (fun _ _ _ => rfl)
      have h2 := PMF.uniformFintype_map_equiv (Equiv.funUnique Unit (SS × P.Seed))
      have h3 := PMF.map_uniform_prod_snd (A := SS) (B := P.Seed) id
      calc (PMF.uniformFintype (P.PT × Hash → SS × P.Seed)).map (fun g => (g x).2)
          = (((PMF.uniformFintype (P.PT × Hash → SS × P.Seed)).map
              (fun g => g ∘ fun _ : Unit => x)).map (Equiv.funUnique Unit (SS × P.Seed))).map
              (fun p => id p.2) := by
            simp only [PMF.map_comp]
            rfl
        _ = PMF.uniformFintype P.Seed := by rw [h1, h2, h3, PMF.map_id]
    rw [PMF.tsum_mul_comp_eq_map _ (fun f : ROFun P SS Hash Z => (f.1 x).2) (fl m rk), hseed,
      PKE.Games.Scheme.failProb, PMF.toOuterMeasure_apply]
    refine tsum_congr fun r => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, fl]
    split_ifs <;> simp_all
  have hsup : ∀ rk : (P.Mat × P.KeySeed) × Z,
      ∑' m, PMF.uniformFintype P.PT m *
          (toScheme P).failProb (N.keyGen rk).1.2.1 (N.keyGen rk).1.1 m ≤
        ⨆ m, (toScheme P).failProb (N.keyGen rk).1.2.1 (N.keyGen rk).1.1 m := by
    intro rk
    calc _ ≤ ∑' m, PMF.uniformFintype P.PT m *
            ⨆ m, (toScheme P).failProb (N.keyGen rk).1.2.1 (N.keyGen rk).1.1 m :=
          tsum_le_tsum fun m => mul_le_mul_of_nonneg_left (le_iSup (fun m =>
            (toScheme P).failProb (N.keyGen rk).1.2.1 (N.keyGen rk).1.1 m) m) bot_le
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hkg : (PMF.uniformFintype ((P.Mat × P.KeySeed) × Z)).map
      (fun rk => ((N.keyGen rk).1.2.1, (N.keyGen rk).1.1)) = (toScheme P).keygen := by
    refine (PMF.map_uniform_prod_fst (A := P.Mat × P.KeySeed) (B := Z)
      (fun ak => ((ak.1, P.vec_add (P.mat_vec_mul ak.1 (P.sampleKey ak.2).1) (P.sampleKey ak.2).2),
        (P.sampleKey ak.2).1))).trans ?_
    rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    rfl
  calc braidROMFail P SS Hash Z hpk
      ≤ ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
          ∑' rk, PMF.uniformFintype ((P.Mat × P.KeySeed) × Z) rk *
            ∑' m, PMF.uniformFintype P.PT m * fl m rk (f.1 (m, hpk (N.keyGen rk).1.2.1)).2 :=
        tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (hfail f) bot_le
    _ = ∑' rk, PMF.uniformFintype ((P.Mat × P.KeySeed) × Z) rk *
          ∑' m, PMF.uniformFintype P.PT m *
            ∑' f : ROFun P SS Hash Z, PMF.uniformFintype (ROFun P SS Hash Z) f *
              fl m rk (f.1 (m, hpk (N.keyGen rk).1.2.1)).2 := by
        simp only [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun rk => ?_
        rw [tsum_comm]
        refine tsum_congr fun m => tsum_congr fun f => ?_
        ring
    _ ≤ ∑' rk, PMF.uniformFintype ((P.Mat × P.KeySeed) × Z) rk *
          ⨆ m, (toScheme P).failProb (N.keyGen rk).1.2.1 (N.keyGen rk).1.1 m := by
        simp only [hmarg]
        exact tsum_le_tsum fun rk => mul_le_mul_of_nonneg_left (hsup rk) bot_le
    _ = (toScheme P).corrWorst := by
        refine (PMF.tsum_mul_comp_eq_map _ (fun rk => ((N.keyGen rk).1.2.1, (N.keyGen rk).1.1))
          (fun ks => ⨆ m, (toScheme P).failProb ks.1 ks.2 m)).trans ?_
        rw [hkg]
        rfl

end Braid

end CatCrypt.Crypto.Messaging.MLKEMBraidROM

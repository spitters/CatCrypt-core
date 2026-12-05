/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.Crypto.Signatures.EUFCMAPMF
public import CatCryptCore.Crypto.Signatures.SUFCMA
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# The signature games with corruption of the library

CryptoVerif's macros `uf_cma_corrupt` (`strong = false`), `suf_cma_corrupt` (`strong = true`) and
`suf_cma` for one key of a signature scheme `P` (`PSigScheme`), first as a pair of keyed games
over the queries `pk`, `sign(m)`, `check(m, s)` and `corrupt`, then, for a deterministic scheme
(`PSigScheme.Deterministic`), as an equivalence of side packages through replication.

## The keyed games

The key is the key seed `r`, uniform; the state is the log of the signing queries with their
answers and the corruption flag:

```
real:   pk() := pk(r);  sign(m) := s <- sign(sk(r), m); log += (m, s); s
        check(m, s) := verify(pk(r), m, s);  corrupt() := corrupted := true; r
ideal:  the same, except check(m, s) := if corrupted then verify(pk(r), m, s)
                                        else logged(m, s) && verify(pk(r), m, s)
```

A check is logged when its message was signed (`strong = false`) or when its pair was an answer
of the signing oracle (`strong = true`). The real side records the log and the flag, which it
never reads. CryptoVerif's further oracle `Ocheck2(m, y, s)` of verification under a public key
`y` of the adversary's choice, for several keys, is not part of these games.

The two games agree until a check before corruption that verifies at an unlogged message (pair),
the bad event of the flagged oracle `sigCorruptFlagOracle`. Verification is public, so the forger
`sigCorruptForger` answers `pk` with the challenger's key, forwards each signing query to the
signing oracle, computes each check itself, stops at the first corruption, after which no bad
event occurs, and outputs the first check that verifies at an unlogged message (pair). The
advantage between the games is at most its EUF-CMA (`strong = false`) or SUF-CMA
(`strong = true`) advantage, the forging probability `sigForgeDist` of the reduction
`sigCorruptRed`.

## The games of the library

A signature of the games (`SigCorruptSyms`) has a type of key seeds, uniform under its decoding,
the types and decodings of messages and signatures, the encodings of public keys, signatures and
key seeds, a type of logs and a type of corruption flags with their decodings, and the symbols
of the public key, of signing, of verification, of the conditional check, of the log operations,
of the flag values and of the answer of a corruption. Signing is deterministic: `sign(r, m)` is
a function of the key seed and the message. The two one-shot games keep the key seed `0`, the
log in the cell `0` and the flag in the cell `1`:

```
sigCorruptReal:   r <-R kTy;  cell 0 := empty();  cell 1 := unset()
                  pk() := pk(r)
                  sign(m) := cell 0 := add(cell 0, m, sign(r, m)); return sign(r, m)
                  check(m, s) := verify(pk(r), m, s)
                  corrupt() := cell 1 := set(); return corr(r)
sigCorruptIdeal:  the same, except check(m, s) := ccheck(cell 1, cell 0, pk(r), m, s)
```

The conditional check `ccheck` is the ideal check `sigCheckAns` of the decoded log and flag.
Within the grade, the replication of each one-shot game accepts every adversary as the keyed game
accepts the relabelled adversary `sigCorruptRelabel` (`accept_sigCorrupt`), so the advantage
between the replications is at most the unforgeability advantage (`sigCmaAdvantage`) of the
reduction `sigCorruptLibRed`, the forger of the relabelled adversary (`sigCorrupt_adv`);
`sigCorruptLib` is the equivalence. At a grade without corruption calls the replication has no
instance of `corrupt`, which gives `suf_cma` at `strong = true`.

## Main results

* `SigCorruptQ`, `SigCorruptA`, `sigLogged`, `sigCheckAns`, `sigCorruptOracle`, `sigCorruptGame` —
  the queries, answers, checks, oracles and keyed games.
* `sigCorruptForger`, `sigCorruptRed` — the forger and the reduction.
* `sigForgeDist`, `sigCmaAdvantage`, `sigForgeDist_eq_sigCmaAdvantage` — the forging probability,
  which is the EUF-CMA or the SUF-CMA advantage (`sufcmaAdvantage_toEUFAdversary`).
* `sigCorrupt_adv_le_bad`, `sigCorrupt_bad_le_forge` — the advantage is at most the probability
  of the bad event, which is at most the forging probability of the reduction.
* `sigCorrupt_adv_le`, `sigCorrupt_adv_le_eufcma`, `sigCorrupt_adv_le_sufcma` — the bounds of the
  keyed games.
* `sigCheckAns_corrupted` — after corruption the ideal check is the verification.
* `SigCorruptSyms`, `SigCorruptOp`, `sigCorruptBody`, `sigCorruptOneShot`, `sigCorruptReal`,
  `sigCorruptIdeal` — the signature, the operations, the bodies and the one-shot games.
* `sigCorruptDec`, `sigCorruptEncA`, `sigCorruptRelabel`, `sigCorruptLibRed` — the relabelling of
  queries and answers, the relabelled adversary and the reduction.
* `sigCorruptSide_oracle` — a call of the reusable reading is a call of the keyed game.
* `accept_sigCorrupt` — the replications as the keyed games.
* `sigCorrupt_adv` — the advantage between the replications is at most the unforgeability
  advantage of the reduction.
* `sigCorruptLib` — the equivalence of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signatures

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Constructions.ECBCPRF (toOuterMeasure_flag_eq toOuterMeasure_le_add_flag)
open scoped ENNReal

/-- The queries of the corruption games: the public key, a signing query, a check of a pair, and
the corruption of the key. -/
inductive SigCorruptQ (Msg Sig : Type) where
  /-- `pk()`. -/
  | pk
  /-- `sign(m)`. -/
  | sign (m : Msg)
  /-- `check(m, s)`. -/
  | check (m : Msg) (s : Sig)
  /-- `corrupt()`. -/
  | corrupt

/-- The answers of the corruption games: a public key, a signature, the result of a check, and
the key seed. -/
inductive SigCorruptA (KR PK Sig : Type) where
  /-- A public key. -/
  | pk (p : PK)
  /-- A signature. -/
  | sig (s : Sig)
  /-- The result of a check. -/
  | bool (b : Bool)
  /-- The key seed. -/
  | key (r : KR)

variable {Msg PK SK Sig : Type} [DecidableEq Msg] [DecidableEq Sig]

/-- Whether the log has the message `m` (`strong = false`) or the pair `(m, s)`
(`strong = true`). -/
def sigLogged (strong : Bool) (log : List (Msg × Sig)) (m : Msg) (s : Sig) : Bool :=
  bif strong then log.contains (m, s) else (log.map Prod.fst).contains m

/-- **The answer of a check** at the public key `pk` from the log and corruption flag `st`: the
verification, except on the ideal side before corruption, where a check verifies only at a logged
message (pair). -/
def sigCheckAns (P : PSigScheme Msg PK SK Sig) (strong ideal : Bool) (pk : PK)
    (st : List (Msg × Sig) × Bool) (m : Msg) (s : Sig) : Bool :=
  if ideal && !st.2 then sigLogged strong st.1 m s && P.verify pk m s else P.verify pk m s

/-- **The bad event of a query** at the public key `pk` from the log and corruption flag `st`: a
check before corruption that verifies at an unlogged message (pair). -/
def sigCorruptBad (P : PSigScheme Msg PK SK Sig) (strong : Bool) (pk : PK)
    (st : List (Msg × Sig) × Bool) : SigCorruptQ Msg Sig → Bool
  | .check m s => !st.2 && P.verify pk m s && !sigLogged strong st.1 m s
  | _ => false

/-- **The oracle of the corruption games** with the key seed `r`, on the log and the corruption
flag. -/
noncomputable def sigCorruptOracle (P : PSigScheme Msg PK SK Sig) (strong ideal : Bool)
    (r : P.KR) : List (Msg × Sig) × Bool → SigCorruptQ Msg Sig →
      PMF (SigCorruptA P.KR PK Sig × (List (Msg × Sig) × Bool))
  | st, .pk => PMF.pure (.pk (P.keygen r).1, st)
  | st, .sign m => (P.sign (P.keygen r).2 m).map fun σ => (.sig σ, (st.1 ++ [(m, σ)], st.2))
  | st, .check m s => PMF.pure (.bool (sigCheckAns P strong ideal (P.keygen r).1 st m s), st)
  | st, .corrupt => PMF.pure (.key r, (st.1, true))

/-- **The corruption games**: a uniform key seed, the empty log and the flag cleared. -/
noncomputable def sigCorruptGame (P : PSigScheme Msg PK SK Sig) (strong ideal : Bool) :
    KeyedGame (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) where
  Key := P.KR
  State := List (Msg × Sig) × Bool
  keyDist := PMF.uniformFintype P.KR
  oracle := sigCorruptOracle P strong ideal
  init := ([], false)

/-- The oracle of the corruption games with a flag set at the bad event (`sigCorruptBad`). -/
noncomputable def sigCorruptFlagOracle (P : PSigScheme Msg PK SK Sig) (strong ideal : Bool)
    (r : P.KR) (s : (List (Msg × Sig) × Bool) × Bool) (d : SigCorruptQ Msg Sig) :
    PMF (SigCorruptA P.KR PK Sig × ((List (Msg × Sig) × Bool) × Bool)) :=
  (sigCorruptOracle P strong ideal r s.1 d).map fun x =>
    (x.1, (x.2, s.2 || sigCorruptBad P strong (P.keygen r).1 s.1 d))

/-! ## The forger -/

section Forger

variable [Inhabited Msg] [Inhabited Sig]

/-- **The forger** at the public key `pk`, with the log of its signing queries and their answers:
it answers `pk` with `pk`, forwards the signing queries, answers a check by the verification,
outputs the first check that verifies at an unlogged message (pair), and stops at a corruption;
it outputs `default` when it stops without a forgery. -/
noncomputable def sigCorruptForger (P : PSigScheme Msg PK SK Sig) (strong : Bool) (pk : PK) :
    OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool → List (Msg × Sig) →
      OracleAdv Msg Sig (Msg × Sig)
  | .ret _, _ => .ret default
  | .rand p k, log => .rand p fun b => sigCorruptForger P strong pk (k b) log
  | .query .pk k, log => sigCorruptForger P strong pk (k (.pk pk)) log
  | .query (.sign m) k, log =>
    .query m fun σ => sigCorruptForger P strong pk (k (.sig σ)) (log ++ [(m, σ)])
  | .query (.check m s) k, log =>
    if P.verify pk m s && !sigLogged strong log m s then .ret (m, s)
    else sigCorruptForger P strong pk (k (.bool (P.verify pk m s))) log
  | .query .corrupt _, _ => .ret default

/-- **The reduction**: the forger of `B` from the empty log. -/
noncomputable def sigCorruptRed (P : PSigScheme Msg PK SK Sig) (strong : Bool)
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    PK → OracleAdv Msg Sig (Msg × Sig) :=
  fun pk => sigCorruptForger P strong pk B []

end Forger

/-! ## The forging probability -/

/-- **The forging probability** of an adaptive forger `F`: over the key coins, `F` runs on the
public key against the logging signing oracle and outputs a pair that verifies at an unlogged
message (pair). -/
noncomputable def sigForgeDist (P : PSigScheme Msg PK SK Sig) (strong : Bool)
    (F : PK → OracleAdv Msg Sig (Msg × Sig)) : PMF Bool :=
  (PMF.uniformFintype P.KR).bind fun kr =>
    (OracleAdv.run (signOracle P (P.keygen kr).2) (F (P.keygen kr).1) []).map fun x =>
      P.verify (P.keygen kr).1 x.1.1 x.1.2 && !sigLogged strong x.2 x.1.1 x.1.2

/-- **SUF-CMA advantage of an adaptive oracle adversary.** The SUF-CMA advantage of the program
of `F` against `P.toSigScheme` is its forging probability at `strong = true`. -/
theorem sufcmaAdvantage_toEUFAdversary (P : PSigScheme Msg PK SK Sig)
    (F : PK → OracleAdv Msg Sig (Msg × Sig)) :
    sufcmaAdvantage P.toSigScheme (sufcma_of_eufcma (toEUFAdversary F)) =
      sigForgeDist P true F true := by
  have hgame : sufcmaGame P.toSigScheme (sufcma_of_eufcma (toEUFAdversary F)) =
      liftPMF (sigForgeDist P true F) := by
    funext h
    unfold sufcmaGame
    change SPComp.bind (liftPMF ((PMF.uniformFintype P.KR).map P.keygen)) _ h = _
    rw [liftPMF_bind_apply, PMF.bind_map]
    change _ = (sigForgeDist P true F).map _
    unfold sigForgeDist
    rw [PMF.map_bind]
    refine congrArg _ (funext fun kr => ?_)
    simp only [Function.comp_apply]
    rw [SPComp.bind_def]
    change SDistr.bind ((((F (P.keygen kr).1).toProg).runLog
      fun m => liftPMF (P.sign (P.keygen kr).2 m)) h) _ = _
    rw [runLog_toProg, sdistr_bind_map_some, PMF.map_comp]
    simp only [SPComp.pure, SDistr.pure]
    rw [← PMF.bind_pure_comp]
    rfl
  unfold sufcmaAdvantage
  rw [hgame, prTrue_liftPMF]

/-- The unforgeability advantage of an adaptive forger `F`: the SUF-CMA advantage of its program
at `strong = true`, the EUF-CMA advantage at `strong = false`. -/
noncomputable def sigCmaAdvantage (P : PSigScheme Msg PK SK Sig) (strong : Bool)
    (F : PK → OracleAdv Msg Sig (Msg × Sig)) : ℝ≥0∞ :=
  bif strong then sufcmaAdvantage P.toSigScheme (sufcma_of_eufcma (toEUFAdversary F))
  else eufcmaAdvantage P.toSigScheme (toEUFAdversary F)

/-- The forging probability is the unforgeability advantage. -/
theorem sigForgeDist_eq_sigCmaAdvantage (P : PSigScheme Msg PK SK Sig) (strong : Bool)
    (F : PK → OracleAdv Msg Sig (Msg × Sig)) :
    sigForgeDist P strong F true = sigCmaAdvantage P strong F := by
  cases strong
  · exact (eufcmaAdvantage_toEUFAdversary P F).symm
  · exact (sufcmaAdvantage_toEUFAdversary P F).symm

/-! ## Identical until bad -/

section UpToBad

variable (P : PSigScheme Msg PK SK Sig) (strong : Bool)

/-- After corruption the ideal check is the verification. -/
theorem sigCheckAns_corrupted (ideal : Bool) (pk : PK) (log : List (Msg × Sig)) (m : Msg)
    (s : Sig) : sigCheckAns P strong ideal pk (log, true) m s = P.verify pk m s := by
  simp [sigCheckAns]

/-- Without the bad event, the real and the ideal oracles agree. -/
theorem sigCorruptOracle_eq_of_bad_false (r : P.KR) (st : List (Msg × Sig) × Bool)
    (d : SigCorruptQ Msg Sig) (h : sigCorruptBad P strong (P.keygen r).1 st d = false) :
    sigCorruptOracle P strong false r st d = sigCorruptOracle P strong true r st d := by
  cases d with
  | check m s =>
    simp only [sigCorruptBad] at h
    simp only [sigCorruptOracle, sigCheckAns]
    rcases st with ⟨l, _ | _⟩ <;> cases hv : P.verify (P.keygen r).1 m s <;> simp_all
  | _ => rfl

/-- The flag stays set. -/
theorem sigCorruptFlagOracle_true_false (ideal : Bool) (r : P.KR)
    (t : List (Msg × Sig) × Bool) (d : SigCorruptQ Msg Sig) (a : SigCorruptA P.KR PK Sig)
    (t' : List (Msg × Sig) × Bool) :
    sigCorruptFlagOracle P strong ideal r (t, true) d (a, (t', false)) = 0 := by
  simp [sigCorruptFlagOracle, PMF.map_apply]

/-- The flagged real and ideal oracles agree on every transition that leaves the flag clear. -/
theorem sigCorruptFlagOracle_false_eq (r : P.KR) (s : (List (Msg × Sig) × Bool) × Bool)
    (d : SigCorruptQ Msg Sig) (a : SigCorruptA P.KR PK Sig) (t' : List (Msg × Sig) × Bool) :
    sigCorruptFlagOracle P strong false r s d (a, (t', false)) =
      sigCorruptFlagOracle P strong true r s d (a, (t', false)) := by
  by_cases hb : (s.2 || sigCorruptBad P strong (P.keygen r).1 s.1 d) = true
  · simp [sigCorruptFlagOracle, PMF.map_apply, hb]
  · have hb' : sigCorruptBad P strong (P.keygen r).1 s.1 d = false := by grind
    simp only [sigCorruptFlagOracle, sigCorruptOracle_eq_of_bad_false P strong r s.1 d hb']

/-- A corruption game accepts as the flagged oracle accepts. -/
theorem accept_sigCorruptGame (ideal : Bool)
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    (sigCorruptGame P strong ideal).accept B =
      (((PMF.uniformFintype P.KR).bind fun r =>
        OracleAdv.run (sigCorruptFlagOracle P strong ideal r) B (([], false), false)).map
          Prod.fst) true := by
  simp only [KeyedGame.accept, sigCorruptGame, PMF.map_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun r => ?_))
  rw [← OracleAdv.run_map_state (sigCorruptFlagOracle P strong ideal r)
    (sigCorruptOracle P strong ideal r) Prod.fst ?_ B (([], false), false), PMF.map_comp]
  · rfl
  · intro s d
    rw [sigCorruptFlagOracle, PMF.map_comp]
    exact (congrArg (fun g => PMF.map g _) (funext fun x => rfl)).trans (PMF.map_id _)

/-- **The games agree until the bad event.** The advantage between the real and the ideal
corruption games is at most the probability that the flagged real oracle sets its flag. -/
theorem sigCorrupt_adv_le_bad
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    KeyedGame.advantage (sigCorruptGame P strong false) (sigCorruptGame P strong true) B ≤
      (((PMF.uniformFintype P.KR).bind fun r =>
        OracleAdv.run (sigCorruptFlagOracle P strong false r) B (([], false), false)).map
          fun z => z.2.2) true := by
  rw [KeyedGame.advantage, accept_sigCorruptGame, accept_sigCorruptGame]
  set p₁ := (PMF.uniformFintype P.KR).bind fun r =>
    OracleAdv.run (sigCorruptFlagOracle P strong false r) B (([], false), false)
  set p₂ := (PMF.uniformFintype P.KR).bind fun r =>
    OracleAdv.run (sigCorruptFlagOracle P strong true r) B (([], false), false)
  have h : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := by
    intro a t
    simp only [p₁, p₂, PMF.bind_apply]
    refine tsum_congr fun r => congrArg _ ?_
    exact OracleAdv.run_apply_flag_false_eq _ _
      (sigCorruptFlagOracle_true_false P strong false r)
      (sigCorruptFlagOracle_true_false P strong true r)
      (sigCorruptFlagOracle_false_eq P strong r) B _ a t
  have e : ∀ p : PMF (Bool × ((List (Msg × Sig) × Bool) × Bool)),
      p.map Prod.fst true = p.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := fun p => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hF : p₁.map (fun x => x.2.2) true = p₁.toOuterMeasure {x | x.2.2 = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [e, e, hF]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · rw [toOuterMeasure_flag_eq p₁ p₂ h]
    exact toOuterMeasure_le_add_flag p₁ p₂ h _
  · exact toOuterMeasure_le_add_flag p₂ p₁ (fun a t => (h a t).symm) _

/-- After corruption the flag is never set. -/
theorem sigCorruptFlag_corrupted (ideal : Bool) (r : P.KR)
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool)
    (log : List (Msg × Sig)) :
    ((OracleAdv.run (sigCorruptFlagOracle P strong ideal r) B ((log, true), false)).map
      fun z => z.2.2) true = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨z, hz, hzt⟩
  have := OracleAdv.run_support_inv (sigCorruptFlagOracle P strong ideal r)
    (fun s => s.1.2 = true ∧ s.2 = false) ?_ B ((log, true), false) ⟨rfl, rfl⟩ z hz
  · grind
  · rintro ⟨⟨l, c⟩, b⟩ d x ⟨hc, hb⟩ hx
    simp only at hc hb
    subst hc hb
    cases d <;> simp_all [sigCorruptFlagOracle, sigCorruptOracle, sigCorruptBad]
    grind

section Forger

variable [Inhabited Msg] [Inhabited Sig]

/-- **The bad event and the forger.** From a log `log` before corruption, the flagged real oracle
with the key seed `r` sets its flag with probability at most the probability that the forger of
`B`, run against the signing oracle from `log`, outputs a pair that verifies at a message (pair)
not in the final log. -/
theorem sigCorrupt_bad_le_forger (r : P.KR) :
    ∀ (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool)
      (log : List (Msg × Sig)),
      ((OracleAdv.run (sigCorruptFlagOracle P strong false r) B ((log, false), false)).map
          fun z => z.2.2) true ≤
        ((OracleAdv.run (signOracle P (P.keygen r).2)
          (sigCorruptForger P strong (P.keygen r).1 B log) log).map fun x =>
            P.verify (P.keygen r).1 x.1.1 x.1.2 && !sigLogged strong x.2 x.1.1 x.1.2) true := by
  intro B
  induction B with
  | ret a => intro log; simp [PMF.pure_map]
  | rand p k ih =>
    intro log
    simp only [sigCorruptForger, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b log
  | query d k ih =>
    intro log
    cases d with
    | pk =>
      simp only [sigCorruptForger, OracleAdv.run_query, sigCorruptFlagOracle, sigCorruptOracle,
        sigCorruptBad, PMF.pure_map, PMF.pure_bind, Bool.or_false]
      exact ih _ log
    | sign m =>
      simp only [sigCorruptForger, OracleAdv.run_query, sigCorruptFlagOracle, sigCorruptOracle,
        sigCorruptBad, signOracle, PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.bind_apply,
        Function.comp_def, Bool.or_false]
      exact ENNReal.tsum_le_tsum fun σ => by gcongr; exact ih _ (log ++ [(m, σ)])
    | check m s =>
      by_cases hv : (P.verify (P.keygen r).1 m s && !sigLogged strong log m s) = true
      · refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
        simp [sigCorruptForger, hv, PMF.pure_map]
      · have hb : sigCorruptBad P strong (P.keygen r).1 (log, false) (.check m s) = false := by
          simp only [sigCorruptBad]
          grind
        have ha : sigCheckAns P strong false (P.keygen r).1 (log, false) m s =
            P.verify (P.keygen r).1 m s := by
          simp [sigCheckAns]
        simp only [sigCorruptForger, hv, OracleAdv.run_query, sigCorruptFlagOracle,
          sigCorruptOracle, PMF.pure_map, PMF.pure_bind, hb, ha, Bool.or_false]
        exact ih _ log
    | corrupt =>
      simp only [OracleAdv.run_query, sigCorruptFlagOracle, sigCorruptOracle, sigCorruptBad,
        PMF.pure_map, PMF.pure_bind, Bool.or_false]
      rw [sigCorruptFlag_corrupted]
      exact bot_le

/-- **The bad event is a forgery.** Over the key seed, the flagged real oracle sets its flag with
probability at most the forging probability of the reduction. -/
theorem sigCorrupt_bad_le_forge
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    (((PMF.uniformFintype P.KR).bind fun r =>
        OracleAdv.run (sigCorruptFlagOracle P strong false r) B (([], false), false)).map
          fun z => z.2.2) true ≤ sigForgeDist P strong (sigCorruptRed P strong B) true := by
  rw [sigForgeDist, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun r => by
    gcongr
    exact sigCorrupt_bad_le_forger P strong r B []

/-- **The corruption bound.** For every adversary `B`, the advantage between the real and the
ideal corruption games is at most the unforgeability advantage of the reduction. -/
theorem sigCorrupt_adv_le
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    KeyedGame.advantage (sigCorruptGame P strong false) (sigCorruptGame P strong true) B ≤
      sigCmaAdvantage P strong (sigCorruptRed P strong B) := by
  rw [← sigForgeDist_eq_sigCmaAdvantage]
  exact (sigCorrupt_adv_le_bad P strong B).trans (sigCorrupt_bad_le_forge P strong B)

/-- **`uf_cma_corrupt`.** For every adversary `B`, the advantage between the real and the ideal
corruption games that log the signed messages is at most the EUF-CMA advantage of the
reduction. -/
theorem sigCorrupt_adv_le_eufcma
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    KeyedGame.advantage (sigCorruptGame P false false) (sigCorruptGame P false true) B ≤
      eufcmaAdvantage P.toSigScheme (toEUFAdversary (sigCorruptRed P false B)) :=
  sigCorrupt_adv_le P false B

/-- **`suf_cma_corrupt`.** For every adversary `B`, the advantage between the real and the ideal
corruption games that log the signing queries with their answers is at most the SUF-CMA advantage
of the reduction. -/
theorem sigCorrupt_adv_le_sufcma
    (B : OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool) :
    KeyedGame.advantage (sigCorruptGame P true false) (sigCorruptGame P true true) B ≤
      sufcmaAdvantage P.toSigScheme (sufcma_of_eufcma (toEUFAdversary (sigCorruptRed P true B))) :=
  sigCorrupt_adv_le P true B

end Forger

end UpToBad

end CatCrypt.Crypto.Signatures

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Signatures
open scoped ENNReal

/-- **The signature of the corruption games** of a deterministic signature scheme `P`: a type of
key seeds whose default distribution is uniform under the decoding `kOf`; the types of messages
and signatures with their decodings; the encodings of public keys, signatures and key seeds; the
types of logs and of corruption flags with their decodings; the symbols `pk(r)`, `sign(r, m)`,
`verify(p, m, s)`, the conditional check `ccheck(f, l, p, m, s)`, the log operations
`add(l, m, s)` and `empty()`, the flag values `unset()` and `set()`, and the answer `corr(r)` of a
corruption, with their interpretations. -/
structure SigCorruptSyms (S : CvSig) {Msg PK SK Sig : Type} [DecidableEq Msg] [DecidableEq Sig]
    (P : PSigScheme Msg PK SK Sig) [hP : P.Deterministic] (strong : Bool) where
  /-- The type of key seeds. -/
  kTy : S.Ty
  /-- The key seed of a value. -/
  kOf : Val S → P.KR
  /-- Key seeds are drawn uniformly. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = PMF.uniformFintype P.KR
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of signatures. -/
  sTy : S.Ty
  /-- The type of public keys. -/
  pkTy : S.Ty
  /-- The type of logs. -/
  logTy : S.Ty
  /-- The type of corruption flags. -/
  flagTy : S.Ty
  /-- The message of a value. -/
  mOf : Val S → Msg
  /-- The signature of a value. -/
  sOf : Val S → Sig
  /-- The log of a value. -/
  logOf : Val S → List (Msg × Sig)
  /-- The corruption flag of a value. -/
  flagOf : Val S → Bool
  /-- The encoding of public keys. -/
  pkVal : PK → Val S
  /-- The encoding of signatures. -/
  sigVal : Sig → Val S
  /-- The encoding of key seeds. -/
  krVal : P.KR → Val S
  /-- The public key of a key seed. -/
  pkFn : S.Fn
  /-- Signing under a key seed. -/
  signFn : S.Fn
  /-- Verification under a public key. -/
  verifyFn : S.Fn
  /-- The conditional check. -/
  ccheckFn : S.Fn
  /-- The log with a signed pair appended. -/
  addFn : S.Fn
  /-- The empty log. -/
  emptyFn : S.Fn
  /-- The cleared flag. -/
  unsetFn : S.Fn
  /-- The set flag. -/
  setFn : S.Fn
  /-- The answer of a corruption. -/
  corrFn : S.Fn
  /-- `pk(r)` is the public key of the decoded key seed. -/
  interp_pk : ∀ k, S.interp pkFn [k] = pkVal (P.keygen (kOf k)).1
  /-- `sign(r, m)` is the signature of the decoded message under the decoded key seed. -/
  interp_sign : ∀ k m, S.interp signFn [k, m] = sigVal (hP.dsign (P.keygen (kOf k)).2 (mOf m))
  /-- `verify(p, m, s)` is the verification under an encoded public key. -/
  interp_verify : ∀ p m s,
    S.interp verifyFn [pkVal p, m, s] = S.boolVal (P.verify p (mOf m) (sOf s))
  /-- `ccheck(f, l, p, m, s)` is the ideal check from the decoded log and flag. -/
  interp_ccheck : ∀ f l p m s, S.interp ccheckFn [f, l, pkVal p, m, s] =
    S.boolVal (sigCheckAns P strong true p (logOf l, flagOf f) (mOf m) (sOf s))
  /-- `add(l, m, s)` appends the decoded pair. -/
  logOf_add : ∀ l m s, logOf (S.interp addFn [l, m, s]) = logOf l ++ [(mOf m, sOf s)]
  /-- The empty log. -/
  logOf_empty : logOf (S.interp emptyFn []) = []
  /-- The cleared flag. -/
  flagOf_unset : flagOf (S.interp unsetFn []) = false
  /-- The set flag. -/
  flagOf_set : flagOf (S.interp setFn []) = true
  /-- `corr(r)` encodes the decoded key seed. -/
  interp_corr : ∀ k, S.interp corrFn [k] = krVal (kOf k)
  /-- The signature of an encoded signature. -/
  sOf_sigVal : ∀ σ, sOf (sigVal σ) = σ

/-- The operations of the corruption games. -/
inductive SigCorruptOp
  /-- `pk()`. -/
  | pk
  /-- `sign(m)`. -/
  | sign
  /-- `check(m, s)`. -/
  | check
  /-- `corrupt()`. -/
  | corrupt
  deriving DecidableEq

/-- All operations of the corruption games. -/
def sigCorruptOps : List SigCorruptOp := [.pk, .sign, .check, .corrupt]

variable {S : CvSig} {Msg PK SK Sig : Type} [DecidableEq Msg] [DecidableEq Sig]
  {P : PSigScheme Msg PK SK Sig} [hP : P.Deterministic] {strong : Bool}
  (Y : SigCorruptSyms S P strong)

/-- The argument types of the operations. -/
def sigCorruptArgTy : SigCorruptOp → List S.Ty
  | .pk => []
  | .sign => [Y.mTy]
  | .check => [Y.mTy, Y.sTy]
  | .corrupt => []

/-- The result types of the operations. -/
def sigCorruptResTy : SigCorruptOp → List S.Ty
  | .pk => [Y.pkTy]
  | .sign => [Y.sTy]
  | .check => [S.boolTy]
  | .corrupt => [Y.kTy]

/-- The argument declarations of the operations: `1` for `sign`, `2` and `3` for `check`. -/
def sigCorruptArgs : SigCorruptOp → List (Var × S.Ty)
  | .pk => []
  | .sign => [(1, Y.mTy)]
  | .check => [(2, Y.mTy), (3, Y.sTy)]
  | .corrupt => []

/-- The argument variable `a` read at the call index `0`. -/
def sigCorruptArg (a : Var) : Exp S := .var a [.idx 0]

/-- The term `pk(r)` of the key seed `0`. -/
def sigCorruptPk : Exp S := .app Y.pkFn [.var 0 []]

/-- The term `sign(r, m)` of the key seed `0` and the argument `1`. -/
def sigCorruptSig : Exp S := .app Y.signFn [.var 0 [], sigCorruptArg 1]

/-- **The bodies of the corruption games.** `sign(m)` appends the pair to the log of the cell `0`
and returns the signature; `check(m, s)` returns the verification on the real side and the
conditional check from the flag of the cell `1` and the log on the ideal side (`ideal`);
`corrupt()` sets the flag and returns `corr(r)`. -/
def sigCorruptBody (ideal : Bool) : SigCorruptOp → Body S (ImpSig.empty S)
  | .pk => .ret [sigCorruptPk Y] 0
  | .sign => .setCell 0 (.app Y.addFn [.cell 0, sigCorruptArg 1, sigCorruptSig Y])
      (.ret [sigCorruptSig Y] 0)
  | .check => if ideal then
        .ret [.app Y.ccheckFn [.cell 1, .cell 0, sigCorruptPk Y, sigCorruptArg 2,
          sigCorruptArg 3]] 0
      else .ret [.app Y.verifyFn [sigCorruptPk Y, sigCorruptArg 2, sigCorruptArg 3]] 0
  | .corrupt => .setCell 1 (.app Y.setFn []) (.ret [.app Y.corrFn [.var 0 []]] 0)

/-- The one-shot oracle set over the operations `ops`: a declaration per operation. -/
def sigCorruptOSet (ideal : Bool) :
    List SigCorruptOp → OSet S (ImpSig.empty S) (slotIface S SigCorruptOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (sigCorruptArgs Y o) (sigCorruptBody Y ideal o))
      (sigCorruptOSet ideal os)

/-- **The one-shot corruption games**: the key seed `0`, the log in the cell `0`, initially
`empty()`, the flag in the cell `1`, initially `unset()`, and the oracle set over all
operations. -/
def sigCorruptOneShot (ideal : Bool) : Game S (slotIface S SigCorruptOp fun _ => 1) where
  init := [(0, Y.kTy)]
  cells := [(0, Y.logTy, .app Y.emptyFn []), (1, Y.flagTy, .app Y.unsetFn [])]
  oracles := sigCorruptOSet Y ideal sigCorruptOps
  sites := []

/-- The one-shot real game. -/
abbrev sigCorruptReal : Game S (slotIface S SigCorruptOp fun _ => 1) := sigCorruptOneShot Y false

/-- The one-shot ideal game. -/
abbrev sigCorruptIdeal : Game S (slotIface S SigCorruptOp fun _ => 1) := sigCorruptOneShot Y true

/-! ## Relabelling -/

/-- The query of the keyed corruption games asked by an operation on argument values. -/
def sigCorruptDec : SigCorruptOp × List (Val S) → SigCorruptQ Msg Sig
  | (.pk, _) => .pk
  | (.sign, vs) => .sign (Y.mOf (vs.getD 0 S.dfltVal))
  | (.check, vs) => .check (Y.mOf (vs.getD 0 S.dfltVal)) (Y.sOf (vs.getD 1 S.dfltVal))
  | (.corrupt, _) => .corrupt

/-- The answer of the keyed corruption games as a list of values. -/
def sigCorruptEncA : SigCorruptA P.KR PK Sig → List (Val S)
  | .pk p => [Y.pkVal p]
  | .sig s => [Y.sigVal s]
  | .bool b => [S.boolVal b]
  | .key r => [Y.krVal r]

/-- **The relabelled adversary** of the keyed corruption games: each call is asked as its query
`sigCorruptDec` and each answer is read as its encoding. -/
def sigCorruptRelabel (B : OracleAdv (SigCorruptOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (SigCorruptQ Msg Sig) (SigCorruptA P.KR PK Sig) Bool :=
  OracleAdv.mapQueryAnswer (sigCorruptDec Y) (sigCorruptEncA Y) B

/-- **The reduction to unforgeability**: the forger of the relabelled adversary. -/
noncomputable def sigCorruptLibRed [Inhabited Msg] [Inhabited Sig]
    (B : OracleAdv (SigCorruptOp × List (Val S)) (List (Val S)) Bool) :
    PK → OracleAdv Msg Sig (Msg × Sig) :=
  sigCorruptRed P strong (sigCorruptRelabel Y B)

/-! ## The reusable reading -/

/-- The key seed of a key of the games. -/
def sigCorruptKey (k : TKey S [(0, Y.kTy)]) : P.KR := Y.kOf ⟨Y.kTy, k.1⟩

/-- The log and the flag of a state of the reusable reading. -/
def sigCorruptSt (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) :
    List (Msg × Sig) × Bool :=
  (Y.logOf (σ.1 0), Y.flagOf (σ.1 1))

/-- The key seeds of the games are uniform. -/
theorem tkeyDist_sigCorrupt_map :
    (tkeyDist [(0, Y.kTy)]).map (sigCorruptKey Y) = PMF.uniformFintype P.KR := by
  rw [← Y.dist_k]
  simp only [tkeyDist, PMF.map_bind]
  exact (congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _))).trans
    (PMF.bind_pure_comp _ _)

/-- The declarations of the replications. -/
theorem sigCorrupt_sideDecl (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) (o : SigCorruptOp) :
    ((sigCorruptOneShot Y ideal).reuse q 0 nq).oracles.sideDecl? o =
      some (0, nq o, sigCorruptArgs Y o, sigCorruptBody Y ideal o) := by
  cases o <;> rfl

/-- The initial state of the reusable reading has the empty log and the flag cleared. -/
theorem sigCorruptSt_init (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) :
    sigCorruptSt Y (((sigCorruptOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((sigCorruptOneShot Y ideal).reuse q 0 nq).initMem.tbl) = ([], false) := by
  simp [sigCorruptSt, Pkg.initMem, Pkg.reuse, sigCorruptOneShot, Exp.eval, Exp.evalList,
    Y.logOf_empty, Y.flagOf_unset]

/-- **A call of the reusable reading is a call of the keyed corruption game.** With the key `k`,
from the state `σ`, the call `e` of the reusable reading of a replication, with the state read as
its log and flag, is the call of the keyed corruption game at the decoded key seed, the decoded
log and flag and the decoded query, with the answer encoded. -/
theorem sigCorruptSide_oracle (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S [(0, Y.kTy)]) (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (e : SigCorruptOp × List (Val S)) :
    ((((sigCorruptOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e).map
        (Prod.map id (sigCorruptSt Y)) =
      (sigCorruptOracle P strong ideal (sigCorruptKey Y k) (sigCorruptSt Y σ)
        (sigCorruptDec Y e)).map fun x => (sigCorruptEncA Y x.1, x.2) := by
  rw [Pkg.sideKeyed_oracle ρ dflt _ k σ e (sigCorrupt_sideDecl Y ideal q nq e.1)]
  obtain ⟨o, vs⟩ := e
  cases o
  · simp [sigCorruptBody, sigCorruptPk, sigCorruptOracle, sigCorruptDec, sigCorruptEncA,
      sigCorruptArgs, Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem,
      keyBinds, Pkg.reuse, sigCorruptOneShot, TKey.toList, Mem.empty, PMF.pure_map, Y.interp_pk,
      sigCorruptKey, retOf]
  · rcases vs with _ | ⟨v, vs⟩ <;>
      simp [sigCorruptBody, sigCorruptSig, sigCorruptArg, sigCorruptOracle, sigCorruptDec,
        sigCorruptEncA, sigCorruptArgs, Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem,
        Pkg.keyMem, keyBinds, Pkg.reuse, sigCorruptOneShot, TKey.toList, Mem.empty, PMF.pure_map,
        Y.interp_sign, Y.logOf_add, Y.sOf_sigVal, hP.sign_eq, sigCorruptKey, sigCorruptSt, retOf,
        IdxEnv.get]
  · rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> cases ideal <;>
      simp [sigCorruptBody, sigCorruptPk, sigCorruptArg, sigCorruptOracle, sigCorruptDec,
        sigCorruptEncA, sigCorruptArgs, Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem,
        Pkg.keyMem, keyBinds, Pkg.reuse, sigCorruptOneShot, TKey.toList, Mem.empty, PMF.pure_map,
        Y.interp_pk, Y.interp_verify, Y.interp_ccheck, sigCheckAns, sigCorruptKey, sigCorruptSt,
        retOf, IdxEnv.get]
  · simp [sigCorruptBody, sigCorruptOracle, sigCorruptDec, sigCorruptEncA, sigCorruptArgs,
      Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse,
      sigCorruptOneShot, TKey.toList, Mem.empty, PMF.pure_map, Y.interp_corr, Y.flagOf_set,
      sigCorruptKey, sigCorruptSt, retOf, Function.update]

/-- **The reusable reading is the keyed corruption game.** The reusable reading of the
replication of a one-shot corruption game accepts every adversary as the keyed corruption game
accepts the relabelled adversary. -/
theorem accept_sigCorruptSide (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (B : OracleAdv (SigCorruptOp × List (Val S)) (List (Val S)) Bool) :
    (((sigCorruptOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).accept B =
      (sigCorruptGame P strong ideal).accept (sigCorruptRelabel Y B) := by
  unfold KeyedGame.accept
  change ((tkeyDist [(0, Y.kTy)]).bind fun k => (OracleAdv.run
      ((((sigCorruptOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k) B
      (((sigCorruptOneShot Y ideal).reuse q 0 nq).initMem.cell,
        ((sigCorruptOneShot Y ideal).reuse q 0 nq).initMem.tbl)).map Prod.fst) true =
    ((PMF.uniformFintype P.KR).bind fun r => (OracleAdv.run (sigCorruptOracle P strong ideal r)
      (sigCorruptRelabel Y B) ([], false)).map Prod.fst) true
  rw [← tkeyDist_sigCorrupt_map Y, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, sigCorruptRelabel, OracleAdv.run_mapQueryAnswer,
    ← sigCorruptSt_init Y ideal q nq,
    ← OracleAdv.run_map_state _ _ (sigCorruptSt Y) (sigCorruptSide_oracle Y ideal q nq ρ dflt k),
    PMF.map_comp]
  rfl

/-- The replications of the one-shot corruption games pass the side conditions. -/
theorem sigCorrupt_reuse_sideOk (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) :
    ((sigCorruptOneShot Y ideal).reuse q 0 nq).sideOk nq = true := by
  cases ideal <;>
    simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, sigCorruptOneShot, sigCorruptOSet, sigCorruptOps,
      sigCorruptBody, sigCorruptArgs, sigCorruptArg, sigCorruptPk, sigCorruptSig, OSet.sideOk,
      OSet.sideDecls, Body.idxCur, Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs,
      Exp.idxCurList, Exp.idxCur, Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The replications of the one-shot corruption games are side packages. -/
theorem sigCorrupt_reuse_sideB (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) : ((sigCorruptOneShot Y ideal).reuse q 0 nq).SideB = true := by
  cases ideal <;> rfl

/-- **The replications are the keyed corruption games.** At a grade equal to the replication
parameters, the replication of a one-shot corruption game accepts every adversary within the
grade as the keyed corruption game accepts the relabelled adversary. -/
theorem accept_sigCorrupt (ideal : Bool) {q : SigCorruptOp → ℕ} {nq : SigCorruptOp → ParamId}
    {ρ : ParamVal} (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (SigCorruptOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((sigCorruptOneShot Y ideal).reuse q 0 nq).repl ρ dflt).accept B =
      (sigCorruptGame P strong ideal).accept (sigCorruptRelabel Y B) := by
  rw [Pkg.accept_repl_sideKeyed ρ _ nq (sigCorrupt_reuse_sideOk Y ideal q nq)
    (sigCorrupt_reuse_sideB Y ideal q nq) hρ
    (fun o => by rw [sigCorrupt_sideDecl]; rfl) dflt B hB, accept_sigCorruptSide]

/-- **Without corruption calls.** When the replication parameter of `corrupt` is `0`, the
replication of a one-shot corruption game has no instance of `corrupt`: at the grade `0` of
`corrupt` the games are `suf_cma` (`strong = true`) and its existential variant. -/
theorem sigCorrupt_inst?_corrupt (ideal : Bool) (q : SigCorruptOp → ℕ)
    (nq : SigCorruptOp → ParamId) (ρ : ParamVal) (hρ : ρ (nq .corrupt) = 0) (av : AvailMap)
    (j : ℕ) : ((sigCorruptOneShot Y ideal).reuse q 0 nq).inst? ρ av .corrupt [j] = none := by
  simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, Pkg.reuse, OSet.reuse, sigCorruptOneShot,
    sigCorruptOSet, sigCorruptOps, OSet.inst?, hρ]

variable [Inhabited Msg] [Inhabited Sig]

/-- **The advantage of the corruption games of the library.** At a grade equal to the replication
parameters, the advantage of an adversary within the grade between the replications of
`sigCorruptReal` and `sigCorruptIdeal` is at most the unforgeability advantage of the reduction
`sigCorruptLibRed`. -/
theorem sigCorrupt_adv (nq : SigCorruptOp → ParamId) (q : SigCorruptOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (SigCorruptOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((sigCorruptReal Y).reuse q 0 nq).repl ρ dflt)
      (((sigCorruptIdeal Y).reuse q 0 nq).repl ρ dflt) B ≤
        sigCmaAdvantage P strong (sigCorruptLibRed Y B) := by
  rw [KeyedGame.advantage, accept_sigCorrupt Y false hρ dflt B hB,
    accept_sigCorrupt Y true hρ dflt B hB]
  exact sigCorrupt_adv_le P strong (sigCorruptRelabel Y B)

/-- **The corruption equivalence of the library**: the replications of `sigCorruptReal` and
`sigCorruptIdeal` with the distinct replication parameters `nq`, and the bound the
unforgeability advantage of the reduction `sigCorruptLibRed`, at every grade. -/
noncomputable def sigCorruptLib (nq : SigCorruptOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (sigCorruptArgTy Y) (sigCorruptResTy Y) (sigCorruptReal Y) (sigCorruptIdeal Y)
    0 nq hnq dflt (fun q => sigCorrupt_reuse_sideB Y false q nq)
    (fun o => by rw [sigCorrupt_sideDecl]; rfl) (fun q => sigCorrupt_reuse_sideB Y true q nq)
    (fun o => by rw [sigCorrupt_sideDecl]; rfl)
    (fun _ B => sigCmaAdvantage P strong (sigCorruptLibRed Y B)) (fun _ => monotone_const)
    fun q ρ hρ B hB => sigCorrupt_adv Y nq q ρ hρ dflt B hB

end CatCrypt.GameLang.Lib

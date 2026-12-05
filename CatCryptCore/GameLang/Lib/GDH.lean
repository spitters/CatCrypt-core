/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.Crypto.Assumptions.GapDH
public import CatCryptCore.Crypto.OracleGameUpToBadAbsDiff
public import CatCryptCore.Crypto.SPCompPMF

/-!
# The gap Diffie-Hellman game of the library

The gap Diffie-Hellman assumption of a group (`GapDHDef`, core `Crypto/Assumptions/GapDH.lean`),
whose key generation is the lift of a distribution `μ` of key pairs, as an equivalence of side
packages through replication: CryptoVerif's `gdh`. A signature of GDH (`GdhSyms`) has a type of
key pairs drawn by `μ` under its decoding, a type of group elements with its decoding and
encoding, and the symbols of the public value of a key pair, of the test of the CDH value, of the
decision oracle and of `false`. The two one-shot games are the one-shot games of stateless sides
(`Side.game`) with the oracles `ga`, `gb` of no argument, the test `test(z)` of the CDH value and
the decision oracle `ddh(u, v, w)`:

```
gdhReal:   a, b <-R kTy;  ga() := pub(a);  gb() := pub(b);  test(z) := (z = cdh(pub a, pub b));
           ddh(u, v, w) := (w = cdh(u, v))
gdhIdeal:  a, b <-R kTy;  ga() := pub(a);  gb() := pub(b);  test(z) := false;
           ddh(u, v, w) := (w = cdh(u, v))
```

The replications of the two games accept every adversary within the grade as the keyed games of
their sides (`Side.accept_toPkg`), which answer as `gdhAns` at the public values of the two key
pairs (`gdhRealSide_answer`, `gdhIdealSide_answer`). The two keyed games are identical until the
adversary asks the test at the CDH value (`gdhHit`), an event recorded by a flag
(`gdhFlagOracle`): the advantage is at most the probability of the flag in the ideal game
(`OracleAdv.absDiff_fst_le_bad`, `OracleAdv.run_map_eq_off_bad`). The reduction `gdhRed` runs the
adversary against the ideal answers, answers the decision oracle with its own decision oracle,
and outputs the first test argument its decision oracle accepts at the challenge, so it outputs
the CDH value whenever the flag is raised (`gdhFlag_le_gdhOut`), and the advantage between the
replications is at most the GapDH advantage of `gdhRed` (`gdh_adv_le`); `gdhLib` is the
equivalence.

## Main definitions

* `GdhOp`, `GdhSyms`, `gdhRealSide`, `gdhIdealSide`, `gdhReal`, `gdhIdeal` — the oracles, the
  signature, the sides and the one-shot games.
* `gdhAns`, `gdhHit`, `gdhFlagOracle` — the answers at public values, the test at the CDH value,
  and the oracle with the flag of that test.
* `gdhFound`, `gdhRedOracle`, `gdhOut`, `gdhRed` — the reduction to the GapDH game.
* `gdhLib` — the GDH equivalence of the library.

## Main results

* `gdhRealSide_answer`, `gdhIdealSide_answer` — the answers of the sides.
* `accept_gdhSide` — the keyed game of a side as the runs against the flagged oracle.
* `gapDH_advantage_gdhRed` — the GapDH advantage of the reduction as a probability over the key
  pairs.
* `gdhFlag_le_gdhOut` — the flag in the ideal game is at most the success of the reduction.
* `gdh_adv_le` — the advantage between the replications is at most the GapDH advantage of
  `gdhRed`.

## References

* Okamoto, Pointcheval, *The Gap-Problems: A New Class of Problems for the Security of
  Cryptographic Schemes*, PKC 2001.
* Blanchet, *CryptoVerif: a computationally-sound security protocol verifier* (the `GDH` macro
  of the library of primitives).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-- The oracles of the gap Diffie-Hellman game. -/
inductive GdhOp
  /-- The public value of the first key pair. -/
  | ga
  /-- The public value of the second key pair. -/
  | gb
  /-- The test of the CDH value of the two public values. -/
  | test
  /-- The decision oracle. -/
  | ddh
  deriving DecidableEq

variable {S : CvSig} {W : Type} [SampleableType W]

/-- **The signature of GDH** for the group `G` whose key pairs are drawn by `μ`: a type of key
pairs drawn by `μ` under its decoding, a type of group elements with its decoding and encoding,
and the symbols `pub(a)`, `test(a, b, z)`, `ddh(u, v, w)` and `false`. -/
structure GdhSyms (S : CvSig) (W : Type) [SampleableType W] (G : GapDHDef W)
    (μ : PMF (W × W)) where
  /-- The type of key pairs. -/
  kTy : S.Ty
  /-- The key pair of a value: the private and the public value. -/
  kOf : Val S → W × W
  /-- Key pairs are drawn by `μ`. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = μ
  /-- The type of group elements. -/
  wTy : S.Ty
  /-- The group element of a value. -/
  wOf : Val S → W
  /-- The encoding of group elements. -/
  wVal : W → Val S
  /-- The symbol of the public value of a key pair. -/
  pubFn : S.Fn
  /-- The symbol of the test of the CDH value. -/
  testFn : S.Fn
  /-- The symbol of the decision oracle. -/
  ddhFn : S.Fn
  /-- The symbol of `false`. -/
  falseFn : S.Fn
  /-- `pub(a)` encodes the public value of the decoded key pair. -/
  interp_pub : ∀ a, S.interp pubFn [a] = wVal (kOf a).2
  /-- `test(a, b, z)` tests that the decoded `z` is the CDH value of the public values. -/
  interp_test : ∀ a b z,
    S.interp testFn [a, b, z] = S.boolVal (ddhOracle G (kOf a).2 (kOf b).2 (wOf z))
  /-- `ddh(u, v, w)` is the decision oracle at the decoded group elements. -/
  interp_ddh : ∀ u v w,
    S.interp ddhFn [u, v, w] = S.boolVal (ddhOracle G (wOf u) (wOf v) (wOf w))
  /-- `false` is the Boolean `false`. -/
  interp_false : S.interp falseFn [] = S.boolVal false

variable {G : GapDHDef W} {μ : PMF (W × W)} (Y : GdhSyms S W G μ)

/-- The oracles of GDH. -/
def gdhOps : List GdhOp := [.ga, .gb, .test, .ddh]

/-- Every oracle of GDH is listed. -/
theorem mem_gdhOps (o : GdhOp) : o ∈ gdhOps := by cases o <;> simp [gdhOps]

/-- The argument variables of the oracles: `z` for the test, `u`, `v`, `w` for the decision
oracle. -/
def gdhArgs : GdhOp → List Var
  | .ga | .gb => []
  | .test => [2]
  | .ddh => [3, 4, 5]

/-- The argument types of the oracles. -/
def gdhArgTy : GdhOp → List S.Ty
  | .ga | .gb => []
  | .test => [Y.wTy]
  | .ddh => [Y.wTy, Y.wTy, Y.wTy]

/-- The result types of the oracles. -/
def gdhResTy : GdhOp → List S.Ty
  | .ga | .gb => [Y.wTy]
  | .test | .ddh => [S.boolTy]

/-- **The real side**: the key pairs `0` and `1`, their public values, the test of the CDH value
and the decision oracle. -/
def gdhRealSide : Side S GdhOp where
  keys := [(0, Y.kTy), (1, Y.kTy)]
  args := gdhArgs
  res
    | .ga => [.app Y.pubFn [.var 0 []]]
    | .gb => [.app Y.pubFn [.var 1 []]]
    | .test => [.app Y.testFn [.var 0 [], .var 1 [], .var 2 []]]
    | .ddh => [.app Y.ddhFn [.var 3 [], .var 4 [], .var 5 []]]

/-- **The ideal side**: the real side with the test answering `false`. -/
def gdhIdealSide : Side S GdhOp where
  keys := [(0, Y.kTy), (1, Y.kTy)]
  args := gdhArgs
  res
    | .ga => [.app Y.pubFn [.var 0 []]]
    | .gb => [.app Y.pubFn [.var 1 []]]
    | .test => [.app Y.falseFn []]
    | .ddh => [.app Y.ddhFn [.var 3 [], .var 4 [], .var 5 []]]

/-- The one-shot real game. -/
def gdhReal : Game S (slotIface S GdhOp fun _ => 1) := (gdhRealSide Y).game gdhOps (gdhArgTy Y)

/-- The one-shot ideal game. -/
def gdhIdeal : Game S (slotIface S GdhOp fun _ => 1) := (gdhIdealSide Y).game gdhOps (gdhArgTy Y)

/-- The real side satisfies the side conditions of its package. -/
theorem gdhRealSide_toPkgOk : (gdhRealSide Y).toPkgOk gdhOps = true := by
  simp [Side.toPkgOk, gdhRealSide, gdhOps, gdhArgs, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem gdhIdealSide_toPkgOk : (gdhIdealSide Y).toPkgOk gdhOps = true := by
  simp [Side.toPkgOk, gdhIdealSide, gdhOps, gdhArgs, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-! ## Answers at public values -/

/-- The argument `i` of a call, the default value past the arguments. -/
def gdhArg (vs : List (Val S)) (i : ℕ) : Val S := vs.getD i S.dfltVal

/-- **The answers of the GDH oracles** at the public values `pa`, `pb` with the decision oracle
`O`: the public values, the test of the CDH value when `real` holds and `false` otherwise, and
the decision oracle at the decoded arguments. -/
def gdhAns (real : Bool) (O : W → W → W → Bool) (pa pb : W) :
    GdhOp × List (Val S) → List (Val S)
  | (.ga, _) => [Y.wVal pa]
  | (.gb, _) => [Y.wVal pb]
  | (.test, vs) => [S.boolVal (real && O pa pb (Y.wOf (gdhArg vs 0)))]
  | (.ddh, vs) => [S.boolVal (O (Y.wOf (gdhArg vs 0)) (Y.wOf (gdhArg vs 1)) (Y.wOf (gdhArg vs 2)))]

/-- The answer of the real side at key values: `gdhAns` at the public values of the decoded key
pairs, with the test of the CDH value. -/
theorem gdhRealSide_answer (v₀ v₁ : S.Car Y.kTy) (o : GdhOp) (vs : List (Val S)) :
    (gdhRealSide Y).answer [⟨Y.kTy, v₀⟩, ⟨Y.kTy, v₁⟩] o vs =
      gdhAns Y true (ddhOracle G) (Y.kOf ⟨Y.kTy, v₀⟩).2 (Y.kOf ⟨Y.kTy, v₁⟩).2 (o, vs) := by
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, gdhRealSide, gdhArgs, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, gdhAns, gdhArg, Y.interp_pub, Y.interp_test,
      Y.interp_ddh]

/-- The answer of the ideal side at key values: `gdhAns` at the public values of the decoded key
pairs, with the test answering `false`. -/
theorem gdhIdealSide_answer (v₀ v₁ : S.Car Y.kTy) (o : GdhOp) (vs : List (Val S)) :
    (gdhIdealSide Y).answer [⟨Y.kTy, v₀⟩, ⟨Y.kTy, v₁⟩] o vs =
      gdhAns Y false (ddhOracle G) (Y.kOf ⟨Y.kTy, v₀⟩).2 (Y.kOf ⟨Y.kTy, v₁⟩).2 (o, vs) := by
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, gdhIdealSide, gdhArgs, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, gdhAns, gdhArg, Y.interp_pub, Y.interp_false,
      Y.interp_ddh]

/-! ## The flag of the test at the CDH value -/

/-- Whether a call is the test at the CDH value of the public values `pa`, `pb`. -/
def gdhHit (pa pb : W) (q : GdhOp × List (Val S)) : Bool :=
  decide (q.1 = .test) && ddhOracle G pa pb (Y.wOf (gdhArg q.2 0))

/-- **The GDH oracle with the flag of the test at the CDH value**: the answers `gdhAns` at the
public values `pa`, `pb`, and the flag raised at a test at the CDH value. -/
noncomputable def gdhFlagOracle (real : Bool) (pa pb : W) (f : Bool) (q : GdhOp × List (Val S)) :
    PMF (List (Val S) × Bool) :=
  PMF.pure (gdhAns Y real (ddhOracle G) pa pb q, f || gdhHit Y (G := G) pa pb q)

/-- The distribution of the public values of the two key pairs. -/
noncomputable def gdhPubDist (μ : PMF (W × W)) : PMF (W × W) :=
  μ.bind fun a => μ.map fun b => (a.2, b.2)

/-- **The keyed game of a GDH side** accepts as the runs against the flagged oracle at the public
values of two key pairs drawn by `μ`, whenever the side answers as `gdhAns` at them. -/
theorem accept_gdhSide (s : Side S GdhOp) (real : Bool) (hk : s.keys = [(0, Y.kTy), (1, Y.kTy)])
    (hs : ∀ (v₀ v₁ : S.Car Y.kTy) o vs, s.answer [⟨Y.kTy, v₀⟩, ⟨Y.kTy, v₁⟩] o vs =
      gdhAns Y real (ddhOracle G) (Y.kOf ⟨Y.kTy, v₀⟩).2 (Y.kOf ⟨Y.kTy, v₁⟩).2 (o, vs))
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    s.keyed.accept B = ((gdhPubDist μ).bind fun p =>
      (OracleAdv.run (gdhFlagOracle Y real p.1 p.2) B false).map Prod.fst) true := by
  have hplain : ∀ pa pb : W,
      (OracleAdv.run (fun (_ : Unit) q => PMF.pure (gdhAns Y real (ddhOracle G) pa pb q, ()))
        B ()).map Prod.fst =
      (OracleAdv.run (gdhFlagOracle Y real pa pb) B false).map Prod.fst := by
    intro pa pb
    have h := OracleAdv.run_map_state (gdhFlagOracle Y real pa pb)
      (fun (_ : Unit) q => PMF.pure (gdhAns Y real (ddhOracle G) pa pb q, ()))
      (fun _ => ()) (fun _ _ => by simp [gdhFlagOracle, PMF.pure_map]) B false
    rw [← h, PMF.map_comp]
    rfl
  have hbind : ∀ {X : Type} (f : W × W → PMF X),
      (S.dist Y.kTy).bind (fun v => f (Y.kOf ⟨Y.kTy, v⟩)) = μ.bind f := fun f => by
    have h := PMF.bind_map (S.dist Y.kTy) (fun v => Y.kOf ⟨Y.kTy, v⟩) f
    rw [Y.dist_k] at h
    exact h.symm
  have hL : (keyListDist s.keys).bind (fun k => (OracleAdv.run
      (fun (_ : Unit) (q : GdhOp × List (Val S)) => PMF.pure (s.answer k q.1 q.2, ())) B ()).map
        Prod.fst) = μ.bind fun a => μ.bind fun b =>
      (OracleAdv.run (gdhFlagOracle Y real a.2 b.2) B false).map Prod.fst := by
    simp only [hk, keyListDist, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    simp only [hs, hplain]
    rw [← hbind]
    congr 1
    funext v₀
    exact hbind (fun b => (OracleAdv.run (gdhFlagOracle Y real (Y.kOf ⟨Y.kTy, v₀⟩).2 b.2) B
      false).map Prod.fst)
  have hR : (gdhPubDist μ).bind (fun p =>
      (OracleAdv.run (gdhFlagOracle Y real p.1 p.2) B false).map Prod.fst) =
      μ.bind fun a => μ.bind fun b =>
        (OracleAdv.run (gdhFlagOracle Y real a.2 b.2) B false).map Prod.fst := by
    simp only [gdhPubDist, PMF.bind_bind, PMF.bind_map]
    rfl
  simp only [KeyedGame.accept, Side.keyed]
  rw [hL, hR]

/-! ## The reduction -/

/-- The argument of a call that the decision oracle `O` accepts as the CDH value of `pa`, `pb`
at a test, if any. -/
def gdhFound (O : W → W → W → Bool) (pa pb : W) (q : GdhOp × List (Val S)) : Option W :=
  if decide (q.1 = .test) && O pa pb (Y.wOf (gdhArg q.2 0)) then some (Y.wOf (gdhArg q.2 0))
  else none

/-- **The oracle of the reduction** on the challenge `pa`, `pb` with the decision oracle `O`: the
ideal answers, and the first test argument that `O` accepts. -/
noncomputable def gdhRedOracle (O : W → W → W → Bool) (pa pb : W) (found : Option W)
    (q : GdhOp × List (Val S)) : PMF (List (Val S) × Option W) :=
  PMF.pure (gdhAns Y false O pa pb q, found.or (gdhFound Y O pa pb q))

/-- The output of the reduction: the first accepted test argument, the default group element
when there is none. -/
noncomputable def gdhOut (O : W → W → W → Bool) (pa pb : W)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) : PMF W :=
  (OracleAdv.run (gdhRedOracle Y O pa pb) B none).map fun z => z.2.getD (Y.wOf S.dfltVal)

/-- **The reduction to the GapDH game**: on the challenge `pa`, `pb` with the decision oracle
`O`, run `B` against the ideal answers and output the first test argument that `O` accepts. -/
noncomputable def gdhRed (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    GapDH_Adversary W :=
  fun O pa pb => liftPMF (gdhOut Y O pa pb B)

/-- **The GapDH advantage of the reduction** as a probability over the key pairs, when the key
generation of `G` is the lift of `μ`. -/
theorem gapDH_advantage_gdhRed (hkg : G.keygen = liftPMF μ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    GapDH_Advantage G (gdhRed Y B) =
      (μ.bind fun a => μ.bind fun b =>
        (gdhOut Y (ddhOracle G) a.2 b.2 B).map fun z => decide (z = G.cdh a.2 b.2)) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  simp only [SPComp.monad_bind_eq, gdhRed, hkg]
  rw [liftPMF_bind_apply]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [liftPMF_bind_apply, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [liftPMF_bind_apply, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-- **The flag in the ideal game is at most the success of the reduction.** At the public values
`pa`, `pb`, the probability that the run against the flagged ideal oracle raises the flag is at
most the probability that the reduction with the decision oracle of `G` outputs the CDH value. -/
theorem gdhFlag_le_gdhOut (pa pb : W) (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    ((OracleAdv.run (gdhFlagOracle Y false pa pb) B false).map Prod.snd) true ≤
      ((gdhOut Y (ddhOracle G) pa pb B).map fun z => decide (z = G.cdh pa pb)) true := by
  have hO : ∀ (found : Option W) (q : GdhOp × List (Val S)),
      (gdhRedOracle Y (ddhOracle G) pa pb found q).map (Prod.map id Option.isSome) =
        gdhFlagOracle Y false pa pb found.isSome q := by
    intro found q
    simp only [gdhRedOracle, gdhFlagOracle, PMF.pure_map, Prod.map, id]
    congr 2
    cases found <;> simp [gdhFound, gdhHit, Option.or]
    split <;> simp_all
  have h := OracleAdv.run_map_state (gdhRedOracle Y (ddhOracle G) pa pb)
    (gdhFlagOracle Y false pa pb) Option.isSome hO B none
  have hinv := OracleAdv.run_support_inv (gdhRedOracle Y (ddhOracle G) pa pb)
    (fun found => ∀ w, found = some w → w = G.cdh pa pb) (fun found q x hf hx w hw => by
      simp only [gdhRedOracle, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      cases found with
      | some w' => exact hf w (by simpa [Option.or] using hw)
      | none =>
        simp only [Option.or, gdhFound] at hw
        split at hw
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          cases hw
          simpa [ddhOracle] using hc.2
        · cases hw) B none (fun w hw => by cases hw)
  rw [show (none : Option W).isSome = false from rfl] at h
  rw [← h, PMF.map_comp, gdhOut, PMF.map_comp]
  simp only [PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ (OracleAdv.run (gdhRedOracle Y (ddhOracle G) pa pb) B none).support
  · rcases hz2 : z.2 with _ | w
    · simp [hz2]
    · have hw := hinv z hz w hz2
      simp [hz2, hw]
  · simp [(PMF.apply_eq_zero_iff _ _).2 hz]

/-! ## The bound -/

/-- **The advantage between the keyed games of the GDH sides** is at most the GapDH advantage of
the reduction `gdhRed`, when the key generation of `G` is the lift of `μ`. -/
theorem gdh_keyed_adv_le (hkg : G.keygen = liftPMF μ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    KeyedGame.advantage (gdhRealSide Y).keyed (gdhIdealSide Y).keyed B ≤
      GapDH_Advantage G (gdhRed Y B) := by
  rw [KeyedGame.advantage, accept_gdhSide Y _ true rfl (gdhRealSide_answer Y),
    accept_gdhSide Y _ false rfl (gdhIdealSide_answer Y), absDiff_comm]
  let P₁ : PMF (Bool × Bool) := (gdhPubDist μ).bind fun p =>
    OracleAdv.run (gdhFlagOracle Y false p.1 p.2) B false
  let P₂ : PMF (Bool × Bool) := (gdhPubDist μ).bind fun p =>
    OracleAdv.run (gdhFlagOracle Y true p.1 p.2) B false
  have hP : ∀ (a t : Bool), id t = false → P₁ (a, t) = P₂ (a, t) := by
    intro a t ht
    simp only [P₁, P₂, PMF.bind_apply]
    refine tsum_congr fun p => ?_
    congr 1
    have h := OracleAdv.run_map_eq_off_bad (gdhFlagOracle Y false p.1 p.2)
      (gdhFlagOracle Y true p.1 p.2) id id id
      (fun f q hf z hz => by
        simp only [gdhFlagOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp_all)
      (fun f q hf z hz => by
        simp only [gdhFlagOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp_all)
      (fun s₁ s₂ q hs hb r u hu => by
        simp only [id] at hs hb hu
        subst hs hb hu
        simp only [gdhFlagOracle, PMF.pure_map, Prod.map, id, Bool.false_or, PMF.pure_apply]
        obtain ⟨o, vs⟩ := q
        cases o <;> simp [gdhAns, gdhHit]
        grind) B false false rfl a t ht
    simpa [Prod.map_id, PMF.map_id] using h
  have hb := OracleAdv.absDiff_fst_le_bad id P₁ P₂ hP
  simp only [P₁, P₂, PMF.map_bind] at hb
  refine hb.trans ?_
  rw [gapDH_advantage_gdhRed Y hkg B]
  simp only [gdhPubDist, PMF.bind_bind, PMF.bind_map, PMF.bind_apply, Function.comp_def]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun b =>
    mul_le_mul' le_rfl (gdhFlag_le_gdhOut Y a.2 b.2 B))

variable (nq : GdhOp → ParamId)

/-- **The advantage of the GDH game of the library.** Against every adversary within a grade
admitted by the replication parameters, the advantage between the replications of `gdhReal` and
`gdhIdeal` is at most the GapDH advantage of the reduction `gdhRed`, when the key generation of
`G` is the lift of `μ`. -/
theorem gdh_adv_le (hkg : G.keygen = liftPMF μ) (q : GdhOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((gdhReal Y).reuse q 0 nq).repl ρ dflt)
      (((gdhIdeal Y).reuse q 0 nq).repl ρ dflt) B ≤ GapDH_Advantage G (gdhRed Y B) := by
  rw [KeyedGame.advantage, gdhReal, gdhIdeal, Side.reuse_game, Side.reuse_game,
    Side.accept_toPkg _ gdhOps _ _ q ρ hρ mem_gdhOps (gdhRealSide_toPkgOk Y) dflt B hB,
    Side.accept_toPkg _ gdhOps _ _ q ρ hρ mem_gdhOps (gdhIdealSide_toPkgOk Y) dflt B hB]
  exact gdh_keyed_adv_le Y hkg B

/-- **The GDH equivalence of the library** (CryptoVerif's `gdh`): the replications of `gdhReal`
and `gdhIdeal` with the injective replication parameters `nq`, and the bound the GapDH advantage
of the reduction `gdhRed`, at every grade, when the key generation of `G` is the lift of `μ`. -/
noncomputable def gdhLib (hkg : G.keygen = liftPMF μ) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (gdhArgTy Y) (gdhResTy Y) (gdhReal Y) (gdhIdeal Y) 0 nq hnq dflt
    (fun _ => rfl) (fun o => by cases o <;> rfl) (fun _ => rfl) (fun o => by cases o <;> rfl)
    (fun _ B => GapDH_Advantage G (gdhRed Y B)) (fun _ => monotone_const)
    fun q ρ hρ B hB => gdh_adv_le Y nq hkg q ρ (fun o => (hρ o).ge) dflt B hB

end CatCrypt.GameLang.Lib

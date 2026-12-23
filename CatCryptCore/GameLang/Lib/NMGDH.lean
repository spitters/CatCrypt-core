/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.GDH
public import CatCryptCore.GameLang.Lib.MultiKey

/-!
# The `n x m` gap Diffie-Hellman game from one pair by random self-reduction

The `n x m` gap Diffie-Hellman game of CryptoVerif's library without compromise of exponents:
`n` public values `A_i`, `m` public values `B_j`, the test `test(i, j, z)` of `z = cdh A_i B_j`
and the decision oracle, as a pair of stateless sides over two key tables:

```
nmReal:   a <-R aTy; b <-R bTy;  ga(i) := pubA(a, i);  gb(j) := pubB(b, j);
          test(i, j, z) := (z = cdh(A_i, B_j));  ddh(u, v, w) := (w = cdh(u, v))
nmIdeal:  the same with test(i, j, z) := false
```

The two keyed games are identical until the adversary asks a test at a CDH value, so the
advantage is at most the probability of that flag in the ideal game (`nm_adv_le_flag`). The
reduction `nmRed` receives one GapDH challenge `X`, `Y`, rerandomises `X` at each of the `n`
indices and `Y` at each of the `m` indices (`GapDHRerand`), runs the adversary against the ideal
answers at the rerandomised public values with its own decision oracle, and outputs the
unblinded argument of the first test its decision oracle accepts. Rerandomised public values
have the law of fresh ones (`nmPub_rer`), and an accepted test argument unblinds to the CDH value
of the challenge (`GapDHRerand.unblind_cdh`), so the bound has no loss factor
(`nm_keyed_adv_le`), and `nmGdhLib` is the equivalence of the library.

A rerandomiser exists for the additive group of a finite commutative ring with the product as
Diffie-Hellman function (`addRerand`), with uniform offsets `X + r` and the unblinding
`z - r Y - t X - r t`.

## Main definitions

* `GapDHRerand` — a rerandomiser of public values with its unblinding.
* `NmGdhSyms`, `nmRealSide`, `nmIdealSide` — the signature and the two sides.
* `nmAns`, `nmHit`, `nmFlagOracle`, `nmPub` — the answers at tables of public values, the test
  at a CDH value, the oracle with its flag, and the law of the tables.
* `nmFound`, `nmRedOracle`, `nmOut`, `nmRed` — the reduction to the GapDH game.
* `nmGdhLib` — the `n x m` GDH equivalence of the library.
* `addRerand` — the rerandomiser of the additive group of a finite commutative ring.

## Main results

* `accept_nmSide` — the keyed game of a side as runs against the flagged oracle.
* `nm_adv_le_flag` — the advantage is at most the flag in the ideal game.
* `nmPub_rer` — rerandomised tables have the law of fresh tables.
* `nmFlag_le_run`, `nmFlag_le_nmOut` — the flag is at most the success of the reduction.
* `nm_keyed_adv_le` — the advantage is at most the GapDH advantage of `nmRed`.

## References

* Blanchet, *CryptoVerif: a computationally-sound security protocol verifier* (the `GDH` macro
  of the library of primitives).
* Okamoto, Pointcheval, *The Gap-Problems: A New Class of Problems for the Security of
  Cryptographic Schemes*, PKC 2001.
* Blanchet, Boutry, Doczkal, Grégoire, Strub, *CV2EC: Getting the Best of Both Worlds*,
  CSF 2024, Sec. IV-D (the GDH bound after Theorem 3, an unnumbered displayed inequality; the
  DDH oracle determines the query that raises the bad event, so no guess of it is needed).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib.NMDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Assumptions
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

/-- Independent images of draws are the image of the independent draws. -/
theorem piFin_map_eq {α β : Type} (f : α → β) {k : ℕ} (p : Fin k → PMF α) :
    PMF.piFin (fun i => (p i).map f) = (PMF.piFin p).map fun v i => f (v i) := by
  have h : (fun i => (p i).map f) = fun i => (p i).bind fun a => PMF.pure (f a) := rfl
  rw [h, piFin_bind]
  simp only [piFin_pure]
  rfl

variable {S : CvSig} {W : Type} [SampleableType W]

/-! ## Rerandomisation of a public value -/

/-- **A rerandomiser of the public values of `G`** whose key pairs are drawn by `μ`: from a
public value `X` it draws an offset and a public value with the law of a fresh public value, and
`unblind` maps the Diffie-Hellman value of two rerandomised public values back to that of the
originals. Offsets are additive (`X * g^r`, any cyclic group, uniform exponents) or
multiplicative (`X^r`, prime order or a nominal group, exponents in `EU`). -/
structure GapDHRerand (G : GapDHDef W) (μ : PMF (W × W)) where
  /-- The offsets. -/
  R : Type
  /-- The rerandomiser: an offset and the rerandomised public value. -/
  rer : W → PMF (R × W)
  /-- The Diffie-Hellman value of the originals from that of the rerandomised values. -/
  unblind : R → R → W → W → W → W
  /-- A rerandomised public value has the law of a fresh one, at every public value. -/
  rer_pub : ∀ X ∈ (μ.map Prod.snd).support, (rer X).map Prod.snd = μ.map Prod.snd
  /-- Unblinding the Diffie-Hellman value of two rerandomised values. -/
  unblind_cdh : ∀ X Yc, ∀ c ∈ (rer X).support, ∀ d ∈ (rer Yc).support,
    unblind c.1 d.1 X Yc (G.cdh c.2 d.2) = G.cdh X Yc

/-- **The additive rerandomiser** of the group `(F, +)` with generator `1`, where the public
value of `a` is `a` and `cdh` is the product: the offset `r` is uniform, the rerandomised value
is `X + r`, and `(X + r) (Y + t) - r Y - t X - r t = X Y`. -/
noncomputable def addRerand {F : Type} [SampleableType F] [CommRing F] [Fintype F] [Nonempty F]
    (G : GapDHDef F) (hc : ∀ x y, G.cdh x y = x * y) :
    GapDHRerand G ((PMF.uniformFintype F).map fun a => (a, a)) where
  R := F
  rer X := (PMF.uniformFintype F).map fun r => (r, X + r)
  unblind r t X Yc z := z - r * Yc - t * X - r * t
  rer_pub := by
    intro X _
    simp only [PMF.map_comp, Function.comp_def]
    ext x
    simp only [PMF.map_apply, PMF.uniformFintype_apply]
    simp [eq_comm, ← sub_eq_iff_eq_add']
  unblind_cdh := by
    intro X Yc c hc' d hd
    simp only [PMF.support_map, Set.mem_image] at hc' hd
    obtain ⟨r, -, rfl⟩ := hc'
    obtain ⟨t, -, rfl⟩ := hd
    simp only [hc]
    ring

/-! ## The signature and the sides -/

/-- **The signature of `n x m` GDH**: two types of key tables, drawn as `n` and `m` independent
key pairs of `μ`, the types of the indices and of group elements, and the symbols of the public
value at an index, of the test, of the decision oracle and of `false`. -/
structure NmGdhSyms (S : CvSig) (W : Type) [SampleableType W] (G : GapDHDef W)
    (μ : PMF (W × W)) (n m : ℕ) where
  /-- The type of tables of the key pairs `a_i`. -/
  aTy : S.Ty
  /-- The type of tables of the key pairs `b_j`. -/
  bTy : S.Ty
  /-- The table of a value. -/
  aOf : Val S → Fin n → W × W
  /-- The table of a value. -/
  bOf : Val S → Fin m → W × W
  /-- The tables `a` are `n` independent draws of `μ`. -/
  dist_a : (S.dist aTy).map (fun v => aOf ⟨aTy, v⟩) = PMF.piFin fun _ => μ
  /-- The tables `b` are `m` independent draws of `μ`. -/
  dist_b : (S.dist bTy).map (fun v => bOf ⟨bTy, v⟩) = PMF.piFin fun _ => μ
  /-- The type of the indices `i`. -/
  iTy : S.Ty
  /-- The type of the indices `j`. -/
  jTy : S.Ty
  /-- The type of group elements. -/
  wTy : S.Ty
  /-- The index of a value. -/
  iOf : Val S → Fin n
  /-- The index of a value. -/
  jOf : Val S → Fin m
  /-- The group element of a value. -/
  wOf : Val S → W
  /-- The encoding of group elements. -/
  wVal : W → Val S
  /-- The symbol of the public value `A_i`. -/
  pubAFn : S.Fn
  /-- The symbol of the public value `B_j`. -/
  pubBFn : S.Fn
  /-- The symbol of the test. -/
  testFn : S.Fn
  /-- The symbol of the decision oracle. -/
  ddhFn : S.Fn
  /-- The symbol of `false`. -/
  falseFn : S.Fn
  /-- `pubA(a, i)` encodes the public value of the pair at `i`. -/
  interp_pubA : ∀ a i, S.interp pubAFn [a, i] = wVal (aOf a (iOf i)).2
  /-- `pubB(b, j)` encodes the public value of the pair at `j`. -/
  interp_pubB : ∀ b j, S.interp pubBFn [b, j] = wVal (bOf b (jOf j)).2
  /-- `test(a, b, i, j, z)` tests that `z` is the CDH value of `A_i` and `B_j`. -/
  interp_test : ∀ a b i j z, S.interp testFn [a, b, i, j, z] =
    S.boolVal (ddhOracle G (aOf a (iOf i)).2 (bOf b (jOf j)).2 (wOf z))
  /-- `ddh(u, v, w)` is the decision oracle at the decoded group elements. -/
  interp_ddh : ∀ u v w,
    S.interp ddhFn [u, v, w] = S.boolVal (ddhOracle G (wOf u) (wOf v) (wOf w))
  /-- `false` is the Boolean `false`. -/
  interp_false : S.interp falseFn [] = S.boolVal false

variable {G : GapDHDef W} {μ : PMF (W × W)} {n m : ℕ} (Sy : NmGdhSyms S W G μ n m)

/-- The argument variables: `i` of `ga`, `j` of `gb`, `i, j, z` of the test, `u, v, w` of the
decision oracle. -/
def nmArgs : GdhOp → List Var
  | .ga => [2]
  | .gb => [3]
  | .test => [4, 5, 6]
  | .ddh => [7, 8, 9]

/-- The argument types of the oracles. -/
def nmArgTy : GdhOp → List S.Ty
  | .ga => [Sy.iTy]
  | .gb => [Sy.jTy]
  | .test => [Sy.iTy, Sy.jTy, Sy.wTy]
  | .ddh => [Sy.wTy, Sy.wTy, Sy.wTy]

/-- The result types of the oracles. -/
def nmResTy : GdhOp → List S.Ty
  | .ga | .gb => [Sy.wTy]
  | .test | .ddh => [S.boolTy]

/-- **The real side**: the key tables `0` and `1`, the public values at an index, the test of
the CDH value at a pair of indices and the decision oracle. -/
def nmRealSide : Side S GdhOp where
  keys := [(0, Sy.aTy), (1, Sy.bTy)]
  args := nmArgs
  res
    | .ga => [.app Sy.pubAFn [.var 0 [], .var 2 []]]
    | .gb => [.app Sy.pubBFn [.var 1 [], .var 3 []]]
    | .test => [.app Sy.testFn [.var 0 [], .var 1 [], .var 4 [], .var 5 [], .var 6 []]]
    | .ddh => [.app Sy.ddhFn [.var 7 [], .var 8 [], .var 9 []]]

/-- **The ideal side**: the real side with the test answering `false`. -/
def nmIdealSide : Side S GdhOp where
  keys := [(0, Sy.aTy), (1, Sy.bTy)]
  args := nmArgs
  res
    | .ga => [.app Sy.pubAFn [.var 0 [], .var 2 []]]
    | .gb => [.app Sy.pubBFn [.var 1 [], .var 3 []]]
    | .test => [.app Sy.falseFn []]
    | .ddh => [.app Sy.ddhFn [.var 7 [], .var 8 [], .var 9 []]]

/-- The real side satisfies the side conditions of its package. -/
theorem nmRealSide_toPkgOk : (nmRealSide Sy).toPkgOk gdhOps = true := by
  simp [Side.toPkgOk, nmRealSide, gdhOps, nmArgs, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem nmIdealSide_toPkgOk : (nmIdealSide Sy).toPkgOk gdhOps = true := by
  simp [Side.toPkgOk, nmIdealSide, gdhOps, nmArgs, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-! ## Answers at tables of public values -/

/-- **The answers of the `n x m` GDH oracles** at the public values `pa`, `pb` with the decision
oracle `O`. -/
def nmAns (real : Bool) (O : W → W → W → Bool) (pa : Fin n → W) (pb : Fin m → W) :
    GdhOp × List (Val S) → List (Val S)
  | (.ga, vs) => [Sy.wVal (pa (Sy.iOf (gdhArg vs 0)))]
  | (.gb, vs) => [Sy.wVal (pb (Sy.jOf (gdhArg vs 0)))]
  | (.test, vs) => [S.boolVal (real &&
      O (pa (Sy.iOf (gdhArg vs 0))) (pb (Sy.jOf (gdhArg vs 1))) (Sy.wOf (gdhArg vs 2)))]
  | (.ddh, vs) =>
      [S.boolVal (O (Sy.wOf (gdhArg vs 0)) (Sy.wOf (gdhArg vs 1)) (Sy.wOf (gdhArg vs 2)))]

/-- The answer of the real side at key tables. -/
theorem nmRealSide_answer (v₀ : S.Car Sy.aTy) (v₁ : S.Car Sy.bTy) (o : GdhOp)
    (vs : List (Val S)) :
    (nmRealSide Sy).answer [⟨Sy.aTy, v₀⟩, ⟨Sy.bTy, v₁⟩] o vs =
      nmAns Sy true (ddhOracle G) (fun i => (Sy.aOf ⟨Sy.aTy, v₀⟩ i).2)
        (fun j => (Sy.bOf ⟨Sy.bTy, v₁⟩ j).2) (o, vs) := by
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, nmRealSide, nmArgs, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, nmAns, gdhArg, Sy.interp_pubA, Sy.interp_pubB,
      Sy.interp_test, Sy.interp_ddh]

/-- The answer of the ideal side at key tables. -/
theorem nmIdealSide_answer (v₀ : S.Car Sy.aTy) (v₁ : S.Car Sy.bTy) (o : GdhOp)
    (vs : List (Val S)) :
    (nmIdealSide Sy).answer [⟨Sy.aTy, v₀⟩, ⟨Sy.bTy, v₁⟩] o vs =
      nmAns Sy false (ddhOracle G) (fun i => (Sy.aOf ⟨Sy.aTy, v₀⟩ i).2)
        (fun j => (Sy.bOf ⟨Sy.bTy, v₁⟩ j).2) (o, vs) := by
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, nmIdealSide, nmArgs, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, nmAns, gdhArg, Sy.interp_pubA, Sy.interp_pubB,
      Sy.interp_false, Sy.interp_ddh]

/-- Whether a call is the test at the CDH value of the public values at its indices. -/
def nmHit (pa : Fin n → W) (pb : Fin m → W) (q : GdhOp × List (Val S)) : Bool :=
  decide (q.1 = .test) && ddhOracle G (pa (Sy.iOf (gdhArg q.2 0))) (pb (Sy.jOf (gdhArg q.2 1)))
    (Sy.wOf (gdhArg q.2 2))

/-- **The `n x m` GDH oracle with the flag of a test at a CDH value.** -/
noncomputable def nmFlagOracle (real : Bool) (pa : Fin n → W) (pb : Fin m → W) (f : Bool)
    (q : GdhOp × List (Val S)) : PMF (List (Val S) × Bool) :=
  PMF.pure (nmAns Sy real (ddhOracle G) pa pb q, f || nmHit Sy (G := G) pa pb q)

/-- The distribution of the tables of public values: independent public values of `μ`. -/
noncomputable def nmPub (μ : PMF (W × W)) (n m : ℕ) : PMF ((Fin n → W) × (Fin m → W)) :=
  (PMF.piFin fun _ : Fin n => μ.map Prod.snd).bind fun pa =>
    (PMF.piFin fun _ : Fin m => μ.map Prod.snd).map fun pb => (pa, pb)

/-- **The keyed game of an `n x m` side** accepts as the runs against the flagged oracle at
tables of independent public values, whenever the side answers as `nmAns` at them. -/
theorem accept_nmSide (s : Side S GdhOp) (real : Bool) (hk : s.keys = [(0, Sy.aTy), (1, Sy.bTy)])
    (hs : ∀ (v₀ : S.Car Sy.aTy) (v₁ : S.Car Sy.bTy) o vs,
      s.answer [⟨Sy.aTy, v₀⟩, ⟨Sy.bTy, v₁⟩] o vs =
        nmAns Sy real (ddhOracle G) (fun i => (Sy.aOf ⟨Sy.aTy, v₀⟩ i).2)
          (fun j => (Sy.bOf ⟨Sy.bTy, v₁⟩ j).2) (o, vs))
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    s.keyed.accept B = ((nmPub μ n m).bind fun p =>
      (OracleAdv.run (nmFlagOracle Sy real p.1 p.2) B false).map Prod.fst) true := by
  have hplain : ∀ (pa : Fin n → W) (pb : Fin m → W),
      (OracleAdv.run (fun (_ : Unit) q => PMF.pure (nmAns Sy real (ddhOracle G) pa pb q, ()))
        B ()).map Prod.fst =
      (OracleAdv.run (nmFlagOracle Sy real pa pb) B false).map Prod.fst := by
    intro pa pb
    have h := OracleAdv.run_map_state (nmFlagOracle Sy real pa pb)
      (fun (_ : Unit) q => PMF.pure (nmAns Sy real (ddhOracle G) pa pb q, ()))
      (fun _ => ()) (fun _ _ => by simp [nmFlagOracle, PMF.pure_map]) B false
    rw [← h, PMF.map_comp]
    rfl
  have hbindA : ∀ {X : Type} (f : (Fin n → W × W) → PMF X),
      (S.dist Sy.aTy).bind (fun v => f (Sy.aOf ⟨Sy.aTy, v⟩)) =
        (PMF.piFin fun _ : Fin n => μ).bind f := fun f => by
    have h := PMF.bind_map (S.dist Sy.aTy) (fun v => Sy.aOf ⟨Sy.aTy, v⟩) f
    rw [Sy.dist_a] at h
    exact h.symm
  have hbindB : ∀ {X : Type} (f : (Fin m → W × W) → PMF X),
      (S.dist Sy.bTy).bind (fun v => f (Sy.bOf ⟨Sy.bTy, v⟩)) =
        (PMF.piFin fun _ : Fin m => μ).bind f := fun f => by
    have h := PMF.bind_map (S.dist Sy.bTy) (fun v => Sy.bOf ⟨Sy.bTy, v⟩) f
    rw [Sy.dist_b] at h
    exact h.symm
  have hL : (keyListDist s.keys).bind (fun k => (OracleAdv.run
      (fun (_ : Unit) (q : GdhOp × List (Val S)) => PMF.pure (s.answer k q.1 q.2, ())) B ()).map
        Prod.fst) = (PMF.piFin fun _ : Fin n => μ).bind fun ka =>
          (PMF.piFin fun _ : Fin m => μ).bind fun kb =>
      (OracleAdv.run (nmFlagOracle Sy real (fun i => (ka i).2) (fun j => (kb j).2)) B
        false).map Prod.fst := by
    simp only [hk, keyListDist, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
    simp only [hs, hplain]
    rw [← hbindA]
    congr 1
    funext v₀
    exact hbindB (fun kb => (OracleAdv.run (nmFlagOracle Sy real
      (fun i => (Sy.aOf ⟨Sy.aTy, v₀⟩ i).2) (fun j => (kb j).2)) B false).map Prod.fst)
  have hR : (nmPub μ n m).bind (fun p =>
      (OracleAdv.run (nmFlagOracle Sy real p.1 p.2) B false).map Prod.fst) =
      (PMF.piFin fun _ : Fin n => μ).bind fun ka =>
          (PMF.piFin fun _ : Fin m => μ).bind fun kb =>
      (OracleAdv.run (nmFlagOracle Sy real (fun i => (ka i).2) (fun j => (kb j).2)) B
        false).map Prod.fst := by
    simp only [nmPub, piFin_map_eq, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  simp only [KeyedGame.accept, Side.keyed]
  rw [hL, hR]

/-- **The advantage between the keyed games of the sides is at most the flag** in the ideal
game. -/
theorem nm_adv_le_flag (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    KeyedGame.advantage (nmRealSide Sy).keyed (nmIdealSide Sy).keyed B ≤
      ((nmPub μ n m).bind fun p =>
        (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) true := by
  rw [KeyedGame.advantage, accept_nmSide Sy _ true rfl (nmRealSide_answer Sy),
    accept_nmSide Sy _ false rfl (nmIdealSide_answer Sy), absDiff_comm]
  let P₁ : PMF (Bool × Bool) := (nmPub μ n m).bind fun p =>
    OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false
  let P₂ : PMF (Bool × Bool) := (nmPub μ n m).bind fun p =>
    OracleAdv.run (nmFlagOracle Sy true p.1 p.2) B false
  have hP : ∀ (a t : Bool), id t = false → P₁ (a, t) = P₂ (a, t) := by
    intro a t ht
    simp only [P₁, P₂, PMF.bind_apply]
    refine tsum_congr fun p => ?_
    congr 1
    have h := OracleAdv.run_map_eq_off_bad (nmFlagOracle Sy false p.1 p.2)
      (nmFlagOracle Sy true p.1 p.2) id id id
      (fun f q hf z hz => by
        simp only [nmFlagOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp_all)
      (fun f q hf z hz => by
        simp only [nmFlagOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp_all)
      (fun s₁ s₂ q hs hb r u hu => by
        simp only [id] at hs hb hu
        subst hs hb hu
        simp only [nmFlagOracle, PMF.pure_map, Prod.map, id, Bool.false_or, PMF.pure_apply]
        obtain ⟨o, vs⟩ := q
        cases o <;> simp [nmAns, nmHit]
        grind) B false false rfl a t ht
    simpa [Prod.map_id, PMF.map_id] using h
  have hb := OracleAdv.absDiff_fst_le_bad id P₁ P₂ hP
  simp only [P₁, P₂, PMF.map_bind] at hb
  exact hb

/-! ## The reduction -/

variable (Rr : GapDHRerand G μ)

/-- The unblinded argument of a test that the decision oracle accepts at the rerandomised public
values of its indices, if any. -/
def nmFound (O : W → W → W → Bool) (X Yc : W) (ra : Fin n → Rr.R × W) (rb : Fin m → Rr.R × W)
    (q : GdhOp × List (Val S)) : Option W :=
  if decide (q.1 = .test) && O (ra (Sy.iOf (gdhArg q.2 0))).2 (rb (Sy.jOf (gdhArg q.2 1))).2
      (Sy.wOf (gdhArg q.2 2)) then
    some (Rr.unblind (ra (Sy.iOf (gdhArg q.2 0))).1 (rb (Sy.jOf (gdhArg q.2 1))).1 X Yc
      (Sy.wOf (gdhArg q.2 2)))
  else none

/-- **The oracle of the reduction** on the challenge `X`, `Yc` rerandomised as `ra`, `rb`: the
ideal answers at the rerandomised public values and the first unblinded accepted test argument. -/
noncomputable def nmRedOracle (O : W → W → W → Bool) (X Yc : W) (ra : Fin n → Rr.R × W)
    (rb : Fin m → Rr.R × W) (found : Option W) (q : GdhOp × List (Val S)) :
    PMF (List (Val S) × Option W) :=
  PMF.pure (nmAns Sy false O (fun i => (ra i).2) (fun j => (rb j).2) q,
    found.or (nmFound Sy Rr O X Yc ra rb q))

/-- The output of the reduction: rerandomise `X` at the `n` indices and `Yc` at the `m` indices,
run `B`, output the first unblinded accepted test argument. -/
noncomputable def nmOut (O : W → W → W → Bool) (X Yc : W)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) : PMF W :=
  (PMF.piFin fun _ : Fin n => Rr.rer X).bind fun ra =>
    (PMF.piFin fun _ : Fin m => Rr.rer Yc).bind fun rb =>
      (OracleAdv.run (nmRedOracle Sy Rr O X Yc ra rb) B none).map fun z =>
        z.2.getD (Sy.wOf S.dfltVal)

/-- **The reduction of `n x m` GDH to the GapDH game.** -/
noncomputable def nmRed (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    GapDH_Adversary W :=
  fun O X Yc => liftPMF (nmOut Sy Rr O X Yc B)

/-- **The GapDH advantage of the reduction** as a probability over the key pairs, when the key
generation of `G` is the lift of `μ`. -/
theorem gapDH_advantage_nmRed (hkg : G.keygen = liftPMF μ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    GapDH_Advantage G (nmRed Sy Rr B) =
      (μ.bind fun a => μ.bind fun b =>
        (nmOut Sy Rr (ddhOracle G) a.2 b.2 B).map fun z => decide (z = G.cdh a.2 b.2)) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  simp only [SPComp.monad_bind_eq, nmRed, hkg]
  rw [liftPMF_bind_apply]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [liftPMF_bind_apply, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [liftPMF_bind_apply, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-- **The rerandomisation law.** The tables of rerandomised public values of a challenge in the
support have the law of tables of fresh public values. -/
theorem nmPub_rer (X Yc : W) (hX : X ∈ (μ.map Prod.snd).support)
    (hY : Yc ∈ (μ.map Prod.snd).support) :
    ((PMF.piFin fun _ : Fin n => Rr.rer X).bind fun ra =>
      (PMF.piFin fun _ : Fin m => Rr.rer Yc).map fun rb =>
        ((fun i => (ra i).2 : Fin n → W), (fun j => (rb j).2 : Fin m → W))) = nmPub μ n m := by
  have ha : (PMF.piFin fun _ : Fin n => Rr.rer X).map (fun ra i => (ra i).2) =
      PMF.piFin fun _ : Fin n => μ.map Prod.snd := by
    rw [← piFin_map_eq, Rr.rer_pub X hX]
  have hb : (PMF.piFin fun _ : Fin m => Rr.rer Yc).map (fun rb j => (rb j).2) =
      PMF.piFin fun _ : Fin m => μ.map Prod.snd := by
    rw [← piFin_map_eq, Rr.rer_pub Yc hY]
  rw [nmPub, ← ha, ← hb]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- **The flag is at most the success of the run of the reduction** at rerandomised tables in
the supports: an accepted test argument unblinds to the CDH value of the challenge. -/
theorem nmFlag_le_run (X Yc : W) (ra : Fin n → Rr.R × W) (rb : Fin m → Rr.R × W)
    (hra : ∀ i, ra i ∈ (Rr.rer X).support) (hrb : ∀ j, rb j ∈ (Rr.rer Yc).support)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    ((OracleAdv.run (nmFlagOracle Sy false (fun i => (ra i).2) (fun j => (rb j).2)) B
      false).map Prod.snd) true ≤
      ((OracleAdv.run (nmRedOracle Sy Rr (ddhOracle G) X Yc ra rb) B none).map fun z =>
        decide (z.2.getD (Sy.wOf S.dfltVal) = G.cdh X Yc)) true := by
  have hO : ∀ (found : Option W) (q : GdhOp × List (Val S)),
      (nmRedOracle Sy Rr (ddhOracle G) X Yc ra rb found q).map (Prod.map id Option.isSome) =
        nmFlagOracle Sy false (fun i => (ra i).2) (fun j => (rb j).2) found.isSome q := by
    intro found q
    simp only [nmRedOracle, nmFlagOracle, PMF.pure_map, Prod.map, id]
    congr 2
    cases found <;> simp [nmFound, nmHit, Option.or]
    split <;> simp_all
  have h := OracleAdv.run_map_state (nmRedOracle Sy Rr (ddhOracle G) X Yc ra rb)
    (nmFlagOracle Sy false (fun i => (ra i).2) (fun j => (rb j).2)) Option.isSome hO B none
  have hinv := OracleAdv.run_support_inv (nmRedOracle Sy Rr (ddhOracle G) X Yc ra rb)
    (fun found => ∀ w, found = some w → w = G.cdh X Yc) (fun found q x hf hx w hw => by
      simp only [nmRedOracle, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      cases found with
      | some w' => exact hf w (by simpa [Option.or] using hw)
      | none =>
        simp only [Option.or, nmFound] at hw
        split at hw
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, ddhOracle] at hc
          cases hw
          rw [hc.2]
          exact Rr.unblind_cdh X Yc _ (hra _) _ (hrb _)
        · cases hw) B none (fun w hw => by cases hw)
  rw [show (none : Option W).isSome = false from rfl] at h
  rw [← h, PMF.map_comp]
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ (OracleAdv.run (nmRedOracle Sy Rr (ddhOracle G) X Yc ra rb) B none).support
  · rcases hz2 : z.2 with _ | w
    · simp [hz2]
    · have hw := hinv z hz w hz2
      simp [hz2, hw]
  · simp [(PMF.apply_eq_zero_iff _ _).2 hz]

/-- **The flag in the ideal game over fresh tables is at most the success of the reduction**
over a fresh challenge. -/
theorem nmFlag_le_nmOut (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    ((nmPub μ n m).bind fun p =>
      (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) true ≤
      (μ.bind fun a => μ.bind fun b =>
        (nmOut Sy Rr (ddhOracle G) a.2 b.2 B).map fun z => decide (z = G.cdh a.2 b.2)) true := by
  have hmono : ∀ {α : Type} (p : PMF α) (f g : α → PMF Bool),
      (∀ x ∈ p.support, f x true ≤ g x true) → (p.bind f) true ≤ (p.bind g) true := by
    intro α p f g hfg
    simp only [PMF.bind_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ p.support
    · exact mul_le_mul' le_rfl (hfg x hx)
    · simp [(PMF.apply_eq_zero_iff _ _).2 hx]
  have hconst : (nmPub μ n m).bind (fun p =>
      (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) =
      μ.bind fun _ => μ.bind fun _ => (nmPub μ n m).bind (fun p =>
        (OracleAdv.run (nmFlagOracle Sy false p.1 p.2) B false).map Prod.snd) := by
    simp only [PMF.bind_const]
  rw [hconst]
  refine hmono _ _ _ fun a ha => hmono _ _ _ fun b hb => ?_
  have hX : a.2 ∈ (μ.map Prod.snd).support := by
    rw [PMF.support_map]
    exact ⟨a, ha, rfl⟩
  have hY : b.2 ∈ (μ.map Prod.snd).support := by
    rw [PMF.support_map]
    exact ⟨b, hb, rfl⟩
  rw [← nmPub_rer Rr a.2 b.2 hX hY]
  simp only [nmOut, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine hmono _ _ _ fun ra hra => ?_
  refine hmono _ _ _ fun rb hrb => ?_
  exact nmFlag_le_run Sy Rr a.2 b.2 ra rb (mem_support_piFin hra) (mem_support_piFin hrb) B

/-! ## The bound and the equivalence -/

/-- **`n x m` GDH from one pair, without loss.** The advantage between the keyed games of the
`n x m` sides is at most the GapDH advantage of the reduction `nmRed`, when the key generation of
`G` is the lift of `μ`. -/
theorem nm_keyed_adv_le (hkg : G.keygen = liftPMF μ)
    (B : OracleAdv (GdhOp × List (Val S)) (List (Val S)) Bool) :
    KeyedGame.advantage (nmRealSide Sy).keyed (nmIdealSide Sy).keyed B ≤
      GapDH_Advantage G (nmRed Sy Rr B) := by
  rw [gapDH_advantage_nmRed Sy Rr hkg B]
  exact (nm_adv_le_flag Sy B).trans (nmFlag_le_nmOut Sy Rr B)

/-- **The `n x m` GDH equivalence of the library** (CryptoVerif's `GDH` without compromise of
exponents): the replications of the one-shot games of `nmRealSide` and `nmIdealSide` with the
injective replication parameters `nq`, with the bound the GapDH advantage of `nmRed` at every
grade, when the key generation of `G` is the lift of `μ`. -/
noncomputable def nmGdhLib (hkg : G.keygen = liftPMF μ) (nq : GdhOp → ParamId)
    (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofSides (nmArgTy Sy) (nmResTy Sy) (nmRealSide Sy) (nmIdealSide Sy) gdhOps mem_gdhOps
    nq hnq dflt (nmRealSide_toPkgOk Sy) (nmIdealSide_toPkgOk Sy)
    (fun B => GapDH_Advantage G (nmRed Sy Rr B)) (nm_keyed_adv_le Sy Rr hkg)

end CatCrypt.GameLang.Lib.NMDH

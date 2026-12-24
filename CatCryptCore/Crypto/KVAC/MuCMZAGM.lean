/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KVAC.MacNHelpAGMProof
public import CatCryptCore.Crypto.KVAC.MacNHelpAGMAssembly
public import CatCryptCore.Crypto.KVAC.MacNHelpAGMTimed
public import CatCryptCore.Crypto.Assumptions.KDL
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveReductionPMF
public import CatCryptCore.Examples.CyclicGroupDDHTimed

/-!
# The algebraic MAC μCMZ in the algebraic group model: statements

The MAC of μCMZ on `n` scalar attributes (the `n`-attribute `MAC_GGM` of CMZ14 with the public
parameters of Orrù 2024), as an instance `AlgMac.muCMZ G n` of the record `AlgMac`, the
uf-cmva-Help advantage of an `AlgMac`, the algebraic adversaries of `muCMZ`, and the statement
of unforgeability with a reduction to the `3`-discrete-logarithm problem.

* The parameter is a second generator `H`, uniform.
* The key is `(x0, x_r, (x_i)_i)`, uniform; the issuer parameters are
  `(H^{x0}, g^{x_r}, (g^{x_i})_i)`.
* `MAC(sk, m)` with coins `U` is `(U, U^{x0 + x_r + Σ x_i m_i})`.
* `Verify(sk, m, (U, V))` accepts when `U ≠ 1` and `V = U^{x0 + x_r + Σ x_i m_i}`.
* The helper predicate at `(A0, A_r, (A_i)_i, Z)` tests `Z = A0^{x0} A_r^{x_r} Π A_i^{x_i}`, the
  equation that the verifier of a presentation checks on the commitments.

The term `x_r` has the fixed coefficient `1`: without it `(H, H^{x0})` is a valid tag on the
zero message.

Tags are rerandomisable, so the forgery game uses the freshness test `AlgMac.weakFresh`.

## Main definitions

* `AlgMac.MuCMZ.macExp`, `AlgMac.muCMZ` — the exponent of a tag and the record instance.
* `AlgMac.UFCMVAHelp_Advantage` — the uf-cmva-Help advantage of an `AlgMac`.
* `MuCMZAGM.AlgAdv`, `MuCMZAGM.AlgAdv.toAdv` — algebraic adversaries and their evaluation.
* `MuCMZAGM.simO`, `MuCMZAGM.reductionAlg` — the oracle simulator and the `3`-DL adversary of
  the reduction.
* `MuCMZAGM.experiment` — the experiment of the reduction, with the events `WinEvent`,
  `KDLEvent` and `SZEvent`.

## Main results

* `AlgMac.muCMZ_correct` — a tag with `U ≠ 1` verifies.
* `MuCMZAGM.run_toAdv_eq_simO` — the helper oracle at the key `a + b χ` is `simO`.
* `MuCMZAGM.setup_coupling`, `MuCMZAGM.advantage_eq_gameWin` — the game is the experiment.
* `MuCMZAGM.advantage_le_win` — the advantage is at most the probability of the winning event.
* `MuCMZAGM.kdlEvent_le` — the `3`-DL event is bounded by the advantage of `reductionAlg`.
* `MuCMZAGM.vals_eq_zero` — the algebraic lemma: a forgery equation that holds as an identity
  in the secret exponents has `U* = 0`.
* `MuCMZAGM.szEvent_le` — the statistical event has probability at most `4 / p`
  (Schwartz–Zippel at total degree `3`).
* `MuCMZAGM.muCMZ_ufCmvaHelpAGM_le` — the bound by the `3`-DL advantage of `reductionAlg`.

## References

* M. Chase, S. Meiklejohn, G. Zaverucha, *Algebraic MACs and Keyed-Verification Anonymous
  Credentials*, CCS 2014. <https://eprint.iacr.org/2013/516>
* M. Orrù, *Revisiting Keyed-Verification Anonymous Credentials*, 2024.
  <https://eprint.iacr.org/2024/1552>
* G. Fuchsbauer, E. Kiltz, J. Loss, *The Algebraic Group Model and its Applications*,
  CRYPTO 2018. <https://eprint.iacr.org/2017/620>
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KVAC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions.KDL
open CatCryptCore.Examples.CyclicGroupDDH CatCrypt.Examples.OT
open scoped ENNReal

namespace AlgMac

/-- **uf-cmva-Help advantage.** The probability that `A`, with MAC, verification and helper
queries, outputs a valid tag on a message it did not query. -/
noncomputable def UFCMVAHelp_Advantage (M : AlgMac)
    (A : M.Par → M.PK → OracleAdv M.HelpQry M.HelpAns (M.Msg × M.Tag)) : ℝ≥0∞ :=
  prTrue (M.forgeGame M.helpOracle M.weakFresh A) Heap.empty

variable (G : Type) [CGR : CyclicGroupRing G] [DecidableEq G] [DecidableEq CGR.Exp]

/-- The key `(x0, x_r, (x_i)_i)` of μCMZ. -/
abbrev MuCMZ.Key (n : ℕ) := CGR.Exp × CGR.Exp × (Fin n → CGR.Exp)

/-- The exponent `x0 + x_r + Σ x_i m_i` of a μCMZ tag under the key `(x0, x_r, x)`. -/
def MuCMZ.macExp {n : ℕ} (k : MuCMZ.Key G n) (m : Fin n → CGR.Exp) : CGR.Exp :=
  CGR.expAdd (CGR.expAdd k.1 k.2.1)
    ((List.ofFn fun i => CGR.expMul (k.2.2 i) (m i)).foldr CGR.expAdd CGR.expZero)

/-- **The MAC of μCMZ (Orrù 2024; CMZ14 `MAC_GGM` on `n` attributes).** -/
noncomputable def muCMZ (n : ℕ) : AlgMac where
  Par := G
  KeyCoins := MuCMZ.Key G n
  Key := MuCMZ.Key G n
  PK := G × G × (Fin n → G)
  Msg := Fin n → CGR.Exp
  MacCoins := G
  Tag := G × G
  HelpQ := G × G × (Fin n → G) × G
  keyGen _ kc := kc
  pk H k := (CyclicGroup.elemPow H k.1, CyclicGroup.elemPow CGR.gen k.2.1,
    fun i => CyclicGroup.elemPow CGR.gen (k.2.2 i))
  mac _ k m U := (U, CyclicGroup.elemPow U (MuCMZ.macExp G k m))
  verify _ k m σ := decide (σ.1 ≠ CGR.one ∧ σ.2 = CyclicGroup.elemPow σ.1 (MuCMZ.macExp G k m))
  help _ k q := decide (q.2.2.2 = CGR.mul (CGR.mul (CyclicGroup.elemPow q.1 k.1)
    (CyclicGroup.elemPow q.2.1 k.2.1)) (MacN.attrProd q.2.2.1 k.2.2))

/-- **Correctness of μCMZ.** A tag with `U ≠ 1` verifies. -/
theorem muCMZ_correct (n : ℕ) (H : G) (k : MuCMZ.Key G n) (m : Fin n → CGR.Exp)
    (U : G) (hU : U ≠ CGR.one) :
    (muCMZ G n).verify H k m ((muCMZ G n).mac H k m U) = true := by
  simp [muCMZ, hU]

end AlgMac

namespace MuCMZAGM

open AlgMac MacNHelpAGM

variable (G : Type) [CGR : CyclicGroupRing G] [DecidableEq G] [DecidableEq CGR.Exp]

/-- Queries of an algebraic adversary: a message; a message with a tag given by
representations; a helper query given by representations. -/
abbrev SymQ (n : ℕ) :=
  (Fin n → CGR.Exp) ⊕ ((Fin n → CGR.Exp) × Rep G × Rep G) ⊕
    (Rep G × Rep G × (Fin n → Rep G) × Rep G)

/-- The output of an algebraic adversary: a message and a tag given by representations. -/
abbrev SymOut (n : ℕ) := (Fin n → CGR.Exp) × Rep G × Rep G

/-- An algebraic adversary against the uf-cmva-Help game of `muCMZ G n`. -/
abbrev AlgAdv (n : ℕ) :=
  G → G × G × (Fin n → G) → OracleAdv (SymQ G n) (muCMZ G n).HelpAns (SymOut G n)

variable {G}

/-- The elements given to the adversary at the start: `g`, `H`, `X0`, `X_r` and the `X_i`. -/
def basis0 {n : ℕ} (H : G) (pk : G × G × (Fin n → G)) : List G :=
  CGR.gen :: H :: pk.1 :: pk.2.1 :: List.ofFn pk.2.2

/-- The received elements after an answer: a MAC answer `(U, V)` appends `U` and `V`. -/
def extend {n : ℕ} (b : List G) : (muCMZ G n).HelpAns → List G
  | .inl σ => b ++ [σ.1, σ.2]
  | .inr _ => b

/-- The query of `muCMZ G n` that a symbolic query denotes over the received elements `b`. -/
noncomputable def evalQ {n : ℕ} (b : List G) : SymQ G n → (muCMZ G n).HelpQry
  | .inl m => .inl m
  | .inr (.inl q) => .inr (.inl (q.1, evalRep G b q.2.1, evalRep G b q.2.2))
  | .inr (.inr q) => .inr (.inr (evalRep G b q.1, evalRep G b q.2.1,
      fun i => evalRep G b (q.2.2.1 i), evalRep G b q.2.2.2))

/-- The adversary of the uf-cmva-Help game that evaluates the representations of an
algebraic adversary over the elements received so far. -/
noncomputable def toAdv {n : ℕ} : List G → OracleAdv (SymQ G n) (muCMZ G n).HelpAns (SymOut G n) →
    OracleAdv (muCMZ G n).HelpQry (muCMZ G n).HelpAns ((muCMZ G n).Msg × (muCMZ G n).Tag)
  | b, .ret o => .ret (o.1, evalRep G b o.2.1, evalRep G b o.2.2)
  | b, .rand p k => .rand p fun x => toAdv b (k x)
  | b, .query d k => .query (evalQ b d) fun a => toAdv (extend b a) (k a)

/-- The evaluated adversary of an algebraic adversary. -/
noncomputable def AlgAdv.toAdv {n : ℕ} (A : AlgAdv G n) : G → G × G × (Fin n → G) →
    OracleAdv (muCMZ G n).HelpQry (muCMZ G n).HelpAns ((muCMZ G n).Msg × (muCMZ G n).Tag) :=
  fun H pk => MuCMZAGM.toAdv (basis0 H pk) (A H pk)

/-- The cost of a query for the MAC-query bound: one for a MAC query, zero otherwise. -/
def macCost {n : ℕ} : SymQ G n → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-! ## The reduction to `3`-DL -/

variable (G) in
/-- The secret exponents `(h, x0, x_r, (x_i)_i)` of the game, with `H = g^h`. -/
abbrev Sec (n : ℕ) := CGR.Exp × MuCMZ.Key G n

/-- The polynomials in `χ` of the secret exponents `(h, x0, x_r, (x_i)_i)`. -/
structure SecPolys (G : Type) [CyclicGroupRing G] (n : ℕ) where
  /-- `h`. -/
  h : Poly G
  /-- `x0`. -/
  x0 : Poly G
  /-- `x_r`. -/
  xr : Poly G
  /-- `x_i`. -/
  x : Fin n → Poly G

/-- The secret polynomials `v = a_v + b_v χ`. -/
def secPolys {n : ℕ} (a b : Sec G n) : SecPolys G n where
  h := [a.1, b.1]
  x0 := [a.2.1, b.2.1]
  xr := [a.2.2.1, b.2.2.1]
  x i := [a.2.2.2 i, b.2.2.2 i]

/-- The polynomial of the tag exponent `x0 + x_r + Σ m_i x_i` at the message `m`. -/
def expPoly {n : ℕ} (sp : SecPolys G n) (m : Fin n → CGR.Exp) : Poly G :=
  padd (padd sp.x0 sp.xr) (psum (List.ofFn fun i => pscale (m i) (sp.x i)))

/-- The polynomial of `A0^{x0} A_r^{x_r} Π A_i^{x_i}` from the polynomials of `A0`, `A_r` and
the `A_i`: the right-hand side of the helper equation. -/
def helpPoly {n : ℕ} (sp : SecPolys G n) (pA0 pAr : Poly G) (pA : Fin n → Poly G) : Poly G :=
  padd (padd (pmul pA0 sp.x0) (pmul pAr sp.xr)) (psum (List.ofFn fun i => pmul (pA i) (sp.x i)))

/-- The polynomials of the starting basis `basis0`: `g`, `H = g^h`, `X0 = g^{h x0}`,
`X_r = g^{x_r}` and the `X_i = g^{x_i}`. -/
noncomputable def basisPolys0 {n : ℕ} (sp : SecPolys G n) : List (Poly G) :=
  ([expOne] : Poly G) :: sp.h :: pmul sp.h sp.x0 :: sp.xr :: List.ofFn sp.x

variable (G) in
/-- The state of the oracle of `reductionAlg`: the polynomials of the received elements and the
MAC log, each entry a message with the polynomial of its `U`. -/
abbrev SimState (n : ℕ) := List (Poly G) × List ((Fin n → CGR.Exp) × Poly G)

/-- **The oracle of `reductionAlg`.** A MAC query at `m` samples `u = a_u + b_u χ` and answers
`(g^{u(χ)}, g^{V(χ)})` with `V = u · (x0 + x_r + Σ m_i x_i)`; verification and helper queries
answer whether the polynomials of their equations vanish at `χ`. -/
noncomputable def simO {n : ℕ} (ch : List G) (sp : SecPolys G n) (s : SimState G n) :
    SymQ G n → PMF ((muCMZ G n).HelpAns × SimState G n)
  | .inl m =>
      (PMF.uniformFintype (CGR.Exp × CGR.Exp)).map fun r =>
        let pU : Poly G := [r.1, r.2]
        let pV := pmul pU (expPoly sp m)
        (.inl (elemOf ch pU, elemOf ch pV), (s.1 ++ [pU, pV], (m, pU) :: s.2))
  | .inr (.inl q) =>
      let pU := polyRep s.1 q.2.1
      PMF.pure (.inr (.inl (!vanishes ch pU &&
        vanishes ch (padd (polyRep s.1 q.2.2) (pneg (pmul pU (expPoly sp q.1)))))), s)
  | .inr (.inr q) =>
      PMF.pure (.inr (.inr (vanishes ch (padd (polyRep s.1 q.2.2.2)
        (pneg (helpPoly sp (polyRep s.1 q.1) (polyRep s.1 q.2.1)
          fun i => polyRep s.1 (q.2.2.1 i)))))), s)

/-- The polynomial `ψ* = V* - U* · (x0 + x_r + Σ m*_i x_i)` of the verification equation of a
forgery. -/
def forgeryPoly {n : ℕ} (sp : SecPolys G n) (P : List (Poly G)) (o : SymOut G n) : Poly G :=
  padd (polyRep P o.2.2) (pneg (pmul (polyRep P o.2.1) (expPoly sp o.1)))

/-- The parameter `H` and the issuer parameters `(X0, X_r, (X_i))` given to the adversary on
the challenge `ch`. -/
noncomputable def simPar {n : ℕ} (ch : List G) (sp : SecPolys G n) :
    G × (G × G × (Fin n → G)) :=
  (elemOf ch sp.h, elemOf ch (pmul sp.h sp.x0), elemOf ch sp.xr, fun i => elemOf ch (sp.x i))

/-- The run of the algebraic adversary against `simO` on the challenge `ch` at the secret
polynomials `sp`. -/
noncomputable def simRun {n : ℕ} (ch : List G) (sp : SecPolys G n) (A : AlgAdv G n) :
    PMF (SymOut G n × SimState G n) :=
  OracleAdv.run (simO ch sp) (A (simPar ch sp).1 (simPar ch sp).2) (basisPolys0 sp, [])

/-- **The `3`-DL adversary of the reduction.** On `(g, g^χ, g^{χ^2}, g^{χ^3})` it writes every
secret exponent `v ∈ {h, x0, x_r, x_1, …, x_n}` (with `H = g^h`) and the exponent `u_j` of
every MAC answer `U_j` as `v = a_v + b_v χ` with uniform `a_v, b_v`, keeps the exponent of
every received element as a polynomial in `χ` (`simO`), answers MAC queries with group
elements computed from these polynomials, answers verification and helper queries by testing
whether the polynomial of the equation vanishes at `χ`, and returns the root `r` of the
forgery polynomial `ψ*` with `g^r = g^χ` (the exponent `0` when `roots ψ*` holds none). The
argument `roots` is a root-finding algorithm. -/
noncomputable def reductionAlg {n : ℕ} (roots : List CGR.Exp → List CGR.Exp)
    (A : AlgAdv G n) (ch : List G) : PMF CGR.Exp :=
  (PMF.uniformFintype (Sec G n × Sec G n)).bind fun ab =>
    (simRun ch (secPolys ab.1 ab.2) A).map fun y =>
      ((roots (forgeryPoly (secPolys ab.1 ab.2) y.2.1 y.1)).find? fun r =>
        decide (CyclicGroup.elemPow CGR.gen r = ch.getD 1 CGR.one)).getD CGR.expZero

/-! ## The experiment of the reduction -/

variable (G) in
/-- The outcomes of the experiment: `χ`, the secret coefficients `(a, b)`, the symbolic forgery
and the final state of `simO`. -/
abbrev Outcome (n : ℕ) := CGR.Exp × (Sec G n × Sec G n) × (SymOut G n × SimState G n)

/-- **The experiment.** Uniform `χ` and secret coefficients, then the run `simRun` on the
`3`-DL challenge of `χ`. -/
noncomputable def experiment {n : ℕ} (A : AlgAdv G n) : PMF (Outcome G n) :=
  (PMF.uniformFintype CGR.Exp).bind fun χ =>
    (PMF.uniformFintype (Sec G n × Sec G n)).bind fun ab =>
      (simRun (kDLChallenge G 3 χ) (secPolys ab.1 ab.2) A).map fun y => (χ, ab, y)

/-- The forgery polynomial of an outcome. -/
def psiOf {n : ℕ} (ω : Outcome G n) : Poly G :=
  forgeryPoly (secPolys ω.2.1.1 ω.2.1.2) ω.2.2.2.1 ω.2.2.1

/-- **The winning event of an outcome.** The forgery equation holds at `χ`, the exponent of
`U*` is nonzero at `χ`, and the message of the forgery is not in the MAC log. -/
def WinEvent {n : ℕ} (ω : Outcome G n) : Prop :=
  peval (psiOf ω) ω.1 = CGR.expZero ∧
    peval (polyRep ω.2.2.2.1 ω.2.2.1.2.1) ω.1 ≠ CGR.expZero ∧
    ω.2.2.1.1 ∉ ω.2.2.2.2.map Prod.fst

/-- The `3`-DL event: the forgery polynomial is nonzero and vanishes at `χ`. -/
def KDLEvent {n : ℕ} (ω : Outcome G n) : Prop :=
  PolyNonzero (psiOf ω) ∧ peval (psiOf ω) ω.1 = CGR.expZero

/-- The statistical event: a winning outcome whose forgery polynomial is zero. -/
def SZEvent {n : ℕ} (ω : Outcome G n) : Prop :=
  ¬ PolyNonzero (psiOf ω) ∧ WinEvent ω

/-! ## The simulation -/

section Simulation

attribute [local instance] expCommRing

/-- `g^a` for the generator `g`. -/
local notation "gp" => CyclicGroup.elemPow (CyclicGroup.gen (G := G))

variable {n : ℕ}

/-- The secret exponents `a + b χ`. -/
noncomputable def secAt (a b : Sec G n) (χ : CGR.Exp) : Sec G n :=
  (a.1 + χ * b.1, a.2.1 + χ * b.2.1, a.2.2.1 + χ * b.2.2.1, fun i => a.2.2.2 i + χ * b.2.2.2 i)

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A right fold of exponent additions is the sum. -/
theorem foldr_expAdd (l : List CGR.Exp) : l.foldr CGR.expAdd CGR.expZero = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, List.sum_cons, expAdd_eq]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The polynomial of the tag exponent evaluates to the tag exponent of the key at `χ`. -/
theorem peval_expPoly (a b : Sec G n) (χ : CGR.Exp) (m : Fin n → CGR.Exp) :
    peval (expPoly (secPolys a b) m) χ = MuCMZ.macExp G (secAt a b χ).2 m := by
  simp only [expPoly, secPolys, secAt, MuCMZ.macExp, peval_padd, peval_psum, foldr_expAdd,
    List.map_ofFn, Function.comp_def, peval_pscale, peval_cons, peval_nil, List.sum_ofFn,
    expAdd_eq, expMul_eq]
  grind

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The value of a product is a power of the value. -/
theorem evP_pmul (χ : CGR.Exp) (p q : Poly G) :
    evP χ (pmul p q) = CyclicGroup.elemPow (evP χ p) (peval q χ) := by
  rw [evP, evP, elemPow_elemPow, peval_pmul]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The helper polynomial evaluates to the right-hand side of the helper equation. -/
theorem evP_helpPoly (a b : Sec G n) (χ : CGR.Exp) (pA0 pAr : Poly G) (pA : Fin n → Poly G) :
    evP χ (helpPoly (secPolys a b) pA0 pAr pA) =
      CGR.mul (CGR.mul (CyclicGroup.elemPow (evP χ pA0) (secAt a b χ).2.1)
        (CyclicGroup.elemPow (evP χ pAr) (secAt a b χ).2.2.1))
        (MacN.attrProd (fun i => evP χ (pA i)) (secAt a b χ).2.2.2) := by
  simp only [helpPoly, secPolys, secAt, evP, attrProd_gp, elemPow_elemPow, peval_padd, peval_pmul,
    peval_psum, peval_cons, peval_nil, List.map_ofFn, ← elemPow_add', Function.comp_def,
    List.sum_ofFn, add_zero, mul_zero]

/-- The polynomials of the starting basis evaluate to `basis0` at `H = g^h` and the issuer
parameters of the key at `χ`. -/
theorem map_evP_basisPolys0 (a b : Sec G n) (χ : CGR.Exp) :
    (basisPolys0 (secPolys a b)).map (evP χ) =
      basis0 (gp (secAt a b χ).1) ((muCMZ G n).pk (gp (secAt a b χ).1) (secAt a b χ).2) := by
  simp [basisPolys0, basis0, muCMZ, evP, secPolys, secAt, peval_pmul, elemPow_elemPow, expOne_eq,
    elemPow_one', Function.comp_def]

/-- On the `3`-DL challenge, the parameters of `simPar` are `H = g^h` and the issuer
parameters of the key at `χ`. -/
theorem simPar_kDLChallenge (a b : Sec G n) (χ : CGR.Exp) :
    simPar (kDLChallenge G 3 χ) (secPolys a b) =
      (gp (secAt a b χ).1, (muCMZ G n).pk (gp (secAt a b χ).1) (secAt a b χ).2) := by
  have h : ∀ c : Poly G, c.length ≤ 3 + 1 → elemOf (kDLChallenge G 3 χ) c = evP χ c :=
    fun c hc => elemOf_kDLChallenge 3 χ c hc
  simp (disch := simp [pmul, padd, pscale]) only [simPar, secPolys, h]
  simp [muCMZ, evP, secAt, peval_pmul, elemPow_elemPow]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The tag-exponent polynomial has degree at most `1`. -/
theorem length_expPoly_le (a b : Sec G n) (m : Fin n → CGR.Exp) :
    (expPoly (secPolys a b) m).length ≤ 2 := by
  rw [expPoly, length_padd, length_padd]
  refine max_le (by simp [secPolys]) (length_psum_le _ _ fun p hp => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  simp [secPolys, pscale]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The helper polynomial over polynomials of degree at most `2` has degree at most `3`. -/
theorem length_helpPoly_le (a b : Sec G n) (pA0 pAr : Poly G) (pA : Fin n → Poly G)
    (h0 : pA0.length ≤ 3) (hr : pAr.length ≤ 3) (hA : ∀ i, (pA i).length ≤ 3) :
    (helpPoly (secPolys a b) pA0 pAr pA).length ≤ 3 + 1 := by
  rw [helpPoly, length_padd, length_padd]
  refine max_le (max_le (length_pmul_le _ 1 (by simp [secPolys]) _ 2 h0)
    (length_pmul_le _ 1 (by simp [secPolys]) _ 2 hr)) (length_psum_le _ _ fun p hp => ?_)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact length_pmul_le _ 1 (by simp [secPolys]) _ 2 (hA i)

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- **The MAC coins.** For `g ≠ 1`, `g^{a + b χ}` with uniform `a, b` is uniform. -/
theorem uniform_lin (hgen : CGR.gen ≠ CGR.one) (χ : CGR.Exp) :
    (PMF.uniformFintype (CGR.Exp × CGR.Exp)).map (fun r => evP χ [r.1, r.2]) =
      PMF.uniformFintype G := by
  let e : CGR.Exp ≃ G := Equiv.ofBijective _ (elemPow_gen_bijective hgen)
  have hev : ∀ a b : CGR.Exp, evP χ [a, b] = e (a + χ * b) := fun a b => by
    simp only [evP, peval_cons, peval_nil, e, Equiv.ofBijective_apply]
    congr 1
    ring
  let E : CGR.Exp × CGR.Exp ≃ G × CGR.Exp :=
    { toFun := fun r => (evP χ [r.1, r.2], r.2)
      invFun := fun w => (e.symm w.1 - χ * w.2, w.2)
      left_inv := fun r => by
        obtain ⟨a, b⟩ := r
        simp only [hev, Equiv.symm_apply_apply, Prod.mk.injEq, and_true]
        ring
      right_inv := fun w => by
        obtain ⟨U, b⟩ := w
        simp only [hev, sub_add_cancel, Equiv.apply_symm_apply] }
  rw [show (fun r : CGR.Exp × CGR.Exp => evP χ [r.1, r.2]) = Prod.fst ∘ E from rfl,
    ← PMF.map_comp, PMF.uniformFintype_map_equiv, PMF.map_uniform_fst]

/-- The game log entry of a simulator log entry: the message and the tag
`(g^{u(χ)}, g^{u(χ)·e})` with `e` the tag exponent. -/
noncomputable def evEntry (χ : CGR.Exp) (k : MuCMZ.Key G n)
    (e : (Fin n → CGR.Exp) × Poly G) : (muCMZ G n).Msg × (muCMZ G n).Tag :=
  (e.1, evP χ e.2, CyclicGroup.elemPow (evP χ e.2) (MuCMZ.macExp G k e.1))

/-- The forgery and the log of the game denoted by a final state of `simO` at `χ`. -/
noncomputable def gameOutAt (χ : CGR.Exp) (k : MuCMZ.Key G n) (y : SymOut G n × SimState G n) :
    ((muCMZ G n).Msg × (muCMZ G n).Tag) × (muCMZ G n).Log :=
  ((y.1.1, evalRep G (y.2.1.map (evP χ)) y.1.2.1, evalRep G (y.2.1.map (evP χ)) y.1.2.2),
    y.2.2.map (evEntry χ k))

/-- **Exact simulation.** For a generator `g ≠ 1` and a start state of polynomials of degree at
most `2`, the run of `toAdv` against the helper oracle of `muCMZ` at the key `a + b χ` is the
run of the algebraic adversary against `simO` on the `3`-DL challenge, with the forgery and
the log evaluated at `χ`. -/
theorem run_toAdv_eq_simO (hgen : CGR.gen ≠ CGR.one) (χ : CGR.Exp) (a b : Sec G n) :
    ∀ (A : OracleAdv (SymQ G n) (muCMZ G n).HelpAns (SymOut G n)) (s : SimState G n),
      (∀ p ∈ s.1, p.length ≤ 3) →
      OracleAdv.run ((muCMZ G n).helpOracle (gp (secAt a b χ).1) (secAt a b χ).2)
          (toAdv (s.1.map (evP χ)) A) (s.2.map (evEntry χ (secAt a b χ).2)) =
        (OracleAdv.run (simO (kDLChallenge G 3 χ) (secPolys a b)) A s).map
          (gameOutAt χ (secAt a b χ).2) := by
  intro A
  induction A with
  | ret o =>
    intro s hs
    simp only [toAdv, OracleAdv.run_ret, PMF.pure_map]
    rfl
  | rand p k ih =>
    intro s hs
    simp only [toAdv, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x s hs)
  | query d k ih =>
    intro s hs
    have hPl : ∀ c : Rep G, (polyRep s.1 c).length ≤ 3 := fun c => length_polyRep_le s.1 c _ hs
    have hel : ∀ c : Poly G, c.length ≤ 3 + 1 → elemOf (kDLChallenge G 3 χ) c = evP χ c :=
      fun c hc => elemOf_kDLChallenge 3 χ c hc
    rcases d with m | q | q
    · rw [toAdv, OracleAdv.run_query, evalQ, OracleAdv.run_query, simO]
      simp only [AlgMac.helpOracle, AlgMac.macStep, PMF.map_comp, PMF.bind_map, PMF.map_bind]
      change (PMF.uniformFintype G).bind _ = _
      rw [← uniform_lin hgen χ]
      refine (PMF.bind_map _ _ _).trans ?_
      refine congrArg _ (funext fun r => ?_)
      have hlen : (pmul [r.1, r.2] (expPoly (secPolys a b) m)).length ≤ 3 :=
        length_pmul_le _ 1 (length_expPoly_le a b m) _ 1 (by simp)
      have hs' : ∀ p ∈ s.1 ++ [[r.1, r.2], pmul [r.1, r.2] (expPoly (secPolys a b) m)],
          p.length ≤ 3 := by
        intro p hp
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with hp | rfl | rfl
        · exact hs p hp
        · simp
        · exact hlen
      have hpU : elemOf (kDLChallenge G 3 χ) [r.1, r.2] = evP χ [r.1, r.2] := hel _ (by simp)
      have hpV : elemOf (kDLChallenge G 3 χ) (pmul [r.1, r.2] (expPoly (secPolys a b) m)) =
          CyclicGroup.elemPow (evP χ [r.1, r.2]) (MuCMZ.macExp G (secAt a b χ).2 m) := by
        rw [hel _ (by omega), evP_pmul, peval_expPoly]
      have := ih (.inl (evP χ [r.1, r.2],
        CyclicGroup.elemPow (evP χ [r.1, r.2]) (MuCMZ.macExp G (secAt a b χ).2 m)))
        (s.1 ++ [[r.1, r.2], pmul [r.1, r.2] (expPoly (secPolys a b) m)],
          (m, [r.1, r.2]) :: s.2) hs'
      simp only [Function.comp_apply, hpU, hpV]
      simp only [List.map_append, List.map_cons, List.map_nil, evP_pmul, peval_expPoly] at this
      exact this
    · rw [toAdv, OracleAdv.run_query, evalQ, OracleAdv.run_query, simO]
      simp only [AlgMac.helpOracle, PMF.pure_bind]
      have hU := hPl q.2.1
      have hlm : (pmul (polyRep s.1 q.2.1) (expPoly (secPolys a b) q.1)).length ≤ 3 + 1 :=
        length_pmul_le _ 1 (length_expPoly_le a b q.1) _ 2 hU
      have hv := vanishes_padd_pneg hgen 3 χ (polyRep s.1 q.2.2) _
        (by have := hPl q.2.2; omega) hlm
      rw [hv, vanishes, hel _ (by omega), evP_pmul, peval_expPoly]
      have hver : (muCMZ G n).verify (gp (secAt a b χ).1) (secAt a b χ).2 q.1
          (evalRep G (s.1.map (evP χ)) q.2.1, evalRep G (s.1.map (evP χ)) q.2.2) =
          (!decide (evP χ (polyRep s.1 q.2.1) = CGR.one) && decide (evP χ (polyRep s.1 q.2.2) =
            CyclicGroup.elemPow (evP χ (polyRep s.1 q.2.1))
              (MuCMZ.macExp G (secAt a b χ).2 q.1))) := by
        simp only [muCMZ, evalRep_map_evP]
        grind
      rw [hver]
      exact ih _ s hs
    · rw [toAdv, OracleAdv.run_query, evalQ, OracleAdv.run_query, simO]
      simp only [AlgMac.helpOracle, PMF.pure_bind]
      have hlh := length_helpPoly_le a b (polyRep s.1 q.1) (polyRep s.1 q.2.1)
        (fun i => polyRep s.1 (q.2.2.1 i)) (hPl _) (hPl _) fun i => hPl _
      have hv := vanishes_padd_pneg hgen 3 χ (polyRep s.1 q.2.2.2) _
        (by have := hPl q.2.2.2; omega) hlh
      rw [hv, evP_helpPoly]
      have hhelp : (muCMZ G n).help (gp (secAt a b χ).1) (secAt a b χ).2
          (evalRep G (s.1.map (evP χ)) q.1, evalRep G (s.1.map (evP χ)) q.2.1,
            (fun i => evalRep G (s.1.map (evP χ)) (q.2.2.1 i)),
            evalRep G (s.1.map (evP χ)) q.2.2.2) =
          decide (evP χ (polyRep s.1 q.2.2.2) =
            CGR.mul (CGR.mul (CyclicGroup.elemPow (evP χ (polyRep s.1 q.1)) (secAt a b χ).2.1)
              (CyclicGroup.elemPow (evP χ (polyRep s.1 q.2.1)) (secAt a b χ).2.2.1))
              (MacN.attrProd (fun i => evP χ (polyRep s.1 (q.2.2.1 i))) (secAt a b χ).2.2.2)) := by
        simp only [muCMZ, evalRep_map_evP]
      rw [hhelp]
      exact ih _ s hs

/-- The polynomials of every state reached by `simO` from a state of degree at most `2` have
degree at most `2`. -/
theorem simO_run_length (ch : List G) (sp : SecPolys G n)
    (hsp : (∀ v ∈ [sp.h, sp.x0, sp.xr], v.length ≤ 2) ∧ ∀ i, (sp.x i).length ≤ 2) :
    ∀ (A : OracleAdv (SymQ G n) (muCMZ G n).HelpAns (SymOut G n)) (s : SimState G n),
      (∀ p ∈ s.1, p.length ≤ 3) →
      ∀ y ∈ (OracleAdv.run (simO ch sp) A s).support, ∀ p ∈ y.2.1, p.length ≤ 3 := by
  obtain ⟨hv, hx⟩ := hsp
  have h0 : sp.x0.length ≤ 2 := hv sp.x0 (by simp)
  have hr : sp.xr.length ≤ 2 := hv sp.xr (by simp)
  have he : ∀ m, (expPoly sp m).length ≤ 2 := fun m => by
    rw [expPoly, length_padd, length_padd]
    refine max_le (max_le h0 hr) (length_psum_le _ _ fun p hp => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    simpa [pscale] using hx i
  intro A
  induction A with
  | ret o =>
    intro s hs y hy p hp
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hs p hp
  | rand p k ih =>
    intro s hs y hy
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, -, hy⟩ := hy
    exact ih b s hs y hy
  | query d k ih =>
    intro s hs y hy
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx', hy⟩ := hy
    rcases d with m | q | q
    · simp only [simO, PMF.support_map, Set.mem_image] at hx'
      obtain ⟨r, -, rfl⟩ := hx'
      refine ih _ _ ?_ y hy
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | rfl | rfl
      · exact hs p hp
      · simp
      · exact length_pmul_le _ 1 (he m) _ 1 (by simp)
    · simp only [simO, PMF.support_pure, Set.mem_singleton_iff] at hx'
      subst hx'
      exact ih _ s hs y hy
    · simp only [simO, PMF.support_pure, Set.mem_singleton_iff] at hx'
      subst hx'
      exact ih _ s hs y hy

/-- **The setup coupling.** For a generator `g ≠ 1`, a uniform `H` and a uniform key are
`g^h` and the key of `a + b χ` for uniform `χ`, `a` and `b`. -/
theorem setup_coupling (hgen : CGR.gen ≠ CGR.one) {β : Type} (K : G → MuCMZ.Key G n → PMF β) :
    (muCMZ G n).setup.bind (fun x => K x.1 x.2) =
      (PMF.uniformFintype CGR.Exp).bind fun χ =>
        (PMF.uniformFintype (Sec G n × Sec G n)).bind fun ab =>
          K (gp (secAt ab.1 ab.2 χ).1) (secAt ab.1 ab.2 χ).2 := by
  let e : CGR.Exp ≃ G := Equiv.ofBijective _ (elemPow_gen_bijective hgen)
  have hu : ∀ (χ : CGR.Exp) (b : Sec G n),
      (PMF.uniformFintype (Sec G n)).map
          (fun a => (gp (secAt a b χ).1, (secAt a b χ).2)) =
        PMF.uniformFintype (G × MuCMZ.Key G n) := by
    intro χ b
    let E : Sec G n ≃ G × MuCMZ.Key G n :=
      ((Equiv.addRight (χ * b.1)).trans e).prodCongr
        ((Equiv.addRight (χ * b.2.1)).prodCongr
          ((Equiv.addRight (χ * b.2.2.1)).prodCongr
            (Equiv.piCongrRight fun i => Equiv.addRight (χ * b.2.2.2 i))))
    have h : (fun a => (gp (secAt a b χ).1, (secAt a b χ).2)) = E := rfl
    rw [h, PMF.uniformFintype_map_equiv]
  have h2 : ∀ (χ : CGR.Exp) (b : Sec G n),
      (PMF.uniformFintype (Sec G n)).bind
          (fun a => K (gp (secAt a b χ).1) (secAt a b χ).2) =
        (muCMZ G n).setup.bind (fun x => K x.1 x.2) := by
    intro χ b
    have hs : (muCMZ G n).setup.bind (fun x => K x.1 x.2) =
        (PMF.uniformFintype (G × MuCMZ.Key G n)).bind (fun x => K x.1 x.2) := by
      rw [PMF.uniform_prod_eq_bind, AlgMac.setup]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rfl
    rw [hs, ← hu χ b, PMF.bind_map]
    rfl
  have hP : PMF.uniformFintype (Sec G n × Sec G n) =
      (PMF.uniformFintype (Sec G n)).bind fun a =>
        (PMF.uniformFintype (Sec G n)).map fun b => (a, b) := PMF.uniform_prod_eq_bind
  have h3 : ∀ χ : CGR.Exp, (PMF.uniformFintype (Sec G n)).bind (fun a =>
      (PMF.uniformFintype (Sec G n)).bind fun b =>
        K (gp (secAt a b χ).1) (secAt a b χ).2) =
        (muCMZ G n).setup.bind (fun x => K x.1 x.2) := by
    intro χ
    rw [PMF.bind_comm]
    simp only [h2, PMF.bind_const]
  simp only [hP, PMF.bind_bind, PMF.bind_map, Function.comp_def, h3, PMF.bind_const]

/-- The success of the game at the forgery and log of an outcome. -/
noncomputable def gameWin (ω : Outcome G n) : Bool :=
  (muCMZ G n).verify (gp (secAt ω.2.1.1 ω.2.1.2 ω.1).1) (secAt ω.2.1.1 ω.2.1.2 ω.1).2
      (gameOutAt ω.1 (secAt ω.2.1.1 ω.2.1.2 ω.1).2 ω.2.2).1.1
      (gameOutAt ω.1 (secAt ω.2.1.1 ω.2.1.2 ω.1).2 ω.2.2).1.2 &&
    (muCMZ G n).weakFresh (gameOutAt ω.1 (secAt ω.2.1.1 ω.2.1.2 ω.1).2 ω.2.2).1
      (gameOutAt ω.1 (secAt ω.2.1.1 ω.2.1.2 ω.1).2 ω.2.2).2

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The polynomials of the starting basis have degree at most `2`. -/
theorem basisPolys0_length_le (a b : Sec G n) : ∀ p ∈ basisPolys0 (secPolys a b), p.length ≤ 3 := by
  intro p hp
  simp only [basisPolys0, List.mem_cons, List.mem_ofFn] at hp
  rcases hp with rfl | rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp [secPolys]
  · exact length_pmul_le _ 1 (by simp [secPolys]) _ 1 (by simp [secPolys])
  · simp [secPolys]
  · simp [secPolys]

/-- **The game is the experiment.** For a generator `g ≠ 1`, the uf-cmva-Help advantage of the
evaluated adversary is the probability of `gameWin` in the experiment. -/
theorem advantage_eq_gameWin (hgen : CGR.gen ≠ CGR.one) (A : AlgAdv G n) :
    (muCMZ G n).UFCMVAHelp_Advantage A.toAdv =
      (experiment A).toOuterMeasure {ω | gameWin ω = true} := by
  unfold AlgMac.UFCMVAHelp_Advantage AlgMac.forgeGame
  rw [prTrue_liftPMF]
  have hs : {ω : Outcome G n | gameWin ω = true} = gameWin ⁻¹' {true} := rfl
  rw [hs, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  congr 1
  refine (setup_coupling hgen (fun H k =>
    (OracleAdv.run ((muCMZ G n).helpOracle H k) (A.toAdv H ((muCMZ G n).pk H k)) []).map
      fun y => (muCMZ G n).verify H k y.1.1 y.1.2 && (muCMZ G n).weakFresh y.1 y.2)).trans ?_
  simp only [experiment, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun χ => congrArg _ (funext fun ab => ?_))
  have h := run_toAdv_eq_simO hgen χ ab.1 ab.2 (A (gp (secAt ab.1 ab.2 χ).1)
    ((muCMZ G n).pk (gp (secAt ab.1 ab.2 χ).1) (secAt ab.1 ab.2 χ).2))
    (basisPolys0 (secPolys ab.1 ab.2), []) (basisPolys0_length_le ab.1 ab.2)
  rw [map_evP_basisPolys0] at h
  have hA : A.toAdv (gp (secAt ab.1 ab.2 χ).1)
      ((muCMZ G n).pk (gp (secAt ab.1 ab.2 χ).1) (secAt ab.1 ab.2 χ).2) =
      toAdv (basis0 (gp (secAt ab.1 ab.2 χ).1)
        ((muCMZ G n).pk (gp (secAt ab.1 ab.2 χ).1) (secAt ab.1 ab.2 χ).2))
        (A (gp (secAt ab.1 ab.2 χ).1)
          ((muCMZ G n).pk (gp (secAt ab.1 ab.2 χ).1) (secAt ab.1 ab.2 χ).2)) := rfl
  rw [hA]
  refine (congrArg (PMF.map _) h).trans ?_
  rw [PMF.map_comp, simRun, simPar_kDLChallenge]
  rfl

/-- A successful outcome whose final polynomials have degree at most `2` is in the winning
event. -/
theorem winEvent_of_gameWin (hgen : CGR.gen ≠ CGR.one) (ω : Outcome G n)
    (hP : ∀ p ∈ ω.2.2.2.1, p.length ≤ 3) (hω : gameWin ω = true) : WinEvent ω := by
  obtain ⟨χ, ⟨a, b⟩, ⟨o, P, log⟩⟩ := ω
  unfold gameWin at hω
  rw [Bool.and_eq_true] at hω
  obtain ⟨hv, hf⟩ := hω
  simp only [AlgMac.weakFresh, decide_eq_true_eq] at hf
  simp only [muCMZ, gameOutAt, decide_eq_true_eq, evalRep_map_evP] at hv
  obtain ⟨hU, hV⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · have hV' : peval (polyRep P o.2.2) χ =
        peval (polyRep P o.2.1) χ * MuCMZ.macExp G (secAt a b χ).2 o.1 := by
      refine (elemPow_gen_bijective hgen).1 ?_
      simpa [evP, elemPow_elemPow] using hV
    simp only [psiOf, forgeryPoly, peval_padd, peval_pneg, peval_pmul, peval_expPoly, hV',
      expZero_eq]
    ring
  · intro h
    exact hU (by rw [evP, h]; exact elemPow_zero' _)
  · grind [gameOutAt, List.map_map, Function.comp_def, evEntry]

/-! ### The Schwartz–Zippel event -/

/-- The shift `b χ` of the secret coefficients `b`. -/
noncomputable def kshift (χ : CGR.Exp) (b : Sec G n) : Sec G n :=
  (χ * b.1, χ * b.2.1, χ * b.2.2.1, fun i => χ * b.2.2.2 i)

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- At `χ`, the secret exponents of `a = v - b χ` are `v`. -/
theorem secAt_kshift (χ : CGR.Exp) (v b : Sec G n) : secAt (v - kshift χ b) b χ = v := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp [secAt, kshift, Prod.mk_sub_mk, Pi.sub_apply]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- At `χ + 1`, the secret exponents of `a = v - b χ` are `v + b`. -/
theorem secAt_kshift_succ (χ : CGR.Exp) (v b : Sec G n) :
    secAt (v - kshift χ b) b (χ + 1) = v + b := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [secAt, kshift, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring, ?_⟩
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- The MAC log of `simO` for the view `FV` (the message and the value `u_j` of each MAC query,
oldest first) and the coefficients `z_j` of the `u_j`: entry `j` is
`(m_j, [u_j - χ z_j, z_j])`, newest first. -/
noncomputable def attach (χ : CGR.Exp) {k : ℕ} (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp)
    (z : Fin k → CGR.Exp) : List ((Fin n → CGR.Exp) × Poly G) :=
  (List.ofFn fun j => ((FV j).1, [(FV j).2 - χ * z j, z j])).reverse

/-- The received polynomials of `simO` after the MAC log `L`. -/
noncomputable def polysOfLog (sp : SecPolys G n) (L : List ((Fin n → CGR.Exp) × Poly G)) :
    List (Poly G) :=
  basisPolys0 sp ++ L.reverse.flatMap fun e => [e.2, pmul e.2 (expPoly sp e.1)]

/-- The state of `simO` with the MAC log `L`. -/
noncomputable def stOf (sp : SecPolys G n) (L : List ((Fin n → CGR.Exp) × Poly G)) :
    SimState G n :=
  (polysOfLog sp L, L)

/-- The values `u_j` and `u_j (x0 + x_r + Σ x_i m_{j,i})` of the MAC answers at the secret
exponents `s`, for the entries `ps` (the value of `u_j` and the message `m_j`). -/
noncomputable def pairVals (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))) :
    List CGR.Exp :=
  ps.flatMap fun p => [p.1, p.1 * MuCMZ.macExp G s.2 p.2]

/-- The values of the received elements at the secret exponents `s` and the MAC entries `ps`,
oldest first. -/
noncomputable def vals (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))) : List CGR.Exp :=
  1 :: s.1 :: s.1 * s.2.1 :: s.2.2.1 :: (List.ofFn s.2.2.2 ++ pairVals s ps)

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The tag exponent as a sum. -/
theorem macExp_eq (k : MuCMZ.Key G n) (m : Fin n → CGR.Exp) :
    MuCMZ.macExp G k m = k.1 + k.2.1 + ∑ i, k.2.2 i * m i := by
  simp only [MuCMZ.macExp, foldr_expAdd, List.sum_ofFn, expAdd_eq, expMul_eq]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The received polynomials evaluate to the values at the secret exponents `a + b x`. -/
theorem map_peval_polysOfLog (a b : Sec G n) (L : List ((Fin n → CGR.Exp) × Poly G))
    (x : CGR.Exp) :
    (polysOfLog (secPolys a b) L).map (peval · x) =
      vals (secAt a b x) (L.reverse.map fun e => (peval e.2 x, e.1)) := by
  simp only [polysOfLog, List.map_append, List.map_flatMap, List.map_cons, List.map_nil,
    peval_pmul, peval_expPoly, List.map_reverse]
  simp [vals, pairVals, basisPolys0, secPolys, secAt, expOne_eq, List.map_ofFn,
    Function.comp_def, peval_pmul, ← List.map_reverse, List.flatMap_map]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The entries of the MAC log of a view, evaluated at `x`. -/
theorem attach_reverse_map (χ x : CGR.Exp) {k : ℕ} (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp)
    (z : Fin k → CGR.Exp) :
    (attach χ FV z).reverse.map (fun e => (peval e.2 x, e.1)) =
      List.ofFn fun j => ((FV j).2 - χ * z j + x * z j, (FV j).1) := by
  simp [attach, List.map_ofFn, Function.comp_def]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A new MAC query extends the MAC log of a view at the front. -/
theorem attach_snoc (χ : CGR.Exp) {k : ℕ} (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp)
    (z : Fin k → CGR.Exp) (e : (Fin n → CGR.Exp) × CGR.Exp) (β : CGR.Exp) :
    attach χ (Fin.snoc FV e : Fin (k + 1) → (Fin n → CGR.Exp) × CGR.Exp)
        (Fin.snoc z β : Fin (k + 1) → CGR.Exp) =
      (e.1, [e.2 - χ * β, β]) :: attach χ FV z := by
  rw [attach, attach, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A MAC answer appends `U` and `V` to the received polynomials. -/
theorem polysOfLog_cons (sp : SecPolys G n) (L : List ((Fin n → CGR.Exp) × Poly G))
    (m : Fin n → CGR.Exp) (pU : Poly G) :
    polysOfLog sp ((m, pU) :: L) = polysOfLog sp L ++ [pU, pmul pU (expPoly sp m)] := by
  simp [polysOfLog]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The received polynomials of the MAC log of a view have degree at most `2`. -/
theorem polysOfLog_length (χ : CGR.Exp) (a b : Sec G n) {k : ℕ}
    (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp) (z : Fin k → CGR.Exp) :
    ∀ p ∈ polysOfLog (secPolys a b) (attach χ FV z), p.length ≤ 3 := by
  intro p hp
  simp only [polysOfLog, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with hp | ⟨e, he, hp⟩
  · exact basisPolys0_length_le a b p hp
  · have he2 : e.2.length ≤ 2 := by
      simp only [attach, List.mem_reverse, List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      simp
    rcases hp with rfl | rfl
    · omega
    · exact length_pmul_le _ 1 (by have := length_expPoly_le a b e.1; omega) _ 1 (by omega)

/-- The answer of `simO` to a verification or helper query over the received polynomials `P`. -/
noncomputable def inrAns (ch : List G) (sp : SecPolys G n) (P : List (Poly G)) :
    ((Fin n → CGR.Exp) × Rep G × Rep G) ⊕ (Rep G × Rep G × (Fin n → Rep G) × Rep G) →
      (muCMZ G n).HelpAns
  | .inl q => .inr (.inl (!vanishes ch (polyRep P q.2.1) &&
      vanishes ch (padd (polyRep P q.2.2) (pneg (pmul (polyRep P q.2.1) (expPoly sp q.1))))))
  | .inr q => .inr (.inr (vanishes ch (padd (polyRep P q.2.2.2)
      (pneg (helpPoly sp (polyRep P q.1) (polyRep P q.2.1) fun i => polyRep P (q.2.2.1 i))))))

/-- A verification or helper query of `simO` answers `inrAns` and keeps the state. -/
theorem simO_inr (ch : List G) (sp : SecPolys G n) (s : SimState G n)
    (q : ((Fin n → CGR.Exp) × Rep G × Rep G) ⊕ (Rep G × Rep G × (Fin n → Rep G) × Rep G)) :
    simO ch sp s (.inr q) = PMF.pure (inrAns ch sp s.1 q, s) := by
  rcases q with q | q <;> rfl

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The helper polynomial evaluates to the right-hand side of the helper equation. -/
theorem peval_helpPoly (a b : Sec G n) (x : CGR.Exp) (pA0 pAr : Poly G) (pA : Fin n → Poly G) :
    peval (helpPoly (secPolys a b) pA0 pAr pA) x = peval pA0 x * (secAt a b x).2.1 +
      peval pAr x * (secAt a b x).2.2.1 + ∑ i, peval (pA i) x * (secAt a b x).2.2.2 i := by
  simp only [helpPoly, secPolys, secAt, peval_padd, peval_pmul, peval_psum, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, peval_cons, peval_nil, mul_zero, add_zero]

/-- **The answers on the values.** Verification and helper queries on the `3`-DL challenge
depend only on the values at `χ` of the received polynomials and of the secret exponents. -/
theorem inrAns_congr (χ : CGR.Exp) (a b a' b' : Sec G n) (P P' : List (Poly G))
    (hP : ∀ p ∈ P, p.length ≤ 3) (hP' : ∀ p ∈ P', p.length ≤ 3)
    (hW : P.map (peval · χ) = P'.map (peval · χ)) (hk : secAt a b χ = secAt a' b' χ)
    (q : ((Fin n → CGR.Exp) × Rep G × Rep G) ⊕ (Rep G × Rep G × (Fin n → Rep G) × Rep G)) :
    inrAns (kDLChallenge G 3 χ) (secPolys a b) P q =
      inrAns (kDLChallenge G 3 χ) (secPolys a' b') P' q := by
  have hl : ∀ (Q : List (Poly G)), (∀ p ∈ Q, p.length ≤ 3) → ∀ c, (polyRep Q c).length ≤ 3 :=
    fun Q hQ c => length_polyRep_le Q c 3 hQ
  have hv : ∀ (p p' : Poly G), p.length ≤ 4 → p'.length ≤ 4 → peval p χ = peval p' χ →
      vanishes (kDLChallenge G 3 χ) p = vanishes (kDLChallenge G 3 χ) p' := by
    intro p p' h1 h2 h
    rw [vanishes, vanishes, elemOf_kDLChallenge 3 χ p h1, elemOf_kDLChallenge 3 χ p' h2, evP,
      evP, h]
  have hpr : ∀ c : Rep G, peval (polyRep P c) χ = peval (polyRep P' c) χ :=
    fun c => by rw [peval_polyRep, peval_polyRep, hW]
  have hexp : ∀ m, peval (expPoly (secPolys a b) m) χ = peval (expPoly (secPolys a' b') m) χ :=
    fun m => by rw [peval_expPoly, peval_expPoly, hk]
  rcases q with q | q
  · simp only [inrAns]
    have e1 : vanishes (kDLChallenge G 3 χ) (polyRep P q.2.1) =
        vanishes (kDLChallenge G 3 χ) (polyRep P' q.2.1) :=
      hv _ _ (by have := hl P hP q.2.1; omega) (by have := hl P' hP' q.2.1; omega) (hpr _)
    have e2 : vanishes (kDLChallenge G 3 χ) (padd (polyRep P q.2.2)
        (pneg (pmul (polyRep P q.2.1) (expPoly (secPolys a b) q.1)))) =
        vanishes (kDLChallenge G 3 χ) (padd (polyRep P' q.2.2)
        (pneg (pmul (polyRep P' q.2.1) (expPoly (secPolys a' b') q.1)))) := by
      refine hv _ _ ?_ ?_ ?_
      · rw [length_padd, length_pneg]
        have h1 := length_pmul_le (expPoly (secPolys a b) q.1) 1
          (by have := length_expPoly_le a b q.1; omega) (polyRep P q.2.1) 2
          (by have := hl P hP q.2.1; omega)
        have := hl P hP q.2.2
        omega
      · rw [length_padd, length_pneg]
        have h1 := length_pmul_le (expPoly (secPolys a' b') q.1) 1
          (by have := length_expPoly_le a' b' q.1; omega) (polyRep P' q.2.1) 2
          (by have := hl P' hP' q.2.1; omega)
        have := hl P' hP' q.2.2
        omega
      · simp only [peval_padd, peval_pneg, peval_pmul, hpr, hexp]
    rw [e1, e2]
  · simp only [inrAns]
    refine congrArg _ (congrArg _ (hv _ _ ?_ ?_ ?_))
    · rw [length_padd, length_pneg]
      have h1 := length_helpPoly_le a b (polyRep P q.1) (polyRep P q.2.1)
        (fun i => polyRep P (q.2.2.1 i)) (hl P hP _) (hl P hP _) fun i => hl P hP _
      have := hl P hP q.2.2.2
      omega
    · rw [length_padd, length_pneg]
      have h1 := length_helpPoly_le a' b' (polyRep P' q.1) (polyRep P' q.2.1)
        (fun i => polyRep P' (q.2.2.1 i)) (hl P' hP' _) (hl P' hP' _) fun i => hl P' hP' _
      have := hl P' hP' q.2.2.2
      omega
    · simp only [peval_padd, peval_pneg, peval_helpPoly, hpr, hk]

/-- **A MAC query on the view.** With `a = v - b χ`, the MAC query of `simO` at the MAC log of
a view samples the value `u` and the coefficient `β` of the new `u` uniformly, answers
`(g^u, g^{u e})` with the tag exponent `e` at `v`, and extends the view. -/
theorem simO_inl_attach (χ : CGR.Exp) (v b : Sec G n) {k : ℕ}
    (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp) (z : Fin k → CGR.Exp) (m : Fin n → CGR.Exp) :
    simO (kDLChallenge G 3 χ) (secPolys (v - kshift χ b) b)
        (stOf (secPolys (v - kshift χ b) b) (attach χ FV z)) (.inl m) =
      (PMF.uniformFintype CGR.Exp).bind fun u => (PMF.uniformFintype CGR.Exp).map fun β =>
        ((.inl (gp u, gp (u * MuCMZ.macExp G v.2 m)) : (muCMZ G n).HelpAns),
          stOf (secPolys (v - kshift χ b) b)
            (attach χ (Fin.snoc FV (m, u) : Fin (k + 1) → (Fin n → CGR.Exp) × CGR.Exp)
              (Fin.snoc z β : Fin (k + 1) → CGR.Exp))) := by
  let E : CGR.Exp × CGR.Exp ≃ CGR.Exp × CGR.Exp :=
    { toFun := fun r => (r.1 - χ * r.2, r.2)
      invFun := fun r => (r.1 + χ * r.2, r.2)
      left_inv := fun r => by simp
      right_inv := fun r => by simp }
  rw [simO, ← PMF.uniformFintype_map_equiv E, PMF.map_comp, PMF.uniform_prod_eq_bind,
    PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun F => PMF.map F _) (funext fun β => ?_)
  have hU : ([u - χ * β, β] : Poly G).length ≤ 3 + 1 := by simp
  have hV := length_pmul_le (expPoly (secPolys (v - kshift χ b) b) m) 1
    (by have := length_expPoly_le (v - kshift χ b) b m; omega) ([u - χ * β, β] : Poly G) 1
    (by simp)
  simp only [Function.comp_apply, E, Equiv.coe_fn_mk, attach_snoc, stOf, polysOfLog_cons]
  rw [elemOf_kDLChallenge 3 χ _ hU, elemOf_kDLChallenge 3 χ _ (by omega)]
  simp [evP, peval_cons, peval_pmul, peval_expPoly, secAt_kshift]

/-! ### Formal polynomials -/

variable (n) in
/-- The formal variables `h`, `x0`, `x_r`, the `x_i` and `u_0, …, u_{k-1}`. -/
abbrev FVar (k : ℕ) := Option (Option (Option (Fin n))) ⊕ Fin k

/-- The point of the formal variables at the secret exponents `s` and the values `u`. -/
def ptOf {k : ℕ} (s : Sec G n) (u : Fin k → CGR.Exp) : FVar n k → CGR.Exp
  | .inl none => s.1
  | .inl (some none) => s.2.1
  | .inl (some (some none)) => s.2.2.1
  | .inl (some (some (some i))) => s.2.2.2 i
  | .inr j => u j

/-- The points of the formal variables are the secret exponents with values of the `u_j`. -/
def ptEquiv (k : ℕ) : Sec G n × (Fin k → CGR.Exp) ≃ (FVar n k → CGR.Exp) where
  toFun x := ptOf x.1 x.2
  invFun f := ((f (.inl none), f (.inl (some none)), f (.inl (some (some none))),
    fun i => f (.inl (some (some (some i))))), fun j => f (.inr j))
  left_inv x := by obtain ⟨⟨_, _, _, _⟩, _⟩ := x; rfl
  right_inv f := by
    funext i
    rcases i with (_ | _ | _ | i) | j <;> rfl

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- `ptOf` is additive. -/
theorem ptOf_add {k : ℕ} (s s' : Sec G n) (u u' : Fin k → CGR.Exp) :
    ptOf (s + s') (u + u') = ptOf s u + ptOf s' u' := by
  funext i
  rcases i with (_ | _ | _ | i) | j <;> rfl

/-- The formal tag exponent `x0 + x_r + Σ x_i m_i`. -/
noncomputable def eF {k : ℕ} (m : Fin n → CGR.Exp) : MvPolynomial (FVar n k) CGR.Exp :=
  MvPolynomial.X (.inl (some none)) + MvPolynomial.X (.inl (some (some none))) +
    ∑ i, MvPolynomial.X (.inl (some (some (some i)))) * MvPolynomial.C (m i)

/-- The formal polynomials of the received elements for the messages `ms` of the MAC queries. -/
noncomputable def basisF {k : ℕ} (ms : Fin k → Fin n → CGR.Exp) :
    List (MvPolynomial (FVar n k) CGR.Exp) :=
  1 :: MvPolynomial.X (.inl none) ::
    MvPolynomial.X (.inl none) * MvPolynomial.X (.inl (some none)) ::
    MvPolynomial.X (.inl (some (some none))) ::
      (List.ofFn (fun i => MvPolynomial.X (.inl (some (some (some i))))) ++
        (List.ofFn fun j => (MvPolynomial.X (.inr j), ms j)).flatMap
          fun p => [p.1, p.1 * eF p.2])

/-- The formal polynomial `Σ_i c_i B_i` of a representation over a list of polynomials. -/
noncomputable def repF {σ : Type} :
    List (MvPolynomial σ CGR.Exp) → List CGR.Exp → MvPolynomial σ CGR.Exp
  | p :: B, a :: c => p * MvPolynomial.C a + repF B c
  | _, _ => 0

/-- **The formal forgery equation** `V* - U* (x0 + x_r + Σ x_i m*_i)`. -/
noncomputable def forgeryF {k : ℕ} (ms : Fin k → Fin n → CGR.Exp) (o : SymOut G n) :
    MvPolynomial (FVar n k) CGR.Exp :=
  repF (basisF ms) o.2.2 - repF (basisF ms) o.2.1 * eF o.1

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- Evaluation of a representation. -/
theorem eval_repF {σ : Type} (y : σ → CGR.Exp) :
    ∀ (B : List (MvPolynomial σ CGR.Exp)) (c : List CGR.Exp),
      MvPolynomial.eval y (repF B c) = expDot (G := G) (B.map (MvPolynomial.eval y)) c
  | [], c => by cases c <;> simp [repF, expDot]
  | _ :: _, [] => by simp [repF, expDot]
  | p :: B, a :: c => by simp [repF, expDot, eval_repF y B c]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- Evaluation of the formal tag exponent. -/
theorem eval_eF {k : ℕ} (s : Sec G n) (u : Fin k → CGR.Exp) (m : Fin n → CGR.Exp) :
    MvPolynomial.eval (ptOf s u) (eF m) = MuCMZ.macExp G s.2 m := by
  simp [eF, ptOf, macExp_eq]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The formal basis evaluates to the values of the received elements. -/
theorem map_eval_basisF {k : ℕ} (ms : Fin k → Fin n → CGR.Exp) (s : Sec G n)
    (u : Fin k → CGR.Exp) :
    (basisF ms).map (MvPolynomial.eval (ptOf s u)) = vals s (List.ofFn fun j => (u j, ms j)) := by
  simp [basisF, vals, pairVals, ptOf, eval_eF, List.map_flatMap, Function.comp_def,
    List.ofFn_eq_map, List.flatMap_map]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- Evaluation of the formal forgery equation. -/
theorem eval_forgeryF {k : ℕ} (ms : Fin k → Fin n → CGR.Exp) (o : SymOut G n) (s : Sec G n)
    (u : Fin k → CGR.Exp) :
    MvPolynomial.eval (ptOf s u) (forgeryF ms o) =
      expDot (vals s (List.ofFn fun j => (u j, ms j))) o.2.2 -
        expDot (vals s (List.ofFn fun j => (u j, ms j))) o.2.1 * MuCMZ.macExp G s.2 o.1 := by
  simp only [forgeryF, map_sub, map_mul, eval_repF, map_eval_basisF, eval_eF]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The formal tag exponent has total degree at most `1`. -/
theorem totalDegree_eF_le {k : ℕ} (m : Fin n → CGR.Exp) :
    (eF (G := G) (k := k) m).totalDegree ≤ 1 := by
  unfold eF
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le (totalDegree_X_le' _) (totalDegree_X_le' _))) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := totalDegree_X_le' (R := CGR.Exp) (Sum.inl (some (some (some i))) : FVar n k)
  simp only [MvPolynomial.totalDegree_C]
  omega

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The formal basis has total degree at most `2`. -/
theorem totalDegree_basisF_le {k : ℕ} (ms : Fin k → Fin n → CGR.Exp) :
    ∀ p ∈ basisF (G := G) ms, p.totalDegree ≤ 2 := by
  intro p hp
  have hX : ∀ v : FVar n k,
      (MvPolynomial.X v : MvPolynomial (FVar n k) CGR.Exp).totalDegree ≤ 1 :=
    fun v => totalDegree_X_le' v
  simp only [basisF, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap] at hp
  rcases hp with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨a, ⟨j, rfl⟩, rfl | rfl | h⟩
  · simp
  · exact (hX _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hX _) (hX _))
  · exact (hX _).trans (by omega)
  · exact (hX _).trans (by omega)
  · exact (hX _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hX _) (totalDegree_eF_le _))
  · simp at h

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A representation over polynomials of total degree at most `d` has total degree at most
`d`. -/
theorem totalDegree_repF_le {σ : Type} (d : ℕ) :
    ∀ (B : List (MvPolynomial σ CGR.Exp)) (c : List CGR.Exp),
      (∀ p ∈ B, p.totalDegree ≤ d) → (repF B c).totalDegree ≤ d := by
  intro B
  induction B with
  | nil => intro c _; cases c <;> simp [repF]
  | cons p B ih =>
    intro c h
    cases c with
    | nil => simp [repF]
    | cons a c =>
      simp only [repF]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_
        (ih c fun q hq => h q (List.mem_cons_of_mem _ hq)))
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := h p List.mem_cons_self
      simp only [MvPolynomial.totalDegree_C]
      omega

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The formal forgery equation has total degree at most `3`. -/
theorem totalDegree_forgeryF_le {k : ℕ} (ms : Fin k → Fin n → CGR.Exp) (o : SymOut G n) :
    (forgeryF ms o).totalDegree ≤ 3 := by
  have h1 := totalDegree_repF_le 2 (basisF (G := G) ms) o.2.1 (totalDegree_basisF_le ms)
  have h2 := totalDegree_repF_le 2 (basisF (G := G) ms) o.2.2 (totalDegree_basisF_le ms)
  have h3 := totalDegree_eF_le (G := G) (k := k) o.1
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · omega
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)

/-! ### The algebraic lemma -/

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- `expDot` against the empty list. -/
theorem expDot_nil_right (l : List CGR.Exp) : expDot (G := G) l [] = 0 := by
  cases l <;> rfl

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- `expDot` at a cons. -/
theorem expDot_cons' (a : CGR.Exp) (l c : List CGR.Exp) :
    expDot (G := G) (a :: l) c = a * c.headD 0 + expDot (G := G) l c.tail := by
  cases c <;> simp [expDot, expDot_nil_right]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- `expDot` of an append. -/
theorem expDot_append (l1 l2 c : List CGR.Exp) :
    expDot (G := G) (l1 ++ l2) c =
      expDot (G := G) l1 c + expDot (G := G) l2 (c.drop l1.length) := by
  induction l1 generalizing c with
  | nil => simp [expDot]
  | cons a l ih => cases c <;> simp [expDot_cons', ih, add_assoc]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- `expDot` of a vector. -/
theorem expDot_ofFn {m : ℕ} (x : Fin m → CGR.Exp) (e : List CGR.Exp) :
    expDot (G := G) (List.ofFn x) e = ∑ i, x i * e.getD i 0 := by
  induction m generalizing e with
  | zero => simp [expDot]
  | succ m ih =>
    rw [List.ofFn_succ, expDot_cons', ih, Fin.sum_univ_succ]
    cases e <;> simp

/-- The part of a representation over the first `4 + n` received elements at `s`. -/
noncomputable def basePart (s : Sec G n) (e : List CGR.Exp) : CGR.Exp :=
  e.headD 0 + s.1 * e.tail.headD 0 + s.1 * s.2.1 * e.tail.tail.headD 0 +
    s.2.2.1 * e.tail.tail.tail.headD 0 + ∑ i, s.2.2.2 i * e.tail.tail.tail.tail.getD i 0

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A representation over the received elements splits into the base part and the MAC part. -/
theorem expDot_vals (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))) (e : List CGR.Exp) :
    expDot (G := G) (vals s ps) e =
      basePart s e + expDot (G := G) (pairVals s ps) (e.tail.tail.tail.tail.drop n) := by
  simp only [vals, expDot_cons', expDot_append, expDot_ofFn, List.length_ofFn, basePart]
  ring

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The values of the MAC answers at a cons. -/
theorem pairVals_cons (s : Sec G n) (p : CGR.Exp × (Fin n → CGR.Exp))
    (ps : List (CGR.Exp × (Fin n → CGR.Exp))) :
    pairVals s (p :: ps) = [p.1, p.1 * MuCMZ.macExp G s.2 p.2] ++ pairVals s ps := by
  simp [pairVals]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The MAC part at zero values of the `u_j` vanishes. -/
theorem pairVals_zero (s : Sec G n) :
    ∀ (mq : List (Fin n → CGR.Exp)) (e : List CGR.Exp),
      expDot (G := G) (pairVals s (mq.map fun m => (0, m))) e = 0 := by
  intro mq
  induction mq with
  | nil => intro e; simp [pairVals, expDot]
  | cons m mq ih =>
    intro e
    have := ih e.tail.tail
    simp only [List.map_cons, pairVals, List.flatMap_cons, List.cons_append, expDot_cons',
      zero_mul] at this ⊢
    simp [this]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- **The base part.** If the base part of `V*` is that of `U*` times the tag exponent at
`m'` for all secret exponents, then the base part of `U*` vanishes. -/
theorem basePart_zero (m' : Fin n → CGR.Exp) (c d : List CGR.Exp)
    (H : ∀ s : Sec G n, basePart s c = basePart s d * MuCMZ.macExp G s.2 m') (s : Sec G n) :
    basePart s d = 0 := by
  have H' := fun (h x0 xr : CGR.Exp) (x : Fin n → CGR.Exp) => H (h, x0, xr, x)
  simp only [basePart, macExp_eq] at H' ⊢
  have hd4 : ∀ i : Fin n, d.headD 0 + d.tail.tail.tail.tail.getD (↑i) 0 = 0 := by
    intro i
    have f1 := H' 0 0 0 (fun j => if j = i then 1 else 0)
    have f2 := H' 0 1 0 (fun j => if j = i then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_zero, zero_add] at f1 f2
    linear_combination f1 - f2
  have e000 := H' 0 0 0 (fun _ => 0)
  have e010 := H' 0 1 0 (fun _ => 0)
  have e001 := H' 0 0 1 (fun _ => 0)
  have e011 := H' 0 1 1 (fun _ => 0)
  have e100 := H' 1 0 0 (fun _ => 0)
  have e101 := H' 1 0 1 (fun _ => 0)
  have e110 := H' 1 1 0 (fun _ => 0)
  have e111 := H' 1 1 1 (fun _ => 0)
  simp only [zero_mul, Finset.sum_const_zero, add_zero] at e000 e010 e001 e011 e100 e101 e110 e111
  generalize c.headD 0 = c0 at *
  generalize c.tail.headD 0 = c1 at *
  generalize c.tail.tail.headD 0 = c2 at *
  generalize c.tail.tail.tail.headD 0 = c3 at *
  generalize d.headD 0 = d0 at *
  generalize d.tail.headD 0 = d1 at *
  generalize d.tail.tail.headD 0 = d2 at *
  generalize d.tail.tail.tail.headD 0 = d3 at *
  have hc0 : c0 = 0 := by linear_combination e000
  have hd0 : d0 = 0 := by linear_combination e000 - e010
  have hd3 : d3 = 0 := by linear_combination e001 - e011 - hd0
  have hc3 : c3 = 0 := by linear_combination e001 - hc0 + hd0 + hd3
  have hc1 : c1 = 0 := by linear_combination e100 - hc0
  have hd1 : d1 = 0 := by linear_combination -e101 + hc0 + hc1 + hc3 - hd0 - hd3
  have hd2 : d2 = 0 := by linear_combination e110 - e111 + hc3 - 2 * hd3 - hd0 - hd1
  have hd4' : ∀ i : Fin n, d.tail.tail.tail.tail.getD (↑i) 0 = 0 := fun i => by
    linear_combination hd4 i - hd0
  simp only [hd4', hd0, hd1, hd2, hd3, mul_zero, Finset.sum_const_zero, add_zero]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- **One MAC answer.** If `c0 + e_m c1 = (d0 + e_m d1) e_{m'}` for all secret exponents and
`m ≠ m'`, then `d0 + e_m d1 = 0`, with `e_m` the tag exponent at `m`. -/
theorem pair_zero [IsDomain CGR.Exp] (m m' : Fin n → CGR.Exp) (hm : m ≠ m')
    (c0 c1 d0 d1 : CGR.Exp)
    (H : ∀ s : Sec G n, c0 + MuCMZ.macExp G s.2 m * c1 =
      (d0 + MuCMZ.macExp G s.2 m * d1) * MuCMZ.macExp G s.2 m') (s : Sec G n) :
    d0 + MuCMZ.macExp G s.2 m * d1 = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ m' i := by
    by_contra h
    push Not at h
    exact hm (funext h)
  obtain ⟨t, ht⟩ : ∃ t, t = MuCMZ.macExp G s.2 m := ⟨_, rfl⟩
  rw [← ht]
  have e1 := H (0, t, 0, 0)
  have e2 := H (0, t - m i, 0, Pi.single i 1)
  simp only [macExp_eq, add_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Pi.single_apply,
    ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_add_cancel] at e1 e2
  have h3 : (d0 + t * d1) * (m i - m' i) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hi

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- **The MAC part.** If the MAC part of `V*` is that of `U*` times the tag exponent at a
fresh message `m'` for all secret exponents and values of the `u_j`, then the MAC part of `U*`
vanishes. -/
theorem pairVals_eq_zero [IsDomain CGR.Exp] (m' : Fin n → CGR.Exp) :
    ∀ (mq : List (Fin n → CGR.Exp)), m' ∉ mq → ∀ (c d : List CGR.Exp),
      (∀ (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))), ps.map Prod.snd = mq →
        expDot (G := G) (pairVals s ps) c =
          expDot (G := G) (pairVals s ps) d * MuCMZ.macExp G s.2 m') →
      ∀ (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))), ps.map Prod.snd = mq →
        expDot (G := G) (pairVals s ps) d = 0 := by
  intro mq
  induction mq with
  | nil =>
    intro _ c d _ s ps hps
    obtain rfl : ps = [] := List.map_eq_nil_iff.mp hps
    simp [pairVals, expDot]
  | cons m mq ih =>
    intro hnot c d H s ps hps
    have hm' : m ≠ m' := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : m' ∉ mq := fun h => hnot (List.mem_cons_of_mem _ h)
    have hT : ∀ (s : Sec G n) (ps' : List (CGR.Exp × (Fin n → CGR.Exp))),
        ps'.map Prod.snd = mq → expDot (G := G) (pairVals s ps') d.tail.tail = 0 := by
      refine ih hnot' c.tail.tail d.tail.tail ?_
      intro s ps' hps'
      have := H s ((0, m) :: ps') (by simp [hps'])
      simpa [pairVals_cons, expDot_cons'] using this
    have hP : ∀ s : Sec G n, d.headD 0 + MuCMZ.macExp G s.2 m * d.tail.headD 0 = 0 := by
      intro s
      refine pair_zero m m' hm' (c.headD 0) (c.tail.headD 0) (d.headD 0) (d.tail.headD 0) ?_ s
      intro s
      have h1 := H s ((1, m) :: mq.map fun m => (0, m)) (by simp)
      have h0 := H s ((0, m) :: mq.map fun m => (0, m)) (by simp)
      have hz := hT s (mq.map fun m => (0, m)) (by simp [Function.comp_def])
      simp only [pairVals_cons, expDot_cons', List.cons_append, List.nil_append, hz, zero_mul,
        add_zero, zero_add] at h1 h0
      linear_combination h1 - h0
    cases ps with
    | nil => simp at hps
    | cons p ps' =>
    obtain ⟨u, m0⟩ := p
    simp only [List.map_cons, List.cons.injEq] at hps
    obtain ⟨rfl, hps'⟩ := hps
    have := hT s ps' hps'
    simp only [pairVals_cons, List.cons_append, List.nil_append, expDot_cons']
    linear_combination u * hP s + this

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- **The algebraic lemma.** If the forgery equation `V* = U* (x0 + x_r + Σ x_i m'_i)` holds for
all secret exponents and all values of the `u_j`, and `m'` is not the message of a MAC query,
then `U*` vanishes. -/
theorem vals_eq_zero [IsDomain CGR.Exp] (m' : Fin n → CGR.Exp) (mq : List (Fin n → CGR.Exp))
    (hm : m' ∉ mq) (c d : List CGR.Exp)
    (H : ∀ (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))), ps.map Prod.snd = mq →
      expDot (G := G) (vals s ps) c = expDot (G := G) (vals s ps) d * MuCMZ.macExp G s.2 m')
    (s : Sec G n) (ps : List (CGR.Exp × (Fin n → CGR.Exp))) (hps : ps.map Prod.snd = mq) :
    expDot (G := G) (vals s ps) d = 0 := by
  have hbase : ∀ s : Sec G n, basePart s c = basePart s d * MuCMZ.macExp G s.2 m' := by
    intro s
    have := H s (mq.map fun m => (0, m)) (by simp [Function.comp_def])
    rw [expDot_vals, expDot_vals, pairVals_zero, pairVals_zero] at this
    simpa using this
  have hb0 := basePart_zero m' c d hbase
  have hpair := pairVals_eq_zero m' mq hm (c.tail.tail.tail.tail.drop n)
    (d.tail.tail.tail.tail.drop n) (by
      intro s ps hps
      have := H s ps hps
      rw [expDot_vals, expDot_vals, hbase s] at this
      linear_combination this) s ps hps
  rw [expDot_vals, hb0 s, hpair, zero_add]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A list with the second components `ms` is a vector of pairs. -/
theorem eq_ofFn_of_map_snd {α β : Type} {k : ℕ} (ps : List (α × β)) (ms : Fin k → β)
    (h : ps.map Prod.snd = List.ofFn ms) :
    ∃ u : Fin k → α, ps = List.ofFn fun j => (u j, ms j) := by
  have hl : ps.length = k := by simpa using congrArg List.length h
  refine ⟨fun j => (ps[j.1]'(by omega)).1, List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_⟩
  have h3 := List.getElem_of_eq h (by simpa using h1)
  simp only [List.getElem_map, List.getElem_ofFn] at h3
  simp [← h3]

/-! ### The Schwartz–Zippel bound -/

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- **The ending of a run.** For a fixed forgery `o` and view `FV`, uniform coefficients `b`
and `z` give the statistical event with probability at most `3 / p`. -/
theorem ret_sz_le [Nontrivial CGR.Exp] (χ : CGR.Exp) (v : Sec G n) (o : SymOut G n) {k : ℕ}
    (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp) :
    (PMF.uniformFintype (Sec G n × (Fin k → CGR.Exp))).toOuterMeasure
        {x | SZEvent (χ, (v - kshift χ x.1, x.1),
          (o, stOf (secPolys (v - kshift χ x.1) x.1) (attach χ FV x.2)))} ≤
      (3 : ℝ≥0∞) * (Fintype.card CGR.Exp : ℝ≥0∞)⁻¹ := by
  classical
  have := expIsDomain (G := G)
  have hev : ∀ (b : Sec G n) (z : Fin k → CGR.Exp) (x : CGR.Exp) (c : Rep G),
      peval (polyRep (polysOfLog (secPolys (v - kshift χ b) b) (attach χ FV z)) c) x =
        expDot (vals (secAt (v - kshift χ b) b x)
          (List.ofFn fun j => ((FV j).2 - χ * z j + x * z j, (FV j).1))) c := by
    intro b z x c
    rw [peval_polyRep, map_peval_polysOfLog, attach_reverse_map]
  have hpsi : ∀ (b : Sec G n) (z : Fin k → CGR.Exp) (x : CGR.Exp),
      peval (psiOf (χ, (v - kshift χ b, b),
        (o, stOf (secPolys (v - kshift χ b) b) (attach χ FV z)))) x =
        expDot (vals (secAt (v - kshift χ b) b x)
          (List.ofFn fun j => ((FV j).2 - χ * z j + x * z j, (FV j).1))) o.2.2 -
        expDot (vals (secAt (v - kshift χ b) b x)
          (List.ofFn fun j => ((FV j).2 - χ * z j + x * z j, (FV j).1))) o.2.1 *
          MuCMZ.macExp G (secAt (v - kshift χ b) b x).2 o.1 := by
    intro b z x
    simp only [psiOf, forgeryPoly, stOf, peval_padd, peval_pneg, peval_pmul, hev, peval_expPoly]
    ring
  have hχ : ∀ z : Fin k → CGR.Exp,
      (fun j => ((FV j).2 - χ * z j + χ * z j, (FV j).1)) = fun j => ((FV j).2, (FV j).1) := by
    intro z
    funext j
    simp
  have hχ1 : ∀ z : Fin k → CGR.Exp,
      (fun j => ((FV j).2 - χ * z j + (χ + 1) * z j, (FV j).1)) =
        fun j => (((fun j => (FV j).2) + z) j, (FV j).1) := by
    intro z
    funext j
    simp only [Pi.add_apply, Prod.mk.injEq, and_true]
    ring
  have hmem : ∀ z : Fin k → CGR.Exp, o.1 ∉ (attach χ FV z).map Prod.fst →
      o.1 ∉ List.ofFn fun j => (FV j).1 := by
    intro z h
    simpa [attach, List.map_reverse, List.map_ofFn, Function.comp_def] using h
  by_cases hΦ : forgeryF (fun j => (FV j).1) o = 0
  · have hempty : ∀ x ∈ {x : Sec G n × (Fin k → CGR.Exp) | SZEvent (χ, (v - kshift χ x.1, x.1),
          (o, stOf (secPolys (v - kshift χ x.1) x.1) (attach χ FV x.2)))}, False := by
      rintro ⟨b, z⟩ ⟨-, -, hU, hm⟩
      simp only [stOf] at hU hm
      rw [hev, secAt_kshift, hχ] at hU
      apply hU
      refine vals_eq_zero o.1 _ (hmem z hm) o.2.2 o.2.1 ?_ v _
        (by simp [List.map_ofFn, Function.comp_def])
      intro s ps hps
      obtain ⟨u, rfl⟩ := eq_ofFn_of_map_snd ps _ hps
      have h := congrArg (MvPolynomial.eval (ptOf s u)) hΦ
      rw [eval_forgeryF, map_zero] at h
      exact sub_eq_zero.mp h
    refine le_trans (le_of_eq ?_) zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    exact Set.disjoint_left.mpr fun x _ hx => hempty x hx
  · have hsub : {x : Sec G n × (Fin k → CGR.Exp) | SZEvent (χ, (v - kshift χ x.1, x.1),
          (o, stOf (secPolys (v - kshift χ x.1) x.1) (attach χ FV x.2)))} ⊆
        (ptEquiv k) ⁻¹' ((Equiv.addLeft (ptOf v fun j => (FV j).2)) ⁻¹'
          {y | MvPolynomial.eval y (forgeryF (fun j => (FV j).1) o) = 0}) := by
      rintro ⟨b, z⟩ ⟨hnz, -⟩
      have h0 := peval_eq_zero_of_not_nonzero _ hnz (χ + 1)
      rw [hpsi, secAt_kshift_succ, hχ1] at h0
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Equiv.coe_addLeft, ptEquiv,
        Equiv.coe_fn_mk, ← ptOf_add, eval_forgeryF]
      exact h0
    refine (MeasureTheory.measure_mono hsub).trans ?_
    rw [← PMF.toOuterMeasure_map_apply, PMF.uniformFintype_map_equiv,
      ← PMF.toOuterMeasure_map_apply, PMF.uniformFintype_map_equiv]
    refine (uniform_eval_eq_zero_le _ hΦ).trans ?_
    gcongr
    exact_mod_cast totalDegree_forgeryF_le _ o

/-- **The run averaged over the hidden coefficients.** For the view `FV` with `k` entries:
uniform coefficients `b` of the secret exponents and `z` of the logged `u_j`, then the run of
`A'` against `simO` with `a = v - b χ` from the MAC log of the view. -/
noncomputable def jD (χ : CGR.Exp) (v : Sec G n)
    (A' : OracleAdv (SymQ G n) (muCMZ G n).HelpAns (SymOut G n)) (k : ℕ)
    (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp) : PMF (Sec G n × (SymOut G n × SimState G n)) :=
  (PMF.uniformFintype (Sec G n)).bind fun b =>
    (PMF.uniformFintype (Fin k → CGR.Exp)).bind fun z =>
      (OracleAdv.run (simO (kDLChallenge G 3 χ) (secPolys (v - kshift χ b) b)) A'
        (stOf (secPolys (v - kshift χ b) b) (attach χ FV z))).map fun y => (b, y)

/-- The statistical event of an averaged run. -/
def szSet (χ : CGR.Exp) (v : Sec G n) : Set (Sec G n × (SymOut G n × SimState G n)) :=
  {x | SZEvent (χ, (v - kshift χ x.1, x.1), x.2)}

/-- **The bound of the averaged run.** For every adversary and view, the averaged run ends in the
statistical event with probability at most `3 / p`. -/
theorem jD_sz_le [Nontrivial CGR.Exp] (χ : CGR.Exp) (v : Sec G n) :
    ∀ (A' : OracleAdv (SymQ G n) (muCMZ G n).HelpAns (SymOut G n)) (k : ℕ)
      (FV : Fin k → (Fin n → CGR.Exp) × CGR.Exp),
      (jD χ v A' k FV).toOuterMeasure (szSet χ v) ≤
        (3 : ℝ≥0∞) * (Fintype.card CGR.Exp : ℝ≥0∞)⁻¹ := by
  classical
  intro A'
  induction A' with
  | ret o =>
    intro k FV
    have hjd : jD χ v (.ret o) k FV =
        (PMF.uniformFintype (Sec G n × (Fin k → CGR.Exp))).map fun x =>
          (x.1, (o, stOf (secPolys (v - kshift χ x.1) x.1) (attach χ FV x.2))) := by
      rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
      simp only [jD, OracleAdv.run_ret, PMF.pure_map, PMF.map_comp]
      congr 1
    rw [hjd, PMF.toOuterMeasure_map_apply]
    exact ret_sz_le χ v o FV
  | rand p k' ih =>
    intro k FV
    have h : jD χ v (.rand p k') k FV = p.bind fun x => jD χ v (k' x) k FV := by
      simp only [jD, OracleAdv.run_rand, PMF.map_bind]
      conv_lhs => arg 2; ext b; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
    rw [h]
    exact bind_toOuterMeasure_le _ _ _ _ fun x => ih x k FV
  | query d k' ih =>
    intro k FV
    rcases d with m | q
    · have h : jD χ v (.query (.inl m) k') k FV =
          (PMF.uniformFintype CGR.Exp).bind fun u =>
            jD χ v (k' (.inl (gp u, gp (u * MuCMZ.macExp G v.2 m)))) (k + 1)
              (Fin.snoc FV (m, u)) := by
        simp only [jD, OracleAdv.run_query, simO_inl_attach, PMF.map_bind, PMF.bind_map,
          uniform_snoc_bind, PMF.bind_bind]
        conv_lhs => arg 2; ext b; rw [PMF.bind_comm]
        conv_lhs => rw [PMF.bind_comm]
        rfl
      rw [h]
      exact bind_toOuterMeasure_le _ _ _ _ fun u => ih _ (k + 1) _
    · have hW : ∀ (b : Sec G n) (z : Fin k → CGR.Exp),
          (polysOfLog (secPolys (v - kshift χ b) b) (attach χ FV z)).map (peval · χ) =
            (polysOfLog (secPolys (v - kshift χ 0) 0) (attach χ FV 0)).map (peval · χ) := by
        intro b z
        rw [map_peval_polysOfLog, map_peval_polysOfLog, secAt_kshift, secAt_kshift,
          attach_reverse_map, attach_reverse_map]
        simp
      have h : jD χ v (.query (.inr q) k') k FV =
          jD χ v (k' (inrAns (kDLChallenge G 3 χ) (secPolys (v - kshift χ 0) 0)
            (polysOfLog (secPolys (v - kshift χ 0) 0) (attach χ FV 0)) q)) k FV := by
        simp only [jD, OracleAdv.run_query]
        congr 1
        funext b
        congr 1
        funext z
        rw [simO_inr, PMF.pure_bind]
        simp only [stOf]
        rw [inrAns_congr χ (v - kshift χ b) b (v - kshift χ 0) 0 _ _
          (polysOfLog_length χ _ _ FV z) (polysOfLog_length χ _ _ FV 0) (hW b z)
          (by simp only [secAt_kshift]) q]
      rw [h]
      exact ih _ k FV

/-- **The statistical event for a nontrivial exponent ring.** The probability is at most
`3 / p`. -/
theorem szEvent_le_aux [Nontrivial CGR.Exp] (A : AlgAdv G n) :
    (experiment A).toOuterMeasure {ω | SZEvent ω} ≤
      (3 : ℝ≥0∞) * (Fintype.card CGR.Exp : ℝ≥0∞)⁻¹ := by
  refine bind_toOuterMeasure_le _ _ _ _ fun χ => ?_
  let E2 : Sec G n × Sec G n ≃ Sec G n × Sec G n :=
    { toFun := fun x => (x.1 - kshift χ x.2, x.2)
      invFun := fun x => (x.1 + kshift χ x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  rw [← PMF.uniformFintype_map_equiv E2, PMF.bind_map, PMF.uniform_prod_eq_bind, PMF.bind_bind]
  simp only [PMF.bind_map]
  refine bind_toOuterMeasure_le _ _ _ _ fun v => ?_
  have h0 : ∀ (b : Sec G n) (z : Fin 0 → CGR.Exp),
      stOf (secPolys (v - kshift χ b) b) (attach χ Fin.elim0 z) =
        (basisPolys0 (secPolys (v - kshift χ b) b), []) := by
    intro b z
    simp [stOf, polysOfLog, attach]
  calc _ = ((jD χ v (A (gp v.1) ((muCMZ G n).pk (gp v.1) v.2)) 0 Fin.elim0).map
          fun x => (χ, (v - kshift χ x.1, x.1), x.2)).toOuterMeasure {ω | SZEvent ω} := by
        congr 1
        simp only [jD, simRun, PMF.map_bind, PMF.map_comp, E2, Equiv.coe_fn_mk,
          Function.comp_def, h0, PMF.bind_const, simPar_kDLChallenge, secAt_kshift]
    _ = (jD χ v (A (gp v.1) ((muCMZ G n).pk (gp v.1) v.2)) 0 Fin.elim0).toOuterMeasure
          (szSet χ v) := PMF.toOuterMeasure_map_apply _ _ _
    _ ≤ _ := jD_sz_le χ v _ 0 Fin.elim0

end Simulation

/-- **The game in the experiment.** For a generator `g ≠ 1`, the uf-cmva-Help advantage of the
evaluated adversary is at most the probability of the winning event of the experiment: the
secret exponents `a_v + b_v χ` and `u_j = a_u + b_u χ` are uniform, the answers of `simO` are
those of the helper oracle at these exponents, and the forgery verifies exactly when its
equation holds at `χ` with `U* ≠ 1`. -/
theorem advantage_le_win (hgen : CGR.gen ≠ CGR.one) {n : ℕ} (A : AlgAdv G n) :
    (muCMZ G n).UFCMVAHelp_Advantage A.toAdv ≤ (experiment A).toOuterMeasure {ω | WinEvent ω} := by
  rw [advantage_eq_gameWin hgen A]
  refine PMF.toOuterMeasure_mono _ fun ω hω => ?_
  obtain ⟨hω, hs⟩ := hω
  refine winEvent_of_gameWin hgen ω ?_ hω
  simp only [experiment, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hs
  obtain ⟨χ, -, ab, -, y, hy, rfl⟩ := hs
  unfold simRun at hy
  exact simO_run_length (kDLChallenge G 3 χ) (secPolys ab.1 ab.2) (by simp [secPolys]) _ _
    (basisPolys0_length_le ab.1 ab.2) y hy

/-- **The `3`-DL event.** For a generator `g ≠ 1` and a root finder `RF`, the probability that
the forgery polynomial is nonzero with the root `χ` is at most the `3`-DL advantage of
`reductionAlg`. -/
theorem kdlEvent_le (hgen : CGR.gen ≠ CGR.one) {n : ℕ} (A : AlgAdv G n) (RF : RootFinder G) :
    (experiment A).toOuterMeasure {ω | KDLEvent ω} ≤
      KDL_Advantage G 3 (reductionAlg RF.roots A) := by
  classical
  rw [KDL_Advantage, KDL_Game, prTrue_liftPMF]
  have hs : {ω : Outcome G n | KDLEvent ω} = (fun ω => decide (KDLEvent ω)) ⁻¹' {true} := by
    ext ω
    simp
  rw [hs, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  simp only [experiment, reductionAlg, PMF.map_bind, PMF.map_comp]
  refine pmf_bind_apply_mono _ _ _ _ fun χ => ?_
  refine pmf_bind_apply_mono _ _ _ _ fun ab => ?_
  refine pmf_map_true_mono _ _ _ fun y hy => ?_
  simp only [Function.comp_apply, decide_eq_true_eq] at hy ⊢
  obtain ⟨hnz, hroot⟩ := hy
  have hχ := RF.complete _ hnz χ hroot
  have hch : (kDLChallenge G 3 χ).getD 1 CGR.one = CyclicGroup.elemPow CGR.gen χ :=
    kDLChallenge_getD_one 2 χ _
  rw [hch]
  simp only [psiOf] at hχ
  cases h : (RF.roots _).find? (fun r => decide (CyclicGroup.elemPow CGR.gen r =
      CyclicGroup.elemPow CGR.gen χ)) with
  | none => exact absurd (List.find?_eq_none.mp h χ hχ) (by simp)
  | some r =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    exact (elemPow_gen_bijective hgen).1 this

/-- **The statistical event.** A winning outcome with a zero forgery polynomial has probability
at most `4 / p`: when the forgery equation holds as a polynomial identity in the secret
exponents, the forgery has `U* = 1` or the message of a MAC query (the algebraic lemma), and
otherwise its substitution `v ↦ a_v + b_v χ` vanishes for the hidden `b` with probability at
most `3 / p` (Schwartz–Zippel at total degree `3`). -/
theorem szEvent_le {n : ℕ} (A : AlgAdv G n) :
    (experiment A).toOuterMeasure {ω | SZEvent ω} ≤
      ((4 : ℕ) : ℝ≥0∞) / (Fintype.card CGR.Exp : ℝ≥0∞) := by
  by_cases hnt : Nontrivial CGR.Exp
  · calc _ ≤ (3 : ℝ≥0∞) * (Fintype.card CGR.Exp : ℝ≥0∞)⁻¹ := szEvent_le_aux A
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        gcongr
        norm_num
  · have hs : Subsingleton CGR.Exp := not_nontrivial_iff_subsingleton.mp hnt
    have hc1 : Fintype.card CGR.Exp ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hs
    have hc0 : 0 < Fintype.card CGR.Exp := Fintype.card_pos_iff.mpr ⟨CGR.expZero⟩
    have hc : Fintype.card CGR.Exp = 1 := by omega
    have hle : (experiment A).toOuterMeasure {ω | SZEvent ω} ≤ 1 :=
      (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
    refine hle.trans ?_
    rw [hc]
    norm_num

/-- **uf-cmva-Help of μCMZ for algebraic adversaries (Orrù 2024, MAC unforgeability of μCMZ;
FKL18 §2).** For every algebraic adversary `A` and root finder `RF`:
`Adv(A.toAdv) ≤ Adv^{3-dl}(reductionAlg RF.roots A) + 4 / p`. The first hop replaces the game
by the experiment of the reduction; the event that the forgery polynomial is nonzero is the
`3`-DL term; the event that it is zero is the statistical term. -/
theorem muCMZ_ufCmvaHelpAGM_le {n : ℕ} (hgen : CGR.gen ≠ CGR.one) (A : AlgAdv G n)
    (RF : RootFinder G) :
    (muCMZ G n).UFCMVAHelp_Advantage A.toAdv ≤
      KDL_Advantage G 3 (reductionAlg RF.roots A) +
        ((4 : ℕ) : ℝ≥0∞) / (Fintype.card CGR.Exp : ℝ≥0∞) := by
  have hsub : {ω : Outcome G n | WinEvent ω} ⊆ {ω | KDLEvent ω} ∪ {ω | SZEvent ω} := by
    intro ω hω
    by_cases h : PolyNonzero (psiOf ω)
    · exact Or.inl ⟨h, hω.1⟩
    · exact Or.inr ⟨h, hω⟩
  calc _ ≤ (experiment A).toOuterMeasure {ω | WinEvent ω} := advantage_le_win hgen A
    _ ≤ (experiment A).toOuterMeasure ({ω | KDLEvent ω} ∪ {ω | SZEvent ω}) :=
        MeasureTheory.measure_mono hsub
    _ ≤ (experiment A).toOuterMeasure {ω | KDLEvent ω} +
          (experiment A).toOuterMeasure {ω | SZEvent ω} := MeasureTheory.measure_union_le _ _
    _ ≤ _ := add_le_add (kdlEvent_le hgen A RF) (szEvent_le A)

time_cert_try derive_reduction reductionAlg

time_cert_try derive_reduction simO

end MuCMZAGM

end CatCrypt.Crypto.KVAC

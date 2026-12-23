/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.AutoArms
public import Mathlib.Basic.ENNReal.Inv

/-!
# Linear arithmetic over `ℝ≥0∞` (`ENNReal`)

The tactic `enn_linarith`, a `linarith` for `ENNReal`, proves goals `a ≤ b` and `a = b` over `ℝ≥0∞`
from hypotheses `l ≤ r` and `l = r` between linear forms: sums of atoms with nonnegative rational
coefficients written with numerals (`n * x`, `x * n`, `n • x`, `x / n`, `n⁻¹ * x`, `x * n⁻¹`).
It replaces calc chains over ε-shares (`ε / 2 + ε / 2 ≤ ε`), hybrid sums and advantage bounds
from hop bounds, and extends the fragment of `sum_atoms_le` (`CatCryptCore.Tactics.AutoArms`:
natural-number weights, hypotheses between single atoms) to rational coefficients and
hypotheses between sums.

## Main definitions

* `enn_linarith [t₁, …, tₙ]`: the tactic, using the local hypotheses and the listed terms.

## Main results

* `CatCrypt.Tactics.EnnLinarith.le_of_nsmul_le_nsmul`: `n • a ≤ n • b → a ≤ b` for a natural
  number `n ≠ 0` in `ℝ≥0∞`.
* `scale_add`, `scale_div` and the other `scale_*` lemmas: the equations `d * e = E` that clear
  the denominators of a linear form `e`.
* `scale_hyp`, `fire_step`, `dominate`, `of_scaled`: the steps of a certificate.
-/

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Tactics.EnnLinarith

/-! ## Cancellation and scaling lemmas -/

/-- Cancellation of a nonzero natural-number multiple in `ℝ≥0∞`. -/
public theorem le_of_nsmul_le_nsmul {a b : ℝ≥0∞} (n : ℕ) (hn : n ≠ 0) (h : n • a ≤ n • b) :
    a ≤ b := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n)).1 h

/-- Cancellation of a nonzero natural-number factor in `ℝ≥0∞`. -/
public theorem le_of_natCast_mul_le {a b : ℝ≥0∞} (n : ℕ) (hn : n ≠ 0)
    (h : (n : ℝ≥0∞) * a ≤ n * b) : a ≤ b :=
  le_of_nsmul_le_nsmul n hn (by rwa [nsmul_eq_mul, nsmul_eq_mul])

/-- Scaling distributes over a sum. -/
public theorem scale_add {d x y X Y : ℝ≥0∞} (hx : d * x = X) (hy : d * y = Y) :
    d * (x + y) = X + Y := by
  rw [mul_add, hx, hy]

/-- Scaling commutes with a left factor. -/
public theorem scale_mul_left (c : ℝ≥0∞) {d x X : ℝ≥0∞} (hx : d * x = X) :
    d * (c * x) = c * X := by
  rw [mul_left_comm, hx]

/-- Scaling commutes with a right factor. -/
public theorem scale_mul_right (c : ℝ≥0∞) {d x X : ℝ≥0∞} (hx : d * x = X) :
    d * (x * c) = c * X := by
  rw [mul_comm x, mul_left_comm, hx]

/-- Scaling commutes with a natural-number multiple. -/
public theorem scale_smul (n : ℕ) {d x X : ℝ≥0∞} (hx : d * x = X) :
    d * (n • x) = (n : ℝ≥0∞) * X := by
  rw [nsmul_eq_mul, mul_left_comm, hx]

/-- A numeral `c` is `c * 1`. -/
public theorem scale_numeral (c : ℝ≥0∞) {d X : ℝ≥0∞} (hx : d * 1 = X) : d * c = c * X := by
  rw [← hx, mul_one, mul_comm]

/-- Scaling by `e * n` clears a division by the numeral `c = n ≠ 0`. -/
public theorem scale_div (d e n : ℕ) (c : ℝ≥0∞) {x X : ℝ≥0∞} (hn : n ≠ 0)
    (hc : (n : ℝ≥0∞) = c) (hde : d = e * n) (hx : (e : ℝ≥0∞) * x = X) :
    (d : ℝ≥0∞) * (x / c) = X := by
  subst hc hde
  rw [Nat.cast_mul, mul_assoc,
    ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n), hx]

/-- Scaling by `e * n` clears a left factor `c⁻¹` with `c = n ≠ 0`. -/
public theorem scale_inv_mul (d e n : ℕ) (c : ℝ≥0∞) {x X : ℝ≥0∞} (hn : n ≠ 0)
    (hc : (n : ℝ≥0∞) = c) (hde : d = e * n) (hx : (e : ℝ≥0∞) * x = X) :
    (d : ℝ≥0∞) * (c⁻¹ * x) = X := by
  rw [← ENNReal.div_eq_inv_mul]
  exact scale_div d e n c hn hc hde hx

/-- Scaling by `e * n` clears a right factor `c⁻¹` with `c = n ≠ 0`. -/
public theorem scale_mul_inv (d e n : ℕ) (c : ℝ≥0∞) {x X : ℝ≥0∞} (hn : n ≠ 0)
    (hc : (n : ℝ≥0∞) = c) (hde : d = e * n) (hx : (e : ℝ≥0∞) * x = X) :
    (d : ℝ≥0∞) * (x * c⁻¹) = X := by
  rw [← div_eq_mul_inv]
  exact scale_div d e n c hn hc hde hx

/-- A hypothesis `l ≤ r` scaled by `d`. -/
public theorem scale_hyp {d l r L R : ℝ≥0∞} (h : l ≤ r) (hl : d * l = L) (hr : d * r = R) :
    L ≤ R := by
  rw [← hl, ← hr]
  gcongr

/-- One step of a certificate: `k` copies of `L` in `S` are replaced by `k` copies of `R`. -/
public theorem fire_step {S T L R rest k : ℝ≥0∞} (hS : S = k * L + rest) (h : L ≤ R)
    (hT : k * R + rest = T) : S ≤ T := by
  rw [hS, ← hT]
  gcongr

/-- The last step of a certificate: coefficientwise dominance. -/
public theorem dominate {S T U : ℝ≥0∞} (hT : T = S + U) : S ≤ T := by
  rw [hT]
  exact le_self_add

/-- The conclusion of a certificate: the goal scaled by `d` and then by `m`. -/
public theorem of_scaled (d m : ℕ) {a b A B : ℝ≥0∞} (hd : d ≠ 0) (hm : m ≠ 0)
    (ha : (d : ℝ≥0∞) * a = A) (hb : (d : ℝ≥0∞) * b = B) (h : (m : ℝ≥0∞) * A ≤ m * B) :
    a ≤ b := by
  have h1 : A ≤ B := le_of_natCast_mul_le m hm h
  rw [← ha, ← hb] at h1
  exact le_of_natCast_mul_le d hd h1

end CatCrypt.Tactics.EnnLinarith

/-! ## The procedure -/

public meta section

namespace CatCrypt.Tactics.EnnLinarith

open Lean Meta Elab Tactic

/-- A linear form read structurally; the numeral arguments keep the term of the goal. -/
inductive LinTerm where
  /-- An atom with its index in the atom table. -/
  | atom (e : Expr) (i : Nat)
  /-- A numeral `c = n`, read as `n * 1`. -/
  | numeral (c : Expr) (n : Nat)
  /-- `x + y`. -/
  | add (x y : LinTerm)
  /-- `c * x` with the numeral `c = n`. -/
  | mulL (c : Expr) (n : Nat) (x : LinTerm)
  /-- `x * c` with the numeral `c = n`. -/
  | mulR (c : Expr) (n : Nat) (x : LinTerm)
  /-- `n • x` with `n : ℕ` a numeral. -/
  | smul (n : Nat) (x : LinTerm)
  /-- `x / c` with the numeral `c = n ≠ 0`. -/
  | div (c : Expr) (n : Nat) (x : LinTerm)
  /-- `c⁻¹ * x` with the numeral `c = n ≠ 0`. -/
  | invMul (c : Expr) (n : Nat) (x : LinTerm)
  /-- `x * c⁻¹` with the numeral `c = n ≠ 0`. -/
  | mulInv (c : Expr) (n : Nat) (x : LinTerm)
  deriving Inhabited

/-- The least common multiple of the denominators of a linear form. -/
def LinTerm.den : LinTerm → Nat
  | .atom .. | .numeral .. => 1
  | .add x y => Nat.lcm x.den y.den
  | .mulL _ _ x | .mulR _ _ x | .smul _ x => x.den
  | .div _ n x | .invMul _ n x | .mulInv _ n x => n * x.den

/-- The value of a numeral `OfNat.ofNat n`. -/
def numLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then
    match e.appFn!.appArg! with
    | .lit (.natVal n) => some n
    | _ => none
  else none

/-- The numeral `c = n ≠ 0` of `c⁻¹`. -/
def invLit? (e : Expr) : Option (Expr × Nat) :=
  if e.isAppOfArity ``Inv.inv 3 then
    match numLit? e.appArg! with
    | some n => if n ≠ 0 then some (e.appArg!, n) else none
    | none => none
  else none

/-- The atom table, compared up to reducible definitional equality. -/
abbrev AtomsM := StateRefT (Array Expr) MetaM

/-- The index of an atom, added to the table when new. -/
def atomIdx (e : Expr) : AtomsM Nat := do
  let atoms ← get
  for h : i in [0:atoms.size] do
    if ← withReducible (isDefEq atoms[i] e) then return i
  modify (·.push e)
  return atoms.size

/-- Read a term of `ℝ≥0∞` as a linear form. -/
partial def parse (e : Expr) : AtomsM LinTerm := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``HAdd.hAdd 6 then
    return .add (← parse e.appFn!.appArg!) (← parse e.appArg!)
  if e.isAppOfArity ``HMul.hMul 6 then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    if let some n := numLit? x then return .mulL x n (← parse y)
    if let some n := numLit? y then return .mulR y n (← parse x)
    if let some (c, n) := invLit? x then return .invMul c n (← parse y)
    if let some (c, n) := invLit? y then return .mulInv c n (← parse x)
  if e.isAppOfArity ``HSMul.hSMul 6 then
    let s := e.appFn!.appArg!
    if let some n := numLit? s then
      if (← whnfR (← inferType s)).isConstOf ``Nat then
        return .smul n (← parse e.appArg!)
  if e.isAppOfArity ``HDiv.hDiv 6 then
    if let some n := numLit? e.appArg! then
      if n ≠ 0 then return .div e.appArg! n (← parse e.appFn!.appArg!)
  if let some n := numLit? e then return .numeral e n
  return .atom e (← atomIdx e)

/-- The type `ℝ≥0∞`. -/
def ennT : Expr := mkConst ``ENNReal

/-- The cast `((n : ℕ) : ℝ≥0∞)`. -/
def natCastE (n : Nat) : MetaM Expr :=
  mkAppOptM ``Nat.cast #[ennT, none, mkNatLit n]

/-- The numeral `(n : ℝ≥0∞)`. -/
def numE (n : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[ennT, mkRawNatLit n, none]

/-- Run a tactic on a fresh goal of type `ty` and return the proof, or fail. -/
def proveWith (ty : Expr) (tac : TSyntax `tactic) : TacticM Expr := do
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let gs ← Tactic.run m.mvarId! (evalTactic tac)
  unless gs.isEmpty do throwError "enn_linarith: goals remain after `{tac}`"
  instantiateMVars m

/-- The right side of the equation proved by `p`. -/
def eqRhs (p : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType p)
  let some (_, _, rhs) := ty.eq? | throwError "enn_linarith: internal error: not an equation"
  return rhs

/-- A proof of `(n : ℝ≥0∞) = c` for the numeral `c = n`. -/
def castEq (n : Nat) (c : Expr) : TacticM Expr := do
  proveWith (← mkEq (← natCastE n) c) (← `(tactic| norm_num))

/-- Weights of a linear form scaled by `n`. -/
def scaleW (n : Nat) (w : Array Nat) : Array Nat := w.map (n * ·)

/-- A proof of `(d : ℝ≥0∞) * e = E`, with `den e ∣ d`, and the atom weights of `E`. -/
partial def scale (one : Expr) (nAtoms d : Nat) : LinTerm → TacticM (Expr × Array Nat)
  | .atom e i => do
    let X ← mkAppM ``HMul.hMul #[← natCastE d, e]
    return (← mkEqRefl X, (Array.replicate nAtoms 0).set! i d)
  | .numeral c n => do
    let X ← mkAppM ``HMul.hMul #[← natCastE d, one]
    return (← mkAppM ``scale_numeral #[c, ← mkEqRefl X],
      (Array.replicate nAtoms 0).set! 0 (d * n))
  | .add x y => do
    let (px, wx) ← scale one nAtoms d x
    let (py, wy) ← scale one nAtoms d y
    return (← mkAppM ``scale_add #[px, py], Array.zipWith (· + ·) wx wy)
  | .mulL c n x => do
    let (px, wx) ← scale one nAtoms d x
    return (← mkAppM ``scale_mul_left #[c, px], scaleW n wx)
  | .mulR c n x => do
    let (px, wx) ← scale one nAtoms d x
    return (← mkAppM ``scale_mul_right #[c, px], scaleW n wx)
  | .smul n x => do
    let (px, wx) ← scale one nAtoms d x
    return (← mkAppM ``scale_smul #[mkNatLit n, px], scaleW n wx)
  | .div c n x => divCase ``scale_div c n x
  | .invMul c n x => divCase ``scale_inv_mul c n x
  | .mulInv c n x => divCase ``scale_mul_inv c n x
where
  /-- The three division forms: scale the operand by `d / n`. -/
  divCase (lem : Name) (c : Expr) (n : Nat) (x : LinTerm) : TacticM (Expr × Array Nat) := do
    let e := d / n
    let (px, wx) ← scale one nAtoms e x
    let hn ← mkDecideProof (← mkAppM ``Ne #[mkNatLit n, mkNatLit 0])
    let hde ← mkDecideProof (← mkEq (mkNatLit d) (← mkAppM ``HMul.hMul #[mkNatLit e, mkNatLit n]))
    let hc ← castEq n c
    return (← mkAppM lem #[mkNatLit d, mkNatLit e, mkNatLit n, c, hn, hc, hde, px], wx)

/-! ### Exact Fourier–Motzkin elimination -/

/-- A constraint `∑ cᵢ λᵢ ≤ b`. -/
abbrev Row := Array Rat × Rat

/-- Maximal number of constraints kept during elimination. -/
def maxRows : Nat := 4000

/-- Eliminate variable `j`; `none` when the system grows past `maxRows`. -/
def elimVar (j : Nat) (rows : Array Row) : Option (Array Row) := Id.run do
  let mut pos : Array Row := #[]
  let mut neg : Array Row := #[]
  let mut out : Array Row := #[]
  for r in rows do
    let c := r.1[j]!
    if c > 0 then pos := pos.push r
    else if c < 0 then neg := neg.push r
    else out := out.push r
  for p in pos do
    for q in neg do
      let a := -q.1[j]!
      let b := p.1[j]!
      let cs := Array.zipWith (fun u v => a * u + b * v) p.1 q.1
      let row : Row := (cs, a * p.2 + b * q.2)
      if row.1.all (· == 0) then
        if row.2 < 0 then out := out.push row
      else unless out.any (· == row) do out := out.push row
      if out.size > maxRows then return none
  return some out

/-- A solution `λ ≥ 0` of the constraints, each variable at its least value given the later
ones, or the reason for failure. -/
def fmSolve (m : Nat) (rows : Array Row) : Except String (Array Rat) := Id.run do
  let nonneg : Array Row := (Array.range m).map fun i =>
    ((Array.replicate m (0 : Rat)).set! i (-1), 0)
  let mut systems : Array (Array Row) := #[]
  let mut cur := rows ++ nonneg
  for j in [0:m] do
    systems := systems.push cur
    match elimVar j cur with
    | some s => cur := s
    | none => return .error s!"elimination exceeds {maxRows} constraints"
  if cur.any (fun r => r.2 < 0) then return .error "the linear relaxation has no certificate"
  let mut vals := Array.replicate m (0 : Rat)
  for jj in [0:m] do
    let j := m - 1 - jj
    let mut lo : Rat := 0
    for r in systems[j]! do
      let c := r.1[j]!
      if c < 0 then
        let mut s := r.2
        for i in [j+1:m] do s := s - r.1[i]! * vals[i]!
        lo := max lo (s / c)
    vals := vals.set! j lo
  return .ok vals

/-! ### Certificates -/

/-- A fact `l ≤ r` with its proof. -/
structure Fact where
  /-- Left side. -/
  lhs : Expr
  /-- Right side. -/
  rhs : Expr
  /-- A proof of `lhs ≤ rhs`. -/
  pf : Expr

/-- The facts `l ≤ r` (two for `l = r`) over `ℝ≥0∞` given by the proof `p`. -/
def factsOf (p : Expr) : MetaM (Array Fact) := do
  let ty ← whnfR (← instantiateMVars (← inferType p))
  if ty.isAppOfArity ``LE.le 4 then
    if ← withReducible (isDefEq (ty.getArg! 0) ennT) then
      return #[{ lhs := ty.getArg! 2, rhs := ty.getArg! 3, pf := p }]
  if ty.isAppOfArity ``Eq 3 then
    if ← withReducible (isDefEq (ty.getArg! 0) ennT) then
      let l := ty.getArg! 1
      let r := ty.getArg! 2
      return #[{ lhs := l, rhs := r, pf := ← mkAppM ``le_of_eq #[p] },
        { lhs := r, rhs := l, pf := ← mkAppM ``le_of_eq #[← mkEqSymm p] }]
  return #[]

/-- The sum `∑ wₖ * atomₖ` over the nonzero weights, or `0`. -/
def canon (atoms : Array Expr) (w : Array Nat) : MetaM Expr := do
  let mut acc : Option Expr := none
  for k in [0:w.size] do
    if w[k]! == 0 then continue
    let t ← mkAppM ``HMul.hMul #[← numE w[k]!, atoms[k]!]
    acc := some (← match acc with
      | none => pure t
      | some a => mkAppM ``HAdd.hAdd #[a, t])
  match acc with
  | some a => return a
  | none => numE 0

/-- A proof of `lhs = rhs` by `ring1`, after `push_cast` when `ring1` alone fails. -/
def ringEq (lhs rhs : Expr) : TacticM Expr := do
  proveWith (← mkEq lhs rhs) (← `(tactic| first | ring1 | (push_cast; ring1)))

/-- Maximal number of rounds of the firing schedule. -/
def maxRounds : Nat := 64

/-- A firing schedule: from `s`, apply fact `i` `k` times when `k • Lᵢ ≤ s`, until the
multiplicities `mu` are used up; the steps and the final weights, or `none` when no fact can be
applied while multiplicities remain. -/
def schedule (s0 : Array Nat) (mu : Array Nat) (L R : Array (Array Nat)) :
    Option (Array (Nat × Nat) × Array Nat) := Id.run do
  let mut s := s0
  let mut rem := mu
  let mut steps : Array (Nat × Nat) := #[]
  for _ in [0:maxRounds] do
    if rem.all (· == 0) then return some (steps, s)
    let mut progress := false
    for i in [0:rem.size] do
      if rem[i]! == 0 then continue
      let mut k := rem[i]!
      for a in [0:s.size] do
        if L[i]![a]! > 0 then k := min k (s[a]! / L[i]![a]!)
      if k == 0 then continue
      s := Array.zipWith (fun x (lr : Nat × Nat) => x - k * lr.1 + k * lr.2) s
        (Array.zip L[i]! R[i]!)
      rem := rem.set! i (rem[i]! - k)
      steps := steps.push (i, k)
      progress := true
    unless progress do return none
  if rem.all (· == 0) then some (steps, s) else none

/-- Prove the goal `a ≤ b` over `ℝ≥0∞` from the facts. -/
def proveLe (facts : Array Fact) (a b : Expr) : TacticM Expr := do
  let one ← numE 1
  let ((ta, tb, tfs), atoms) ← (do
      let ta ← parse a
      let tb ← parse b
      let tfs ← facts.mapM fun f => do return (← parse f.lhs, ← parse f.rhs)
      return (ta, tb, tfs) : AtomsM _).run #[one]
  let nA := atoms.size
  let dg := Nat.lcm ta.den tb.den
  let (pa, wa) ← scale one nA dg ta
  let (pb, wb) ← scale one nA dg tb
  let mut hyps : Array (Expr × Expr × Expr) := #[]
  let mut L : Array (Array Nat) := #[]
  let mut R : Array (Array Nat) := #[]
  for (f, (tl, tr)) in facts.zip tfs do
    let d := Nat.lcm tl.den tr.den
    let (pl, wl) ← scale one nA d tl
    let (pr, wr) ← scale one nA d tr
    let h ← mkAppM ``scale_hyp #[f.pf, pl, pr]
    hyps := hyps.push (h, ← eqRhs pl, ← eqRhs pr)
    L := L.push wl
    R := R.push wr
  let m := hyps.size
  -- constraints: ∑ λᵢ (Rᵢₖ - Lᵢₖ) ≤ Bₖ - Aₖ for each atom k
  let rows : Array Row := (Array.range nA).map fun k =>
    ((Array.range m).map fun i => (Int.ofNat R[i]![k]! - Int.ofNat L[i]![k]! : Rat),
      (Int.ofNat wb[k]! - Int.ofNat wa[k]! : Rat))
  let lam ← match fmSolve m rows with
    | .ok l => pure l
    | .error msg => throwError "enn_linarith: {msg}"
  let n0 := lam.foldl (fun acc q => Nat.lcm acc q.den) 1
  let mu0 : Array Nat := lam.map fun q => (q * (n0 : Rat)).num.toNat
  let mut found : Option (Nat × Array (Nat × Nat) × Array Nat) := none
  for t in [1, 2, 3, 4, 6, 12] do
    let n := n0 * t
    if let some (steps, s) := schedule (scaleW n wa) (mu0.map (t * ·)) L R then
      found := some (n, steps, s)
      break
  let some (n, steps, sEnd) := found |
    throwError "enn_linarith: the multipliers {lam} have no firing order without cancellation"
  let nb := scaleW n wb
  unless (Array.zip sEnd nb).all (fun (x, y) => x ≤ y) do
    throwError "enn_linarith: internal error: final form not dominated"
  let nE ← natCastE n
  let A' ← eqRhs pa
  let B' ← eqRhs pb
  let mut s := scaleW n wa
  let mut sE ← canon atoms s
  let start ← mkAppM ``HMul.hMul #[nE, A']
  let mut chain ← mkAppM ``le_of_eq #[← ringEq start sE]
  for (i, k) in steps do
    let (h, Le, Re) := hyps[i]!
    let restW := Array.zipWith (fun x y => x - k * y) s L[i]!
    let restE ← canon atoms restW
    let kE ← numE k
    let s' := Array.zipWith (fun x y => x + k * y) restW R[i]!
    let sE' ← canon atoms s'
    let hS ← ringEq sE (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[kE, Le], restE])
    let hT ← ringEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[kE, Re], restE]) sE'
    chain ← mkAppM ``le_trans #[chain, ← mkAppM ``fire_step #[hS, h, hT]]
    s := s'
    sE := sE'
  let target ← mkAppM ``HMul.hMul #[nE, B']
  let uW := Array.zipWith (fun x y => y - x) s nb
  let last ← if uW.all (· == 0) then do mkAppM ``le_of_eq #[← ringEq sE target]
    else do mkAppM ``dominate #[← ringEq target (← mkAppM ``HAdd.hAdd #[sE, ← canon atoms uW])]
  chain ← mkAppM ``le_trans #[chain, last]
  let hd ← mkDecideProof (← mkAppM ``Ne #[mkNatLit dg, mkNatLit 0])
  let hn ← mkDecideProof (← mkAppM ``Ne #[mkNatLit n, mkNatLit 0])
  mkAppM ``of_scaled #[mkNatLit dg, mkNatLit n, hd, hn, pa, pb, chain]

/-- Close the goal `g` (`a ≤ b` or `a = b` over `ℝ≥0∞`) from the facts. -/
def ennLinarithCore (g : MVarId) (facts : Array Fact) : TacticM Unit := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let pf ← if ty.isAppOfArity ``LE.le 4 && (← withReducible (isDefEq (ty.getArg! 0) ennT)) then
      proveLe facts (ty.getArg! 2) (ty.getArg! 3)
    else if ty.isAppOfArity ``Eq 3 && (← withReducible (isDefEq (ty.getArg! 0) ennT)) then do
      let p ← proveLe facts (ty.getArg! 1) (ty.getArg! 2)
      let q ← proveLe facts (ty.getArg! 2) (ty.getArg! 1)
      mkAppM ``le_antisymm #[p, q]
    else throwError "enn_linarith: the goal is not `_ ≤ _` or `_ = _` over `ℝ≥0∞`:{indentExpr ty}"
  unless ← isDefEq (← inferType pf) (← g.getType) do
    throwError "enn_linarith: internal error: proof type mismatch"
  g.assign pf

end CatCrypt.Tactics.EnnLinarith

end

/-- `enn_linarith`, linear arithmetic (`linarith`) over `ℝ≥0∞` (`ENNReal`), proves a goal `a ≤ b`
or `a = b` over `ℝ≥0∞` from the hypotheses `l ≤ r` and
`l = r` over `ℝ≥0∞` of the local context and from the listed terms (`enn_linarith [t₁, …, tₙ]`).

Each side is read as a linear form: `+`, numerals, `n * x`, `x * n`, `n • x` (`n : ℕ`), `x / n`,
`n⁻¹ * x` and `x * n⁻¹` for a numeral `n` (`n ≠ 0` for the last three); every other term,
`a - b`, `⊤` and `x / 0` among them, is an atom, and atoms are compared up to reducible
definitional equality. A numeral `c` is read as `c * 1`.

The certificate is found in three steps. Each fact and the goal is multiplied by the least
common multiple of its denominators, so that all coefficients are natural numbers. Exact
Fourier–Motzkin elimination finds rational multipliers `λᵢ ≥ 0` with
`A + ∑ λᵢ (Rᵢ - Lᵢ) ≤ B` coefficientwise, where `A, B, Lᵢ, Rᵢ` are the coefficient vectors of
the goal and the facts. The multipliers are scaled to natural numbers `μᵢ` and scheduled: from
`N * A`, the fact `i` is applied `k` times when the current form contains `k * Lᵢ`
coefficientwise, replacing it by `k * Rᵢ`, until every `μᵢ` is used; the final form is then
dominated by `N * B` coefficientwise.

The proof uses only ring identities (`ring1`), monotonicity of `+` and `*`, and cancellation
of the nonzero natural-number factors `N` and the denominators (`le_of_natCast_mul_le`). These
hold in `ℝ≥0∞` whatever the values of the atoms, `⊤` included, so no finiteness hypotheses are
needed. A certificate that needs cancellation of a summand (`a + c ≤ b + c ⊢ a ≤ b`, false at
`c = ⊤`) has no firing order, and the tactic fails on it. Since the multipliers come from a
relaxation over the nonnegative reals, a valid goal can fail when the chosen multipliers have
no firing order (for instance when they use a cycle of facts). It extends `sum_atoms_le` to
rational coefficients and hypotheses between sums, and replaces calc chains over ε-shares and
hop bounds. -/
syntax (name := ennLinarithStx) "enn_linarith" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
/-- The elaborator of `enn_linarith`. -/
@[tactic ennLinarithStx] public meta def evalEnnLinarith : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let mut facts : Array CatCrypt.Tactics.EnnLinarith.Fact := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    facts := facts ++ (← CatCrypt.Tactics.EnnLinarith.factsOf d.toExpr)
  if !stx[1].isNone then
    for t in stx[1][1].getSepArgs do
      let p ← elabTerm t none
      facts := facts ++ (← CatCrypt.Tactics.EnnLinarith.factsOf (← instantiateMVars p))
  CatCrypt.Tactics.EnnLinarith.ennLinarithCore g facts
  replaceMainGoal []

/-! ## Examples -/

section Examples

open scoped ENNReal

example (ε : ℝ≥0∞) : ε / 2 + ε / 2 ≤ ε := by enn_linarith

example (a b c d : ℝ≥0∞) (h : a ≤ b + c) (h' : b ≤ 2 * d) : a ≤ 2 * d + c := by enn_linarith

/-- A hybrid argument: five hop bounds and a triangle bound against a sum bound. -/
example (adv d₁ d₂ d₃ d₄ d₅ ε₁ ε₂ ε₃ ε₄ ε₅ E : ℝ≥0∞)
    (htri : adv ≤ d₁ + d₂ + d₃ + d₄ + d₅) (h₁ : d₁ ≤ ε₁) (h₂ : d₂ ≤ ε₂) (h₃ : d₃ ≤ ε₃)
    (h₄ : d₄ ≤ ε₄) (h₅ : d₅ ≤ ε₅) (hE : ε₁ + ε₂ + ε₃ + ε₄ + ε₅ ≤ E) : adv ≤ E := by
  enn_linarith

/-- A chain of five hops between games, each at most `ε / 5`. -/
example (g₀ g₁ g₂ g₃ g₄ g₅ ε : ℝ≥0∞) (h₁ : g₀ ≤ g₁ + ε / 5) (h₂ : g₁ ≤ g₂ + ε / 5)
    (h₃ : g₂ ≤ g₃ + ε / 5) (h₄ : g₃ ≤ g₄ + ε / 5) (h₅ : g₄ ≤ g₅ + ε / 5) : g₀ ≤ g₅ + ε := by
  enn_linarith

/-- `⊤` is an atom; no finiteness hypothesis is needed. -/
example (a b : ℝ≥0∞) (h : a ≤ ⊤ + b) : a ≤ b + ⊤ := by enn_linarith

example (a : ℝ≥0∞) : a ≤ a + ⊤ := by enn_linarith

/-- An equality goal. -/
example (a b : ℝ≥0∞) (h : a = 2 * b) : a / 2 + b = 2 * b := by enn_linarith

example (x y : ℝ≥0∞) : 3 * (x / 3) + y * 2 = x + y + y := by enn_linarith

example (x : ℝ≥0∞) : 2⁻¹ * x + x * 2⁻¹ = x := by enn_linarith

example (x : ℝ≥0∞) : 3 • x = x + 2 * x := by enn_linarith

example (x ε : ℝ≥0∞) (h : x ≤ ε / 3) : 3 * x ≤ ε := by enn_linarith

example (x ε : ℝ≥0∞) (h : 2 * x ≤ ε) : x ≤ ε / 2 := by enn_linarith

example (p q : ℝ≥0∞) (h : p ≤ 1 / 4) (h' : q ≤ 1 / 4) : p + q ≤ 1 / 2 := by enn_linarith

example (a b ε δ : ℝ≥0∞) (h : a ≤ b + ε) : a + δ ≤ δ + b + ε := by enn_linarith

/-- Unrelated hypotheses, equalities among them, in the context. -/
example (a b c d e f g u v w ε : ℝ≥0∞) (_h₁ : u = 2 * v) (_h₂ : v ≤ w + ⊤) (_h₃ : f + g ≤ e)
    (_h₄ : e = d / 3) (_h₅ : g ≤ u) (_h₆ : w ≤ c + c) (_h₇ : d ≤ ε) (_h₈ : c = b)
    (h₉ : a ≤ b + ε / 2) (h₁₀ : b ≤ ε / 4) : a ≤ ε := by
  enn_linarith

/-- Listed terms in place of local hypotheses. -/
example (a b : ℝ≥0∞) (f : ℝ≥0∞ → ℝ≥0∞) (hf : ∀ x, f x ≤ x / 2) :
    f a + f b ≤ (a + b) / 2 := by
  enn_linarith [hf a, hf b]

/-! Goals from proofs in the library that use a `calc` chain or a hand-built term. -/

/-- Regrouping the bounds of a vertical composition of graded compiler maps. -/
example (bP ε₁ ε₂ bQ bR : ℝ≥0∞) :
    bP + (ε₁ + ε₂) + bR ≤ (bP + ε₁ + bQ) + (bQ + ε₂ + bR) := by
  enn_linarith

/-- Doubling a probability. -/
example (p : ℝ≥0∞) : p + p = 2 * p := by enn_linarith

/-- Reassociating a sum of powers of `2⁻¹`. -/
example : (2 : ℝ≥0∞)⁻¹ ^ 67 + 2⁻¹ ^ 67 + 2⁻¹ ^ 67 ≤
    2⁻¹ ^ 67 + 2⁻¹ ^ 67 + (2⁻¹ ^ 67 + 2⁻¹ ^ 67) := by
  enn_linarith

/-- The bullet goal of `absDiff_test_le_of_sub`
(`CatCryptCore/Quantum/QRHoareTwoRegister.lean`), with `h` the trace
bound `φ.le_trace`. -/
example (m x₁ x₂ t₁ t₂ : ℝ≥0∞) (h : x₁ ≤ t₁) : m + x₁ ≤ m + x₂ + (t₁ + t₂) := by
  enn_linarith

/-! False goals and a goal that needs cancellation are refused. -/

/-- `a + b ≤ b` does not give `a ≤ 0`: at `b = ⊤` any `a` satisfies it. -/
example (a b : ℝ≥0∞) (_h : a + b ≤ b) : True := by
  fail_if_success have : a ≤ 0 := by enn_linarith
  trivial

example (a b : ℝ≥0∞) (_h : a ≤ b) : True := by
  fail_if_success have : b ≤ a := by enn_linarith
  trivial

example (_a : ℝ≥0∞) : True := by
  fail_if_success have : 2 * _a ≤ _a := by enn_linarith
  trivial

example (_ε : ℝ≥0∞) : True := by
  fail_if_success have : _ε / 2 + _ε / 2 ≤ _ε / 3 := by enn_linarith
  trivial

end Examples

/-! ## Arms of `catcrypt_auto`

`enn_linarith` runs after `sum_atoms_le` at the goals of the three shapes that carry an inequality
between sums over `ℝ≥0∞`; it fails at once on a goal of another type. -/

catcrypt_auto_arm "distance inequality" order 21 := "enn_linarith"
catcrypt_auto_arm "monotonicity inequality" order 41 le_only := "enn_linarith"
catcrypt_auto_arm "other" order 11 le_only := "enn_linarith"

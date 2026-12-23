/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Logic.Function.Basic
import CatCryptCore.Tactics.AutoBase

/-!
# Half-gates garbling with free XOR

The garbling scheme of Zahur, Rosulek and Evans (EUROCRYPT 2015): wire labels carry a global
offset `R` with `lsb R = true` (free XOR, Kolesnikov–Schneider), so the label of value `1` on a
wire is the label of value `0` XOR `R`; an XOR gate costs no ciphertext, and an AND gate costs two
ciphertexts, the garbler half `tg` and the evaluator half `te`.

The functions take the label operations as explicit binders (`xor`, `lsb`, `zero`, the hash
`H`, a fixed-key cipher call with a tweak), the form the reifier `reifyImp%` reads; the per-gate
functions `garbleAnd` and `evalAnd` are in its fragment. A circuit has `m` wires, `g` gates and
`o` outputs; garbling, evaluation and the plain semantics are counted folds `foldN` over the
gate indices, with the wire labels a function `Fin m → W` updated at the output wire of each gate.

At label operations satisfying `XorLaws` and an offset with `lsb R = true`, evaluating the
garbled circuit on the active input labels gives, at every wire, the zero label of the garbler
XOR `R` if the wire carries `1` (`evalRun_garbleRun`), and the decoding of the output labels is
the plain output of the circuit (`decode_evalRun_garbleRun`).

The example circuit is the comparator of Kolesnikov, Sadeghi and Schneider (CANS 2009), one AND
gate per bit: its plain output on the words `a b : BitVec w` is `a < b` (`cmp_plainRun`).

## Main definitions

* `XorLaws` — the laws of the label operations
* `garbleAnd`, `evalAnd` — the half-gates AND gate: garbling and evaluation
* `Gate`, `Circ` — Boolean circuits of XOR and AND gates over `m` wires
* `garbleRun`, `evalRun`, `plainRun` — garbling, evaluation and plain semantics
* `encode`, `decodeBits`, `decode` — input encoding and output decoding
* `cmpCirc`, `cmpInput` — the comparator circuit and its input wires

## Main results

* `evalAnd_garbleAnd` — correctness of the half-gates AND gate
* `evalRun_garbleRun` — the evaluated labels are the labels of the plain wire values
* `decode_evalRun_garbleRun` — the decoded output is the plain output
* `cmp_plainRun` — the comparator computes `a < b`

## References

* [Zahur, Rosulek, Evans, *Two Halves Make a Whole*, EUROCRYPT 2015]
* [Kolesnikov, Schneider, *Improved Garbled Circuit: Free XOR Gates and Applications*,
  ICALP 2008]
* [Kolesnikov, Sadeghi, Schneider, *Improved Garbled Circuit Building Blocks and Applications
  to Auctions and Computing Minima*, CANS 2009]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GarbledCircuits.HalfGates

/-! ## Label operations -/

section Labels

variable {W : Type}

/-- The laws of the label operations: `xor` is associative and commutative with unit `zero`
and every label its own inverse, and `lsb` is a homomorphism to `Bool` with `xor` that maps
`zero` to `false` and `one` to `true`. -/
structure XorLaws (xor : W → W → W) (zero one : W) (lsb : W → Bool) : Prop where
  /-- `xor` is associative. -/
  xor_assoc : ∀ x y z, xor (xor x y) z = xor x (xor y z)
  /-- `xor` is commutative. -/
  xor_comm : ∀ x y, xor x y = xor y x
  /-- `zero` is a left unit. -/
  zero_xor : ∀ x, xor zero x = x
  /-- Every label is its own inverse. -/
  xor_self : ∀ x, xor x x = zero
  /-- `lsb` maps `xor` to Boolean XOR. -/
  lsb_xor : ∀ x y, lsb (xor x y) = (lsb x ^^ lsb y)
  /-- `lsb zero = false`. -/
  lsb_zero : lsb zero = false
  /-- `lsb one = true`. -/
  lsb_one : lsb one = true

namespace XorLaws

variable {xor : W → W → W} {zero one : W} {lsb : W → Bool}

/-- `zero` is a right unit. -/
theorem xor_zero (h : XorLaws xor zero one lsb) (x : W) : xor x zero = x := by
  rw [h.xor_comm, h.zero_xor]

/-- Left commutativity of `xor`. -/
theorem xor_left_comm (h : XorLaws xor zero one lsb) (x y z : W) :
    xor x (xor y z) = xor y (xor x z) := by
  rw [← h.xor_assoc, h.xor_comm x y, h.xor_assoc]

/-- Cancellation of a label against itself on the left. -/
theorem xor_self_left (h : XorLaws xor zero one lsb) (x y : W) : xor x (xor x y) = y := by
  rw [← h.xor_assoc, h.xor_self, h.zero_xor]

end XorLaws

/-- The label `x` if `s`, and `zero` otherwise. -/
def sel (zero : W) (s : Bool) (x : W) : W :=
  if s then x else zero

/-! ## The half-gates AND gate -/

variable {T : Type}

/-- The garbling of an AND gate with input zero labels `a0`, `b0`, offset `R` and tweaks `j0`,
`j1`: the output zero label, the garbler half `tg` and the evaluator half `te`. -/
def garbleAnd (xor : W → W → W) (lsb : W → Bool) (H : W → T → W) (zero : W)
    (R a0 b0 : W) (j0 j1 : T) : W × W × W :=
  let pa := lsb a0
  let pb := lsb b0
  let ha0 := H a0 j0
  let ha1 := H (xor a0 R) j0
  let hb0 := H b0 j1
  let hb1 := H (xor b0 R) j1
  let tg := xor (xor ha0 ha1) (if pb then R else zero)
  let wg := xor ha0 (if pa then tg else zero)
  let te := xor (xor hb0 hb1) a0
  let we := xor hb0 (if pb then xor te a0 else zero)
  (xor wg we, tg, te)

/-- The evaluation of an AND gate on the active input labels `a`, `b` with the halves `tg`,
`te` and tweaks `j0`, `j1`. -/
def evalAnd (xor : W → W → W) (lsb : W → Bool) (H : W → T → W) (zero : W)
    (a b tg te : W) (j0 j1 : T) : W :=
  let wg := xor (H a j0) (if lsb a then tg else zero)
  let we := xor (H b j1) (if lsb b then xor te a else zero)
  xor wg we

/-- **Correctness of the half-gates AND gate**: on the active labels of the values `x`, `y`,
the evaluation returns the output zero label XOR `R` if `x && y`. -/
theorem evalAnd_garbleAnd {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (H : W → T → W) {R : W} (hR : lsb R = true)
    (a0 b0 : W) (x y : Bool) (j0 j1 : T) :
    evalAnd xor lsb H zero (xor a0 (sel zero x R)) (xor b0 (sel zero y R))
        (garbleAnd xor lsb H zero R a0 b0 j0 j1).2.1
        (garbleAnd xor lsb H zero R a0 b0 j0 j1).2.2 j0 j1 =
      xor (garbleAnd xor lsb H zero R a0 b0 j0 j1).1 (sel zero (x && y) R) := by
  cases x <;> cases y <;> cases ha : lsb a0 <;> cases hb : lsb b0 <;>
    simp only [garbleAnd, evalAnd, sel, hL.lsb_xor, ha, hb, hR, hL.xor_zero,
      hL.xor_assoc, hL.xor_self, hL.xor_self_left, Bool.and_false, Bool.and_true,
      Bool.xor_true, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;>
    simp only [hL.xor_comm, hL.xor_left_comm, hL.xor_assoc, hL.xor_self, hL.xor_self_left,
      hL.zero_xor]

/-- The least significant bit of the active label of `x` on a wire with zero label `L`. -/
theorem lsb_xor_sel {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) {R : W} (hR : lsb R = true) (L : W) (x : Bool) :
    lsb (xor L (sel zero x R)) = (lsb L ^^ x) := by
  cases x <;> simp only [sel, hL.lsb_xor, hR, hL.lsb_zero, Bool.xor_false, Bool.xor_true,
    Bool.false_eq_true, ↓reduceIte]

/-- The active labels of `x` and `y` XOR to the active label of `x ^^ y` over the XOR of the
zero labels. -/
theorem xor_sel_xor {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (R a0 b0 : W) (x y : Bool) :
    xor (xor a0 (sel zero x R)) (xor b0 (sel zero y R)) =
      xor (xor a0 b0) (sel zero (x ^^ y) R) := by
  cases x <;> cases y <;>
    simp only [sel, Bool.false_eq_true, ↓reduceIte, Bool.xor_false,
      Bool.xor_true, Bool.not_true, Bool.not_false, hL.xor_zero] <;>
    simp only [hL.xor_comm, hL.xor_left_comm, hL.xor_self_left]

end Labels

/-! ## Circuits -/

/-- An XOR gate (`isAnd = false`) or AND gate (`isAnd = true`) over `m` wires, with input wires
`inA`, `inB` and output wire `out`. -/
structure Gate (m : Nat) where
  /-- The gate is an AND gate. -/
  isAnd : Bool
  /-- The first input wire. -/
  inA : Fin m
  /-- The second input wire. -/
  inB : Fin m
  /-- The output wire. -/
  out : Fin m

/-- A Boolean circuit over `m` wires with `g` gates, run in index order, and `o` output
wires. -/
structure Circ (m g o : Nat) where
  /-- The gates. -/
  gates : Fin g → Gate m
  /-- The output wires. -/
  outs : Fin o → Fin m

/-- The counted fold: `f (k - 1) (⋯ (f 0 s))`. -/
def foldN {β : Type} (f : Nat → β → β) : Nat → β → β
  | 0, s => s
  | k + 1, s => f k (foldN f k s)

section Run

variable {W : Type} {m g o : Nat}

/-- The garbling step of gate `k`: the zero label of its output wire, and for an AND gate its
two halves in the table at `k`, with tweaks `2k`, `2k + 1`. -/
def garbleStep (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero R : W)
    (C : Circ m g o) (k : Nat) (st : (Fin m → W) × (Fin g → W × W)) :
    (Fin m → W) × (Fin g → W × W) :=
  if hk : k < g then
    let gt := C.gates ⟨k, hk⟩
    if gt.isAnd then
      let r := garbleAnd xor lsb H zero R (st.1 gt.inA) (st.1 gt.inB) (2 * k) (2 * k + 1)
      (Function.update st.1 gt.out r.1, Function.update st.2 ⟨k, hk⟩ r.2)
    else (Function.update st.1 gt.out (xor (st.1 gt.inA) (st.1 gt.inB)), st.2)
  else st

/-- The garbling of `C` from the zero labels `L0`: the zero labels of all wires and the
table of AND-gate halves. -/
def garbleRun (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero R : W)
    (C : Circ m g o) (L0 : Fin m → W) : (Fin m → W) × (Fin g → W × W) :=
  foldN (garbleStep xor lsb H zero R C) g (L0, fun _ => (zero, zero))

/-- The evaluation step of gate `k` on the active labels `E` with the table `tab`. -/
def evalStep (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (tab : Fin g → W × W) (k : Nat) (E : Fin m → W) : Fin m → W :=
  if hk : k < g then
    let gt := C.gates ⟨k, hk⟩
    if gt.isAnd then
      Function.update E gt.out
        (evalAnd xor lsb H zero (E gt.inA) (E gt.inB) (tab ⟨k, hk⟩).1 (tab ⟨k, hk⟩).2
          (2 * k) (2 * k + 1))
    else Function.update E gt.out (xor (E gt.inA) (E gt.inB))
  else E

/-- The evaluation of the garbled circuit with table `tab` on the active labels `E0`. -/
def evalRun (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero : W)
    (C : Circ m g o) (tab : Fin g → W × W) (E0 : Fin m → W) : Fin m → W :=
  foldN (evalStep xor lsb H zero C tab) g E0

/-- The plain step of gate `k`. -/
def plainStep (C : Circ m g o) (k : Nat) (v : Fin m → Bool) : Fin m → Bool :=
  if hk : k < g then
    let gt := C.gates ⟨k, hk⟩
    Function.update v gt.out (if gt.isAnd then v gt.inA && v gt.inB else v gt.inA ^^ v gt.inB)
  else v

/-- The plain semantics of `C` from the wire values `v0`. -/
def plainRun (C : Circ m g o) (v0 : Fin m → Bool) : Fin m → Bool :=
  foldN (plainStep C) g v0

/-- The active labels of the wire values `v0` over the zero labels `L0`. -/
def encode (xor : W → W → W) (zero R : W) (L0 : Fin m → W) (v0 : Fin m → Bool) : Fin m → W :=
  fun w => xor (L0 w) (sel zero (v0 w) R)

/-- The decoding bits: the least significant bits of the zero labels of the output wires. -/
def decodeBits (lsb : W → Bool) (C : Circ m g o) (L : Fin m → W) : Fin o → Bool :=
  fun i => lsb (L (C.outs i))

/-- The decoding of the active labels `E` with the decoding bits `d`. -/
def decode (lsb : W → Bool) (C : Circ m g o) (d : Fin o → Bool) (E : Fin m → W) :
    Fin o → Bool :=
  fun i => lsb (E (C.outs i)) ^^ d i

/-- The garbling step of gate `k` leaves the table entry of every other gate. -/
theorem garbleStep_snd_of_ne (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W)
    (zero R : W) (C : Circ m g o) (k : Nat) (st : (Fin m → W) × (Fin g → W × W)) (j : Fin g)
    (h : j.val ≠ k) : (garbleStep xor lsb H zero R C k st).2 j = st.2 j := by
  unfold garbleStep
  by_cases hk : k < g
  · cases ha : (C.gates ⟨k, hk⟩).isAnd
    · simp only [hk, ha, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · simp only [hk, ha, ↓reduceDIte, ↓reduceIte]
      exact Function.update_of_ne (fun e => h (congrArg Fin.val e)) _ _
  · simp only [hk, ↓reduceDIte]

/-- The table entry of gate `j` is fixed once gate `j` is garbled. -/
theorem garble_tab_stable (xor : W → W → W) (lsb : W → Bool) (H : W → Nat → W) (zero R : W)
    (C : Circ m g o) (s0 : (Fin m → W) × (Fin g → W × W)) (j : Fin g) :
    ∀ k, j.val < k →
      (foldN (garbleStep xor lsb H zero R C) k s0).2 j =
        (foldN (garbleStep xor lsb H zero R C) (j.val + 1) s0).2 j := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · rw [← ih h, foldN, garbleStep_snd_of_ne xor lsb H zero R C k _ j (by omega)]
    · subst h; rfl

/-- The evaluation of the first `k` gates on the active labels of `v0` gives the active labels,
over the zero labels after `k` garbling steps, of the wire values after `k` plain steps. -/
theorem evalStep_garbleStep_foldN {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (H : W → Nat → W) {R : W} (hR : lsb R = true)
    (C : Circ m g o) (L0 : Fin m → W) (v0 : Fin m → Bool) (k : Nat) :
    foldN (evalStep xor lsb H zero C (garbleRun xor lsb H zero R C L0).2) k
        (encode xor zero R L0 v0) =
      encode xor zero R (foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero))).1
        (foldN (plainStep C) k v0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have htab : ∀ hk : k < g, (garbleRun xor lsb H zero R C L0).2 ⟨k, hk⟩ =
        (garbleStep xor lsb H zero R C k
          (foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero)))).2 ⟨k, hk⟩ :=
      fun hk => garble_tab_stable xor lsb H zero R C _ ⟨k, hk⟩ g hk
    rw [foldN, foldN, foldN, ih]
    generalize foldN (garbleStep xor lsb H zero R C) k (L0, fun _ => (zero, zero)) = G at htab
    generalize foldN (plainStep C) k v0 = P
    by_cases hk : k < g
    · have htk := htab hk
      unfold evalStep plainStep
      cases ha : (C.gates ⟨k, hk⟩).isAnd
      · unfold garbleStep
        simp only [hk, ha, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        funext w
        by_cases hw : w = (C.gates ⟨k, hk⟩).out
        · subst hw
          simp only [encode, Function.update_self]
          exact xor_sel_xor hL R _ _ _ _
        · simp only [encode, Function.update_of_ne hw]
      · simp only [hk, ha, ↓reduceDIte, ↓reduceIte]
        rw [htk]
        unfold garbleStep
        simp only [hk, ha, ↓reduceDIte, ↓reduceIte, Function.update_self]
        funext w
        by_cases hw : w = (C.gates ⟨k, hk⟩).out
        · subst hw
          simp only [encode, Function.update_self]
          exact evalAnd_garbleAnd hL H hR _ _ _ _ _ _
        · simp only [encode, Function.update_of_ne hw]
    · unfold evalStep plainStep garbleStep
      simp only [hk, ↓reduceDIte]

/-- **Correctness of half-gates garbling**: evaluating the garbled circuit on the active input
labels gives, at every wire, the active label of the plain wire value over the garbler's zero
label. -/
theorem evalRun_garbleRun {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (H : W → Nat → W) {R : W} (hR : lsb R = true)
    (C : Circ m g o) (L0 : Fin m → W) (v0 : Fin m → Bool) :
    evalRun xor lsb H zero C (garbleRun xor lsb H zero R C L0).2 (encode xor zero R L0 v0) =
      encode xor zero R (garbleRun xor lsb H zero R C L0).1 (plainRun C v0) :=
  evalStep_garbleStep_foldN hL H hR C L0 v0 g

/-- **Decoding correctness**: the decoding of the evaluated output labels is the plain output
of the circuit. -/
theorem decode_evalRun_garbleRun {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (H : W → Nat → W) {R : W} (hR : lsb R = true)
    (C : Circ m g o) (L0 : Fin m → W) (v0 : Fin m → Bool) :
    decode lsb C (decodeBits lsb C (garbleRun xor lsb H zero R C L0).1)
        (evalRun xor lsb H zero C (garbleRun xor lsb H zero R C L0).2
          (encode xor zero R L0 v0)) =
      fun i => plainRun C v0 (C.outs i) := by
  rw [evalRun_garbleRun hL H hR]
  funext i
  simp only [decode, decodeBits, encode, lsb_xor_sel hL hR]
  cases lsb ((garbleRun xor lsb H zero R C L0).1 (C.outs i)) <;>
    cases plainRun C v0 (C.outs i) <;> rfl

end Run

/-! ## The comparator -/

section Comparator

variable (w : Nat)

/-- Gate `k = 4 i + r` of the comparator on `w`-bit words, over the wires `a_i = i`,
`b_i = w + i`, the carry `c_i = 2 w + 4 i` and the outputs `2 w + k + 1`: `t₁ = b_i ⊕ c_i`
(`r = 0`), `t₂ = a_i ⊕ c_i` (`r = 1`), `t₃ = t₁ ∧ t₂` (`r = 2`) and `c_{i+1} = b_i ⊕ t₃`
(`r = 3`). -/
def cmpGate (k : Fin (4 * w)) : Gate (6 * w + 1) where
  isAnd := k.val % 4 == 2
  inA := ⟨if k.val % 4 = 1 then k.val / 4
      else if k.val % 4 = 2 then 2 * w + 4 * (k.val / 4) + 1 else w + k.val / 4, by
    have := k.isLt; split <;> (try split) <;> omega⟩
  inB := ⟨if k.val % 4 < 2 then 2 * w + 4 * (k.val / 4)
      else if k.val % 4 = 2 then 2 * w + 4 * (k.val / 4) + 2 else 2 * w + 4 * (k.val / 4) + 3,
    by have := k.isLt; split <;> (try split) <;> omega⟩
  out := ⟨2 * w + k.val + 1, by have := k.isLt; omega⟩

/-- The comparator of Kolesnikov, Sadeghi and Schneider on `w`-bit words: `4 w` gates, one AND
gate per bit, with output the last carry `c_w = 6 w`. -/
def cmpCirc : Circ (6 * w + 1) (4 * w) 1 where
  gates := cmpGate w
  outs := fun _ => ⟨6 * w, by omega⟩

/-- The input wire values of the comparator: the bits of `a` on wires `0 … w-1`, the bits of
`b` on wires `w … 2w-1`, and `false` elsewhere (the carry `c_0` on wire `2 w`). -/
def cmpInput (a b : BitVec w) : Fin (6 * w + 1) → Bool :=
  fun u => if u.val < w then a.getLsbD u.val
    else if u.val < 2 * w then b.getLsbD (u.val - w) else false

/-- The comparison of the low `i + 1` bits from the comparison of the low `i` bits and bit
`i`. -/
theorem mod_two_pow_succ_lt (x y i : Nat) :
    decide (x % 2 ^ (i + 1) < y % 2 ^ (i + 1)) =
      (y.testBit i ^^ ((y.testBit i ^^ decide (x % 2 ^ i < y % 2 ^ i)) &&
        (x.testBit i ^^ decide (x % 2 ^ i < y % 2 ^ i)))) := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  have hx := Nat.mod_lt x (Nat.two_pow_pos i)
  have hy := Nat.mod_lt y (Nat.two_pow_pos i)
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h2 | h2 <;> simp only [h1, h2] <;>
    by_cases hc : x % 2 ^ i < y % 2 ^ i <;> simp [hc] <;> omega

/-- The plain step of comparator gate `k` at wire `u`. -/
theorem plainStep_cmp_apply (k : Nat) (hk : k < 4 * w) (V : Fin (6 * w + 1) → Bool)
    (u : Fin (6 * w + 1)) :
    plainStep (cmpCirc w) k V u =
      if u.val = 2 * w + k + 1 then
        (if (cmpGate w ⟨k, hk⟩).isAnd then V (cmpGate w ⟨k, hk⟩).inA && V (cmpGate w ⟨k, hk⟩).inB
          else V (cmpGate w ⟨k, hk⟩).inA ^^ V (cmpGate w ⟨k, hk⟩).inB)
      else V u := by
  unfold plainStep
  simp only [cmpCirc, hk, ↓reduceDIte, Function.update_apply, Fin.ext_iff, cmpGate]

/-- After the first `4 i` gates of the comparator the input wires hold the input, and the
carry wire `2 w + 4 i` holds the comparison of the low `i` bits. -/
theorem cmp_foldN (a b : BitVec w) (i : Nat) (hi : i ≤ w) :
    (∀ u : Fin (6 * w + 1), u.val < 2 * w →
      foldN (plainStep (cmpCirc w)) (4 * i) (cmpInput w a b) u = cmpInput w a b u) ∧
    (∀ u : Fin (6 * w + 1), u.val = 2 * w + 4 * i →
      foldN (plainStep (cmpCirc w)) (4 * i) (cmpInput w a b) u =
        decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i)) := by
  induction i with
  | zero =>
    refine ⟨fun u _ => rfl, fun u hu => ?_⟩
    simp only [foldN, cmpInput, Nat.pow_zero, Nat.mod_one, Nat.lt_irrefl, decide_false]
    grind
  | succ i ih =>
    obtain ⟨hin, hc⟩ := ih (by omega)
    rw [show 4 * (i + 1) = 4 * i + 3 + 1 by omega, foldN,
      show 4 * i + 3 = 4 * i + 2 + 1 by omega, foldN,
      show 4 * i + 2 = 4 * i + 1 + 1 by omega, foldN, foldN]
    generalize foldN (plainStep (cmpCirc w)) (4 * i) (cmpInput w a b) = V at hin hc
    have h0 : 4 * i < 4 * w := by omega
    have h1 : 4 * i + 1 < 4 * w := by omega
    have h2 : 4 * i + 1 + 1 < 4 * w := by omega
    have h3 : 4 * i + 1 + 1 + 1 < 4 * w := by omega
    have d0 : 4 * i / 4 = i := by omega
    have d1 : (4 * i + 1) / 4 = i := by omega
    have d2 : (4 * i + 1 + 1) / 4 = i := by omega
    have d3 : (4 * i + 1 + 1 + 1) / 4 = i := by omega
    have m0 : 4 * i % 4 = 0 := by omega
    have m1 : (4 * i + 1) % 4 = 1 := by omega
    have m2 : (4 * i + 1 + 1) % 4 = 2 := by omega
    have m3 : (4 * i + 1 + 1 + 1) % 4 = 3 := by omega
    have ra : ∀ h, V ⟨i, h⟩ = a.getLsbD i := fun h => by
      rw [hin _ (by simp only; omega)]; simp only [cmpInput]; grind
    have rb : ∀ h, V ⟨w + i, h⟩ = b.getLsbD i := fun h => by
      rw [hin _ (by simp only; omega)]; simp only [cmpInput]; grind
    have rc : ∀ h, V ⟨2 * w + 4 * i, h⟩ = decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i) :=
      fun h => hc _ rfl
    have s1 : ∀ u, plainStep (cmpCirc w) (4 * i) V u =
        if u.val = 2 * w + 4 * i + 1 then
          (b.getLsbD i ^^ decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i)) else V u := by
      intro u
      rw [plainStep_cmp_apply w _ h0]
      simp only [cmpGate, d0, m0, Nat.reduceEqDiff, ↓reduceIte, Nat.zero_lt_two,
        Bool.false_eq_true, Nat.reduceBEq, rb, rc]
    have n1 : ¬ i = 2 * w + 4 * i + 1 := by omega
    have n2 : ¬ w + i = 2 * w + 4 * i + 1 := by omega
    have n3 : ¬ w + i = 2 * w + 4 * i + 2 := by omega
    have n4 : ¬ w + i = 2 * w + 4 * i + 3 := by omega
    have n5 : ¬ 2 * w + 4 * i = 2 * w + 4 * i + 1 := by omega
    have n8 : ¬ 2 * w + 4 * i + 1 = 2 * w + 4 * i + 2 := by omega
    have n9 : ¬ (3 : Nat) < 2 := by decide
    have o1 : 2 * w + (4 * i + 1) + 1 = 2 * w + 4 * i + 2 := by omega
    have o2 : 2 * w + (4 * i + 1 + 1) + 1 = 2 * w + 4 * i + 3 := by omega
    have o3 : 2 * w + (4 * i + 1 + 1 + 1) + 1 = 2 * w + 4 * i + 4 := by omega
    have s2 : ∀ u, plainStep (cmpCirc w) (4 * i + 1) (plainStep (cmpCirc w) (4 * i) V) u =
        if u.val = 2 * w + 4 * i + 2 then
          (a.getLsbD i ^^ decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i))
        else plainStep (cmpCirc w) (4 * i) V u := by
      intro u
      rw [plainStep_cmp_apply w _ h1]
      simp only [cmpGate, d1, m1, o1, s1, n1, n5, ↓reduceIte, Nat.one_lt_two,
        Bool.false_eq_true, Nat.reduceBEq, ra, rc]
    have s3 : ∀ u, plainStep (cmpCirc w) (4 * i + 1 + 1)
        (plainStep (cmpCirc w) (4 * i + 1) (plainStep (cmpCirc w) (4 * i) V)) u =
        if u.val = 2 * w + 4 * i + 3 then
          ((b.getLsbD i ^^ decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i)) &&
            (a.getLsbD i ^^ decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i)))
        else plainStep (cmpCirc w) (4 * i + 1) (plainStep (cmpCirc w) (4 * i) V) u := by
      intro u
      rw [plainStep_cmp_apply w _ h2]
      simp only [cmpGate, d2, m2, o2, s2, s1, n8, Nat.reduceEqDiff, ↓reduceIte, Nat.lt_irrefl,
        Nat.reduceBEq]
    have s4 : ∀ u, plainStep (cmpCirc w) (4 * i + 1 + 1 + 1) (plainStep (cmpCirc w)
        (4 * i + 1 + 1) (plainStep (cmpCirc w) (4 * i + 1) (plainStep (cmpCirc w) (4 * i) V))) u =
        if u.val = 2 * w + 4 * i + 4 then
          (b.getLsbD i ^^ ((b.getLsbD i ^^ decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i)) &&
            (a.getLsbD i ^^ decide (a.toNat % 2 ^ i < b.toNat % 2 ^ i))))
        else plainStep (cmpCirc w) (4 * i + 1 + 1)
          (plainStep (cmpCirc w) (4 * i + 1) (plainStep (cmpCirc w) (4 * i) V)) u := by
      intro u
      rw [plainStep_cmp_apply w _ h3]
      simp only [cmpGate, d3, m3, o3, s3, s2, s1, n2, n3, n4, n9, Nat.reduceEqDiff,
        ↓reduceIte, Bool.false_eq_true, Nat.reduceBEq, rb]
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have u1 : ¬ u.val = 2 * w + 4 * i + 1 := by omega
      have u2 : ¬ u.val = 2 * w + 4 * i + 2 := by omega
      have u3 : ¬ u.val = 2 * w + 4 * i + 3 := by omega
      have u4 : ¬ u.val = 2 * w + 4 * i + 4 := by omega
      simp only [s4, s3, s2, s1, u1, u2, u3, u4, ↓reduceIte]
      exact hin u hu
    · have u4 : u.val = 2 * w + 4 * i + 4 := by omega
      simp only [s4, u4, ↓reduceIte]
      exact (mod_two_pow_succ_lt _ _ _).symm

/-- **The comparator computes `a < b`**: the plain output of `cmpCirc w` on the input wires
of `a b : BitVec w` is `decide (a < b)`. -/
theorem cmp_plainRun (a b : BitVec w) (i : Fin 1) :
    plainRun (cmpCirc w) (cmpInput w a b) ((cmpCirc w).outs i) = decide (a < b) := by
  unfold plainRun
  rw [(cmp_foldN w a b w (Nat.le_refl w)).2 _ (by simp only [cmpCirc]; omega),
    Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  exact decide_eq_decide.mpr BitVec.lt_def.symm

end Comparator

end CatCrypt.Crypto.GarbledCircuits.HalfGates

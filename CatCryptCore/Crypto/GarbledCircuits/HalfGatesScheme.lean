/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.GarbledCircuits.HalfGates
public import CatCryptCore.Crypto.GarbledCircuits.Bridge
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Half-gates garbling as an instance of the garbling interface

The half-gates garbling of a fixed circuit `C` (`HalfGates`) as an `ECGarble` scheme and its
simulator as an `ECSimulator`, the interface of `ec_gc_uc_secure`.

The garbler samples a label `r` and the zero labels `L0`, takes the offset `offsetOf r` (the
label `r` with least significant bit set by an XOR with `one`), and publishes the garbled circuit
`mkGC`: the `2 g` AND-gate halves followed by one decoding word per output, whose least
significant bit is the decoding bit. The encoding is the list of active labels of all `m` wires
on the input bits. Evaluation reads the table and the labels from the lists and runs `evalRun`;
decoding XORs the least significant bit of each output label with its decoding bit. The
simulator samples the table and the active labels uniformly, publishes the table at AND gates
and `(zero, zero)` at XOR gates as the garbler does, evaluates, and sets each decoding
bit so that the output decodes to the given output.

The garbling is correct for every sample: decoding the evaluation of the garbled circuit on
the encoding is the plain output of `C` on the input bits (`hgGarble_correct`), and the
simulated garbled circuit decodes to the given output (`hgSim_correct`). Both games are pure
(`hgReal_pureGame`, `hgIdeal_pureGame`); the UC statement, with the privacy advantage bounded
by the circular-correlation-robustness advantage of `H`, is `hg_e2e_uc_secure_ccr`
(`HalfGatesCCR.lean`).

## Main definitions

* `offsetOf` — the offset with least significant bit `true`
* `mkGC`, `readTab`, `readLabels`, `readBits` — the garbled-circuit payload and its readers
* `hgGarbleDet`, `hgGarble` — the garbling, deterministic in its samples, and the scheme
* `hgSimDet`, `hgSim` — the simulation and the simulator

## Main results

* `evalRun_congr_tab` — the evaluation reads the table only at AND gates
* `hgGarble_correct` — decoding the evaluation gives the plain output
* `hgSim_correct` — the simulated circuit decodes to the given output
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GarbledCircuits.HalfGatesScheme

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.MPC.YaoGC
open CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
open CatCrypt.Crypto.GarbledCircuits.Bridge
open CatCrypt.Crypto.GarbledCircuits.HalfGates

variable {W : Type} {m g o : Nat}

/-- The entry `i` of `List.ofFn f`, and `d` past its end. -/
theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Nat) (d : α) :
    (List.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

/-! ## Payload -/

/-- The offset from the sampled label `r`: `r` if its least significant bit is set, and
`r` XOR `one` otherwise. -/
def offsetOf (xor : W → W → W) (one : W) (lsb : W → Bool) (r : W) : W :=
  if lsb r then r else xor r one

/-- The offset has least significant bit `true`. -/
theorem lsb_offsetOf {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (r : W) : lsb (offsetOf xor one lsb r) = true := by
  unfold offsetOf
  cases h : lsb r <;> simp only [h, hL.lsb_xor, hL.lsb_one, Bool.false_eq_true, ↓reduceIte,
    Bool.false_xor]

/-- The decoding word of the bit `d`: `one` or `zero`. -/
def decodeWord (zero one : W) (d : Bool) : W :=
  if d then one else zero

/-- Word `j` of the payload: the halves of gate `j / 2` for `j < 2 g`, then the decoding
words. -/
def payloadWord (zero : W) (tab : Fin g → W × W) (dw : Fin o → W) (j : Nat) : W :=
  if h : j < 2 * g then
    (if j % 2 = 0 then (tab ⟨j / 2, by omega⟩).1 else (tab ⟨j / 2, by omega⟩).2)
  else if h' : j - 2 * g < o then dw ⟨j - 2 * g, h'⟩ else zero

/-- The garbled circuit of the table `tab` and the decoding words `dw`. -/
def mkGC (zero : W) (tab : Fin g → W × W) (dw : Fin o → W) : GarbledCircuit W :=
  ⟨g, List.ofFn (n := 2 * g + o) fun j => payloadWord zero tab dw j.val⟩

/-- The table of a garbled circuit. -/
def readTab (zero : W) (gc : GarbledCircuit W) : Fin g → W × W :=
  fun k => (gc.payload.getD (2 * k.val) zero, gc.payload.getD (2 * k.val + 1) zero)

/-- The decoding bits of a garbled circuit. -/
def readBits (zero : W) (lsb : W → Bool) (gc : GarbledCircuit W) : Fin o → Bool :=
  fun i => lsb (gc.payload.getD (2 * gc.size + i.val) zero)

/-- The wire labels of an encoding. -/
def readLabels (zero : W) (enc : List W) : Fin m → W :=
  fun u => enc.getD u.val zero

/-- The wire values of the input bits `x`: bit `u` of `x` on wire `u`, `false` past its
end. -/
def inputBits (x : List Bool) : Fin m → Bool :=
  fun u => x.getD u.val false

/-- The table of `mkGC` is `tab`. -/
theorem readTab_mkGC (zero : W) (tab : Fin g → W × W) (dw : Fin o → W) :
    readTab zero (mkGC zero tab dw) = tab := by
  funext k
  have hk := k.isLt
  simp only [readTab, mkGC, getD_ofFn, payloadWord]
  grind

/-- The decoding bits of `mkGC` with decoding words of the bits `d` are `d`. -/
theorem readBits_mkGC {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (tab : Fin g → W × W) (d : Fin o → Bool) :
    readBits zero lsb (mkGC (o := o) zero tab fun i => decodeWord zero one (d i)) = d := by
  funext i
  have hi := i.isLt
  simp only [readBits, mkGC, getD_ofFn, payloadWord]
  grind [decodeWord, hL.lsb_one, hL.lsb_zero]

/-- The labels of `List.ofFn E` are `E`. -/
theorem readLabels_ofFn (zero : W) (E : Fin m → W) : readLabels zero (List.ofFn E) = E := by
  funext u
  simp only [readLabels, getD_ofFn, u.isLt, ↓reduceDIte]

/-! ## The scheme -/

variable [SampleableType W]

/-- The garbling of `C` on the input bits `x` from the samples `r` and `L0`. -/
def hgGarbleDet (xor : W → W → W) (zero one : W) (lsb : W → Bool) (H : W → Nat → W)
    (C : Circ m g o) (x : List Bool) (r : W) (L0 : Fin m → W) : GarbledCircuit W × List W :=
  let R := offsetOf xor one lsb r
  let G := garbleRun xor lsb H zero R C L0
  (mkGC zero G.2 fun i => decodeWord zero one (decodeBits lsb C G.1 i),
    List.ofFn (encode xor zero R L0 (inputBits x)))

/-- The evaluation of a garbled circuit of `C` on an encoding: the output labels. -/
def hgEval (xor : W → W → W) (zero : W) (lsb : W → Bool) (H : W → Nat → W)
    (C : Circ m g o) (gc : GarbledCircuit W) (enc : List W) : List W :=
  List.ofFn fun i => evalRun xor lsb H zero C (readTab zero gc) (readLabels zero enc) (C.outs i)

/-- The decoding of `o` output labels. -/
def hgDecode (zero : W) (lsb : W → Bool) (o : Nat) (gc : GarbledCircuit W)
    (Y : List W) : List Bool :=
  List.ofFn fun i : Fin o => lsb (Y.getD i.val zero) ^^ readBits zero lsb gc i

/-- **The half-gates garbling scheme of `C`** with free XOR: sample `r` and the zero labels,
and garble with the offset `offsetOf r`. The circuit topology argument is not read; the scheme
garbles `C`. -/
noncomputable def hgGarble (xor : W → W → W) (zero one : W) (lsb : W → Bool)
    (H : W → Nat → W) (C : Circ m g o) : ECGarble W where
  garble _ x := SPComp.bind (SPComp.sample W) fun r =>
    SPComp.bind (SPComp.sample (Fin m → W)) fun L0 =>
      pure (hgGarbleDet xor zero one lsb H C x r L0)
  eval := hgEval xor zero lsb H C
  decode := hgDecode zero lsb o

/-- The simulation from the table `T`, the active labels `E0` and the output `out`: the
published table is `T` at AND gates and `(zero, zero)` at XOR gates, as the garbler publishes
it. -/
def hgSimDet (xor : W → W → W) (zero one : W) (lsb : W → Bool) (H : W → Nat → W)
    (C : Circ m g o) (out : List Bool) (T : Fin g → W × W) (E0 : Fin m → W) :
    GarbledCircuit W × List W :=
  (mkGC zero (fun k => if (C.gates k).isAnd then T k else (zero, zero)) fun i =>
      decodeWord zero one (lsb (evalRun xor lsb H zero C T E0 (C.outs i)) ^^ out.getD i.val false),
    List.ofFn E0)

/-- **The half-gates simulator of `C`**: sample the table and the active labels uniformly,
publish the table at AND gates and `(zero, zero)` at XOR gates, and set the decoding bits to
decode the evaluation to the output. -/
noncomputable def hgSim (xor : W → W → W) (zero one : W) (lsb : W → Bool)
    (H : W → Nat → W) (C : Circ m g o) : ECSimulator W where
  simulate _ out := SPComp.bind (SPComp.sample (Fin g → W × W)) fun T =>
    SPComp.bind (SPComp.sample (Fin m → W)) fun E0 =>
      pure (hgSimDet xor zero one lsb H C out T E0)

/-! ## Correctness -/

omit [SampleableType W] in
/-- The evaluation reads the table only at AND gates: two tables that agree at every AND gate
give the same evaluation. -/
theorem evalRun_congr_tab (xor : W → W → W) (zero : W) (lsb : W → Bool) (H : W → Nat → W)
    (C : Circ m g o) {tab tab' : Fin g → W × W}
    (htab : ∀ k, (C.gates k).isAnd = true → tab k = tab' k) (E0 : Fin m → W) :
    evalRun xor lsb H zero C tab E0 = evalRun xor lsb H zero C tab' E0 := by
  have hstep : evalStep xor lsb H zero C tab = evalStep xor lsb H zero C tab' := by
    funext k E
    unfold evalStep
    split
    · grind
    · rfl
  unfold evalRun
  rw [hstep]

/-- **Correctness of the half-gates scheme**: for all samples `r`, `L0`, decoding the
evaluation of the garbled circuit on the encoding is the plain output of `C` on the input
bits `x`. -/
theorem hgGarble_correct {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o) (x : List Bool)
    (r : W) (L0 : Fin m → W) :
    (hgGarble xor zero one lsb H C).decode (hgGarbleDet xor zero one lsb H C x r L0).1
        ((hgGarble xor zero one lsb H C).eval (hgGarbleDet xor zero one lsb H C x r L0).1
          (hgGarbleDet xor zero one lsb H C x r L0).2) =
      List.ofFn fun i => plainRun C (inputBits x) (C.outs i) := by
  have hdec := decode_evalRun_garbleRun hL H (lsb_offsetOf hL r) C L0 (inputBits x)
  simp only [hgGarble, hgDecode, hgEval, hgGarbleDet, readTab_mkGC, readLabels_ofFn,
    readBits_mkGC hL, getD_ofFn]
  rw [← hdec]
  congr 1
  funext i
  simp only [i.isLt, ↓reduceDIte, decode]

/-- **Correctness of the simulator**: the simulated garbled circuit decodes to the given
output. -/
theorem hgSim_correct {xor : W → W → W} {zero one : W} {lsb : W → Bool}
    (hL : XorLaws xor zero one lsb) (H : W → Nat → W) (C : Circ m g o) (out : List Bool)
    (T : Fin g → W × W) (E0 : Fin m → W) :
    (hgGarble xor zero one lsb H C).decode (hgSimDet xor zero one lsb H C out T E0).1
        ((hgGarble xor zero one lsb H C).eval (hgSimDet xor zero one lsb H C out T E0).1
          (hgSimDet xor zero one lsb H C out T E0).2) =
      List.ofFn fun i : Fin o => out.getD i.val false := by
  have hmask := evalRun_congr_tab xor zero lsb H C (tab := T)
    (tab' := fun k => if (C.gates k).isAnd then T k else (zero, zero))
    (fun k hk => by simp only [hk, ↓reduceIte]) E0
  simp only [hgGarble, hgDecode, hgEval, hgSimDet, readTab_mkGC, readLabels_ofFn,
    readBits_mkGC hL, getD_ofFn, ← hmask]
  congr 1
  funext i
  simp only [i.isLt, ↓reduceDIte]
  simp only [Fin.eta, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-! ## Security -/

/-- The real garbling game of the half-gates scheme is pure. -/
instance hgReal_pureGame (xor : W → W → W) (zero one : W) (lsb : W → Bool)
    (H : W → Nat → W) (C : Circ m g o) (x : ECCircuit → List Bool) :
    UCConcrete.PureGame (ec_gc_real (hgGarble xor zero one lsb H C) x) :=
  ⟨fun _ => SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
    SPComp.bind_isPure (SPComp.sample_isPure _) fun _ => SPComp.pure_isPure _⟩

/-- The ideal garbling game of the half-gates simulator is pure. -/
instance hgIdeal_pureGame (xor : W → W → W) (zero one : W) (lsb : W → Bool)
    (H : W → Nat → W) (C : Circ m g o) (computeF : ECCircuit → List Bool) :
    UCConcrete.PureGame (ec_gc_ideal (hgSim xor zero one lsb H C) computeF) :=
  ⟨fun _ => SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
    SPComp.bind_isPure (SPComp.sample_isPure _) fun _ => SPComp.pure_isPure _⟩

end CatCrypt.Crypto.GarbledCircuits.HalfGatesScheme

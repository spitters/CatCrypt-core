/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.Game

/-!
# The signer and the verifier of a Fiat–Shamir protocol against a total oracle

For a `FiatShamirROM.Protocol` and a function `H : Key → Ch` in place of the random oracle,
the signer answers every entry of its attempt by the value of `H` at its point, and the
verifier reads `H` at its `V` points, each point computed from the values read before. These
are the functions that an implementation of the protocol computes, and the functions of the
signature scheme of the protocol in the quantum random-oracle model.

## Main definitions

* `Protocol.readVals` — the values of `H` at `n` points, each point read from the values
  before it
* `Protocol.signFn` — the signer against a total oracle
* `Protocol.verifyFn` — the verifier against a total oracle

## Main results

* `Protocol.readVals_length` — `readVals` appends `n` values
* `Protocol.verifyVals_some` — the verifier's partial reads at a total oracle are defined and
  are `readVals`
* `Protocol.verifyFn_eq_verifyVals` — `verifyFn` is the verifier of the classical game
  on the values `verifyVals` reads
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.FiatShamirROM

namespace Protocol

variable (G : Protocol)

/-- The values of `H` at `n` points after the values `acc`, each point computed by `key`
from the values read before it. -/
def readVals (H : G.Key → G.Ch) (key : List G.Ch → G.Key) : ℕ → List G.Ch → List G.Ch
  | 0, acc => acc
  | n + 1, acc => readVals H key n (acc ++ [H (key acc)])

/-- The signer against a total oracle `H`: the answer of the honest attempt whose entries take
the values of `H` at their points. -/
def signFn (H : G.Key → G.Ch) (x : G.Stmt) (w : G.Wit) (m : G.Msg) (r : G.Rand) :
    Option G.Sig :=
  G.sign x w m r (G.honestVals (fun k => some (H k)) x w m r fun _ => Classical.arbitrary G.Ch)

/-- The verifier against a total oracle `H`: the verifier of the protocol on the values of `H`
at its `V` points. -/
def verifyFn (H : G.Key → G.Ch) (x : G.Stmt) (m : G.Msg) (σ : G.Sig) : Bool :=
  G.verify x m σ (G.readVals H (G.vkey x m σ) G.V [])

variable {G}

/-- `readVals` appends `n` values to `acc`. -/
@[simp, grind =]
theorem readVals_length (H : G.Key → G.Ch) (key : List G.Ch → G.Key) (n : ℕ)
    (acc : List G.Ch) : (G.readVals H key n acc).length = acc.length + n := by
  induction n generalizing acc with
  | zero => simp [readVals]
  | succ n ih => simp [readVals, ih]; omega

/-- At a total oracle the verifier's reads `verifyVals` are defined and are `readVals`. -/
@[simp]
theorem verifyVals_some (H : G.Key → G.Ch) (x : G.Stmt) (m : G.Msg) (σ : G.Sig) (n : ℕ)
    (acc : List G.Ch) :
    verifyVals (G := G) (fun k => some (H k)) x m σ n acc =
      some (G.readVals H (G.vkey x m σ) n acc) := by
  induction n generalizing acc with
  | zero => simp [verifyVals, readVals]
  | succ n ih => simp [verifyVals, readVals, ih]

/-- `verifyFn` is the verifier of the classical game on the values that `verifyVals` reads
from the total oracle. -/
theorem verifyFn_eq_verifyVals (H : G.Key → G.Ch) (x : G.Stmt) (m : G.Msg) (σ : G.Sig) :
    G.verifyFn H x m σ =
      match verifyVals (G := G) (fun k => some (H k)) x m σ G.V [] with
      | some vs => G.verify x m σ vs
      | none => false := by
  simp [verifyFn]

end Protocol

end CatCrypt.Crypto.FiatShamirROM

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.MRGenFinalH
public import CatCryptCore.Quantum.QROM.SigGameV

/-!
# A final test that reads the oracle at `V` chained points, as `V` more oracle queries

A final test `g k (readChain H (key k) V [])` of an adversary `F : QAdv m n w q` reads the oracle
`H` at `V` points of the final basis state `k`, each point computed by `key k` from the values
read before it (`readChain`). The adversary `iterQAdv F key V` computes these values with `V` more
queries: it applies `finalQAdv` `V` times, the point of step `i + 1` read from the basis state
through the original index (`iterOrig`) and the values held in the ancillas (`iterAcc`). Its
acceptance probability with the final projector of `g` at the original index and the values in
the ancillas is the one of the test (`prOut_withFinalB_readChain_eq`). After a step of `finalQAdv`
the state lies on the basis states whose value register holds `H (p k)`
(`prOut_finalQAdv_ne_eq_zero`).

The verifier of the signature scheme `protoSig G` of a Fiat–Shamir protocol reads the hash at
`G.V` chained points; its winning probability `prForgeV` is the acceptance probability of the
flattened adversary followed by `G.V` queries (`prForgeV_protoSig_eq_prOut_iterQAdv`).

## Main definitions

* `readChain` — the values of `H` at `V` points, each point computed from the values before it
* `wIter`, `finalBack`, `finalVal` — the register after `V` steps, the index before the last step
  and the value register
* `iterOrig`, `iterAcc` — the original index and the values read, recovered from a basis state
* `iterQAdv F key V` — `F` followed by `V` steps of `finalQAdv`

## Main results

* `readChain_succ` — the last read of `readChain`
* `finalQAdv_eq_withFinalB` — the final projector of `finalQAdv` is a `withFinalB`
* `prOut_withFinalB_readChain_eq` — the test that reads the oracle at `V` chained points has the
  acceptance probability of `iterQAdv`
* `prOut_finalQAdv_ne_eq_zero` — after `finalQAdv` the value register holds `H (p k)`
* `prForgeV_protoSig_eq_prOut_iterQAdv` — the winning probability of `protoSig G` as the
  acceptance probability of `G.V` more queries
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Core CatCrypt.Prob

noncomputable section

namespace CatCrypt.Quantum.QROM

section Reads

variable {m n : ℕ}

/-- The values of `H` at `V` points after the values `acc`, each point computed by `key` from
the values read before it. -/
def readChain (H : Fin m → Fin n) (key : List (Fin n) → Fin m) : ℕ → List (Fin n) → List (Fin n)
  | 0, acc => acc
  | V + 1, acc => readChain H key V (acc ++ [H (key acc)])

/-- The last read of `readChain`: `V + 1` reads are `V` reads followed by the value at the point of
the values read so far. -/
theorem readChain_succ (H : Fin m → Fin n) (key : List (Fin n) → Fin m) (V : ℕ)
    (acc : List (Fin n)) :
    readChain H key (V + 1) acc = readChain H key V acc ++ [H (key (readChain H key V acc))] := by
  induction V generalizing acc with
  | zero => rfl
  | succ V ih => exact ih (acc ++ [H (key acc)])

end Reads

section Iter

variable (m n) in
/-- The work register after `V` steps of `finalQAdv`: each step adds an ancilla
`Fin m × Fin n`. -/
def wIter (w : ℕ) : ℕ → ℕ
  | 0 => w
  | V + 1 => wIter w V * (m * n)

variable {m n : ℕ}

/-- The index before a step of `finalQAdv`, recovered from the ancilla and the work register. -/
def finalBack {W : ℕ} (j : Fin (m * n * (W * (m * n)))) : Fin (m * n * W) :=
  oracleIndex m n W (((finalRegIdx m n W).symm j).2, ((finalRegIdx m n W).symm j).1.2)

/-- The value register of a basis state after a step of `finalQAdv`. -/
def finalVal {W : ℕ} (j : Fin (m * n * (W * (m * n)))) : Fin n :=
  ((finalRegIdx m n W).symm j).1.1.2

/-- The predicate `finalAcc g` at an index is `g` at the index before the step and the value
register. -/
theorem finalAcc_eq {W : ℕ} (g : Fin (m * n * W) → Fin n → Bool)
    (j : Fin (m * n * (W * (m * n)))) : finalAcc g j = g (finalBack j) (finalVal j) := by
  rfl

/-- The original index of a basis state after `V` steps. -/
def iterOrig {w : ℕ} : (V : ℕ) → Fin (m * n * wIter m n w V) → Fin (m * n * w)
  | 0 => id
  | V + 1 => fun j => iterOrig V (finalBack j)

/-- The values held in the ancillas of a basis state after `V` steps, in the order of the
steps. -/
def iterAcc {w : ℕ} : (V : ℕ) → Fin (m * n * wIter m n w V) → List (Fin n)
  | 0 => fun _ => []
  | V + 1 => fun j => iterAcc V (finalBack j) ++ [finalVal j]

variable [NeZero m] [NeZero n]

/-- `F` followed by `V` steps of `finalQAdv`: step `i + 1` queries at the point `key k acc` of
the original index `k` and the values `acc` read by the steps before. Its final projector is
that of the last step at the constant test `false`; `withFinalB` replaces it. -/
def iterQAdv {w q : ℕ} (F : QAdv m n w q) (key : Fin (m * n * w) → List (Fin n) → Fin m) :
    (V : ℕ) → QAdv m n (wIter m n w V) (q + V)
  | 0 => F
  | V + 1 => finalQAdv (iterQAdv F key V) (fun j => key (iterOrig V j) (iterAcc V j))
      fun _ _ => false

variable {w q : ℕ}

/-- The final projector of `finalQAdv F p g` is the projector of `finalAcc g`, put on the same
adversary at any other test. -/
theorem finalQAdv_eq_withFinalB (F : QAdv m n w q) (p : Fin (m * n * w) → Fin m)
    (g g₀ : Fin (m * n * w) → Fin n → Bool) :
    finalQAdv F p g = (finalQAdv F p g₀).withFinalB (finalAcc g) := by
  rfl

/-- **A final test at `V` chained points as `V` more queries.** The test
`g k (readChain H (key k) V [])` of `F` has the acceptance probability of `iterQAdv F key V` with
the projector of `g` at the original index and the values held in the ancillas. -/
theorem prOut_withFinalB_readChain_eq (F : QAdv m n w q)
    (key : Fin (m * n * w) → List (Fin n) → Fin m) (H : Fin m → Fin n) :
    ∀ (V : ℕ) (g : Fin (m * n * w) → List (Fin n) → Bool),
      prOut (F.withFinalB fun k => g k (readChain H (key k) V [])) H =
        prOut ((iterQAdv F key V).withFinalB fun j => g (iterOrig V j) (iterAcc V j)) H := by
  intro V
  induction V with
  | zero => intro g; rfl
  | succ V ih =>
    intro g
    simp only [readChain_succ]
    exact (ih fun k l => g k (l ++ [H (key k l)])).trans
      (prOut_withFinalB_eq_prOut_finalQAdv (iterQAdv F key V)
        (fun j => key (iterOrig V j) (iterAcc V j))
        (fun j θ => g (iterOrig V j) (iterAcc V j ++ [θ])) H)

omit [NeZero m] in
/-- The final test that rejects every basis state has acceptance probability zero (a private
copy of the lemma of the same name in `FSAborts`, which this module does not import). -/
private theorem prOut_withFinalB_false (F : QAdv m n w q) (H : Fin m → Fin n) :
    prOut (F.withFinalB fun _ => false) H = 0 := by
  unfold prOut prTrue_Q
  rw [run_branch_true]
  simp [QAdv.withFinalB, diagB]

/-- After `finalQAdv F p g` the state lies on the basis states whose value register holds
`H (p k)`: the projector onto the other basis states has acceptance probability zero. -/
theorem prOut_finalQAdv_ne_eq_zero (F : QAdv m n w q) (p : Fin (m * n * w) → Fin m)
    (H : Fin m → Fin n) :
    prOut (finalQAdv F p fun k θ => decide (θ ≠ H (p k))) H = 0 := by
  rw [← prOut_withFinalB_eq_prOut_finalQAdv]
  simpa using prOut_withFinalB_false F H

end Iter

section Proto

open CatCrypt.Crypto.FiatShamirROM

variable {m n : ℕ}

/-- The reads of `Protocol.readVals` at the hash `hashOf eX eY H` are the reads of `readChain` at
`H` through the encodings. -/
theorem readVals_hashOf (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (H : Fin m → Fin n) (key : List G.Ch → G.Key) :
    ∀ (V : ℕ) (acc : List G.Ch),
      G.readVals (hashOf eX eY H) key V acc =
        (readChain H (fun l => eX (key (l.map eY.symm))) V (acc.map eY)).map eY.symm := by
  intro V
  induction V with
  | zero => intro acc; simp [Protocol.readVals, readChain]
  | succ V ih =>
    intro acc
    rw [Protocol.readVals, readChain, ih]
    simp [hashOf, List.map_append, List.map_map, Function.comp_def]

variable [NeZero m] [NeZero n] {w q k c a T : ℕ}

/-- The point of verification read `i` of the forgery of a basis state, from the values read
before it. -/
def protoVKey (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (A : QSigAdv m n w q k c a T G.Msg G.Stmt G.Sig) (x : G.Stmt)
    (i : Fin (m * n * ancW c k w)) (l : List (Fin n)) : Fin m :=
  eX (G.vkey x (A.forge i).1 (A.forge i).2 (l.map eY.symm))

/-- The winning test of a basis state given the encoded values read by the verifier: the
verifier accepts the forgery and its message differs from the message of every round
outcome. -/
def protoVTest (G : Protocol) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (A : QSigAdv m n w q k c a T G.Msg G.Stmt G.Sig) (x : G.Stmt)
    (i : Fin (m * n * ancW c k w)) (l : List (Fin n)) : Bool :=
  G.verify x (A.forge i).1 (A.forge i).2 (l.map eY.symm) &&
    decide (∀ j, (eQ.symm (roundOutcomes m n c i j)).1 ≠ (A.forge i).1)

variable [NeZero c]

/-- **The verifier of `protoSig G` as `G.V` more queries.** The winning probability at a key
pair, an oracle table and a coin table is the acceptance probability of the flattened adversary
at the signing table followed by `G.V` steps of `finalQAdv` at the verifier's points, with the
projector of the winning test at the original index and the values held in the ancillas. -/
theorem prForgeV_protoSig_eq_prOut_iterQAdv (G : Protocol) (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a)
    (A : QSigAdv m n w q k c a T G.Msg G.Stmt G.Sig) (ks : G.Stmt × (G.Stmt × G.Wit))
    (H : Fin m → Fin n) (R : G.Msg × Fin T → G.Rand) :
    prForgeV (protoSig G) eX eY eQ eA A ks H R =
      prOut ((iterQAdv (toQAdv (A.run ks.1) fun i =>
          eA ((protoSig G).sign (hashOf eX eY H) ks.2 (eQ.symm i).1 (R (eQ.symm i))))
        (protoVKey G eX eY A ks.1) G.V).withFinalB fun j =>
          protoVTest G eY eQ A ks.1 (iterOrig G.V j) (iterAcc G.V j)) H := by
  unfold prForgeV
  refine Eq.trans ?_ (prOut_withFinalB_readChain_eq _ (protoVKey G eX eY A ks.1) H G.V
    (protoVTest G eY eQ A ks.1))
  congr 2
  funext i
  simp [protoSig_verify, readVals_hashOf, protoVTest]
  rfl

end Proto

end CatCrypt.Quantum.QROM

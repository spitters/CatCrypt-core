/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHLayer
public import CatCryptCore.Crypto.FiatShamirROM.Game
public import Mathlib.Data.Matrix.Mul

/-!
# The seven-round VOLE-in-the-head protocol of a polynomial relation

The signature of Baum et al. (CRYPTO 2023) for a relation given by homogenised constraints of
degree `d`, over a VOLE layer `VoleLayer` and a batch all-but-one vector commitment `BAVC`.
The protocol has three challenges: the VOLE consistency hash, the batching coefficients of the
constraints, and the hidden leaves, which decode to one element `Δ` of the VOLE field.

The parameters `Params7` fix the relation, the layer and the commitment; the prover's messages
are the hashes `uHash`, `vHash`, the masked witness `dOf` and the low coefficients `qsMsg`
of the masked batched constraint polynomial, and the verifier checks `voleOK` and `qsOK`.
The Fiat–Shamir protocol `Params7.protocol` has one oracle entry for the commitment of each
leaf, the digest entry, the entries of the first two challenges and one entry of the third
challenge for each counter.

## Main definitions

* `Params7`, `Params7.qsMsg`, `Params7.voleOK`, `Params7.qsOK` — the protocol at one hidden
  index
* `Params7.entKey`, `Params7.signAt`, `Params7.simAt`, `Params7.vkey`, `Params7.verify` — the
  entries of an attempt, the signer, the simulator and the verifier
* `Params7.protocol`, `Params7.classes` — the Fiat–Shamir protocol and its five key classes

## Main statements

* `Params7.complete_vole`, `Params7.complete_qs` — the two checks accept the honest prover

## References

* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023.
* C. Baum, W. Beullens, S. Mukherjee, E. Orsini, S. Ramacher, C. Rechberger, L. Roy,
  P. Scholl, *One tree to rule them all: optimizing GGM trees and OWFs for post-quantum
  signatures*, ASIACRYPT 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FiatShamirROM.MPCitH (PolyRel AboVC)
open scoped ENNReal Matrix

section Proto

variable (F K : Type) [Field F] [Field K] [Algebra F K]

/-- The parameters of the seven-round signature: a polynomial relation of degree `d`, a VOLE
layer with `d - 1` masks, a batch commitment whose leaves expand to the leaf strings, the
consistency hash of the first challenge, the decoding and the acceptance test of the third
challenge, the number of counters, and the salts and digests. The second challenge is the
batching challenge of the relation. -/
structure Params7 : Type 1 where
  /-- The relation. -/
  R : PolyRel F K
  /-- The VOLE layer. -/
  L : VoleLayer F K R.n (R.d - 1)
  /-- The batch commitment. -/
  B : BAVC L.X
  /-- The leaf string of a leaf seed. -/
  expand : B.Leaf → L.Str
  /-- First challenges. -/
  C1 : Type
  [finC1 : Fintype C1]
  [neC1 : Nonempty C1]
  [decC1 : DecidableEq C1]
  /-- The number of rows of the consistency hash. -/
  kc : ℕ
  /-- The consistency hash of a first challenge. -/
  hash : C1 → Matrix (Fin kc) (Fin L.N) K
  /-- Third challenges. -/
  C3 : Type
  [finC3 : Fintype C3]
  [neC3 : Nonempty C3]
  [decC3 : DecidableEq C3]
  /-- The hidden leaves of a third challenge. -/
  decode : C3 → Hid L.X
  /-- The acceptance test of a third challenge. -/
  acc : C3 → Bool
  /-- The number of counters. -/
  nCtr : ℕ
  /-- Salts. -/
  Salt : Type
  [finSalt : Fintype Salt]
  [neSalt : Nonempty Salt]
  [decSalt : DecidableEq Salt]
  /-- Digests. -/
  Dig : Type
  [finDig : Fintype Dig]
  [neDig : Nonempty Dig]
  [decDig : DecidableEq Dig]

attribute [instance] Params7.finC1 Params7.neC1 Params7.decC1 Params7.finC3 Params7.neC3
  Params7.decC3 Params7.finSalt Params7.neSalt Params7.decSalt Params7.finDig Params7.neDig
  Params7.decDig

namespace Params7

variable {F K} (P : Params7 F K)

/-! ## The protocol at one hidden index -/

/-- The leaf strings of all vectors. -/
abbrev Leaves : Type := (j : Fin P.L.τ) → P.L.X j → P.L.Str

/-- The leaf strings of a root. -/
def leavesOf (r : P.B.Root) : P.Leaves := fun j x => P.expand (P.B.leaf r j x)

/-- The hash of the prover's vector `u`. -/
def uHash (c1 : P.C1) (r : P.Leaves) : Fin P.kc → K := P.hash c1 *ᵥ P.L.outU r

/-- The hash of the prover's vector `v`. -/
def vHash (c1 : P.C1) (r : P.Leaves) : Fin P.kc → K := P.hash c1 *ᵥ P.L.outV r

/-- The masked witness `enc x - u` on the witness rows. -/
def dOf (x : P.R.X) (r : P.Leaves) : Fin P.R.n → F := fun l => P.R.enc x l - P.L.uW r l

/-- The witness rows of the prover's vector `v`. -/
def macW (r : P.Leaves) : Fin P.R.n → K := fun l => P.L.proj (P.L.outV r) (Fin.castAdd _ l)

/-- The mask polynomial `∑_t (v_t + u_t·X)·X^t` of the `d - 1` masks, of degree below `d`. -/
noncomputable def maskPoly (r : P.Leaves) : Polynomial K :=
  ∑ t : Fin (P.R.d - 1),
    (Polynomial.C (P.L.proj (P.L.outV r) (Fin.natAdd _ t)) +
      Polynomial.C (P.L.proj (P.L.outU r) (Fin.natAdd _ t)) * Polynomial.X) *
      Polynomial.X ^ (t : ℕ)

/-- The prover's last message: the `d` low coefficients of the masked batched constraint
polynomial on the line `enc x·X + macW`. -/
noncomputable def qsMsg (x : P.R.X) (ch : P.R.Chal) (r : P.Leaves) : Fin P.R.d → K := fun t =>
  (P.R.checkPoly (P.R.stmt x) ch (fun l => algebraMap F K (P.R.enc x l)) (P.macW r) +
    P.maskPoly r).coeff t

/-- The verifier's keys of the witness: the witness rows of `q` shifted by `d·Δ`. -/
def keyW (q : Fin P.L.N → K) (d : Fin P.R.n → F) (Δ : K) : Fin P.R.n → K :=
  fun l => P.L.proj q (Fin.castAdd _ l) + algebraMap F K (d l) * Δ

/-- The consistency check at `Δ` for the claimed hashes `ũ` and `D`. -/
def voleOK (c1 : P.C1) (q : Fin P.L.N → K) (uH D : Fin P.kc → K) (Δ : K) : Prop :=
  P.hash c1 *ᵥ q = D + Δ • uH

/-- The right side of the constraint check at `Δ`: the batched value of the constraints at
the keys of the witness plus the value of the mask keys. -/
def qsRhs (y : P.R.Y) (ch : P.R.Chal) (q : Fin P.L.N → K) (d : Fin P.R.n → F) (Δ : K) : K :=
  P.R.resAt y ch Δ (P.keyW q d Δ) +
    ∑ t : Fin (P.R.d - 1), P.L.proj q (Fin.natAdd _ t) * Δ ^ (t : ℕ)

/-- The constraint check at `Δ`: the value of the message polynomial is `qsRhs`. -/
def qsOK (y : P.R.Y) (ch : P.R.Chal) (q : Fin P.L.N → K) (d : Fin P.R.n → F)
    (a : Fin P.R.d → K) (Δ : K) : Prop :=
  ∑ t : Fin P.R.d, a t * Δ ^ (t : ℕ) = P.qsRhs y ch q d Δ

/-- The consistency check accepts the honest prover at every hidden index. -/
theorem complete_vole (c1 : P.C1) (r : P.Leaves) (i : Hid P.L.X) :
    P.voleOK c1 (P.L.outQ i r (P.L.corr r)) (P.uHash c1 r) (P.vHash c1 r) (P.L.delta i) := by
  simp [voleOK, uHash, vHash, P.L.vole, Matrix.mulVec_add, Matrix.mulVec_smul]

/-- The mask polynomial has degree below `d`. -/
theorem maskPoly_natDegree_lt (hd : 0 < P.R.d) (r : P.Leaves) :
    (P.maskPoly r).natDegree < P.R.d := by
  have h : (P.maskPoly r).natDegree ≤ P.R.d - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.C (P.L.proj (P.L.outV r) (Fin.natAdd _ t)) +
        Polynomial.C (P.L.proj (P.L.outU r) (Fin.natAdd _ t)) * Polynomial.X).natDegree ≤ 1 := by
      rw [add_comm]; exact Polynomial.natDegree_linear_le
    have h2 := Polynomial.natDegree_X_pow_le (R := K) (t : ℕ)
    have h3 := t.isLt
    omega
  omega

/-- The constraint check accepts the honest prover of a complete relation at every hidden
index. -/
theorem complete_qs (hC : P.R.Complete) (hd : 0 < P.R.d) (x : P.R.X) (ch : P.R.Chal)
    (r : P.Leaves) (i : Hid P.L.X) :
    P.qsOK (P.R.stmt x) ch (P.L.outQ i r (P.L.corr r)) (P.dOf x r) (P.qsMsg x ch r)
      (P.L.delta i) := by
  set Δ := P.L.delta i
  set w : Fin P.R.n → K := fun l => algebraMap F K (P.R.enc x l) with hw
  set Q := P.R.checkPoly (P.R.stmt x) ch w (P.macW r) + P.maskPoly r with hQ
  have hq : P.L.outQ i r (P.L.corr r) = P.L.outV r + Δ • P.L.outU r := P.L.vole i r
  have hmdeg := P.maskPoly_natDegree_lt hd r
  have hdeg : Q.natDegree < P.R.d + 1 := by
    have h1 := Polynomial.natDegree_add_le (P.R.checkPoly (P.R.stmt x) ch w (P.macW r))
      (P.maskPoly r)
    have h2 := P.R.natDegree_checkPoly_le (P.R.stmt x) ch w (P.macW r)
    grind
  have htop : Q.coeff P.R.d = 0 := by
    rw [hQ, Polynomial.coeff_add, P.R.coeff_checkPoly,
      Polynomial.coeff_eq_zero_of_natDegree_lt hmdeg]
    simp [w, hC x]
  have hL : ∑ t : Fin P.R.d, P.qsMsg x ch r t * Δ ^ (t : ℕ) = Q.eval Δ := by
    change ∑ t : Fin P.R.d, Q.coeff t * Δ ^ (t : ℕ) = _
    rw [Fin.sum_univ_eq_sum_range (fun t => Q.coeff t * Δ ^ t), Polynomial.eval_eq_sum_range' hdeg,
      Finset.sum_range_succ, htop, zero_mul, add_zero]
  have hkey : P.keyW (P.L.outQ i r (P.L.corr r)) (P.dOf x r) Δ =
      fun l => w l * Δ + P.macW r l := by
    funext l
    simp only [keyW, hq, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      P.L.proj_outU, dOf, macW, map_sub, w]
    ring
  have hmask : ∑ t : Fin (P.R.d - 1),
      P.L.proj (P.L.outQ i r (P.L.corr r)) (Fin.natAdd _ t) * Δ ^ (t : ℕ) =
      (P.maskPoly r).eval Δ := by
    simp only [maskPoly, Polynomial.eval_finsetSum, hq, map_add, map_smul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  rw [qsOK, qsRhs, hL, hkey, hmask, hQ, Polynomial.eval_add, P.R.eval_checkPoly]

/-! ## The oracle entries -/

variable (M : Type) [DecidableEq M]

/-- The leaves of all vectors. -/
abbrev LeafIdx : Type := Σ j : Fin P.L.τ, P.L.X j

/-- The points of the random oracle: a leaf commitment at the salt, the leaf and its seed;
the digest of the leaf commitments; the first challenge at the statement, the message, the
salt, the digest and the corrections; the second challenge at the first one, the two hashes
and the masked witness; the third challenge at the second one, the last message and a
counter. -/
abbrev Key : Type :=
  (P.Salt × P.LeafIdx × P.B.Leaf) ⊕ (P.Salt × (P.LeafIdx → P.Dig)) ⊕
    (P.R.Y × M × P.Salt × P.Dig × P.L.Corr) ⊕
    (P.C1 × (Fin P.kc → K) × (Fin P.kc → K) × (Fin P.R.n → F)) ⊕
    (P.R.Chal × (Fin P.R.d → K) × Fin P.nCtr)

/-- The values of the random oracle: a digest and the three challenges. -/
abbrev Ch : Type := P.Dig × P.C1 × P.R.Chal × P.C3

/-- A signature. -/
structure Sig where
  /-- The salt. -/
  salt : P.Salt
  /-- The corrections. -/
  corr : P.L.Corr
  /-- The hash of `u`. -/
  uH : Fin P.kc → K
  /-- The masked witness. -/
  d : Fin P.R.n → F
  /-- The last message. -/
  a : Fin P.R.d → K
  /-- The third challenge. -/
  c3 : P.C3
  /-- Its counter. -/
  ctr : Fin P.nCtr
  /-- The opening of the batch commitment. -/
  opening : P.B.Open
  /-- The commitments of the hidden leaves. -/
  hidCom : Fin P.L.τ → P.Dig

/-- The number of oracle entries of an attempt: one per leaf, the digest, two challenges and
one per counter. -/
abbrev nEnt : ℕ := Fintype.card P.LeafIdx + 3 + P.nCtr

/-- The oracle values of an attempt. -/
abbrev Vals : Type := Fin P.nEnt → P.Ch

/-- The entry of the commitment of a leaf. -/
noncomputable def leafPos (l : P.LeafIdx) : Fin P.nEnt :=
  Fin.castAdd P.nCtr (Fin.castAdd 3 (Fintype.equivFin P.LeafIdx l))

/-- The entries of the digest (`0`) and of the first (`1`) and second (`2`) challenge. -/
def midPos (b : Fin 3) : Fin P.nEnt := Fin.castAdd P.nCtr (Fin.natAdd _ b)

/-- The entry of the third challenge at the counter `k`. -/
def c3Pos (k : Fin P.nCtr) : Fin P.nEnt := Fin.natAdd _ k

/-- The leaf digests read from the oracle values. -/
noncomputable def digsOf (v : P.Vals) : P.LeafIdx → P.Dig := fun l => (v (P.leafPos l)).1

/-- The digest of the leaf commitments read from the oracle values. -/
def comOf (v : P.Vals) : P.Dig := (v (P.midPos 0)).1

/-- The first challenge read from the oracle values. -/
def c1Of (v : P.Vals) : P.C1 := (v (P.midPos 1)).2.1

/-- The second challenge read from the oracle values. -/
def chOf (v : P.Vals) : P.R.Chal := (v (P.midPos 2)).2.2.1

/-- The third challenge at the counter `k` read from the oracle values. -/
def c3At (v : P.Vals) (k : Fin P.nCtr) : P.C3 := (v (P.c3Pos k)).2.2.2

/-- The point of the digest entry. -/
def digKey (s : P.Salt) (dg : P.LeafIdx → P.Dig) : P.Key M := .inr (.inl (s, dg))

/-- The point of the first challenge. -/
def c1Key (y : P.R.Y) (m : M) (s : P.Salt) (dig : P.Dig) (c : P.L.Corr) : P.Key M :=
  .inr (.inr (.inl (y, m, s, dig, c)))

/-- The point of the second challenge. -/
def c2Key (c1 : P.C1) (uH vH : Fin P.kc → K) (d : Fin P.R.n → F) : P.Key M :=
  .inr (.inr (.inr (.inl (c1, uH, vH, d))))

/-- The point of the third challenge at a counter. -/
def c3Key (ch : P.R.Chal) (a : Fin P.R.d → K) (k : Fin P.nCtr) : P.Key M :=
  .inr (.inr (.inr (.inr (ch, a, k))))

/-- The points of the entries of an attempt on the statement `y` and the message `m`, with
the salt `s`, the leaf seeds `seed`, the corrections `c`, the hashes `uH`, `vH` at the first
challenge, the masked witness `d` and the last message `a` at the second challenge, against
the oracle values `v`. -/
noncomputable def entKey (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (c : P.L.Corr) (uH vH : P.C1 → Fin P.kc → K) (d : Fin P.R.n → F)
    (a : P.R.Chal → Fin P.R.d → K) (v : P.Vals) : Fin P.nEnt → P.Key M :=
  Fin.addCases (motive := fun _ => P.Key M)
    (Fin.addCases (motive := fun _ => P.Key M)
      (fun e => .inl (s, (Fintype.equivFin P.LeafIdx).symm e,
        seed ((Fintype.equivFin P.LeafIdx).symm e)))
      ![P.digKey M s (P.digsOf v), P.c1Key M y m s (P.comOf v) c,
        P.c2Key M (P.c1Of v) (uH (P.c1Of v)) (vH (P.c1Of v)) d])
    (fun k => P.c3Key M (P.chOf v) (a (P.chOf v)) k)

/-- The entry of an oracle point. -/
noncomputable def idxOf : P.Key M → Fin P.nEnt
  | .inl (_, l, _) => P.leafPos l
  | .inr (.inl _) => P.midPos 0
  | .inr (.inr (.inl _)) => P.midPos 1
  | .inr (.inr (.inr (.inl _))) => P.midPos 2
  | .inr (.inr (.inr (.inr (_, _, k)))) => P.c3Pos k

omit [DecidableEq M] in
/-- The point of an entry determines the entry. -/
theorem idxOf_entKey (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (c : P.L.Corr) (uH vH : P.C1 → Fin P.kc → K) (d : Fin P.R.n → F)
    (a : P.R.Chal → Fin P.R.d → K) (v : P.Vals) (i : Fin P.nEnt) :
    P.idxOf M (P.entKey M y m s seed c uH vH d a v i) = i := by
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e => simp [entKey, idxOf, leafPos]
    | right b =>
      match b with
      | 0 => simp [entKey, idxOf, digKey, midPos]
      | 1 => simp [entKey, idxOf, c1Key, midPos]
      | 2 => simp [entKey, idxOf, c2Key, midPos]
  | right k => simp [entKey, idxOf, c3Key, c3Pos]

omit [DecidableEq M] in
/-- The point of an entry reads only the values of the entries before it. -/
theorem entKey_causal (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (c : P.L.Corr) (uH vH : P.C1 → Fin P.kc → K) (d : Fin P.R.n → F)
    (a : P.R.Chal → Fin P.R.d → K) (v v' : P.Vals) (i : Fin P.nEnt)
    (h : ∀ j, j < i → v j = v' j) :
    P.entKey M y m s seed c uH vH d a v i = P.entKey M y m s seed c uH vH d a v' i := by
  have hl : ∀ l b, P.leafPos l < P.midPos b := fun l b => by
    simp only [leafPos, midPos, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hm : ∀ b k, P.midPos b < P.c3Pos k := fun b k => by
    simp only [midPos, c3Pos, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
  have hmm : ∀ b b' : Fin 3, b < b' → P.midPos b < P.midPos b' := fun b b' hb => by
    simp only [midPos, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hb ⊢; omega
  induction i using Fin.addCases with
  | left e =>
    induction e using Fin.addCases with
    | left e => simp [entKey]
    | right b =>
      match b with
      | 0 =>
        have hd : P.digsOf v = P.digsOf v' := funext fun l => by
          simp only [digsOf]; rw [h _ (hl l 0)]
        simp [entKey, hd]
      | 1 =>
        have h0 := h _ (hmm 0 1 (by decide))
        simp [entKey, comOf, h0]
      | 2 =>
        have h1 := h _ (hmm 1 2 (by decide))
        simp [entKey, c1Of, h1]
  | right k =>
    have h2 := h _ (hm 2 k)
    simp [entKey, chOf, h2]

omit [DecidableEq M] in
/-- The entries of an attempt are at distinct points. -/
theorem entKey_inj (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (c : P.L.Corr) (uH vH : P.C1 → Fin P.kc → K) (d : Fin P.R.n → F)
    (a : P.R.Chal → Fin P.R.d → K) (v : P.Vals) (i j : Fin P.nEnt)
    (h : P.entKey M y m s seed c uH vH d a v i = P.entKey M y m s seed c uH vH d a v j) :
    i = j := by
  have := congrArg (P.idxOf M) h
  rwa [P.idxOf_entKey, P.idxOf_entKey] at this

/-- The public entries of an attempt whose hidden leaves are `hid`: every entry except the
commitments of the hidden leaves, and no entry when the attempt answers nothing. -/
noncomputable def pubAt : Option (Hid P.L.X) → Fin P.nEnt → Bool
  | some i =>
    Fin.addCases (motive := fun _ => Bool)
      (Fin.addCases (motive := fun _ => Bool)
        (fun e => decide (((Fintype.equivFin P.LeafIdx).symm e).2 ≠
          i ((Fintype.equivFin P.LeafIdx).symm e).1))
        (fun _ => true))
      (fun _ => true)
  | none => fun _ => false

/-! ## The signer, the simulator and the verifier -/

/-- The first index that passes `ok`. -/
def firstOk {n : ℕ} (ok : Fin n → Bool) : Option (Fin n) := (List.finRange n).find? ok

/-- The counter of the signer on the root `r`: the first counter whose third challenge passes
`acc` and has an accepted opening. -/
def selOf (r : P.B.Root) (v : P.Vals) : Option (Fin P.nCtr) :=
  firstOk fun k => P.acc (P.c3At v k) && (P.B.openAt r (P.decode (P.c3At v k))).isSome

/-- The hidden leaves of the signer on the root `r`. -/
def hidOf (r : P.B.Root) (v : P.Vals) : Option (Hid P.L.X) :=
  (P.selOf r v).map fun k => P.decode (P.c3At v k)

/-- The commitments of the hidden leaves `i` read from the oracle values. -/
noncomputable def hidComOf (i : Hid P.L.X) (v : P.Vals) : Fin P.L.τ → P.Dig :=
  fun j => P.digsOf v ⟨j, i j⟩

/-- The points of the honest attempt on the witness `x` with the root and salt `r`. -/
noncomputable def keyAt (y : P.R.Y) (x : P.R.X) (m : M) (r : P.B.Root × P.Salt) (v : P.Vals) :
    Fin P.nEnt → P.Key M :=
  P.entKey M y m r.2 (fun l => P.B.leaf r.1 l.1 l.2) (P.L.corr (P.leavesOf r.1))
    (fun c1 => P.uHash c1 (P.leavesOf r.1)) (fun c1 => P.vHash c1 (P.leavesOf r.1))
    (P.dOf x (P.leavesOf r.1)) (fun ch => P.qsMsg x ch (P.leavesOf r.1)) v

/-- The prover's messages: the corrections, the hashes of `u` and `v` at the first challenge,
the masked witness and the last message at the second challenge. -/
abbrev Msgs : Type :=
  P.L.Corr × (Fin P.kc → K) × (Fin P.kc → K) × (Fin P.R.n → F) × (Fin P.R.d → K)

/-- The honest messages on the witness `x` with the leaf strings `r` at the first challenge
`c1` and the second challenge `ch`. -/
noncomputable def msgs (x : P.R.X) (c1 : P.C1) (ch : P.R.Chal) (r : P.Leaves) : P.Msgs :=
  (P.L.corr r, P.uHash c1 r, P.vHash c1 r, P.dOf x r, P.qsMsg x ch r)

/-- The answer of an attempt on the root `r` with the salt `s` and the messages `z`: the
signature at the counter `selOf`, and nothing when no counter passes. -/
noncomputable def sigOf (r : P.B.Root) (s : P.Salt) (z : P.Msgs) (v : P.Vals) : Option P.Sig :=
  (P.selOf r v).bind fun k =>
    (P.B.openAt r (P.decode (P.c3At v k))).map fun o =>
      { salt := s
        corr := z.1
        uH := z.2.1
        d := z.2.2.2.1
        a := z.2.2.2.2
        c3 := P.c3At v k
        ctr := k
        opening := o
        hidCom := P.hidComOf (P.decode (P.c3At v k)) v }

/-- The answer of the honest attempt: the signature at the counter `selOf` with the honest
messages, and nothing when no counter passes. -/
noncomputable def signAt (x : P.R.X) (r : P.B.Root × P.Salt) (v : P.Vals) : Option P.Sig :=
  P.sigOf r.1 r.2 (P.msgs x (P.c1Of v) (P.chOf v) (P.leavesOf r.1)) v

/-- The points of an attempt with the salt `s`, the leaf seeds `seed` and the messages `z`. -/
noncomputable def zKey (y : P.R.Y) (m : M) (s : P.Salt) (seed : P.LeafIdx → P.B.Leaf)
    (z : P.Msgs) (v : P.Vals) : Fin P.nEnt → P.Key M :=
  P.entKey M y m s seed z.1 (fun _ => z.2.1) (fun _ => z.2.2.1) z.2.2.2.1 (fun _ => z.2.2.2.2) v

/-- The view of an attempt on the root `r` with the salt `s` and the messages `z` at the
values `v`: the public entries at the points of the leaf seeds of `r` and the answer, and
nothing when no counter passes. -/
noncomputable def viewAt (y : P.R.Y) (m : M) (v : P.Vals) (r : P.B.Root) (s : P.Salt)
    (z : P.Msgs) : List (P.Key M × P.Ch) × Option P.Sig :=
  match P.hidOf r v with
  | none => ([], none)
  | some i =>
    (((List.finRange P.nEnt).filter (P.pubAt (some i))).map fun e =>
      (P.zKey M y m s (fun l => P.B.leaf r l.1 l.2) z v e, v e), P.sigOf r s z v)

/-- Simulator randomness: a root, a salt and the leaf strings of the hidden leaves. -/
abbrev SimRand : Type := P.B.Root × P.Salt × (Fin P.L.τ → P.L.Str)

/-- The hidden leaves of the signer on the root `r`, and a fixed choice when no counter
passes. -/
noncomputable def hidD (r : P.B.Root) (v : P.Vals) : Hid P.L.X :=
  (P.hidOf r v).getD (Classical.arbitrary _)

/-- The leaf strings `r` with the strings `h` at the hidden leaves `i`. -/
def fillHid (i : Hid P.L.X) (r : P.Leaves) (h : Fin P.L.τ → P.L.Str) : P.Leaves := fun j x =>
  if x = i j then h j else r j x

/-- The simulated last message: the message `a'` with its constant coefficient shifted so
that the constraint check at `Δ` passes. -/
def simA (y : P.R.Y) (ch : P.R.Chal) (q : Fin P.L.N → K) (d : Fin P.R.n → F) (Δ : K)
    (a' : Fin P.R.d → K) : Fin P.R.d → K := fun t =>
  if (t : ℕ) = 0 then a' t + (P.qsRhs y ch q d Δ - ∑ u, a' u * Δ ^ (u : ℕ)) else a' t

/-- The simulated messages at the hidden leaves `i` with the leaf strings `r`: the messages
of a fixed preimage, with the last message shifted by `simA`. -/
noncomputable def simMsgs (y : P.R.Y) (i : Hid P.L.X) (c1 : P.C1) (ch : P.R.Chal)
    (r : P.Leaves) : P.Msgs :=
  (P.L.corr r, P.uHash c1 r, P.vHash c1 r, P.dOf (Classical.arbitrary P.R.X) r,
    P.simA y ch (P.L.outQ i r (P.L.corr r)) (P.dOf (Classical.arbitrary P.R.X) r) (P.L.delta i)
      (P.qsMsg (Classical.arbitrary P.R.X) ch r))

/-- The simulator: the view of the attempt on the root of its randomness, at the counter of
the signer, with the leaf strings of the root, the strings of its randomness at the hidden
leaves and the simulated messages. -/
noncomputable def simAt (y : P.R.Y) (m : M) (v : P.Vals) (s : P.SimRand) :
    List (P.Key M × P.Ch) × Option P.Sig :=
  P.viewAt M y m v s.1 s.2.1
    (P.simMsgs y (P.hidD s.1 v) (P.c1Of v) (P.chOf v)
      (P.fillHid (P.hidD s.1 v) (P.leavesOf s.1) s.2.2))

/-- The number of opened leaves. -/
abbrev nO : ℕ := Fintype.card P.LeafIdx - P.L.τ

/-- The opened leaves at the hidden leaves `i` are all leaves but `τ`. -/
theorem card_opened (i : Hid P.L.X) :
    Fintype.card {l : P.LeafIdx // l.2 ≠ i l.1} = P.nO := by
  have e : {l : P.LeafIdx // l.2 = i l.1} ≃ Fin P.L.τ :=
    { toFun := fun l => l.val.1
      invFun := fun j => ⟨⟨j, i j⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, x⟩, hx⟩; simp only at hx; subst hx; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_subtype_compl, Fintype.card_congr e, Fintype.card_fin]

/-- The enumeration of the opened leaves. -/
noncomputable def openEq (i : Hid P.L.X) : Fin P.nO ≃ {l : P.LeafIdx // l.2 ≠ i l.1} :=
  (Fintype.equivFinOfCardEq (P.card_opened i)).symm

/-- The leaf strings the verifier recomputes from the opening of `σ`. -/
def vLeaves (σ : P.Sig) : P.Leaves := fun j x =>
  P.expand (P.B.recon (P.decode σ.c3) σ.opening j x)

/-- The verifier's vector `q` of `σ`. -/
def vQ (σ : P.Sig) : Fin P.L.N → K := P.L.outQ (P.decode σ.c3) (P.vLeaves σ) σ.corr

/-- The hash of `v` the verifier recomputes at the first challenge `c1`: `H·q - Δ·ũ`. -/
def vVH (σ : P.Sig) (c1 : P.C1) : Fin P.kc → K :=
  P.hash c1 *ᵥ P.vQ σ - P.L.delta (P.decode σ.c3) • σ.uH

/-- The leaf digests of `σ` and the values read: the hidden commitments of `σ` and the
values read at the opened leaves. -/
noncomputable def vDigs (σ : P.Sig) (vs : List P.Ch) : P.LeafIdx → P.Dig := fun l =>
  if h : l.2 = P.decode σ.c3 l.1 then σ.hidCom l.1
  else ((vs[((P.openEq (P.decode σ.c3)).symm ⟨l, h⟩ : ℕ)]?).map Prod.fst).getD (σ.hidCom l.1)

/-- The digest read by the verifier. -/
noncomputable def vCom (vs : List P.Ch) : P.Dig :=
  ((vs[P.nO]?).map Prod.fst).getD (Classical.arbitrary _)

/-- The first challenge read by the verifier. -/
noncomputable def vC1 (vs : List P.Ch) : P.C1 :=
  ((vs[P.nO + 1]?).map fun c => c.2.1).getD (Classical.arbitrary _)

/-- The second challenge read by the verifier. -/
noncomputable def vCh (vs : List P.Ch) : P.R.Chal :=
  ((vs[P.nO + 2]?).map fun c => c.2.2.1).getD (Classical.arbitrary _)

/-- The next point the verifier reads after the values `vs`: the commitments of the opened
leaves, the digest, the first challenge, the second challenge at `vVH`, and the third
challenge at the counter of `σ`. -/
noncomputable def vkey (y : P.R.Y) (m : M) (σ : P.Sig) (vs : List P.Ch) : P.Key M :=
  if h : vs.length < P.nO then
    .inl (σ.salt, (P.openEq (P.decode σ.c3) ⟨vs.length, h⟩).val,
      P.B.recon (P.decode σ.c3) σ.opening (P.openEq (P.decode σ.c3) ⟨vs.length, h⟩).val.1
        (P.openEq (P.decode σ.c3) ⟨vs.length, h⟩).val.2)
  else if vs.length = P.nO then P.digKey M σ.salt (P.vDigs σ vs)
  else if vs.length = P.nO + 1 then P.c1Key M y m σ.salt (P.vCom vs) σ.corr
  else if vs.length = P.nO + 2 then P.c2Key M (P.vC1 vs) σ.uH (P.vVH σ (P.vC1 vs)) σ.d
  else P.c3Key M (P.vCh vs) σ.a σ.ctr

/-- The verifier on the values read: the third challenge read is that of `σ` and passes
`acc`, and the constraint check holds at the second challenge read and the element `Δ` of
the hidden leaves. -/
noncomputable def verify (y : P.R.Y) (σ : P.Sig) (vs : List P.Ch) : Bool :=
  (match vs[P.nO + 3]? with
    | some c => decide (c.2.2.2 = σ.c3)
    | none => false) &&
    P.acc σ.c3 &&
    (by classical exact decide (P.qsOK y (P.vCh vs) (P.vQ σ) σ.d σ.a (P.L.delta (P.decode σ.c3))))

/-! ## The Fiat–Shamir protocol -/

/-- **The Fiat–Shamir protocol of the seven-round proof.** An attempt has one commitment
entry for each leaf, the digest entry, the entries of the first two challenges and one
entry of the third challenge for each counter, all programmed; the commitments of the hidden
leaves are hidden. The signer answers at the first counter whose third challenge passes
`acc` and has an accepted opening; the simulator draws a root and answers at the same
counter. -/
@[reducible] noncomputable def protocol : Protocol where
  Stmt := P.R.Y
  Wit := P.R.X
  Msg := M
  Key := P.Key M
  Ch := P.Ch
  Sig := P.Sig
  decKey := Classical.decEq _
  Rand := P.B.Root × P.Salt
  SimRand := P.SimRand
  gen := P.R.gen.map fun x => (P.R.stmt x, x)
  μ := P.nEnt
  key y x m r v := P.keyAt M y x m r v
  key_causal y x m r v v' i h := P.entKey_causal M _ _ _ _ _ _ _ _ _ v v' i h
  key_inj y x m r v i j h := P.entKey_inj M _ _ _ _ _ _ _ _ _ v i j h
  pub _ _ _ r v := P.pubAt (P.hidOf r.1 v)
  sign _ x _ r v := P.signAt x r v
  simulate y m v s := P.simAt M y m v s
  V := P.nO + 4
  vkey := P.vkey M
  verify y _ σ vs := P.verify y σ vs

/-- The class of an oracle point: leaf commitments, the digest, and the three challenges. -/
def clsOf : P.Key M → Fin 5
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr _))) => 4

/-- The class of an entry. -/
def eclsOf : Fin P.nEnt → Fin 5 :=
  Fin.addCases (motive := fun _ => Fin 5) (Fin.addCases (motive := fun _ => Fin 5) (fun _ => 0)
    ![1, 2, 3]) (fun _ => 4)

omit [DecidableEq M] in
/-- The class of a point is the class of its entry. -/
theorem clsOf_eq (k : P.Key M) : P.clsOf M k = P.eclsOf (P.idxOf M k) := by
  rcases k with ⟨_, _, _⟩ | _ | _ | _ | ⟨_, _, _⟩ <;>
    simp [clsOf, eclsOf, idxOf, leafPos, midPos, c3Pos]

/-- The key classes of the protocol. -/
@[reducible] noncomputable def classes : (P.protocol M).Classes where
  ι := Fin 5
  cls := P.clsOf M
  ecls := P.eclsOf
  key_cls y x m r v i := by
    change P.clsOf M (P.keyAt M y x m r v i) = _
    rw [P.clsOf_eq, keyAt, P.idxOf_entKey]
  vcls j := if j.val < P.nO then 0 else if j.val = P.nO then 1 else if j.val = P.nO + 1 then 2
    else if j.val = P.nO + 2 then 3 else 4
  vkey_cls y m σ vs h := by
    change P.clsOf M (P.vkey M y m σ vs) = _
    unfold vkey
    split_ifs <;> simp_all [clsOf, digKey, c1Key, c2Key, c3Key]

end Params7

end Proto

end CatCrypt.Crypto.FiatShamirROM.VOLEitH

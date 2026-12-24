/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitH5
public import CatCryptCore.Crypto.FiatShamirROM.MPCitHPoly

/-!
# Share-level decompositions and polynomial sharing for MPC-in-the-head signatures

The five-round MPC-in-the-head signatures with polynomial (threshold) sharing follow from
`Params5.eufcma_le5`: MQOM, RYDE and Mirath in the threshold-computation-in-the-head form of
Feneuil and Rivain.

* A share-level decomposition `SDecomp`: additive shares of the parties, a public auxiliary
  value, one broadcast message and a test on the opened shares. Its privacy is conditional on
  the opened shares. `SDecomp.toDecomp5` is its five-round decomposition.
* `tcDecomp` is the share-level decomposition of a polynomial relation `PolyRel`: it
  evaluates the batched constraint polynomial on the line `w·X + r` at the points of the
  parties. Its test has threshold `d`, and its false-positive rate is the batching error of
  the relation.

## Main definitions

* `SDecomp`, `SDecomp.toDecomp5` — share-level decompositions
* `TCParams`, `tcDecomp`, `tcParams5` — the decomposition by polynomial sharing

## Main statements

* `SDecomp.toDecomp5_sound`, `SDecomp.toDecomp5_private` — soundness and privacy transfer
* `tc_thresh`, `tc_falsePos`, `tc_private` — the three properties of polynomial sharing
* `tc_eufcma_le` — EUF-CMA of the signature of a polynomial relation

## References

* T. Feneuil, M. Rivain, *Threshold computation in the head: improved framework for
  post-quantum signatures and zero-knowledge arguments*, ePrint 2023/1573.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

/-! ## Share-level decompositions -/

/-- A five-round MPC decomposition at the level of shares, with `k + 2` parties and
all-but-one opening: the public auxiliary value and the broadcast message from the preimage
and the shares of all parties, the test for the hidden party on the opened shares, the
reconstruction, and the simulator of the auxiliary value and the message from the opened
shares. -/
structure SDecomp : Type 1 where
  /-- Preimages. -/
  X : Type
  /-- Images. -/
  Y : Type
  [neX : Nonempty X]
  [decY : DecidableEq Y]
  /-- The key distribution. -/
  gen : PMF X
  /-- The map. -/
  F : X → Y
  /-- The parties are `Fin (k + 2)`. -/
  k : ℕ
  /-- Shares of a party. -/
  Share : Type
  [finShare : Fintype Share]
  [neShare : Nonempty Share]
  [decShare : DecidableEq Share]
  /-- Public auxiliary values. -/
  Aux : Type
  [decAux : DecidableEq Aux]
  /-- MPC challenges. -/
  Chal : Type
  [finChal : Fintype Chal]
  [neChal : Nonempty Chal]
  [decChal : DecidableEq Chal]
  /-- Broadcast messages. -/
  Msg : Type
  [decMsg : DecidableEq Msg]
  /-- Simulator tapes. -/
  SimTape : Type
  [finSimTape : Fintype SimTape]
  [neSimTape : Nonempty SimTape]
  /-- The auxiliary value. -/
  aux : X → (Fin (k + 2) → Share) → Aux
  /-- The broadcast message at an MPC challenge. -/
  msg : X → (Fin (k + 2) → Share) → Chal → Msg
  /-- The test for the hidden party on the opened shares. -/
  check : Y → Chal → Fin (k + 2) → (Fin (k + 1) → Share) → Aux → Msg → Bool
  /-- The reconstruction. -/
  recon : Y → (Fin (k + 2) → Share) → Aux → X
  /-- The simulator. -/
  sim : Y → Chal → Fin (k + 2) → (Fin (k + 1) → Share) → SimTape → Aux × Msg

attribute [instance] SDecomp.neX SDecomp.decY SDecomp.finShare SDecomp.neShare SDecomp.decShare
  SDecomp.decAux SDecomp.finChal SDecomp.neChal SDecomp.decChal SDecomp.decMsg
  SDecomp.finSimTape SDecomp.neSimTape

namespace SDecomp

variable (S : SDecomp)

/-- Correctness: the honest auxiliary value and message pass for every hidden party. -/
def Correct : Prop :=
  ∀ x sh ch c, S.check (S.F x) ch c (fun i => sh (c.succAbove i)) (S.aux x sh)
    (S.msg x sh ch) = true

/-- Some message passes the test for every hidden party. -/
def Pass (y : S.Y) (ch : S.Chal) (sh : Fin (S.k + 2) → S.Share) (a : S.Aux) : Prop :=
  ∃ m, ∀ c, S.check y ch c (fun i => sh (c.succAbove i)) a m = true

/-- False-positive rate `p` over the MPC challenge. -/
def FalsePos (p : ℝ≥0∞) : Prop :=
  ∀ y sh a, S.F (S.recon y sh a) ≠ y →
    (PMF.uniformFintype S.Chal).toOuterMeasure {ch | S.Pass y ch sh a} ≤ p

/-- Threshold `t`: a message that passes for more than `t` hidden parties passes for all. -/
def Thresh (t : ℕ) : Prop :=
  ∀ y ch (sh : Fin (S.k + 2) → S.Share) a m,
    t < (Finset.univ.filter fun c => S.check y ch c (fun i => sh (c.succAbove i)) a m =
      true).card → ∀ c, S.check y ch c (fun i => sh (c.succAbove i)) a m = true

/-- Privacy conditional on the opened shares: for a uniform share of the hidden party, the
auxiliary value and the message have the distribution of the simulated ones. -/
def Private : Prop :=
  ∀ x ch c (o : Fin (S.k + 1) → S.Share),
    (PMF.uniformFintype S.Share).map (fun s =>
      (S.aux x (Fin.insertNth (α := fun _ => S.Share) c s o),
        S.msg x (Fin.insertNth (α := fun _ => S.Share) c s o) ch)) =
    (PMF.uniformFintype S.SimTape).map (S.sim (S.F x) ch c o)

/-- The five-round decomposition of a share-level decomposition: the view of a party is its
share with the auxiliary value, and the test checks that the opened views agree on it. -/
def toDecomp5 : Decomp5 where
  X := S.X
  Y := S.Y
  gen := S.gen
  F := S.F
  K := S.k + 1
  View := S.Share × S.Aux
  Chal := S.Chal
  Msg := S.Msg
  Tape := Fin (S.k + 2) → S.Share
  SimTape := (Fin (S.k + 1) → S.Share) × S.SimTape
  views x t j := (t j, S.aux x t)
  msgs x t ch _ := S.msg x t ch
  check y ch c o m := decide (∀ i, (o i).2 = (o 0).2) && decide (∀ j, m j = m 0) &&
    S.check y ch c (fun i => (o i).1) (o 0).2 (m 0)
  recon y v := S.recon y (fun j => (v j).1) (v 0).2
  sim y ch c s := (fun i => (s.1 i, (S.sim y ch c s.1 s.2).1), fun _ => (S.sim y ch c s.1 s.2).2)
  OpenEnc := Fin (S.k + 1) → S.Share × S.Aux
  openEnc x t c i := (t (c.succAbove i), S.aux x t)
  simOpenEnc y ch c s i := (s.1 i, (S.sim y ch c s.1 s.2).1)
  openDec _ o := o
  openDec_openEnc _ _ _ _ := rfl
  openDec_simOpenEnc _ _ _ _ _ := rfl

/-- Correctness of the five-round form. -/
theorem toDecomp5_correct (hC : S.Correct) : S.toDecomp5.Correct := by
  intro x t ch c
  simp [toDecomp5, hC x t ch c]

/-- Soundness of the five-round form, for at least three parties: views that pass for every
hidden party agree on the auxiliary value, and views that disagree on it pass for at most
one hidden party. -/
theorem toDecomp5_sound {p : ℝ≥0∞} {t : ℕ} (hk : 1 ≤ S.k) (ht : 1 ≤ t)
    (hF : S.FalsePos p) (hT : S.Thresh t) : S.toDecomp5.Sound p t := by
  have key : ∀ (f : Fin (S.k + 2) → S.Aux) (c1 c2 : Fin (S.k + 2)), c1 ≠ c2 →
      (∀ i, f (c1.succAbove i) = f (c1.succAbove 0)) →
      (∀ i, f (c2.succAbove i) = f (c2.succAbove 0)) → ∀ j, f j = f 0 := by
    intro f c1 c2 h12 h1 h2
    have hA : ∀ j, j ≠ c1 → f j = f (c1.succAbove 0) := by
      intro j hj
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact h1 i
    have hB : ∀ j, j ≠ c2 → f j = f (c2.succAbove 0) := by
      intro j hj
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact h2 i
    obtain ⟨j3, h3a, h3b⟩ : ∃ j, j ≠ c1 ∧ j ≠ c2 := by
      by_contra hn
      have hj : ∀ j, j = c1 ∨ j = c2 := fun j => by
        by_contra h
        exact hn ⟨j, by grind, by grind⟩
      have hsub : (Finset.univ : Finset (Fin (S.k + 2))) ⊆ {c1, c2} := fun j _ => by
        rcases hj j with h | h <;> simp [h]
      have h3 := Finset.card_le_card hsub
      have h4 := Finset.card_le_two (a := c1) (b := c2)
      simp only [Finset.card_univ, Fintype.card_fin] at h3
      omega
    have hx : f (c1.succAbove 0) = f (c2.succAbove 0) := by
      rw [← hA j3 h3a, ← hB j3 h3b]
    have hall : ∀ j, f j = f (c1.succAbove 0) := by
      intro j
      by_cases hj : j = c1
      · subst hj
        rw [hB _ h12, hx]
      · exact hA j hj
    intro j
    rw [hall j, hall 0]
  have hne : (0 : Fin (S.k + 2)) ≠ Fin.last (S.k + 1) := by
    simp [Fin.ext_iff]
  refine ⟨fun y v hv => ?_, fun y ch v m h (c : Fin (S.k + 2)) => ?_⟩
  · refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) (hF y (fun j => (v j).1) (v 0).2 hv)
    rintro ch ⟨m, hm⟩
    have hm' : ∀ c : Fin (S.k + 2), ((∀ i, (v (c.succAbove i)).2 = (v (c.succAbove 0)).2) ∧
        ∀ j, m j = m 0) ∧
        S.check y ch c (fun i => (v (c.succAbove i)).1) (v (c.succAbove 0)).2 (m 0) = true := by
      intro c
      have h := hm c
      simp only [toDecomp5, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
    have hall := key (fun j => (v j).2) 0 (Fin.last _) hne (hm' 0).1.1 (hm' _).1.1
    refine ⟨m 0, fun c => ?_⟩
    have e : (v (c.succAbove 0)).2 = (v 0).2 := hall _
    have := (hm' c).2
    rw [e] at this
    exact this
  · have hcard : 1 < (Finset.univ.filter fun c : Fin (S.k + 2) => S.toDecomp5.check y ch c
        (fun i => v (c.succAbove i)) m = true).card := lt_of_le_of_lt ht h
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.mp hcard
    have hm' : ∀ c : Fin (S.k + 2), S.toDecomp5.check y ch c (fun i => v (c.succAbove i)) m = true →
        ((∀ i, (v (c.succAbove i)).2 = (v (c.succAbove 0)).2) ∧ ∀ j, m j = m 0) ∧
        S.check y ch c (fun i => (v (c.succAbove i)).1) (v (c.succAbove 0)).2 (m 0) = true := by
      intro c hc
      simp only [toDecomp5, Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc
    have hc1' := hm' c1 (Finset.mem_filter.mp hc1).2
    have hc2' := hm' c2 (Finset.mem_filter.mp hc2).2
    have hall := key (fun j => (v j).2) c1 c2 h12 hc1'.1.1 hc2'.1.1
    have hS := hT y ch (fun j => (v j).1) (v 0).2 (m 0) (lt_of_lt_of_le h
      (Finset.card_le_card fun (c' : Fin (S.k + 2)) hc' => by
        have h3 := hm' c' (Finset.mem_filter.mp hc').2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have e : (v (c'.succAbove 0)).2 = (v 0).2 := hall _
        have h4 := h3.2
        rw [e] at h4
        exact h4)) c
    have e : (v (c.succAbove 0)).2 = (v 0).2 := hall _
    simp only [toDecomp5, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun i => (hall _).trans (hall _).symm, hc1'.1.2⟩, ?_⟩
    rw [e]
    exact hS

/-- Privacy of the five-round form: the tape is the product of the opened shares and the
share of the hidden party. -/
theorem toDecomp5_private (hP : S.Private) : S.toDecomp5.Private := by
  intro x ch c
  let e : (Fin (S.k + 2) → S.Share) ≃ (Fin (S.k + 1) → S.Share) × S.Share :=
    (Fin.insertNthEquiv (fun _ => S.Share) c).symm.trans (Equiv.prodComm _ _)
  have h1 : PMF.uniformFintype (Fin (S.k + 2) → S.Share) =
      (PMF.uniformFintype ((Fin (S.k + 1) → S.Share) × S.Share)).map e.symm :=
    (PMF.uniformFintype_map_equiv e.symm).symm
  change PMF.map (fun t : Fin (S.k + 2) → S.Share =>
      (((fun i => (t (c.succAbove i), S.aux x t)) : Fin (S.k + 1) → S.Share × S.Aux),
        (fun _ => S.msg x t ch : Fin (S.k + 2) → S.Msg)))
      (PMF.uniformFintype (Fin (S.k + 2) → S.Share)) =
    PMF.map (S.toDecomp5.sim (S.F x) ch c)
      (PMF.uniformFintype ((Fin (S.k + 1) → S.Share) × S.SimTape))
  rw [h1, PMF.map_comp]
  refine Eq.trans (congrArg (fun g => PMF.map g
    (PMF.uniformFintype ((Fin (S.k + 1) → S.Share) × S.Share))) ?_)
    (PMF.map_uniform_prod_dep_congr
    (fun (o : Fin (S.k + 1) → S.Share) (am : S.Aux × S.Msg) =>
      (((fun i => (o i, am.1)) : Fin (S.k + 1) → S.Share × S.Aux),
        (fun _ => am.2 : Fin (S.k + 2) → S.Msg))) (fun o => hP x ch c o))
  funext p
  have hp : e.symm p = Fin.insertNth c p.2 p.1 := rfl
  simp only [Function.comp_apply, hp]
  refine Prod.ext (funext fun i => Prod.ext ?_ rfl) rfl
  grind [Fin.insertNth_apply_succAbove]

end SDecomp

/-! ## Polynomials of bounded degree -/

section Helpers

variable {K : Type} [Field K]

open Polynomial

/-- A polynomial of degree below `n` is the sum of its monomials of degree below `n`. -/
private theorem eq_sum_of_degree_lt {n : ℕ} (Q : K[X]) (h : Q.degree < n) :
    Q = ∑ t : Fin n, C (Q.coeff t) * X ^ (t : ℕ) := by
  by_cases hQ : Q = 0
  · subst hQ
    simp
  · have hn : Q.natDegree < n := (natDegree_lt_iff_degree_lt hQ).mpr h
    conv_lhs => rw [as_sum_range' Q n hn]
    rw [Finset.sum_range (fun i => monomial i (Q.coeff i))]
    simp [C_mul_X_pow_eq_monomial]

/-- A sum of polynomials of degree below `d` has degree below `d`. -/
private theorem degree_sum_lt' {ι : Type} (s : Finset ι) (f : ι → K[X]) (d : ℕ)
    (h : ∀ i ∈ s, (f i).degree < d) : (∑ i ∈ s, f i).degree < d :=
  lt_of_le_of_lt (degree_sum_le s f) ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr h)

/-- A polynomial of degree at most `d` with vanishing coefficient of degree `d` has degree
below `d`. -/
private theorem degree_lt_of_coeff_zero {P : K[X]} {d : ℕ} (h1 : P.natDegree ≤ d)
    (h2 : P.coeff d = 0) : P.degree < d := by
  by_contra hcon
  have hle : P.degree ≤ d := degree_le_of_natDegree_le h1
  have h3 : P.degree = d := le_antisymm hle (not_lt.mp hcon)
  have hP : P ≠ 0 := by
    rintro rfl
    simp at h3
  have h4 : P.natDegree = d := natDegree_eq_of_degree_eq_some h3
  exact (leadingCoeff_ne_zero.mpr hP) (by rw [leadingCoeff, h4]; exact h2)

/-- The product of a linear factor with a polynomial of degree below `d - 1` has degree below
`d`. -/
private theorem degree_mul_sum_lt (e : K) (d : ℕ) (u : Fin (d - 1) → K) :
    ((X - C e) * ∑ t : Fin (d - 1), C (u t) * X ^ (t : ℕ)).degree < (d : WithBot ℕ) := by
  cases d with
  | zero =>
    simp_all
  | succ d =>
    by_cases hU : (∑ t : Fin (d + 1 - 1), C (u t) * X ^ (t : ℕ)) = 0
    · rw [hU]
      simp
    · have h1 := degree_sum_fin_lt u
      have h2 : (∑ t : Fin (d + 1 - 1), C (u t) * X ^ (t : ℕ)).natDegree < d :=
        (natDegree_lt_iff_degree_lt hU).mpr h1
      rw [degree_mul, degree_X_sub_C, degree_eq_natDegree hU]
      exact_mod_cast (by omega : 1 + _ < d + 1)

/-- A polynomial of degree below `d` with a root at `e` is the product of `X - e` and a
polynomial of degree below `d - 1`. -/
private theorem root_div (N : K[X]) (e : K) (d : ℕ) (hN : N.eval e = 0) (hd : N.degree < d) :
    ∃ w : Fin (d - 1) → K, N = (X - C e) * ∑ t : Fin (d - 1), C (w t) * X ^ (t : ℕ) := by
  have hmul : (X - C e) * (N /ₘ (X - C e)) = N := mul_divByMonic_eq_iff_isRoot.mpr hN
  refine ⟨fun t => (N /ₘ (X - C e)).coeff t, ?_⟩
  have hQ : (N /ₘ (X - C e)).degree < ((d - 1 : ℕ) : WithBot ℕ) := by
    by_cases h0 : N /ₘ (X - C e) = 0
    · rw [h0]
      exact WithBot.bot_lt_coe _
    · have hN0 : N ≠ 0 := by
        rw [← hmul]
        exact mul_ne_zero (X_sub_C_ne_zero e) h0
      have h1 : N.natDegree < d := (natDegree_lt_iff_degree_lt hN0).mpr hd
      have h2 : N.natDegree = 1 + (N /ₘ (X - C e)).natDegree := by
        conv_lhs => rw [← hmul]
        rw [natDegree_mul (X_sub_C_ne_zero e) h0, natDegree_X_sub_C]
      exact (natDegree_lt_iff_degree_lt h0).mp (by omega)
  have h3 := eq_sum_of_degree_lt _ hQ
  rw [← h3, hmul]

end Helpers

section Poly

variable (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra F K]

/-! ## The decomposition by polynomial sharing -/

/-- The parties of a polynomial sharing: `k + 2` distinct evaluation points of `K`. -/
structure TCParams where
  /-- The parties are `Fin (k + 2)`. -/
  k : ℕ
  /-- The evaluation point of a party. -/
  pt : Fin (k + 2) → K
  /-- The points are distinct. -/
  pt_inj : Function.Injective pt

variable {F K} (R : PolyRel F K) (E : TCParams K)

/-- A share: a share of the witness over `F` and the coefficients of a mask polynomial of
degree below `d - 1` over `K`. -/
abbrev TCShare := (Fin R.n → F) × (Fin (R.d - 1) → K)

/-- The witness of the shares and the auxiliary value, over `K`. -/
def tcWit {N : ℕ} (sh : Fin N → TCShare R) (a : Fin R.n → F) : Fin R.n → K :=
  fun i => algebraMap F K (a i + ∑ j, (sh j).1 i)

/-- The constant term of the line: `-∑_j e_j·r_j`. -/
def tcOff (sh : Fin (E.k + 2) → TCShare R) : Fin R.n → K :=
  fun i => -∑ j, E.pt j * algebraMap F K ((sh j).1 i)

/-- The mask polynomial `∑_j (X - e_j)·U_j(X)`, of degree below `d`. -/
noncomputable def tcMask (sh : Fin (E.k + 2) → TCShare R) : Polynomial K :=
  ∑ j, (Polynomial.X - Polynomial.C (E.pt j)) *
    ∑ t : Fin (R.d - 1), Polynomial.C ((sh j).2 t) * Polynomial.X ^ (t : ℕ)

/-- The point of the line at the hidden party `c`, from the opened shares. -/
def tcPAt (c : Fin (E.k + 2)) (o : Fin (E.k + 1) → TCShare R) (a : Fin R.n → F) :
    Fin R.n → K :=
  fun i => E.pt c * algebraMap F K (a i) +
    ∑ j, (E.pt c - E.pt (c.succAbove j)) * algebraMap F K ((o j).1 i)

/-- The value of the mask polynomial at the hidden party `c`, from the opened shares. -/
def tcMAt (c : Fin (E.k + 2)) (o : Fin (E.k + 1) → TCShare R) : K :=
  ∑ j, (E.pt c - E.pt (c.succAbove j)) * ∑ t : Fin (R.d - 1), (o j).2 t * E.pt c ^ (t : ℕ)

/-- The value at `e` of the polynomial with coefficients `m`. -/
def tcQAt (m : Fin R.d → K) (e : K) : K := ∑ t : Fin R.d, m t * e ^ (t : ℕ)

/-- The share-level decomposition of a polynomial relation. The witness is shared additively
with a public offset, the broadcast message is the masked batched constraint polynomial on
the line `w·X + r`, and the test for the hidden party `c` compares its value at the point
of `c` with the value computed from the opened shares. -/
noncomputable def tcDecomp : SDecomp where
  X := R.X
  Y := R.Y
  gen := R.gen
  F := R.stmt
  k := E.k
  Share := TCShare R
  Aux := Fin R.n → F
  Chal := R.Chal
  Msg := Fin R.d → K
  SimTape := (Fin R.n → F) × (Fin (R.d - 1) → K)
  aux x sh := fun i => R.enc x i - ∑ j, (sh j).1 i
  msg x sh ch := fun t =>
    (R.checkPoly (R.stmt x) ch (tcWit R sh fun i => R.enc x i - ∑ j, (sh j).1 i) (tcOff R E sh) +
      tcMask R E sh).coeff t
  check y ch c o a m :=
    decide (tcQAt R m (E.pt c) = R.resAt y ch (E.pt c) (tcPAt R E c o a) + tcMAt R E c o)
  recon y sh a := R.dec y fun i => a i + ∑ j, (sh j).1 i
  sim y ch c o s := (s.1, fun t =>
    (Polynomial.C (R.resAt y ch (E.pt c) (tcPAt R E c o s.1) + tcMAt R E c o) +
      (Polynomial.X - Polynomial.C (E.pt c)) *
        ∑ u : Fin (R.d - 1), Polynomial.C (s.2 u) * Polynomial.X ^ (u : ℕ)).coeff t)

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The value at the hidden party's point of the line and mask polynomial, from the opened
shares. -/
theorem tc_eval (y : R.Y) (ch : R.Chal) (sh : Fin (E.k + 2) → TCShare R) (a : Fin R.n → F)
    (c : Fin (E.k + 2)) :
    R.resAt y ch (E.pt c) (tcPAt R E c (fun i => sh (c.succAbove i)) a) +
      tcMAt R E c (fun i => sh (c.succAbove i)) =
    (R.checkPoly y ch (tcWit R sh a) (tcOff R E sh)).eval (E.pt c) +
      (tcMask R E sh).eval (E.pt c) := by
  have hP : tcPAt R E c (fun i => sh (c.succAbove i)) a =
      fun i => tcWit R sh a i * E.pt c + tcOff R E sh i := by
    funext i
    have h1 := Fin.sum_univ_succAbove
      (fun j => (E.pt c - E.pt j) * algebraMap F K ((sh j).1 i)) c
    have h2 : ∑ j, (E.pt c - E.pt j) * algebraMap F K ((sh j).1 i) =
        E.pt c * ∑ j, algebraMap F K ((sh j).1 i) -
          ∑ j, E.pt j * algebraMap F K ((sh j).1 i) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [tcPAt, tcWit, tcOff, map_add, map_sum]
    simp only [sub_self, zero_mul, zero_add] at h1
    linear_combination h2 - h1
  have hM : tcMAt R E c (fun i => sh (c.succAbove i)) = (tcMask R E sh).eval (E.pt c) := by
    have h1 := Fin.sum_univ_succAbove (fun j => (E.pt c - E.pt j) *
      ∑ t : Fin (R.d - 1), (sh j).2 t * E.pt c ^ (t : ℕ)) c
    simp only [sub_self, zero_mul, zero_add] at h1
    simp only [tcMAt, tcMask, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
    rw [h1]
  rw [hP, R.eval_checkPoly, hM]

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The batched constraint polynomial has degree below `d` when its batched value is zero. -/
theorem tc_checkPoly_degree_lt (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K)
    (h : ∑ l, R.coef ch l * R.resid y w l = 0) : (R.checkPoly y ch w r).degree < R.d :=
  degree_lt_of_coeff_zero (R.natDegree_checkPoly_le y ch w r) (by rw [R.coeff_checkPoly]; exact h)


omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The mask polynomial has degree below `d`. -/
theorem tcMask_degree_lt (sh : Fin (E.k + 2) → TCShare R) : (tcMask R E sh).degree < R.d :=
  degree_sum_lt' _ _ _ fun _ _ => degree_mul_sum_lt _ _ _

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The value of the polynomial with coefficients `m` is `tcQAt`. -/
theorem tcQAt_eq (m : Fin R.d → K) (e : K) :
    tcQAt R m e = (∑ t : Fin R.d, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ)).eval e := by
  simp [tcQAt, Polynomial.eval_finsetSum]

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- For a polynomial of degree below `d`, `tcQAt` of its coefficients is its value. -/
theorem tcQAt_coeff (Q : Polynomial K) (h : Q.degree < R.d) (e : K) :
    tcQAt R (fun t => Q.coeff t) e = Q.eval e := by
  rw [tcQAt_eq]
  exact congrArg (Polynomial.eval e) (eq_sum_of_degree_lt Q h).symm

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- A polynomial of degree below `d` that agrees with the batched constraint polynomial at
more than `d` points is equal to it, and the batched value of the constraints is zero. -/
theorem tc_checkPoly_eq_of_agree (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K) {Q : Polynomial K}
    (hQ : Q.degree < R.d) (s : Finset K) (hs : R.d < s.card)
    (h : ∀ e ∈ s, Q.eval e = (R.checkPoly y ch w r).eval e) :
    Q = R.checkPoly y ch w r ∧ ∑ l, R.coef ch l * R.resid y w l = 0 := by
  have hQc : Q = R.checkPoly y ch w r := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s ?_ h
    have h1 : (Q - R.checkPoly y ch w r).degree ≤ R.d :=
      (Polynomial.degree_sub_le _ _).trans (max_le hQ.le
        (Polynomial.degree_le_of_natDegree_le (R.natDegree_checkPoly_le y ch w r)))
    exact h1.trans_lt (by exact_mod_cast hs)
  refine ⟨hQc, ?_⟩
  rw [← R.coeff_checkPoly y ch w r, ← hQc]
  exact Polynomial.coeff_eq_zero_of_degree_lt hQ

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- A message that passes at more than `d` hidden parties is the masked batched constraint
polynomial, and the batched value of the constraints at the witness is zero. -/
theorem tc_agree (y : R.Y) (ch : R.Chal) (sh : Fin (E.k + 2) → TCShare R) (a : Fin R.n → F)
    (m : Fin R.d → K) (S : Finset (Fin (E.k + 2))) (hS : R.d < S.card)
    (h : ∀ c ∈ S, tcQAt R m (E.pt c) =
      R.resAt y ch (E.pt c) (tcPAt R E c (fun i => sh (c.succAbove i)) a) +
        tcMAt R E c (fun i => sh (c.succAbove i))) :
    (∑ t : Fin R.d, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ) =
      R.checkPoly y ch (tcWit R sh a) (tcOff R E sh) + tcMask R E sh) ∧
    ∑ l, R.coef ch l * R.resid y (tcWit R sh a) l = 0 := by
  classical
  have hdeg : (∑ t : Fin R.d, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ) -
      tcMask R E sh).degree < R.d :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt (Polynomial.degree_sum_fin_lt m) (tcMask_degree_lt R E sh))
  have hcard : R.d < (S.image E.pt).card := by
    rw [Finset.card_image_of_injective _ E.pt_inj]
    exact hS
  have key := tc_checkPoly_eq_of_agree R y ch (tcWit R sh a) (tcOff R E sh) hdeg (S.image E.pt)
    hcard (fun e he => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
      rw [Polynomial.eval_sub, ← tcQAt_eq, h c hc, tc_eval]; ring)
  refine ⟨?_, key.2⟩
  rw [← key.1]
  ring

/-- Correctness of polynomial sharing. -/
theorem tc_correct (hC : R.Complete) : (tcDecomp R E).Correct := by
  intro x sh ch c
  have hw : tcWit R sh (fun i => R.enc x i - ∑ j, (sh j).1 i) =
      fun i => algebraMap F K (R.enc x i) := by
    funext i
    simp [tcWit]
  have h0 : ∑ l, R.coef ch l * R.resid (R.stmt x)
      (tcWit R sh (fun i => R.enc x i - ∑ j, (sh j).1 i)) l = 0 := by
    rw [hw, hC x]
    simp
  have hdeg := lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt (tc_checkPoly_degree_lt R (R.stmt x) ch _ (tcOff R E sh) h0)
      (tcMask_degree_lt R E sh))
  change decide (tcQAt R (fun t => (R.checkPoly (R.stmt x) ch
    (tcWit R sh fun i => R.enc x i - ∑ j, (sh j).1 i) (tcOff R E sh) + tcMask R E sh).coeff t)
    (E.pt c) = _) = true
  apply decide_eq_true
  rw [tcQAt_coeff R _ hdeg, Polynomial.eval_add]
  exact (tc_eval R E _ ch sh _ c).symm

/-- The test of polynomial sharing has threshold `d`. -/
theorem tc_thresh : (tcDecomp R E).Thresh R.d := by
  intro y ch sh a (m : Fin R.d → K) h c
  have hq := (tc_agree R E y ch sh a m _ h
    (fun c' hc' => of_decide_eq_true (Finset.mem_filter.mp hc').2)).1
  apply decide_eq_true
  rw [tcQAt_eq, hq, Polynomial.eval_add]
  exact (tc_eval R E y ch sh a c).symm

/-- The false-positive rate of polynomial sharing is the batching error. -/
theorem tc_falsePos {p : ℝ≥0∞} (hA : R.ArithSound) (hB : R.BatchErr p) (hd : R.d < E.k + 2) :
    (tcDecomp R E).FalsePos p := by
  intro y sh a hne
  have hv : R.resid y (tcWit R sh a) ≠ 0 := fun h0 => hne (hA y _ h0)
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_) (hB _ hv)
  rintro ch ⟨m, hm⟩
  exact (tc_agree R E y ch sh a m Finset.univ (by simpa using hd)
    (fun c _ => of_decide_eq_true (hm c))).2

/-- A shear `(a, b) ↦ (f a, b + W a)` of a uniform pair preserves the image distribution. -/
theorem uniform_map_shear {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [AddCommGroup β] (f : α ≃ α) (W : α → β) (Ψ : α × β → γ) :
    (PMF.uniformFintype (α × β)).map (fun p => Ψ (f p.1, p.2 + W p.1)) =
      (PMF.uniformFintype (α × β)).map Ψ := by
  let e : α × β ≃ α × β :=
    { toFun := fun p => (f p.1, p.2 + W p.1)
      invFun := fun q => (f.symm q.1, q.2 - W (f.symm q.1))
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have h := PMF.uniformFintype_map_equiv e
  calc _ = ((PMF.uniformFintype (α × β)).map e).map Ψ := by rw [PMF.map_comp]; rfl
    _ = _ := by rw [h]

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [Algebra F K] in
/-- The sum of the first components of the shares, with the hidden party's share inserted. -/
theorem tc_sum_insert (c : Fin (E.k + 2)) (s : TCShare R) (o : Fin (E.k + 1) → TCShare R)
    (i : Fin R.n) :
    ∑ j, ((Fin.insertNth (α := fun _ => TCShare R) c s o) j).1 i = s.1 i + ∑ j, (o j).1 i := by
  simp [Fin.sum_univ_succAbove _ c]

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The offset of the line, with the hidden party's share inserted. -/
theorem tcOff_insert (c : Fin (E.k + 2)) (s : TCShare R) (o : Fin (E.k + 1) → TCShare R)
    (i : Fin R.n) :
    tcOff R E (Fin.insertNth (α := fun _ => TCShare R) c s o) i =
      -(E.pt c * algebraMap F K (s.1 i) +
        ∑ j, E.pt (c.succAbove j) * algebraMap F K ((o j).1 i)) := by
  simp [tcOff, Fin.sum_univ_succAbove _ c]

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [Algebra F K] [Field F] in
/-- The mask polynomial, with the hidden party's share inserted. -/
theorem tcMask_insert (c : Fin (E.k + 2)) (s : TCShare R) (o : Fin (E.k + 1) → TCShare R) :
    tcMask R E (Fin.insertNth (α := fun _ => TCShare R) c s o) =
      (Polynomial.X - Polynomial.C (E.pt c)) *
        ∑ t : Fin (R.d - 1), Polynomial.C (s.2 t) * Polynomial.X ^ (t : ℕ) +
      ∑ j, (Polynomial.X - Polynomial.C (E.pt (c.succAbove j))) *
        ∑ t : Fin (R.d - 1), Polynomial.C ((o j).2 t) * Polynomial.X ^ (t : ℕ) := by
  simp [tcMask, Fin.sum_univ_succAbove _ c]

omit [Fintype K] [DecidableEq K] in
/-- Subtracting the value at a point keeps the degree below `d`. -/
theorem sub_C_eval_degree_lt (Q : Polynomial K) (e : K) (d : ℕ) (h : Q.degree < d) :
    (Q - Polynomial.C (Q.eval e)).degree < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Q = 0 := by simpa using h
    simp [this]
  · exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
      (max_lt h (lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hd)))

/-- Privacy of polynomial sharing: the offset is uniform, and the masked polynomial is
uniform among the polynomials of degree below `d` with its value at the hidden point. -/
theorem tc_private (hC : R.Complete) : (tcDecomp R E).Private := by
  refine fun (x : R.X) (ch : R.Chal) (c : Fin (E.k + 2)) (o : Fin (E.k + 1) → TCShare R) => ?_
  let f : (Fin R.n → F) ≃ (Fin R.n → F) :=
    { toFun := fun s1 i => R.enc x i - (s1 i + ∑ j, (o j).1 i)
      invFun := fun t i => R.enc x i - t i - ∑ j, (o j).1 i
      left_inv := fun s1 => by funext i; ring
      right_inv := fun t => by funext i; ring }
  have key : ∀ s1 : Fin R.n → F, ∃ w : Fin (R.d - 1) → K, ∀ s2 : Fin (R.d - 1) → K,
      R.checkPoly (R.stmt x) ch
        (tcWit R (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o)
          fun i => R.enc x i - ∑ j, ((Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o) j).1 i)
        (tcOff R E (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o)) +
      tcMask R E (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o) =
      Polynomial.C (R.resAt (R.stmt x) ch (E.pt c) (tcPAt R E c o (f s1)) + tcMAt R E c o) +
        (Polynomial.X - Polynomial.C (E.pt c)) *
          ∑ u : Fin (R.d - 1), Polynomial.C ((s2 + w) u) * Polynomial.X ^ (u : ℕ) := by
    intro s1
    have hwit : ∀ s2 : Fin (R.d - 1) → K,
        tcWit R (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o)
          (fun i => R.enc x i - ∑ j, ((Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o) j).1 i)
          = fun i => algebraMap F K (R.enc x i) := by
      intro s2
      funext i
      simp [tcWit]
    have hoff : ∀ s2 : Fin (R.d - 1) → K,
        tcOff R E (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o) = fun i =>
          -(E.pt c * algebraMap F K (s1 i) +
            ∑ j, E.pt (c.succAbove j) * algebraMap F K ((o j).1 i)) := by
      intro s2
      funext i
      exact tcOff_insert R E c (s1, s2) o i
    have hQ : ∀ s2 : Fin (R.d - 1) → K,
        R.checkPoly (R.stmt x) ch
          (tcWit R (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o)
            fun i => R.enc x i -
              ∑ j, ((Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o) j).1 i)
          (tcOff R E (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o)) +
        tcMask R E (Fin.insertNth (α := fun _ => TCShare R) c (s1, s2) o) =
        (R.checkPoly (R.stmt x) ch (fun i => algebraMap F K (R.enc x i)) (fun i =>
          -(E.pt c * algebraMap F K (s1 i) +
            ∑ j, E.pt (c.succAbove j) * algebraMap F K ((o j).1 i)))) +
        ((Polynomial.X - Polynomial.C (E.pt c)) *
          ∑ t : Fin (R.d - 1), Polynomial.C (s2 t) * Polynomial.X ^ (t : ℕ) +
        ∑ j, (Polynomial.X - Polynomial.C (E.pt (c.succAbove j))) *
          ∑ t : Fin (R.d - 1), Polynomial.C ((o j).2 t) * Polynomial.X ^ (t : ℕ)) := by
      intro s2
      rw [hwit, hoff]
      congr 1
      exact tcMask_insert R E c (s1, s2) o
    have hU : ∀ u v : Fin (R.d - 1) → K,
        ∑ t, Polynomial.C ((u + v) t) * Polynomial.X ^ (t : ℕ) =
          ∑ t, Polynomial.C (u t) * Polynomial.X ^ (t : ℕ) +
            ∑ t, Polynomial.C (v t) * Polynomial.X ^ (t : ℕ) := by
      intro u v
      simp [add_mul, Finset.sum_add_distrib]
    have hPdeg : (R.checkPoly (R.stmt x) ch (fun i => algebraMap F K (R.enc x i)) (fun i =>
        -(E.pt c * algebraMap F K (s1 i) +
          ∑ j, E.pt (c.succAbove j) * algebraMap F K ((o j).1 i)))).degree < R.d :=
      tc_checkPoly_degree_lt R (R.stmt x) ch _ _ (by simp [hC x])
    have hMdeg : (∑ j, (Polynomial.X - Polynomial.C (E.pt (c.succAbove j))) *
          ∑ t : Fin (R.d - 1), Polynomial.C ((o j).2 t) * Polynomial.X ^ (t : ℕ)).degree <
        (R.d : WithBot ℕ) :=
      degree_sum_lt' _ _ _ fun _ _ => degree_mul_sum_lt _ _ _
    have hV : R.resAt (R.stmt x) ch (E.pt c) (tcPAt R E c o (f s1)) + tcMAt R E c o =
        ((R.checkPoly (R.stmt x) ch (fun i => algebraMap F K (R.enc x i)) (fun i =>
          -(E.pt c * algebraMap F K (s1 i) +
            ∑ j, E.pt (c.succAbove j) * algebraMap F K ((o j).1 i)))) +
          ∑ j, (Polynomial.X - Polynomial.C (E.pt (c.succAbove j))) *
            ∑ t : Fin (R.d - 1), Polynomial.C ((o j).2 t) * Polynomial.X ^ (t : ℕ)).eval
              (E.pt c) := by
      have h0 := tc_eval R E (R.stmt x) ch (Fin.insertNth (α := fun _ => TCShare R) c (s1, 0) o)
        (fun i => R.enc x i - ∑ j, ((Fin.insertNth (α := fun _ => TCShare R) c (s1, 0) o) j).1 i)
        c
      have ha : (fun i => R.enc x i -
          ∑ j, ((Fin.insertNth (α := fun _ => TCShare R) c (s1, 0) o) j).1 i) = f s1 := by
        funext i
        exact congrArg (fun z => R.enc x i - z) (tc_sum_insert R E c (s1, 0) o i)
      have h1 := congrArg (Polynomial.eval (E.pt c)) (hQ 0)
      rw [Polynomial.eval_add] at h1
      have h2 := h0.trans h1
      have hs : (fun i => (Fin.insertNth (α := fun _ => TCShare R) c (s1, 0) o) (c.succAbove i)) =
          o := by
        funext i
        exact Fin.insertNth_apply_succAbove c _ _ i
      simp only [hs, ha] at h2
      simpa using h2
    set P := R.checkPoly (R.stmt x) ch (fun i => algebraMap F K (R.enc x i)) (fun i =>
      -(E.pt c * algebraMap F K (s1 i) +
        ∑ j, E.pt (c.succAbove j) * algebraMap F K ((o j).1 i))) with hP
    set Mo := ∑ j, (Polynomial.X - Polynomial.C (E.pt (c.succAbove j))) *
      ∑ t : Fin (R.d - 1), Polynomial.C ((o j).2 t) * Polynomial.X ^ (t : ℕ) with hMo
    set V := R.resAt (R.stmt x) ch (E.pt c) (tcPAt R E c o (f s1)) + tcMAt R E c o with hVd
    have hdeg : (P + Mo).degree < (R.d : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hPdeg hMdeg)
    have hN := sub_C_eval_degree_lt (P + Mo) (E.pt c) R.d hdeg
    rw [← hV] at hN
    obtain ⟨w, hw⟩ := root_div (P + Mo - Polynomial.C V) (E.pt c) R.d (by simp [hV]) hN
    refine ⟨w, fun s2 => ?_⟩
    rw [hQ s2, hU]
    linear_combination hw
  choose W hW using key
  have hfun : (fun s : TCShare R => ((tcDecomp R E).aux x
      (Fin.insertNth (α := fun _ => TCShare R) c s o),
      (tcDecomp R E).msg x (Fin.insertNth (α := fun _ => TCShare R) c s o) ch)) =
      fun p => (tcDecomp R E).sim (R.stmt x) ch c o (f p.1, p.2 + W p.1) := by
    funext s
    obtain ⟨s1, s2⟩ := s
    refine Prod.ext ?_ ?_
    · funext i
      exact congrArg (fun z => R.enc x i - z) (tc_sum_insert R E c (s1, s2) o i)
    · funext t
      exact congrArg (fun p : Polynomial K => p.coeff t) (hW s1 s2)
  refine Eq.trans (congrArg (fun g => PMF.map g (PMF.uniformFintype _)) hfun) ?_
  exact uniform_map_shear f W ((tcDecomp R E).sim (R.stmt x) ch c o)

/-- The parameters of the signature of a polynomial relation with `T` repetitions. -/
noncomputable def tcParams5 (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] : Params5 where
  D := (tcDecomp R E).toDecomp5
  T := T
  Salt := Salt
  Dig := Dig

/-- **EUF-CMA of the signature of a polynomial relation.** For a complete and
arithmetically sound relation of degree `0 < d < k + 2` with batching error `p`, at least
three parties, every threshold `0 < τ ≤ T` and every forger,
`eufcmaAdvantage A ≤ relAdvantage (stmt w = y) (inverter τ A) + statTerm p d τ qH qS`. -/
theorem tc_eufcma_le (M : Type) [DecidableEq M] {p : ℝ≥0∞} (hC : R.Complete)
    (hA : R.ArithSound) (hB : R.BatchErr p) (hd0 : 0 < R.d) (hd : R.d < E.k + 2)
    (hk : 1 ≤ E.k) {T : ℕ} (hT : 0 < T) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] {τ : ℕ} (hτ : 0 < τ)
    (hτT : τ ≤ T) {qH qS : ℕ} (A : ((tcParams5 R E T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((tcParams5 R E T Salt Dig).protocol M).relAdvantage (fun y w => R.stmt w = y)
        ((tcParams5 R E T Salt Dig).inverter M τ A) +
      (tcParams5 R E T Salt Dig).statTerm p R.d τ qH qS :=
  (tcParams5 R E T Salt Dig).eufcma_le5 M
    ((tcDecomp R E).toDecomp5_sound hk hd0 (tc_falsePos R E hA hB hd) (tc_thresh R E))
    ((tcDecomp R E).toDecomp5_private (tc_private R E hC)) (Nat.succ_pos _) hd0 hT hτ hτT A

end Poly

end CatCrypt.Crypto.FiatShamirROM.MPCitH

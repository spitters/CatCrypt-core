/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.PredicateWitness
public import CatCryptCore.Quantum.QROM.MRGenFinalH
public import CatCryptCore.Quantum.QROM.RecordRoundsFinal

/-!
# Fiat–Shamir of a round-by-round sound protocol in the quantum random-oracle model

A public-coin protocol with `ℓ` challenges in `Fin n` carries a state function on transcript
prefixes. It is round-by-round sound at an instance when the empty prefix has state
`false`, a uniform challenge turns a prefix of state `false` to state `true` with probability
at most the error of its round, and a complete transcript of state `false` is rejected. The
Fiat–Shamir transformation derives the challenge of each round from a hash
`H : Fin m → Fin n` at a point computed from the prefix and the prover message.

A `q`-query adversary against a uniformly random `H` outputs an accepted proof with
probability at most `30 Q³ γ + 10 Q² ε`, `Q = q + 2 ℓ`, when every round error is at most `ε`,
a uniform challenge has a given tag at a given point with probability at most `γ`, and the
derivation of the points satisfies the side conditions `FsDeriv.Chained`: points of different
rounds differ, two
prefixes with one next point change state alike under one challenge (or two of their entries
at different points have equal tags), each round has a later reader round, the rounds strictly
between a round and its reader keep the state, and the point of the reader determines the tag
of the challenge it reads. The tag of an entry depends on its point.

The proof applies the witness form of the predicate bound (`prWitness_le`) to the database
property `fsPred`: a transcript prefix consistent with the database has state `true`, or two
defined entries have equal tags. Its step bound is `ε + 2 j γ` at weight `j`
(`stepBound_fsPred`). The points of the transcript of an output depend on `H`; `ℓ` further
queries (`finalQAdv`) compute them, so the bound is taken at `q + ℓ` queries with `ℓ` output
points (`exists_qadv_fsAccept`).

## Main definitions

* `RbrIP`, `RbrIP.Sound` — protocols with a state function and round-by-round soundness
* `FsDeriv`, `FsDeriv.pts`, `FsDeriv.Chained` — the derivation of the challenge points, its
  reader rounds and its side conditions
* `fsTrans`, `fsAccept` — the transcript of the prover messages and the transformed verifier
* `fsPred` — the database property of the predicate bound
* `toyRbr`, `toyFsDeriv` — a one-round protocol satisfying every hypothesis

## Main results

* `FsDeriv.Chained.state_append` — the rounds up to the reader of a round keep its state
* `stepBound_fsPred` — the step bound `ε + 2 j γ` of `fsPred`
* `fsPred_restr_of_fsAccept` — an accepted proof makes `fsPred` hold on its points
* `exists_qadv_fsAccept` — the acceptance test as a witness test after `ℓ` further queries
* `fs_rbr_sound` — soundness of the transformation (FAEST v3.0, Theorem 10.46)
* `toy_fs_sound` — the bound `280 / 1024` for the one-round protocol at `n = 1024`

## References

* [Baum et al. — FAEST v3.0 specification], Definitions 10.39, 10.45, Theorem 10.46
* [Chung, Fehr, Huang, Liao — On the Compressed-Oracle Technique, and Post-Quantum
  Security of Proofs of Sequential Work, EUROCRYPT 2021, ePrint 2020/1305], Section 5
* [Canetti et al. — Fiat–Shamir: From Practice to Theory, STOC 2019], round-by-round soundness
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct
  CatCrypt.Quantum.UnitaryChannel CatCrypt.Quantum.Measurement

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Round-by-round soundness and the Fiat–Shamir derivation -/

section Rbr

variable {Inst PMsg : Type} {ℓ m n : ℕ}

/-- A public-coin protocol with `ℓ` challenges in `Fin n`, a state function on transcript
prefixes (`true`: the prover can still be accepted) and a decision on complete
transcripts with the last prover message. -/
structure RbrIP (Inst PMsg : Type) (ℓ n : ℕ) where
  /-- The state function. -/
  state : Inst → List (PMsg × Fin n) → Bool
  /-- The verifier's decision. -/
  accept : Inst → List (PMsg × Fin n) → PMsg → Bool
  /-- The error of each round. -/
  err : Fin ℓ → ℝ

/-- Round-by-round soundness at the instance `inst`. -/
structure RbrIP.Sound (IP : RbrIP Inst PMsg ℓ n) (inst : Inst) : Prop where
  /-- The empty prefix has state `false`. -/
  nil : IP.state inst [] = false
  /-- A uniform challenge turns the state to `true` with probability at most `err`. -/
  step : ∀ (t : List (PMsg × Fin n)) (hi : t.length < ℓ) (p : PMsg), IP.state inst t = false →
    ((Finset.univ.filter fun e : Fin n => IP.state inst (t ++ [(p, e)])).card : ℝ) / n
      ≤ IP.err ⟨t.length, hi⟩
  /-- A complete transcript with state `false` is rejected. -/
  final : ∀ (t : List (PMsg × Fin n)) (p : PMsg), t.length = ℓ → IP.state inst t = false →
    IP.accept inst t p = false

/-- The derivation of the challenges from a hash `Fin m → Fin n`: the point of the next
challenge from the prefix and the prover message, and for each round the later round whose
point reads its challenge. -/
structure FsDeriv (Inst PMsg : Type) (ℓ m n : ℕ) where
  /-- The point of the next challenge. -/
  pt : Inst → List (PMsg × Fin n) → PMsg → Fin m
  /-- The round whose point reads the challenge of round `i` (`ℓ` or more: no round reads it). -/
  rd : ℕ → ℕ

/-- The points and challenges of the rounds `s` after the prefix `pre`. -/
def FsDeriv.ptsAux (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) :
    List (PMsg × Fin n) → List (PMsg × Fin n) → List (Fin m × Fin n)
  | _, [] => []
  | pre, (p, e) :: s => (F.pt inst pre p, e) :: F.ptsAux inst (pre ++ [(p, e)]) s

/-- The points and challenges of a prefix. -/
def FsDeriv.pts (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (t : List (PMsg × Fin n)) :
    List (Fin m × Fin n) :=
  F.ptsAux inst [] t

/-- The side conditions of the transformation. Points of different rounds differ. Two prefixes
of state `false` with one next point, whose challenges agree at equal points, change state
alike under one challenge, or two of their entries at different points have equal tags. The
reader of a round is a later round, the rounds strictly between a round and its reader keep
the state, and the point of the reader determines the tag of the challenge of the round. A
uniform value has a given tag at a given point with probability at most `γ`. -/
structure FsDeriv.Chained (F : FsDeriv Inst PMsg ℓ m n) (IP : RbrIP Inst PMsg ℓ n) {Tag : Type}
    [DecidableEq Tag] (tag : Fin m → Fin n → Tag) (γ : ℝ) (inst : Inst) : Prop where
  /-- Rounds have different points. -/
  rnd : ∀ (t t' : List (PMsg × Fin n)) (p p' : PMsg), t.length < ℓ → t'.length < ℓ →
    F.pt inst t p = F.pt inst t' p' → t.length = t'.length
  /-- Prefixes with one next point change state alike, or two of their entries collide. -/
  det : ∀ (t t' : List (PMsg × Fin n)) (p p' : PMsg) (e : Fin n), t.length < ℓ →
    t'.length = t.length → F.pt inst t p = F.pt inst t' p' →
    IP.state inst t = false → IP.state inst t' = false →
    (∀ u ∈ F.pts inst t, ∀ v ∈ F.pts inst t', u.1 = v.1 → u.2 = v.2) →
      IP.state inst (t ++ [(p, e)]) = IP.state inst (t' ++ [(p', e)]) ∨
      ∃ u ∈ F.pts inst t, ∃ v ∈ F.pts inst t', u.1 ≠ v.1 ∧ tag u.1 u.2 = tag v.1 v.2
  /-- The reader of a round is a later round. -/
  rd_gt : ∀ i, i < F.rd i
  /-- The rounds strictly between a round and its reader keep the state. -/
  gap : ∀ (t : List (PMsg × Fin n)) (p : PMsg) (e : Fin n) (i : ℕ), i < t.length →
    t.length < F.rd i → t.length < ℓ → IP.state inst (t ++ [(p, e)]) = IP.state inst t
  /-- The point of the reader of a round determines the tag of the challenge of that round. -/
  next : ∀ (s s' c c' : List (PMsg × Fin n)) (p p' r r' : PMsg) (e e' : Fin n),
    s'.length = s.length → c'.length = c.length →
    F.rd s.length = s.length + 1 + c.length → s.length + 1 + c.length < ℓ →
    F.pt inst (s ++ (p, e) :: c) r = F.pt inst (s' ++ (p', e') :: c') r' →
      tag (F.pt inst s p) e = tag (F.pt inst s' p') e'
  /-- The collision probability of the tags at each point. -/
  tag_le : ∀ (x : Fin m) (g : Tag),
    ((Finset.univ.filter fun e : Fin n => tag x e = g).card : ℝ) / n ≤ γ

/-- The transcript of the prover messages `ps` with the challenges derived from `H`. -/
def fsTrans (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (H : Fin m → Fin n) :
    List PMsg → List (PMsg × Fin n) :=
  fun ps => ps.foldl (fun t p => t ++ [(p, H (F.pt inst t p))]) []

/-- The verifier of the transformed protocol. -/
def fsAccept (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst)
    (H : Fin m → Fin n) (π : List PMsg × PMsg) : Bool :=
  decide (π.1.length = ℓ) && IP.accept inst (fsTrans F inst H π.1) π.2

end Rbr

/-! ## Points of prefixes -/

section Pts

variable {Inst PMsg : Type} {ℓ m n : ℕ} (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst)

/-- The points of a concatenation. -/
theorem FsDeriv.ptsAux_append : ∀ (pre t s : List (PMsg × Fin n)),
    F.ptsAux inst pre (t ++ s) = F.ptsAux inst pre t ++ F.ptsAux inst (pre ++ t) s := by
  intro pre t
  induction t generalizing pre with
  | nil => simp [FsDeriv.ptsAux]
  | cons a t ih =>
    obtain ⟨p, e⟩ := a
    simp [FsDeriv.ptsAux, ih]

/-- The points of a prefix with one more round. -/
theorem FsDeriv.pts_concat (t : List (PMsg × Fin n)) (p : PMsg) (e : Fin n) :
    F.pts inst (t ++ [(p, e)]) = F.pts inst t ++ [(F.pt inst t p, e)] := by
  simp [FsDeriv.pts, FsDeriv.ptsAux_append, FsDeriv.ptsAux]

/-- A member of the points of the rounds `t` after `pre` is the point of one of them. -/
theorem FsDeriv.mem_ptsAux : ∀ (pre t : List (PMsg × Fin n)) (v : Fin m × Fin n),
    v ∈ F.ptsAux inst pre t → ∃ s₁ p₁ e₁ s₂, t = s₁ ++ (p₁, e₁) :: s₂ ∧
      v = (F.pt inst (pre ++ s₁) p₁, e₁) := by
  intro pre t
  induction t generalizing pre with
  | nil => simp [FsDeriv.ptsAux]
  | cons a t ih =>
    intro v hv
    obtain ⟨p, e⟩ := a
    simp only [FsDeriv.ptsAux, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨[], p, e, t, by simp, by simp⟩
    · obtain ⟨s₁, p₁, e₁, s₂, h1, h2⟩ := ih _ v hv
      exact ⟨(p, e) :: s₁, p₁, e₁, s₂, by simp [h1], by simp [h2]⟩

end Pts

/-! ## The database property -/

section Pred

variable {Inst PMsg : Type} {ℓ m n : ℕ}

/-- The prefix `t` is consistent with the database `D`: every challenge is the entry of `D` at
its point. -/
def FsDeriv.Cons (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (D : Db m n)
    (t : List (PMsg × Fin n)) : Prop :=
  ∀ u ∈ F.pts inst t, D u.1 = u.2.castSucc

open Classical in
/-- The database property of the transformation: a prefix of at most `ℓ` rounds consistent
with the database has state `true`, or two different defined entries have equal tags. -/
def fsPred (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n) {Tag : Type}
    (tag : Fin m → Fin n → Tag) (inst : Inst) (D : Db m n) : Bool :=
  decide ((∃ t, t.length ≤ ℓ ∧ F.Cons inst D t ∧ IP.state inst t = true) ∨
    ∃ (x y : Fin m) (a b : Fin n), x ≠ y ∧ D x = a.castSucc ∧ D y = b.castSucc ∧
      tag x a = tag y b)

/-- `fsPred` is preserved when entries are added. -/
theorem mono_fsPred (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n) {Tag : Type}
    (tag : Fin m → Fin n → Tag) (inst : Inst) : Mono (fsPred IP F tag inst) := by
  intro D D' hDD hP
  have hne : ∀ a : Fin n, a.castSucc ≠ Fin.last n := fun a => (Fin.castSucc_lt_last a).ne
  simp only [fsPred, decide_eq_true_eq] at hP ⊢
  rcases hP with ⟨t, hl, hc, hst⟩ | ⟨x, y, a, b, hxy, hx, hy, hab⟩
  · refine Or.inl ⟨t, hl, fun u hu => ?_, hst⟩
    have h := hc u hu
    rw [hDD _ (by rw [h]; exact hne _), h]
  · refine Or.inr ⟨x, y, a, b, hxy, ?_, ?_, hab⟩
    · rw [hDD _ (by rw [hx]; exact hne _), hx]
    · rw [hDD _ (by rw [hy]; exact hne _), hy]

/-- The empty database does not satisfy `fsPred`. -/
theorem fsPred_empty (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n) {Tag : Type}
    (tag : Fin m → Fin n → Tag) (inst : Inst) (hs : IP.Sound inst) :
    fsPred IP F tag inst (fun _ => Fin.last n) = false := by
  rw [fsPred, decide_eq_false_iff_not]
  rintro (⟨t, hl, hc, hst⟩ | ⟨x, y, a, b, hxy, hx, hy, hab⟩)
  · cases t with
    | nil => rw [hs.nil] at hst; exact Bool.false_ne_true hst
    | cons a s =>
      obtain ⟨p, e⟩ := a
      have h := hc (F.pt inst [] p, e) (by simp [FsDeriv.pts, FsDeriv.ptsAux])
      exact absurd h.symm (Fin.castSucc_lt_last e).ne
  · exact absurd hx.symm (Fin.castSucc_lt_last a).ne

open Classical in
/-- The challenges that turn a prefix of state `false` consistent with `D` and with point `x`
to state `true`. -/
def fsBadStep (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst)
    (D : Db m n) (x : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ t p, t.length < ℓ ∧ F.Cons inst D t ∧ IP.state inst t = false ∧
    F.pt inst t p = x ∧ IP.state inst (t ++ [(p, u)]) = true

open Classical in
/-- The challenges at the point `x` after which the point of the reader of the round is `y`. -/
def fsBadRead (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (x y : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ s p c r, F.pt inst s p = x ∧
    F.rd s.length = s.length + 1 + c.length ∧ s.length + 1 + c.length < ℓ ∧
    F.pt inst (s ++ (p, u) :: c) r = y

open Classical in
/-- The values whose tag at the point `x` is the tag of the entry of `D` at `y`. -/
def fsBadTag {Tag : Type} [DecidableEq Tag] (tag : Fin m → Fin n → Tag) (D : Db m n)
    (x y : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ b : Fin n, D y = b.castSucc ∧ tag x u = tag y b

/-- The rounds after a round, up to its reader, keep the state reached at that round. -/
theorem FsDeriv.Chained.state_append {F : FsDeriv Inst PMsg ℓ m n} {IP : RbrIP Inst PMsg ℓ n}
    {Tag : Type} [DecidableEq Tag] {tag : Fin m → Fin n → Tag} {γ : ℝ} {inst : Inst}
    (hc : F.Chained IP tag γ inst) (s : List (PMsg × Fin n)) (p : PMsg) (e : Fin n) :
    ∀ s₂ : List (PMsg × Fin n), s.length + 1 + s₂.length ≤ F.rd s.length →
      s.length + 1 + s₂.length ≤ ℓ →
      IP.state inst (s ++ (p, e) :: s₂) = IP.state inst (s ++ [(p, e)]) := by
  intro s₂
  induction s₂ using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton s₃ a ih =>
    intro h1 h2
    obtain ⟨p', e'⟩ := a
    have e1 : s ++ (p, e) :: (s₃ ++ [(p', e')]) = (s ++ (p, e) :: s₃) ++ [(p', e')] := by simp
    simp only [List.length_append, List.length_singleton] at h1 h2
    rw [e1, hc.gap (s ++ (p, e) :: s₃) p' e' s.length (by simp) (by simp; omega)
      (by simp; omega)]
    exact ih (by omega) (by omega)

/-- The defined entries of a database. -/
def Db.dom (D : Db m n) : Finset (Fin m) := Finset.univ.filter fun y => D y ≠ Fin.last n

/-- A set of values with one tag has at most `γ n` elements. -/
theorem card_le_of_tag [NeZero n] {Tag : Type} [DecidableEq Tag] (tag : Fin n → Tag) (γ : ℝ)
    (hγ : ∀ g : Tag, ((Finset.univ.filter fun e : Fin n => tag e = g).card : ℝ) / n ≤ γ)
    (S : Finset (Fin n)) (hS : ∀ u ∈ S, ∀ u' ∈ S, tag u = tag u') :
    (S.card : ℝ) ≤ γ * n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (0 : ℝ) < n := by exact_mod_cast hpos
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · have h := hγ (tag ⟨0, hpos⟩)
    have h0 : (0 : ℝ) ≤ ((Finset.univ.filter fun e : Fin n => tag e = tag ⟨0, hpos⟩).card : ℝ)
        / n := by positivity
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (h0.trans h) hn.le
  · have hsub : S ⊆ Finset.univ.filter fun e : Fin n => tag e = tag u := fun v hv => by
      simp [hS v hv u hu]
    have h1 := (div_le_iff₀ hn).1 (hγ (tag u))
    have h2 : (S.card : ℝ) ≤
        ((Finset.univ.filter fun e : Fin n => tag e = tag u).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    linarith

/-- A new consistent prefix of state `true` or a new pair of equal tags after the update of
`D` at `x` to `u` puts `u` in one of the three bad sets. -/
theorem mem_bad_of_fsPred [NeZero n] (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n)
    {Tag : Type} [DecidableEq Tag] (tag : Fin m → Fin n → Tag) (γ : ℝ) (inst : Inst)
    (hs : IP.Sound inst) (hc : F.Chained IP tag γ inst) (D : Db m n) (x : Fin m) (u : Fin n)
    (hPD : fsPred IP F tag inst D = false)
    (hu : fsPred IP F tag inst (Function.update D x u.castSucc) = true) :
    u ∈ fsBadStep IP F inst D x ∪ D.dom.biUnion (fsBadRead F inst x) ∪
      D.dom.biUnion (fsBadTag tag D x) := by
  have _ := hs
  have hPD1 : ∀ t : List (PMsg × Fin n), t.length ≤ ℓ → F.Cons inst D t →
      IP.state inst t = true → False := by
    intro t h1 h2 h3
    have h : fsPred IP F tag inst D = true := by
      simp only [fsPred, decide_eq_true_eq]
      exact Or.inl ⟨t, h1, h2, h3⟩
    rw [hPD] at h
    exact Bool.false_ne_true h
  have hPD2 : ∀ (x y : Fin m) (a b : Fin n), x ≠ y → D x = a.castSucc → D y = b.castSucc →
      tag x a = tag y b → False := by
    intro x y a b h1 h2 h3 h4
    have h : fsPred IP F tag inst D = true := by
      simp only [fsPred, decide_eq_true_eq]
      exact Or.inr ⟨x, y, a, b, h1, h2, h3, h4⟩
    rw [hPD] at h
    exact Bool.false_ne_true h
  have hD' : ∀ y, y ≠ x → Function.update D x u.castSucc y = D y := fun y hy =>
    Function.update_of_ne hy _ _
  have hDx : Function.update D x u.castSucc x = u.castSucc := Function.update_self ..
  have hne : ∀ a : Fin n, a.castSucc ≠ Fin.last n := fun a => (Fin.castSucc_lt_last a).ne
  simp only [fsPred, decide_eq_true_eq] at hu
  rcases hu with ⟨t, hl, hc', hst⟩ | ⟨x', y, a, b, hne', hxa, hyb, hab⟩
  · have hxmem : ∃ v ∈ F.pts inst t, v.1 = x := by
      by_contra hno
      refine hPD1 t hl (fun w hw => ?_) hst
      have hwx : w.1 ≠ x := fun h => hno ⟨w, hw, h⟩
      rw [← hD' _ hwx]
      exact hc' w hw
    obtain ⟨v, hv, hvx⟩ := hxmem
    have hvu : v.2 = u := by
      have h := hc' v hv
      rw [hvx, hDx] at h
      exact (Fin.castSucc_injective _ h).symm
    unfold FsDeriv.pts at hv
    obtain ⟨s₁, p₁, e₁, s₂, hts, hveq⟩ := F.mem_ptsAux inst [] t v hv
    simp only [List.nil_append] at hveq
    subst hveq
    have hx : F.pt inst s₁ p₁ = x := hvx
    have he1 : e₁ = u := hvu
    subst hts
    simp only [List.length_append, List.length_cons] at hl
    by_cases hrd : F.rd s₁.length < s₁.length + 1 + s₂.length
    · have hgt := hc.rd_gt s₁.length
      obtain ⟨c, r, e₂, b, hs2, hcl⟩ : ∃ c r e₂ b, s₂ = c ++ (r, e₂) :: b ∧
          s₁.length + 1 + c.length = F.rd s₁.length := by
        cases hd : s₂.drop (F.rd s₁.length - s₁.length - 1) with
        | nil =>
          have h0 := congrArg List.length hd
          simp only [List.length_drop, List.length_nil] at h0
          omega
        | cons a b =>
          obtain ⟨r, e₂⟩ := a
          refine ⟨s₂.take (F.rd s₁.length - s₁.length - 1), r, e₂, b, ?_, ?_⟩
          · rw [← hd, List.take_append_drop]
          · simp only [List.length_take]
            omega
      subst hs2
      simp only [List.length_append, List.length_cons] at hl
      have hmem : (F.pt inst (s₁ ++ (p₁, e₁) :: c) r, e₂) ∈
          F.pts inst (s₁ ++ (p₁, e₁) :: (c ++ (r, e₂) :: b)) := by
        have e1 : s₁ ++ (p₁, e₁) :: (c ++ (r, e₂) :: b) =
            (s₁ ++ (p₁, e₁) :: c) ++ (r, e₂) :: b := by simp
        rw [e1]
        simp [FsDeriv.pts, FsDeriv.ptsAux_append, FsDeriv.ptsAux]
      have hy := hc' _ hmem
      have hyx : F.pt inst (s₁ ++ (p₁, e₁) :: c) r ≠ x := by
        intro h
        have h3 := hc.rnd (s₁ ++ (p₁, e₁) :: c) s₁ r p₁ (by simp; omega) (by omega)
          (h.trans hx.symm)
        simp at h3
      have hyD : D (F.pt inst (s₁ ++ (p₁, e₁) :: c) r) = e₂.castSucc := by
        rw [← hD' _ hyx]
        exact hy
      have hydom : F.pt inst (s₁ ++ (p₁, e₁) :: c) r ∈ D.dom := by
        simp only [Db.dom, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hyD]
        exact hne _
      refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨_, hydom, ?_⟩))
      simp only [fsBadRead, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s₁, p₁, c, r, hx, hcl.symm, by omega, by rw [← he1]⟩
    · have hst' : IP.state inst (s₁ ++ [(p₁, e₁)]) = true := by
        rw [← hc.state_append s₁ p₁ e₁ s₂ (by omega) (by omega)]
        exact hst
      have hcons : F.Cons inst D s₁ := by
        intro w hw
        have hw' := hw
        unfold FsDeriv.pts at hw'
        obtain ⟨r₁, q, f, r₂, hs1, hw2⟩ := F.mem_ptsAux inst [] s₁ w hw'
        simp only [List.nil_append] at hw2
        have hwx : w.1 ≠ x := by
          intro h
          rw [hw2, ← hx] at h
          have h3 := hc.rnd r₁ s₁ q p₁ (by subst hs1; simp at hl ⊢; omega) (by omega) h
          subst hs1
          simp at h3
        rw [← hD' _ hwx]
        exact hc' w (by
          unfold FsDeriv.pts
          rw [FsDeriv.ptsAux_append]
          exact List.mem_append_left _ hw)
      have hst1 : IP.state inst s₁ = false := by
        by_contra hf
        exact hPD1 s₁ (by omega) hcons (by simpa using hf)
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      simp only [fsBadStep, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨s₁, p₁, by omega, hcons, hst1, hx, by rw [← he1]; exact hst'⟩
  · by_cases h1 : x' = x
    · subst h1
      rw [hDx] at hxa
      have hau : u = a := Fin.castSucc_injective _ hxa
      rw [hD' y (Ne.symm hne')] at hyb
      have hydom : y ∈ D.dom := by
        simp only [Db.dom, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hyb]
        exact hne _
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hydom, ?_⟩)
      simp only [fsBadTag, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨b, hyb, by rw [hau]; exact hab⟩
    · by_cases h2 : y = x
      · subst h2
        rw [hDx] at hyb
        have hbu : u = b := Fin.castSucc_injective _ hyb
        rw [hD' x' h1] at hxa
        have hxdom : x' ∈ D.dom := by
          simp only [Db.dom, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hxa]
          exact hne _
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x', hxdom, ?_⟩)
        simp only [fsBadTag, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, hxa, by rw [hbu]; exact hab.symm⟩
      · rw [hD' x' h1] at hxa
        rw [hD' y h2] at hyb
        exact (hPD2 x' y a b hne' hxa hyb hab).elim

/-- The step bound of `fsPred`: one uniform entry makes it hold with probability at most
`ε + 2 j γ` from a database of weight at most `j` on which it fails. -/
theorem stepBound_fsPred [NeZero n] (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n)
    {Tag : Type} [DecidableEq Tag] (tag : Fin m → Fin n → Tag) (γ ε : ℝ) (inst : Inst)
    (hs : IP.Sound inst) (hc : F.Chained IP tag γ inst) (hε : ∀ i, IP.err i ≤ ε)
    (hε0 : 0 ≤ ε) (hγ : 0 ≤ γ) :
    StepBound (fsPred IP F tag inst) fun j => ε + 2 * (j : ℝ) * γ := by
  intro j x D hD hPD
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hsub : (Finset.univ.filter fun u : Fin n =>
      fsPred IP F tag inst (Function.update D x u.castSucc) = true) ⊆
      fsBadStep IP F inst D x ∪ D.dom.biUnion (fsBadRead F inst x) ∪
        D.dom.biUnion (fsBadTag tag D x) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact mem_bad_of_fsPred IP F tag γ inst hs hc D x u hPD hu
  have hA : ((fsBadStep IP F inst D x).card : ℝ) ≤ ε * n := by
    by_cases hne : (fsBadStep IP F inst D x).Nonempty
    · obtain ⟨u0, hu0⟩ := hne
      simp only [fsBadStep, Finset.mem_filter, Finset.mem_univ, true_and] at hu0
      obtain ⟨t0, p0, hl0, hc0, hst0, hx0, hs0⟩ := hu0
      have hsub2 : fsBadStep IP F inst D x ⊆
          Finset.univ.filter fun e : Fin n => IP.state inst (t0 ++ [(p0, e)]) = true := by
        intro u hu
        simp only [fsBadStep, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨t, p, hl, hcn, hst, hx1, hs1⟩ := hu
        have hlen : t.length = t0.length := hc.rnd t t0 p p0 hl hl0 (hx1.trans hx0.symm)
        rcases hc.det t0 t p0 p u hl0 hlen (hx0.trans hx1.symm) hst0 hst
            (fun a ha b hb hab => by
              have h1 := hc0 a ha
              have h2 := hcn b hb
              rw [hab] at h1
              exact Fin.castSucc_injective _ (h1.symm.trans h2)) with
          heq | ⟨a, ha, b, hb', hab, htag⟩
        · rw [heq]
          exact hs1
        · exfalso
          have h : fsPred IP F tag inst D = true := by
            simp only [fsPred, decide_eq_true_eq]
            exact Or.inr ⟨a.1, b.1, a.2, b.2, hab, hc0 a ha, hcn b hb', htag⟩
          rw [hPD] at h
          exact Bool.false_ne_true h
      have h := hs.step t0 hl0 p0 hst0
      have h2 := (div_le_iff₀ hn).1 (h.trans (hε _))
      have h3 : ((fsBadStep IP F inst D x).card : ℝ) ≤
          ((Finset.univ.filter fun e : Fin n => IP.state inst (t0 ++ [(p0, e)]) = true).card :
            ℝ) := by
        exact_mod_cast Finset.card_le_card hsub2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hε0 hn.le
  have hdom : (D.dom.card : ℝ) ≤ j := by
    exact_mod_cast hD
  have hN : ∀ y : Fin m, ∀ u ∈ fsBadRead F inst x y, ∀ u' ∈ fsBadRead F inst x y,
      tag x u = tag x u' := by
    intro y u hu u' hu'
    simp only [fsBadRead, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    obtain ⟨s, p, c, r, hx1, hrd, hl, h⟩ := hu
    obtain ⟨s', p', c', r', hx1', hrd', hl', h'⟩ := hu'
    have hss : s'.length = s.length :=
      hc.rnd s' s p' p (by omega) (by omega) (hx1'.trans hx1.symm)
    rw [hss] at hrd'
    have h3 := hc.next s s' c c' p p' r r' u u' hss (by omega) hrd hl (h.trans h'.symm)
    rwa [hx1, hx1'] at h3
  have hT : ∀ y : Fin m, ∀ u ∈ fsBadTag tag D x y, ∀ u' ∈ fsBadTag tag D x y,
      tag x u = tag x u' := by
    intro y u hu u' hu'
    simp only [fsBadTag, Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    obtain ⟨b, hb, htb⟩ := hu
    obtain ⟨b', hb', htb'⟩ := hu'
    have hbb : b = b' := Fin.castSucc_injective _ (hb.symm.trans hb')
    rw [htb, htb', hbb]
  have hB : ((D.dom.biUnion (fsBadRead F inst x)).card : ℝ) ≤ j * (γ * n) := by
    calc _ ≤ ∑ y ∈ D.dom, ((fsBadRead F inst x y).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ y ∈ D.dom, γ * n :=
          Finset.sum_le_sum fun y _ => card_le_of_tag (tag x) γ (hc.tag_le x) _ (hN y)
      _ = D.dom.card * (γ * n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdom (mul_nonneg hγ hn.le)
  have hC : ((D.dom.biUnion (fsBadTag tag D x)).card : ℝ) ≤ j * (γ * n) := by
    calc _ ≤ ∑ y ∈ D.dom, ((fsBadTag tag D x y).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ y ∈ D.dom, γ * n :=
          Finset.sum_le_sum fun y _ => card_le_of_tag (tag x) γ (hc.tag_le x) _ (hT y)
      _ = D.dom.card * (γ * n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdom (mul_nonneg hγ hn.le)
  have hcard : ((Finset.univ.filter fun u : Fin n =>
      fsPred IP F tag inst (Function.update D x u.castSucc) = true).card : ℝ) ≤
      (fsBadStep IP F inst D x).card + (D.dom.biUnion (fsBadRead F inst x)).card +
        (D.dom.biUnion (fsBadTag tag D x)).card := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := h1.trans (add_le_add (Finset.card_union_le _ _) le_rfl)
    exact_mod_cast h2
  rw [div_le_iff₀ hn]
  linarith

end Pred

/-! ## Accepted proofs and the points they read -/

section Accept

variable {Inst PMsg : Type} {ℓ m n : ℕ}

/-- The points that the rounds of the prover messages `ps` after the prefix `t` read from
`H`. -/
def fsPtsFrom (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (H : Fin m → Fin n) :
    List (PMsg × Fin n) → List PMsg → List (Fin m)
  | _, [] => []
  | t, p :: ps => F.pt inst t p :: fsPtsFrom F inst H (t ++ [(p, H (F.pt inst t p))]) ps

/-- The transcript continued from the prefix `t` is consistent with `H` on the points of `t` and
the points it reads. -/
theorem cons_foldl_fsPtsFrom (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (H : Fin m → Fin n) :
    ∀ (ps : List PMsg) (L : List (Fin m)) (t : List (PMsg × Fin n)),
    (∀ u ∈ F.pts inst t, u.1 ∈ L ∧ H u.1 = u.2) →
    ∀ u ∈ F.pts inst (ps.foldl (fun t p => t ++ [(p, H (F.pt inst t p))]) t),
      u.1 ∈ L ++ fsPtsFrom F inst H t ps ∧ H u.1 = u.2 := by
  intro ps
  induction ps with
  | nil =>
    intro L t h u hu
    simpa [fsPtsFrom] using h u hu
  | cons p ps ih =>
    intro L t h u hu
    rw [List.foldl_cons] at hu
    have h' := ih (L ++ [F.pt inst t p]) (t ++ [(p, H (F.pt inst t p))]) (by
      intro v hv
      rw [FsDeriv.pts_concat] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact ⟨List.mem_append_left _ (h v hv).1, (h v hv).2⟩
      · simp only [List.mem_singleton] at hv
        subst hv
        simp) u hu
    obtain ⟨h1, h2⟩ := h'
    refine ⟨?_, h2⟩
    simp only [fsPtsFrom, List.mem_append, List.mem_cons] at h1 ⊢
    tauto

/-- The transcript continued from `t` has the length of `t` plus the number of messages. -/
theorem length_foldl_fsTrans (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (H : Fin m → Fin n) :
    ∀ (ps : List PMsg) (t : List (PMsg × Fin n)),
    (ps.foldl (fun t p => t ++ [(p, H (F.pt inst t p))]) t).length = t.length + ps.length := by
  intro ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro t
    rw [List.foldl_cons, ih]
    simp
    omega

/-- An accepted proof makes `fsPred` hold on the restriction of `H` to the points it reads. -/
theorem fsPred_restr_of_fsAccept (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n)
    {Tag : Type} (tag : Fin m → Fin n → Tag) (inst : Inst) (hs : IP.Sound inst)
    (H : Fin m → Fin n)
    (π : List PMsg × PMsg) (h : fsAccept IP F inst H π = true) :
    fsPred IP F tag inst (restr (fsPtsFrom F inst H [] π.1) H) = true := by
  unfold fsAccept at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hlen, hacc⟩ := h
  have hlenT : (fsTrans F inst H π.1).length = ℓ := by
    unfold fsTrans
    rw [length_foldl_fsTrans]
    simp [hlen]
  have hst : IP.state inst (fsTrans F inst H π.1) = true := by
    by_contra hf
    have h2 := hs.final _ π.2 hlenT (by simpa using hf)
    rw [hacc] at h2
    exact Bool.false_ne_true h2.symm
  simp only [fsPred, decide_eq_true_eq]
  refine Or.inl ⟨_, hlenT.le, fun u hu => ?_, hst⟩
  have h3 := cons_foldl_fsPtsFrom F inst H π.1 [] []
    (by simp [FsDeriv.pts, FsDeriv.ptsAux]) u hu
  unfold restr
  have hm : u.1 ∈ fsPtsFrom F inst H [] π.1 := by simpa using h3.1
  simp [hm, h3.2]

end Accept

/-! ## The points as further queries -/

section Queries

variable {Inst PMsg : Type} {ℓ m n : ℕ}

/-- The point of the next round of the messages `ps` after `t`, and `0` when no message is left. -/
def fsStepPt [NeZero m] (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (t : List (PMsg × Fin n)) :
    List PMsg → Fin m
  | [] => 0
  | r :: _ => F.pt inst t r

/-- The read points with the point of the next round. -/
def fsStepPre (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (pre : List (Fin m))
    (t : List (PMsg × Fin n)) : List PMsg → List (Fin m)
  | [] => pre
  | r :: _ => pre ++ [F.pt inst t r]

/-- The prefix with the next round, its challenge `Y`. -/
def fsStepTr (t : List (PMsg × Fin n)) (Y : Fin n) : List PMsg → List (PMsg × Fin n)
  | [] => t
  | r :: _ => t ++ [(r, Y)]

/-- One round of `fsPtsFrom` read off. -/
theorem fsPtsFrom_step [NeZero m] (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst)
    (H : Fin m → Fin n) (pre : List (Fin m)) (t : List (PMsg × Fin n)) (ps : List PMsg) :
    pre ++ fsPtsFrom F inst H t ps = fsStepPre F inst pre t ps ++
      fsPtsFrom F inst H (fsStepTr t (H (fsStepPt F inst t ps)) ps) ps.tail := by
  cases ps <;> simp [fsPtsFrom, fsStepPre, fsStepTr, fsStepPt]

/-- A test on the restriction of `H` to read points and to the points of `j` further rounds is
a test on the restriction to points read from the basis state of an adversary with at most
`j` further queries. -/
theorem exists_qadv_fsPtsFrom [NeZero m] [NeZero n] (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst)
    (P : Db m n → Bool) (L : ℕ) : ∀ (j w q : ℕ) (A : QAdv m n w q)
    (pre : Fin (m * n * w) → List (Fin m)) (t : Fin (m * n * w) → List (PMsg × Fin n))
    (ps : Fin (m * n * w) → List PMsg), (∀ b, (ps b).length ≤ j) →
    (∀ b, (pre b).length + (ps b).length ≤ L) →
    ∃ (w' q' : ℕ) (A' : QAdv m n w' q') (z : Fin (m * n * w') → List (Fin m)),
      q' ≤ q + j ∧ (∀ b, (z b).length ≤ L) ∧ ∀ H : Fin m → Fin n,
        prOut (A.withFinalB fun b => P (restr (pre b ++ fsPtsFrom F inst H (t b) (ps b)) H)) H =
          prOut (A'.withFinalB fun b => P (restr (z b) H)) H := by
  intro j
  induction j with
  | zero =>
    intro w q A pre t ps hps hL
    refine ⟨w, q, A, pre, by omega, fun b => by have := hL b; have := hps b; omega,
      fun H => ?_⟩
    have hp0 : ∀ b, ps b = [] := fun b => List.length_eq_zero_iff.1 (by have := hps b; omega)
    have e : (fun b => P (restr (pre b ++ fsPtsFrom F inst H (t b) (ps b)) H)) =
        fun b => P (restr (pre b) H) := by
      funext b
      simp [hp0 b, fsPtsFrom]
    rw [e]
  | succ j ih =>
    intro w q A pre t ps hps hL
    let p : Fin (m * n * w) → Fin m := fun b => fsStepPt F inst (t b) (ps b)
    let kOf : Fin (m * n * (w * (m * n))) → Fin (m * n * w) := fun i =>
      oracleIndex m n w (((finalRegIdx m n w).symm i).2, ((finalRegIdx m n w).symm i).1.2)
    let yOf : Fin (m * n * (w * (m * n))) → Fin n := fun i =>
      ((finalRegIdx m n w).symm i).1.1.2
    obtain ⟨w', q', A', z, hq, hz, heq⟩ := ih (w * (m * n)) (q + 1)
      (finalQAdv A p fun _ _ => false)
      (fun i => fsStepPre F inst (pre (kOf i)) (t (kOf i)) (ps (kOf i)))
      (fun i => fsStepTr (t (kOf i)) (yOf i) (ps (kOf i)))
      (fun i => (ps (kOf i)).tail)
      (fun i => by
        have h := hps (kOf i)
        simp only [List.length_tail]
        omega)
      (fun i => by
        have h := hL (kOf i)
        rcases hq : ps (kOf i) with _ | ⟨r, rs⟩
        · simp [fsStepPre]
          rw [hq] at h
          simpa using h
        · rw [hq] at h
          simp [fsStepPre] at h ⊢
          omega)
    refine ⟨w', q', A', z, by omega, hz, fun H => ?_⟩
    let g : Fin (m * n * w) → Fin n → Bool := fun k y => P (restr (fsStepPre F inst (pre k)
      (t k) (ps k) ++ fsPtsFrom F inst H (fsStepTr (t k) y (ps k)) (ps k).tail) H)
    have e1 : (fun b => P (restr (pre b ++ fsPtsFrom F inst H (t b) (ps b)) H)) =
        fun b => g b (H (p b)) := by
      funext b
      exact congrArg (fun z => P (restr z H)) (fsPtsFrom_step F inst H (pre b) (t b) (ps b))
    rw [e1]
    exact (prOut_withFinalB_eq_prOut_finalQAdv A p g H).trans (heq H)

/-- The acceptance probability of a diagonal test is monotone in the test. -/
theorem prOut_withFinalB_le_of_imp [NeZero n] {w q : ℕ} (A : QAdv m n w q)
    {g g' : Fin (m * n * w) → Bool} (h : ∀ i, g i = true → g' i = true) (H : Fin m → Fin n) :
    prOut (A.withFinalB g) H ≤ prOut (A.withFinalB g') H := by
  rw [prOut_withFinalB_eq_trace, prOut_withFinalB_eq_trace]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpsd : (runOp A H * A.init.val * (runOp A H)ᴴ).PosSemidef :=
    A.init.psd.mul_mul_conjTranspose_same _
  have e : ∀ f : Fin (m * n * w) → Bool, (diagB f * runOp A H) * A.init.val *
      (diagB f * runOp A H)ᴴ = diagB f * (runOp A H * A.init.val * (runOp A H)ᴴ) *
        (diagB f)ᴴ := by
    intro f
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e, e, trace_diagB_conj, trace_diagB_conj, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk := re_diag_nonneg hpsd k
  by_cases hg : g k = true
  · simp [hg, h k hg]
  · have hg' : g k = false := by simpa using hg
    simp only [hg', Bool.false_eq_true, ↓reduceIte, Complex.zero_re]
    split_ifs <;> simp [hk]

/-- Union bound for a disjunction of two diagonal tests. -/
theorem prOut_withFinalB_or_le [NeZero n] {w q : ℕ} (A : QAdv m n w q)
    (g g' : Fin (m * n * w) → Bool) (H : Fin m → Fin n) :
    prOut (A.withFinalB fun i => g i || g' i) H ≤
      prOut (A.withFinalB g) H + prOut (A.withFinalB g') H := by
  rw [prOut_withFinalB_add A (fun i => g i || g' i) g H]
  refine add_le_add (prOut_withFinalB_le_of_imp A (fun i hi => ?_) H)
    (prOut_withFinalB_le_of_imp A (fun i hi => ?_) H)
  · grind
  · grind

/-- The acceptance test of the transformation is bounded by a witness test of `fsPred` with at
most `ℓ` points, read from the basis state of an adversary with at most `q + ℓ` queries. -/
theorem exists_qadv_fsAccept [NeZero n] {w q : ℕ} (IP : RbrIP Inst PMsg ℓ n)
    (F : FsDeriv Inst PMsg ℓ m n) {Tag : Type} (tag : Fin m → Fin n → Tag) (inst : Inst)
    (hs : IP.Sound inst) (A : QAdv m n w q) (out : Fin (m * n * w) → List PMsg × PMsg) :
    ∃ (w' q' : ℕ) (A' : QAdv m n w' q') (z : Fin (m * n * w') → List (Fin m)),
      q' ≤ q + ℓ ∧ (∀ b, (z b).length ≤ ℓ) ∧ ∀ H : Fin m → Fin n,
        prOut (A.withFinalB fun i => fsAccept IP F inst H (out i)) H ≤
          prOut (A'.withFinalB fun b => fsPred IP F tag inst (restr (z b) H)) H := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨w, q, A, fun _ => [], by omega, fun _ => by simp, fun H => ?_⟩
    refine prOut_withFinalB_le_of_imp A (fun i hi => ?_) H
    have h1 := fsPred_restr_of_fsAccept IP F tag inst hs H (out i) hi
    have e : restr (fsPtsFrom F inst H [] (out i).1) H = fun _ => Fin.last n := by
      funext x
      exact x.elim0
    rw [e, fsPred_empty IP F tag inst hs] at h1
    exact (Bool.false_ne_true h1).elim
  · have hnz : NeZero m := NeZero.mk hm
    obtain ⟨w', q', A', z, hq, hz, heq⟩ := exists_qadv_fsPtsFrom F inst
      (fsPred IP F tag inst) ℓ ℓ w q A (fun _ => []) (fun _ => [])
      (fun b => if (out b).1.length = ℓ then (out b).1 else [])
      (fun b => by split_ifs with h <;> simp [h])
      (fun b => by split_ifs with h <;> simp [h])
    refine ⟨w', q', A', z, hq, hz, fun H => ?_⟩
    refine (prOut_withFinalB_le_of_imp A (fun i hi => ?_) H).trans (heq H).le
    have hlen : (out i).1.length = ℓ := by
      unfold fsAccept at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact hi.1
    have h1 := fsPred_restr_of_fsAccept IP F tag inst hs H (out i) hi
    simpa [hlen] using h1

end Queries

/-! ## Transcripts at oracles that agree on the points -/

section Congr

variable {Inst PMsg : Type} {ℓ m n : ℕ}

/-- The messages of a transformed transcript are the prover messages. -/
theorem map_fst_fsTrans (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) (H : Fin m → Fin n)
    (ps : List PMsg) : (fsTrans F inst H ps).map Prod.fst = ps := by
  unfold fsTrans
  suffices h : ∀ t0 : List (PMsg × Fin n),
      (ps.foldl (fun t p => t ++ [(p, H (F.pt inst t p))]) t0).map Prod.fst =
        t0.map Prod.fst ++ ps by
    simpa using h []
  induction ps with
  | nil => simp
  | cons a ps ih => intro t0; simp [ih]

/-- Two oracles that agree at every point of the derivation give the same transcript. -/
theorem fsTrans_congr (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst) {H H' : Fin m → Fin n}
    (h : ∀ t p, H (F.pt inst t p) = H' (F.pt inst t p)) (ps : List PMsg) :
    fsTrans F inst H ps = fsTrans F inst H' ps := by
  unfold fsTrans
  suffices h' : ∀ t0 : List (PMsg × Fin n),
      ps.foldl (fun t p => t ++ [(p, H (F.pt inst t p))]) t0 =
        ps.foldl (fun t p => t ++ [(p, H' (F.pt inst t p))]) t0 from h' []
  induction ps with
  | nil => simp
  | cons a ps ih => intro t0; simp [h]

/-- Two oracles that agree at every point of the derivation give the same output of the
verifier. -/
theorem fsAccept_congr (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n) (inst : Inst)
    {H H' : Fin m → Fin n} (h : ∀ t p, H (F.pt inst t p) = H' (F.pt inst t p))
    (π : List PMsg × PMsg) : fsAccept IP F inst H π = fsAccept IP F inst H' π := by
  simp only [fsAccept, fsTrans_congr F inst h]

end Congr

/-! ## Soundness of the transformation -/

section Sound

variable {Inst PMsg : Type} {ℓ m n w q : ℕ}

/-- The numeric step: `(∑_{i < Q} √(10 (ε + 2 (i + 1) γ)))² ≤ 30 Q³ γ + 10 Q² ε`. -/
theorem sum_sqrt_fsStep_sq_le (ε γ : ℝ) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (Q : ℕ) :
    (∑ i ∈ Finset.range Q, Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ))) ^ 2 ≤
      30 * (Q : ℝ) ^ 3 * γ + 10 * (Q : ℝ) ^ 2 * ε := by
  have hterm : ∀ i ∈ Finset.range Q, Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ)) ≤
      Real.sqrt (10 * (ε + 2 * (Q : ℝ) * γ)) := by
    intro i hi
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ Q := by exact_mod_cast Finset.mem_range.1 hi
    exact Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right h1 hγ])
  have hsum : ∑ i ∈ Finset.range Q, Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ)) ≤
      Q * Real.sqrt (10 * (ε + 2 * (Q : ℝ) * γ)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    simp
  have h0 : 0 ≤ ∑ i ∈ Finset.range Q, Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ)) := by
    positivity
  calc (∑ i ∈ Finset.range Q, Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ))) ^ 2
      ≤ (Q * Real.sqrt (10 * (ε + 2 * (Q : ℝ) * γ))) ^ 2 := pow_le_pow_left₀ h0 hsum 2
    _ = (Q : ℝ) ^ 2 * (10 * (ε + 2 * (Q : ℝ) * γ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
    _ ≤ 30 * (Q : ℝ) ^ 3 * γ + 10 * (Q : ℝ) ^ 2 * ε := by
        nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q) 3) hγ]

/-- **Soundness of the transformation from round-by-round soundness** (FAEST v3.0,
Theorem 10.46): with `Q = q + 2 ℓ` and every round error at most `ε ≥ 0`, a `q`-query adversary
outputs an accepted proof for `inst` with probability at most `30 Q³ γ + 10 Q² ε`. -/
theorem fs_rbr_sound [NeZero n] (IP : RbrIP Inst PMsg ℓ n) (F : FsDeriv Inst PMsg ℓ m n)
    {Tag : Type} [DecidableEq Tag] (tag : Fin m → Fin n → Tag) (γ ε : ℝ) (inst : Inst)
    (hs : IP.Sound inst) (hc : F.Chained IP tag γ inst) (hε : ∀ i, IP.err i ≤ ε) (hε0 : 0 ≤ ε)
    (A : QAdv m n w q) (out : Fin (m * n * w) → List PMsg × PMsg) :
    ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        prOut (A.withFinalB fun i => fsAccept IP F inst H (out i)) H ≤
      ENNReal.ofReal (30 * ((q + 2 * ℓ : ℕ) : ℝ) ^ 3 * γ +
        10 * ((q + 2 * ℓ : ℕ) : ℝ) ^ 2 * ε) := by
  obtain ⟨w', q', A', z, hq, hz, hA⟩ := exists_qadv_fsAccept IP F tag inst hs A out
  have hle : ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        prOut (A.withFinalB fun i => fsAccept IP F inst H (out i)) H ≤
      ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        prOut (A'.withFinalB fun b => fsPred IP F tag inst (restr (z b) H)) H :=
    Finset.sum_le_sum fun H _ => mul_le_mul_right (hA H) _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hW := prWitness_le (fsPred IP F tag inst) (fun _ => 0) (mono_fsPred IP F tag inst)
      (by intro j x; exact x.elim0) (fsPred_empty IP F tag inst hs) ℓ A' z hz
    refine hle.trans (hW.trans ?_)
    simp
  have hγ : 0 ≤ γ := by
    have hpos : 0 < n := NeZero.pos n
    have h0 : (0 : ℝ) ≤ ((Finset.univ.filter fun e : Fin n =>
        tag ⟨0, hm⟩ e = tag ⟨0, hm⟩ ⟨0, hpos⟩).card : ℝ) / n := by positivity
    exact h0.trans (hc.tag_le _ _)
  have hW := prWitness_le (fsPred IP F tag inst) (fun j => ε + 2 * (j : ℝ) * γ)
    (mono_fsPred IP F tag inst) (stepBound_fsPred IP F tag γ ε inst hs hc hε hε0 hγ)
    (fsPred_empty IP F tag inst hs) ℓ A' z hz
  have hmono : (∑ i ∈ Finset.range (q' + ℓ), Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ))) ^ 2
      ≤ (∑ i ∈ Finset.range (q + 2 * ℓ),
        Real.sqrt (10 * (ε + 2 * ((i + 1 : ℕ) : ℝ) * γ))) ^ 2 := by
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) ?_ 2
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega)) fun i _ _ => Real.sqrt_nonneg _
  calc _ ≤ _ := hle
    _ ≤ _ := hW
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hmono.trans (sum_sqrt_fsStep_sq_le ε γ hε0 hγ _))

end Sound

/-! ## A one-round protocol satisfying the hypotheses -/

section Toy

variable {n : ℕ}

/-- A one-round protocol with unit messages: the state of a prefix is `true` at the transcript
with challenge `0`, and the verifier accepts that transcript. -/
def toyRbr (n : ℕ) [NeZero n] : RbrIP Unit Unit 1 n where
  state _ t := decide (t = [((), 0)])
  accept _ t _ := decide (t = [((), 0)])
  err _ := 1 / n

/-- The derivation of the one-round protocol: the challenge is the hash at the point `0`. -/
def toyFsDeriv (n : ℕ) : FsDeriv Unit Unit 1 1 n where
  pt _ _ _ := 0
  rd i := i + 1

/-- The one-round protocol is round-by-round sound with error `1 / n`. -/
theorem toyRbr_sound [NeZero n] : (toyRbr n).Sound () where
  nil := by simp [toyRbr]
  step := by
    intro t hi p _
    have ht : t = [] := List.length_eq_zero_iff.1 (by omega)
    subst ht
    have h1 : (Finset.univ.filter fun e : Fin n => (toyRbr n).state () ([] ++ [(p, e)]) = true) =
        {0} := by
      ext e
      simp [toyRbr, eq_comm]
    rw [h1]
    simp [toyRbr]
  final := by
    intro t p _ h
    simpa [toyRbr] using h

/-- The derivation of the one-round protocol satisfies the side conditions with the identity
tag at every point and `γ = 1 / n`. -/
theorem toyFsDeriv_chained [NeZero n] :
    (toyFsDeriv n).Chained (toyRbr n) (fun _ => (id : Fin n → Fin n)) (1 / n) () where
  rnd := by
    intro t t' p p' h1 h2 _
    omega
  det := by
    intro t t' p p' e h1 h2 _ _ _ _
    have ht : t = [] := List.length_eq_zero_iff.1 (by omega)
    have ht' : t' = [] := List.length_eq_zero_iff.1 (by omega)
    subst ht ht'
    exact Or.inl (by rw [Subsingleton.elim p p'])
  rd_gt := by
    intro i
    simp [toyFsDeriv]
  gap := by
    intro t p e i h1 h2 h3
    simp only [toyFsDeriv] at h2
    omega
  next := by
    intro s s' c c' p p' r r' e e' _ _ _ h _
    omega
  tag_le := by
    intro x g
    have h1 : (Finset.univ.filter fun e : Fin n => id e = g) = {g} := by
      ext e
      simp [eq_comm]
    rw [h1]
    simp

/-- The bound of `fs_rbr_sound` for the one-round protocol at `n = 1024` and an adversary
without queries: `280 / 1024 < 1`. -/
theorem toy_fs_sound {w : ℕ} (A : QAdv 1 1024 w 0) (out : Fin (1 * 1024 * w) → List Unit × Unit) :
    ∑ H : Fin 1 → Fin 1024, (Fintype.card (Fin 1 → Fin 1024) : ℝ≥0∞)⁻¹ *
        prOut (A.withFinalB fun i => fsAccept (toyRbr 1024) (toyFsDeriv 1024) () H (out i)) H ≤
      ENNReal.ofReal (280 / 1024) := by
  have h := fs_rbr_sound (toyRbr 1024) (toyFsDeriv 1024) (fun _ => id) (1 / 1024) (1 / 1024) ()
    toyRbr_sound toyFsDeriv_chained (fun _ => le_refl _) (by norm_num) A out
  refine h.trans (le_of_eq ?_)
  congr 1
  norm_num

end Toy

end CatCrypt.Quantum.QROM

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.DHReveal

/-!
# The salted oracle Diffie–Hellman source with adaptive reveal, `xhs` as a random oracle

The sources of `Source.lean`, `SourceCorrupt.lean` and `DHReveal.lean` evaluate the extract of a
DH value by a fixed function `xhs : Sec → W → Sec`. A reduction of the source to a Diffie–Hellman
assumption needs `xhs` as a random oracle: the adversary may evaluate `xhs` itself, and the real
answer of an honest extract is the oracle at the salt and the DH value. This module gives that
model and the identical-until-bad step from the real to the ideal game, with the late-reveal terms
of `sodhA_le_R_late`.

## Main definitions

* `roLook` — the lazily sampled random oracle (values from `u`).
* `romExtract`, `romStepA` — one query of the source with adaptive reveal and an own random-oracle
  query `inr (salt, Z)`; the real game (`false`) answers an honest extract by the oracle at
  `(salt, Y ^ e)`, the ideal game (`true`) by a fresh sample at the sorted handle and the salt; a
  dishonest extract is the oracle at `(salt, Y ^ e)` in both games.
* `refuseW`, `LateW` — **the refusing wrapper**, generic in the oracle: a late query (the reveal of
  an index that an honest extract used) is refused, and the used indices are carried along.
* `romStepR` — the refusing source in the random-oracle model.
* `hval`, `THit`, `HitBad` — the DH value of an honest representative; **the hit event**: an
  oracle query (by the adversary or a dishonest extract) at the salt and the DH value of an honest
  entry of the ideal table, or an honest extract whose oracle point is already defined.

## Main results

* `coupleStep_refuseW` — any oracle and its refusing wrapper agree until a late query
  (generalises `coupleStep_sodhA_R`).
* `coupleStep_refuseW_lift` — a coupling of two oracles until a flag lifts to their refusing
  wrappers.
* `coupleStep_romHit` — the real and the ideal game of the source in the random-oracle model agree
  until a hit.
* `romA_gap_le` — **the bound**: the gap of every adversary between the real and the ideal game of
  the source with adaptive reveal in the random-oracle model is at most the probability of a late
  reveal in the real refusing game, plus the probability of a late reveal in the ideal refusing
  game, plus the probability of a hit in the ideal refusing game.
* `hitBad_dh` — a hit at an oracle point names the DH value `g ^ (x_i x_j)` of two generated
  exponents of an honest handle (the point at which a strong-DH reduction embeds its challenge).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.TLS.KeySchedule (IH honIdxI peerSh sortI dhRep)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same)
open scoped ENNReal

/-! ## Couplings of images -/

/-- A coupling of `μ` and `ν` gives a coupling of their images. -/
theorem couples_map_both {X Y X' Y' : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (f : X → X') (g : Y → Y') (Q' : X' → Y' → Prop)
    (hf : ∀ x y, Q x y → Q' (f x) (g y)) : Couples (μ.map f) (ν.map g) Q' := by
  have h' := Couples_bind h (f := PMF.pure ∘ f) (g := PMF.pure ∘ g) (S := Q')
    fun x y hxy => Couples_pure (hf x y hxy)
  rwa [PMF.bind_pure_comp, PMF.bind_pure_comp] at h'

/-- The output probabilities of an event in a flagged run are those of the unflagged run. -/
theorem run_flagWhen_event {σ D R α : Type} (bad : σ → D → R × σ → Prop)
    [∀ s d x, Decidable (bad s d x)] (O : σ → D → PMF (R × σ)) (B : OracleAdv D R α) (s : σ)
    (Ev : Set α) :
    (OracleAdv.run (OracleAdv.flagWhen bad O) B (s, false)).toOuterMeasure {x | x.1 ∈ Ev} =
      (OracleAdv.run O B s).toOuterMeasure {x | x.1 ∈ Ev} := by
  rw [← OracleAdv.run_flagWhen_map bad O B s false, PMF.toOuterMeasure_map_apply]
  rfl

/-! ## The refusing wrapper -/

section Refuse

variable {S Q Rsp : Type}

/-- **The refusing wrapper** of an oracle: the state carries a set `U` of used indices; a late
query (`late U q`) is refused with the answer `refA` and changes nothing; every other query is a
query of the oracle, after which the used indices are `mark U q a` for its answer `a`. -/
noncomputable def refuseW (O : S → Q → PMF (Rsp × S)) (late : (ℕ → Bool) → Q → Bool)
    (mark : (ℕ → Bool) → Q → Rsp → ℕ → Bool) (refA : Rsp) (s : S × (ℕ → Bool)) (q : Q) :
    PMF (Rsp × (S × (ℕ → Bool))) :=
  if late s.2 q then PMF.pure (refA, s) else (O s.1 q).map fun y => (y.1, (y.2, mark s.2 q y.1))

/-- The transition of a late query, as the bad event of the flagged wrapper. -/
def LateW (late : (ℕ → Bool) → Q → Bool) (s : S × (ℕ → Bool)) (q : Q)
    (_ : Rsp × (S × (ℕ → Bool))) : Prop :=
  late s.2 q = true

instance (late : (ℕ → Bool) → Q → Bool) (s : S × (ℕ → Bool)) (q : Q)
    (x : Rsp × (S × (ℕ → Bool))) : Decidable (LateW late s q x) :=
  inferInstanceAs (Decidable (_ = true))

/-- **An oracle and its refusing wrapper agree until a late query.** -/
theorem coupleStep_refuseW (O : S → Q → PMF (Rsp × S)) (late : (ℕ → Bool) → Q → Bool)
    (mark : (ℕ → Bool) → Q → Rsp → ℕ → Bool) (refA : Rsp) :
    CoupleStepG (fun (s₁ : S) (s₂ : S × (ℕ → Bool)) => s₁ = s₂.1) O
      (refuseW O late mark refA) (LateW late) := by
  intro s₁ s₂ q hR
  subst hR
  by_cases hl : late s₂.2 q = true
  · refine couples_of_forall_snd _ _ _ fun y hy x => Or.inl ?_
    simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, -, rfl⟩ := hy
    simp [LateW, hl]
  · have hl' : late s₂.2 q = false := by simpa using hl
    unfold OracleAdv.flagWhen refuseW
    rw [hl']
    simp only [Bool.false_eq_true, ite_false, PMF.map_comp]
    refine couples_map_right (Couples_same _) _ _ fun x y hxy => Or.inr ?_
    subst hxy
    simp [LateW, hl']

/-- **A coupling until a flag lifts to the refusing wrappers**: the flag of the lifted coupling is
set by a query that is not late and sets the flag of the given coupling. -/
theorem coupleStep_refuseW_lift {S₁ S₂ : Type} (O₁ : S₁ → Q → PMF (Rsp × S₁))
    (O₂ : S₂ → Q → PMF (Rsp × S₂)) (Rel : S₁ → S₂ → Prop) (bad : S₂ → Q → Rsp × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (late : (ℕ → Bool) → Q → Bool)
    (mark : (ℕ → Bool) → Q → Rsp → ℕ → Bool) (refA : Rsp) (h : CoupleStepG Rel O₁ O₂ bad) :
    CoupleStepG (fun a b => Rel a.1 b.1 ∧ a.2 = b.2) (refuseW O₁ late mark refA)
      (refuseW O₂ late mark refA) (fun s q y => late s.2 q = false ∧ bad s.1 q (y.1, y.2.1)) := by
  rintro ⟨s₁, U⟩ ⟨s₂, U'⟩ q ⟨hR, hU⟩
  simp only at hR hU
  subst hU
  by_cases hl : late U q = true
  · simp only [refuseW, OracleAdv.flagWhen, hl, ite_true, PMF.pure_map]
    exact Couples_pure (Or.inr ⟨rfl, by simp [hl], hR, rfl⟩)
  · have hl' : late U q = false := by simpa using hl
    have hc := couples_map_both (h s₁ s₂ q hR) (fun y => (y.1, (y.2, mark U q y.1)))
      (fun y => (y.1, ((y.2.1, mark U q y.1), y.2.2)))
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧
        (Rel x.2.1 y.2.1.1 ∧ x.2.2 = y.2.1.2)))
      (by
        rintro x y (hf | ⟨he, hf, hr⟩)
        · exact Or.inl hf
        · exact Or.inr ⟨he, hf, hr, by simp [he]⟩)
    simp only [refuseW, OracleAdv.flagWhen, hl', Bool.false_eq_true, ite_false, PMF.map_comp,
      Bool.false_or] at hc ⊢
    convert hc using 2
    funext y
    simp [hl']

end Refuse

/-! ## The source in the random-oracle model -/

section Rom

variable {W Sec : Type} [DecidableEq W] [DecidableEq Sec]
variable {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc]

/-- The state: the state of the source with adaptive reveal and the table of the random oracle. -/
abbrev RomSt (Sc W Sec : Type) : Type := SodhStA Sc W Sec × (Sec × W → Option Sec)

/-- The queries: the queries of the source and the random-oracle query at a salt and a value. -/
abbrev RomQ (W Sec : Type) : Type := ((Unit ⊕ ℕ) ⊕ IH W × Sec) ⊕ (Sec × W)

/-- The answers: the answers of the source and the value of the random oracle. -/
abbrev RomA (Sc W Sec : Type) : Type := ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) ⊕ Sec

/-- **The lazily sampled random oracle**: a defined point answers its value, a new point samples
from `u` and records it. -/
noncomputable def roLook (u : PMF Sec) (H : Sec × W → Option Sec) (k : Sec × W) :
    PMF (Sec × (Sec × W → Option Sec)) :=
  match H k with
  | some v => PMF.pure (v, H)
  | none => u.map fun v => (v, Function.update H k (some v))

/-- **An extract of the source in the random-oracle model.** An honest handle (both indices
generated and unrevealed) is answered at its sorted handle: in the real game (`false`) by the
oracle at the salt and the DH value `Y ^ e`, in the ideal game (`true`) by a sample of the table
at the sorted handle and the salt. A dishonest handle is answered by the oracle at the salt and its
DH value in both games and logged with its value. -/
noncomputable def romExtract (G : DHGroup Sc W) (u : PMF Sec) (b : Bool) (σ : SodhStA Sc W Sec)
    (H : Sec × W → Option Sec) (x : IH W × Sec) : PMF (RomA Sc W Sec × RomSt Sc W Sec) :=
  match σ.1[x.1.1]? with
  | none => PMF.pure (.inl (.inr none), (σ, H))
  | some e =>
    match peerSh G σ.1 x.1 with
    | none => PMF.pure (.inl (.inr none), (σ, H))
    | some Y =>
      match honIdxI σ.2.1 x.1 with
      | some j =>
        if b then
          match σ.2.2.2 (sortI x.1 j, x.2) with
          | some v => PMF.pure (.inl (.inr (some (sortI x.1 j, v, true))), (σ, H))
          | none => u.map fun v => (.inl (.inr (some (sortI x.1 j, v, true))),
              ((σ.1, σ.2.1, σ.2.2.1, Function.update σ.2.2.2 (sortI x.1 j, x.2) (some v)), H))
        else (roLook u H (x.2, G.exp Y e)).map fun r =>
          (.inl (.inr (some (sortI x.1 j, r.1, true))), (σ, r.2))
      | none =>
        (roLook u H (x.2, G.exp Y e)).map fun r =>
          (.inl (.inr (some ((dhRep σ.2.2.1 x.1 (G.exp Y e)).1, r.1, false))),
            ((σ.1, σ.2.1, (dhRep σ.2.2.1 x.1 (G.exp Y e)).2, σ.2.2.2), r.2))

/-- **One query of the source with adaptive reveal in the random-oracle model.** -/
noncomputable def romStepA (G : DHGroup Sc W) (u : PMF Sec) (b : Bool) (t : RomSt Sc W Sec) :
    RomQ W Sec → PMF (RomA Sc W Sec × RomSt Sc W Sec)
  | .inl (.inl (.inl _)) => (PMF.uniformFintype Sc).map fun x =>
      (.inl (.inl (.inl (G.pub x))), ((t.1.1 ++ [x], t.1.2), t.2))
  | .inl (.inl (.inr i)) => PMF.pure (.inl (.inl (.inr t.1.1[i]?)),
      ((t.1.1, Function.update t.1.2.1 i true, t.1.2.2), t.2))
  | .inl (.inr x) => romExtract G u b t.1 t.2 x
  | .inr k => (roLook u t.2 k).map fun r => (.inr r.1, (t.1, r.2))

/-- The initial state: no exponent, nothing revealed, empty log, table and oracle. -/
def romInit : RomSt Sc W Sec := (([], fun _ => false, [], fun _ => none), fun _ => none)

/-- A late query of the source: the reveal of a used index. -/
def romLate (U : ℕ → Bool) : RomQ W Sec → Bool
  | .inl (.inl (.inl _)) => false
  | .inl (.inl (.inr i)) => U i
  | .inl (.inr _) => false
  | .inr _ => false

/-- The used indices after a query: an honest extract marks the two indices of its handle. -/
def romMark (U : ℕ → Bool) (q : RomQ W Sec) (a : RomA Sc W Sec) : ℕ → Bool :=
  match q with
  | .inl (.inl _) => U
  | .inl (.inr x) =>
    match a with
    | .inl (.inl _) => U
    | .inl (.inr none) => U
    | .inl (.inr (some (_, _, true))) => markH U x.1
    | .inl (.inr (some (_, _, false))) => U
    | .inr _ => U
  | .inr _ => U

/-- **The refusing source in the random-oracle model**: the reveal of an index used by an honest
extract is refused. -/
noncomputable def romStepR (G : DHGroup Sc W) (u : PMF Sec) (b : Bool) :
    RomSt Sc W Sec × (ℕ → Bool) → RomQ W Sec →
      PMF (RomA Sc W Sec × (RomSt Sc W Sec × (ℕ → Bool))) :=
  refuseW (romStepA G u b) romLate romMark (.inl (.inl (.inr none)))

/-! ### The hit event -/

/-- The DH value of an honest representative `(i, inl j)`: `(g ^ x_j) ^ x_i`. -/
def hval (G : DHGroup Sc W) (l : List Sc) (s : IH W) : Option W :=
  match l[s.1]? with
  | none => none
  | some a =>
    match s.2 with
    | .inl j => l[j]?.map fun c => G.exp (G.pub c) a
    | .inr _ => none

/-- The oracle point `k` is the salt and the DH value of an entry of the ideal table. -/
def THit (G : DHGroup Sc W) (l : List Sc) (T : IH W × Sec → Option Sec) (k : Sec × W) : Prop :=
  ∃ s v, T (s, k.1) = some v ∧ hval G l s = some k.2

/-- **The hit event** of a query of the ideal game: an oracle query or a dishonest extract at a new
oracle point that is the salt and the DH value of an entry of the ideal table, or an honest extract
at a new entry whose oracle point is defined or is that of another entry. -/
def HitBad (G : DHGroup Sc W) (t : RomSt Sc W Sec) (q : RomQ W Sec)
    (_ : RomA Sc W Sec × RomSt Sc W Sec) : Prop :=
  match q with
  | .inr k => t.2 k = none ∧ THit G t.1.1 t.1.2.2.2 k
  | .inl (.inr x) =>
    match t.1.1[x.1.1]? with
    | none => False
    | some e =>
      match peerSh G t.1.1 x.1 with
      | none => False
      | some Y =>
        match honIdxI t.1.2.1 x.1 with
        | some j => t.1.2.2.2 (sortI x.1 j, x.2) = none ∧
            (t.2 (x.2, G.exp Y e) ≠ none ∨ THit G t.1.1 t.1.2.2.2 (x.2, G.exp Y e))
        | none => t.2 (x.2, G.exp Y e) = none ∧ THit G t.1.1 t.1.2.2.2 (x.2, G.exp Y e)
  | .inl (.inl _) => False

noncomputable instance (G : DHGroup Sc W) (t : RomSt Sc W Sec) (q : RomQ W Sec)
    (x : RomA Sc W Sec × RomSt Sc W Sec) : Decidable (HitBad G t q x) :=
  Classical.dec _

/-- The relation of the oracle tables: the real oracle `H₁` extends the ideal oracle `H₂` by the
entries of the ideal table at their DH values, and has no other entries. -/
def HRel (G : DHGroup Sc W) (l : List Sc) (T : IH W × Sec → Option Sec)
    (H₁ H₂ : Sec × W → Option Sec) : Prop :=
  (∀ k v, H₂ k = some v → H₁ k = some v) ∧
  (∀ s salt v, T (s, salt) = some v → ∃ Z, hval G l s = some Z ∧ H₁ (salt, Z) = some v) ∧
  (∀ k v, H₁ k = some v → H₂ k = some v ∨ ∃ s, T (s, k.1) = some v ∧ hval G l s = some k.2)

/-- The relation of a real and an ideal state: equal exponents, revealed sets and logs, and
related oracle tables. -/
def RomRel (G : DHGroup Sc W) (t₁ t₂ : RomSt Sc W Sec) : Prop :=
  t₁.1.1 = t₂.1.1 ∧ t₁.1.2.1 = t₂.1.2.1 ∧ t₁.1.2.2.1 = t₂.1.2.2.1 ∧
    HRel G t₂.1.1 t₂.1.2.2.2 t₁.2 t₂.2

theorem romRel_init (G : DHGroup Sc W) : RomRel G (romInit (Sc := Sc) (W := W) (Sec := Sec))
    romInit := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> simp [romInit]

/-! ### The coupling of the real and the ideal game until a hit -/

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
theorem getElem?_append_of_some {α : Type} {l : List α} {i : ℕ} {a : α} (m : List α)
    (h : l[i]? = some a) : (l ++ m)[i]? = some a := by
  have hi : i < l.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hi, h]

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
/-- The DH value of a representative persists when an exponent is generated. -/
theorem hval_append (G : DHGroup Sc W) {l : List Sc} {s : IH W} {Z : W} (x : Sc)
    (h : hval G l s = some Z) : hval G (l ++ [x]) s = some Z := by
  rcases s with ⟨i, j | Y⟩
  · rcases ha : l[i]? with _ | a
    · simp [hval, ha] at h
    · rcases hc : l[j]? with _ | c
      · simp [hval, ha, hc] at h
      · simp only [hval, ha, hc, Option.map_some] at h
        simp [hval, getElem?_append_of_some _ ha, getElem?_append_of_some _ hc, h]
  · rcases ha : l[i]? with _ | a <;> simp [hval, ha] at h

omit [Fintype Sc] [Nonempty Sc] [DecidableEq Sec] in
/-- The DH value of the sorted handle of an honest handle is the value `Y ^ e` of the handle. -/
theorem hval_sortI (G : DHGroup Sc W) {l : List Sc} {R : ℕ → Bool} {h : IH W} {e : Sc} {Y : W}
    {j : ℕ} (he : l[h.1]? = some e) (hY : peerSh G l h = some Y) (hj : honIdxI R h = some j) :
    hval G l (sortI h j) = some (G.exp Y e) := by
  rcases h with ⟨i, j' | Y'⟩
  · simp only [honIdxI] at hj
    split_ifs at hj
    cases hj
    simp only [peerSh, Option.map_eq_some_iff] at hY
    obtain ⟨c, hc, rfl⟩ := hY
    simp only at he
    unfold sortI
    split_ifs
    · simp [hval, he, hc]
    · simp [hval, he, hc, G.exp_pub, mul_comm]
  · simp [honIdxI] at hj

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
/-- The relation of the oracle tables persists when an exponent is generated. -/
theorem hRel_append (G : DHGroup Sc W) {l : List Sc} {T : IH W × Sec → Option Sec}
    {H₁ H₂ : Sec × W → Option Sec} (hH : HRel G l T H₁ H₂) (x : Sc) :
    HRel G (l ++ [x]) T H₁ H₂ := by
  obtain ⟨h1, h2, h3⟩ := hH
  refine ⟨h1, fun s salt v hT => ?_, fun k v hk => ?_⟩
  · obtain ⟨Z, hZ, hH⟩ := h2 s salt v hT
    exact ⟨Z, hval_append G x hZ, hH⟩
  · rcases h3 k v hk with h | ⟨s, hs, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, hval_append G x hv⟩

omit [Fintype Sc] [Nonempty Sc] in
/-- **An oracle query away from a hit**: the real and the ideal oracle answer alike and keep the
relation of the tables. -/
theorem couples_roLook (G : DHGroup Sc W) (u : PMF Sec) {l : List Sc}
    {T : IH W × Sec → Option Sec} {H₁ H₂ : Sec × W → Option Sec} (hH : HRel G l T H₁ H₂)
    (k : Sec × W) (hk : ¬ (H₂ k = none ∧ THit G l T k)) :
    Couples (roLook u H₁ k) (roLook u H₂ k) (fun a b => a.1 = b.1 ∧ HRel G l T a.2 b.2) := by
  obtain ⟨h1, h2, h3⟩ := hH
  rcases hk2 : H₂ k with _ | v
  · have hnt : ¬ THit G l T k := fun ht => hk ⟨hk2, ht⟩
    have hk1 : H₁ k = none := by
      rcases hk1 : H₁ k with _ | v
      · rfl
      · rcases h3 k v hk1 with h | ⟨s, hs, hv⟩
        · rw [hk2] at h
          exact absurd h (by simp)
        · exact absurd ⟨s, v, hs, hv⟩ hnt
    simp only [roLook, hk1, hk2]
    refine couples_map_both (Couples_same u) _ _ _ fun x y hxy => ?_
    subst hxy
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro k' v' hk'
      by_cases e : k' = k
      · subst e
        simpa using hk'
      · simp only [Function.update_of_ne e] at hk' ⊢
        exact h1 k' v' hk'
    · intro s salt v' hT
      obtain ⟨Z, hZ, hH⟩ := h2 s salt v' hT
      refine ⟨Z, hZ, ?_⟩
      have e : (salt, Z) ≠ k := by
        rintro rfl
        rw [hk1] at hH
        exact absurd hH (by simp)
      simp only [Function.update_of_ne e, hH]
    · intro k' v' hk'
      by_cases e : k' = k
      · subst e
        left
        simpa using hk'
      · simp only [Function.update_of_ne e] at hk' ⊢
        exact h3 k' v' hk'
  · have hk1 := h1 k v hk2
    simp only [roLook, hk1, hk2]
    exact Couples_pure ⟨rfl, h1, h2, h3⟩

omit [Fintype Sc] [Nonempty Sc] in
/-- **An honest extract at a new entry away from a hit**: the real oracle records the sample at
the oracle point of the entry, the ideal table at the entry. -/
theorem hRel_honest (G : DHGroup Sc W) {l : List Sc} {T : IH W × Sec → Option Sec}
    {H₁ H₂ : Sec × W → Option Sec} (hH : HRel G l T H₁ H₂) {s : IH W} {salt : Sec} {Z : W}
    (v : Sec) (hZ : hval G l s = some Z) (hT : T (s, salt) = none) (h1n : H₁ (salt, Z) = none)
    (h2n : H₂ (salt, Z) = none) :
    HRel G l (Function.update T (s, salt) (some v)) (Function.update H₁ (salt, Z) (some v))
      H₂ := by
  obtain ⟨h1, h2, h3⟩ := hH
  refine ⟨fun k v' hk => ?_, fun s' salt' v' hT' => ?_, fun k v' hk => ?_⟩
  · have e : k ≠ (salt, Z) := by
      rintro rfl
      rw [h2n] at hk
      exact absurd hk (by simp)
    rw [Function.update_of_ne e]
    exact h1 k v' hk
  · by_cases e : (s', salt') = (s, salt)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp only [Function.update_self, Option.some.injEq] at hT'
      subst hT'
      exact ⟨Z, hZ, by simp⟩
    · rw [Function.update_of_ne e] at hT'
      obtain ⟨Z', hZ', hH⟩ := h2 s' salt' v' hT'
      have e' : (salt', Z') ≠ (salt, Z) := by
        intro e'
        rw [e', h1n] at hH
        exact absurd hH (by simp)
      exact ⟨Z', hZ', by rw [Function.update_of_ne e', hH]⟩
  · by_cases e : k = (salt, Z)
    · subst e
      simp only [Function.update_self, Option.some.injEq] at hk
      subst hk
      exact Or.inr ⟨s, by simp, hZ⟩
    · rw [Function.update_of_ne e] at hk
      rcases h3 k v' hk with h | ⟨s'', hs'', hv''⟩
      · exact Or.inl h
      · have e'' : (s'', k.1) ≠ (s, salt) := by
          intro e''
          rw [e'', hT] at hs''
          exact absurd hs'' (by simp)
        exact Or.inr ⟨s'', by rw [Function.update_of_ne e'', hs''], hv''⟩

/-- **The real and the ideal game of the source in the random-oracle model agree until a hit.** -/
theorem coupleStep_romHit (G : DHGroup Sc W) (u : PMF Sec) :
    CoupleStepG (RomRel G) (romStepA G u false) (romStepA G u true) (HitBad G) := by
  rintro ⟨⟨l, R, L, T₁⟩, H₁⟩ ⟨⟨l', R', L', T⟩, H₂⟩ q ⟨hl, hR, hL, hH⟩
  simp only at hl hR hL hH
  subst hl hR hL
  rcases q with ((⟨⟩ | i) | ⟨h, salt⟩) | k
  · simp only [romStepA, OracleAdv.flagWhen, PMF.map_comp]
    refine couples_map_both (Couples_same _) _ _ _ fun x y hxy => Or.inr ?_
    subst hxy
    have hf : ¬ HitBad G ((l, R, L, T), H₂) (.inl (.inl (.inl ())))
        (.inl (.inl (.inl (G.pub x))), (l ++ [x], R, L, T), H₂) := by simp [HitBad]
    exact ⟨rfl, by simpa using hf, rfl, rfl, rfl, hRel_append G hH x⟩
  · have hf : ∀ y, ¬ HitBad G ((l, R, L, T), H₂) (.inl (.inl (.inr i))) y := by simp [HitBad]
    simp only [romStepA, OracleAdv.flagWhen, PMF.pure_map]
    exact Couples_pure (Or.inr ⟨rfl, by simpa using hf _, rfl, rfl, rfl, hH⟩)
  · rcases he : l[h.1]? with _ | e
    · simp only [romStepA, romExtract, he, OracleAdv.flagWhen, PMF.pure_map]
      exact Couples_pure (Or.inr ⟨rfl, by simp [HitBad, he], rfl, rfl, rfl, hH⟩)
    rcases hY : peerSh G l h with _ | Y
    · simp only [romStepA, romExtract, he, hY, OracleAdv.flagWhen, PMF.pure_map]
      exact Couples_pure (Or.inr ⟨rfl, by simp [HitBad, he, hY], rfl, rfl, rfl, hH⟩)
    rcases hj : honIdxI R h with _ | j
    · by_cases hb : H₂ (salt, G.exp Y e) = none ∧ THit G l T (salt, G.exp Y e)
      · refine couples_of_forall_snd _ _ _ fun y hy _ => Or.inl ?_
        simp only [romStepA, romExtract, he, hY, hj, OracleAdv.flagWhen, PMF.map_comp,
          PMF.support_map, Set.mem_image] at hy
        obtain ⟨z, -, rfl⟩ := hy
        simp [HitBad, he, hY, hj, hb]
      · simp only [romStepA, romExtract, he, hY, hj, OracleAdv.flagWhen, PMF.map_comp]
        refine couples_map_both (couples_roLook G u hH _ hb) _ _ _ fun a b hab => Or.inr ?_
        obtain ⟨he', hr⟩ := hab
        exact ⟨by simp [he'], by simp [HitBad, he, hY, hj, hb], rfl, rfl, rfl, hr⟩
    · have hv := hval_sortI G he hY hj
      rcases hT : T (sortI h j, salt) with _ | v
      · by_cases hb : H₂ (salt, G.exp Y e) ≠ none ∨ THit G l T (salt, G.exp Y e)
        · refine couples_of_forall_snd _ _ _ fun y hy _ => Or.inl ?_
          simp only [romStepA, romExtract, he, hY, hj, hT, OracleAdv.flagWhen, PMF.map_comp,
            PMF.support_map, Set.mem_image, ite_true] at hy
          obtain ⟨z, -, rfl⟩ := hy
          simp [HitBad, he, hY, hj, hT, hb]
        · push Not at hb
          obtain ⟨h2n, hnt⟩ := hb
          have h1n : H₁ (salt, G.exp Y e) = none := by
            rcases h1 : H₁ (salt, G.exp Y e) with _ | v
            · rfl
            · rcases hH.2.2 _ v h1 with h | ⟨s, hs, hv'⟩
              · rw [h2n] at h
                exact absurd h (by simp)
              · exact absurd ⟨s, v, hs, hv'⟩ hnt
          simp only [romStepA, romExtract, he, hY, hj, hT, roLook, h1n, OracleAdv.flagWhen,
            PMF.map_comp, Bool.false_eq_true, ite_true, ite_false]
          refine couples_map_both (Couples_same u) _ _ _ fun a b hab => Or.inr ?_
          subst hab
          exact ⟨rfl, by simp [HitBad, he, hY, hj, hT, h2n, hnt], rfl, rfl, rfl,
            hRel_honest G hH a hv hT h1n h2n⟩
      · obtain ⟨Z, hZ, hHZ⟩ := hH.2.1 _ _ _ hT
        rw [hv, Option.some.injEq] at hZ
        subst hZ
        simp only [romStepA, romExtract, he, hY, hj, hT, roLook, hHZ, OracleAdv.flagWhen,
          PMF.pure_map, Bool.false_eq_true, ite_true, ite_false]
        exact Couples_pure (Or.inr ⟨rfl, by simp [HitBad, he, hY, hj, hT], rfl, rfl, rfl, hH⟩)
  · by_cases hb : H₂ k = none ∧ THit G l T k
    · refine couples_of_forall_snd _ _ _ fun y hy _ => Or.inl ?_
      simp only [romStepA, OracleAdv.flagWhen, PMF.map_comp, PMF.support_map,
        Set.mem_image] at hy
      obtain ⟨z, -, rfl⟩ := hy
      simp [HitBad, hb]
    · simp only [romStepA, OracleAdv.flagWhen, PMF.map_comp]
      refine couples_map_both (couples_roLook G u hH k hb) _ _ _ fun a b hab => Or.inr ?_
      obtain ⟨he, hr⟩ := hab
      exact ⟨by simp [he], by simp [HitBad, hb], rfl, rfl, rfl, hr⟩

/-! ### The bound -/

/-- The hit event of the refusing source: a query that is not refused and is a hit. -/
def RomHit (G : DHGroup Sc W) (s : RomSt Sc W Sec × (ℕ → Bool)) (q : RomQ W Sec)
    (y : RomA Sc W Sec × (RomSt Sc W Sec × (ℕ → Bool))) : Prop :=
  romLate s.2 q = false ∧ HitBad G s.1 q (y.1, y.2.1)

noncomputable instance (G : DHGroup Sc W) (s : RomSt Sc W Sec × (ℕ → Bool)) (q : RomQ W Sec)
    (y : RomA Sc W Sec × (RomSt Sc W Sec × (ℕ → Bool))) : Decidable (RomHit G s q y) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The real and the ideal refusing source agree until a hit.** -/
theorem coupleStep_romHitR (G : DHGroup Sc W) (u : PMF Sec) :
    CoupleStepG (fun a b => RomRel G a.1 b.1 ∧ a.2 = b.2) (romStepR G u false)
      (romStepR G u true) (RomHit G) := by
  exact coupleStep_refuseW_lift (romStepA G u false) (romStepA G u true) (RomRel G)
    (HitBad G) romLate romMark (.inl (.inl (.inr none))) (coupleStep_romHit G u)

/-- **The bound of the source with adaptive reveal in the random-oracle model.** For every
adversary `B` and event `Ev`, the output probabilities of `B` against the real and the ideal game
differ by at most the probability of a late reveal against the real refusing source, plus the
probability of a hit against the ideal refusing source, plus the probability of a late reveal
against the ideal refusing source. The two late-reveal terms are those of `sodhA_le_R_late`
(`lateB_real`, `lateB_ideal` show that they cannot be dropped); the hit term is the term that a
strong-DH reduction bounds (`hitBad_dh`). -/
theorem romA_gap_le (G : DHGroup Sc W) (u : PMF Sec) {α : Type}
    (B : OracleAdv (RomQ W Sec) (RomA Sc W Sec) α) (Ev : Set α) :
    absDiff ((OracleAdv.run (romStepA G u false) B romInit).toOuterMeasure {x | x.1 ∈ Ev})
        ((OracleAdv.run (romStepA G u true) B romInit).toOuterMeasure {x | x.1 ∈ Ev}) ≤
      (OracleAdv.run (OracleAdv.flagWhen (LateW romLate) (romStepR G u false)) B
          ((romInit, fun _ => false), false)).toOuterMeasure {y | y.2.2 = true} +
        (OracleAdv.run (OracleAdv.flagWhen (RomHit G) (romStepR G u true)) B
          ((romInit, fun _ => false), false)).toOuterMeasure {y | y.2.2 = true} +
        (OracleAdv.run (OracleAdv.flagWhen (LateW romLate) (romStepR G u true)) B
          ((romInit, fun _ => false), false)).toOuterMeasure {y | y.2.2 = true} := by
  have h1 := gap_le_of_coupleStep _ _ _ _ (coupleStep_refuseW (romStepA G u false) romLate
    romMark (.inl (.inl (.inr none)))) B romInit (romInit, fun _ => false) rfl Ev _ le_rfl
  have h2 := gap_le_of_coupleStep _ _ _ _ (coupleStep_romHitR G u) B
    (romInit, fun _ => false) (romInit, fun _ => false) ⟨romRel_init G, rfl⟩ Ev _ le_rfl
  have h3 := gap_le_of_coupleStep _ _ _ _ (coupleStep_refuseW (romStepA G u true) romLate
    romMark (.inl (.inl (.inr none)))) B romInit (romInit, fun _ => false) rfl Ev _ le_rfl
  rw [run_flagWhen_event] at h1 h2 h3
  refine (absDiff_triangle _ _ _).trans (add_le_add ((absDiff_triangle _ _ _).trans
    (add_le_add h1 h2)) ?_)
  rw [absDiff_comm]
  exact h3

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
/-- The DH value of a representative is `g ^ (x_j x_i)` for two generated exponents. -/
theorem hval_some (G : DHGroup Sc W) {l : List Sc} {s : IH W} {Z : W}
    (h : hval G l s = some Z) :
    ∃ a j c, l[s.1]? = some a ∧ s.2 = .inl j ∧ l[j]? = some c ∧ Z = G.pub (c * a) := by
  rcases s with ⟨i, j | Y⟩
  · rcases ha : l[i]? with _ | a
    · simp [hval, ha] at h
    · rcases hc : l[j]? with _ | c
      · simp [hval, ha, hc] at h
      · simp only [hval, ha, hc, Option.map_some, Option.some.injEq] at h
        exact ⟨a, j, c, by simp [ha], rfl, by simp [hc], by rw [← h, G.exp_pub]⟩
  · rcases ha : l[i]? with _ | a <;> simp [hval, ha] at h

omit [Fintype Sc] [Nonempty Sc] [DecidableEq Sec] in
/-- **A hit at an oracle point names a DH value of two generated exponents**: an oracle query or a
dishonest extract that sets the hit flag asks the oracle at the salt of an entry of the ideal
table and at `g ^ (x_j x_i)`, the DH value of the two exponents of the entry's handle. This is the
point at which a strong-DH reduction embeds its challenge (`x_i`, `x_j` the challenge exponents)
and tests the query with its oracle. -/
theorem hitBad_dh (G : DHGroup Sc W) (t : RomSt Sc W Sec) (k : Sec × W)
    (y : RomA Sc W Sec × RomSt Sc W Sec) (h : HitBad G t (.inr k) y) :
    ∃ i j a c v, t.1.2.2.2 ((i, .inl j), k.1) = some v ∧ t.1.1[i]? = some a ∧
      t.1.1[j]? = some c ∧ k.2 = G.pub (c * a) := by
  obtain ⟨-, s, v, hs, hv⟩ := h
  obtain ⟨a, j, c, ha, hj, hc, hZ⟩ := hval_some G hv
  rcases s with ⟨i, s2⟩
  simp only at hj ha
  subst hj
  exact ⟨i, j, a, c, v, hs, ha, hc, hZ⟩

/-! ### The entries of the ideal table use only unrevealed exponents -/

/-- **The invariant of the refusing source**: both indices of the handle of every entry of the
ideal table are used, and no used index is revealed. -/
def InvR (s : RomSt Sc W Sec × (ℕ → Bool)) : Prop :=
  (∀ h salt v, s.1.1.2.2.2 (h, salt) = some v →
    s.2 h.1 = true ∧ ∃ j, h.2 = .inl j ∧ s.2 j = true) ∧
  (∀ i, s.2 i = true → s.1.1.2.1 i = false)

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
theorem invR_init : InvR ((romInit : RomSt Sc W Sec), fun _ => false) := by
  refine ⟨fun h salt v hv => ?_, fun i hi => ?_⟩
  · simp [romInit] at hv
  · simp at hi

omit [Fintype Sc] [Nonempty Sc] [DecidableEq Sec] in
theorem markH_sortI {U : ℕ → Bool} {h : IH W} {j : ℕ} (hj : h.2 = .inl j) :
    markH U h (sortI h j).1 = true ∧ ∃ j', (sortI h j).2 = .inl j' ∧ markH U h j' = true := by
  unfold sortI
  split_ifs
  · exact ⟨by simp [markH], j, hj, by simp [markH, hj]⟩
  · exact ⟨by simp [markH, hj], h.1, rfl, by simp [markH]⟩

omit [Fintype Sc] [Nonempty Sc] [DecidableEq Sec] in
/-- The indices marked by an honest extract are unrevealed. -/
theorem markH_unrevealed {U R : ℕ → Bool} {h : IH W} {j : ℕ} (hj : honIdxI R h = some j)
    (hU : ∀ i, U i = true → R i = false) : ∀ i, markH U h i = true → R i = false := by
  rcases h with ⟨i₀, j₀ | Y⟩
  · simp only [honIdxI, Bool.or_eq_true] at hj
    split_ifs at hj with hc
    cases hj
    simp only [not_or, Bool.not_eq_true] at hc
    intro i hi
    simp only [markH, Bool.or_eq_true, decide_eq_true_eq, Sum.inl.injEq] at hi
    rcases hi with (hi | rfl) | rfl
    · exact hU i hi
    · exact hc.1
    · exact hc.2
  · simp [honIdxI] at hj

/-- **The invariant is kept by every query of the ideal refusing source.** -/
theorem invR_step (G : DHGroup Sc W) (u : PMF Sec) (s : RomSt Sc W Sec × (ℕ → Bool))
    (q : RomQ W Sec) (x : RomA Sc W Sec × (RomSt Sc W Sec × (ℕ → Bool))) (hs : InvR s)
    (hx : x ∈ (romStepR G u true s q).support) : InvR x.2 := by
  obtain ⟨⟨⟨l, R, L, T⟩, H⟩, U⟩ := s
  obtain ⟨hT, hU⟩ := hs
  simp only at hT hU
  by_cases hl : romLate U q = true
  · simp only [romStepR, refuseW, hl, ite_true, PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨hT, hU⟩
  · have hl' : romLate U q = false := by simpa using hl
    simp only [romStepR, refuseW, hl', Bool.false_eq_true, ite_false, PMF.support_map,
      Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases q with ((⟨⟩ | i) | ⟨h, salt⟩) | k
    · simp only [romStepA, PMF.support_map, Set.mem_image] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact ⟨hT, hU⟩
    · simp only [romStepA, PMF.mem_support_pure_iff] at hy
      subst hy
      have hi : U i = false := by simpa [romLate] using hl'
      refine ⟨hT, fun m hm => ?_⟩
      simp only [romMark] at hm ⊢
      have hmi : m ≠ i := by rintro rfl; rw [hi] at hm; exact absurd hm (by simp)
      rw [Function.update_of_ne hmi]
      exact hU m hm
    · simp only [romStepA, romExtract] at hy
      rcases he : l[h.1]? with _ | e
      · simp only [he, PMF.mem_support_pure_iff] at hy
        subst hy
        exact ⟨by simpa [romMark] using hT, by simpa [romMark] using hU⟩
      rcases hY : peerSh G l h with _ | Y
      · simp only [he, hY, PMF.mem_support_pure_iff] at hy
        subst hy
        exact ⟨by simpa [romMark] using hT, by simpa [romMark] using hU⟩
      rcases hj : honIdxI R h with _ | j
      · simp only [he, hY, hj, PMF.support_map, Set.mem_image] at hy
        obtain ⟨z, -, rfl⟩ := hy
        exact ⟨by simpa [romMark] using hT, by simpa [romMark] using hU⟩
      · have hj2 : h.2 = .inl j := by
          rcases h with ⟨i₀, j₀ | Y'⟩
          · simp only [honIdxI] at hj
            split_ifs at hj
            cases hj
            rfl
          · simp [honIdxI] at hj
        have hmono : ∀ k, U k = true → markH U h k = true := fun k hk => by simp [markH, hk]
        have hU' := markH_unrevealed hj hU
        rcases hTv : T (sortI h j, salt) with _ | v
        · simp only [he, hY, hj, hTv, ite_true, PMF.support_map, Set.mem_image] at hy
          obtain ⟨z, -, rfl⟩ := hy
          refine ⟨fun h' salt' v' hv' => ?_, by simpa [romMark] using hU'⟩
          simp only [romMark] at hv' ⊢
          by_cases e' : (h', salt') = (sortI h j, salt)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
            exact markH_sortI hj2
          · rw [Function.update_of_ne e'] at hv'
            obtain ⟨h1, j', hj', h2⟩ := hT h' salt' v' hv'
            exact ⟨hmono _ h1, j', hj', hmono _ h2⟩
        · simp only [he, hY, hj, hTv, ite_true, PMF.mem_support_pure_iff] at hy
          subst hy
          refine ⟨fun h' salt' v' hv' => ?_, by simpa [romMark] using hU'⟩
          simp only [romMark] at hv' ⊢
          obtain ⟨h1, j', hj', h2⟩ := hT h' salt' v' hv'
          exact ⟨hmono _ h1, j', hj', hmono _ h2⟩
    · simp only [romStepA, PMF.support_map, Set.mem_image] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact ⟨by simpa [romMark] using hT, by simpa [romMark] using hU⟩

/-- The invariant holds on every state reached by a run of the ideal refusing source. -/
theorem invR_run (G : DHGroup Sc W) (u : PMF Sec) {α : Type}
    (B : OracleAdv (RomQ W Sec) (RomA Sc W Sec) α) :
    ∀ y ∈ (OracleAdv.run (romStepR G u true) B (romInit, fun _ => false)).support, InvR y.2 :=
  OracleAdv.run_support_inv _ InvR (fun s q x hs hx => invR_step G u s q x hs hx) B _ invR_init

omit [Fintype Sc] [Nonempty Sc] [DecidableEq Sec] in
/-- **A hit of the refusing source at an oracle point names two unrevealed exponents**: from a
state of the invariant, an oracle query that sets the hit flag asks the oracle at
`g ^ (x_j x_i)` for two generated exponents `x_i`, `x_j` whose indices are not revealed (and,
the source refusing, never will be). -/
theorem romHit_unrevealed (G : DHGroup Sc W) (s : RomSt Sc W Sec × (ℕ → Bool)) (hs : InvR s)
    (k : Sec × W) (y : RomA Sc W Sec × (RomSt Sc W Sec × (ℕ → Bool)))
    (h : RomHit G s (.inr k) y) :
    ∃ i j a c, s.1.1.1[i]? = some a ∧ s.1.1.1[j]? = some c ∧ k.2 = G.pub (c * a) ∧
      s.1.1.2.1 i = false ∧ s.1.1.2.1 j = false := by
  obtain ⟨i, j, a, c, v, hv, ha, hc, hZ⟩ := hitBad_dh G s.1 k (y.1, y.2.1) h.2
  obtain ⟨h1, j', hj', h2⟩ := hs.1 _ _ _ hv
  simp only [Sum.inl.injEq] at hj'
  subst hj'
  exact ⟨i, j, a, c, ha, hc, hZ, hs.2 _ h1, hs.2 _ h2⟩

/-! ### Adversaries that reveal nothing: the static source -/

/-- A reveal query of the source in the random-oracle model. -/
def romIsReveal : RomQ W Sec → Bool
  | .inl (.inl (.inl _)) => false
  | .inl (.inl (.inr _)) => true
  | .inl (.inr _) => false
  | .inr _ => false

omit [DecidableEq W] [DecidableEq Sec] [Field Sc] [Fintype Sc] [Nonempty Sc] in
/-- **Support invariants of runs whose queries all satisfy `P`.** -/
theorem run_support_inv_allQ {S D R α : Type} (O : S → D → PMF (R × S)) (P : D → Prop)
    (Inv : S → Prop) (hO : ∀ s d x, P d → Inv s → x ∈ (O s d).support → Inv x.2)
    (A : OracleAdv D R α) (hA : OracleAdv.AllQ P A) (s : S) (hs : Inv s) :
    ∀ x ∈ (OracleAdv.run O A s).support, Inv x.2 := by
  induction A generalizing s with
  | ret a =>
    intro x hx
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact hs
  | rand p k ih =>
    intro x hx
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact ih b (hA b) s hs x hx
  | query d k ih =>
    intro x hx
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact ih y.1 (hA.2 y.1) y.2 (hO s d y hA.1 hs hy) x hx

/-- **An adversary that asks no reveal never sets the late-reveal flag.** -/
theorem late_zero_of_revealFree (G : DHGroup Sc W) (u : PMF Sec) (b : Bool) {α : Type}
    (B : OracleAdv (RomQ W Sec) (RomA Sc W Sec) α)
    (hB : OracleAdv.AllQ (fun q => romIsReveal q = false) B) (s : RomSt Sc W Sec × (ℕ → Bool)) :
    (OracleAdv.run (OracleAdv.flagWhen (LateW romLate) (romStepR G u b)) B
      (s, false)).toOuterMeasure {y | y.2.2 = true} = 0 := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro y hy hf
  have := run_support_inv_allQ _ (fun q => romIsReveal q = false) (fun t => t.2 = false)
    (fun t q x hq ht hx => by
      obtain ⟨t, fl⟩ := t
      simp only at ht
      subst ht
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨z, -, rfl⟩ := hx
      rcases q with ((_ | i) | _) | _ <;> simp_all [LateW, romLate, romIsReveal])
    B hB (s, false) rfl y hy
  simp only [Set.mem_ofPred_eq] at hf
  rw [hf] at this
  exact absurd this (by simp)

/-- **The static source in the random-oracle model**: against an adversary that reveals nothing,
the gap between the real and the ideal game is at most the probability of a hit. -/
theorem romA_gap_le_revealFree (G : DHGroup Sc W) (u : PMF Sec) {α : Type}
    (B : OracleAdv (RomQ W Sec) (RomA Sc W Sec) α)
    (hB : OracleAdv.AllQ (fun q => romIsReveal q = false) B) (Ev : Set α) :
    absDiff ((OracleAdv.run (romStepA G u false) B romInit).toOuterMeasure {x | x.1 ∈ Ev})
        ((OracleAdv.run (romStepA G u true) B romInit).toOuterMeasure {x | x.1 ∈ Ev}) ≤
      (OracleAdv.run (OracleAdv.flagWhen (RomHit G) (romStepR G u true)) B
          ((romInit, fun _ => false), false)).toOuterMeasure {y | y.2.2 = true} := by
  have h := romA_gap_le G u B Ev
  rwa [late_zero_of_revealFree G u false B hB, late_zero_of_revealFree G u true B hB, zero_add,
    add_zero] at h

end Rom

end CatCrypt.Crypto.AKE.KSGen

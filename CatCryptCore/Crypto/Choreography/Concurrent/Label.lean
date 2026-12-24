/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.Finset.Basic

/-!
# Viaduct labels

The label layer of a mechanization of Acay, Gancher, Recto and Myers, "Secure Synthesis
of Distributed Cryptographic Applications" (CSF 2024).

## Main definitions

* `PForm H` — positive principal formulas over hosts `H` (`atom`, `top`, `bot`, `and`,
  `or`), interpreted by `PForm.compromised S` for a corruption predicate `S : H → Prop`.
* `PForm.le` — the trust order (`p.le q`: whenever `q` is compromised, so is `p`), decided
  by `PForm.leB` through a disjunctive normal form (`PForm.leB_iff`).
* `Label H` — a confidentiality and an integrity formula; `Label.flowsTo` is the
  information-flow order, with `join`, `meet`, `Label.bot`, `Label.top` and the
  projections `confOnly`, `integOnly` of nonmalleable information flow.
* `Attack H` — a static attack: corrupted hosts and the malicious hosts among them;
  `Label.isPublic` and `Label.isUntrusted` interpret a label under an attack.
* `CorruptionModel H` — a trace type with an extension preorder and a corruption predicate
  monotone along it; `PForm.canFlow` is the flow relation in such a model, and
  `PForm.canFlow_of_le` states that the trust order is sound in every model.
  `Attack.toModel` presents a static attack as a model.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

/-! ## Principal formulas -/

/-- Positive principal formulas over hosts `H`. `top` is never compromised, `bot` always;
`and p q` is compromised when both are, `or p q` when either is. -/
inductive PForm (H : Type) where
  | atom (h : H)
  | top
  | bot
  | and (p q : PForm H)
  | or (p q : PForm H)
  deriving DecidableEq, Repr

namespace PForm

variable {H : Type}

/-- The formula `p` is compromised when the hosts satisfying `S` are corrupted. -/
def compromised (S : H → Prop) : PForm H → Prop
  | atom h => S h
  | top => False
  | bot => True
  | and p q => p.compromised S ∧ q.compromised S
  | or p q => p.compromised S ∨ q.compromised S

/-- `compromised` is monotone in the corruption predicate. -/
theorem compromised_mono {S T : H → Prop} (hST : ∀ h, S h → T h) (p : PForm H) :
    p.compromised S → p.compromised T := by
  induction p with
  | atom h => exact hST h
  | top => exact id
  | bot => exact id
  | and p q ihp ihq => exact fun h => ⟨ihp h.1, ihq h.2⟩
  | or p q ihp ihq => exact fun h => h.elim (fun h => .inl (ihp h)) (fun h => .inr (ihq h))

/-- Boolean evaluation of `compromised` at a Boolean corruption predicate. -/
def compromisedB (f : H → Bool) : PForm H → Bool
  | atom h => f h
  | top => false
  | bot => true
  | and p q => p.compromisedB f && q.compromisedB f
  | or p q => p.compromisedB f || q.compromisedB f

/-- The Boolean evaluation `compromisedB f` returns `true` exactly when `p` is compromised under
the corruption predicate given by `f`. -/
theorem compromisedB_iff (f : H → Bool) (p : PForm H) :
    p.compromisedB f = true ↔ p.compromised (fun h => f h = true) := by
  induction p <;> simp [compromisedB, compromised, *]

/-- Disjunctive normal form: a list of clauses, each a list of hosts; the formula is
compromised when every host of some clause is corrupted (`compromised_iff_dnf`). -/
def dnf : PForm H → List (List H)
  | atom h => [[h]]
  | top => []
  | bot => [[]]
  | and p q => p.dnf.flatMap fun c => q.dnf.map fun d => c ++ d
  | or p q => p.dnf ++ q.dnf

/-- A formula is compromised under `S` exactly when some clause of its disjunctive normal form
consists of hosts in `S`. -/
theorem compromised_iff_dnf (S : H → Prop) (p : PForm H) :
    p.compromised S ↔ ∃ c ∈ p.dnf, ∀ h ∈ c, S h := by
  induction p with
  | atom h => simp [compromised, dnf]
  | top => simp [compromised, dnf]
  | bot => simp [compromised, dnf]
  | and p q ihp ihq =>
    simp only [compromised, dnf, ihp, ihq]
    aesop
  | or p q ihp ihq => simp [compromised, dnf, ihp, ihq, or_and_right, exists_or]

/-- The trust order: `p.le q` when every corruption that compromises `q` compromises `p`
(`q` is at least as strong as `p`). -/
def le (p q : PForm H) : Prop := ∀ S : H → Prop, q.compromised S → p.compromised S

/-- The trust order on principal formulas is reflexive. -/
theorem le_refl (p : PForm H) : p.le p := fun _ h => h

/-- The trust order on principal formulas is transitive. -/
theorem le_trans {p q r : PForm H} (hpq : p.le q) (hqr : q.le r) : p.le r :=
  fun S h => hpq S (hqr S h)

/-- `p.le q` holds exactly when `p` is compromised by the hosts of every clause of the
disjunctive normal form of `q`. -/
theorem le_iff_dnf (p q : PForm H) :
    p.le q ↔ ∀ c ∈ q.dnf, p.compromised (· ∈ c) := by
  constructor
  · intro h c hc
    exact h _ ((compromised_iff_dnf _ q).2 ⟨c, hc, fun _ hx => hx⟩)
  · intro h S hq
    obtain ⟨c, hc, hS⟩ := (compromised_iff_dnf S q).1 hq
    exact compromised_mono hS p (h c hc)

/-- The hosts occurring in a formula, with repetitions. -/
def atoms : PForm H → List H
  | atom h => [h]
  | top => []
  | bot => []
  | and p q => p.atoms ++ q.atoms
  | or p q => p.atoms ++ q.atoms

/-- The sub-lists of a list, each keeping the order of the list. -/
def subsetsOf : List H → List (List H)
  | [] => [[]]
  | h :: t => subsetsOf t ++ (subsetsOf t).map (h :: ·)

/-- Every filter of a list is one of its sub-lists. -/
theorem filter_mem_subsetsOf (f : H → Bool) (l : List H) : l.filter f ∈ subsetsOf l := by
  induction l with
  | nil => simp [subsetsOf]
  | cons h t ih => by_cases hf : f h = true <;> simp [subsetsOf, hf, ih]

/-- Every host of a clause of the normal form occurs in the formula. -/
theorem mem_atoms_of_mem_dnf {q : PForm H} {c : List H} (hc : c ∈ q.dnf) {x : H}
    (hx : x ∈ c) : x ∈ q.atoms := by
  induction q generalizing c with
  | atom h => simp_all [dnf, atoms]
  | top => simp [dnf] at hc
  | bot => simp_all [dnf]
  | and p q ihp ihq =>
    simp only [dnf, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨c₁, h₁, d, hd, rfl⟩ := hc
    simp only [atoms, List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact .inl (ihp h₁ hx)
    · exact .inr (ihq hd hx)
  | or p q ihp ihq =>
    simp only [dnf, List.mem_append] at hc
    simp only [atoms, List.mem_append]
    rcases hc with hc | hc
    · exact .inl (ihp hc hx)
    · exact .inr (ihq hc hx)

variable [DecidableEq H]

/-- Decision procedure for `le`: `p` is compromised at every clause of `q`'s normal form. -/
def leB (p q : PForm H) : Bool :=
  q.dnf.all fun c => p.compromisedB fun h => decide (h ∈ c)

/-- The Boolean check `leB` decides the trust order. -/
theorem leB_iff (p q : PForm H) : p.leB q = true ↔ p.le q := by
  simp [leB, le_iff_dnf, compromisedB_iff]

/-- Decision procedure for `le` by the corruptions of the hosts of `q`: `p` is compromised at
every set of hosts of `q` at which `q` is compromised. Its cost is exponential in the number
of distinct hosts of `q` and linear in the sizes of `p` and `q`. -/
def leBVal (p q : PForm H) : Bool :=
  (subsetsOf q.atoms.dedup).all fun A =>
    !(q.compromisedB fun h => decide (h ∈ A)) || p.compromisedB fun h => decide (h ∈ A)

/-- The Boolean check `leBVal` decides the trust order. -/
theorem leBVal_iff (p q : PForm H) : p.leBVal q = true ↔ p.le q := by
  constructor
  · intro hA
    rw [le_iff_dnf]
    intro c hc
    have hq : q.compromisedB (fun h => decide (h ∈ q.atoms.dedup.filter (· ∈ c))) = true := by
      rw [compromisedB_iff, compromised_iff_dnf]
      exact ⟨c, hc, fun x hx => by simp [hx, mem_atoms_of_mem_dnf hc hx]⟩
    have hp := List.all_eq_true.1 hA _ (filter_mem_subsetsOf (· ∈ c) q.atoms.dedup)
    simp only [hq, Bool.not_true, Bool.false_or, compromisedB_iff] at hp
    exact compromised_mono (fun x hx => (by simpa using hx : x ∈ q.atoms ∧ x ∈ c).2) p hp
  · intro hle
    refine List.all_eq_true.2 fun A _ => ?_
    cases hq : q.compromisedB (fun h => decide (h ∈ A))
    · rfl
    · rw [compromisedB_iff] at hq
      have hp := (compromisedB_iff (fun h => decide (h ∈ A)) p).2 (hle _ hq)
      simp [hp]

/-- The compiled code computes `leB` by `leBVal`. -/
@[csimp] theorem leB_eq_leBVal : @leB = @leBVal := by
  funext H _ p q
  rw [Bool.eq_iff_iff, leB_iff, leBVal_iff]

instance (p q : PForm H) : Decidable (p.le q) := decidable_of_iff _ (leB_iff p q)

end PForm

/-! ## Labels -/

/-- A label: a confidentiality formula and an integrity formula. -/
structure Label (H : Type) where
  conf : PForm H
  integ : PForm H
  deriving DecidableEq, Repr

namespace Label

variable {H : Type}

/-- Information flow: data may become more secret and less trusted. -/
def flowsTo (l₁ l₂ : Label H) : Prop := l₁.conf.le l₂.conf ∧ l₂.integ.le l₁.integ

/-- The information-flow order on labels is reflexive. -/
theorem flowsTo_refl (l : Label H) : l.flowsTo l := ⟨PForm.le_refl _, PForm.le_refl _⟩

/-- The information-flow order on labels is transitive. -/
theorem flowsTo_trans {l₁ l₂ l₃ : Label H} (h₁₂ : l₁.flowsTo l₂) (h₂₃ : l₂.flowsTo l₃) :
    l₁.flowsTo l₃ :=
  ⟨PForm.le_trans h₁₂.1 h₂₃.1, PForm.le_trans h₂₃.2 h₁₂.2⟩

instance : Preorder (Label H) where
  le := flowsTo
  le_refl := flowsTo_refl
  le_trans _ _ _ := flowsTo_trans

/-- Least upper bound in the flow order, up to equivalence. -/
def join (l₁ l₂ : Label H) : Label H := ⟨.and l₁.conf l₂.conf, .or l₁.integ l₂.integ⟩

/-- Greatest lower bound in the flow order, up to equivalence. -/
def meet (l₁ l₂ : Label H) : Label H := ⟨.or l₁.conf l₂.conf, .and l₁.integ l₂.integ⟩

/-- Public and trusted: flows to every label. -/
def bot : Label H := ⟨.bot, .top⟩

/-- Secret and untrusted: every label flows to it. -/
def top : Label H := ⟨.top, .bot⟩

/-- The confidentiality projection, with integrity `bot`. -/
def confOnly (l : Label H) : Label H := ⟨l.conf, .bot⟩

/-- The integrity projection, with confidentiality `bot`. -/
def integOnly (l : Label H) : Label H := ⟨.bot, l.integ⟩

/-- The label of a host `h`. -/
def ofHost (h : H) : Label H := ⟨.atom h, .atom h⟩

/-- The label of the idealized host `MPC(a, b)`: compromised only when both are. -/
def mpc (a b : H) : Label H := ⟨.and (.atom a) (.atom b), .and (.atom a) (.atom b)⟩

/-- The bottom label flows to every label. -/
theorem bot_flowsTo (l : Label H) : bot.flowsTo l :=
  ⟨fun _ _ => trivial, fun _ h => h.elim⟩

/-- Every label flows to the top label. -/
theorem flowsTo_top (l : Label H) : l.flowsTo top :=
  ⟨fun _ h => h.elim, fun _ _ => trivial⟩

/-- A label flows to its join with a second label on the right. -/
theorem flowsTo_join_left (l₁ l₂ : Label H) : l₁.flowsTo (join l₁ l₂) :=
  ⟨fun _ h => h.1, fun _ h => .inl h⟩

/-- A label flows to its join with a second label on the left. -/
theorem flowsTo_join_right (l₁ l₂ : Label H) : l₂.flowsTo (join l₁ l₂) :=
  ⟨fun _ h => h.2, fun _ h => .inr h⟩

/-- The join of two labels flows to every label to which both flow. -/
theorem join_flowsTo {l₁ l₂ l : Label H} (h₁ : l₁.flowsTo l) (h₂ : l₂.flowsTo l) :
    (join l₁ l₂).flowsTo l :=
  ⟨fun S h => ⟨h₁.1 S h, h₂.1 S h⟩, fun S h => h.elim (h₁.2 S) (h₂.2 S)⟩

/-- The meet of two labels flows to the first of them. -/
theorem meet_flowsTo_left (l₁ l₂ : Label H) : (meet l₁ l₂).flowsTo l₁ :=
  ⟨fun _ h => .inl h, fun _ h => h.1⟩

/-- The meet of two labels flows to the second of them. -/
theorem meet_flowsTo_right (l₁ l₂ : Label H) : (meet l₁ l₂).flowsTo l₂ :=
  ⟨fun _ h => .inr h, fun _ h => h.2⟩

/-- A label that flows to two labels flows to their meet. -/
theorem flowsTo_meet {l₁ l₂ l : Label H} (h₁ : l.flowsTo l₁) (h₂ : l.flowsTo l₂) :
    l.flowsTo (meet l₁ l₂) :=
  ⟨fun S h => h.elim (h₁.1 S) (h₂.1 S), fun S h => ⟨h₁.2 S h, h₂.2 S h⟩⟩

variable [DecidableEq H]

/-- Decision procedure for `flowsTo`. -/
def flowsToB (l₁ l₂ : Label H) : Bool := l₁.conf.leB l₂.conf && l₂.integ.leB l₁.integ

/-- The Boolean check `flowsToB` decides the information-flow order. -/
theorem flowsToB_iff (l₁ l₂ : Label H) : l₁.flowsToB l₂ = true ↔ l₁.flowsTo l₂ := by
  simp [flowsToB, flowsTo, PForm.leB_iff]

instance (l₁ l₂ : Label H) : Decidable (l₁.flowsTo l₂) :=
  decidable_of_iff _ (flowsToB_iff l₁ l₂)

end Label

/-! ## Static attacks -/

/-- A static attack: the corrupted hosts (confidentiality lost, semi-honest or malicious)
and the malicious hosts among them. -/
structure Attack (H : Type) where
  corrupt : Finset H
  malicious : Finset H
  malicious_sub : malicious ⊆ corrupt

namespace Label

variable {H : Type}

/-- The attack learns data of label `l`. -/
def isPublic (A : Attack H) (l : Label H) : Prop := l.conf.compromised (· ∈ A.corrupt)

/-- The attack can forge data of label `l`. -/
def isUntrusted (A : Attack H) (l : Label H) : Prop := l.integ.compromised (· ∈ A.malicious)

/-- If `l₁` flows to `l₂` and `l₂` is public under an attack, then `l₁` is public. -/
theorem isPublic_of_flowsTo {A : Attack H} {l₁ l₂ : Label H} (h : l₁.flowsTo l₂)
    (hp : isPublic A l₂) : isPublic A l₁ :=
  h.1 _ hp

/-- If `l₁` flows to `l₂` and `l₁` is untrusted under an attack, then `l₂` is untrusted. -/
theorem isUntrusted_of_flowsTo {A : Attack H} {l₁ l₂ : Label H} (h : l₁.flowsTo l₂)
    (hu : isUntrusted A l₁) : isUntrusted A l₂ :=
  h.2 _ hu

/-- Unfolding lemma of `isPublic` at `join`. -/
theorem isPublic_join (A : Attack H) (l₁ l₂ : Label H) :
    isPublic A (join l₁ l₂) ↔ isPublic A l₁ ∧ isPublic A l₂ := Iff.rfl

/-- Unfolding lemma of `isPublic` at `meet`. -/
theorem isPublic_meet (A : Attack H) (l₁ l₂ : Label H) :
    isPublic A (meet l₁ l₂) ↔ isPublic A l₁ ∨ isPublic A l₂ := Iff.rfl

/-- Unfolding lemma of `isUntrusted` at `join`. -/
theorem isUntrusted_join (A : Attack H) (l₁ l₂ : Label H) :
    isUntrusted A (join l₁ l₂) ↔ isUntrusted A l₁ ∨ isUntrusted A l₂ := Iff.rfl

/-- Unfolding lemma of `isUntrusted` at `meet`. -/
theorem isUntrusted_meet (A : Attack H) (l₁ l₂ : Label H) :
    isUntrusted A (meet l₁ l₂) ↔ isUntrusted A l₁ ∧ isUntrusted A l₂ := Iff.rfl

variable [DecidableEq H]

/-- Decision procedure for `isPublic`. -/
def isPublicB (A : Attack H) (l : Label H) : Bool :=
  l.conf.compromisedB fun h => decide (h ∈ A.corrupt)

/-- Decision procedure for `isUntrusted`. -/
def isUntrustedB (A : Attack H) (l : Label H) : Bool :=
  l.integ.compromisedB fun h => decide (h ∈ A.malicious)

/-- The Boolean check `isPublicB` decides whether a label is public under an attack. -/
theorem isPublicB_iff (A : Attack H) (l : Label H) : isPublicB A l = true ↔ isPublic A l := by
  simp [isPublicB, isPublic, PForm.compromisedB_iff]

/-- The Boolean check `isUntrustedB` decides whether a label is untrusted under an attack. -/
theorem isUntrustedB_iff (A : Attack H) (l : Label H) :
    isUntrustedB A l = true ↔ isUntrusted A l := by
  simp [isUntrustedB, isUntrusted, PForm.compromisedB_iff]

end Label

/-! ## Corruption models -/

/-- A corruption model in the shape of DY-style trace labels: traces ordered by
extension, and a per-host corruption predicate monotone along that order. -/
structure CorruptionModel (H : Type) where
  Tr : Type
  pre : Preorder Tr
  isCorrupt : H → Tr → Prop
  isCorrupt_mono : ∀ h tr tr', pre.le tr tr' → isCorrupt h tr → isCorrupt h tr'

attribute [instance] CorruptionModel.pre

namespace PForm

variable {H : Type}

/-- The formula `p` is compromised at trace `tr` of model `M`. -/
def corruptAt (M : CorruptionModel H) (p : PForm H) (tr : M.Tr) : Prop :=
  p.compromised fun h => M.isCorrupt h tr

/-- In a corruption model, corruption of a formula at a trace persists at every extension of the
trace. -/
theorem corruptAt_mono (M : CorruptionModel H) (p : PForm H) {tr tr' : M.Tr}
    (hle : tr ≤ tr') : p.corruptAt M tr → p.corruptAt M tr' :=
  compromised_mono (fun h => M.isCorrupt_mono h tr tr' hle) p

/-- Unfolding lemma of `corruptAt` at `and`: DY-style `meet`, corrupt iff both are. -/
@[simp] theorem corruptAt_and (M : CorruptionModel H) (p q : PForm H) (tr : M.Tr) :
    (PForm.and p q).corruptAt M tr ↔ p.corruptAt M tr ∧ q.corruptAt M tr := Iff.rfl

/-- Unfolding lemma of `corruptAt` at `or`: DY-style `join`, corrupt iff either is. -/
@[simp] theorem corruptAt_or (M : CorruptionModel H) (p q : PForm H) (tr : M.Tr) :
    (PForm.or p q).corruptAt M tr ↔ p.corruptAt M tr ∨ q.corruptAt M tr := Iff.rfl

/-- Flow in a model: in every extension of `tr`, if `q` is corrupt then so is `p`. -/
def canFlow (M : CorruptionModel H) (p q : PForm H) (tr : M.Tr) : Prop :=
  ∀ tr' : M.Tr, tr ≤ tr' → q.corruptAt M tr' → p.corruptAt M tr'

/-- The trust order is sound in every corruption model, at every trace. -/
theorem canFlow_of_le {p q : PForm H} (h : p.le q) (M : CorruptionModel H) (tr : M.Tr) :
    canFlow M p q tr :=
  fun _ _ hq => h _ hq

end PForm

namespace Attack

variable {H : Type}

/-- The one-trace preorder on `Unit`. -/
@[instance_reducible] def unitPre : Preorder Unit where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

/-- A static attack as a corruption model for confidentiality: one trace, at which the
corrupted hosts are corrupt. -/
def toModel (A : Attack H) : CorruptionModel H where
  Tr := Unit
  pre := unitPre
  isCorrupt h _ := h ∈ A.corrupt
  isCorrupt_mono _ _ _ _ h := h

/-- A static attack as a corruption model for integrity: one trace, at which the
malicious hosts are corrupt. -/
def toMaliciousModel (A : Attack H) : CorruptionModel H where
  Tr := Unit
  pre := unitPre
  isCorrupt h _ := h ∈ A.malicious
  isCorrupt_mono _ _ _ _ h := h

/-- Agreement of `isPublic` with corruption in `toModel` (unfolding lemma). -/
theorem isPublic_iff_corruptAt (A : Attack H) (l : Label H) :
    Label.isPublic A l ↔ l.conf.corruptAt A.toModel () := Iff.rfl

/-- Agreement of `isUntrusted` with corruption in `toMaliciousModel` (unfolding lemma). -/
theorem isUntrusted_iff_corruptAt (A : Attack H) (l : Label H) :
    Label.isUntrusted A l ↔ l.integ.corruptAt A.toMaliciousModel () := Iff.rfl

end Attack

/-! ## Static checks on three hosts -/

/-- Three hosts for the static checks below. -/
inductive Host where
  | alice
  | bob
  | chuck
  deriving DecidableEq, Repr

open Host Label in
example : (mpc alice bob).flowsToB (ofHost alice) = false := by decide

open Host Label PForm in
example : flowsToB (⟨atom alice, .and (atom alice) (atom bob)⟩ : Label Host) (mpc alice bob)
    = true := by decide

open Host Label in
example : (ofHost alice).flowsToB (mpc alice bob) = false := by decide

end CatCrypt.SecureSynthesis

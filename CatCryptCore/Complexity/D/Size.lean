/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.TimeAdm

/-!
# Program size of terms of D, and time admissibility with a size bound

`TimeAdm O n f` bounds the evaluation steps of a realizer and not the size of its term.
`Tm.fcase` branches over a finite ground type with an arbitrary Lean family of terms and costs
one step, so a term can tabulate any map between finite ground types and read it in constant
time. This module defines the size of a term, in which every branch of a family is counted and
every literal is charged by its length, and the admissibility `SizedTimeAdm O n s f`: a
realizer at time `n` whose term has size at most `s`.

The graded laws hold with the two grades separate. In the coproduct the time is the maximum of
the two times and the size is their sum, so one number cannot serve as both grades without
changing the time laws of `TimeAdm`.

The static index of `papp`, `spair` and `icon`, the numeric parameters of a primitive operation
and the number of the location of `get` and `set` are charged by their bit length. The finite
ground types that the semantics reads are charged by their description length `FTy.code`: the
input and output types of a query, at which an oracle may answer with an arbitrary map per pair of
types; the type of `sample`, which fixes the distribution; and the type of `get` and `set`,
which is part of the location. The other type annotations are not counted.

The time-bounded distance `ucCdistTime` has the sized form `ucCdistSized O t s`, the supremum
of the per-distinguisher distance over the distinguishers realized at time `t` by a term of
size at most `s`. It is a pseudometric bounded by `ucCdistTime O t` and by the statistical
distance and monotone in both grades. Pre-composition does not increase it, post-composition
with an arrow realized at `(tk, sk)` moves the grades from `(t, s)` to
`(tk + t + 3, sk + s + 10)`, and the coproduct moves them to `(t + 4, s + 13)`.

No lower bound is proved: it is not shown here that some family of maps has no realizers of
polynomial size, which needs a counting argument over the terms up to their meaning.
`Tm.card_le_size_fcase` shows that the tabulating term has size at least the number of its
branches. The asymptotic classes over both grades (`PolyTimeFam`, `UCTimeNegl`) are in
`CatCryptCore.Complexity.D.Asymptotic`.

## Main definitions

* `FTy.code`: the description length of a finite ground type.
* `Tm.size`: the size of a term.
* `SizedTimeAdm`: time and size admissibility.
* `ucCdistSized`: the computational distance at a time and a size.

## Main results

* `Tm.card_le_size_fcase`, `Tm.card_le_size_ptab`, `Tm.card_le_size_scase`: a family of terms
  costs at least its number of members.
* `Tm.size_rename`: renaming does not change the size.
* `sizedTimeAdm_pure`, `sizedTimeAdm_bind`, `sizedTimeAdm_precomp`, `sizedTimeAdm_mapSum`: the
  graded laws.
* `sizedTimeAdm_inl`, `sizedTimeAdm_inr`, `sizedTimeAdm_ofBody`, `sizedTimeAdm_const_true`:
  realizers with their sizes.
* `ucCdistSized_le_sdist`, `ucCdistSized_triangle`, `ucCdistSized_mono`,
  `ucCdistSized_comp_left`, `ucCdistSized_comp_right`, `ucCdistSized_mapSum_le`: the laws of
  the distance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

open CatCrypt.Core CatCrypt.Crypto UCMonad
open scoped ENNReal

/-! ## Sizes of literals and primitives -/

/-- The length in bits of a value of a finite ground type. -/
def FTy.bits : FTy → ℕ
  | .unit => 0
  | .bool => 1
  | .word w => w
  | .fin n => Nat.size n
  | .tab q r => q * r.bits

/-- The description length of a finite ground type: one for its constructor, plus the bit length
`Nat.size` of each numeric parameter, plus the description length of the entry type of a table. -/
@[simp] def FTy.code : FTy → ℕ
  | .unit => 1
  | .bool => 1
  | .word w => 1 + Nat.size w
  | .fin n => 1 + Nat.size n
  | .tab q r => 1 + Nat.size q + r.code

/-- The description length of a finite ground type is positive. -/
theorem FTy.code_pos (f : FTy) : 0 < f.code := by
  cases f <;> simp only [FTy.code] <;> omega

/-- The size of a primitive operation: one, plus the length of its numeric parameter. -/
def Prim.size {a b : Ty} : Prim a b → ℕ
  | .wadd w => 1 + Nat.size w
  | .wsub w => 1 + Nat.size w
  | .wmul w => 1 + Nat.size w
  | .wand w => 1 + Nat.size w
  | .wor w => 1 + Nat.size w
  | .wxor w => 1 + Nat.size w
  | .wnot w => 1 + Nat.size w
  | .wshl w => 1 + Nat.size w
  | .wshr w => 1 + Nat.size w
  | .weq w => 1 + Nat.size w
  | .wult w => 1 + Nat.size w
  | .wofNat w => 1 + Nat.size w
  | .wtoNat w => 1 + Nat.size w
  | .wcast w v => 1 + Nat.size w + Nat.size v
  | .finAdd n => 1 + Nat.size n
  | .finSub n => 1 + Nat.size n
  | .finMul n => 1 + Nat.size n
  | .finEq n => 1 + Nat.size n
  | .finLt n => 1 + Nat.size n
  | .finOfNat n => 1 + Nat.size n
  | .finToNat n => 1 + Nat.size n
  | _ => 1

/-! ## Term size -/

/-- The size of a term: the number of its nodes, where a family of terms over a finite ground
type counts every member, a literal or a static index is charged by its length, and the finite
ground types of `sample`, `get`, `set` and `query` are charged by their description length
`FTy.code`. -/
def Tm.size : {Γ : List Ty} → {τ : Ty} → Tm Γ τ → ℕ
  | _, _, .var _ => 1
  | _, _, .lam b => 1 + b.size
  | _, _, .app f x => 1 + f.size + x.size
  | _, _, .letE e b => 1 + e.size + b.size
  | _, _, .seq e b => 1 + e.size + b.size
  | _, _, .natLit n => 1 + Nat.size n
  | _, _, .lit f _ => 1 + f.bits
  | _, _, .prim p x => p.size + x.size
  | _, _, .pair x y => 1 + x.size + y.size
  | _, _, .fst p => 1 + p.size
  | _, _, .snd p => 1 + p.size
  | _, _, .inl x => 1 + x.size
  | _, _, .inr x => 1 + x.size
  | _, _, .case s l r => 1 + s.size + l.size + r.size
  | _, _, .ite c t e => 1 + c.size + t.size + e.size
  | _, _, .nil => 1
  | _, _, .cons x xs => 1 + x.size + xs.size
  | _, _, .lcase xs n c => 1 + xs.size + n.size + c.size
  | _, _, .foldl f i xs => 1 + f.size + i.size + xs.size
  | _, _, .iter n f i => 1 + n.size + f.size + i.size
  | _, _, .sample f => 1 + f.code
  | _, _, .get n f => 1 + Nat.size n + f.code
  | _, _, .set n f x => 1 + Nat.size n + f.code + x.size
  | _, _, .query d r x => 1 + d.code + r.code + x.size
  | _, _, .fail => 1
  | _, _, .con x => 1 + x.size
  | _, _, .fold g x => 1 + g.size + x.size
  | _, _, .icon (f := f) x => 1 + f.bits + x.size
  | _, _, .ifold (c := c) g x => 1 + g.size + x.size
  | _, _, .ptab (f := f) ts => 1 + ∑ j : f.den, (ts j).size
  | _, _, .papp (f := f) (B := B) t _ => 1 + f.bits + t.size
  | _, _, .spair (f := f) _ x => 1 + f.bits + x.size
  | _, _, .scase (f := f) s ks => 1 + s.size + ∑ j : f.den, (ks j).size
  | _, _, .fcase (f := f) i ks => 1 + i.size + ∑ j : f.den, (ks j).size

theorem Prim.size_pos {a b : Ty} (p : Prim a b) : 0 < p.size := by
  cases p <;> simp only [Prim.size] <;> omega

theorem Tm.size_pos {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) : 0 < t.size := by
  cases t <;> simp only [Tm.size] <;>
    first
      | omega
      | exact Nat.add_pos_left (Prim.size_pos _) _

theorem card_le_sum_size {f : FTy} {Γ : f.den → List Ty} {τ : f.den → Ty}
    (ts : (j : f.den) → Tm (Γ j) (τ j)) : Fintype.card f.den ≤ ∑ j, (ts j).size := by
  rw [Fintype.card_eq_sum_ones]
  exact Finset.sum_le_sum fun j _ => (ts j).size_pos

theorem Tm.card_le_size_fcase {Γ : List Ty} {f : FTy} {c : Ty} (i : Tm Γ (.base f))
    (ks : f.den → Tm Γ c) : Fintype.card f.den ≤ (Tm.fcase i ks).size := by
  have := card_le_sum_size ks
  simp only [Tm.size]
  omega

theorem Tm.card_le_size_ptab {Γ : List Ty} {f : FTy} {B : f.den → Ty}
    (ts : (j : f.den) → Tm Γ (B j)) : Fintype.card f.den ≤ (Tm.ptab ts).size := by
  have := card_le_sum_size ts
  simp only [Tm.size]
  omega

theorem Tm.card_le_size_scase {Γ : List Ty} {f : FTy} {B : f.den → Ty} {c : Ty}
    (s : Tm Γ (.sig f B)) (ks : (j : f.den) → Tm (B j :: Γ) c) :
    Fintype.card f.den ≤ (Tm.scase s ks).size := by
  have := card_le_sum_size ks
  simp only [Tm.size]
  omega

theorem Tm.size_rename {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) :
    ∀ {Δ : List Ty} (r : Ren Γ Δ), (t.rename r).size = t.size := by
  induction t <;> intro Δ r <;> simp_all [Tm.rename, Tm.size]

theorem Tm.size_weaken {Γ : List Ty} {τ : Ty} (t : Tm [] τ) :
    (t.weaken : Tm Γ τ).size = t.size :=
  t.size_rename _

theorem Tm.size_compose {Γ : List Ty} {a b c : Ty} (g : Tm Γ (.arr b c))
    (f : Tm Γ (.arr a b)) : (Tm.compose g f).size = g.size + f.size + 10 := by
  simp only [Tm.compose, Tm.composeT, Tm.size]
  omega

theorem Tm.size_sumMap {a b c d : Ty} (f : Tm [] (.arr a b)) (g : Tm [] (.arr c d)) :
    (Tm.sumMap f g).size = f.size + g.size + 9 := by
  simp only [Tm.sumMap, sumMapBody, Tm.size, Tm.size_weaken]
  omega

/-! ## Admissibility with a size bound -/

/-- A closed D-term of size at most `s` realizes `f` at time `n`. -/
def SizedTimeAdm (O : CTree.Oracle) {a b : Ty} (n s : ℕ) (f : Val a → SPComp (Val b)) : Prop :=
  a.FO ∧ b.FO ∧ ∃ r : TimeRealizer O n f, r.term.size ≤ s

variable {O : CTree.Oracle} {a b c d : Ty}

theorem SizedTimeAdm.timeAdm {n s : ℕ} {f : Val a → SPComp (Val b)}
    (h : SizedTimeAdm O n s f) : TimeAdm O n f :=
  ⟨h.1, h.2.1, h.2.2.elim fun r _ => ⟨r⟩⟩

theorem SizedTimeAdm.mono {n m s s' : ℕ} {f : Val a → SPComp (Val b)}
    (h : SizedTimeAdm O n s f) (hnm : n ≤ m) (hs : s ≤ s') : SizedTimeAdm O m s' f :=
  ⟨h.1, h.2.1, h.2.2.elim fun r hr => ⟨r.relax hnm, hr.trans hs⟩⟩

theorem sizedTimeAdm_pure (O : CTree.Oracle) (ha : a.FO) :
    SizedTimeAdm O 1 2 (fun x : Val a => SPComp.pure x) :=
  ⟨ha, ha, TimeRealizer.pure O a, by simp [TimeRealizer.pure, Tm.size]⟩

theorem sizedTimeAdm_bind {n m s s' : ℕ} {f : Val a → SPComp (Val b)}
    {g : Val b → SPComp (Val c)} (hf : SizedTimeAdm O n s f) (hg : SizedTimeAdm O m s' g) :
    SizedTimeAdm O (n + m + 3) (s + s' + 10) (fun x => f x >>= g) := by
  obtain ⟨ha, -, rf, hrf⟩ := hf
  obtain ⟨-, hc, rg, hrg⟩ := hg
  refine ⟨ha, hc, rf.bind rg, ?_⟩
  change (Tm.compose rg.term rf.term).size ≤ _
  rw [Tm.size_compose]
  omega

theorem sizedTimeAdm_precomp {p n s s' : ℕ} {φ : Val a → Val b}
    {g : Val b → SPComp (Val c)} (hφ : SizedTimeAdm O p s (fun x => SPComp.pure (φ x)))
    (hg : SizedTimeAdm O n s' g) : SizedTimeAdm O (p + n + 3) (s + s' + 10) (g ∘ φ) := by
  have e : (fun x => SPComp.pure (φ x) >>= g) = g ∘ φ :=
    funext fun x => SPComp.pure_bind (φ x) g
  exact e ▸ sizedTimeAdm_bind hφ hg

theorem sizedTimeAdm_mapSum {n m s s' : ℕ} {f : Val a → SPComp (Val b)}
    {g : Val c → SPComp (Val d)} (hf : SizedTimeAdm O n s f) (hg : SizedTimeAdm O m s' g) :
    SizedTimeAdm (a := .sum a c) (b := .sum b d) O (max n m + 2) (s + s' + 9) (mapSum f g) := by
  obtain ⟨ha, hb, rf, hrf⟩ := hf
  obtain ⟨hc, hd, rg, hrg⟩ := hg
  refine ⟨⟨ha, hc⟩, ⟨hb, hd⟩, rf.mapSum rg, ?_⟩
  change (Tm.sumMap rf.term rg.term).size ≤ _
  rw [Tm.size_sumMap]
  omega

/-- The left injection, at time `1` and size `3`. -/
theorem sizedTimeAdm_inl (O : CTree.Oracle) (ha : a.FO) (hc : c.FO) :
    SizedTimeAdm (a := a) (b := .sum a c) O 1 3
      (fun x : Val a => SPComp.pure (Sum.inl x : Val a ⊕ Val c)) :=
  ⟨ha, ⟨ha, hc⟩, TimeRealizer.inl a c O, by simp [TimeRealizer.inl, Tm.size]⟩

/-- The right injection, at time `1` and size `3`. -/
theorem sizedTimeAdm_inr (O : CTree.Oracle) (ha : a.FO) (hc : c.FO) :
    SizedTimeAdm (a := c) (b := .sum a c) O 1 3
      (fun x : Val c => SPComp.pure (Sum.inr x : Val a ⊕ Val c)) :=
  ⟨hc, ⟨ha, hc⟩, TimeRealizer.inr a c O, by simp [TimeRealizer.inr, Tm.size]⟩

/-- The realizer `λx. body` of a body that costs at most `B`: time `B + 1`, size one more than
the size of the body. -/
theorem sizedTimeAdm_ofBody (ha : a.FO) (hb : b.FO) (body : Tm [a] b) (B : ℕ)
    (hcost : ∀ v, body.cost (Env.nil.cons v) ≤ B) (f : Val a → SPComp (Val b))
    (hden : ∀ x, body.denote O (Env.nil.cons x) = f x) :
    SizedTimeAdm O (B + 1) (1 + body.size) f :=
  ⟨ha, hb, TimeRealizer.ofBody O ha hb body B hcost f hden, by
    simp [TimeRealizer.ofBody, Tm.size]⟩

/-- The constant distinguisher `λx. true`, at time `1` and size `3`. -/
theorem sizedTimeAdm_const_true (hb : b.FO) :
    SizedTimeAdm (b := .bool) O 1 3 (fun _ : Val b => SPComp.pure true) :=
  (sizedTimeAdm_ofBody (b := .bool) hb trivial (.lit .bool true) 0 (fun _ => le_refl _) _
    (fun _ => rfl)).mono le_rfl (by simp [Tm.size, FTy.bits])

/-! ## The computational distance at a time and a size -/

section Distance

variable (O)

/-- The computational distance at time `t` and size `s`: the supremum of the per-distinguisher
distance over the distinguishers realized at time `t` by a term of size at most `s`. -/
noncomputable def ucCdistSized {α : Type} {b : Ty} (t s : ℕ) (f g : α → SPComp (Val b)) :
    ℝ≥0∞ :=
  ⨆ (D : Val b → SPComp Bool) (_ : SizedTimeAdm (b := .bool) O t s D), spcomp_distComp f g D

variable {O}

theorem ucCdistSized_le_ucCdistTime {α : Type} {b : Ty} (t s : ℕ) (f g : α → SPComp (Val b)) :
    ucCdistSized O t s f g ≤ ucCdistTime O t f g :=
  iSup₂_le fun D hD =>
    le_iSup₂ (f := fun D (_ : TimeAdm (b := .bool) O t D) => spcomp_distComp f g D) D
      hD.timeAdm

theorem ucCdistSized_le_sdist {α : Type} {b : Ty} (t s : ℕ) (f g : α → SPComp (Val b)) :
    ucCdistSized O t s f g ≤ sdist f g :=
  (ucCdistSized_le_ucCdistTime t s f g).trans (ucCdistTime_le_sdist t f g)

theorem ucCdistSized_self {α : Type} {b : Ty} (t s : ℕ) (f : α → SPComp (Val b)) :
    ucCdistSized O t s f f = 0 := by
  simp [ucCdistSized, spcomp_distComp_self]

theorem ucCdistSized_sym {α : Type} {b : Ty} (t s : ℕ) (f g : α → SPComp (Val b)) :
    ucCdistSized O t s f g = ucCdistSized O t s g f := by
  simp only [ucCdistSized, spcomp_distComp_comm f g]

theorem ucCdistSized_triangle {α : Type} {b : Ty} (t s : ℕ) (f g h : α → SPComp (Val b)) :
    ucCdistSized O t s f h ≤ ucCdistSized O t s f g + ucCdistSized O t s g h := by
  refine iSup₂_le fun D hD => (spcomp_distComp_triangle f g h D).trans (add_le_add ?_ ?_)
  · exact le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O t s D) =>
      spcomp_distComp f g D) D hD
  · exact le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O t s D) =>
      spcomp_distComp g h D) D hD

theorem ucCdistSized_mono {α : Type} {b : Ty} {t t' s s' : ℕ} (htt : t ≤ t') (hss : s ≤ s')
    (f g : α → SPComp (Val b)) : ucCdistSized O t s f g ≤ ucCdistSized O t' s' f g :=
  iSup₂_le fun D hD =>
    le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O t' s' D) => spcomp_distComp f g D) D
      (hD.mono htt hss)

/-- Post-composition with an arrow realized at time `tk` and size `sk` moves the time to
`tk + t + 3` and the size to `sk + s + 10`. -/
theorem ucCdistSized_comp_right {α : Type} {b c : Ty} {tk sk : ℕ} (t s : ℕ)
    (f g : α → SPComp (Val b)) (k : Val b → SPComp (Val c)) (hk : SizedTimeAdm O tk sk k) :
    ucCdistSized O t s (fun x => SPComp.bind (f x) k) (fun x => SPComp.bind (g x) k) ≤
      ucCdistSized O (tk + t + 3) (sk + s + 10) f g := by
  refine iSup₂_le fun D hD => ?_
  rw [spcomp_distComp_bind_right]
  exact le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O (tk + t + 3) (sk + s + 10) D) =>
    spcomp_distComp f g D) (fun y => SPComp.bind (k y) D) (sizedTimeAdm_bind hk hD)

/-- Pre-composition with any arrow does not increase the distance. -/
theorem ucCdistSized_comp_left {α β : Type} {c : Ty} (t s : ℕ) (f : α → SPComp β)
    (g₁ g₂ : β → SPComp (Val c)) :
    ucCdistSized O t s (fun x => SPComp.bind (f x) g₁) (fun x => SPComp.bind (f x) g₂) ≤
      ucCdistSized O t s g₁ g₂ :=
  iSup₂_le fun D hD => (spcomp_distComp_bind_left f g₁ g₂ D).trans
    (le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O t s D) =>
      spcomp_distComp g₁ g₂ D) D hD)

/-- Sequential composition of close arrows: the first hop is measured at time `tk + t + 3` and
size `sk + s + 10`. -/
theorem ucCdistSized_comp_add {α : Type} {b c : Ty} {tk sk : ℕ} (t s : ℕ)
    (f₁ f₂ : α → SPComp (Val b)) (g₁ g₂ : Val b → SPComp (Val c))
    {ε₁ ε₂ : ℝ≥0∞}
    (hf : ucCdistSized O (tk + t + 3) (sk + s + 10) f₁ f₂ ≤ ε₁)
    (hg₁ : SizedTimeAdm O tk sk g₁) (hg : ucCdistSized O t s g₁ g₂ ≤ ε₂) :
    ucCdistSized O t s (fun x => SPComp.bind (f₁ x) g₁) (fun x => SPComp.bind (f₂ x) g₂) ≤
      ε₁ + ε₂ :=
  (ucCdistSized_triangle t s _ (fun x => SPComp.bind (f₂ x) g₁) _).trans
    (add_le_add ((ucCdistSized_comp_right t s f₁ f₂ g₁ hg₁).trans hf)
      ((ucCdistSized_comp_left t s f₂ g₁ g₂).trans hg))

/-- Parallel composition: each component is measured at time `t + 4` and size `s + 13`. -/
theorem ucCdistSized_mapSum_le {α₁ α₂ : Type} {b₁ b₂ : Ty} (t s : ℕ)
    (f₁ f₂ : α₁ → SPComp (Val b₁)) (g₁ g₂ : α₂ → SPComp (Val b₂)) :
    ucCdistSized O (b := .sum b₁ b₂) t s (mapSum f₁ g₁) (mapSum f₂ g₂) ≤
      ucCdistSized O (t + 4) (s + 13) f₁ f₂ ⊔ ucCdistSized O (t + 4) (s + 13) g₁ g₂ := by
  refine iSup₂_le fun D hD =>
    (spcomp_distComp_mapSum f₁ f₂ g₁ g₂ D).trans (sup_le_sup ?_ ?_)
  · have h := sizedTimeAdm_precomp (sizedTimeAdm_inl O hD.1.1 hD.1.2) hD
    exact le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O (t + 4) (s + 13) D) =>
      spcomp_distComp f₁ f₂ D) (fun y => D (Sum.inl y)) (h.mono (by omega) (by omega))
  · have h := sizedTimeAdm_precomp (sizedTimeAdm_inr O hD.1.1 hD.1.2) hD
    exact le_iSup₂ (f := fun D (_ : SizedTimeAdm (b := .bool) O (t + 4) (s + 13) D) =>
      spcomp_distComp g₁ g₂ D) (fun y => D (Sum.inr y)) (h.mono (by omega) (by omega))

end Distance

end CatCrypt.Complexity.D

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Crypto.Assumptions.DDH
public import CatCryptCore.Crypto.KeyedGames.DDH
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# The `ddh` rule of Squirrel's logic with a concrete bound

Exponentiation is read off the function signature, as the hash under a key is in
`CatCrypt.Crypto.SquirrelLogic.PRF`: a `DHSpot` names a function symbol `fexp`, read as
`x ↦ g^x`, a hash symbol `hdh`, read as `(x, y) ↦ g^(xy)`, and two exponent names `a[ia]` and
`b[ib]`. The three Diffie-Hellman shapes are `g^a = fexp(a[ia])`, `g^b = fexp(b[ib])` and
`g^(ab) = hdh(a[ia], b[ib])`. A protocol reads the exponents only in these shapes when, after
the shapes are replaced by variables (`STm.dhAbs`), the names `a[ia]` and `b[ib]` do not
occur (`STm.DHSep`, a Boolean test). The rule is an instance of the generic `crypto` rule
(`crypto_rule`) at the DDH equivalence `ddhEquiv`, whose oracles answer the three shapes.

## Main results

* `DHVar`, `DHSpot` — the three variables and the shapes.
* `STm.dhAbs`, `STm.bind_dhAbs` — the term with the shapes replaced by variables; substituting
  the shapes back gives the term.
* `SqProto.dhSubst P d σ` — the protocol with the shapes replaced by the terms `σ`;
  `SqProto.ddhIdeal` replaces `g^(ab)` by `femb(c[ic])` for a fresh name `c[ic]`.
* `expDDH` — the Diffie-Hellman definition of core (`DDHDef`) of the exponent type `X`, with the
  key pair `(priv x, pub x)` of a uniform exponent `x`.
* `NameLens.name`, `NameLens.prod` — the lens onto one name and the product of two lenses.
* `ddhIface`, `ddhEquiv` — the DDH equivalence: three oracles of no argument answering
  `g^a`, `g^b` and `g^(ab)` (left) or a uniform group element (right); `ddhOfOracle` — a DDH
  adversary from an oracle adversary; `ddhEquiv_adv` — the advantage of the equivalence is the
  DDH advantage of `ddhOfOracle`.
* `STm.ddhSim`, `SqProto.ddhSim`, `SqProto.ddhSim_deduces_left`,
  `SqProto.ddhSim_deduces_right` — the simulator, which calls an oracle at each shape, and its
  bi-deduction of `P` and of `P.ddhIdeal`.
* `ddhRed` — the reduction: `ddhOfOracle` of the reduction of the environment against the
  oracle protocol of the simulator.
* `ddh_rule` — `Indist P.sys (P.ddhIdeal d femb c ic).sys` with bound `DDH_Advantage` of `ddhRed`.

The section `Examples` instantiates the rule at a Diffie-Hellman exchange whose key output is
replaced by a random group element (`dhExchange_ddh`), and checks the bound at a one-element
group, where every DDH advantage is `0` (`ddhAdvantage_unit`, `dhExchange_ddh_unit`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions
  (DDHDef DDH_Adversary DDH_Advantage DDH_Game_Real DDH_Game_Ideal)
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Diffie-Hellman shapes -/

/-- The Diffie-Hellman shapes over `F`: the function symbol `fexp` of exponentiation of the
generator, the hash symbol `hdh` of the shared value, and the exponent names `a[ia]`, `b[ib]`. -/
structure DHSpot (N : NameSig) (F : FunSig N) where
  /-- Exponentiation of the generator. -/
  fexp : F.Fn
  /-- The shared value `g^(xy)` of two exponents. -/
  hdh : F.Hs
  /-- Symbol of the first exponent. -/
  a : N.Sym
  /-- Index of the first exponent. -/
  ia : N.Idx a
  /-- Symbol of the second exponent. -/
  b : N.Sym
  /-- Index of the second exponent. -/
  ib : N.Idx b

/-- The three shapes as terms: `fexp(a[ia])`, `fexp(b[ib])`, `hdh(a[ia], b[ib])`. -/
def DHSpot.real (d : DHSpot N F) {V : Type} : DHVar → STm N F V
  | .ga => .fn d.fexp (.name d.a d.ia)
  | .gb => .fn d.fexp (.name d.b d.ib)
  | .gab => .hash d.hdh (.name d.a d.ia) (.name d.b d.ib)

/-- The shapes with `g^(ab)` replaced by `femb(c[ic])`. -/
def DHSpot.ideal (d : DHSpot N F) (femb : F.Fn) (c : N.Sym) (ic : N.Idx c) {V : Type} :
    DHVar → STm N F V
  | .ga => d.real .ga
  | .gb => d.real .gb
  | .gab => .fn femb (.name c ic)

namespace STm

variable {V : Type}

/-- Whether the term is the name `s[y]`. -/
def isName (s : N.Sym) (y : N.Idx s) : STm N F V → Bool
  | name s' y' => decide ((⟨s', y'⟩ : (s : N.Sym) × N.Idx s) = ⟨s, y⟩)
  | _ => false

/-- A term passing `isName s y` is the name `s[y]`. -/
theorem eq_name_of_isName {s : N.Sym} {y : N.Idx s} {t : STm N F V}
    (h : t.isName s y = true) : t = name s y := by
  cases t <;> simp only [isName, Bool.false_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  cases h
  rfl

variable [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- The term with the shapes `g^a`, `g^b` and `g^(ab)` of `d` replaced by the variables `ga`,
`gb` and `gab`. -/
def dhAbs (d : DHSpot N F) : STm N F Empty → STm N F DHVar
  | name s i => name s i
  | cst x => cst x
  | bool x => bool x
  | fn f t =>
    if (decide (f = d.fexp) && t.isName d.a d.ia) = true then var .ga
    else if (decide (f = d.fexp) && t.isName d.b d.ib) = true then var .gb
    else fn f (dhAbs d t)
  | hash h t u =>
    if (decide (h = d.hdh) && t.isName d.a d.ia && u.isName d.b d.ib) = true then var .gab
    else hash h (dhAbs d t) (dhAbs d u)
  | pair t u => pair (dhAbs d t) (dhAbs d u)
  | fst t => fst (dhAbs d t)
  | snd t => snd (dhAbs d t)
  | ite c t e => ite (dhAbs d c) (dhAbs d t) (dhAbs d e)
  | eq t u => eq (dhAbs d t) (dhAbs d u)
  | input => input
  | var x => x.elim

/-- Substituting the shapes for the variables of `dhAbs d t` gives `t`. -/
theorem bind_dhAbs (d : DHSpot N F) (t : STm N F Empty) : (t.dhAbs d).bind d.real = t := by
  induction t with
  | fn f t ih =>
    unfold dhAbs
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, h⟩ := h1
      rw [eq_name_of_isName h]
      rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨rfl, h⟩ := h2
      rw [eq_name_of_isName h]
      rfl
    · simp only [bind, ih]
  | hash h t u iht ihu =>
    unfold dhAbs
    split_ifs with h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, ht⟩, hu⟩ := h1
      rw [eq_name_of_isName ht, eq_name_of_isName hu]
      rfl
    · simp only [bind, iht, ihu]
  | var x => exact x.elim
  | _ => simp_all [dhAbs, bind]

/-- A name occurring in `dhAbs d t` occurs in `t`. -/
theorem occurs_of_occurs_dhAbs (d : DHSpot N F) (s : N.Sym) (y : N.Idx s) (t : STm N F Empty)
    (h : (t.dhAbs d).occurs s y = true) : t.occurs s y = true := by
  induction t with
  | fn f t ih =>
    unfold dhAbs at h
    split_ifs at h <;> simp_all [occurs]
  | hash h' t u iht ihu =>
    unfold dhAbs at h
    split_ifs at h
    · simp [occurs] at h
    · simp only [occurs, Bool.or_eq_true] at h ⊢
      grind
  | var x => exact x.elim
  | _ =>
    simp only [dhAbs, occurs, Bool.or_eq_true] at h ⊢
    grind

/-- The exponent names `a[ia]` and `b[ib]` of `d` occur in `t` only in the shapes `g^a`, `g^b`
and `g^(ab)`. -/
def DHSep (d : DHSpot N F) (t : STm N F Empty) : Bool :=
  !(t.dhAbs d).occurs d.a d.ia && !(t.dhAbs d).occurs d.b d.ib

end STm

/-! ## Protocols with the shapes replaced -/

namespace SqProto

variable [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- The protocol with the shapes of `d` replaced by the terms `σ`. -/
def dhSubst (P : SqProto N F A) (d : DHSpot N F) (σ : DHVar → STm N F Empty) :
    SqProto N F A where
  cond a i := ((P.cond a i).dhAbs d).bind σ
  out a i := ((P.out a i).dhAbs d).bind σ
  dep := P.dep

/-- Replacing the shapes by themselves gives the protocol. -/
theorem dhSubst_real (P : SqProto N F A) (d : DHSpot N F) : P.dhSubst d d.real = P := by
  simp only [dhSubst, STm.bind_dhAbs]

/-- The protocol with `g^(ab)` replaced by `femb(c[ic])`. -/
def ddhIdeal (P : SqProto N F A) (d : DHSpot N F) (femb : F.Fn) (c : N.Sym) (ic : N.Idx c) :
    SqProto N F A :=
  P.dhSubst d (d.ideal femb c ic)

/-- The exponent names of `d` occur in the conditions and outputs of `P` only in the shapes. -/
def DHSep (P : SqProto N F A) (d : DHSpot N F) : Prop :=
  ∀ a i, (P.cond a i).DHSep d = true ∧ (P.out a i).DHSep d = true

/-- The name `c[ic]` occurs in no condition and no output of `P`. -/
def Fresh (P : SqProto N F A) (c : N.Sym) (ic : N.Idx c) : Prop :=
  ∀ a i, (P.cond a i).occurs c ic = false ∧ (P.out a i).occurs c ic = false

end SqProto

/-! ## Valuations with names set -/

/-- Setting a name leaves the value of every other name. -/
theorem NameVal.set_apply_of_ne (ν : NameVal N) (s : N.Sym) (y : N.Idx s) (w : N.Val s)
    (s' : N.Sym) (y' : N.Idx s')
    (h : (⟨s', y'⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨s, y⟩) : ν.set s y w s' y' = ν s' y' := by
  by_cases hs : s' = s
  · subst hs
    have hy : y' ≠ y := fun hy => h (by rw [hy])
    simp [NameVal.set, hy]
  · simp [NameVal.set, hs]

/-- Setting a name `s[y]` gives it the value set. -/
@[simp] theorem NameVal.set_apply_self (ν : NameVal N) (s : N.Sym) (y : N.Idx s)
    (w : N.Val s) : ν.set s y w s y = w := by
  simp [NameVal.set]

/-- Setting a name to its value leaves the valuation. -/
@[simp] theorem NameVal.set_self (ν : NameVal N) (s : N.Sym) (y : N.Idx s) :
    ν.set s y (ν s y) = ν := by
  simp [NameVal.set]

/-- The second value set at a name wins. -/
@[simp] theorem NameVal.set_set_same (ν : NameVal N) (s : N.Sym) (y : N.Idx s)
    (w w' : N.Val s) : (ν.set s y w).set s y w' = ν.set s y w' := by
  simp [NameVal.set]

/-- Setting two distinct names commutes. -/
theorem NameVal.set_comm (ν : NameVal N) {s s' : N.Sym} (y : N.Idx s) (y' : N.Idx s')
    (w : N.Val s) (w' : N.Val s') (h : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨s', y'⟩) :
    (ν.set s y w).set s' y' w' = (ν.set s' y' w').set s y w := by
  funext s₀ y₀
  by_cases h₁ : (⟨s₀, y₀⟩ : (s : N.Sym) × N.Idx s) = ⟨s, y⟩
  · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp h₁
    cases e
    rw [NameVal.set_apply_of_ne _ _ _ _ _ _ h, NameVal.set_apply_self, NameVal.set_apply_self]
  · by_cases h₂ : (⟨s₀, y₀⟩ : (s : N.Sym) × N.Idx s) = ⟨s', y'⟩
    · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp h₂
      cases e
      rw [NameVal.set_apply_self, NameVal.set_apply_of_ne _ _ _ _ _ _ (Ne.symm h),
        NameVal.set_apply_self]
    · rw [NameVal.set_apply_of_ne _ _ _ _ _ _ h₂, NameVal.set_apply_of_ne _ _ _ _ _ _ h₁,
        NameVal.set_apply_of_ne _ _ _ _ _ _ h₁, NameVal.set_apply_of_ne _ _ _ _ _ _ h₂]

/-- A name that occurs in a term where `s[y]` does not is not `s[y]`. -/
theorem STm.ne_of_occurs {V : Type} {t : STm N F V} {s s' : N.Sym} {y : N.Idx s}
    {y' : N.Idx s'} (h : t.occurs s y = true) (h' : t.occurs s' y' = false) :
    (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨s', y'⟩ := by
  intro he
  obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp he
  cases he
  simp_all

/-! ## Lenses onto single names -/

namespace NameLens

/-- The lens onto the single name `s[y]`, whose value is read through the bijection `e`. -/
def name {K : Type} (s : N.Sym) (y : N.Idx s) (e : K ≃ N.Val s) : NameLens N K where
  get ν := e.symm (ν s y)
  set ν κ := ν.set s y (e κ)
  owns s' y' := decide ((⟨s', y'⟩ : (s : N.Sym) × N.Idx s) = ⟨s, y⟩)
  get_set ν κ := by simp
  set_get ν := by simp
  set_set ν κ κ' := by simp
  set_other ν κ s' y' h := NameVal.set_apply_of_ne _ _ _ _ _ _ (by simpa using h)

/-- The product of two lenses whose keys are independent: setting the second key leaves the
first key, and the two settings commute. -/
def prod {K₁ K₂ : Type} (L₁ : NameLens N K₁) (L₂ : NameLens N K₂)
    (hget : ∀ ν κ, L₁.get (L₂.set ν κ) = L₁.get ν)
    (hcomm : ∀ ν κ₁ κ₂, L₁.set (L₂.set ν κ₂) κ₁ = L₂.set (L₁.set ν κ₁) κ₂) :
    NameLens N (K₁ × K₂) where
  get ν := (L₁.get ν, L₂.get ν)
  set ν κ := L₂.set (L₁.set ν κ.1) κ.2
  owns s y := L₁.owns s y || L₂.owns s y
  get_set ν κ := by simp [hget]
  set_get ν := by simp
  set_set ν κ κ' := by simp [hcomm]
  set_other ν κ s y h := by
    simp only [Bool.or_eq_false_iff] at h
    rw [L₂.set_other _ _ _ _ h.2, L₁.set_other _ _ _ _ h.1]

end NameLens

/-! ## The Diffie-Hellman definition of an exponent type -/

/-! ## The DDH equivalence -/

section Equiv

variable {W : Type}

/-- The query interface of `ddh`: three oracles `ga`, `gb`, `gab` of no argument and no offset,
whose answers are group elements, read as data through `ι`. -/
abbrev ddhIface (ι : W → F.D) : GameIface N F where
  Orc := DHVar
  arity _ := 0
  Ix _ := Unit
  Q := DHVar
  A := W
  query o _ _ := o
  read w := .dat (ι w)

variable {X : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- The lens onto the exponent names `a[ia]`, `b[ib]` of distinct symbols, read through `ea`
and `eb`. -/
def DHSpot.lensL (d : DHSpot N F) (hab : d.a ≠ d.b) (ea : X ≃ N.Val d.a)
    (eb : X ≃ N.Val d.b) : NameLens N (X × X) :=
  (NameLens.name d.a d.ia ea).prod (NameLens.name d.b d.ib eb)
    (fun ν κ => by
      simp only [NameLens.name]
      rw [NameVal.set_apply_of_ne _ _ _ _ _ _ fun h => hab (congrArg Sigma.fst h)])
    (fun ν κ₁ κ₂ => NameVal.set_comm _ _ _ _ _ fun h => hab (congrArg Sigma.fst h).symm)

/-- The lens onto the exponent names `a[ia]`, `b[ib]` and the group-element name `c[ic]`, of
distinct symbols. -/
def DHSpot.lensR (d : DHSpot N F) (c : N.Sym) (ic : N.Idx c) (hab : d.a ≠ d.b)
    (hca : c ≠ d.a) (hcb : c ≠ d.b) (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b)
    (ec : W ≃ N.Val c) : NameLens N ((X × X) × W) :=
  (d.lensL hab ea eb).prod (NameLens.name c ic ec)
    (fun ν κ => by
      simp only [DHSpot.lensL, NameLens.prod, NameLens.name]
      rw [NameVal.set_apply_of_ne _ _ _ _ _ _ fun h => hca (congrArg Sigma.fst h).symm,
        NameVal.set_apply_of_ne _ _ _ _ _ _ fun h => hcb (congrArg Sigma.fst h).symm])
    (fun ν κ₁ κ₂ => by
      simp only [DHSpot.lensL, NameLens.prod, NameLens.name]
      rw [NameVal.set_comm _ _ _ _ _ fun h => hca (congrArg Sigma.fst h),
        NameVal.set_comm (ν.set d.a d.ia _) _ _ _ _ fun h => hcb (congrArg Sigma.fst h)])

/-- **The real side of `ddh`**: the real DDH game keyed by the exponent names, with the
templates the shapes `fexp(a[ia])`, `fexp(b[ib])`, `hdh(a[ia], b[ib])`. -/
noncomputable def ddhSideL (d : DHSpot N F) (hab : d.a ≠ d.b) (ι : W → F.D)
    (priv pub : X → W) (ecdh : W → W → W) (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
      .dat (ι (ecdh (priv x) (pub y)))) : EquivSide (ddhIface (N := N) ι) where
  game := ddhRealGame priv pub ecdh
  lens := d.lensL hab ea eb
  key_eq := (NameLens.map_get_nameDist _).symm
  tmpl o _ := d.real o
  pre _ _ _ _ _ := True
  next _ _ _ _ _ := ()
  coh := by
    intro ν s o ix args _
    have hA' := hA (ea.symm (ν d.a d.ia))
    have hB' := hB (eb.symm (ν d.b d.ib))
    have hAB' := hAB (ea.symm (ν d.a d.ia)) (eb.symm (ν d.b d.ib))
    simp only [Equiv.apply_symm_apply] at hA' hB' hAB'
    cases o <;>
      simp [ddhTripleOracle, ddhAns, DHSpot.lensL, NameLens.prod, NameLens.name, DHSpot.real,
        STm.eval, PMF.pure_map, hA', hB', hAB']

/-- **The ideal side of `ddh`**: the ideal DDH game keyed by the exponent names and the name
`c[ic]`, with the templates `fexp(a[ia])`, `fexp(b[ib])`, `femb(c[ic])`. -/
noncomputable def ddhSideR (d : DHSpot N F) (femb : F.Fn) (c : N.Sym) (ic : N.Idx c)
    (hab : d.a ≠ d.b) (hca : c ≠ d.a) (hcb : c ≠ d.b) (ι : W → F.D) (pub : X → W)
    (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w)) : EquivSide (ddhIface (N := N) ι) where
  game := ddhIdealGame pub
  lens := d.lensR c ic hab hca hcb ea eb ec
  key_eq := (NameLens.map_get_nameDist _).symm
  tmpl o _ := d.ideal femb c ic o
  pre _ _ _ _ _ := True
  next _ _ _ _ _ := ()
  coh := by
    intro ν s o ix args _
    have hA' := hA (ea.symm (ν d.a d.ia))
    have hB' := hB (eb.symm (ν d.b d.ib))
    have hC' := hC (ec.symm (ν c ic))
    simp only [Equiv.apply_symm_apply] at hA' hB' hC'
    cases o <;>
      simp [ddhTripleOracle, ddhAns, DHSpot.lensR, DHSpot.lensL, NameLens.prod, NameLens.name,
        DHSpot.ideal, DHSpot.real, STm.eval, PMF.pure_map, hA', hB', hC']

/-- **The DDH equivalence**: the real side on the left and the ideal side on the right, on the
interface `ddhIface ι`. -/
noncomputable def ddhEquiv (d : DHSpot N F) (femb : F.Fn) (c : N.Sym) (ic : N.Idx c)
    (hab : d.a ≠ d.b) (hca : c ≠ d.a) (hcb : c ≠ d.b) (ι : W → F.D) (priv pub : X → W)
    (ecdh : W → W → W) (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
      .dat (ι (ecdh (priv x) (pub y))))
    (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w)) : GameEquiv N F where
  I := ddhIface ι
  L := ddhSideL d hab ι priv pub ecdh ea eb hA hB hAB
  R := ddhSideR d femb c ic hab hca hcb ι pub ea eb ec hA hB hC

/-- The advantage of the DDH equivalence is the DDH advantage of `ddhOfOracle`. -/
theorem ddhEquiv_adv (d : DHSpot N F) (femb : F.Fn) (c : N.Sym) (ic : N.Idx c)
    (hab : d.a ≠ d.b) (hca : c ≠ d.a) (hcb : c ≠ d.b) (ι : W → F.D) (priv pub : X → W)
    (ecdh : W → W → W) (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
      .dat (ι (ecdh (priv x) (pub y))))
    (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w)) (B : OracleAdv DHVar W Bool) :
    (ddhEquiv d femb c ic hab hca hcb ι priv pub ecdh ea eb ec hA hB hAB hC).adv B =
      DDH_Advantage (expDDH X priv pub ecdh) (ddhOfOracle B) := by
  change absDiff ((ddhRealGame priv pub ecdh).accept B) ((ddhIdealGame pub).accept B) = _
  rw [accept_ddhRealGame priv pub ecdh, accept_ddhIdealGame priv pub ecdh]
  rfl

end Equiv

/-! ## The simulator -/

section Sim

variable {W : Type}

/-- The simulator term of a term with the shapes abstracted: the variable of a shape becomes the
call of its oracle. -/
def STm.ddhSim (ι : W → F.D) : STm N F DHVar → DTm (ddhIface (N := N) ι) A
  | .name s i => .name s i
  | .cst x => .cst x
  | .bool x => .bool x
  | .fn f t => .fn f (STm.ddhSim ι t)
  | .hash h t u => .hash h (STm.ddhSim ι t) (STm.ddhSim ι u)
  | .pair t u => .pair (STm.ddhSim ι t) (STm.ddhSim ι u)
  | .fst t => .fst (STm.ddhSim ι t)
  | .snd t => .snd (STm.ddhSim ι t)
  | .ite c t e => .ite (STm.ddhSim ι c) (STm.ddhSim ι t) (STm.ddhSim ι e)
  | .eq t u => .eq (STm.ddhSim ι t) (STm.ddhSim ι u)
  | .input => .input
  | .var v => .call v () Fin.elim0

namespace STm

/-- The simulator term has no `prev` node. -/
theorem prevFree_ddhSim (ι : W → F.D) (u : STm N F DHVar) : (u.ddhSim (A := A) ι).PrevFree := by
  induction u with
  | var v => exact fun j => j.elim0
  | _ => simp_all [ddhSim, DTm.PrevFree]

/-- The protocol term of the simulator term on a side is the term with each shape variable
replaced by the side's template. -/
theorem proj_ddhSim (ι : W → F.D) (S : EquivSide (ddhIface (N := N) ι)) (u : STm N F DHVar) :
    (u.ddhSim (A := A) ι).proj (V := Empty) S [] =
      u.bind fun v => (S.tmpl v ()).bind fun j => j.elim0 := by
  induction u with
  | var v =>
    simp only [ddhSim, DTm.proj, bind]
    congr 1
    funext j
    exact j.elim0
  | _ => simp_all [ddhSim, DTm.proj, bind]

/-- The simulator term samples no name the side owns when no name of the term is owned. -/
theorem simNames_ddhSim (ι : W → F.D) (S : EquivSide (ddhIface (N := N) ι)) (u : STm N F DHVar)
    (h : ∀ s y, u.occurs s y = true → S.lens.owns s y = false) :
    (u.ddhSim (A := A) ι).SimNames S := by
  induction u with
  | name s y => exact h s y (by simp [occurs])
  | var v => exact fun j => j.elim0
  | _ => simp_all [ddhSim, DTm.SimNames, occurs]

end STm

variable [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- The simulator of a protocol for `ddh`: the simulator terms of its conditions and outputs
with the shapes abstracted. -/
def SqProto.ddhSim (P : SqProto N F A) (d : DHSpot N F) (ι : W → F.D) :
    SimProto (ddhIface (N := N) ι) A where
  cond a i := ((P.cond a i).dhAbs d).ddhSim ι
  out a i := ((P.out a i).dhAbs d).ddhSim ι
  dep := P.dep

/-- **The reduction of `ddh`.** `ddhOfOracle` of the reduction of the environment `Z` against the
oracle protocol of the simulator `P.ddhSim d ι`: on the triple `(x, y, z)` it runs `Z` against
the simulator, answering the calls of `g^a`, `g^b`, `g^(ab)` by `x`, `y`, `z`. -/
noncomputable def ddhRed {W : Type} (P : SqProto N F A) (d : DHSpot N F) (ι : W → F.D)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : DDH_Adversary W :=
  ddhOfOracle ((P.ddhSim d ι).oprot.reduction Z)

variable {X : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- A name occurring in a separated term with the shapes abstracted is neither exponent name. -/
theorem STm.ne_of_occurs_dhAbs (d : DHSpot N F) {t : STm N F Empty} (ht : t.DHSep d = true)
    {s : N.Sym} {z : N.Idx s} (hz : (t.dhAbs d).occurs s z = true) :
    (⟨s, z⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.a, d.ia⟩ ∧
      (⟨s, z⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.b, d.ib⟩ := by
  simp only [STm.DHSep, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at ht
  exact ⟨STm.ne_of_occurs hz ht.1, STm.ne_of_occurs hz ht.2⟩

/-- A name occurring in a term with the shapes abstracted is not a name that does not occur in
the term. -/
theorem STm.ne_of_occurs_dhAbs_fresh (d : DHSpot N F) {t : STm N F Empty} {c : N.Sym}
    {ic : N.Idx c} (hc : t.occurs c ic = false) {s : N.Sym} {z : N.Idx s}
    (hz : (t.dhAbs d).occurs s z = true) : (⟨s, z⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨c, ic⟩ := by
  refine STm.ne_of_occurs hz ?_
  cases h : (t.dhAbs d).occurs c ic
  · rfl
  · rw [STm.occurs_of_occurs_dhAbs d c ic t h] at hc
    exact absurd hc (by simp)

omit [SampleableType W] in
/-- **Bi-deduction, real side.** The simulator deduces `P` against the real side of `ddh`. -/
theorem SqProto.ddhSim_deduces_left (P : SqProto N F A) (d : DHSpot N F) (hP : P.DHSep d)
    (hab : d.a ≠ d.b) (ι : W → F.D) (priv pub : X → W) (ecdh : W → W → W)
    (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
      .dat (ι (ecdh (priv x) (pub y)))) :
    (P.ddhSim d ι).Deduces (ddhSideL d hab ι priv pub ecdh ea eb hA hB hAB) P
      fun _ _ => True := by
  have hproj : ∀ t : STm N F Empty,
      (((t.dhAbs d).ddhSim (A := A) ι).proj (ddhSideL d hab ι priv pub ecdh ea eb hA hB hAB)
        []) = t := by
    intro t
    rw [STm.proj_ddhSim]
    exact (congrArg (fun σ => STm.bind σ (t.dhAbs d)) (funext fun v => by cases v <;> rfl)).trans
      (STm.bind_dhAbs d t)
  have hnames : ∀ t : STm N F Empty, t.DHSep d = true →
      ((t.dhAbs d).ddhSim (A := A) ι).SimNames
        (ddhSideL d hab ι priv pub ecdh ea eb hA hB hAB) := by
    intro t ht
    refine STm.simNames_ddhSim ι _ _ fun s y hy => ?_
    obtain ⟨h1, h2⟩ := STm.ne_of_occurs_dhAbs d ht hy
    simp [ddhSideL, DHSpot.lensL, NameLens.prod, NameLens.name, h1, h2]
  refine SimProto.deduces_of_proj _ _ _ _ (fun o ix ν inp ρ => by cases o <;> rfl)
    (fun a i => ⟨STm.prevFree_ddhSim ι _, STm.prevFree_ddhSim ι _⟩)
    (fun a i => hproj _) (fun a i => hproj _) rfl
    (fun a i => ⟨hnames _ (hP a i).1, hnames _ (hP a i).2⟩)
    (fun _ => trivial) (fun _ _ _ _ => trivial) ?_
  intro ν h e _ _
  exact ⟨DTm.pre_of_forall _ (fun _ _ _ _ _ => trivial) _ _ _ _ _ _,
    fun _ => DTm.pre_of_forall _ (fun _ _ _ _ _ => trivial) _ _ _ _ _ _⟩

/-- **Bi-deduction, ideal side.** The simulator deduces `P.ddhIdeal d femb c ic` against the
ideal side of `ddh`. -/
theorem SqProto.ddhSim_deduces_right (P : SqProto N F A) (d : DHSpot N F) (hP : P.DHSep d)
    (femb : F.Fn) (c : N.Sym) (ic : N.Idx c) (hfresh : P.Fresh c ic) (hab : d.a ≠ d.b)
    (hca : c ≠ d.a) (hcb : c ≠ d.b) (ι : W → F.D) (pub : X → W) (ea : X ≃ N.Val d.a)
    (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w)) :
    (P.ddhSim d ι).Deduces (ddhSideR d femb c ic hab hca hcb ι pub ea eb ec hA hB hC)
      (P.ddhIdeal d femb c ic) fun _ _ => True := by
  have hproj : ∀ t : STm N F Empty,
      (((t.dhAbs d).ddhSim (A := A) ι).proj (V := Empty)
        (ddhSideR d femb c ic hab hca hcb ι pub ea eb ec hA hB hC) []) =
        (t.dhAbs d).bind (d.ideal femb c ic) := by
    intro t
    rw [STm.proj_ddhSim]
    exact congrArg (fun σ => STm.bind σ (t.dhAbs d)) (funext fun v => by cases v <;> rfl)
  have hnames : ∀ t : STm N F Empty, t.DHSep d = true → t.occurs c ic = false →
      ((t.dhAbs d).ddhSim (A := A) ι).SimNames
        (ddhSideR d femb c ic hab hca hcb ι pub ea eb ec hA hB hC) := by
    intro t ht htc
    refine STm.simNames_ddhSim ι _ _ fun s y hy => ?_
    obtain ⟨h1, h2⟩ := STm.ne_of_occurs_dhAbs d ht hy
    have h3 := STm.ne_of_occurs_dhAbs_fresh d htc hy
    simp [ddhSideR, DHSpot.lensR, DHSpot.lensL, NameLens.prod, NameLens.name, h1, h2, h3]
  refine SimProto.deduces_of_proj _ _ _ _ (fun o ix ν inp ρ => by cases o <;> rfl)
    (fun a i => ⟨STm.prevFree_ddhSim ι _, STm.prevFree_ddhSim ι _⟩)
    (fun a i => hproj _) (fun a i => hproj _) rfl
    (fun a i => ⟨hnames _ (hP a i).1 (hfresh a i).1, hnames _ (hP a i).2 (hfresh a i).2⟩)
    (fun _ => trivial) (fun _ _ _ _ => trivial) ?_
  intro ν h e _ _
  exact ⟨DTm.pre_of_forall _ (fun _ _ _ _ _ => trivial) _ _ _ _ _ _,
    fun _ => DTm.pre_of_forall _ (fun _ _ _ _ _ => trivial) _ _ _ _ _ _⟩

/-- **The `ddh` rule.** If the exponent names `a[ia]` and `b[ib]` occur in `P` only in the shapes
`g^a = fexp(a[ia])`, `g^b = fexp(b[ib])`, `g^(ab) = hdh(a[ia], b[ib])`, the name `c[ic]` is fresh,
the three symbols are distinct, and the interpretations of `fexp`, `hdh` and `femb` are those of
the exponent type `X` and the group `W` encoded by `ι`, then `P` and `P` with `g^(ab)` replaced
by `femb(c[ic])` are equivalent with bound, at the environment `Z`, the DDH advantage of the
reduction `ddhRed P d ι Z` against `expDDH X priv pub ecdh`. -/
theorem ddh_rule (P : SqProto N F A) (d : DHSpot N F) (hP : P.DHSep d) (femb : F.Fn)
    (c : N.Sym) (ic : N.Idx c) (hfresh : P.Fresh c ic) (hab : d.a ≠ d.b) (hca : c ≠ d.a)
    (hcb : c ≠ d.b) (ι : W → F.D) (priv pub : X → W) (ecdh : W → W → W)
    (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
      .dat (ι (ecdh (priv x) (pub y))))
    (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w)) :
    Indist P.sys (P.ddhIdeal d femb c ic).sys fun _ Z =>
      DDH_Advantage (expDDH X priv pub ecdh) (ddhRed P d ι Z) := by
  have h := crypto_rule (ddhEquiv d femb c ic hab hca hcb ι priv pub ecdh ea eb ec hA hB hAB hC)
    P (P.ddhIdeal d femb c ic) (P.ddhSim d ι)
    (P.ddhSim_deduces_left d hP hab ι priv pub ecdh ea eb hA hB hAB)
    (P.ddhSim_deduces_right d hP femb c ic hfresh hab hca hcb ι pub ea eb ec hA hB hC)
  intro ζ
  exact DistC.mono (h ζ) fun Z => le_of_eq (ddhEquiv_adv d femb c ic hab hca hcb ι priv pub ecdh
    ea eb ec hA hB hAB hC _)

end Sim

/-! ## Examples -/

namespace Examples

/-- Name symbols of a Diffie-Hellman exchange: the two exponents and the group element that
replaces the key. -/
inductive DHSym
  | a
  | b
  | c
  deriving DecidableEq

/-- The three name symbols. -/
instance DHSym.fintype : Fintype DHSym :=
  ⟨{.a, .b, .c}, fun x => by cases x <;> simp⟩

/-- Value types of the names: exponents in `X` for `a` and `b`, group elements in `W` for
`c`. -/
abbrev dhVal (X W : Type) : DHSym → Type
  | .a => X
  | .b => X
  | .c => W

variable {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- The value types are finite. -/
instance dhVal.fintype (s : DHSym) : Fintype (dhVal X W s) := by
  cases s <;> infer_instance

/-- The value types are nonempty. -/
instance dhVal.nonempty (s : DHSym) : Nonempty (dhVal X W s) := by
  cases s <;> infer_instance

variable (X W) in
/-- The names of the exchange: one name of each symbol. -/
noncomputable abbrev dhNames : NameSig where
  Sym := DHSym
  Idx _ := Unit
  Val := dhVal X W

/-- The function signature of the exchange over the group `W` with exponents `X`: the function
symbol maps `a[x]` and `b[x]` to `pub x` and `c[w]` to `w`, and the hash symbol maps
`(a[x], b[y])` to `ecdh (priv x) (pub y)`. -/
abbrev dhFun (priv pub : X → W) (ecdh : W → W → W) : FunSig (dhNames X W) where
  D := W
  Fn := Unit
  Hs := Unit
  fn _ m := match m with
    | .name DHSym.a x => .dat (pub x)
    | .name DHSym.b y => .dat (pub y)
    | .name DHSym.c w => .dat w
    | _ => .empty
  hash _ m k := match m, k with
    | .name DHSym.a x, .name DHSym.b y => .dat (ecdh (priv x) (pub y))
    | _, _ => .empty

/-- Actions of the exchange: the first party sends `g^a`, the second sends `g^b`, and the key
`g^(ab)` is output. -/
inductive DHAct
  | sendA
  | sendB
  | key
  deriving DecidableEq

/-- The three actions of the exchange. -/
instance DHAct.fintype : Fintype DHAct :=
  ⟨{.sendA, .sendB, .key}, fun x => by cases x <;> simp⟩

/-- The action signature of the exchange, one instance of each action. -/
abbrev dhActs : ActSig where
  Act := DHAct
  Ix _ := Unit

/-- **A Diffie-Hellman exchange.** The parties output `g^a` and `g^b`; once both have, the key
`g^(ab)` is output. -/
def dhExchange (priv pub : X → W) (ecdh : W → W → W) :
    SqProto (dhNames X W) (dhFun priv pub ecdh) dhActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .sendA => .fn () (.name DHSym.a ())
    | .sendB => .fn () (.name DHSym.b ())
    | .key => .hash () (.name DHSym.a ()) (.name DHSym.b ())
  dep a _ b _ := match a, b with
    | .key, .sendA => true
    | .key, .sendB => true
    | _, _ => false

/-- The shapes of the exchange: exponentiation and the shared value of its signature, and the
names `a[()]`, `b[()]`. -/
def dhSpot (priv pub : X → W) (ecdh : W → W → W) :
    DHSpot (dhNames X W) (dhFun priv pub ecdh) :=
  ⟨(), (), DHSym.a, (), DHSym.b, ()⟩

/-- The exponents of the exchange occur only in the shapes. -/
theorem dhExchange_dhSep (priv pub : X → W) (ecdh : W → W → W) :
    (dhExchange priv pub ecdh).DHSep (dhSpot priv pub ecdh) := by
  intro a i
  cases a <;> simp [dhExchange, dhSpot, STm.DHSep, STm.dhAbs, STm.isName, STm.occurs]

/-- The name `c[()]` does not occur in the exchange. -/
theorem dhExchange_fresh (priv pub : X → W) (ecdh : W → W → W) :
    (dhExchange priv pub ecdh).Fresh DHSym.c () := by
  intro a i
  cases a <;> simp [dhExchange, STm.occurs]

/-- **`ddh` on the exchange.** The exchange is equivalent to the exchange whose key output is
the random group element `c[()]`, with bound the DDH advantage of `ddhRed` against the
Diffie-Hellman definition of `X`, `priv`, `pub`, `ecdh`. -/
theorem dhExchange_ddh (priv pub : X → W) (ecdh : W → W → W) :
    Indist (dhExchange priv pub ecdh).sys
      ((dhExchange priv pub ecdh).ddhIdeal (dhSpot priv pub ecdh) () DHSym.c ()).sys fun _ Z =>
        DDH_Advantage (expDDH X priv pub ecdh)
          (ddhRed (dhExchange priv pub ecdh) (dhSpot priv pub ecdh) id Z) :=
  ddh_rule _ _ (dhExchange_dhSep priv pub ecdh) () DHSym.c ()
    (dhExchange_fresh priv pub ecdh) (by simp [dhSpot]) (by simp [dhSpot]) (by simp [dhSpot])
    id priv pub ecdh (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)

/-- The one-element type as a type of uniform samples. -/
local instance unitSampleable : SampleableType Unit := {}

/-- **Falsification gate, one-element group.** Every DDH adversary has advantage `0` at a
Diffie-Hellman definition over a one-element group. -/
theorem ddhAdvantage_unit (D : DDHDef Unit) (B : DDH_Adversary Unit) :
    DDH_Advantage D B = 0 := by
  have hs : ∀ k : Unit → SPComp Bool, SPComp.bind (SPComp.sample Unit) k = k () := by
    intro k
    refine (congrArg (SPComp.bind (SPComp.sample Unit))
      (funext fun _ => rfl : k = fun _ => k ())).trans ?_
    rw [← sampleFrom_uniform, dead_sampleFrom]
    rw [← ofPMF_uniformFintype]
    exact mass_ofPMF _
  have h : DDH_Game_Real D B = DDH_Game_Ideal D B := by
    simp only [DDH_Game_Ideal, DDH_Game_Real]
    congr 1
    funext p
    congr 1
    funext q
    exact (hs _).symm
  simp [DDH_Advantage, Advantage, h]

/-- **Falsification gate, one-element group.** Over a one-element group, the exchange and the
exchange with a random key are at distance `0`. -/
theorem dhExchange_ddh_unit (priv pub : X → Unit) (ecdh : Unit → Unit → Unit) :
    Indist (dhExchange priv pub ecdh).sys
      ((dhExchange priv pub ecdh).ddhIdeal (dhSpot priv pub ecdh) () DHSym.c ()).sys
      fun _ _ => 0 := by
  intro ζ
  refine DistC.mono (dhExchange_ddh priv pub ecdh ζ) fun Z => ?_
  simp only [ddhAdvantage_unit, le_refl]

end Examples

end CatCrypt.Crypto.SquirrelLogic

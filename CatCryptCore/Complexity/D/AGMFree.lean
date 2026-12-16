/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.GenericGroup
public import CatCryptCore.Crypto.AGM

/-!
# The algebraic group model as a free theorem of D

A term of D over the operations of a group with a scalar action, with a table of `n + 1` received
group elements as its input, is a generic algorithm. This module states that such an algorithm is
algebraic in the sense of Fuchsbauer, Kiltz and Loss: run on the free module of formal sums over
its inputs, it computes a coefficient vector, and its output on the group is the combination of
the inputs with these coefficients, through the same effects and at equal cost.

The logical relation of D relates two values of one finite ground type, so both runs use one
carrier: the coefficient vectors `Fin (n + 1) → ZMod (q + 1)`, the values of the finite ground
type `coeffTy n q`. The formal run uses the module operations of the vectors (`formalOps`) on the
basis vectors (`basis`). The group `X` is a retract of the carrier (`enc`, `dec` with
`dec ∘ enc = id`), and the run on the group uses the operations of `X` through the retraction
(`encOps`) on the encoded inputs. The combination `a ↦ enc (comb pk a)` is a homomorphism of
operations from the first to the second (`ev_isHom`) that sends the basis to the inputs
(`comb_basis`), so the free theorem of a generic algorithm (`mod_commute`, an instance of
`Tm.abstraction_cost`) gives the representation (`agm_repr_of_generic`).

The hypothesis on the algorithm is that it respects the graph of every map of the carrier
(`∀ φ, t.RespB (homRel g φ)`): it treats the group as an abstract type. A sample of a group
element is excluded (`sample_respB_iff`); the randomness of the algorithm is over scalars and
other finite ground types, and its sample nodes are shared by the two runs.

## Main definitions

* `ModOps`, `ModOps.IsHom` — group operations with a scalar action and their homomorphisms;
* `modCtx`, `inCtx`, `modEnv`, `inEnv` — the operations and a table of inputs as a context of D;
* `coeffTy`, `scalTy`, `Coeff`, `formalOps`, `basis`, `formalEnv` — the free module of formal
  sums over the inputs;
* `encOps`, `encEnv`, `comb` — a group as a retract of the carrier and the combination of the
  inputs with a coefficient vector;
* `agmRepr`, `agmOut`, `agmOfGeneric` — the algebraic adversary of a generic term over a pairing
  group;
* `mulInT`, `msmT`, `commitT` — the product of two inputs, the combination of the inputs with
  fixed scalars and the committer of KZG as generic terms.

## Main results

* `modEnv_rel`, `inEnv_rel`, `mod_free`, `mod_commute` — the free theorem with a scalar action
  and `n + 1` inputs;
* `sample_respB_iff` — a sample of a group element respects the graph of the identity only;
* `ev_isHom`, `comb_basis` — the combination is a homomorphism that sends the basis to the
  inputs;
* `agm_repr_of_generic`, `agm_kzg_of_generic` — a generic algorithm is algebraic, at equal cost;
* `agmRepr_valid`, `agmOfGeneric_run` — the representations of the algebraic adversary of a
  generic term are valid, and its group elements are distributed as on the group;
* `mulInT_formal`, `msmFold_formal`, `msmT_formal`, `commitT_formal`, `agmOfGeneric_commitT` —
  the formal runs of the instances.

## References

* G. Fuchsbauer, E. Kiltz, J. Loss, *The algebraic group model and its applications*,
  CRYPTO 2018 (Definition 2.1; Lemma 2.2, generic algorithms are algebraic);
* U. Maurer, *Abstract models of computation in cryptography*, IMA Cryptography and Coding 2005;
* M. Zhandry, *To label, or not to label (in generic groups)*, CRYPTO 2022.

Search words: algebraic group model, algebraic adversary, representation, generic group model,
free theorem, parametricity, KZG, extractor.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

namespace AGMFree

open GenericGroup

/-! ## Group operations with a scalar action -/

/-- The operations of a group with an action of scalars `S` on a carrier `X`. -/
structure ModOps (X S : Type) extends GrpOps X where
  /-- The scalar action. -/
  smul : S → X → X

/-- A homomorphism of group operations with a scalar action. -/
structure ModOps.IsHom {X S : Type} (M N : ModOps X S) (φ : X → X) : Prop where
  /-- The map is a homomorphism of the group operations. -/
  hom : M.toGrpOps.IsHom N.toGrpOps φ
  /-- The map commutes with the scalar action. -/
  map_smul : ∀ k a, φ (M.smul k a) = N.smul k (φ a)

/-- The context of the group operations at the carrier `g` with the action of the scalars `s`,
the action innermost. -/
abbrev modCtx (g s : FTy) : List Ty := .arr (.prod (.base s) (el g)) (el g) :: homCtx g

/-- The context of the operations with a table of `n + 1` input elements, innermost. -/
abbrev inCtx (g s : FTy) (n : ℕ) : List Ty := .pi (.fin n) (fun _ => el g) :: modCtx g s

/-- The environment of the operations `M` at the costs `c` and `cs` steps for the action. -/
def modEnv (g s : FTy) (M : ModOps g.den s.den) (c : OpCost) (cs : ℕ) : Env (modCtx g s) :=
  Env.cons (τ := .arr (.prod (.base s) (el g)) (el g))
    (fun p : s.den × g.den => opT cs (M.smul p.1 p.2)) (homEnv g M.toGrpOps c)

/-- The environment of the operations `M` with the input elements `xs`. -/
def inEnv (g s : FTy) (n : ℕ) (M : ModOps g.den s.den) (c : OpCost) (cs : ℕ)
    (xs : Fin (n + 1) → g.den) : Env (inCtx g s n) :=
  Env.cons (τ := .pi (.fin n) fun _ => el g) xs (modEnv g s M c cs)

variable {g s : FTy} {φ : g.den → g.den} {M N : ModOps g.den s.den}

/-- The operations with a scalar action of two representations are related by the graph of a
homomorphism, when the scalars are not the group. -/
theorem modEnv_rel (hφ : M.IsHom N φ) (hs : s ≠ g) (c : OpCost) (cs : ℕ) :
    EnvRelB (homRel g φ) (modEnv g s M c cs) (modEnv g s N c cs) := by
  refine EnvRelB.cons (homEnv_rel hφ.hom c) ?_
  intro (u : s.den × g.den) (v : s.den × g.den) huv
  obtain ⟨h1, h2⟩ := huv
  have e1 : u.1 = v.1 := (homRel_of_ne hs).1 h1
  have e2 : φ u.2 = v.2 := homRel_self.1 h2
  exact stepN_lift (.ret (homRel_self.2 (show φ (M.smul u.1 u.2) = N.smul v.1 v.2 by
    rw [hφ.map_smul, e1, e2]))) _

/-- The environments of two representations with inputs that correspond under a homomorphism are
related. -/
theorem inEnv_rel (hφ : M.IsHom N φ) (hs : s ≠ g) (c : OpCost) (cs : ℕ) {n : ℕ}
    (xs : Fin (n + 1) → g.den) :
    EnvRelB (homRel g φ) (inEnv g s n M c cs xs) (inEnv g s n N c cs fun j => φ (xs j)) := by
  refine EnvRelB.cons (modEnv_rel hφ hs c cs) ?_
  intro j
  exact homRel_self.2 rfl

/-- The free theorem of a generic algorithm with a scalar action and `n + 1` inputs: related
results at equal cost on two representations. -/
theorem mod_free (hφ : M.IsHom N φ) (hs : s ≠ g) (c : OpCost) (cs : ℕ) {n : ℕ} {τ : Ty}
    (t : Tm (inCtx g s n) τ) (ht : t.RespB (homRel g φ)) (xs : Fin (n + 1) → g.den) :
    CTree.Lift (Ty.relB (homRel g φ) τ) (t.eval (inEnv g s n M c cs xs))
        (t.eval (inEnv g s n N c cs fun j => φ (xs j))) ∧
      (t.eval (inEnv g s n M c cs xs)).cost =
        (t.eval (inEnv g s n N c cs fun j => φ (xs j))).cost :=
  t.abstraction_cost ht (inEnv_rel hφ hs c cs xs)

/-- A generic algorithm with a scalar action and `n + 1` inputs commutes with a homomorphism, at
equal cost and through the same effects. -/
theorem mod_commute (hφ : M.IsHom N φ) (hs : s ≠ g) (c : OpCost) (cs : ℕ) {n : ℕ}
    (t : Tm (inCtx g s n) (el g)) (ht : t.RespB (homRel g φ)) (xs : Fin (n + 1) → g.den) :
    CTree.Lift (fun a b => φ a = b) (t.eval (inEnv g s n M c cs xs))
        (t.eval (inEnv g s n N c cs fun j => φ (xs j))) ∧
      (t.eval (inEnv g s n M c cs xs)).cost =
        (t.eval (inEnv g s n N c cs fun j => φ (xs j))).cost := by
  have h := mod_free hφ hs c cs t ht xs
  exact ⟨CTree.Lift.mono (fun _ _ hab => homRel_self.1 hab) h.1, h.2⟩

/-- A sample of a group element respects the graph of `φ` exactly when `φ` is the identity. -/
theorem sample_respB_iff {Γ : List Ty} :
    (Tm.sample (Γ := Γ) g).RespB (homRel g φ) ↔ ∀ x, φ x = x := by
  simp only [Tm.RespB, homRel_self]

/-! ## The free module of formal sums and a group as a retract of its carrier -/

/-- The finite ground type of the coefficient vectors over `n + 1` inputs modulo `q + 1`. -/
abbrev coeffTy (n q : ℕ) : FTy := .tab (n + 1) (.fin q)

/-- The finite ground type of the scalars modulo `q + 1`. -/
abbrev scalTy (q : ℕ) : FTy := .fin q

/-- The coefficient vectors: the formal sums over `n + 1` inputs with coefficients modulo
`q + 1`. -/
abbrev Coeff (n q : ℕ) : Type := Fin (n + 1) → ZMod (q + 1)

/-- The scalars are not the coefficient vectors. -/
theorem scalTy_ne_coeffTy (n q : ℕ) : scalTy q ≠ coeffTy n q := by
  simp

/-- The module operations of the coefficient vectors. -/
def formalOps (n q : ℕ) : ModOps (Coeff n q) (ZMod (q + 1)) where
  mul a b := a + b
  inv a := -a
  one := 0
  smul k a := k • a

/-- The basis vector of the input `j`. -/
def basis (n q : ℕ) (j : Fin (n + 1)) : Coeff n q := Pi.single j 1

/-- The operations of a group `X` on a carrier `Y` of which `X` is a retract, the scalar acting
by the power of its representative. -/
def encOps {X Y : Type} [Group X] (enc : X → Y) (dec : Y → X) (q : ℕ) :
    ModOps Y (ZMod (q + 1)) where
  mul u v := enc (dec u * dec v)
  inv u := enc (dec u)⁻¹
  one := enc 1
  smul k u := enc (dec u ^ k.val)

/-- The combination of the elements `pk` with the coefficient vector `a`. -/
def comb {X : Type} [CommGroup X] {n q : ℕ} (pk : Fin (n + 1) → X) (a : Coeff n q) : X :=
  ∏ i, pk i ^ (a i).val

/-- The environment of the formal run: the module operations on the basis vectors. -/
def formalEnv (n q : ℕ) (c : OpCost) (cs : ℕ) : Env (inCtx (coeffTy n q) (scalTy q) n) :=
  inEnv (coeffTy n q) (scalTy q) n (formalOps n q) c cs (basis n q)

/-- The environment of the run on the group `X`: its operations through the retraction on the
encoded inputs `pk`. -/
def encEnv {X : Type} [Group X] {n q : ℕ} (enc : X → Coeff n q) (dec : Coeff n q → X)
    (c : OpCost) (cs : ℕ) (pk : Fin (n + 1) → X) : Env (inCtx (coeffTy n q) (scalTy q) n) :=
  inEnv (coeffTy n q) (scalTy q) n (encOps enc dec q) c cs fun j => enc (pk j)

section Comb

variable {X : Type} [CommGroup X] {n q : ℕ}

/-- In a group of exponent `q + 1`, the power by a sum of residues is the product of the
powers. -/
theorem pow_val_add (hX : ∀ x : X, x ^ (q + 1) = 1) (x : X) (a b : ZMod (q + 1)) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ (hX x), pow_add]

/-- In a group of exponent `q + 1`, the power by the opposite residue is the inverse. -/
theorem pow_val_neg (hX : ∀ x : X, x ^ (q + 1) = 1) (x : X) (a : ZMod (q + 1)) :
    x ^ (-a).val = (x ^ a.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_val_add hX, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- In a group of exponent `q + 1`, the power by a product of residues is the iterated power. -/
theorem pow_val_mul (hX : ∀ x : X, x ^ (q + 1) = 1) (x : X) (k a : ZMod (q + 1)) :
    x ^ (k * a).val = (x ^ a.val) ^ k.val := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ (hX x), ← pow_mul, mul_comm]

/-- In a group of exponent `q + 1`, the power by the residue one is the element. -/
theorem pow_val_one (hX : ∀ x : X, x ^ (q + 1) = 1) (x : X) :
    x ^ (1 : ZMod (q + 1)).val = x := by
  rw [ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hX x), pow_one]

/-- The combination with a sum of coefficient vectors is the product of the combinations. -/
theorem comb_add (hX : ∀ x : X, x ^ (q + 1) = 1) (pk : Fin (n + 1) → X) (a b : Coeff n q) :
    comb pk (a + b) = comb pk a * comb pk b := by
  simp only [comb, Pi.add_apply, pow_val_add hX, Finset.prod_mul_distrib]

/-- The combination with the opposite coefficient vector is the inverse. -/
theorem comb_neg (hX : ∀ x : X, x ^ (q + 1) = 1) (pk : Fin (n + 1) → X) (a : Coeff n q) :
    comb pk (-a) = (comb pk a)⁻¹ := by
  simp only [comb, Pi.neg_apply, pow_val_neg hX, Finset.prod_inv_distrib]

/-- The combination with the zero vector is the unit. -/
theorem comb_zero (pk : Fin (n + 1) → X) : comb pk (0 : Coeff n q) = 1 := by
  simp [comb]

/-- The combination with a scaled coefficient vector is the power of the combination. -/
theorem comb_smul (hX : ∀ x : X, x ^ (q + 1) = 1) (pk : Fin (n + 1) → X) (k : ZMod (q + 1))
    (a : Coeff n q) : comb pk (k • a) = comb pk a ^ k.val := by
  simp only [comb, Pi.smul_apply, smul_eq_mul, pow_val_mul hX, Finset.prod_pow]

/-- The combination with a basis vector is the input at its index. -/
theorem comb_basis (hX : ∀ x : X, x ^ (q + 1) = 1) (pk : Fin (n + 1) → X) (j : Fin (n + 1)) :
    comb pk (basis n q j) = pk j := by
  rw [comb, Finset.prod_eq_single j]
  · simp only [basis, Pi.single_eq_same, pow_val_one hX]
  · intro i _ hi
    simp [basis, Pi.single_eq_of_ne hi]
  · simp

variable {enc : X → Coeff n q} {dec : Coeff n q → X}

/-- The combination of the inputs is a homomorphism from the module operations of the
coefficient vectors to the operations of the group through the retraction. -/
theorem ev_isHom (hed : Function.LeftInverse dec enc) (hX : ∀ x : X, x ^ (q + 1) = 1)
    (pk : Fin (n + 1) → X) :
    (formalOps n q).IsHom (encOps enc dec q) fun a => enc (comb pk a) := by
  refine ⟨⟨fun a b => ?_, fun a => ?_, ?_⟩, fun k a => ?_⟩
  · change enc (comb pk (a + b)) = enc (dec (enc (comb pk a)) * dec (enc (comb pk b)))
    rw [hed, hed, comb_add hX]
  · change enc (comb pk (-a)) = enc (dec (enc (comb pk a)))⁻¹
    rw [hed, comb_neg hX]
  · change enc (comb pk (0 : Coeff n q)) = enc 1
    rw [comb_zero]
  · change enc (comb pk (k • a)) = enc (dec (enc (comb pk a)) ^ k.val)
    rw [hed, comb_smul hX]

/-! ## A generic algorithm is algebraic -/

/-- The free theorem between the formal run and the run on the group: the results are related
by the graph of the combination of the inputs at the group and are equal at the other finite
ground types, and the costs are equal. -/
theorem formal_free (hed : Function.LeftInverse dec enc) (hX : ∀ x : X, x ^ (q + 1) = 1)
    (c : OpCost) (cs : ℕ) (pk : Fin (n + 1) → X) {τ : Ty}
    (t : Tm (inCtx (coeffTy n q) (scalTy q) n) τ)
    (ht : ∀ φ, t.RespB (homRel (coeffTy n q) φ)) :
    CTree.Lift (Ty.relB (homRel (coeffTy n q) fun a => enc (comb pk a)) τ)
        (t.eval (formalEnv n q c cs)) (t.eval (encEnv enc dec c cs pk)) ∧
      (t.eval (formalEnv n q c cs)).cost = (t.eval (encEnv enc dec c cs pk)).cost := by
  have h := mod_free (ev_isHom hed hX pk) (scalTy_ne_coeffTy n q) c cs t (ht _) (basis n q)
  have hb : (fun j => enc (comb pk (basis n q j))) = fun j => enc (pk j) := by
    funext j
    rw [comb_basis hX]
  rw [hb] at h
  exact h

/-- A generic algorithm is algebraic. A term over the group operations, the scalar action and
`n + 1` inputs that respects the graph of every map of the carrier computes, on the free module
of formal sums, a coefficient vector `a`; its output on the group with the inputs `pk` is the
combination `comb pk a`, through the same effects and at equal cost. -/
theorem agm_repr_of_generic (hed : Function.LeftInverse dec enc)
    (hX : ∀ x : X, x ^ (q + 1) = 1) (c : OpCost) (cs : ℕ) (pk : Fin (n + 1) → X)
    (t : Tm (inCtx (coeffTy n q) (scalTy q) n) (el (coeffTy n q)))
    (ht : ∀ φ, t.RespB (homRel (coeffTy n q) φ)) :
    CTree.Lift (fun a b => enc (comb pk a) = b) (t.eval (formalEnv n q c cs))
        (t.eval (encEnv enc dec c cs pk)) ∧
      (t.eval (formalEnv n q c cs)).cost = (t.eval (encEnv enc dec c cs pk)).cost := by
  have h := formal_free hed hX c cs pk t ht
  exact ⟨CTree.Lift.mono (fun _ _ hab => homRel_self.1 hab) h.1, h.2⟩

/-- The output type of a KZG adversary: a commitment, an evaluation point, a claimed value and
a witness. -/
abbrev kzgOut (g s : FTy) : Ty := .prod (el g) (.prod (.base s) (.prod (.base s) (el g)))

/-- The values of the output type of a KZG adversary at the carrier of the coefficient
vectors. -/
abbrev KzgVal (n q : ℕ) : Type := Coeff n q × ZMod (q + 1) × ZMod (q + 1) × Coeff n q

/-- A generic algorithm with the output type of a KZG adversary is algebraic: the two group
elements of its output on the group are the combinations of the inputs with the coefficient
vectors of the formal run, the two scalars agree, and the costs are equal. -/
theorem agm_kzg_of_generic (hed : Function.LeftInverse dec enc)
    (hX : ∀ x : X, x ^ (q + 1) = 1) (c : OpCost) (cs : ℕ) (pk : Fin (n + 1) → X)
    (t : Tm (inCtx (coeffTy n q) (scalTy q) n) (kzgOut (coeffTy n q) (scalTy q)))
    (ht : ∀ φ, t.RespB (homRel (coeffTy n q) φ)) :
    CTree.Lift
        (fun (a b : KzgVal n q) =>
          enc (comb pk a.1) = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧
            enc (comb pk a.2.2.2) = b.2.2.2)
        (t.eval (formalEnv n q c cs)) (t.eval (encEnv enc dec c cs pk)) ∧
      (t.eval (formalEnv n q c cs)).cost = (t.eval (encEnv enc dec c cs pk)).cost := by
  have h := formal_free hed hX c cs pk t ht
  have hs := scalTy_ne_coeffTy n q
  refine ⟨CTree.Lift.mono (fun a b hab => ?_) h.1, h.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := hab
  exact ⟨homRel_self.1 h1, (homRel_of_ne hs).1 h2, (homRel_of_ne hs).1 h3, homRel_self.1 h4⟩

end Comb

/-! ## The algebraic adversary of a generic term -/

section Bridge

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PairingGroup

/-- Two trees related by the exact lifting have equal images in `SPComp` under maps that agree
on related leaves. -/
theorem lift_run_map {α β γ : Type} {R : α → β → Prop} {f : α → γ} {h : β → γ}
    (hR : ∀ a b, R a b → f a = h b) (O : CTree.Oracle) {t : CTree α} {m : CTree β}
    (hl : CTree.Lift R t m) : SPComp.map f (t.run O) = SPComp.map h (m.run O) := by
  induction hl with
  | ret hab => simp only [CTree.run, SPComp.map_pure, hR _ _ hab]
  | tick _ ih => simpa only [CTree.run] using ih
  | sample f' _ ih => simp only [CTree.run, SPComp.map, SPComp.bind_assoc] at ih ⊢; grind
  | get n f' _ ih => simp only [CTree.run, SPComp.map, SPComp.bind_assoc] at ih ⊢; grind
  | set n f' v _ ih => simp only [CTree.run, SPComp.map, SPComp.bind_assoc] at ih ⊢; grind
  | query d r x _ ih => simp only [CTree.run, SPComp.map, SPComp.bind_assoc] at ih ⊢; grind
  | fail => simp [CTree.run, SPComp.map]

variable (P : PairingGroup) (n q : ℕ)

/-- The representation of a coefficient vector of the formal run against the basis `pk`. -/
noncomputable def agmRepr (pk : Fin (n + 1) → P.G₁) (a : Coeff n q) : AGMRepr P n :=
  AGMRepr.ofCoeffs P n pk fun i => ((a i).val : ZMod P.p)

/-- The representation of a coefficient vector is valid for every basis. -/
theorem agmRepr_valid (pk : Fin (n + 1) → P.G₁) (a : Coeff n q) :
    (agmRepr P n q pk a).Valid P n pk :=
  AGMRepr.ofCoeffs_valid P n pk _

/-- In a pairing group of order `q + 1`, the element of the representation of a coefficient
vector is the combination of the basis. -/
theorem agmRepr_element (hq : P.p = q + 1) (pk : Fin (n + 1) → P.G₁) (a : Coeff n q) :
    (agmRepr P n q pk a).element = comb pk a := by
  unfold agmRepr AGMRepr.ofCoeffs
  change (∏ i : Fin (n + 1), pk i ^ᵍ (((a i).val : ℕ) : ZMod P.p)) = comb pk a
  unfold comb
  apply Finset.prod_congr rfl
  intro i _
  have hlt : (a i).val < P.p := by
    have := ZMod.val_lt (a i)
    omega
  change pk i ^ ((((a i).val : ZMod P.p)).val : ℤ) = _
  rw [ZMod.val_natCast_of_lt hlt, zpow_natCast]

/-- The group `G₁` of a pairing group of order `q + 1` has exponent `q + 1`. -/
theorem pow_succ_G₁ (hq : P.p = q + 1) (x : P.G₁) : x ^ (q + 1) = 1 := by
  rw [← hq]
  exact pow_p_eq_one_G₁ x

/-- The output of an algebraic adversary for KZG read from an output of the formal run: the
coefficient vectors as representations against `pk`, the scalars as residues modulo the group
order. -/
noncomputable def agmOut (pk : Fin (n + 1) → P.G₁) (o : KzgVal n q) :
    AGMRepr P n × ZMod P.p × ZMod P.p × AGMRepr P n :=
  (agmRepr P n q pk o.1, ((o.2.1.val : ℕ) : ZMod P.p), ((o.2.2.1.val : ℕ) : ZMod P.p),
    agmRepr P n q pk o.2.2.2)

/-- The algebraic adversary of a generic term with the output type of a KZG adversary: the
formal run, its coefficient vectors read as representations against the reference string. -/
noncomputable def agmOfGeneric (O : CTree.Oracle) (c : OpCost) (cs : ℕ)
    (t : Tm (inCtx (coeffTy n q) (scalTy q) n) (kzgOut (coeffTy n q) (scalTy q))) :
    AGMAdversary P n :=
  ⟨fun pk => SPComp.map (agmOut P n q pk) ((t.eval (formalEnv n q c cs)).run O)⟩

/-- The group elements and scalars output by the algebraic adversary of a generic term are
distributed as the decoded outputs of its run on the group. -/
theorem agmOfGeneric_run (hq : P.p = q + 1) {enc : P.G₁ → Coeff n q} {dec : Coeff n q → P.G₁}
    (hed : Function.LeftInverse dec enc) (O : CTree.Oracle) (c : OpCost) (cs : ℕ)
    (t : Tm (inCtx (coeffTy n q) (scalTy q) n) (kzgOut (coeffTy n q) (scalTy q)))
    (ht : ∀ φ, t.RespB (homRel (coeffTy n q) φ)) (pk : Fin (n + 1) → P.G₁) :
    SPComp.map (fun r : AGMRepr P n × ZMod P.p × ZMod P.p × AGMRepr P n =>
        (r.1.element, r.2.1, r.2.2.1, r.2.2.2.element))
        ((agmOfGeneric P n q O c cs t).run pk) =
      SPComp.map (fun o : KzgVal n q =>
        (dec o.1, ((o.2.1.val : ℕ) : ZMod P.p), ((o.2.2.1.val : ℕ) : ZMod P.p), dec o.2.2.2))
        ((t.eval (encEnv enc dec c cs pk)).run O) := by
  have h := (agm_kzg_of_generic hed (pow_succ_G₁ P q hq) c cs pk t ht).1
  have hrun := lift_run_map (O := O) (f := fun o : KzgVal n q =>
      (comb pk o.1, ((o.2.1.val : ℕ) : ZMod P.p), ((o.2.2.1.val : ℕ) : ZMod P.p),
        comb pk o.2.2.2))
    (h := fun o : KzgVal n q =>
      (dec o.1, ((o.2.1.val : ℕ) : ZMod P.p), ((o.2.2.1.val : ℕ) : ZMod P.p), dec o.2.2.2))
    (fun a b hab => by
      obtain ⟨h1, h2, h3, h4⟩ := hab
      rw [← h2, ← h3, ← h1, ← h4, hed, hed]) h
  rw [← hrun, agmOfGeneric, SPComp.map_comp]
  simp only [Function.comp_def, agmOut, agmRepr_element P n q hq]

end Bridge

/-! ## Instances -/

section Instances

variable {g s : FTy} {n : ℕ}

/-- The product of the inputs `j` and `k` as a generic term. -/
def mulInT (g s : FTy) (n : ℕ) (j k : Fin (n + 1)) : Tm (inCtx g s n) (el g) :=
  .app (.var (.there (.there .here)))
    (.pair (.papp (B := fun _ => el g) (.var .here) j)
      (.papp (B := fun _ => el g) (.var .here) k))

/-- The product of two inputs treats the group as an abstract type. -/
theorem mulInT_respB (φ : g.den → g.den) (j k : Fin (n + 1)) :
    (mulInT g s n j k).RespB (homRel g φ) := by
  simp [mulInT, Tm.RespB]

/-- The formal run of the product of two inputs returns the sum of their basis vectors. -/
theorem mulInT_formal (q : ℕ) (c : OpCost) (cs : ℕ) (j k : Fin (n + 1)) :
    ∃ m, (mulInT (coeffTy n q) (scalTy q) n j k).eval (formalEnv n q c cs) =
      stepN CTree.tick m (CTree.ret (α := Val (el (coeffTy n q)))
        (basis n q j + basis n q k : Coeff n q)) :=
  ⟨c.mul + 1, rfl⟩

/-- The combination of the inputs with the fixed scalars `a` as a generic term. -/
def msmT (g s : FTy) (n : ℕ) (a : Fin (n + 1) → s.den) : Tm (inCtx g s n) (el g) :=
  (List.finRange (n + 1)).foldr
    (fun j acc => .app (.var (.there (.there .here)))
      (.pair (.app (.var (.there .here))
        (.pair (.lit s (a j)) (.papp (B := fun _ => el g) (.var .here) j))) acc))
    (.var (.there (.there (.there (.there .here)))))

/-- The combination with fixed scalars treats the group as an abstract type. -/
theorem msmT_respB (hs : s ≠ g) (φ : g.den → g.den) (a : Fin (n + 1) → s.den) :
    (msmT g s n a).RespB (homRel g φ) := by
  unfold msmT
  induction List.finRange (n + 1) with
  | nil => simp [Tm.RespB]
  | cons j l ih => simp [Tm.RespB, homRel_of_ne hs, ih]

/-- Ticks in front of ticks in front of a tree. -/
theorem stepN_tick_stepN {α : Type} (m k : ℕ) (t : CTree α) :
    stepN CTree.tick m (stepN CTree.tick k t) = stepN CTree.tick (m + k) t := by
  induction m with
  | zero => simp [stepN]
  | succ m ih => rw [Nat.add_right_comm]; exact congrArg CTree.tick ih

/-- Ticks in front of a tree do not change its run. -/
theorem run_stepN_tick_eq {α : Type} (O : CTree.Oracle) (m : ℕ) (t : CTree α) :
    (stepN CTree.tick m t).run O = t.run O := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- The formal run of the combination over a list of inputs, from the unit, returns the sum of
the scaled basis vectors of the list. -/
theorem msmFold_formal (q : ℕ) (c : OpCost) (cs : ℕ) (a : Coeff n q) (l : List (Fin (n + 1))) :
    ∃ m, (l.foldr (fun j (acc : Tm (inCtx (coeffTy n q) (scalTy q) n) (el (coeffTy n q))) =>
        .app (.var (.there (.there .here)))
          (.pair (.app (.var (.there .here))
            (.pair (.lit (scalTy q) (a j)) (.papp (B := fun _ => el (coeffTy n q)) (.var .here) j)))
            acc))
        (.var (.there (.there (.there (.there .here)))))).eval (formalEnv n q c cs) =
      stepN CTree.tick m (CTree.ret (α := Val (el (coeffTy n q)))
        ((l.map fun j => a j • basis n q j).sum : Coeff n q)) := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons j l ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨1 + (cs + (m + (1 + c.mul))), ?_⟩
    rw [List.foldr_cons]
    unfold Tm.eval at hm ⊢
    simp only [Tm.interp, hm]
    change ((CTree.tick (stepN CTree.tick cs (CTree.ret (α := Val (el (coeffTy n q)))
        (a j • basis n q j)))).bind fun u =>
        (stepN CTree.tick m (CTree.ret (α := Val (el (coeffTy n q)))
          (l.map fun j => a j • basis n q j).sum)).bind
        fun v => CTree.ret (α := Coeff n q × Coeff n q) (u, v)).bind
      (fun v => CTree.tick (stepN CTree.tick c.mul (CTree.ret (α := Coeff n q) (v.1 + v.2)))) = _
    simp only [CTree.bind_tick, stepN_tick_bind, CTree.bind]
    rw [← stepN_tick_stepN, ← stepN_tick_stepN, ← stepN_tick_stepN, ← stepN_tick_stepN]
    rfl

/-- The formal run of the combination with the scalars `a` returns the coefficient vector
`a`. -/
theorem msmT_formal (q : ℕ) (c : OpCost) (cs : ℕ) (a : Coeff n q) :
    ∃ m, (msmT (coeffTy n q) (scalTy q) n a).eval (formalEnv n q c cs) =
      stepN CTree.tick m (CTree.ret (α := Val (el (coeffTy n q))) a) := by
  obtain ⟨m, hm⟩ := msmFold_formal q c cs a (List.finRange (n + 1))
  refine ⟨m, ?_⟩
  have hsum : ((List.finRange (n + 1)).map fun j => a j • basis n q j).sum = a := by
    rw [← Fin.sum_univ_def]
    ext k
    simp [basis, Finset.sum_apply, Pi.single_apply]
  rw [hsum] at hm
  exact hm

/-- The committer of KZG as a generic term: the commitment with the coefficients `a`, the
point `z`, the value `y` and the witness commitment with the coefficients `w`. -/
def commitT (g s : FTy) (n : ℕ) (a : Fin (n + 1) → s.den) (z y : s.den)
    (w : Fin (n + 1) → s.den) : Tm (inCtx g s n) (kzgOut g s) :=
  .pair (msmT g s n a) (.pair (.lit s z) (.pair (.lit s y) (msmT g s n w)))

/-- The committer of KZG treats the group as an abstract type. -/
theorem commitT_respB (hs : s ≠ g) (φ : g.den → g.den) (a : Fin (n + 1) → s.den) (z y : s.den)
    (w : Fin (n + 1) → s.den) : (commitT g s n a z y w).RespB (homRel g φ) := by
  simp [commitT, Tm.RespB, msmT_respB hs, homRel_of_ne hs]

/-- The formal run of the committer of KZG returns its coefficient vectors and scalars. -/
theorem commitT_formal (q : ℕ) (c : OpCost) (cs : ℕ) (a : Coeff n q) (z y : ZMod (q + 1))
    (w : Coeff n q) :
    ∃ m, (commitT (coeffTy n q) (scalTy q) n a z y w).eval (formalEnv n q c cs) =
      stepN CTree.tick m (CTree.ret (α := Val (kzgOut (coeffTy n q) (scalTy q)))
        ((a, z, y, w) : KzgVal n q)) := by
  obtain ⟨m₁, h₁⟩ := msmT_formal q c cs a
  obtain ⟨m₂, h₂⟩ := msmT_formal q c cs w
  refine ⟨m₁ + m₂, ?_⟩
  unfold Tm.eval at h₁ h₂ ⊢
  simp only [commitT, Tm.interp, h₁, h₂, stepN_tick_bind, CTree.bind]
  rw [← stepN_tick_stepN]
  rfl

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto in
/-- The algebraic adversary of the committer of KZG returns the representations computed from
the reference string and the coefficient vectors, as the committer written as an algebraic
adversary does. -/
theorem agmOfGeneric_commitT (P : PairingGroup) (q : ℕ) (O : CTree.Oracle) (c : OpCost)
    (cs : ℕ) (a : Coeff n q) (z y : ZMod (q + 1)) (w : Coeff n q) (pk : Fin (n + 1) → P.G₁) :
    (agmOfGeneric P n q O c cs (commitT (coeffTy n q) (scalTy q) n a z y w)).run pk =
      SPComp.pure (agmOut P n q pk (a, z, y, w)) := by
  obtain ⟨m, hm⟩ := commitT_formal q c cs a z y w
  change SPComp.map (agmOut P n q pk)
    (((commitT (coeffTy n q) (scalTy q) n a z y w).eval (formalEnv n q c cs)).run O) = _
  rw [hm]
  exact (congrArg (SPComp.map (agmOut P n q pk)) (run_stepN_tick_eq O m _)).trans
    (SPComp.map_pure _ _)

end Instances

end AGMFree

end CatCrypt.Complexity.D

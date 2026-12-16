/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KVAC.MacNHelpAGM
public import CatCryptCore.Crypto.KVAC.MacNHelpAGMLemmas
public import CatCryptCore.Complexity.D.QueryFree

/-!
# Adaptive generic adversaries against `MAC_n` are algebraic

A generic adversary is a term of D over the group operations and the scalar action
(`AGMFree.modCtx`); every group element it holds arrives as an answer of a query. This module
states the bridge from the free theorem of such terms (`QueryFree.adaptive_free`) to the algebraic
adversaries `MacNHelpAGM.AlgAdv` of the suf-cmva-Help game of `AlgMac.macN`.

## The wire

A query node of D carries one value of a finite ground type in its question and one in its
answer, and the relation `GenericGroup.homRel` relates group elements only at the type of the
group. A query of the MAC game is therefore assembled from single-element queries (`parse`):

* question type the group, answer type `unit`: append a group element to the buffer;
* question type the scalars, answer type `unit`: set the scalar of the buffer;
* question type `unit`, answer type the group: receive the next element of the basis
  (`MacNHelpAGM.basis0`, then the components `U`, `V` of the MAC answers, in order);
* question type `unit`, answer type the scalars: a MAC query on the buffer, answered by `t`;
* question type `unit`, answer type `bool`: a verification query on the buffer;
* question type `bool`, answer type `bool`: a helper query on the buffer.

The forgery is read from the buffer when the tree returns. A query of another shape, a failure
node and a request for a basis element beyond the received ones or beyond the `N + 1` formal
coordinates end the run in the same way. Read and write nodes act on a heap that the assembler
threads.

The assembler `asm` is one definition over the type of buffered elements. At representations it
gives the algebraic adversary `algOf` of the tree on formal sums, at group elements the adversary
`genOf` of the tree on the group.

## Main statements

* `toAdv_asm` — the adversary of the formal tree, with its representations evaluated by
  `MacNHelpAGM.toAdv`, is the adversary of the tree on the group, for two trees related by
  `QueryFree.LiftQ` at every choice of the formal coordinates that extends the received elements;
* `genericAdv_eq_toAdv`, `sufCmvaHelp_generic_eq` — a generic adversary is the evaluation of an
  algebraic adversary, at equal advantage.

## References

* U. Maurer, *Abstract models of computation in cryptography*, IMA Cryptography and Coding 2005;
* G. Fuchsbauer, E. Kiltz, J. Loss, *The algebraic group model and its applications*,
  CRYPTO 2018, Section 2 (algebraic algorithms; generic algorithms are algebraic);
* M. Orrù, *Revisiting Keyed-Verification Anonymous Credentials*, 2024, Theorem 5.1.

Search words: generic group model, algebraic group model, adaptive adversary, free theorem,
parametricity, MAC, keyed-verification credentials.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KVAC.MacNHelpAGM

namespace Adaptive

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions.KDL
open CatCryptCore.Examples.CyclicGroupDDH CatCrypt.Examples.OT AlgMac AlgMac.MacN
open CatCrypt.Complexity.D CatCrypt.Complexity.D.GenericGroup CatCrypt.Complexity.D.AGMFree
open CatCrypt.Complexity.D.QueryFree
open scoped ENNReal

variable {G : Type} [CGR : CyclicGroupRing G]

/-- The commutative group of a cyclic group with exponent ring. Library twin:
`DetVE.commGroupOf`, the same structure in a module outside the imports of this one. -/
@[reducible] def commGroupG : CommGroup G where
  mul := CGR.mul
  mul_assoc := CGR.mul_assoc
  one := CGR.one
  one_mul x := by
    change CGR.mul CGR.one x = x
    rw [CGR.mul_comm, CGR.mul_one]
  mul_one := CGR.mul_one
  inv := CGR.inv
  inv_mul_cancel x := by
    change CGR.mul (CGR.inv x) x = CGR.one
    rw [CGR.mul_comm, CGR.mul_inv]
  mul_comm := CGR.mul_comm

attribute [local instance] expCommRing commGroupG

variable {N q n : ℕ}

/-! ## The group as a retract of the coefficient vectors -/

/-- The discrete logarithm of a group element to the generator. -/
noncomputable def dlog (x : G) : CGR.Exp := (CGR.pow_bij.2 x).choose

/-- The power of the generator at the discrete logarithm of `x` is `x`. -/
theorem pow_dlog (x : G) : CGR.pow (dlog x) = x := (CGR.pow_bij.2 x).choose_spec

/-- The encoding of a group element as a coefficient vector: its discrete logarithm, read in
`ZMod (q + 1)`, at the coordinate `0`. -/
noncomputable def encG (N : ℕ) (ι : CGR.Exp ≃+* ZMod (q + 1)) (x : G) : Coeff N q :=
  Pi.single 0 (ι (dlog x))

/-- The decoding of a coefficient vector: the power of the generator at its coordinate `0`. -/
noncomputable def decG (N : ℕ) (ι : CGR.Exp ≃+* ZMod (q + 1)) (a : Coeff N q) : G :=
  CGR.pow (ι.symm (a 0))

/-- The group is a retract of the coefficient vectors. -/
theorem decG_encG (N : ℕ) (ι : CGR.Exp ≃+* ZMod (q + 1)) :
    Function.LeftInverse (decG (G := G) N ι) (encG N ι) := by
  intro x
  simp [decG, encG, pow_dlog]

/-- The power by a natural number is the power by its image in the exponent ring. -/
theorem npow_eq_elemPow (x : G) (k : ℕ) :
    x ^ k = CyclicGroup.elemPow x (k : CGR.Exp) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero]
    exact (CyclicGroupRing.elemPow_zero x).symm
  | succ k ih =>
    obtain ⟨e, rfl⟩ := CGR.pow_bij.2 x
    rw [pow_succ, ih, Nat.cast_succ]
    change CGR.mul _ _ = CyclicGroup.elemPow _ (CGR.expAdd _ expOne)
    grind [CyclicGroupRing.elemPow_add, CyclicGroup.elemPow_pow, expMul_expOne]

/-- A group whose exponent ring is `ZMod (q + 1)` has exponent `q + 1`. Library twin:
`AGMFree.pow_succ_G₁`; the proof writes `x` as a power of the generator (`pow_dlog`) and uses
`CyclicGroupRing.pow_add` along the ring isomorphism. -/
theorem pow_succ_eq_one (ι : CGR.Exp ≃+* ZMod (q + 1)) (x : G) : x ^ (q + 1) = 1 := by
  have h0 : ((q + 1 : ℕ) : CGR.Exp) = 0 := by
    apply ι.injective
    simp
  rw [npow_eq_elemPow, h0]
  exact CyclicGroupRing.elemPow_zero x

/-- The power by an exponent is the power by the representative of its residue. Library twins:
`AGMFree.pow_val_mul`, `CyclicGroupRing.elemPow_mul`. -/
theorem elemPow_eq_pow (ι : CGR.Exp ≃+* ZMod (q + 1)) (x : G) (e : CGR.Exp) :
    CyclicGroup.elemPow x e = x ^ (ι e).val := by
  have h : (((ι e).val : ℕ) : CGR.Exp) = e := by
    apply ι.injective
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [npow_eq_elemPow, h]

/-! ## The commands of the wire -/

/-- Transport of a value along an equality of finite ground types. -/
def castDen {d d' : FTy} (h : d = d') (x : d.den) : d'.den := h ▸ x

/-- The commands that the assembler reads from the query nodes, each with the continuations of
its answers. -/
inductive Cmd.{u} (N q : ℕ) (T : Type u) : Type u where
  /-- Append a group element to the buffer. -/
  | pushE (a : Coeff N q) (k : T)
  /-- Set the scalar of the buffer. -/
  | pushS (s : ZMod (q + 1)) (k : T)
  /-- Receive the next element of the basis. -/
  | pop (k : Coeff N q → T)
  /-- A MAC query on the buffer, answered by the scalar of the tag. -/
  | mac (k : ZMod (q + 1) → T)
  /-- A verification query on the buffer. -/
  | verify (k : Bool → T)
  /-- A helper query on the buffer. -/
  | help (k : Bool → T)
  /-- A query of no command. -/
  | other

/-- The command of a query node, by the types of its question and its answer. -/
def parse.{u} {T : Type u} (N q : ℕ) (d r : FTy) (x : d.den) (k : r.den → T) : Cmd N q T :=
  if hd : d = coeffTy N q then
    if hr : FTy.unit = r then .pushE (castDen hd x) (k (castDen hr ())) else .other
  else if hd : d = scalTy q then
    if hr : FTy.unit = r then .pushS (castDen hd x) (k (castDen hr ())) else .other
  else if d = .unit then
    if hr : coeffTy N q = r then .pop fun a => k (castDen hr a)
    else if hr : scalTy q = r then .mac fun s => k (castDen hr s)
    else if hr : FTy.bool = r then .verify fun b => k (castDen hr b)
    else .other
  else if d = .bool then
    if hr : FTy.bool = r then .help fun b => k (castDen hr b) else .other
  else .other

/-- The pairs of question and answer types that `parse` reads as a command. -/
inductive ParseShape (N q : ℕ) : FTy → FTy → Prop where
  /-- Append a group element. -/
  | pushE : ParseShape N q (coeffTy N q) .unit
  /-- Set the scalar. -/
  | pushS : ParseShape N q (scalTy q) .unit
  /-- Receive the next basis element. -/
  | pop : ParseShape N q .unit (coeffTy N q)
  /-- A MAC query. -/
  | mac : ParseShape N q .unit (scalTy q)
  /-- A verification query. -/
  | verify : ParseShape N q .unit .bool
  /-- A helper query. -/
  | help : ParseShape N q .bool .bool

/-- A question of the group with answer `unit` appends the element. -/
theorem parse_pushE.{u} {T : Type u} (x : (coeffTy N q).den) (k : FTy.unit.den → T) :
    parse N q (coeffTy N q) .unit x k = .pushE x (k ()) := by simp [parse, castDen]

/-- A question of the scalars with answer `unit` sets the scalar. -/
theorem parse_pushS.{u} {T : Type u} (x : (scalTy q).den) (k : FTy.unit.den → T) :
    parse N q (scalTy q) .unit x k = .pushS x (k ()) := by simp [parse, castDen]

/-- A question `unit` with answer the group receives a basis element. -/
theorem parse_pop.{u} {T : Type u} (x : FTy.unit.den) (k : (coeffTy N q).den → T) :
    parse N q .unit (coeffTy N q) x k = .pop k := by simp [parse, castDen]

/-- A question `unit` with answer the scalars is a MAC query. -/
theorem parse_mac.{u} {T : Type u} (x : FTy.unit.den) (k : (scalTy q).den → T) :
    parse N q .unit (scalTy q) x k = .mac k := by simp [parse, castDen]

/-- A question `unit` with answer `bool` is a verification query. -/
theorem parse_verify.{u} {T : Type u} (x : FTy.unit.den) (k : FTy.bool.den → T) :
    parse N q .unit .bool x k = .verify k := by simp [parse, castDen]

/-- A question `bool` with answer `bool` is a helper query. -/
theorem parse_help.{u} {T : Type u} (x : FTy.bool.den) (k : FTy.bool.den → T) :
    parse N q .bool .bool x k = .help k := by simp [parse, castDen]

/-- A query of no command shape is no command. -/
theorem parse_other.{u} {T : Type u} {d r : FTy} (hs : ¬ ParseShape N q d r) (x : d.den)
    (k : r.den → T) : parse N q d r x k = .other := by
  unfold parse
  split_ifs <;> first | rfl | (subst_vars; exact (hs (by constructor)).elim)

/-! ## The buffer -/

/-- The state of the wire: the number of basis elements received, the buffered elements and the
buffered scalars. -/
structure Wire (G : Type) [CGR : CyclicGroupRing G] (E : Type) where
  /-- The number of basis elements received. -/
  popped : ℕ
  /-- The buffered elements, in order of arrival. -/
  els : List E
  /-- The buffered scalars, the latest first. -/
  scs : List CGR.Exp

variable (G) in
/-- The queries of the suf-cmva-Help game of `MAC_n` over a type `E` of elements: `SymQ G n` at
representations, the queries of `AlgMac.helpOracle (macN G n)` at group elements. -/
abbrev WQ (E : Type) (n : ℕ) :=
  (Fin n → E) ⊕ ((Fin n → E) × (CGR.Exp × E × E)) ⊕ (E × E × (Fin n → E) × E)

variable (G) in
/-- The forgeries over a type `E` of elements. -/
abbrev WOut (E : Type) (n : ℕ) := (Fin n → E) × (CGR.Exp × E × E)

namespace Wire

variable {E : Type}

/-- The buffered element at position `i`, or `e`. -/
def el (e : E) (w : Wire G E) (i : ℕ) : E := w.els.getD i e

/-- The attribute vector of the buffer. -/
def msg (n : ℕ) (e : E) (w : Wire G E) : Fin n → E := fun i => w.el e i

/-- The scalar of the buffer. -/
def sc (w : Wire G E) : CGR.Exp := w.scs.headD CGR.expZero

/-- The buffer with one more element. -/
def pushE (w : Wire G E) (x : E) : Wire G E := { w with els := w.els ++ [x] }

/-- The buffer with a new scalar. -/
def pushS (w : Wire G E) (s : CGR.Exp) : Wire G E := { w with scs := s :: w.scs }

/-- The state after one more basis element was received. -/
def pop (w : Wire G E) : Wire G E := { w with popped := w.popped + 1 }

/-- The state with an empty buffer. -/
def clear (w : Wire G E) : Wire G E := { w with els := [], scs := [] }

/-- The MAC query of the buffer: its first `n` elements. -/
def macQ (n : ℕ) (e : E) (w : Wire G E) : WQ G E n := .inl (w.msg n e)

/-- The verification query of the buffer: the attributes, then `U` and `V`, and the scalar
`t`. -/
def verQ (n : ℕ) (e : E) (w : Wire G E) : WQ G E n :=
  .inr (.inl (w.msg n e, (w.sc, w.el e n, w.el e (n + 1))))

/-- The helper query of the buffer: the attributes, then `A0`, `A1` and `Z`. -/
def helpQ (n : ℕ) (e : E) (w : Wire G E) : WQ G E n :=
  .inr (.inr (w.el e n, w.el e (n + 1), w.msg n e, w.el e (n + 2)))

/-- The forgery of the buffer: the attributes, then `U` and `V`, and the scalar `t`. -/
def out (n : ℕ) (e : E) (w : Wire G E) : WOut G E n :=
  (w.msg n e, (w.sc, w.el e n, w.el e (n + 1)))

end Wire

/-- The scalar that a MAC answer gives to the tree. -/
def tOf (ι : CGR.Exp ≃+* ZMod (q + 1)) : Ans G → ZMod (q + 1)
  | .inl σ => ι σ.1
  | .inr _ => 0

/-- The bit that a verification answer gives to the tree. -/
def vOf : Ans G → Bool
  | .inr (.inl b) => b
  | _ => false

/-- The bit that a helper answer gives to the tree. -/
def hOf : Ans G → Bool
  | .inr (.inr b) => b
  | _ => false

/-! ## The assembler -/

/-- The reading of the group elements of a tree in one of the two worlds: the element that a
question denotes, the answer to a request for the basis element `j` (none when it is not
available), and the state of the basis after an answer of the oracle. -/
structure Interp (G : Type) [CyclicGroupRing G] (N q : ℕ) (E S : Type) where
  /-- The element of an empty position of the buffer. -/
  dflt : E
  /-- The element of a question, given the number of basis elements received. -/
  inj : ℕ → Coeff N q → E
  /-- The answer to a request for the basis element `j`. -/
  popAns : S → ℕ → Option (Coeff N q)
  /-- The state of the basis after an answer of the oracle. -/
  next : S → Ans G → S

/-- **The assembler.** The oracle adversary of a tree of D under the wire: the single-element
queries fill the buffer, the command queries become the queries of the suf-cmva-Help game, and
the forgery is the buffer at the end of the run. -/
noncomputable def asm {E S : Type} (I : Interp G N q E S) (ι : CGR.Exp ≃+* ZMod (q + 1))
    (n : ℕ) {α : Type} :
    CTree α → S → Wire G E → Heap → OracleAdv (WQ G E n) (Ans G) (WOut G E n)
  | .ret _, _, w, _ => .ret (w.out n I.dflt)
  | .tick t, s, w, h => asm I ι n t s w h
  | .sample f k, s, w, h => .rand (PMF.uniformFintype f.den) fun x => asm I ι n (k x) s w h
  | .get m f k, s, w, h => asm I ι n (k (h.get (f.loc m))) s w h
  | .set m f v k, s, w, h => asm I ι n k s w (h.set (f.loc m) v)
  | .fail, _, w, _ => .ret (w.out n I.dflt)
  | .query d r x k, s, w, h =>
    match parse N q d r x (fun y => asm I ι n (k y)) with
    | .pushE a c => c s (w.pushE (I.inj w.popped a)) h
    | .pushS z c => c s (w.pushS (ι.symm z)) h
    | .pop c =>
      match I.popAns s w.popped with
      | some a => c a s w.pop h
      | none => .ret (w.out n I.dflt)
    | .mac c => .query (w.macQ n I.dflt) fun a => c (tOf ι a) (I.next s a) w.clear h
    | .verify c => .query (w.verQ n I.dflt) fun a => c (vOf a) (I.next s a) w.clear h
    | .help c => .query (w.helpQ n I.dflt) fun a => c (hOf a) (I.next s a) w.clear h
    | .other => .ret (w.out n I.dflt)

/-- The representation of a coefficient vector over the first `m` received elements. -/
noncomputable def repOf (ι : CGR.Exp ≃+* ZMod (q + 1)) (m : ℕ) (a : Coeff N q) : Rep G :=
  (List.ofFn fun i => ι.symm (a i)).take m

/-- The formal world: questions denote representations, the basis element `j` is the basis
vector `j`, and the state is the length of the basis. -/
noncomputable def formalI (N : ℕ) (ι : CGR.Exp ≃+* ZMod (q + 1)) : Interp G N q (Rep G) ℕ where
  dflt := []
  inj := repOf ι
  popAns avail j := if h : j < avail ∧ j < N + 1 then some (AGMFree.basis N q ⟨j, h.2⟩) else none
  next avail a := match a with
    | .inl _ => avail + 2
    | .inr _ => avail

/-- The world of the group: questions denote their decodings, the basis element `j` is the
encoding of the received element `j`, and the state is the basis. -/
noncomputable def groupI (N : ℕ) (ι : CGR.Exp ≃+* ZMod (q + 1)) : Interp G N q G (List G) where
  dflt := CGR.one
  inj _ a := decG N ι a
  popAns b j := if j < b.length ∧ j < N + 1 then some (encG N ι (b.getD j CGR.one)) else none
  next := extend

section InterpFields

variable (ι : CGR.Exp ≃+* ZMod (q + 1))

/-- The empty position of the formal buffer is the empty representation. -/
@[simp] theorem formalI_dflt : (formalI (G := G) N ι).dflt = [] := rfl

/-- The formal answer to a request for a basis element. -/
@[simp] theorem formalI_popAns (avail j : ℕ) :
    (formalI (G := G) N ι).popAns avail j =
      if h : j < avail ∧ j < N + 1 then some (AGMFree.basis N q ⟨j, h.2⟩) else none := rfl

/-- The empty position of the group buffer is the unit. -/
@[simp] theorem groupI_dflt : (groupI (G := G) N ι).dflt = CGR.one := rfl

/-- The answer on the group to a request for a basis element. -/
@[simp] theorem groupI_popAns (b : List G) (j : ℕ) :
    (groupI N ι).popAns b j =
      if j < b.length ∧ j < N + 1 then some (encG N ι (b.getD j CGR.one)) else none := rfl

/-- The basis on the group grows by the answers of the oracle. -/
@[simp] theorem groupI_next : (groupI (G := G) N ι).next = extend := rfl

end InterpFields

/-! ## The two worlds agree -/

/-- The formal coordinates that extend the first `m` elements of the basis `b`. -/
def Cyl (N : ℕ) (b : List G) (m : ℕ) : Set (Fin (N + 1) → G) :=
  {pk | ∀ j : Fin (N + 1), (j : ℕ) < m → pk j = b.getD j CGR.one}

/-- The coordinates that extend the first `m` elements of `b` by the unit. -/
def pad (N : ℕ) (b : List G) (m : ℕ) : Fin (N + 1) → G :=
  fun j => if (j : ℕ) < m then b.getD j CGR.one else CGR.one

/-- The padded coordinates extend the basis. -/
theorem pad_mem_cyl (b : List G) (m : ℕ) : pad N b m ∈ Cyl N b m := by
  intro j hj
  simp [pad, hj]

/-- Coordinates that extend one more element extend the earlier ones. -/
theorem cyl_succ_subset (b : List G) (m : ℕ) : Cyl N b (m + 1) ⊆ Cyl N b m := by
  intro pk h j hj
  exact h j (by omega)

/-- An answer of the oracle keeps the coordinates that extend the received elements. -/
theorem cyl_extend (b : List G) (a : Ans G) (m : ℕ) (hm : m ≤ b.length) :
    Cyl N (extend b a) m = Cyl N b m := by
  ext pk
  cases a <;> grind [Cyl, extend, List.getElem?_append_left]

/-- An answer of the oracle does not shorten the basis. -/
theorem length_le_extend (b : List G) (a : Ans G) : b.length ≤ (extend b a).length := by
  cases a <;> simp [extend]

/-- The length of the basis after an answer, as the formal world counts it. -/
theorem length_extend (ι : CGR.Exp ≃+* ZMod (q + 1)) (b : List G) (a : Ans G) :
    (extend b a).length = (formalI (G := G) N ι).next b.length a := by
  cases a <;> simp [extend, formalI]

/-- The starting basis has `8 + 2 n` elements. -/
theorem basis0_length (p : MacN.Par G n) (pk : G × G) : (basis0 p pk).length = 8 + 2 * n := by
  simp [basis0]
  omega

/-- The empty representation denotes the unit. -/
theorem evalRep_nil (b : List G) : evalRep G b [] = CGR.one := by
  simp [evalRep, gprod]

/-- The representation of a coefficient vector over the first `m` received elements denotes its
combination by the padded coordinates. Library twins: `AGMFree.agmRepr_element`,
`AGMFree.comb_basis`; the step from `elemPow` to the power is `elemPow_eq_pow`. -/
theorem evalRep_repOf (ι : CGR.Exp ≃+* ZMod (q + 1)) (b : List G) (m : ℕ) (a : Coeff N q) :
    evalRep G b (repOf ι m a) = comb (pad N b m) a := by
  have hA : ∀ (k : ℕ) (b : List G) (u : ℕ → CGR.Exp),
      gprod (List.zipWith CyclicGroup.elemPow b ((List.range k).map u)) =
        ∏ i ∈ Finset.range k, CyclicGroup.elemPow (b.getD i 1) (u i) := by
    intro k
    induction k with
    | zero => intro b u; simp [gprod]; rfl
    | succ k ih =>
      intro b u
      cases b with
      | nil =>
        have : ∀ i, CyclicGroup.elemPow (([] : List G).getD i 1) (u i) = 1 := fun i => by
          rw [List.getD_nil]
          exact CyclicGroupRing.one_elemPow (u i)
        simp only [this, Finset.prod_const_one, List.zipWith_nil_left]
        rfl
      | cons x b' =>
        rw [Finset.prod_range_succ', List.range_succ_eq_map, List.map_cons, List.map_map,
          List.zipWith_cons_cons]
        have h := ih b' (u ∘ Nat.succ)
        change CGR.mul _ (gprod _) = _
        rw [h]
        simp only [Function.comp_apply, List.getD_cons_succ, List.getD_cons_zero]
        exact mul_comm _ _
  have hB : repOf ι m a = (List.range (min m (N + 1))).map
      (fun i => if h : i < N + 1 then ι.symm (a ⟨i, h⟩) else 0) := by
    apply List.ext_getElem
    · simp [repOf]
    · intro i h1 h2
      simp only [repOf, List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      grind
  have hC : comb (pad N b m) a = ∏ i ∈ Finset.range (min m (N + 1)),
      CyclicGroup.elemPow (b.getD i 1) (if h : i < N + 1 then ι.symm (a ⟨i, h⟩) else 0) := by
    set u : ℕ → CGR.Exp := fun i => if h : i < N + 1 then ι.symm (a ⟨i, h⟩) else 0 with hu
    set F : ℕ → G := fun i => CyclicGroup.elemPow (if i < m then b.getD i 1 else 1) (u i) with hF
    have h1 : comb (pad N b m) a = ∏ i : Fin (N + 1), F i := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have : u i = ι.symm (a i) := by simp only [hu, i.isLt, dite_true, Fin.eta]
      simp only [hF, this, pad, elemPow_eq_pow ι, RingEquiv.apply_symm_apply]
      split_ifs
      all_goals rfl
    have h2 : ∏ i : Fin (N + 1), F i = ∏ i ∈ Finset.range (N + 1), F i :=
      Fin.prod_univ_eq_prod_range F (N + 1)
    have h3 : ∏ i ∈ Finset.range (N + 1), F i = ∏ i ∈ Finset.range (min m (N + 1)), F i := by
      symm
      refine Finset.prod_subset (Finset.range_subset_range.2 (Nat.min_le_right _ _))
        fun i hi hi' => ?_
      have hni : ¬ i < m := by
        simp only [Finset.mem_range] at hi hi'
        omega
      simp only [hF, hni, ite_false]
      exact CyclicGroupRing.one_elemPow _
    rw [h1, h2, h3]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hmi : i < m := by
      simp only [Finset.mem_range] at hi
      omega
    simp only [hF, hmi, ite_true]
    rfl
  rw [evalRep, hB, hA, hC]

/-- The answers to a request for the basis element `m` are related at every choice of the
coordinates that extends it: the basis vector on formal sums, the encoding of the element on
the group. Library twin: `AGMFree.comb_basis`. -/
theorem basis_homRel (ι : CGR.Exp ≃+* ZMod (q + 1)) (b : List G) (m : ℕ) (hm : m < N + 1)
    (pk : Fin (N + 1) → G) (hpk : pk ∈ Cyl N b (m + 1)) :
    homRel (coeffTy N q) (fun a => encG N ι (comb pk a)) (coeffTy N q)
      (AGMFree.basis N q ⟨m, hm⟩) (encG N ι (b.getD m CGR.one)) := by
  have h1 : pk ⟨m, hm⟩ = b.getD m CGR.one := hpk ⟨m, hm⟩ (by simp)
  refine homRel_self.2 ?_
  change encG N ι (comb pk (AGMFree.basis N q ⟨m, hm⟩)) = _
  rw [AGMFree.comb_basis (pow_succ_eq_one ι), h1]

variable [DecidableEq G] [DecidableEq CGR.Exp]

/-- The symbolic adversary of a tree on formal sums, for a basis of `avail` elements. -/
noncomputable def algOf (ι : CGR.Exp ≃+* ZMod (q + 1)) (n : ℕ) {α : Type} (t : CTree α)
    (avail : ℕ) : OracleAdv (SymQ G n) (Ans G) (SymOut G n) :=
  asm (formalI N ι) ι n t avail ⟨0, [], []⟩ Heap.empty

/-- The adversary of the suf-cmva-Help game of a tree on the group, for the basis `b`. -/
noncomputable def genOf (N : ℕ) (ι : CGR.Exp ≃+* ZMod (q + 1)) (n : ℕ) {α : Type} (t : CTree α)
    (b : List G) :
    OracleAdv (macN G n).HelpQry (macN G n).HelpAns ((macN G n).Msg × (macN G n).Tag) :=
  asm (groupI N ι) ι n t b ⟨0, [], []⟩ Heap.empty

/-- The generic adversaries: the terms of D over the group operations and the scalar action. -/
abbrev GenTm (N q : ℕ) (τ : Ty) := Tm (modCtx (coeffTy N q) (scalTy q)) τ

/-- **The algebraic adversary of a generic adversary.** The tree of the term on formal sums,
read through the wire; the basis has the `8 + 2 n` elements of `basis0`. -/
noncomputable def algOfGeneric (ι : CGR.Exp ≃+* ZMod (q + 1)) (c : OpCost) (cs : ℕ) {τ : Ty}
    (t : GenTm N q τ) : AlgAdv G n :=
  fun _ _ => algOf (N := N) ι n
    (t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs)) (8 + 2 * n)

/-- **The generic adversary against suf-cmva-Help of `MAC_n`.** The tree of the term on the
group, read through the wire, from the basis `basis0` of the parameters. -/
noncomputable def genericAdv (ι : CGR.Exp ≃+* ZMod (q + 1)) (c : OpCost) (cs : ℕ) {τ : Ty}
    (t : GenTm N q τ) : MacN.Par G n → G × G →
      OracleAdv (macN G n).HelpQry (macN G n).HelpAns ((macN G n).Msg × (macN G n).Tag) :=
  fun p pk => genOf N ι n
    (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps (encG N ι) (decG N ι) q) c cs))
    (basis0 p pk)

/-- The buffers of the two worlds agree: the same count, the same scalars, and the elements of
the group are the evaluations of the representations. -/
def WireRel (b : List G) (wF : Wire G (Rep G)) (wG : Wire G G) : Prop :=
  wF.popped = wG.popped ∧ wF.scs = wG.scs ∧ wG.els = wF.els.map (evalRep G b)

namespace WireRel

variable {b : List G} {wF : Wire G (Rep G)} {wG : Wire G G}

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The elements of related buffers agree under evaluation. -/
theorem el_eq (hw : WireRel b wF wG) (i : ℕ) : evalRep G b (wF.el [] i) = wG.el CGR.one i := by
  rw [Wire.el, Wire.el, hw.2.2, ← evalRep_nil b]
  grind

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The attribute vectors of related buffers agree under evaluation. -/
theorem evalMsg_msg (hw : WireRel b wF wG) (n : ℕ) :
    evalMsg b (wF.msg n []) = wG.msg n CGR.one :=
  funext fun i => hw.el_eq i

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- Related buffers have the same scalar. -/
theorem sc_eq (hw : WireRel b wF wG) : wF.sc = wG.sc := by
  simp only [Wire.sc, hw.2.1]

/-- The forgery of the formal buffer, evaluated, is the forgery of the group buffer. -/
theorem toAdv_ret (hw : WireRel b wF wG) (n : ℕ) :
    toAdv (n := n) b (.ret (wF.out n [])) = .ret (wG.out n CGR.one) := by
  simp only [toAdv, Wire.out, evalTag, hw.evalMsg_msg, hw.sc_eq, hw.el_eq]
  rfl

/-- The MAC query of the formal buffer, evaluated, is the MAC query of the group buffer. -/
theorem evalQ_macQ (hw : WireRel b wF wG) (n : ℕ) :
    evalQ b (wF.macQ n []) = wG.macQ n CGR.one := by
  simp only [Wire.macQ, evalQ, hw.evalMsg_msg]
  rfl

/-- The verification query of the formal buffer, evaluated, is that of the group buffer. -/
theorem evalQ_verQ (hw : WireRel b wF wG) (n : ℕ) :
    evalQ b (wF.verQ n []) = wG.verQ n CGR.one := by
  simp only [Wire.verQ, evalQ, evalTag, hw.evalMsg_msg, hw.sc_eq, hw.el_eq]
  rfl

/-- The helper query of the formal buffer, evaluated, is that of the group buffer. -/
theorem evalQ_helpQ (hw : WireRel b wF wG) (n : ℕ) :
    evalQ b (wF.helpQ n []) = wG.helpQ n CGR.one := by
  simp only [Wire.helpQ, evalQ, hw.evalMsg_msg, hw.el_eq]
  rfl

end WireRel

/-- The inversion of `LiftQ` at two query nodes. -/
theorem liftQ_query_inv {B : BRel} {α β : Type} {R : α → β → Prop} {d r : FTy} {x x' : d.den}
    {k : r.den → CTree α} {k' : r.den → CTree β}
    (h : LiftQ B R (.query d r x k) (.query d r x' k')) :
    B d x x' ∧ ∀ y y', B r y y' → LiftQ B R (k y) (k' y') := by
  cases h
  exact ⟨‹_›, ‹_›⟩

/-- **The two worlds agree.** For two trees related by `LiftQ` at the graph of the combination
of every choice of coordinates that extends the received elements, and buffers that agree, the
symbolic adversary of the first tree, evaluated by `toAdv`, is the adversary of the second.
Library twin: `QueryFree.LiftQ.run_rHoare_famL`, whose proof it follows (induction on the first
tree; the shape of the second tree from one member of the family, here `pad`; the family
shrinks at a received element by `cyl_succ_subset` and `basis_homRel`, and is kept at an answer
of the oracle by `cyl_extend`). Literature: Fuchsbauer, Kiltz, Loss 2018, Section 2. -/
theorem toAdv_asm (ι : CGR.Exp ≃+* ZMod (q + 1)) (n : ℕ) {α β : Type}
    {R : (Fin (N + 1) → G) → α → β → Prop} {tF : CTree α} {tG : CTree β} (b : List G)
    (wF : Wire G (Rep G)) (wG : Wire G G) (h : Heap) (hw : WireRel b wF wG)
    (hp : wF.popped ≤ b.length)
    (hL : ∀ pk ∈ Cyl N b wF.popped,
      LiftQ (homRel (coeffTy N q) fun a => encG N ι (comb pk a)) (R pk) tF tG) :
    toAdv b (asm (formalI N ι) ι n tF b.length wF h) = asm (groupI N ι) ι n tG b wG h := by
  induction tF generalizing tG b wF wG h with
  | ret a =>
    obtain ⟨a', rfl⟩ : ∃ a', tG = .ret a' := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | ret _ => exact ⟨_, rfl⟩
    simp only [asm, formalI_dflt, groupI_dflt]
    exact hw.toAdv_ret n
  | fail =>
    obtain rfl : tG = .fail := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | fail => rfl
    simp only [asm, formalI_dflt, groupI_dflt]
    exact hw.toAdv_ret n
  | tick t ih =>
    obtain ⟨t', rfl⟩ : ∃ t', tG = .tick t' := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | tick _ => exact ⟨_, rfl⟩
    simp only [asm]
    apply ih _ _ _ _ hw hp
    intro pk hpk
    cases hL pk hpk with
    | tick hh => exact hh
  | sample f k ih =>
    obtain ⟨k', rfl⟩ : ∃ k', tG = .sample f k' := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | sample _ _ => exact ⟨_, rfl⟩
    simp only [asm, toAdv]
    congr 1
    funext y
    apply ih y _ _ _ _ hw hp
    intro pk hpk
    cases hL pk hpk with
    | sample _ hh => exact hh y
  | get l f k ih =>
    obtain ⟨k', rfl⟩ : ∃ k', tG = .get l f k' := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | get _ _ _ => exact ⟨_, rfl⟩
    simp only [asm]
    apply ih _ _ _ _ _ hw hp
    intro pk hpk
    cases hL pk hpk with
    | get _ _ hh => exact hh _
  | set l f v k ih =>
    obtain ⟨k', rfl⟩ : ∃ k', tG = .set l f v k' := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | set _ _ _ _ => exact ⟨_, rfl⟩
    simp only [asm]
    apply ih _ _ _ _ hw hp
    intro pk hpk
    cases hL pk hpk with
    | set _ _ _ hh => exact hh
  | query d r x k ih =>
    obtain ⟨x', k', rfl⟩ : ∃ x' k', tG = .query d r x' k' := by
      cases hL _ (pad_mem_cyl b wF.popped) with
      | query _ _ _ _ => exact ⟨_, _, rfl⟩
    have hx : ∀ pk ∈ Cyl N b wF.popped,
        homRel (coeffTy N q) (fun a => encG N ι (comb pk a)) d x x' :=
      fun pk hpk => (liftQ_query_inv (hL pk hpk)).1
    have hk : ∀ pk ∈ Cyl N b wF.popped, ∀ y y',
        homRel (coeffTy N q) (fun a => encG N ι (comb pk a)) r y y' →
          LiftQ (homRel (coeffTy N q) fun a => encG N ι (comb pk a)) (R pk) (k y) (k' y') :=
      fun pk hpk => (liftQ_query_inv (hL pk hpk)).2
    clear hL
    by_cases hs : ParseShape N q d r
    · cases hs with
      | pushE =>
        have hx0 : encG N ι (comb (pad N b wF.popped) x) = x' :=
          homRel_self.1 (hx _ (pad_mem_cyl b wF.popped))
        simp only [asm, parse_pushE]
        apply ih
        · refine ⟨hw.1, hw.2.1, ?_⟩
          have e : decG N ι x' = evalRep G b (repOf ι wF.popped x) := by
            rw [← hx0, decG_encG]
            exact (evalRep_repOf ι b _ _).symm
          simp only [Wire.pushE, hw.2.2, List.map_append, List.map_cons, List.map_nil]
          exact congrArg (fun z => List.map (evalRep G b) wF.els ++ [z]) e
        · exact hp
        · intro pk hpk
          exact hk pk hpk () () ((homRel_of_ne (by simp)).2 rfl)
      | pushS =>
        obtain rfl : x = x' :=
          (homRel_of_ne (scalTy_ne_coeffTy N q)).1 (hx _ (pad_mem_cyl b wF.popped))
        simp only [asm, parse_pushS]
        apply ih
        · exact ⟨hw.1, by simp only [Wire.pushS, hw.2.1], hw.2.2⟩
        · exact hp
        · intro pk hpk
          exact hk pk hpk () () ((homRel_of_ne (by simp)).2 rfl)
      | pop =>
        simp only [asm, parse_pop, formalI_popAns, groupI_popAns, ← hw.1]
        by_cases hj : wF.popped < b.length ∧ wF.popped < N + 1
        · simp only [hj, and_self, ↓reduceDIte, ↓reduceIte]
          apply ih
          · exact ⟨by simp only [Wire.pop, hw.1], hw.2.1, hw.2.2⟩
          · exact hj.1
          · intro pk hpk
            exact hk pk (cyl_succ_subset b _ hpk) _ _ (basis_homRel ι b _ hj.2 pk hpk)
        · simp only [hj, ↓reduceDIte, ↓reduceIte, formalI_dflt, groupI_dflt]
          exact hw.toAdv_ret n
      | mac =>
        simp only [asm, parse_mac, toAdv, formalI_dflt, groupI_dflt, groupI_next,
          hw.evalQ_macQ]
        congr 1
        funext a
        rw [← length_extend ι b a]
        apply ih
        · exact ⟨hw.1, rfl, rfl⟩
        · exact hp.trans (length_le_extend b a)
        · intro pk hpk
          have hpk' : pk ∈ Cyl N b wF.popped := by
            rw [← cyl_extend b a _ hp]
            exact hpk
          exact hk pk hpk' _ _ ((homRel_of_ne (scalTy_ne_coeffTy N q)).2 rfl)
      | verify =>
        simp only [asm, parse_verify, toAdv, formalI_dflt, groupI_dflt, groupI_next,
          hw.evalQ_verQ]
        congr 1
        funext a
        rw [← length_extend ι b a]
        apply ih
        · exact ⟨hw.1, rfl, rfl⟩
        · exact hp.trans (length_le_extend b a)
        · intro pk hpk
          have hpk' : pk ∈ Cyl N b wF.popped := by
            rw [← cyl_extend b a _ hp]
            exact hpk
          exact hk pk hpk' _ _ ((homRel_of_ne (by simp)).2 rfl)
      | help =>
        simp only [asm, parse_help, toAdv, formalI_dflt, groupI_dflt, groupI_next,
          hw.evalQ_helpQ]
        congr 1
        funext a
        rw [← length_extend ι b a]
        apply ih
        · exact ⟨hw.1, rfl, rfl⟩
        · exact hp.trans (length_le_extend b a)
        · intro pk hpk
          have hpk' : pk ∈ Cyl N b wF.popped := by
            rw [← cyl_extend b a _ hp]
            exact hpk
          exact hk pk hpk' _ _ ((homRel_of_ne (by simp)).2 rfl)
    · simp only [asm, parse_other hs, formalI_dflt, groupI_dflt]
      exact hw.toAdv_ret n

/-- **A generic adversary is the evaluation of an algebraic adversary.** -/
theorem genericAdv_eq_toAdv (ι : CGR.Exp ≃+* ZMod (q + 1)) (c : OpCost) (cs : ℕ) {τ : Ty}
    (t : GenTm N q τ) (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) :
    genericAdv (G := G) (n := n) ι c cs t = AlgAdv.toAdv (algOfGeneric ι c cs t) := by
  funext p pk
  have hlen : (basis0 p pk).length = 8 + 2 * n := basis0_length p pk
  have h := toAdv_asm (n := n) ι
    (R := fun pk' => relQ (homRel (coeffTy N q) fun a => encG N ι (comb pk' a)) τ)
    (basis0 p pk) ⟨0, [], []⟩ ⟨0, [], []⟩ Heap.empty ⟨rfl, rfl, rfl⟩ (Nat.zero_le _)
    (fun pk' _ => (adaptive_free (decG_encG N ι) (pow_succ_eq_one ι) c cs t ht pk').1)
  rw [hlen] at h
  exact h.symm

/-- **The advantage of a generic adversary is the advantage of its algebraic adversary.** -/
theorem sufCmvaHelp_generic_eq (ι : CGR.Exp ≃+* ZMod (q + 1)) (c : OpCost) (cs : ℕ) {τ : Ty}
    (t : GenTm N q τ) (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) :
    (macN G n).SUFCMVAHelp_Advantage (genericAdv ι c cs t) =
      sufCmvaHelpAGM_Advantage (algOfGeneric (n := n) ι c cs t) := by
  rw [genericAdv_eq_toAdv ι c cs t ht]
  rfl

/-! ## The number of MAC queries -/

/-- Every path of the tree has at most `m` MAC commands. -/
def MacBound (N q : ℕ) {α : Type} : CTree α → ℕ → Prop
  | .ret _, _ => True
  | .tick t, m => MacBound N q t m
  | .sample _ k, m => ∀ x, MacBound N q (k x) m
  | .get _ _ k, m => ∀ x, MacBound N q (k x) m
  | .set _ _ _ k, m => MacBound N q k m
  | .fail, _ => True
  | .query d r x k, m =>
    match parse N q d r x (fun y => MacBound N q (k y)) with
    | .pushE _ c => c m
    | .pushS _ c => c m
    | .pop c => ∀ a, c a m
    | .mac c => 0 < m ∧ ∀ s, c s (m - 1)
    | .verify c => ∀ b, c b m
    | .help c => ∀ b, c b m
    | .other => True

/-- A bound on the MAC commands holds at every larger number. -/
theorem MacBound.mono {α : Type} {t : CTree α} {m m' : ℕ} (h : MacBound N q t m)
    (hm : m ≤ m') : MacBound N q t m' := by
  induction t generalizing m m' with
  | ret => trivial
  | tick t ih => exact ih h hm
  | sample f k ih => exact fun x => ih x (h x) hm
  | get l f k ih => exact fun x => ih x (h x) hm
  | set l f v k ih => exact ih h hm
  | fail => trivial
  | query d r x k ih =>
    by_cases hs : ParseShape N q d r
    · cases hs with
      | pushE =>
        simp only [MacBound, parse_pushE] at h ⊢
        exact ih _ h hm
      | pushS =>
        simp only [MacBound, parse_pushS] at h ⊢
        exact ih _ h hm
      | pop =>
        simp only [MacBound, parse_pop] at h ⊢
        exact fun a => ih a (h a) hm
      | mac =>
        simp only [MacBound, parse_mac] at h ⊢
        have := h.1
        exact ⟨by omega, fun s => ih s (h.2 s) (by omega)⟩
      | verify =>
        simp only [MacBound, parse_verify] at h ⊢
        exact fun b => ih b (h b) hm
      | help =>
        simp only [MacBound, parse_help] at h ⊢
        exact fun b => ih b (h b) hm
    · simp only [MacBound, parse_other hs]

/-- The number of MAC commands is at most the cost of the tree. Library twin:
`CTree.cost_bind_le` (induction on the tree with the supremum over the answers). -/
theorem macBound_cost {α : Type} (t : CTree α) : MacBound N q t t.cost := by
  induction t with
  | ret => trivial
  | tick t ih =>
    simp only [MacBound, CTree.cost]
    exact ih.mono (by omega)
  | sample f k ih =>
    simp only [MacBound, CTree.cost]
    exact fun x => (ih x).mono
      (by have := Finset.le_sup (f := fun x => (k x).cost) (Finset.mem_univ x); omega)
  | get l f k ih =>
    simp only [MacBound, CTree.cost]
    exact fun x => (ih x).mono
      (by have := Finset.le_sup (f := fun x => (k x).cost) (Finset.mem_univ x); omega)
  | set l f v k ih =>
    simp only [MacBound, CTree.cost]
    exact ih.mono (by omega)
  | fail => trivial
  | query d r x k ih =>
    have hle : ∀ y, (k y).cost ≤ 1 + Finset.univ.sup fun y => (k y).cost := fun y => by
      have := Finset.le_sup (f := fun y => (k y).cost) (Finset.mem_univ y); omega
    by_cases hs : ParseShape N q d r
    · cases hs with
      | pushE =>
        simp only [MacBound, parse_pushE, CTree.cost]
        exact (ih _).mono (hle _)
      | pushS =>
        simp only [MacBound, parse_pushS, CTree.cost]
        exact (ih _).mono (hle _)
      | pop =>
        simp only [MacBound, parse_pop, CTree.cost]
        exact fun a => (ih a).mono (hle a)
      | mac =>
        simp only [MacBound, parse_mac, CTree.cost]
        refine ⟨by omega, fun s => (ih s).mono ?_⟩
        rw [Nat.add_sub_cancel_left]
        exact Finset.le_sup (f := fun y => (k y).cost) (Finset.mem_univ s)
      | verify =>
        simp only [MacBound, parse_verify, CTree.cost]
        exact fun b => (ih b).mono (hle b)
      | help =>
        simp only [MacBound, parse_help, CTree.cost]
        exact fun b => (ih b).mono (hle b)
    · simp only [MacBound, parse_other hs]

/-- The bound on the MAC commands passes along `LiftQ` from the second tree to the first, when
every answer of the first has a related answer of the second. Library twin:
`QueryFree.LiftQ.locsIn_of_right`. -/
theorem LiftQ.macBound_of_right {B : BRel} (hT : ∀ f (y : f.den), ∃ y', B f y y')
    (hE : ∀ f, f ≠ coeffTy N q → ∀ y y' : f.den, B f y y' → y = y') {α β : Type}
    {R : α → β → Prop} {t : CTree α} {m : CTree β} (h : LiftQ B R t m) (k : ℕ)
    (hm : MacBound N q m k) : MacBound N q t k := by
  have hrefl : ∀ f, f ≠ coeffTy N q → ∀ y : f.den, B f y y := fun f hf y => by
    obtain ⟨y', hy⟩ := hT f y
    obtain rfl := hE f hf y y' hy
    exact hy
  induction h generalizing k with
  | ret _ => trivial
  | tick _ ih =>
    simp only [MacBound] at hm ⊢
    exact ih _ hm
  | sample f _ ih =>
    simp only [MacBound] at hm ⊢
    exact fun x => ih x _ (hm x)
  | get l f _ ih =>
    simp only [MacBound] at hm ⊢
    exact fun x => ih x _ (hm x)
  | set l f v _ ih =>
    simp only [MacBound] at hm ⊢
    exact ih _ hm
  | fail => trivial
  | query d r _ _ ih =>
    by_cases hs : ParseShape N q d r
    · cases hs with
      | pushE =>
        simp only [MacBound, parse_pushE] at hm ⊢
        exact ih () () (hrefl FTy.unit (by simp) ()) _ hm
      | pushS =>
        simp only [MacBound, parse_pushS] at hm ⊢
        exact ih () () (hrefl FTy.unit (by simp) ()) _ hm
      | pop =>
        simp only [MacBound, parse_pop] at hm ⊢
        intro a
        obtain ⟨a', ha⟩ := hT (coeffTy N q) a
        exact ih a a' ha _ (hm a')
      | mac =>
        simp only [MacBound, parse_mac] at hm ⊢
        exact ⟨hm.1, fun s => ih s s (hrefl (scalTy q) (scalTy_ne_coeffTy N q) s) _ (hm.2 s)⟩
      | verify =>
        simp only [MacBound, parse_verify] at hm ⊢
        exact fun b => ih b b (hrefl FTy.bool (by simp) b) _ (hm b)
      | help =>
        simp only [MacBound, parse_help] at hm ⊢
        exact fun b => ih b b (hrefl FTy.bool (by simp) b) _ (hm b)
    · simp only [MacBound, parse_other hs]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- A tree with at most `m` MAC commands gives an adversary with at most `m` MAC queries, in
every state of the wire. Library twin: `OracleAdv.isQueryBound_mapQuery`. -/
theorem asm_isQueryBoundBy (ι : CGR.Exp ≃+* ZMod (q + 1)) (n : ℕ) {α : Type} (t : CTree α)
    (m : ℕ) (ht : MacBound N q t m) (s : ℕ) (w : Wire G (Rep G)) (h : Heap) :
    (asm (formalI N ι) ι n t s w h :
      OracleAdv (SymQ G n) (Ans G) (SymOut G n)).IsQueryBoundBy macCost m := by
  induction t generalizing m s w h with
  | ret a => simp only [asm, OracleAdv.IsQueryBoundBy]
  | tick t ih =>
    simp only [asm]
    apply ih
    simpa only [MacBound] using ht
  | sample f k ih =>
    simp only [asm, OracleAdv.IsQueryBoundBy]
    intro x
    apply ih
    exact ht x
  | get l f k ih =>
    simp only [asm]
    apply ih
    exact ht _
  | set l f v k ih =>
    simp only [asm]
    apply ih
    exact ht
  | fail => simp only [asm, OracleAdv.IsQueryBoundBy]
  | query d r x k ih =>
    by_cases hs : ParseShape N q d r
    · cases hs with
      | pushE =>
        simp only [MacBound, parse_pushE] at ht
        simp only [asm, parse_pushE]
        apply ih
        exact ht
      | pushS =>
        simp only [MacBound, parse_pushS] at ht
        simp only [asm, parse_pushS]
        apply ih
        exact ht
      | pop =>
        simp only [MacBound, parse_pop] at ht
        simp only [asm, parse_pop, formalI_popAns]
        by_cases hj : w.popped < s ∧ w.popped < N + 1
        · simp only [hj, and_self, ↓reduceDIte]
          apply ih
          exact ht _
        · simp only [hj, ↓reduceDIte, OracleAdv.IsQueryBoundBy]
      | mac =>
        simp only [MacBound, parse_mac] at ht
        simp only [asm, parse_mac, OracleAdv.IsQueryBoundBy, Wire.macQ, macCost]
        refine ⟨ht.1, fun a => ?_⟩
        apply ih
        exact ht.2 _
      | verify =>
        simp only [MacBound, parse_verify] at ht
        simp only [asm, parse_verify, OracleAdv.IsQueryBoundBy, Wire.verQ, macCost,
          Nat.sub_zero]
        refine ⟨Nat.zero_le _, fun a => ?_⟩
        apply ih
        exact ht _
      | help =>
        simp only [MacBound, parse_help] at ht
        simp only [asm, parse_help, OracleAdv.IsQueryBoundBy, Wire.helpQ, macCost,
          Nat.sub_zero]
        refine ⟨Nat.zero_le _, fun a => ?_⟩
        apply ih
        exact ht _
    · simp only [asm, parse_other hs, OracleAdv.IsQueryBoundBy]

omit [DecidableEq G] [DecidableEq CGR.Exp] in
/-- The algebraic adversary of a generic adversary makes at most as many MAC queries as the
tree on the group has MAC commands. -/
theorem algOfGeneric_isQueryBoundBy (ι : CGR.Exp ≃+* ZMod (q + 1)) (c : OpCost) (cs : ℕ)
    {τ : Ty} (t : GenTm N q τ) (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) (qm : ℕ)
    (hq : MacBound N q
      (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps (encG (G := G) N ι) (decG N ι) q) c cs))
      qm)
    (p : MacN.Par G n) (pk : G × G) :
    (algOfGeneric (n := n) ι c cs t p pk).IsQueryBoundBy macCost qm := by
  have hF := (adaptive_free (decG_encG (G := G) N ι) (pow_succ_eq_one ι) c cs t ht
    (fun _ => 1)).1
  have hB := LiftQ.macBound_of_right (N := N) (q := q) homRel_total
    (fun f hf y y' hy => (homRel_of_ne hf).1 hy) hF qm hq
  exact asm_isQueryBoundBy ι n _ qm hB _ _ _

end Adaptive

end CatCrypt.Crypto.KVAC.MacNHelpAGM

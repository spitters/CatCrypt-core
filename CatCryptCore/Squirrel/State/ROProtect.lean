/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.ROSecret
public import CatCryptCore.Squirrel.State.ROReplace
public import CatCryptCore.Squirrel.History

/-!
# Protected keys of the secret answers at the random oracle

In the symbolic run of `P.withRO d` (`SqProtoS.symStoreOf`), a secret answer is a symbolic name.
The table discipline of `SqProtoS.ROKeyOnly` lets a symbolic value be read only at the key of a
secret site, but a secret site may still read a clean value: the answer of a hash query of the
adversary at the same key. Below are the conditions under which that does not happen, and then
the symbolic table has the shape a protocol with a key schedule expects:

* every entry of a site whose key is not clean (`kc` false) has a symbolic key component;
* every entry with a symbolic value and a clean key has a protected key (`Prot`);
* every entry whose value is an answer of a hash query has a clean key.

The conditions are on the terms and on the history. Every site of the oracle has a label and a
key without site and a key without variable, or a key of key form (`STm.keyForm`): the first
component of a cell whose first component is secret, or a site with the label of a secret site
(`STm.keyChk`). A cell whose type is not clean is updated by a pair whose first component is a
secret site, and is read at a key only after an update. The keys of the secret sites without
site and variable are protected, and no hash query of the history has a protected input.

## Main results

* `STm.hashSubs`, `STm.secLab`, `STm.keyForm`, `STm.keyChk`, `STm.KeyVal` — the hash subterms, the
  labels of secret sites, the key forms, the key discipline and the key values of a term.
* `SqProtoS.ProtE`, `SqProtoS.ProtTbl` — the invariant of an entry and of a symbolic table.
* `SqProtoS.roize_prot` — the symbolic thread of a typed term keeps the invariant, and the value
  of a secret site is a symbolic name.
* `SqProtoS.thread_prot` — the same for a typed instance, with the updates of the cells whose
  type is not clean.
* `SqProtoS.protSt_symStoreOf` — **the invariant of the symbolic store** along every reachable
  history without a hash query at a protected key.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

namespace STm

variable {N : NameSig} {F : FunSig N} {V : Type} {A : ActSig} {q : ℕ}

/-- The hash subterms of a term: the symbol, the message and the key of each. -/
def hashSubs : STm N F V → List (F.Hs × STm N F V × STm N F V)
  | .fn _ t => t.hashSubs
  | .hash h t k => (h, t, k) :: (t.hashSubs ++ k.hashSubs)
  | .pair t u => t.hashSubs ++ u.hashSubs
  | .fst t => t.hashSubs
  | .snd t => t.hashSubs
  | .ite c t e => c.hashSubs ++ t.hashSubs ++ e.hashSubs
  | .eq t u => t.hashSubs ++ u.hashSubs
  | _ => []

/-- Whether the message of a hash of `h` refines a label shape of the secret sites of `h`. -/
def secLab (labs : F.Hs → List LabShape) (h : F.Hs) (t : STm N F V) : Bool :=
  (labs h).any fun L => t.labShape.refines L

/-- **The key forms** of the sites with a symbolic key component: the first component of a
variable of type `pr sec σ`, or a site of the oracle with the label of a secret site. -/
def keyForm (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (Γ : V → SecTy) :
    STm N F V → Bool
  | .fst (.var r) => match Γ r with
    | .pr .sec _ => true
    | _ => false
  | .hash h t _ => d.isRO h && secLab labs h t
  | _ => false

/-- **The key discipline.** Every site of the oracle in a term has a label and a key without
site and a key without variable, or a key of key form. -/
def keyChk (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (Γ : V → SecTy) (t : STm N F V) :
    Bool :=
  t.hashSubs.all fun e => !d.isRO e.1 ||
    (e.2.1.siteFree d && e.2.2.siteFree d && e.2.2.noVar) || keyForm d labs Γ e.2.2

/-- **The key values** of a term: at a site of the oracle with the label of a secret site, a
symbolic name; at a pair, a pair whose first component is a key value of the first term. -/
def KeyVal (d : ROSpot N F A q) (labs : F.Hs → List LabShape) :
    STm N F V → SymMsg N F.D → Prop
  | .hash h t _, v => d.isRO h = true → secLab labs h t = true → ∃ s y, v = .name s (.inr y)
  | .pair t _, v => ∃ v₁ v₂, v = .pair v₁ v₂ ∧ KeyVal d labs t v₁
  | _, _ => True

/-- A site of a term without site and variable is no site. -/
theorem secTy_clean_of_free (d : ROSpot N F A q) (b : A.Act ⊕ Unit)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (t : STm N F V) (hs : t.siteFree d = true) (hv : t.noVar = true) :
    ∀ j, t.secTy d b sec kc labs Γ j = some (.clean, j) := by
  induction t with
  | fn f t ih =>
    intro j
    simp only [siteFree] at hs
    simp only [noVar] at hv
    simp [secTy, ih hs hv]
  | hash h t k iht ihk =>
    intro j
    simp only [siteFree, Bool.and_eq_true, Bool.not_eq_true'] at hs
    simp only [noVar, Bool.and_eq_true] at hv
    simp [secTy, iht hs.1.2 hv.1, ihk hs.2 hv.2, hs.1.1]
  | pair t u iht ihu =>
    intro j
    simp only [siteFree, Bool.and_eq_true] at hs
    simp only [noVar, Bool.and_eq_true] at hv
    simp [secTy, iht hs.1 hv.1, ihu hs.2 hv.2, SecTy.mkPr]
  | fst t ih =>
    intro j
    simp only [siteFree] at hs
    simp only [noVar] at hv
    simp [secTy, ih hs hv, SecTy.fstTy]
  | snd t ih =>
    intro j
    simp only [siteFree] at hs
    simp only [noVar] at hv
    simp [secTy, ih hs hv, SecTy.sndTy]
  | ite c t e ihc iht ihe =>
    intro j
    simp only [siteFree, Bool.and_eq_true] at hs
    simp only [noVar, Bool.and_eq_true] at hv
    simp [secTy, ihc hs.1.1 hv.1.1, iht hs.1.2 hv.1.2, ihe hs.2 hv.2, SecTy.join]
  | eq t u iht ihu =>
    intro j
    simp only [siteFree, Bool.and_eq_true] at hs
    simp only [noVar, Bool.and_eq_true] at hv
    simp [secTy, iht hs.1 hv.1, ihu hs.2 hv.2]
  | var x => simp [noVar] at hv
  | _ => intro j; rfl

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

local notation "σS" => SqSigMap.symb F

section Inv

variable (d : ROSpot N F A q) (kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (ν₀ : NameVal N)

/-- **The invariant of an entry** of the symbolic table, at the keys `AK` of the hash queries and
the protected keys `Prot`: a clean value at the key of a secret site is at a key of a hash query;
the value of a site whose key is not clean has a symbolic key component; a symbolic value at a
clean key is at a protected key; an answer of a hash query is at a clean key. -/
structure ProtE (AK Prot : SymMsg N F.D → Prop) (e : SymMsg N F.D × SymMsg N F.D) : Prop where
  /-- A clean value at the key of a secret site is at a key of a hash query. -/
  adv : SymMsg.clean e.2 = true → ∀ h, d.isRO h = true → ∀ lab k,
    e.1 = .pair (SymMsg.lift ((d.tag h).eval ν₀ .empty Empty.elim)) (.pair lab k) →
    (∃ L ∈ labs h, LabShape.fits L lab) → AK e.1
  /-- The value of a site whose key is not clean has a symbolic key component. -/
  nkc : ∀ (b : A.Act) (j : Fin d.nsite) (v : N.symb.Val (d.ans (.inl b) j)),
    e.2 = .name (d.ans (.inl b) j) v → kc (.inl b) j = false →
    ∃ tg lab s y, e.1 = .pair tg (.pair lab (.name s (.inr y)))
  /-- A symbolic value at a clean key is at a protected key. -/
  prot : SymMsg.clean e.2 = false → SymMsg.clean e.1 = true → Prot e.1
  /-- An answer of a hash query is at a clean key. -/
  qry : ∀ (j : Fin d.nsite) (v : N.symb.Val (d.ans (.inr ()) j)),
    e.2 = .name (d.ans (.inr ()) j) v → SymMsg.clean e.1 = true

/-- The invariant of a symbolic table: the invariant of each entry. -/
def ProtTbl (AK Prot : SymMsg N F.D → Prop) (l : List (SymMsg N F.D × SymMsg N F.D)) : Prop :=
  ∀ e ∈ l, ProtE d kc labs ν₀ AK Prot e

theorem protTbl_append {AK Prot : SymMsg N F.D → Prop} {l l' : List (SymMsg N F.D × SymMsg N F.D)}
    (h : ProtTbl d kc labs ν₀ AK Prot l) (h' : ProtTbl d kc labs ν₀ AK Prot l') :
    ProtTbl d kc labs ν₀ AK Prot (l ++ l') := fun e he => by
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact h' e he

end Inv

section Thread

variable (d : ROSpot N F A q) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (Γ : CRef C → SecTy)

/-- **The hypotheses on the sites of a term** at the symbolic store `ρ'` and the input `inp`:
the key discipline, the cells read at keys of key form hold a symbolic first component, and the
keys of the secret sites without site and variable are protected. -/
structure KeyHyps (ν₀ : NameVal N) (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (Prot : SymMsg N F.D → Prop) (t : STm N F (CRef C)) : Prop where
  /-- The key discipline. -/
  chk : ∀ e ∈ t.hashSubs, d.isRO e.1 = true →
    (e.2.1.siteFree d = true ∧ e.2.2.siteFree d = true ∧ e.2.2.noVar = true) ∨
      STm.keyForm d labs Γ e.2.2 = true
  /-- The cells read at keys of key form. -/
  cell : ∀ e ∈ t.hashSubs, d.isRO e.1 = true → ∀ r, e.2.2 = .fst (.var r) → Γ r ≠ .clean →
    ∃ s y z, ρ' (CellSig.embRef r) = .pair (.name s (.inr y)) z
  /-- The protected keys. -/
  prot : ∀ e ∈ t.hashSubs, d.isRO e.1 = true → STm.secLab labs e.1 e.2.1 = true →
    e.2.1.siteFree d = true → e.2.2.siteFree d = true → e.2.2.noVar = true →
    Prot (.pair (SymMsg.lift ((d.tag e.1).eval ν₀ .empty Empty.elim))
      (.pair (((liftC e.2.1).mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')
        (((liftC e.2.2).mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')))

variable {d sec labs Γ} in
/-- The hypotheses hold at the subterms whose hash subterms are among those of the term. -/
theorem KeyHyps.mono {ν₀ : NameVal N} {inp : SqMsg F} {ρ' : CRef C.withTbl → SymMsg N F.D}
    {Prot : SymMsg N F.D → Prop} {t u : STm N F (CRef C)}
    (h : KeyHyps d sec labs Γ ν₀ inp ρ' Prot t) (hs : ∀ e ∈ u.hashSubs, e ∈ t.hashSubs) :
    KeyHyps d sec labs Γ ν₀ inp ρ' Prot u :=
  ⟨fun e he => h.chk e (hs e he), fun e he => h.cell e (hs e he), fun e he => h.prot e (hs e he)⟩

/-- The key discipline as a Boolean check. -/
theorem keyChk_spec {t : STm N F (CRef C)} (h : t.keyChk d labs Γ = true) :
    ∀ e ∈ t.hashSubs, d.isRO e.1 = true →
      (e.2.1.siteFree d = true ∧ e.2.2.siteFree d = true ∧ e.2.2.noVar = true) ∨
        STm.keyForm d labs Γ e.2.2 = true := by
  intro e he hro
  have := List.all_eq_true.mp h e he
  simp only [hro, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with ⟨⟨h1, h2⟩, h3⟩ | h4
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr h4


/-- **A key of key form is a symbolic name.** -/
theorem keyComp_sym (ν₀ : NameVal N) (a : A.Act) (i : A.Ix a) (inp : SqMsg F)
    (ρ' : CRef C.withTbl → SymMsg N F.D) (k : STm N F (CRef C))
    (st : ℕ × STm N F (CRef C.withTbl)) (hk : STm.keyForm d labs Γ k = true)
    (hkv : STm.KeyVal d labs k ((((liftC k).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.mapSig
      σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ'))
    (hc : ∀ r, k = .fst (.var r) → Γ r ≠ .clean →
      ∃ s y z, ρ' (CellSig.embRef r) = .pair (.name s (.inr y)) z) :
    ∃ s y, (((liftC k).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.mapSig σS).eval
      (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' = .name s (.inr y) := by
  cases k with
  | fst k₀ =>
    cases k₀ with
    | var r =>
      have hΓr : Γ r ≠ .clean := by
        intro he
        simp [STm.keyForm, he] at hk
      obtain ⟨s, y, z, hz⟩ := hc r rfl hΓr
      exact ⟨s, y, by simp [liftC, STm.bind, STm.roize, STm.mapSig, STm.eval, hz, Msg.fst]⟩
    | _ => simp [STm.keyForm] at hk
  | hash h t k' =>
    simp only [STm.keyForm, Bool.and_eq_true] at hk
    exact hkv hk.1 hk.2
  | _ => simp [STm.keyForm] at hk

open Classical in
/-- **The protected symbolic thread of a typed term.** Under the hypotheses on its sites, the
thread of a typed term of the instance `(a, i)` keeps the invariant `ProtTbl` of the symbolic
table, besides what `roize_symb` gives, and its value is a key value: the value of a site with
the label of a secret site is a symbolic name. -/
theorem roize_prot (htag : d.TagConst) (ν₀ : NameVal N) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (AK Prot : SymMsg N F.D → Prop)
    (hAK : ∀ K, AK K → SymMsg.clean K = true ∧ ¬ Prot K) (t : STm N F (CRef C)) :
    ∀ (st : ℕ × STm N F (CRef C.withTbl)) (τ : SecTy) (j' : ℕ)
      (l : List (SymMsg N F.D × SymMsg N F.D)),
      KeyHyps d sec labs Γ ν₀ inp ρ' Prot t →
      (∀ b j y, t.occurs (d.ans b j) y = false) →
      t.secTy d (.inl a) sec kc labs Γ st.1 = some (τ, j') →
      (st.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
        tblMsg l → SymTblInv d labs ν₀ l → ProtTbl d kc labs ν₀ AK Prot l →
      ((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.1 = j' ∧
      (∃ Δ, (((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' = tblMsg (Δ ++ l) ∧
        SymTblInv d labs ν₀ (Δ ++ l) ∧ ProtTbl d kc labs ν₀ AK Prot (Δ ++ l) ∧
        Δ.length + st.1 ≤ j') ∧
      τ.sem ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') ∧
      STm.KeyVal d labs t ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') := by
  set ν' := NameVal.symb (secSym d sec) ν₀ with hν'
  induction t with
  | name s y =>
    intro st τ j' l _ h0 hty hT hinv hpr
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    have hs : secSym d sec s = false := secSym_of_ansFree_occ d sec _ h0 s y (by simp [STm.occurs])
    refine ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simpa using hpr, by simp⟩, ?_, trivial⟩
    simp [liftC, STm.bind, STm.roize, STm.mapSig, STm.eval, SqSigMap.symb, hν', NameVal.symb, hs,
      SecTy.sem, SymMsg.clean]
  | cst c =>
    intro st τ j' l _ h0 hty hT hinv hpr
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simpa using hpr, by simp⟩, rfl, trivial⟩
  | bool b =>
    intro st τ j' l _ h0 hty hT hinv hpr
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simpa using hpr, by simp⟩, rfl, trivial⟩
  | input =>
    intro st τ j' l _ h0 hty hT hinv hpr
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simpa using hpr, by simp⟩, SymMsg.clean_lift inp, trivial⟩
  | var r =>
    intro st τ j' l _ h0 hty hT hinv hpr
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simpa using hpr, by simp⟩, hΓ r, trivial⟩
  | fn f t ih =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty
    simp only at hr
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, -, -⟩ := ih st τ₀ j₀ l (hKH.mono fun e he => he)
      (fun b j y => by simpa [STm.occurs] using h0 b j y) ht hT hinv hpr
    refine ⟨h1, h2, ?_, trivial⟩
    simp [liftC_fn, STm.roize, STm.mapSig, STm.eval, SecTy.sem]
  | hash h t k iht ihk =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    have h0t : ∀ b j y, t.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1
    have h0k : ∀ b j y, k.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2
    have hKt : KeyHyps d sec labs Γ ν₀ inp ρ' Prot t := hKH.mono fun e he =>
      List.mem_cons_of_mem _ (List.mem_append_left _ he)
    have hKk : KeyHyps d sec labs Γ ν₀ inp ρ' Prot k := hKH.mono fun e he =>
      List.mem_cons_of_mem _ (List.mem_append_right _ he)
    have hmem : (h, t, k) ∈ (STm.hash h t k).hashSubs := List.mem_cons_self ..
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hk, hr⟩ := hty
    obtain ⟨c1, ⟨Δ₁, e1, i1, p1, n1⟩, s1, -⟩ := iht st τ₁ j₁ l hKt h0t ht hT hinv hpr
    obtain ⟨c2, ⟨Δ₂, e2, i2, p2, n2⟩, s2, kv2⟩ := ihk _ τ₂ j₂ _ hKk h0k
      (by simpa [c1] using hk) e1 i1 p1
    have hkcs : d.isRO h = true → STm.keyForm d labs Γ k = true → ∃ s y,
        (((liftC k).roize d (d.siteAns (.inl ⟨a, i⟩))
          ((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2).1.mapSig σS).eval ν'
          (SymMsg.lift inp) ρ' = .name s (.inr y) := fun hro hkf =>
      keyComp_sym d sec labs Γ ν₀ a i inp ρ' k _ hkf kv2 fun r hr hΓr =>
        hKH.cell _ hmem hro r hr hΓr
    simp only at hr c1 c2 n1 n2
    by_cases hro : d.isRO h = true
    · simp only [hro, ite_true] at hr
      by_cases hj : j₂ < d.nsite
      · simp only [hj, dite_true] at hr
        have key : ∀ {c : Prop} [Decidable c] {x y : SecTy × ℕ},
            (if c then some x else none) = some y → c ∧ x = y := by
          intro c _ x y h
          split at h
          · exact ⟨‹_›, Option.some.inj h⟩
          · cases h
        obtain ⟨⟨hτ₁, hτ₂, hkc, hlab⟩, hxy⟩ := key hr
        obtain ⟨hτ, rfl⟩ := Prod.mk.inj hxy
        subst hτ hτ₁
        have hchk := hKH.chk _ hmem hro
        rw [liftC_hash, STm.roize_hash_ro d _ h (liftC t) (liftC k) st hro]
        simp only [STm.mapSig_tblVal, STm.mapSig_tblUpsert]
        generalize hrt : (liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st = rt at *
        generalize hrk : (liftC k).roize d (d.siteAns (.inl ⟨a, i⟩)) rt.2 = rk at *
        subst c1 c2
        generalize ht' : (rt.1.mapSig σS).eval ν' (SymMsg.lift inp) ρ' = t' at *
        generalize hk' : (rk.1.mapSig σS).eval ν' (SymMsg.lift inp) ρ' = k' at *
        set tagv := (d.tag h).eval ν₀ .empty Empty.elim with htagv
        set K'' : SymMsg N F.D := .pair (SymMsg.lift tagv) (.pair t' k') with hK''
        set l₂ := Δ₂ ++ (Δ₁ ++ l) with hl₂
        have hK : ((STm.roKey d h rt.1 rk.1).mapSig σS).eval ν' (SymMsg.lift inp) ρ' = K'' := by
          simp only [STm.roKey, STm.mapSig, STm.eval, hK'', ← ht', ← hk']
          rw [eval_tag_symb d sec htag ν₀ h inp ρ']
        have hfitt : LabShape.fits t.labShape t' := by
          have := STm.fits_labShape_roize d (d.siteAns (.inl ⟨a, i⟩)) ν' (SymMsg.lift inp) ρ'
            (liftC t) st
          rwa [labShape_liftC, hrt, ht'] at this
        have hkshape : SymMsg.clean k' = true ∨ ∃ s y, k' = .name s (.inr y) := by
          cases τ₂ with
          | clean => exact Or.inl s2
          | sec => exact s2
          | pr _ _ => simp [SecTy.le] at hτ₂
        have hsl : STm.secLab labs h t = true → sec (.inl a) ⟨rk.2.1, hj⟩ = true := by
          intro hl
          by_contra hs
          simp only [Bool.not_eq_true] at hs
          simp only [hs, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hlab
          obtain ⟨L, hL, hr'⟩ := List.any_eq_true.mp hl
          exact LabShape.not_fits_of_apart _ _ (hlab L hL) _ hfitt
            (LabShape.fits_of_refines _ _ hr' _ hfitt)
        have hls : sec (.inl a) ⟨rk.2.1, hj⟩ = true → STm.secLab labs h t = true := by
          intro hs
          simp only [hs, ↓reduceIte] at hlab
          exact hlab
        have hkc' : kc (.inl a) ⟨rk.2.1, hj⟩ = false → ∃ s y, k' = .name s (.inr y) := by
          intro hkf
          rw [hkf] at hkc
          rcases hchk with ⟨-, hks, hkv⟩ | hkfm
          · exfalso
            have hc := STm.secTy_clean_of_free d (.inl a) sec kc labs Γ k hks hkv rt.2.1
            rw [hc] at hk
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hk)
            simp at hkc
          · exact hkcs hro hkfm
        have hprot : kc (.inl a) ⟨rk.2.1, hj⟩ = true → sec (.inl a) ⟨rk.2.1, hj⟩ = true →
            Prot K'' := by
          intro hkt hs
          rcases hchk with ⟨hts, hks, hkv⟩ | hkfm
          · have hrt' : rt = (liftC t, st) := by
              rw [← hrt]
              exact STm.roize_of_siteFree d _ _ (by rw [siteFree_liftC]; exact hts) st
            have hrk' : rk = (liftC k, rt.2) := by
              rw [← hrk]
              exact STm.roize_of_siteFree d _ _ (by rw [siteFree_liftC]; exact hks) _
            have hp := hKH.prot _ hmem hro (hls hs) hts hks hkv
            subst hrt'
            subst hrk'
            rw [hK'', ← ht', ← hk']
            exact hp
          · exfalso
            rw [hkt] at hkc
            have hτc : τ₂ = .clean := by simpa using hkc.symm
            subst hτc
            obtain ⟨s, y, hsy⟩ := hkcs hro hkfm
            have hcl : SymMsg.clean k' = true := s2
            rw [hsy] at hcl
            simp [SymMsg.clean] at hcl
        have hupd := STm.eval_tblUpsert_take ν' (SymMsg.lift inp) ρ' d.cap (rk.2.2.mapSig σS)
          ((STm.roKey d h rt.1 rk.1).mapSig σS)
          ((d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) rk.2.1).mapSig σS) l₂ e2
        rw [hK] at hupd
        refine ⟨rfl, ?_⟩
        have hval : ∀ e ∈ l₂, e.1 = K'' →
            (if sec (.inl a) ⟨rk.2.1, hj⟩ then SecTy.sec else SecTy.clean).sem e.2 := by
          intro e he hek
          obtain ⟨-, hv2⟩ := i2 e he
          by_cases hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true
          · simp only [hs, ↓reduceIte]
            rcases hv2 with hc | ⟨hs', -⟩
            · exact Or.inl hc
            · exact Or.inr hs'
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            rcases hv2 with hc | ⟨-, h'', hro'', lab, kk, hkey, L, hL, hfit⟩
            · exact hc
            · exfalso
              rw [hek, hK''] at hkey
              obtain ⟨htg, hrest⟩ := Msg.pair.inj hkey
              obtain ⟨hlab', -⟩ := Msg.pair.inj hrest
              have hh : h = h'' := d.tag_inj h h'' hro hro'' ν₀ (SymMsg.lift_injective htg)
              subst hh hlab'
              simp only [hs, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hlab
              exact LabShape.not_fits_of_apart _ _ (hlab L hL) _ hfitt hfit
        have hsymf : ∀ e ∈ l₂, e.1 = K'' → STm.secLab labs h t = true →
            ∃ s y, e.2 = .name s (.inr y) := by
          intro e he hek hl
          have hs := hsl hl
          obtain ⟨-, hv2⟩ := i2 e he
          rcases hv2 with hc | ⟨hsy, -⟩
          · exfalso
            obtain ⟨L, hL, hr'⟩ := List.any_eq_true.mp hl
            have hadv := (p2 e he).adv hc h hro t' k' (by rw [hek])
              ⟨L, hL, LabShape.fits_of_refines _ _ hr' _ hfitt⟩
            obtain ⟨hcl, hnp⟩ := hAK _ hadv
            rw [hek] at hcl hnp
            cases hkc2 : kc (.inl a) ⟨rk.2.1, hj⟩
            · obtain ⟨s, y, hsy⟩ := hkc' hkc2
              simp [hK'', hsy, SymMsg.clean] at hcl
            · exact hnp (hprot hkc2 hs)
          · exact hsy
        by_cases hf : ∃ e ∈ l₂.take d.cap, e.1 = K''
        · simp only [hf, ↓reduceIte] at hupd
          rw [STm.eval_tblVal_take (F := F.symb) ν' (SymMsg.lift inp) ρ' _ (d.cap + 1) _ l₂ hupd,
            hK]
          obtain ⟨e, he, hek⟩ := hf
          obtain ⟨e', he'⟩ : ∃ e', (l₂.take (d.cap + 1)).find?
              (fun e => decide (e.1 = K'')) = some e' :=
            Option.isSome_iff_exists.mp (List.find?_isSome.mpr
              ⟨e, List.take_subset_take_left _ (Nat.le_succ _) he, by simp [hek]⟩)
          have he'm : e' ∈ l₂ := List.mem_of_mem_take (List.mem_of_find?_eq_some he')
          have he'k : e'.1 = K'' := by simpa using List.find?_some he'
          refine ⟨⟨Δ₂ ++ Δ₁, by rw [hupd, hl₂, List.append_assoc],
            by simpa [List.append_assoc] using i2, by simpa [List.append_assoc] using p2,
            by simp only [List.length_append]; omega⟩, ?_, ?_⟩
          · rw [he']
            exact hval e' he'm he'k
          · rw [he']
            intro _ hl
            exact hsymf e' he'm he'k hl
        · simp only [hf, ↓reduceIte] at hupd
          have hv := eval_siteAns_symb d sec ν₀ (.inl ⟨a, i⟩) rk.2.1 hj (W := CRef C.withTbl)
            (SymMsg.lift inp) ρ'
          generalize hv' : ((d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) rk.2.1).mapSig
            σS).eval ν' (SymMsg.lift inp) ρ' = v' at hv hupd
          have hvsem : (if sec (.inl a) ⟨rk.2.1, hj⟩ then SecTy.sec else SecTy.clean).sem v' := by
            rw [hv]
            by_cases hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true
            · simp only [hs, ↓reduceIte, ActSig.instAct]
              exact Or.inr ⟨_, _, rfl⟩
            · simp [hs, ActSig.instAct, SecTy.sem, SymMsg.clean]
          have hvc : SymMsg.clean v' = true → sec (.inl a) ⟨rk.2.1, hj⟩ = false := by
            intro hc
            by_contra hs
            simp only [Bool.not_eq_false] at hs
            rw [hv] at hc
            simp [hs, ActSig.instAct, SymMsg.clean] at hc
          have hvs : sec (.inl a) ⟨rk.2.1, hj⟩ = true → ∃ s y, v' = .name s (.inr y) := by
            intro hs
            rw [hv]
            simp only [hs, ↓reduceIte, ActSig.instAct]
            exact ⟨_, _, rfl⟩
          have hpe : ProtE d kc labs ν₀ AK Prot (K'', v') := by
            refine ⟨fun hc h₀ hro₀ lab k₀ hkey ⟨L, hL, hfit⟩ => ?_, fun b j v hbv hkf => ?_,
              fun hnc hcl => ?_, fun j₀ v₀ hjv => ?_⟩
            · exfalso
              have hs := hvc hc
              simp only at hkey
              rw [hK''] at hkey
              obtain ⟨htg, hrest⟩ := Msg.pair.inj hkey
              obtain ⟨hlab', -⟩ := Msg.pair.inj hrest
              have hh : h = h₀ := d.tag_inj h h₀ hro hro₀ ν₀ (SymMsg.lift_injective htg)
              subst hh hlab'
              simp only [hs, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hlab
              exact LabShape.not_fits_of_apart _ _ (hlab L hL) _ hfitt hfit
            · simp only at hbv
              rw [hv] at hbv
              have hsym := (Msg.name.inj hbv).1
              obtain ⟨hab, hjj⟩ := Prod.mk.inj (d.ans_inj (a₁ := (.inl a, ⟨rk.2.1, hj⟩))
                (a₂ := (.inl b, j)) hsym)
              cases Sum.inl.inj hab
              subst hjj
              obtain ⟨s, y, hsy⟩ := hkc' hkf
              exact ⟨SymMsg.lift tagv, t', s, y, by rw [hK'', hsy]⟩
            · simp only at hnc hcl ⊢
              have hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true := by
                by_contra hs
                simp only [Bool.not_eq_true] at hs
                rw [hv] at hnc
                simp [hs, ActSig.instAct, SymMsg.clean] at hnc
              cases hkc2 : kc (.inl a) ⟨rk.2.1, hj⟩
              · exfalso
                obtain ⟨s, y, hsy⟩ := hkc' hkc2
                simp [hK'', hsy, SymMsg.clean] at hcl
              · exact hprot hkc2 hs
            · exfalso
              simp only at hjv
              rw [hv] at hjv
              exact Sum.inl_ne_inr (Prod.mk.inj (d.ans_inj (a₁ := (.inl a, ⟨rk.2.1, hj⟩))
                (a₂ := (.inr (), j₀)) (Msg.name.inj hjv).1)).1
          refine ⟨⟨(K'', v') :: (Δ₂ ++ Δ₁), by rw [hupd, hl₂]; simp, ?_, ?_,
            by simp only [List.length_cons, List.length_append]; omega⟩, ?_, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · refine ⟨?_, ?_⟩
              · rcases hkshape with hc | ⟨s', y', hsy⟩
                · have s1' : SymMsg.clean t' = true := s1
                  exact Or.inl (by simp [hK'', SymMsg.clean, s1', hc])
                · exact Or.inr ⟨_, t', s', y', by rw [hK'', hsy], SymMsg.clean_lift _, s1⟩
              · by_cases hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true
                · refine Or.inr ⟨⟨d.ans (.inl a) ⟨rk.2.1, hj⟩, d.ix ⟨rk.2.1, hj⟩ (.inl ⟨a, i⟩),
                    by rw [hv]; simp [hs, ActSig.instAct]⟩, h, hro, t', k', rfl, ?_⟩
                  have hl := hls hs
                  obtain ⟨L, hL, hr⟩ := List.any_eq_true.mp hl
                  exact ⟨L, hL, LabShape.fits_of_refines _ _ hr _ hfitt⟩
                · simp only [hs, Bool.false_eq_true, ↓reduceIte, SecTy.sem] at hvsem
                  exact Or.inl hvsem
            · exact i2 e (by rw [hl₂, ← List.append_assoc]; exact he)
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hpe
            · exact p2 e (by rw [hl₂, ← List.append_assoc]; exact he)
          · rw [STm.eval_tblVal_take (F := F.symb) ν' (SymMsg.lift inp) ρ' _ (d.cap + 1) _
              ((K'', v') :: l₂) hupd, hK]
            simp only [List.take_succ_cons, List.find?_cons, decide_true, Option.map_some,
              Option.getD_some]
            exact hvsem
          · rw [STm.eval_tblVal_take (F := F.symb) ν' (SymMsg.lift inp) ρ' _ (d.cap + 1) _
              ((K'', v') :: l₂) hupd, hK]
            simp only [List.take_succ_cons, List.find?_cons, decide_true, Option.map_some,
              Option.getD_some]
            intro _ hl
            exact hvs (hsl hl)
      · simp [hj] at hr
    · simp only [hro, Bool.false_eq_true, ite_false] at hr
      split_ifs at hr with hcl
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨by simpa [liftC_hash, STm.roize, hro] using c2,
        ⟨Δ₂ ++ Δ₁, by simpa [liftC_hash, STm.roize, hro] using e2, by simpa using i2,
          by simpa using p2, by simp; omega⟩, ?_, fun hro' => absurd hro' hro⟩
      simp [liftC_hash, STm.roize, hro, STm.mapSig, STm.eval, SecTy.sem, SqSigMap.symb]
  | pair t u iht ihu =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    simp only [STm.secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hu, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, ⟨Δ₁, e1, i1, p1, n1⟩, s1, kv1⟩ := iht st τ₁ j₁ l
      (hKH.mono fun e he => List.mem_append_left _ he) (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1)
      ht hT hinv hpr
    obtain ⟨c2, ⟨Δ₂, e2, i2, p2, n2⟩, s2, -⟩ := ihu _ τ₂ j₂ _
      (hKH.mono fun e he => List.mem_append_right _ he) (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2)
      (by simpa [c1] using hu) e1 i1 p1
    refine ⟨by simpa [liftC_pair, STm.roize] using c2,
      ⟨Δ₂ ++ Δ₁, by simpa [liftC_pair, STm.roize] using e2, by simpa using i2,
        by simpa using p2, by simp at n1 n2 ⊢; omega⟩, ?_, ?_⟩
    · simp only [liftC_pair, STm.roize, STm.mapSig, STm.eval]
      exact SecTy.sem_mkPr τ₁ τ₂ s1 s2
    · simp only [liftC_pair, STm.roize, STm.mapSig, STm.eval]
      exact ⟨_, _, rfl, kv1⟩
  | fst t ih =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    simp only [STm.secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, h3, -⟩ := ih st τ₀ j₀ l (hKH.mono fun e he => he)
      (fun b j y => by simpa [STm.occurs] using h0 b j y) ht hT hinv hpr
    refine ⟨h1, h2, ?_, trivial⟩
    simp only [liftC_fst, STm.roize, STm.mapSig, STm.eval]
    exact SecTy.sem_fstTy τ₀ h3
  | snd t ih =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    simp only [STm.secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, h3, -⟩ := ih st τ₀ j₀ l (hKH.mono fun e he => he)
      (fun b j y => by simpa [STm.occurs] using h0 b j y) ht hT hinv hpr
    refine ⟨h1, h2, ?_, trivial⟩
    simp only [liftC_snd, STm.roize, STm.mapSig, STm.eval]
    exact SecTy.sem_sndTy τ₀ h3
  | ite c t e ihc iht ihe =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    have h0' := fun b j y => h0 b j y
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0'
    simp only [STm.secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, hc, ⟨τ₂, j₂⟩, ht, ⟨τ₃, j₃⟩, he, τ₀, hj, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, ⟨Δ₁, e1, i1, p1, n1⟩, -⟩ := ihc st τ₁ j₁ l
      (hKH.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
      (fun b j y => (h0' b j y).1.1) hc hT hinv hpr
    obtain ⟨c2, ⟨Δ₂, e2, i2, p2, n2⟩, s2, -⟩ := iht _ τ₂ j₂ _
      (hKH.mono fun x hx => List.mem_append_left _ (List.mem_append_right _ hx))
      (fun b j y => (h0' b j y).1.2) (by simpa [c1] using ht) e1 i1 p1
    obtain ⟨c3, ⟨Δ₃, e3, i3, p3, n3⟩, s3, -⟩ := ihe _ τ₃ j₃ _
      (hKH.mono fun x hx => List.mem_append_right _ hx)
      (fun b j y => (h0' b j y).2) (by simpa [c2] using he) e2 i2 p2
    refine ⟨by simpa [liftC_ite, STm.roize] using c3,
      ⟨Δ₃ ++ Δ₂ ++ Δ₁, by simpa [liftC_ite, STm.roize] using e3, by simpa using i3,
        by simpa using p3, by simp at n1 n2 n3 ⊢; omega⟩, ?_, trivial⟩
    simp only [liftC_ite, STm.roize, STm.mapSig, STm.eval]
    have hj' := SecTy.sem_join (N := N) (D := F.D) τ₂ τ₃ τ₀ hj
    split
    · exact (hj' _).1 s2
    · exact (hj' _).2 s3
  | eq t u iht ihu =>
    intro st τ j' l hKH h0 hty hT hinv hpr
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hu, hr⟩ := hty
    simp only at hr
    split_ifs at hr with hcl
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, ⟨Δ₁, e1, i1, p1, n1⟩, -⟩ := iht st τ₁ j₁ l
      (hKH.mono fun e he => List.mem_append_left _ he) (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1)
      ht hT hinv hpr
    obtain ⟨c2, ⟨Δ₂, e2, i2, p2, n2⟩, -⟩ := ihu _ τ₂ j₂ _
      (hKH.mono fun e he => List.mem_append_right _ he) (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2)
      (by simpa [c1] using hu) e1 i1 p1
    refine ⟨by simpa [liftC_eq, STm.roize] using c2,
      ⟨Δ₂ ++ Δ₁, by simpa [liftC_eq, STm.roize] using e2, by simpa using i2,
        by simpa using p2, by simp at n1 n2 ⊢; omega⟩, ?_, trivial⟩
    simp [liftC_eq, STm.roize, STm.mapSig, STm.eval, SecTy.sem, SymMsg.clean]

/-- **The protected symbolic thread of the typed updates**: besides `roUpds_symb`, the table keeps
`ProtTbl`, and a cell whose type is not clean, updated by a pair whose first component is a site
with the label of a secret site, receives a pair whose first component is a symbolic name. -/
theorem roUpds_prot (P : SqProtoS N F A C) (htag : d.TagConst) (ν₀ : NameVal N) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (AK Prot : SymMsg N F.D → Prop)
    (hAK : ∀ K, AK K → SymMsg.clean K = true ∧ ¬ Prot K)
    (hans : ∀ r u, P.upd a i r = some u → ∀ b j y, u.occurs (d.ans b j) y = false)
    (hKu : ∀ r u, P.upd a i r = some u → KeyHyps d sec labs Γ ν₀ inp ρ' Prot u)
    (hCF : ∀ r u, Γ r ≠ .clean → P.upd a i r = some u → ∃ h t₁ k₁ u₂,
      u = .pair (.hash h t₁ k₁) u₂ ∧ d.isRO h = true ∧ STm.secLab labs h t₁ = true) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) (j' : ℕ)
      (l : List (SymMsg N F.D × SymMsg N F.D)),
      P.updsTy d sec kc labs Γ a i L st.1 = some j' →
      (st.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
        tblMsg l → SymTblInv d labs ν₀ l → ProtTbl d kc labs ν₀ AK Prot l →
      (P.roUpds d a i L st).2.1 = j' ∧
      (∃ Δ, ((P.roUpds d a i L st).2.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
          (SymMsg.lift inp) ρ' = tblMsg (Δ ++ l) ∧
        SymTblInv d labs ν₀ (Δ ++ l) ∧ ProtTbl d kc labs ν₀ AK Prot (Δ ++ l) ∧
        Δ.length + st.1 ≤ j') ∧
      (∀ r t, (P.roUpds d a i L st).1 r = some t →
        (Γ r).sem ((t.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')) ∧
      (∀ r t, (P.roUpds d a i L st).1 r = some t → Γ r ≠ .clean →
        ∃ s y z, (t.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
          .pair (.name s (.inr y)) z) := by
  intro L
  induction L with
  | nil =>
    intro st j' l hty hT hinv hpr
    simp only [updsTy, Option.some.injEq] at hty
    subst hty
    exact ⟨rfl, ⟨[], by simpa [roUpds_nil] using hT, by simpa using hinv, by simpa using hpr,
      by simp⟩, fun r t ht => by simp [roUpds_nil] at ht, fun r t ht => by simp [roUpds_nil] at ht⟩
  | cons r rs ih =>
    intro st j' l hty hT hinv hpr
    cases hu : P.upd a i r with
    | none =>
      simp only [updsTy, hu] at hty
      obtain ⟨h1, h2, h3, h4⟩ := ih st j' l hty hT hinv hpr
      simp only [roUpds_cons, hu]
      exact ⟨h1, h2, h3, h4⟩
    | some u =>
      simp only [updsTy, hu, Option.bind_eq_some_iff] at hty
      obtain ⟨⟨τ, j₁⟩, hty1, hrest⟩ := hty
      simp only at hrest
      split_ifs at hrest with hle
      obtain ⟨c1, ⟨Δ₁, e1, i1, p1, n1⟩, s1, kv1⟩ := roize_prot d sec kc labs Γ htag ν₀ a i inp ρ'
        hΓ AK Prot hAK u st τ j₁ l (hKu r u hu) (hans r u hu) hty1 hT hinv hpr
      obtain ⟨c2, ⟨Δ₂, e2, i2, p2, n2⟩, s2, s3⟩ := ih _ j' _ (by rw [c1]; exact hrest) e1 i1 p1
      simp only [roUpds_cons, hu]
      refine ⟨c2, ⟨Δ₂ ++ Δ₁, by simpa using e2, by simpa using i2, by simpa using p2, by
        simp only [List.length_append]; omega⟩, fun r' t ht => ?_, fun r' t ht hr' => ?_⟩
      · by_cases hr : r' = r
        · subst hr
          simp only [ite_true, Option.some.injEq] at ht
          subst ht
          exact SecTy.sem_le τ (Γ r') hle _ s1
        · simp only [hr, ite_false] at ht
          exact s2 r' t ht
      · by_cases hr : r' = r
        · subst hr
          simp only [ite_true, Option.some.injEq] at ht
          subst ht
          obtain ⟨h, t₁, k₁, u₂, rfl, hro, hsl⟩ := hCF r' u hr' hu
          obtain ⟨v₁, v₂, hv, hkv⟩ := kv1
          obtain ⟨s, y, rfl⟩ := hkv hro hsl
          exact ⟨s, y, v₂, hv⟩
        · simp only [hr, ite_false] at ht
          exact s3 r' t ht hr'

/-- **The protected symbolic thread of a typed instance**: besides `thread_symb`, the final table
keeps `ProtTbl`, and the updates of the cells whose type is not clean are pairs whose first
component is a symbolic name. -/
theorem thread_prot {P : SqProtoS N F A C} (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst)
    (ν₀ : NameVal N) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (AK Prot : SymMsg N F.D → Prop)
    (hAK : ∀ K, AK K → SymMsg.clean K = true ∧ ¬ Prot K)
    (hKc : KeyHyps d sec labs Γ ν₀ inp ρ' Prot (P.cond a i))
    (hKo : KeyHyps d sec labs Γ ν₀ inp ρ' Prot (P.out a i))
    (hKu : ∀ r u, P.upd a i r = some u → KeyHyps d sec labs Γ ν₀ inp ρ' Prot u)
    (hCF : ∀ r u, Γ r ≠ .clean → P.upd a i r = some u → ∃ h t₁ k₁ u₂,
      u = .pair (.hash h t₁ k₁) u₂ ∧ d.isRO h = true ∧ STm.secLab labs h t₁ = true)
    (l : List (SymMsg N F.D × SymMsg N F.D)) (hT : ρ' C.roTbl = tblMsg (F := F.symb) l)
    (hinv : SymTblInv d labs ν₀ l) (hpr : ProtTbl d kc labs ν₀ AK Prot l) :
    (∃ Δ, (((P.roThread d a i).2.2).mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
        (SymMsg.lift inp) ρ' = tblMsg (Δ ++ l) ∧ SymTblInv d labs ν₀ (Δ ++ l) ∧
        ProtTbl d kc labs ν₀ AK Prot (Δ ++ l)) ∧
      (∀ r t, (P.roThread d a i).1.2.2 r = some t → Γ r ≠ .clean →
        ∃ s y z, (t.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
          .pair (.name s (.inr y)) z) := by
  obtain ⟨τc, jc, jo, j', hc, ho, hu, -⟩ := hP.instTy_spec a i
  have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' = tblMsg l := hT
  obtain ⟨cc, ⟨Δ₁, e1, i1, p1, -⟩, -⟩ := roize_prot d sec kc labs Γ htag ν₀ a i inp ρ' hΓ AK
    Prot hAK (P.cond a i) (0, .var C.roTbl) τc jc l hKc (hP.ansFree.cond a i) hc hT' hinv hpr
  obtain ⟨co, ⟨Δ₂, e2, i2, p2, -⟩, -⟩ := roize_prot d sec kc labs Γ htag ν₀ a i inp ρ' hΓ AK
    Prot hAK (P.out a i) _ .clean jo _ hKo (hP.ansFree.out a i) (by rw [cc]; exact ho) e1 i1 p1
  obtain ⟨-, ⟨Δ₃, e3, i3, p3, -⟩, -, su⟩ := roUpds_prot d sec kc labs Γ P htag ν₀ a i inp ρ' hΓ
    AK Prot hAK (fun r u hu b j y => hP.ansFree.upd a i r u b j y hu) hKu hCF _ _ j' _
    (by rw [co]; exact hu) e2 i2 p2
  exact ⟨⟨Δ₃ ++ Δ₂ ++ Δ₁, by simpa [roThread_eq] using e3, by simpa using i3,
    by simpa using p3⟩, su⟩

end Thread

/-! ## The invariant along a history -/

section Store

variable (P : SqProtoS N F A C) (d : ROSpot N F A q) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (Γ : CRef C → SecTy)

/-- The terms of the instance `(a, i)`: its condition, its output and its updates. -/
def InstTm (a : A.Act) (i : A.Ix a) (t : STm N F (CRef C)) : Prop :=
  t = P.cond a i ∨ t = P.out a i ∨ ∃ r, P.upd a i r = some t

/-- The keys of the executed hash queries of a history. -/
def advKeys (h : SqHist F (A.withRO q)) (K : SymMsg N F.D) : Prop :=
  ∃ y ∈ h, y.act = .inr () ∧ y.exec = true ∧ K = SymMsg.lift y.inp

/-- **The protected invariant of the symbolic store** after a history: the symbolic table keeps
`SymTblInv` and `ProtTbl` at the keys of the hash queries of the history, and every assigned cell
whose type is not clean holds a pair whose first component is a symbolic name. -/
structure ProtSt (ν : NameVal N) (Prot : SymMsg N F.D → Prop) (h : SqHist F (A.withRO q)) :
    Prop where
  /-- The table. -/
  tbl : ∃ l, ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
      (P.symStoreOf d sec ν h) C.roTbl = tblMsg (F := F.symb) l ∧ SymTblInv d labs ν l ∧
    ProtTbl d kc labs ν (advKeys h) Prot l
  /-- The cells whose type is not clean. -/
  cells : ∀ r, Γ r ≠ .clean → ∀ v, P.symStoreOf d sec ν h (CellSig.embRef r) = some v →
    ∃ s y z, v = .pair (.name s (.inr y)) z

variable {P d sec kc labs Γ}

theorem protTbl_mono {ν₀ : NameVal N} {AK AK' Prot : SymMsg N F.D → Prop}
    {l : List (SymMsg N F.D × SymMsg N F.D)} (h : ProtTbl d kc labs ν₀ AK Prot l)
    (hA : ∀ K, AK K → AK' K) : ProtTbl d kc labs ν₀ AK' Prot l := fun e he =>
  ⟨fun hc h' hro lab k hk hL => hA _ ((h e he).adv hc h' hro lab k hk hL), (h e he).nkc,
    (h e he).prot, (h e he).qry⟩

theorem advKeys_cons (x : Entry (A.withRO q) (SqMsg F)) (h : SqHist F (A.withRO q))
    (K : SymMsg N F.D) (hK : advKeys h K) : advKeys (x :: h) K := by
  obtain ⟨y, hy, h1, h2, h3⟩ := hK
  exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2, h3⟩

/-- The threaded updates assign every cell of the list with an update. -/
theorem roUpds_fst_isSome (R : SqProtoS N F A C) (a : A.Act) (i : A.Ix a) (r : CRef C)
    (hr : (R.upd a i r).isSome = true) (L : List (CRef C)) (hL : r ∈ L)
    (st : ℕ × STm N F (CRef C.withTbl)) : ((R.roUpds d a i L st).1 r).isSome = true := by
  induction L generalizing st with
  | nil => simp at hL
  | cons r' L ih =>
    simp only [roUpds_cons]
    split
    · rename_i hu
      have hne : r ≠ r' := by
        rintro rfl
        simp_all
      exact ih ((List.mem_cons.mp hL).resolve_left hne) st
    · by_cases hrr : r = r'
      · simp [hrr]
      · simp only [hrr, ite_false]
        exact ih ((List.mem_cons.mp hL).resolve_left hrr) _

/-- A cell updated by an executed instance of a history is assigned in the symbolic store. -/
theorem symStoreOf_isSome (ν : NameVal N) (r : CRef C) :
    ∀ (h : SqHist F (A.withRO q)) (b : A.Act) (j : A.Ix b) (inp' out' : SqMsg F),
      ⟨.inl b, j, inp', true, out'⟩ ∈ h → (P.upd b j r).isSome = true →
      (P.symStoreOf d sec ν h (CellSig.embRef r)).isSome = true := by
  intro h
  induction h with
  | nil => intro b j inp' out' hm; simp at hm
  | cons x h ih =>
    intro b j inp' out' hm hu
    have hst : P.symStoreOf d sec ν (x :: h) = if x.exec then
        ((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)
        else P.symStoreOf d sec ν h := rfl
    rw [hst]
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [ite_true, updStore]
      erw [upd_symb_inl_emb]
      have := roUpds_fst_isSome (d := d) P b j r hu (Finset.univ : Finset (CRef C)).toList
        (Finset.mem_toList.mpr (Finset.mem_univ _))
        (liftC (P.out b j) |>.roize d (d.siteAns (.inl ⟨b, j⟩))
          ((liftC (P.cond b j)).roize d (d.siteAns (.inl ⟨b, j⟩)) (0, .var C.roTbl)).2).2
      rw [roThread_eq]
      simp only
      cases hc : (P.roUpds d b j (Finset.univ : Finset (CRef C)).toList _).1 r with
      | none => rw [hc] at this; simp at this
      | some t => simp
    · have ih' := ih b j inp' out' hm hu
      split
      · simp only [updStore]
        split
        · rfl
        · exact ih'
      · exact ih'

/-- **The protected invariant of the symbolic store.** Along every reachable history without an
executed hash query at a protected key, when the terms keep the key discipline, a cell whose type
is not clean is updated by a pair whose first component is a secret site and is read at a key
only after an executed instance has updated it, and the keys of the secret sites without site and
variable are protected, the symbolic store keeps `ProtSt`. -/
theorem protSt_symStoreOf (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν : NameVal N)
    (Prot : SymMsg N F.D → Prop)
    (hchk : ∀ a i t, P.InstTm a i t → t.keyChk d labs Γ = true)
    (hCF : ∀ a i r u, Γ r ≠ .clean → P.upd a i r = some u → ∃ h t₁ k₁ u₂,
      u = .pair (.hash h t₁ k₁) u₂ ∧ d.isRO h = true ∧ STm.secLab labs h t₁ = true)
    (hDep : ∀ pre (a : A.Act) (i : A.Ix a) inp out,
      (P.withRO d).Reach ν (⟨.inl a, i, inp, true, out⟩ :: pre) → ∀ t, P.InstTm a i t →
      ∀ e ∈ t.hashSubs, d.isRO e.1 = true → ∀ r, e.2.2 = .fst (.var r) → Γ r ≠ .clean →
      ∃ (b : A.Act) (j : A.Ix b) (inp' out' : SqMsg F), ⟨.inl b, j, inp', true, out'⟩ ∈ pre ∧
        (P.upd b j r).isSome = true)
    (hK : ∀ pre (a : A.Act) (i : A.Ix a) inp out,
      (P.withRO d).Reach ν (⟨.inl a, i, inp, true, out⟩ :: pre) → ∀ t, P.InstTm a i t →
      ∀ e ∈ t.hashSubs, d.isRO e.1 = true → STm.secLab labs e.1 e.2.1 = true →
      e.2.1.siteFree d = true → e.2.2.siteFree d = true → e.2.2.noVar = true →
      Prot (.pair (SymMsg.lift ((d.tag e.1).eval ν .empty Empty.elim))
        (.pair (((liftC e.2.1).mapSig σS).eval (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp)
            (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
              (P.symStoreOf d sec ν pre)))
          (((liftC e.2.2).mapSig σS).eval (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp)
            (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
              (P.symStoreOf d sec ν pre)))))) :
    ∀ h : SqHist F (A.withRO q), (P.withRO d).Reach ν h →
      (∀ y ∈ h, y.act = .inr () → ¬ Prot (SymMsg.lift y.inp)) →
      ProtSt P d sec kc labs Γ ν Prot h := by
  intro h
  induction h with
  | nil =>
    intro _ _
    obtain ⟨⟨l, hT, hinv, hlen⟩, -, -⟩ := symInv_storeOf hP htag ν []
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hl
    exact ⟨⟨[], hT, hinv, fun e he => by simp at he⟩, fun r _ v hv => by
      simp [symStoreOf, storeOf] at hv⟩
  | cons x pre ih =>
    intro hR hA
    obtain ⟨hRpre, -, hx⟩ := hR.cons_inv x pre rfl
    obtain ⟨⟨l, hT, hinv, hpr⟩, hcells⟩ := ih hRpre fun y hy => hA y (List.mem_cons_of_mem _ hy)
    obtain ⟨-, hloose, -⟩ := symInv_storeOf hP htag ν pre
    have hpr' : ProtTbl d kc labs ν (advKeys (x :: pre)) Prot l :=
      protTbl_mono hpr (advKeys_cons x pre)
    have hst : P.symStoreOf d sec ν (x :: pre) = if x.exec then
        ((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν pre) x.act x.ix (SymMsg.lift x.inp)
        else P.symStoreOf d sec ν pre := rfl
    have hAK : ∀ K, advKeys (x :: pre) K → SymMsg.clean K = true ∧ ¬ Prot K := by
      rintro K ⟨y, hy, hya, -, rfl⟩
      exact ⟨SymMsg.clean_lift _, hA y hy hya⟩
    by_cases hex : x.exec = true
    · have hst' := hst
      simp only [hex, ite_true] at hst'
      rcases x with ⟨a | u, i, inp, ex, out⟩
      · simp only at hex
        subst hex
        set ρ' := ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν pre) with hρ'
        have hKH : ∀ t, P.InstTm a i t → KeyHyps d sec labs Γ ν inp ρ' Prot t := by
          intro t ht
          refine ⟨keyChk_spec d labs Γ (hchk a i t ht), fun e he hro r hr hΓr => ?_,
            hK pre a i inp out hR t ht⟩
          obtain ⟨b, j, inp', out', hm, hu⟩ := hDep pre a i inp out hR t ht e he hro r hr hΓr
          have hs := symStoreOf_isSome (d := d) (sec := sec) ν r pre b j inp' out' hm hu
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨s, y, z, hsz⟩ := hcells r hΓr v hv
          refine ⟨s, y, z, ?_⟩
          simp only [hρ', cellVal]
          erw [hv]
          exact hsz
        obtain ⟨⟨Δ, eΔ, iΔ, pΔ⟩, hupd⟩ := thread_prot d sec kc labs Γ hP htag ν a i inp ρ' hloose
          (advKeys (⟨.inl a, i, inp, true, out⟩ :: pre)) Prot hAK
          (hKH _ (Or.inl rfl)) (hKH _ (Or.inr (Or.inl rfl)))
          (fun r u hu => hKH u (Or.inr (Or.inr ⟨r, hu⟩))) (fun r u hr hu => hCF a i r u hr hu)
          l hT hinv hpr'
        refine ⟨⟨Δ ++ l, ?_, iΔ, pΔ⟩, fun r hΓr v hv => ?_⟩
        · rw [hst', cellVal_updStore]; erw [upd_symb_inl_tbl]
          exact eΔ
        · rw [hst'] at hv
          simp only [updStore] at hv
          erw [upd_symb_inl_emb] at hv
          cases hu : (P.roThread d a i).1.2.2 r with
          | none =>
            rw [hu] at hv
            exact hcells r hΓr v hv
          | some t =>
            rw [hu] at hv
            simp only [Option.map_some, Option.some.injEq] at hv
            subst hv
            exact hupd r t hu hΓr
      · cases u
        simp only at hex
        subst hex
        have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
            (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp)
            (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
              (P.symStoreOf d sec ν pre)) = tblMsg (F := F.symb) l := hT
        have hup := STm.eval_tblUpsert_take (F := F.symb) _ (SymMsg.lift inp) _ d.cap
          ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS)
          ((STm.input : STm N F (CRef C.withTbl)).mapSig σS)
          ((d.siteAns (V := CRef C.withTbl) (.inr i) 0).mapSig σS) l hT'
        have hcl := clean_eval_siteAns_qry hP ν i 0 (W := CRef C.withTbl) (SymMsg.lift inp)
          (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
            (P.symStoreOf d sec ν pre))
        refine ⟨?_, fun r hΓr v hv => ?_⟩
        · rw [hst', cellVal_updStore]; erw [upd_symb_inr_tbl]
          simp only [roQuery, STm.mapSig_tblUpsert]
          erw [hup]
          split_ifs
          · exact ⟨l, rfl, hinv, hpr'⟩
          · refine ⟨_ :: l, rfl, fun e he => ?_, fun e he => ?_⟩
            · rcases List.mem_cons.mp he with rfl | he
              · exact ⟨Or.inl (SymMsg.clean_lift _), Or.inl hcl⟩
              · exact hinv e he
            · rcases List.mem_cons.mp he with rfl | he
              · refine ⟨fun _ _ _ _ _ _ _ => ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩,
                  fun b j v hv hkf => ?_, fun hnc _ => absurd hcl (by simpa using hnc),
                  fun _ _ _ => SymMsg.clean_lift _⟩
                exfalso
                simp only at hv
                by_cases hj : 0 < d.nsite
                · rw [eval_siteAns_symb d sec ν (.inr i) 0 hj] at hv
                  have hsym := (Msg.name.inj hv).1
                  have := d.ans_inj (a₁ := (ActSig.instAct (A := A) (q := q) (.inr i), ⟨0, hj⟩))
                    (a₂ := (.inl b, j)) hsym
                  simp [ActSig.instAct] at this
                · simp [ROSpot.siteAns, hj, STm.mapSig, STm.eval] at hv
              · exact hpr' e he
        · rw [hst'] at hv
          simp only [updStore] at hv
          erw [upd_symb_inr_emb] at hv
          exact hcells r hΓr v hv
    · have hst' : P.symStoreOf d sec ν (x :: pre) = P.symStoreOf d sec ν pre := by
        rw [hst]
        simp [hex]
      exact ⟨⟨l, by rw [hst']; exact hT, hinv, hpr'⟩, fun r hΓr v hv =>
        hcells r hΓr v (by rw [hst'] at hv; exact hv)⟩

end Store

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.GdhRO

/-!
# The gap Diffie-Hellman position condition at the random oracle

The rule `gdh_ruleS` needs the position condition `SqProtoS.GdhSep` of the protocol it is applied
to. At the random oracle (`SqProtoS.withRO`) the Diffie-Hellman values of a key exchange occur in
the keys of the oracle sites, which `STm.roize` turns into the keys of lookups and upserts of the
table cell. The table terms are typed by the discipline `STm.gdhTy`: a table whose keys are of any
type and whose values are clean has the type `.tbl`, an upsert of a key of any type with a clean
value into it has the type `.tbl`, and a lookup in it is clean.

The pre-typing `STm.gdhTyRO` is `gdhTy` in which a site of an oracle symbol accepts arguments of
any type and is clean, as its value, a table value, is after threading. A protocol whose terms are
pre-typed, with every cell clean and clean outputs and updates (`SqProtoS.GdhSepRO`), satisfies the
position condition at the random oracle, with the table cell as the table of the condition
(`SqProtoS.gdhSep_withRO`).

## Main results

* `GdhTy.le_any`, `GdhTy.join_tbl_of_le` — every type is below `any`; the join of the table type
  with a type below it.
* `STm.gdhTy_tblFound`, `STm.gdhTy_tblVal`, `STm.gdhTy_tblIns`, `STm.gdhTy_tblUpsert` — the table
  terms at the type `.tbl`.
* `STm.gdhTyRO` — the pre-typing of a term at the random oracle.
* `STm.gdhTy_roize` — a pre-typed term threaded through a table of type `.tbl` has its pre-type,
  and the table after it has the type `.tbl`.
* `SqProtoS.GdhSepRO`, `SqProtoS.gdhSep_withRO` — the pre-typing of a protocol and the position
  condition of the protocol at the random oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N}

namespace GdhTy

/-- Every type is below `any`. -/
theorem le_any (τ : GdhTy) : τ.le .any = true := by
  cases τ <;> rfl

/-- The join of the table type with a type below it is the table type. -/
theorem join_tbl_of_le {τ : GdhTy} (h : τ.le .tbl = true) : GdhTy.join .tbl τ = .tbl := by
  unfold join
  split_ifs with h1
  · cases τ <;> simp_all [le]
  · rfl

/-- The join of the clean type with itself. -/
theorem join_clean_clean : GdhTy.join .clean .clean = .clean := rfl

end GdhTy

/-- A name of a symbol other than the two exponent symbols is not an exponent name. -/
theorem GdhSpot.own_eq_false_of_ne (d : GdhSpot N F) (s : N.Sym) (y : N.Idx s) (ha : s ≠ d.a)
    (hb : s ≠ d.b) : d.own s y = false := by
  simp only [GdhSpot.own, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨fun h => ha (congrArg Sigma.fst h), fun h => hb (congrArg Sigma.fst h)⟩

namespace STm

variable {V : Type} [DecidableEq F.Fn]

/-- **A lookup in a table is clean**: `tblFound` of depth `n` in a term of type `.tbl`, at a typed
key. -/
theorem gdhTy_tblFound (d : GdhSpot N F) (Γ : V → GdhTy) :
    ∀ (n : ℕ) (c k : STm N F V) (τ : GdhTy), c.gdhTy d Γ = some .tbl → k.gdhTy d Γ = some τ →
      (tblFound n c k).gdhTy d Γ = some .clean
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, τ, hc, hk => by
    have hr := gdhTy_tblFound d Γ n (.snd (.snd c)) k τ (by simp [gdhTy, hc, GdhTy.sndTy]) hk
    simp [tblFound, gdhTy, hc, hk, hr, GdhTy.fstTy, GdhTy.sndTy, GdhTy.join, GdhTy.le]

/-- **The value of a lookup in a table is clean**: `tblVal` of depth `n` in a term of type `.tbl`,
at a typed key. -/
theorem gdhTy_tblVal (d : GdhSpot N F) (Γ : V → GdhTy) :
    ∀ (n : ℕ) (c k : STm N F V) (τ : GdhTy), c.gdhTy d Γ = some .tbl → k.gdhTy d Γ = some τ →
      (tblVal n c k).gdhTy d Γ = some .clean
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, τ, hc, hk => by
    have hr := gdhTy_tblVal d Γ n (.snd (.snd c)) k τ (by simp [gdhTy, hc, GdhTy.sndTy]) hk
    simp [tblVal, gdhTy, hc, hk, hr, GdhTy.fstTy, GdhTy.sndTy, GdhTy.join, GdhTy.le]

/-- **An entry prepended to a table**: a key of any type with a clean value prepended to a term of
type `.tbl` has a type below `.tbl`. -/
theorem gdhTy_tblIns (d : GdhSpot N F) (Γ : V → GdhTy) (c k v : STm N F V) (τ : GdhTy)
    (hc : c.gdhTy d Γ = some .tbl) (hk : k.gdhTy d Γ = some τ) (hv : v.gdhTy d Γ = some .clean) :
    ∃ σ, (tblIns k v c).gdhTy d Γ = some σ ∧ σ.le .tbl = true := by
  refine ⟨GdhTy.mkPr .clean (GdhTy.mkPr (GdhTy.mkPr τ .clean) .tbl),
    by simp [tblIns, gdhTy, hc, hk, hv], ?_⟩
  by_cases hτ : τ = .clean
  · subst hτ
    rfl
  · simp [GdhTy.mkPr, hτ, GdhTy.le, GdhTy.le_any]

/-- **An upsert into a table**: the upsert of a key of any type with a clean value into a term of
type `.tbl` has the type `.tbl`. -/
theorem gdhTy_tblUpsert (d : GdhSpot N F) (Γ : V → GdhTy) (n : ℕ) (c k v : STm N F V)
    (τ : GdhTy) (hc : c.gdhTy d Γ = some .tbl) (hk : k.gdhTy d Γ = some τ)
    (hv : v.gdhTy d Γ = some .clean) : (tblUpsert n c k v).gdhTy d Γ = some .tbl := by
  obtain ⟨σ, hσ, hle⟩ := gdhTy_tblIns d Γ c k v τ hc hk hv
  simp [tblUpsert, gdhTy, gdhTy_tblFound d Γ n c k τ hc hk, hc, hσ, GdhTy.join_tbl_of_le hle]

/-- A closed term without names is clean. -/
theorem gdhTy_bind_elim (d : GdhSpot N F) (Γ : V → GdhTy) :
    ∀ (t : STm N F Empty), (∀ s y, t.occurs s y = false) →
      (t.bind Empty.elim).gdhTy d Γ = some .clean
  | name s i, h => by
    have := h s i
    simp [occurs] at this
  | cst _, _ => rfl
  | bool _, _ => rfl
  | fn f t, h => by
    have ht := gdhTy_bind_elim d Γ t fun s y => by simpa [occurs] using h s y
    simp [bind, gdhTy, ht]
  | hash hs t k, h => by
    have h' : ∀ s y, t.occurs s y = false ∧ k.occurs s y = false := fun s y => by
      simpa [occurs] using h s y
    have ht := gdhTy_bind_elim d Γ t fun s y => (h' s y).1
    have hk := gdhTy_bind_elim d Γ k fun s y => (h' s y).2
    have hn : ∀ s y, (k.bind (Empty.elim : Empty → STm N F V)).isName s y = false := by
      intro s y
      cases k with
      | name s' y' =>
        have := (h' s' y').2
        simp [occurs] at this
      | var x => exact x.elim
      | _ => rfl
    rw [show (hash hs t k).bind Empty.elim = hash hs (t.bind Empty.elim) (k.bind Empty.elim)
      from rfl]
    simp only [gdhTy, hn, ht, hk]
    simp
  | pair t u, h => by
    have h' : ∀ s y, t.occurs s y = false ∧ u.occurs s y = false := fun s y => by
      simpa [occurs] using h s y
    simp [bind, gdhTy, gdhTy_bind_elim d Γ t fun s y => (h' s y).1,
      gdhTy_bind_elim d Γ u fun s y => (h' s y).2, GdhTy.mkPr]
  | fst t, h => by
    simp [bind, gdhTy, gdhTy_bind_elim d Γ t fun s y => by simpa [occurs] using h s y,
      GdhTy.fstTy]
  | snd t, h => by
    simp [bind, gdhTy, gdhTy_bind_elim d Γ t fun s y => by simpa [occurs] using h s y,
      GdhTy.sndTy]
  | ite c t e, h => by
    have h' : ∀ s y, c.occurs s y = false ∧ t.occurs s y = false ∧ e.occurs s y = false :=
      fun s y => by
        have := h s y
        simp only [occurs, Bool.or_eq_false_iff] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
    simp [bind, gdhTy, gdhTy_bind_elim d Γ c fun s y => (h' s y).1,
      gdhTy_bind_elim d Γ t fun s y => (h' s y).2.1,
      gdhTy_bind_elim d Γ e fun s y => (h' s y).2.2, GdhTy.join_clean_clean]
  | eq t u, h => by
    have h' : ∀ s y, t.occurs s y = false ∧ u.occurs s y = false := fun s y => by
      simpa [occurs] using h s y
    simp [bind, gdhTy, gdhTy_bind_elim d Γ t fun s y => (h' s y).1,
      gdhTy_bind_elim d Γ u fun s y => (h' s y).2]
  | input, _ => rfl
  | var x, _ => x.elim

variable {A : ActSig} {q : ℕ}

/-- **The pre-typing of a term at a random oracle of the symbols `isRO`**: the type of `gdhTy`,
except that a site `h(t, k)` of an oracle symbol accepts arguments of any type and is clean, as
its value, a value of the table, is after `roize`. -/
def gdhTyRO (isRO : F.Hs → Bool) (d : GdhSpot N F) (Γ : V → GdhTy) : STm N F V → Option GdhTy
  | name s i => if d.own s i then none else some .clean
  | cst _ => some .clean
  | bool _ => some .clean
  | fn f t =>
    if f = d.fexp ∧ (t.isName d.a d.ia = true ∨ t.isName d.b d.ib = true) then some .clean
    else (t.gdhTyRO isRO d Γ).bind fun τ => if τ = .clean then some .clean else none
  | hash h t k =>
    if isRO h then (t.gdhTyRO isRO d Γ).bind fun _ => (k.gdhTyRO isRO d Γ).map fun _ => .clean
    else if d.hexp h = true ∧ k.isName d.b d.ib = true then
      (t.gdhTyRO isRO d Γ).bind fun τ => if τ = .clean then some .any else none
    else if d.hexp h = true ∧ k.isName d.a d.ia = true ∧ t.isExpB d = true then some .any
    else (t.gdhTyRO isRO d Γ).bind fun τ => (k.gdhTyRO isRO d Γ).bind fun σ =>
      if τ = .clean ∧ σ = .clean then some .clean else none
  | pair t u => (t.gdhTyRO isRO d Γ).bind fun τ => (u.gdhTyRO isRO d Γ).map fun σ => GdhTy.mkPr τ σ
  | fst t => (t.gdhTyRO isRO d Γ).map GdhTy.fstTy
  | snd t => (t.gdhTyRO isRO d Γ).map GdhTy.sndTy
  | ite c t e => (c.gdhTyRO isRO d Γ).bind fun _ => (t.gdhTyRO isRO d Γ).bind fun τ =>
      (e.gdhTyRO isRO d Γ).map fun σ => GdhTy.join τ σ
  | eq t u => (t.gdhTyRO isRO d Γ).bind fun _ => (u.gdhTyRO isRO d Γ).map fun _ => .clean
  | input => some .clean
  | var x => some (Γ x)

omit [DecidableEq F.Fn] in
/-- Threading keeps a name a name and a non-name a non-name. -/
theorem isName_roize (ro : ROSpot N F A q) (site : ℕ → STm N F V) (s : N.Sym) (y : N.Idx s)
    (t : STm N F V) (st : ℕ × STm N F V) : (t.roize ro site st).1.isName s y = t.isName s y := by
  cases t with
  | hash h t k =>
    simp only [roize]
    split <;> rfl
  | _ => rfl

/-- Threading keeps the public key of the second exponent. -/
theorem isExpB_roize (ro : ROSpot N F A q) (site : ℕ → STm N F V) (d : GdhSpot N F)
    (t : STm N F V) (st : ℕ × STm N F V) : (t.roize ro site st).1.isExpB d = t.isExpB d := by
  cases t with
  | fn f t => simp [roize, isExpB, isName_roize]
  | hash h t k =>
    simp only [roize]
    split <;> rfl
  | _ => rfl

omit [DecidableEq F.Fn] in
/-- A renaming of the variables keeps a name a name and a non-name a non-name. -/
theorem isName_bind_var {W : Type} (σ : V → W) (s : N.Sym) (y : N.Idx s) (t : STm N F V) :
    (t.bind fun x => .var (σ x)).isName s y = t.isName s y := by
  cases t <;> rfl

/-- A renaming of the variables keeps the public key of the second exponent. -/
theorem isExpB_bind_var {W : Type} (σ : V → W) (d : GdhSpot N F) (t : STm N F V) :
    (t.bind fun x => .var (σ x)).isExpB d = t.isExpB d := by
  cases t <;> simp [bind, isExpB, isName_bind_var]

/-- The pre-typing of a term with renamed variables is that of the term in the renamed context. -/
theorem gdhTyRO_bind_var {W : Type} (isRO : F.Hs → Bool) (d : GdhSpot N F) (Γ : W → GdhTy)
    (σ : V → W) (t : STm N F V) :
    (t.bind fun x => .var (σ x)).gdhTyRO isRO d Γ = t.gdhTyRO isRO d (Γ ∘ σ) := by
  induction t with
  | var x => rfl
  | fn f t ih => simp only [bind, gdhTyRO, isName_bind_var, ih]
  | hash h t k iht ihk => simp only [bind, gdhTyRO, isName_bind_var, isExpB_bind_var, iht, ihk]
  | pair t u iht ihu => simp only [bind, gdhTyRO, iht, ihu]
  | fst t ih => simp only [bind, gdhTyRO, ih]
  | snd t ih => simp only [bind, gdhTyRO, ih]
  | ite c t e ihc iht ihe => simp only [bind, gdhTyRO, ihc, iht, ihe]
  | eq t u iht ihu => simp only [bind, gdhTyRO, iht, ihu]
  | _ => rfl

/-- A lookup in a clean table at a pre-typed key is clean. -/
theorem gdhTyRO_tblFound_clean (isRO : F.Hs → Bool) (d : GdhSpot N F) (Γ : V → GdhTy) :
    ∀ (n : ℕ) (c k : STm N F V) (τ : GdhTy), c.gdhTyRO isRO d Γ = some .clean →
      k.gdhTyRO isRO d Γ = some τ → (tblFound n c k).gdhTyRO isRO d Γ = some .clean
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, τ, hc, hk => by
    have hr := gdhTyRO_tblFound_clean isRO d Γ n (.snd (.snd c)) k τ
      (by simp [gdhTyRO, hc, GdhTy.sndTy]) hk
    simp [tblFound, gdhTyRO, hc, hk, hr, GdhTy.fstTy, GdhTy.sndTy, GdhTy.join, GdhTy.le]

/-- The value of a lookup in a clean table at a pre-typed key is clean. -/
theorem gdhTyRO_tblVal_clean (isRO : F.Hs → Bool) (d : GdhSpot N F) (Γ : V → GdhTy) :
    ∀ (n : ℕ) (c k : STm N F V) (τ : GdhTy), c.gdhTyRO isRO d Γ = some .clean →
      k.gdhTyRO isRO d Γ = some τ → (tblVal n c k).gdhTyRO isRO d Γ = some .clean
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, τ, hc, hk => by
    have hr := gdhTyRO_tblVal_clean isRO d Γ n (.snd (.snd c)) k τ
      (by simp [gdhTyRO, hc, GdhTy.sndTy]) hk
    simp [tblVal, gdhTyRO, hc, hk, hr, GdhTy.fstTy, GdhTy.sndTy, GdhTy.join, GdhTy.le]

/-- An entry with a clean key and value prepended to a clean table is clean. -/
theorem gdhTyRO_tblIns_clean (isRO : F.Hs → Bool) (d : GdhSpot N F) (Γ : V → GdhTy)
    (k v c : STm N F V) (hk : k.gdhTyRO isRO d Γ = some .clean)
    (hv : v.gdhTyRO isRO d Γ = some .clean) (hc : c.gdhTyRO isRO d Γ = some .clean) :
    (tblIns k v c).gdhTyRO isRO d Γ = some .clean := by
  simp [tblIns, gdhTyRO, hk, hv, hc, GdhTy.mkPr]

section MapSig

variable {N' : NameSig} {F' : FunSig N'} [DecidableEq F'.Fn]

omit [DecidableEq F.Fn] [DecidableEq F'.Fn] in
/-- A map of signatures that reflects the name `d'.a[d'.ia]` keeps a name a name. -/
theorem isName_mapSig (σ : SqSigMap N F N' F') (s : N.Sym) (y : N.Idx s) (s' : N'.Sym)
    (y' : N'.Idx s')
    (hn : ∀ r z, (⟨σ.sym r, σ.idx r z⟩ : (r : N'.Sym) × N'.Idx r) = ⟨s', y'⟩ ↔
      (⟨r, z⟩ : (r : N.Sym) × N.Idx r) = ⟨s, y⟩) (t : STm N F V) :
    (t.mapSig σ).isName s' y' = t.isName s y := by
  cases t with
  | name r z => simp only [mapSig, isName]; exact decide_eq_decide.mpr (hn r z)
  | _ => rfl

/-- **The pre-typing along a map of signatures.** A map that keeps the oracle symbols, the
Diffie-Hellman symbols and the exponentiation, and reflects the two exponent names, keeps the
pre-type of every term. -/
theorem gdhTyRO_mapSig (σ : SqSigMap N F N' F') (isRO : F.Hs → Bool) (isRO' : F'.Hs → Bool)
    (d : GdhSpot N F) (d' : GdhSpot N' F') (Γ : V → GdhTy)
    (hro : ∀ h, isRO' (σ.hs h) = isRO h) (hexp : ∀ h, d'.hexp (σ.hs h) = d.hexp h)
    (hfn : ∀ f, σ.fn f = d'.fexp ↔ f = d.fexp)
    (ha : ∀ r z, (⟨σ.sym r, σ.idx r z⟩ : (r : N'.Sym) × N'.Idx r) = ⟨d'.a, d'.ia⟩ ↔
      (⟨r, z⟩ : (r : N.Sym) × N.Idx r) = ⟨d.a, d.ia⟩)
    (hb : ∀ r z, (⟨σ.sym r, σ.idx r z⟩ : (r : N'.Sym) × N'.Idx r) = ⟨d'.b, d'.ib⟩ ↔
      (⟨r, z⟩ : (r : N.Sym) × N.Idx r) = ⟨d.b, d.ib⟩) (t : STm N F V) :
    (t.mapSig σ).gdhTyRO isRO' d' Γ = t.gdhTyRO isRO d Γ := by
  have hA := isName_mapSig (V := V) σ d.a d.ia d'.a d'.ia ha
  have hB := isName_mapSig (V := V) σ d.b d.ib d'.b d'.ib hb
  have hE : ∀ u : STm N F V, (u.mapSig σ).isExpB d' = u.isExpB d := fun u => by
    cases u with
    | fn f u => simp only [mapSig, isExpB, hB u, decide_eq_decide.mpr (hfn f)]
    | _ => rfl
  induction t with
  | name r z =>
    have ho : d'.own (σ.sym r) (σ.idx r z) = d.own r z := by
      simp only [GdhSpot.own, decide_eq_decide.mpr (ha r z), decide_eq_decide.mpr (hb r z)]
    simp only [mapSig, gdhTyRO, ho]
  | fn f t ih => simp only [mapSig, gdhTyRO, hA, hB, ih, hfn]
  | hash h t k iht ihk => simp only [mapSig, gdhTyRO, hro, hexp, hA, hB, hE, iht, ihk]
  | pair t u iht ihu => simp only [mapSig, gdhTyRO, iht, ihu]
  | fst t ih => simp only [mapSig, gdhTyRO, ih]
  | snd t ih => simp only [mapSig, gdhTyRO, ih]
  | ite c t e ihc iht ihe => simp only [mapSig, gdhTyRO, ihc, iht, ihe]
  | eq t u iht ihu => simp only [mapSig, gdhTyRO, iht, ihu]
  | _ => rfl

end MapSig

/-- **A pre-typed term threaded through a table.** If every answer of the threading is clean, a
term of pre-type `τ` threaded from a state whose table term has the type `.tbl` has the type `τ`,
and the table term after it has the type `.tbl`. -/
theorem gdhTy_roize (ro : ROSpot N F A q) (site : ℕ → STm N F V) (d : GdhSpot N F)
    (Γ : V → GdhTy) (hsite : ∀ j, (site j).gdhTy d Γ = some .clean) :
    ∀ (t : STm N F V) (τ : GdhTy) (st : ℕ × STm N F V), t.gdhTyRO ro.isRO d Γ = some τ →
      st.2.gdhTy d Γ = some .tbl →
      (t.roize ro site st).1.gdhTy d Γ = some τ ∧ (t.roize ro site st).2.2.gdhTy d Γ = some .tbl
  := by
  intro t
  induction t with
  | name s i => intro τ st ht hst; exact ⟨by simpa [roize, gdhTy, gdhTyRO] using ht, hst⟩
  | cst c => intro τ st ht hst; exact ⟨by simpa [roize, gdhTy, gdhTyRO] using ht, hst⟩
  | bool b => intro τ st ht hst; exact ⟨by simpa [roize, gdhTy, gdhTyRO] using ht, hst⟩
  | input => intro τ st ht hst; exact ⟨by simpa [roize, gdhTy, gdhTyRO] using ht, hst⟩
  | var x => intro τ st ht hst; exact ⟨by simpa [roize, gdhTy, gdhTyRO] using ht, hst⟩
  | fn f t ih =>
    intro τ st ht hst
    simp only [gdhTyRO] at ht
    split_ifs at ht with hf
    · cases ht
      have ht' : (t.roize ro site st).2 = st := by
        rcases hf.2 with h | h <;> rw [eq_name_of_isName h] <;> rfl
      refine ⟨?_, by simp only [roize]; rw [ht']; exact hst⟩
      simp only [roize, gdhTy, isName_roize]
      rw [ite_eq_left hf]
    · obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨e₁, e₂⟩ := ih τ₁ st h₁ hst
      refine ⟨?_, by simpa [roize] using e₂⟩
      simp only [roize, gdhTy, isName_roize]
      rw [ite_eq_right hf, e₁, Option.bind_some, h₂]
  | hash h t k iht ihk =>
    intro τ st ht hst
    simp only [gdhTyRO] at ht
    by_cases hro : ro.isRO h = true
    · rw [ite_eq_left hro] at ht
      obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
      obtain ⟨τ₂, h₃, h₄⟩ := Option.map_eq_some_iff.mp h₂
      subst h₄
      obtain ⟨e₁, e₂⟩ := iht τ₁ st h₁ hst
      obtain ⟨e₃, e₄⟩ := ihk τ₂ _ h₃ e₂
      have hkey : (roKey ro h (t.roize ro site st).1
          (k.roize ro site (t.roize ro site st).2).1).gdhTy d Γ =
            some (GdhTy.mkPr .clean (GdhTy.mkPr τ₁ τ₂)) := by
        simp [roKey, gdhTy, gdhTy_bind_elim d Γ (ro.tag h) (ro.tag_occ h), e₁, e₃]
      have hup := gdhTy_tblUpsert d Γ ro.cap (k.roize ro site (t.roize ro site st).2).2.2
        (roKey ro h (t.roize ro site st).1 (k.roize ro site (t.roize ro site st).2).1)
        (site (k.roize ro site (t.roize ro site st).2).2.1) _ e₄ hkey (hsite _)
      rw [roize_hash_ro ro site h t k st hro]
      exact ⟨gdhTy_tblVal d Γ _ _ _ _ hup hkey, hup⟩
    · rw [ite_eq_right hro] at ht
      have hro' : ro.isRO h = false := by simpa using hro
      have hr : (STm.hash h t k).roize ro site st =
          (.hash h (t.roize ro site st).1 (k.roize ro site (t.roize ro site st).2).1,
            (k.roize ro site (t.roize ro site st).2).2) := by
        simp [roize, hro']
      rw [hr]
      split_ifs at ht with hb ha
      · obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
        obtain ⟨e₁, e₂⟩ := iht τ₁ st h₁ hst
        have hk1 : (k.roize ro site (t.roize ro site st).2).1 = k := by
          rw [eq_name_of_isName hb.2]; rfl
        have hk2 : (k.roize ro site (t.roize ro site st).2).2 = (t.roize ro site st).2 := by
          rw [eq_name_of_isName hb.2]; rfl
        rw [hk1, hk2]
        refine ⟨?_, e₂⟩
        simp only [gdhTy]
        rw [ite_eq_left hb, e₁, Option.bind_some, h₂]
      · cases ht
        have hk : ¬((k.roize ro site (t.roize ro site st).2).1.isName d.b d.ib = true) := by
          rw [isName_roize]; exact fun h' => hb ⟨ha.1, h'⟩
        have hk' : (k.roize ro site (t.roize ro site st).2).1.isName d.a d.ia = true := by
          rw [isName_roize]; exact ha.2.1
        have ht' : (t.roize ro site st).1.isExpB d = true := by
          rw [isExpB_roize]; exact ha.2.2
        have hst' : (k.roize ro site (t.roize ro site st).2).2.2.gdhTy d Γ = some .tbl := by
          rw [eq_name_of_isName ha.2.1]
          rw [eq_of_isExpB ha.2.2]
          simpa [roize] using hst
        refine ⟨?_, hst'⟩
        simp only [gdhTy]
        rw [ite_eq_right (fun h' => hk h'.2), ite_eq_left ⟨ha.1, hk', ht'⟩]
      · obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
        obtain ⟨τ₂, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h₂
        obtain ⟨e₁, e₂⟩ := iht τ₁ st h₁ hst
        obtain ⟨e₃, e₄⟩ := ihk τ₂ _ h₃ e₂
        refine ⟨?_, e₄⟩
        simp only [gdhTy, isName_roize, isExpB_roize]
        rw [ite_eq_right hb, ite_eq_right ha, e₁, Option.bind_some, e₃, Option.bind_some, h₄]
  | pair t u iht ihu =>
    intro τ st ht hst
    obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨τ₂, h₃, h₄⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨e₁, e₂⟩ := iht τ₁ st h₁ hst
    obtain ⟨e₃, e₄⟩ := ihu τ₂ _ h₃ e₂
    exact ⟨by simp [roize, gdhTy, e₁, e₃, h₄], by simpa [roize] using e₄⟩
  | fst t ih =>
    intro τ st ht hst
    obtain ⟨τ₁, h₁, h₂⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨e₁, e₂⟩ := ih τ₁ st h₁ hst
    exact ⟨by simp [roize, gdhTy, e₁, h₂], by simpa [roize] using e₂⟩
  | snd t ih =>
    intro τ st ht hst
    obtain ⟨τ₁, h₁, h₂⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨e₁, e₂⟩ := ih τ₁ st h₁ hst
    exact ⟨by simp [roize, gdhTy, e₁, h₂], by simpa [roize] using e₂⟩
  | ite c t e ihc iht ihe =>
    intro τ st ht hst
    obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨τ₂, h₃, h₄⟩ := Option.bind_eq_some_iff.mp h₂
    obtain ⟨τ₃, h₅, h₆⟩ := Option.map_eq_some_iff.mp h₄
    obtain ⟨e₁, e₂⟩ := ihc τ₁ st h₁ hst
    obtain ⟨e₃, e₄⟩ := iht τ₂ _ h₃ e₂
    obtain ⟨e₅, e₆⟩ := ihe τ₃ _ h₅ e₄
    exact ⟨by simp [roize, gdhTy, e₁, e₃, e₅, h₆], by simpa [roize] using e₆⟩
  | eq t u iht ihu =>
    intro τ st ht hst
    obtain ⟨τ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨τ₂, h₃, h₄⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨e₁, e₂⟩ := iht τ₁ st h₁ hst
    obtain ⟨e₃, e₄⟩ := ihu τ₂ _ h₃ e₂
    exact ⟨by simp [roize, gdhTy, e₁, e₃, ← h₄], by simpa [roize] using e₄⟩

end STm

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ} [DecidableEq F.Fn]

/-- **The pre-typing of a gap Diffie-Hellman spot at the random oracle `ro`.** The initial terms
read neither exponent name, no answer name of the oracle is an exponent name, the conditions are
pre-typed with every cell clean, and the outputs and the updates are clean: before the oracle, the
Diffie-Hellman values occur only in comparisons and in the arguments of oracle sites. -/
structure GdhSepRO (P : SqProtoS N F A C) (ro : ROSpot N F A q) (d : GdhSpot N F) : Prop where
  /-- The initial terms read no exponent name. -/
  init : ∀ r, (P.init r).occurs d.a d.ia = false ∧ (P.init r).occurs d.b d.ib = false
  /-- No answer name is an exponent name. -/
  ans : ∀ b j y, d.own (ro.ans b j) y = false
  /-- The conditions are pre-typed. -/
  cond : ∀ a i, ∃ τ, (P.cond a i).gdhTyRO ro.isRO d (fun _ => .clean) = some τ
  /-- The outputs are clean. -/
  out : ∀ a i, (P.out a i).gdhTyRO ro.isRO d (fun _ => .clean) = some .clean
  /-- The updates are clean. -/
  upd : ∀ a i r u, P.upd a i r = some u → u.gdhTyRO ro.isRO d (fun _ => .clean) = some .clean

/-- A cell of `C` is clean in the context of the table cell. -/
theorem gdhCtx_embRef (r : CRef C) : gdhCtx C.roTbl (CellSig.embRef r) = .clean :=
  ite_eq_right fun h => Sum.inl_ne_inr (congrArg Sigma.fst h)

/-- The table cell is a table in its own context. -/
theorem gdhCtx_roTbl : gdhCtx C.roTbl C.roTbl = .tbl :=
  ite_eq_left rfl

/-- The pre-typing of a lifted term is that of the term with every cell clean. -/
theorem gdhTyRO_liftC (ro : ROSpot N F A q) (d : GdhSpot N F) (t : STm N F (CRef C)) :
    (liftC t).gdhTyRO ro.isRO d (gdhCtx C.roTbl) = t.gdhTyRO ro.isRO d (fun _ => .clean) := by
  rw [liftC, STm.gdhTyRO_bind_var]
  exact congrArg (fun Γ => t.gdhTyRO ro.isRO d Γ) (funext fun r => gdhCtx_embRef r)

/-- The answers of an instance are clean when no answer name is an exponent name. -/
theorem gdhTy_siteAns (ro : ROSpot N F A q) (d : GdhSpot N F)
    (hans : ∀ b j y, d.own (ro.ans b j) y = false) (x : ((a : A.Act) × A.Ix a) ⊕ Fin q)
    (j : ℕ) : (ro.siteAns (V := CRef C.withTbl) x j).gdhTy d (gdhCtx C.roTbl) = some .clean := by
  unfold ROSpot.siteAns
  split <;> simp [STm.gdhTy, hans]

/-- The threaded updates of a pre-typed instance are clean, and the table term after them has the
type `.tbl`. -/
theorem gdhTy_roUpds (P : SqProtoS N F A C) (ro : ROSpot N F A q) (d : GdhSpot N F)
    (hP : P.GdhSepRO ro d) (a : A.Act) (i : A.Ix a) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)),
      st.2.gdhTy d (gdhCtx C.roTbl) = some .tbl →
      (∀ r t, (P.roUpds ro a i L st).1 r = some t → t.gdhTy d (gdhCtx C.roTbl) = some .clean) ∧
      (P.roUpds ro a i L st).2.2.gdhTy d (gdhCtx C.roTbl) = some .tbl := by
  intro L
  induction L with
  | nil =>
    intro st hst
    exact ⟨fun r t ht => by simp [roUpds_nil] at ht, by simpa [roUpds_nil] using hst⟩
  | cons r rs ih =>
    intro st hst
    cases hur : P.upd a i r with
    | none => simpa [roUpds_cons, hur] using ih st hst
    | some u =>
      obtain ⟨h1, h2⟩ := STm.gdhTy_roize ro _ d _ (gdhTy_siteAns ro d hP.ans _) (liftC u) .clean
        st (by rw [gdhTyRO_liftC]; exact hP.upd a i r u hur) hst
      obtain ⟨h3, h4⟩ := ih _ h2
      simp only [roUpds_cons, hur]
      refine ⟨fun r' t ht => ?_, h4⟩
      by_cases hr : r' = r
      · simp only [hr, ite_true, Option.some.injEq] at ht
        subst ht
        exact h1
      · simp only [hr, ite_false] at ht
        exact h3 r' t ht

/-- **The position condition at the random oracle.** A protocol pre-typed for the spot `d` at the
oracle `ro` satisfies, at the random oracle, the position condition of `d` with the table cell as
its table. -/
theorem gdhSep_withRO (P : SqProtoS N F A C) (ro : ROSpot N F A q) (d : GdhSpot N F)
    (hP : P.GdhSepRO ro d) : (P.withRO ro).GdhSep d C.roTbl := by
  have hs := gdhTy_siteAns (C := C) ro d hP.ans
  have hthr : ∀ a i, (∃ τ, (P.roThread ro a i).1.1.gdhTy d (gdhCtx C.roTbl) = some τ) ∧
      (P.roThread ro a i).1.2.1.gdhTy d (gdhCtx C.roTbl) = some .clean ∧
      (∀ r t, (P.roThread ro a i).1.2.2 r = some t →
        t.gdhTy d (gdhCtx C.roTbl) = some .clean) ∧
      (P.roThread ro a i).2.2.gdhTy d (gdhCtx C.roTbl) = some .tbl := by
    intro a i
    obtain ⟨τ, hτ⟩ := hP.cond a i
    obtain ⟨c1, c2⟩ := STm.gdhTy_roize ro _ d _ (hs _) (liftC (P.cond a i)) τ (0, .var C.roTbl)
      (by rw [gdhTyRO_liftC]; exact hτ) (by simp [STm.gdhTy, gdhCtx])
    obtain ⟨o1, o2⟩ := STm.gdhTy_roize ro _ d _ (hs _) (liftC (P.out a i)) .clean _
      (by rw [gdhTyRO_liftC]; exact hP.out a i) c2
    obtain ⟨u1, u2⟩ := gdhTy_roUpds P ro d hP a i _ _ o2
    exact ⟨⟨τ, c1⟩, o1, u1, u2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨c | _, x⟩
    · exact hP.init ⟨c, x⟩
    · exact ⟨rfl, rfl⟩
  · rintro (a | _) i
    · exact (hthr a i).1
    · exact ⟨.clean, rfl⟩
  · rintro (a | _) i
    · exact (hthr a i).2.1
    · exact STm.gdhTy_tblVal d _ _ _ _ .clean
        (STm.gdhTy_tblUpsert d _ _ _ _ _ .clean (by simp [STm.gdhTy, gdhCtx]) rfl (hs _ _)) rfl
  · rintro (a | _) i ⟨c | ⟨⟩, x⟩ u hu
    · exact ⟨.clean, (hthr a i).2.2.1 ⟨c, x⟩ u hu, rfl⟩
    · cases hu
      refine ⟨.tbl, (hthr a i).2.2.2, ?_⟩
      rw [show (⟨.inr (), x⟩ : CRef C.withTbl) = C.roTbl from rfl, gdhCtx_roTbl]
      rfl
    · cases hu
    · cases hu
      refine ⟨.tbl, STm.gdhTy_tblUpsert d _ _ _ _ _ .clean (by simp [STm.gdhTy, gdhCtx]) rfl
        (hs _ _), ?_⟩
      rw [show (⟨.inr (), x⟩ : CRef C.withTbl) = C.roTbl from rfl, gdhCtx_roTbl]
      rfl

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

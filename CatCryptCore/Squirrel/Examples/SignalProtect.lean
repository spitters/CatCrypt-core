/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalGdh
public import CatCryptCore.Squirrel.State.ROProtect
public import CatCryptCore.Squirrel.State.HistOrder

/-!
# Signal's symbolic table at protected keys

The protected-key invariant of the symbolic run (`SqProtoS.protSt_symStoreOf`) at Signal's
rewritten cut at the oracle, `signalReplRO`. Its conditions are checked on the terms of Signal:

* the key discipline (`STm.keyChk`): every key of a site of the oracle is a Diffie-Hellman value
  without site and variable (the `x3dh` sites of block 1), the first component of the record of
  block 1 (the session key, at the first site of a later block), or an earlier site of the chain;
* the records of block 1, the only cells whose type is not clean, are updated by a pair whose
  first component is the `x3dh` site (`sigRepl_cellForm`), and the blocks that read them run after
  block 1 of their session (`sig_dep_chain`, `sigRepl_hDep`);
* the labels of the `x3dh` sites have the value `g^(ab)` of the pair as their first
  Diffie-Hellman component (`sigRepl_hK`): Alice's `dhE(pk(spk[i]), ikA[i])` after the rewrite, and
  Bob's `dhD(fst input, spk[i])` by his check `fst input = pk(ikA[i])` and `dh (g^x) y = dh (g^y) x`.

The checks are computed on the blocks of `signalSqR` by kernel reduction and carried to the
rewritten cut along the cut and the replacement (`STm.keyChk_replace`, `STm.roKeyVars_replace`,
`STm.kcLabels_replace`). The gap Diffie-Hellman formula says that no hash query has a protected
input, so the invariant holds along every reachable history with the formula at every entry
(`sig_protSt`), and a hash query that reveals a secret answer has the value `g^(ab)` of a pair as
its first Diffie-Hellman component (`sigRevealDH`).

## Main results

* `STm.hashSubs_noRO_of_secTy`, `STm.keyChk_replace`, `STm.roKeyVars_replace`,
  `STm.kcLabels_replace` — typed terms without sites, and the site conditions under a
  replacement.
* `SignalAuth.sig_tmOK`, `sig_keyChk_rec`, `sig_rec1_alice`, `sig_rec1_bob` — the site conditions
  of the blocks of Signal.
* `SignalAuth.sigRepl_keyChk`, `sigRepl_cellForm`, `sigRepl_keyVars`, `sigRepl_kcLabels` — the
  site conditions of the rewritten cut.
* `SignalAuth.sig_dep_succ`, `SignalAuth.sig_dep_chain`, `SignalAuth.sigRepl_hDep` — the blocks of a
  session run in order.
* `SignalAuth.sigRepl_hK` — the keys of the `x3dh` sites are protected.
* `SignalAuth.sig_protSt` — **Signal's symbolic table at protected keys**.
* `SignalAuth.sigRevealDH` — the condition `SigRevealDH` of Signal's authentication.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

namespace SymMsg

/-- The first projection of a lifted message is the lift of its first projection. -/
theorem lift_fst {N : NameSig} {D : Type} (m : Msg N D) : (lift m).fst = lift m.fst := by
  cases m <;> rfl

/-- The second projection of a lifted message is the lift of its second projection. -/
theorem lift_snd {N : NameSig} {D : Type} (m : Msg N D) : (lift m).snd = lift m.snd := by
  cases m <;> rfl

end SymMsg

namespace STm

variable {N : NameSig} {F : FunSig N} {V : Type} {A : ActSig} {q : ℕ}

/-- A typed term whose site number does not move has no site of the oracle. -/
theorem hashSubs_noRO_of_secTy (d : ROSpot N F A q) (b : A.Act ⊕ Unit)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (t : STm N F V) :
    ∀ j τ, t.secTy d b sec kc labs Γ j = some (τ, j) → ∀ e ∈ t.hashSubs, d.isRO e.1 = false := by
  induction t with
  | fn f t ih =>
    intro j τ h e he
    simp only [secTy, Option.bind_eq_some_iff] at h
    obtain ⟨⟨τ₀, j₀⟩, h1, h2⟩ := h
    simp only at h2
    split_ifs at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ih _ _ h1 e he
  | hash h t k iht ihk =>
    intro j τ hh e he
    simp only [secTy, Option.bind_eq_some_iff] at hh
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, h3⟩ := hh
    have l1 := (secTy_le d b sec kc labs Γ t j τ₁ j₁ h1).1
    have l2 := (secTy_le d b sec kc labs Γ k j₁ τ₂ j₂ h2).1
    simp only at h3
    have hro : d.isRO h = false := by
      by_contra hr
      simp only [Bool.not_eq_false] at hr
      simp only [hr, ite_true] at h3
      revert h3
      split_ifs <;> intro h3 <;>
        first
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨-, h4⟩ := h3; omega)
        | simp at h3
    simp only [hro, Bool.false_eq_true, ite_false] at h3
    split_ifs at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, h4⟩ := h3
    have e1 : j₁ = j := by omega
    rw [e1] at h1 h2
    rw [h4] at h2
    rcases List.mem_cons.mp he with rfl | he
    · exact hro
    · rcases List.mem_append.mp he with he | he
      · exact iht _ _ h1 e he
      · exact ihk _ _ h2 e he
  | pair t u iht ihu =>
    intro j τ h e he
    simp only [secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, h3⟩ := h
    simp only [Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    have l1 := (secTy_le d b sec kc labs Γ t _ τ₁ j₁ h1).1
    have l2 := (secTy_le d b sec kc labs Γ u j₁ τ₂ _ h2).1
    have e1 : j₁ = j₂ := by omega
    subst e1
    rcases List.mem_append.mp he with he | he
    · exact iht _ _ h1 e he
    · exact ihu _ _ h2 e he
  | fst t ih =>
    intro j τ h e he
    simp only [secTy, Option.map_eq_some_iff] at h
    obtain ⟨⟨τ₀, j₀⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ih _ _ h1 e he
  | snd t ih =>
    intro j τ h e he
    simp only [secTy, Option.map_eq_some_iff] at h
    obtain ⟨⟨τ₀, j₀⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ih _ _ h1 e he
  | ite c t u ihc iht ihu =>
    intro j τ h e he
    simp only [secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, ⟨τ₃, j₃⟩, h3, τ₀, -, h4⟩ := h
    simp only [Prod.mk.injEq] at h4
    obtain ⟨-, rfl⟩ := h4
    have l1 := (secTy_le d b sec kc labs Γ c _ τ₁ j₁ h1).1
    have l2 := (secTy_le d b sec kc labs Γ t j₁ τ₂ j₂ h2).1
    have l3 := (secTy_le d b sec kc labs Γ u j₂ τ₃ _ h3).1
    have e1 : j₁ = j₃ := by omega
    have e2 : j₂ = j₃ := by omega
    subst e1 e2
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact ihc _ _ h1 e he
      · exact iht _ _ h2 e he
    · exact ihu _ _ h3 e he
  | eq t u iht ihu =>
    intro j τ h e he
    simp only [secTy, Option.bind_eq_some_iff] at h
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, h3⟩ := h
    simp only at h3
    split_ifs at h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, rfl⟩ := h3
    have l1 := (secTy_le d b sec kc labs Γ t _ τ₁ j₁ h1).1
    have l2 := (secTy_le d b sec kc labs Γ u j₁ τ₂ _ h2).1
    have e1 : j₁ = j₂ := by omega
    subst e1
    rcases List.mem_append.mp he with he | he
    · exact iht _ _ h1 e he
    · exact ihu _ _ h2 e he
  | _ => intro j τ h e he; simp [hashSubs] at he

/-- A term without site of the oracle keeps the key discipline. -/
theorem keyChk_of_noRO (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (Γ : V → SecTy)
    (t : STm N F V) (h : ∀ e ∈ t.hashSubs, d.isRO e.1 = false) : t.keyChk d labs Γ = true :=
  List.all_eq_true.mpr fun e he => by simp [h e he]

variable (old new : STm N F V)

/-- The hash subterms of a replacement by a term without hash of a term that is no hash. -/
theorem hashSubs_replace (hold : old.hashSubs = []) (hnew : new.hashSubs = []) (t : STm N F V) :
    (STm.replace old new t).hashSubs =
      t.hashSubs.map fun e => (e.1, STm.replace old new e.2.1, STm.replace old new e.2.2) := by
  induction t <;> simp only [replace] <;> split_ifs with ht <;>
    first
    | (rw [← ht] at hold; rw [hnew, hold]; rfl)
    | simp_all [hashSubs]

/-- A replacement of a term without site by a term without site keeps the sites. -/
theorem siteFree_replace (d : ROSpot N F A q) (hold : old.siteFree d = true)
    (hnew : new.siteFree d = true) (t : STm N F V) :
    (STm.replace old new t).siteFree d = t.siteFree d := by
  induction t <;> simp only [replace] <;> split_ifs with ht <;>
    first
    | (rw [← ht] at hold; rw [hnew, hold])
    | simp_all [siteFree]

/-- A replacement of a term without variable by a term without variable keeps the variables. -/
theorem noVar_replace (hold : old.noVar = true) (hnew : new.noVar = true) (t : STm N F V) :
    (STm.replace old new t).noVar = t.noVar := by
  induction t <;> simp only [replace] <;> split_ifs with ht <;>
    first
    | (rw [← ht] at hold; rw [hnew, hold])
    | simp_all [noVar]

/-- A term replaced at its root is the replacement. -/
theorem replace_root (t : STm N F V) : STm.replace t new t = new := by
  cases t <;> simp [replace]

/-- A replacement by a term that is no variable of a term that is no variable is no variable. -/
theorem replace_ne_var (hnewv : ∀ r, new ≠ .var r) (u : STm N F V) (hu : ∀ r, u ≠ .var r) :
    ∀ r, STm.replace old new u ≠ .var r := by
  intro r
  cases u <;> simp only [replace] <;> split_ifs <;> simp_all

/-- The first projection of a term that is no variable is no key form. -/
theorem keyForm_fst_of_ne_var (d : ROSpot N F A q) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (u : STm N F V) (hu : ∀ r, u ≠ .var r) : (STm.fst u).keyForm d labs Γ = false
        := by
  cases u <;> simp_all [keyForm]

/-- A replacement of a term that is no variable and no key form by one of the same shape keeps
the key forms. -/
theorem keyForm_replace (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (Γ : V → SecTy)
    (hold : old.keyForm d labs Γ = false) (hnew : new.keyForm d labs Γ = false)
    (holdv : ∀ r, old ≠ .var r) (hnewv : ∀ r, new ≠ .var r)
    (hsh : new.labShape = old.labShape) (k : STm N F V) :
    (STm.replace old new k).keyForm d labs Γ = k.keyForm d labs Γ := by
  by_cases hk : k = old
  · subst hk
    rw [replace_root, hnew, hold]
  · cases k with
    | fst u =>
      rw [show STm.replace old new (.fst u) = .fst (STm.replace old new u) by simp [replace, hk]]
      by_cases hu : u = old
      · subst hu
        rw [replace_root, keyForm_fst_of_ne_var d labs Γ _ hnewv,
          keyForm_fst_of_ne_var d labs Γ _ holdv]
      · by_cases hv : ∃ r, u = .var r
        · obtain ⟨r, rfl⟩ := hv
          simp only [replace, hu, ite_false]
        · simp only [not_exists] at hv
          rw [keyForm_fst_of_ne_var d labs Γ _ (replace_ne_var old new hnewv u hv),
            keyForm_fst_of_ne_var d labs Γ _ hv]
    | hash h t k' =>
      simp [replace, hk, keyForm, secLab, labShape_replace old new hsh]
    | _ => simp [replace, hk, keyForm]

/-- A replacement of a term without hash, site, variable and key form, that is no variable, by
one of the same kind and shape keeps the key discipline. -/
theorem keyChk_replace (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (Γ : V → SecTy)
    (hold : old.hashSubs = []) (hnew : new.hashSubs = []) (hos : old.siteFree d = true)
    (hns : new.siteFree d = true) (hov : old.noVar = true) (hnv : new.noVar = true)
    (hok : old.keyForm d labs Γ = false) (hnk : new.keyForm d labs Γ = false)
    (holdv : ∀ r, old ≠ .var r) (hnewv : ∀ r, new ≠ .var r) (hsh : new.labShape = old.labShape)
    (t : STm N F V) : (STm.replace old new t).keyChk d labs Γ = t.keyChk d labs Γ := by
  simp only [keyChk, hashSubs_replace old new hold hnew t, List.all_map, Function.comp_def,
    siteFree_replace old new d hos hns, noVar_replace old new hov hnv,
    keyForm_replace old new d labs Γ hok hnk holdv hnewv hsh]

/-- The variable of a key `fst (var r)`. -/
def keyVar : STm N F V → Option V
  | .fst (.var r) => some r
  | _ => none

/-- The variables of the keys `fst (var r)` of the sites of the oracle of a term. -/
def roKeyVars (d : ROSpot N F A q) (t : STm N F V) : List V :=
  t.hashSubs.filterMap fun e => if d.isRO e.1 then keyVar e.2.2 else none

/-- The labels of the sites of the oracle of a term with the label of a secret site, a label
and a key without site and a key without variable. -/
def kcLabels (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (t : STm N F V) :
    List (STm N F V) :=
  t.hashSubs.filterMap fun e =>
    if d.isRO e.1 && secLab labs e.1 e.2.1 && e.2.1.siteFree d && e.2.2.siteFree d && e.2.2.noVar
    then some e.2.1 else none

theorem mem_roKeyVars (d : ROSpot N F A q) {t : STm N F V} {e : F.Hs × STm N F V × STm N F V}
    (he : e ∈ t.hashSubs) (hro : d.isRO e.1 = true) {r : V} (hr : e.2.2 = .fst (.var r)) :
    r ∈ t.roKeyVars d :=
  List.mem_filterMap.mpr ⟨e, he, by simp [hro, hr, keyVar]⟩

theorem mem_kcLabels (d : ROSpot N F A q) (labs : F.Hs → List LabShape) {t : STm N F V}
    {e : F.Hs × STm N F V × STm N F V} (he : e ∈ t.hashSubs) (hro : d.isRO e.1 = true)
    (hl : secLab labs e.1 e.2.1 = true) (h1 : e.2.1.siteFree d = true)
    (h2 : e.2.2.siteFree d = true) (h3 : e.2.2.noVar = true) : e.2.1 ∈ t.kcLabels d labs :=
  List.mem_filterMap.mpr ⟨e, he, by simp [hro, hl, h1, h2, h3]⟩

/-- A replacement of a term that is neither a variable nor the first projection of one, by such
a term, keeps the variable of a key. -/
theorem keyVar_replace (holdv : ∀ r, old ≠ .var r) (hnewv : ∀ r, new ≠ .var r)
    (holdf : ∀ r, old ≠ .fst (.var r)) (hnewf : ∀ r, new ≠ .fst (.var r)) (k : STm N F V) :
    (STm.replace old new k).keyVar = k.keyVar := by
  by_cases hk : k = old
  · subst hk
    rw [replace_root]
    cases hn : new with
    | fst u => cases u <;> first | exact absurd hn (hnewf _) | (cases k <;> simp_all [keyVar])
    | _ => cases k <;> simp_all [keyVar]
  · cases k with
    | fst u =>
      rw [show STm.replace old new (.fst u) = .fst (STm.replace old new u) by simp [replace, hk]]
      by_cases hv : ∃ r, u = .var r
      · obtain ⟨r, rfl⟩ := hv
        have hu : ¬ STm.var r = old := fun h => holdv r h.symm
        simp only [replace, hu, ite_false]
      · simp only [not_exists] at hv
        have h' := replace_ne_var old new hnewv u hv
        cases hu : STm.replace old new u <;> cases u <;> simp_all [keyVar]
    | _ => simp [replace, hk, keyVar]

theorem roKeyVars_replace (d : ROSpot N F A q) (hold : old.hashSubs = [])
    (hnew : new.hashSubs = []) (holdv : ∀ r, old ≠ .var r) (hnewv : ∀ r, new ≠ .var r)
    (holdf : ∀ r, old ≠ .fst (.var r)) (hnewf : ∀ r, new ≠ .fst (.var r)) (t : STm N F V) :
    (STm.replace old new t).roKeyVars d = t.roKeyVars d := by
  simp only [roKeyVars, hashSubs_replace old new hold hnew t, List.filterMap_map,
    Function.comp_def, keyVar_replace old new holdv hnewv holdf hnewf]

theorem kcLabels_replace (d : ROSpot N F A q) (labs : F.Hs → List LabShape)
    (hold : old.hashSubs = []) (hnew : new.hashSubs = []) (hos : old.siteFree d = true)
    (hns : new.siteFree d = true) (hov : old.noVar = true) (hnv : new.noVar = true)
    (hsh : new.labShape = old.labShape) (t : STm N F V) :
    (STm.replace old new t).kcLabels d labs = (t.kcLabels d labs).map (STm.replace old new) := by
  simp only [kcLabels, hashSubs_replace old new hold hnew t, List.filterMap_map,
    Function.comp_def, siteFree_replace old new d hos hns, noVar_replace old new hov hnv, secLab,
    labShape_replace old new hsh, List.map_filterMap]
  congr 1
  funext e
  split <;> rename_i hc <;> simp only [hc, ite_true, ite_false, Option.map_some, Option.map_none,
    Bool.false_eq_true]

theorem roKeyVars_of_noRO (d : ROSpot N F A q) (t : STm N F V)
    (h : ∀ e ∈ t.hashSubs, d.isRO e.1 = false) : t.roKeyVars d = [] := by
  simp only [roKeyVars, List.filterMap_eq_nil_iff]
  intro e he
  simp [h e he]

theorem kcLabels_of_noRO (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (t : STm N F V)
    (h : ∀ e ∈ t.hashSubs, d.isRO e.1 = false) : t.kcLabels d labs = [] := by
  simp only [kcLabels, List.filterMap_eq_nil_iff]
  intro e he
  simp [h e he]

theorem hashSubs_tblFound : ∀ (k : ℕ) (c u : STm N F V), c.hashSubs = [] → u.hashSubs = [] →
    (tblFound k c u).hashSubs = []
  | 0, _, _, _, _ => rfl
  | k + 1, c, u, hc, hu => by
    have h' : (STm.snd (STm.snd c)).hashSubs = [] := hc
    simp [tblFound, hashSubs, hc, hu, hashSubs_tblFound k _ u h' hu]

theorem hashSubs_tblVal : ∀ (k : ℕ) (c u : STm N F V), c.hashSubs = [] → u.hashSubs = [] →
    (tblVal k c u).hashSubs = []
  | 0, _, _, _, _ => rfl
  | k + 1, c, u, hc, hu => by
    have h' : (STm.snd (STm.snd c)).hashSubs = [] := hc
    simp [tblVal, hashSubs, hc, hu, hashSubs_tblVal k _ u h' hu]

theorem keyChk_of_hashSubs_nil (d : ROSpot N F A q) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (t : STm N F V) (h : t.hashSubs = []) : t.keyChk d labs Γ = true := by
  simp [keyChk, h]

theorem roKeyVars_of_hashSubs_nil (d : ROSpot N F A q) (t : STm N F V) (h : t.hashSubs = []) :
    t.roKeyVars d = [] := by
  simp [roKeyVars, h]

theorem kcLabels_of_hashSubs_nil (d : ROSpot N F A q) (labs : F.Hs → List LabShape)
    (t : STm N F V) (h : t.hashSubs = []) : t.kcLabels d labs = [] := by
  simp [kcLabels, h]

/-- A replacement by a term of a term without hash distributes over a pair with a hash. -/
theorem replace_pair_hash (hold : old.hashSubs = []) (h : F.Hs) (t k u : STm N F V) :
    STm.replace old new (.pair (.hash h t k) u) =
      .pair (.hash h (STm.replace old new t) (STm.replace old new k)) (STm.replace old new u) := by
  have h1 : STm.pair (.hash h t k) u ≠ old := fun he => by
    rw [← he] at hold
    simp [hashSubs] at hold
  have h2 : STm.hash h t k ≠ old := fun he => by
    rw [← he] at hold
    simp [hashSubs] at hold
  simp only [replace, h1, h2, ite_false]

end STm

namespace Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The flow of Signal at the syntactic interpretations. -/
local notation "SFl" => signalFlow n m V D (synI n m V D) (synH n m V D) pm

/-- The record cell of block 1 of the session `x` of the role `r`. -/
def sigRec1 (r : SRole) (x : Fin n × Fin m) : CRef (SFl).cellsP :=
  ⟨.inl (.inl r), (x, ⟨1, by
    rcases r with o | o | _ <;>
      first
      | exact (by decide : 1 < 6)
      | exact (by decide : 1 < 7)
      | exact (by decide : 1 < 2)⟩)⟩

/-- The first Diffie-Hellman value of the label of the `x3dh` site of block 1 of a role in
`signalSqR`: Alice's `dhE(fst input, ikA[i])`, Bob's `dhD(fst input, spk[i])`. -/
def sigDh1 (r : SRole) (x : Fin n × Fin m) :
    STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP) :=
  match r with
  | .alice _ => .hash SHs.dhE (.fst .input) (.name (.inl SSym.ikA) x.1)
  | .bob _ => .hash SHs.dhD (.fst .input) (.name (.inl SSym.spk) x.1)
  | .leak => .bool false

/-- The blocks of Signal whose condition decrypts: Alice's block 4 and Bob's blocks 2, 3, 4, 6. -/
def sigDecBlk : SRole → ℕ → Bool
  | .alice _, 4 => true
  | .bob _, 2 => true
  | .bob _, 3 => true
  | .bob _, 4 => true
  | .bob _, 6 => true
  | _, _ => false

/-- The blocks of Signal whose output encrypts: Alice's blocks 2, 3, 5 and Bob's block 5. -/
def sigEncBlk : SRole → ℕ → Bool
  | .alice _, 2 => true
  | .alice _, 3 => true
  | .alice _, 5 => true
  | .bob _, 5 => true
  | _, _ => false

/-- The condition of Alice's `get` block with a one-time prekey has no hash. -/
theorem sig_get_cond_hashSubs (i : Fin n) (j : Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice true, aliceGetBlk true⟩ (i, j)).hashSubs = [] := by
  simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescT.toSqST,
    FlowDescT.condB, FlowDescT.getOK, FlowDescT.getAt]
  unfold FlowDescT.subT
  simp [STm.tblFound_bind, STm.mapSig_tblFound, STm.mapSig, STm.bind, FlowDescP.phTest,
    FlowDescP.phaseAt, Block.guard, STm.conj, FlowDescT.cellT, FlowDescP.emb, sigMap, pkT, ikBT,
    aliceGetBlk_val, FlowDesc.blkAt, aliceBlk_get_checks, STm.hashSubs]
  exact STm.hashSubs_tblFound _ _ _ rfl rfl

/-- The terms of the instances of Signal of a role and variant, as a Boolean family: the key
discipline, the keys `fst (var r)` and the labels of the sites with keys without site and
variable, of the conditions and outputs. -/
def SigTmOK (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) : Prop :=
  ((signalSqR n m V K q D I H pm).cond a x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true ∧
    ((signalSqR n m V K q D I H pm).out a x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true ∧
    ((signalSqR n m V K q D I H pm).cond a x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk a.1 a.2.val then [sigRec1 n m V D pm a.1 x] else []) ∧
    ((signalSqR n m V K q D I H pm).out a x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigEncBlk a.1 a.2.val then [sigRec1 n m V D pm a.1 x] else []) ∧
    ((signalSqR n m V K q D I H pm).cond a x).kcLabels (sigRO n m V K q D I H cap) sigLabs = [] ∧
    ((signalSqR n m V K q D I H pm).out a x).kcLabels (sigRO n m V K q D I H cap) sigLabs = []

/-- Alice's instances without a one-time prekey keep the key discipline in their conditions. -/
theorem sig_keyChk_cond_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice false, b⟩ x).keyChk (sigRO n m V K q D I H cap)
        sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey keep the key discipline in their outputs. -/
theorem sig_keyChk_out_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.alice false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey read the record of block 1 at the keys of their
conditions. -/
theorem sig_roKeyVars_cond_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin
    m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.alice false) b.val then [sigRec1 n m V D pm (.alice false) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey read the record of block 1 at the keys of their
outputs. -/
theorem sig_roKeyVars_out_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin
    m) :
    ((signalSqR n m V K q D I H pm).out ⟨.alice false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigEncBlk (.alice false) b.val then [sigRec1 n m V D pm (.alice false) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey have no key without site and variable in their
conditions. -/
theorem sig_kcLabels_cond_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin
    m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey have no key without site and variable in their
outputs. -/
theorem sig_kcLabels_out_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.alice false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances with a one-time prekey keep the key discipline in their conditions. -/
theorem sig_keyChk_cond_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  obtain ⟨i, j⟩ := x
  by_cases hb : b = aliceGetBlk true
  · subst hb
    exact STm.keyChk_of_hashSubs_nil _ _ _ _ (sig_get_cond_hashSubs n m V K q D I H pm i j)
  · cases pm <;> fin_cases b <;> first | exact absurd rfl hb | rfl

/-- Alice's instances with a one-time prekey keep the key discipline in their outputs. -/
theorem sig_keyChk_out_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.alice true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances with a one-time prekey read the record of block 1 at the keys of their
conditions. -/
theorem sig_roKeyVars_cond_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.alice true) b.val then [sigRec1 n m V D pm (.alice true) x] else []) := by
  obtain ⟨i, j⟩ := x
  by_cases hb : b = aliceGetBlk true
  · subst hb
    rw [STm.roKeyVars_of_hashSubs_nil _ _ (sig_get_cond_hashSubs n m V K q D I H pm i j)]
    rfl
  · cases pm <;> fin_cases b <;> first | exact absurd rfl hb | rfl

/-- Alice's instances with a one-time prekey read the record of block 1 at the keys of their
outputs. -/
theorem sig_roKeyVars_out_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.alice true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigEncBlk (.alice true) b.val then [sigRec1 n m V D pm (.alice true) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances with a one-time prekey have no key without site and variable in their
conditions. -/
theorem sig_kcLabels_cond_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.alice true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  obtain ⟨i, j⟩ := x
  by_cases hb : b = aliceGetBlk true
  · subst hb
    exact STm.kcLabels_of_hashSubs_nil _ _ _ (sig_get_cond_hashSubs n m V K q D I H pm i j)
  · cases pm <;> fin_cases b <;> first | exact absurd rfl hb | rfl

/-- Alice's instances with a one-time prekey have no key without site and variable in their
outputs. -/
theorem sig_kcLabels_out_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.alice true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm <;> fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_keyChk_cond_bob_false_fresh (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H SPay.fresh).cond ⟨.bob false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D SPay.fresh) = true := by
  fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_keyChk_cond_bob_false_env (uid : Fin n → Bool → D) (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H (SPay.env uid)).cond ⟨.bob false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D (SPay.env uid)) = true := by
  fin_cases b <;> rfl

/-- Bob's instances without a one-time prekey keep the key discipline in their conditions. -/
theorem sig_keyChk_cond_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.bob false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm with
  | fresh => exact sig_keyChk_cond_bob_false_fresh cap b x
  | env uid => exact sig_keyChk_cond_bob_false_env uid cap b x

/-- Bob's instances without a one-time prekey keep the key discipline in their outputs. -/
theorem sig_keyChk_out_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.bob false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_roKeyVars_cond_bob_false_fresh (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H SPay.fresh).cond ⟨.bob false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.bob false) b.val then [sigRec1 n m V D SPay.fresh (.bob false) x] else []) := by
  fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_roKeyVars_cond_bob_false_env (uid : Fin n → Bool → D) (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H (SPay.env uid)).cond ⟨.bob false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.bob false) b.val then [sigRec1 n m V D (SPay.env uid) (.bob false) x] else []) := by
  fin_cases b <;> rfl

/-- Bob's instances without a one-time prekey read the record of block 1 at the keys of their
conditions. -/
theorem sig_roKeyVars_cond_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.bob false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.bob false) b.val then [sigRec1 n m V D pm (.bob false) x] else []) := by
  cases pm with
  | fresh => exact sig_roKeyVars_cond_bob_false_fresh cap b x
  | env uid => exact sig_roKeyVars_cond_bob_false_env uid cap b x

/-- Bob's instances without a one-time prekey read the record of block 1 at the keys of their
outputs. -/
theorem sig_roKeyVars_out_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.bob false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigEncBlk (.bob false) b.val then [sigRec1 n m V D pm (.bob false) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_kcLabels_cond_bob_false_fresh (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H SPay.fresh).cond ⟨.bob false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_kcLabels_cond_bob_false_env (uid : Fin n → Bool → D) (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H (SPay.env uid)).cond ⟨.bob false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  fin_cases b <;> rfl

/-- Bob's instances without a one-time prekey have no key without site and variable in their
conditions. -/
theorem sig_kcLabels_cond_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.bob false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm with
  | fresh => exact sig_kcLabels_cond_bob_false_fresh cap b x
  | env uid => exact sig_kcLabels_cond_bob_false_env uid cap b x

/-- Bob's instances without a one-time prekey have no key without site and variable in their
outputs. -/
theorem sig_kcLabels_out_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.bob false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm <;> fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_keyChk_cond_bob_true_fresh (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H SPay.fresh).cond ⟨.bob true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D SPay.fresh) = true := by
  fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_keyChk_cond_bob_true_env (uid : Fin n → Bool → D) (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H (SPay.env uid)).cond ⟨.bob true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D (SPay.env uid)) = true := by
  fin_cases b <;> rfl

/-- Bob's instances with a one-time prekey keep the key discipline in their conditions. -/
theorem sig_keyChk_cond_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.bob true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm with
  | fresh => exact sig_keyChk_cond_bob_true_fresh cap b x
  | env uid => exact sig_keyChk_cond_bob_true_env uid cap b x

/-- Bob's instances with a one-time prekey keep the key discipline in their outputs. -/
theorem sig_keyChk_out_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.bob true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_roKeyVars_cond_bob_true_fresh (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H SPay.fresh).cond ⟨.bob true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.bob true) b.val then [sigRec1 n m V D SPay.fresh (.bob true) x] else []) := by
  fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_roKeyVars_cond_bob_true_env (uid : Fin n → Bool → D) (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H (SPay.env uid)).cond ⟨.bob true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.bob true) b.val then [sigRec1 n m V D (SPay.env uid) (.bob true) x] else []) := by
  fin_cases b <;> rfl

/-- Bob's instances with a one-time prekey read the record of block 1 at the keys of their
conditions. -/
theorem sig_roKeyVars_cond_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.bob true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.bob true) b.val then [sigRec1 n m V D pm (.bob true) x] else []) := by
  cases pm with
  | fresh => exact sig_roKeyVars_cond_bob_true_fresh cap b x
  | env uid => exact sig_roKeyVars_cond_bob_true_env uid cap b x

/-- Bob's instances with a one-time prekey read the record of block 1 at the keys of their
outputs. -/
theorem sig_roKeyVars_out_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.bob true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigEncBlk (.bob true) b.val then [sigRec1 n m V D pm (.bob true) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_kcLabels_cond_bob_true_fresh (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H SPay.fresh).cond ⟨.bob true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  fin_cases b <;> rfl

variable {n m V K q D I H} in
theorem sig_kcLabels_cond_bob_true_env (uid : Fin n → Bool → D) (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H (SPay.env uid)).cond ⟨.bob true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  fin_cases b <;> rfl

/-- Bob's instances with a one-time prekey have no key without site and variable in their
conditions. -/
theorem sig_kcLabels_cond_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.bob true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm with
  | fresh => exact sig_kcLabels_cond_bob_true_fresh cap b x
  | env uid => exact sig_kcLabels_cond_bob_true_env uid cap b x

/-- Bob's instances with a one-time prekey have no key without site and variable in their
outputs. -/
theorem sig_kcLabels_out_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.bob true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
        sigLabs = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak keep the key discipline in their conditions. -/
theorem sig_keyChk_cond_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.leak, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak keep the key discipline in their outputs. -/
theorem sig_keyChk_out_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.leak, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs
      (sigΓ n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak read the record of block 1 at the keys of their conditions. -/
theorem sig_roKeyVars_cond_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.leak, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigDecBlk (.leak) b.val then [sigRec1 n m V D pm (.leak) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak read the record of block 1 at the keys of their outputs. -/
theorem sig_roKeyVars_out_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.leak, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) =
      (bif sigEncBlk (.leak) b.val then [sigRec1 n m V D pm (.leak) x] else []) := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak have no key without site and variable in their conditions. -/
theorem sig_kcLabels_cond_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond ⟨.leak, b⟩ x).kcLabels (sigRO n m V K q D I H cap) sigLabs =
        [] := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak have no key without site and variable in their outputs. -/
theorem sig_kcLabels_out_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).out ⟨.leak, b⟩ x).kcLabels (sigRO n m V K q D I H cap) sigLabs =
        [] := by
  cases pm <;> fin_cases b <;> rfl

/-- **The site conditions of the conditions and outputs of Signal.** -/
theorem sig_tmOK (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    SigTmOK n m V K q D I H pm cap a x := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _
  · cases o
    · exact ⟨sig_keyChk_cond_alice_false .., sig_keyChk_out_alice_false ..,
        sig_roKeyVars_cond_alice_false .., sig_roKeyVars_out_alice_false ..,
        sig_kcLabels_cond_alice_false .., sig_kcLabels_out_alice_false ..⟩
    · exact ⟨sig_keyChk_cond_alice_true .., sig_keyChk_out_alice_true ..,
        sig_roKeyVars_cond_alice_true .., sig_roKeyVars_out_alice_true ..,
        sig_kcLabels_cond_alice_true .., sig_kcLabels_out_alice_true ..⟩
  · cases o
    · exact ⟨sig_keyChk_cond_bob_false .., sig_keyChk_out_bob_false ..,
        sig_roKeyVars_cond_bob_false .., sig_roKeyVars_out_bob_false ..,
        sig_kcLabels_cond_bob_false .., sig_kcLabels_out_bob_false ..⟩
    · exact ⟨sig_keyChk_cond_bob_true .., sig_keyChk_out_bob_true ..,
        sig_roKeyVars_cond_bob_true .., sig_roKeyVars_out_bob_true ..,
        sig_kcLabels_cond_bob_true .., sig_kcLabels_out_bob_true ..⟩
  · exact ⟨sig_keyChk_cond_leak .., sig_keyChk_out_leak .., sig_roKeyVars_cond_leak ..,
      sig_roKeyVars_out_leak .., sig_kcLabels_cond_leak .., sig_kcLabels_out_leak ..⟩

/-- The recorded term of an instance of Signal over the cells, with answer symbols. -/
noncomputable def sigRecU (a : (sActs n m).Act) (x : Fin n × Fin m) :
    STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP) :=
  (((SFl).T.recTm a x).bind fun r => .var ((SFl).emb r)).mapSig (sigMap n m V K q D I H)

/-- The recorded term of Alice's `get` block with a one-time prekey has no hash. -/
theorem sig_get_rec_hashSubs (i : Fin n) (j : Fin m) :
    (sigRecU n m V K q D I H pm ⟨.alice true, aliceGetBlk true⟩ (i, j)).hashSubs = [] := by
  simp only [sigRecU, FlowDescT.recTm, FlowDescT.getAt]
  unfold FlowDescT.subT
  simp [STm.tblVal_bind, STm.mapSig_tblVal, STm.mapSig, STm.bind, FlowDescT.cellT,
    FlowDescP.emb, sigMap, pkT, ikBT, aliceGetBlk_val]
  exact STm.hashSubs_tblVal _ _ _ rfl rfl

/-- Alice's instances without a one-time prekey keep the key discipline in their records. -/
theorem sig_keyChk_rec_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.alice false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ
        n m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey have no key `fst (var r)` in their records. -/
theorem sig_roKeyVars_rec_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin
    m) :
    (sigRecU n m V K q D I H pm ⟨.alice false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- Alice's instances without a one-time prekey have no key without site and variable in their
records outside block 1. -/
theorem sig_kcLabels_rec_alice_false (cap : ℕ) (b : Fin (sLen (.alice false))) (x : Fin n × Fin m) :
    b.val ≠ 1 → (sigRecU n m V K q D I H pm ⟨.alice false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
      sigLabs = [] := by
  intro h1
  cases pm <;> fin_cases b <;> first | rfl | exact absurd rfl h1

/-- Alice's instances with a one-time prekey keep the key discipline in their records. -/
theorem sig_keyChk_rec_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.alice true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ
        n m V D pm) = true := by
  obtain ⟨i, j⟩ := x
  by_cases hb : b = aliceGetBlk true
  · subst hb
    exact STm.keyChk_of_hashSubs_nil _ _ _ _ (sig_get_rec_hashSubs n m V K q D I H pm i j)
  · cases pm <;> fin_cases b <;> first | exact absurd rfl hb | rfl

/-- Alice's instances with a one-time prekey have no key `fst (var r)` in their records. -/
theorem sig_roKeyVars_rec_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.alice true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) = [] := by
  obtain ⟨i, j⟩ := x
  by_cases hb : b = aliceGetBlk true
  · subst hb
    exact STm.roKeyVars_of_hashSubs_nil _ _ (sig_get_rec_hashSubs n m V K q D I H pm i j)
  · cases pm <;> fin_cases b <;> first | exact absurd rfl hb | rfl

/-- Alice's instances with a one-time prekey have no key without site and variable in their records
outside block 1. -/
theorem sig_kcLabels_rec_alice_true (cap : ℕ) (b : Fin (sLen (.alice true))) (x : Fin n × Fin m) :
    b.val ≠ 1 → (sigRecU n m V K q D I H pm ⟨.alice true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
      sigLabs = [] := by
  obtain ⟨i, j⟩ := x
  intro h1
  by_cases hb : b = aliceGetBlk true
  · subst hb
    exact STm.kcLabels_of_hashSubs_nil _ _ _ (sig_get_rec_hashSubs n m V K q D I H pm i j)
  · cases pm <;> fin_cases b <;> first | exact absurd rfl hb | rfl | exact absurd rfl h1

/-- Bob's instances without a one-time prekey keep the key discipline in their records. -/
theorem sig_keyChk_rec_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.bob false, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ n
        m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- Bob's instances without a one-time prekey have no key `fst (var r)` in their records. -/
theorem sig_roKeyVars_rec_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.bob false, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- Bob's instances without a one-time prekey have no key without site and variable in their records
outside block 1. -/
theorem sig_kcLabels_rec_bob_false (cap : ℕ) (b : Fin (sLen (.bob false))) (x : Fin n × Fin m) :
    b.val ≠ 1 → (sigRecU n m V K q D I H pm ⟨.bob false, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
      sigLabs = [] := by
  intro h1
  cases pm <;> fin_cases b <;> first | rfl | exact absurd rfl h1

/-- Bob's instances with a one-time prekey keep the key discipline in their records. -/
theorem sig_keyChk_rec_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.bob true, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ n
        m V D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- Bob's instances with a one-time prekey have no key `fst (var r)` in their records. -/
theorem sig_roKeyVars_rec_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.bob true, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- Bob's instances with a one-time prekey have no key without site and variable in their records
outside block 1. -/
theorem sig_kcLabels_rec_bob_true (cap : ℕ) (b : Fin (sLen (.bob true))) (x : Fin n × Fin m) :
    b.val ≠ 1 → (sigRecU n m V K q D I H pm ⟨.bob true, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
      sigLabs = [] := by
  intro h1
  cases pm <;> fin_cases b <;> first | rfl | exact absurd rfl h1

/-- The instances of the leak keep the key discipline in their records. -/
theorem sig_keyChk_rec_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.leak, b⟩ x).keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ n m V
        D pm) = true := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak have no key `fst (var r)` in their records. -/
theorem sig_roKeyVars_rec_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm ⟨.leak, b⟩ x).roKeyVars (sigRO n m V K q D I H cap) = [] := by
  cases pm <;> fin_cases b <;> rfl

/-- The instances of the leak have no key without site and variable in their records outside block
1. -/
theorem sig_kcLabels_rec_leak (cap : ℕ) (b : Fin (sLen (.leak))) (x : Fin n × Fin m) :
    b.val ≠ 1 → (sigRecU n m V K q D I H pm ⟨.leak, b⟩ x).kcLabels (sigRO n m V K q D I H cap)
      sigLabs = [] := by
  intro _
  cases pm <;> fin_cases b <;> rfl

/-- **Alice's record of block 1.** It is a pair whose first component is the `x3dh` site, and
its only site with a key without site and variable is that site, whose label is a pair with
Alice's first Diffie-Hellman value. -/
theorem sig_rec1_alice (cap : ℕ) (o : Bool) (x : Fin n × Fin m) :
    ∃ h t₁ k₁ u₂ rest, sigRecU n m V K q D I H pm ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩ x =
      .pair (.hash h t₁ k₁) u₂ ∧ (sigRO n m V K q D I H cap).isRO h = true ∧
      STm.secLab sigLabs h t₁ = true ∧
      (sigRecU n m V K q D I H pm ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩ x).kcLabels
        (sigRO n m V K q D I H cap) sigLabs = [.pair (sigDh1 n m V K q D I H pm (.alice o) x) rest]
            := by
  cases pm <;> cases o <;> exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩

/-- **Bob's record of block 1.** It is a pair whose first component is the `x3dh` site, and its
only site with a key without site and variable is that site, whose label is a pair with Bob's
first Diffie-Hellman value. -/
theorem sig_rec1_bob (cap : ℕ) (o : Bool) (x : Fin n × Fin m) :
    ∃ h t₁ k₁ u₂ rest, sigRecU n m V K q D I H pm ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x =
      .pair (.hash h t₁ k₁) u₂ ∧ (sigRO n m V K q D I H cap).isRO h = true ∧
      STm.secLab sigLabs h t₁ = true ∧
      (sigRecU n m V K q D I H pm ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x).kcLabels
        (sigRO n m V K q D I H cap) sigLabs = [.pair (sigDh1 n m V K q D I H pm (.bob o) x) rest] := by
  cases pm <;> cases o <;> exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl⟩

/-- The recorded terms of Signal keep the key discipline. -/
theorem sig_keyChk_rec (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm a x).keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ n m V D pm) =
      true := by
  obtain ⟨r, b⟩ := a
  rcases r with (_ | _) | (_ | _) | _
  · exact sig_keyChk_rec_alice_false n m V K q D I H pm cap b x
  · exact sig_keyChk_rec_alice_true n m V K q D I H pm cap b x
  · exact sig_keyChk_rec_bob_false n m V K q D I H pm cap b x
  · exact sig_keyChk_rec_bob_true n m V K q D I H pm cap b x
  · exact sig_keyChk_rec_leak n m V K q D I H pm cap b x

/-- The recorded terms of Signal have no key `fst (var r)`. -/
theorem sig_roKeyVars_rec (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigRecU n m V K q D I H pm a x).roKeyVars (sigRO n m V K q D I H cap) = [] := by
  obtain ⟨r, b⟩ := a
  rcases r with (_ | _) | (_ | _) | _
  · exact sig_roKeyVars_rec_alice_false n m V K q D I H pm cap b x
  · exact sig_roKeyVars_rec_alice_true n m V K q D I H pm cap b x
  · exact sig_roKeyVars_rec_bob_false n m V K q D I H pm cap b x
  · exact sig_roKeyVars_rec_bob_true n m V K q D I H pm cap b x
  · exact sig_roKeyVars_rec_leak n m V K q D I H pm cap b x

/-- The recorded terms of Signal outside block 1 have no key without site and variable. -/
theorem sig_kcLabels_rec (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (h : a.2.val ≠ 1) :
    (sigRecU n m V K q D I H pm a x).kcLabels (sigRO n m V K q D I H cap) sigLabs = [] := by
  obtain ⟨r, b⟩ := a
  rcases r with (_ | _) | (_ | _) | _
  · exact sig_kcLabels_rec_alice_false n m V K q D I H pm cap b x h
  · exact sig_kcLabels_rec_alice_true n m V K q D I H pm cap b x h
  · exact sig_kcLabels_rec_bob_false n m V K q D I H pm cap b x h
  · exact sig_kcLabels_rec_bob_true n m V K q D I H pm cap b x h
  · exact sig_kcLabels_rec_leak n m V K q D I H pm cap b x h

/-- A record cell other than its own is not updated by an instance of Signal. -/
theorem sig_upd_rec_cell (a : (sActs n m).Act) (x : Fin n × Fin m)
    (c : (SFl).T.D.Role) (y : (SFl).cellsP.Idx (.inl (.inl c)))
    (u : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (hu : (signalSqR n m V K q D I H pm).upd a x ⟨.inl (.inl c), y⟩ = some u) :
    (⟨.inl (.inl c), y⟩ : CRef (SFl).cellsP) = sigRec n m V D pm a x := by
  by_contra hr
  have hne : ¬ (⟨.inl c, y⟩ : CRef (SFl).T.cellsT) = (SFl).T.cellB a.1 x a.2 := fun h =>
    hr (congrArg (SFl).emb h)
  simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
    FlowDescT.toSqST, ↓reduceIte, hne] at hu
  unfold FlowDescT.insUpd at hu
  split at hu
  · simp at hu
  · rename_i t _ _ _
    have hne' : ¬ (⟨.inl c, y⟩ : CRef (SFl).T.cellsT) = (SFl).T.cellT t := fun h =>
      Sum.inl_ne_inr (congrArg Sigma.fst h)
    simp [hne'] at hu

/-- The updates of Signal at cells other than the record have no site of the oracle. -/
theorem sig_upd_other_noRO (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (r : CRef (SFl).cellsP) (hr : r ≠ sigRec n m V D pm a x)
    (u : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (hu : (signalSqR n m V K q D I H pm).upd a x r = some u) :
    ∀ e ∈ u.hashSubs, (sigRO n m V K q D I H cap).isRO e.1 = false := by
  obtain ⟨τ, hτ, -⟩ := sig_upd_other n m V K q D I H pm cap a x r hr u hu 0
  exact STm.hashSubs_noRO_of_secTy _ _ _ _ _ _ u 0 τ hτ

/-- The replaced term and the replacement of Signal: no hash, no site, no variable, no key
form, neither a variable nor the first projection of one. -/
theorem sigOld_ok (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigOld n m V K q D I H pm a x).hashSubs = [] ∧
      (sigOld n m V K q D I H pm a x).siteFree (sigRO n m V K q D I H cap) = true ∧
      (sigOld n m V K q D I H pm a x).noVar = true ∧
      (sigOld n m V K q D I H pm a x).keyForm (sigRO n m V K q D I H cap) sigLabs
        (sigΓ n m V D pm) = false ∧
      (∀ r, sigOld n m V K q D I H pm a x ≠ .var r) ∧
      (∀ r, sigOld n m V K q D I H pm a x ≠ .fst (.var r)) := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigOld] <;> (try split) <;>
    exact ⟨rfl, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- The replacement of Signal: no hash, no site, no variable, no key form, neither a variable
nor the first projection of one. -/
theorem sigNew_ok (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigNew n m V K q D I H pm a x).hashSubs = [] ∧
      (sigNew n m V K q D I H pm a x).siteFree (sigRO n m V K q D I H cap) = true ∧
      (sigNew n m V K q D I H pm a x).noVar = true ∧
      (sigNew n m V K q D I H pm a x).keyForm (sigRO n m V K q D I H cap) sigLabs
        (sigΓ n m V D pm) = false ∧
      (∀ r, sigNew n m V K q D I H pm a x ≠ .var r) ∧
      (∀ r, sigNew n m V K q D I H pm a x ≠ .fst (.var r)) := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigNew] <;> (try split) <;>
    exact ⟨rfl, rfl, rfl, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- The condition of the rewritten cut. -/
theorem sigRepl_cond (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (signalRepl n m V K q D I H pm).cond a x =
      bif sigPh n m V D pm a x then .bool false else (signalSqR n m V K q D I H pm).cond a x := rfl

/-- The output of the rewritten cut. -/
theorem sigRepl_out (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (signalRepl n m V K q D I H pm).out a x = STm.replace (sigOld n m V K q D I H pm a x)
      (sigNew n m V K q D I H pm a x)
      (bif sigPh n m V D pm a x then .bool false else (signalSqR n m V K q D I H pm).out a x) := rfl

/-- The updates of the rewritten cut. -/
theorem sigRepl_upd (a : (sActs n m).Act) (x : Fin n × Fin m) (r : CRef (SFl).cellsP) :
    (signalRepl n m V K q D I H pm).upd a x r =
      (bif sigPh n m V D pm a x then none else (signalSqR n m V K q D I H pm).upd a x r).map
        (STm.replace (sigOld n m V K q D I H pm a x) (sigNew n m V K q D I H pm a x)) := rfl

/-- **The key discipline of Signal's rewritten cut.** -/
theorem sigRepl_keyChk (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (t : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (ht : (signalRepl n m V K q D I H pm).InstTm a x t) :
    t.keyChk (sigRO n m V K q D I H cap) sigLabs (sigΓ n m V D pm) = true := by
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := sigOld_ok n m V K q D I H pm cap a x
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := sigNew_ok n m V K q D I H pm cap a x
  have hrep := STm.keyChk_replace (sigOld n m V K q D I H pm a x) (sigNew n m V K q D I H pm a x)
    (sigRO n m V K q D I H cap) sigLabs (sigΓ n m V D pm) o1 n1 o2 n2 o3 n3 o4 n4 o5 n5
    (sigNew_labShape n m V K q D I H pm a x)
  rcases ht with rfl | rfl | ⟨r, hr⟩
  · rw [sigRepl_cond]
    cases sigPh n m V D pm a x
    · exact (sig_tmOK n m V K q D I H pm cap a x).1
    · rfl
  · rw [sigRepl_out, hrep]
    cases sigPh n m V D pm a x
    · exact (sig_tmOK n m V K q D I H pm cap a x).2.1
    · rfl
  · rw [sigRepl_upd] at hr
    cases hph : sigPh n m V D pm a x
    · rw [hph] at hr
      simp only [Bool.cond_false, Option.map_eq_some_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      rw [hrep]
      by_cases hre : r = sigRec n m V D pm a x
      · subst hre
        rw [sig_upd_rec_eq] at hu
        cases hu
        exact sig_keyChk_rec n m V K q D I H pm cap a x
      · exact STm.keyChk_of_noRO _ _ _ _ (sig_upd_other_noRO n m V K q D I H pm cap a x r hre u hu)
    · rw [hph] at hr
      simp at hr

/-- **The cells of Signal whose type is not clean** are the records of block 1 of Alice and Bob,
updated by a pair whose first component is the `x3dh` site. -/
theorem sigRepl_cellForm (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (r : CRef (SFl).cellsP) (u : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef
        (SFl).cellsP))
    (hΓ : sigΓ n m V D pm r ≠ .clean) (hu : (signalRepl n m V K q D I H pm).upd a x r = some u) :
    ∃ h t₁ k₁ u₂, u = .pair (.hash h t₁ k₁) u₂ ∧ (sigRO n m V K q D I H cap).isRO h = true ∧
      STm.secLab sigLabs h t₁ = true := by
  obtain ⟨o1, -⟩ := sigOld_ok n m V K q D I H pm cap a x
  rw [sigRepl_upd] at hu
  cases hph : sigPh n m V D pm a x
  · rw [hph] at hu
    simp only [Bool.cond_false, Option.map_eq_some_iff] at hu
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    obtain ⟨⟨c | t⟩ | t, y⟩ := r
    · have hr := sig_upd_rec_cell n m V K q D I H pm a x c y u₀ hu₀
      rw [hr] at hΓ hu₀
      rw [sig_upd_rec_eq] at hu₀
      cases hu₀
      obtain ⟨ar, ⟨ab, hab⟩⟩ := a
      have h1 : ab = 1 ∧ ar ≠ .leak := by
        by_contra hc
        apply hΓ
        simp only [sigΓ, sigRec]
        simp [hc]
      obtain ⟨rfl, hl⟩ := h1
      rcases ar with o | o | _
      · obtain ⟨h, t₁, k₁, u₂, -, he, hro, hsl, -⟩ := sig_rec1_alice n m V K q D I H pm cap o x
        refine ⟨h, STm.replace (sigOld n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x)
          (sigNew n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x) t₁,
          STm.replace (sigOld n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x)
          (sigNew n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x) k₁,
          STm.replace (sigOld n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x)
          (sigNew n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x) u₂, ?_, hro, ?_⟩
        · change STm.replace _ _ (sigRecU n m V K q D I H pm _ x) = _
          rw [he, STm.replace_pair_hash _ _ o1]
        · simpa [STm.secLab, STm.labShape_replace _ _ (sigNew_labShape n m V K q D I H pm _ x)] using
            hsl
      · obtain ⟨h, t₁, k₁, u₂, -, he, hro, hsl, -⟩ := sig_rec1_bob n m V K q D I H pm cap o x
        refine ⟨h, STm.replace (sigOld n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x)
          (sigNew n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x) t₁,
          STm.replace (sigOld n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x)
          (sigNew n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x) k₁,
          STm.replace (sigOld n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x)
          (sigNew n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x) u₂, ?_, hro, ?_⟩
        · change STm.replace _ _ (sigRecU n m V K q D I H pm _ x) = _
          rw [he, STm.replace_pair_hash _ _ o1]
        · simpa [STm.secLab, STm.labShape_replace _ _ (sigNew_labShape n m V K q D I H pm _ x)] using
            hsl
      · exact absurd rfl hl
    · exact absurd rfl hΓ
    · exact absurd rfl hΓ
  · rw [hph] at hu
    simp at hu

theorem sigDecBlk_ge {r : SRole} {b : ℕ} (h : sigDecBlk r b = true) : 2 ≤ b := by
  rcases r with o | o | _ <;>
    (match b, h with
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | 5, _ => decide
      | 6, _ => decide
      | 0, h => simp [sigDecBlk] at h
      | 1, h => simp [sigDecBlk] at h
      | b + 7, h => omega)

theorem sigEncBlk_ge {r : SRole} {b : ℕ} (h : sigEncBlk r b = true) : 2 ≤ b := by
  rcases r with o | o | _ <;>
    (match b, h with
      | 2, _ => decide
      | 3, _ => decide
      | 4, _ => decide
      | 5, _ => decide
      | 6, _ => decide
      | 0, h => simp [sigEncBlk] at h
      | 1, h => simp [sigEncBlk] at h
      | b + 7, h => omega)

/-- **The keys `fst (var r)` of Signal's rewritten cut** read the record of block 1 of the
session, at a block from 2 on. -/
theorem sigRepl_keyVars (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (t : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (ht : (signalRepl n m V K q D I H pm).InstTm a x t) :
    t.roKeyVars (sigRO n m V K q D I H cap) = [] ∨
      (2 ≤ a.2.val ∧ t.roKeyVars (sigRO n m V K q D I H cap) = [sigRec1 n m V D pm a.1 x]) := by
  obtain ⟨o1, -, -, -, o5, o6⟩ := sigOld_ok n m V K q D I H pm cap a x
  obtain ⟨n1, -, -, -, n5, n6⟩ := sigNew_ok n m V K q D I H pm cap a x
  have hrep := STm.roKeyVars_replace (sigOld n m V K q D I H pm a x) (sigNew n m V K q D I H pm a x)
    (sigRO n m V K q D I H cap) o1 n1 o5 n5 o6 n6
  obtain ⟨-, -, hc, ho, -, -⟩ := sig_tmOK n m V K q D I H pm cap a x
  rcases ht with rfl | rfl | ⟨r, hr⟩
  · rw [sigRepl_cond]
    cases sigPh n m V D pm a x
    · simp only [Bool.cond_false]
      rw [hc]
      cases hd : sigDecBlk a.1 a.2.val
      · exact Or.inl rfl
      · exact Or.inr ⟨sigDecBlk_ge hd, rfl⟩
    · exact Or.inl rfl
  · rw [sigRepl_out, hrep]
    cases sigPh n m V D pm a x
    · simp only [Bool.cond_false]
      rw [ho]
      cases hd : sigEncBlk a.1 a.2.val
      · exact Or.inl rfl
      · exact Or.inr ⟨sigEncBlk_ge hd, rfl⟩
    · exact Or.inl rfl
  · rw [sigRepl_upd] at hr
    cases hph : sigPh n m V D pm a x
    · rw [hph] at hr
      simp only [Bool.cond_false, Option.map_eq_some_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      rw [hrep]
      left
      by_cases hre : r = sigRec n m V D pm a x
      · subst hre
        rw [sig_upd_rec_eq] at hu
        cases hu
        exact sig_roKeyVars_rec n m V K q D I H pm cap a x
      · exact STm.roKeyVars_of_noRO _ _ (sig_upd_other_noRO n m V K q D I H pm cap a x r hre u hu)
    · rw [hph] at hr
      simp at hr

/-- Block `k + 1` of a session of Signal's rewritten cut at the oracle depends on block `k` of the
session. -/
theorem sig_dep_succ (cap : ℕ) (r : SRole) (x : Fin n × Fin m) (k : ℕ) (hk : k + 1 < sLen r) :
    (signalReplRO n m V K q D I H pm cap).dep
      (Sum.inl ⟨r, ⟨k + 1, hk⟩⟩ : ((sActs n m).withRO q).Act) x
      (Sum.inl ⟨r, ⟨k, by omega⟩⟩ : ((sActs n m).withRO q).Act) x = true := by
  change (signalSqR n m V K q D I H pm).dep ⟨r, ⟨k + 1, hk⟩⟩ x ⟨r, ⟨k, by omega⟩⟩ x = true
  simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescT.toSqST,
    FlowDesc.toSq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨trivial, trivial⟩, trivial⟩

/-- **The blocks of a session run in order.** In a reachable history of Signal's rewritten cut at
the oracle, an executed block `k ≥ 2` of a session follows an executed block 1 of the session: the
dependency order (`SqProtoS.Reach.dependsOn_mem`) along the chain of blocks (`sig_dep_succ`). -/
theorem sig_dep_chain (cap : ℕ) (ν : NameVal (roNames n m V K q)) (r : SRole)
    (x : Fin n × Fin m) :
    ∀ (k : ℕ) (h2 : 2 ≤ k) (hk : k < sLen r) (pre : SqHist (roFun n m V K q D I H)
      ((sActs n m).withRO q)) (inp out : SqMsg (roFun n m V K q D I H)),
      (signalReplRO n m V K q D I H pm cap).Reach ν
        (⟨(Sum.inl ⟨r, ⟨k, hk⟩⟩ : ((sActs n m).withRO q).Act), x, inp, true, out⟩ :: pre) →
      ∃ inp' out', (⟨(Sum.inl ⟨r, ⟨1, by omega⟩⟩ : ((sActs n m).withRO q).Act), x, inp', true,
        out'⟩ : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) ∈ pre := by
  intro k h2 hk pre inp out hR
  exact hR.dependsOn_mem rfl (SqProtoS.DependsOn.of_chain _
    (fun k hk => (⟨Sum.inl ⟨r, ⟨k, hk⟩⟩, x⟩ : (a : ((sActs n m).withRO q).Act) ×
      ((sActs n m).withRO q).Ix a)) hk (by omega)
    fun l hl _ => sig_dep_succ n m V K q D I H pm cap r x l hl)

/-- The condition of Bob's block 1: the phase test and the check of Alice's identity key. -/
theorem sig_bob1_cond_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).cond ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x =
      .ite (.ite (.var ⟨.inr (), ()⟩) (.bool false) (.bool true))
        (.ite (.eq (.fst .input) (.fn SFn.pk (.name (.inl SSym.ikA) x.1))) (.bool true)
          (.bool false)) (.bool false) := by
  cases pm <;> cases o <;> rfl

/-- **Bob's check at block 1.** When the condition of Bob's block 1 holds, the first component of
the input is the public key of Alice's identity key of the pair. -/
theorem sig_bob1_cond (o : Bool) (x : Fin n × Fin m) (ν : NameVal (roNames n m V K q))
    (inp : SqMsg (roFun n m V K q D I H))
    (ρ : CRef (SFl).cellsP → SqMsg (roFun n m V K q D I H))
    (h : (((signalSqR n m V K q D I H pm).cond ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x).eval ν inp
      ρ).isTrue = true) :
    inp.fst = I SFn.pk (.name (.inl SSym.ikA) (ν (.inl SSym.ikA) x.1)) := by
  rw [sig_bob1_cond_eq] at h
  by_contra hne
  simp only [STm.eval] at h
  split_ifs at h <;> simp_all [Msg.isTrue]

/-- Alice's first Diffie-Hellman value in Signal's rewritten cut: `dhE(pk(spk[i]), ikA[i])`. -/
def sigDh1A (x : Fin n × Fin m) :
    STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP) :=
  .hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.spk) x.1)) (.name (.inl SSym.ikA) x.1)

/-- **The labels of the sites with keys without site and variable of Signal's rewritten cut**
are the labels of the `x3dh` sites of block 1: a pair with Alice's first Diffie-Hellman value
`dhE(pk(spk[i]), ikA[i])` or Bob's `dhD(fst input, spk[i])`. -/
theorem sigRepl_kcLabels (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (t : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (ht : (signalRepl n m V K q D I H pm).InstTm a x t) :
    t.kcLabels (sigRO n m V K q D I H cap) sigLabs = [] ∨
      (∃ o rest, a = ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩ ∧
        t.kcLabels (sigRO n m V K q D I H cap) sigLabs = [.pair (sigDh1A n m V K q D I H pm x) rest]) ∨
      (∃ o rest, a = ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ ∧
        t.kcLabels (sigRO n m V K q D I H cap) sigLabs =
          [.pair (sigDh1 n m V K q D I H pm (.bob o) x) rest]) := by
  obtain ⟨o1, o2, o3, -⟩ := sigOld_ok n m V K q D I H pm cap a x
  obtain ⟨n1, n2, n3, -⟩ := sigNew_ok n m V K q D I H pm cap a x
  have hrep := STm.kcLabels_replace (sigOld n m V K q D I H pm a x) (sigNew n m V K q D I H pm a x)
    (sigRO n m V K q D I H cap) sigLabs o1 n1 o2 n2 o3 n3 (sigNew_labShape n m V K q D I H pm a x)
  obtain ⟨-, -, -, -, hc, ho⟩ := sig_tmOK n m V K q D I H pm cap a x
  rcases ht with rfl | rfl | ⟨r, hr⟩
  · left
    rw [sigRepl_cond]
    cases sigPh n m V D pm a x
    · exact hc
    · rfl
  · left
    rw [sigRepl_out, hrep]
    cases sigPh n m V D pm a x
    · simp only [Bool.cond_false, ho, List.map_nil]
    · rfl
  · rw [sigRepl_upd] at hr
    cases hph : sigPh n m V D pm a x
    · rw [hph] at hr
      simp only [Bool.cond_false, Option.map_eq_some_iff] at hr
      obtain ⟨u, hu, rfl⟩ := hr
      rw [hrep]
      by_cases hre : r = sigRec n m V D pm a x
      · subst hre
        rw [sig_upd_rec_eq] at hu
        cases hu
        obtain ⟨ar, ⟨ab, hab⟩⟩ := a
        by_cases hb : ab = 1
        · subst hb
          rcases ar with o | o | _
          · obtain ⟨-, -, -, -, rest, -, -, -, hl⟩ := sig_rec1_alice n m V K q D I H pm cap o x
            refine Or.inr (Or.inl ⟨o, STm.replace (.fst .input)
              (.fn SFn.pk (.name (.inl SSym.spk) x.1)) rest, rfl, ?_⟩)
            change List.map _ (sigRecU n m V K q D I H pm _ x |>.kcLabels _ _) = _
            rw [hl]
            have hold : sigOld n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x = .fst .input := rfl
            have hnew : sigNew n m V K q D I H pm ⟨.alice o, ⟨1, hab⟩⟩ x =
                .fn SFn.pk (.name (.inl SSym.spk) x.1) := rfl
            simp [hold, hnew, STm.replace, sigDh1, sigDh1A]
          · obtain ⟨-, -, -, -, rest, -, -, -, hl⟩ := sig_rec1_bob n m V K q D I H pm cap o x
            refine Or.inr (Or.inr ⟨o, rest, rfl, ?_⟩)
            change List.map _ (sigRecU n m V K q D I H pm _ x |>.kcLabels _ _) = _
            rw [hl]
            have hold : sigOld n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x = .input := rfl
            have hnew : sigNew n m V K q D I H pm ⟨.bob o, ⟨1, hab⟩⟩ x = .input := rfl
            simp [hold, hnew, STm.replace_self]
          · left
            change List.map _ (sigRecU n m V K q D I H pm _ x |>.kcLabels _ _) = _
            rw [show (sigRecU n m V K q D I H pm ⟨.leak, ⟨1, hab⟩⟩ x).kcLabels
              (sigRO n m V K q D I H cap) sigLabs = [] from rfl]
            rfl
        · left
          change List.map _ (sigRecU n m V K q D I H pm _ x |>.kcLabels _ _) = _
          rw [sig_kcLabels_rec n m V K q D I H pm cap ⟨ar, ⟨ab, hab⟩⟩ x hb]
          rfl
      · left
        rw [STm.kcLabels_of_noRO _ _ _ (sig_upd_other_noRO n m V K q D I H pm cap a x r hre u hu)]
        rfl
    · rw [hph] at hr
      simp at hr

/-- **The reads of the records of block 1 follow their updates.** In a reachable history of
Signal's rewritten cut at the oracle, a key `fst (var r)` of an executed instance with a cell `r`
whose type is not clean reads a cell that an executed instance of the history has updated. -/
theorem sigRepl_hDep (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : (sActs n m).Ix a) (inp out : SqMsg (roFun n m V K q D I H))
    (hR : (signalReplRO n m V K q D I H pm cap).Reach ν
      (⟨(Sum.inl a : ((sActs n m).withRO q).Act), i, inp, true, out⟩ :: pre))
    (t : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (ht : (signalRepl n m V K q D I H pm).InstTm a i t)
    (e : SHs × STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP) ×
      STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (he : e ∈ t.hashSubs) (hro : (sigRO n m V K q D I H cap).isRO e.1 = true)
    (r : CRef (SFl).cellsP) (hr : e.2.2 = .fst (.var r)) (hΓ : sigΓ n m V D pm r ≠ .clean) :
    ∃ (b : (sActs n m).Act) (j : (sActs n m).Ix b) (inp' out' : SqMsg (roFun n m V K q D I H)),
      (⟨(Sum.inl b : ((sActs n m).withRO q).Act), j, inp', true, out'⟩ :
        Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) ∈ pre ∧
      ((signalRepl n m V K q D I H pm).upd b j r).isSome = true := by
  have hmem := STm.mem_roKeyVars (sigRO n m V K q D I H cap) he hro hr
  rcases sigRepl_keyVars n m V K q D I H pm cap a i t ht with h | ⟨h2, h⟩
  · rw [h] at hmem
    simp at hmem
  · rw [h, List.mem_singleton] at hmem
    subst hmem
    obtain ⟨ar, ⟨ab, hab⟩⟩ := a
    replace h2 : 2 ≤ ab := h2
    obtain ⟨inp', out', hm⟩ := sig_dep_chain n m V K q D I H pm cap ν ar i ab h2 hab pre inp out hR
    refine ⟨⟨ar, ⟨1, by omega⟩⟩, i, inp', out', hm, ?_⟩
    have hl : ar ≠ .leak := by
      rintro rfl
      exact hΓ rfl
    have hph : sigPh n m V D pm ⟨ar, ⟨1, by omega⟩⟩ i = false := by
      rcases ar with o | o | _
      · rfl
      · rfl
      · exact absurd rfl hl
    rw [sigRepl_upd, hph, Bool.cond_false]
    rw [show sigRec1 n m V D pm ar i = sigRec n m V D pm ⟨ar, ⟨1, by omega⟩⟩ i from rfl,
      sig_upd_rec_eq]
    rfl

/-- The symbols of the flow are not secret. -/
theorem sig_secSym_inl (cap : ℕ) (s : SSym) :
    SqProtoS.secSym (sigRO n m V K q D I H cap) (sigSec n m K) (.inl s) = false := by
  unfold SqProtoS.secSym
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  intro p _ h
  cases h

/-- The protected keys of Signal at `ν`: the keys whose first Diffie-Hellman component is the
value `g^(ab)` of a pair. -/
def sigProt (ν : NameVal (roNames n m V K q)) (Kk : SymMsg (roNames n m V K q) D) : Prop :=
  ∃ i, Kk.snd.fst.fst = SymMsg.lift ((sigGdh n m V K q D I H i).dhVal ν)

/-- The symbolic value of Alice's first Diffie-Hellman value is `g^(ab)` of the pair. -/
theorem sig_eval_dh1A (cap : ℕ) (ν : NameVal (roNames n m V K q)) (x : Fin n × Fin m)
    (inp : SymMsg (roNames n m V K q) D)
    (ρ' : CRef (SFl).cellsP.withTbl → SymMsg (roNames n m V K q) D) :
    ((SqProtoS.liftC (sigDh1A n m V K q D I H pm x)).mapSig
        (SqSigMap.symb (roFun n m V K q D I H))).eval
        (NameVal.symb (SqProtoS.secSym (sigRO n m V K q D I H cap) (sigSec n m K)) ν) inp ρ' =
      SymMsg.lift ((sigGdh n m V K q D I H x.1).dhVal ν) := by
  simp [SqProtoS.liftC, sigDh1A, STm.bind, STm.mapSig, STm.eval, SqSigMap.symb, NameVal.symb,
    sig_secSym_inl n m V K q D I H cap, GdhSpot.dhVal, sigGdh, SymMsg.lower]

end Examples.SignalAuth

namespace Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

/-! ## The protected keys at the group instance -/

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))
  (pm : SPay n (G ⊕ L))

/-- The function symbols of Signal at the group instance. -/
local notation "GI" => grpI (fun _ x => x) gpow

/-- The hash symbols of Signal at the group instance. -/
local notation "GH" => grpH (fun _ x => x) dh ekey prf aux

/-- Signal's rewritten cut at the oracle at the group instance. -/
local notation "GRO" => signalReplRO n m V K q (G ⊕ L) GI GH pm

/-- The rewritten cut of Signal before the oracle at the group instance. -/
local notation "GP" => signalRepl n m V K q (G ⊕ L) GI GH pm

/-- The oracle of Signal at the group instance. -/
local notation "GRd" => sigRO n m V K q (G ⊕ L) GI GH

/-- The spot of pair `i` at the group instance. -/
local notation "GSp" => sigGdh n m V K q (G ⊕ L) GI GH

/-- The flow of Signal at the syntactic interpretations. -/
local notation "SFlG" => signalFlow n m V (G ⊕ L) (synI n m V (G ⊕ L)) (synH n m V (G ⊕ L)) pm

omit [SampleableType G] in
/-- **The keys of the `x3dh` sites are protected.** At the group instance with
`dh (g^x) y = dh (g^y) x`, the key of a site of an executed instance of Signal's rewritten cut
with the label of a secret site and a label and key without site and variable has the value
`g^(ab)` of the pair as its first Diffie-Hellman component: Alice's is `dhE(pk(spk[i]), ikA[i])`,
and Bob's `dhD(fst input, spk[i])` is it because Bob's block 1 checks
`fst input = pk(ikA[i])`. -/
theorem sigRepl_hK (cap : ℕ) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : (sActs n m).Ix a) (inp out : SqMsg (roFun n m V K q (G ⊕ L) GI GH))
    (hR : (GRO cap).Reach ν
      (⟨(Sum.inl a : ((sActs n m).withRO q).Act), i, inp, true, out⟩ :: pre))
    (t : STm (roNames n m V K q) (roFun n m V K q (G ⊕ L) GI GH) (CRef (SFlG).cellsP))
    (ht : (GP).InstTm a i t)
    (e : SHs × STm (roNames n m V K q) (roFun n m V K q (G ⊕ L) GI GH) (CRef (SFlG).cellsP) ×
      STm (roNames n m V K q) (roFun n m V K q (G ⊕ L) GI GH) (CRef (SFlG).cellsP))
    (he : e ∈ t.hashSubs) (hro : (GRd cap).isRO e.1 = true)
    (hsl : STm.secLab sigLabs e.1 e.2.1 = true) (h1 : e.2.1.siteFree (GRd cap) = true)
    (h2 : e.2.2.siteFree (GRd cap) = true) (h3 : e.2.2.noVar = true)
    (ρ' : CRef (SFlG).cellsP.withTbl → SymMsg (roNames n m V K q) (G ⊕ L)) :
    sigProt n m V K q (G ⊕ L) GI GH ν (.pair (SymMsg.lift (((GRd cap).tag e.1).eval ν .empty
      Empty.elim)) (.pair (((SqProtoS.liftC e.2.1).mapSig
        (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).eval
        (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν) (SymMsg.lift inp) ρ')
      (((SqProtoS.liftC e.2.2).mapSig (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).eval
        (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν) (SymMsg.lift inp) ρ'))) := by
  have hmem := STm.mem_kcLabels (GRd cap) sigLabs he hro hsl h1 h2 h3
  have hpair : ∀ (A B : STm (roNames n m V K q) (roFun n m V K q (G ⊕ L) GI GH)
      (CRef (SFlG).cellsP)),
      ((SqProtoS.liftC (.pair A B)).mapSig (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).eval
        (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν) (SymMsg.lift inp) ρ' =
      .pair (((SqProtoS.liftC A).mapSig (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).eval
          (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν) (SymMsg.lift inp) ρ')
        (((SqProtoS.liftC B).mapSig (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).eval
          (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν) (SymMsg.lift inp) ρ') :=
    fun _ _ => rfl
  rcases sigRepl_kcLabels n m V K q (G ⊕ L) GI GH pm cap a i t ht with
    h | ⟨o, rest, rfl, h⟩ | ⟨o, rest, rfl, h⟩
  · rw [h] at hmem
    simp at hmem
  · rw [h, List.mem_singleton] at hmem
    refine ⟨i.1, ?_⟩
    rw [hmem, hpair]
    exact sig_eval_dh1A n m V K q (G ⊕ L) GI GH pm cap ν i _ ρ'
  · rw [h, List.mem_singleton] at hmem
    refine ⟨i.1, ?_⟩
    rw [hmem, hpair]
    obtain ⟨-, -, hx⟩ := hR.cons_inv _ pre rfl
    have hc := congrArg Entry.exec hx
    simp only [SqProtoS.stepEntry] at hc
    have hcv := ((Bool.and_eq_true _ _).mp hc.symm).2
    unfold SqProtoS.condVal at hcv
    have hcond : (GRO cap).cond
        (Sum.inl ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ : ((sActs n m).withRO q).Act) i =
        SqProtoS.liftC ((signalSqR n m V K q (G ⊕ L) GI GH pm).cond
          ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ i) := by
      change ((GP).roThread (GRd cap) _ i).1.1 = _
      rw [SqProtoS.roThread_eq]
      have hcp : (GP).cond ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ i =
          (signalSqR n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ i := by
        cases pm <;> cases o <;> rfl
      simp only [hcp]
      rw [STm.roize_of_siteFree _ _ _ (by
        rw [SqProtoS.siteFree_liftC, sig_bob1_cond_eq]; rfl)]
    rw [hcond, SqProtoS.liftC, STm.eval_bind] at hcv
    have hinp := sig_bob1_cond n m V K q (G ⊕ L) GI GH pm o i ν inp _ hcv
    have hv : ((SqProtoS.liftC (sigDh1 n m V K q (G ⊕ L) GI GH pm (.bob o) i)).mapSig
        (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).eval
        (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν) (SymMsg.lift inp) ρ' =
        SymMsg.lift ((GSp i.1).dhVal ν) := by
      simp only [SqProtoS.liftC, sigDh1, STm.bind, STm.mapSig, STm.eval]
      rw [SymMsg.lift_fst, hinp]
      simp [SqSigMap.symb, NameVal.symb, sig_secSym_inl n m V K q (G ⊕ L) GI GH cap,
        GdhSpot.dhVal, sigGdh, grpH, grpI, grpOf, hdh, SymMsg.lower]
    exact hv


omit [SampleableType G] in
/-- **Signal's symbolic table at protected keys.** At the group instance with
`dh (g^x) y = dh (g^y) x` and at least four sites per block, along a reachable history of Signal's
rewritten cut at the oracle with the gap Diffie-Hellman formula at every entry, the symbolic
table keeps `ProtTbl` at the protected keys `sigProt`: the entries of sites whose key is not clean
have symbolic key components, and an entry with a symbolic value at a clean key has the value
`g^(ab)` of a pair as its first Diffie-Hellman component. -/
theorem sig_protSt (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν pre)
    (hc : ∀ y ∈ pre, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore pre y) y = true) :
    (GP).ProtSt (GRd cap) (sigSec n m K) (sigKc n m K) sigLabs (sigΓ n m V (G ⊕ L) pm) ν
      (sigProt n m V K q (G ⊕ L) GI GH ν) pre := by
  refine SqProtoS.protSt_symStoreOf (signalRepl_roKeyOnly n m V K q (G ⊕ L) GI GH pm cap hK)
    (sigRO_tagConst n m V K q (G ⊕ L) GI GH cap) ν _
    (fun a i t ht => sigRepl_keyChk n m V K q (G ⊕ L) GI GH pm cap a i t ht)
    (fun a i r u hr hu => sigRepl_cellForm n m V K q (G ⊕ L) GI GH pm cap a i r u hr hu)
    (fun pre a i inp out hR t ht e he hro r hr hΓ =>
      sigRepl_hDep n m V K q (G ⊕ L) GI GH pm cap ν pre a i inp out hR t ht e he hro r hr hΓ)
    (fun pre a i inp out hR t ht e he hro hsl h1 h2 h3 =>
      sigRepl_hK n m V K q gpow dh ekey prf aux pm cap hdh ν pre a i inp out hR t ht e he hro hsl
        h1 h2 h3 _)
    pre hR fun y hy hya => ?_
  rintro ⟨i, hi⟩
  have hy := hc y hy i
  obtain ⟨act, ix, inp, ex, out⟩ := y
  simp only at hya
  subst hya
  simp only [SqProtoS.cdhFml, sigAdv, Bool.not_false, Bool.and_true, Bool.true_and,
    Bool.not_eq_true', decide_eq_false_iff_not] at hy
  apply hy
  apply SymMsg.lift_injective
  rw [← hi]
  simp only [sigSel, SymMsg.lift_fst, SymMsg.lift_snd]

omit [SampleableType G] in
/-- **The revealing inputs of Signal's rewritten cut** (`SigRevealDH`). At the group instance
with `dh (g^x) y = dh (g^y) x` and at least four sites per block, after a reachable history with
the gap Diffie-Hellman formula at every entry, a hash query whose input is the key of an entry
of the symbolic table with a secret value has the value `g^(ab)` of a pair as its first
Diffie-Hellman component: such an entry has a clean key, so it is the entry of an `x3dh` site
(`sig_protSt`). -/
theorem sigRevealDH (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigRevealDH n m V K q gpow dh ekey prf aux pm cap := by
  intro ν pre hR hc k inp ex out hrev
  obtain ⟨⟨l, hT, -, hpr⟩, -⟩ := sig_protSt n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre hR hc
  simp only [SqProtoS.revealFml, Bool.not_eq_false', decide_eq_true_eq] at hrev
  obtain ⟨e, he, he1, he2⟩ := hrev
  rw [hT, tblEntries_tblMsg] at he
  obtain ⟨i, hi⟩ := (hpr e he).prot he2 (by rw [he1]; exact SymMsg.clean_lift _)
  refine ⟨i, SymMsg.lift_injective ?_⟩
  rw [← hi, he1]
  simp only [sigSel, SymMsg.lift_fst, SymMsg.lift_snd]

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

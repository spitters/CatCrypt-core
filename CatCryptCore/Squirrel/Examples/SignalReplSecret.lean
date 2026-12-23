/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalAuth

/-!
# Key secrecy after the rewrite of the signed prekey

The pre-typing of secret answers used only as keys (`SqProtoS.ROKeyOnly`) is kept by the cut of
a protocol at its instances of phase 1 (`SqProtoS.cut`) and by the replacement of a subterm in
outputs and updates (`SqProtoS.replaceOut`), when the replaced term and its replacement are
clean, have no site of the oracle and the same shape. Alice's block 1 of Signal reads Bob's signed
prekey `pk(spk[i])` in place of the first component of its input, so the secrecy rule
`SqProtoS.ro_secret_ruleS` applies to the rewritten cut of Signal at the oracle
(`SignalAuth.signalReplRO`).

## Main results

* `STm.labShape_replace`, `STm.secTy_replace`, `STm.occurs_replace_eq_false` — a replacement of a
  clean subterm by a clean term of the same shape keeps the shape, the type and the names of a
  term.
* `SqProtoS.ROKeyOnly.cut` — the cut of a protocol that keeps secret answers as keys keeps them
  as keys.
* `SqProtoS.ROKeyOnly.replaceOut` — a replacement of a clean term by a clean term of the same
  shape in outputs and updates keeps secret answers as keys.
* `SignalAuth.signalRepl_roKeyOnly` — the rewritten cut of Signal keeps its secret answers as
  keys.
* `SignalAuth.signalReplRO_secret` — the secrecy rule at `signalReplRO`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

namespace STm

variable {N : NameSig} {F : FunSig N} {A : ActSig} {q : ℕ} {V : Type}

/-- **The shape of a replacement.** Replacing the subterm `old` by a term of its shape keeps the
shape of a term. -/
theorem labShape_replace (old new : STm N F V) (h : new.labShape = old.labShape)
    (t : STm N F V) : (STm.replace old new t).labShape = t.labShape := by
  induction t <;> simp only [replace] <;> split_ifs with ht <;>
    first
    | (rw [ht]; exact h)
    | simp_all [labShape]

/-- **The type of a replacement.** Replacing a clean subterm `old` without site by a clean term
`new` without site of the same shape keeps the type of a term and the site number after it. -/
theorem secTy_replace (d : ROSpot N F A q) (b : A.Act ⊕ Unit)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (old new : STm N F V)
    (hold : ∀ j, old.secTy d b sec kc labs Γ j = some (.clean, j))
    (hnew : ∀ j, new.secTy d b sec kc labs Γ j = some (.clean, j))
    (hsh : new.labShape = old.labShape) (t : STm N F V) :
    ∀ j, (STm.replace old new t).secTy d b sec kc labs Γ j = t.secTy d b sec kc labs Γ j := by
  induction t with
  | name s i =>
    intro j
    by_cases ht : STm.name s i = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false]
  | cst c =>
    intro j
    by_cases ht : STm.cst c = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false]
  | bool c =>
    intro j
    by_cases ht : STm.bool c = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false]
  | input =>
    intro j
    by_cases ht : STm.input = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false]
  | var x =>
    intro j
    by_cases ht : STm.var x = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false]
  | fn f t ih =>
    intro j
    by_cases ht : STm.fn f t = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, ih]
  | hash h t k iht ihk =>
    intro j
    by_cases ht : STm.hash h t k = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, iht, ihk, labShape_replace old new hsh]
  | pair t u iht ihu =>
    intro j
    by_cases ht : STm.pair t u = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, iht, ihu]
  | fst t ih =>
    intro j
    by_cases ht : STm.fst t = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, ih]
  | snd t ih =>
    intro j
    by_cases ht : STm.snd t = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, ih]
  | ite c t e ihc iht ihe =>
    intro j
    by_cases ht : STm.ite c t e = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, ihc, iht, ihe]
  | eq t u iht ihu =>
    intro j
    by_cases ht : STm.eq t u = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, secTy, iht, ihu]

/-- A replacement by a term without the name `s[y]` of a term without it has no occurrence of
it. -/
theorem occurs_replace_eq_false (old new : STm N F V) (s : N.Sym) (y : N.Idx s)
    (hnew : new.occurs s y = false) (t : STm N F V) (ht : t.occurs s y = false) :
    (STm.replace old new t).occurs s y = false := by
  induction t <;> simp only [replace] <;> split_ifs with h <;> simp_all [occurs]

/-- A name of another symbol is not an occurrence. -/
theorem occurs_name_of_ne {s s' : N.Sym} (i : N.Idx s) (y : N.Idx s') (h : s ≠ s') :
    (STm.name (F := F) (V := V) s i).occurs s' y = false := by
  simp only [occurs]
  exact Bool.eq_false_iff.mpr fun hh => h (congrArg Sigma.fst (of_decide_eq_true hh))

/-- Replacing a term by itself changes nothing. -/
theorem replace_self (t u : STm N F V) : STm.replace t t u = u := by
  induction u <;> simp only [replace] <;> split_ifs with h <;>
    first
    | exact h.symm
    | simp_all

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
  (P : SqProtoS N F A C) (d : ROSpot N F A q)
  (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
  (Γ : CRef C → SecTy)

/-- The types of the updates of an instance without updates leave the site number unchanged. -/
theorem updsTy_of_upd_none (a : A.Act) (i : A.Ix a) (hu : ∀ r, P.upd a i r = none)
    (L : List (CRef C)) (j : ℕ) : P.updsTy d sec kc labs Γ a i L j = some j := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    simp only [updsTy, hu r]
    exact ih

/-- The types of the updates of two protocols with the same updates at `(a, i)` agree. -/
theorem updsTy_congr (Q : SqProtoS N F A C) (a : A.Act) (i : A.Ix a)
    (hu : ∀ r, Q.upd a i r = P.upd a i r) :
    ∀ (L : List (CRef C)) (j : ℕ),
      Q.updsTy d sec kc labs Γ a i L j = P.updsTy d sec kc labs Γ a i L j := by
  intro L
  induction L with
  | nil => intro j; rfl
  | cons r rs ih =>
    intro j
    simp only [updsTy, hu r]
    split
    · exact ih j
    · simp only [ih]

/-- The cut of a protocol types an instance of phase 1 with no site. -/
theorem instTy_cut_of_true (ph : (a : A.Act) → A.Ix a → Bool) (a : A.Act) (i : A.Ix a)
    (h : ph a i = true) : (P.cut ph).instTy d sec kc labs Γ a i = some 0 := by
  have hc : (P.cut ph).cond a i = .bool false := by simp [cut, h]
  have ho : (P.cut ph).out a i = .bool false := by simp [cut, h]
  have hu : ∀ r, (P.cut ph).upd a i r = none := by simp [cut, h]
  simp only [instTy, hc, ho, STm.secTy, Option.bind_some, ite_true,
    updsTy_of_upd_none _ d sec kc labs Γ a i hu]

/-- The cut of a protocol types an instance of phase 0 as the protocol does. -/
theorem instTy_cut_of_false (ph : (a : A.Act) → A.Ix a → Bool) (a : A.Act) (i : A.Ix a)
    (h : ph a i = false) :
    (P.cut ph).instTy d sec kc labs Γ a i = P.instTy d sec kc labs Γ a i := by
  have hc : (P.cut ph).cond a i = P.cond a i := by simp [cut, h]
  have ho : (P.cut ph).out a i = P.out a i := by simp [cut, h]
  have hu : ∀ r, (P.cut ph).upd a i r = P.upd a i r := by simp [cut, h]
  simp only [instTy, hc, ho, updsTy_congr P d sec kc labs Γ _ a i hu]

/-- The answer symbols do not occur in the cut of a protocol without them. -/
theorem ansFree_cut {P : SqProtoS N F A C} {d : ROSpot N F A q} (h : P.AnsFree d)
    (ph : (a : A.Act) → A.Ix a → Bool) : (P.cut ph).AnsFree d where
  init := h.init
  cond a i b j y := by
    cases hp : ph a i <;> simp [cut, hp, h.cond a i b j y, STm.occurs]
  out a i b j y := by
    cases hp : ph a i <;> simp [cut, hp, h.out a i b j y, STm.occurs]
  upd a i r u b j y hu := by
    cases hp : ph a i
    · simp only [cut, hp, Bool.cond_false] at hu
      exact h.upd a i r u b j y hu
    · simp [cut, hp] at hu

/-- **The cut keeps secret answers as keys.** -/
theorem ROKeyOnly.cut {P : SqProtoS N F A C} {d : ROSpot N F A q}
    {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool} {labs : F.Hs → List LabShape}
    {Γ : CRef C → SecTy} (hP : P.ROKeyOnly d sec kc labs Γ)
    (ph : (a : A.Act) → A.Ix a → Bool) : (P.cut ph).ROKeyOnly d sec kc labs Γ where
  ansFree := ansFree_cut hP.ansFree ph
  qry := hP.qry
  typed a i := by
    cases hp : ph a i
    · rw [instTy_cut_of_false P d sec kc labs Γ ph a i hp]
      exact hP.typed a i
    · rw [instTy_cut_of_true P d sec kc labs Γ ph a i hp]
      rfl

/-- The answer symbols do not occur in `P.replaceOut old new` when they occur in neither `P` nor
the replacements. -/
theorem ansFree_replaceOut {P : SqProtoS N F A C} {d : ROSpot N F A q} (h : P.AnsFree d)
    (old new : (a : A.Act) → A.Ix a → STm N F (CRef C))
    (hnew : ∀ a i b j y, (new a i).occurs (d.ans b j) y = false) :
    (P.replaceOut old new).AnsFree d where
  init := h.init
  cond := h.cond
  out a i b j y :=
    STm.occurs_replace_eq_false _ _ _ _ (hnew a i b j y) _ (h.out a i b j y)
  upd a i r u b j y hu := by
    simp only [replaceOut, Option.map_eq_some_iff] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    exact STm.occurs_replace_eq_false _ _ _ _ (hnew a i b j y) _ (h.upd a i r u' b j y hu')

/-- The types of the updates of `P.replaceOut old new` are those of `P` when the replaced term
and its replacement are clean, without site and of the same shape. -/
theorem updsTy_replaceOut (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) (a : A.Act)
    (i : A.Ix a)
    (hold : ∀ j, (old a i).secTy d (.inl a) sec kc labs Γ j = some (.clean, j))
    (hnew : ∀ j, (new a i).secTy d (.inl a) sec kc labs Γ j = some (.clean, j))
    (hsh : (new a i).labShape = (old a i).labShape) :
    ∀ (L : List (CRef C)) (j : ℕ),
      (P.replaceOut old new).updsTy d sec kc labs Γ a i L j =
        P.updsTy d sec kc labs Γ a i L j := by
  intro L
  induction L with
  | nil => intro j; rfl
  | cons r rs ih =>
    intro j
    have hu : (P.replaceOut old new).upd a i r =
        (P.upd a i r).map (STm.replace (old a i) (new a i)) := rfl
    cases hr : P.upd a i r with
    | none =>
      simp only [updsTy, hu, hr, Option.map_none]
      exact ih j
    | some u =>
      simp only [updsTy, hu, hr, Option.map_some,
        STm.secTy_replace d (.inl a) sec kc labs Γ _ _ hold hnew hsh u j, ih]

/-- **The types of an instance after a replacement.** `P.replaceOut old new` types the instance
`(a, i)` as `P` does when the replaced term and its replacement are clean, without site and of
the same shape. -/
theorem instTy_replaceOut (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) (a : A.Act)
    (i : A.Ix a)
    (hold : ∀ j, (old a i).secTy d (.inl a) sec kc labs Γ j = some (.clean, j))
    (hnew : ∀ j, (new a i).secTy d (.inl a) sec kc labs Γ j = some (.clean, j))
    (hsh : (new a i).labShape = (old a i).labShape) :
    (P.replaceOut old new).instTy d sec kc labs Γ a i = P.instTy d sec kc labs Γ a i := by
  have hc : (P.replaceOut old new).cond a i = P.cond a i := rfl
  have ho : (P.replaceOut old new).out a i = STm.replace (old a i) (new a i) (P.out a i) := rfl
  simp only [instTy, hc, ho, STm.secTy_replace d (.inl a) sec kc labs Γ _ _ hold hnew hsh,
    updsTy_replaceOut P d sec kc labs Γ old new a i hold hnew hsh]

/-- **A replacement keeps secret answers as keys.** Replacing in the outputs and the updates a
clean term without site by a clean term without site of the same shape and without answer symbols
keeps the discipline of secret answers used only as keys. -/
theorem ROKeyOnly.replaceOut {P : SqProtoS N F A C} {d : ROSpot N F A q}
    {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool} {labs : F.Hs → List LabShape}
    {Γ : CRef C → SecTy} (hP : P.ROKeyOnly d sec kc labs Γ)
    (old new : (a : A.Act) → A.Ix a → STm N F (CRef C))
    (hold : ∀ a i j, (old a i).secTy d (.inl a) sec kc labs Γ j = some (.clean, j))
    (hnew : ∀ a i j, (new a i).secTy d (.inl a) sec kc labs Γ j = some (.clean, j))
    (hsh : ∀ a i, (new a i).labShape = (old a i).labShape)
    (hans : ∀ a i b j y, (new a i).occurs (d.ans b j) y = false) :
    (P.replaceOut old new).ROKeyOnly d sec kc labs Γ where
  ansFree := ansFree_replaceOut hP.ansFree old new hans
  qry := hP.qry
  typed a i := by
    rw [instTy_replaceOut P d sec kc labs Γ old new a i (hold a i) (hnew a i) (hsh a i)]
    exact hP.typed a i

end SqProtoS

namespace Examples.SignalAuth

open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The replaced term of Signal is clean and has no site of the oracle. -/
theorem sigOld_secTy (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) (j : ℕ) :
    (sigOld n m V K q D I H pm a x).secTy (sigRO n m V K q D I H cap) (.inl a) (sigSec n m K)
      (sigKc n m K) sigLabs (sigΓ n m V D pm) j = some (.clean, j) := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigOld] <;> (try split) <;> rfl

/-- The replacement of Signal is clean and has no site of the oracle. -/
theorem sigNew_secTy (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) (j : ℕ) :
    (sigNew n m V K q D I H pm a x).secTy (sigRO n m V K q D I H cap) (.inl a) (sigSec n m K)
      (sigKc n m K) sigLabs (sigΓ n m V D pm) j = some (.clean, j) := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigNew] <;> (try split) <;> rfl

/-- The replaced term and its replacement have the same shape. -/
theorem sigNew_labShape (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigNew n m V K q D I H pm a x).labShape = (sigOld n m V K q D I H pm a x).labShape := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _
  · simp only [sigNew, sigOld]
    split <;> rfl
  · rfl
  · rfl

/-- No answer symbol occurs in the replacement. -/
theorem sigNew_ans (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (b : (sActs n m).Act ⊕ Unit) (j : Fin K)
    (y : (roNames n m V K q).Idx ((sigRO n m V K q D I H cap).ans b j)) :
    (sigNew n m V K q D I H pm a x).occurs ((sigRO n m V K q D I H cap).ans b j) y = false := by
  obtain ⟨r, b'⟩ := a
  rcases r with o | o | _
  · simp only [sigNew]
    split
    · exact STm.occurs_name_of_ne (N := roNames n m V K q) (F := roFun n m V K q D I H)
        (V := CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
        (s := .inl SSym.spk) (s' := (sigRO n m V K q D I H cap).ans b j) x.1 y Sum.inl_ne_inr
    · rfl
  · rfl
  · rfl

/-- **The rewritten cut of Signal keeps its secret answers as keys.** In the cut of Signal at the
leak's block of phase 1, with Alice's copy of Bob's signed prekey rewritten to `pk(spk[i])`, the
answers of the `x3dh`, `root` and chain-key sites occur only at the key components of oracle
keys. -/
theorem signalRepl_roKeyOnly (cap : ℕ) (hK : 4 ≤ K) :
    (((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut (sigOld n m V K q D I H pm)
      (sigNew n m V K q D I H pm)).ROKeyOnly (sigRO n m V K q D I H cap) (sigSec n m K)
      (sigKc n m K) sigLabs (sigΓ n m V D pm) :=
  ((signalSqR_roKeyOnly n m V K q D I H pm cap hK).cut (sigPh n m V D pm)).replaceOut _ _
    (fun a x j => sigOld_secTy n m V K q D I H pm cap a x j)
    (fun a x j => sigNew_secTy n m V K q D I H pm cap a x j)
    (fun a x => sigNew_labShape n m V K q D I H pm a x)
    (fun a x b j y => sigNew_ans n m V K q D I H pm cap a x b j y)

open scoped ENNReal in
/-- **Secrecy of Signal's key schedule at the rewritten cut.** If no hash query of the adversary
reveals a secret answer except with error `δ`, then in the cut of Signal at the oracle with Alice's
copy of Bob's signed prekey rewritten no clean key of the oracle table and no hash query hits an
answer of an `x3dh`, `root` or chain-key site, and no two such answers collide, except with error
`δ + q · (1 + K) · q · K / |V| + (q · K)² / |V|`, `q` the number of activations and `K ≥ 4` the
number of sites of an instance. -/
theorem signalReplRO_secret (cap : ℕ) (hK : 4 ≤ K)
    {δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hrev : SqHoldsHS (signalReplRO n m V K q D I H pm cap)
      ((((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut
        (sigOld n m V K q D I H pm) (sigNew n m V K q D I H pm)).revealFml
          (sigRO n m V K q D I H cap) (sigSec n m K)) δ) :
    SqHoldsHS (signalReplRO n m V K q D I H pm cap)
      ((((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut
        (sigOld n m V K q D I H pm) (sigNew n m V K q D I H pm)).secFml
          (sigRO n m V K q D I H cap) (sigSec n m K)) fun ζ Z =>
        δ ζ Z + (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) /
          Fintype.card V + (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V) :=
  SqProtoS.ro_secret_ruleS (signalRepl_roKeyOnly n m V K q D I H pm cap hK)
    (sigRO_tagConst n m V K q D I H cap) (Fintype.card V) (fun _ _ _ => rfl) hrev

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

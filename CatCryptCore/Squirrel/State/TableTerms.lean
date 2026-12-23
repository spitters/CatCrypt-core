/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowTable

/-!
# Terms over a table cell

Extensions of the table terms of `CatCrypt.Crypto.SquirrelLogic.FlowTable` that are needed by
protocols that use a table cell as a lazily sampled function: the reading of a table message
as a list of entries, the lookup-or-insert term, the reverse lookup and their evaluation lemmas.

## Main results

* `tblEntries` — the entries of a table message.
* `STm.tblUpsert`, `STm.tblRev` — lookup-or-insert of a key with a value and the key of the
  first entry with a given value.
* `STm.eval_tblUpsert`, `STm.eval_tblUpsert_cases`, `STm.eval_tblUpsert_of_absent` — evaluation
  of the upsert on a table.
* `STm.eval_tblRev`, `STm.eval_tblVal_cons_self` — evaluation of the reverse lookup and of the
  lookup of the first entry.
* `STm.occurs_tblFound`, `STm.occurs_tblVal`, `STm.occurs_tblUpsert` — the names that occur in
  these terms.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N}

/-- The entries of a table message, newest first: `[]` on a message that is not a table. -/
def tblEntries : SqMsg F → List (SqMsg F × SqMsg F)
  | .pair (.bool true) (.pair (.pair k v) rest) => (k, v) :: tblEntries rest
  | _ => []

/-- The entries of the message of a list of entries are that list. -/
@[simp] theorem tblEntries_tblMsg (l : List (SqMsg F × SqMsg F)) : tblEntries (tblMsg l) = l := by
  induction l with
  | nil => simp [tblMsg, tblEntries]
  | cons e l ih => simp [tblMsg, tblEntries, ih]

namespace STm

variable {W : Type}

/-- Lookup-or-insert of the key `k` with the value `v` in the table `c`: `c` itself when one of
its first `n` entries has the key `k`, otherwise `c` with the entry `(k, v)` prepended. -/
def tblUpsert (n : ℕ) (c k v : STm N F W) : STm N F W :=
  .ite (tblFound n c k) c (tblIns k v c)

/-- The key of the first of the first `n` entries of the table `c` with value `v`, or `false`. -/
def tblRev : ℕ → STm N F W → STm N F W → STm N F W
  | 0, _, _ => .bool false
  | n + 1, c, v => .ite (.fst c)
      (.ite (.eq (.snd (.fst (.snd c))) v) (.fst (.fst (.snd c))) (tblRev n (.snd (.snd c)) v))
      (.bool false)

open Classical in
/-- **Upsert.** On a table of at most `n` entries, the upsert of depth `n` is the table itself
when some entry has the key and the table with the new entry first otherwise. -/
theorem eval_tblUpsert (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (n : ℕ)
    (c k v : STm N F W) (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l)
    (hl : l.length ≤ n) :
    (tblUpsert n c k v).eval ν inp ρ =
      if ∃ e ∈ l, e.1 = k.eval ν inp ρ then tblMsg l
      else tblMsg ((k.eval ν inp ρ, v.eval ν inp ρ) :: l) := by
  have hf := isTrue_eval_tblFound ν inp ρ k l n c hc hl
  by_cases h : ∃ e ∈ l, e.1 = k.eval ν inp ρ
  · simp [tblUpsert, eval, hf.mpr h, h, hc]
  · have hf' : ((tblFound n c k).eval ν inp ρ).isTrue = false := by
      cases hb : ((tblFound n c k).eval ν inp ρ).isTrue
      · rfl
      · exact (h (hf.mp hb)).elim
    simp [tblUpsert, eval, hf', h, hc, tblIns, tblMsg]

/-- The upsert of depth `n` is the table or the table with the new entry first, at every depth
and on every table. -/
theorem eval_tblUpsert_cases (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (n : ℕ)
    (c k v : STm N F W) (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l) :
    (tblUpsert n c k v).eval ν inp ρ = tblMsg l ∨
      (tblUpsert n c k v).eval ν inp ρ = tblMsg ((k.eval ν inp ρ, v.eval ν inp ρ) :: l) := by
  by_cases h : ((tblFound n c k).eval ν inp ρ).isTrue = true
  · exact Or.inl (by simp [tblUpsert, eval, h, hc])
  · exact Or.inr (by simp [tblUpsert, eval, h, hc, tblIns, tblMsg])

open Classical in
/-- A lookup of a key absent from the table fails, at every depth and on every table. -/
theorem isTrue_eval_tblFound_of_absent (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F)
    (k : STm N F W) (l : List (SqMsg F × SqMsg F)) (hk : ∀ e ∈ l, e.1 ≠ k.eval ν inp ρ) :
    ∀ (n : ℕ) (c : STm N F W), c.eval ν inp ρ = tblMsg l →
      ((tblFound n c k).eval ν inp ρ).isTrue = false := by
  induction l with
  | nil =>
    intro n c hc
    cases n <;> simp [tblFound, eval, hc, tblMsg, Msg.fst, Msg.isTrue]
  | cons e l ih =>
    intro n c hc
    cases n with
    | zero => simp [tblFound, eval, Msg.isTrue]
    | succ n =>
      have ih' := ih (fun e' he' => hk e' (List.mem_cons_of_mem _ he')) n (.snd (.snd c))
        (by simp [eval, hc, tblMsg, Msg.snd])
      have h1 : (STm.fst c).eval ν inp ρ = .bool true := by simp [eval, hc, tblMsg, Msg.fst]
      have h2 : (STm.eq (.fst (.fst (.snd c))) k).eval ν inp ρ = .bool false := by
        have ha : (STm.fst (.fst (.snd c))).eval ν inp ρ = e.1 := by
          simp [eval, hc, tblMsg, Msg.fst, Msg.snd]
        simp [eval.eq_10, ha, hk e List.mem_cons_self]
      simp only [tblFound, eval.eq_9, eval.eq_3, h1, h2, Msg.isTrue, ite_true]
      assumption

open Classical in
/-- **Reverse lookup.** On a table of at most `n` entries, the reverse lookup of depth `n` gives
the key of the first entry with the value, or `false` when there is none. -/
theorem eval_tblRev (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (v : STm N F W)
    (l : List (SqMsg F × SqMsg F)) :
    ∀ (n : ℕ) (c : STm N F W), c.eval ν inp ρ = tblMsg l → l.length ≤ n →
      (tblRev n c v).eval ν inp ρ =
        ((l.find? fun e => decide (e.2 = v.eval ν inp ρ)).map Prod.fst).getD (.bool false) := by
  induction l with
  | nil =>
    intro n c hc _
    cases n <;> simp [tblRev, eval, hc, tblMsg, Msg.fst, Msg.isTrue]
  | cons e l ih =>
    intro n c hc hl
    cases n with
    | zero => simp at hl
    | succ n =>
      have ih' := ih n (.snd (.snd c)) (by simp [eval, hc, tblMsg, Msg.snd])
        (by simpa using hl)
      have h1 : (STm.fst c).eval ν inp ρ = .bool true := by simp [eval, hc, tblMsg, Msg.fst]
      have h2 : (STm.eq (.snd (.fst (.snd c))) v).eval ν inp ρ =
          .bool (decide (e.2 = v.eval ν inp ρ)) := by
        have ha : (STm.snd (.fst (.snd c))).eval ν inp ρ = e.2 := by
          simp [eval, hc, tblMsg, Msg.fst, Msg.snd]
        simp only [eval.eq_10]
        rw [ha]
      have h3 : (STm.fst (.fst (.snd c))).eval ν inp ρ = e.1 := by
        simp [eval, hc, tblMsg, Msg.fst, Msg.snd]
      simp only [tblRev, eval.eq_9, eval.eq_3, h1, h2, h3, Msg.isTrue, ite_true]
      by_cases he : e.2 = v.eval ν inp ρ <;> simp [he, ih']

/-- The upsert of an absent key prepends the entry, at every depth and on every table. -/
theorem eval_tblUpsert_of_absent (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (n : ℕ)
    (c k v : STm N F W) (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l)
    (hk : ∀ e ∈ l, e.1 ≠ k.eval ν inp ρ) :
    (tblUpsert n c k v).eval ν inp ρ = tblMsg ((k.eval ν inp ρ, v.eval ν inp ρ) :: l) := by
  have hf := isTrue_eval_tblFound_of_absent ν inp ρ k l hk n c hc
  simp [tblUpsert, eval, hf, hc, tblIns, tblMsg]

/-- A lookup finds the key of the first entry. -/
theorem eval_tblVal_cons_self (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (n : ℕ)
    (c k : STm N F W) (v : SqMsg F) (l : List (SqMsg F × SqMsg F))
    (hc : c.eval ν inp ρ = tblMsg ((k.eval ν inp ρ, v) :: l)) :
    (tblVal (n + 1) c k).eval ν inp ρ = v := by
  simp [tblVal, eval, hc, tblMsg, Msg.fst, Msg.snd, Msg.isTrue]

/-- A name occurring in a lookup occurs in the table or the key. -/
theorem occurs_tblFound (s : N.Sym) (y : N.Idx s) :
    ∀ (n : ℕ) (c k : STm N F W), (tblFound n c k).occurs s y = true →
      c.occurs s y = true ∨ k.occurs s y = true := by
  intro n
  induction n with
  | zero => intro c k h; simp [tblFound, occurs] at h
  | succ n ih =>
    intro c k h
    simp only [tblFound, occurs, Bool.or_eq_true] at h
    have h' := ih (.snd (.snd c)) k
    simp only [occurs] at h'
    grind

/-- A name occurring in the value of a lookup occurs in the table or the key. -/
theorem occurs_tblVal (s : N.Sym) (y : N.Idx s) :
    ∀ (n : ℕ) (c k : STm N F W), (tblVal n c k).occurs s y = true →
      c.occurs s y = true ∨ k.occurs s y = true := by
  intro n
  induction n with
  | zero => intro c k h; simp [tblVal, occurs] at h
  | succ n ih =>
    intro c k h
    simp only [tblVal, occurs, Bool.or_eq_true] at h
    have h' := ih (.snd (.snd c)) k
    simp only [occurs] at h'
    grind

/-- A name occurring in an upsert occurs in the table, the key or the value. -/
theorem occurs_tblUpsert (s : N.Sym) (y : N.Idx s) (n : ℕ) (c k v : STm N F W)
    (h : (tblUpsert n c k v).occurs s y = true) :
    c.occurs s y = true ∨ k.occurs s y = true ∨ v.occurs s y = true := by
  simp only [tblUpsert, tblIns, occurs, Bool.or_eq_true] at h
  have := occurs_tblFound s y n c k
  grind [occurs]

end STm

end CatCrypt.Crypto.SquirrelLogic

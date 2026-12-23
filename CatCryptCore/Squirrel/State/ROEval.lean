/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.ROSecret
public import CatCryptCore.Squirrel.State.ROReplace

/-!
# The value of a term threaded through the table, on a list of entries

`STm.roize` replaces every site `h(t, k)` of an oracle symbol by the lookup of its key in the
table term after the upsert of the key with the answer of the site. On a table term that
evaluates to the list `l`, the threaded term and the final table term are computed by a function
on the term before threading, `STm.roEval`: the sites, from left to right, upsert their keys
into the list of entries and read the value of the first entry with their key
(`STm.eval_roize`). The function reads only the term before threading, which is small, while the
threaded term nests a lookup of the depth of the table at each site.

Every site of a term reads the value of an entry of the final list with its key, and the final
list extends the list before (`STm.lLookup_mem_lUpsert`, `STm.roEval_suffix`), so that two sites
whose values agree read entries of the same list.

## Main results

* `STm.lUpsert`, `STm.lLookup` — the upsert of depth `n` and the lookup of depth `n` on a list of
  entries.
* `STm.roEval` — the value of a term and the final list of entries of its sites.
* `STm.eval_roize` — the threaded term and the final table term evaluate to the value and the
  list of `roEval`.
* `STm.roEval_suffix`, `STm.lLookup_mem_lUpsert` — the final list extends the list before, and a
  lookup after an upsert at its key reads an entry with that key.
* `STm.Deriv`, `STm.deriv_unique` — a value derived along a chain of entries, and the uniqueness
  of the chain and of its base in a list with distinct values.
* `STm.roEval_of_siteFree`, `STm.roEval_deriv`, `STm.deriv_of_siteFree` — a term without site,
  and a site with a label without site, which extends the derivation of the value of its key.
* `SqProtoS.withRO_cond_eval`, `SqProtoS.withRO_out_eval`, `SqProtoS.withRO_tbl_eval`,
  `SqProtoS.withRO_upd_single` — the condition, the output, the table and the update with sites
  of an instance at the oracle, read by `roEval` on the terms of `P`.
* `SqProtoS.withRO_tbl_cons`, `SqProtoS.withRO_tbl_storeOf`, `SqProtoS.withRO_tbl_mono` — the
  table after a history is a list of entries that only grows.
* `SqProtoS.roUpds_fst_of_none`, `SqProtoS.withRO_upd_none` — the threaded updates leave a
  cell without update unassigned.
* `SqProtoS.storeOf_append_of_only`, `SqProtoS.histBefore_split`,
  `SqProtoS.storeOf_cons_histBefore_of_only` — a cell that only one instance updates keeps, after
  newer entries, the value the instance gave it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N} {A : ActSig} {q : ℕ} {V : Type}

namespace STm

open Classical in
/-- The upsert of depth `n` of the entry `(k, v)` on a list of entries: the list when one of its
first `n` entries has the key `k`, the list with `(k, v)` prepended otherwise. -/
noncomputable def lUpsert (n : ℕ) (l : List (SqMsg F × SqMsg F)) (k v : SqMsg F) :
    List (SqMsg F × SqMsg F) :=
  if ∃ e ∈ l.take n, e.1 = k then l else (k, v) :: l

open Classical in
/-- The lookup of depth `n` of the key `k` on a list of entries: the value of the first of its
first `n` entries with the key `k`, or `false`. -/
noncomputable def lLookup (n : ℕ) (l : List (SqMsg F × SqMsg F)) (k : SqMsg F) : SqMsg F :=
  (((l.take n).find? fun e => decide (e.1 = k)).map Prod.snd).getD (.bool false)

open Classical in
/-- **The sites of a term on a list of entries.** From the number `j` of the next site and the
list `l` of the entries of the table, the value of the term and the state after its sites, as
`roize` threads them: a site `h(t, k)` of an oracle symbol, after the sites of `t` and `k`,
upserts its key `⟨tag h, ⟨t, k⟩⟩` with the answer `site j` at depth `cap` and reads its key at
depth `cap + 1`; every branch of a conditional is threaded. -/
noncomputable def roEval (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → ℕ × List (SqMsg F × SqMsg F) → SqMsg F × (ℕ × List (SqMsg F × SqMsg F))
  | .name s i, st => (.name s (ν s i), st)
  | .cst c, st => (.dat c, st)
  | .bool b, st => (.bool b, st)
  | .fn f t, st => ((roEval d site ν inp ρ t st).1 |> F.fn f, (roEval d site ν inp ρ t st).2)
  | .hash h t k, st =>
    let r₁ := roEval d site ν inp ρ t st
    let r₂ := roEval d site ν inp ρ k r₁.2
    if d.isRO h then
      (lLookup (d.cap + 1)
          (lUpsert d.cap r₂.2.2 (.pair (((d.tag h).bind Empty.elim).eval ν inp ρ) (.pair r₁.1 r₂.1))
            ((site r₂.2.1).eval ν inp ρ))
          (.pair (((d.tag h).bind Empty.elim).eval ν inp ρ) (.pair r₁.1 r₂.1)),
        (r₂.2.1 + 1, lUpsert d.cap r₂.2.2
          (.pair (((d.tag h).bind Empty.elim).eval ν inp ρ) (.pair r₁.1 r₂.1))
          ((site r₂.2.1).eval ν inp ρ)))
    else (F.hash h r₁.1 r₂.1, r₂.2)
  | .pair t u, st =>
    let r₁ := roEval d site ν inp ρ t st
    let r₂ := roEval d site ν inp ρ u r₁.2
    (.pair r₁.1 r₂.1, r₂.2)
  | .fst t, st => ((roEval d site ν inp ρ t st).1.fst, (roEval d site ν inp ρ t st).2)
  | .snd t, st => ((roEval d site ν inp ρ t st).1.snd, (roEval d site ν inp ρ t st).2)
  | .ite c t e, st =>
    let r₁ := roEval d site ν inp ρ c st
    let r₂ := roEval d site ν inp ρ t r₁.2
    let r₃ := roEval d site ν inp ρ e r₂.2
    (if r₁.1.isTrue then r₂.1 else r₃.1, r₃.2)
  | .eq t u, st =>
    let r₁ := roEval d site ν inp ρ t st
    let r₂ := roEval d site ν inp ρ u r₁.2
    (.bool (decide (r₁.1 = r₂.1)), r₂.2)
  | .input, st => (inp, st)
  | .var x, st => (ρ x, st)

open Classical in
/-- A hash of a symbol that is not an oracle symbol reads its arguments and hashes them. -/
theorem roEval_hash_of_not_ro (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (h : F.Hs) (t k : STm N F V) (hro : d.isRO h = false)
    (st : ℕ × List (SqMsg F × SqMsg F)) :
    (STm.hash h t k).roEval d site ν inp ρ st =
      (F.hash h (t.roEval d site ν inp ρ st).1
          (k.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).1,
        (k.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).2) := by
  simp [roEval, hro]

section Unfold

variable (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N) (inp : SqMsg F)
  (ρ : V → SqMsg F) (st : ℕ × List (SqMsg F × SqMsg F))

theorem roEval_ite (c t e : STm N F V) :
    (STm.ite c t e).roEval d site ν inp ρ st =
      (if (c.roEval d site ν inp ρ st).1.isTrue then
          (t.roEval d site ν inp ρ (c.roEval d site ν inp ρ st).2).1
        else (e.roEval d site ν inp ρ
          (t.roEval d site ν inp ρ (c.roEval d site ν inp ρ st).2).2).1,
        (e.roEval d site ν inp ρ (t.roEval d site ν inp ρ (c.roEval d site ν inp ρ st).2).2).2) :=
  rfl

open Classical in
theorem roEval_eq (t u : STm N F V) :
    (STm.eq t u).roEval d site ν inp ρ st =
      (.bool (decide ((t.roEval d site ν inp ρ st).1 =
          (u.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).1)),
        (u.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).2) :=
  rfl

theorem roEval_snd (t : STm N F V) :
    (STm.snd t).roEval d site ν inp ρ st =
      ((t.roEval d site ν inp ρ st).1.snd, (t.roEval d site ν inp ρ st).2) :=
  rfl

theorem roEval_fst (t : STm N F V) :
    (STm.fst t).roEval d site ν inp ρ st =
      ((t.roEval d site ν inp ρ st).1.fst, (t.roEval d site ν inp ρ st).2) :=
  rfl

theorem roEval_pair (t u : STm N F V) :
    (STm.pair t u).roEval d site ν inp ρ st =
      (.pair (t.roEval d site ν inp ρ st).1 (u.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).1,
        (u.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).2) :=
  rfl

end Unfold

/-- The upsert term evaluates to the upsert on the list of entries. -/
theorem eval_tblUpsert_lUpsert (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) (n : ℕ)
    (c k v : STm N F V) (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l) :
    (tblUpsert n c k v).eval ν inp ρ = tblMsg (lUpsert n l (k.eval ν inp ρ) (v.eval ν inp ρ)) := by
  rw [eval_tblUpsert_take ν inp ρ n c k v l hc, lUpsert]
  split_ifs <;> rfl

/-- The lookup term evaluates to the lookup on the list of entries. -/
theorem eval_tblVal_lLookup (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) (n : ℕ)
    (c k : STm N F V) (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l) :
    (tblVal n c k).eval ν inp ρ = lLookup n l (k.eval ν inp ρ) :=
  eval_tblVal_take ν inp ρ k n c l hc

/-- **The threaded term on a list of entries.** On a table term that evaluates to the list `l`,
the term threaded by `roize`, its site number and its final table term are the value, the site
number and the final list of `roEval`. -/
theorem eval_roize (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    ∀ (t : STm N F V) (st : ℕ × STm N F V) (l : List (SqMsg F × SqMsg F)),
      st.2.eval ν inp ρ = tblMsg l →
      (t.roize d site st).1.eval ν inp ρ = (t.roEval d site ν inp ρ (st.1, l)).1 ∧
        (t.roize d site st).2.1 = (t.roEval d site ν inp ρ (st.1, l)).2.1 ∧
        (t.roize d site st).2.2.eval ν inp ρ = tblMsg (t.roEval d site ν inp ρ (st.1, l)).2.2 := by
  intro t
  induction t with
  | name s i => exact fun st l hl => ⟨rfl, rfl, hl⟩
  | cst c => exact fun st l hl => ⟨rfl, rfl, hl⟩
  | bool b => exact fun st l hl => ⟨rfl, rfl, hl⟩
  | input => exact fun st l hl => ⟨rfl, rfl, hl⟩
  | var x => exact fun st l hl => ⟨rfl, rfl, hl⟩
  | fn f t ih =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := ih st l hl
    exact ⟨by simp [roize, roEval, eval, h1], by simp [roize, roEval, h2], by simp [roize, roEval, h3]⟩
  | fst t ih =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := ih st l hl
    exact ⟨by simp [roize, roEval, eval, h1], by simp [roize, roEval, h2], by simp [roize, roEval, h3]⟩
  | snd t ih =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := ih st l hl
    exact ⟨by simp [roize, roEval, eval, h1], by simp [roize, roEval, h2], by simp [roize, roEval, h3]⟩
  | pair t u iht ihu =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := iht st l hl
    obtain ⟨h4, h5, h6⟩ := ihu _ _ h3
    rw [h2] at h4 h5 h6
    exact ⟨by simp [roize, roEval, eval, h1, h4], by simp [roize, roEval, h5],
      by simp [roize, roEval, h6]⟩
  | eq t u iht ihu =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := iht st l hl
    obtain ⟨h4, h5, h6⟩ := ihu _ _ h3
    rw [h2] at h4 h5 h6
    exact ⟨by simp [roize, roEval, eval, h1, h4], by simp [roize, roEval, h5],
      by simp [roize, roEval, h6]⟩
  | ite c t e ihc iht ihe =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := ihc st l hl
    obtain ⟨h4, h5, h6⟩ := iht _ _ h3
    rw [h2] at h4 h5 h6
    obtain ⟨h7, h8, h9⟩ := ihe _ _ h6
    rw [h5] at h7 h8 h9
    exact ⟨by simp [roize, roEval, eval, h1, h4, h7], by simp [roize, roEval, h8],
      by simp [roize, roEval, h9]⟩
  | hash h t k iht ihk =>
    intro st l hl
    obtain ⟨h1, h2, h3⟩ := iht st l hl
    obtain ⟨h4, h5, h6⟩ := ihk _ _ h3
    rw [h2] at h4 h5 h6
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro]
      have hU := eval_tblUpsert_lUpsert ν inp ρ d.cap _
        (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
        (site (k.roize d site (t.roize d site st).2).2.1) _ h6
      have hK : (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1).eval
          ν inp ρ = .pair (((d.tag h).bind Empty.elim).eval ν inp ρ)
            (.pair (t.roEval d site ν inp ρ (st.1, l)).1
              (k.roEval d site ν inp ρ (t.roEval d site ν inp ρ (st.1, l)).2).1) := by
        simp [roKey, eval, h1, h4]
      rw [hK, h5] at hU
      simp only [h5]
      refine ⟨?_, ?_, ?_⟩
      · rw [eval_tblVal_lLookup ν inp ρ (d.cap + 1) _ _ _ hU, hK]
        simp [roEval, hro]
      · simp [roEval, hro]
      · rw [hU]
        simp [roEval, hro]
    · simp only [roize, hro, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp [roEval, hro, eval, h1, h4], by simp [roEval, hro, h5],
        by simp [roEval, hro, h6]⟩

/-- The upsert extends the list. -/
theorem lUpsert_suffix (n : ℕ) (l : List (SqMsg F × SqMsg F)) (k v : SqMsg F) :
    ∃ l', lUpsert n l k v = l' ++ l := by
  unfold lUpsert
  split_ifs
  · exact ⟨[], rfl⟩
  · exact ⟨[(k, v)], rfl⟩

/-- **The final list extends the list before.** -/
theorem roEval_suffix (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) :
    ∀ (t : STm N F V) (st : ℕ × List (SqMsg F × SqMsg F)),
      ∃ l', (t.roEval d site ν inp ρ st).2.2 = l' ++ st.2 := by
  intro t
  induction t with
  | name s i => exact fun st => ⟨[], rfl⟩
  | cst c => exact fun st => ⟨[], rfl⟩
  | bool b => exact fun st => ⟨[], rfl⟩
  | input => exact fun st => ⟨[], rfl⟩
  | var x => exact fun st => ⟨[], rfl⟩
  | fn f t ih => exact fun st => ih st
  | fst t ih => exact fun st => ih st
  | snd t ih => exact fun st => ih st
  | pair t u iht ihu =>
    intro st
    obtain ⟨l₁, h₁⟩ := iht st
    obtain ⟨l₂, h₂⟩ := ihu (t.roEval d site ν inp ρ st).2
    exact ⟨l₂ ++ l₁, by simp [roEval, h₂, h₁]⟩
  | eq t u iht ihu =>
    intro st
    obtain ⟨l₁, h₁⟩ := iht st
    obtain ⟨l₂, h₂⟩ := ihu (t.roEval d site ν inp ρ st).2
    exact ⟨l₂ ++ l₁, by simp [roEval, h₂, h₁]⟩
  | ite c t e ihc iht ihe =>
    intro st
    obtain ⟨l₁, h₁⟩ := ihc st
    obtain ⟨l₂, h₂⟩ := iht (c.roEval d site ν inp ρ st).2
    obtain ⟨l₃, h₃⟩ := ihe (t.roEval d site ν inp ρ (c.roEval d site ν inp ρ st).2).2
    exact ⟨l₃ ++ l₂ ++ l₁, by simp [roEval, h₃, h₂, h₁]⟩
  | hash h t k iht ihk =>
    intro st
    obtain ⟨l₁, h₁⟩ := iht st
    obtain ⟨l₂, h₂⟩ := ihk (t.roEval d site ν inp ρ st).2
    by_cases hro : d.isRO h = true
    · obtain ⟨l₃, h₃⟩ := lUpsert_suffix (F := F) d.cap
        (k.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).2.2
        (.pair (((d.tag h).bind Empty.elim).eval ν inp ρ)
          (.pair (t.roEval d site ν inp ρ st).1
            (k.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).1))
        ((site (k.roEval d site ν inp ρ (t.roEval d site ν inp ρ st).2).2.1).eval ν inp ρ)
      refine ⟨l₃ ++ l₂ ++ l₁, ?_⟩
      simp only [roEval, hro, ↓reduceIte]
      rw [h₃, h₂, h₁]
      simp
    · exact ⟨l₂ ++ l₁, by simp [roEval, hro, h₂, h₁]⟩

/-- **A lookup after an upsert at its key** reads an entry of the upserted list with that key. -/
theorem lLookup_mem_lUpsert (n : ℕ) (l : List (SqMsg F × SqMsg F)) (k v : SqMsg F) :
    (k, lLookup (n + 1) (lUpsert n l k v) k) ∈ lUpsert n l k v := by
  classical
  unfold lUpsert
  split_ifs with h
  · obtain ⟨e, he, hek⟩ := h
    have hex : ∃ e ∈ l.take (n + 1), e.1 = k :=
      ⟨e, List.take_subset_take_left l (Nat.le_succ n) he, hek⟩
    cases hf : (l.take (n + 1)).find? fun e => decide (e.1 = k) with
    | none =>
      obtain ⟨e', he', hk'⟩ := hex
      have := List.find?_eq_none.mp hf e' he'
      simp [hk'] at this
    | some e' =>
      have hk' : e'.1 = k := by simpa using List.find?_some hf
      have hm : e' ∈ l := List.mem_of_mem_take (List.mem_of_find?_eq_some hf)
      simp only [lLookup, hf, Option.map_some, Option.getD_some]
      rw [← hk']
      exact hm
  · simp [lLookup]

/-- **A value derived in a list of entries** from the base `b` along the steps `L`, the
outermost step first: a step `(tg, lab)` reads an entry with the key `⟨tg, ⟨lab, w⟩⟩` at the
value `w` derived by the steps below it. -/
def Deriv (l : List (SqMsg F × SqMsg F)) (b : SqMsg F) :
    List (SqMsg F × SqMsg F) → SqMsg F → Prop
  | [], v => v = b
  | s :: L, v => ∃ w, Deriv l b L w ∧ (.pair s.1 (.pair s.2 w), v) ∈ l

/-- A derivation in a list is a derivation in every list that contains it. -/
theorem Deriv.mono {l l' : List (SqMsg F × SqMsg F)} (hl : ∀ e ∈ l, e ∈ l') (b : SqMsg F) :
    ∀ (L : List (SqMsg F × SqMsg F)) (v : SqMsg F), Deriv l b L v → Deriv l' b L v
  | [], _, h => h
  | _ :: L, _, ⟨w, hw, he⟩ => ⟨w, Deriv.mono hl b L w hw, hl _ he⟩

/-- In a list with distinct values, two entries with the same value have the same key. -/
theorem key_eq_of_nodup {l : List (SqMsg F × SqMsg F)} (hnd : (l.map Prod.snd).Nodup)
    {k k' v : SqMsg F} (h : (k, v) ∈ l) (h' : (k', v) ∈ l) : k = k' := by
  have := List.inj_on_of_nodup_map hnd h h' rfl
  exact (Prod.mk.inj this).1

/-- **Uniqueness of derivations.** In a list with distinct values, two derivations of the same
value from bases that are values of entries with the tag `tg₀`, along steps whose tags are not
`tg₀`, have the same steps and the same base. -/
theorem deriv_unique {l : List (SqMsg F × SqMsg F)} (hnd : (l.map Prod.snd).Nodup)
    (tg₀ b b' : SqMsg F) (hb : ∃ K, (.pair tg₀ K, b) ∈ l) (hb' : ∃ K, (.pair tg₀ K, b') ∈ l) :
    ∀ (L L' : List (SqMsg F × SqMsg F)) (v : SqMsg F), (∀ s ∈ L, s.1 ≠ tg₀) →
      (∀ s ∈ L', s.1 ≠ tg₀) → Deriv l b L v → Deriv l b' L' v → L = L' ∧ b = b'
  | [], [], v, _, _, h, h' => ⟨rfl, h.symm.trans h'⟩
  | [], s :: L', v, _, hL', h, ⟨w', _, he'⟩ => by
    obtain ⟨K, hK⟩ := hb
    change v = b at h
    subst h
    have := key_eq_of_nodup hnd hK he'
    exact absurd (Msg.pair.inj this).1.symm (hL' s List.mem_cons_self)
  | s :: L, [], v, hL, _, ⟨w, _, he⟩, h' => by
    obtain ⟨K, hK⟩ := hb'
    change v = b' at h'
    subst h'
    have := key_eq_of_nodup hnd hK he
    exact absurd (Msg.pair.inj this).1.symm (hL s List.mem_cons_self)
  | s :: L, s' :: L', v, hL, hL', ⟨w, hw, he⟩, ⟨w', hw', he'⟩ => by
    have hk := key_eq_of_nodup hnd he he'
    obtain ⟨h1, h2⟩ := Msg.pair.inj hk
    obtain ⟨h3, h4⟩ := Msg.pair.inj h2
    subst h4
    obtain ⟨ih1, ih2⟩ := deriv_unique hnd tg₀ b b' hb hb' L L' w
      (fun t ht => hL t (List.mem_cons_of_mem _ ht)) (fun t ht => hL' t (List.mem_cons_of_mem _ ht))
      hw hw'
    exact ⟨by rw [ih1, Prod.ext h1 h3], ih2⟩

/-- A term without site reads its value and leaves the state. -/
theorem roEval_of_siteFree (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) :
    ∀ (t : STm N F V), t.siteFree d = true → ∀ st, t.roEval d site ν inp ρ st = (t.eval ν inp ρ, st) := by
  intro t
  induction t with
  | name s i => exact fun _ st => rfl
  | cst c => exact fun _ st => rfl
  | bool b => exact fun _ st => rfl
  | input => exact fun _ st => rfl
  | var x => exact fun _ st => rfl
  | fn f t ih =>
    intro ht st
    simp only [siteFree] at ht
    simp [roEval, ih ht, eval]
  | fst t ih =>
    intro ht st
    simp only [siteFree] at ht
    simp [roEval, ih ht, eval]
  | snd t ih =>
    intro ht st
    simp only [siteFree] at ht
    simp [roEval, ih ht, eval]
  | pair t u iht ihu =>
    intro ht st
    simp only [siteFree, Bool.and_eq_true] at ht
    simp [roEval, iht ht.1, ihu ht.2, eval]
  | eq t u iht ihu =>
    intro ht st
    simp only [siteFree, Bool.and_eq_true] at ht
    simp [roEval, iht ht.1, ihu ht.2, eval]
  | ite c t e ihc iht ihe =>
    intro ht st
    simp only [siteFree, Bool.and_eq_true] at ht
    simp [roEval, ihc ht.1.1, iht ht.1.2, ihe ht.2, eval]
  | hash h t k iht ihk =>
    intro ht st
    simp only [siteFree, Bool.and_eq_true, Bool.not_eq_true'] at ht
    simp [roEval, ht.1.1, iht ht.1.2, ihk ht.2, eval]

/-- **A step of a chain of sites.** A site `h(t, k)` of an oracle symbol with a label `t` without
site extends a derivation of the value of its key `k` by the step of its tag and label. -/
theorem roEval_deriv (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (h : F.Hs) (t k : STm N F V) (hro : d.isRO h = true)
    (ht : t.siteFree d = true) (st : ℕ × List (SqMsg F × SqMsg F)) (b : SqMsg F)
    (L : List (SqMsg F × SqMsg F))
    (hk : Deriv (k.roEval d site ν inp ρ st).2.2 b L (k.roEval d site ν inp ρ st).1) :
    Deriv ((STm.hash h t k).roEval d site ν inp ρ st).2.2 b
      ((((d.tag h).bind Empty.elim).eval ν inp ρ, t.eval ν inp ρ) :: L)
      ((STm.hash h t k).roEval d site ν inp ρ st).1 := by
  have h1 := roEval_of_siteFree d site ν inp ρ t ht st
  obtain ⟨l', hl'⟩ := lUpsert_suffix (F := F) d.cap (k.roEval d site ν inp ρ st).2.2
    (.pair (((d.tag h).bind Empty.elim).eval ν inp ρ)
      (.pair (t.eval ν inp ρ) (k.roEval d site ν inp ρ st).1))
    ((site (k.roEval d site ν inp ρ st).2.1).eval ν inp ρ)
  simp only [roEval, hro, ↓reduceIte, h1]
  refine ⟨(k.roEval d site ν inp ρ st).1, Deriv.mono (fun e he => ?_) b L _ hk,
    lLookup_mem_lUpsert _ _ _ _⟩
  rw [hl']
  exact List.mem_append_right _ he

/-- A derivation from a value read without site is the derivation without steps. -/
theorem deriv_of_siteFree (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (k : STm N F V) (hk : k.siteFree d = true)
    (st : ℕ × List (SqMsg F × SqMsg F)) :
    Deriv (k.roEval d site ν inp ρ st).2.2 (k.eval ν inp ρ) [] (k.roEval d site ν inp ρ st).1 := by
  rw [roEval_of_siteFree d site ν inp ρ k hk]
  rfl

/-- **A checked decryption.** A condition `if PH then (if snd (h(C, M)) = AD then true else
false) else false` with a hash `h` that is not an oracle symbol and pieces without site other
than `M` holds only when the second component of `h(C, M)` is `AD`, at the value of `M` on the
list; its sites are those of `M`. -/
theorem roEval_checked (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (h : F.Hs) (hro : d.isRO h = false)
    (PH C M AD : STm N F V) (hPH : PH.siteFree d = true) (hC : C.siteFree d = true)
    (hAD : AD.siteFree d = true) (st : ℕ × List (SqMsg F × SqMsg F))
    (ht : ((STm.ite PH (.ite (.eq (.snd (.hash h C M)) AD) (.bool true) (.bool false))
      (.bool false)).roEval d site ν inp ρ st).1.isTrue = true) :
    (F.hash h (C.eval ν inp ρ) (M.roEval d site ν inp ρ st).1).snd = AD.eval ν inp ρ ∧
      ((STm.ite PH (.ite (.eq (.snd (.hash h C M)) AD) (.bool true) (.bool false))
        (.bool false)).roEval d site ν inp ρ st).2 = (M.roEval d site ν inp ρ st).2 := by
  rw [roEval_ite, roEval_ite, roEval_eq, roEval_snd, roEval_hash_of_not_ro d site ν inp ρ h C M hro,
    roEval_of_siteFree d site ν inp ρ PH hPH, roEval_of_siteFree d site ν inp ρ C hC,
    roEval_of_siteFree d site ν inp ρ AD hAD] at ht ⊢
  simp only [roEval_of_siteFree d site ν inp ρ (.bool true) rfl,
    roEval_of_siteFree d site ν inp ρ (.bool false) rfl] at ht ⊢
  refine ⟨?_, trivial⟩
  by_contra h2
  simp only [Msg.isTrue] at ht
  split at ht <;> simp_all [eval]

end STm

namespace SqProtoS

variable {C : CellSig}

/-- **The condition of an instance at the oracle**, on the list of entries of its table: the
value of `roEval` at the condition of `P` from site `0`. -/
theorem withRO_cond_eval (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (l : List (SqMsg F × SqMsg F)) (hl : ρ C.roTbl = tblMsg l) :
    ((P.withRO d).cond (.inl a) i).eval ν inp ρ =
      ((liftC (P.cond a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (0, l)).1 :=
  (STm.eval_roize d _ ν inp ρ (liftC (P.cond a i)) (0, .var C.roTbl) l hl).1

/-- **The output of an instance at the oracle**, on the list of entries of its table: the value
of `roEval` at the output of `P` from the state after the condition. -/
theorem withRO_out_eval (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (l : List (SqMsg F × SqMsg F)) (hl : ρ C.roTbl = tblMsg l) :
    ((P.withRO d).out (.inl a) i).eval ν inp ρ =
      ((liftC (P.out a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ
        ((liftC (P.cond a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (0, l)).2).1 := by
  obtain ⟨-, h2, h3⟩ := STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC (P.cond a i))
    (0, .var C.roTbl) l hl
  have h := (STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC (P.out a i))
    ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2 _ h3).1
  rw [h2] at h
  exact h

/-- **The table after an instance at the oracle** extends the list of entries after the sites of
its condition and its output. -/
theorem withRO_tbl_eval (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (l : List (SqMsg F × SqMsg F)) (hl : ρ C.roTbl = tblMsg l) :
    ∃ l', (P.roThread d a i).2.2.eval ν inp ρ = tblMsg (l' ++
      ((liftC (P.out a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ
        ((liftC (P.cond a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (0, l)).2).2.2) := by
  obtain ⟨-, h2, h3⟩ := STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC (P.cond a i))
    (0, .var C.roTbl) l hl
  obtain ⟨-, h5, h6⟩ := STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC (P.out a i))
    ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2 _ h3
  rw [h2] at h5 h6
  obtain ⟨l', hl', -, -⟩ := (tblStep_roUpds P d a i ν inp ρ (Finset.univ : Finset (CRef C)).toList
    ((liftC (P.out a i)).roize d (d.siteAns (.inl ⟨a, i⟩))
      ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2).2).2 _ h6
  exact ⟨_, hl'⟩

/-- **The table grows along a step**: after any entry the table of `P.withRO d` is the table
before with entries prepended. -/
theorem withRO_tbl_cons (P : SqProtoS N F A C) (d : ROSpot N F A q) (ν : NameVal N)
    (x : Entry (A.withRO q) (SqMsg F)) (h : SqHist F (A.withRO q)) (l : List (SqMsg F × SqMsg F))
    (hl : (P.withRO d).cellVal ν ((P.withRO d).storeOf ν h) C.roTbl = tblMsg l) :
    ∃ l', (P.withRO d).cellVal ν ((P.withRO d).storeOf ν (x :: h)) C.roTbl = tblMsg (l' ++ l) := by
  by_cases hx : x.exec = true
  · simp only [storeOf, hx, ↓reduceIte]
    rw [cellVal_updStore]
    obtain ⟨a | u, i, inp, ex, out⟩ := x
    · change ∃ l', ((P.roThread d a i).2.2).eval ν inp _ = _
      obtain ⟨l₁, h₁⟩ := withRO_tbl_eval P d a i ν inp _ l hl
      obtain ⟨l₂, h₂⟩ := STm.roEval_suffix d (d.siteAns (.inl ⟨a, i⟩)) ν inp
        ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (liftC (P.out a i))
        ((liftC (P.cond a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp
          ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (0, l)).2
      obtain ⟨l₃, h₃⟩ := STm.roEval_suffix d (d.siteAns (.inl ⟨a, i⟩)) ν inp
        ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (liftC (P.cond a i)) (0, l)
      refine ⟨l₁ ++ l₂ ++ l₃, ?_⟩
      rw [h₁, h₂, h₃]
      simp
    · change ∃ l', (roQuery d i).eval ν inp _ = _
      rcases STm.eval_tblUpsert_cases ν inp ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h))
          d.cap (.var C.roTbl) .input (d.siteAns (.inr i) 0) l hl with he | he
      · exact ⟨[], by simpa [roQuery] using he⟩
      · exact ⟨[_], by simpa [roQuery] using he⟩
  · simp only [storeOf, Bool.not_eq_true] at hx ⊢
    simp only [hx, Bool.false_eq_true, ↓reduceIte]
    exact ⟨[], hl⟩

/-- The table of `P.withRO d` after a history is a list of entries. -/
theorem withRO_tbl_storeOf (P : SqProtoS N F A C) (d : ROSpot N F A q) (ν : NameVal N) :
    ∀ h : SqHist F (A.withRO q),
      ∃ l, (P.withRO d).cellVal ν ((P.withRO d).storeOf ν h) C.roTbl = tblMsg l
  | [] => ⟨[], rfl⟩
  | x :: h => by
    obtain ⟨l, hl⟩ := withRO_tbl_storeOf P d ν h
    obtain ⟨l', hl'⟩ := withRO_tbl_cons P d ν x h l hl
    exact ⟨_, hl'⟩

/-- **The table only grows**: the entries of the table after an entry of a history are entries of
the table after the history. -/
theorem withRO_tbl_mono (P : SqProtoS N F A C) (d : ROSpot N F A q) (ν : NameVal N) :
    ∀ (h : SqHist F (A.withRO q)) (z : Entry (A.withRO q) (SqMsg F)), z ∈ h →
      ∀ e ∈ tblEntries ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν (z :: histBefore h z))
        C.roTbl), e ∈ tblEntries ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h) C.roTbl)
  | [], z, hz => by simp at hz
  | y :: h, z, hz => by
    intro e he
    by_cases hzy : z = y
    · subst hzy
      rwa [histBefore_cons_self] at he
    · rw [histBefore_cons_of_ne h hzy] at he
      have he' := withRO_tbl_mono P d ν h z (List.mem_of_ne_of_mem hzy hz) e he
      obtain ⟨l, hl⟩ := withRO_tbl_storeOf P d ν h
      obtain ⟨l', hl'⟩ := withRO_tbl_cons P d ν y h l hl
      rw [hl] at he'
      rw [hl']
      simp only [tblEntries_tblMsg] at he' ⊢
      exact List.mem_append_right _ he'

/-- Updates without site leave the state of the thread. -/
theorem roUpds_snd_of_siteFree (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act)
    (i : A.Ix a) :
    ∀ (L : List (CRef C)), (∀ r ∈ L, ∀ u, P.upd a i r = some u → u.siteFree d = true) →
      ∀ st, (P.roUpds d a i L st).2 = st
  | [], _, st => rfl
  | r :: L, hL, st => by
    rw [roUpds_cons]
    cases hu : P.upd a i r with
    | none => exact roUpds_snd_of_siteFree P d a i L (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')) st
    | some u =>
      simp only
      rw [STm.roize_of_siteFree d _ (liftC u) (by rw [siteFree_liftC]; exact hL r List.mem_cons_self u hu)]
      exact roUpds_snd_of_siteFree P d a i L (fun r' hr' => hL r' (List.mem_cons_of_mem _ hr')) st

/-- **A single update with sites.** When every update of `(a, i)` other than that of the cell
`r₀` has no site, the thread of the updates gives `r₀` the threaded update from the state before
the updates, and ends at the state after it. -/
theorem roUpds_single (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (r₀ : CRef C) (u : STm N F (CRef C)) (hu : P.upd a i r₀ = some u)
    (hoth : ∀ r u', r ≠ r₀ → P.upd a i r = some u' → u'.siteFree d = true) :
    ∀ (L : List (CRef C)), L.Nodup → r₀ ∈ L → ∀ st,
      (P.roUpds d a i L st).1 r₀ = some ((liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1 ∧
        (P.roUpds d a i L st).2 = ((liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2
  | [], _, h, _ => by simp at h
  | r :: L, hnd, hr, st => by
    rw [List.nodup_cons] at hnd
    rw [roUpds_cons]
    by_cases hrr : r = r₀
    · subst hrr
      rw [hu]
      refine ⟨by simp, ?_⟩
      exact roUpds_snd_of_siteFree P d a i L (fun r' hr' u' hu' => hoth r' u'
        (fun h => hnd.1 (h ▸ hr')) hu') _
    · have hr' : r₀ ∈ L := by
        rcases List.mem_cons.mp hr with h | h
        · exact absurd h.symm hrr
        · exact h
      cases hur : P.upd a i r with
      | none => exact roUpds_single P d a i r₀ u hu hoth L hnd.2 hr' st
      | some u' =>
        simp only
        rw [STm.roize_of_siteFree d _ (liftC u') (by rw [siteFree_liftC]; exact hoth r u' hrr hur)]
        obtain ⟨h1, h2⟩ := roUpds_single P d a i r₀ u hu hoth L hnd.2 hr' st
        exact ⟨by simp [Ne.symm hrr, h1], h2⟩

/-- **The update of a cell with sites** of an instance at the oracle, on the list of entries of
its table, when every other update has no site: the value of `roEval` at the update from the
state after the condition and the output, and the table after the instance is the list after it. -/
theorem withRO_upd_single (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (l : List (SqMsg F × SqMsg F)) (hl : ρ C.roTbl = tblMsg l) (r₀ : CRef C)
    (u : STm N F (CRef C)) (hu : P.upd a i r₀ = some u)
    (hoth : ∀ r u', r ≠ r₀ → P.upd a i r = some u' → u'.siteFree d = true) :
    ((P.roThread d a i).1.2.2 r₀).map (fun t => t.eval ν inp ρ) =
        some ((liftC u).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ
          ((liftC (P.out a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ
            ((liftC (P.cond a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (0, l)).2).2).1 ∧
      (P.roThread d a i).2.2.eval ν inp ρ = tblMsg ((liftC u).roEval d (d.siteAns (.inl ⟨a, i⟩))
        ν inp ρ ((liftC (P.out a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ
          ((liftC (P.cond a i)).roEval d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (0, l)).2).2).2.2 := by
  obtain ⟨-, h2, h3⟩ := STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC (P.cond a i))
    (0, .var C.roTbl) l hl
  obtain ⟨-, h5, h6⟩ := STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC (P.out a i))
    ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2 _ h3
  rw [h2] at h5 h6
  obtain ⟨h7, -, h9⟩ := STm.eval_roize d (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (liftC u)
    ((liftC (P.out a i)).roize d (d.siteAns (.inl ⟨a, i⟩))
      ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2).2 _ h6
  rw [h5] at h7 h9
  obtain ⟨u1, u2⟩ := roUpds_single P d a i r₀ u hu hoth (Finset.univ : Finset (CRef C)).toList
    (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ _))
    ((liftC (P.out a i)).roize d (d.siteAns (.inl ⟨a, i⟩))
      ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2).2
  refine ⟨?_, ?_⟩
  · rw [roThread_eq]
    simp only
    erw [u1]
    simp [h7]
  · rw [roThread_eq]
    simp only
    erw [u2]
    exact h9

/-- **The values of a lazily sampled table are answers**: after every history, the table holds
entries whose values are names of the answer symbols. -/
theorem TableLazyM.val_name {A' : ActSig} {P : SqProtoS N F A' C} {tbl : CRef C} {ι : Type}
    {s : ι → N.Sym} {ans : (j : ι) → (a : A'.Act) → A'.Ix a → Option (N.Idx (s j))}
    (hP : P.TableLazyM tbl s ans) (ν : NameVal N) :
    ∀ h : SqHist F A', ∃ l, P.cellVal ν (P.storeOf ν h) tbl = tblMsg l ∧
      ∀ e ∈ l, ∃ j y, e.2 = .name (s j) (ν (s j) y)
  | [] => ⟨[], by simp [storeOf, cellVal, hP.init_tbl], by simp⟩
  | x :: h => by
    obtain ⟨l, hl, hmem⟩ := TableLazyM.val_name hP ν h
    by_cases hex : x.exec = true
    · have hstore : P.storeOf ν (x :: h) = P.updStore ν (P.storeOf ν h) x.act x.ix x.inp := by
        simp [storeOf, hex]
      rw [hstore]
      cases hu : P.upd x.act x.ix tbl with
      | none => exact ⟨l, by simpa [cellVal, updStore, hu] using hl, hmem⟩
      | some u =>
        obtain ⟨l', hu', -, hent⟩ :=
          hP.upd_tbl x.act x.ix u hu ν x.inp (P.cellVal ν (P.storeOf ν h)) l hl
        refine ⟨l' ++ l, by simp [cellVal, updStore, hu, hu'], fun e he => ?_⟩
        rcases List.mem_append.mp he with he | he
        · obtain ⟨j, y, -, hy⟩ := hent e he
          exact ⟨j, y, hy⟩
        · exact hmem e he
    · have hstore : P.storeOf ν (x :: h) = P.storeOf ν h := by simp [storeOf, hex]
      rw [hstore]
      exact ⟨l, hl, hmem⟩

/-- The threaded updates of an instance leave the cells it does not update without update. -/
theorem roUpds_fst_of_none (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (r₀ : CRef C) (h₀ : P.upd a i r₀ = none) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)), (P.roUpds d a i L st).1 r₀ = none
  | [], _ => rfl
  | r :: rs, st => by
    rw [roUpds_cons]
    cases hu : P.upd a i r with
    | none => exact roUpds_fst_of_none P d a i r₀ h₀ rs st
    | some u =>
      have hne : r₀ ≠ r := fun h => by rw [h, hu] at h₀; cases h₀
      simp only [hne, ↓reduceIte]
      exact roUpds_fst_of_none P d a i r₀ h₀ rs _

/-- An instance at the oracle updates a cell of `P` only where `P` updates it. -/
theorem withRO_upd_none (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (r₀ : CRef C) (h₀ : P.upd a i r₀ = none) :
    (P.withRO d).upd (.inl a) i (CellSig.embRef r₀) = none :=
  roUpds_fst_of_none P d a i r₀ h₀ _ _

/-- **A cell of one writer keeps its value.** If no instance other than that of `z` updates the
cell `r₀`, the newer entries `h₁` do not contain the instance of `z`, then the store after
`h₁ ++ h₀` holds at `r₀` what the store after `h₀` holds. -/
theorem storeOf_append_of_only (P : SqProtoS N F A C) (ν : NameVal N) (r₀ : CRef C)
    (k : (a : A.Act) × A.Ix a) (honly : ∀ a i, (⟨a, i⟩ : (a : A.Act) × A.Ix a) ≠ k →
      P.upd a i r₀ = none) (h₀ : SqHist F A) :
    ∀ h₁ : SqHist F A, k ∉ h₁.map Entry.key → P.storeOf ν (h₁ ++ h₀) r₀ = P.storeOf ν h₀ r₀
  | [], _ => rfl
  | x :: h₁, hk => by
    rw [List.map_cons, List.mem_cons, not_or] at hk
    have ih := storeOf_append_of_only P ν r₀ k honly h₀ h₁ hk.2
    have hx : P.upd x.act x.ix r₀ = none := honly x.act x.ix fun h => hk.1 h.symm
    rw [List.cons_append]
    by_cases hex : x.exec = true
    · simp only [storeOf, hex, ↓reduceIte, updStore, hx, ih]
    · simp only [storeOf, hex, Bool.false_eq_true, ↓reduceIte, ih]

/-- A history with the entry `z` is a list of newer entries, `z` and the history before `z`. -/
theorem histBefore_split {M : Type} (z : Entry A M) :
    ∀ h : Hist A M, z ∈ h → ∃ h₁, h = h₁ ++ z :: histBefore h z
  | [], hz => absurd hz List.not_mem_nil
  | y :: h, hz => by
    by_cases hyz : y = z
    · subst hyz
      exact ⟨[], by rw [histBefore_cons_self]; rfl⟩
    · obtain ⟨h₁, hh⟩ := histBefore_split z h (List.mem_of_ne_of_mem (fun e => hyz e.symm) hz)
      refine ⟨y :: h₁, ?_⟩
      rw [histBefore_cons_of_ne h (fun e => hyz e.symm), List.cons_append, ← hh]

/-- **A cell of one writer after a history.** If no instance other than that of `z` updates the
cell `r₀` and the instances of the history are distinct, the store after the history holds at
`r₀` what the store after `z` holds. -/
theorem storeOf_cons_histBefore_of_only (P : SqProtoS N F A C) (ν : NameVal N) (r₀ : CRef C)
    (z : Entry A (SqMsg F))
    (honly : ∀ a i, (⟨a, i⟩ : (a : A.Act) × A.Ix a) ≠ z.key → P.upd a i r₀ = none)
    (h : SqHist F A) (hnd : (h.map Entry.key).Nodup) (hz : z ∈ h) :
    P.storeOf ν h r₀ = P.storeOf ν (z :: histBefore h z) r₀ := by
  obtain ⟨h₁, hh⟩ := histBefore_split z h hz
  have hk : z.key ∉ h₁.map Entry.key := by
    rw [hh, List.map_append, List.map_cons] at hnd
    exact fun hm => (List.nodup_append.mp hnd).2.2 _ hm _ List.mem_cons_self rfl
  conv_lhs => rw [hh]
  exact storeOf_append_of_only P ν r₀ z.key honly _ h₁ hk

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

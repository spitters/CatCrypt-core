/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RFBirthday

/-!
# The random oracle as a lazily sampled table

A hash symbol read as a random oracle is a table cell. In the protocol `SqProtoS.withRO` every
site `h(t, k)` of a symbol with `isRO h` becomes a lookup-or-insert at the key
`⟨tag h, ⟨t, k⟩⟩` with the answer name of its site, nested sites innermost first, and the
adversary gets `q` instances of a hash-query action that look up or insert their input. This is
the reading of the random-oracle macro of CryptoVerif (a lazily sampled table and an oracle).

The condition, the output and the updates of an action instance are evaluated at the store
before the action; their sites are threaded through one table term in this order, so that a key
inserted by the condition is found by the output. Site `j` of an instance of the action `b`
answers with a name of its own symbol `ans b j`, at the index `ix j x` of the instance `x`: an
instance has at most one answer name of each symbol, which is the form of `SqProtoS.LazyAns`, and
the sites of different actions have different symbols, so that a key derived at one site of an
action is a name of its own.

## Main results

* `ActSig.withRO`, `CellSig.withTbl` — the actions with the hash queries and the cells with the
  table cell.
* `ROSpot` — the random-oracle symbols, their tags, the answer symbols and their indices.
* `ROSpot.roAns_of_occurs`, `ROSpot.roAns_inj` — an answer name in an answer of an instance is
  the answer of the instance at its symbol; distinct instances have distinct answers.
* `STm.roize` — the sites of a term threaded through a table term.
* `STm.eval_roize_absent`, `STm.eval_roize_hit` — a site whose key is absent from the table
  evaluates to its answer name, a site whose key is present to the value of the table.
* `STm.eval_tblFound_take`, `STm.eval_tblVal_take` — lookups of depth `n` on every table.
* `STm.TblStep`, `STm.tblStep_roize` — the final table term of `roize` is the table before with
  entries prepended whose values are answers of distinct sites.
* `SiteThread`, `SqProtoS.roUpdsOf`, `SqProtoS.roThreadOf` — the updates and the thread of an
  instance with its sites threaded by a given threading; `SqProtoS.roUpds`, `SqProtoS.roThread` at
  `STm.roize`.
* `SqProtoS.withRO` — the protocol at the random oracle.
* `SqProtoS.AnsFree` — the answer symbols do not occur in a protocol.
* `SqProtoS.TableLazyM`, `SqProtoS.TableLazyM.distinct_of_good` — a table cell whose entries are
  answers of several lazy symbols, and the distinct values of the table on a history without a
  collision of answers.
* `SqProtoS.withRO_tableLazy` — the table of `P.withRO d` is lazily sampled.
* `SqSigMap`, `STm.mapSig`, `SqProtoS.mapSig` — protocols along a map of signatures, by which a
  protocol is read over a name signature with answer symbols.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N}

/-! ## Actions and cells -/

/-- The action signature with the hash-query action `inr ()` of `q` instances. -/
def ActSig.withRO (A : ActSig) (q : ℕ) : ActSig where
  Act := A.Act ⊕ Unit
  Ix := Sum.elim A.Ix fun _ => Fin q
  ixFin a := by cases a <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  ixDec a := by cases a <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- The instance of an action of `A.withRO q`: an instance of `A` or a hash query. -/
def ActSig.roInst {A : ActSig} {q : ℕ} :
    (a : (A.withRO q).Act) → (A.withRO q).Ix a → ((a : A.Act) × A.Ix a) ⊕ Fin q
  | .inl a, i => .inl ⟨a, i⟩
  | .inr _, k => .inr k

/-- The instances of `A` and `q` hash queries. -/
def ActSig.InstQ (A : ActSig) (q : ℕ) : Type := ((a : A.Act) × A.Ix a) ⊕ Fin q

/-- The instances and hash queries are finite. -/
instance ActSig.InstQ.fintype (A : ActSig) (q : ℕ) : Fintype (A.InstQ q) :=
  inferInstanceAs (Fintype (((a : A.Act) × A.Ix a) ⊕ Fin q))

/-- The instances and hash queries have decidable equality. -/
instance ActSig.InstQ.decEq (A : ActSig) (q : ℕ) : DecidableEq (A.InstQ q) :=
  inferInstanceAs (DecidableEq (((a : A.Act) × A.Ix a) ⊕ Fin q))

/-- The action of an instance: `inl a` for an instance of `a`, `inr ()` for a hash query. -/
def ActSig.instAct {A : ActSig} {q : ℕ} : ((a : A.Act) × A.Ix a) ⊕ Fin q → A.Act ⊕ Unit
  | .inl x => .inl x.1
  | .inr _ => .inr ()

/-- The cell signature with one more cell, the table. -/
def CellSig.withTbl (C : CellSig) : CellSig where
  Cell := C.Cell ⊕ Unit
  Idx := Sum.elim C.Idx fun _ => Unit
  idxFin c := by cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  idxDec c := by cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- The table cell. -/
def CellSig.roTbl (C : CellSig) : CRef C.withTbl := ⟨.inr (), ()⟩

/-- A cell of `C` as a cell of `C.withTbl`. -/
def CellSig.embRef {C : CellSig} (r : CRef C) : CRef C.withTbl := ⟨.inl r.1, r.2⟩

/-! ## The data of the random oracle -/

/-- The data of a random oracle over the actions `A` with `q` hash queries: the symbols `isRO`
read as the oracle, a closed name-free tag of each symbol, injective on them, an answer symbol
`ans b j` for each action `b` (an action of `A` or the hash queries `inr ()`) and each of the
`nsite` sites of an instance, with an index `ix j x` for each instance `x`, injective on the
instances of each action, and the depth `cap` of the table lookups. -/
structure ROSpot (N : NameSig) (F : FunSig N) (A : ActSig) (q : ℕ) where
  /-- The hash symbols read as the oracle. -/
  isRO : F.Hs → Bool
  /-- The tag of a hash symbol in the keys of the table. -/
  tag : F.Hs → STm N F Empty
  /-- No name occurs in a tag. -/
  tag_occ : ∀ h s y, (tag h).occurs s y = false
  /-- The tags of the oracle symbols are distinct. -/
  tag_inj : ∀ h h', isRO h = true → isRO h' = true → ∀ ν : NameVal N,
    (tag h).eval ν .empty Empty.elim = (tag h').eval ν .empty Empty.elim → h = h'
  /-- The number of answer symbols, a bound on the sites of an instance. -/
  nsite : ℕ
  /-- The answer symbol of an action at a site. -/
  ans : (A.Act ⊕ Unit) → Fin nsite → N.Sym
  /-- Distinct pairs of an action and a site have distinct answer symbols. -/
  ans_inj : Function.Injective (Function.uncurry ans)
  /-- The index of the answer name of an instance at a site. -/
  ix : (j : Fin nsite) → (x : A.InstQ q) → N.Idx (ans (ActSig.instAct x) j)
  /-- Distinct instances of an action have distinct answer names at each site. -/
  ix_inj_act : ∀ j (a : A.Act) (i i' : A.Ix a),
    ix j (.inl ⟨a, i⟩) = ix j (.inl ⟨a, i'⟩) → i = i'
  /-- Distinct hash queries have distinct answer names at each site. -/
  ix_inj_qry : ∀ j (k k' : Fin q), ix j (.inr k) = ix j (.inr k') → k = k'
  /-- The depth of the table lookups. -/
  cap : ℕ

namespace ROSpot

variable {A : ActSig} {q : ℕ}

/-- The answer name of the instance `x` at the site `j`: `ans b j [ix j x]` at the action `b` of
`x`, or `false` beyond the answer symbols. -/
def siteAns (d : ROSpot N F A q) {V : Type} (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ) :
    STm N F V :=
  if h : j < d.nsite then .name (d.ans (ActSig.instAct x) ⟨j, h⟩) (d.ix ⟨j, h⟩ x)
  else .bool false

/-- A name of an answer symbol of the action of `x` in an answer name of the instance `x` is the
answer of `x`. -/
theorem siteAns_occurs (d : ROSpot N F A q) {V : Type} (x : ((a : A.Act) × A.Ix a) ⊕ Fin q)
    (j : ℕ) (j' : Fin d.nsite) (y : N.Idx (d.ans (ActSig.instAct x) j'))
    (h : (d.siteAns (V := V) x j).occurs (d.ans (ActSig.instAct x) j') y = true) :
    y = d.ix j' x := by
  unfold siteAns at h
  split at h
  · rename_i hj
    simp only [STm.occurs, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    have hjj : (⟨j, hj⟩ : Fin d.nsite) = j' := (Prod.mk.inj (d.ans_inj h1)).2
    subst hjj
    exact (eq_of_heq h2).symm
  · simp [STm.occurs] at h

/-- No name of an answer symbol of an action other than that of `x` occurs in an answer name of
the instance `x`. -/
theorem siteAns_occurs_of_ne (d : ROSpot N F A q) {V : Type}
    (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ) (b : A.Act ⊕ Unit) (j' : Fin d.nsite)
    (y : N.Idx (d.ans b j')) (hb : b ≠ ActSig.instAct x) :
    (d.siteAns (V := V) x j).occurs (d.ans b j') y = false := by
  unfold siteAns
  split
  · simp only [STm.occurs, decide_eq_false_iff_not]
    intro h
    exact hb (Prod.mk.inj (d.ans_inj (Sigma.mk.inj h).1)).1.symm
  · rfl

/-- The answers of the symbol of an action `b` and a site `j` of the oracle: the index `ix j` of
every instance of `b`. -/
def roAns (d : ROSpot N F A q) :
    (p : (A.Act ⊕ Unit) × Fin d.nsite) → (a : (A.withRO q).Act) → (A.withRO q).Ix a →
      Option (N.Idx (d.ans p.1 p.2))
  | ⟨.inl b, j⟩, .inl a, i => if h : a = b then h ▸ some (d.ix j (.inl ⟨a, i⟩)) else none
  | ⟨.inr (), j⟩, .inr (), k => some (d.ix j (.inr k))
  | ⟨.inl _, _⟩, .inr _, _ => none
  | ⟨.inr _, _⟩, .inl _, _ => none

/-- The answer of an instance at the symbol of its action and a site is its index there. -/
theorem roAns_inst (d : ROSpot N F A q) (a : (A.withRO q).Act) (i : (A.withRO q).Ix a)
    (j : Fin d.nsite) :
    d.roAns (ActSig.instAct (ActSig.roInst a i), j) a i = some (d.ix j (ActSig.roInst a i)) := by
  rcases a with a | u
  · exact dite_eq_left rfl
  · rfl

/-- A name of an answer symbol in an answer name of an instance is the answer of the instance
at that symbol. -/
theorem roAns_of_occurs (d : ROSpot N F A q) {V : Type} (p : (A.Act ⊕ Unit) × Fin d.nsite)
    (a : (A.withRO q).Act) (i : (A.withRO q).Ix a) (j : ℕ) (y : N.Idx (d.ans p.1 p.2))
    (h : (d.siteAns (V := V) (ActSig.roInst a i) j).occurs (d.ans p.1 p.2) y = true) :
    d.roAns p a i = some y := by
  obtain ⟨b, j'⟩ := p
  by_cases hb : b = ActSig.instAct (ActSig.roInst a i)
  · subst hb
    rw [d.siteAns_occurs _ j j' y h]
    exact d.roAns_inst a i j'
  · rw [d.siteAns_occurs_of_ne _ j b j' y hb] at h
    exact absurd h Bool.false_ne_true

/-- Distinct instances have distinct answers at each answer symbol. -/
theorem roAns_inj (d : ROSpot N F A q) (p : (A.Act ⊕ Unit) × Fin d.nsite)
    (a : (A.withRO q).Act) (i : (A.withRO q).Ix a) (b : (A.withRO q).Act)
    (k : (A.withRO q).Ix b) (y : N.Idx (d.ans p.1 p.2)) (h1 : d.roAns p a i = some y)
    (h2 : d.roAns p b k = some y) :
    (⟨a, i⟩ : (a : (A.withRO q).Act) × (A.withRO q).Ix a) = ⟨b, k⟩ := by
  obtain ⟨c | u, j⟩ := p
  · rcases a with a | u <;> rcases b with b | u'
    · simp only [roAns] at h1 h2
      split_ifs at h1 h2 with ha hb
      subst ha hb
      obtain rfl := d.ix_inj_act j b i k ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      rfl
    · simp [roAns] at h2
    · simp [roAns] at h1
    · simp [roAns] at h1
  · rcases a with a | u <;> rcases b with b | u'
    · simp [roAns] at h1
    · simp [roAns] at h1
    · simp [roAns] at h2
    · cases u
      cases u'
      obtain rfl := d.ix_inj_qry j i k ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      rfl

end ROSpot

/-! ## Sites threaded through a table term -/

namespace STm

variable {A : ActSig} {q : ℕ} {V : Type}

/-- The key of the site `h(t, k)`: `⟨tag h, ⟨t, k⟩⟩`. -/
def roKey (d : ROSpot N F A q) (h : F.Hs) (t k : STm N F V) : STm N F V :=
  .pair ((d.tag h).bind Empty.elim) (.pair t k)

/-- **The sites of a term threaded through a table term.** From the state `(j, T)`, the number
`j` of the next site and the table term `T`, the term with every site `h(t, k)` of an oracle
symbol replaced, after the sites of `t` and `k`, by the lookup of its key in `T'`, the upsert
of the key with the answer `site j` into the current table term, and the state after the last
site. This is the state monad on `ℕ × STm N F V`, unfolded. -/
def roize (d : ROSpot N F A q) (site : ℕ → STm N F V) :
    STm N F V → ℕ × STm N F V → STm N F V × (ℕ × STm N F V)
  | .name s i, st => (.name s i, st)
  | .cst c, st => (.cst c, st)
  | .bool b, st => (.bool b, st)
  | .fn f t, st => let r := roize d site t st; (.fn f r.1, r.2)
  | .hash h t k, st =>
    let r₁ := roize d site t st
    let r₂ := roize d site k r₁.2
    if d.isRO h then
      (tblVal (d.cap + 1) (tblUpsert d.cap r₂.2.2 (roKey d h r₁.1 r₂.1) (site r₂.2.1))
          (roKey d h r₁.1 r₂.1),
        (r₂.2.1 + 1, tblUpsert d.cap r₂.2.2 (roKey d h r₁.1 r₂.1) (site r₂.2.1)))
    else (.hash h r₁.1 r₂.1, r₂.2)
  | .pair t u, st =>
    let r₁ := roize d site t st
    let r₂ := roize d site u r₁.2
    (.pair r₁.1 r₂.1, r₂.2)
  | .fst t, st => let r := roize d site t st; (.fst r.1, r.2)
  | .snd t, st => let r := roize d site t st; (.snd r.1, r.2)
  | .ite c t e, st =>
    let r₁ := roize d site c st
    let r₂ := roize d site t r₁.2
    let r₃ := roize d site e r₂.2
    (.ite r₁.1 r₂.1 r₃.1, r₃.2)
  | .eq t u, st =>
    let r₁ := roize d site t st
    let r₂ := roize d site u r₁.2
    (.eq r₁.1 r₂.1, r₂.2)
  | .input, st => (.input, st)
  | .var x, st => (.var x, st)

/-- Unfolding lemma of `roize` at an oracle site. -/
theorem roize_hash_ro (d : ROSpot N F A q) (site : ℕ → STm N F V) (h : F.Hs) (t k : STm N F V)
    (st : ℕ × STm N F V) (hro : d.isRO h = true) :
    (STm.hash h t k).roize d site st =
      (tblVal (d.cap + 1) (tblUpsert d.cap (k.roize d site (t.roize d site st).2).2.2
          (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
          (site (k.roize d site (t.roize d site st).2).2.1))
          (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1),
        ((k.roize d site (t.roize d site st).2).2.1 + 1,
          tblUpsert d.cap (k.roize d site (t.roize d site st).2).2.2
            (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
            (site (k.roize d site (t.roize d site st).2).2.1))) := by
  simp [roize, hro]

open Classical in
/-- **A site at an absent key.** If the table term before the site `h(t, k)` evaluates to a
table without the key of the site, the site evaluates to its answer. -/
theorem eval_roize_absent (d : ROSpot N F A q) (site : ℕ → STm N F V) (h : F.Hs)
    (t k : STm N F V) (st : ℕ × STm N F V) (hro : d.isRO h = true) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (l : List (SqMsg F × SqMsg F))
    (hT : (k.roize d site (t.roize d site st).2).2.2.eval ν inp ρ = tblMsg l)
    (habs : ∀ e ∈ l, e.1 ≠
      (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1).eval ν inp ρ) :
    ((STm.hash h t k).roize d site st).1.eval ν inp ρ =
      (site (k.roize d site (t.roize d site st).2).2.1).eval ν inp ρ := by
  rw [roize_hash_ro d site h t k st hro]
  exact eval_tblVal_cons_self ν inp ρ d.cap _ _ _ l
    (eval_tblUpsert_of_absent ν inp ρ d.cap _ _ _ l hT habs)

open Classical in
/-- **A site at a present key.** If the table term before the site `h(t, k)` evaluates to a
table of at most `cap` entries whose first entry with the key of the site is `e`, the site
evaluates to the value of `e`. -/
theorem eval_roize_hit (d : ROSpot N F A q) (site : ℕ → STm N F V) (h : F.Hs)
    (t k : STm N F V) (st : ℕ × STm N F V) (hro : d.isRO h = true) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (l : List (SqMsg F × SqMsg F))
    (hT : (k.roize d site (t.roize d site st).2).2.2.eval ν inp ρ = tblMsg l)
    (hl : l.length ≤ d.cap) (e : SqMsg F × SqMsg F)
    (he : l.find? (fun e' => decide (e'.1 =
      (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1).eval ν inp ρ)) =
        some e) :
    ((STm.hash h t k).roize d site st).1.eval ν inp ρ = e.2 := by
  rw [roize_hash_ro d site h t k st hro]
  have hmem : ∃ e' ∈ l, e'.1 =
      (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1).eval ν inp ρ :=
    ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he⟩
  have hup := eval_tblUpsert ν inp ρ d.cap _
    (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
    (site (k.roize d site (t.roize d site st).2).2.1) l hT hl
  rw [ite_eq_left hmem] at hup
  dsimp only
  rw [eval_tblVal ν inp ρ _ l (d.cap + 1) _ hup (by omega), he]
  rfl

/-- The number of the next site does not decrease. -/
theorem roize_fst_le (d : ROSpot N F A q) (site : ℕ → STm N F V) (t : STm N F V) :
    ∀ st : ℕ × STm N F V, st.1 ≤ (t.roize d site st).2.1 := by
  induction t with
  | hash h t k iht ihk =>
    intro st
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro]
      have := iht st
      have := ihk (t.roize d site st).2
      simp only
      omega
    · simp only [roize, hro, Bool.false_eq_true, ite_false]
      exact (iht st).trans (ihk _)
  | fn f t ih => exact fun st => ih st
  | pair t u iht ihu => exact fun st => (iht st).trans (ihu _)
  | fst t ih => exact fun st => ih st
  | snd t ih => exact fun st => ih st
  | ite c t e ihc iht ihe => exact fun st => ((ihc st).trans (iht _)).trans (ihe _)
  | eq t u iht ihu => exact fun st => (iht st).trans (ihu _)
  | _ => exact fun st => le_rfl

/-- A name that occurs in none of the table, the key and the value does not occur in the
upsert. -/
theorem occurs_tblUpsert_eq_false (s : N.Sym) (y : N.Idx s) (n : ℕ) (c k v : STm N F V)
    (hc : c.occurs s y = false) (hk : k.occurs s y = false) (hv : v.occurs s y = false) :
    (tblUpsert n c k v).occurs s y = false := by
  rcases hb : (tblUpsert n c k v).occurs s y
  · rfl
  · rcases occurs_tblUpsert s y n c k v hb with h | h | h <;> simp_all

/-- A name that occurs in neither the table nor the key does not occur in the lookup. -/
theorem occurs_tblVal_eq_false (s : N.Sym) (y : N.Idx s) (n : ℕ) (c k : STm N F V)
    (hc : c.occurs s y = false) (hk : k.occurs s y = false) :
    (tblVal n c k).occurs s y = false := by
  rcases hb : (tblVal n c k).occurs s y
  · rfl
  · rcases occurs_tblVal s y n c k hb with h | h <;> simp_all

/-- A name that occurs in neither the term, the table term before nor an answer occurs neither
in the result nor in the final table term of `roize`. -/
theorem occurs_roize_eq_false (d : ROSpot N F A q) (site : ℕ → STm N F V) (s : N.Sym)
    (y : N.Idx s) (hs : ∀ j, (site j).occurs s y = false) (t : STm N F V) :
    ∀ st : ℕ × STm N F V, t.occurs s y = false → st.2.occurs s y = false →
      (t.roize d site st).1.occurs s y = false ∧ (t.roize d site st).2.2.occurs s y = false := by
  have htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F V)).occurs s y = false :=
    fun h => occurs_bind_eq_false s y _ (fun x => x.elim) _ (d.tag_occ h s y)
  induction t with
  | hash h t k iht ihk =>
    intro st ht hst
    simp only [occurs, Bool.or_eq_false_iff] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihk _ ht.2 h2
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro]
      have hkey : (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1).occurs
          s y = false := by simp [roKey, occurs, htag, h1, h3]
      have hup := occurs_tblUpsert_eq_false s y d.cap _ _
        (site (k.roize d site (t.roize d site st).2).2.1) h4 hkey (hs _)
      exact ⟨occurs_tblVal_eq_false s y _ _ _ hup hkey, hup⟩
    · simp only [roize, hro, Bool.false_eq_true, ite_false, occurs, Bool.or_eq_false_iff]
      exact ⟨⟨h1, h3⟩, h4⟩
  | fn f t ih => exact fun st ht hst => ih st ht hst
  | pair t u iht ihu =>
    intro st ht hst
    simp only [occurs, Bool.or_eq_false_iff] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, occurs, Bool.or_eq_false_iff]
    exact ⟨⟨h1, h3⟩, h4⟩
  | fst t ih => exact fun st ht hst => ih st ht hst
  | snd t ih => exact fun st ht hst => ih st ht hst
  | ite c t e ihc iht ihe =>
    intro st ht hst
    simp only [occurs, Bool.or_eq_false_iff] at ht
    obtain ⟨h1, h2⟩ := ihc st ht.1.1 hst
    obtain ⟨h3, h4⟩ := iht _ ht.1.2 h2
    obtain ⟨h5, h6⟩ := ihe _ ht.2 h4
    simp only [roize, occurs, Bool.or_eq_false_iff]
    exact ⟨⟨⟨h1, h3⟩, h5⟩, h6⟩
  | eq t u iht ihu =>
    intro st ht hst
    simp only [occurs, Bool.or_eq_false_iff] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, occurs, Bool.or_eq_false_iff]
    exact ⟨⟨h1, h3⟩, h4⟩
  | _ => exact fun st ht hst => ⟨ht, hst⟩

open Classical in
/-- The lookup of depth `n` finds the key among the first `n` entries, on every table. -/
theorem eval_tblFound_take {W : Type} (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F)
    (k : STm N F W) :
    ∀ (n : ℕ) (c : STm N F W) (l : List (SqMsg F × SqMsg F)), c.eval ν inp ρ = tblMsg l →
      (tblFound n c k).eval ν inp ρ = .bool (decide (∃ e ∈ l.take n, e.1 = k.eval ν inp ρ)) := by
  intro n
  induction n with
  | zero => intro c l _; simp [tblFound, eval]
  | succ n ih =>
    intro c l hc
    cases l with
    | nil => simp [tblFound, eval, hc, tblMsg, Msg.fst, Msg.isTrue]
    | cons e l =>
      have h2 : (STm.snd (.snd c) : STm N F W).eval ν inp ρ = tblMsg l := by
        simp [eval, hc, tblMsg, Msg.snd]
      by_cases he : e.1 = k.eval ν inp ρ
      · simp [tblFound, eval, hc, tblMsg, Msg.fst, Msg.snd, Msg.isTrue, he]
      · have := ih (.snd (.snd c)) l h2
        simp [tblFound, eval, hc, tblMsg, Msg.fst, Msg.snd, Msg.isTrue, he]
        simpa [eval, hc, tblMsg, Msg.snd] using this

open Classical in
/-- The value of the lookup of depth `n` is that of the first entry with the key among the first
`n` entries, on every table. -/
theorem eval_tblVal_take {W : Type} (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F)
    (k : STm N F W) :
    ∀ (n : ℕ) (c : STm N F W) (l : List (SqMsg F × SqMsg F)), c.eval ν inp ρ = tblMsg l →
      (tblVal n c k).eval ν inp ρ =
        (((l.take n).find? fun e => decide (e.1 = k.eval ν inp ρ)).map Prod.snd).getD
          (.bool false) := by
  intro n
  induction n with
  | zero => intro c l _; simp [tblVal, eval]
  | succ n ih =>
    intro c l hc
    cases l with
    | nil => simp [tblVal, eval, hc, tblMsg, Msg.fst, Msg.isTrue]
    | cons e l =>
      have h2 : (STm.snd (.snd c) : STm N F W).eval ν inp ρ = tblMsg l := by
        simp [eval, hc, tblMsg, Msg.snd]
      by_cases he : e.1 = k.eval ν inp ρ
      · simp [tblVal, eval, hc, tblMsg, Msg.fst, Msg.snd, Msg.isTrue, he]
      · have := ih (.snd (.snd c)) l h2
        simp [tblVal, eval, hc, tblMsg, Msg.fst, Msg.snd, Msg.isTrue, he]
        simpa [eval, hc, tblMsg, Msg.snd] using this

/-! ## Table steps -/

/-- From the state `st` to the state `st'` the table grows by entries prepended to it, whose
values are answers `site j` at site numbers `j` between the two numbers of the states, in
decreasing order; the site number does not decrease. -/
def TblStep (site : ℕ → STm N F V) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F)
    (st st' : ℕ × STm N F V) : Prop :=
  st.1 ≤ st'.1 ∧ ∀ l, st.2.eval ν inp ρ = tblMsg l →
    ∃ l' : List (SqMsg F × ℕ),
      st'.2.eval ν inp ρ = tblMsg (l'.map (fun e => (e.1, (site e.2).eval ν inp ρ)) ++ l) ∧
      (l'.map Prod.snd).Pairwise (· > ·) ∧ ∀ e ∈ l', st.1 ≤ e.2 ∧ e.2 < st'.1

/-- A state steps to itself. -/
theorem TblStep.refl (site : ℕ → STm N F V) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (st : ℕ × STm N F V) : TblStep site ν inp ρ st st :=
  ⟨le_rfl, fun l hl => ⟨[], by simpa using hl, by simp, by simp⟩⟩

/-- Table steps compose. -/
theorem TblStep.trans {site : ℕ → STm N F V} {ν : NameVal N} {inp : SqMsg F}
    {ρ : V → SqMsg F} {st st' st'' : ℕ × STm N F V} (h₁ : TblStep site ν inp ρ st st')
    (h₂ : TblStep site ν inp ρ st' st'') : TblStep site ν inp ρ st st'' := by
  refine ⟨h₁.1.trans h₂.1, fun l hl => ?_⟩
  obtain ⟨l₁, hl₁, hp₁, hb₁⟩ := h₁.2 l hl
  obtain ⟨l₂, hl₂, hp₂, hb₂⟩ := h₂.2 _ hl₁
  refine ⟨l₂ ++ l₁, by simpa using hl₂, ?_, ?_⟩
  · simp only [List.map_append, List.pairwise_append]
    refine ⟨hp₂, hp₁, ?_⟩
    intro a ha b hb
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hb
    have := hb₂ e₂ he₂
    have := hb₁ e₁ he₁
    omega
  · intro e he
    rcases List.mem_append.mp he with he | he
    · have := hb₂ e he
      have := h₁.1
      omega
    · have := hb₁ e he
      have := h₂.1
      omega

/-- **The table of `roize`.** The final table term of `roize` is the table term before with
entries prepended whose values are answers at the sites of the term. -/
theorem tblStep_roize (d : ROSpot N F A q) (site : ℕ → STm N F V) (ν : NameVal N)
    (inp : SqMsg F) (ρ : V → SqMsg F) (t : STm N F V) :
    ∀ st : ℕ × STm N F V, TblStep site ν inp ρ st (t.roize d site st).2 := by
  induction t with
  | hash h t k iht ihk =>
    intro st
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro]
      refine (iht st).trans ((ihk _).trans ⟨Nat.le_succ _, fun l hl => ?_⟩)
      rcases eval_tblUpsert_cases ν inp ρ d.cap _
          (roKey d h (t.roize d site st).1 (k.roize d site (t.roize d site st).2).1)
          (site (k.roize d site (t.roize d site st).2).2.1) l hl with he | he
      · exact ⟨[], by simpa using he, by simp, by simp⟩
      · exact ⟨[(_, (k.roize d site (t.roize d site st).2).2.1)], by simpa using he, by simp,
          by simp⟩
    · simp only [roize, hro, Bool.false_eq_true, ite_false]
      exact (iht st).trans (ihk _)
  | fn f t ih => exact fun st => ih st
  | pair t u iht ihu => exact fun st => (iht st).trans (ihu _)
  | fst t ih => exact fun st => ih st
  | snd t ih => exact fun st => ih st
  | ite c t e ihc iht ihe => exact fun st => ((ihc st).trans (iht _)).trans (ihe _)
  | eq t u iht ihu => exact fun st => (iht st).trans (ihu _)
  | _ => exact fun st => TblStep.refl site ν inp ρ st

end STm

/-- A threading of the sites of a term through a table term: from a term and the state, the
number of the next site and the table term, the term with its sites replaced and the state after
them. `STm.roize` is one; the threadings of `SqProtoS.roNamed` and `SqProtoS.roWithdrawn` give the
sites other values. -/
abbrev SiteThread (N : NameSig) (F : FunSig N) (V : Type) : Type :=
  STm N F V → ℕ × STm N F V → STm N F V × (ℕ × STm N F V)

/-! ## The protocol at the random oracle -/

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- A term of `P` over the cells of `C.withTbl`. -/
def liftC (t : STm N F (CRef C)) : STm N F (CRef C.withTbl) :=
  t.bind fun r => .var (CellSig.embRef r)

/-- The updates of the cells of the list `L` at the instance `(a, i)`, their sites threaded by
`th` from the state `st`, and the state after them. -/
def roUpdsOf (P : SqProtoS N F A C) (th : SiteThread N F (CRef C.withTbl)) (a : A.Act)
    (i : A.Ix a) :
    List (CRef C) → ℕ × STm N F (CRef C.withTbl) →
      (CRef C → Option (STm N F (CRef C.withTbl))) × (ℕ × STm N F (CRef C.withTbl))
  | [], st => (fun _ => none, st)
  | r :: rs, st =>
    match P.upd a i r with
    | none => roUpdsOf P th a i rs st
    | some u =>
      let r₁ := th (liftC u) st
      let r₂ := roUpdsOf P th a i rs r₁.2
      (fun r' => if r' = r then some r₁.1 else r₂.1 r', r₂.2)

/-- The condition, the output and the updates of the instance `(a, i)`, their sites threaded by
`th` from the table cell, in this order, and the state after them. -/
noncomputable def roThreadOf (P : SqProtoS N F A C) (th : SiteThread N F (CRef C.withTbl))
    (a : A.Act) (i : A.Ix a) :
    (STm N F (CRef C.withTbl) × STm N F (CRef C.withTbl) ×
      (CRef C → Option (STm N F (CRef C.withTbl)))) × (ℕ × STm N F (CRef C.withTbl)) :=
  let c := th (liftC (P.cond a i)) (0, .var C.roTbl)
  let o := th (liftC (P.out a i)) c.2
  let u := P.roUpdsOf th a i (Finset.univ : Finset (CRef C)).toList o.2
  ((c.1, o.1, u.1), u.2)

/-- The updates of the cells of the list `L` at the instance `(a, i)`, threaded through the
table term from the state `st` by `roize`, and the state after them. -/
def roUpds (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a) :
    List (CRef C) → ℕ × STm N F (CRef C.withTbl) →
      (CRef C → Option (STm N F (CRef C.withTbl))) × (ℕ × STm N F (CRef C.withTbl)) :=
  P.roUpdsOf (STm.roize d (d.siteAns (.inl ⟨a, i⟩))) a i

/-- Unfolding lemma of `roUpds` at the empty list. -/
theorem roUpds_nil (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (st : ℕ × STm N F (CRef C.withTbl)) : P.roUpds d a i [] st = (fun _ => none, st) := rfl

/-- Unfolding lemma of `roUpds` at a cons. -/
theorem roUpds_cons (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (r : CRef C) (rs : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) :
    P.roUpds d a i (r :: rs) st =
      match P.upd a i r with
      | none => P.roUpds d a i rs st
      | some u =>
        let r₁ := (liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st
        let r₂ := P.roUpds d a i rs r₁.2
        (fun r' => if r' = r then some r₁.1 else r₂.1 r', r₂.2) := rfl

/-- The condition, the output and the updates of the instance `(a, i)` threaded through the
table term from the table cell by `roize`, in this order, and the state after them. -/
noncomputable def roThread (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act)
    (i : A.Ix a) :
    (STm N F (CRef C.withTbl) × STm N F (CRef C.withTbl) ×
      (CRef C → Option (STm N F (CRef C.withTbl)))) × (ℕ × STm N F (CRef C.withTbl)) :=
  P.roThreadOf (STm.roize d (d.siteAns (.inl ⟨a, i⟩))) a i

/-- Unfolding lemma of `roThread`. -/
theorem roThread_eq (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a) :
    P.roThread d a i =
      let c := (liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)
      let o := (liftC (P.out a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) c.2
      let u := P.roUpds d a i (Finset.univ : Finset (CRef C)).toList o.2
      ((c.1, o.1, u.1), u.2) := rfl

/-- The table after the hash query `k`: its input upserted with the answer of the query. -/
def roQuery (d : ROSpot N F A q) (k : Fin q) : STm N F (CRef C.withTbl) :=
  STm.tblUpsert d.cap (.var C.roTbl) .input (d.siteAns (.inr k) 0)

/-- **The protocol at the random oracle.** The actions of `P` with their conditions, outputs
and updates threaded through the table (`roThread`), the table cell assigned the final table
term, and the hash queries, which upsert their input and output its value. The table starts
empty; the hash queries have no dependencies. -/
noncomputable def withRO (P : SqProtoS N F A C) (d : ROSpot N F A q) :
    SqProtoS N F (A.withRO q) C.withTbl where
  init r := match r with
    | ⟨.inl c, x⟩ => P.init ⟨c, x⟩
    | ⟨.inr _, _⟩ => .bool false
  cond a := match a with
    | .inl a => fun i => (P.roThread d a i).1.1
    | .inr _ => fun _ => .bool true
  out a := match a with
    | .inl a => fun i => (P.roThread d a i).1.2.1
    | .inr _ => fun k => STm.tblVal (d.cap + 1) (roQuery d k) .input
  upd a := match a with
    | .inl a => fun i r => match r with
      | ⟨.inl c, x⟩ => (P.roThread d a i).1.2.2 ⟨c, x⟩
      | ⟨.inr _, _⟩ => some (P.roThread d a i).2.2
    | .inr _ => fun k r => match r with
      | ⟨.inl _, _⟩ => none
      | ⟨.inr _, _⟩ => some (roQuery d k)
  dep a i b j := match a, b with
    | .inl a, .inl b => P.dep a i b j
    | _, _ => false

/-- The table of the updates of `roUpds` grows by answers of the instance. -/
theorem tblStep_roUpds (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act) (i : A.Ix a)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)),
      STm.TblStep (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ st (P.roUpds d a i L st).2 := by
  intro L
  induction L with
  | nil => exact fun st => STm.TblStep.refl _ ν inp ρ st
  | cons r rs ih =>
    intro st
    cases hu : P.upd a i r with
    | none => simpa [roUpds_cons, hu] using ih st
    | some u =>
      simp only [roUpds_cons, hu]
      exact (STm.tblStep_roize d _ ν inp ρ _ st).trans (ih _)

/-- A name occurs in a lifted term exactly when it occurs in the term. -/
theorem occurs_liftC (s : N.Sym) (y : N.Idx s) (t : STm N F (CRef C)) :
    (liftC t).occurs s y = t.occurs s y := by
  unfold liftC
  induction t <;> simp_all [STm.bind, STm.occurs]

/-- A name that occurs in no update of `(a, i)` in `P`, not in the table term before and in no
answer of the instance occurs in no update and not in the final table term of `roUpds`. -/
theorem occurs_roUpds_eq_false (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act)
    (i : A.Ix a) (s : N.Sym) (y : N.Idx s)
    (hu : ∀ r u, P.upd a i r = some u → u.occurs s y = false)
    (hs : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) j).occurs s y = false) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)), st.2.occurs s y = false →
      (∀ r t, (P.roUpds d a i L st).1 r = some t → t.occurs s y = false) ∧
      (P.roUpds d a i L st).2.2.occurs s y = false := by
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
      obtain ⟨h1, h2⟩ := STm.occurs_roize_eq_false d _ s y hs (liftC u) st
        (by rw [occurs_liftC]; exact hu r u hur) hst
      obtain ⟨h3, h4⟩ := ih _ h2
      simp only [roUpds_cons, hur]
      refine ⟨fun r' t ht => ?_, h4⟩
      by_cases hr : r' = r
      · simp only [hr, ite_true, Option.some.injEq] at ht
        subst ht
        exact h1
      · simp only [hr, ite_false] at ht
        exact h3 r' t ht

/-- A name that occurs in neither the condition, the output nor an update of `(a, i)` in `P`
nor in an answer of the instance occurs in no term of the thread of `(a, i)`. -/
theorem occurs_roThread_eq_false (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act)
    (i : A.Ix a) (s : N.Sym) (y : N.Idx s)
    (hc : (P.cond a i).occurs s y = false) (ho : (P.out a i).occurs s y = false)
    (hu : ∀ r u, P.upd a i r = some u → u.occurs s y = false)
    (hs : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) j).occurs s y = false) :
    (P.roThread d a i).1.1.occurs s y = false ∧
      (P.roThread d a i).1.2.1.occurs s y = false ∧
      (∀ r t, (P.roThread d a i).1.2.2 r = some t → t.occurs s y = false) ∧
      (P.roThread d a i).2.2.occurs s y = false := by
  obtain ⟨hc1, hc2⟩ := STm.occurs_roize_eq_false d _ s y hs (liftC (P.cond a i))
    (0, .var C.roTbl) (by rw [occurs_liftC]; exact hc) rfl
  obtain ⟨ho1, ho2⟩ := STm.occurs_roize_eq_false d _ s y hs (liftC (P.out a i)) _
    (by rw [occurs_liftC]; exact ho) hc2
  obtain ⟨hu1, hu2⟩ := occurs_roUpds_eq_false P d a i s y hu hs _ _ ho2
  exact ⟨hc1, ho1, hu1, hu2⟩

/-- The answer symbols of `d` occur in no term of `P`. -/
structure AnsFree (P : SqProtoS N F A C) (d : ROSpot N F A q) : Prop where
  /-- No answer name in an initial term. -/
  init : ∀ r b j y, (P.init r).occurs (d.ans b j) y = false
  /-- No answer name in a condition. -/
  cond : ∀ a i b j y, (P.cond a i).occurs (d.ans b j) y = false
  /-- No answer name in an output. -/
  out : ∀ a i b j y, (P.out a i).occurs (d.ans b j) y = false
  /-- No answer name in an update. -/
  upd : ∀ a i r u b j y, P.upd a i r = some u → u.occurs (d.ans b j) y = false

/-- A table of a cell is lazily sampled with several answer symbols: every symbol `s j` is a
lazy answer symbol, distinct indices `j` have distinct symbols, the cell `tbl` starts empty, and
an update of it prepends entries with distinct values, each an answer of the instance. -/
structure TableLazyM {A : ActSig} {C : CellSig} (P : SqProtoS N F A C) (tbl : CRef C) {ι : Type}
    (s : ι → N.Sym) (ans : (j : ι) → (a : A.Act) → A.Ix a → Option (N.Idx (s j))) :
    Prop where
  /-- Every answer symbol is lazy. -/
  lazy : ∀ j, P.LazyAns (s j) (ans j)
  /-- Distinct indices have distinct answer symbols. -/
  sym_inj : Function.Injective s
  /-- The table starts empty. -/
  init_tbl : ∀ ν, (P.init tbl).eval ν .empty Empty.elim = tblMsg []
  /-- An update of the table prepends entries with distinct values, answers of the instance. -/
  upd_tbl : ∀ a i u, P.upd a i tbl = some u → ∀ ν inp ρ l, ρ tbl = tblMsg l →
    ∃ l' : List (SqMsg F × SqMsg F), u.eval ν inp ρ = tblMsg (l' ++ l) ∧
      (l'.map Prod.snd).Nodup ∧
      ∀ e ∈ l', ∃ j y, ans j a i = some y ∧ e.2 = .name (s j) (ν (s j) y)

/-- The answer of the instance `x` at a site below `nsite` is a name. -/
theorem eval_siteAns (d : ROSpot N F A q) {V : Type} (x : ((a : A.Act) × A.Ix a) ⊕ Fin q)
    (n : ℕ) (hn : n < d.nsite) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    (d.siteAns (V := V) x n).eval ν inp ρ =
      .name (d.ans (ActSig.instAct x) ⟨n, hn⟩)
        (ν (d.ans (ActSig.instAct x) ⟨n, hn⟩) (d.ix ⟨n, hn⟩ x)) := by
  simp [ROSpot.siteAns, hn, STm.eval]

/-- **The table of `P.withRO d` is lazily sampled**, with the answer symbols of the actions and
sites, when the answer symbols do not occur in `P` and every instance has at most `nsite` sites,
at least one. -/
theorem withRO_tableLazy (P : SqProtoS N F A C) (d : ROSpot N F A q) (hP : P.AnsFree d)
    (hn : 0 < d.nsite) (hsite : ∀ a i, (P.roThread d a i).2.1 ≤ d.nsite) :
    (P.withRO d).TableLazyM C.roTbl (Function.uncurry d.ans) d.roAns := by
  have hq : ∀ (p : (A.Act ⊕ Unit) × Fin d.nsite) (k : Fin q) (y : N.Idx (d.ans p.1 p.2)),
      d.roAns p (.inr ()) k ≠ some y → (roQuery (C := C) d k).occurs (d.ans p.1 p.2) y = false :=
    fun p k y hy => STm.occurs_tblUpsert_eq_false _ y _ _ _ _ rfl rfl
      (Bool.eq_false_iff.mpr fun h' => hy (d.roAns_of_occurs p (.inr ()) k 0 y h'))
  refine ⟨fun p => ?_, d.ans_inj, ?_, ?_⟩
  · have hthr := fun (a : A.Act) (i : A.Ix a) (y : N.Idx (d.ans p.1 p.2))
        (hy : d.roAns p (.inl a) i ≠ some y) =>
      occurs_roThread_eq_false P d a i (d.ans p.1 p.2) y (hP.cond a i p.1 p.2 y)
        (hP.out a i p.1 p.2 y) (fun r u hu => hP.upd a i r u p.1 p.2 y hu)
        (fun j' => Bool.eq_false_iff.mpr fun h' => hy (d.roAns_of_occurs p (.inl a) i j' y h'))
    refine ⟨fun a i b k y h1 h2 => d.roAns_inj p a i b k y h1 h2, ?_, ?_, ?_, ?_⟩
    · intro r y
      rcases r with ⟨c | u, x⟩
      · exact hP.init ⟨c, x⟩ p.1 p.2 y
      · rfl
    · intro a i y h
      rcases a with a | u
      · by_contra hne
        exact absurd (((hthr a i y hne).1).symm.trans h) Bool.false_ne_true
      · simp [withRO, STm.occurs] at h
    · intro a i y h
      rcases a with a | u
      · by_contra hne
        exact absurd (((hthr a i y hne).2.1).symm.trans h) Bool.false_ne_true
      · by_contra hne
        have h0 := STm.occurs_tblVal_eq_false _ y (d.cap + 1) _ (.input : STm N F _)
          (hq p i y hne) rfl
        exact absurd (h0.symm.trans h) Bool.false_ne_true
    · intro a i r u y hu h
      by_contra hne
      rcases a with a | w
      · rcases r with ⟨c | w, x⟩
        · exact absurd (((hthr a i y hne).2.2.1 ⟨c, x⟩ u hu).symm.trans h) Bool.false_ne_true
        · change some (P.roThread d a i).2.2 = some u at hu
          obtain rfl := Option.some.inj hu
          exact absurd (((hthr a i y hne).2.2.2).symm.trans h) Bool.false_ne_true
      · rcases r with ⟨c | w', x⟩
        · exact absurd hu (by simp [withRO])
        · change some (roQuery d i) = some u at hu
          obtain rfl := Option.some.inj hu
          exact absurd ((hq p i y hne).symm.trans h) Bool.false_ne_true
  · intro ν
    simp [withRO, CellSig.roTbl, STm.eval, tblMsg]
  · intro a i u hu ν inp ρ l hl
    rcases a with a | w
    · change some (P.roThread d a i).2.2 = some u at hu
      obtain rfl := Option.some.inj hu
      have hstep : STm.TblStep (d.siteAns (.inl ⟨a, i⟩)) ν inp ρ (0, .var C.roTbl)
          (P.roThread d a i).2 :=
        ((STm.tblStep_roize d _ ν inp ρ _ _).trans (STm.tblStep_roize d _ ν inp ρ _ _)).trans
          (tblStep_roUpds P d a i ν inp ρ _ _)
      obtain ⟨l', hl', hp, hb⟩ := hstep.2 l hl
      refine ⟨l'.map fun e => (e.1, (d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) e.2).eval ν
        inp ρ), hl', ?_, ?_⟩
      · rw [List.map_map]
        refine List.pairwise_map.mpr ((List.pairwise_map.mp hp).imp_of_mem
          fun {e₁ e₂} h₁ h₂ hlt => ?_)
        have b₁ := (hb e₁ h₁).2.trans_le (hsite a i)
        have b₂ := (hb e₂ h₂).2.trans_le (hsite a i)
        simp only [Function.comp_apply, eval_siteAns d _ _ b₁, eval_siteAns d _ _ b₂]
        intro heq
        have := (Prod.mk.inj (d.ans_inj (Msg.name.inj heq).1)).2
        simp only [Fin.mk.injEq] at this
        omega
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        have b := (hb e' he').2.trans_le (hsite a i)
        exact ⟨(.inl a, ⟨e'.2, b⟩), _, d.roAns_inst (.inl a) i ⟨e'.2, b⟩,
          eval_siteAns d _ _ b ν inp ρ⟩
    · change some (roQuery d i) = some u at hu
      obtain rfl := Option.some.inj hu
      rcases STm.eval_tblUpsert_cases ν inp ρ d.cap (.var C.roTbl) .input
          (d.siteAns (.inr i) 0) l hl with h | h
      · exact ⟨[], by simpa [roQuery] using h, by simp, by simp⟩
      · refine ⟨[(_, _)], h, by simp, ?_⟩
        intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨(.inr (), ⟨0, hn⟩), _, d.roAns_inst (.inr ()) i ⟨0, hn⟩,
          eval_siteAns d _ 0 hn ν inp ρ⟩

variable {tbl : CRef C} {ι : Type} {s : ι → N.Sym}
  {ans : (j : ι) → (a : A.Act) → A.Ix a → Option (N.Idx (s j))}

/-- On a history without collision of the answers of each symbol, the table of a cell lazily
sampled with several answer symbols holds entries with distinct values, each an answer of an
executed entry. -/
theorem TableLazyM.cell_of_good {P : SqProtoS N F A C} (hP : P.TableLazyM tbl s ans)
    (ν : NameVal N) :
    ∀ h : SqHist F A, (∀ j, locBadH (lazyFml (s j) (ans j) fun _ _ => []) (some ν, h) = false) →
      ∃ l : List (SqMsg F × SqMsg F), P.cellVal ν (P.storeOf ν h) tbl = tblMsg l ∧
        (l.map Prod.snd).Nodup ∧ ∀ e ∈ l, ∃ j y,
          (.name (s j) (ν (s j) y) : SqMsg F) ∈ ansOf (s j) (ans j) ν h ∧
            e.2 = .name (s j) (ν (s j) y) := by
  intro h
  induction h with
  | nil =>
    intro _
    exact ⟨[], by simp [storeOf, cellVal, hP.init_tbl], by simp, by simp⟩
  | cons x h ih =>
    intro hg
    obtain ⟨l, hl, hnd, hmem⟩ := ih fun j => locBadH_lazy_tail _ (hg j)
    have hsub : ∀ j v, v ∈ ansOf (s j) (ans j) ν h → v ∈ ansOf (s j) (ans j) ν (x :: h) := by
      intro j v hv
      obtain ⟨z, hz, hzv⟩ := List.mem_filterMap.mp hv
      exact List.mem_filterMap.mpr ⟨z, List.mem_cons_of_mem _ hz, hzv⟩
    have hmem' : ∀ e ∈ l, ∃ j y,
        (.name (s j) (ν (s j) y) : SqMsg F) ∈ ansOf (s j) (ans j) ν (x :: h) ∧
          e.2 = .name (s j) (ν (s j) y) := fun e he => by
      obtain ⟨j, y, hj, hy⟩ := hmem e he
      exact ⟨j, y, hsub j _ hj, hy⟩
    by_cases hex : x.exec = true
    · have hstore : P.storeOf ν (x :: h) = P.updStore ν (P.storeOf ν h) x.act x.ix x.inp := by
        simp [storeOf, hex]
      rw [hstore]
      cases hu : P.upd x.act x.ix tbl with
      | none => exact ⟨l, by simpa [cellVal, updStore, hu] using hl, hnd, hmem'⟩
      | some u =>
        obtain ⟨l', hu', hnd', hent⟩ :=
          hP.upd_tbl x.act x.ix u hu ν x.inp (P.cellVal ν (P.storeOf ν h)) l hl
        refine ⟨l' ++ l, by simp [cellVal, updStore, hu, hu'], ?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          refine ⟨hnd', hnd, ?_⟩
          intro v hv w hw hvw
          subst hvw
          obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hv
          obtain ⟨e₂, he₂, he⟩ := List.mem_map.mp hw
          obtain ⟨j, y, hjy, hv'⟩ := hent e₁ he₁
          obtain ⟨j', y', hj', hw'⟩ := hmem e₂ he₂
          rw [he, hv'] at hw'
          obtain ⟨hs, hval⟩ := Msg.name.inj hw'
          obtain rfl := hP.sym_inj hs
          have hval' : ν (s j) y = ν (s j) y' := eq_of_heq hval
          have hhead : lazyFml (s j) (ans j) (fun _ _ => []) ν h x = true := by
            have := List.any_eq_false.mp (hg j) x List.mem_cons_self
            simpa [histBefore_cons_self] using this
          simp only [lazyFml, hjy, hex, Bool.not_true, Bool.false_or, List.append_nil,
            Bool.not_eq_true', decide_eq_false_iff_not] at hhead
          exact hhead (hval' ▸ hj')
        · intro e he
          rcases List.mem_append.mp he with he | he
          · obtain ⟨j, y, hjy, hy⟩ := hent e he
            exact ⟨j, y, List.mem_filterMap.mpr ⟨x, List.mem_cons_self, by simp [hex, hjy]⟩, hy⟩
          · exact hmem' e he
    · have hstore : P.storeOf ν (x :: h) = P.storeOf ν h := by simp [storeOf, hex]
      rw [hstore]
      exact ⟨l, hl, hnd, hmem'⟩

/-- **Distinct values of a table with several answer symbols.** On a history without collision
of the answers of each symbol (`lazyFml`), every prefix of the table has distinct values. With
`lazyAnswers_ruleS` at each symbol this bounds the collisions of the table. -/
theorem TableLazyM.distinct_of_good {P : SqProtoS N F A C} (hP : P.TableLazyM tbl s ans)
    (ν : NameVal N) (h : SqHist F A)
    (hg : ∀ j, locBadH (lazyFml (s j) (ans j) fun _ _ => []) (some ν, h) = false) :
    locBadH (tblDistinctFml P tbl) (some ν, h) = false := by
  refine List.any_eq_false.mpr fun x hx => ?_
  obtain ⟨l, hl, hnd, -⟩ := hP.cell_of_good ν _ fun j => locBadH_lazy_suffix _ h x hx (hg j)
  simp [tblDistinctFml, hl, hnd]

end SqProtoS

/-! ## Protocols along a map of signatures -/

/-- A map of signatures: name symbols with their indices, data, function and hash symbols. The
interpretations are not read by the map. -/
structure SqSigMap (N : NameSig) (F : FunSig N) (N' : NameSig) (F' : FunSig N') where
  /-- The image of a name symbol. -/
  sym : N.Sym → N'.Sym
  /-- The image of an index. -/
  idx : (s : N.Sym) → N.Idx s → N'.Idx (sym s)
  /-- The image of a datum. -/
  dat : F.D → F'.D
  /-- The image of a function symbol. -/
  fn : F.Fn → F'.Fn
  /-- The image of a hash symbol. -/
  hs : F.Hs → F'.Hs

namespace STm

variable {N' : NameSig} {F' : FunSig N'} {V : Type}

/-- A term along a map of signatures. -/
def mapSig (σ : SqSigMap N F N' F') : STm N F V → STm N' F' V
  | .name s i => .name (σ.sym s) (σ.idx s i)
  | .cst c => .cst (σ.dat c)
  | .bool b => .bool b
  | .fn f t => .fn (σ.fn f) (t.mapSig σ)
  | .hash h t k => .hash (σ.hs h) (t.mapSig σ) (k.mapSig σ)
  | .pair t u => .pair (t.mapSig σ) (u.mapSig σ)
  | .fst t => .fst (t.mapSig σ)
  | .snd t => .snd (t.mapSig σ)
  | .ite c t e => .ite (c.mapSig σ) (t.mapSig σ) (e.mapSig σ)
  | .eq t u => .eq (t.mapSig σ) (u.mapSig σ)
  | .input => .input
  | .var x => .var x

/-- A name of a symbol outside the image of the map occurs in no mapped term. -/
theorem occurs_mapSig_of_ne (σ : SqSigMap N F N' F') (s : N'.Sym) (y : N'.Idx s)
    (hs : ∀ s', σ.sym s' ≠ s) (t : STm N F V) : (t.mapSig σ).occurs s y = false := by
  induction t with
  | name s' i =>
    simp only [mapSig, occurs, decide_eq_false_iff_not]
    intro h
    exact hs s' (Sigma.mk.inj h).1
  | _ => simp_all [mapSig, occurs]

end STm

/-- A protocol with cells along a map of signatures. -/
def SqProtoS.mapSig {N' : NameSig} {F' : FunSig N'} {A : ActSig} {C : CellSig}
    (σ : SqSigMap N F N' F') (P : SqProtoS N F A C) : SqProtoS N' F' A C where
  init r := (P.init r).mapSig σ
  cond a i := (P.cond a i).mapSig σ
  out a i := (P.out a i).mapSig σ
  upd a i r := (P.upd a i r).map (STm.mapSig σ)
  dep := P.dep

/-- The answer symbols of `d` do not occur in a protocol mapped along a map whose image avoids
them. -/
theorem SqProtoS.ansFree_mapSig {N' : NameSig} {F' : FunSig N'} {A : ActSig} {C : CellSig}
    {q : ℕ} (σ : SqSigMap N F N' F') (P : SqProtoS N F A C) (d : ROSpot N' F' A q)
    (hs : ∀ s b j, σ.sym s ≠ d.ans b j) : (P.mapSig σ).AnsFree d where
  init r b j y := STm.occurs_mapSig_of_ne σ _ y (fun s => hs s b j) _
  cond a i b j y := STm.occurs_mapSig_of_ne σ _ y (fun s => hs s b j) _
  out a i b j y := STm.occurs_mapSig_of_ne σ _ y (fun s => hs s b j) _
  upd a i r u b j y hu := by
    simp only [SqProtoS.mapSig, Option.map_eq_some_iff] at hu
    obtain ⟨u', -, rfl⟩ := hu
    exact STm.occurs_mapSig_of_ne σ _ y (fun s => hs s b j) _

end CatCrypt.Crypto.SquirrelLogic

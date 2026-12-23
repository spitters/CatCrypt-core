/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.IntCtxtRO

/-!
# The record of the INT-CTXT oracle at random-oracle answers

The formula `SqProtoS.roFml` of `intctxt_ro_ruleS` reads the flag of the INT-CTXT oracle after
the step of an instance, replayed at the symbolic store against the record of the history before
it (`SqProtoS.recRo`). This file reads the record and the flag on the terms of the instances.

A term without encryption of the spot asks no encryption query, so the steps of an instance whose
condition, output and updates have none leave the record as it was
(`SqProtoS.recRo_cons_of_encFree`). An instance whose output is one encryption `enc(x, w)`, or a
pair with one encryption, with arguments without encryption and decryption adds at most the pair
of the key index of `w` and the ciphertext (`SqProtoS.recRo_cons_enc`,
`SqProtoS.recRo_cons_pair_enc`). At an instance whose condition is the phase test and one check
`snd (dec(c, w)) = ad`, the formula gives that a successful decryption under a symbolic name
`k[y]` is at a ciphertext of the record (`SqProtoS.mem_recRo_of_roFml`). Threading the sites
through the table term keeps terms without encryption and decryption (`STm.adFree_roize`,
`STm.encFree_roize`), so that these hypotheses on the terms of `P.withRO d` follow from those
on the terms of `P`, the tags and the answers.

## Main results

* `STm.encFree`, `STm.adFree`, `STm.encFree_of_adFree` — no encryption, and no encryption or
  decryption, of the spot.
* `STm.adFree_roize`, `STm.encFree_roize` — the threading of the sites through the table term
  adds neither, given tags and answers without them.
* `STm.evalO_of_adFree` — a term without encryption and decryption asks no query.
* `STm.runDet_evalO_encFree`, `SqProtoS.runDet_updO_encFree`, `SqProtoS.runDet_stepO_encFree` —
  a term, updates and a step without encryption leave the record of the oracle.
* `STm.runDet_evalO_hash_enc` — one encryption adds at most its ciphertext to the record.
* `SqProtoS.runDet_updO_some`, `SqProtoS.runDet_stepO_flag` — the updates over the oracle return,
  and a step whose condition sets the flag returns with a set flag.
* `SqProtoS.stepVal` — the value of a term at the step of an entry.
* `SqProtoS.recRo_cons_of_encFree`, `SqProtoS.recRo_cons_of_out`, `SqProtoS.recRo_cons_enc`,
  `SqProtoS.recRo_cons_pair_enc` — the record after an instance without encryption, after an
  instance whose output adds entries of a kind, and after an instance whose output is one
  encryption or a pair with one encryption.
* `SqProtoS.mem_recRo_of_roFml` — a successful decryption at a checked instance is at a ciphertext
  of the record.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

namespace STm

variable {V : Type} [DecidableEq F.Hs]

/-- No encryption of the spot `a` occurs in the term. -/
def encFree (a : AdSpot N F) : STm N F V → Bool
  | .name _ _ => true
  | .cst _ => true
  | .bool _ => true
  | .fn _ t => t.encFree a
  | .hash h t k => !decide (h = a.henc) && t.encFree a && k.encFree a
  | .pair t u => t.encFree a && u.encFree a
  | .fst t => t.encFree a
  | .snd t => t.encFree a
  | .ite c t e => c.encFree a && t.encFree a && e.encFree a
  | .eq t u => t.encFree a && u.encFree a
  | .input => true
  | .var _ => true

/-- Neither an encryption nor a decryption of the spot `a` occurs in the term. -/
def adFree (a : AdSpot N F) : STm N F V → Bool
  | .name _ _ => true
  | .cst _ => true
  | .bool _ => true
  | .fn _ t => t.adFree a
  | .hash h t k => !decide (h = a.henc) && !decide (h = a.hdec) && t.adFree a && k.adFree a
  | .pair t u => t.adFree a && u.adFree a
  | .fst t => t.adFree a
  | .snd t => t.adFree a
  | .ite c t e => c.adFree a && t.adFree a && e.adFree a
  | .eq t u => t.adFree a && u.adFree a
  | .input => true
  | .var _ => true

/-- **A term without encryption and decryption asks no query**: its evaluation over the oracle
returns its value over the symbolic signature, at every keys `κ`. -/
theorem evalO_of_adFree (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N.symb)
    (inp : SymMsg N F.D) (ρ : V → SymMsg N F.D) :
    ∀ t : STm N F V, t.adFree a = true →
      t.evalO a ν inp ρ = .ret ((t.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ) := by
  intro t
  induction t with
  | name s i => intro _; rfl
  | cst c => intro _; rfl
  | bool b => intro _; rfl
  | input => intro _; rfl
  | var x => intro _; rfl
  | fn f t ih =>
    intro ht
    simp only [adFree] at ht
    simp [evalO, ih ht, mapSig, eval]
  | fst t ih =>
    intro ht
    simp only [adFree] at ht
    simp [evalO, ih ht, mapSig, eval]
  | snd t ih =>
    intro ht
    simp only [adFree] at ht
    simp [evalO, ih ht, mapSig, eval]
  | pair t u iht ihu =>
    intro ht
    simp only [adFree, Bool.and_eq_true] at ht
    simp [evalO, iht ht.1, ihu ht.2, mapSig, eval]
  | eq t u iht ihu =>
    intro ht
    simp only [adFree, Bool.and_eq_true] at ht
    simp [evalO, iht ht.1, ihu ht.2, mapSig, eval]
  | ite c t e ihc iht ihe =>
    intro ht
    simp only [adFree, Bool.and_eq_true] at ht
    simp only [evalO, ihc ht.1.1, OracleAdv.bind]
    split_ifs with hc
    · simp [iht ht.1.2, mapSig, eval, hc]
    · simp [ihe ht.2, mapSig, eval, hc]
  | hash h t k iht ihk =>
    intro ht
    simp only [adFree, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    have hh : ¬ (h = a.henc ∨ h = a.hdec) := by tauto
    simp [evalO, iht ht.1.2, ihk ht.2, mapSig, eval, hh]

open Classical in
/-- **A term without encryption keeps the record.** Its run against the INT-CTXT oracle returns
its value over the symbolic signature and leaves the list of ciphertexts of the oracle state. -/
theorem runDet_evalO_encFree (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N.symb)
    (inp : SymMsg N F.D) (ρ : V → SymMsg N F.D) :
    ∀ t : STm N F V, t.encFree a = true → ∀ (L : List (N.Idx a.k × SqMsg F)) (b : Bool), ∃ b',
      runDet (icStep a.sch κ fun _ => ()) (t.evalO a ν inp ρ) (L, b) =
        some ((t.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ, (L, b')) := by
  intro t
  induction t with
  | name s i => exact fun _ L b => ⟨b, rfl⟩
  | cst c => exact fun _ L b => ⟨b, rfl⟩
  | bool b => exact fun _ L b => ⟨b, rfl⟩
  | input => exact fun _ L b => ⟨b, rfl⟩
  | var x => exact fun _ L b => ⟨b, rfl⟩
  | fn f t ih =>
    intro ht L b
    simp only [encFree] at ht
    obtain ⟨b₁, h₁⟩ := ih ht L b
    exact ⟨b₁, by simp [evalO, runDet_bind, h₁, runDet, mapSig, eval]⟩
  | fst t ih =>
    intro ht L b
    simp only [encFree] at ht
    obtain ⟨b₁, h₁⟩ := ih ht L b
    exact ⟨b₁, by simp [evalO, runDet_bind, h₁, runDet, mapSig, eval]⟩
  | snd t ih =>
    intro ht L b
    simp only [encFree] at ht
    obtain ⟨b₁, h₁⟩ := ih ht L b
    exact ⟨b₁, by simp [evalO, runDet_bind, h₁, runDet, mapSig, eval]⟩
  | pair t u iht ihu =>
    intro ht L b
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨b₁, h₁⟩ := iht ht.1 L b
    obtain ⟨b₂, h₂⟩ := ihu ht.2 L b₁
    exact ⟨b₂, by simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval]⟩
  | eq t u iht ihu =>
    intro ht L b
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨b₁, h₁⟩ := iht ht.1 L b
    obtain ⟨b₂, h₂⟩ := ihu ht.2 L b₁
    exact ⟨b₂, by simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval]⟩
  | ite c t e ihc iht ihe =>
    intro ht L b
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨b₁, h₁⟩ := ihc ht.1.1 L b
    by_cases hc : ((c.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ).isTrue = true
    · obtain ⟨b₂, h₂⟩ := iht ht.1.2 L b₁
      exact ⟨b₂, by simp [evalO, runDet_bind, h₁, h₂, mapSig, eval, hc]⟩
    · obtain ⟨b₂, h₂⟩ := ihe ht.2 L b₁
      exact ⟨b₂, by simp [evalO, runDet_bind, h₁, h₂, mapSig, eval, hc]⟩
  | hash h t u iht ihu =>
    intro ht L b
    simp only [encFree, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    obtain ⟨b₁, h₁⟩ := iht ht.1.2 L b
    obtain ⟨b₂, h₂⟩ := ihu ht.2 L b₁
    by_cases hh : h = a.henc ∨ h = a.hdec
    · have hd : h = a.hdec := hh.resolve_left ht.1.1
      cases hk : SymMsg.keyIdx a.k ((u.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ) with
      | none =>
        refine ⟨b₂, ?_⟩
        simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval, hh, hk, SymMsg.keyReal]
      | some y =>
        subst hd
        refine ⟨b₂ ||
          (decide ((y, SymMsg.lower ((t.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ)) ∉ L) &&
            (a.sch.dec (κ y) (SymMsg.lower ((t.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ))).isSome),
          ?_⟩
        simp only [evalO, runDet_bind, h₁, h₂, Option.bind_some, hk, ht.1.1, ite_false]
        simp [runDet, mapSig, eval, hk, ht.1.1, SymMsg.keyReal, icStep, AdSpot.getD_dec]
    · refine ⟨b₂, ?_⟩
      simp [evalO, runDet_bind, h₁, h₂, runDet, mapSig, eval, hh]

open Classical in
/-- **The run of one encryption.** The run of `enc(x, w)` over the oracle, with `x` and `w`
without encryption and decryption, against the INT-CTXT oracle asks at a symbolic key `k[y]` the
one encryption query of `x` under `y`, which adds its ciphertext to the list, and no query at any
other key. -/
theorem runDet_evalO_hash_enc (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N.symb)
    (inp : SymMsg N F.D) (ρ : V → SymMsg N F.D) (x w : STm N F V) (hx : x.adFree a = true)
    (hw : w.adFree a = true) (L : List (N.Idx a.k × SqMsg F)) (b : Bool) :
    ∃ v, runDet (icStep a.sch κ fun _ => ()) ((STm.hash a.henc x w).evalO a ν inp ρ) (L, b) =
      some (v, (((SymMsg.keyIdx a.k ((w.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ)).map
        fun y => (y, a.sch.enc (κ y) ()
          (SymMsg.lower ((x.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ)))).toList ++ L, b)) := by
  cases hk : SymMsg.keyIdx a.k ((w.mapSig (SqSigMap.symbK a κ)).eval ν inp ρ) with
  | none =>
    simp [evalO, evalO_of_adFree a κ ν inp ρ x hx, evalO_of_adFree a κ ν inp ρ w hw, hk, runDet]
  | some y =>
    simp [evalO, evalO_of_adFree a κ ν inp ρ x hx, evalO_of_adFree a κ ν inp ρ w hw, hk, runDet,
      icStep]

/-- A term without encryption and decryption of the spot has no encryption of the spot. -/
theorem encFree_of_adFree (a : AdSpot N F) :
    ∀ t : STm N F V, t.adFree a = true → t.encFree a = true := by
  intro t
  induction t <;> simp_all [adFree, encFree]

/-! ### Table terms and `roize` -/

/-- Lookups have no encryption and decryption when their table and key have none. -/
theorem adFree_tblFound (a : AdSpot N F) :
    ∀ (n : ℕ) (c k : STm N F V), c.adFree a = true → k.adFree a = true →
      (tblFound n c k).adFree a = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := adFree_tblFound a n (.snd (.snd c)) k (by simpa [adFree] using hc) hk
    simp [tblFound, adFree, hc, hk, this]

/-- The values of lookups have no encryption and decryption when their table and key have
none. -/
theorem adFree_tblVal (a : AdSpot N F) :
    ∀ (n : ℕ) (c k : STm N F V), c.adFree a = true → k.adFree a = true →
      (tblVal n c k).adFree a = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := adFree_tblVal a n (.snd (.snd c)) k (by simpa [adFree] using hc) hk
    simp [tblVal, adFree, hc, hk, this]

/-- Upserts have no encryption and decryption when their table, key and value have none. -/
theorem adFree_tblUpsert (a : AdSpot N F) (n : ℕ) (c k v : STm N F V)
    (hc : c.adFree a = true) (hk : k.adFree a = true) (hv : v.adFree a = true) :
    (tblUpsert n c k v).adFree a = true := by
  simp [tblUpsert, tblIns, adFree, hc, hk, hv, adFree_tblFound a n c k hc hk]

/-- The key of a site has no encryption and decryption when its tag and arguments have none. -/
theorem adFree_roKey (d : ROSpot N F A q) (a : AdSpot N F) (h : F.Hs) (t k : STm N F V)
    (hh : ((d.tag h).bind (Empty.elim : Empty → STm N F V)).adFree a = true)
    (ht : t.adFree a = true) (hk : k.adFree a = true) : (roKey d h t k).adFree a = true := by
  simp [roKey, adFree, hh, ht, hk]

/-- **No encryption and decryption through `roize`.** When no tag and no answer has an
encryption or a decryption of the spot, a term and a table term without them give a result and a
final table term without them. -/
theorem adFree_roize (d : ROSpot N F A q) (a : AdSpot N F) (site : ℕ → STm N F V)
    (hs : ∀ j, (site j).adFree a = true)
    (htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F V)).adFree a = true)
    (t : STm N F V) :
    ∀ st : ℕ × STm N F V, t.adFree a = true → st.2.adFree a = true →
      (t.roize d site st).1.adFree a = true ∧ (t.roize d site st).2.2.adFree a = true := by
  induction t with
  | hash h t k iht ihk =>
    intro st ht hst
    simp only [adFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1.2 hst
    obtain ⟨h3, h4⟩ := ihk _ ht.2 h2
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro]
      have hkey := adFree_roKey d a h _ _ (htag h) h1 h3
      have hup := adFree_tblUpsert a d.cap _ _
        (site (k.roize d site (t.roize d site st).2).2.1) h4 hkey (hs _)
      exact ⟨adFree_tblVal a _ _ _ hup hkey, hup⟩
    · simp only [roize, hro, Bool.false_eq_true, ite_false, adFree, Bool.and_eq_true]
      exact ⟨⟨⟨ht.1.1, h1⟩, h3⟩, h4⟩
  | fn f t ih => exact fun st ht hst => ih st ht hst
  | pair t u iht ihu =>
    intro st ht hst
    simp only [adFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, adFree, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | fst t ih => exact fun st ht hst => ih st ht hst
  | snd t ih => exact fun st ht hst => ih st ht hst
  | ite c t e ihc iht ihe =>
    intro st ht hst
    simp only [adFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ihc st ht.1.1 hst
    obtain ⟨h3, h4⟩ := iht _ ht.1.2 h2
    obtain ⟨h5, h6⟩ := ihe _ ht.2 h4
    simp only [roize, adFree, Bool.and_eq_true]
    exact ⟨⟨⟨h1, h3⟩, h5⟩, h6⟩
  | eq t u iht ihu =>
    intro st ht hst
    simp only [adFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, adFree, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | _ => exact fun st ht hst => ⟨ht, hst⟩

/-- Lookups have no encryption when their table and key have none. -/
theorem encFree_tblFound (a : AdSpot N F) :
    ∀ (n : ℕ) (c k : STm N F V), c.encFree a = true → k.encFree a = true →
      (tblFound n c k).encFree a = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := encFree_tblFound a n (.snd (.snd c)) k (by simpa [encFree] using hc) hk
    simp [tblFound, encFree, hc, hk, this]

/-- The values of lookups have no encryption when their table and key have none. -/
theorem encFree_tblVal (a : AdSpot N F) :
    ∀ (n : ℕ) (c k : STm N F V), c.encFree a = true → k.encFree a = true →
      (tblVal n c k).encFree a = true
  | 0, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk => by
    have := encFree_tblVal a n (.snd (.snd c)) k (by simpa [encFree] using hc) hk
    simp [tblVal, encFree, hc, hk, this]

/-- Upserts have no encryption when their table, key and value have none. -/
theorem encFree_tblUpsert (a : AdSpot N F) (n : ℕ) (c k v : STm N F V)
    (hc : c.encFree a = true) (hk : k.encFree a = true) (hv : v.encFree a = true) :
    (tblUpsert n c k v).encFree a = true := by
  simp [tblUpsert, tblIns, encFree, hc, hk, hv, encFree_tblFound a n c k hc hk]

/-- The key of a site has no encryption when its tag and arguments have none. -/
theorem encFree_roKey (d : ROSpot N F A q) (a : AdSpot N F) (h : F.Hs) (t k : STm N F V)
    (hh : ((d.tag h).bind (Empty.elim : Empty → STm N F V)).encFree a = true)
    (ht : t.encFree a = true) (hk : k.encFree a = true) : (roKey d h t k).encFree a = true := by
  simp [roKey, encFree, hh, ht, hk]

/-- **No encryption through `roize`.** When no tag and no answer has an encryption of the spot,
a term and a table term without one give a result and a final table term without one. -/
theorem encFree_roize (d : ROSpot N F A q) (a : AdSpot N F) (site : ℕ → STm N F V)
    (hs : ∀ j, (site j).encFree a = true)
    (htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F V)).encFree a = true)
    (t : STm N F V) :
    ∀ st : ℕ × STm N F V, t.encFree a = true → st.2.encFree a = true →
      (t.roize d site st).1.encFree a = true ∧ (t.roize d site st).2.2.encFree a = true := by
  induction t with
  | hash h t k iht ihk =>
    intro st ht hst
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1.2 hst
    obtain ⟨h3, h4⟩ := ihk _ ht.2 h2
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h t k st hro]
      have hkey := encFree_roKey d a h _ _ (htag h) h1 h3
      have hup := encFree_tblUpsert a d.cap _ _
        (site (k.roize d site (t.roize d site st).2).2.1) h4 hkey (hs _)
      exact ⟨encFree_tblVal a _ _ _ hup hkey, hup⟩
    · simp only [roize, hro, Bool.false_eq_true, ite_false, encFree, Bool.and_eq_true]
      exact ⟨⟨⟨ht.1.1, h1⟩, h3⟩, h4⟩
  | fn f t ih => exact fun st ht hst => ih st ht hst
  | pair t u iht ihu =>
    intro st ht hst
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, encFree, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | fst t ih => exact fun st ht hst => ih st ht hst
  | snd t ih => exact fun st ht hst => ih st ht hst
  | ite c t e ihc iht ihe =>
    intro st ht hst
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := ihc st ht.1.1 hst
    obtain ⟨h3, h4⟩ := iht _ ht.1.2 h2
    obtain ⟨h5, h6⟩ := ihe _ ht.2 h4
    simp only [roize, encFree, Bool.and_eq_true]
    exact ⟨⟨⟨h1, h3⟩, h5⟩, h6⟩
  | eq t u iht ihu =>
    intro st ht hst
    simp only [encFree, Bool.and_eq_true] at ht
    obtain ⟨h1, h2⟩ := iht st ht.1 hst
    obtain ⟨h3, h4⟩ := ihu _ ht.2 h2
    simp only [roize, encFree, Bool.and_eq_true]
    exact ⟨⟨h1, h3⟩, h4⟩
  | _ => exact fun st ht hst => ⟨ht, hst⟩

end STm

namespace SqProtoS

/-! ### Steps over the oracle -/

open Classical in
/-- The run of the updates over the oracle against the INT-CTXT oracle returns. -/
theorem runDet_updO_some (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N) (ws : SqStore F.symb C.withTbl)
    (b : (A.withRO q).Act) (i : (A.withRO q).Ix b) (inp : SqMsg F) :
    ∀ (Ls : List (CRef C.withTbl)) (s : IcRec (N.Idx a.k) (SqMsg F)), ∃ w s',
      runDet (icStep a.sch κ fun _ => ()) (P.updO d a ν ws b i inp Ls) s = some (w, s') := by
  intro Ls
  induction Ls with
  | nil => exact fun s => ⟨ws, s, rfl⟩
  | cons r Ls ih =>
    intro s
    obtain ⟨w₁, s₁, h₁⟩ := ih s
    cases hr : (P.withRO d).upd b i r with
    | none => exact ⟨w₁, s₁, by simp only [updO, runDet_bind, h₁, Option.bind_some, hr, runDet]⟩
    | some t =>
      obtain ⟨s₂, h₂⟩ := STm.runDet_evalO a κ (a.symVal ν) (SymMsg.lift inp)
        (P.symCell d ν ws) t s₁
      simp only [updO, runDet_bind, h₁, Option.bind_some, hr, h₂, runDet]
      exact ⟨_, s₂, rfl⟩

open Classical in
/-- **Updates without encryption keep the record.** If no update term of `(b, i)` in
`P.withRO d` has an encryption of the spot, the run of the updates over the oracle against the
INT-CTXT oracle returns and leaves the list of ciphertexts of the oracle state. -/
theorem runDet_updO_encFree [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N) (ws : SqStore F.symb C.withTbl)
    (b : (A.withRO q).Act) (i : (A.withRO q).Ix b) (inp : SqMsg F)
    (hu : ∀ r t, (P.withRO d).upd b i r = some t → t.encFree a = true) :
    ∀ (Ls : List (CRef C.withTbl)) (L : List (N.Idx a.k × SqMsg F)) (fl : Bool), ∃ w fl',
      runDet (icStep a.sch κ fun _ => ()) (P.updO d a ν ws b i inp Ls) (L, fl) =
        some (w, (L, fl')) := by
  intro Ls
  induction Ls with
  | nil => exact fun L fl => ⟨ws, fl, rfl⟩
  | cons r Ls ih =>
    intro L fl
    obtain ⟨w₁, fl₁, h₁⟩ := ih L fl
    cases hr : (P.withRO d).upd b i r with
    | none => exact ⟨w₁, fl₁, by simp only [updO, runDet_bind, h₁, Option.bind_some, hr, runDet]⟩
    | some t =>
      obtain ⟨fl₂, h₂⟩ := STm.runDet_evalO_encFree a κ (a.symVal ν) (SymMsg.lift inp)
        (P.symCell d ν ws) t (hu r t hr) L fl₁
      simp only [updO, runDet_bind, h₁, Option.bind_some, hr, h₂, runDet]
      exact ⟨_, fl₂, rfl⟩

open Classical in
/-- **A step without encryption keeps the record.** If the condition, the output and the
updates of the instance of `e` in `P.withRO d` have no encryption of the spot, the run of the
step over the oracle against the INT-CTXT oracle returns and leaves the list of ciphertexts. -/
theorem runDet_stepO_encFree [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N)
    (t : SqHist F (A.withRO q) × SqStore F.symb C.withTbl) (e : SqEv F (A.withRO q))
    (hc : ((P.withRO d).cond e.act e.ix).encFree a = true)
    (ho : ((P.withRO d).out e.act e.ix).encFree a = true)
    (hu : ∀ r u, (P.withRO d).upd e.act e.ix r = some u → u.encFree a = true)
    (L : List (N.Idx a.k × SqMsg F)) (fl : Bool) :
    ∃ r fl', runDet (icStep a.sch κ fun _ => ()) (P.stepO d a ν t e) (L, fl) =
      some (r, (L, fl')) := by
  unfold stepO
  split
  · obtain ⟨fl₁, h₁⟩ := STm.runDet_evalO_encFree a κ (a.symVal ν) (SymMsg.lift e.inp)
      (P.symCell d ν t.2) _ hc L fl
    simp only [runDet_bind, h₁, Option.bind_some]
    split
    · obtain ⟨fl₂, h₂⟩ := STm.runDet_evalO_encFree a κ (a.symVal ν) (SymMsg.lift e.inp)
        (P.symCell d ν t.2) _ ho L fl₁
      obtain ⟨w, fl₃, h₃⟩ := runDet_updO_encFree P d a κ ν t.2 e.act e.ix e.inp hu
        Finset.univ.toList L fl₂
      simp only [runDet_bind, h₂, Option.bind_some, h₃, runDet]
      exact ⟨_, fl₃, rfl⟩
    · exact ⟨_, fl₁, rfl⟩
  · exact ⟨_, fl, rfl⟩

open Classical in
/-- **A step whose condition sets the flag sets it.** At an enabled instance, if the run of the
condition from a cleared flag sets the flag, the run of the step returns with a set flag. -/
theorem runDet_stepO_flag (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (κ : N.Idx a.k → N.Val a.k) (ν : NameVal N)
    (t : SqHist F (A.withRO q) × SqStore F.symb C.withTbl) (e : SqEv F (A.withRO q))
    (hen : (P.withRO d).Enabled t.1 e.act e.ix) (L L₁ : List (N.Idx a.k × SqMsg F))
    (cv : SymMsg N F.D)
    (hcv : runDet (icStep a.sch κ fun _ => ()) (((P.withRO d).cond e.act e.ix).evalO a
      (a.symVal ν) (SymMsg.lift e.inp) (P.symCell d ν t.2)) (L, false) = some (cv, (L₁, true))) :
    ∃ z, runDet (icStep a.sch κ fun _ => ()) (P.stepO d a ν t e) (L, false) = some z ∧
      z.2.2 = true := by
  unfold stepO
  simp only [hen, ↓reduceIte, runDet_bind, hcv, Option.bind_some]
  rw [runDet_icStep_flag]
  split
  · obtain ⟨s₁, h₁⟩ := STm.runDet_evalO a κ (a.symVal ν) (SymMsg.lift e.inp)
      (P.symCell d ν t.2) ((P.withRO d).out e.act e.ix) (L₁, false)
    obtain ⟨w, s₂, h₂⟩ := runDet_updO_some P d a κ ν t.2 e.act e.ix e.inp Finset.univ.toList s₁
    simp only [runDet_bind, h₁, Option.bind_some, h₂, runDet]
    exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-! ### The record -/

/-- **The record after an instance without encryption.** If the condition, the output and the
updates of the instance of `x` in `P.withRO d` have no encryption of the spot, the list of
ciphertexts of the record after `x` is that before it. -/
theorem recRo_cons_of_encFree [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (ν : NameVal N) (x : Entry (A.withRO q) (SqMsg F))
    (h : SqHist F (A.withRO q))
    (hc : ((P.withRO d).cond x.act x.ix).encFree a = true)
    (ho : ((P.withRO d).out x.act x.ix).encFree a = true)
    (hu : ∀ r u, (P.withRO d).upd x.act x.ix r = some u → u.encFree a = true) :
    (P.recRo d a ν (x :: h)).1 = (P.recRo d a ν h).1 := by
  obtain ⟨r, fl, hr⟩ := runDet_stepO_encFree P d a (ν a.k) (a.hide ν) (h, P.symStoreK d a ν h)
    ⟨x.act, x.ix, x.inp⟩ hc ho hu (P.recRo d a ν h).1 (P.recRo d a ν h).2
  rw [Prod.mk.eta] at hr
  simp [recRo, hr]

open Classical in
/-- **The record after an instance whose output adds entries of a kind.** If the condition and
the updates of the instance of `x` in `P.withRO d` have no encryption of the spot and every run of
its output adds to the list only entries with the property `Q`, every entry of the record after
`x` is in the record before it or has the property `Q`. -/
theorem recRo_cons_of_out [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (ν : NameVal N) (x : Entry (A.withRO q) (SqMsg F))
    (h : SqHist F (A.withRO q)) (Q : N.Idx a.k × SqMsg F → Prop)
    (hc : ((P.withRO d).cond x.act x.ix).encFree a = true)
    (hu : ∀ r u, (P.withRO d).upd x.act x.ix r = some u → u.encFree a = true)
    (ho : ∀ (L : List (N.Idx a.k × SqMsg F)) (b : Bool), ∃ o L₁ b₁,
      runDet (icStep a.sch (ν a.k) fun _ => ())
        (((P.withRO d).out x.act x.ix).evalO a (a.symVal (a.hide ν)) (SymMsg.lift x.inp)
          (P.symCell d (a.hide ν) (P.symStoreK d a ν h))) (L, b) = some (o, (L₁, b₁)) ∧
        ∀ e ∈ L₁, e ∈ L ∨ Q e) :
    ∀ e ∈ (P.recRo d a ν (x :: h)).1, e ∈ (P.recRo d a ν h).1 ∨ Q e := by
  have key : ∀ (L : List (N.Idx a.k × SqMsg F)) (fl : Bool), ∃ r L₁ fl₁,
      runDet (icStep a.sch (ν a.k) fun _ => ())
        (P.stepO d a (a.hide ν) (h, P.symStoreK d a ν h) ⟨x.act, x.ix, x.inp⟩) (L, fl) =
          some (r, (L₁, fl₁)) ∧ ∀ e ∈ L₁, e ∈ L ∨ Q e := by
    intro L fl
    unfold stepO
    split
    · obtain ⟨fl₁, h₁⟩ := STm.runDet_evalO_encFree a (ν a.k) (a.symVal (a.hide ν))
        (SymMsg.lift x.inp) (P.symCell d (a.hide ν) (P.symStoreK d a ν h)) _ hc L fl
      simp only [runDet_bind, h₁, Option.bind_some]
      split
      · obtain ⟨o, L₂, fl₂, h₂, hL₂⟩ := ho L fl₁
        obtain ⟨w, fl₃, h₃⟩ := runDet_updO_encFree P d a (ν a.k) (a.hide ν)
          (P.symStoreK d a ν h) x.act x.ix x.inp hu Finset.univ.toList L₂ fl₂
        simp only [runDet_bind, h₂, Option.bind_some, h₃, runDet]
        exact ⟨_, L₂, fl₃, rfl, hL₂⟩
      · exact ⟨_, L, fl₁, rfl, fun e he => Or.inl he⟩
    · exact ⟨_, L, fl, rfl, fun e he => Or.inl he⟩
  obtain ⟨r, L₁, fl₁, hr, hL₁⟩ := key (P.recRo d a ν h).1 (P.recRo d a ν h).2
  rw [Prod.mk.eta] at hr
  simpa [recRo, hr] using hL₁

/-- The value of a term at the step of the entry `x` after the history `h`: over the symbolic
signature at the keys `ν a.k`, at the symbolic valuation, the lifted input of `x` and the cells
of the symbolic store of `h`. -/
noncomputable def stepVal (P : SqProtoS N F A C) (d : ROSpot N F A q) (a : AdSpot N F)
    (ν : NameVal N) (h : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F))
    (t : STm N F (CRef C.withTbl)) : SymMsg N F.D :=
  (t.mapSig (SqSigMap.symbK a (ν a.k))).eval (a.symVal ν) (SymMsg.lift x.inp)
    (P.symCell d (a.hide ν) (P.symStoreK d a ν h))

open Classical in
/-- **The record after an instance whose output is one encryption.** If the condition and the
updates of the instance of `x` in `P.withRO d` have no encryption of the spot and its output is
`enc(PT, MK)` with arguments without encryption and decryption, every entry of the record after
`x` is in the record before it or is the encryption of the value of `PT` under the key index of
the value of `MK`. -/
theorem recRo_cons_enc [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (ν : NameVal N) (x : Entry (A.withRO q) (SqMsg F))
    (h : SqHist F (A.withRO q)) (PT MK : STm N F (CRef C.withTbl))
    (hc : ((P.withRO d).cond x.act x.ix).encFree a = true)
    (hu : ∀ r u, (P.withRO d).upd x.act x.ix r = some u → u.encFree a = true)
    (ho : (P.withRO d).out x.act x.ix = .hash a.henc PT MK)
    (hPT : PT.adFree a = true) (hMK : MK.adFree a = true) :
    ∀ e ∈ (P.recRo d a ν (x :: h)).1, e ∈ (P.recRo d a ν h).1 ∨
      ∃ y, SymMsg.keyIdx a.k (P.stepVal d a ν h x MK) = some y ∧
        e = (y, a.sch.enc (ν a.k y) () (SymMsg.lower (P.stepVal d a ν h x PT))) := by
  refine recRo_cons_of_out P d a ν x h _ hc hu fun L b => ?_
  rw [ho]
  obtain ⟨v, hv⟩ := STm.runDet_evalO_hash_enc a (ν a.k) (a.symVal (a.hide ν))
    (SymMsg.lift x.inp) (P.symCell d (a.hide ν) (P.symStoreK d a ν h)) PT MK hPT hMK L b
  refine ⟨v, _, b, hv, fun e he => ?_⟩
  simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, symVal_hide] at he
  rcases he with ⟨y, hy, rfl⟩ | he
  · exact Or.inr ⟨y, hy, rfl⟩
  · exact Or.inl he

open Classical in
/-- **The record after an instance whose output is a pair with one encryption.** As
`recRo_cons_enc`, for the output `⟨PK, enc(PT, MK)⟩` with `PK` without encryption and
decryption. -/
theorem recRo_cons_pair_enc [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (ν : NameVal N) (x : Entry (A.withRO q) (SqMsg F))
    (h : SqHist F (A.withRO q)) (PK PT MK : STm N F (CRef C.withTbl))
    (hc : ((P.withRO d).cond x.act x.ix).encFree a = true)
    (hu : ∀ r u, (P.withRO d).upd x.act x.ix r = some u → u.encFree a = true)
    (ho : (P.withRO d).out x.act x.ix = .pair PK (.hash a.henc PT MK))
    (hPK : PK.adFree a = true) (hPT : PT.adFree a = true) (hMK : MK.adFree a = true) :
    ∀ e ∈ (P.recRo d a ν (x :: h)).1, e ∈ (P.recRo d a ν h).1 ∨
      ∃ y, SymMsg.keyIdx a.k (P.stepVal d a ν h x MK) = some y ∧
        e = (y, a.sch.enc (ν a.k y) () (SymMsg.lower (P.stepVal d a ν h x PT))) := by
  refine recRo_cons_of_out P d a ν x h _ hc hu fun L b => ?_
  rw [ho]
  obtain ⟨v, hv⟩ := STm.runDet_evalO_hash_enc a (ν a.k) (a.symVal (a.hide ν))
    (SymMsg.lift x.inp) (P.symCell d (a.hide ν) (P.symStoreK d a ν h)) PT MK hPT hMK L b
  have hpair : (STm.pair PK (.hash a.henc PT MK)).evalO a (a.symVal (a.hide ν))
      (SymMsg.lift x.inp) (P.symCell d (a.hide ν) (P.symStoreK d a ν h)) =
      (PK.evalO a (a.symVal (a.hide ν)) (SymMsg.lift x.inp)
          (P.symCell d (a.hide ν) (P.symStoreK d a ν h))).bind fun u =>
        ((STm.hash a.henc PT MK).evalO a (a.symVal (a.hide ν)) (SymMsg.lift x.inp)
          (P.symCell d (a.hide ν) (P.symStoreK d a ν h))).bind fun w => .ret (.pair u w) := rfl
  rw [hpair, STm.evalO_of_adFree a (ν a.k) _ _ _ PK hPK, OracleAdv.bind_ret, runDet_bind, hv,
    Option.bind_some]
  refine ⟨_, _, b, rfl, fun e he => ?_⟩
  simp only [List.mem_append, Option.mem_toList, Option.map_eq_some_iff, symVal_hide] at he
  rcases he with ⟨y, hy, rfl⟩ | he
  · exact Or.inr ⟨y, hy, rfl⟩
  · exact Or.inl he

open Classical in
/-- **A checked decryption is at a ciphertext of the record.** At an enabled instance `x` whose
condition in `P.withRO d` is the test `PH` and then the check `snd (dec(CT, MK)) = AD`, with
pieces without encryption and decryption, if the formula holds at `x`, the test holds and the
decryption under the symbolic name `k[y]` succeeds, then the pair of `y` and the ciphertext is in
the record of the history before `x`. -/
theorem mem_recRo_of_roFml [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) (PH CT MK AD T₁ T₂ T₃ : STm N F (CRef C.withTbl))
    (y : N.Idx a.k) (hfml : P.roFml d a ν pre x = true)
    (hen : (P.withRO d).Enabled pre x.act x.ix) (hne : a.henc ≠ a.hdec)
    (hc : (P.withRO d).cond x.act x.ix =
      .ite PH (.ite (.eq (.snd (.hash a.hdec CT MK)) AD) T₁ T₂) T₃)
    (hPH : PH.adFree a = true) (hCT : CT.adFree a = true) (hMK : MK.adFree a = true)
    (hAD : AD.adFree a = true) (hT₁ : T₁.adFree a = true) (hT₂ : T₂.adFree a = true)
    (hph : (P.stepVal d a ν pre x PH).isTrue = true)
    (hk : SymMsg.keyIdx a.k (P.stepVal d a ν pre x MK) = some y)
    (hdec : (a.sch.dec (ν a.k y) (SymMsg.lower (P.stepVal d a ν pre x CT))).isSome = true) :
    (y, SymMsg.lower (P.stepVal d a ν pre x CT)) ∈ (P.recRo d a ν pre).1 := by
  by_contra hnot
  simp only [stepVal] at hph hk hdec hnot
  have hcv : ∃ cv, runDet (icStep a.sch (ν a.k) fun _ => ())
      (((P.withRO d).cond x.act x.ix).evalO a (a.symVal (a.hide ν)) (SymMsg.lift x.inp)
        (P.symCell d (a.hide ν) (P.symStoreK d a ν pre))) ((P.recRo d a ν pre).1, false) =
        some (cv, ((P.recRo d a ν pre).1, true)) := by
    rw [hc]
    simp [STm.evalO, STm.evalO_of_adFree a (ν a.k) _ _ _ _ hPH,
      STm.evalO_of_adFree a (ν a.k) _ _ _ _ hCT, STm.evalO_of_adFree a (ν a.k) _ _ _ _ hMK,
      STm.evalO_of_adFree a (ν a.k) _ _ _ _ hAD, STm.evalO_of_adFree a (ν a.k) _ _ _ _ hT₁,
      STm.evalO_of_adFree a (ν a.k) _ _ _ _ hT₂, symVal_hide, hph, hk, hne.symm, OracleAdv.bind,
      runDet, icStep, hnot, hdec]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ := hcv
  obtain ⟨z, hz, hz₂⟩ := runDet_stepO_flag P d a (ν a.k) (a.hide ν) (pre, P.symStoreK d a ν pre)
    ⟨x.act, x.ix, x.inp⟩ hen _ _ cv hcv
  simp [roFml, hz, hz₂] at hfml

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

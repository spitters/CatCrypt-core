/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalReplSecret
public import CatCryptCore.Squirrel.State.IntCtxtRO

/-!
# INT-CTXT of Signal's message keys at the rewritten cut

The typing of message keys (`STm.mkTy`, `SqProtoS.MkTyped`) is kept by the cut of a protocol at
its instances of phase 1 (`SqProtoS.cut`) and by the replacement of a subterm in outputs and
updates (`SqProtoS.replaceOut`), when the replaced term and its replacement have no site of the
oracle and the same shape. The message key of a block `b ≥ 2` of Signal is the answer of its last
oracle site, which only the encryptions and decryptions of the block read as a key, so the rule
`intctxt_ro_ruleS` applies at the rewritten cut of Signal at the oracle
(`SignalAuth.signalReplRO`) to the encryption spot of each message-key site.

## Main results

* `STm.mkTy_of_siteFree`, `STm.mkTy_replace` — a term without sites has the type of no message
  key, and the replacement of such a term by one of the same shape keeps the type of a term.
* `SqProtoS.MkTyped.cut`, `SqProtoS.MkTyped.replaceOut` — the cut and the replacement keep the
  typing of the message keys.
* `SignalAuth.sigMk`, `SignalAuth.sigMkLabs`, `SignalAuth.sigAd` — the message-key sites, their
  label shapes and the encryption spot of the message key of a site of Signal.
* `SignalAuth.signalSqR_mkTyped`, `SignalAuth.signalRepl_mkTyped` — Signal and its rewritten
  cut type their message keys.
* `SignalAuth.signalReplRO_intCtxt` — INT-CTXT of the message key of a site of the rewritten cut
  of Signal at the oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

namespace STm

variable {V : Type} [DecidableEq F.Hs]
  (d : ROSpot N F A q) (ad : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
  (b : A.Act)

/-- A term without sites of the oracle is clean and has no site. -/
theorem mkTy_of_siteFree (t : STm N F V) (ht : t.siteFree d = true) (j : ℕ) :
    t.mkTy d ad mk labs b j = some (false, j) := by
  induction t generalizing j <;> simp_all [siteFree, mkTy]

/-- A lookup in a clean table at a clean key is clean and has no site. -/
theorem mkTy_tblFound : ∀ (n : ℕ) (c k : STm N F V),
    (∀ j, c.mkTy d ad mk labs b j = some (false, j)) →
    (∀ j, k.mkTy d ad mk labs b j = some (false, j)) →
    ∀ j, (tblFound n c k).mkTy d ad mk labs b j = some (false, j)
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk, j => by
    have hs : ∀ j, (STm.snd (STm.snd c)).mkTy d ad mk labs b j = some (false, j) :=
      fun j => by simp [mkTy, hc]
    simp [tblFound, mkTy, hc, hk, mkTy_tblFound n _ k hs hk]

/-- The value of a lookup in a clean table at a clean key is clean and has no site. -/
theorem mkTy_tblVal : ∀ (n : ℕ) (c k : STm N F V),
    (∀ j, c.mkTy d ad mk labs b j = some (false, j)) →
    (∀ j, k.mkTy d ad mk labs b j = some (false, j)) →
    ∀ j, (tblVal n c k).mkTy d ad mk labs b j = some (false, j)
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk, j => by
    have hs : ∀ j, (STm.snd (STm.snd c)).mkTy d ad mk labs b j = some (false, j) :=
      fun j => by simp [mkTy, hc]
    simp [tblVal, mkTy, hc, hk, mkTy_tblVal n _ k hs hk]

/-- **The type of a replacement.** Replacing a subterm `old` of the type `(false, j)` at every
site number by a term `new` of the same type and shape keeps the type of a term. -/
theorem mkTy_replace (old new : STm N F V)
    (hold : ∀ j, old.mkTy d ad mk labs b j = some (false, j))
    (hnew : ∀ j, new.mkTy d ad mk labs b j = some (false, j))
    (hsh : new.labShape = old.labShape) (t : STm N F V) :
    ∀ j, (STm.replace old new t).mkTy d ad mk labs b j = t.mkTy d ad mk labs b j := by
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
    · simp only [replace, ht, ite_false, mkTy, ih]
  | hash h t k iht ihk =>
    intro j
    by_cases ht : STm.hash h t k = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, mkTy, iht, ihk, labShape_replace old new hsh]
  | pair t u iht ihu =>
    intro j
    by_cases ht : STm.pair t u = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, mkTy, iht, ihu]
  | fst t ih =>
    intro j
    by_cases ht : STm.fst t = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, mkTy, ih]
  | snd t ih =>
    intro j
    by_cases ht : STm.snd t = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, mkTy, ih]
  | ite c t e ihc iht ihe =>
    intro j
    by_cases ht : STm.ite c t e = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, mkTy, ihc, iht, ihe]
  | eq t u iht ihu =>
    intro j
    by_cases ht : STm.eq t u = old
    · rw [replace, ite_eq_left ht, hnew, ht, hold]
    · simp only [replace, ht, ite_false, mkTy, iht, ihu]

end STm

namespace SqProtoS

variable [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q) (ad : AdSpot N F)
  (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)

/-- The types of the updates of an instance without updates leave the site number unchanged. -/
theorem updsMkTy_of_upd_none (a : A.Act) (i : A.Ix a) (hu : ∀ r, P.upd a i r = none)
    (L : List (CRef C)) (j : ℕ) : P.updsMkTy d ad mk labs a i L j = some j := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    simp only [updsMkTy, hu r]
    exact ih

/-- The types of the updates of two protocols with the same updates at `(a, i)` agree. -/
theorem updsMkTy_congr (Q : SqProtoS N F A C) (a : A.Act) (i : A.Ix a)
    (hu : ∀ r, Q.upd a i r = P.upd a i r) :
    ∀ (L : List (CRef C)) (j : ℕ),
      Q.updsMkTy d ad mk labs a i L j = P.updsMkTy d ad mk labs a i L j := by
  intro L
  induction L with
  | nil => intro j; rfl
  | cons r rs ih =>
    intro j
    simp only [updsMkTy, hu r]
    split
    · exact ih j
    · simp only [ih]

/-- The cut of a protocol types an instance of phase 1 with no site. -/
theorem instMkTy_cut_of_true (ph : (a : A.Act) → A.Ix a → Bool) (a : A.Act) (i : A.Ix a)
    (h : ph a i = true) : (P.cut ph).instMkTy d ad mk labs a i = some 0 := by
  have hc : (P.cut ph).cond a i = .bool false := by simp [cut, h]
  have ho : (P.cut ph).out a i = .bool false := by simp [cut, h]
  have hu : ∀ r, (P.cut ph).upd a i r = none := by simp [cut, h]
  simp [instMkTy, hc, ho, STm.mkTy, updsMkTy_of_upd_none _ d ad mk labs a i hu]

/-- The cut of a protocol types an instance of phase 0 as the protocol does. -/
theorem instMkTy_cut_of_false (ph : (a : A.Act) → A.Ix a → Bool) (a : A.Act) (i : A.Ix a)
    (h : ph a i = false) :
    (P.cut ph).instMkTy d ad mk labs a i = P.instMkTy d ad mk labs a i := by
  have hc : (P.cut ph).cond a i = P.cond a i := by simp [cut, h]
  have ho : (P.cut ph).out a i = P.out a i := by simp [cut, h]
  have hu : ∀ r, (P.cut ph).upd a i r = P.upd a i r := by simp [cut, h]
  simp only [instMkTy, hc, ho, updsMkTy_congr P d ad mk labs _ a i hu]

/-- **The cut keeps the typing of the message keys.** -/
theorem MkTyped.cut {P : SqProtoS N F A C} {d : ROSpot N F A q} {ad : AdSpot N F}
    {mk : A.Act → ℕ → Bool} {labs : F.Hs → List LabShape} (hP : P.MkTyped d ad mk labs)
    (ph : (a : A.Act) → A.Ix a → Bool) : (P.cut ph).MkTyped d ad mk labs where
  ansFree := ansFree_cut hP.ansFree ph
  typed a i := by
    cases hp : ph a i
    · rw [instMkTy_cut_of_false P d ad mk labs ph a i hp]
      exact hP.typed a i
    · rw [instMkTy_cut_of_true P d ad mk labs ph a i hp]
      rfl

/-- The types of the updates of `P.replaceOut old new` are those of `P` when the replaced term
and its replacement are clean, without site and of the same shape. -/
theorem updsMkTy_replaceOut (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) (a : A.Act)
    (i : A.Ix a) (hold : ∀ j, (old a i).mkTy d ad mk labs a j = some (false, j))
    (hnew : ∀ j, (new a i).mkTy d ad mk labs a j = some (false, j))
    (hsh : (new a i).labShape = (old a i).labShape) :
    ∀ (L : List (CRef C)) (j : ℕ),
      (P.replaceOut old new).updsMkTy d ad mk labs a i L j = P.updsMkTy d ad mk labs a i L j := by
  intro L
  induction L with
  | nil => intro j; rfl
  | cons r rs ih =>
    intro j
    have hu : (P.replaceOut old new).upd a i r =
        (P.upd a i r).map (STm.replace (old a i) (new a i)) := rfl
    cases hr : P.upd a i r with
    | none =>
      simp only [updsMkTy, hu, hr, Option.map_none]
      exact ih j
    | some u =>
      simp only [updsMkTy, hu, hr, Option.map_some,
        STm.mkTy_replace d ad mk labs a _ _ hold hnew hsh u j, ih]

/-- The types of an instance of `P.replaceOut old new` are those of `P` when the replaced term
and its replacement are clean, without site and of the same shape. -/
theorem instMkTy_replaceOut (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) (a : A.Act)
    (i : A.Ix a) (hold : ∀ j, (old a i).mkTy d ad mk labs a j = some (false, j))
    (hnew : ∀ j, (new a i).mkTy d ad mk labs a j = some (false, j))
    (hsh : (new a i).labShape = (old a i).labShape) :
    (P.replaceOut old new).instMkTy d ad mk labs a i = P.instMkTy d ad mk labs a i := by
  have hc : (P.replaceOut old new).cond a i = P.cond a i := rfl
  have ho : (P.replaceOut old new).out a i = STm.replace (old a i) (new a i) (P.out a i) := rfl
  simp only [instMkTy, hc, ho, STm.mkTy_replace d ad mk labs a _ _ hold hnew hsh,
    updsMkTy_replaceOut P d ad mk labs old new a i hold hnew hsh]

/-- **A replacement keeps the typing of the message keys.** Replacing in the outputs and the
updates a clean term without site by a clean term without site of the same shape and without
answer symbols keeps the typing of the message keys. -/
theorem MkTyped.replaceOut {P : SqProtoS N F A C} {d : ROSpot N F A q} {ad : AdSpot N F}
    {mk : A.Act → ℕ → Bool} {labs : F.Hs → List LabShape} (hP : P.MkTyped d ad mk labs)
    (old new : (a : A.Act) → A.Ix a → STm N F (CRef C))
    (hold : ∀ a i j, (old a i).mkTy d ad mk labs a j = some (false, j))
    (hnew : ∀ a i j, (new a i).mkTy d ad mk labs a j = some (false, j))
    (hsh : ∀ a i, (new a i).labShape = (old a i).labShape)
    (hans : ∀ a i b j y, (new a i).occurs (d.ans b j) y = false) :
    (P.replaceOut old new).MkTyped d ad mk labs where
  ansFree := ansFree_replaceOut hP.ansFree old new hans
  typed a i := by
    rw [instMkTy_replaceOut P d ad mk labs old new a i (hold a i) (hnew a i) (hsh a i)]
    exact hP.typed a i

/-- The types of the condition and the output of the instance `(a, i)`, threaded as in
`instMkTy`: the site number after them, when both are clean. -/
def preMkTy (a : A.Act) (i : A.Ix a) : Option ℕ :=
  ((P.cond a i).mkTy d ad mk labs a 0).bind fun c => if c.1 then none else
    ((P.out a i).mkTy d ad mk labs a c.2).bind fun o => if o.1 then none else some o.2

/-- The typing of an instance is the typing of its condition and output followed by that of its
updates. -/
theorem instMkTy_eq_preMkTy (a : A.Act) (i : A.Ix a) :
    P.instMkTy d ad mk labs a i = (P.preMkTy d ad mk labs a i).bind
      (P.updsMkTy d ad mk labs a i (Finset.univ : Finset (CRef C)).toList) := by
  unfold instMkTy preMkTy
  cases (P.cond a i).mkTy d ad mk labs a 0 with
  | none => rfl
  | some c =>
    simp only [Option.bind_some]
    split
    · rfl
    · cases (P.out a i).mkTy d ad mk labs a c.2 with
      | none => rfl
      | some o =>
        simp only [Option.bind_some]
        split <;> rfl

/-- The updates of a list of distinct cells that contains `r₀` are typed when the update of `r₀`
is typed and the update of every other cell is clean and has no site. -/
theorem updsMkTy_isSome_of_single (a : A.Act) (i : A.Ix a) (r₀ : CRef C) (j₀ : ℕ)
    (h₀ : ∃ u j₁, P.upd a i r₀ = some u ∧ u.mkTy d ad mk labs a j₀ = some (false, j₁))
    (h₁ : ∀ r, r ≠ r₀ → ∀ u, P.upd a i r = some u →
      ∀ j, u.mkTy d ad mk labs a j = some (false, j))
    (L : List (CRef C)) (hL : L.Nodup) (hm : r₀ ∈ L) :
    (P.updsMkTy d ad mk labs a i L j₀).isSome = true := by
  obtain ⟨u₀, j₁, hu₀, hty⟩ := h₀
  have hfree : ∀ L : List (CRef C), r₀ ∉ L → ∀ j, P.updsMkTy d ad mk labs a i L j = some j := by
    intro L
    induction L with
    | nil => intro _ j; rfl
    | cons r rs ih =>
      intro hL j
      have hne : r ≠ r₀ := fun h => hL (h ▸ List.mem_cons_self)
      have hrs : r₀ ∉ rs := fun h => hL (List.mem_cons_of_mem _ h)
      cases hu : P.upd a i r with
      | none => simp only [updsMkTy, hu]; exact ih hrs j
      | some u =>
        simp only [updsMkTy, hu, h₁ r hne u hu j, Option.bind_some, Bool.false_eq_true,
          ↓reduceIte]
        exact ih hrs j
  induction L with
  | nil => simp at hm
  | cons r rs ih =>
    rw [List.nodup_cons] at hL
    by_cases hr : r = r₀
    · subst hr
      simp only [updsMkTy, hu₀, hty, Option.bind_some, Bool.false_eq_true, ↓reduceIte,
        hfree rs hL.1 j₁]
      rfl
    · have hL' : r₀ ∈ rs := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm hr
        · exact h
      cases hu : P.upd a i r with
      | none => simp only [updsMkTy, hu]; exact ih hL.2 hL'
      | some u =>
        simp only [updsMkTy, hu, h₁ r hr u hu j₀, Option.bind_some, Bool.false_eq_true,
          ↓reduceIte]
        exact ih hL.2 hL'

end SqProtoS

namespace Examples.SignalAuth

open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The index types of the names with answer symbols are finite, at every symbol. -/
instance roIdxFintype (s : (roNames n m V K q).Sym) :
    Fintype ((roNames n m V K q).Idx s) :=
  (roNames n m V K q).idxFin s

/-- The index types of the names with answer symbols have decidable equality, at every symbol. -/
instance roIdxDecEq (s : (roNames n m V K q).Sym) :
    DecidableEq ((roNames n m V K q).Idx s) :=
  (roNames n m V K q).idxDec s

/-- The message-key sites of Signal: the last site of each block from block 2 on. -/
def sigMk : (sActs n m).Act → ℕ → Bool := fun a j =>
  decide (2 ≤ a.2.val) && (j + 1 == sigSites a.1 a.2.val)

/-- The label shapes of the message-key sites of Signal: the label `false` of the chain
derivation. -/
def sigMkLabs : SHs → List LabShape
  | .kdf .chain => [.bool false]
  | _ => []

/-- **The encryption spot of the message key at the site `j` of the action `b`**: the keys are
the answers of that site, `enc` encrypts and `dec` decrypts, and a failed decryption is the empty
message. -/
def sigAd (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) :
    AdSpot (roNames n m V K q) (roFun n m V K q D I H) :=
  ⟨(sigRO n m V K q D I H cap).ans (.inl b) j, SHs.enc, SHs.dec, .empty⟩

/-- The replaced term of Signal is clean and has no site of the oracle. -/
theorem sigOld_mkTy (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (j₀ : ℕ) :
    (sigOld n m V K q D I H pm a x).mkTy (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j)
      (sigMk n m) sigMkLabs a j₀ = some (false, j₀) :=
  STm.mkTy_of_siteFree _ _ _ _ _ _ (sigOld_siteFree n m V K q D I H pm cap a x) j₀

/-- The replacement of Signal is clean and has no site of the oracle. -/
theorem sigNew_mkTy (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (j₀ : ℕ) :
    (sigNew n m V K q D I H pm a x).mkTy (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j)
      (sigMk n m) sigMkLabs a j₀ = some (false, j₀) :=
  STm.mkTy_of_siteFree _ _ _ _ _ _ (sigNew_siteFree n m V K q D I H pm cap a x) j₀

/-- The condition and the output of Alice's `get` block with a one-time prekey are clean and have
no site. -/
theorem sig_preMkTy_get (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (i : Fin n) (jj : Fin m) :
    ∃ j₀, (signalSqR n m V K q D I H pm).preMkTy (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b j) (sigMk n m) sigMkLabs
      ⟨.alice true, aliceGetBlk true⟩ (i, jj) = some j₀ := by
  simp only [SqProtoS.preMkTy, signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP,
    FlowDescT.toSqST, FlowDescT.condB, FlowDescT.getOK, FlowDescT.getAt]
  unfold FlowDescT.subT
  simp [STm.tblFound_bind, STm.mapSig_tblFound, STm.mkTy, STm.mapSig, STm.bind,
    FlowDescP.phTest, FlowDescP.phaseAt, Block.guard, STm.conj, FlowDescT.cellT, FlowDescP.emb,
    sigMap, pkT, ikBT, aliceGetBlk_val, FlowDesc.blkAt, aliceBlk_get_checks, aliceBlk_get_out]
  have h := STm.mkTy_tblFound (V := CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
    (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j)
    (sigMk n m) sigMkLabs ⟨.alice true, aliceGetBlk true⟩ (n * m)
    (.var ⟨.inl (.inr ()), ()⟩) (.fn SFn.pk (.name (.inl SSym.ikB) i)) (fun _ => rfl)
    (fun _ => rfl) 0
  erw [h]
  exact ⟨0, rfl⟩

/-- The condition and the output of every instance of Signal are typed. -/
theorem sig_preMkTy (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) :
    ∃ j₀, (signalSqR n m V K q D I H pm).preMkTy (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b j) (sigMk n m) sigMkLabs a x = some j₀ := by
  obtain ⟨i, jj⟩ := x
  obtain ⟨r, bl⟩ := a
  cases r with
  | alice o =>
    cases o
    · cases pm <;> fin_cases bl <;> exact ⟨_, rfl⟩
    · by_cases hb : bl = aliceGetBlk true
      · subst hb
        exact sig_preMkTy_get n m V K q D I H pm cap b j i jj
      · cases pm <;> fin_cases bl <;> first | exact absurd rfl hb | exact ⟨_, rfl⟩
  | bob o => cases pm <;> cases o <;> fin_cases bl <;> exact ⟨_, rfl⟩
  | leak => fin_cases bl <;> exact ⟨_, rfl⟩

/-- The updates of an instance of Signal at the cells other than its record are clean and have no
site. -/
theorem sig_upd_other_mkTy (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (r : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
    (hr : r ≠ sigRec n m V D pm a x) (u : STm (roNames n m V K q) (roFun n m V K q D I H) _)
    (hu : (signalSqR n m V K q D I H pm).upd a x r = some u) (j₀ : ℕ) :
    u.mkTy (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j) (sigMk n m)
      sigMkLabs a j₀ = some (false, j₀) := by
  obtain ⟨⟨c | t⟩ | t, y⟩ := r
  · exfalso
    have hne : ¬ (⟨.inl c, y⟩ : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellsT) =
        (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellB a.1 x a.2 := fun h =>
      hr (congrArg (signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb h)
    simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescT.toSqST, ↓reduceIte, hne] at hu
    unfold FlowDescT.insUpd at hu
    split at hu
    · simp at hu
    · rename_i t _ _ _
      have hne' : ¬ (⟨.inl c, y⟩ :
          CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellsT) =
          (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellT t := fun h =>
        Sum.inl_ne_inr (congrArg Sigma.fst h)
      simp [hne'] at hu
  · have hne : ¬ (⟨.inr t, y⟩ : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellsT) =
        (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellB a.1 x a.2 := fun h =>
      Sum.inr_ne_inl (congrArg Sigma.fst h)
    simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescT.toSqST, ↓reduceIte, hne] at hu
    unfold FlowDescT.insUpd FlowDescT.insAt at hu
    obtain ⟨r, bl⟩ := a
    cases r with
    | alice o => simp at hu
    | leak => simp at hu
    | bob o =>
      cases o
      · simp at hu
      · by_cases hb : bl.val = 0
        · obtain ⟨⟩ := t
          obtain ⟨⟩ := y
          simp [hb, FlowDescT.cellT] at hu
          obtain ⟨_, rfl, rfl⟩ := hu
          simp [STm.mkTy, STm.mapSig, STm.bind, STm.tblIns, pkT, ikBT, opkT, sigMap,
            FlowDescP.emb]
        · simp [hb] at hu
  · simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescP.phUpd] at hu
    split_ifs at hu
    · simp at hu
      subst hu
      rfl
    · simp at hu

/-- The record of Alice's `get` block with a one-time prekey, the value of the lookup, is clean and
has no site. -/
theorem sig_rec_get_mkTy (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (i : Fin n) (jj : Fin m)
    (j₀ : ℕ) :
    ∃ j₁, ((((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.recTm
      ⟨.alice true, aliceGetBlk true⟩ (i, jj)).bind fun r =>
        .var ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb r)).mapSig
          (sigMap n m V K q D I H)).mkTy (sigRO n m V K q D I H cap)
        (sigAd n m V K q D I H cap b j) (sigMk n m) sigMkLabs ⟨.alice true, aliceGetBlk true⟩ j₀ =
      some (false, j₁) := by
  simp only [FlowDescT.recTm, FlowDescT.getAt]
  unfold FlowDescT.subT
  simp [STm.tblVal_bind, STm.mapSig_tblVal, STm.mapSig, STm.bind, FlowDescT.cellT,
    FlowDescP.emb, sigMap, pkT, ikBT, aliceGetBlk_val]
  have h := STm.mkTy_tblVal (V := CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
    (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j) (sigMk n m) sigMkLabs
    ⟨.alice true, aliceGetBlk true⟩ (n * m) (.var ⟨.inl (.inr ()), ()⟩)
    (.fn SFn.pk (.name (.inl SSym.ikB) i)) (fun _ => rfl) (fun _ => rfl) j₀
  exact ⟨j₀, by erw [h]⟩

/-- The record of every instance of Signal is typed. -/
theorem sig_upd_rec_mkTy (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (j₀ : ℕ) :
    ∃ u j₁, (signalSqR n m V K q D I H pm).upd a x (sigRec n m V D pm a x) = some u ∧
      u.mkTy (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j) (sigMk n m)
        sigMkLabs a j₀ = some (false, j₁) := by
  rw [sig_upd_rec_eq]
  obtain ⟨i, jj⟩ := x
  obtain ⟨r, bl⟩ := a
  cases r with
  | alice o =>
    cases o
    · cases pm <;> fin_cases bl <;> exact ⟨_, _, rfl, rfl⟩
    · by_cases hb : bl = aliceGetBlk true
      · subst hb
        obtain ⟨j₁, h⟩ := sig_rec_get_mkTy n m V K q D I H pm cap b j i jj j₀
        exact ⟨_, j₁, rfl, h⟩
      · cases pm <;> fin_cases bl <;> first | exact absurd rfl hb | exact ⟨_, _, rfl, rfl⟩
  | bob o => cases pm <;> cases o <;> fin_cases bl <;> exact ⟨_, _, rfl, rfl⟩
  | leak => fin_cases bl <;> exact ⟨_, _, rfl, rfl⟩

/-- **Signal types its message keys.** The answers of the message-key sites (`sigMk`) of Signal
are used only as keys of its encryptions and decryptions, whichever site `(b, j)` the spot
`sigAd` is at. -/
theorem signalSqR_mkTyped (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) :
    (signalSqR n m V K q D I H pm).MkTyped (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b j) (sigMk n m) sigMkLabs where
  ansFree := signalSqR_ansFree n m V K q D I H pm cap
  typed a x := by
    rw [SqProtoS.instMkTy_eq_preMkTy (signalSqR n m V K q D I H pm)]
    obtain ⟨j₀, hp⟩ := sig_preMkTy n m V K q D I H pm cap b j a x
    rw [hp, Option.bind_some]
    exact SqProtoS.updsMkTy_isSome_of_single _ _ _ _ _ _ _ (sigRec n m V D pm a x) j₀
      (sig_upd_rec_mkTy n m V K q D I H pm cap b j a x j₀)
      (fun r hr u hu j' => sig_upd_other_mkTy n m V K q D I H pm cap b j a x r hr u hu j') _
      (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- **The rewritten cut of Signal types its message keys.** -/
theorem signalRepl_mkTyped (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) :
    (((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut (sigOld n m V K q D I H pm)
      (sigNew n m V K q D I H pm)).MkTyped (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b j) (sigMk n m) sigMkLabs :=
  ((signalSqR_mkTyped n m V K q D I H pm cap b j).cut (sigPh n m V D pm)).replaceOut _ _
    (fun a x j' => sigOld_mkTy n m V K q D I H pm cap b j a x j')
    (fun a x j' => sigNew_mkTy n m V K q D I H pm cap b j a x j')
    (fun a x => sigNew_labShape n m V K q D I H pm a x)
    (fun a x b' j' y => sigNew_ans n m V K q D I H pm cap a x b' j' y)

/-- **INT-CTXT of the message key of a site of Signal at the rewritten cut.** At the site `j` of
the action `b`, a message-key site (`sigMk`), if no hash query of the adversary outputs a name of
the key symbol of the site except with error `δ`, then in the rewritten cut of Signal at the
oracle every successful decryption under a name of that symbol is at a ciphertext that an
encryption under that name produced before it, except with error `δ` plus the INT-CTXT advantage
of the reduction `intCtxtRoRed` against the deterministic scheme of the spot `sigAd`. -/
theorem signalReplRO_intCtxt (cap : ℕ) (b : (sActs n m).Act) (j : Fin K)
    (hmk : sigMk n m b j = true) {δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hq : SqHoldsHS (signalReplRO n m V K q D I H pm cap)
      (qryFml (sigAd n m V K q D I H cap b j).k) δ) :
    SqHoldsHS (signalReplRO n m V K q D I H pm cap)
      ((((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut
        (sigOld n m V K q D I H pm) (sigNew n m V K q D I H pm)).roFml (sigRO n m V K q D I H cap)
          (sigAd n m V K q D I H cap b j))
      fun ζ Z => δ ζ Z + IntCtxt_Advantage (sigAd n m V K q D I H cap b j).sch
        ((((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut
          (sigOld n m V K q D I H pm) (sigNew n m V K q D I H pm)).intCtxtRoRed
            (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j) Z) :=
  intctxt_ro_ruleS _ (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b j) (sigMk n m)
    sigMkLabs b j rfl hmk (signalRepl_mkTyped n m V K q D I H pm cap b j)
    (sigRO_tagConst n m V K q D I H cap) hq

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

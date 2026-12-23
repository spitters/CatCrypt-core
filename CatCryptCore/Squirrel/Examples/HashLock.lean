/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Squirrel.PRFNames

/-!
# Hash Lock in Squirrel's logic: the reader's test by `euf`

The protocol of hash-lock.sp with both sides of its `diff`. The tag session `T(i, j)` reads `nR`
and outputs `⟨nT[i, j], h(⟨nR, nT[i, j]⟩, key)⟩`; the reader session `j` outputs `nR[j]`, and then
accepts its input `x` when `exists (i, l), snd(x) = h(⟨nR[j], fst(x)⟩, key)`. The key of `(i, j)`
is `key(i)` on the real side and `key'(i, j)` on the ideal side, names of one symbol indexed by
`Fin k ⊕ (Fin k × Fin m)`.

The first step of Squirrel's proof, `rewrite /cond wa_R1_R2`, is proved on each side: the
reader's test is replaced by the test
`exists (i, l), fst(x) = nT[i, l] ∧ snd(x) = h(⟨nR[j], nT[i, l]⟩, key)`, with the bound of
`euf_rule_prf`.

## Main results

* `hl`, `hlRw` — Hash Lock with a key map and its rewritten form; `hlReal` and `hlIdeal` are `hl`
  at `key(i)` and at `key'(i, j)`.
* `condAgree_of_eufFml` — the formula of `euf` gives the agreement of the two reader tests.
* `hl_equiv_rw` — each side is equivalent to its rewritten form with bound the PRF advantage of
  the check adversary of `euf` plus `t · k · m / |R|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.HashLock

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

/-! ## Names, function symbols and actions -/

/-- Name symbols: the keys, the nonces of the tags and the nonces of the reader. -/
inductive HSym
  | key
  | tnonce
  | rnonce
  deriving DecidableEq

/-- The three name symbols. -/
instance HSym.fintype : Fintype HSym :=
  ⟨{.key, .tnonce, .rnonce}, fun x => by cases x <;> simp⟩

/-- Key indices: `inl i` is `key(i)`, `inr (i, j)` is `key'(i, j)`. -/
abbrev KIdx (k m : ℕ) := Fin k ⊕ (Fin k × Fin m)

/-- Index types: keys, tag nonces `nT[i, j]` and reader nonces `nR[j]`. -/
abbrev hIdx (k m : ℕ) : HSym → Type
  | .key => KIdx k m
  | .tnonce => Fin k × Fin m
  | .rnonce => Fin m

/-- The index types are finite. -/
instance hIdx.fintype (k m : ℕ) (s : HSym) : Fintype (hIdx k m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance hIdx.decEq (k m : ℕ) (s : HSym) : DecidableEq (hIdx k m s) := by
  cases s <;> infer_instance

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V]

variable (k m V) in
/-- The names with `k` identities, `m` sessions and values in `V`. -/
noncomputable abbrev hNames : NameSig where
  Sym := HSym
  Idx := hIdx k m
  Val _ := V

variable (k m V R) in
/-- The function signature with the keyed function `H`: data in `R`, no function symbol and one
hash with `h(x, key[v]) = H v x`. -/
noncomputable abbrev hFun (H : V → Msg (hNames k m V) R → R) : FunSig (hNames k m V) where
  D := R
  Fn := Empty
  Hs := Unit
  fn f := f.elim
  hash _ x key := match nameValOf (N := hNames k m V) HSym.key key with
    | some v => .dat (H v x)
    | none => .empty

/-- Actions: the tag, the reader's output of its nonce, and the accepting and the rejecting
branch of the reader. -/
inductive HLAct
  | tag
  | rout
  | accept
  | reject
  deriving DecidableEq

/-- The four actions. -/
instance HLAct.fintype : Fintype HLAct :=
  ⟨{.tag, .rout, .accept, .reject}, fun x => by cases x <;> simp⟩

/-- Index types of the actions: tag session `(i, j)`, reader session `j`. -/
abbrev hlIx (k m : ℕ) : HLAct → Type
  | .tag => Fin k × Fin m
  | _ => Fin m

/-- The index types of the actions are finite. -/
instance hlIx.fintype (k m : ℕ) (a : HLAct) : Fintype (hlIx k m a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance hlIx.decEq (k m : ℕ) (a : HLAct) : DecidableEq (hlIx k m a) := by
  cases a <;> infer_instance

/-- The action signature of Hash Lock. -/
abbrev hlActs (k m : ℕ) : ActSig where
  Act := HLAct
  Ix := hlIx k m

/-! ## The protocols -/

section Protocols

variable (H : V → Msg (hNames k m V) R → R)

/-- Terms of the protocols over `H`. -/
abbrev HTm := STm (hNames k m V) (hFun k m V R H) Empty

/-- The reader's test of the session `j` against the key of `(i, l)`:
`snd(x) = h(⟨nR[j], fst(x)⟩, key[κ (i, l)])`. -/
def check (κ : Fin k × Fin m → KIdx k m) (j : Fin m) (il : Fin k × Fin m) : HTm H :=
  .eq (.snd .input) (.hash () (.pair (.name HSym.rnonce j) (.fst .input)) (.name HSym.key (κ il)))

/-- The name-only test of the session `j` at `(i, l)`:
`fst(x) = nT[i, l] ∧ snd(x) = h(⟨nR[j], nT[i, l]⟩, key[κ (i, l)])`. -/
def matchT (κ : Fin k × Fin m → KIdx k m) (j : Fin m) (il : Fin k × Fin m) : HTm H :=
  .ite (.eq (.fst .input) (.name HSym.tnonce il))
    (.eq (.snd .input)
      (.hash () (.pair (.name HSym.rnonce j) (.name HSym.tnonce il)) (.name HSym.key (κ il))))
    (.bool false)

variable (k m) in
/-- The pairs `(i, l)` the reader ranges over. -/
abbrev pts : List (Fin k × Fin m) := List.finRange k ×ˢ List.finRange m

/-- Roles of Hash Lock: the tag and the reader. -/
inductive HLRole
  | tag
  | reader

/-- Session indices of the roles: tag session `(i, j)`, reader session `j`. -/
abbrev hlSess (k m : ℕ) : HLRole → Type
  | .tag => Fin k × Fin m
  | .reader => Fin m

/-- Number of blocks of the roles: one for the tag, two for the reader. -/
abbrev hlLen : HLRole → ℕ
  | .tag => 1
  | .reader => 2

/-- The tag's output `⟨nT[i, j], h(⟨x, nT[i, j]⟩, key[κ (i, j)])⟩` on its input `x`. -/
def tagOut (κ : Fin k × Fin m → KIdx k m) (ij : Fin k × Fin m) : HTm H :=
  .pair (.name HSym.tnonce ij)
    (.hash () (.pair .input (.name HSym.tnonce ij)) (.name HSym.key (κ ij)))

/-- **The flow of Hash Lock** with the key map `κ` and the reader's tests `test j`. The tag
session `(i, j)` has one block that outputs `tagOut κ (i, j)`. The reader session `j` has two
blocks: the first outputs its nonce `nR[j]`; the second searches for `(i, l)` with
`test j (i, l)` and outputs `ok = true`, or `ko = false` when the search fails. The actions
`tag`, `rout`, `accept`, `reject` of `hlActs` are these blocks, the last two the success and the
failure action of the reader's second block. -/
noncomputable def hlFlow (κ : Fin k × Fin m → KIdx k m)
    (test : Fin m → Fin k × Fin m → HTm H) : FlowDesc (hNames k m V) (hFun k m V R H) (hlActs k m)
    where
  Role := HLRole
  Sess := hlSess k m
  len := hlLen
  Evt := Unit
  blk r := match r with
    | .tag => fun ij _ =>
      { checks := [], event := none, out := (tagOut H κ ij).lift, onFail := none }
    | .reader => fun j b =>
      if b.val = 0 then
        { checks := [], event := none, out := .name HSym.rnonce j, onFail := none }
      else
        { checks := [.find (pts k m) fun il => (test j il).lift]
          event := none
          out := .bool true
          onFail := some (.bool false) }
  role a := match a with
    | .tag => .tag
    | _ => .reader
  pos a := match a with
    | .tag => ⟨0, Nat.one_pos⟩
    | .rout => ⟨0, Nat.two_pos⟩
    | .accept => ⟨1, Nat.one_lt_two⟩
    | .reject => ⟨1, Nat.one_lt_two⟩
  ok a := match a with
    | .reject => false
    | _ => true
  sess a := match a with
    | .tag => fun ij => ij
    | .rout => fun j => j
    | .accept => fun j => j
    | .reject => fun j => j

/-- A protocol of the Hash Lock shape with the key map `κ` and the reader's tests `test j`: the
protocol of the flow `hlFlow`. -/
noncomputable def proto (κ : Fin k × Fin m → KIdx k m)
    (test : Fin m → Fin k × Fin m → HTm H) :
    SqProto (hNames k m V) (hFun k m V R H) (hlActs k m) :=
  (hlFlow H κ test).toSq

section protoSimp

variable (κ : Fin k × Fin m → KIdx k m) (test : Fin m → Fin k × Fin m → HTm H)

/-- The condition of the tag. -/
@[simp] theorem proto_cond_tag (ij : Fin k × Fin m) :
    (proto H κ test).cond .tag ij = .bool true := rfl

/-- The condition of the reader's output of its nonce. -/
@[simp] theorem proto_cond_rout (j : Fin m) : (proto H κ test).cond .rout j = .bool true := rfl

/-- The condition of the reader's accepting branch. -/
@[simp] theorem proto_cond_accept (j : Fin m) :
    (proto H κ test).cond .accept j = STm.anyOf (pts k m) (test j) := by
  simp [proto, FlowDesc.toSq, FlowDesc.blkAt, hlFlow, Block.condTm, Check.closeTm, STm.conj]

/-- The condition of the reader's rejecting branch. -/
@[simp] theorem proto_cond_reject (j : Fin m) :
    (proto H κ test).cond .reject j =
      .ite (STm.anyOf (pts k m) (test j)) (.bool false) (.bool true) := by
  simp [proto, FlowDesc.toSq, FlowDesc.blkAt, hlFlow, Block.condTm, Check.closeTm, STm.conj]

/-- The output of the tag. -/
@[simp] theorem proto_out_tag (ij : Fin k × Fin m) :
    (proto H κ test).out .tag ij = .pair (.name HSym.tnonce ij)
      (.hash () (.pair .input (.name HSym.tnonce ij)) (.name HSym.key (κ ij))) := by
  simp [proto, FlowDesc.toSq, FlowDesc.blkAt, hlFlow, tagOut]

/-- The output of the reader's first block, its nonce. -/
@[simp] theorem proto_out_rout (j : Fin m) :
    (proto H κ test).out .rout j = .name HSym.rnonce j := rfl

/-- The output of the reader's accepting branch. -/
@[simp] theorem proto_out_accept (j : Fin m) : (proto H κ test).out .accept j = .bool true := rfl

/-- The output of the reader's rejecting branch. -/
@[simp] theorem proto_out_reject (j : Fin m) :
    (proto H κ test).out .reject j = .bool false := rfl

end protoSimp

/-- **Hash Lock with the key map `κ`.** -/
noncomputable def hl (κ : Fin k × Fin m → KIdx k m) :
    SqProto (hNames k m V) (hFun k m V R H) (hlActs k m) :=
  proto H κ (check H κ)

/-- Hash Lock with the reader's test rewritten to the name-only test. -/
noncomputable def hlRw (κ : Fin k × Fin m → KIdx k m) :
    SqProto (hNames k m V) (hFun k m V R H) (hlActs k m) :=
  proto H κ (matchT H κ)

/-- The key map of the real side: the session `(i, j)` uses `key(i)`. -/
def realKey : Fin k × Fin m → KIdx k m := fun ij => .inl ij.1

/-- The key map of the ideal side: the session `(i, j)` uses `key'(i, j)`. -/
def idealKey : Fin k × Fin m → KIdx k m := .inr

/-- The real side of hash-lock.sp: one key per identity. -/
noncomputable abbrev hlReal := hl H realKey

/-- The ideal side of hash-lock.sp: one key per session. -/
noncomputable abbrev hlIdeal := hl H idealKey

/-- The keyed function of the hash: `G s (x, msg) = H (s x) msg`. -/
def G : (KIdx k m → V) → HQuery (hFun k m V R H) HSym.key → R := fun s q => H (s q.1) q.2

end Protocols

variable (H : V → Msg (hNames k m V) R → R)

/-- The keys of Hash Lock occur only in key position of its hash. -/
theorem hl_keyPos (κ : Fin k × Fin m → KIdx k m) : (hl H κ).KeyPos HSym.key () := by
  have hc : ∀ j, (STm.anyOf (pts k m) (check H κ j)).KeyPos HSym.key () = true := fun j =>
    STm.keyPos_anyOf _ _ _ _ fun _ _ => by simp [STm.KeyPos, check, STm.keyIdx]
  intro a i
  cases a
  · simp [hl, STm.KeyPos, STm.keyIdx]
  · simp [hl, STm.KeyPos]
  · refine ⟨?_, rfl⟩
    simp only [hl, proto_cond_accept]
    exact hc i
  · exact ⟨by simp [hl, STm.KeyPos, hc], rfl⟩

/-- Each action of Hash Lock has at most `k * m` check sites. -/
theorem hl_chkCount (κ : Fin k × Fin m → KIdx k m) (a : HLAct) (i : hlIx k m a) :
    ((hl H κ).cond a i).chkCount HSym.key + ((hl H κ).out a i).chkCount HSym.key ≤ k * m := by
  cases a <;> simp [hl, check, STm.chkCount, STm.chkCount_anyOf, STm.keyIdx,
    List.length_product]

/-! ## The reader's test by `euf` -/

section Euf

variable (κ : Fin k × Fin m → KIdx k m) (ν : NameVal (hNames k m V)) (j : Fin m)

open Classical in
/-- The events of the reader's test of `(i, l)`: one check at `(κ (i, l), ⟨nR[j], fst(x)⟩)`. -/
theorem chkLog_check (inp : SqMsg (hFun k m V R H)) (a : Fin k × Fin m) :
    (check H κ j a).chkLog HSym.key ν inp Empty.elim =
      [.inr ((κ a, .pair (.name HSym.rnonce (ν HSym.rnonce j)) inp.fst),
        decide ((hFun k m V R H).hash () (.pair (.name HSym.rnonce (ν HSym.rnonce j)) inp.fst)
          (.name HSym.key (ν HSym.key (κ a))) = inp.snd))] := by
  simp only [check, STm.chkLog, STm.keyIdx, STm.eval, List.nil_append, dite_true]
  congr

open Classical in
/-- The events of the reader's tests are checks until the first that succeeds, which is at a
point revealed before. -/
theorem flag_anyOf (inp : SqMsg (hFun k m V R H)) :
    ∀ (L : List (Fin k × Fin m)) (r : List (HQuery (hFun k m V R H) HSym.key)),
      (L.any fun a => ((check H κ j a).eval ν inp Empty.elim).isTrue) →
      (EUFCheck.Rec.foldLog ((STm.anyOf L (check H κ j)).chkLog HSym.key ν inp Empty.elim)
        (r, false)).2 = false →
      ∃ a ∈ L, ((check H κ j a).eval ν inp Empty.elim).isTrue ∧
        (κ a, .pair (.name HSym.rnonce (ν HSym.rnonce j)) inp.fst) ∈ r := by
  intro L
  induction L with
  | nil => intro r h; simp at h
  | cons a L ih =>
    intro r hany hfl
    have hc := chkLog_check H κ ν j inp a
    simp only [STm.anyOf, List.foldr_cons] at hfl ⊢
    by_cases hb : ((check H κ j a).eval ν inp Empty.elim).isTrue
    · refine ⟨a, List.mem_cons_self, hb, ?_⟩
      simp only [STm.chkLog, hc, hb, ite_true, List.append_nil, EUFCheck.Rec.foldLog,
        List.foldl_cons, List.foldl_nil, EUFCheck.Rec.apply, EUFCheck.Rec.check] at hfl
      simp only [check, STm.eval, Msg.isTrue, nameValOf_name, decide_eq_true_eq] at hb
      by_contra hn
      exact absurd hb.symm (by simpa [hn] using hfl)
    · have hb' : decide ((hFun k m V R H).hash ()
          (.pair (.name HSym.rnonce (ν HSym.rnonce j)) inp.fst)
          (.name HSym.key (ν HSym.key (κ a))) = inp.snd) = false := by
        simp only [check, STm.eval, Msg.isTrue] at hb
        simpa [eq_comm] using hb
      simp only [STm.chkLog, hc, hb, Bool.false_eq_true, ite_false, EUFCheck.Rec.foldLog,
        List.foldl_cons, List.cons_append, List.nil_append, EUFCheck.Rec.apply,
        EUFCheck.Rec.check, hb', Bool.and_false, Bool.or_false] at hfl
      simp only [List.any_cons, hb, Bool.false_or] at hany
      obtain ⟨a', ha', h1, h2⟩ := ih r hany hfl
      exact ⟨a', List.mem_cons_of_mem _ ha', h1, h2⟩

open Classical in
/-- The reader's tests reveal no point. -/
theorem not_inl_anyOf (inp : SqMsg (hFun k m V R H)) (d : HQuery (hFun k m V R H) HSym.key) :
    ∀ L : List (Fin k × Fin m),
      Sum.inl d ∉ (STm.anyOf L (check H κ j)).chkLog HSym.key ν inp Empty.elim := by
  intro L
  induction L with
  | nil => simp [STm.anyOf, STm.chkLog]
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp only [STm.chkLog]
    split_ifs <;> simp_all [check, STm.chkLog, STm.keyIdx]

open Classical in
/-- The points revealed by a history of Hash Lock are those of the tag sessions: a pair whose
second component is a tag nonce. -/
theorem mem_histSt (d : HQuery (hFun k m V R H) HSym.key) :
    ∀ pre : SqHist (hFun k m V R H) (hlActs k m),
      d ∈ ((hl H κ).histSt HSym.key ν pre).1 →
      ∃ (ij : Fin k × Fin m) (u : SqMsg (hFun k m V R H)),
        d = (κ ij, .pair u (.name HSym.tnonce (ν HSym.tnonce ij))) := by
  intro pre
  induction pre with
  | nil => simp [SqProto.histSt]
  | cons y pre ih =>
    intro hd
    rcases EUFCheck.Rec.mem_foldLog _ _ hd with h | h
    · exact ih h
    · obtain ⟨act, ix, inp, ex, out⟩ := y
      cases act with
      | tag =>
        cases ex
        · simp [SqProto.entLog, hl, STm.chkLog] at h
        · refine ⟨ix, inp, ?_⟩
          simpa [SqProto.entLog, hl, STm.chkLog, STm.keyIdx, STm.eval] using h
      | rout =>
        exfalso
        cases ex <;> simp [SqProto.entLog, hl, STm.chkLog] at h
      | accept =>
        exfalso
        simp only [SqProto.entLog, hl, proto_cond_accept, proto_out_accept, List.mem_append] at h
        rcases h with h | h
        · exact not_inl_anyOf H κ ν ix inp d _ h
        · split_ifs at h <;> simp [STm.chkLog] at h
      | reject =>
        exfalso
        simp only [SqProto.entLog, hl, proto_cond_reject, proto_out_reject, List.mem_append] at h
        rcases h with h | h
        · simp only [STm.chkLog, List.mem_append] at h
          rcases h with h | h
          · exact not_inl_anyOf H κ ν ix inp d _ h
          · split_ifs at h <;> simp at h
        · split_ifs at h <;> simp [STm.chkLog] at h

open Classical in
/-- The reader's test holds, at points revealed only by tag sessions and without a successful
check at an unrevealed point, exactly when the name-only test holds. -/
theorem any_check_eq_any_match (inp : SqMsg (hFun k m V R H))
    (r : List (HQuery (hFun k m V R H) HSym.key))
    (hr : ∀ d ∈ r, ∃ (ij : Fin k × Fin m) (u : SqMsg (hFun k m V R H)),
      d = (κ ij, .pair u (.name HSym.tnonce (ν HSym.tnonce ij))))
    (hfl : (EUFCheck.Rec.foldLog ((STm.anyOf (pts k m) (check H κ j)).chkLog HSym.key ν inp Empty.elim)
      (r, false)).2 = false) :
    ((pts k m).any fun a => ((check H κ j a).eval ν inp Empty.elim).isTrue) =
      (pts k m).any fun a => ((matchT H κ j a).eval ν inp Empty.elim).isTrue := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hany
    obtain ⟨a, -, hb, hmem⟩ := flag_anyOf H κ ν j inp _ r hany hfl
    obtain ⟨ij, u, hij⟩ := hr _ hmem
    simp only [Prod.mk.injEq, Msg.pair.injEq] at hij
    obtain ⟨h1, -, h2⟩ := hij
    rw [List.any_eq_true]
    refine ⟨ij, List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩
    simp only [check, STm.eval, Msg.isTrue, decide_eq_true_eq, nameValOf_name] at hb
    rw [h2] at hb
    simp [matchT, STm.eval, Msg.isTrue, h2, ← h1, hb]
  · intro hany
    rw [List.any_eq_true] at hany ⊢
    obtain ⟨il, hil, hm⟩ := hany
    refine ⟨il, hil, ?_⟩
    by_cases hf : inp.fst = .name HSym.tnonce (ν HSym.tnonce il)
    · simp [matchT, STm.eval, Msg.isTrue, hf] at hm
      simp [check, STm.eval, Msg.isTrue, hf, hm]
    · simp [matchT, STm.eval, Msg.isTrue, hf] at hm

open Classical in
/-- **The formula of `euf` gives the agreement of the reader's tests (`wa_R1_R2`).** At an
executed instance of Hash Lock where `eufFml` holds, the condition of Hash Lock and that of the
rewritten protocol have the same truth value. -/
theorem condAgree_of_eufFml (pre : SqHist (hFun k m V R H) (hlActs k m))
    (x : Entry (hlActs k m) (SqMsg (hFun k m V R H)))
    (hx : (hl H κ).eufFml HSym.key ν pre x = true) :
    condAgree (hl H κ) (hlRw H κ) ν x = true := by
  obtain ⟨act, ix, inp, ex, out⟩ := x
  have hr := fun d hd => mem_histSt H κ ν d pre hd
  cases act with
  | tag => simp [condAgree, SqProto.condVal, hl, hlRw]
  | rout => simp [condAgree, SqProto.condVal, hl, hlRw]
  | accept =>
    have hfl : (EUFCheck.Rec.foldLog
        ((STm.anyOf (pts k m) (check H κ ix)).chkLog HSym.key ν inp Empty.elim)
        (((hl H κ).histSt HSym.key ν pre).1, false)).2 = false := by
      cases ex <;> simpa [SqProto.eufFml, SqProto.entLog, hl, STm.chkLog] using hx
    have key := any_check_eq_any_match H κ ν ix inp _ hr hfl
    simp only [condAgree, SqProto.condVal, hl, hlRw, proto_cond_accept]
    rw [STm.isTrue_eval_anyOf, STm.isTrue_eval_anyOf, key, beq_self_eq_true]
  | reject =>
    have hfl : (EUFCheck.Rec.foldLog
        ((STm.anyOf (pts k m) (check H κ ix)).chkLog HSym.key ν inp Empty.elim)
        (((hl H κ).histSt HSym.key ν pre).1, false)).2 = false := by
      cases ex <;> simpa [SqProto.eufFml, SqProto.entLog, hl, STm.chkLog] using hx
    have key := any_check_eq_any_match H κ ν ix inp _ hr hfl
    simp only [condAgree, SqProto.condVal, hl, hlRw, proto_cond_reject, STm.eval]
    rw [STm.isTrue_eval_anyOf, STm.isTrue_eval_anyOf, key, beq_self_eq_true]

end Euf

variable [Fintype R] [Nonempty R]

open Classical in
/-- **The reader's test of Hash Lock rewritten (`rewrite /cond wa_R1_R2`).** Each side of Hash
Lock is equivalent to its rewritten form with bound the PRF advantage of the check adversary of
`euf` plus `t · k · m / |R|`. -/
theorem hl_equiv_rw (κ : Fin k × Fin m → KIdx k m) :
    Indist (hl H κ).sys (hlRw H κ).sys fun _ Z =>
      PRF_q_Advantage (G H) (EUFCheck.prfAdv Msg.dat ((hl H κ).eufAdv HSym.key Msg.dat Z)) +
        ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ :=
  SqProto.indist_rewrite_cond (P := hl H κ) (Q := hlRw H κ)
    (fun _ a _ _ => by cases a <;> rfl) rfl
    (SqHoldsH.mono (fun ν pre x hx => condAgree_of_eufFml H κ ν pre x hx)
      (euf_rule_prf (hl H κ) HSym.key () (hl_keyPos H κ) Msg.dat (fun _ _ h => Msg.dat.inj h)
        (G H) (fun _ _ _ => by simp [nameValOf, G]) (k * m) (hl_chkCount H κ)))

end CatCrypt.Crypto.SquirrelLogic.Examples.HashLock

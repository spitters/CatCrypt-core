/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Squirrel.PRFNames

/-!
# Unlinkability of BasicHash in Squirrel's logic

The protocol of basic-hash.sp with both sides of its `diff`. The tag session `T(i, j)` outputs
`⟨n[i, j], h(n[i, j], key)⟩` and the reader session `j` accepts when its input `x` passes
`exists (i, l), snd(x) = h(fst(x), key)`, where the key of `(i, j)` is `key(i)` on the real
side and `key'(i, j)` on the ideal side. Both kinds of keys are names of one symbol, indexed by
`Fin k ⊕ (Fin k × Fin m)`.

The proof is Squirrel's, as a composition of rule instances by `Realizes.trans` and
`UCCoupling.realizes_symm`. On each side:

1. `SqProto.indist_rewrite_cond` replaces the reader's test by the name-only test
   `exists (i, l), fst(x) = n[i, l] ∧ snd(x) = h(n[i, l], key)`. The two tests agree at every
   executed instance where the formula of `euf` holds (`condAgree_of_eufFml`), which
   `euf_rule_prf` bounds by a PRF advantage plus `t · k · m / |R|`.
2. `prf_names` replaces every hash `h(n[i, l], key)` by a fresh name, with the PRF advantage of
   `prfRed` plus the collision term of the hash points.
3. Both sides reach the same protocol `bhFresh` (`bhRw_toFresh`): the fresh name of the hash
   point of `(i, j)` has the index `inl (i, j)` on both sides.

## Main results

* `bh`, `bhRw`, `bhFresh` — BasicHash with a key map, its rewritten form and the protocol with
  fresh names; `bhReal` and `bhIdeal` are `bh` at `key(i)` and at `key'(i, j)`.
* `condAgree_of_eufFml` — the formula of `euf` gives the agreement of the two reader tests.
* `bh_equiv_fresh` — each side is equivalent to `bhFresh`, with the bound of `euf` and of
  `prf_names`.
* `basicHash_unlinkable` — the real and the ideal side are equivalent with bound the PRF
  advantages of four explicit reductions plus `2 · t · k · m / |R| + k · m · (m - 1) / |V|`.
* `basicHash_unlinkable_adaptive`, `basicHash_unlinkable_unit`,
  `basicHash_unlinkable_constHash` — the statement against an environment that chooses the
  identity of a tag after seeing an output, with a one-point range of the hash, where the PRF
  advantages are `0`, and at the keyed hash `H v x = v`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.BasicHash

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

/-! ## Names and function symbols -/

/-- Name symbols: the keys, the nonces and the fresh names. -/
inductive USym
  | key
  | nonce
  | fresh
  deriving DecidableEq

/-- The three name symbols. -/
instance USym.fintype : Fintype USym :=
  ⟨{.key, .nonce, .fresh}, fun x => by cases x <;> simp⟩

/-- Key indices: `inl i` is `key(i)`, `inr (i, j)` is `key'(i, j)`. -/
abbrev KIdx (k m : ℕ) := Fin k ⊕ (Fin k × Fin m)

/-- Index types: keys, nonces `n[i, j]`, and fresh names, `inl (i, j)` for the hash of the
session `(i, j)` and `inr p` for every other hash point `p`. -/
abbrev uIdx (k m : ℕ) : USym → Type
  | .key => KIdx k m
  | .nonce => Fin k × Fin m
  | .fresh => (Fin k × Fin m) ⊕ (KIdx k m × (Fin k × Fin m))

/-- Value types: keys and nonces in `V`, fresh names in the range `R` of the hash. -/
abbrev uVal (V R : Type) : USym → Type
  | .fresh => R
  | _ => V

/-- The index types are finite. -/
instance uIdx.fintype (k m : ℕ) (s : USym) : Fintype (uIdx k m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance uIdx.decEq (k m : ℕ) (s : USym) : DecidableEq (uIdx k m s) := by
  cases s <;> infer_instance

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]

/-- The value types are finite. -/
instance uVal.fintype (s : USym) : Fintype (uVal V R s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance uVal.nonempty (s : USym) : Nonempty (uVal V R s) := by
  cases s <;> infer_instance

variable (k m V R) in
/-- The names with `k` identities, `m` sessions, keys and nonces in `V`, fresh names in `R`. -/
noncomputable abbrev uNames : NameSig where
  Sym := USym
  Idx := uIdx k m
  Val := uVal V R

variable (k m V R) in
/-- The function signature with the keyed function `H`: data in `R`, the function symbol that
puts a fresh name `r` into the message `r` as data, and one hash with `h(x, key[v]) = H v x`. -/
noncomputable abbrev uFun (H : V → Msg (uNames k m V R) R → R) : FunSig (uNames k m V R) where
  D := R
  Fn := Unit
  Hs := Unit
  fn _ x := match nameValOf (N := uNames k m V R) USym.fresh x with
    | some v => .dat v
    | none => .empty
  hash _ x key := match nameValOf (N := uNames k m V R) USym.key key with
    | some v => .dat (H v x)
    | none => .empty

/-! ## The protocols -/

section Protocols

variable (H : V → Msg (uNames k m V R) R → R)

/-- Terms of the protocols over `H`. -/
abbrev UTm := STm (uNames k m V R) (uFun k m V R H) Empty

/-- The hash `h(n[i, j], key[κ (i, j)])`. -/
def hashAt (κ : Fin k × Fin m → KIdx k m) (ij : Fin k × Fin m) : UTm H :=
  .hash () (.name USym.nonce ij) (.name USym.key (κ ij))

/-- The reader's test against the key of `(i, l)`: `snd(x) = h(fst(x), key[κ (i, l)])`. -/
def check (κ : Fin k × Fin m → KIdx k m) (il : Fin k × Fin m) : UTm H :=
  .eq (.snd .input) (.hash () (.fst .input) (.name USym.key (κ il)))

/-- The name-only test of `(i, l)` with the expected second component `t`:
`fst(x) = n[i, l] ∧ snd(x) = t`. -/
def matchT (t : UTm H) (il : Fin k × Fin m) : UTm H :=
  .ite (.eq (.fst .input) (.name USym.nonce il)) (.eq (.snd .input) t) (.bool false)

/-- The fresh name of the session `(i, j)`, as a message. -/
def freshAt (ij : Fin k × Fin m) : UTm H :=
  .fn () (.name USym.fresh (.inl ij))

variable (k m) in
/-- The pairs `(i, l)` the reader ranges over. -/
abbrev pts : List (Fin k × Fin m) := List.finRange k ×ˢ List.finRange m

/-- A protocol of the BasicHash shape, the protocol of the flow `bhFlow`: the tag `T(i, j)`
outputs `⟨n[i, j], tagT (i, j)⟩`, the reader session `j` accepts with `ok = true` when some
`test (i, l)` holds and rejects with `ko = false` otherwise. -/
noncomputable def proto (tagT test : Fin k × Fin m → UTm H) :
    SqProto (uNames k m V R) (uFun k m V R H) (bhActs k m) :=
  (bhFlow (fun ij => .pair (.name USym.nonce ij) (tagT ij)) test).toSq

/-- **BasicHash with the key map `κ`**: the tag `T(i, j)` hashes under `key[κ (i, j)]`, the
reader tests against every `key[κ (i, l)]`. -/
noncomputable def bh (κ : Fin k × Fin m → KIdx k m) :
    SqProto (uNames k m V R) (uFun k m V R H) (bhActs k m) :=
  proto H (hashAt H κ) (check H κ)

/-- BasicHash with the reader's test rewritten to the name-only test. -/
noncomputable def bhRw (κ : Fin k × Fin m → KIdx k m) :
    SqProto (uNames k m V R) (uFun k m V R H) (bhActs k m) :=
  proto H (hashAt H κ) fun il => matchT H (hashAt H κ il) il

/-- BasicHash with fresh names: the tag `T(i, j)` outputs `⟨n[i, j], r[i, j]⟩`, the reader
accepts `x` when `fst(x) = n[i, l] ∧ snd(x) = r[i, l]` for some `(i, l)`. -/
noncomputable def bhFresh : SqProto (uNames k m V R) (uFun k m V R H) (bhActs k m) :=
  proto H (freshAt H) fun il => matchT H (freshAt H il) il

/-- The key map of the real side: the session `(i, j)` uses `key(i)`. -/
def realKey : Fin k × Fin m → KIdx k m := fun ij => .inl ij.1

/-- The key map of the ideal side: the session `(i, j)` uses `key'(i, j)`. -/
def idealKey : Fin k × Fin m → KIdx k m := .inr

/-- The real side of basic-hash.sp: one key per identity. -/
noncomputable abbrev bhReal := bh H realKey

/-- The ideal side of basic-hash.sp: one key per session. -/
noncomputable abbrev bhIdeal := bh H idealKey

/-- The keyed function of the hash: `G s (x, msg) = H (s x) msg`. -/
def G : (KIdx k m → V) → HQuery (uFun k m V R H) USym.key → R := fun s q => H (s q.1) q.2

end Protocols

/-! ## The hash points and their fresh names -/

/-- The index of the fresh name of the hash point `(x, (i, j))`: `inl (i, j)` when `x` is the key
of `(i, j)` under `κ`, the point itself otherwise. -/
def rho (κ : Fin k × Fin m → KIdx k m) (p : KIdx k m × (Fin k × Fin m)) :
    (Fin k × Fin m) ⊕ (KIdx k m × (Fin k × Fin m)) :=
  if p.1 = κ p.2 then .inl p.2 else .inr p

/-- The index map of the fresh names is injective. -/
theorem rho_injective (κ : Fin k × Fin m → KIdx k m) : Function.Injective (rho κ) := by
  intro p q h
  simp only [rho] at h
  split_ifs at h <;> grind

variable (H : V → Msg (uNames k m V R) R → R)

/-- The hash points of BasicHash with the key map `κ`: `(κ (i, j), (i, j))`. -/
noncomputable abbrev spot (κ : Fin k × Fin m → KIdx k m) :
    NameSpot (uNames k m V R) (uFun k m V R H) where
  k := USym.key
  n := USym.nonce
  r := USym.fresh
  h₀ := ()
  femb := ()
  ρ := rho κ
  S := Finset.univ.image fun ij => (κ ij, ij)

/-- Replacing hashes by fresh names commutes with finite disjunctions. -/
theorem toFresh_anyOf {N : NameSig} {F : FunSig N} {W α : Type} (d : NameSpot N F)
    (L : List α) (c : α → STm N F W) :
    (STm.anyOf L c).toFresh d = STm.anyOf L fun a => (c a).toFresh d := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp [STm.toFresh, ih]

/-- A finite disjunction of terms with their keys at name points has its keys at name
points. -/
theorem namePos_anyOf {N : NameSig} {F : FunSig N} [DecidableEq F.Hs] {W α : Type}
    (d : NameSpot N F) (L : List α) (c : α → STm N F W)
    (hc : ∀ a ∈ L, (c a).NamePos d = true) : (STm.anyOf L c).NamePos d = true := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp only [STm.NamePos, Bool.and_eq_true]
    grind

/-- The hash of the session `(i, j)` becomes the fresh name `r[i, j]`. -/
theorem toFresh_hashAt (κ : Fin k × Fin m → KIdx k m) (ij : Fin k × Fin m) :
    (hashAt H κ ij).toFresh (spot H κ) = freshAt H ij := by
  simp [hashAt, freshAt, STm.toFresh, STm.keyIdx, rho]

/-- The rewritten protocol with fresh names is `bhFresh`, whatever the key map. -/
theorem bhRw_toFresh (κ : Fin k × Fin m → KIdx k m) :
    (bhRw H κ).toFresh (spot H κ) = bhFresh H := by
  rw [show bhFresh H = ⟨(bhFresh H).cond, (bhFresh H).out, (bhFresh H).dep⟩ from rfl]
  simp only [SqProto.toFresh, SqProto.mk.injEq]
  refine ⟨?_, ?_, rfl⟩ <;> funext a i <;> cases a <;>
    simp [bhRw, bhFresh, proto, STm.toFresh, toFresh_anyOf, matchT, toFresh_hashAt]

/-- The keys of the rewritten protocol occur only at its hash points. -/
theorem bhRw_namePos (κ : Fin k × Fin m → KIdx k m) : (bhRw H κ).NamePos (spot H κ) := by
  have ht : ∀ ij, (hashAt H κ ij).NamePos (spot H κ) = true := fun ij => by
    simp [hashAt, STm.NamePos, STm.keyIdx]
  have hm : ∀ il, (matchT H (hashAt H κ il) il).NamePos (spot H κ) = true := fun il => by
    simp [matchT, STm.NamePos, ht il]
  intro a i
  cases a
  · simp [bhRw, proto, STm.NamePos, ht]
  · refine ⟨?_, rfl⟩
    simp only [bhRw, proto, bhFlow_cond_accept]
    exact namePos_anyOf _ _ _ fun il _ => hm il
  · exact ⟨by simp [bhRw, proto, STm.NamePos, namePos_anyOf _ _ _ fun il _ => hm il], rfl⟩

/-- The keys of BasicHash occur only in key position of its hash. -/
theorem bh_keyPos (κ : Fin k × Fin m → KIdx k m) : (bh H κ).KeyPos USym.key () := by
  have hc : (STm.anyOf (pts k m) (check H κ)).KeyPos USym.key () = true :=
    STm.keyPos_anyOf _ _ _ _ fun _ _ => by simp [STm.KeyPos, check, STm.keyIdx]
  intro a i
  cases a
  · simp [bh, proto, hashAt, STm.KeyPos, STm.keyIdx]
  · refine ⟨?_, rfl⟩
    simp only [bh, proto, bhFlow_cond_accept]
    exact hc
  · exact ⟨by simp [bh, proto, STm.KeyPos, hc], rfl⟩

/-- Each action of BasicHash has at most `k * m` check sites. -/
theorem bh_chkCount (κ : Fin k × Fin m → KIdx k m) (a : BHAct) (i : bhIx k m a) :
    ((bh H κ).cond a i).chkCount USym.key + ((bh H κ).out a i).chkCount USym.key ≤ k * m := by
  cases a <;> simp [bh, proto, hashAt, check, STm.chkCount, STm.chkCount_anyOf, STm.keyIdx,
    List.length_product]

/-- The real side has `k · m · (m - 1)` ordered pairs of hash points with the same key and
different nonces. -/
theorem collCard_real : (spot H realKey).collCard = k * (m * m - m) := by
  let φ : Fin k × (Fin m × Fin m) →
      (KIdx k m × (Fin k × Fin m)) × (KIdx k m × (Fin k × Fin m)) :=
    fun x => ((.inl x.1, (x.1, x.2.1)), (.inl x.1, (x.1, x.2.2)))
  have hφ : Function.Injective φ := by
    intro x y h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h
    grind
  have hP : (spot H realKey).collPairs =
      (Finset.univ ×ˢ (Finset.univ : Finset (Fin m)).offDiag).image φ := by
    ext ⟨⟨x, i, j⟩, ⟨x', i', j'⟩⟩
    simp [NameSpot.collPairs, realKey, φ]
    grind
  rw [NameSpot.collCard, hP]
  exact (Finset.card_image_of_injective _ hφ).trans (by simp [Finset.offDiag_card])

/-- The ideal side has no two hash points with the same key. -/
theorem collCard_ideal : (spot H idealKey).collCard = 0 := by
  simp only [NameSpot.collCard, Finset.card_eq_zero]
  ext ⟨⟨x, ij⟩, ⟨x', ij'⟩⟩
  simp [NameSpot.collPairs, idealKey]
  grind

/-! ## The reader's test by `euf` -/

section Euf

variable (κ : Fin k × Fin m → KIdx k m) (ν : NameVal (uNames k m V R))

open Classical in
/-- The events of the reader's test of `(i, l)`: one check at `(κ (i, l), fst(x))`. -/
theorem chkLog_check (inp : SqMsg (uFun k m V R H)) (a : Fin k × Fin m) :
    (check H κ a).chkLog USym.key ν inp Empty.elim =
      [.inr ((κ a, inp.fst), decide ((uFun k m V R H).hash () inp.fst
        (.name USym.key (ν USym.key (κ a))) = inp.snd))] := by
  simp only [check, STm.chkLog, STm.keyIdx, STm.eval, List.nil_append, dite_true]
  congr

open Classical in
/-- The events of the reader's tests are checks until the first that succeeds, which is at a
point revealed before. -/
theorem flag_anyOf (inp : SqMsg (uFun k m V R H)) :
    ∀ (L : List (Fin k × Fin m)) (r : List (HQuery (uFun k m V R H) USym.key)),
      (L.any fun a => ((check H κ a).eval ν inp Empty.elim).isTrue) →
      (EUFCheck.Rec.foldLog ((STm.anyOf L (check H κ)).chkLog USym.key ν inp Empty.elim)
        (r, false)).2 = false →
      ∃ a ∈ L, ((check H κ a).eval ν inp Empty.elim).isTrue ∧ (κ a, inp.fst) ∈ r := by
  intro L
  induction L with
  | nil => intro r h; simp at h
  | cons a L ih =>
    intro r hany hfl
    have hc := chkLog_check H κ ν inp a
    simp only [STm.anyOf, List.foldr_cons] at hfl ⊢
    by_cases hb : ((check H κ a).eval ν inp Empty.elim).isTrue
    · refine ⟨a, List.mem_cons_self, hb, ?_⟩
      simp only [STm.chkLog, hc, hb, ite_true, List.append_nil, EUFCheck.Rec.foldLog,
        List.foldl_cons, List.foldl_nil, EUFCheck.Rec.apply, EUFCheck.Rec.check] at hfl
      simp only [check, STm.eval, Msg.isTrue, nameValOf_name, decide_eq_true_eq] at hb
      by_contra hn
      exact absurd hb.symm (by simpa [hn] using hfl)
    · have hb' : decide ((uFun k m V R H).hash () inp.fst
          (.name USym.key (ν USym.key (κ a))) = inp.snd) = false := by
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
theorem not_inl_anyOf (inp : SqMsg (uFun k m V R H)) (d : HQuery (uFun k m V R H) USym.key) :
    ∀ L : List (Fin k × Fin m),
      Sum.inl d ∉ (STm.anyOf L (check H κ)).chkLog USym.key ν inp Empty.elim := by
  intro L
  induction L with
  | nil => simp [STm.anyOf, STm.chkLog]
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp only [STm.chkLog]
    split_ifs <;> simp_all [check, STm.chkLog, STm.keyIdx]

open Classical in
/-- The points revealed by a history of BasicHash are those of the tag sessions. -/
theorem mem_histSt (d : HQuery (uFun k m V R H) USym.key) :
    ∀ pre : SqHist (uFun k m V R H) (bhActs k m),
      d ∈ ((bh H κ).histSt USym.key ν pre).1 →
      ∃ ij : Fin k × Fin m, d = (κ ij, .name USym.nonce (ν USym.nonce ij)) := by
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
        · simp [SqProto.entLog, bh, proto, STm.chkLog] at h
        · refine ⟨ix, ?_⟩
          simpa [SqProto.entLog, bh, proto, hashAt, STm.chkLog, STm.keyIdx, STm.eval] using h
      | accept =>
        exfalso
        simp only [SqProto.entLog, bh, proto, bhFlow_cond_accept, bhFlow_out_accept,
          List.mem_append] at h
        rcases h with h | h
        · exact not_inl_anyOf H κ ν inp d _ h
        · split_ifs at h <;> simp [STm.chkLog] at h
      | reject =>
        exfalso
        simp only [SqProto.entLog, bh, proto, bhFlow_cond_reject, bhFlow_out_reject,
          List.mem_append] at h
        rcases h with h | h
        · simp only [STm.chkLog, List.mem_append] at h
          rcases h with h | h
          · exact not_inl_anyOf H κ ν inp d _ h
          · split_ifs at h <;> simp at h
        · split_ifs at h <;> simp [STm.chkLog] at h

open Classical in
/-- The reader's test holds, at a point revealed only by tag sessions and without a successful
check at an unrevealed point, exactly when the name-only test holds. -/
theorem any_check_eq_any_match (inp : SqMsg (uFun k m V R H))
    (r : List (HQuery (uFun k m V R H) USym.key))
    (hr : ∀ d ∈ r, ∃ ij : Fin k × Fin m, d = (κ ij, .name USym.nonce (ν USym.nonce ij)))
    (hfl : (EUFCheck.Rec.foldLog ((STm.anyOf (pts k m) (check H κ)).chkLog USym.key ν inp Empty.elim)
      (r, false)).2 = false) :
    ((pts k m).any fun a => ((check H κ a).eval ν inp Empty.elim).isTrue) =
      (pts k m).any fun a => ((matchT H (hashAt H κ a) a).eval ν inp Empty.elim).isTrue := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hany
    obtain ⟨a, -, hb, hmem⟩ := flag_anyOf H κ ν inp _ r hany hfl
    obtain ⟨ij, hij⟩ := hr _ hmem
    simp only [Prod.mk.injEq] at hij
    obtain ⟨h1, h2⟩ := hij
    rw [List.any_eq_true]
    refine ⟨ij, List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩, ?_⟩
    simp only [check, STm.eval, Msg.isTrue, decide_eq_true_eq, nameValOf_name] at hb
    rw [h2] at hb
    simp [matchT, hashAt, STm.eval, Msg.isTrue, h2, ← h1, hb]
  · intro hany
    rw [List.any_eq_true] at hany ⊢
    obtain ⟨il, hil, hm⟩ := hany
    refine ⟨il, hil, ?_⟩
    by_cases hf : inp.fst = .name USym.nonce (ν USym.nonce il)
    · simp [matchT, hashAt, STm.eval, Msg.isTrue, hf] at hm
      simp [check, STm.eval, Msg.isTrue, hf, hm]
    · simp [matchT, STm.eval, Msg.isTrue, hf] at hm

open Classical in
/-- **The formula of `euf` gives the agreement of the reader's tests.** At an executed instance
of BasicHash where `eufFml` holds, the condition of BasicHash and that of the rewritten
protocol have the same truth value. -/
theorem condAgree_of_eufFml (pre : SqHist (uFun k m V R H) (bhActs k m))
    (x : Entry (bhActs k m) (SqMsg (uFun k m V R H)))
    (hx : (bh H κ).eufFml USym.key ν pre x = true) :
    condAgree (bh H κ) (bhRw H κ) ν x = true := by
  obtain ⟨act, ix, inp, ex, out⟩ := x
  have hr := fun d hd => mem_histSt H κ ν d pre hd
  cases act with
  | tag => simp [condAgree, SqProto.condVal, bh, bhRw, proto]
  | accept =>
    have hfl : (EUFCheck.Rec.foldLog ((STm.anyOf (pts k m) (check H κ)).chkLog USym.key ν inp Empty.elim)
        (((bh H κ).histSt USym.key ν pre).1, false)).2 = false := by
      cases ex <;> simpa [SqProto.eufFml, SqProto.entLog, bh, proto, STm.chkLog] using hx
    have key := any_check_eq_any_match H κ ν inp _ hr hfl
    simp only [condAgree, SqProto.condVal, bh, bhRw, proto, bhFlow_cond_accept]
    rw [STm.isTrue_eval_anyOf, STm.isTrue_eval_anyOf, key, beq_self_eq_true]
  | reject =>
    have hfl : (EUFCheck.Rec.foldLog ((STm.anyOf (pts k m) (check H κ)).chkLog USym.key ν inp Empty.elim)
        (((bh H κ).histSt USym.key ν pre).1, false)).2 = false := by
      cases ex <;> simpa [SqProto.eufFml, SqProto.entLog, bh, proto, STm.chkLog] using hx
    have key := any_check_eq_any_match H κ ν inp _ hr hfl
    simp only [condAgree, SqProto.condVal, bh, bhRw, proto, bhFlow_cond_reject, STm.eval]
    rw [STm.isTrue_eval_anyOf, STm.isTrue_eval_anyOf, key, beq_self_eq_true]

end Euf

/-! ## Each side and the composition -/

open Classical in
/-- **Each side of BasicHash is equivalent to the protocol with fresh names.** The bound is that
of `euf` (the PRF advantage of `EUFCheck.prfAdv` plus `t · k · m / |R|`) and that of
`prf_names` (the PRF advantage of `prfRed` plus the collision term of the hash points). -/
theorem bh_equiv_fresh (κ : Fin k × Fin m → KIdx k m) :
    Indist (bh H κ).sys (bhFresh H).sys fun _ Z =>
      (PRF_q_Advantage (G H) (EUFCheck.prfAdv Msg.dat ((bh H κ).eufAdv USym.key Msg.dat Z)) +
        ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) +
      (PRF_q_Advantage (G H) (prfRed (bhRw H κ) USym.key Msg.dat Z) +
        ((spot H κ).collCard : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹) := by
  have h1 := SqProto.indist_rewrite_cond (P := bh H κ) (Q := bhRw H κ)
    (fun _ a _ _ => by cases a <;> rfl) rfl
    (SqHoldsH.mono (fun ν pre x hx => condAgree_of_eufFml H κ ν pre x hx)
      (euf_rule_prf (bh H κ) USym.key () (bh_keyPos H κ) Msg.dat (fun _ _ h => Msg.dat.inj h)
        (G H) (fun _ _ _ => by simp [nameValOf, G]) (k * m) (bh_chkCount H κ)))
  have h2 := prf_names (bhRw H κ) (spot H κ) (bhRw_namePos H κ)
    (by decide : USym.nonce ≠ USym.key) (by decide : USym.fresh ≠ USym.nonce)
    Msg.dat (fun v => by simp [nameValOf]) (rho_injective κ) (G H)
    (fun _ _ _ => by simp [nameValOf, G])
  rw [bhRw_toFresh] at h2
  exact h1.trans h2

open Classical in
/-- **Unlinkability of BasicHash.** The real side of basic-hash.sp, with one key per identity,
and the ideal side, with one key per session, are equivalent with bound, at the environment `Z`
of `t` activations, the PRF advantages of `H` against four explicit reductions (the check
adversary of `euf` and `prfRed` on each side) plus `2 · t · k · m / |R|`, the guessing term of
the reader's tests, plus `k · m · (m - 1) / |V|`, the nonce collisions of one identity. -/
theorem basicHash_unlinkable :
    Indist (bhReal H).sys (bhIdeal H).sys fun _ Z =>
      PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((bhReal H).eufAdv USym.key Msg.dat Z)) +
        PRF_q_Advantage (G H) (prfRed (bhRw H realKey) USym.key Msg.dat Z) +
        PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((bhIdeal H).eufAdv USym.key Msg.dat Z)) +
        PRF_q_Advantage (G H) (prfRed (bhRw H idealKey) USym.key Msg.dat Z) +
        2 * (((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have h := (bh_equiv_fresh H realKey).trans
    (UCCoupling.realizes_symm (bh_equiv_fresh H idealKey))
  intro ζ Z
  refine (h ζ Z).trans (le_of_eq ?_)
  rw [collCard_real, collCard_ideal]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  ring

/-! ## Tests -/

open Classical in
/-- An environment with two identities that chooses the identity of its second tag session after
seeing the output of the first: identity `0` first, then identity `1` when the first output is
not empty. -/
noncomputable def adaptiveEnv (H : V → Msg (uNames 2 2 V R) R → R) :
    Env (Strat (SqMsg (uFun 2 2 V R H)) (SqEv (uFun 2 2 V R H) (bhActs 2 2))
      (SqOut (uFun 2 2 V R H))) (SqMsg (uFun 2 2 V R H)) where
  input :=
    { rounds := 2
      init := .empty
      next z := SPComp.pure (z, ⟨BHAct.tag, (if z = .empty then 0 else 1, 0), .empty⟩)
      obs _ o := SPComp.pure o.2
      next_noFail _ := SPComp.pure_noFail _
      obs_noFail _ _ := SPComp.pure_noFail _ }
  heap := Heap.empty
  dist z := SPComp.pure (decide (z = .empty))

open Classical in
/-- **Adaptive identities (risk 1).** Against the environment that chooses the identity of a tag
after seeing an earlier output, the bound is the sum of the four PRF advantages, each with
coefficient `1`, plus the guessing and collision terms: no factor for guessing an identity. -/
theorem basicHash_unlinkable_adaptive (H : V → Msg (uNames 2 2 V R) R → R) :
    Env.gap (view (bhReal H).sys) (view (bhIdeal H).sys) (adaptiveEnv H) ≤
      PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((bhReal H).eufAdv USym.key Msg.dat (adaptiveEnv H))) +
        PRF_q_Advantage (G H) (prfRed (bhRw H realKey) USym.key Msg.dat (adaptiveEnv H)) +
        PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((bhIdeal H).eufAdv USym.key Msg.dat (adaptiveEnv H))) +
        PRF_q_Advantage (G H) (prfRed (bhRw H idealKey) USym.key Msg.dat (adaptiveEnv H)) +
        2 * (((2 * (2 * 2) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) +
        ((2 * (2 * 2 - 2) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
  basicHash_unlinkable H _ (adaptiveEnv H)

open Classical in
/-- **Falsification gate, perfect family (risk 8).** With a one-point range of the hash, every
keyed function is a random function, the four PRF advantages are `0`, and the bound is the
guessing term `2 · t · k · m` over `|R| = 1` plus the collision term. -/
theorem basicHash_unlinkable_unit (H : V → Msg (uNames k m V Unit) Unit → Unit) :
    Indist (bhReal H).sys (bhIdeal H).sys fun _ Z =>
      2 * ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro ζ Z
  refine (basicHash_unlinkable H ζ Z).trans (le_of_eq ?_)
  simp [prfAdvantage_unit]

open Classical in
/-- **Falsification gate, a concrete keyed hash (risk 8).** BasicHash with one identity, two
sessions, Boolean names and the hash `H v x = v`, which ignores the message, so that the two
sessions of the real side output the same hash: the statement holds with the PRF advantages of
`G s (x, msg) = s x`, which a distinguisher tells from a random function with two queries at one
key, and with the collision term `2 / 2`. -/
theorem basicHash_unlinkable_constHash :
    Indist (bhReal (k := 1) (m := 2) (V := Bool) (R := Bool) fun v _ => v).sys
      (bhIdeal fun v _ => v).sys fun _ Z =>
      PRF_q_Advantage (G fun v _ => v)
          (EUFCheck.prfAdv Msg.dat
            ((bhReal (k := 1) (m := 2) (V := Bool) (R := Bool) fun v _ => v).eufAdv
              USym.key Msg.dat Z)) +
        PRF_q_Advantage (G fun v _ => v)
          (prfRed (bhRw (fun v _ => v) realKey) USym.key Msg.dat Z) +
        PRF_q_Advantage (G fun v _ => v)
          (EUFCheck.prfAdv Msg.dat ((bhIdeal fun v _ => v).eufAdv USym.key Msg.dat Z)) +
        PRF_q_Advantage (G fun v _ => v)
          (prfRed (bhRw (fun v _ => v) idealKey) USym.key Msg.dat Z) +
        2 * (((Z.input.rounds * (1 * 2) : ℕ) : ℝ≥0∞) * (Fintype.card Bool : ℝ≥0∞)⁻¹) +
        ((1 * (2 * 2 - 2) : ℕ) : ℝ≥0∞) * (Fintype.card Bool : ℝ≥0∞)⁻¹ :=
  basicHash_unlinkable _

end CatCrypt.Crypto.SquirrelLogic.Examples.BasicHash

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUFRealizes

/-!
# The `euf` rule at a MAC check against a revealed pair

A protocol `P` whose condition of the action `a₀` is the MAC check `g = h₀(u, k[ι i])` and whose
reveals at each key `k[j]` are of one message `mstar ν j` (one challenge per key) agrees, at every
instance where the formula `SqProto.eufFml` of the `euf` rule holds, with the protocol `Q` whose
condition of `a₀` compares the pair `⟨u, g⟩` with the revealed pair `⟨mstar, h₀(mstar, k[ι i])⟩`.
A check that succeeds under `eufFml` is at a revealed point, so its message is `mstar`; a check
of `Q` that succeeds is a check of `P` that succeeds. With `SqProto.indist_of_euf` this gives
`Indist P.sys Q.sys` with the bound of `euf_rule`.

## Main results

* `EUFCheck.Rec.mem_foldLog_of_check` — a successful check that leaves the flag unset is at a
  point revealed before it.
* `SqProto.mem_histSt` — a point revealed by a history is revealed by one of its entries.
* `SqProto.condVal_eq_of_eufFml_revealed` — agreement of the conditions where `eufFml` holds.
* `SqProto.indist_of_euf_revealed` — the equivalence of `P` and `Q` with the bound of
  `euf_rule`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.SecurityDefs
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- **A successful check under an unset flag is at a revealed point.** If the events
`L₁ ++ inr (d, true) :: L₂` leave the flag unset from the revealed points `r`, then `d` is in `r`
or revealed by `L₁`. -/
theorem EUFCheck.Rec.mem_foldLog_of_check {D : Type} [DecidableEq D] (d : D)
    (L₁ L₂ : List (D ⊕ (D × Bool))) (r : List D)
    (h : (EUFCheck.Rec.foldLog (L₁ ++ .inr (d, true) :: L₂) (r, false)).2 = false) :
    d ∈ r ∨ Sum.inl d ∈ L₁ := by
  rw [EUFCheck.Rec.foldLog_append] at h
  set s := EUFCheck.Rec.foldLog L₁ (r, false) with hs
  have hd : d ∈ s.1 := by
    have hsplit := EUFCheck.Rec.foldLog_split L₂ s.1
      (s.2 || (decide (d ∉ s.1) && true))
    simp only [EUFCheck.Rec.foldLog, List.foldl_cons, EUFCheck.Rec.apply,
      EUFCheck.Rec.check] at h hsplit
    rw [hsplit] at h
    by_contra hn
    simp [hn] at h
  exact EUFCheck.Rec.mem_foldLog L₁ (r, false) hd

namespace SqProto

open Classical in
/-- A point revealed by a history is revealed by the events of one of its entries. -/
theorem mem_histSt (P : SqProto N F A) (k : N.Sym) (ν : NameVal N) (d : HQuery F k) :
    ∀ pre : SqHist F A, d ∈ (P.histSt k ν pre).1 → ∃ y ∈ pre, Sum.inl d ∈ P.entLog k ν y := by
  intro pre
  induction pre with
  | nil => simp [histSt]
  | cons y pre ih =>
    intro hd
    rcases EUFCheck.Rec.mem_foldLog _ _ hd with h | h
    · obtain ⟨y', hy', h'⟩ := ih h
      exact ⟨y', List.mem_cons_of_mem _ hy', h'⟩
    · exact ⟨y, List.mem_cons_self, h⟩

open Classical in
/-- The events of the check `g = h₀(u, k[j])`: those of `g`, those of `u`, then the check at the
point `(j, u)`. -/
theorem chkLog_eq_hash_name (k : N.Sym) (ν : NameVal N) (inp : SqMsg F) (h₀ : F.Hs)
    (g u : STm N F Empty) (j : N.Idx k) :
    (STm.eq g (.hash h₀ u (.name k j))).chkLog k ν inp Empty.elim =
      g.chkLog k ν inp Empty.elim ++ u.chkLog k ν inp Empty.elim ++
        [.inr ((j, u.eval ν inp Empty.elim),
          decide (F.hash h₀ (u.eval ν inp Empty.elim) (.name k (ν k j)) =
            g.eval ν inp Empty.elim))] := by
  simp only [STm.chkLog, STm.keyIdx, STm.eval, dite_true]
  congr

open Classical in
/-- **Agreement at a MAC check against a revealed pair.** Let the condition of `a₀` in `P` be the
check `g i = h₀(u i, k[ι i])` and in `Q` the comparison of `⟨u i, g i⟩` with `⟨mT i, tT i⟩`,
whose values are the revealed message `mstar ν (ι i)` and its hash, let every reveal of `P` at a
key `k[j]` be of `mstar ν j`, and let the other conditions agree. At an instance whose appended
entry satisfies `eufFml`, the conditions of `P` and `Q` agree. -/
theorem condVal_eq_of_eufFml_revealed (P Q : SqProto N F A) (k : N.Sym) (h₀ : F.Hs)
    (a₀ : A.Act) (ι : A.Ix a₀ → N.Idx k) (g u mT tT : A.Ix a₀ → STm N F Empty)
    (mstar : NameVal N → N.Idx k → SqMsg F)
    (hcP : ∀ i, P.cond a₀ i = .eq (g i) (.hash h₀ (u i) (.name k (ι i))))
    (hcQ : ∀ i, Q.cond a₀ i = .eq (.pair (u i) (g i)) (.pair (mT i) (tT i)))
    (hm : ∀ ν inp i, (mT i).eval ν inp Empty.elim = mstar ν (ι i))
    (ht : ∀ ν inp i,
      (tT i).eval ν inp Empty.elim = F.hash h₀ (mstar ν (ι i)) (.name k (ν k (ι i))))
    (hcond : ∀ ν a i inp, a ≠ a₀ → P.condVal ν a i inp = Q.condVal ν a i inp)
    (hrev : ∀ ν (y : Entry A (SqMsg F)) (d : HQuery F k),
      Sum.inl d ∈ P.entLog k ν y → d.2 = mstar ν d.1)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (hφ : P.eufFml k ν h (P.stepEntry ν h e) = true) :
    P.condVal ν e.act e.ix e.inp = Q.condVal ν e.act e.ix e.inp := by
  obtain ⟨a, i, inp⟩ := e
  by_cases ha : a = a₀
  · subst ha
    set key : SqMsg F := .name k (ν k (ι i)) with hkey
    set ue := (u i).eval ν inp Empty.elim with hue
    set ge := (g i).eval ν inp Empty.elim with hge
    have hPv : P.condVal ν a i inp = decide (ge = F.hash h₀ ue key) := by
      simp only [condVal, hcP, STm.eval, Msg.isTrue, hue, hge, hkey]
      congr
    have hQv : Q.condVal ν a i inp = decide (ue = mstar ν (ι i) ∧
        ge = F.hash h₀ (mstar ν (ι i)) key) := by
      simp [condVal, hcQ, STm.eval, Msg.isTrue, hm, ht, hue, hge, hkey]
    simp only at hPv hQv ⊢
    rw [hPv, hQv]
    by_cases hb : ge = F.hash h₀ ue key
    · have hrv : ue = mstar ν (ι i) := by
        have hφ' := hφ
        simp only [eufFml, entLog, stepEntry, hcP, chkLog_eq_hash_name, Bool.not_eq_true',
          List.append_assoc, List.singleton_append] at hφ'
        rw [← hue, ← hge, ← hkey, decide_eq_true hb.symm, ← List.append_assoc] at hφ'
        rcases EUFCheck.Rec.mem_foldLog_of_check _ _ _ _ hφ' with hd | hd
        · obtain ⟨y, -, hy⟩ := mem_histSt P k ν _ h hd
          exact hrev ν y _ hy
        · refine hrev ν (P.stepEntry ν h ⟨a, i, inp⟩) (ι i, ue) ?_
          simp only [entLog, stepEntry, hcP, chkLog_eq_hash_name, List.mem_append]
          grind
      simp [hb, hrv]
    · have : ¬ (ue = mstar ν (ι i) ∧ ge = F.hash h₀ (mstar ν (ι i)) key) := by
        rintro ⟨h1, h2⟩
        exact hb (h1 ▸ h2)
      simp [hb, this]
  · exact hcond ν a i inp ha

open Classical in
/-- **The `euf` rule at a MAC check against a revealed pair.** Under the hypotheses of `euf_rule`
(`k` occurs in `P` only as the key of `h₀`, `h₀(m, k[κ i]) = enc (G κ (i, m))` for an injective
`enc`, at most `c` check sites per action), if the condition of `a₀` in `P` is the check
`g i = h₀(u i, k[ι i])` and in `Q` the comparison of `⟨u i, g i⟩` with `⟨mT i, tT i⟩`, of values
the revealed message `mstar ν (ι i)` and its hash, every reveal of `P` at a key `k[j]` is of
`mstar ν j`, the other conditions and all outputs agree and the dependencies are equal, then `P`
and `Q` are equivalent with bound `t * c` times the EUF-CMA advantage of `eufRed` against `G`,
`t` the number of activations of the environment. -/
theorem indist_of_euf_revealed [DecidableEq F.Hs] {R : Type} [Fintype R] [Nonempty R]
    [DecidableEq R] (P Q : SqProto N F A) (k : N.Sym) [Nonempty (N.Idx k)] (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (henc : Function.Injective enc)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) (hd : P.dep = Q.dep)
    (a₀ : A.Act) (ι : A.Ix a₀ → N.Idx k) (g u mT tT : A.Ix a₀ → STm N F Empty)
    (mstar : NameVal N → N.Idx k → SqMsg F)
    (hcP : ∀ i, P.cond a₀ i = .eq (g i) (.hash h₀ (u i) (.name k (ι i))))
    (hcQ : ∀ i, Q.cond a₀ i = .eq (.pair (u i) (g i)) (.pair (mT i) (tT i)))
    (hm : ∀ ν inp i, (mT i).eval ν inp Empty.elim = mstar ν (ι i))
    (ht : ∀ ν inp i,
      (tT i).eval ν inp Empty.elim = F.hash h₀ (mstar ν (ι i)) (.name k (ν k (ι i))))
    (hcond : ∀ ν a i inp, a ≠ a₀ → P.condVal ν a i inp = Q.condVal ν a i inp)
    (hout : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp)
    (hrev : ∀ ν (y : Entry A (SqMsg F)) (d : HQuery F k),
      Sum.inl d ∈ P.entLog k ν y → d.2 = mstar ν d.1) :
    Indist P.sys Q.sys fun _ Z =>
      ((Z.input.rounds * c : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC G) (eufRed P k enc Z (Z.input.rounds * c)) :=
  indist_of_euf P Q k h₀ hP enc henc G hG c hc hd fun ν h e _ _ hφ =>
    ⟨condVal_eq_of_eufFml_revealed P Q k h₀ a₀ ι g u mT tT mstar hcP hcQ hm ht hcond hrev ν h e hφ,
      hout ν e.act e.ix e.inp⟩

open Classical in
/-- Where the formula of `euf` holds at the appended entry and every reveal at a key `k[j]` is of
`mstar ν j`, every successful check of the condition is at the revealed message. -/
theorem chk_revealed_of_eufFml (P : SqProto N F A) (k : N.Sym)
    (mstar : NameVal N → N.Idx k → SqMsg F)
    (hrev : ∀ ν (y : Entry A (SqMsg F)) (d : HQuery F k),
      Sum.inl d ∈ P.entLog k ν y → d.2 = mstar ν d.1)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (hφ : P.eufFml k ν h (P.stepEntry ν h e) = true) :
    ∀ d, Sum.inr (d, true) ∈ (P.cond e.act e.ix).chkLog k ν e.inp Empty.elim →
      d.2 = mstar ν d.1 := by
  intro d hd
  have hmem : Sum.inr (d, true) ∈ P.entLog k ν (P.stepEntry ν h e) := by
    simp only [entLog, stepEntry]
    exact List.mem_append_left _ hd
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hmem
  have hφ' : (EUFCheck.Rec.foldLog (L₁ ++ .inr (d, true) :: L₂)
      ((P.histSt k ν h).1, false)).2 = false := by
    rw [← hL]
    simpa [eufFml] using hφ
  rcases EUFCheck.Rec.mem_foldLog_of_check _ _ _ _ hφ' with h1 | h1
  · obtain ⟨y, -, hy⟩ := mem_histSt P k ν d h h1
    exact hrev ν y d hy
  · exact hrev ν _ d (hL ▸ List.mem_append_left _ h1)

end SqProto

/-! ## The `euf` rule at several check sites -/

/-- **Replacement of check sites by revealed pairs.** `ChkRepl k h₀ mstar t t'`: the term `t'`
is `t` with some check sites `g = h₀(u, k[j])` replaced by the comparison of `⟨u, g⟩` with a
pair `⟨mT, tT⟩` of values `mstar ν j` and its hash, inside conditionals. -/
inductive ChkRepl (k : N.Sym) (h₀ : F.Hs) (mstar : NameVal N → N.Idx k → SqMsg F) :
    STm N F Empty → STm N F Empty → Prop
  /-- A term is a replacement of itself. -/
  | refl (t : STm N F Empty) : ChkRepl k h₀ mstar t t
  /-- A check site replaced by the comparison with a revealed pair. -/
  | chk (g u mT tT : STm N F Empty) (j : N.Idx k)
      (hm : ∀ ν inp, mT.eval ν inp Empty.elim = mstar ν j)
      (ht : ∀ ν inp, tT.eval ν inp Empty.elim = F.hash h₀ (mstar ν j) (.name k (ν k j))) :
      ChkRepl k h₀ mstar (.eq g (.hash h₀ u (.name k j))) (.eq (.pair u g) (.pair mT tT))
  /-- Replacements in the parts of a conditional. -/
  | ite {c c' t t' e e' : STm N F Empty} : ChkRepl k h₀ mstar c c' → ChkRepl k h₀ mstar t t' →
      ChkRepl k h₀ mstar e e' → ChkRepl k h₀ mstar (.ite c t e) (.ite c' t' e')

/-- Replacements in the parts of a chain of conditionals over a list. -/
theorem ChkRepl.foldr {k : N.Sym} {h₀ : F.Hs} {mstar : NameVal N → N.Idx k → SqMsg F}
    {J : Type} (c c' t t' : J → STm N F Empty) (b b' : STm N F Empty)
    (hc : ∀ j, ChkRepl k h₀ mstar (c j) (c' j)) (ht : ∀ j, ChkRepl k h₀ mstar (t j) (t' j))
    (hb : ChkRepl k h₀ mstar b b') (l : List J) :
    ChkRepl k h₀ mstar (l.foldr (fun j r => .ite (c j) (t j) r) b)
      (l.foldr (fun j r => .ite (c' j) (t' j) r) b') := by
  induction l with
  | nil => exact hb
  | cons j l ih => exact .ite (hc j) (ht j) ih

open Classical in
/-- **A replacement has the value of the term** where every successful check of the term is at
the revealed message: a successful check `g = h₀(u, k[j])` has `u = mstar ν j`, so the comparison
holds; a failed one fails the comparison. -/
theorem ChkRepl.eval_eq {k : N.Sym} {h₀ : F.Hs} {mstar : NameVal N → N.Idx k → SqMsg F}
    {t t' : STm N F Empty} (H : ChkRepl k h₀ mstar t t') (ν : NameVal N) (inp : SqMsg F)
    (hr : ∀ d, Sum.inr (d, true) ∈ t.chkLog k ν inp Empty.elim → d.2 = mstar ν d.1) :
    t.eval ν inp Empty.elim = t'.eval ν inp Empty.elim := by
  induction H with
  | refl => rfl
  | chk g u mT tT j hm ht =>
    rw [SqProto.chkLog_eq_hash_name] at hr
    simp only [STm.eval, hm, ht]
    by_cases hb : F.hash h₀ (u.eval ν inp Empty.elim) (.name k (ν k j)) = g.eval ν inp Empty.elim
    · have hu : u.eval ν inp Empty.elim = mstar ν j :=
        hr (j, u.eval ν inp Empty.elim) (by simp [hb])
      simp [hu, ← hb]
    · have : ¬ (u.eval ν inp Empty.elim = mstar ν j ∧
          g.eval ν inp Empty.elim = F.hash h₀ (mstar ν j) (.name k (ν k j))) := by
        rintro ⟨h1, h2⟩
        exact hb (h1 ▸ h2.symm)
      simp only [Msg.bool.injEq, Msg.pair.injEq]
      grind
  | ite hc ht he ihc iht ihe =>
    simp only [STm.chkLog, List.mem_append] at hr
    have hc' := ihc fun d hd => hr d (Or.inl hd)
    simp only [STm.eval, hc']
    split
    · rename_i hcv
      refine iht fun d hd => hr d (Or.inr ?_)
      rw [ite_eq_left (hc' ▸ hcv)]
      exact hd
    · rename_i hcv
      refine ihe fun d hd => hr d (Or.inr ?_)
      rw [ite_eq_right (hc' ▸ hcv)]
      exact hd

namespace SqProto

open Classical in
/-- **The `euf` rule against revealed pairs at several check sites.** Under the hypotheses of
`euf_rule`, if every condition of `Q` is the condition of `P` with check sites
`g = h₀(u, k[j])` replaced by comparisons with revealed pairs (`ChkRepl`), every reveal of `P` at
a key `k[j]` is of `mstar ν j`, the outputs agree and the dependencies are equal, then `P` and
`Q` are equivalent with bound `t * c` times the EUF-CMA advantage of `eufRed` against `G`. -/
theorem indist_of_euf_repl [DecidableEq F.Hs] {R : Type} [Fintype R] [Nonempty R]
    [DecidableEq R] (P Q : SqProto N F A) (k : N.Sym) [Nonempty (N.Idx k)] (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (henc : Function.Injective enc)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) (hd : P.dep = Q.dep)
    (mstar : NameVal N → N.Idx k → SqMsg F)
    (hcond : ∀ a i, ChkRepl k h₀ mstar (P.cond a i) (Q.cond a i))
    (hout : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp)
    (hrev : ∀ ν (y : Entry A (SqMsg F)) (d : HQuery F k),
      Sum.inl d ∈ P.entLog k ν y → d.2 = mstar ν d.1) :
    Indist P.sys Q.sys fun _ Z =>
      ((Z.input.rounds * c : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC G) (eufRed P k enc Z (Z.input.rounds * c)) :=
  indist_of_euf P Q k h₀ hP enc henc G hG c hc hd fun ν h e _ _ hφ =>
    ⟨congrArg Msg.isTrue ((hcond e.act e.ix).eval_eq ν e.inp
      (P.chk_revealed_of_eufFml k mstar hrev ν h e hφ)), hout ν _ _ _⟩

end SqProto

end CatCrypt.Crypto.SquirrelLogic

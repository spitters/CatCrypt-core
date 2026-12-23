/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RONames
public import CatCryptCore.Squirrel.State.HoldsRel

/-!
# Withdrawal of table entries at the random oracle

In `SqProtoS.roNamed` a site with candidates reads the candidate search, but its upsert still
writes its answer into the table, where a later lookup at its key, by a hash query or by a site
without candidates, reads it. `SqProtoS.roWithdrawn` writes `false` in place of the answer at the
withdrawn sites `wd a i j`, each a site with candidates: after it the answer of a withdrawn site
occurs only in the value of its own site, which is the form the rules of keyed primitives read.

The two protocols agree while no lookup reads the key of a withdrawn site: their tables have the
same keys in the same order, and the same values except at keys of withdrawn sites (`TblRel`).
The keys of the withdrawn sites of the executed instances of a history are `SqProtoS.wdKeys`, and
`SqProtoS.wdFml` states that at an event the hash query, and every site without candidates of an
instance, look up a key outside them and outside the keys of the withdrawn sites of the instance
itself. The relation of the tables depends on the history, so the rule is an instance of
`SqProtoS.indist_of_holds_relHist`, the rule of agreement along a relation of the stores
indexed by the history. The keys of the candidates read the cells of the protocol only, not the
table, whose values differ between the two protocols.

## Main results

* `SqProtoS.indist_of_holds_relHist` — equivalence with bound `δ` from agreement along a
  relation of the stores indexed by the history.
* `TblRel`, `STm.eval_tblVal_rel`, `STm.eval_tblUpsert_rel` — tables with the same keys and
  values agreeing outside a set of keys, and lookups and upserts on them.
* `STm.siteKeys`, `STm.eval_roizeV_wd` — the keys of chosen sites along a thread, and the threads
  of `roNamed` and `roWithdrawn` from related tables.
* `SqProtoS.roWithdrawn` — `roNamed` with `false` upserted at the withdrawn sites.
* `SqProtoS.wdKeys`, `SqProtoS.wdFml` — the keys of the withdrawn sites of a history, and the
  formula that no lookup reads them.
* `SqProtoS.roThread_wd`, `ro_withdraw_ruleS` — the threads of an instance agree, and `roNamed` and
  `roWithdrawn` are equivalent with the error of `wdFml`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ## Agreement along a relation indexed by the history -/

section HoldsRelHist

variable {A : ActSig} {C : CellSig}

open Classical in
/-- **Agreement up to a formula along a relation of the stores indexed by the history.** Let the
stores of `P` and `Q` after a history `h` be related by `R ν h`, holding for the empty history and
kept by an entry that does not execute. At every event whose formula `ψ` holds after a history
whose stores are related, the conditions agree, and when the condition holds the outputs agree and
the updates are related at the history with the executed entry. If `ψ` holds in `P` with error
`δ`, then `P` and `Q` are equivalent with bound `δ`. -/
theorem SqProtoS.indist_of_holds_relHist {C' : CellSig} {P : SqProtoS N F A C}
    {Q : SqProtoS N F A C'} {δ : SqBound F A}
    (R : NameVal N → SqHist F A → SqStore F C → SqStore F C' → Prop)
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (hd : P.dep = Q.dep)
    (h0 : ∀ ν, R ν [] (P.storeOf ν []) (Q.storeOf ν []))
    (hskip : ∀ ν h (x : Entry A (SqMsg F)), x.exec = false →
      R ν h (P.storeOf ν h) (Q.storeOf ν h) → R ν (x :: h) (P.storeOf ν h) (Q.storeOf ν h))
    (hag : ∀ ν h e, ψ ν h e = true → R ν h (P.storeOf ν h) (Q.storeOf ν h) →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
        ∀ o, R ν (⟨e.act, e.ix, e.inp, true, o⟩ :: h)
          (P.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
          (Q.updStore ν (Q.storeOf ν h) e.act e.ix e.inp)))
    (h : SqHoldsHS P (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) δ) :
    Indist P.sysS Q.sysS δ := by
  set φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool :=
    fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩ with hφ
  set bad : NameVal N → SqHist F A × SqStore F C → Bool := fun ν t => locBadH φ (some ν, t.1)
    with hbad
  set bad' : NameVal N → SqHist F A × SqStore F C → Bool :=
    fun ν t => !decide (t.2 = P.storeOf ν t.1 ∧ R ν t.1 (P.storeOf ν t.1) (Q.storeOf ν t.1)) ||
      bad ν t with hbad'
  have hen : ∀ (hh : SqHist F A) (e : SqEv F A),
      P.Enabled hh e.act e.ix ↔ Q.Enabled hh e.act e.ix := by
    intro hh e; simp [SqProtoS.Enabled, hd]
  have hgood : ∀ ν t e, bad' ν t = false →
      SPComp.bind ((P.stepSys ν).step t e) (goodK (bad' ν)) =
        SPComp.bind ((Q.stepSysOver P ν).step t e) (goodK (bad' ν)) := by
    rintro ν ⟨hh, w⟩ e hb
    have hb' : w = P.storeOf ν hh ∧ R ν hh (P.storeOf ν hh) (Q.storeOf ν hh) ∧
        locBadH φ (some ν, hh) = false := by simpa [bad', bad, and_assoc] using hb
    obtain ⟨rfl, hR, hbh⟩ := hb'
    rw [P.stepSys_step, SPComp.pure_bind, SqProtoS.stepSysOver, SPComp.pure_bind]
    by_cases he : P.Enabled hh e.act e.ix
    · have he' := (hen hh e).mp he
      by_cases hψ : ψ ν hh e = true
      · obtain ⟨hc, hrest⟩ := hag ν hh e hψ hR
        obtain ⟨h1, h2⟩ := P.stepKS_agree Q hd ν hh e fun _ _ =>
          ⟨hc, fun hct => (hrest hct).1⟩
        have : P.stepKS ν (hh, P.storeOf ν hh) e =
            (((Q.stepKS ν (hh, Q.storeOf ν hh) e).1.1,
              P.storeOf ν (Q.stepKS ν (hh, Q.storeOf ν hh) e).1.1),
              (Q.stepKS ν (hh, Q.storeOf ν hh) e).2) := by
          refine Prod.ext (Prod.ext h1 ?_) h2
          rw [P.stepKS_storeOf, h1]
        rw [this]
      · have hψ' : ψ ν hh e = false := by simpa using hψ
        have hbP := P.locBadH_stepKS_of_not ψ ν hh (P.storeOf ν hh) e he hψ'
        have hbQ := Q.locBadH_stepKS_of_not ψ ν hh (Q.storeOf ν hh) e he' hψ'
        simp [goodK, bad', bad, hbP, hbQ, hφ]
    · have he' : ¬ Q.Enabled hh e.act e.ix := fun h' => he ((hen hh e).mpr h')
      simp only [SqProtoS.stepKS, he, he', ite_false]
  intro ζ Z
  have hadv : ∀ ν, adv (P.stepSys ν) (Q.stepSys ν) Z ≤ prBad (P.stepSys ν) (bad' ν) Z := by
    intro ν
    have h1 : DistC (view (P.stepSys ν) (ζ := ζ)) (view (Q.stepSysOver P ν))
        (fun Z => prBad (P.stepSys ν) (bad' ν) Z) := fun Z =>
      adv_le_prBad (P.stepSys ν) (Q.stepSysOver P ν) (bad' ν) rfl (fun _ _ => SPComp.pure_noFail _)
        (fun _ _ => SPComp.pure_noFail _) (fun t e hb => hgood ν t e hb) Z
    have h2 := (h1.triangle (SqProtoS.indist_stepSysOver Q P ν ζ)) Z
    exact h2.trans (le_of_eq (add_zero _))
  have hflag : ∀ ν, prBad (P.stepSys ν) (bad' ν) Z = prBad (P.stepSys ν) (bad ν) Z := by
    intro ν
    refine prBad_eq_of_stepMap_on (P.stepSys ν) (P.stepSys ν)
      (fun t => t.2 = P.storeOf ν t.1 ∧
        (bad ν t = false → R ν t.1 (P.storeOf ν t.1) (Q.storeOf ν t.1))) id (bad' ν) (bad ν)
      ⟨rfl, fun _ => h0 ν⟩ rfl ?_ (fun t e ht => ⟨Unit, SPComp.pure (),
        fun _ => P.stepKS ν t e, by rw [SPComp.pure_bind]; rfl, fun _ => ?_⟩)
      (fun t e _ => by simp [SPComp.map_pure, P.stepSys_step]) Z
    · rintro ⟨hh, w⟩ ⟨hw, hr⟩
      dsimp only at hw hr
      subst hw
      cases hbh : bad ν (hh, P.storeOf ν hh)
      · simp [bad', hbh, hr hbh]
      · simp [bad', hbh]
    · rcases t with ⟨hh, w⟩
      obtain ⟨hw, hr⟩ := ht
      dsimp only at hw hr
      subst hw
      refine ⟨P.stepKS_storeOf ν hh e, fun hb => ?_⟩
      by_cases he : P.Enabled hh e.act e.ix
      · obtain ⟨hb0, hψ⟩ := P.locBadH_of_stepKS_false ψ ν hh _ e he hb
        have hR := hr hb0
        obtain ⟨-, hrest⟩ := hag ν hh e hψ hR
        change R ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1
          (P.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
          (Q.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
        rw [P.stepKS_hist ν (hh, P.storeOf ν hh) e he]
        by_cases hx : (histExec hh && P.condVal ν (P.storeOf ν hh) e.act e.ix e.inp) = true
        · have hy : P.stepEntry ν (hh, P.storeOf ν hh) e =
              ⟨e.act, e.ix, e.inp, true, P.outVal ν (P.storeOf ν hh) e.act e.ix e.inp⟩ := by
            simp only [SqProtoS.stepEntry, hx, ite_true]
          rw [hy]
          simp only [SqProtoS.storeOf, ite_true]
          exact (hrest ((Bool.and_eq_true _ _).mp hx).2).2 _
        · have hx' : (P.stepEntry ν (hh, P.storeOf ν hh) e).exec = false := by
            simpa [SqProtoS.stepEntry] using hx
          simp only [SqProtoS.storeOf, hx', Bool.false_eq_true, ite_false]
          exact hskip ν hh _ hx' hR
      · have hs : (P.stepKS ν (hh, P.storeOf ν hh) e).1.1 = hh := by simp [SqProtoS.stepKS, he]
        change R ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1
          (P.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
          (Q.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
        rw [hs]
        exact hr (by simpa [bad, hs] using hb)
  refine (P.adv_sysS_le_sum Q Z).trans ((Finset.sum_le_sum fun ν _ =>
    mul_le_mul_of_nonneg_left ((hadv ν).trans (hflag ν).le) zero_le).trans ?_)
  refine Eq.trans_le ?_ (h ζ Z)
  exact (P.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z).symm

end HoldsRelHist

/-! ## Tables with the same keys -/

/-- Two tables with the same keys in the same order, whose values agree at every key outside
`K`. -/
def TblRel (K : Set (SqMsg F)) (l l' : List (SqMsg F × SqMsg F)) : Prop :=
  List.Forall₂ (fun e e' => e.1 = e'.1 ∧ (e.1 ∉ K → e.2 = e'.2)) l l'

/-- The relation of tables is monotone in the set of keys. -/
theorem TblRel.mono {K K' : Set (SqMsg F)} (hK : K ⊆ K') {l l' : List (SqMsg F × SqMsg F)}
    (h : TblRel K l l') : TblRel K' l l' :=
  List.Forall₂.imp (fun _ _ he => ⟨he.1, fun hk => he.2 fun hk' => hk (hK hk')⟩) h

/-- Related tables have the same keys in their prefixes. -/
theorem TblRel.exists_take_iff {K : Set (SqMsg F)} {l l' : List (SqMsg F × SqMsg F)}
    (h : TblRel K l l') (n : ℕ) (k : SqMsg F) :
    (∃ e ∈ l.take n, e.1 = k) ↔ ∃ e ∈ l'.take n, e.1 = k := by
  induction h generalizing n with
  | nil => simp
  | cons he _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.take_succ_cons, List.mem_cons, exists_eq_or_imp, he.1, ih n]

open Classical in
/-- Related tables have the same value at a key outside `K` in their prefixes. -/
theorem TblRel.find_take {K : Set (SqMsg F)} {l l' : List (SqMsg F × SqMsg F)}
    (h : TblRel K l l') (n : ℕ) (k : SqMsg F) (hk : k ∉ K) :
    (((l.take n).find? fun e => decide (e.1 = k)).map Prod.snd) =
      (((l'.take n).find? fun e => decide (e.1 = k)).map Prod.snd) := by
  induction h generalizing n with
  | nil => simp
  | @cons e e' _ _ he _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.take_succ_cons, List.find?_cons, ← he.1]
      by_cases hek : e.1 = k
      · simp only [hek, decide_true, Option.map_some]
        rw [he.2 (hek ▸ hk)]
      · simp only [hek, decide_false]
        exact ih n

namespace STm

variable {W : Type}

/-- **Lookups in related tables** at a key outside `K` have the same value. -/
theorem eval_tblVal_rel (ν : NameVal N) (inp : SqMsg F) (ρ ρ' : W → SqMsg F) (K : Set (SqMsg F))
    (n : ℕ) (c k c' k' : STm N F W) (l l' : List (SqMsg F × SqMsg F))
    (hc : c.eval ν inp ρ = tblMsg l) (hc' : c'.eval ν inp ρ' = tblMsg l') (hl : TblRel K l l')
    (hk : k.eval ν inp ρ = k'.eval ν inp ρ') (hK : k.eval ν inp ρ ∉ K) :
    (tblVal n c k).eval ν inp ρ = (tblVal n c' k').eval ν inp ρ' := by
  rw [eval_tblVal_take ν inp ρ k n c l hc, eval_tblVal_take ν inp ρ' k' n c' l' hc', ← hk,
    hl.find_take n _ hK]

/-- **Upserts into related tables** with the same key and values that agree when the key is
outside `K` give related tables. -/
theorem eval_tblUpsert_rel (ν : NameVal N) (inp : SqMsg F) (ρ ρ' : W → SqMsg F)
    (K : Set (SqMsg F)) (n : ℕ) (c k v c' k' v' : STm N F W) (l l' : List (SqMsg F × SqMsg F))
    (hc : c.eval ν inp ρ = tblMsg l) (hc' : c'.eval ν inp ρ' = tblMsg l') (hl : TblRel K l l')
    (hk : k.eval ν inp ρ = k'.eval ν inp ρ')
    (hv : k.eval ν inp ρ ∉ K → v.eval ν inp ρ = v'.eval ν inp ρ') :
    ∃ l₁ l₁', (tblUpsert n c k v).eval ν inp ρ = tblMsg l₁ ∧
      (tblUpsert n c' k' v').eval ν inp ρ' = tblMsg l₁' ∧ TblRel K l₁ l₁' := by
  have hf := eval_tblFound_take ν inp ρ k n c l hc
  have hf' := eval_tblFound_take ν inp ρ' k' n c' l' hc'
  have hiff := hl.exists_take_iff n (k.eval ν inp ρ)
  rw [hk] at hiff
  by_cases hex : ∃ e ∈ l.take n, e.1 = k.eval ν inp ρ
  · have hex' := hiff.mp (hk ▸ hex)
    refine ⟨l, l', ?_, ?_, hl⟩
    · simp [tblUpsert, eval, hf, hex, hc, Msg.isTrue]
    · simp [tblUpsert, eval, hf', hex', hc', Msg.isTrue]
  · have hex' : ¬ ∃ e ∈ l'.take n, e.1 = k'.eval ν inp ρ' := fun h' => hex (hk ▸ hiff.mpr h')
    refine ⟨(k.eval ν inp ρ, v.eval ν inp ρ) :: l, (k'.eval ν inp ρ', v'.eval ν inp ρ') :: l',
      ?_, ?_, List.Forall₂.cons ⟨hk, hv⟩ hl⟩
    · simp [tblUpsert, eval, hf, hex, hc, tblIns, tblMsg, Msg.isTrue]
    · simp [tblUpsert, eval, hf', hex', hc', tblIns, tblMsg, Msg.isTrue]

end STm

/-! ## Keys of sites along a thread -/

namespace STm

variable {A : ActSig} {q : ℕ} {V : Type}

/-- The values of the keys of the oracle sites `j` with `w j` of `t`, along the thread of
`roizeV` from `st`. -/
def siteKeys (d : ROSpot N F A q) (site : ℕ → STm N F V) (val : ℕ → STm N F (V ⊕ Bool))
    (w : ℕ → Bool) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → ℕ × STm N F V → Set (SqMsg F)
  | .fn _ t, st => siteKeys d site val w ν inp ρ t st
  | .hash h t k, st =>
    siteKeys d site val w ν inp ρ t st ∪
      siteKeys d site val w ν inp ρ k (t.roizeV d site val st).2 ∪
      {κ | d.isRO h = true ∧ w (k.roizeV d site val (t.roizeV d site val st).2).2.1 = true ∧
        κ = (roKey d h (t.roizeV d site val st).1
          (k.roizeV d site val (t.roizeV d site val st).2).1).eval ν inp ρ}
  | .pair t u, st =>
    siteKeys d site val w ν inp ρ t st ∪ siteKeys d site val w ν inp ρ u (t.roizeV d site val st).2
  | .fst t, st => siteKeys d site val w ν inp ρ t st
  | .snd t, st => siteKeys d site val w ν inp ρ t st
  | .ite c t e, st =>
    siteKeys d site val w ν inp ρ c st ∪
      siteKeys d site val w ν inp ρ t (c.roizeV d site val st).2 ∪
      siteKeys d site val w ν inp ρ e (t.roizeV d site val (c.roizeV d site val st).2).2
  | .eq t u, st =>
    siteKeys d site val w ν inp ρ t st ∪ siteKeys d site val w ν inp ρ u (t.roizeV d site val st).2
  | _, _ => ∅

/-- The tag of a key reads no variable. -/
theorem eval_tag_bind {W : Type} (d : ROSpot N F A q) (h : F.Hs) (ν : NameVal N) (inp : SqMsg F)
    (ρ ρ' : W → SqMsg F) :
    ((d.tag h).bind (Empty.elim : Empty → STm N F W)).eval ν inp ρ =
      ((d.tag h).bind (Empty.elim : Empty → STm N F W)).eval ν inp ρ' := by
  rw [eval_bind, eval_bind]
  congr 1
  funext x
  exact x.elim

/-- **The thread of a site-withdrawing table.** Let `ρ` and `ρ'` agree on the cells of `C`, the
upserted values `siteL j` and `siteR j` be closed and agree at the sites not withdrawn, a site
without candidates (`nc j`) read the lookup and the other sites a value that reads only the key
and the cells of `C`. From two states with the same site number and tables related at `K`,
when the keys of the withdrawn sites of the thread are in `K` and the keys of the sites without
candidates are not, the threads of the lift of `u` agree in the value of the result and the site
number, and their final tables are related at `K`. -/
theorem eval_roizeV_wd {C : CellSig} (d : ROSpot N F A q)
    (siteL siteR : ℕ → STm N F (CRef C.withTbl)) (val : ℕ → STm N F (CRef C.withTbl ⊕ Bool))
    (wdj nc : ℕ → Bool) (K : Set (SqMsg F)) (ν : NameVal N) (inp : SqMsg F)
    (ρ ρ' : CRef C.withTbl → SqMsg F) (hρ : ∀ r, ρ (CellSig.embRef r) = ρ' (CellSig.embRef r))
    (hsite : ∀ j, wdj j = false → siteL j = siteR j)
    (hclosed : ∀ j, (siteL j).eval ν inp ρ = (siteL j).eval ν inp ρ')
    (hnc : ∀ j, nc j = true → val j = tblVal (d.cap + 1) (.var (.inr true)) (.var (.inr false)))
    (hval : ∀ j, nc j = false → ∀ ρ₁ ρ₂ : CRef C.withTbl ⊕ Bool → SqMsg F,
      ρ₁ (.inr false) = ρ₂ (.inr false) →
      (∀ r, ρ₁ (.inl (CellSig.embRef r)) = ρ₂ (.inl (CellSig.embRef r))) →
      (val j).eval ν inp ρ₁ = (val j).eval ν inp ρ₂)
    (u : STm N F (CRef C)) :
    ∀ st st' : ℕ × STm N F (CRef C.withTbl), st.1 = st'.1 →
      ∀ l l', st.2.eval ν inp ρ = tblMsg l → st'.2.eval ν inp ρ' = tblMsg l' → TblRel K l l' →
      siteKeys d siteL val wdj ν inp ρ (SqProtoS.liftC u) st ⊆ K →
      Disjoint (siteKeys d siteL val nc ν inp ρ (SqProtoS.liftC u) st) K →
      ((SqProtoS.liftC u).roizeV d siteL val st).1.eval ν inp ρ =
          ((SqProtoS.liftC u).roizeV d siteR val st').1.eval ν inp ρ' ∧
        ((SqProtoS.liftC u).roizeV d siteL val st).2.1 =
          ((SqProtoS.liftC u).roizeV d siteR val st').2.1 ∧
        ∃ l₁ l₁', ((SqProtoS.liftC u).roizeV d siteL val st).2.2.eval ν inp ρ = tblMsg l₁ ∧
          ((SqProtoS.liftC u).roizeV d siteR val st').2.2.eval ν inp ρ' = tblMsg l₁' ∧
          TblRel K l₁ l₁' := by
  induction u with
  | hash hs t k iht ihk =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at iht ihk hW hN ⊢
    simp only [siteKeys, Set.union_subset_iff, Set.disjoint_union_left] at hW hN
    obtain ⟨⟨hW1, hW2⟩, hW3⟩ := hW
    obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hN
    obtain ⟨e1, c1, l₁, l₁', t1, t1', r1⟩ := iht st st' h1 l l' h2 h2' hl hW1 hN1
    obtain ⟨e2, c2, l₂, l₂', t2, t2', r2⟩ := ihk _ _ c1 l₁ l₁' t1 t1' r1 hW2 hN2
    by_cases hro : d.isRO hs = true
    · rw [roizeV_hash_ro d siteL val hs _ _ st hro, roizeV_hash_ro d siteR val hs _ _ st' hro]
      rw [← c2]
      have hK : (roKey d hs ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val st).1
          ((k.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val
            ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val st).2).1).eval ν inp ρ =
          (roKey d hs ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteR val st').1
          ((k.bind fun r => .var (CellSig.embRef r)).roizeV d siteR val
            ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteR val st').2).1).eval
            ν inp ρ' := by
        simp only [roKey, eval, e1, e2, eval_tag_bind d hs ν inp ρ ρ']
      have hv : ∀ j, (roKey d hs ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val
            st).1 ((k.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val
            ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val st).2).1).eval ν inp ρ ∉
            K →
          j = ((k.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val
            ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val st).2).2.1 →
          (siteL j).eval ν inp ρ = (siteR j).eval ν inp ρ' := by
        intro j hk hj
        cases hw : wdj j
        · rw [← hsite j hw]
          exact hclosed j
        · exact absurd (hW3 ⟨hro, hj ▸ hw, rfl⟩) hk
      obtain ⟨l₃, l₃', u3, u3', r3⟩ := eval_tblUpsert_rel ν inp ρ ρ' K d.cap _ _ _ _ _ _ l₂ l₂'
        t2 t2' r2 hK (fun hk => hv _ hk rfl)
      refine ⟨?_, rfl, l₃, l₃', u3, u3', r3⟩
      cases hncj : nc ((k.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val
          ((t.bind fun r => .var (CellSig.embRef r)).roizeV d siteL val st).2).2.1
      · rw [eval_bind, eval_bind]
        refine hval _ hncj _ _ ?_ fun r => ?_
        · simpa [tmplSub] using hK
        · exact hρ r
      · rw [hnc _ hncj, tblVal_bind, tblVal_bind]
        exact eval_tblVal_rel ν inp ρ ρ' K _ _ _ _ _ l₃ l₃' u3 u3' r3 hK
          (fun hk => Set.disjoint_left.mp hN3 ⟨hro, hncj, rfl⟩ hk)
    · simp only [roizeV, hro, Bool.false_eq_true, ite_false, eval]
      exact ⟨by rw [e1, e2], c2, l₂, l₂', t2, t2', r2⟩
  | fn f t ih =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at ih hW hN ⊢
    simp only [siteKeys] at hW hN
    obtain ⟨e1, c1, rest⟩ := ih st st' h1 l l' h2 h2' hl hW hN
    simp only [roizeV, eval]
    exact ⟨by rw [e1], c1, rest⟩
  | pair t u iht ihu =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at iht ihu hW hN ⊢
    simp only [siteKeys, Set.union_subset_iff, Set.disjoint_union_left] at hW hN
    obtain ⟨e1, c1, l₁, l₁', t1, t1', r1⟩ := iht st st' h1 l l' h2 h2' hl hW.1 hN.1
    obtain ⟨e2, c2, rest⟩ := ihu _ _ c1 l₁ l₁' t1 t1' r1 hW.2 hN.2
    simp only [roizeV, eval]
    exact ⟨by rw [e1, e2], c2, rest⟩
  | fst t ih =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at ih hW hN ⊢
    simp only [siteKeys] at hW hN
    obtain ⟨e1, c1, rest⟩ := ih st st' h1 l l' h2 h2' hl hW hN
    simp only [roizeV, eval]
    exact ⟨by rw [e1], c1, rest⟩
  | snd t ih =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at ih hW hN ⊢
    simp only [siteKeys] at hW hN
    obtain ⟨e1, c1, rest⟩ := ih st st' h1 l l' h2 h2' hl hW hN
    simp only [roizeV, eval]
    exact ⟨by rw [e1], c1, rest⟩
  | ite c t e ihc iht ihe =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at ihc iht ihe hW hN ⊢
    simp only [siteKeys, Set.union_subset_iff, Set.disjoint_union_left] at hW hN
    obtain ⟨e1, c1, l₁, l₁', t1, t1', r1⟩ := ihc st st' h1 l l' h2 h2' hl hW.1.1 hN.1.1
    obtain ⟨e2, c2, l₂, l₂', t2, t2', r2⟩ := iht _ _ c1 l₁ l₁' t1 t1' r1 hW.1.2 hN.1.2
    obtain ⟨e3, c3, rest⟩ := ihe _ _ c2 l₂ l₂' t2 t2' r2 hW.2 hN.2
    simp only [roizeV, eval]
    exact ⟨by rw [e1, e2, e3], c3, rest⟩
  | eq t u iht ihu =>
    intro st st' h1 l l' h2 h2' hl hW hN
    simp only [SqProtoS.liftC, bind] at iht ihu hW hN ⊢
    simp only [siteKeys, Set.union_subset_iff, Set.disjoint_union_left] at hW hN
    obtain ⟨e1, c1, l₁, l₁', t1, t1', r1⟩ := iht st st' h1 l l' h2 h2' hl hW.1 hN.1
    obtain ⟨e2, c2, rest⟩ := ihu _ _ c1 l₁ l₁' t1 t1' r1 hW.2 hN.2
    simp only [roizeV, eval]
    exact ⟨by rw [e1, e2], c2, rest⟩
  | var x =>
    intro st st' h1 l l' h2 h2' hl _ _
    exact ⟨hρ x, h1, l, l', h2, h2', hl⟩
  | name s i => exact fun st st' h1 l l' h2 h2' hl _ _ => ⟨rfl, h1, l, l', h2, h2', hl⟩
  | cst c => exact fun st st' h1 l l' h2 h2' hl _ _ => ⟨rfl, h1, l, l', h2, h2', hl⟩
  | bool b => exact fun st st' h1 l l' h2 h2' hl _ _ => ⟨rfl, h1, l, l', h2, h2', hl⟩
  | input => exact fun st st' h1 l l' h2 h2' hl _ _ => ⟨rfl, h1, l, l', h2, h2', hl⟩

end STm

/-! ## The protocol with withdrawn entries -/

/-- An answer name reads no variable. -/
theorem ROSpot.eval_siteAns_congr {A : ActSig} {q : ℕ} {V : Type} (d : ROSpot N F A q)
    (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ) (ν : NameVal N) (inp : SqMsg F)
    (ρ ρ' : V → SqMsg F) : (d.siteAns x j).eval ν inp ρ = (d.siteAns x j).eval ν inp ρ' := by
  unfold ROSpot.siteAns
  split <;> rfl

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- A lifted term reads the cells of `C` only. -/
theorem eval_liftC (t : STm N F (CRef C)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SqMsg F) :
    (liftC t).eval ν inp ρ = t.eval ν inp fun r => ρ (CellSig.embRef r) := by
  unfold liftC
  rw [STm.eval_bind]
  rfl

/-- A candidate search whose candidate keys read the cells of `C` only has the same value at two
valuations that agree on the key of the site and on the cells of `C`, when its default does. -/
theorem eval_candVal_congr (d : ROSpot N F A q) (cs : List (ROCand N F A q (CRef C.withTbl)))
    (hcs : ∀ c ∈ cs, ∃ k : STm N F (CRef C), c.key = liftC k)
    (dflt : STm N F (CRef C.withTbl ⊕ Bool)) (ν : NameVal N) (inp : SqMsg F)
    (ρ₁ ρ₂ : CRef C.withTbl ⊕ Bool → SqMsg F)
    (hdflt : dflt.eval ν inp ρ₁ = dflt.eval ν inp ρ₂) (h1 : ρ₁ (.inr false) = ρ₂ (.inr false))
    (h2 : ∀ r, ρ₁ (.inl (CellSig.embRef r)) = ρ₂ (.inl (CellSig.embRef r))) :
    (STm.candVal d cs dflt).eval ν inp ρ₁ = (STm.candVal d cs dflt).eval ν inp ρ₂ := by
  induction cs with
  | nil => exact hdflt
  | cons c cs ih =>
    obtain ⟨k, hk⟩ := hcs c List.mem_cons_self
    have ih' := ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    have hkey : (c.key.bind fun v => (.var (.inl v) : STm N F (CRef C.withTbl ⊕ Bool))).eval ν
        inp ρ₁ = (c.key.bind fun v => (.var (.inl v) : STm N F (CRef C.withTbl ⊕ Bool))).eval ν
        inp ρ₂ := by
      rw [STm.eval_bind, STm.eval_bind, hk, eval_liftC, eval_liftC]
      simp only [STm.eval, h2]
    have heq : (STm.eq (.var (.inr false)) (c.key.bind fun v =>
        (.var (.inl v) : STm N F (CRef C.withTbl ⊕ Bool)))).eval ν inp ρ₁ =
        (STm.eq (.var (.inr false)) (c.key.bind fun v =>
          (.var (.inl v) : STm N F (CRef C.withTbl ⊕ Bool)))).eval ν inp ρ₂ := by
      rw [STm.eval.eq_10, STm.eval.eq_10, hkey]
      simp only [STm.eval]
      congr 2
      simp only [h1]
    simp only [STm.candVal, List.foldr_cons] at ih' ⊢
    rw [STm.eval.eq_9, STm.eval.eq_9, heq, d.eval_siteAns_congr c.inst c.site ν inp ρ₁ ρ₂, ih']

/-- The value upserted at the site `j` of `(a, i)` in `roWithdrawn`: `false` at a withdrawn site,
the answer of the site otherwise. -/
def wdSite (d : ROSpot N F A q) (wd : (a : A.Act) → A.Ix a → ℕ → Bool) (a : A.Act)
    (i : A.Ix a) (j : ℕ) : STm N F (CRef C.withTbl) :=
  if wd a i j then .bool false else d.siteAns (.inl ⟨a, i⟩) j

/-- **The protocol with withdrawn entries.** `P.roNamed d cand` whose table updates insert
`.bool false` for the answer at the sites `wd a i j`. -/
noncomputable def roWithdrawn (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (wd : (a : A.Act) → A.Ix a → ℕ → Bool) :
    SqProtoS N F (A.withRO q) C.withTbl where
  init := (P.withRO d).init
  cond a := match a with
    | .inl a => fun i =>
      (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).1.1
    | .inr u => (P.withRO d).cond (.inr u)
  out a := match a with
    | .inl a => fun i =>
      (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).1.2.1
    | .inr u => (P.withRO d).out (.inr u)
  upd a := match a with
    | .inl a => fun i r => match r with
      | ⟨.inl c, x⟩ =>
        (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).1.2.2 ⟨c, x⟩
      | ⟨.inr _, _⟩ =>
        some (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).2.2
    | .inr u => (P.withRO d).upd (.inr u)
  dep := (P.withRO d).dep

/-- The keys of the sites `j` with `w j` of the updates of `L` at `(a, i)`, along the thread of
`roUpdsV`. -/
def updsKeys (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) (w : ℕ → Bool) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SqMsg F) :
    List (CRef C) → ℕ × STm N F (CRef C.withTbl) → Set (SqMsg F)
  | [], _ => ∅
  | r :: rs, st =>
    match P.upd a i r with
    | none => updsKeys P d cand a i w ν inp ρ rs st
    | some u =>
      STm.siteKeys d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) w ν inp ρ (liftC u) st ∪
        updsKeys P d cand a i w ν inp ρ rs
          ((liftC u).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) st).2

/-- The keys of the sites `j` with `w j` of the instance `(a, i)` at the input `inp` and the
values `ρ` of the cells, along its thread in `roNamed`: of its condition, output and updates. -/
noncomputable def instKeys (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (a : A.Act) (i : A.Ix a) (w : ℕ → Bool) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C.withTbl → SqMsg F) : Set (SqMsg F) :=
  STm.siteKeys d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) w ν inp ρ (liftC (P.cond a i))
      (0, .var C.roTbl) ∪
    STm.siteKeys d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i) w ν inp ρ (liftC (P.out a i))
      ((liftC (P.cond a i)).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i)
        (0, .var C.roTbl)).2 ∪
    P.updsKeys d cand a i w ν inp ρ (Finset.univ : Finset (CRef C)).toList
      ((liftC (P.out a i)).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i)
        ((liftC (P.cond a i)).roizeV d (d.siteAns (.inl ⟨a, i⟩)) (candTmpl d cand a i)
          (0, .var C.roTbl)).2).2

/-- The keys of the sites `j` with `w a i j` of an event `(a, i)` after the history `pre`, at
the store of `pre` in `roNamed`; none at a hash query. -/
noncomputable def evKeys (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (w : (a : A.Act) → A.Ix a → ℕ → Bool) (ν : NameVal N)
    (pre : SqHist F (A.withRO q)) : SqEv F (A.withRO q) → Set (SqMsg F)
  | ⟨.inl a, i, inp⟩ => P.instKeys d cand a i (w a i) ν inp
      ((P.roNamed d cand).cellVal ν ((P.roNamed d cand).storeOf ν pre))
  | ⟨.inr _, _, _⟩ => ∅

/-- **The withdrawn keys** of a history: the keys of the withdrawn sites of its executed
instances, each at the store of the history before it in `roNamed`. -/
noncomputable def wdKeys (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (cand : ROCandMap N F A C q) (wd : (a : A.Act) → A.Ix a → ℕ → Bool) (ν : NameVal N) :
    SqHist F (A.withRO q) → Set (SqMsg F)
  | [] => ∅
  | x :: h => P.wdKeys d cand wd ν h ∪
      if x.exec then P.evKeys d cand wd ν h ⟨x.act, x.ix, x.inp⟩ else ∅

/-- The sites without candidates of the instance `(a, i)`. -/
def noCand (cand : ROCandMap N F A C q) (a : A.Act) (i : A.Ix a) (j : ℕ) : Bool :=
  (cand a i j).isNone

open Classical in
/-- The withdrawal condition at an event after `pre`: the hash query looks up a key outside the
withdrawn keys of `pre`, and every site without candidates of an instance looks up a key outside
the withdrawn keys of `pre` and of the withdrawn sites of the instance. -/
noncomputable def wdEv (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (wd : (a : A.Act) → A.Ix a → ℕ → Bool) (ν : NameVal N) (pre : SqHist F (A.withRO q)) :
    SqEv F (A.withRO q) → Bool
  | ⟨.inl a, i, inp⟩ => decide (Disjoint
      (P.evKeys d cand (fun a i => noCand cand a i) ν pre ⟨.inl a, i, inp⟩)
      (P.wdKeys d cand wd ν pre ∪ P.evKeys d cand wd ν pre ⟨.inl a, i, inp⟩))
  | ⟨.inr _, _, inp⟩ => decide (inp ∉ P.wdKeys d cand wd ν pre)

/-- **The withdrawal formula**: at an executed hash query and at each site without candidates,
the key looked up is not a withdrawn key (`wdEv` at the event of the entry). -/
noncomputable def wdFml (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (wd : (a : A.Act) → A.Ix a → ℕ → Bool) (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  P.wdEv d cand wd ν pre ⟨x.act, x.ix, x.inp⟩

end SqProtoS

/-! ## The withdrawal rule -/

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- The value of a cell after an update that assigns it. -/
theorem cellVal_updStore_some {A' : ActSig} {C' : CellSig} (P : SqProtoS N F A' C')
    (ν : NameVal N) (w : SqStore F C') (a : A'.Act) (i : A'.Ix a) (inp : SqMsg F) (r : CRef C')
    (t : STm N F (CRef C')) (h : P.upd a i r = some t) :
    P.cellVal ν (P.updStore ν w a i inp) r = t.eval ν inp (P.cellVal ν w) := by
  simp [cellVal, updStore, h]

/-- The value of a cell after updates that do not assign it. -/
theorem cellVal_updStore_none {A' : ActSig} {C' : CellSig} (P : SqProtoS N F A' C')
    (ν : NameVal N) (w : SqStore F C') (a : A'.Act) (i : A'.Ix a) (inp : SqMsg F) (r : CRef C')
    (h : P.upd a i r = none) : P.cellVal ν (P.updStore ν w a i inp) r = P.cellVal ν w r := by
  simp [cellVal, updStore, h]

/-- A site without candidates reads the lookup in the upserted table. -/
theorem candTmpl_of_noCand (d : ROSpot N F A q) (cand : ROCandMap N F A C q) (a : A.Act)
    (i : A.Ix a) (j : ℕ) (h : noCand cand a i j = true) :
    candTmpl d cand a i j = STm.tblVal (d.cap + 1) (.var (.inr true)) (.var (.inr false)) := by
  unfold noCand at h
  simp only [candTmpl, STm.siteTmpl, Option.isNone_iff_eq_none.mp h]

/-- A site with candidates whose keys read the cells of `C` only has a value that reads only the
key of the site and the cells of `C`. -/
theorem eval_candTmpl_of_cand (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (hcand : ∀ a i j cs, cand a i j = some cs → ∀ c ∈ cs, ∃ k : STm N F (CRef C), c.key = liftC k)
    (a : A.Act) (i : A.Ix a) (j : ℕ) (h : noCand cand a i j = false) (ν : NameVal N)
    (inp : SqMsg F) (ρ₁ ρ₂ : CRef C.withTbl ⊕ Bool → SqMsg F)
    (h1 : ρ₁ (.inr false) = ρ₂ (.inr false))
    (h2 : ∀ r, ρ₁ (.inl (CellSig.embRef r)) = ρ₂ (.inl (CellSig.embRef r))) :
    (candTmpl d cand a i j).eval ν inp ρ₁ = (candTmpl d cand a i j).eval ν inp ρ₂ := by
  unfold noCand at h
  cases hc : cand a i j with
  | none => simp [hc] at h
  | some cs =>
    simp only [candTmpl, STm.siteTmpl, hc]
    exact eval_candVal_congr d cs (hcand a i j cs hc) _ ν inp ρ₁ ρ₂
      (d.eval_siteAns_congr _ _ _ _ _ _) h1 h2

/-- The updates of `roUpdsV` and the updates with the withdrawn values upserted agree in value
and site number, and their final tables are related at `K`, under the conditions of
`eval_roizeV_wd`. -/
theorem roUpds_wd (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (wd : (a : A.Act) → A.Ix a → ℕ → Bool)
    (hcand : ∀ a i j cs, cand a i j = some cs → ∀ c ∈ cs, ∃ k : STm N F (CRef C), c.key = liftC k)
    (a : A.Act) (i : A.Ix a) (K : Set (SqMsg F)) (ν : NameVal N) (inp : SqMsg F)
    (ρ ρ' : CRef C.withTbl → SqMsg F) (hρ : ∀ r, ρ (CellSig.embRef r) = ρ' (CellSig.embRef r))
    (L : List (CRef C)) :
    ∀ st st' : ℕ × STm N F (CRef C.withTbl), st.1 = st'.1 →
      ∀ l l', st.2.eval ν inp ρ = tblMsg l → st'.2.eval ν inp ρ' = tblMsg l' → TblRel K l l' →
      P.updsKeys d cand a i (wd a i) ν inp ρ L st ⊆ K →
      Disjoint (P.updsKeys d cand a i (noCand cand a i) ν inp ρ L st) K →
      (∀ r, ((P.roUpdsV d cand a i L st).1 r).map (·.eval ν inp ρ) =
          ((P.roUpdsOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i L st').1
            r).map (·.eval ν inp ρ')) ∧
        (P.roUpdsV d cand a i L st).2.1 =
          (P.roUpdsOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i L st').2.1 ∧
        ∃ l₁ l₁', (P.roUpdsV d cand a i L st).2.2.eval ν inp ρ = tblMsg l₁ ∧
          (P.roUpdsOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i L
            st').2.2.eval ν inp ρ' = tblMsg l₁' ∧
          TblRel K l₁ l₁' := by
  induction L with
  | nil => exact fun st st' h1 l l' h2 h2' hl _ _ => ⟨fun _ => rfl, h1, l, l', h2, h2', hl⟩
  | cons r rs ih =>
    intro st st' h1 l l' h2 h2' hl hW hN
    cases hu : P.upd a i r with
    | none =>
      simp only [updsKeys, hu] at hW hN
      simpa [roUpdsV_cons, roUpdsOf, hu] using ih st st' h1 l l' h2 h2' hl hW hN
    | some u =>
      simp only [updsKeys, hu, Set.union_subset_iff, Set.disjoint_union_left] at hW hN
      obtain ⟨e1, c1, l₁, l₁', t1, t1', r1⟩ := STm.eval_roizeV_wd d _ (wdSite d wd a i) _
        (wd a i) (noCand cand a i) K ν inp ρ ρ' hρ (fun j hj => by simp [wdSite, hj])
        (fun j => d.eval_siteAns_congr _ j ν inp ρ ρ')
        (fun j h => candTmpl_of_noCand d cand a i j h)
        (fun j h => eval_candTmpl_of_cand d cand hcand a i j h ν inp) u st st' h1 l l' h2 h2' hl
        hW.1 hN.1
      obtain ⟨hf, c2, rest⟩ := ih _ _ c1 l₁ l₁' t1 t1' r1 hW.2 hN.2
      simp only [roUpdsV_cons, roUpdsOf, hu]
      refine ⟨fun r' => ?_, c2, rest⟩
      by_cases hr : r' = r
      · simp [hr, e1]
      · simp [hr, hf r']

/-- **The threads of an instance with withdrawn entries.** When the keys of the withdrawn sites
of `(a, i)` are in `K` and the keys of its sites without candidates are not, from cell values
that agree on the cells of `C` and tables related at `K`, the threads of `(a, i)` in `roNamed`
and in `roWithdrawn` agree in the values of the condition, the output and the updates, and their
final tables are related at `K`. -/
theorem roThread_wd (P : SqProtoS N F A C) (d : ROSpot N F A q) (cand : ROCandMap N F A C q)
    (wd : (a : A.Act) → A.Ix a → ℕ → Bool)
    (hcand : ∀ a i j cs, cand a i j = some cs → ∀ c ∈ cs, ∃ k : STm N F (CRef C), c.key = liftC k)
    (a : A.Act) (i : A.Ix a) (K : Set (SqMsg F)) (ν : NameVal N) (inp : SqMsg F)
    (ρ ρ' : CRef C.withTbl → SqMsg F) (hρ : ∀ r, ρ (CellSig.embRef r) = ρ' (CellSig.embRef r))
    (hW : P.instKeys d cand a i (wd a i) ν inp ρ ⊆ K)
    (hN : Disjoint (P.instKeys d cand a i (noCand cand a i) ν inp ρ) K)
    (l l' : List (SqMsg F × SqMsg F)) (hT : ρ C.roTbl = tblMsg l) (hT' : ρ' C.roTbl = tblMsg l')
    (hl : TblRel K l l') :
    (P.roThreadV d cand a i).1.1.eval ν inp ρ =
        (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).1.1.eval ν inp
          ρ' ∧
      (P.roThreadV d cand a i).1.2.1.eval ν inp ρ =
        (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).1.2.1.eval ν
          inp ρ' ∧
      (∀ r, ((P.roThreadV d cand a i).1.2.2 r).map (·.eval ν inp ρ) =
          ((P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).1.2.2
            r).map (·.eval ν inp ρ')) ∧
      ∃ l₁ l₁', (P.roThreadV d cand a i).2.2.eval ν inp ρ = tblMsg l₁ ∧
        (P.roThreadOf (STm.roizeV d (wdSite d wd a i) (candTmpl d cand a i)) a i).2.2.eval ν inp
          ρ' = tblMsg l₁' ∧ TblRel K l₁ l₁' := by
  simp only [instKeys, Set.union_subset_iff, Set.disjoint_union_left] at hW hN
  have hs : ∀ j, wd a i j = false →
      d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) j = wdSite (C := C) d wd a i j :=
    fun j hj => by simp [wdSite, hj]
  have hcl : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) j).eval ν inp ρ =
      (d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) j).eval ν inp ρ' :=
    fun j => d.eval_siteAns_congr _ j ν inp ρ ρ'
  have hnc : ∀ j, noCand cand a i j = true →
      candTmpl d cand a i j = STm.tblVal (d.cap + 1) (.var (.inr true)) (.var (.inr false)) :=
    fun j h => candTmpl_of_noCand d cand a i j h
  have hval : ∀ j, noCand cand a i j = false → ∀ ρ₁ ρ₂ : CRef C.withTbl ⊕ Bool → SqMsg F,
      ρ₁ (.inr false) = ρ₂ (.inr false) →
      (∀ r, ρ₁ (.inl (CellSig.embRef r)) = ρ₂ (.inl (CellSig.embRef r))) →
      (candTmpl d cand a i j).eval ν inp ρ₁ = (candTmpl d cand a i j).eval ν inp ρ₂ :=
    fun j h => eval_candTmpl_of_cand d cand hcand a i j h ν inp
  obtain ⟨e1, c1, l₁, l₁', t1, t1', r1⟩ := STm.eval_roizeV_wd d _ (wdSite d wd a i) _ (wd a i)
    (noCand cand a i) K ν inp ρ ρ' hρ hs hcl hnc hval (P.cond a i) (0, .var C.roTbl)
    (0, .var C.roTbl) rfl l l' hT hT' hl hW.1.1 hN.1.1
  obtain ⟨e2, c2, l₂, l₂', t2, t2', r2⟩ := STm.eval_roizeV_wd d _ (wdSite d wd a i) _ (wd a i)
    (noCand cand a i) K ν inp ρ ρ' hρ hs hcl hnc hval (P.out a i) _ _ c1 l₁ l₁' t1 t1' r1
    hW.1.2 hN.1.2
  obtain ⟨f3, -, rest⟩ := P.roUpds_wd d cand wd hcand a i K ν inp ρ ρ' hρ _ _ _ c2 l₂ l₂' t2 t2'
    r2 hW.2 hN.2
  exact ⟨e1, e2, f3, rest⟩

end SqProtoS

open Classical in
/-- **Withdrawal of table entries.** If the withdrawal formula holds in `P.roNamed d cand` with
error `δ`, then `P.roNamed d cand` and `P.roWithdrawn d cand wd`, which upserts `false` at the
withdrawn sites, are equivalent with bound `δ`, when the keys of the candidates read the cells of
`P` only. -/
theorem ro_withdraw_ruleS {A : ActSig} {C : CellSig} {q : ℕ} (P : SqProtoS N F A C)
    (d : ROSpot N F A q) (cand : ROCandMap N F A C q) (wd : (a : A.Act) → A.Ix a → ℕ → Bool)
    (hcand : ∀ a i j cs, cand a i j = some cs → ∀ c ∈ cs,
      ∃ k : STm N F (CRef C), c.key = SqProtoS.liftC k)
    {δ : SqBound F (A.withRO q)} (hc : SqHoldsHS (P.roNamed d cand) (P.wdFml d cand wd) δ) :
    Indist (P.roNamed d cand).sysS (P.roWithdrawn d cand wd).sysS δ := by
  refine SqProtoS.indist_of_holds_relHist
    (fun ν h w w' => (∀ r : CRef C, (P.roNamed d cand).cellVal ν w (CellSig.embRef r) =
        (P.roWithdrawn d cand wd).cellVal ν w' (CellSig.embRef r)) ∧
      ∃ l l', (P.roNamed d cand).cellVal ν w C.roTbl = tblMsg l ∧
        (P.roWithdrawn d cand wd).cellVal ν w' C.roTbl = tblMsg l' ∧
        TblRel (P.wdKeys d cand wd ν h) l l')
    (P.wdEv d cand wd) rfl (fun ν => ⟨fun r => rfl, [], [], rfl, rfl, List.Forall₂.nil⟩) ?_ ?_ hc
  · rintro ν h x hx ⟨hcells, l, l', h1, h2, hl⟩
    refine ⟨hcells, l, l', h1, h2, ?_⟩
    simpa [SqProtoS.wdKeys, hx] using hl
  · rintro ν h ⟨a | u, i, inp⟩ hψ ⟨hcells, l, l', hT, hT', hl⟩
    · have hψ' := of_decide_eq_true hψ
      simp only [SqProtoS.evKeys] at hψ'
      obtain ⟨e1, e2, f3, l₁, l₁', t1, t1', r1⟩ := P.roThread_wd d cand wd hcand a i
        (P.wdKeys d cand wd ν h ∪ P.instKeys d cand a i (wd a i) ν inp
          ((P.roNamed d cand).cellVal ν ((P.roNamed d cand).storeOf ν h)))
        ν inp _ _ hcells Set.subset_union_right hψ' l l' hT hT' (hl.mono Set.subset_union_left)
      refine ⟨?_, fun _ => ⟨e2, fun o => ⟨fun r => ?_, l₁, l₁', ?_, ?_, ?_⟩⟩⟩
      · change ((P.roThreadV d cand a i).1.1.eval ν inp _).isTrue =
          ((P.roThreadOf (STm.roizeV d (SqProtoS.wdSite d wd a i)
            (SqProtoS.candTmpl d cand a i)) a i).1.1.eval ν inp _).isTrue
        rw [e1]
      · have hr := f3 r
        rcases h1 : (P.roThreadV d cand a i).1.2.2 r with _ | t <;>
          rcases h2 :
            (P.roThreadOf (STm.roizeV d (SqProtoS.wdSite d wd a i)
              (SqProtoS.candTmpl d cand a i)) a i).1.2.2 r with _ | t' <;>
          rw [h1, h2] at hr
        · rw [SqProtoS.cellVal_updStore_none _ _ _ _ _ _ _ h1,
            SqProtoS.cellVal_updStore_none _ _ _ _ _ _ _ h2]
          exact hcells r
        · simp at hr
        · simp at hr
        · rw [SqProtoS.cellVal_updStore_some _ _ _ _ _ _ _ _ h1,
            SqProtoS.cellVal_updStore_some _ _ _ _ _ _ _ _ h2]
          simpa using hr
      · rw [SqProtoS.cellVal_updStore_some _ _ _ _ _ _ C.roTbl _ rfl]
        exact t1
      · rw [SqProtoS.cellVal_updStore_some _ _ _ _ _ _ C.roTbl _ rfl]
        exact t1'
      · simpa [SqProtoS.wdKeys, SqProtoS.evKeys] using r1
    · have hψ' : inp ∉ P.wdKeys d cand wd ν h := of_decide_eq_true hψ
      obtain ⟨l₁, l₁', u1, u1', r1⟩ := STm.eval_tblUpsert_rel ν inp
        ((P.roNamed d cand).cellVal ν ((P.roNamed d cand).storeOf ν h))
        ((P.roWithdrawn d cand wd).cellVal ν ((P.roWithdrawn d cand wd).storeOf ν h))
        (P.wdKeys d cand wd ν h) d.cap (.var C.roTbl) .input (d.siteAns (.inr i) 0)
        (.var C.roTbl) .input (d.siteAns (.inr i) 0) l l' hT hT' hl rfl
        (fun _ => d.eval_siteAns_congr _ _ _ _ _ _)
      refine ⟨rfl, fun _ => ⟨?_, fun o => ⟨fun r => ?_, l₁, l₁', ?_, ?_, ?_⟩⟩⟩
      · exact STm.eval_tblVal_rel ν inp _ _ _ _ _ _ _ _ l₁ l₁' u1 u1' r1 rfl hψ'
      · rw [SqProtoS.cellVal_updStore_none _ _ _ _ _ _ _ rfl,
          SqProtoS.cellVal_updStore_none _ _ _ _ _ _ _ rfl]
        exact hcells r
      · rw [SqProtoS.cellVal_updStore_some _ _ _ _ _ _ C.roTbl _ rfl]
        exact u1
      · rw [SqProtoS.cellVal_updStore_some _ _ _ _ _ _ C.roTbl _ rfl]
        exact u1'
      · simpa [SqProtoS.wdKeys, SqProtoS.evKeys] using r1

end CatCrypt.Crypto.SquirrelLogic

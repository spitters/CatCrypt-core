/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.SignedDHInvariants
public import CatCryptCore.Crypto.Constructions.ECBCPRF

/-!
# Signed Diffie–Hellman: the DDH hop for a pair of slots

For an initiator slot `i` and a responder slot `r`, the reduction
`ddhReduction mode ns i r A` receives a triple `(X, Y, Z)`, samples the long-term
coins and all session coins, uses `X` and `Y` as the ephemeral shares of slots `i`
and `r`, and runs the challenger of the real game with every key of slot `i` or
`r` replaced by `Z`. It runs `A` once, signs with the long-term keys it generated,
and outputs the bit of `A` conjoined with freshness, the matching
`pairE i r` of the final state, and distinctness of the shares.

The challengers of the game and of the reduction agree on every transition into
a state where `possible` holds for the pair (`stepResult_agree`); `possible` can
only be lost, and every reachable fresh state with `pairE i r` satisfies it. So
the probabilities of the event `b' ∧ fresh ∧ pairE i r ∧ distinct shares` agree
(`run_event_eq`). With `Z = g^{xy}` this is the event in the real game, with `Z`
uniform it is the event in the random game, where the uniform test key plays `Z`.

## Main definitions

* `reqDist` — the distribution of the signature in a transition
* `ddhEnv` — the environment of the reduction
* `pairDist` — the output distribution of the game restricted to the pair
* `ddhReduction` — the DDH distinguisher

## Main results

* `stepResult_agree` — the transitions of two environments that differ only in
  keys of slots `i` and `r` agree into states where `possible` holds
* `run_event_eq` — the event probabilities of the runs agree
* `pairDist_true_eq_bind`, `pairDist_false_eq_bind` — the restricted games are the
  DDH games with the reduction
* `pairDist_dist_eq_DDH` — the distance of the restricted games is the DDH
  advantage of the reduction
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

variable {Pty : Type} [DecidableEq Pty] {cg : CyclicGroupDef} {PK SK Sig : Type}
  [Inhabited Sig] {S : PSigScheme (SigMsg Pty cg.G) PK SK Sig}

local notation "SP" => sdhProtocol cg S

/-- The distribution of the signature produced in the transition on `d`. -/
noncomputable def reqDist (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig)
    (g : GState SP) : Query SP → PMF (Option Sig)
  | .send k m =>
    match sendReq e g k m with
    | none => PMF.pure none
    | some (p, μ) => (sgn p μ).map some
  | _ => PMF.pure none

theorem sdhOracle_eq_map (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig)
    (g : GState SP) (d : Query SP) :
    sdhOracle e sgn g d = (reqDist e sgn g d).map (stepResult e g d) := by
  cases d with
  | send k m =>
    unfold sdhOracle reqDist
    dsimp only
    rcases h : sendReq e g k m with _ | ⟨p, μ⟩
    · erw [PMF.pure_map]; rfl
    · erw [PMF.map_comp]; rfl
  | newSession o p r =>
    show PMF.pure _ = PMF.map _ (PMF.pure none)
    erw [PMF.pure_map]; rfl
  | reveal k =>
    show PMF.pure _ = PMF.map _ (PMF.pure none)
    erw [PMF.pure_map]; rfl
  | corrupt p =>
    show PMF.pure _ = PMF.map _ (PMF.pure none)
    erw [PMF.pure_map]; rfl
  | test k =>
    show PMF.pure _ = PMF.map _ (PMF.pure none)
    erw [PMF.pure_map]; rfl

/-- The answer to a Test query on the session `s` in slot `k`. -/
def testAns (e : Env cg S) (k : ℕ) (s : Session SP) : cg.G := if e.b then e.ky k s else e.tk

theorem stepResult_snd_eq (e₁ e₂ : Env cg S) (hns : e₁.ns = e₂.ns) (hpk : e₁.pk = e₂.pk)
    (hsh : e₁.sh = e₂.sh) (g : GState SP) (d : Query SP) (σ' : Option Sig) :
    (stepResult e₁ g d σ').2 = (stepResult e₂ g d σ').2 := by
  cases d with
  | newSession o p r => simp only [stepResult, newFin, hns, hsh]
  | send k m => simp only [stepResult, sendFin, hpk, hsh]
  | reveal k =>
    simp only [stepResult, revealFin]
    cases g.sessions[k]? with
    | none => rfl
    | some s =>
      obtain ⟨o, p, role, st, status, rv, pc⟩ := s
      cases status <;> rfl
  | corrupt p => rfl
  | test k =>
    simp only [stepResult, testFin]
    cases g.tested <;> cases g.sessions[k]? <;> try rfl
    rename_i s
    obtain ⟨o, p, role, st, status, rv, pc⟩ := s
    cases status <;> rfl

/-- Two environments with the same slots, public keys, corruption answers and
shares, whose keys agree outside the slots `i` and `r`, and whose Test answers
agree on the sessions of slots `i` and `r` that satisfy `possIb` and `possRb`,
have the same transitions into every state where `possible` holds. -/
theorem stepResult_agree (e₁ e₂ : Env cg S) (i r : ℕ) (hns : e₁.ns = e₂.ns)
    (hpk : e₁.pk = e₂.pk) (hsk : e₁.sk = e₂.sk) (hsh : e₁.sh = e₂.sh)
    (hky : ∀ k s, k ≠ i → k ≠ r → e₁.ky k s = e₂.ky k s)
    (hti : ∀ s sid, s.status = .accepted sid → possIb e₁.sh r s = true →
      testAns e₁ i s = testAns e₂ i s)
    (htr : ∀ s sid, s.status = .accepted sid → possRb e₁.sh i s = true →
      testAns e₁ r s = testAns e₂ r s)
    (g : GState SP) (d : Query SP) (σ' : Option Sig)
    (hp : possible e₁.sh i r (stepResult e₁ g d σ').2 = true) :
    stepResult e₁ g d σ' = stepResult e₂ g d σ' := by
  cases d with
  | newSession o p role => simp only [stepResult, newFin, hns, hsh]
  | send k m => simp only [stepResult, sendFin, hpk, hsh]
  | corrupt p => simp only [stepResult, corruptFin, hsk]
  | reveal k =>
    simp only [stepResult, revealFin] at hp ⊢
    cases hk : g.sessions[k]? with
    | none => rfl
    | some s =>
      simp only [hk] at hp ⊢
      cases hs : s.status with
      | running => rfl
      | rejected => rfl
      | accepted sid =>
        simp only [hs] at hp ⊢
        by_cases hki : k = i
        · subst hki
          exfalso
          unfold possible at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨⟨-, hi⟩, -⟩ := hp
          have hl : k < g.sessions.length := (List.getElem?_eq_some_iff.mp hk).1
          have h2 := possIb_reveal e₁.sh r s sid hs
          simp only [hs] at h2
          simp [hl, optB, h2] at hi
        by_cases hkr : k = r
        · subst hkr
          exfalso
          unfold possible at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨-, hr⟩ := hp
          have hl : k < g.sessions.length := (List.getElem?_eq_some_iff.mp hk).1
          have h2 := possRb_reveal e₁.sh i s sid hs
          simp only [hs] at h2
          simp [hl, optB, h2] at hr
        rw [hky k _ hki hkr]
  | test k =>
    simp only [stepResult, testFin] at hp ⊢
    cases ht : g.tested with
    | some t => rfl
    | none =>
      cases hk : g.sessions[k]? with
      | none => rfl
      | some s =>
        simp only [ht, hk] at hp ⊢
        cases hs : s.status with
        | running => rfl
        | rejected => rfl
        | accepted sid =>
          simp only [hs] at hp ⊢
          unfold possible at hp
          simp only [Bool.and_eq_true] at hp
          obtain ⟨⟨htk, hi⟩, hr⟩ := hp
          by_cases hki : k = i
          · subst hki
            rw [hk] at hi
            have := hti s sid hs hi
            simp only [testAns] at this
            rw [this]
          by_cases hkr : k = r
          · subst hkr
            rw [hk] at hr
            have := htr s sid hs hr
            simp only [testAns] at this
            rw [this]
          simp [optB, hki, hkr] at htk

omit [DecidableEq Pty] in
theorem reqDist_congr (e₁ e₂ : Env cg S) (hpk : e₁.pk = e₂.pk) (hsh : e₁.sh = e₂.sh)
    (sgn : Pty → SigMsg Pty cg.G → PMF Sig) (g : GState SP) (d : Query SP) :
    reqDist e₁ sgn g d = reqDist e₂ sgn g d := by
  cases d with
  | send k m => simp only [reqDist, sendReq, hpk, hsh]
  | _ => rfl

theorem toOuterMeasure_congr_support {α : Type} (p : PMF α) (A B : Set α)
    (h : ∀ x ∈ p.support, (x ∈ A ↔ x ∈ B)) : p.toOuterMeasure A = p.toOuterMeasure B := by
  classical
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · by_cases hA : x ∈ A
    · simp [Set.indicator, hA, (h x hx).mp hA]
    · have hB : x ∉ B := fun hB => hA ((h x hx).mpr hB)
      simp [Set.indicator, hA, hB]
  · simp [Set.indicator, (PMF.apply_eq_zero_iff p x).mpr hx]

/-- The flag of the pair `(i, r)`: `possible` fails in the next state. -/
def pairBad (sh : ℕ → cg.G) (i r : ℕ) :
    GState SP → Query SP → Reply SP → GState SP → Bool :=
  fun _ _ _ t' => !possible sh i r t'

/-- On the runs of the flagged challenger, `Reach` holds and a set flag means that
`possible` fails. -/
theorem run_flag_inv (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig) (i r : ℕ)
    (A : OracleAdv (Query SP) (Reply SP) Bool) :
    ∀ x ∈ (OracleAdv.run (OracleAdv.withFlag (sdhOracle e sgn) (pairBad e.sh i r)) A
      (GState.init SP, false)).support,
      Reach e.sh x.2.1 ∧ (x.2.2 = true → possible e.sh i r x.2.1 = false) := by
  refine OracleAdv.run_support_inv _
    (fun s : GState SP × Bool => Reach e.sh s.1 ∧ (s.2 = true → possible e.sh i r s.1 = false))
    ?_ A _ ⟨reach_init e.sh, fun h => absurd h (by simp)⟩
  intro s d y ⟨hR, hF⟩ hy
  simp only [OracleAdv.withFlag, PMF.support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨σ', rfl⟩ := sdhOracle_support e sgn s.1 d z hz
  refine ⟨(reach_stepResult e s.1 hR d σ').1, fun hf => ?_⟩
  simp only [Bool.or_eq_true, pairBad, Bool.not_eq_true'] at hf
  rcases hf with hf | hf
  · have := hF hf
    by_contra hp
    simp only [Bool.not_eq_false] at hp
    rw [possible_of_stepResult e i r s.1 d σ' hp] at this
    exact absurd this (by simp)
  · exact hf

/-- **Event agreement for the pair `(i, r)`.** Under the hypotheses of
`stepResult_agree`, the runs of `A` against the two challengers give the same
probability to the event `b' ∧ fresh ∧ pairE i r`. -/
theorem run_event_eq (e₁ e₂ : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig) (i r : ℕ)
    (hns : e₁.ns = e₂.ns) (hpk : e₁.pk = e₂.pk) (hsk : e₁.sk = e₂.sk) (hsh : e₁.sh = e₂.sh)
    (hky : ∀ k s, k ≠ i → k ≠ r → e₁.ky k s = e₂.ky k s)
    (hti : ∀ s sid, s.status = .accepted sid → possIb e₁.sh r s = true →
      testAns e₁ i s = testAns e₂ i s)
    (htr : ∀ s sid, s.status = .accepted sid → possRb e₁.sh i s = true →
      testAns e₁ r s = testAns e₂ r s)
    (mode : FreshMode) (A : OracleAdv (Query SP) (Reply SP) Bool) :
    (OracleAdv.run (sdhOracle e₁ sgn) A (GState.init SP)).toOuterMeasure
        {x | x.1 = true ∧ fresh mode x.2 = true ∧ pairE i r x.2} =
      (OracleAdv.run (sdhOracle e₂ sgn) A (GState.init SP)).toOuterMeasure
        {x | x.1 = true ∧ fresh mode x.2 = true ∧ pairE i r x.2} := by
  set bad := pairBad (S := S) e₁.sh i r
  have hmap : ∀ e : Env cg S, e.sh = e₁.sh →
      (OracleAdv.run (sdhOracle e sgn) A (GState.init SP)).toOuterMeasure
          {x | x.1 = true ∧ fresh mode x.2 = true ∧ pairE i r x.2} =
        (OracleAdv.run (OracleAdv.withFlag (sdhOracle e sgn) bad) A
          (GState.init SP, false)).toOuterMeasure
          {x | x.2.2 = false ∧ (x.1 = true ∧ fresh mode x.2.1 = true ∧ pairE i r x.2.1)} := by
    intro e he
    rw [← OracleAdv.run_withFlag_map (sdhOracle e sgn) bad A (GState.init SP, false),
      PMF.toOuterMeasure_map_apply]
    refine toOuterMeasure_congr_support _ _ _ fun x hx => ?_
    have hbad : bad = pairBad (S := S) e.sh i r := by rw [he]
    rw [hbad] at hx
    obtain ⟨hR, hF⟩ := run_flag_inv e sgn i r A x hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, id, Prod.map_snd]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h1, h2, h3⟩
      cases hf : x.2.2
      · rfl
      · have := hF hf
        rw [possible_of_fresh_pairE e.sh mode i r x.2.1 hR h3 h2] at this
        exact absurd this (by simp)
    · rintro ⟨-, h⟩
      exact h
  rw [hmap e₁ rfl, hmap e₂ hsh.symm]
  refine OracleAdv.run_flag_event_eq _ _ (OracleAdv.withFlag_sticky _ _)
    (OracleAdv.withFlag_sticky _ _) ?_ A _ (fun a t => a = true ∧ fresh mode t = true ∧ pairE i r t)
  intro s d rp t'
  obtain ⟨t, f⟩ := s
  simp only [OracleAdv.withFlag, sdhOracle_eq_map, PMF.map_comp, PMF.map_apply]
  rw [reqDist_congr e₁ e₂ hpk hsh sgn t d]
  refine tsum_congr fun σ' => ?_
  have key : ∀ (e e' : Env cg S), e.sh = e₁.sh → e'.sh = e₁.sh → e.ns = e'.ns → e.pk = e'.pk →
      e.sk = e'.sk →
      (∀ k s, k ≠ i → k ≠ r → e.ky k s = e'.ky k s) →
      (∀ s sid, s.status = .accepted sid → possIb e₁.sh r s = true →
        testAns e i s = testAns e' i s) →
      (∀ s sid, s.status = .accepted sid → possRb e₁.sh i s = true →
        testAns e r s = testAns e' r s) →
      (rp, t', false) = (Function.comp (fun x => (x.1, x.2, f || bad t d x.1 x.2))
        (stepResult e t d)) σ' →
      (rp, t', false) = (Function.comp (fun x => (x.1, x.2, f || bad t d x.1 x.2))
        (stepResult e' t d)) σ' := by
    intro e e' he he' hn hp hs hk hti' htr' h
    simp only [Function.comp_apply, Prod.mk.injEq] at h ⊢
    have hfb := (Bool.or_eq_false_iff.mp h.2.2.symm).2
    have hposs : possible e.sh i r (stepResult e t d σ').2 = true := by
      simpa [bad, pairBad, he] using hfb
    have := stepResult_agree e e' i r hn hp hs (he.trans he'.symm) hk
      (by rw [he]; exact hti') (by rw [he]; exact htr') t d σ' hposs
    rw [← this]
    exact h
  by_cases h₁ : (rp, t', false) = (Function.comp (fun x => (x.1, x.2, f || bad t d x.1 x.2))
      (stepResult e₁ t d)) σ'
  · have h₂ := key e₁ e₂ rfl hsh.symm hns hpk hsk hky hti htr h₁
    rw [ite_eq_left h₁, ite_eq_left h₂]
  · have h₂ : ¬ (rp, t', false) = (Function.comp (fun x => (x.1, x.2, f || bad t d x.1 x.2))
        (stepResult e₂ t d)) σ' := fun h₂ =>
      h₁ (key e₂ e₁ hsh.symm rfl hns.symm hpk.symm hsk.symm
        (fun k s h h' => (hky k s h h').symm) (fun s sid hs hp => (hti s sid hs hp).symm)
        (fun s sid hs hp => (htr s sid hs hp).symm) h₂)
    rw [ite_eq_right h₁, ite_eq_right h₂]

/-! ## The reduction and the coupling of coins -/

section Reduction

variable [Fintype Pty]

omit [DecidableEq Pty] [Inhabited Sig] in
/-- The probability of `true` in a Boolean distribution is the probability of the
preimage of `true`. -/
theorem map_apply_true {α : Type} (p : PMF α) (f : α → Bool) :
    (p.map f) true = p.toOuterMeasure {x | f x = true} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem uniform_bind_update₂ {ι R β : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    [Nonempty R] (i r : ι) (F : (ι → R) → PMF β) :
    (PMF.uniformFintype (ι → R)).bind F =
      (PMF.uniformFintype (ι → R)).bind fun f => (PMF.uniformFintype R).bind fun a =>
        (PMF.uniformFintype R).bind fun b => F (Function.update (Function.update f i a) r b) := by
  conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update r]
  rw [PMF.bind_bind]
  simp only [PMF.bind_map]
  conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update i]
  rw [PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem fin_update₂_apply {ns : ℕ} {R : Type} (i r : Fin ns) (hir : i ≠ r) (rs : Fin ns → R)
    (a b : R) (k : ℕ) (hk : k < ns) :
    Function.update (Function.update rs i a) r b ⟨k, hk⟩ =
      if k = i.val then a else if k = r.val then b else rs ⟨k, hk⟩ := by
  have hir' : i.val ≠ r.val := fun h => hir (Fin.ext h)
  simp only [Function.update_apply, Fin.ext_iff]
  by_cases hki : k = i.val <;> by_cases hkr : k = r.val <;> simp_all

omit [DecidableEq Pty] [Fintype Pty] in
theorem rsAt_update₂ {ns : ℕ} (i r : Fin ns) (hir : i ≠ r) (rs : Fin ns → cg.S) (a b : cg.S)
    (k : ℕ) :
    rsAt (P := SP) (Function.update (Function.update rs i a) r b) k =
      if k = i.val then a else if k = r.val then b else rsAt (P := SP) rs k := by
  unfold rsAt
  by_cases hk : k < ns
  · rw [dite_eq_left hk, dite_eq_left hk]
    exact fin_update₂_apply i r hir rs a b k hk
  · have hi : k ≠ i.val := fun h => hk (h ▸ i.isLt)
    have hr : k ≠ r.val := fun h => hk (h ▸ r.isLt)
    rw [dite_eq_right hk, dite_eq_right hk, ite_eq_right hi, ite_eq_right hr]

variable (cg S)

/-- The environment of the DDH reduction for slots `i` and `r` on the triple
`(X, Y, Z)`, long-term coins `kr` and session coins `rs`: the shares of `i` and `r`
are `X` and `Y`, and the keys of `i` and `r` are `Z`. -/
noncomputable def ddhEnv (ns : ℕ) (i r : Fin ns) (X Y Z : cg.G) (kr : Pty → S.KR)
    (rs : Fin ns → cg.S) : Env cg S where
  ns := ns
  b := true
  pk := pkOf (P := SP) kr
  sk := skOf (P := SP) kr
  sh k := if k = i.val then X else if k = r.val then Y else cg.exp (rsAt (P := SP) rs k)
  ky k s := if k = i.val ∨ k = r.val then Z else sessionKey (P := SP) kr rs k s
  tk := Z

open Classical in
/-- The output distribution of the game with bit `b` restricted to the matching of
slots `i` and `r` around the tested session and to distinct session coins. -/
noncomputable def pairDist (mode : FreshMode) (ns : ℕ) (b : Bool) (i r : Fin ns)
    (A : AKEAdversary SP) : PMF Bool :=
  (PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
  (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
  (PMF.uniformFintype cg.G).bind fun K =>
    (OracleAdv.run (oracle ns b kr rs K) (A (pkOf kr)) (GState.init SP)).map fun x =>
      decide (x.1 = true ∧ fresh mode x.2 = true ∧ pairE i.val r.val x.2 ∧
        Function.Injective rs)

open Classical in
/-- The output distribution of the DDH reduction on `(X, Y, Z)`. -/
noncomputable def ddhDist (mode : FreshMode) (ns : ℕ) (i r : Fin ns) (A : AKEAdversary SP)
    (X Y Z : cg.G) : PMF Bool :=
  (PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
  (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
    (OracleAdv.run (sdhOracle (ddhEnv cg S ns i r X Y Z kr rs) (honestSign cg S kr))
        (A (pkOf kr)) (GState.init SP)).map fun x =>
      decide (x.1 = true ∧ fresh mode x.2 = true ∧ pairE i.val r.val x.2 ∧
        Function.Injective fun k : Fin ns => (ddhEnv cg S ns i r X Y Z kr rs).sh k)

/-- **The DDH reduction for slots `i` and `r`.** On `(X, Y, Z)` it samples the
long-term coins of all parties and the coins of all sessions, runs `A` once against
the challenger of the real game in which the shares of slots `i` and `r` are `X`
and `Y` and every key of these slots is `Z`, signs with the keys it generated, and
outputs the bit of `A` conjoined with freshness, `pairE i r` and distinct shares. -/
noncomputable def ddhReduction (mode : FreshMode) (ns : ℕ) (i r : Fin ns)
    (A : AKEAdversary SP) : cg.G × cg.G × cg.G → SPComp Bool :=
  fun t => liftPMF (ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)

variable {cg S}

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem prTrue_DDH_real_bind (D : cg.G × cg.G × cg.G → PMF Bool) :
    prTrue (SPComp.bind cg.DDH_real fun t => liftPMF (D t)) Heap.empty =
      ((PMF.uniformFintype cg.S).bind fun a => (PMF.uniformFintype cg.S).bind fun b =>
        D (cg.exp a, cg.exp b, cg.exp (a * b))) true := by
  have : SPComp.bind cg.DDH_real (fun t => liftPMF (D t)) =
      liftPMF ((PMF.uniformFintype cg.S).bind fun a => (PMF.uniformFintype cg.S).bind fun b =>
        D (cg.exp a, cg.exp b, cg.exp (a * b))) := by
    funext h
    simp only [CyclicGroupDef.DDH_real, SPComp.bind_assoc, SPComp.pure_bind, sample_eq_liftPMF]
    rw [liftPMF_bind_apply]
    change _ = PMF.map (fun a => some (a, h)) _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [liftPMF_bind_apply, PMF.map_bind]
    rfl
  rw [this, prTrue_liftPMF]

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem prTrue_DDH_ideal_bind (D : cg.G × cg.G × cg.G → PMF Bool) :
    prTrue (SPComp.bind cg.DDH_ideal fun t => liftPMF (D t)) Heap.empty =
      ((PMF.uniformFintype cg.S).bind fun a => (PMF.uniformFintype cg.S).bind fun b =>
        (PMF.uniformFintype cg.S).bind fun c => D (cg.exp a, cg.exp b, cg.exp c)) true := by
  have : SPComp.bind cg.DDH_ideal (fun t => liftPMF (D t)) =
      liftPMF ((PMF.uniformFintype cg.S).bind fun a => (PMF.uniformFintype cg.S).bind fun b =>
        (PMF.uniformFintype cg.S).bind fun c => D (cg.exp a, cg.exp b, cg.exp c)) := by
    funext h
    simp only [CyclicGroupDef.DDH_ideal, SPComp.bind_assoc, SPComp.pure_bind, sample_eq_liftPMF]
    rw [liftPMF_bind_apply]
    change _ = PMF.map (fun a => some (a, h)) _
    rw [PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    rw [liftPMF_bind_apply, PMF.map_bind]
    refine congrArg _ (funext fun b => ?_)
    rw [liftPMF_bind_apply, PMF.map_bind]
    rfl
  rw [this, prTrue_liftPMF]

omit [DecidableEq Pty] [Fintype Pty] in
theorem gameEnv_sh_eq (ns : ℕ) (b : Bool) (i r : Fin ns) (hir : i ≠ r) (kr : Pty → S.KR)
    (rs : Fin ns → cg.S) (x y : cg.S) (K Z : cg.G) :
    (gameEnv cg S ns b kr (Function.update (Function.update rs i x) r y) K).sh =
      (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) Z kr rs).sh := by
  funext k
  simp only [gameEnv, ddhEnv]
  rw [rsAt_update₂ i r hir rs x y k]
  split_ifs <;> rfl

omit [DecidableEq Pty] [Fintype Pty] in
theorem gameEnv_ky_eq (ns : ℕ) (b : Bool) (i r : Fin ns) (hir : i ≠ r) (kr : Pty → S.KR)
    (rs : Fin ns → cg.S) (x y : cg.S) (K Z : cg.G) (k : ℕ) (s : Session SP)
    (hki : k ≠ i.val) (hkr : k ≠ r.val) :
    (gameEnv cg S ns b kr (Function.update (Function.update rs i x) r y) K).ky k s =
      (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) Z kr rs).ky k s := by
  simp only [gameEnv, ddhEnv, sessionKey]
  rw [ite_eq_right (by rintro (h | h) <;> contradiction), rsAt_update₂ i r hir rs x y k,
    ite_eq_right hki, ite_eq_right hkr]

omit [Fintype Pty] in
/-- The event probability of the real game with coins `update (update rs i x) r y`
equals that of the reduction on `(g^x, g^y, g^{xy})` with coins `rs`. -/
theorem run_real_eq (mode : FreshMode) (ns : ℕ) (i r : Fin ns) (hir : i ≠ r)
    (kr : Pty → S.KR) (rs : Fin ns → cg.S) (x y : cg.S) (K : cg.G)
    (B : OracleAdv (Query SP) (Reply SP) Bool) :
    (OracleAdv.run (sdhOracle (gameEnv cg S ns true kr
        (Function.update (Function.update rs i x) r y) K) (honestSign cg S kr)) B
        (GState.init SP)).toOuterMeasure
        {z | z.1 = true ∧ fresh mode z.2 = true ∧ pairE i.val r.val z.2} =
      (OracleAdv.run (sdhOracle (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) (cg.exp (x * y)) kr rs)
        (honestSign cg S kr)) B (GState.init SP)).toOuterMeasure
        {z | z.1 = true ∧ fresh mode z.2 = true ∧ pairE i.val r.val z.2} := by
  have hir' : i.val ≠ r.val := fun h => hir (Fin.ext h)
  have hsh := gameEnv_sh_eq ns true i r hir kr rs x y K (cg.exp (x * y))
  refine run_event_eq (gameEnv cg S ns true kr (Function.update (Function.update rs i x) r y) K)
    (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) (cg.exp (x * y)) kr rs) _ i.val r.val rfl rfl rfl hsh
    (fun k s hki hkr => gameEnv_ky_eq ns true i r hir kr rs x y K _ k s hki hkr) ?_ ?_ mode B
  · intro s sid hs hp
    rw [hsh] at hp
    simp only [testAns, gameEnv, ddhEnv, ite_true, true_or, sessionKey]
    rw [rsAt_update₂ i r hir rs x y, ite_eq_left rfl]
    obtain ⟨o, p, role, st, status, rv, pc⟩ := s
    subst hs
    cases role <;> cases st <;> simp [possIb, Status.isRunning, ddhEnv, hir'.symm] at hp
    rename_i X Y
    obtain ⟨rfl, -⟩ := hp
    simp only [keyCore, CyclicGroupDef.groupExp_mul', mul_comm, ite_true]
  · intro s sid hs hp
    rw [hsh] at hp
    simp only [testAns, gameEnv, ddhEnv, ite_true, or_true, sessionKey]
    rw [rsAt_update₂ i r hir rs x y, ite_eq_right hir'.symm, ite_eq_left rfl]
    obtain ⟨o, p, role, st, status, rv, pc⟩ := s
    subst hs
    cases role <;> cases st <;> simp [possRb, Status.isRunning, Status.sid?, ddhEnv] at hp
    rename_i X Y
    obtain ⟨rfl, -⟩ := hp
    simp only [keyCore, CyclicGroupDef.groupExp_mul', ite_true]

omit [Fintype Pty] in
/-- The event probability of the random game with coins `update (update rs i x) r y`
and test key `g^z` equals that of the reduction on `(g^x, g^y, g^z)` with coins `rs`. -/
theorem run_ideal_eq (mode : FreshMode) (ns : ℕ) (i r : Fin ns) (hir : i ≠ r)
    (kr : Pty → S.KR) (rs : Fin ns → cg.S) (x y z : cg.S)
    (B : OracleAdv (Query SP) (Reply SP) Bool) :
    (OracleAdv.run (sdhOracle (gameEnv cg S ns false kr
        (Function.update (Function.update rs i x) r y) (cg.exp z)) (honestSign cg S kr)) B
        (GState.init SP)).toOuterMeasure
        {w | w.1 = true ∧ fresh mode w.2 = true ∧ pairE i.val r.val w.2} =
      (OracleAdv.run (sdhOracle (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) (cg.exp z) kr rs)
        (honestSign cg S kr)) B (GState.init SP)).toOuterMeasure
        {w | w.1 = true ∧ fresh mode w.2 = true ∧ pairE i.val r.val w.2} := by
  have hsh := gameEnv_sh_eq ns false i r hir kr rs x y (cg.exp z) (cg.exp z)
  refine run_event_eq
    (gameEnv cg S ns false kr (Function.update (Function.update rs i x) r y) (cg.exp z))
    (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) (cg.exp z) kr rs) _ i.val r.val rfl rfl rfl hsh
    (fun k s hki hkr => gameEnv_ky_eq ns false i r hir kr rs x y _ _ k s hki hkr) ?_ ?_ mode B
  · intro s sid _ _
    simp [testAns, gameEnv, ddhEnv]
  · intro s sid _ _
    simp [testAns, gameEnv, ddhEnv]

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
/-- Two Boolean distributions with the same probability of `true` are equal. -/
theorem pmf_bool_ext (p q : PMF Bool) (h : p true = q true) : p = q := by
  have hp := p.tsum_coe
  have hq := q.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at hp hq
  ext b
  cases b
  · have hpt : p true ≠ ⊤ := PMF.apply_ne_top p true
    rw [← h] at hq
    have h1 : p false = 1 - p true := ENNReal.eq_sub_of_add_eq hpt (by rw [add_comm]; exact hp)
    have h2 : q false = 1 - p true := ENNReal.eq_sub_of_add_eq hpt (by rw [add_comm]; exact hq)
    rw [h1, h2]
  · exact h

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem map_uniformFintype_equiv' {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => by
    rw [ite_eq_right]; rintro rfl; exact ha (e.symm_apply_apply a).symm]
  simp [PMF.uniformFintype_apply, Fintype.card_congr e]

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
open Classical in
theorem map_decide_and_apply {α : Type} (p : PMF α) (P₁ P₂ P₃ : α → Prop) (c : Prop) :
    (p.map fun x => decide (P₁ x ∧ P₂ x ∧ P₃ x ∧ c)) true =
      if c then p.toOuterMeasure {x | P₁ x ∧ P₂ x ∧ P₃ x} else 0 := by
  rw [map_apply_true]
  split_ifs with hc
  · congr 1
    ext x
    simp [hc]
  · simp [hc]

omit [DecidableEq Pty] [Inhabited Sig] [Fintype Pty] in
theorem bind_swap₂₂ {α β γ δ ε : Type} (p : PMF α) (q : PMF β) (s : PMF γ) (t : PMF δ)
    (F : α → β → γ → δ → PMF ε) :
    (p.bind fun x => q.bind fun y => s.bind fun z => t.bind fun w => F x y z w) =
      s.bind fun z => t.bind fun w => p.bind fun x => q.bind fun y => F x y z w := by
  have h1 : (p.bind fun x => q.bind fun y => s.bind fun z => t.bind fun w => F x y z w) =
      p.bind fun x => s.bind fun z => q.bind fun y => t.bind fun w => F x y z w :=
    congrArg _ (funext fun x => PMF.bind_comm q s _)
  rw [h1, PMF.bind_comm p s]
  refine congrArg _ (funext fun z => ?_)
  have h2 : (p.bind fun x => q.bind fun y => t.bind fun w => F x y z w) =
      p.bind fun x => t.bind fun w => q.bind fun y => F x y z w :=
    congrArg _ (funext fun x => PMF.bind_comm q t _)
  rw [h2, PMF.bind_comm p t]

omit [DecidableEq Pty] [Fintype Pty] in
theorem injective_sh_iff (ns : ℕ) (i r : Fin ns) (hir : i ≠ r) (kr : Pty → S.KR)
    (rs : Fin ns → cg.S) (x y : cg.S) (Z : cg.G) :
    (Function.Injective fun k : Fin ns => (ddhEnv cg S ns i r (cg.exp x) (cg.exp y) Z kr rs).sh k) ↔
      Function.Injective (Function.update (Function.update rs i x) r y) := by
  rw [← gameEnv_sh_eq ns true i r hir kr rs x y Z Z]
  have : (fun k : Fin ns => (gameEnv cg S ns true kr
      (Function.update (Function.update rs i x) r y) Z).sh k) =
      cg.exp ∘ Function.update (Function.update rs i x) r y := by
    funext k
    simp only [gameEnv, Function.comp_apply, rsAt, dite_eq_left k.isLt]
  rw [this]
  exact Function.Injective.of_comp_iff cg.exp_injective _

open Classical in
/-- The real game restricted to the pair `(i, r)` is the real DDH game with the
reduction, as distributions. -/
theorem pairDist_true_eq_bind (mode : FreshMode) (ns : ℕ) (i r : Fin ns) (hir : i ≠ r)
    (A : AKEAdversary SP) :
    pairDist cg S mode ns true i r A =
      (PMF.uniformFintype cg.S).bind fun a => (PMF.uniformFintype cg.S).bind fun b =>
        ddhDist cg S mode ns i r A (cg.exp a) (cg.exp b) (cg.exp (a * b)) := by
  unfold pairDist ddhDist
  simp only [funext₂ (oracle_eq_sdhOracle cg S ns true _ _ _)]
  conv_lhs =>
    arg 2; ext kr
    rw [uniform_bind_update₂ i r]
  rw [bind_swap₂₂]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  refine congrArg _ (funext fun kr => congrArg _ (funext fun rs => ?_))
  rw [← PMF.bind_const (PMF.uniformFintype cg.G) (PMF.map _ _)]
  refine congrArg _ (funext fun K => pmf_bool_ext _ _ ?_)
  simp only [map_apply_true, injective_sh_iff ns i r hir kr rs a b]
  by_cases hinj : Function.Injective (Function.update (Function.update rs i a) r b)
  · simp only [hinj, and_true, decide_eq_true_eq]
    exact run_real_eq mode ns i r hir kr rs a b K _
  · simp [hinj]

open Classical in
/-- The random game restricted to the pair `(i, r)` is the random DDH game with the
reduction, as distributions. -/
theorem pairDist_false_eq_bind (mode : FreshMode) (ns : ℕ) (i r : Fin ns) (hir : i ≠ r)
    (A : AKEAdversary SP) :
    pairDist cg S mode ns false i r A =
      (PMF.uniformFintype cg.S).bind fun a => (PMF.uniformFintype cg.S).bind fun b =>
        (PMF.uniformFintype cg.S).bind fun c =>
          ddhDist cg S mode ns i r A (cg.exp a) (cg.exp b) (cg.exp c) := by
  unfold pairDist ddhDist
  simp only [funext₂ (oracle_eq_sdhOracle cg S ns false _ _ _)]
  have hK : PMF.uniformFintype cg.G = (PMF.uniformFintype cg.S).map cg.exp :=
    (map_uniformFintype_equiv' (CyclicGroupDef.expEquiv cg)).symm
  simp only [hK, PMF.bind_map]
  conv_lhs =>
    arg 2; ext kr
    rw [uniform_bind_update₂ i r]
  rw [bind_swap₂₂]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  have hc : ∀ (F : (Pty → S.KR) → (Fin ns → cg.S) → cg.S → PMF Bool),
      ((PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
        (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
          (PMF.uniformFintype cg.S).bind fun c => F kr rs c) =
      (PMF.uniformFintype cg.S).bind fun c => (PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
        (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs => F kr rs c := by
    intro F
    have : ((PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
        (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
          (PMF.uniformFintype cg.S).bind fun c => F kr rs c) =
        (PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
          (PMF.uniformFintype cg.S).bind fun c =>
            (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs => F kr rs c :=
      congrArg _ (funext fun kr => PMF.bind_comm _ _ _)
    rw [this, PMF.bind_comm]
  rw [hc]
  refine congrArg _ (funext fun c => congrArg _ (funext fun kr => congrArg _ (funext fun rs => ?_)))
  refine pmf_bool_ext _ _ ?_
  simp only [Function.comp_apply, map_apply_true, injective_sh_iff ns i r hir kr rs a b]
  by_cases hinj : Function.Injective (Function.update (Function.update rs i a) r b)
  · simp only [hinj, and_true, decide_eq_true_eq]
    exact run_ideal_eq mode ns i r hir kr rs a b c _
  · simp [hinj]

/-- **The DDH hop for the pair `(i, r)`.** The distance between the real and the
random game restricted to `b' ∧ fresh ∧ pairE i r ∧ distinct session coins` is the
DDH advantage of `ddhReduction mode ns i r A`. -/
theorem pairDist_dist_eq_DDH (mode : FreshMode) (ns : ℕ) (i r : Fin ns) (hir : i ≠ r)
    (A : AKEAdversary SP) :
    (pairDist cg S mode ns true i r A true - pairDist cg S mode ns false i r A true) ⊔
        (pairDist cg S mode ns false i r A true - pairDist cg S mode ns true i r A true) =
      cg.DDH_Advantage (ddhReduction cg S mode ns i r A) := by
  unfold CyclicGroupDef.DDH_Advantage AdvantageA Advantage
  have h1 := prTrue_DDH_real_bind (cg := cg)
    (fun t => ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)
  have h2 := prTrue_DDH_ideal_bind (cg := cg)
    (fun t => ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)
  change _ = (prTrue (SPComp.bind cg.DDH_real
      fun t => liftPMF (ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)) Heap.empty -
    prTrue (SPComp.bind cg.DDH_ideal
      fun t => liftPMF (ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)) Heap.empty) ⊔
    (prTrue (SPComp.bind cg.DDH_ideal
      fun t => liftPMF (ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)) Heap.empty -
    prTrue (SPComp.bind cg.DDH_real
      fun t => liftPMF (ddhDist cg S mode ns i r A t.1 t.2.1 t.2.2)) Heap.empty)
  rw [h1, h2, pairDist_true_eq_bind mode ns i r hir A, pairDist_false_eq_bind mode ns i r hir A]

end Reduction

end CatCrypt.Crypto.AKE.SignedDH

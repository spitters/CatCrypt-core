/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidHopSim

/-!
# The single-epoch hop of the ML-KEM Braid: the simulation

With the coins of epoch `j` drawn first, the relabelled hybrids `j` and `j + 1` of the Braid,
off the exposure of epoch `j`, are the Braid simulator of epoch `j` on the split CPA view of
those coins, with the derived and with a uniform epoch key; the single-epoch hop follows.

## Main results

* `sckaTSendHybRc_simF_erase` — a send of the Braid programmed with the secrets of epoch `j`
  and a send of the Braid simulator agree after erasing the secrets, off the exposure of
  epoch `j`.
* `sckaTBodyHybRc_simF_erase`, `braidSimF_run_erase` — the bodies and the runs of the Braid
  programmed with the secrets of epoch `j` and of the Braid simulator agree off the exposure of
  epoch `j`.
* `braidStOk`, `BraidShape`, `braidShTInv` — the states of epoch `j` hold the values of the
  coins of epoch `j`, the states and messages of a Braid run, and the invariant of the hybrid
  with those coins fixed; `braidSimF_send_eq`, `braidSimF_recv_eq` and
  `braidHybRc_simF_oracle_eq` — under it, the programmed Braid makes the calls of the Braid.
* `braidHybRc_simF_eq` — with the coins of epoch `j` fixed, the run of the Braid is the run of
  the Braid programmed with the view and the secrets of those coins.
* `braidRoleOk`, `braidPreD`, `braidPostD` — the roles of the parties, and the cells of a run
  of the Braid simulator before and after the first encapsulation of epoch `j`.
* `braidSim_hyb_succ_run`, `braidSim_hyb_succ` — the hybrid `j + 1` of the Braid simulator is
  its hybrid `j` with a uniform epoch key, drawn at the first encapsulation of epoch `j`.
* `braidEager_sim`, `braidEager_sim_succ` — the simulation of epoch `j`.
* `braidHybDist_real`, `braidHybDist_succ` — the hybrids `j` and `j + 1` off the exposure of
  epoch `j`.
* `braid_hop_le` — the single-epoch hop: the advantage between the relabelled hybrids `j` and
  `j + 1` is at most the split CPA advantage of `braidRed j B` plus the KDF advantage of
  `braidKdfRed j B`.
* `IncrKEM.SplitGood`, `IncrKEM.splitFailProb` — decapsulation is correct on a pair of coins,
  and the probability that it is not.
* `braidHybDist_real_le`, `braidHybDist_succ_le`, `braid_hop_le_fail` — without correctness of
  the incremental KEM: the simulation of epoch `j` needs correct decapsulation only on the coins
  of epoch `j`, so each side of the single-epoch hop holds up to `IncrKEM.splitFailProb`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Hop

open BraidState

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES]
  [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key] [Fintype Key]
  [Nonempty Key] [Fintype SS] [Nonempty SS]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

omit [Fintype SS] [Nonempty SS] in
/-- **A send of the programmed Braid with the secrets of epoch `j`** gives the outcomes of a
send of the Braid simulator at every outcome whose epoch `j` is not exposed. -/
theorem sckaTSendHybRc_simF_erase (i j : ℕ) (v : BraidView W Key) (dk : DK) (es : ES)
    (rk : KC) (r : EC) (P : SCKAParty) (leak : Bool)
    (d₁ d₂ : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : eraseSecD DK ES W Ch j d₁ = eraseSecD DK ES W Ch j d₂)
    (w : SckaTRes (braidSimF K E kdf j v dk es)) (hw : j ∉ w.2.1.exposed) :
    (sckaTSendHybRc (braidSimF K E kdf j v dk es) (cnKE K E kdf j rk r) i P leak d₁).map
        (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) w =
      (sckaTSendHybRc (braidSim K E kdf j v) (fun _ _ _ => (mlkemBraid K E kdf).coins) i P leak
        d₂).map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) w := by
  have hP : eraseSec DK ES W Ch j (d₁.st P) = eraseSec DK ES W Ch j (d₂.st P) :=
    congrFun (congrArg SckaData.st hd) P
  have hep : ep (d₁.st P) = ep (d₂.st P) := by
    rw [← ep_eraseSec j (d₁.st P), hP, ep_eraseSec]
  have hex : d₁.exposed = d₂.exposed := by
    have := congrArg SckaData.exposed hd
    exact this
  have hch : d₁.chal = d₂.chal := by
    have := congrArg SckaData.chal hd
    exact this
  by_cases hj : ep (d₁.st P) = j
  · have hj2 : ep (d₂.st P) = j := hep ▸ hj
    have hS : ∀ c c', (fun so => (so.1, so.2.1, so.2.2.1, eraseSec DK ES W Ch j so.2.2.2))
          ((braidSimF K E kdf j v dk es).send P (d₁.st P) c) =
        (fun so => (so.1, so.2.1, so.2.2.1, eraseSec DK ES W Ch j so.2.2.2))
          ((braidSim K E kdf j v).send P (d₂.st P) c') := by
      intro c c'
      simp only [braidSim, braidSimF, hj, hj2, ite_true]
      exact braidSend_progFull_erase K E j v dk default es default _ _ hP hj c c'
    have hvs : ∀ c c', vuln ((braidSimF K E kdf j v dk es).send P (d₁.st P) c).2.2.2 =
        vuln ((braidSim K E kdf j v).send P (d₂.st P) c').2.2.2 := by
      intro c c'
      have h := congrArg (fun x => vuln x.2.2.2) (hS c c')
      simpa only [vuln_eraseSec] using h
    have hvP : vuln (d₁.st P) = vuln (d₂.st P) := by
      rw [← vuln_eraseSec j (d₁.st P), hP, vuln_eraseSec]
    have htl : ∀ c c' lk (dA dB : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key),
        eraseSecD DK ES W Ch j dA = eraseSecD DK ES W Ch j dB → (lk = false ∨ c = c') →
        ∀ o, (sckaTSendTailR (braidSimF K E kdf j v dk es) P
            (o, ((braidSimF K E kdf j v dk es).send P (d₁.st P) c).2) c lk dA).map
              (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) =
          (sckaTSendTailR (braidSim K E kdf j v) P
            (o, ((braidSim K E kdf j v).send P (d₂.st P) c').2) c' lk dB).map
              (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) := by
      intro c c' lk dA dB hdAB hcc o
      have hso := hS c c'
      simp only [Prod.mk.injEq] at hso
      rcases hcc with rfl | rfl
      · rw [sckaTSendTailR_coins_false (braidSimF K E kdf j v dk es) P _ c c']
        exact sckaTSendTailR_eraseSec j _ _ P _ _ (by simp only [hso]) c' false _ _ hdAB
      · exact sckaTSendTailR_eraseSec j _ _ P _ _ (by simp only [hso]) c lk _ _ hdAB
    set V := vuln ((braidSim K E kdf j v).send P (d₂.st P) default).2.2.2 \ vuln (d₂.st P)
      with hVdef
    have hV : ∀ c, vuln ((braidSimF K E kdf j v dk es).send P (d₁.st P) c).2.2.2 \
        vuln (d₁.st P) = V := fun c => by rw [hvs c default, hvP]
    have hV₂ : ∀ c, vuln ((braidSim K E kdf j v).send P (d₂.st P) c).2.2.2 \
        vuln (d₂.st P) = V := fun c => by rw [← hvs default c, hvs default default]
    simp only [sckaTSendHybRc, PMF.map_bind]
    set C₁ := braidSimF K E kdf j v dk es with hC₁
    set C₂ := braidSim K E kdf j v with hC₂
    set g := fun x : SckaTRes C₁ => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2) with hg
    have hvC₁ : C₁.vuln = vuln := rfl
    have hvC₂ : C₂.vuln = vuln := rfl
    have hI : ∀ a a', (leak = false ∨ ¬(V ∩ d₂.chal = ∅) ∨ a = a') →
        ((sckaHybKey i (C₁.send P (d₁.st P) a)).bind fun so => PMF.map g
          (if leak = true then
            if C₁.vuln so.2.2.2 \ C₁.vuln (d₁.st P) ∩ d₁.chal = ∅ then
              sckaTSendTailR C₁ P so a true
                { d₁ with exposed := d₁.exposed ∪ C₁.vuln so.2.2.2 \ C₁.vuln (d₁.st P) }
            else sckaTYield C₁ d₁
          else sckaTSendTailR C₁ P so a false d₁)) =
        ((sckaHybKey i (C₂.send P (d₂.st P) a')).bind fun so => PMF.map g
          (if leak = true then
            if C₂.vuln so.2.2.2 \ C₂.vuln (d₂.st P) ∩ d₂.chal = ∅ then
              sckaTSendTailR C₂ P so a' true
                { d₂ with exposed := d₂.exposed ∪ C₂.vuln so.2.2.2 \ C₂.vuln (d₂.st P) }
            else sckaTYield C₂ d₂
          else sckaTSendTailR C₂ P so a' false d₂)) := by
      intro a a' hcond
      refine sckaHybKey_bind_congr i (C₁.send P (d₁.st P) a) (C₂.send P (d₂.st P) a')
        (by have := congrArg Prod.fst (hS a a'); exact this) _ _ fun o => ?_
      simp only [hvC₁, hvC₂, hV a, hV₂ a', hch, hex]
      cases leak
      · simp only [Bool.false_eq_true, ite_false]
        exact htl a a' false d₁ d₂ hd (Or.inl rfl) o
      · simp only [↓reduceIte]
        by_cases hz : V ∩ d₂.chal = ∅
        · simp only [hz, ↓reduceIte]
          rcases hcond with h | h | rfl
          · grind
          · exact absurd hz h
          · exact htl a a true _ _ (by rw [← hch]; grind [eraseSecD_with_exposed])
              (Or.inr rfl) o
        · simp only [hz, ↓reduceIte, sckaTYield]
          erw [PMF.pure_map, PMF.pure_map]
          simp only [hg, hd]
          rfl
    by_cases hc0 : leak = false ∨ ¬(V ∩ d₂.chal = ∅)
    · have hc1 : ∀ a a' : KC × EC, (leak = false ∨ ¬(V ∩ d₂.chal = ∅) ∨ a = a') :=
        fun _ _ => hc0.elim Or.inl fun h => Or.inr (Or.inl h)
      simp only [fun a => hI a default (hc1 a default), PMF.bind_const]
      conv_rhs =>
        enter [1, 2, a]
        erw [(hI a a (hc1 a a)).symm.trans (hI a default (hc1 a default))]
      erw [PMF.bind_const]
      rfl
    · have hleak : leak = true := by
        cases leak
        · exact absurd (Or.inl rfl) hc0
        · rfl
      subst hleak
      have hz : V ∩ d₂.chal = ∅ := by
        by_contra h
        exact hc0 (Or.inr h)
      by_cases hcn : cnKE K E kdf j rk r P true d₁ = (mlkemBraid K E kdf).coins
      · rw [hcn]
        exact congrArg (fun μ : PMF _ => μ _)
          (congrArg _ (funext fun a => hI a a (Or.inr (Or.inr rfl))))
      · have htrig : d₁.st P = .keysUnsampled j ∨ ∃ hdr, d₁.st P = .headerReceived j hdr := by
          unfold cnKE at hcn
          split_ifs at hcn with h1 h2
          · exact Or.inl (trigKG_spec h1).1
          · exact Or.inr (trigENC_spec h2).1
          · exact absurd rfl hcn
        have hjV : j ∈ V := by
          rw [← hV default]
          rcases htrig with h | ⟨hdr, h⟩ <;>
            simp [h, hC₁, braidSimF, braidSend, vuln, ep]
        have h₁ : ∀ a so, so ∈ (sckaHybKey i (C₁.send P (d₁.st P) a)).support →
            C₁.vuln so.2.2.2 \ C₁.vuln (d₁.st P) = V := fun a so hso => by
          rw [sckaHybKey_support_snd i _ so hso]
          exact hV a
        have h₂ : ∀ a so, so ∈ (sckaHybKey i (C₂.send P (d₂.st P) a)).support →
            C₂.vuln so.2.2.2 \ C₂.vuln (d₂.st P) = V := fun a so hso => by
          rw [sckaHybKey_support_snd i _ so hso]
          exact hV₂ a
        refine ((PMF.apply_eq_zero_iff _ _).2 ?_).trans ((PMF.apply_eq_zero_iff _ _).2 ?_).symm
        · simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image, ite_true,
            not_exists, not_and]
          intro a _ so hso x hx hxw
          simp only [h₁ a so hso, hch, hz, ↓reduceIte] at hx
          have hex' := (sckaTSendTailR_exch _ P so a true _ x hx).1
          apply hw
          rw [← hxw]
          change j ∈ x.2.1.exposed
          rw [hex']
          exact Finset.mem_union_right _ hjV
        · intro hmem
          obtain ⟨a, -, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).1 hmem
          obtain ⟨so, hso, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).1 hmem
          obtain ⟨x, hx, hxw⟩ := (PMF.mem_support_map_iff _ _ _).1 hmem
          simp only [h₂ a so hso, hz, ↓reduceIte] at hx
          have hex' := (sckaTSendTailR_exch _ P so a true _ x hx).1
          apply hw
          rw [← hxw]
          change j ∈ x.2.1.exposed
          rw [hex']
          exact Finset.mem_union_right _ hjV
  · have hs : d₁.st P = d₂.st P := by
      rw [← eraseSec_of_ne j _ hj, hP, eraseSec_of_ne j _ (hep ▸ hj)]
    have hcn : cnKE K E kdf j rk r P leak d₁ = (mlkemBraid K E kdf).coins := by
      have hk : trigKG DK ES W Ch j P leak d₁ = false :=
        Bool.eq_false_of_ne_true fun h => hj (by rw [(trigKG_spec h).1]; rfl)
      have he : trigENC DK ES W Ch j P leak d₁ = false :=
        Bool.eq_false_of_ne_true fun h => by
          obtain ⟨⟨hdr, hh⟩, -, -⟩ := trigENC_spec h
          exact hj (by rw [hh]; rfl)
      simp only [cnKE, hk, he, Bool.false_eq_true, ite_false]
    have hsend : ∀ c, (braidSimF K E kdf j v dk es).send P (d₁.st P) c =
        (braidSim K E kdf j v).send P (d₂.st P) c := by
      intro c
      simp only [braidSim, braidSimF, hj, ite_false, ← hs]
    simp only [sckaTSendHybRc, hcn, PMF.map_bind]
    refine congrArg (fun F => PMF.bind _ F w) (funext fun c => ?_)
    rw [hsend c]
    refine congrArg _ (funext fun so => ?_)
    have hv : ∀ s, (braidSimF K E kdf j v dk es).vuln s = (braidSim K E kdf j v).vuln s :=
      fun _ => rfl
    simp only [hv, hs, hch, hex]
    split_ifs
    · exact sckaTSendTailR_eraseSec j _ _ P so so rfl c true _ _
        (by rw [← hch]; grind [eraseSecD_with_exposed])
    · simp only [sckaTYield, PMF.pure_map, hd]
      rfl
    · exact sckaTSendTailR_eraseSec j _ _ P so so rfl c false _ _ hd

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Two distributions on `Bool` with the same probability of `true` are equal. -/
theorem pmf_bool_eq_of_apply_true (p p' : PMF Bool) (h : p true = p' true) : p = p' := by
  ext b
  cases b
  · have h1 := p.tsum_coe
    have h2 := p'.tsum_coe
    rw [tsum_bool, h] at h1
    rw [tsum_bool] at h2
    exact (ENNReal.add_left_inj (PMF.apply_ne_top _ _)).1 (h1.trans h2.symm)
  · exact h

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Two images `μ₁.map F₁` and `μ₂.map F₂`, with `Fᵢ` the composite of `g` and `h`, agree at `z`
when `μ₁.map g` and `μ₂.map g` agree at every preimage of `z` under `h`. -/
theorem pmf_map_apply_congr_of_comp {X Y Z : Type} (μ₁ μ₂ : PMF X) (g : X → Y) (h : Y → Z)
    (F₁ F₂ : X → Z) (hF₁ : ∀ x, F₁ x = h (g x)) (hF₂ : ∀ x, F₂ x = h (g x)) (z : Z)
    (hz : ∀ y, h y = z → (μ₁.map g) y = (μ₂.map g) y) : μ₁.map F₁ z = μ₂.map F₂ z := by
  rw [show F₁ = h ∘ g from funext hF₁, show F₂ = h ∘ g from funext hF₂, ← PMF.map_comp,
    ← PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun y => ?_
  split_ifs with hy
  · exact hz y hy.symm
  · rfl

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- `Exposed` only grows in the relabelled hybrid bodies with the coins of sends drawn from
`cn`. -/
theorem sckaTBodyHybRc_exposed_mono
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC))
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (i : ℕ) (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTBodyHybRc C cn i ideal o x d).support, d.exposed ⊆ y.2.1.exposed := by
  intro y hy
  rcases o with _ | P | P | _ | P
  · simp only [sckaTBodyHybRc, sckaTInit, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact subset_rfl
  · simp only [sckaTBodyHybRc, sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, so, -, hy⟩ := hy
    split_ifs at hy
    · rw [(sckaTSendTailR_exch C P so r true _ y hy).1]
      exact Finset.subset_union_left
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact subset_rfl
    · rw [(sckaTSendTailR_exch C P so r false _ y hy).1]
  · rw [(sckaTRecvCopy_exch C P x d y hy).1]
  · simp only [sckaTBodyHybRc, sckaTChall] at hy
    split_ifs at hy
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact subset_rfl
    · have hout : ∀ I, ∀ y ∈ (sckaTChallOut C ideal x I d).support,
          d.exposed ⊆ y.2.1.exposed := by
        intro I y hy
        unfold sckaTChallOut at hy
        split_ifs at hy
        · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hy
          obtain ⟨_, _, rfl⟩ := hy
          exact subset_rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact subset_rfl
      split at hy
      · exact hout _ y hy
      · exact hout _ y hy
      · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact subset_rfl
  · simp only [sckaTBodyHybRc, sckaTCorr] at hy
    split_ifs at hy <;>
      simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy <;>
      subst hy
    · exact Finset.subset_union_left
    · exact subset_rfl

omit [Fintype SS] [Nonempty SS] in
/-- **A body of the programmed Braid with the secrets of epoch `j`** gives the outcomes of the
body of the Braid simulator at every outcome whose epoch `j` is not exposed, from cells with
equal erasures. -/
theorem sckaTBodyHybRc_simF_erase (i j : ℕ) (ideal : Bool) (v : BraidView W Key) (dk : DK)
    (es : ES) (rk : KC) (r : EC) (o : SckaOrc) (x : sckaArg o)
    (d₁ d₂ : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : eraseSecD DK ES W Ch j d₁ = eraseSecD DK ES W Ch j d₂)
    (w : SckaTRes (braidSimF K E kdf j v dk es)) (hw : j ∉ w.2.1.exposed) :
    (sckaTBodyHybRc (braidSimF K E kdf j v dk es) (cnKE K E kdf j rk r) i ideal o x d₁).map
        (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) w =
      (sckaTBodyHybRc (braidSim K E kdf j v) (fun _ _ _ => (mlkemBraid K E kdf).coins) i ideal o
        x d₂).map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) w := by
  rcases o with _ | P | P | _ | P
  · rcases d₁ with ⟨st, tc, ks, ms, ex, ch⟩
    rcases d₂ with ⟨st', tc', ks', ms', ex', ch'⟩
    simp only [eraseSecD, SckaData.mk.injEq] at hd
    obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := hd
    simp only [sckaTBodyHybRc, sckaTInit, PMF.map_bind, PMF.pure_map]
    rfl
  · exact sckaTSendHybRc_simF_erase K E kdf i j v dk es rk r P x d₁ d₂ hd w hw
  · refine congrFun (congrArg DFunLike.coe
      (sckaTRecvCopy_eraseSec j (braidSimF K E kdf j v dk es) (braidSim K E kdf j v) P x d₁ d₂
        hd fun ρ => ?_)) w
    have hP : eraseSec DK ES W Ch j (d₁.st P) = eraseSec DK ES W Ch j (d₂.st P) :=
      congrFun (congrArg SckaData.st hd) P
    have hep : ep (d₁.st P) = ep (d₂.st P) := by
      rw [← ep_eraseSec j (d₁.st P), hP, ep_eraseSec]
    by_cases hj : ep (d₁.st P) = j
    · have hj2 : ep (d₂.st P) = j := hep ▸ hj
      simp only [braidSim, braidSimF, hj, hj2, ite_true]
      have h1 := braidRecv_progFull_erase1 K E j v dk es _ hj ρ
      have h2 := braidRecv_progFull_erase1 K E j v default default _ hj2 ρ
      simp only at h1 h2
      rw [h1, h2, hP]
    · have hs : d₁.st P = d₂.st P := by
        rw [← eraseSec_of_ne j _ hj, hP, eraseSec_of_ne j _ (hep ▸ hj)]
      simp only [braidSim, braidSimF, hj, ← hs, ite_false]
  · exact congrFun (congrArg DFunLike.coe (sckaTChall_eraseSec j _ _ ideal x d₁ d₂ hd)) w
  · exact sckaTCorr_eraseSec j _ _ rfl rfl P d₁ d₂ hd w hw

variable (q : ℕ)

omit [Fintype SS] [Nonempty SS] in
/-- **The programmed Braid and the Braid simulator off the exposure of epoch `j`.** The
relabelled hybrid `i` of the Braid programmed with the secrets `dk`, `es` of epoch `j` and the
coins `cnKE j rk r`, and the relabelled hybrid `i` of the Braid simulator, output `true` with
epoch `j` not exposed with the same probability. -/
theorem braidSimF_run_erase (i j : ℕ) (ideal : Bool) (v : BraidView W Key) (dk : DK) (es : ES)
    (rk : KC) (r : EC)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (OracleAdv.run
        ((sckaTKeyedHybRc (braidSimF K E kdf j v dk es) q (cnKE K E kdf j rk r) i ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) =
      (OracleAdv.run ((sckaTKeyedHybR (braidSim K E kdf j v) q i ideal).oracle ()) B
        (sckaTKeyedHybR (braidSim K E kdf j v) q i ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) := by
  let eT : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q →
      SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q :=
    fun s => { s with data := eraseSecD DK ES W Ch j s.data }
  let bad : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q → Bool :=
    fun s => decide (j ∈ s.data.exposed)
  have hmono : ∀ (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC))
      (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key →
        PMF (KC × EC)) (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
      (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)),
      bad (eT s) = true →
      ∀ z ∈ ((sckaTKeyedHybRc C q cn i ideal).oracle () s a).support, bad (eT z.2) = true := by
    intro C cn s a hs z hz
    obtain ⟨o, k, x⟩ := a
    simp only [sckaTKeyedHybRc] at hz
    split_ifs at hz
    · rw [PMF.support_pure] at hz
      have hz' : z = ((none, []), s) := hz
      subst hz'
      exact hs
    · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      simp only [bad, eT, eraseSecD, decide_eq_true_eq] at hs ⊢
      exact sckaTBodyHybRc_exposed_mono C cn i ideal o x s.data y hy hs
  have hstep : ∀ (s₁ s₂ : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
      (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)),
      eT s₁ = eT s₂ → bad (eT s₁) = false →
      ∀ (res : CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
        (u : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q),
        bad u = false →
        ((sckaTKeyedHybRc (braidSimF K E kdf j v dk es) q (cnKE K E kdf j rk r) i ideal).oracle
          () s₁ a).map (Prod.map id eT) (res, u) =
        ((sckaTKeyedHybR (braidSim K E kdf j v) q i ideal).oracle () s₂ a).map
          (Prod.map id eT) (res, u) := by
    intro s₁ s₂ a hs _ res u hu
    obtain ⟨o, k, x⟩ := a
    rcases s₁ with ⟨us, st, d₁⟩
    rcases s₂ with ⟨us', st', d₂⟩
    simp only [eT, SckaTSt.mk.injEq] at hs
    obtain ⟨rfl, rfl, hd⟩ := hs
    have hav : SckaTSt.avail q ⟨us, st, d₂⟩ o = SckaTSt.avail q ⟨us, st, d₁⟩ o := by
      cases o <;> rfl
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hav]
    split_ifs with hb
    · simp only [PMF.pure_map, Prod.map, id, eT, hd]
    · rw [PMF.map_comp, PMF.map_comp]
      refine pmf_map_apply_congr_of_comp _ _
        (fun x : SckaTRes (braidSimF K E kdf j v dk es) =>
          (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2))
        (fun y : SckaTRes (braidSimF K E kdf j v dk es) => ((some ⟨o, y.1⟩, y.2.2),
          ({ used := Function.update us o (Function.update (us o) k true),
             stopped := st || y.1.isAbort, data := y.2.1 } :
            SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)))
        _ _ (fun _ => rfl) (fun _ => rfl) (res, u) fun y hy => ?_
      refine sckaTBodyHybRc_simF_erase K E kdf i j ideal v dk es rk r o x d₁ d₂ hd y ?_
      have hdu : u.data = y.2.1 := by
        grind
      simp only [bad, decide_eq_false_iff_not] at hu
      rw [← hdu]
      exact hu
  have hoff := OracleAdv.run_map_eq_off_bad
    ((sckaTKeyedHybRc (braidSimF K E kdf j v dk es) q (cnKE K E kdf j rk r) i ideal).oracle ())
    ((sckaTKeyedHybR (braidSim K E kdf j v) q i ideal).oracle ()) eT eT bad
    (fun s a => hmono _ _ s a) (fun s a => hmono _ _ s a) hstep B
    (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init
    (sckaTKeyedHybR (braidSim K E kdf j v) q i ideal).init rfl
  have hf : (fun z : Bool × SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q =>
      z.1 && !decide (j ∈ z.2.data.exposed)) =
      (fun w : Bool × SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q =>
        w.1 && !bad w.2) ∘ Prod.map id eT := rfl
  refine pmf_bool_eq_of_apply_true _ _ ?_
  erw [hf, ← PMF.map_comp, ← PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun w => ?_
  split_ifs with hw
  · rcases w with ⟨a, t⟩
    have ht : bad t = false := by
      revert hw
      cases a <;> cases bad t <;> simp
    exact hoff a t ht
  · rfl

end Hop

/-! ### The states of epoch `j` hold the values of the coins of epoch `j` -/

section Shadow

open BraidState

variable {KC EC DK ES SS W Ch Key : Type}
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

/-- A Braid state of epoch `j` holds the values of the key-generation coins `rk` and the
encapsulation coins `r`: the decapsulation key, header and vector of `keyGen rk`, the first
ciphertext and the encapsulation state of `encaps1` on `r`, and the second ciphertext of
`encaps2`. -/
def braidStOk (j : ℕ) (rk : KC) (r : EC) : BraidState DK ES W Ch → Prop
  | .keysSampled e dk h ekv _ => e = j → K.keyGen rk = (dk, h, ekv)
  | .headerSent e dk ekv _ _ => e = j → dk = (K.keyGen rk).1 ∧ ekv = (K.keyGen rk).2.2
  | .ct1Received e dk ekv ct1 _ => e = j → dk = (K.keyGen rk).1 ∧ ekv = (K.keyGen rk).2.2 ∧
      ct1 = (K.encaps1 (K.keyGen rk).2.1 r).1
  | .ekSentCt1Received e dk ekv ct1 _ _ => e = j → dk = (K.keyGen rk).1 ∧
      ekv = (K.keyGen rk).2.2 ∧ ct1 = (K.encaps1 (K.keyGen rk).2.1 r).1
  | .headerReceived e h => e = j → h = (K.keyGen rk).2.1
  | .ct1Sampled e ct1 es _ _ => e = j → ct1 = (K.encaps1 (K.keyGen rk).2.1 r).1 ∧
      es = (K.encaps1 (K.keyGen rk).2.1 r).2.1
  | .ct1Acknowledged e es _ => e = j → es = (K.encaps1 (K.keyGen rk).2.1 r).2.1
  | .ekReceivedCt1Sampled e ct1 es _ ekv => e = j → ct1 = (K.encaps1 (K.keyGen rk).2.1 r).1 ∧
      es = (K.encaps1 (K.keyGen rk).2.1 r).2.1 ∧ ekv = (K.keyGen rk).2.2
  | .ct2Sampled e ct2 _ => e = j →
      ct2 = K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2
  | _ => True

/-- The states and the recorded messages of a Braid run: positive epochs, a pair of states at
some key sequence, and recorded messages correct against their sender and receiver. -/
def BraidShape (st : SCKAParty → BraidState DK ES W Ch)
    (msgs : SCKAParty → List (BraidMsg Ch × ℕ)) : Prop :=
  (∀ P, 0 < ep (st P)) ∧ (∃ κ : ℕ → Key, BraidPairOr K E kdf κ (st .A) (st .B)) ∧
    ∀ P, ∀ m ∈ msgs P, BraidMsgOk E m (st P) (st P.other)

/-- A state off epoch `j` holds the values of the coins of epoch `j`. -/
theorem braidStOk_of_ep_ne (j : ℕ) (rk : KC) (r : EC) (s : BraidState DK ES W Ch)
    (h : ep s ≠ j) : braidStOk K j rk r s := by
  cases s <;> simp_all [braidStOk, ep]

/-- The key generator of a pair at `keysUnsampled e` faces the encapsulator at its start. -/
theorem braidPairOr_ku {κ : ℕ → Key} {e : ℕ} {b : BraidState DK ES W Ch}
    (h : BraidPairOr K E kdf κ (.keysUnsampled e) b) : b = .noHeaderReceived e [] := by
  rcases h with h | h <;> cases h
  rfl

/-- The encapsulator of a pair at `headerReceived e h` faces the key generator sending `h`. -/
theorem braidPairOr_hr {κ : ℕ → Key} {e : ℕ} {h : W} {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.headerReceived e h) b) :
    ∃ dk ekv k, b = .keysSampled e dk h ekv k := by
  rcases hp with hp | hp <;> cases hp
  exact ⟨_, _, _, rfl⟩

/-- A recorded chunk that its receiver processes is a chunk of the payload its sender holds. -/
theorem braidMsgOk_chunk {e' ts i : ℕ} {kd : BraidKind} {c : Ch} {a b : BraidState DK ES W Ch}
    (hm : BraidMsgOk E (⟨e', .chunk kd i c⟩, ts) b a) (hacc : acc kd a e') :
    i < E.width ∧ ∃ p, payOf kd b = some (e', p) ∧ c = E.encode p i := by
  obtain ⟨hi, hp⟩ := hm.2.2.2 kd i c rfl
  exact ⟨hi, hp hacc⟩

/-- The header decoder of epoch `j` holds chunks of the header of `rk`. -/
theorem braidDec_hdr {κ : ℕ → Key} {j ts i : ℕ} {c : Ch} {rk : KC} {r : EC}
    {dec : List (ℕ × Ch)} {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.noHeaderReceived j dec) b) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨j, .chunk .hdr i c⟩, ts) b (.noHeaderReceived j dec)) :
    DecIn E (addChunk dec i c) (K.keyGen rk).2.1 := by
  obtain ⟨hi, p, hpay, rfl⟩ := braidMsgOk_chunk E hm rfl
  rcases hp with hp | hp <;> cases hp <;> simp only [payOf, reduceCtorEq] at hpay
  rename_i hdec
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hpay
  subst hpay
  rw [hb rfl]
  exact decIn_add hdec hi

/-- The first-ciphertext decoder of the key generator of epoch `j` at `keysSampled` holds chunks
of the first ciphertext of `rk` and `r`. -/
theorem braidDec_ct1_ks {κ : ℕ → Key} {j ts i k : ℕ} {c : Ch} {rk : KC} {r : EC} {dk : DK}
    {h ekv : W} {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.keysSampled j dk h ekv k) b) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨j, .chunk .ct1 i c⟩, ts) b (.keysSampled j dk h ekv k)) :
    DecIn E (addChunk [] i c) (K.encaps1 (K.keyGen rk).2.1 r).1 := by
  obtain ⟨hi, p, hpay, rfl⟩ := braidMsgOk_chunk E hm rfl
  rcases hp with hp | hp <;> cases hp <;> simp only [payOf, reduceCtorEq] at hpay
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hpay
  subst hpay
  rw [(hb rfl).1]
  exact decIn_add (decIn_nil _) hi

/-- The first-ciphertext decoder of the key generator of epoch `j` at `headerSent` holds chunks
of the first ciphertext of `rk` and `r`. -/
theorem braidDec_ct1_hs {κ : ℕ → Key} {j ts i k : ℕ} {c : Ch} {rk : KC} {r : EC} {dk : DK}
    {ekv : W} {dec : List (ℕ × Ch)} {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.headerSent j dk ekv k dec) b) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨j, .chunk .ct1 i c⟩, ts) b (.headerSent j dk ekv k dec)) :
    DecIn E (addChunk dec i c) (K.encaps1 (K.keyGen rk).2.1 r).1 := by
  obtain ⟨hi, p, hpay, rfl⟩ := braidMsgOk_chunk E hm rfl
  rcases hp with hp | hp <;> cases hp <;> simp only [payOf] at hpay <;>
    rename_i hdec <;>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hpay <;>
    subst hpay
  · rw [← (hb rfl).1]
    exact decIn_add hdec hi
  · rw [← (hb rfl).1]
    exact decIn_add hdec hi

/-- The vector decoder of the encapsulator of epoch `j` at `ct1Sampled` holds chunks of the
vector of `rk`. -/
theorem braidDec_ek_c1s {κ : ℕ → Key} {j ts i k : ℕ} {c : Ch} {rk : KC} {r : EC} {ct1 : W}
    {es : ES} {dec : List (ℕ × Ch)} {kd : BraidKind} (hkd : kd = .ek ∨ kd = .ekAck)
    {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.ct1Sampled j ct1 es k dec) b) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨j, .chunk kd i c⟩, ts) b (.ct1Sampled j ct1 es k dec)) :
    DecIn E (addChunk dec i c) (K.keyGen rk).2.2 := by
  obtain ⟨hi, p, hpay, rfl⟩ := braidMsgOk_chunk E hm (by rcases hkd with rfl | rfl <;> rfl)
  rcases hp with hp | hp <;> cases hp <;> rcases hkd with rfl | rfl <;>
    simp only [payOf, reduceCtorEq] at hpay <;>
    rename_i hdec <;>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hpay <;>
    subst hpay <;>
    first
      | rw [← (hb rfl).2.1]; exact decIn_add hdec hi
      | rw [← (hb rfl).2]; exact decIn_add hdec hi

/-- The vector decoder of the encapsulator of epoch `j` at `ct1Acknowledged` holds chunks of
the vector of `rk`. -/
theorem braidDec_ek_ca {κ : ℕ → Key} {j ts i : ℕ} {c : Ch} {rk : KC} {r : EC}
    {es : ES} {dec : List (ℕ × Ch)} {kd : BraidKind} (hkd : kd = .ek ∨ kd = .ekAck)
    {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.ct1Acknowledged j es dec) b) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨j, .chunk kd i c⟩, ts) b (.ct1Acknowledged j es dec)) :
    DecIn E (addChunk dec i c) (K.keyGen rk).2.2 := by
  obtain ⟨hi, p, hpay, rfl⟩ := braidMsgOk_chunk E hm (by rcases hkd with rfl | rfl <;> rfl)
  rcases hp with hp | hp <;> cases hp
  rcases hkd with rfl | rfl <;>
    simp only [payOf] at hpay <;>
    rename_i hdec <;>
    simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hpay <;>
    subst hpay <;>
    rw [← (hb rfl).2.1] <;>
    exact decIn_add hdec hi

/-- The second-ciphertext decoder of the key generator of epoch `j` holds chunks of the second
ciphertext of `rk` and `r`. -/
theorem braidDec_ct2 {κ : ℕ → Key} {j ts i k : ℕ} {c : Ch} {rk : KC} {r : EC} {dk : DK}
    {ekv ct1 : W} {dec : List (ℕ × Ch)} {b : BraidState DK ES W Ch}
    (hp : BraidPairOr K E kdf κ (.ekSentCt1Received j dk ekv ct1 k dec) b)
    (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨j, .chunk .ct2 i c⟩, ts) b (.ekSentCt1Received j dk ekv ct1 k dec)) :
    DecIn E (addChunk dec i c)
      (K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2) := by
  obtain ⟨hi, p, hpay, rfl⟩ := braidMsgOk_chunk E hm rfl
  rcases hp with hp | hp <;> cases hp <;> simp only [payOf, reduceCtorEq] at hpay
  rename_i hdec
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hpay
  subst hpay
  rw [← hb rfl]
  exact decIn_add hdec hi

/-- **A send of the programmed Braid is a send of the Braid** at a state holding the values of
`rk` and `r`, on coins that are `rk` at the key generation and `r` at the first encapsulation of
epoch `j`. -/
theorem braidSimF_send_eq (j : ℕ) (rk : KC) (r : EC) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (c : KC × EC) (h1 : s = .keysUnsampled j → c.1 = rk)
    (h2 : ∀ hd, s = .headerReceived j hd → hd = (K.keyGen rk).2.1 ∧ c.2 = r) :
    (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
        (K.encaps1 (K.keyGen rk).2.1 r).2.1).send P s c = (mlkemBraid K E kdf).send P s c := by
  simp only [braidSimF, mlkemBraid]
  split_ifs with he
  · cases s <;> simp only [ep] at he <;> subst he <;>
      simp_all [braidSend, IncrKEM.progFull, viewKdf, cpaView]
  · rfl

/-- A send of the programmed Braid keeps the values of `rk` and `r` in the sender's state. -/
theorem braidSimF_send_stOk (j : ℕ) (rk : KC) (r : EC) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (c : KC × EC) (h : braidStOk K j rk r s) :
    braidStOk K j rk r ((braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
        (K.encaps1 (K.keyGen rk).2.1 r).2.1).send P s c).2.2.2 := by
  simp only [braidSimF]
  split_ifs with he
  · cases s <;> simp only [ep] at he <;> subst he <;>
      simp_all [braidSend, IncrKEM.progFull, viewKdf, cpaView, braidStOk]
  · exact braidStOk_of_ep_ne K j rk r _ (by rw [braidSend_ep]; exact he)

/-- Decapsulation is correct on the key-generation coins `rk` and the encapsulation coins `r`
of the incremental encapsulation: the decapsulation of the first ciphertext and of the second
ciphertext from the encapsulation state is the shared secret of `encaps1`. -/
def IncrKEM.SplitGood (rk : KC) (r : EC) : Prop :=
  K.decaps (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).1
      (K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2) =
    (K.encaps1 (K.keyGen rk).2.1 r).2.2

/-- The failure probability of the incremental KEM: the probability, over the key-generation
and the encapsulation coins, that decapsulation is not correct on them (`IncrKEM.SplitGood`). -/
noncomputable def IncrKEM.splitFailProb : ℝ≥0∞ :=
  (K.kgCoins.bind fun rk => K.encCoins.map fun r => (rk, r)).toOuterMeasure
    {x | ¬ K.SplitGood x.1 x.2}

/-- **A receive of the programmed Braid is a receive of the Braid** at a state holding the
values of `rk` and `r`, paired with a peer holding them, on a correct message of the peer, when
decapsulation is correct on `rk` and `r`. -/
theorem braidSimF_recv_eq (j : ℕ) (rk : KC) (r : EC) (hg : K.SplitGood rk r)
    (P : SCKAParty) {κ : ℕ → Key} {a b : BraidState DK ES W Ch} (ρ : BraidMsg Ch) (ts : ℕ)
    (hp : BraidPairOr K E kdf κ a b) (ha : braidStOk K j rk r a) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (ρ, ts) b a) :
    (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
        (K.encaps1 (K.keyGen rk).2.1 r).2.1).recv P a ρ = (mlkemBraid K E kdf).recv P a ρ := by
  obtain ⟨e', body⟩ := ρ
  simp only [braidSimF, mlkemBraid]
  split_ifs with he
  swap
  · rfl
  simp only [braidRecv]
  suffices h : braidRecvAt (K.progFull (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
      (K.encaps1 (K.keyGen rk).2.1 r).2.1) E (fun k _ => k) a e' body =
      braidRecvAt K E kdf a e' body by rw [h]
  rcases body with _ | ⟨kd, i, c⟩
  · cases a <;> rfl
  cases a <;> cases kd <;> simp only [ep] at he <;> subst he <;> simp only [braidRecvAt] <;>
    split_ifs with he' <;> (try rfl) <;> subst he'
  · simp only [ct2Step]
    split_ifs with hn
    · have hd := decIn_decode (braidDec_ct2 K E kdf hp hb hm) hn
      obtain ⟨rfl, rfl, rfl⟩ := ha rfl
      rw [hd, show _ = _ from hg]
      simp [IncrKEM.progFull, viewKdf, cpaView]
    · rfl
  · simp only [ackStep]
    split_ifs with hn
    · rw [decIn_decode (braidDec_ek_c1s K E kdf (Or.inr rfl) hp hb hm) hn, (ha rfl).2]
      simp [IncrKEM.progFull, viewKdf, cpaView]
    · rfl
  · simp only [ackStep]
    split_ifs with hn
    · rw [decIn_decode (braidDec_ek_ca K E kdf (Or.inl rfl) hp hb hm) hn, ha rfl]
      simp [IncrKEM.progFull, viewKdf, cpaView]
    · rfl
  · simp only [ackStep]
    split_ifs with hn
    · rw [decIn_decode (braidDec_ek_ca K E kdf (Or.inr rfl) hp hb hm) hn, ha rfl]
      simp [IncrKEM.progFull, viewKdf, cpaView]
    · rfl
  · obtain ⟨-, rfl, rfl⟩ := ha rfl
    simp [IncrKEM.progFull, viewKdf, cpaView]

/-- A send keeps a pair of states at some key sequence, whether or not decapsulation is
correct: a first encapsulation pairs with the key sequence of the decapsulated key. -/
theorem braidSend_pairOr_exists {κ : ℕ → Key} {a b : BraidState DK ES W Ch} (hpos : 0 < ep a)
    (h : BraidPairOr K E kdf κ a b) (r : KC × EC) :
    ∃ κ', BraidPairOr K E kdf κ' (braidSend K E kdf a r).2.2.2 b := by
  by_cases hhr : ∃ e hd dk ekv k, a = .headerReceived e hd ∧ b = .keysSampled e dk hd ekv k
  · obtain ⟨e, hd, dk, ekv, k, rfl, rfl⟩ := hhr
    exact ⟨fun _ => kdf (K.decaps dk (K.encaps1 hd r.2).1
      (K.encaps2 (K.encaps1 hd r.2).2.1 ekv)) e, Or.inr (by simp only [braidSend]; exact .ksC1 rfl)⟩
  · obtain ⟨κ', hp, -⟩ := braidSend_pair_local hpos h r fun e hd dk ekv k ha hb =>
      (hhr ⟨e, hd, dk, ekv, k, ha, hb⟩).elim
    exact ⟨κ', hp⟩

/-- The number of keys after a send: unchanged without a key output, and the epoch `t` of a key
output `(t, I)`, which is the next epoch. -/
theorem braidSend_nk {a : BraidState DK ES W Ch} (hpos : 0 < ep a) (r : KC × EC) :
    ((braidSend K E kdf a r).1 = none → nk (braidSend K E kdf a r).2.2.2 = nk a) ∧
      ∀ t I, (braidSend K E kdf a r).1 = some (t, I) →
        t = nk a + 1 ∧ nk (braidSend K E kdf a r).2.2.2 = t := by
  cases a <;> simp_all [braidSend, nk, ep]
  omega

/-- A receive of the Braid keeps the values of `rk` and `r` in the receiver's state, from a
state paired with a peer holding them, on a correct message of the peer. -/
theorem braidStOk_recv (j : ℕ) (rk : KC) (r : EC)
    {κ : ℕ → Key} {a b : BraidState DK ES W Ch} (e' : ℕ) (body : BraidBody Ch) (ts : ℕ)
    (hp : BraidPairOr K E kdf κ a b) (ha : braidStOk K j rk r a) (hb : braidStOk K j rk r b)
    (hm : BraidMsgOk E (⟨e', body⟩, ts) b a) :
    braidStOk K j rk r (braidRecvAt K E kdf a e' body).2 := by
  rcases body with _ | ⟨kd, i, c⟩
  · cases a <;> simp only [braidRecvAt] <;> (try split_ifs) <;> first | exact ha | trivial
  cases a <;> cases kd <;> simp only [braidRecvAt] <;> (try split_ifs with he') <;>
    (try first | exact ha | trivial)
  all_goals subst he'
  · simp only [ct1Step]
    split_ifs with hn
    · intro hej
      subst hej
      have hk := ha rfl
      exact ⟨by rw [hk], by rw [hk], decIn_decode (braidDec_ct1_ks K E kdf hp hb hm) hn⟩
    · intro hej
      subst hej
      have hk := ha rfl
      exact ⟨by rw [hk], by rw [hk]⟩
  · simp only [ct1Step]
    split_ifs with hn
    · intro hej
      subst hej
      have hk := ha rfl
      exact ⟨hk.1, hk.2, decIn_decode (braidDec_ct1_hs K E kdf hp hb hm) hn⟩
    · exact ha
  · simp only [ct2Step]
    split_ifs
    · trivial
    · exact ha
  · simp only [hdrStep]
    split_ifs with hn
    · intro hej
      subst hej
      exact decIn_decode (braidDec_hdr K E kdf hp hb hm) hn
    · trivial
  · simp only [ekStep]
    split_ifs with hn
    · intro hej
      subst hej
      exact ⟨(ha rfl).1, (ha rfl).2,
        decIn_decode (braidDec_ek_c1s K E kdf (Or.inl rfl) hp hb hm) hn⟩
    · exact ha
  · simp only [ackStep]
    split_ifs with hn
    · intro hej
      subst hej
      rw [decIn_decode (braidDec_ek_c1s K E kdf (Or.inr rfl) hp hb hm) hn, (ha rfl).2]
    · intro hej
      subst hej
      exact (ha rfl).2
  · simp only [ackStep]
    split_ifs with hn
    · intro hej
      subst hej
      rw [decIn_decode (braidDec_ek_ca K E kdf (Or.inl rfl) hp hb hm) hn, ha rfl]
    · exact ha
  · simp only [ackStep]
    split_ifs with hn
    · intro hej
      subst hej
      rw [decIn_decode (braidDec_ek_ca K E kdf (Or.inr rfl) hp hb hm) hn, ha rfl]
    · exact ha
  · intro hej
    subst hej
    obtain ⟨-, h2, h3⟩ := ha rfl
    rw [h2, h3]

/-- A send of the Braid keeps the states and messages of a Braid run, whether or not its message
is recorded, and whether or not decapsulation is correct. -/
theorem braidShape_send
    {st : SCKAParty → BraidState DK ES W Ch} {msgs msgs' : SCKAParty → List (BraidMsg Ch × ℕ)}
    (h : BraidShape K E kdf st msgs) (P : SCKAParty) (r : KC × EC)
    (hmsgs : msgs' = msgs ∨ msgs' = Function.update msgs P (msgs P ++
      [((braidSend K E kdf (st P) r).2.1, (braidSend K E kdf (st P) r).2.2.1)])) :
    BraidShape K E kdf (Function.update st P (braidSend K E kdf (st P) r).2.2.2) msgs' := by
  obtain ⟨hpos, ⟨κ, hpair⟩, hmsg⟩ := h
  have hpP := pairOr_party hpair P
  obtain ⟨κ', hp'⟩ := braidSend_pairOr_exists K E kdf (hpos P) hpP r
  have hsm := braidSend_senderMono (K := K) (E := E) (kdf := kdf) (st P) (st P.other) r
  have hrm := braidSend_recvMono hpP r
  have hnew := braidSend_msgOk (K := K) (E := E) (kdf := kdf) (hpos P) r (st P.other)
  have hep := braidSend_ep (K := K) (E := E) (kdf := kdf) (st P) r
  have hne := party_other_ne P
  refine ⟨fun Q => ?_, ⟨κ', pairOr_update hp'⟩, fun Q m hm => ?_⟩
  · rcases eq_or_ne Q P with rfl | hQ
    · rw [Function.update_self, hep]
      exact hpos Q
    · rw [Function.update_of_ne hQ]
      exact hpos Q
  · rcases eq_or_ne Q P with rfl | hQ
    · rw [Function.update_self, Function.update_of_ne hne]
      have hm' : m ∈ msgs Q ∨ m = ((braidSend K E kdf (st Q) r).2.1,
          (braidSend K E kdf (st Q) r).2.2.1) := by
        rcases hmsgs with rfl | rfl
        · exact Or.inl hm
        · simpa using hm
      rcases hm' with hm' | rfl
      · exact msgOk_sender (hmsg Q m hm') hsm
      · exact hnew
    · obtain rfl := party_eq_other hQ
      have hm' : m ∈ msgs P.other := by
        rcases hmsgs with rfl | rfl
        · exact hm
        · simpa [Function.update_of_ne hQ] using hm
      rw [Function.update_of_ne hQ, party_other_other, Function.update_self]
      have h1 := hmsg _ m hm'
      rw [party_other_other] at h1
      exact msgOk_receiver h1 hrm

/-- A receive of a recorded message keeps the states and messages of a Braid run. -/
theorem braidShape_recv {st : SCKAParty → BraidState DK ES W Ch}
    {msgs : SCKAParty → List (BraidMsg Ch × ℕ)} (h : BraidShape K E kdf st msgs)
    (P : SCKAParty) {n : ℕ} {ρ : BraidMsg Ch} {ts : ℕ}
    (hm : msgAt (msgs P.other) n = some (ρ, ts)) :
    BraidShape K E kdf (Function.update st P (braidRecv K E kdf (st P) ρ).2.2) msgs := by
  obtain ⟨hpos, ⟨κ, hpair⟩, hmsg⟩ := h
  have hmok := hmsg P.other _ (msgAt_mem_of_eq_some hm)
  rw [party_other_other] at hmok
  obtain ⟨e', body⟩ := ρ
  have hpP := pairOr_party hpair P
  obtain ⟨⟨κ', hp', -⟩, hsm, hrm, -, hle2⟩ := braidRecv_step (hpos P) hpP hmok
  have hne := party_other_ne P
  refine ⟨fun Q => ?_, ⟨κ', pairOr_update hp'⟩, fun Q m hm' => ?_⟩
  · rcases eq_or_ne Q P with rfl | hQ
    · rw [Function.update_self]
      exact lt_of_lt_of_le (hpos Q) hle2
    · rw [Function.update_of_ne hQ]
      exact hpos Q
  · rcases eq_or_ne Q P with rfl | hQ
    · rw [Function.update_self, Function.update_of_ne hne]
      exact msgOk_sender (hmsg Q m hm') hsm
    · obtain rfl := party_eq_other hQ
      rw [Function.update_of_ne hQ, party_other_other, Function.update_self]
      have h1 := hmsg _ m hm'
      rw [party_other_other] at h1
      exact msgOk_receiver h1 hrm

/-! ### The roles of the parties and the epoch key of the simulator -/

/-- The key-generator states of the Braid. -/
def braidIsKG : BraidState DK ES W Ch → Bool
  | .keysUnsampled _ | .keysSampled .. | .headerSent .. | .ct1Received ..
  | .ekSentCt1Received .. => true
  | _ => false

/-- The role of party `P` in a state: a positive epoch, and the key generator exactly at the
epochs of the parity of `P` (`A` at odd epochs, `B` at even epochs). -/
def braidRoleOk (P : SCKAParty) (s : BraidState DK ES W Ch) : Prop :=
  0 < ep s ∧ (braidIsKG s = true ↔ (P = .A ↔ ep s % 2 = 1))

/-- The encapsulator states of epoch `j` after its first encapsulation. -/
def braidEncPast (j : ℕ) : BraidState DK ES W Ch → Prop
  | .ct1Sampled e .. | .ct1Acknowledged e .. | .ekReceivedCt1Sampled e ..
  | .ct2Sampled e .. => e = j
  | _ => False

/-- The key-generator states of epoch `j` after decoding the first ciphertext. -/
def braidKgPast (j : ℕ) : BraidState DK ES W Ch → Prop
  | .ct1Received e .. | .ekSentCt1Received e .. => e = j
  | _ => False

/-- The encapsulator of epoch `j`: `A` at even epochs, `B` at odd epochs. -/
def braidEncParty (j : ℕ) : SCKAParty := if j % 2 = 0 then .A else .B

/-- A send keeps the role of its party. -/
theorem braidSend_roleOk {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W) (kdf' : SS' → ℕ → Key)
    (P : SCKAParty) (s : BraidState DK ES W Ch) (c : KC × EC) (h : braidRoleOk P s) :
    braidRoleOk P (braidSend K' E kdf' s c).2.2.2 := by
  cases s <;> simpa [braidSend, braidRoleOk, braidIsKG, ep] using h

/-- A receive keeps the role of its party. -/
theorem braidRecvAt_roleOk {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (P : SCKAParty) (s : BraidState DK ES W Ch) (e' : ℕ)
    (b : BraidBody Ch) (h : braidRoleOk P s) :
    braidRoleOk P (braidRecvAt K' E kdf' s e' b).2 := by
  rcases b with _ | ⟨kd, i, c⟩ <;> cases s <;> (try cases kd) <;> simp only [braidRecvAt] <;>
    (try split_ifs) <;> (try simp only [ct1Step, ackStep, ct2Step, hdrStep, ekStep]) <;>
    (try split_ifs) <;> cases P <;> simp_all [braidRoleOk, braidIsKG, ep] <;> omega

/-- A state after the first encapsulation of epoch `j`, or at a later epoch, stays so under a
send. -/
theorem braidSend_encPost {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (j : ℕ) (s : BraidState DK ES W Ch) (c : KC × EC)
    (h : braidEncPast j s ∨ j < ep s) :
    braidEncPast j (braidSend K' E kdf' s c).2.2.2 ∨ j < ep (braidSend K' E kdf' s c).2.2.2 := by
  cases s <;> simp_all [braidSend, braidEncPast, ep]

/-- A state after the first encapsulation of epoch `j`, or at a later epoch, stays so under a
receive. -/
theorem braidRecvAt_encPost {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (j : ℕ) (s : BraidState DK ES W Ch) (e' : ℕ) (b : BraidBody Ch)
    (h : braidEncPast j s ∨ j < ep s) :
    braidEncPast j (braidRecvAt K' E kdf' s e' b).2 ∨
      j < ep (braidRecvAt K' E kdf' s e' b).2 := by
  rcases b with _ | ⟨kd, i, c⟩ <;> cases s <;> (try cases kd) <;> simp only [braidRecvAt] <;>
    (try split_ifs) <;> (try simp only [ct1Step, ackStep, ct2Step, hdrStep, ekStep]) <;>
    (try split_ifs) <;> simp_all [braidEncPast, ep] <;> omega

/-- A send from a state before the first encapsulation and the first-ciphertext decoding of
epoch `j`, other than the first encapsulation of epoch `j`, stays before them. -/
theorem braidSend_pre {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W) (kdf' : SS' → ℕ → Key)
    (j : ℕ) (s : BraidState DK ES W Ch) (c : KC × EC) (h1 : ¬ braidEncPast j s)
    (h2 : ¬ braidKgPast j s) (h3 : ∀ hd, s ≠ .headerReceived j hd) :
    ¬ braidEncPast j (braidSend K' E kdf' s c).2.2.2 ∧
      ¬ braidKgPast j (braidSend K' E kdf' s c).2.2.2 := by
  cases s <;> simp_all [braidSend, braidEncPast, braidKgPast]

/-- A receive from a state before the first encapsulation and the first-ciphertext decoding of
epoch `j`, of a message that is not a first-ciphertext chunk of epoch `j`, stays before them. -/
theorem braidRecvAt_pre {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (j : ℕ) (s : BraidState DK ES W Ch) (e' : ℕ) (b : BraidBody Ch)
    (h1 : ¬ braidEncPast j s) (h2 : ¬ braidKgPast j s)
    (h3 : ∀ i c, b = .chunk .ct1 i c → e' ≠ j) :
    ¬ braidEncPast j (braidRecvAt K' E kdf' s e' b).2 ∧
      ¬ braidKgPast j (braidRecvAt K' E kdf' s e' b).2 := by
  rcases b with _ | ⟨kd, i, c⟩ <;> cases s <;> (try cases kd) <;> simp only [braidRecvAt] <;>
    (try split_ifs) <;> (try simp only [ct1Step, ackStep, ct2Step, hdrStep, ekStep]) <;>
    (try split_ifs) <;> simp_all [braidEncPast, braidKgPast]

/-- A send outputs a key only at the first encapsulation of the epoch of its state. -/
theorem braidSend_key_hr {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (s : BraidState DK ES W Ch) (c : KC × EC) {t : ℕ} {I : Key}
    (h : (braidSend K' E kdf' s c).1 = some (t, I)) : ∃ hd, s = .headerReceived t hd := by
  cases s <;> simp_all [braidSend]

/-- A receive outputs a key only at the second-ciphertext decoding of the epoch of its
state. -/
theorem braidRecvAt_key_ec {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (s : BraidState DK ES W Ch) (e' : ℕ) (b : BraidBody Ch) {t : ℕ}
    {I : Key} (h : (braidRecvAt K' E kdf' s e' b).1 = some (t, I)) :
    ∃ dk ekv ct1 k dec, s = .ekSentCt1Received t dk ekv ct1 k dec := by
  rcases b with _ | ⟨kd, i, c⟩ <;> cases s <;> (try cases kd) <;> simp only [braidRecvAt] at h <;>
    (try split_ifs at h) <;> (try simp only [ct2Step] at h) <;> (try split_ifs at h) <;>
    simp_all

/-- The message of a send has the epoch of its state, and a first-ciphertext chunk comes from
the first encapsulation or a later encapsulator state of that epoch. -/
theorem braidSend_msg_ct1 {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W)
    (kdf' : SS' → ℕ → Key) (s : BraidState DK ES W Ch) (c : KC × EC) :
    (braidSend K' E kdf' s c).2.1.epoch = ep s ∧
      ∀ i x, (braidSend K' E kdf' s c).2.1.body = .chunk .ct1 i x →
        (∃ hd, s = .headerReceived (ep s) hd) ∨ braidEncPast (ep s) s := by
  cases s <;> simp [braidSend, chunkMsg, ep, braidEncPast]

end Shadow

section Hop

open BraidState

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES]
  [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key] [Fintype Key]
  [Nonempty Key] [Fintype SS] [Nonempty SS]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (q : ℕ)

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- The end of a relabelled send leaves the states and messages, or moves the sender to the
next state of the send output, recording its message or not. -/
theorem sckaTSendTailR_support_data
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (so : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch) (r : KC × EC) (lk : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTSendTailR C P so r lk d).support, (y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs) ∨
      (y.2.1.st = Function.update d.st P so.2.2.2 ∧ (y.2.1.msgs = d.msgs ∨
        y.2.1.msgs = Function.update d.msgs P (d.msgs P ++ [(so.2.1, so.2.2.1)]))) := by
  intro y hy
  rcases so with ⟨_ | ⟨t, I⟩, m, ts, s'⟩ <;>
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;> simp

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- A relabelled send leaves the states and messages, or moves the sender by a send of the
scheme on coins of the coin distribution, recording its message or not. -/
theorem sckaTSendHybRc_support_data
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC))
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (i : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTSendHybRc C cn i P leak d).support, (y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs) ∨
      ∃ c ∈ (cn P leak d).support,
        y.2.1.st = Function.update d.st P (C.send P (d.st P) c).2.2.2 ∧
        (y.2.1.msgs = d.msgs ∨ y.2.1.msgs = Function.update d.msgs P (d.msgs P ++
          [((C.send P (d.st P) c).2.1, (C.send P (d.st P) c).2.2.1)])) := by
  intro y hy
  simp only [sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
  obtain ⟨c, hc, so, hso, hy⟩ := hy
  have h2 := sckaHybKey_support_snd i _ so hso
  have hcase : (y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs) ∨ ∃ lk,
      ∃ d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key, d'.st = d.st ∧
        d'.msgs = d.msgs ∧ y ∈ (sckaTSendTailR C P so c lk d').support := by
    split_ifs at hy
    · exact Or.inr ⟨true, { d with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) },
        rfl, rfl, hy⟩
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨false, d, rfl, rfl, hy⟩
  rcases hcase with h | ⟨lk, d', hst, hms, hy'⟩
  · exact Or.inl h
  rcases sckaTSendTailR_support_data C P so c lk d' y hy' with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · exact Or.inl ⟨h1.trans hst, h3.trans hms⟩
  · right
    refine ⟨c, hc, ?_, ?_⟩
    · rw [h1, hst, h2]
    · rw [hms, h2] at h3
      exact h3

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- A relabelled receive leaves the states and messages, or moves the receiver by a receive of
the scheme on a recorded message of the peer. -/
theorem sckaTRecvCopy_support_data
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (n : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTRecvCopy C P n d).support, (y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs) ∨
      ∃ ρ ts, msgAt (d.msgs P.other) n = some (ρ, ts) ∧
        y.2.1.st = Function.update d.st P (C.recv P (d.st P) ρ).2.2 ∧ y.2.1.msgs = d.msgs := by
  intro y hy
  unfold sckaTRecvCopy at hy
  rcases hm : msgAt (d.msgs P.other) n with _ | ⟨ρ, ts⟩ <;> rw [hm] at hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl⟩
  · right
    refine ⟨ρ, ts, rfl, ?_⟩
    rcases hro : C.recv P (d.st P) ρ with ⟨_ | ⟨t, I⟩, tr, s'⟩ <;>
      simp only [hro, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;> simp

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- Two schemes whose receives agree at the recorded messages of the peer give the same
relabelled receive. -/
theorem sckaTRecvCopy_congr
    (C C' : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (n : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (h : ∀ ρ ts, msgAt (d.msgs P.other) n = some (ρ, ts) →
      C.recv P (d.st P) ρ = C'.recv P (d.st P) ρ) :
    sckaTRecvCopy C P n d = sckaTRecvCopy C' P n d := by
  unfold sckaTRecvCopy
  rcases hm : msgAt (d.msgs P.other) n with _ | ⟨ρ, ts⟩
  · rfl
  · simp only [h ρ ts hm]
    rfl

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- A leaking send yields at every coin whose send makes a challenged epoch vulnerable. -/
theorem sckaTSendHybRc_eq_yield
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC))
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (i : ℕ) (P : SCKAParty) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hv : ∀ c, ¬ ((C.vuln (C.send P (d.st P) c).2.2.2 \ C.vuln (d.st P)) ∩ d.chal = ∅)) :
    sckaTSendHybRc C cn i P true d = sckaTYield C d := by
  unfold sckaTSendHybRc
  refine (PMF.bind_congr_support _ _ (fun _ => sckaTYield C d) fun c _ => ?_).trans
    (PMF.bind_const _ _)
  refine (PMF.bind_congr_support _ _ (fun _ => sckaTYield C d) fun so hso => ?_).trans
    (PMF.bind_const _ _)
  simp only [↓reduceIte]
  refine ite_eq_right_iff.mpr fun h => absurd h ?_
  rw [sckaHybKey_support_snd i _ so hso]
  exact hv c

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **A send of the programmed Braid is a send of the Braid** in the relabelled hybrid with the
coins `cnKE j rk r`, from cells of a Braid run whose states hold the values of `rk` and `r`. -/
theorem braidSimF_sendHybRc_eq (i j : ℕ) (rk : KC) (r : EC) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hsh : BraidShape K E kdf d.st d.msgs) (hok : ∀ Q, braidStOk K j rk r (d.st Q)) :
    sckaTSendHybRc (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
        (K.encaps1 (K.keyGen rk).2.1 r).2.1) (cnKE K E kdf j rk r) i P leak d =
      sckaTSendHybRc (mlkemBraid K E kdf) (cnKE K E kdf j rk r) i P leak d := by
  obtain ⟨-, ⟨κ, hpair⟩, -⟩ := hsh
  have hpP := pairOr_party hpair P
  by_cases hy : leak = true ∧ j ∈ d.chal ∧
      (d.st P = .keysUnsampled j ∨ ∃ h, d.st P = .headerReceived j h)
  · obtain ⟨rfl, hj, hst⟩ := hy
    rw [sckaTSendHybRc_eq_yield _ _ i P d, sckaTSendHybRc_eq_yield _ _ i P d]
    · rfl
    all_goals
      intro c
      rcases hst with hh | ⟨h, hh⟩ <;>
        simp [braidSimF, mlkemBraid, hh, braidSend, vuln, ep, hj]
  have hsend : ∀ c ∈ (cnKE K E kdf j rk r P leak d).support,
      (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
        (K.encaps1 (K.keyGen rk).2.1 r).2.1).send P (d.st P) c =
        (mlkemBraid K E kdf).send P (d.st P) c := by
    intro c hc
    refine braidSimF_send_eq K E kdf j rk r P _ c (fun hst => ?_) (fun hd hst => ?_)
    · have hb : d.st P.other = .noHeaderReceived j [] := by
        rw [hst] at hpP
        exact braidPairOr_ku K E kdf hpP
      have hnl : ¬ (leak = true ∧ j ∈ d.chal) := fun h => hy ⟨h.1, h.2, Or.inl hst⟩
      have htk : trigKG DK ES W Ch j P leak d = true := by
        cases leak <;> cases P <;> simp_all [trigKG, preKGD, preKG, SCKAParty.other]
      simp only [cnKE, htk, ite_true] at hc
      obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
      rfl
    · obtain ⟨dk', ekv', k', hb⟩ : ∃ dk ekv k, d.st P.other = .keysSampled j dk hd ekv k := by
        rw [hst] at hpP
        exact braidPairOr_hr K E kdf hpP
      have hh : hd = (K.keyGen rk).2.1 := by
        have := hok P
        rw [hst] at this
        exact this rfl
      refine ⟨hh, ?_⟩
      have hnl : ¬ (leak = true ∧ j ∈ d.chal) := fun h => hy ⟨h.1, h.2, Or.inr ⟨hd, hst⟩⟩
      have htk : trigKG DK ES W Ch j P leak d = false := by
        simp [trigKG, hst]
      have hte : trigENC DK ES W Ch j P leak d = true := by
        cases leak <;> cases P <;> simp_all [trigENC, preENCD, preENC, SCKAParty.other]
      simp only [cnKE, htk, hte, ite_true, Bool.false_eq_true, ite_false] at hc
      obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
      rfl
  unfold sckaTSendHybRc
  refine PMF.bind_congr_support _ _ _ fun c hc => ?_
  rw [hsend c hc]
  rfl

variable (DK ES W Ch) in
/-- The invariant of the relabelled hybrid of the Braid with the coins of epoch `j` fixed: the
game has stopped, or the initialisation has not been called and the cells are the initial ones,
or the cells are those of a Braid run whose states hold the values of `rk` and `r`. -/
def braidShTInv (j : ℕ) (rk : KC) (r : EC)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) : Prop :=
  s.stopped = true ∨ (s.used .init () = false ∧ s.data = sckaData0) ∨
    (s.used .init () = true ∧ BraidShape K E kdf s.data.st s.data.msgs ∧
      ∀ P, braidStOk K j rk r (s.data.st P))

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **A call of the programmed Braid is a call of the Braid** in the relabelled hybrid with the
coins `cnKE j rk r`, under the invariant `braidShTInv`, when decapsulation is correct on `rk`
and `r`. -/
theorem braidHybRc_simF_oracle_eq (i j : ℕ) (ideal : Bool)
    (rk : KC) (r : EC) (hg : K.SplitGood rk r)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (hN : braidShTInv DK ES W Ch K E kdf q j rk r s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    (sckaTKeyedHybRc (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r)) (K.keyGen rk).1
        (K.encaps1 (K.keyGen rk).2.1 r).2.1) q (cnKE K E kdf j rk r) i ideal).oracle () s a =
      (sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) i ideal).oracle () s a := by
  obtain ⟨o, k, x⟩ := a
  simp only [sckaTKeyedHybRc]
  split_ifs with hb
  · rfl
  have hbody : sckaTBodyHybRc (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r))
      (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).2.1) (cnKE K E kdf j rk r) i ideal o x
        s.data =
      sckaTBodyHybRc (mlkemBraid K E kdf) (cnKE K E kdf j rk r) i ideal o x s.data := by
    rcases hN with hst | ⟨hu, -⟩ | ⟨hu, hsh, hok⟩
    · exact (hb (by simp [hst])).elim
    · rcases o with _ | P | P | _ | P
      · rfl
      all_goals exact (hb (by simp [SckaTSt.avail, hu])).elim
    · rcases o with _ | P | P | _ | P
      · exact (hb (by cases k; simp [hu])).elim
      · exact braidSimF_sendHybRc_eq K E kdf i j rk r P x s.data hsh hok
      · refine sckaTRecvCopy_congr _ _ P x s.data fun ρ ts hm => ?_
        obtain ⟨-, ⟨κ, hpair⟩, hmsg⟩ := hsh
        have hmok := hmsg P.other _ (msgAt_mem_of_eq_some hm)
        rw [party_other_other] at hmok
        exact braidSimF_recv_eq K E kdf j rk r hg P ρ ts (pairOr_party hpair P) (hok P)
          (hok P.other) hmok
      · rfl
      · rfl
  rw [hbody]
  rfl

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The invariant `braidShTInv` is kept** by every call of the relabelled hybrid of the Braid
with the coins `cnKE j rk r`. -/
theorem braidShTInv_pres (i j : ℕ) (ideal : Bool)
    (rk : KC) (r : EC) (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (hN : braidShTInv DK ES W Ch K E kdf q j rk r s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    ∀ x ∈ ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) i ideal).oracle ()
      s a).support, braidShTInv DK ES W Ch K E kdf q j rk r x.2 := by
  intro x hx
  obtain ⟨o, k, arg⟩ := a
  by_cases hb : (s.stopped || s.used o k || !s.avail q o) = true
  · simp only [sckaTKeyedHybRc, hb, ite_true, PMF.support_pure] at hx
    subst hx
    exact hN
  simp only [sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false] at hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  rcases hN with hst | ⟨hu, hd⟩ | ⟨hu, hsh, hok⟩
  · exact (hb (by simp [hst])).elim
  · rcases o with _ | P | P | _ | P
    · simp only [sckaTBodyHybRc, sckaTInit, hd, PMF.support_bind, PMF.support_pure,
        Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨_, _, rfl⟩ := hy
      refine Or.inr (Or.inr ⟨by cases k; rfl, ⟨fun P => ?_, ⟨fun _ => default, Or.inl .ku⟩,
        fun P m hm => ?_⟩, fun P => ?_⟩)
      · cases P <;> simp [mlkemBraid, ep]
      · simp [sckaData0] at hm
      · cases P <;> trivial
    all_goals exact (hb (by simp [SckaTSt.avail, hu])).elim
  have hU : Function.update s.used o (Function.update (s.used o) k true) SckaOrc.init () =
      true := by
    rcases o with _ | P | P | _ | P
    · exact (hb (by cases k; simp [hu])).elim
    all_goals exact (sckaTSt_used_update_init q s _ (by intro h; cases h) _).trans hu
  refine Or.inr (Or.inr ⟨hU, ?_⟩)
  rcases o with _ | P | P | _ | P
  · exact (hb (by cases k; simp [hu])).elim
  · have hy' : y ∈ (sckaTSendHybRc (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r))
        (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).2.1) (cnKE K E kdf j rk r) i P arg
          s.data).support := by
      rw [braidSimF_sendHybRc_eq K E kdf i j rk r P arg s.data hsh hok]
      exact hy
    refine ⟨?_, fun Q => ?_⟩
    · rcases sckaTSendHybRc_support_data (mlkemBraid K E kdf) _ i P arg s.data y hy with
        ⟨h1, h2⟩ | ⟨c, -, h1, h2⟩
      · rw [h1, h2]
        exact hsh
      · rw [h1]
        exact braidShape_send K E kdf hsh P c h2
    · rcases sckaTSendHybRc_support_data (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r))
          (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).2.1) (cnKE K E kdf j rk r) i P arg
          s.data y hy' with ⟨h1, -⟩ | ⟨c, -, h1, -⟩
      · rw [h1]
        exact hok Q
      · rw [h1]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [Function.update_self]
          exact braidSimF_send_stOk K E kdf j rk r Q _ c (hok Q)
        · rw [Function.update_of_ne hQ]
          exact hok Q
  · rcases sckaTRecvCopy_support_data (mlkemBraid K E kdf) P arg s.data y hy with
      ⟨h1, h2⟩ | ⟨ρ, ts, hm, h1, h2⟩
    · rw [h1, h2]
      exact ⟨hsh, hok⟩
    · rw [h1, h2]
      refine ⟨braidShape_recv K E kdf hsh P hm, fun Q => ?_⟩
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        obtain ⟨-, ⟨κ, hpair⟩, hmsg⟩ := hsh
        have hmok := hmsg Q.other _ (msgAt_mem_of_eq_some hm)
        rw [party_other_other] at hmok
        exact braidStOk_recv K E kdf j rk r ρ.epoch ρ.body ts (pairOr_party hpair Q) (hok Q)
          (hok Q.other) hmok
      · rw [Function.update_of_ne hQ]
        exact hok Q
  · obtain ⟨-, hconf⟩ := sckaTChall_support (mlkemBraid K E kdf) ideal arg s.data y hy
    have hst : y.2.1.st = s.data.st := congrArg SCKAConf.st hconf
    have hms : y.2.1.msgs = s.data.msgs := congrArg SCKAConf.msgs hconf
    rw [hst, hms]
    exact ⟨hsh, hok⟩
  · obtain ⟨-, hconf⟩ := sckaTCorr_support (mlkemBraid K E kdf) P s.data y hy
    have hst : y.2.1.st = s.data.st := congrArg SCKAConf.st hconf
    have hms : y.2.1.msgs = s.data.msgs := congrArg SCKAConf.msgs hconf
    rw [hst, hms]
    exact ⟨hsh, hok⟩

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The real Braid with the coins of epoch `j` fixed is the Braid programmed with its secrets.**
With the coins `cnKE j rk r`, the relabelled hybrid `i` of the Braid has the run of the
relabelled hybrid `i` of the Braid programmed with the view of `rk` and `r` and with the
decapsulation key and the encapsulation state of `rk` and `r`, when decapsulation is correct on
`rk` and `r`. -/
theorem braidHybRc_simF_eq (i j : ℕ) (ideal : Bool)
    (rk : KC) (r : EC) (hg : K.SplitGood rk r)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) i ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init =
      OracleAdv.run
        ((sckaTKeyedHybRc (braidSimF K E kdf j (viewKdf kdf j (cpaView K rk r))
          (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).2.1) q (cnKE K E kdf j rk r) i
          ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init :=
  (OracleAdv.run_eq_run_of_inv _ _ (braidShTInv DK ES W Ch K E kdf q j rk r)
    (fun s a h => braidShTInv_pres K E kdf q i j ideal rk r s h a)
    (fun s a h => braidHybRc_simF_oracle_eq K E kdf q i j ideal rk r hg s h a) B _
    (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm

omit [Fintype SS] [Nonempty SS] in
/-- **The simulation of epoch `j`.** With the coins of epoch `j` fixed to `rk` and `r`, the
relabelled hybrid `j` of the Braid outputs `true` with epoch `j` not exposed with the
probability that the Braid simulator of epoch `j` does on the view of `rk` and `r`, when
decapsulation is correct on `rk` and `r`. -/
theorem braidEager_sim (j : ℕ) (ideal : Bool) (rk : KC) (r : EC) (hg : K.SplitGood rk r)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) j ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q j ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) =
      braidSimDist K E kdf q j ideal B (viewKdf kdf j (cpaView K rk r)) := by
  unfold braidSimDist
  rw [braidHybRc_simF_eq K E kdf q j j ideal rk r hg B]
  exact braidSimF_run_erase K E kdf q j j ideal (viewKdf kdf j (cpaView K rk r))
    (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).2.1 rk r B

omit [Fintype SS] [Nonempty SS] in
/-- **The hybrid `j`, off the exposure of epoch `j`, is the real CPA game through the
reduction.** -/
theorem braidHybDist_real (hs : K.SplitLaw) (hc : K.Correct) (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    braidHybDist K E kdf q j j ideal B true =
      prTrue (K.splitCPAReal.bind (braidRed K E kdf q j ideal B)) Heap.empty := by
  unfold braidHybDist braidRed
  rw [braidHyb_eager K E kdf q j j ideal B, splitCPAReal_eq_liftPMF, liftPMF_bind_liftPMF,
    prTrue_liftPMF, PMF.bind_bind]
  erw [PMF.map_bind]
  refine congrArg (fun f => PMF.bind K.kgCoins f true) (funext fun rk => ?_)
  erw [PMF.map_bind, PMF.bind_map]
  exact congrArg (fun f => PMF.bind K.encCoins f)
    (funext fun r => braidEager_sim K E kdf q j ideal rk r (K.decaps_encaps2 hs hc rk r) B)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- **Two averages of distributions that agree on a set of coins.** Over the key-generation and
the encapsulation coins, two families of distributions on `Bool` that agree on the coins in
`G` give probabilities of `true` within the probability of the coins outside `G`. -/
theorem absDiff_bind_bind_le (f g : KC → EC → PMF Bool) (G : KC → EC → Prop)
    (h : ∀ rk r, G rk r → f rk r = g rk r) :
    absDiff ((K.kgCoins.bind fun rk => K.encCoins.bind (f rk)) true)
        ((K.kgCoins.bind fun rk => K.encCoins.bind (g rk)) true) ≤
      (K.kgCoins.bind fun rk => K.encCoins.map fun r => (rk, r)).toOuterMeasure
        {x | ¬ G x.1 x.2} := by
  set μ := K.kgCoins.bind fun rk => K.encCoins.map fun r => (rk, r)
  have hμ : ∀ F : KC → EC → PMF Bool,
      (K.kgCoins.bind fun rk => K.encCoins.bind (F rk)) = μ.bind fun x => F x.1 x.2 := by
    intro F
    simp only [μ, PMF.bind_bind, PMF.bind_map]
    rfl
  have key : ∀ F F' : KC → EC → PMF Bool, (∀ rk r, G rk r → F rk r = F' rk r) →
      (μ.bind fun x => F x.1 x.2) true ≤
        (μ.bind fun x => F' x.1 x.2) true + μ.toOuterMeasure {x | ¬ G x.1 x.2} := by
    intro F F' hF
    rw [PMF.bind_apply, PMF.bind_apply, PMF.toOuterMeasure_apply, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : G x.1 x.2
    · simp [hF x.1 x.2 hx, Set.indicator, hx]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hx, not_false_eq_true, ite_true]
      exact le_add_left (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
  rw [hμ f, hμ g]
  unfold absDiff
  exact sup_le (tsub_le_iff_left.2 (key f g h))
    (tsub_le_iff_left.2 (key g f fun rk r hr => (h rk r hr).symm))

omit [Fintype SS] [Nonempty SS] in
/-- **The hybrid `j`, off the exposure of epoch `j`, is the real CPA game through the
reduction, up to the failure probability** of the incremental KEM. -/
theorem braidHybDist_real_le (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    absDiff (braidHybDist K E kdf q j j ideal B true)
      (prTrue (K.splitCPAReal.bind (braidRed K E kdf q j ideal B)) Heap.empty) ≤
      K.splitFailProb := by
  have h1 : braidHybDist K E kdf q j j ideal B = K.kgCoins.bind fun rk => K.encCoins.bind
      fun r => (OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) j ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q j ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) := by
    unfold braidHybDist
    rw [braidHyb_eager K E kdf q j j ideal B]
    erw [PMF.map_bind]
    refine congrArg _ (funext fun rk => ?_)
    erw [PMF.map_bind]
    rfl
  have h2 : prTrue (K.splitCPAReal.bind (braidRed K E kdf q j ideal B)) Heap.empty =
      (K.kgCoins.bind fun rk => K.encCoins.bind fun r =>
        braidSimDist K E kdf q j ideal B (viewKdf kdf j (cpaView K rk r))) true := by
    unfold braidRed
    rw [splitCPAReal_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, cpaView]
  rw [h1, h2]
  exact absDiff_bind_bind_le K _ _ K.SplitGood fun rk r hg =>
    braidEager_sim K E kdf q j ideal rk r hg B

/-! ### The epoch key of the Braid simulator drawn at its first output -/

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A send of the Braid simulator off the first encapsulation of epoch `j` does not read the
epoch key of the view. -/
theorem braidSim_send_setKey (j : ℕ) (v : BraidView W Key) (u : Key) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (c : KC × EC) (h : ∀ hd, s ≠ .headerReceived j hd) :
    (braidSim K E kdf j (viewSetKey v u)).send P s c = (braidSim K E kdf j v).send P s c := by
  simp only [braidSim, braidSimF]
  split_ifs with he
  · cases s <;> simp_all [braidSend, IncrKEM.progFull, viewSetKey, ep]
  · rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The first encapsulation of epoch `j` of the Braid simulator outputs the epoch key of the
view. -/
theorem braidSim_send_setKey_hr (j : ℕ) (v : BraidView W Key) (u : Key) (P : SCKAParty)
    (hd : W) (c : KC × EC) :
    (braidSim K E kdf j (viewSetKey v u)).send P (.headerReceived j hd) c =
      (some (j, u), ((braidSim K E kdf j v).send P (.headerReceived j hd) c).2) ∧
    ((braidSim K E kdf j v).send P (.headerReceived j hd) c).1 = some (j, v.1.2.2) := by
  simp [braidSim, braidSimF, braidSend, IncrKEM.progFull, viewSetKey, ep]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A receive of the Braid simulator off the second-ciphertext decoding of epoch `j` does not
read the epoch key of the view. -/
theorem braidSim_recv_setKey (j : ℕ) (v : BraidView W Key) (u : Key) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (m : BraidMsg Ch)
    (h : ∀ dk ekv ct1 k dec, s ≠ .ekSentCt1Received j dk ekv ct1 k dec) :
    (braidSim K E kdf j (viewSetKey v u)).recv P s m = (braidSim K E kdf j v).recv P s m := by
  simp only [braidSim, braidSimF]
  split_ifs with he
  · rcases m with ⟨e', b⟩
    cases s
    case ekSentCt1Received e dk ekv ct1 k dec =>
      simp only [ep] at he
      subst he
      exact absurd rfl (h dk ekv ct1 k dec)
    all_goals rcases b with _ | ⟨kd, i, x⟩ <;> (try cases kd) <;>
      simp_all [braidRecv, braidRecvAt, ackStep, IncrKEM.progFull, viewSetKey, ep]
  · rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A receive of the Braid simulator reads the epoch key of the view only in its key output. -/
theorem braidSim_recv_setKey_ec (j : ℕ) (v : BraidView W Key) (u : Key) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (m : BraidMsg Ch) :
    ((braidSim K E kdf j (viewSetKey v u)).recv P s m).2 =
        ((braidSim K E kdf j v).recv P s m).2 ∧
      ((braidSim K E kdf j (viewSetKey v u)).recv P s m).1.map Prod.fst =
        ((braidSim K E kdf j v).recv P s m).1.map Prod.fst := by
  by_cases hs : ∃ dk ekv ct1 k dec, s = .ekSentCt1Received j dk ekv ct1 k dec
  · obtain ⟨dk, ekv, ct1, k, dec, rfl⟩ := hs
    rcases m with ⟨e', _ | ⟨kd, i, x⟩⟩ <;> (try cases kd) <;>
      simp only [braidSim, braidSimF, braidRecv, braidRecvAt, ep, ite_true] <;>
      (try split_ifs) <;> (try simp only [ct2Step]) <;> (try split_ifs) <;> simp
  · push Not at hs
    rw [braidSim_recv_setKey K E kdf j v u P s m hs]
    exact ⟨rfl, rfl⟩

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype SS] [Nonempty SS] in
/-- The hybrid keys `j` and `j + 1` agree on a send output without a key of epoch `j`. -/
theorem sckaHybKey_succ_of_ne (j : ℕ) (so : Option (ℕ × Key) × BraidMsg Ch × ℕ ×
    BraidState DK ES W Ch) (h : ∀ t I, so.1 = some (t, I) → t ≠ j) :
    sckaHybKey (j + 1) so = sckaHybKey j so := by
  rcases so with ⟨_ | ⟨t, I⟩, rest⟩
  · rfl
  · have := h t I rfl
    simp only [sckaHybKey]
    split_ifs <;> first | rfl | omega

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The recorded key of an epoch other than `t` is not changed by recording a key of
epoch `t`. -/
theorem lookup_append_ne (l : List (ℕ × Key)) {t j : ℕ} (x : Key) (h : t ≠ j) :
    (l ++ [(t, x)]).lookup j = l.lookup j := by
  have hb : (j == t) = false := beq_false_of_ne (Ne.symm h)
  rw [List.lookup_append]
  cases l.lookup j <;> simp [List.lookup, hb]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A recorded key stays recorded. -/
theorem lookup_append_some (l : List (ℕ × Key)) {j : ℕ} {y : Key} (p : ℕ × Key)
    (h : l.lookup j = some y) : (l ++ [p]).lookup j = some y := by
  rw [List.lookup_append, h]
  rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The first recorded key of epoch `j` is recorded. -/
theorem lookup_append_none (l : List (ℕ × Key)) {j : ℕ} (x : Key) (h : l.lookup j = none) :
    (l ++ [(j, x)]).lookup j = some x := by
  rw [List.lookup_append, h]
  simp [List.lookup]

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- Two schemes whose receives at the recorded messages of the peer agree, except in a key
whose epoch the peer has recorded, give the same relabelled receive. -/
theorem sckaTRecvCopy_congr_key
    (C C' : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (n : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (h : ∀ ρ ts, msgAt (d.msgs P.other) n = some (ρ, ts) →
      (C.recv P (d.st P) ρ).2 = (C'.recv P (d.st P) ρ).2 ∧
        ((C.recv P (d.st P) ρ).1 = (C'.recv P (d.st P) ρ).1 ∨ ∃ t I I' x,
          (C.recv P (d.st P) ρ).1 = some (t, I) ∧ (C'.recv P (d.st P) ρ).1 = some (t, I') ∧
          (d.keys P.other).lookup t = some x)) :
    sckaTRecvCopy C P n d = sckaTRecvCopy C' P n d := by
  unfold sckaTRecvCopy
  rcases hm : msgAt (d.msgs P.other) n with _ | ⟨ρ, ts⟩
  · rfl
  obtain ⟨h2, h1 | ⟨t, I, I', x, h1, h1', hx⟩⟩ := h ρ ts hm
  · have e : C.recv P (d.st P) ρ = C'.recv P (d.st P) ρ := Prod.ext h1 h2
    simp only [e]
    rfl
  · obtain ⟨R, hR⟩ : ∃ R, (C'.recv P (d.st P) ρ).2 = R := ⟨_, rfl⟩
    have e1 : C.recv P (d.st P) ρ = (some (t, I), R) := Prod.ext h1 (h2.trans hR)
    have e2 : C'.recv P (d.st P) ρ = (some (t, I'), R) := Prod.ext h1' hR
    simp only [e1, e2, hx, Option.getD_some]
    rfl

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- The end of a relabelled send leaves the recorded keys, or records the key of its output,
relabelled to the peer's key of the epoch when the peer has one. -/
theorem sckaTSendTailR_support_keys
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (so : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch) (r : KC × EC) (lk : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTSendTailR C P so r lk d).support, y.2.1.keys = d.keys ∨ ∃ t I,
      so.1 = some (t, I) ∧ y.2.1.keys =
        Function.update d.keys P (d.keys P ++ [(t, ((d.keys P.other).lookup t).getD I)]) := by
  intro y hy
  rcases so with ⟨_ | ⟨t, I⟩, m, ts, s'⟩ <;>
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;> simp

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- A relabelled send leaves the recorded keys, or records the hybrid key of its output. -/
theorem sckaTSendHybRc_support_keys
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC))
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (i : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTSendHybRc C cn i P leak d).support, y.2.1.keys = d.keys ∨
      ∃ c ∈ (cn P leak d).support, ∃ so ∈ (sckaHybKey i (C.send P (d.st P) c)).support,
        ∃ t I, so.1 = some (t, I) ∧ y.2.1.keys =
          Function.update d.keys P (d.keys P ++ [(t, ((d.keys P.other).lookup t).getD I)]) := by
  intro y hy
  simp only [sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
  obtain ⟨c, hc, so, hso, hy⟩ := hy
  have hcase : y.2.1.keys = d.keys ∨ ∃ lk,
      ∃ d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key, d'.keys = d.keys ∧
        y ∈ (sckaTSendTailR C P so c lk d').support := by
    split_ifs at hy
    · exact Or.inr ⟨true, { d with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) },
        rfl, hy⟩
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Or.inl rfl
    · exact Or.inr ⟨false, d, rfl, hy⟩
  rcases hcase with h | ⟨lk, d', hk, hy'⟩
  · exact Or.inl h
  rcases sckaTSendTailR_support_keys C P so c lk d' y hy' with h1 | ⟨t, I, h1, h3⟩
  · exact Or.inl (h1.trans hk)
  · exact Or.inr ⟨c, hc, so, hso, t, I, h1, by rw [h3, hk]⟩

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- A relabelled receive leaves the recorded keys, or records the key of its output, relabelled
to the peer's key of the epoch when the peer has one. -/
theorem sckaTRecvCopy_support_keys
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (n : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTRecvCopy C P n d).support, y.2.1.keys = d.keys ∨
      ∃ ρ ts t I, msgAt (d.msgs P.other) n = some (ρ, ts) ∧
        (C.recv P (d.st P) ρ).1 = some (t, I) ∧ y.2.1.keys =
          Function.update d.keys P (d.keys P ++ [(t, ((d.keys P.other).lookup t).getD I)]) := by
  intro y hy
  unfold sckaTRecvCopy at hy
  rcases hm : msgAt (d.msgs P.other) n with _ | ⟨ρ, ts⟩ <;> rw [hm] at hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl rfl
  · rcases hro : C.recv P (d.st P) ρ with ⟨_ | ⟨t, I⟩, tr, s'⟩ <;>
      simp only [hro, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;> simp [hro]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype SS] [Nonempty SS] in
/-- The hybrid key of a send output keeps the epoch of its key. -/
theorem sckaHybKey_support_fst (i : ℕ)
    (so : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch) :
    ∀ y ∈ (sckaHybKey i so).support, ∀ t I, y.1 = some (t, I) → ∃ I₀, so.1 = some (t, I₀) := by
  intro y hy t I h
  rcases so with ⟨_ | ⟨t', I'⟩, rest⟩
  · simp only [sckaHybKey, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simp at h
  · simp only [sckaHybKey] at hy
    split_ifs at hy
    · rw [PMF.support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨I', by rw [h.1]⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨I', by rw [h.1]⟩

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- The end of a relabelled send aborts, or moves the sender to the next state of the send
output and records the key of the output, relabelled to the peer's key of its epoch. -/
theorem sckaTSendTailR_support_ret
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (so : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch) (r : KC × EC) (lk : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    ∀ y ∈ (sckaTSendTailR C P so r lk d).support, y.1.isAbort = true ∨
      (y.2.1.st = Function.update d.st P so.2.2.2 ∧ ∀ t I, so.1 = some (t, I) → y.2.1.keys =
        Function.update d.keys P (d.keys P ++ [(t, ((d.keys P.other).lookup t).getD I)])) := by
  intro y hy
  rcases so with ⟨_ | ⟨t, I⟩, m, ts, s'⟩ <;>
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
    simp [CvRet.isAbort]

omit [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W]
  [DecidableEq Ch] in
/-- The encapsulator of epoch `j` is the party at the first encapsulation of epoch `j`. -/
theorem braidRoleOk_hr {P : SCKAParty} {j : ℕ} {hd : W}
    (h : braidRoleOk P (.headerReceived j hd : BraidState DK ES W Ch)) :
    P = braidEncParty j := by
  obtain ⟨-, h⟩ := h
  simp only [braidIsKG, ep, Bool.false_eq_true, false_iff] at h
  unfold braidEncParty
  cases P <;> split_ifs <;> simp_all

omit [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W]
  [DecidableEq Ch] in
/-- The peer of the encapsulator of epoch `j` is the party decoding the second ciphertext of
epoch `j`. -/
theorem braidRoleOk_ec {P : SCKAParty} {j : ℕ} {dk : DK} {ekv ct1 : W} {k : ℕ}
    {dec : List (ℕ × Ch)}
    (h : braidRoleOk P (.ekSentCt1Received j dk ekv ct1 k dec : BraidState DK ES W Ch)) :
    P = (braidEncParty j).other := by
  obtain ⟨-, h⟩ := h
  simp only [braidIsKG, ep, true_iff] at h
  unfold braidEncParty
  cases P <;> split_ifs <;> simp_all [SCKAParty.other]

omit [Fintype SS] [Nonempty SS] in
/-- A leaking send of the Braid simulator at the first encapsulation of a challenged epoch `j`
yields. -/
theorem braidSim_sendHybRc_yield (j : ℕ) (v : BraidView W Key)
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (i : ℕ) (P : SCKAParty) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) (hd : W)
    (hst : d.st P = .headerReceived j hd) (hj : j ∈ d.chal) :
    sckaTSendHybRc (braidSim K E kdf j v) cn i P true d = sckaTYield _ d := by
  refine sckaTSendHybRc_eq_yield _ _ i P d fun c => ?_
  simp [hst, braidSim, braidSimF, mlkemBraid, braidSend, vuln, ep, hj]

omit [Fintype SS] [Nonempty SS] in
/-- Off the first encapsulation of epoch `j`, a send of the hybrid `j` of the simulator with any
epoch key is a send of the hybrid `j + 1`. -/
theorem braidSim_sendHybRc_setKey (j : ℕ) (v : BraidView W Key) (u : Key)
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (P : SCKAParty) (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hhr : ∀ hd, d.st P ≠ .headerReceived j hd) :
    sckaTSendHybRc (braidSim K E kdf j (viewSetKey v u)) cn j P leak d =
      sckaTSendHybRc (braidSim K E kdf j v) cn (j + 1) P leak d := by
  have hne : ∀ c t I, ((braidSim K E kdf j v).send P (d.st P) c).1 = some (t, I) → t ≠ j := by
    intro c t I h ht
    subst ht
    simp only [braidSim, braidSimF] at h
    split_ifs at h
    · obtain ⟨hd, h'⟩ := braidSend_key_hr E _ _ _ c h
      exact hhr hd h'
    · obtain ⟨hd, h'⟩ := braidSend_key_hr E _ _ _ c h
      exact hhr hd h'
  unfold sckaTSendHybRc
  refine PMF.bind_congr_support _ _ _ fun c _ => ?_
  rw [braidSim_send_setKey K E kdf j v u P _ c hhr, sckaHybKey_succ_of_ne j _ (hne c)]
  rfl

omit [Fintype SS] [Nonempty SS] in
/-- A relabelled receive of the Braid simulator with any epoch key is the receive with the epoch
key of the view, when a receiver outputting the key of epoch `j` finds it recorded by the
peer. -/
theorem braidSim_recvCopy_setKey (j : ℕ) (v : BraidView W Key) (u : Key) (P : SCKAParty)
    (n : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (h : (∃ dk ekv ct1 k dec, d.st P = .ekSentCt1Received j dk ekv ct1 k dec) →
      ∃ x, (d.keys P.other).lookup j = some x) :
    sckaTRecvCopy (braidSim K E kdf j (viewSetKey v u)) P n d =
      sckaTRecvCopy (braidSim K E kdf j v) P n d := by
  by_cases hs : ∃ dk ekv ct1 k dec, d.st P = .ekSentCt1Received j dk ekv ct1 k dec
  · obtain ⟨x, hx⟩ := h hs
    refine sckaTRecvCopy_congr_key _ _ P n d fun ρ ts _ => ?_
    obtain ⟨h2, h1⟩ := braidSim_recv_setKey_ec K E kdf j v u P (d.st P) ρ
    refine ⟨h2, ?_⟩
    rcases hA : ((braidSim K E kdf j (viewSetKey v u)).recv P (d.st P) ρ).1 with _ | ⟨t, I⟩ <;>
      rcases hB : ((braidSim K E kdf j v).recv P (d.st P) ρ).1 with _ | ⟨t', I'⟩ <;>
      rw [hA, hB] at h1 <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h1
    · exact Or.inl rfl
    · subst h1
      obtain ⟨dk, ekv, ct1, k, dec, hst⟩ := hs
      have ht : t = j := by
        rw [hst] at hB
        simp only [braidSim, braidSimF, braidRecv, ep, ite_true] at hB
        obtain ⟨_, _, _, _, _, he⟩ := braidRecvAt_key_ec E _ _ _ _ _ hB
        cases he
        rfl
      subst ht
      exact Or.inr ⟨t, I, I', x, rfl, rfl, hx⟩
  · push Not at hs
    exact sckaTRecvCopy_congr _ _ P n d fun ρ _ _ =>
      braidSim_recv_setKey K E kdf j v u P (d.st P) ρ hs

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A property of the send outputs of every Braid machine holds for the sends of the Braid
simulator. -/
theorem braidSim_send_of (j : ℕ) (v : BraidView W Key)
    (Φ : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch → Prop) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (c : KC × EC)
    (h : ∀ {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W) (kdf' : SS' → ℕ → Key),
      Φ (braidSend K' E kdf' s c)) :
    Φ ((braidSim K E kdf j v).send P s c) := by
  simp only [braidSim, braidSimF]
  split_ifs
  · exact h _ _
  · exact h _ _

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A property of the receive outputs of every Braid machine holds for the receives of the
Braid simulator. -/
theorem braidSim_recv_of (j : ℕ) (v : BraidView W Key)
    (Φ : Option (ℕ × Key) × BraidState DK ES W Ch → Prop) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (ρ : BraidMsg Ch)
    (h : ∀ {SS' : Type} (K' : IncrKEM KC EC DK ES SS' W) (kdf' : SS' → ℕ → Key),
      Φ (braidRecvAt K' E kdf' s ρ.epoch ρ.body)) :
    Φ (((braidSim K E kdf j v).recv P s ρ).1, ((braidSim K E kdf j v).recv P s ρ).2.2) := by
  simp only [braidSim, braidSimF]
  split_ifs
  · exact h _ _
  · exact h _ _

variable (DK ES W Ch) in
/-- The cells of a run of the Braid simulator before the first encapsulation of epoch `j`: the
roles of the parties, no state past the first encapsulation or the first-ciphertext decoding of
epoch `j`, no recorded key of epoch `j` and no first-ciphertext chunk of epoch `j`. -/
def braidPreD (j : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : Prop :=
  (∀ Q, braidRoleOk Q (d.st Q)) ∧ (∀ Q, ¬ braidEncPast j (d.st Q) ∧ ¬ braidKgPast j (d.st Q)) ∧
    (∀ Q, (d.keys Q).lookup j = none) ∧ ∀ Q, ∀ m ∈ d.msgs Q, ∀ i x, m.1 ≠ ⟨j, .chunk .ct1 i x⟩

variable (DK ES W Ch) in
/-- The cells of a run of the Braid simulator after the first encapsulation of epoch `j` with
the key `u`: the roles of the parties, the encapsulator of epoch `j` past its first
encapsulation with the key `u` recorded, and its peer with no key or the key `u` recorded at
epoch `j`. -/
def braidPostD (j : ℕ) (u : Key) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    Prop :=
  (∀ Q, braidRoleOk Q (d.st Q)) ∧
    (braidEncPast j (d.st (braidEncParty j)) ∨ j < ep (d.st (braidEncParty j))) ∧
    (d.keys (braidEncParty j)).lookup j = some u ∧
    ((d.keys (braidEncParty j).other).lookup j = none ∨
      (d.keys (braidEncParty j).other).lookup j = some u)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Every send output of the Braid simulator off the first encapsulation of epoch `j` keeps the
role, stays before epoch `j`'s first encapsulation and first-ciphertext decoding, outputs no
key of epoch `j` and sends no first-ciphertext chunk of epoch `j`. -/
theorem braidSim_send_pre (j : ℕ) (v : BraidView W Key) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (c : KC × EC) (hR : braidRoleOk P s)
    (h1 : ¬ braidEncPast j s) (h2 : ¬ braidKgPast j s) (hhr : ∀ hd, s ≠ .headerReceived j hd) :
    braidRoleOk P ((braidSim K E kdf j v).send P s c).2.2.2 ∧
      ¬ braidEncPast j ((braidSim K E kdf j v).send P s c).2.2.2 ∧
      ¬ braidKgPast j ((braidSim K E kdf j v).send P s c).2.2.2 ∧
      (∀ t I, ((braidSim K E kdf j v).send P s c).1 = some (t, I) → t ≠ j) ∧
      ∀ i x, ((braidSim K E kdf j v).send P s c).2.1 ≠ ⟨j, .chunk .ct1 i x⟩ := by
  refine braidSim_send_of K E kdf j v (fun so => braidRoleOk P so.2.2.2 ∧
    ¬ braidEncPast j so.2.2.2 ∧ ¬ braidKgPast j so.2.2.2 ∧
    (∀ t I, so.1 = some (t, I) → t ≠ j) ∧ ∀ i x, so.2.1 ≠ ⟨j, .chunk .ct1 i x⟩) P s c
    fun K' kdf' => ?_
  obtain ⟨hp1, hp2⟩ := braidSend_pre E K' kdf' j s c h1 h2 hhr
  refine ⟨braidSend_roleOk E K' kdf' P s c hR, hp1, hp2, fun t I hk ht => ?_, fun i x hm => ?_⟩
  · subst ht
    obtain ⟨hd, rfl⟩ := braidSend_key_hr E K' kdf' s c hk
    exact hhr hd rfl
  · obtain ⟨he, hc⟩ := braidSend_msg_ct1 E K' kdf' s c
    rw [hm] at he hc
    simp only at he
    rcases hc i x rfl with ⟨hd, hd'⟩ | hp
    · rw [← he] at hd'
      exact hhr hd hd'
    · rw [← he] at hp
      exact h1 hp

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Every receive output of the Braid simulator, before the first encapsulation and the
first-ciphertext decoding of epoch `j`, of a message that is not a first-ciphertext chunk of
epoch `j`, keeps the role, stays before them and outputs no key of epoch `j`. -/
theorem braidSim_recv_pre (j : ℕ) (v : BraidView W Key) (P : SCKAParty)
    (s : BraidState DK ES W Ch) (ρ : BraidMsg Ch) (hR : braidRoleOk P s)
    (h1 : ¬ braidEncPast j s) (h2 : ¬ braidKgPast j s)
    (hρ : ∀ i x, ρ ≠ ⟨j, .chunk .ct1 i x⟩) :
    braidRoleOk P ((braidSim K E kdf j v).recv P s ρ).2.2 ∧
      ¬ braidEncPast j ((braidSim K E kdf j v).recv P s ρ).2.2 ∧
      ¬ braidKgPast j ((braidSim K E kdf j v).recv P s ρ).2.2 ∧
      ∀ t I, ((braidSim K E kdf j v).recv P s ρ).1 = some (t, I) → t ≠ j := by
  refine braidSim_recv_of K E kdf j v (fun ro => braidRoleOk P ro.2 ∧
    ¬ braidEncPast j ro.2 ∧ ¬ braidKgPast j ro.2 ∧ ∀ t I, ro.1 = some (t, I) → t ≠ j) P s ρ
    fun K' kdf' => ?_
  obtain ⟨hp1, hp2⟩ := braidRecvAt_pre E K' kdf' j s ρ.epoch ρ.body h1 h2 fun i x hb he =>
    hρ i x (by rw [← hb, ← he])
  refine ⟨braidRecvAt_roleOk E K' kdf' P s _ _ hR, hp1, hp2, fun t I hk ht => ?_⟩
  subst ht
  obtain ⟨dk, ekv, ct1, k, dec, rfl⟩ := braidRecvAt_key_ec E K' kdf' s _ _ hk
  exact h2 rfl

omit [Fintype SS] [Nonempty SS] in
/-- A send of a hybrid of the Braid simulator off the first encapsulation of epoch `j` keeps the
cells before it. -/
theorem braidPreD_send (j i : ℕ) (v : BraidView W Key)
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (P : SCKAParty) (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hpre : braidPreD DK ES W Ch j d) (hhr : ∀ hd, d.st P ≠ .headerReceived j hd) :
    ∀ y ∈ (sckaTSendHybRc (braidSim K E kdf j v) cn i P leak d).support,
      braidPreD DK ES W Ch j y.2.1 := by
  intro y hy
  obtain ⟨hR, hpast, hkeys, hmsgs⟩ := hpre
  have hS := fun c => braidSim_send_pre K E kdf j v P (d.st P) c (hR P) (hpast P).1 (hpast P).2
    hhr
  have hst := sckaTSendHybRc_support_data _ cn i P leak d y hy
  have hky := sckaTSendHybRc_support_keys _ cn i P leak d y hy
  refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_⟩
  · rcases hst with ⟨h1, -⟩ | ⟨c, -, h1, -⟩ <;> rw [h1]
    · exact hR Q
    · rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        exact (hS c).1
      · rw [Function.update_of_ne hQ]
        exact hR Q
  · rcases hst with ⟨h1, -⟩ | ⟨c, -, h1, -⟩ <;> rw [h1]
    · exact hpast Q
    · rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        exact ⟨(hS c).2.1, (hS c).2.2.1⟩
      · rw [Function.update_of_ne hQ]
        exact hpast Q
  · rcases hky with h1 | ⟨c, -, so, hso, t, I, h1, h2⟩
    · rw [h1]
      exact hkeys Q
    · rw [h2]
      obtain ⟨I₀, hI₀⟩ := sckaHybKey_support_fst i _ so hso t I h1
      have ht := (hS c).2.2.2.1 t I₀ hI₀
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self, lookup_append_ne _ _ ht]
        exact hkeys Q
      · rw [Function.update_of_ne hQ]
        exact hkeys Q
  · rcases hst with ⟨-, h2⟩ | ⟨c, -, -, h2 | h2⟩ <;> rw [h2]
    · exact hmsgs Q
    · exact hmsgs Q
    · intro m hm i x
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact hmsgs Q m hm i x
        · exact (hS c).2.2.2.2 i x
      · rw [Function.update_of_ne hQ] at hm
        exact hmsgs Q m hm i x

omit [Fintype SS] [Nonempty SS] in
/-- A receive of the Braid simulator keeps the cells before the first encapsulation of
epoch `j`. -/
theorem braidPreD_recv (j : ℕ) (v : BraidView W Key) (P : SCKAParty) (n : ℕ)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hpre : braidPreD DK ES W Ch j d) :
    ∀ y ∈ (sckaTRecvCopy (braidSim K E kdf j v) P n d).support,
      braidPreD DK ES W Ch j y.2.1 := by
  intro y hy
  obtain ⟨hR, hpast, hkeys, hmsgs⟩ := hpre
  have hS := fun ρ ts (hm : msgAt (d.msgs P.other) n = some (ρ, ts)) =>
    braidSim_recv_pre K E kdf j v P (d.st P) ρ (hR P) (hpast P).1 (hpast P).2
      fun i x => hmsgs P.other (ρ, ts) (msgAt_mem_of_eq_some hm) i x
  have hst := sckaTRecvCopy_support_data _ P n d y hy
  have hky := sckaTRecvCopy_support_keys _ P n d y hy
  refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_⟩
  · rcases hst with ⟨h1, -⟩ | ⟨ρ, ts, hm, h1, -⟩ <;> rw [h1]
    · exact hR Q
    · rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        exact (hS ρ ts hm).1
      · rw [Function.update_of_ne hQ]
        exact hR Q
  · rcases hst with ⟨h1, -⟩ | ⟨ρ, ts, hm, h1, -⟩ <;> rw [h1]
    · exact hpast Q
    · rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        exact ⟨(hS ρ ts hm).2.1, (hS ρ ts hm).2.2.1⟩
      · rw [Function.update_of_ne hQ]
        exact hpast Q
  · rcases hky with h1 | ⟨ρ, ts, t, I, hm, hk, h2⟩
    · rw [h1]
      exact hkeys Q
    · rw [h2]
      have ht := (hS ρ ts hm).2.2.2 t I hk
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self, lookup_append_ne _ _ ht]
        exact hkeys Q
      · rw [Function.update_of_ne hQ]
        exact hkeys Q
  · rcases hst with ⟨-, h2⟩ | ⟨-, -, -, -, h2⟩ <;> rw [h2] <;> exact hmsgs Q

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Recording a key keeps the key `u` of epoch `j` of the encapsulator of epoch `j`, and the
peer's key of epoch `j` absent or `u`, when the peer records at epoch `j` only `u`. -/
theorem braidPost_keys (j : ℕ) (u : Key) (ks : SCKAParty → List (ℕ × Key)) (P : SCKAParty)
    (t : ℕ) (x : Key) (h1 : (ks (braidEncParty j)).lookup j = some u)
    (h2 : (ks (braidEncParty j).other).lookup j = none ∨
      (ks (braidEncParty j).other).lookup j = some u)
    (hx : P = (braidEncParty j).other → t = j → x = u) :
    (Function.update ks P (ks P ++ [(t, x)]) (braidEncParty j)).lookup j = some u ∧
      ((Function.update ks P (ks P ++ [(t, x)]) (braidEncParty j).other).lookup j = none ∨
        (Function.update ks P (ks P ++ [(t, x)]) (braidEncParty j).other).lookup j =
          some u) := by
  have hne := party_other_ne (braidEncParty j)
  rcases eq_or_ne P (braidEncParty j) with rfl | hP
  · rw [Function.update_self, Function.update_of_ne hne]
    exact ⟨lookup_append_some _ _ h1, h2⟩
  · obtain rfl := party_eq_other hP
    rw [Function.update_self, Function.update_of_ne hP.symm]
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · by_cases ht : t = j
      · subst ht
        rw [hx rfl rfl]
        exact Or.inr (lookup_append_none _ _ h2)
      · rw [lookup_append_ne _ _ ht]
        exact Or.inl h2
    · exact Or.inr (lookup_append_some _ _ h2)

omit [Fintype SS] [Nonempty SS] in
/-- A send of a hybrid of the Braid simulator keeps the cells after the first encapsulation of
epoch `j` with the key `u`. -/
theorem braidPostD_send (j i : ℕ) (v : BraidView W Key) (u : Key)
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (P : SCKAParty) (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hpost : braidPostD DK ES W Ch j u d) :
    ∀ y ∈ (sckaTSendHybRc (braidSim K E kdf j v) cn i P leak d).support,
      braidPostD DK ES W Ch j u y.2.1 := by
  intro y hy
  obtain ⟨hR, hE, hk1, hk2⟩ := hpost
  have hRS : ∀ c, braidRoleOk P ((braidSim K E kdf j v).send P (d.st P) c).2.2.2 := fun c =>
    braidSim_send_of K E kdf j v (fun so => braidRoleOk P so.2.2.2) P _ c fun K' kdf' =>
      braidSend_roleOk E K' kdf' P _ c (hR P)
  have hst := sckaTSendHybRc_support_data _ cn i P leak d y hy
  have hky := sckaTSendHybRc_support_keys _ cn i P leak d y hy
  refine ⟨fun Q => ?_, ?_, ?_⟩
  · rcases hst with ⟨h1, -⟩ | ⟨c, -, h1, -⟩ <;> rw [h1]
    · exact hR Q
    · rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        exact hRS c
      · rw [Function.update_of_ne hQ]
        exact hR Q
  · rcases hst with ⟨h1, -⟩ | ⟨c, -, h1, -⟩ <;> rw [h1]
    · exact hE
    · rcases eq_or_ne (braidEncParty j) P with hP | hP
      · rw [hP, Function.update_self]
        rw [hP] at hE
        exact braidSim_send_of K E kdf j v
          (fun so => braidEncPast j so.2.2.2 ∨ j < ep so.2.2.2) P _ c fun K' kdf' =>
            braidSend_encPost E K' kdf' j _ c hE
      · rw [Function.update_of_ne hP]
        exact hE
  · rcases hky with h1 | ⟨c, -, so, hso, t, I, h1, h2⟩
    · rw [h1]
      exact ⟨hk1, hk2⟩
    · rw [h2]
      refine braidPost_keys j u d.keys P t _ hk1 hk2 fun hP ht => ?_
      exfalso
      subst ht
      obtain ⟨I₀, hI₀⟩ := sckaHybKey_support_fst i _ so hso t I h1
      have hhr : ∃ hd, d.st P = .headerReceived t hd :=
        braidSim_send_of K E kdf t v (fun so => so.1 = some (t, I₀) →
          ∃ hd, d.st P = .headerReceived t hd) P _ c
          (fun K' kdf' hk => braidSend_key_hr E K' kdf' _ c hk) hI₀
      obtain ⟨hd, hhd⟩ := hhr
      have hPE := braidRoleOk_hr (hhd ▸ hR P)
      rw [hP] at hPE
      exact party_other_ne _ hPE

omit [Fintype SS] [Nonempty SS] in
/-- A receive of the Braid simulator keeps the cells after the first encapsulation of epoch `j`
with the key `u`. -/
theorem braidPostD_recv (j : ℕ) (v : BraidView W Key) (u : Key) (P : SCKAParty) (n : ℕ)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hpost : braidPostD DK ES W Ch j u d) :
    ∀ y ∈ (sckaTRecvCopy (braidSim K E kdf j v) P n d).support,
      braidPostD DK ES W Ch j u y.2.1 := by
  intro y hy
  obtain ⟨hR, hE, hk1, hk2⟩ := hpost
  have hst := sckaTRecvCopy_support_data _ P n d y hy
  have hky := sckaTRecvCopy_support_keys _ P n d y hy
  refine ⟨fun Q => ?_, ?_, ?_⟩
  · rcases hst with ⟨h1, -⟩ | ⟨ρ, ts, -, h1, -⟩ <;> rw [h1]
    · exact hR Q
    · rcases eq_or_ne Q P with rfl | hQ
      · rw [Function.update_self]
        exact braidSim_recv_of K E kdf j v (fun ro => braidRoleOk Q ro.2) Q _ ρ fun K' kdf' =>
          braidRecvAt_roleOk E K' kdf' Q _ _ _ (hR Q)
      · rw [Function.update_of_ne hQ]
        exact hR Q
  · rcases hst with ⟨h1, -⟩ | ⟨ρ, ts, -, h1, -⟩ <;> rw [h1]
    · exact hE
    · rcases eq_or_ne (braidEncParty j) P with hP | hP
      · rw [hP, Function.update_self]
        rw [hP] at hE
        exact braidSim_recv_of K E kdf j v
          (fun ro => braidEncPast j ro.2 ∨ j < ep ro.2) P _ ρ fun K' kdf' =>
            braidRecvAt_encPost E K' kdf' j _ _ _ hE
      · rw [Function.update_of_ne hP]
        exact hE
  · rcases hky with h1 | ⟨ρ, ts, t, I, -, hk, h2⟩
    · rw [h1]
      exact ⟨hk1, hk2⟩
    · rw [h2]
      refine braidPost_keys j u d.keys P t _ hk1 hk2 fun hP ht => ?_
      subst hP ht
      rw [party_other_other, hk1]
      rfl

omit [Fintype SS] [Nonempty SS] in
/-- **The first encapsulation of epoch `j` draws the epoch key.** At the first encapsulation of
epoch `j`, a send of the hybrid `j + 1` of the Braid simulator is a send of its hybrid `j` with
a uniform epoch key. -/
theorem braidSim_sendHybRc_trig (j : ℕ) (v : BraidView W Key)
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (P : SCKAParty) (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : W) (hst : d.st P = .headerReceived j hd) :
    sckaTSendHybRc (braidSim K E kdf j v) cn (j + 1) P leak d =
      (PMF.uniformFintype Key).bind fun u =>
        sckaTSendHybRc (braidSim K E kdf j (viewSetKey v u)) cn j P leak d := by
  have h1 : ∀ c, sckaHybKey (j + 1) ((braidSim K E kdf j v).send P (d.st P) c) =
      (PMF.uniformFintype Key).map fun u =>
        (some (j, u), ((braidSim K E kdf j v).send P (d.st P) c).2) := by
    intro c
    have e := (braidSim_send_setKey_hr K E kdf j v v.1.2.2 P hd c).2
    rw [← hst] at e
    conv_lhs => rw [show (braidSim K E kdf j v).send P (d.st P) c =
      (some (j, v.1.2.2), ((braidSim K E kdf j v).send P (d.st P) c).2) from Prod.ext e rfl]
    simp [sckaHybKey]
  have h2 : ∀ u c, sckaHybKey j ((braidSim K E kdf j (viewSetKey v u)).send P (d.st P) c) =
      PMF.pure (some (j, u), ((braidSim K E kdf j v).send P (d.st P) c).2) := by
    intro u c
    rw [hst, (braidSim_send_setKey_hr K E kdf j v u P hd c).1]
    simp [sckaHybKey]
  unfold sckaTSendHybRc
  simp only [h1, h2, PMF.bind_map, PMF.pure_bind]
  rw [PMF.bind_comm]
  rfl

omit [Fintype SS] [Nonempty SS] in
/-- At the first encapsulation of epoch `j` that does not yield, the send of the hybrid `j` of
the Braid simulator with the epoch key `u`, from cells before that encapsulation, aborts or
leads to cells after it with the key `u`. -/
theorem braidSim_trig_support (j : ℕ) (v : BraidView W Key) (u : Key)
    (cn : SCKAParty → Bool → SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key → PMF (KC × EC))
    (P : SCKAParty) (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hpre : braidPreD DK ES W Ch j d) (hd : W) (hst : d.st P = .headerReceived j hd)
    (hny : ¬(leak = true ∧ j ∈ d.chal)) :
    ∀ y ∈ (sckaTSendHybRc (braidSim K E kdf j (viewSetKey v u)) cn j P leak d).support,
      y.1.isAbort = true ∨ braidPostD DK ES W Ch j u y.2.1 := by
  intro y hy
  obtain ⟨hR, -, hkeys, -⟩ := hpre
  simp only [sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
  obtain ⟨c, -, so, hso, hy⟩ := hy
  have hsend := (braidSim_send_setKey_hr K E kdf j v u P hd c).1
  rw [hst, hsend] at hso
  simp only [sckaHybKey, lt_irrefl, ite_false, PMF.support_pure,
    Set.mem_singleton_iff] at hso
  subst hso
  have hs2 : ((braidSim K E kdf j v).send P (.headerReceived j hd) c).2.2.2 =
      .ct1Sampled j v.1.2.1 default 1 [] := by
    simp [braidSim, braidSimF, braidSend, IncrKEM.progFull, ep]
  have hcases : ∃ lk, ∃ d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key,
      d'.st = d.st ∧ d'.keys = d.keys ∧
        y ∈ (sckaTSendTailR (braidSim K E kdf j (viewSetKey v u)) P
          (some (j, u), ((braidSim K E kdf j v).send P (.headerReceived j hd) c).2) c lk
            d').support := by
    cases leak
    · exact ⟨false, d, rfl, rfl, by simpa using hy⟩
    · have hj : j ∉ d.chal := fun h => hny ⟨rfl, h⟩
      have hv : (braidSim K E kdf j (viewSetKey v u)).vuln
          ((braidSim K E kdf j v).send P (.headerReceived j hd) c).2.2.2 \
          (braidSim K E kdf j (viewSetKey v u)).vuln (d.st P) ∩ d.chal = ∅ := by
        rw [hst, hs2]
        simp [braidSim, braidSimF, mlkemBraid, vuln, hj]
      simp only [↓reduceIte, hv] at hy
      exact ⟨true, { d with exposed := d.exposed ∪
        ((braidSim K E kdf j (viewSetKey v u)).vuln
          ((braidSim K E kdf j v).send P (.headerReceived j hd) c).2.2.2 \
          (braidSim K E kdf j (viewSetKey v u)).vuln (d.st P)) }, rfl, rfl, hy⟩
  obtain ⟨lk, d', hst', hk', hy'⟩ := hcases
  rcases sckaTSendTailR_support_ret _ P _ c lk d' y hy' with ha | ⟨h1, h2⟩
  · exact Or.inl ha
  right
  have hk := h2 j u rfl
  rw [hst'] at h1
  rw [hk'] at hk
  have hPE : P = braidEncParty j := braidRoleOk_hr (hst ▸ hR P)
  have hne := party_other_ne P
  refine ⟨fun Q => ?_, ?_, ?_⟩
  · rw [h1]
    rcases eq_or_ne Q P with rfl | hQ
    · rw [Function.update_self, hs2]
      have := hR Q
      rw [hst] at this
      exact ⟨this.1, by simpa [braidIsKG, ep] using this.2⟩
    · rw [Function.update_of_ne hQ]
      exact hR Q
  · rw [h1, ← hPE, Function.update_self, hs2]
    exact Or.inl rfl
  · rw [hk, ← hPE, Function.update_self, Function.update_of_ne hne, hkeys P.other,
      Option.getD_none]
    exact ⟨lookup_append_none _ _ (hkeys P), Or.inl rfl⟩

variable (DK ES W Ch) in
/-- The states of a hybrid of the Braid simulator before the first encapsulation of epoch `j`:
the game has stopped, or the initialisation has not been called and the cells are the initial
ones, or the cells are before that encapsulation. -/
def braidPreT (j : ℕ) (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) :
    Prop :=
  s.stopped = true ∨ (s.used .init () = false ∧ s.data = sckaData0) ∨
    (s.used .init () = true ∧ braidPreD DK ES W Ch j s.data)

variable (DK ES W Ch) in
/-- The states of a hybrid of the Braid simulator after the first encapsulation of epoch `j`
with the key `u`: the game has stopped, or the cells are after that encapsulation. -/
def braidPostT (j : ℕ) (u : Key)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) : Prop :=
  s.stopped = true ∨ (s.used .init () = true ∧ braidPostD DK ES W Ch j u s.data)

variable (DK ES W Ch) in
/-- The first encapsulation of epoch `j`: a send call that runs, at a party at
`headerReceived j`, and does not yield. -/
def braidTrig (j : ℕ) (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) : Prop :=
  (s.stopped || s.used a.1 a.2.1 || !s.avail q a.1) = false ∧ ∃ P leak,
    sckaSendOf a.1 a.2.2 = some (P, leak) ∧ (∃ hd, s.data.st P = .headerReceived j hd) ∧
      ¬(leak = true ∧ j ∈ s.data.chal)

omit [Fintype SS] [Nonempty SS] in
/-- **The epoch key of the Braid simulator drawn at its first output.** A run of the hybrid
`j + 1` of the Braid simulator is a run of its hybrid `j` with a uniform epoch key. -/
theorem braidSim_hyb_succ_run (j : ℕ) (ideal : Bool) (v : BraidView W Key)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    OracleAdv.run ((sckaTKeyedHybR (braidSim K E kdf j v) q (j + 1) ideal).oracle ()) B
        (sckaTKeyedHybR (braidSim K E kdf j v) q (j + 1) ideal).init =
      (PMF.uniformFintype Key).bind fun u =>
        OracleAdv.run ((sckaTKeyedHybR (braidSim K E kdf j (viewSetKey v u)) q j ideal).oracle ())
          B (sckaTKeyedHybR (braidSim K E kdf j (viewSetKey v u)) q j ideal).init := by
  refine OracleAdv.run_eq_bind_run_of_trigger (PMF.uniformFintype Key) _
    (fun u => (sckaTKeyedHybR (braidSim K E kdf j (viewSetKey v u)) q j ideal).oracle ())
    (braidPreT DK ES W Ch q j) (braidTrig DK ES W Ch q j)
    (fun u => braidPostT DK ES W Ch q j u) ?_ ?_ ?_ ?_ ?_ ?_ B _ (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · -- the first encapsulation of epoch `j` draws the key
    intro s a _ ht
    obtain ⟨o, k, x⟩ := a
    obtain ⟨hb, P, leak, hP, ⟨hd, hst⟩, -⟩ := ht
    rcases o with _ | P' | P' | _ | P' <;>
      simp only [sckaSendOf, reduceCtorEq, Option.some.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false]
    have key : sckaTBodyHybRc (braidSim K E kdf j v)
        (fun _ _ _ => (braidSim K E kdf j v).coins) (j + 1) ideal (.send P) leak s.data =
        (PMF.uniformFintype Key).bind fun u =>
          sckaTBodyHybRc (braidSim K E kdf j (viewSetKey v u))
            (fun _ _ _ => (braidSim K E kdf j (viewSetKey v u)).coins) j ideal (.send P) leak
            s.data :=
      braidSim_sendHybRc_trig K E kdf j v (fun _ _ _ => (braidSim K E kdf j v).coins) P leak
        s.data hd hst
    rw [key]
    exact PMF.map_bind _ _ _
  · -- the other calls before it do not read the epoch key
    intro u s a hs hnt
    obtain ⟨o, k, x⟩ := a
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc]
    split_ifs with hb
    · rfl
    have hbody : sckaTBodyHybRc (braidSim K E kdf j (viewSetKey v u))
        (fun _ _ _ => (braidSim K E kdf j (viewSetKey v u)).coins) j ideal o x s.data =
        sckaTBodyHybRc (braidSim K E kdf j v) (fun _ _ _ => (braidSim K E kdf j v).coins)
          (j + 1) ideal o x s.data := by
      rcases hs with hstop | ⟨hu, -⟩ | ⟨hu, hpre⟩
      · exact (hb (by simp [hstop])).elim
      · rcases o with _ | P | P | _ | P
        · rfl
        all_goals exact (hb (by simp [SckaTSt.avail, hu])).elim
      · rcases o with _ | P | P | _ | P
        · exact (hb (by cases k; simp [hu])).elim
        · by_cases hhr : ∃ hd, s.data.st P = .headerReceived j hd
          · obtain ⟨hd, hst⟩ := hhr
            have hy : x = true ∧ j ∈ s.data.chal := by
              by_contra hc
              exact hnt ⟨Bool.eq_false_of_ne_true hb, P, x, rfl, ⟨hd, hst⟩, hc⟩
            obtain ⟨rfl, hj⟩ := hy
            exact (braidSim_sendHybRc_yield K E kdf j (viewSetKey v u)
              (fun _ _ _ => (braidSim K E kdf j v).coins) j P s.data hd hst hj).trans
              (braidSim_sendHybRc_yield K E kdf j v
                (fun _ _ _ => (braidSim K E kdf j v).coins) (j + 1) P s.data hd hst hj).symm
          · push Not at hhr
            exact braidSim_sendHybRc_setKey K E kdf j v u
              (fun _ _ _ => (braidSim K E kdf j v).coins) P x s.data hhr
        · refine braidSim_recvCopy_setKey K E kdf j v u P x s.data
            fun ⟨dk, ekv, ct1, kk, dec, h⟩ => ?_
          exact absurd (by rw [h]; rfl) (hpre.2.1 P).2
        · rfl
        · rfl
    rw [hbody]
    rfl
  · -- the other calls before it stay before it
    intro s a hs hnt x hx
    left
    obtain ⟨o, k, arg⟩ := a
    by_cases hb : (s.stopped || s.used o k || !s.avail q o) = true
    · simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hb, ite_true, PMF.support_pure] at hx
      subst hx
      exact hs
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false] at hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rcases hs with hstop | ⟨hu, hd⟩ | ⟨hu, hpre⟩
    · exact (hb (by simp [hstop])).elim
    · rcases o with _ | P | P | _ | P
      · simp only [sckaTBodyHybRc, sckaTInit, hd, PMF.support_bind, PMF.support_pure,
          Set.mem_iUnion, Set.mem_singleton_iff] at hy
        obtain ⟨_, _, rfl⟩ := hy
        refine Or.inr (Or.inr ⟨by cases k; rfl, fun Q => ?_, fun Q => ?_, fun Q => ?_,
          fun Q m hm => ?_⟩)
        · cases Q <;> simp [braidRoleOk, braidIsKG, ep, braidSim, braidSimF, mlkemBraid]
        · cases Q <;> simp [braidEncPast, braidKgPast, braidSim, braidSimF, mlkemBraid]
        · simp [sckaData0]
        · simp [sckaData0] at hm
      all_goals exact (hb (by simp [SckaTSt.avail, hu])).elim
    · rcases o with _ | P | P | _ | P
      · exact (hb (by cases k; simp [hu])).elim
      all_goals
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · dsimp only
          exact (sckaTSt_used_update_init q s _ (by intro h; cases h) _).trans hu
      · by_cases hhr : ∃ hd, s.data.st P = .headerReceived j hd
        · obtain ⟨hd, hst⟩ := hhr
          have hy' : arg = true ∧ j ∈ s.data.chal := by
            by_contra hc
            exact hnt ⟨Bool.eq_false_of_ne_true hb, P, arg, rfl, ⟨hd, hst⟩, hc⟩
          obtain ⟨rfl, hj⟩ := hy'
          change y ∈ (sckaTSendHybRc _ (fun _ _ _ => (braidSim K E kdf j v).coins) (j + 1) P
            true s.data).support at hy
          rw [braidSim_sendHybRc_yield K E kdf j v _ (j + 1) P s.data hd hst hj] at hy
          simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact hpre
        · push Not at hhr
          exact braidPreD_send K E kdf j (j + 1) v (fun _ _ _ => (braidSim K E kdf j v).coins)
            P arg s.data hpre hhr y hy
      · exact braidPreD_recv K E kdf j v P arg s.data hpre y hy
      · obtain ⟨-, hconf⟩ := sckaTChall_support _ ideal arg s.data y hy
        unfold braidPreD
        rw [show y.2.1.st = s.data.st from congrArg SCKAConf.st hconf,
          show y.2.1.keys = s.data.keys from congrArg SCKAConf.keys hconf,
          show y.2.1.msgs = s.data.msgs from congrArg SCKAConf.msgs hconf]
        exact hpre
      · obtain ⟨-, hconf⟩ := sckaTCorr_support _ P s.data y hy
        unfold braidPreD
        rw [show y.2.1.st = s.data.st from congrArg SCKAConf.st hconf,
          show y.2.1.keys = s.data.keys from congrArg SCKAConf.keys hconf,
          show y.2.1.msgs = s.data.msgs from congrArg SCKAConf.msgs hconf]
        exact hpre
  · -- the first encapsulation leads after it
    intro u s a hs ht x hx
    obtain ⟨o, k, arg⟩ := a
    obtain ⟨hb, P, leak, hP, ⟨hd, hst⟩, hny⟩ := ht
    rcases o with _ | P' | P' | _ | P' <;>
      simp only [sckaSendOf, reduceCtorEq, Option.some.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false] at hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rcases hs with hs' | ⟨hu', -⟩ | ⟨hu, hpre⟩
    · simp [hs'] at hb
    · simp [SckaTSt.avail, hu'] at hb
    rcases braidSim_trig_support K E kdf j v u
        (fun _ _ _ => (braidSim K E kdf j (viewSetKey v u)).coins) P leak s.data hpre hd hst
        hny y hy with ha | hpost
    · left
      simp [ha]
    · right
      refine ⟨?_, hpost⟩
      dsimp only
      exact (sckaTSt_used_update_init q s _ (by intro h; cases h) _).trans hu
  · -- the calls after it stay after it
    intro u s a hs x hx
    obtain ⟨o, k, arg⟩ := a
    by_cases hb : (s.stopped || s.used o k || !s.avail q o) = true
    · simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hb, ite_true, PMF.support_pure] at hx
      subst hx
      exact hs
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false] at hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rcases hs with hstop | ⟨hu, hpost⟩
    · exact (hb (by simp [hstop])).elim
    rcases o with _ | P | P | _ | P
    · exact (hb (by cases k; simp [hu])).elim
    all_goals
      refine Or.inr ⟨?_, ?_⟩
      · dsimp only
        exact (sckaTSt_used_update_init q s _ (by intro h; cases h) _).trans hu
    · exact braidPostD_send K E kdf j (j + 1) v u (fun _ _ _ => (braidSim K E kdf j v).coins)
        P arg s.data hpost y hy
    · exact braidPostD_recv K E kdf j v u P arg s.data hpost y hy
    · obtain ⟨-, hconf⟩ := sckaTChall_support _ ideal arg s.data y hy
      unfold braidPostD
      rw [show y.2.1.st = s.data.st from congrArg SCKAConf.st hconf,
        show y.2.1.keys = s.data.keys from congrArg SCKAConf.keys hconf]
      exact hpost
    · obtain ⟨-, hconf⟩ := sckaTCorr_support _ P s.data y hy
      unfold braidPostD
      rw [show y.2.1.st = s.data.st from congrArg SCKAConf.st hconf,
        show y.2.1.keys = s.data.keys from congrArg SCKAConf.keys hconf]
      exact hpost
  · -- after it, the calls do not read the epoch key
    intro u s a hs
    obtain ⟨o, k, x⟩ := a
    simp only [sckaTKeyedHybR, sckaTKeyedHybRc]
    split_ifs with hb
    · rfl
    have hbody : sckaTBodyHybRc (braidSim K E kdf j (viewSetKey v u))
        (fun _ _ _ => (braidSim K E kdf j (viewSetKey v u)).coins) j ideal o x s.data =
        sckaTBodyHybRc (braidSim K E kdf j v) (fun _ _ _ => (braidSim K E kdf j v).coins)
          (j + 1) ideal o x s.data := by
      rcases hs with hstop | ⟨hu, hpost⟩
      · exact (hb (by simp [hstop])).elim
      obtain ⟨hR, hE, hk1, -⟩ := hpost
      rcases o with _ | P | P | _ | P
      · exact (hb (by cases k; simp [hu])).elim
      · refine braidSim_sendHybRc_setKey K E kdf j v u (fun _ _ _ => (braidSim K E kdf j v).coins)
          P x s.data fun hd hst => ?_
        have hPE := braidRoleOk_hr (hst ▸ hR P)
        subst hPE
        rw [hst] at hE
        simp [braidEncPast, ep] at hE
      · refine braidSim_recvCopy_setKey K E kdf j v u P x s.data
          fun ⟨dk, ekv, ct1, kk, dec, h⟩ => ?_
        have hPE := braidRoleOk_ec (h ▸ hR P)
        subst hPE
        rw [party_other_other]
        exact ⟨u, hk1⟩
      · rfl
      · rfl
    rw [hbody]
    rfl

omit [Fintype SS] [Nonempty SS] in
/-- **The hybrid `j + 1` of the Braid simulator is its hybrid `j` with a uniform epoch key.**
The relabelled hybrid `j + 1` of the Braid simulator with the view `v` outputs `true` with
epoch `j` not exposed with the probability that the relabelled hybrid `j` does with the epoch
key of `v` replaced by a uniform key. -/
theorem braidSim_hyb_succ (j : ℕ) (ideal : Bool) (v : BraidView W Key)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (OracleAdv.run ((sckaTKeyedHybR (braidSim K E kdf j v) q (j + 1) ideal).oracle ()) B
        (sckaTKeyedHybR (braidSim K E kdf j v) q (j + 1) ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) =
      (PMF.uniformFintype Key).bind fun u =>
        braidSimDist K E kdf q j ideal B (viewSetKey v u) := by
  rw [braidSim_hyb_succ_run K E kdf q j ideal v B]
  exact PMF.map_bind _ _ _

omit [Fintype SS] [Nonempty SS] in
/-- **The simulation of epoch `j` with a uniform key.** With the coins of epoch `j` fixed to
`rk` and `r`, the relabelled hybrid `j + 1` of the Braid outputs `true` with epoch `j` not
exposed with the probability that the Braid simulator of epoch `j` does on the view of `rk` and
`r` with a uniform epoch key, when decapsulation is correct on `rk` and `r`. -/
theorem braidEager_sim_succ (j : ℕ) (ideal : Bool) (rk : KC) (r : EC) (hg : K.SplitGood rk r)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) (j + 1) ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q (j + 1) ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) =
      (PMF.uniformFintype Key).bind fun u =>
        braidSimDist K E kdf q j ideal B (viewSetKey (viewKdf kdf j (cpaView K rk r)) u) := by
  rw [braidHybRc_simF_eq K E kdf q (j + 1) j ideal rk r hg B]
  have h1 := braidSimF_run_erase K E kdf q (j + 1) j ideal (viewKdf kdf j (cpaView K rk r))
    (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).2.1 rk r B
  rw [braidSim_hyb_succ K E kdf q j ideal (viewKdf kdf j (cpaView K rk r)) B] at h1
  exact h1

/-- **The hybrid `j + 1`, off the exposure of epoch `j`, is the Braid simulator on an ideal
view with a uniform epoch key.** -/
theorem braidHybDist_succ (hs : K.SplitLaw) (hc : K.Correct) (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    braidHybDist K E kdf q (j + 1) j ideal B true =
      prTrue ((liftPMF (PMF.uniformFintype Key)).bind (braidKdfRed K E kdf q j ideal B))
        Heap.empty := by
  unfold braidHybDist braidKdfRed
  rw [braidHyb_eager K E kdf q (j + 1) j ideal B]
  simp only [splitCPAIdeal_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF]
  erw [PMF.map_bind]
  simp only [PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm (PMF.uniformFintype Key)]
  refine congrArg (fun f => PMF.bind K.kgCoins f true) (funext fun rk => ?_)
  rw [PMF.bind_comm (PMF.uniformFintype Key)]
  erw [PMF.map_bind]
  refine congrArg (fun f => PMF.bind K.encCoins f) (funext fun r => ?_)
  refine (braidEager_sim_succ K E kdf q j ideal rk r (K.decaps_encaps2 hs hc rk r) B).trans ?_
  simp only [Function.comp_def, viewSetKey, viewKdf, cpaView, PMF.bind_const]

/-- **The hybrid `j + 1`, off the exposure of epoch `j`, is the Braid simulator on an ideal
view with a uniform epoch key, up to the failure probability** of the incremental KEM. -/
theorem braidHybDist_succ_le (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    absDiff (braidHybDist K E kdf q (j + 1) j ideal B true)
      (prTrue ((liftPMF (PMF.uniformFintype Key)).bind (braidKdfRed K E kdf q j ideal B))
        Heap.empty) ≤ K.splitFailProb := by
  have h1 : braidHybDist K E kdf q (j + 1) j ideal B = K.kgCoins.bind fun rk =>
      K.encCoins.bind fun r => (OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) (j + 1) ideal).oracle ())
        B (sckaTKeyedHybR (mlkemBraid K E kdf) q (j + 1) ideal).init).map
        (fun z => z.1 && !decide (j ∈ z.2.data.exposed)) := by
    unfold braidHybDist
    rw [braidHyb_eager K E kdf q (j + 1) j ideal B]
    erw [PMF.map_bind]
    refine congrArg _ (funext fun rk => ?_)
    erw [PMF.map_bind]
    rfl
  have h2 : prTrue ((liftPMF (PMF.uniformFintype Key)).bind (braidKdfRed K E kdf q j ideal B))
        Heap.empty = (K.kgCoins.bind fun rk => K.encCoins.bind fun r =>
        (PMF.uniformFintype Key).bind fun u =>
          braidSimDist K E kdf q j ideal B (viewSetKey (viewKdf kdf j (cpaView K rk r)) u))
        true := by
    unfold braidKdfRed
    simp only [splitCPAIdeal_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF]
    simp only [PMF.bind_bind, PMF.bind_map]
    rw [PMF.bind_comm (PMF.uniformFintype Key)]
    refine congrArg (fun f => PMF.bind K.kgCoins f true) (funext fun rk => ?_)
    rw [PMF.bind_comm (PMF.uniformFintype Key)]
    refine congrArg (fun f => PMF.bind K.encCoins f) (funext fun r => ?_)
    simp only [Function.comp_def, viewSetKey, viewKdf, cpaView, PMF.bind_const]
  rw [h1, h2]
  exact absDiff_bind_bind_le K _ _ K.SplitGood fun rk r hg =>
    braidEager_sim_succ K E kdf q j ideal rk r hg B

/-- **The single-epoch hop.** Under the split law and the correctness of the incremental KEM,
the advantage of `B` between the relabelled hybrids `j` and `j + 1` of the Braid is at most the
split CPA advantage of the reduction `braidRed j B` plus the advantage of the KDF reduction
`braidKdfRed j B` between `kdf u j` for a uniform `u` and a uniform key. -/
theorem braid_hop_le (hs : K.SplitLaw) (hc : K.Correct) (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    KeyedGame.advantage (sckaTKeyedHybR (mlkemBraid K E kdf) q j ideal)
        (sckaTKeyedHybR (mlkemBraid K E kdf) q (j + 1) ideal) B ≤
      IncrKEM_CPA_Advantage K (braidRed K E kdf q j ideal B) +
        AdvantageA (liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j))
          (liftPMF (PMF.uniformFintype Key)) (braidKdfRed K E kdf q j ideal B) := by
  have hsplit : ∀ i, (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).accept B =
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle ()) B
        (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init).map
          (fun z => (z.1, decide (j ∈ z.2.data.exposed))) (true, true) +
        braidHybDist K E kdf q i j ideal B true := by
    intro i
    unfold KeyedGame.accept braidHybDist
    change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle k) B
        (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init).map Prod.fst) true = _
    rw [PMF.pure_bind]
    exact pmf_map_fst_split (S := SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key
      (KC × EC) q) _ fun s => decide (j ∈ s.data.exposed)
  unfold KeyedGame.advantage IncrKEM_CPA_Advantage AdvantageA Advantage
  rw [hsplit j, hsplit (j + 1), ← sckaTKeyedHybR_exposed (mlkemBraid K E kdf) q j ideal B true,
    braidHybDist_real K E kdf q hs hc j ideal B, braidHybDist_succ K E kdf q hs hc j ideal B,
    braidRed_ideal_eq K E kdf q j ideal B]
  exact (absDiff_add_left_le _ _ _).trans (abs_diff_triangle _ _ _)

/-- **The single-epoch hop up to the failure probability.** The advantage of `B` between the
relabelled hybrids `j` and `j + 1` of the Braid is at most the split CPA advantage of the
reduction `braidRed j B`, the advantage of the KDF reduction `braidKdfRed j B` between `kdf u j`
for a uniform `u` and a uniform key, and twice the failure probability of the incremental KEM,
once for each hybrid. -/
theorem braid_hop_le_fail (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    KeyedGame.advantage (sckaTKeyedHybR (mlkemBraid K E kdf) q j ideal)
        (sckaTKeyedHybR (mlkemBraid K E kdf) q (j + 1) ideal) B ≤
      IncrKEM_CPA_Advantage K (braidRed K E kdf q j ideal B) +
        AdvantageA (liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j))
          (liftPMF (PMF.uniformFintype Key)) (braidKdfRed K E kdf q j ideal B) +
        2 * K.splitFailProb := by
  have hsplit : ∀ i, (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).accept B =
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle ()) B
        (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init).map
          (fun z => (z.1, decide (j ∈ z.2.data.exposed))) (true, true) +
        braidHybDist K E kdf q i j ideal B true := by
    intro i
    unfold KeyedGame.accept braidHybDist
    change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle k) B
        (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init).map Prod.fst) true = _
    rw [PMF.pure_bind]
    exact pmf_map_fst_split (S := SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key
      (KC × EC) q) _ fun s => decide (j ∈ s.data.exposed)
  have hr := braidHybDist_real_le K E kdf q j ideal B
  have hu := braidHybDist_succ_le K E kdf q j ideal B
  rw [absDiff_comm] at hu
  unfold KeyedGame.advantage IncrKEM_CPA_Advantage AdvantageA Advantage
  rw [hsplit j, hsplit (j + 1), ← sckaTKeyedHybR_exposed (mlkemBraid K E kdf) q j ideal B true,
    braidRed_ideal_eq K E kdf q j ideal B]
  refine (absDiff_add_left_le _ _ _).trans ((abs_diff_triangle _
    (prTrue (K.splitCPAReal.bind (braidRed K E kdf q j ideal B)) Heap.empty) _).trans ?_)
  refine (add_le_add hr ((abs_diff_triangle _
    (prTrue ((liftPMF (PMF.uniformFintype Key)).bind (braidKdfRed K E kdf q j ideal B))
      Heap.empty) _).trans (add_le_add (abs_diff_triangle _
        (prTrue ((liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j)).bind
          (braidKdfRed K E kdf q j ideal B)) Heap.empty) _) hu))).trans ?_
  exact le_of_eq (by ring)

end Hop

end CatCrypt.Crypto.Messaging

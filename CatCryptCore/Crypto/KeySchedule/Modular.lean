/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Layer

/-!
# The simulator and the modular bound of a key-derivation graph

Theorem C.1 of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss, IACR ePrint
2021/467 ("BDEFKK"), for a key-derivation graph at one level. The ideal game is the package of
the output keys under the simulator `ksSim`: the adversary's interface, the layer of every name,
and the components of the hub that are not output key packages, run under a shared end of the
game (`latchSumSim`). The advantage between the real and the ideal game is at most the sum of
the hop terms of the first chain at the adversary and the maximum over `i` of the hop terms of
the second chain at the adversary `advI i` of Lemma D.4.

Lemma D.4 compares `Gcore^D` and `Gcore^Resalt`, which differ in the log patterns only, on the
states of the components of `Gcore^D` (`compPat`, `hubO`, `fullO`): up to the first win the two
games answer alike, at every query that reaches the hub from the adversary's interface.

## Main definitions

* `outPkg`, `hubSim`, `ksSim`, `gksIdeal` — the package of the output keys, the simulator and
  the ideal game.
* `advI`, `tailBound`, `ksBound` — the adversaries of Lemma D.4 and the bound.
* `ProgOK` — simulator programs that pass on queries, end at the queries that may win and
  answer no win of their own.
* `compPat`, `gksP`, `hubO`, `fullO` — the game at a configuration with other log patterns.

## Main results

* `sim_accept_eq` — the game at the last configuration is the ideal game (Lemmas C.4, C.5).
* `resalt_le` — Lemma D.4 of BDEFKK for a graph.
* `ks_modular_gen` — the modular bound of a key schedule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource stopAt)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-! ## The simulator and the ideal game -/

/-- The components of the output keys. -/
def outIx (I : KDInst N L SH SQ SA W A Hs Sec) (i : Ix N) : Prop :=
  ∃ n, i = .key n ∧ I.G.out n = true

/-- Membership in the components of the output keys is decidable. -/
instance (I : KDInst N L SH SQ SA W A Hs Sec) : DecidablePred (outIx I) := fun i =>
  match i with
  | .hash => isFalse (by rintro ⟨n, h, -⟩; cases h)
  | .src _ => isFalse (by rintro ⟨n, h, -⟩; cases h)
  | .key n =>
    if h : I.G.out n = true then isTrue ⟨n, rfl, h⟩
    else isFalse (by rintro ⟨m, hm, ho⟩; cases hm; exact h ho)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The hash is not a component of the output keys. -/
theorem not_outIx_hash (I : KDInst N L SH SQ SA W A Hs Sec) : ¬outIx I .hash := by
  rintro ⟨n, h, -⟩
  cases h

/-- Queries of the package of the output keys. -/
abbrev OQ (I : KDInst N L SH SQ SA W A Hs Sec) : Type :=
  Σ _ : {j : Ix N // outIx I j}, CQ N L SH SQ W A Hs Sec

/-- Answers of the package of the output keys. -/
abbrev OA (I : KDInst N L SH SQ SA W A Hs Sec) : Type :=
  Σ _ : {j : Ix N // outIx I j}, CA N SH SA A Hs Sec

/-- **The package of the output keys**: the indexed sum of the key packages of the output
names at the last configuration. Every honest key is sampled, and a collision is answered by
an abort (pattern `F`). -/
noncomputable def outPkg (I : KDInst N L SH SQ SA W A Hs Sec) : KeyedGame (OQ I) (OA I) :=
  KeyedGame.isum fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1

/-- The components that the simulator runs: the hash, the sources and the key packages of the
names that are not outputs, at the last configuration. -/
noncomputable def innerSum (I : KDInst N L SH SQ SA W A Hs Sec) :
    KeyedGame (Σ _ : {j : Ix N // ¬outIx I j}, CQ N L SH SQ W A Hs Sec)
      (Σ _ : {j : Ix N // ¬outIx I j}, CA N SH SA A Hs Sec) :=
  KeyedGame.isum fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1

/-- **The simulator of the hub over the package of the output keys**: the split of the hub at
the output names, with the components that are not outputs run under a shared end of the game
(`latchSumSim`). -/
noncomputable def hubSim (I : KDInst N L SH SQ SA W A Hs Sec) :
    OProt ((Option (innerSum I).Key × (innerSum I).State) × Option Bool)
      (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (OQ I) (OA I) :=
  (latchSumSim (innerSum I)
      (fun a => endA (isumJoinA (A := fun _ : Ix N => CA N SH SA A Hs Sec) (outIx I) a))
      (fun b => .inr ⟨⟨.hash, not_outIx_hash I⟩, if b then .win else .abort⟩)).rename
    (isumSplitQ (Q := fun _ : Ix N => CQ N L SH SQ W A Hs Sec) (outIx I))
    (isumJoinA (A := fun _ : Ix N => CA N SH SA A Hs Sec) (outIx I))

/-- Simulating an adversary through a renamed protocol is simulating the relabelled adversary
through the protocol. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.OProt.simulate_rename {τ E O E' O' Q A α : Type}
    (R : OProt τ E O Q A) (f : E' → E) (g : O → O') (B : OracleAdv E' O' α) (u : τ) :
    OracleAdv.simulate (R.rename f g).impl B u =
      OracleAdv.simulate R.impl (B.mapQueryAnswer f g) u := by
  induction B generalizing u with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.mapQueryAnswer, ih]
  | query e k ih =>
    simp only [OracleAdv.simulate, OracleAdv.mapQueryAnswer, OProt.impl, OProt.rename,
      OracleAdv.bind_assoc, OracleAdv.bind_ret]
    exact congrArg _ (funext fun x => ih _ _)

/-- **Renaming commutes with the reduction**: the reduction through a renamed protocol is the
reduction of the relabelled adversary through the protocol. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.OProt.simRed_rename {τ E O E' O' Q A : Type}
    (R : OProt τ E O Q A) (f : E' → E) (g : O → O') (B : OracleAdv E' O' Bool) :
    (R.rename f g).simRed B = R.simRed (B.mapQueryAnswer f g) := by
  unfold OProt.simRed
  rw [OProt.simulate_rename]
  rfl

/-- **The hub at the last configuration is the package of the output keys under `hubSim`.**
The latch commutes with the split of the indexed sum at the output names
(`accept_latch_isum_split`), the latch of the binary sum is the sum of the output names under
`latchSumSim` (`accept_latch_sum`), and the relabelling of the split is the renaming of
`latchSumSim` (`OProt.simRed_rename`). -/
theorem hub_split_accept (I : KDInst N L SH SQ SA W A Hs Sec)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (hub I (cfgIdeal I)).accept X = ((outPkg I).over (hubSim I)).accept X := by
  unfold hub hubSim
  rw [accept_latch_isum_split (outIx I) (comp I (cfgIdeal I)) endA deadA
      (fun b => .inr ⟨⟨.hash, not_outIx_hash I⟩, if b then .win else .abort⟩)
      (fun _ => rfl) X,
    accept_latch_sum, KeyedGame.accept_over, KeyedGame.accept_over, OProt.simRed_rename]
  rfl

/-- **The simulator** (BDEFKK Fig. 11, grey in Fig. 26b): the adversary's interface, the layer
of every name and `hubSim`. -/
noncomputable def ksSim (I : KDInst N L SH SQ SA W A Hs Sec) :
    OProt ((Unit × Unit) × ((Option (innerSum I).Key × (innerSum I).State) × Option Bool))
      (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (OQ I) (OA I) :=
  ((outL I).link (layer I allN)).link (hubSim I)

/-- **The ideal game**: the package of the output keys under the simulator. -/
noncomputable def gksIdeal (I : KDInst N L SH SQ SA W A Hs Sec) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  (outPkg I).over (ksSim I)

/-- **The game at the last configuration is the ideal game** (BDEFKK Lemmas C.4 and C.5). -/
theorem sim_accept_eq (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gks I (cfgIdeal I)).accept B = (gksIdeal I).accept B := by
  unfold gks gksIdeal ksSim
  rw [KeyedGame.accept_over, KeyedGame.accept_over, hub_split_accept, KeyedGame.accept_over,
    KeyedGame.accept_over, OProt.simRed_link, OProt.simRed_link]

/-! ## The modular bound -/

/-- Whether an answer is the win of pattern `R`. -/
def isWinA (a : HA N SH SA A Hs Sec) : Bool :=
  match a.2 with
  | .win => true
  | _ => false

/-- **The adversary `𝒜ᵢ`** (BDEFKK Appendix D.1): it runs `B` and outputs `i` at a win. -/
def advI (i : Bool) (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool :=
  stopAt isWinA i B

/-! ## Programs of a simulator up to a win -/

section Prog

open CatCrypt.Crypto.TLS.KeySchedule (run_stopAt_le)

variable {D R S U β : Type}

/-- **A program that passes on the queries `Qo`, ends at the queries `T` and answers no win of
its own**: every query satisfies `Qo`, every query of `T` is the last and returns its answer, and
every result reached through answers that are not a win (`W`) is not a win. -/
def ProgOK (Qo T : D → Prop) (W : R → Bool) (ans : β → R) : OracleAdv D R β → Prop
  | .ret b => W (ans b) = false
  | .rand _ k => ∀ x, ProgOK Qo T W ans (k x)
  | .query d k => Qo d ∧ (T d → ∀ a, ∃ b, k a = .ret b ∧ ans b = a) ∧
      ∀ a, W a = false → ProgOK Qo T W ans (k a)

/-- A program of `ProgOK` followed by a relabelling of its result keeps `ProgOK`. -/
theorem progOK_bind_ret {γ : Type} (Qo T : D → Prop) (W : R → Bool) (ans : β → R)
    (ans' : γ → R) (g : β → γ) (hg : ∀ b, ans' (g b) = ans b) (P : OracleAdv D R β)
    (hP : ProgOK Qo T W ans P) : ProgOK Qo T W ans' (P.bind fun b => .ret (g b)) := by
  induction P with
  | ret b =>
    change W (ans' (g b)) = false
    rw [hg]
    exact hP
  | rand p k ih => exact fun x => ih x (hP x)
  | query d k ih =>
    refine ⟨hP.1, fun hd a => ?_, fun a ha => ih a (hP.2.2 a ha)⟩
    obtain ⟨b, hb, hab⟩ := hP.2.1 hd a
    refine ⟨g b, ?_, by rw [hg, hab]⟩
    change (k a).bind _ = _
    rw [hb]
    rfl

/-- **A program of `ProgOK` against two oracles that agree off a win.** Let `O₁` give at most
the mass of `O₂` to every outcome of a query of `Qo` that is not a win, keep an invariant on
those outcomes, and win only at queries of `T`. Then the program gives against `O₁` at most the
mass against `O₂` to every outcome that is not a win, and keeps the invariant. -/
theorem run_le_of_progOK (O₁ O₂ : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (Qo T : D → Prop) (ans : β → R)
    (h1 : ∀ s d z, Inv s → Qo d → W z.1 = false → O₁ s d z ≤ O₂ s d z)
    (h2 : ∀ s d z, Inv s → Qo d → z ∈ (O₁ s d).support → W z.1 = false → Inv z.2)
    (h3 : ∀ s d z, Inv s → Qo d → z ∈ (O₁ s d).support → W z.1 = true → T d)
    (P : OracleAdv D R β) (hP : ProgOK Qo T W ans P) (s : S) (hs : Inv s) :
    (∀ y, W (ans y.1) = false → OracleAdv.run O₁ P s y ≤ OracleAdv.run O₂ P s y) ∧
      ∀ y ∈ (OracleAdv.run O₁ P s).support, W (ans y.1) = false → Inv y.2 := by
  induction P generalizing s with
  | ret x =>
    refine ⟨fun y _ => le_rfl, fun y hy _ => ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    exact hs
  | rand p k ih =>
    refine ⟨fun y hy => ?_, fun y hy hw => ?_⟩
    · simp only [OracleAdv.run_rand, PMF.bind_apply]
      exact tsum_le_tsum fun x => mul_le_mul' le_rfl ((ih x (hP x) s hs).1 y hy)
    · rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
      obtain ⟨x, -, hx⟩ := hy
      exact (ih x (hP x) s hs).2 y hx hw
  | query d k ih =>
    obtain ⟨hq, hT, hk⟩ := hP
    refine ⟨fun y hy => ?_, fun y hy hw => ?_⟩
    · simp only [OracleAdv.run_query, PMF.bind_apply]
      refine tsum_le_tsum fun z => ?_
      by_cases hz : z ∈ (O₁ s d).support
      · cases hwz : W z.1
        · exact mul_le_mul' (h1 s d z hs hq hwz)
            ((ih z.1 (hk z.1 hwz) z.2 (h2 s d z hs hq hz hwz)).1 y hy)
        · obtain ⟨b, hb, hab⟩ := hT (h3 s d z hs hq hz hwz) z.1
          have hne : y ≠ (b, z.2) := by
            rintro rfl
            rw [hab, hwz] at hy
            exact Bool.noConfusion hy
          rw [hb, OracleAdv.run_ret, PMF.pure_apply]
          simp [hne]
      · rw [(PMF.apply_eq_zero_iff _ _).2 hz, zero_mul]
        exact zero_le
    · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
      obtain ⟨z, hz, hy⟩ := hy
      cases hwz : W z.1
      · exact (ih z.1 (hk z.1 hwz) z.2 (h2 s d z hs hq hz hwz)).2 y hy hw
      · obtain ⟨b, hb, hab⟩ := hT (h3 s d z hs hq hz hwz) z.1
        rw [hb, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
        subst hy
        rw [hab, hwz] at hw
        exact Bool.noConfusion hw

/-- **A program of `ProgOK` against an oracle that answers no win** answers no win and keeps the
invariant. -/
theorem run_noWin_of_progOK (O : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (Qo T : D → Prop) (ans : β → R)
    (hO : ∀ s d z, Inv s → Qo d → z ∈ (O s d).support → W z.1 = false ∧ Inv z.2)
    (P : OracleAdv D R β) (hP : ProgOK Qo T W ans P) (s : S) (hs : Inv s) :
    ∀ y ∈ (OracleAdv.run O P s).support, W (ans y.1) = false ∧ Inv y.2 := by
  induction P generalizing s with
  | ret b =>
    intro y hy
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hP, hs⟩
  | rand q k ih =>
    intro y hy
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, -, hy⟩ := hy
    exact ih x (hP x) s hs y hy
  | query d k ih =>
    intro y hy
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨hw, hi⟩ := hO s d z hs hP.1 hz
    exact ih z.1 (hP.2.2 z.1 hw) z.2 hi y hy

/-- **The relation of `run_le_of_progOK` through a simulator** whose programs on the queries
`Qi` are of `ProgOK`: the composite oracles satisfy it on `Qi`, with the invariant on the inner
state. -/
theorem simOracle_le_of_progOK (O₁ O₂ : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (Qi Qo T : D → Prop)
    (h1 : ∀ s d z, Inv s → Qo d → W z.1 = false → O₁ s d z ≤ O₂ s d z)
    (h2 : ∀ s d z, Inv s → Qo d → z ∈ (O₁ s d).support → W z.1 = false → Inv z.2)
    (h3 : ∀ s d z, Inv s → Qo d → z ∈ (O₁ s d).support → W z.1 = true → T d)
    (impl : U → D → OracleAdv D R (R × U))
    (hI : ∀ u d, Qi d → ProgOK Qo T W Prod.fst (impl u d)) :
    (∀ s d z, Inv s.2 → Qi d → W z.1 = false →
        OracleAdv.simOracle impl O₁ s d z ≤ OracleAdv.simOracle impl O₂ s d z) ∧
      ∀ s d z, Inv s.2 → Qi d → z ∈ (OracleAdv.simOracle impl O₁ s d).support →
        W z.1 = false → Inv z.2.2 := by
  refine ⟨fun s d z hs hd hw => ?_, fun s d z hs hd hz hw => ?_⟩
  · simp only [OracleAdv.simOracle, PMF.map_apply]
    refine tsum_le_tsum fun x => ?_
    split_ifs with h
    · subst h
      exact (run_le_of_progOK O₁ O₂ W Inv Qo T Prod.fst h1 h2 h3 _ (hI s.1 d hd) s.2 hs).1 x hw
    · exact le_rfl
  · simp only [OracleAdv.simOracle, PMF.mem_support_map_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact (run_le_of_progOK O₁ O₂ W Inv Qo T Prod.fst h1 h2 h3 _ (hI s.1 d hd) s.2 hs).2 x hx hw

/-- **A simulator whose programs are of `ProgOK` over an oracle that answers no win** answers no
win on `Qi` and keeps the invariant on the inner state. -/
theorem simOracle_noWin_of_progOK (O : S → D → PMF (R × S)) (W : R → Bool) (Inv : S → Prop)
    (Qi Qo T : D → Prop)
    (hO : ∀ s d z, Inv s → Qo d → z ∈ (O s d).support → W z.1 = false ∧ Inv z.2)
    (impl : U → D → OracleAdv D R (R × U))
    (hI : ∀ u d, Qi d → ProgOK Qo T W Prod.fst (impl u d)) :
    ∀ s d z, Inv s.2 → Qi d → z ∈ (OracleAdv.simOracle impl O s d).support →
      W z.1 = false ∧ Inv z.2.2 := by
  intro s d z hs hd hz
  simp only [OracleAdv.simOracle, PMF.mem_support_map_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact run_noWin_of_progOK O W Inv Qo T Prod.fst hO _ (hI s.1 d hd) s.2 hs x hx

end Prog

/-! ## The hub at a pattern map -/

/-- The oracle of a component at the configuration `g` with the log patterns `P`. -/
noncomputable def patOracle (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) :
    (i : Ix N) → (comp I g i).Key → (comp I g i).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g i).State)
  | .key n => fun _ σ q => keyStep I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (P n) σ q
  | .hash => (comp I g .hash).oracle
  | .src n => (comp I g (.src n)).oracle

/-- **The components at the configuration `g` with the log patterns `P`**, on the states of the
components at `g`. -/
noncomputable def compPat (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (i : Ix N) : KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) :=
  { comp I g i with oracle := patOracle I g P i }

/-- The key-schedule game at the configuration `g` with the log patterns `P`. -/
noncomputable def gksP (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  ((latch (KeyedGame.isum (compPat I g P)) endA deadA).over (layer I allN)).over (outL I)

/-- The components at `g` are those at `g` with the log patterns of `g`. -/
theorem comp_eq_compPat (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    comp I g = compPat I g g.P := by
  funext i
  cases i <;> rfl

/-- The components at `g` with the patterns `p` at `S` are those at `g` with the patterns of
`g.pat S p`. -/
theorem comp_pat_eq (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool) (p : Pat) :
    comp I (g.pat S p) = compPat I g (g.pat S p).P := by
  funext i
  cases i <;> rfl

/-- The key-schedule game at `g` as a game at a pattern map. -/
theorem gks_eq_gksP (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    gks I g = gksP I g g.P := by
  unfold gks hub gksP
  rw [comp_eq_compPat]

/-- `Gcore^Resalt` as a game at a pattern map over the configuration of `Gcore^D`. -/
theorem gks_resalt_eq (I : KDInst N L SH SQ SA W A Hs Sec) :
    gks I (cfgResalt I) = gksP I (cfgD I) (cfgResalt I).P := by
  unfold gks hub gksP cfgResalt
  rw [comp_pat_eq]

/-- A step of a component at a pattern map, on the states of the components at `g`. -/
noncomputable def stepP (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (i : Ix N) (s : Option (comp I g i).Key × (comp I g i).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    PMF (CA N SH SA A Hs Sec × (Option (comp I g i).Key × (comp I g i).State)) :=
  lazyStep (compPat I g P i) s q

/-- The oracle of the indexed sum of the components at a pattern map, on the states of the
components at `g`. -/
noncomputable def isumP (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (s : isumState (comp I g)) (d : HQ N L SH SQ W A Hs Sec) :
    PMF (HA N SH SA A Hs Sec × isumState (comp I g)) :=
  (stepP I g P d.1 (s d.1) d.2).map fun r => (⟨d.1, r.1⟩, Function.update s d.1 r.2)

/-- The oracle of the hub at a pattern map, on the states of the hub at `g`. -/
noncomputable def hubO (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) :
    Option Bool × isumState (comp I g) → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × (Option Bool × isumState (comp I g))) :=
  OracleAdv.simOracle (latchProt endA deadA).impl (isumP I g P)

/-- The oracle of the key-schedule game at a pattern map, on the states of the game at `g`. -/
noncomputable def fullO (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) :
    Unit × (Unit × (Option Bool × isumState (comp I g))) → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × (Unit × (Unit × (Option Bool × isumState (comp I g))))) :=
  OracleAdv.simOracle (outL I).impl (OracleAdv.simOracle (layer I allN).impl (hubO I g P))

/-- The initial state of the key-schedule game at `g`. -/
noncomputable def initS (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    Unit × (Unit × (Option Bool × isumState (comp I g))) :=
  ((), ((), (none, fun i => (none, (comp I g i).init))))

/-- The acceptance of a game at a pattern map as one run of `fullO`. -/
theorem gksP_accept (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gksP I g P).accept B = ((OracleAdv.run (fullO I g P) B (initS I g)).map Prod.fst) true := by
  unfold KeyedGame.accept
  exact congrArg (fun p : PMF Bool => p true) (PMF.pure_bind () _)

/-- A step of a key package at a pattern map. -/
theorem stepP_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) (n : N)
    (s : Option (comp I g (.key n)).Key × (comp I g (.key n)).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    stepP I g P (.key n) s q = (s.1.elim (comp I g (.key n)).keyDist PMF.pure).bind fun k =>
      (keyStep (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (P n) s.2 q).map
        fun r => ((r.1, (some k, r.2)) : CA N SH SA A Hs Sec ×
          (Option (comp I g (.key n)).Key × (comp I g (.key n)).State)) := rfl

/-- A step of a component other than a key package does not depend on the patterns. -/
theorem stepP_hash (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (s : Option (comp I g .hash).Key × (comp I g .hash).State) (q : CQ N L SH SQ W A Hs Sec) :
    stepP I g P .hash s q = lazyStep (comp I g .hash) s q := rfl

/-- A step of a source does not depend on the patterns. -/
theorem stepP_src (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) (n : N)
    (s : Option (comp I g (.src n)).Key × (comp I g (.src n)).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    stepP I g P (.src n) s q = lazyStep (comp I g (.src n)) s q := rfl

/-! ## Wins of the hub -/

/-- The set queries of the hub. -/
def setQ (d : HQ N L SH SQ W A Hs Sec) : Prop :=
  match d.2 with
  | .set _ _ _ => True
  | _ => False

/-- The queries that reach the hub from the adversary's interface: a set query is at a base or
a derived name. -/
def setOK (I : KDInst N L SH SQ SA W A Hs Sec) (d : HQ N L SH SQ W A Hs Sec) : Prop :=
  match d with
  | ⟨.key n, .set _ _ _⟩ => I.G.kind n = .base ∨ I.G.derived n = true
  | _ => True

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- A registration that wins is at the pattern `R`. -/
theorem regK_win (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec)
    (hw : (regK (SA := SA) p σ h hon k).1 = .win) : p = .R := by
  unfold regK at hw
  split at hw
  · cases hw
  · split at hw
    · cases hw
    · rename_i w hpw
      cases w
      · cases hw
      · exact CatCrypt.Crypto.TLS.KeySchedule.patAct_eq_some_true hpw

omit [Fintype N] in
/-- A step of a key package that wins is a set query at the pattern `R`. -/
theorem keyStep_win (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hr : r ∈ (keyStep u f dom ideal evl p σ q).support) (hw : r.1 = .win) :
    (∃ h hon k, q = .set h hon k) ∧ p = .R := by
  cases q
  case set h hon k =>
    refine ⟨⟨h, hon, k, rfl⟩, ?_⟩
    simp only [keyStep] at hr
    split at hr
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      cases hw
    · rw [PMF.support_map] at hr
      obtain ⟨x, -, rfl⟩ := hr
      exact regK_win p σ h hon x hw
  all_goals
    exfalso
    simp only [keyStep] at hr
    repeat' split at hr
    all_goals
      first
        | (simp_all [PMF.support_map]; done)
        | (simp only [PMF.support_map, Set.mem_image] at hr
           obtain ⟨x, -, rfl⟩ := hr
           cases hw)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The adapter of a source answers no win. -/
theorem srcAdapt_passOK (u : Unit) (q : CQ N L SH SQ W A Hs Sec) :
    CatCrypt.Crypto.TLS.KeySchedule.PassOK (fun _ => True)
      (fun y : CA N SH SA A Hs Sec × Unit => y.1 ≠ .win) (srcAdapt.impl u q) := by
  cases q <;> simp [srcAdapt, OProt.impl, OracleAdv.bind, CatCrypt.Crypto.TLS.KeySchedule.PassOK]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A source as a component answers no win. -/
theorem srcComp_noWin (G : KeyedGame (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool)))
    (k : (srcComp (N := N) (L := L) (W := W) (A := A) (Hs := Hs) G).Key)
    (σ : (srcComp (N := N) (L := L) (W := W) (A := A) (Hs := Hs) G).State)
    (q : CQ N L SH SQ W A Hs Sec) (x : CA N SH SA A Hs Sec × _)
    (hx : x ∈ ((srcComp G).oracle k σ q).support) : x.1 ≠ .win := by
  simp only [srcComp, KeyedGame.over] at hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact (CatCrypt.Crypto.TLS.KeySchedule.run_support_passOK _ (fun _ => True)
    (fun y : CA N SH SA A Hs Sec × Unit => y.1 ≠ .win) (fun _ => True)
    (fun _ _ _ _ _ => ⟨trivial, trivial⟩) _ (srcAdapt_passOK σ.1 q) σ.2 trivial y hy).1

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
  [Fintype N] in
/-- An answer that is not a win does not end the game with a win. -/
theorem endA_ne_of_noWin (a : HA N SH SA A Hs Sec) (h : isWinA a = false) :
    endA a ≠ some true := by
  rcases a with ⟨i, c⟩
  cases c <;> simp_all [isWinA, endA]

/-- A step of a component at a pattern map that wins is a set query to a key package at the
pattern `R`. -/
theorem stepP_win (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat) (i : Ix N)
    (s : Option (comp I g i).Key × (comp I g i).State) (q : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec × (Option (comp I g i).Key × (comp I g i).State))
    (hr : r ∈ (stepP I g P i s q).support) (hw : r.1 = .win) :
    (∃ h hon v, q = .set h hon v) ∧ ∃ n, i = .key n ∧ P n = .R := by
  cases i with
  | key n =>
    rw [stepP_key, PMF.mem_support_bind_iff] at hr
    obtain ⟨k, -, hr⟩ := hr
    rw [PMF.support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    obtain ⟨hq, hp⟩ := keyStep_win _ _ _ _ _ _ _ q x hx hw
    exact ⟨hq, n, rfl, hp⟩
  | hash =>
    exfalso
    rw [stepP_hash, lazyStep, PMF.mem_support_bind_iff] at hr
    obtain ⟨k, -, hr⟩ := hr
    rw [PMF.support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    change x ∈ ((hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (W := W) (SA := SA) (Sec := Sec)
      I.th g.c).oracle k s.2 q).support at hx
    cases q <;> simp only [hashPkg] at hx <;> (try split_ifs at hx) <;>
      simp only [PMF.support_pure] at hx <;> subst hx <;> cases hw
  | src n =>
    exfalso
    rw [stepP_src, lazyStep, PMF.mem_support_bind_iff] at hr
    obtain ⟨k, -, hr⟩ := hr
    rw [PMF.support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact srcComp_noWin _ k s.2 q x hx hw

/-- **The support of the hub at a pattern map** from a state not ended by a win: a win answers
a set query at a name of pattern `R`, and an answer that is not a win leaves the state not
ended by a win. -/
theorem hubP_support (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (s : Option Bool × isumState (comp I g)) (d : HQ N L SH SQ W A Hs Sec)
    (hs : s.1 ≠ some true) (z : HA N SH SA A Hs Sec × (Option Bool × isumState (comp I g)))
    (hz : z ∈ (hubO I g P s d).support) :
    (isWinA z.1 = true → setQ d ∧ ∃ n, P n = .R) ∧ (isWinA z.1 = false → z.2.1 ≠ some true) := by
  obtain ⟨b, t⟩ := s
  cases b with
  | some b =>
    cases b
    · rw [hubO, simOracle_latch_some, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [deadA, isWinA]
    · exact absurd rfl hs
  | none =>
    rw [hubO, simOracle_latch_none, PMF.support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    refine ⟨fun hw => ?_, fun hw => endA_ne_of_noWin _ hw⟩
    rw [isumP, PMF.support_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have hx1 : x.1 = .win := by
      revert hw
      simp only [isWinA]
      split <;> simp_all
    obtain ⟨⟨h, hon, v, hq⟩, n, -, hn⟩ := stepP_win I g P d.1 _ d.2 x hx hx1
    refine ⟨?_, n, hn⟩
    simp only [setQ, hq]

/-! ## `Gcore^Resalt` against `Gcore^D` -/

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- A registration at the pattern `p₂` is that at `p₁` unless the latter wins, when `p₂` acts as
`p₁` off a win. -/
theorem regK_cases (p₁ p₂ : Pat)
    (hp : ∀ a b, patAct p₁ a b ≠ some true → patAct p₂ a b = patAct p₁ a b)
    (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    regK (SA := SA) p₂ σ h hon k = regK p₁ σ h hon k ∨ (regK (SA := SA) p₁ σ h hon k).1 = .win := by
  unfold regK
  split
  · exact Or.inl rfl
  · rename_i e _
    by_cases hw : patAct p₁ hon e = some true
    · right
      rw [hw]
      rfl
    · left
      rw [hp _ _ hw]

omit [Fintype N] in
/-- **A key package at `p₁` against one at `p₂`**: off a win, the first gives at most the mass
of the second to every outcome, when `p₂` acts as `p₁` off a win at a set query. -/
theorem keyStep_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p₁ p₂ : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hp : (∃ h hon k, q = .set h hon k) →
      ∀ a b, patAct p₁ a b ≠ some true → patAct p₂ a b = patAct p₁ a b)
    (r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) (hr : r.1 ≠ .win) :
    keyStep u f dom ideal evl p₁ σ q r ≤ keyStep u f dom ideal evl p₂ σ q r := by
  cases q
  case set h hon k =>
    simp only [keyStep]
    split
    · exact le_rfl
    · exact CatCrypt.Crypto.TLS.KeySchedule.map_le_map_fun _ _ _ (fun r => r.1 ≠ .win)
        (fun x hx => (regK_cases p₁ p₂ (hp ⟨h, hon, k, rfl⟩) σ h hon x).resolve_right hx) r hr
  all_goals exact le_rfl

/-- **The hub at the patterns `P₁` against the hub at `P₂`**: off a win, the first gives at
most the mass of the second to every outcome, when `P₂` acts as `P₁` off a win at the name of a
set query. -/
theorem hubP_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P₁ P₂ : N → Pat)
    (s : Option Bool × isumState (comp I g)) (d : HQ N L SH SQ W A Hs Sec)
    (hp : ∀ n h hon k, d = ⟨.key n, .set h hon k⟩ →
      ∀ a b, patAct (P₁ n) a b ≠ some true → patAct (P₂ n) a b = patAct (P₁ n) a b)
    (z : HA N SH SA A Hs Sec × (Option Bool × isumState (comp I g)))
    (hz : isWinA z.1 = false) :
    hubO I g P₁ s d z ≤ hubO I g P₂ s d z := by
  obtain ⟨b, t⟩ := s
  cases b with
  | some b => rw [hubO, hubO, simOracle_latch_some, simOracle_latch_some]
  | none =>
    rw [hubO, hubO, simOracle_latch_none, simOracle_latch_none]
    refine CatCrypt.Crypto.TLS.KeySchedule.map_le_map_of _ _ _ (fun z => isWinA z.1 = false)
      (fun r hr => ?_) z hz
    unfold isumP
    refine CatCrypt.Crypto.TLS.KeySchedule.map_le_map_of _ _ _ (fun z => isWinA z.1 = false)
      (fun x hx => ?_) r hr
    obtain ⟨i, q⟩ := d
    dsimp only at hx ⊢
    cases i with
    | hash => rw [stepP_hash, stepP_hash]
    | src n => rw [stepP_src, stepP_src]
    | key n =>
      rw [stepP_key, stepP_key, PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun k => mul_le_mul' le_rfl ?_
      refine CatCrypt.Crypto.TLS.KeySchedule.map_le_map_of _ _ _ (fun y => y.1 ≠ .win)
        (fun y hy => keyStep_le _ _ _ _ _ _ _ _ q ?_ y hy) x ?_
      · rintro ⟨h, hon, v, rfl⟩
        exact hp n h hon v rfl
      · intro h
        simp [isWinA, h] at hx

section Patterns

omit [DecidableEq L] [Fintype N]

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] in
/-- The log pattern of a name in `Gcore^D`. -/
theorem cfgD_P (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) :
    (cfgD I).P n = if I.G.isXpd n then .D else if I.G.isXtr n then .D else (cfgReal I).P n := by
  simp [cfgD, seqOf, firstHops, Hop.apply, Cfg.pat]

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] in
/-- No name of `Gcore^D` has the pattern `R`. -/
theorem cfgD_P_ne_R (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) : (cfgD I).P n ≠ .R := by
  rw [cfgD_P]
  cases h : I.G.kind n <;> simp [KDGraph.isXpd, KDGraph.isXtr, cfgReal, h]

/-- The chain of a list of hops with a suffix agrees with the chain of the list on its
length. -/
theorem seqOf_append_left (G : KDGraph N L) (hs₁ hs₂ : List (Hop N)) (g₀ : Cfg N) (i : ℕ)
    (hi : i ≤ hs₁.length) : seqOf G (hs₁ ++ hs₂) g₀ i = seqOf G hs₁ g₀ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [seqOf]
    rw [List.getElem?_append_left (by omega), ih (by omega)]

/-- The chain of a list of hops with a suffix continues as the chain of the suffix. -/
theorem seqOf_append (G : KDGraph N L) (hs₁ hs₂ : List (Hop N)) (g₀ : Cfg N) (k : ℕ) :
    seqOf G (hs₁ ++ hs₂) g₀ (hs₁.length + k) = seqOf G hs₂ (seqOf G hs₁ g₀ hs₁.length) k := by
  induction k with
  | zero => exact seqOf_append_left G hs₁ hs₂ g₀ _ le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [seqOf]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ih]

/-- Hops that keep the patterns keep them along the chain. -/
theorem seqOf_P (G : KDGraph N L) (hs : List (Hop N)) (g₀ : Cfg N)
    (h : ∀ x ∈ hs, ∀ g, (x.apply G g).P = g.P) (i : ℕ) : (seqOf G hs g₀ i).P = g₀.P := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [seqOf]
    cases hx : hs[i]? with
    | none => exact ih
    | some x =>
      simp only [Option.elim]
      rw [h x (List.mem_of_getElem? hx), ih]

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] in
/-- A base or derived name has the pattern `D` in `Gcore^D`. -/
theorem cfgD_P_D (I : KDInst N L SH SQ SA W A Hs Sec) (n : N)
    (hn : I.G.kind n = .base ∨ I.G.derived n = true) : (cfgD I).P n = .D := by
  rw [cfgD_P]
  cases h : I.G.kind n <;> simp_all [KDGraph.isXpd, KDGraph.isXtr, KDGraph.derived, cfgReal]

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] in
/-- At a query that reaches the hub, the pattern of `Gcore^D` acts as that of `Gcore^Resalt`
off a win. -/
theorem setOK_pat (I : KDInst N L SH SQ SA W A Hs Sec) (d : HQ N L SH SQ W A Hs Sec)
    (hd : setOK I d) : ∀ n h hon k, d = ⟨.key n, .set h hon k⟩ →
      ∀ a b, patAct ((cfgResalt I).P n) a b ≠ some true →
        patAct ((cfgD I).P n) a b = patAct ((cfgResalt I).P n) a b := by
  intro n h hon k hd' a b hab
  subst hd'
  have hD := cfgD_P_D I n hd
  simp only [cfgResalt, Cfg.pat] at hab ⊢
  split_ifs at hab ⊢
  · rw [hD]
    cases a <;> cases b <;> simp_all [patAct]
  · rfl

end Patterns

/-! ## The layer and the adversary's interface pass the answers on -/

section Lok

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-- The programs of the layer and the interface. -/
abbrev LOK (I : KDInst N L SH SQ SA W A Hs Sec) (T : HQ N L SH SQ W A Hs Sec → Prop)
    (p : Pg N L SH SQ SA W A Hs Sec) : Prop :=
  ProgOK (setOK I) T isWinA Prod.snd p

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- The refused query. -/
theorem lok_refuse (I : KDInst N L SH SQ SA W A Hs Sec) (T : HQ N L SH SQ W A Hs Sec → Prop) :
    LOK I T refuse := by
  rfl

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- The forwarded query. -/
theorem lok_fwd (I : KDInst N L SH SQ SA W A Hs Sec) (T : HQ N L SH SQ W A Hs Sec → Prop)
    (q : HQ N L SH SQ W A Hs Sec) (hq : setOK I q) : LOK I T (fwd q) :=
  ⟨hq, fun _ a => ⟨((), a), rfl, rfl⟩, fun _ ha => ha⟩

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A program that continues after a query that is not a set query, or answers what it got. -/
theorem lok_query (I : KDInst N L SH SQ SA W A Hs Sec) (q : HQ N L SH SQ W A Hs Sec)
    (hq : setOK I q) (hT : ¬setQ q) (k : HA N SH SA A Hs Sec → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ a, isWinA a = false → LOK I setQ (k a)) : LOK I setQ (.query q k) :=
  ⟨hq, fun h => (hT h).elim, hk⟩

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- Registration of a key of a derived name. -/
theorem lok_setK (I : KDInst N L SH SQ SA W A Hs Sec) (h : GH N SH A) (hon : Bool) (v : Sec)
    (hh : I.G.derived h.name = true) : LOK I setQ (setK h hon v) :=
  lok_fwd I _ _ (Or.inr hh)

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A read of a key. -/
theorem lok_getK (I : KDInst N L SH SQ SA W A Hs Sec) (h : GH N SH A)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ s hon, LOK I setQ (k s hon)) :
    LOK I setQ (getK h k) := by
  unfold getK
  refine lok_query I _ (by exact trivial) (by exact id) _ fun a ha => ?_
  · split
    · exact hk _ _
    · exact ha

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- An evaluation under a key. -/
theorem lok_evalK (I : KDInst N L SH SQ SA W A Hs Sec) (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ s hon, LOK I setQ (k s hon)) :
    LOK I setQ (evalK h x k) := by
  unfold evalK
  refine lok_query I _ (by exact trivial) (by exact id) _ fun a ha => ?_
  · split
    · exact hk _ _
    · exact ha

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A presence test of a key. -/
theorem lok_hasK (I : KDInst N L SH SQ SA W A Hs Sec) (h : GH N SH A)
    (k : Pg N L SH SQ SA W A Hs Sec) (hk : LOK I setQ k) : LOK I setQ (hasK h k) := by
  unfold hasK
  refine lok_query I _ (by exact trivial) (by exact id) _ fun a ha => ?_
  · split
    · exact hk
    · exact ha

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A hash. -/
theorem lok_digK (I : KDInst N L SH SQ SA W A Hs Sec) (a : A)
    (k : Hs → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ d, LOK I setQ (k d)) :
    LOK I setQ (digK a k) := by
  unfold digK
  refine lok_query I _ (by exact trivial) (by exact id) _ fun x hx => ?_
  · split
    · exact hk _
    · exact hx

/-- The extract step. -/
theorem lok_doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (h₁ h₂ : GH N SH A) :
    LOK I setQ (doXtr I n h₁ h₂) := by
  unfold doXtr
  cases hk : I.G.kind n
  case xtr s i key =>
    have hn : I.G.derived n = true := by simp [KDGraph.derived, hk]
    cases key with
    | ikm =>
      dsimp only
      split_ifs
      · exact lok_evalK I _ _ _ fun v hon => lok_setK I _ hon v hn
      · exact lok_refuse I setQ
    | salt =>
      dsimp only
      split_ifs
      · exact lok_evalK I _ _ _ fun v hon => lok_setK I _ hon v hn
      · exact lok_refuse I setQ
    | src =>
      dsimp only
      split
      · split_ifs
        · refine lok_getK I _ _ fun salt hon₁ =>
            lok_query I _ (by exact trivial) (by exact id) _ fun a _ => ?_
          split
          · exact lok_setK I _ _ _ hn
          · exact lok_refuse I setQ
        · exact lok_refuse I setQ
      · exact lok_refuse I setQ
  all_goals exact lok_refuse I setQ

omit [DecidableEq SH] [DecidableEq A] in
/-- The expand step. -/
theorem lok_doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (h : GH N SH A) (a : A) :
    LOK I setQ (doXpd I n h a) := by
  unfold doXpd
  cases hk : I.G.kind n
  case xpd p =>
    have hn : I.G.derived n = true := by simp [KDGraph.derived, hk]
    dsimp only
    split_ifs
    · refine lok_hasK I _ _ (lok_digK I _ _ fun d => ?_)
      split
      · exact lok_evalK I _ _ _ fun v hon => lok_setK I _ hon v hn
      · exact lok_refuse I setQ
    · exact lok_refuse I setQ
  case mac p =>
    have hn : I.G.derived n = true := by simp [KDGraph.derived, hk]
    dsimp only
    split_ifs
    · exact lok_hasK I _ _ (lok_digK I _ _ fun d =>
        lok_evalK I _ _ _ fun v hon => lok_setK I _ hon v hn)
    · exact lok_refuse I setQ
  all_goals exact lok_refuse I setQ

/-- The layer of every name, on a query that reaches the hub. -/
theorem lok_layer (I : KDInst N L SH SQ SA W A Hs Sec) (u : Unit) (d : HQ N L SH SQ W A Hs Sec)
    (hd : setOK I d) : LOK I setQ ((layer I allN).step u d) := by
  obtain ⟨i, q⟩ := d
  cases i with
  | hash => cases q <;> exact lok_fwd I _ _ hd
  | src n => cases q <;> exact lok_fwd I _ _ hd
  | key n =>
    cases q
    case xtr h₁ h₂ => exact lok_doXtr I n h₁ h₂
    case xpd h a => exact lok_doXpd I n h a
    case set h hon k =>
      simp only [layer]
      split_ifs
      · exact lok_refuse I setQ
      · exact lok_fwd I _ _ hd
    all_goals exact lok_fwd I _ _ hd

omit [DecidableEq SH] [DecidableEq A] in
/-- The adversary's interface. -/
theorem lok_outL (I : KDInst N L SH SQ SA W A Hs Sec) (u : Unit) (d : HQ N L SH SQ W A Hs Sec) :
    LOK I (fun _ => True) ((outL I).step u d) := by
  simp only [outL]
  split <;> (try split_ifs) <;>
    first
      | exact lok_refuse I _
      | exact lok_fwd I _ _ trivial
      | (rename_i hc; exact lok_fwd I _ _ (Or.inl hc.2))

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- The simulator programs of a protocol whose programs are of `LOK`. -/
theorem lok_impl (I : KDInst N L SH SQ SA W A Hs Sec) (T : HQ N L SH SQ W A Hs Sec → Prop)
    (R : OProt Unit (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec)) (u : Unit) (d : HQ N L SH SQ W A Hs Sec)
    (h : LOK I T (R.step u d)) : ProgOK (setOK I) T isWinA Prod.fst (R.impl u d) :=
  progOK_bind_ret _ _ _ _ _ _ (fun _ => rfl) _ h

end Lok

/-! ## Lemma D.4 -/

section Resalt

open CatCrypt.Crypto.TLS.KeySchedule (run_stopAt_le run_stopAt_eq map_fst_apply pmf_true_le
  absDiff_le_max)

/-- **The run of `advI i` at the patterns `P₁` against that of `B` at `P₂`**, when `P₂` acts as
`P₁` off a win at the name of every set query that reaches the hub: for an outcome function that
is `0` at `i`, the expectation in the first is at most that in the second. -/
theorem gksP_run_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P₁ P₂ : N → Pat)
    (hp : ∀ d : HQ N L SH SQ W A Hs Sec, setOK I d → ∀ n h hon k, d = ⟨.key n, .set h hon k⟩ →
      ∀ a b, patAct (P₁ n) a b ≠ some true → patAct (P₂ n) a b = patAct (P₁ n) a b)
    (f : Bool → ℝ≥0∞) (i : Bool) (hi : f i = 0)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    ∑' y, OracleAdv.run (fullO I g P₁) (advI i B) (initS I g) y * f y.1 ≤
      ∑' y, OracleAdv.run (fullO I g P₂) B (initS I g) y * f y.1 := by
  have hl := simOracle_le_of_progOK (hubO I g P₁) (hubO I g P₂)
    isWinA (fun s => s.1 ≠ some true) (setOK I) (setOK I) setQ
    (fun s d z _ hd hz => hubP_le I g P₁ P₂ s d (hp d hd) z hz)
    (fun s d z hs _ hz hw => (hubP_support I _ _ s d hs z hz).2 hw)
    (fun s d z hs _ hz hw => ((hubP_support I _ _ s d hs z hz).1 hw).1)
    (layer I allN).impl (fun u d hd => lok_impl I _ _ u d (lok_layer I u d hd))
  have hm := simOracle_le_of_progOK _ _ isWinA
    (fun s : Unit × (Option Bool × isumState (comp I g)) => s.2.1 ≠ some true)
    (fun _ => True) (setOK I) (fun _ => True) hl.1 hl.2 (fun _ _ _ _ _ _ _ => trivial)
    (outL I).impl (fun u d _ => lok_impl I _ _ u d (lok_outL I u d))
  exact run_stopAt_le (fullO I g P₁) (fullO I g P₂) isWinA (fun s => s.2.2.1 ≠ some true)
    (fun s d z hs hw => hm.1 s d z hs trivial hw)
    (fun s d z hs hz hw => hm.2 s d z hs trivial hz hw)
    f i hi B (initS I g) (by simp [initS])

/-- **`advI false` in `Gcore^Resalt` accepts at most as often as `B` in `Gcore^D`.** -/
theorem accept_resalt_le (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gks I (cfgResalt I)).accept (advI false B) ≤ (gks I (cfgD I)).accept B := by
  rw [gks_resalt_eq, gks_eq_gksP I (cfgD I), gksP_accept, gksP_accept, map_fst_apply,
    map_fst_apply]
  exact gksP_run_le I (cfgD I) _ _ (setOK_pat I) (fun b => if b = true then 1 else 0) false
    (by simp) B

/-- **`B` in `Gcore^D` accepts at most as often as `advI true` in `Gcore^Resalt`.** -/
theorem accept_le_resalt (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gks I (cfgD I)).accept B ≤ (gks I (cfgResalt I)).accept (advI true B) := by
  rw [gks_resalt_eq, gks_eq_gksP I (cfgD I), gksP_accept, gksP_accept]
  refine pmf_true_le _ _ ?_
  rw [map_fst_apply, map_fst_apply]
  exact gksP_run_le I (cfgD I) _ _ (setOK_pat I) (fun b => if b = false then 1 else 0) true
    (by simp) B

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- No name of the last configuration has the pattern `R`. -/
theorem cfgIdeal_noR (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) : (cfgIdeal I).P n ≠ .R := by
  set hs₁ := I.srcs.map Hop.src ++
    I.order.flatMap (fun p => (if I.G.srcKeyed p then [Hop.dprf p] else []) ++ [Hop.prf p])
    with hhs₁
  have hsec : secondHops I = hs₁ ++ [Hop.pat I.saltB .D, Hop.pat I.G.out .F] := rfl
  have hP : (seqOf I.G hs₁ (cfgResalt I) hs₁.length).P = (cfgResalt I).P := by
    refine seqOf_P I.G hs₁ _ (fun x hx g => ?_) _
    rw [hhs₁] at hx
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨a, -, rfl⟩ | ⟨p, -, hx⟩
    · rfl
    · have hx' : x = .dprf p ∨ x = .prf p := by
        split_ifs at hx <;> simp_all
      rcases hx' with rfl | rfl <;> rfl
  unfold cfgIdeal
  rw [hsec, List.length_append, seqOf_append,
    show ([Hop.pat I.saltB .D, Hop.pat I.G.out .F] : List (Hop N)).length = 0 + 1 + 1 from rfl]
  simp only [seqOf, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.elim, Hop.apply,
    Cfg.pat, hP]
  simp only [cfgResalt, Cfg.pat]
  have := cfgD_P_ne_R I n
  split_ifs <;> simp_all

/-- **`advI i` accepts in the game at the last configuration as `B` does**: that game never
answers a win. -/
theorem gks_ideal_advI (I : KDInst N L SH SQ SA W A Hs Sec) (i : Bool)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gks I (cfgIdeal I)).accept (advI i B) = (gks I (cfgIdeal I)).accept B := by
  have hh : ∀ s d z, s.1 ≠ some true → setOK I d →
      z ∈ (hubO I (cfgIdeal I) (cfgIdeal I).P s d).support →
        isWinA z.1 = false ∧ z.2.1 ≠ some true := by
    intro s d z hs _ hz
    have h := hubP_support I _ _ s d hs z hz
    cases hw : isWinA z.1
    · exact ⟨rfl, h.2 hw⟩
    · obtain ⟨n, hn⟩ := (h.1 hw).2
      exact absurd hn (cfgIdeal_noR I n)
  have hl := simOracle_noWin_of_progOK _ isWinA
    (fun s : Option Bool × isumState (comp I (cfgIdeal I)) => s.1 ≠ some true)
    (setOK I) (setOK I) setQ hh (layer I allN).impl
    (fun u d hd => lok_impl I _ _ u d (lok_layer I u d hd))
  have hm := simOracle_noWin_of_progOK _ isWinA
    (fun s : Unit × (Option Bool × isumState (comp I (cfgIdeal I))) =>
      s.2.1 ≠ some true) (fun _ => True)
    (setOK I) (fun _ => True) hl (outL I).impl (fun u d _ => lok_impl I _ _ u d (lok_outL I u d))
  have he := run_stopAt_eq (fullO I (cfgIdeal I) (cfgIdeal I).P) isWinA
    (fun s => s.2.2.1 ≠ some true) (fun s d z hs hz => hm s d z hs trivial hz) i B
    (initS I (cfgIdeal I)) (by simp [initS])
  rw [gks_eq_gksP I (cfgIdeal I), gksP_accept, gksP_accept]
  exact congrArg (fun p => (PMF.map Prod.fst p) true) he

/-- **`advI i` accepts in the ideal game as `B` does.** -/
theorem accept_ideal_advI (I : KDInst N L SH SQ SA W A Hs Sec) (i : Bool)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gksIdeal I).accept (advI i B) = (gksIdeal I).accept B := by
  rw [← sim_accept_eq, ← sim_accept_eq, gks_ideal_advI]

/-- **Lemma D.4 of BDEFKK** for a graph: the advantage between `Gcore^D` and the ideal game is
at most the maximum over `i` of the advantages of `advI i B` between `Gcore^Resalt` and the
ideal game. Up to the first win the two games answer alike, so the acceptance of `B` in
`Gcore^D` lies between those of `advI false B` and `advI true B` in `Gcore^Resalt`; the ideal
game never answers a win, so there `advI i B` accepts as `B`. -/
theorem resalt_le (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks I (cfgD I)) (gksIdeal I) B ≤
      max (KeyedGame.advantage (gks I (cfgResalt I)) (gksIdeal I) (advI false B))
        (KeyedGame.advantage (gks I (cfgResalt I)) (gksIdeal I) (advI true B)) := by
  unfold KeyedGame.advantage
  rw [accept_ideal_advI, accept_ideal_advI]
  exact absDiff_le_max (accept_resalt_le I B) (accept_le_resalt I B)

end Resalt

/-- The terms of the second phase at an adversary: the hops of the second chain. -/
noncomputable def tailBound (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (secondHops I).length,
    hopTerm I (seqOf I.G (secondHops I) (cfgResalt I)) (namesOf I.G (secondHops I)) i B

/-- **The modular bound**: the hops of the first chain at the adversary, and the maximum over
`advI i` of the terms of the second phase. -/
noncomputable def ksBound (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range (firstHops I).length,
    hopTerm I (seqOf I.G (firstHops I) (cfgReal I)) (namesOf I.G (firstHops I)) i B) +
    max (tailBound I (advI false B)) (tailBound I (advI true B))

/-- **The second phase**: from `Gcore^Resalt` to the ideal game. -/
theorem tail_le (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks I (cfgResalt I)) (gksIdeal I) B ≤ tailBound I B := by
  have h1 : KeyedGame.advantage (gks I (cfgResalt I)) (gksIdeal I) B ≤
      KeyedGame.advantage (gks I (cfgResalt I)) (gks I (cfgIdeal I)) B +
        KeyedGame.advantage (gks I (cfgIdeal I)) (gksIdeal I) B :=
    absDiff_triangle _ _ _
  have h2 := chain_le I (seqOf I.G (secondHops I) (cfgResalt I)) (namesOf I.G (secondHops I))
    (secondHops I).length B
  have h3 : KeyedGame.advantage (gks I (cfgIdeal I)) (gksIdeal I) B = 0 := by
    simp only [KeyedGame.advantage, sim_accept_eq, absDiff_self]
  rw [h3, add_zero] at h1
  exact h1.trans h2

/-- **The modular bound of a key schedule** (BDEFKK Theorem C.1 for a graph, at one level).
For every adversary `B`, the advantage between the real game and the ideal game with the
simulator `ksSim` is at most `ksBound I B`. -/
theorem ks_modular_gen (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks I (cfgReal I)) (gksIdeal I) B ≤ ksBound I B := by
  have h1 : KeyedGame.advantage (gks I (cfgReal I)) (gksIdeal I) B ≤
      KeyedGame.advantage (gks I (cfgReal I)) (gks I (cfgD I)) B +
        KeyedGame.advantage (gks I (cfgD I)) (gksIdeal I) B :=
    absDiff_triangle _ _ _
  have h2 := chain_le I (seqOf I.G (firstHops I) (cfgReal I)) (namesOf I.G (firstHops I))
    (firstHops I).length B
  have h3 := resalt_le I B
  exact h1.trans (add_le_add h2 (h3.trans (max_le_max (tail_le I _) (tail_le I _))))

end CatCrypt.Crypto.KeySchedule

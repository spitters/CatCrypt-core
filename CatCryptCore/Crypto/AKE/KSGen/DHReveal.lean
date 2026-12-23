/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.SourceCorrupt
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIK

/-!
# The salted oracle Diffie–Hellman source with adaptive reveal of exponents

The source `sodhSourceI G xhs u C` of `SourceCorrupt.lean` has a **static** set `C` of stolen
exponents. Static-DH authentication (Noise IK, WireGuard, EDHOC method 3; design note §4.5) needs
the corruption of a party's static exponent at any time. `sodhSourceA G xhs u` keeps the set of
revealed indices in its state: its own query `inr i` answers the exponent `i` and adds `i` to the
set, and the honesty of an extract is decided **at the time of the extract** by the set of that
moment (`honIdxI` of the current set). An extract is the step of `sodhStepI` at the current set.

## Main definitions

* `SodhStA`, `toI` — the state (exponents, revealed set, log, table) and its static part.
* `sodhStepA`, `sodhDhStepA`, `sodhSourceA` — one query of the game and of its DH package, and the
  source.
* `sodhRepsA` — its values of dishonest representatives.
* `RevealFree` — an adversary of the source that asks no reveal query.
* `ikInstA` — the key-schedule instance of Noise IK over the source with adaptive reveal.

## Main results

* `sodhStepA_extract`, `sodhStepA_flag` — an extract is the static step at the current revealed
  set and keeps the exponents and the set; its honesty flag is the honesty of the handle at the
  set of the moment of the extract.
* `sodhStepA_revealed_mono` — the revealed set only grows.
* `sodhSourceA_factors` — the ideal game is its DH package under `idealExtL` (the hop of the
  key-schedule hub from the real source to its DH package).
* `sodhA_rinv`, `sodhA_dinv` — the real game and the DH package log each dishonest handle with its
  value.
* `run_sodhA_static`, `accept_sodhA_static` — **against an adversary that asks no reveal, the
  source is the source of `SourceCorrupt.lean` with no stolen exponent**: every bound of that source
  holds for such an adversary.
* `lateB`, `lateB_real`, `lateB_ideal` — **no bound of the source with adaptive reveal holds
  without a restriction on reveals**: the adversary that reveals the exponent of an honest extract
  after the extract recomputes its value; it accepts with probability `1` in the real game and with
  probability at most `ε` in the ideal game when every mass of `u` is at most `ε`, whatever the
  group and `xhs` (no computational assumption is involved).
* `sodhStepR`, `coupleStep_sodhA_R`, `sodhA_le_R_late` — **the corrected form**: the source that
  refuses the reveal of an index used by an honest extract agrees with the source with adaptive
  reveal until such a late reveal; the gap of every adversary is at most the probability of a late
  reveal against the refusing source.
* `ikA_run_split_early` — early sampling for Noise IK over the source with adaptive reveal.

The bound against gap-DH or strong DH therefore holds only up to the probability of a late reveal
(`sodhA_le_R_late`); for adversaries that reveal nothing it is the bound of the static source
(`accept_sodhA_static`).
The reduction of the static source to strong DH needs `xhs` as a random oracle and is not in the
tree.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH SodhStI honIdxI peerSh sortI sodhStepI sodhSourceI
  sodhPI sodhPI_fun sodhPI_append HsSource idealExtL dhRep RepInv RepLog logVal logVal_inj
  repLog_dhRep logVal_dhRep SrcReps)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.GameLang CatCrypt.GameLang.Lib

section Source

variable {W Sec : Type} [DecidableEq W] [DecidableEq Sec]
variable {Sc : Type} [Field Sc] [Fintype Sc]

/-- The state of the game with adaptive reveal: the generated exponents, the set of revealed
indices, the log of dishonest handles with their values, and the sampled secrets. -/
abbrev SodhStA (Sc W Sec : Type) : Type :=
  List Sc × (ℕ → Bool) × List (IH W × W) × (IH W × Sec → Option Sec)

/-- The static part of a state: the state of the game with stolen exponents. -/
def toI (σ : SodhStA Sc W Sec) : SodhStI Sc W Sec := (σ.1, σ.2.2)

/-- The state with the static part `τ` and the revealed set `R`. -/
def ofI (R : ℕ → Bool) (τ : SodhStI Sc W Sec) : SodhStA Sc W Sec := (τ.1, R, τ.2)

@[simp] theorem ofI_toI (σ : SodhStA Sc W Sec) : ofI σ.2.1 (toI σ) = σ := rfl
@[simp] theorem toI_ofI (R : ℕ → Bool) (τ : SodhStI Sc W Sec) : toI (ofI R τ) = τ := rfl

/-- **One query of the salted oracle Diffie–Hellman game with adaptive reveal.** `DHGEN` draws an
exponent; the reveal `inr i` answers the exponent `i` and adds `i` to the revealed set; an extract
is the step of the game with stolen exponents at the current revealed set. -/
noncomputable def sodhStepA (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhStA Sc W Sec) :
    (Unit ⊕ ℕ) ⊕ IH W × Sec →
      PMF (((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) × SodhStA Sc W Sec)
  | .inl (.inl _) =>
    (PMF.uniformFintype Sc).map fun x => (.inl (.inl (G.pub x)), (σ.1 ++ [x], σ.2))
  | .inl (.inr i) =>
    PMF.pure (.inl (.inr σ.1[i]?), (σ.1, Function.update σ.2.1 i true, σ.2.2))
  | .inr x => (sodhStepI G xhs u σ.2.1 b (toI σ) (.inr x)).map fun y => (y.1, ofI σ.2.1 y.2)

/-- The state of the DH package: the generated exponents, the revealed set and the log. -/
abbrev DhStA (Sc W : Type) : Type := List Sc × (ℕ → Bool) × List (IH W × W)

/-- **One query of the DH package with adaptive reveal.** -/
noncomputable def sodhDhStepA (G : DHGroup Sc W) (σ : DhStA Sc W) :
    (Unit ⊕ ℕ) ⊕ IH W → PMF (((W ⊕ Option Sc) ⊕ Option (IH W × Option W)) × DhStA Sc W)
  | .inl (.inl _) =>
    (PMF.uniformFintype Sc).map fun x => (.inl (.inl (G.pub x)), (σ.1 ++ [x], σ.2))
  | .inl (.inr i) =>
    PMF.pure (.inl (.inr σ.1[i]?), (σ.1, Function.update σ.2.1 i true, σ.2.2))
  | .inr s =>
    match σ.1[s.1]?, peerSh G σ.1 s with
    | some e, some Y =>
      match honIdxI σ.2.1 s with
      | some j => PMF.pure (.inr (some (sortI s j, none)), σ)
      | none =>
        let r := dhRep σ.2.2 s (G.exp Y e)
        PMF.pure (.inr (some (r.1, some (G.exp Y e))), (σ.1, σ.2.1, r.2))
    | _, _ => PMF.pure (.inr none, σ)

/-- **The source with adaptive reveal.** -/
noncomputable def sodhSourceA [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) : HsSource (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W Sec where
  game b :=
    { Key := Unit
      State := SodhStA Sc W Sec
      keyDist := PMF.pure ()
      oracle := fun _ σ q => sodhStepA G xhs u b σ q
      init := ([], fun _ => false, [], fun _ => none) }
  dh :=
    { Key := Unit
      State := DhStA Sc W
      keyDist := PMF.pure ()
      oracle := fun _ σ q => sodhDhStepA G σ q
      init := ([], fun _ => false, []) }

/-- **An extract is the static step at the current revealed set**, and keeps the revealed set. -/
theorem sodhStepA_extract (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhStA Sc W Sec) (x : IH W × Sec) :
    sodhStepA G xhs u b σ (.inr x) =
      (sodhStepI G xhs u σ.2.1 b (toI σ) (.inr x)).map fun y => (y.1, ofI σ.2.1 y.2) := rfl

/-- **The honesty flag of an extract is decided at the time of the extract**: an extract keeps
the exponents and the revealed set, its flag is the honesty of the handle at the revealed set of
the moment, and an honest answer is at the sorted handle. -/
theorem sodhStepA_flag (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhStA Sc W Sec) (x : IH W × Sec) :
    ∀ y ∈ (sodhStepA G xhs u b σ (.inr x)).support, y.2.1 = σ.1 ∧ y.2.2.1 = σ.2.1 ∧
      ∀ (r : IH W) (v : Sec) (fl : Bool), y.1 = .inr (some (r, v, fl)) →
        fl = (honIdxI σ.2.1 x.1).isSome ∧ ∀ j : ℕ, honIdxI σ.2.1 x.1 = some j → r = sortI x.1 j := by
  intro y hy
  rw [sodhStepA_extract, PMF.mem_support_map_iff] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨h1, h2⟩ :=
    CatCrypt.Crypto.TLS.KeySchedule.sodhStepI_flag G xhs u σ.2.1 b (toI σ) x z hz
  exact ⟨h1, rfl, h2⟩

/-- **The revealed set only grows**, and only a reveal adds to it. -/
theorem sodhStepA_revealed_mono (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (b : Bool) (σ : SodhStA Sc W Sec) (q : (Unit ⊕ ℕ) ⊕ IH W × Sec) :
    ∀ y ∈ (sodhStepA G xhs u b σ q).support, ∀ i, σ.2.1 i = true → y.2.2.1 i = true := by
  intro y hy i hi
  rcases q with (_ | k) | x
  · simp only [sodhStepA, PMF.support_map, Set.mem_image] at hy
    obtain ⟨e, -, rfl⟩ := hy
    exact hi
  · simp only [sodhStepA, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    by_cases hik : i = k
    · subst hik; simp
    · simp [Function.update_of_ne hik, hi]
  · rw [(sodhStepA_flag G xhs u b σ x y hy).2.1]
    exact hi

/-- The state map from the ideal game to its DH package under `idealExtL`. -/
def sodhFA (σ : SodhStA Sc W Sec) :
    (IH W × Sec → Option Sec) × DhStA Sc W :=
  (σ.2.2.2, (σ.1, σ.2.1, σ.2.2.1))

/-- **The ideal game is its DH package under `idealExtL`.** -/
theorem sodhSourceA_factors [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) : (sodhSourceA G xhs u).Factors u xhs := by
  intro B
  have hO : ∀ (σ : SodhStA Sc W Sec) q,
      (sodhStepA G xhs u true σ q).map (Prod.map id sodhFA) =
        OracleAdv.simOracle (idealExtL u xhs).impl
          ((sodhSourceA G xhs u).dh.oracle ()) (sodhFA σ) q := by
    intro σ q
    obtain ⟨xs, R, L, t⟩ := σ
    rcases q with (_ | i) | ⟨⟨i, p⟩, salt⟩
    · simp [sodhStepA, sodhDhStepA, sodhFA, OracleAdv.simOracle, OProt.impl, idealExtL,
        sodhSourceA, OracleAdv.bind, PMF.map]
    · simp [sodhStepA, sodhDhStepA, sodhFA, OracleAdv.simOracle, OProt.impl, idealExtL,
        sodhSourceA, OracleAdv.bind, PMF.map]
    · simp only [sodhStepA, sodhStepI, toI, ofI, sodhDhStepA, sodhFA, OracleAdv.simOracle,
        OProt.impl, idealExtL, sodhSourceA, OracleAdv.bind, OracleAdv.run_query]
      rcases h1 : xs[i]? with _ | e
      · simp [sodhFA, PMF.map]
      · rcases h4 : peerSh G xs (i, p) with _ | Y
        · simp [sodhFA, PMF.map]
        · rcases h2 : honIdxI R (i, p) with _ | j
          · simp [sodhFA, PMF.map]
          · rcases h3 : t (sortI (i, p) j, salt) with _ | v
            · simp [h3, sodhFA, PMF.map, OracleAdv.bind, PMF.bind_bind]
            · simp [h3, sodhFA, PMF.map]
  have hrun := OracleAdv.run_map_state_of_inv (fun σ q => sodhStepA G xhs u true σ q)
    (((sodhSourceA G xhs u).dh.over (idealExtL u xhs)).oracle ()) sodhFA (fun _ => True)
    (by simp) (fun σ q _ => hO σ q) B ([], fun _ => false, [], fun _ => none) trivial
  have h2 := congrArg (fun p => (PMF.map Prod.fst p) true) hrun
  simp only [PMF.map_comp] at h2
  unfold KeyedGame.accept
  simp only [sodhSourceA, KeyedGame.over, PMF.pure_bind]
  exact h2

/-- The real game logs each dishonest handle with its value, the values distinct, and answers
`xhs` of the salt and the value of the representative. -/
theorem sodhA_rinv (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    RepInv (([], fun _ => false, [], fun _ => none) : SodhStA Sc W Sec)
      (fun σ q => sodhStepA G xhs u false σ q) (fun σ r => logVal σ.2.2.1 r)
      fun q a σ' => ∀ s salt r v, q = .inr (s, salt) → a = .inr (some (r, v, false)) →
        ∃ Z : W, logVal σ'.2.2.1 r = some Z ∧ v = xhs salt Z := by
  refine ⟨fun σ => RepLog (sodhPI G σ.1) σ.2.2.1, by simp [RepLog],
    fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro σ q hσ x hx
  rcases q with (_ | i) | ⟨⟨i, p⟩, salt⟩
  · simp only [sodhStepA, PMF.support_map, Set.mem_image] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact ⟨hσ.mono (sodhPI_append G _ e), fun _ _ h => h, by simp⟩
  · simp only [sodhStepA, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hσ, fun _ _ h => h, by simp⟩
  · simp only [sodhStepA, sodhStepI, toI, ofI, PMF.support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    split at hy
    · rename_i e Y he hY
      split at hy
      · simp only [Bool.false_eq_true, ite_false, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        have hP : sodhPI G σ.1 (i, p) (G.exp Y e) := by
          refine ⟨e, Y, he, ?_, rfl⟩
          rcases p with j | Y'
          · simpa [peerSh] using hY
          · by_cases hc : σ.1.any (fun y => decide (G.pub y = Y')) = true <;>
              simp_all [peerSh]
        obtain ⟨h1, h2⟩ := repLog_dhRep (sodhPI_fun G σ.1) hσ hP
        refine ⟨h1, fun r Z h => logVal_dhRep h, ?_⟩
        intro s salt' r v hq ha
        simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at hq ha
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨rfl, rfl, -⟩ := ha
        exact ⟨_, h2, rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hσ, fun _ _ h => h, by simp⟩

/-- The DH package logs each dishonest handle with its value, the values distinct, and answers
the value of the representative. -/
theorem sodhA_dinv [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    RepInv (sodhSourceA G xhs u).dh.init ((sodhSourceA G xhs u).dh.oracle ())
      (fun (σ : DhStA Sc W) r => logVal σ.2.2 r)
      fun _ a σ' => ∀ r Z, a = .inr (some (r, some Z)) → logVal σ'.2.2 r = some Z := by
  refine ⟨fun (σ : DhStA Sc W) => RepLog (sodhPI G σ.1) σ.2.2,
    by simp [RepLog, sodhSourceA], fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro (σ : DhStA Sc W) q hσ
    (x : ((W ⊕ Option Sc) ⊕ Option (IH W × Option W)) × DhStA Sc W) hx
  rcases q with (_ | i) | ⟨i, p⟩ <;> dsimp only [sodhSourceA, sodhDhStepA] at hx
  · simp only [PMF.support_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact ⟨hσ.mono (sodhPI_append G _ e), fun _ _ h => h, by simp⟩
  · simp only [PMF.support_pure] at hx
    subst hx
    exact ⟨hσ, fun _ _ h => h, by simp⟩
  · split at hx
    · rename_i e Y he hY
      split at hx
      · simp only [PMF.support_pure] at hx
        subst hx
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure] at hx
        subst hx
        have hP : sodhPI G σ.1 (i, p) (G.exp Y e) := by
          refine ⟨e, Y, he, ?_, rfl⟩
          rcases p with j | Y'
          · simpa [peerSh] using hY
          · by_cases hc : σ.1.any (fun y => decide (G.pub y = Y')) = true <;>
              simp_all [peerSh]
        obtain ⟨h1, h2⟩ := repLog_dhRep (sodhPI_fun G σ.1) hσ hP
        refine ⟨h1, fun r Z h => logVal_dhRep h, ?_⟩
        intro r Z ha
        simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact h2
    · simp only [PMF.support_pure] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩

/-- The values of the dishonest representatives of the source with adaptive reveal. -/
noncomputable def sodhRepsA [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) : SrcReps (sodhSourceA G xhs u) xhs where
  rval := fun (σ : SodhStA Sc W Sec) r => logVal σ.2.2.1 r
  dval := fun (σ : DhStA Sc W) r => logVal σ.2.2 r
  rinv := fun _ => sodhA_rinv G xhs u
  dinv := fun _ => sodhA_dinv G xhs u

/-! ## Adversaries that reveal nothing -/

/-- The queries of the source that reveal an exponent. -/
def isReveal : (Unit ⊕ ℕ) ⊕ IH W × Sec → Bool
  | .inl (.inr _) => true
  | _ => false

/-- **An adversary of the source that asks no reveal.** -/
def RevealFree {β : Type} :
    OracleAdv ((Unit ⊕ ℕ) ⊕ IH W × Sec) ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) β →
      Prop :=
  OracleAdv.AllQ (fun q => isReveal (W := W) (Sec := Sec) q = false)

/-- **Away from reveals the step is the static step at the current set.** -/
theorem sodhStepA_static (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhStA Sc W Sec) (q : (Unit ⊕ ℕ) ⊕ IH W × Sec) (hq : isReveal q = false) :
    sodhStepA G xhs u b σ q =
      (sodhStepI G xhs u σ.2.1 b (toI σ) q).map fun y => (y.1, ofI σ.2.1 y.2) := by
  rcases q with (_ | i) | x
  · simp only [sodhStepA, sodhStepI, PMF.map_comp]
    rfl
  · simp [isReveal] at hq
  · rfl

/-- **Against an adversary that asks no reveal, the run of the source is the run of the source
with the stolen set `R`**, for the revealed set `R` of the start, through the state maps. -/
theorem run_sodhA_static (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    {β : Type}
    (B : OracleAdv ((Unit ⊕ ℕ) ⊕ IH W × Sec) ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) β)
    (hB : RevealFree B) (R : ℕ → Bool) (τ : SodhStI Sc W Sec) :
    OracleAdv.run (fun σ q => sodhStepA G xhs u b σ q) B (ofI R τ) =
      (OracleAdv.run (fun σ q => sodhStepI G xhs u R b σ q) B τ).map
        fun y => (y.1, ofI R y.2) := by
  induction B generalizing τ with
  | ret a => simp [OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun c => ih c (hB c) τ)
  | query q k ih =>
    simp only [OracleAdv.run_query, PMF.map_bind]
    rw [sodhStepA_static G xhs u b _ q hB.1, PMF.bind_map]
    exact congrArg _ (funext fun y => ih y.1 (hB.2 y.1) y.2)

/-- **The acceptance of a reveal-free adversary is that of the source with no stolen exponent**,
in the real and the ideal game; so every bound of `sodhSourceI G xhs u (fun _ => false)` holds for
the source with adaptive reveal at a reveal-free adversary. -/
theorem accept_sodhA_static [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (b : Bool)
    (B : OracleAdv ((Unit ⊕ ℕ) ⊕ IH W × Sec) ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) Bool)
    (hB : RevealFree B) :
    ((sodhSourceA G xhs u).game b).accept B =
      ((sodhSourceI G xhs u (fun _ => false)).game b).accept B := by
  unfold KeyedGame.accept
  simp only [sodhSourceA, sodhSourceI, PMF.pure_bind]
  have h := run_sodhA_static G xhs u b B hB (fun _ => false) ([], [], fun _ => none)
  have h2 := congrArg (fun p => (PMF.map Prod.fst p) true) h
  simp only [PMF.map_comp] at h2
  exact h2

/-! ## A late reveal distinguishes the real and the ideal game -/

/-- The mass of a bind at a point is at most a bound of the masses of the continuations on the
support. -/
theorem bind_apply_le {α β : Type} (p : PMF α) (f : α → PMF β) (b : β) (ε : ENNReal)
    (h : ∀ x ∈ p.support, f x b ≤ ε) : (p.bind f) b ≤ ε := by
  rw [PMF.bind_apply]
  calc ∑' x, p x * f x b ≤ ∑' x, p x * ε := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hx : p x = 0
        · simp [hx]
        · exact mul_le_mul' le_rfl (h x ((PMF.mem_support_iff _ _).2 hx))
    _ = ε := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **The adversary of the late reveal**: two exponents, an honest extract at the handle of the
first with the share of the second under `salt`, then the reveal of the first exponent; it
accepts when the answer of the extract is `xhs` of the salt and the value it computes from the
revealed exponent and the second share. -/
def lateB (G : DHGroup Sc W) (xhs : Sec → W → Sec) (salt : Sec) :
    OracleAdv ((Unit ⊕ ℕ) ⊕ IH W × Sec) ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) Bool :=
  .query (.inl (.inl ())) fun _ =>
  .query (.inl (.inl ())) fun a1 =>
  .query (.inr ((0, .inl 1), salt)) fun a2 =>
  .query (.inl (.inr 0)) fun a3 =>
  .ret (match a1, a2, a3 with
    | .inl (.inl Y), .inr (some (_, v, _)), .inl (.inr (some x0)) =>
      decide (v = xhs salt (G.exp Y x0))
    | _, _, _ => false)

/-- The answer of `lateB` at the four answers of the game, as a function. -/
def lateOut (G : DHGroup Sc W) (xhs : Sec → W → Sec) (salt : Sec)
    (a1 a2 a3 : (W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) : Bool :=
  match a1, a2, a3 with
  | .inl (.inl Y), .inr (some (_, v, _)), .inl (.inr (some x0)) =>
    decide (v = xhs salt (G.exp Y x0))
  | _, _, _ => false

/-- The run of `lateB` against the source: two draws of exponents, the extract, the reveal. -/
theorem run_lateB (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool) (salt : Sec)
    (σ : SodhStA Sc W Sec) :
    (OracleAdv.run (fun σ q => sodhStepA G xhs u b σ q) (lateB G xhs salt) σ).map Prod.fst =
      (sodhStepA G xhs u b σ (.inl (.inl ()))).bind fun y0 =>
        (sodhStepA G xhs u b y0.2 (.inl (.inl ()))).bind fun y1 =>
          (sodhStepA G xhs u b y1.2 (.inr ((0, .inl 1), salt))).bind fun y2 =>
            (sodhStepA G xhs u b y2.2 (.inl (.inr 0))).map fun y3 =>
              lateOut G xhs salt y1.1 y2.1 y3.1 := by
  simp only [lateB, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  rfl

/-- **In the real game the late reveal always accepts.** -/
theorem lateB_real [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (salt : Sec) : ((sodhSourceA G xhs u).game false).accept (lateB G xhs salt) = 1 := by
  unfold KeyedGame.accept
  simp only [sodhSourceA, PMF.pure_bind]
  rw [run_lateB]
  rw [PMF.apply_eq_one_iff]
  have h1 : ∀ z ∈ ((sodhStepA G xhs u false ([], fun _ => false, [], fun _ => none)
      (.inl (.inl ()))).bind fun y0 =>
        (sodhStepA G xhs u false y0.2 (.inl (.inl ()))).bind fun y1 =>
          (sodhStepA G xhs u false y1.2 (.inr ((0, .inl 1), salt))).bind fun y2 =>
            (sodhStepA G xhs u false y2.2 (.inl (.inr 0))).map fun y3 =>
              lateOut G xhs salt y1.1 y2.1 y3.1).support, z = true := by
    intro z hz
    simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hz
    obtain ⟨y0, hy0, y1, hy1, y2, hy2, y3, hy3, rfl⟩ := hz
    simp only [sodhStepA, PMF.support_map, Set.mem_image] at hy0 hy1
    obtain ⟨x0, -, rfl⟩ := hy0
    obtain ⟨x1, -, rfl⟩ := hy1
    simp only [sodhStepA, sodhStepI, toI, ofI, PMF.support_map, Set.mem_image] at hy2
    obtain ⟨w2, hw2, rfl⟩ := hy2
    simp [peerSh, honIdxI, sortI] at hw2
    subst hw2
    simp only [sodhStepA, PMF.support_pure, Set.mem_singleton_iff] at hy3
    subst hy3
    simp [lateOut]
  refine Set.Subset.antisymm (fun z hz => h1 z hz) ?_
  rintro z rfl
  obtain ⟨z', hz'⟩ := PMF.support_nonempty
    ((sodhStepA G xhs u false ([], fun _ => false, [], fun _ => none)
      (.inl (.inl ()))).bind fun y0 =>
        (sodhStepA G xhs u false y0.2 (.inl (.inl ()))).bind fun y1 =>
          (sodhStepA G xhs u false y1.2 (.inr ((0, .inl 1), salt))).bind fun y2 =>
            (sodhStepA G xhs u false y2.2 (.inl (.inr 0))).map fun y3 =>
              lateOut G xhs salt y1.1 y2.1 y3.1)
  have := h1 z' hz'
  subst this
  exact hz'

/-- **In the ideal game the late reveal accepts with probability at most the largest mass of
`u`**: the answer of the honest extract is a draw of `u`, independent of the value. -/
theorem lateB_ideal [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (salt : Sec) (ε : ENNReal) (hu : ∀ c, u c ≤ ε) :
    ((sodhSourceA G xhs u).game true).accept (lateB G xhs salt) ≤ ε := by
  unfold KeyedGame.accept
  simp only [sodhSourceA, PMF.pure_bind]
  rw [run_lateB]
  refine bind_apply_le _ _ _ _ fun y0 hy0 => ?_
  simp only [sodhStepA, PMF.support_map, Set.mem_image] at hy0
  obtain ⟨x0, -, rfl⟩ := hy0
  refine bind_apply_le _ _ _ _ fun y1 hy1 => ?_
  simp only [sodhStepA, PMF.support_map, Set.mem_image] at hy1
  obtain ⟨x1, -, rfl⟩ := hy1
  simp only [sodhStepA, sodhStepI, toI, ofI, List.nil_append, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, peerSh, honIdxI, sortI, Option.map_some,
    Bool.or_false, Bool.false_eq_true, ite_false, ite_true, zero_le, PMF.map_comp,
    PMF.bind_map, Function.comp_def, PMF.pure_map, lateOut]
  rw [PMF.bind_apply]
  calc ∑' x, u x * (PMF.pure (decide (x = xhs salt (G.exp (G.pub x1) x0)))) true
      = ∑' x, if x = xhs salt (G.exp (G.pub x1) x0) then u (xhs salt (G.exp (G.pub x1) x0))
          else 0 := by
        congr 1
        funext x
        by_cases hx : x = xhs salt (G.exp (G.pub x1) x0)
        · subst hx; simp [PMF.pure_apply]
        · simp [hx, PMF.pure_apply]
    _ = u (xhs salt (G.exp (G.pub x1) x0)) := tsum_ite_eq _ _
    _ ≤ ε := hu _

/-! ## The corrected form: the source that refuses a late reveal -/

/-- The indices of an honest handle: its own index and the index of its peer. -/
def markH (U : ℕ → Bool) (h : IH W) : ℕ → Bool :=
  fun k => U k || decide (k = h.1) || decide (h.2 = .inl k)

/-- **One query of the source that refuses a late reveal**: the state of `sodhStepA` with the set
`U` of indices used by an honest extract; the reveal of a used index is refused (no exponent, no
change); an honest extract marks its two indices; every other query is that of `sodhStepA`. -/
noncomputable def sodhStepR (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (s : SodhStA Sc W Sec × (ℕ → Bool)) :
    (Unit ⊕ ℕ) ⊕ IH W × Sec →
      PMF (((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) × (SodhStA Sc W Sec × (ℕ → Bool)))
  | .inl (.inl q) => (sodhStepA G xhs u b s.1 (.inl (.inl q))).map fun y => (y.1, (y.2, s.2))
  | .inl (.inr i) =>
    if s.2 i then PMF.pure (.inl (.inr none), s)
    else (sodhStepA G xhs u b s.1 (.inl (.inr i))).map fun y => (y.1, (y.2, s.2))
  | .inr x => (sodhStepA G xhs u b s.1 (.inr x)).map fun y =>
      (y.1, (y.2, match y.1 with
        | .inr (some (_, _, true)) => markH s.2 x.1
        | _ => s.2))

/-- A late reveal: the reveal of an index that an honest extract has used. -/
def isLate (s : SodhStA Sc W Sec × (ℕ → Bool)) : (Unit ⊕ ℕ) ⊕ IH W × Sec → Bool
  | .inl (.inr i) => s.2 i
  | _ => false

/-- The transition of a late reveal, as the bad event of the flagged source. -/
def LateBad (s : SodhStA Sc W Sec × (ℕ → Bool)) (q : (Unit ⊕ ℕ) ⊕ IH W × Sec)
    (_ : ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) × (SodhStA Sc W Sec × (ℕ → Bool))) :
    Prop :=
  isLate s q = true

instance (s : SodhStA Sc W Sec × (ℕ → Bool)) (q : (Unit ⊕ ℕ) ⊕ IH W × Sec)
    (x : ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) × (SodhStA Sc W Sec × (ℕ → Bool))) :
    Decidable (LateBad s q x) :=
  inferInstanceAs (Decidable (_ = true))

/-- Away from a late reveal the refusing source is the source with adaptive reveal, with the used
indices carried along. -/
theorem sodhStepR_of_not_late (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (s : SodhStA Sc W Sec × (ℕ → Bool)) (q : (Unit ⊕ ℕ) ⊕ IH W × Sec) (hq : isLate s q = false) :
    ∃ f : ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) × SodhStA Sc W Sec → (ℕ → Bool),
      sodhStepR G xhs u b s q = (sodhStepA G xhs u b s.1 q).map fun y => (y.1, (y.2, f y)) := by
  rcases q with (q | i) | x
  · exact ⟨fun _ => s.2, rfl⟩
  · have hi : s.2 i = false := hq
    exact ⟨fun _ => s.2, by simp [sodhStepR, hi]⟩
  · exact ⟨_, rfl⟩

/-- **The source with adaptive reveal and the source that refuses a late reveal agree until a late
reveal**: the per-step coupling of `sodhStepA` with `sodhStepR` flagged by `LateBad`, for the
relation "the state of the first is the source state of the second". -/
theorem coupleStep_sodhA_R (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool) :
    CoupleStepG (fun (s₁ : SodhStA Sc W Sec) (s₂ : SodhStA Sc W Sec × (ℕ → Bool)) => s₁ = s₂.1)
      (fun σ q => sodhStepA G xhs u b σ q) (fun s q => sodhStepR G xhs u b s q) LateBad := by
  intro s₁ s₂ q hR
  subst hR
  by_cases hl : isLate s₂ q = true
  · refine couples_of_forall_snd _ _ _ fun y hy x => Or.inl ?_
    simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, -, rfl⟩ := hy
    simp [LateBad, hl]
  · have hl' : isLate s₂ q = false := by simpa using hl
    obtain ⟨f, hf⟩ := sodhStepR_of_not_late G xhs u b s₂ q hl'
    unfold OracleAdv.flagWhen
    dsimp only
    rw [hf, PMF.map_comp]
    refine couples_map_right (CatCrypt.XDijkstra.Couples_same _) _ _ fun x y hxy => Or.inr ?_
    subst hxy
    simp [LateBad, hl']

/-- **The corrected form of the bound**: for every adversary `B` of the source and every bound `ε`
of the probability of a late reveal against the refusing source, the output probabilities of `B`
against the source with adaptive reveal and against the refusing source differ by at most `ε`, in
the real and the ideal game alike. A bound of the refusing source (whose real and ideal games
differ only at honest extracts whose indices are never revealed afterwards) therefore bounds the
source with adaptive reveal up to the probability of a late reveal; `lateB_real`, `lateB_ideal`
show that this term cannot be dropped. -/
theorem sodhA_le_R_late (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    {α : Type}
    (B : OracleAdv ((Unit ⊕ ℕ) ⊕ IH W × Sec) ((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) α)
    (σ : SodhStA Sc W Sec) (U : ℕ → Bool) (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen LateBad (fun s q => sodhStepR G xhs u b s q)) B
      ((σ, U), false)).toOuterMeasure {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (fun σ q => sodhStepA G xhs u b σ q) B σ).toOuterMeasure
        {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen LateBad (fun s q => sodhStepR G xhs u b s q)) B
        ((σ, U), false)).toOuterMeasure {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_coupleStep _ _ _ LateBad (coupleStep_sodhA_R G xhs u b) B σ (σ, U) rfl Ev ε hflag

end Source

/-! ## Noise IK over the source with adaptive reveal -/

section NoiseIKA

variable {Sc W A Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Sec]

/-- **The key-schedule instance of Noise IK over the source with adaptive reveal**: the static
exponents of the parties are exponents of the source, revealed by the corruption of their party;
the honesty of each of the four extracts (es, ss, ee, se) is decided when it is computed. -/
noncomputable def ikInstA (G : DHGroup Sc W) (u : PMF Sec) (F : IKFun W A Hs Sec)
    (chk : IKName → GH IKName (IH W) A → A → Bool) :
    KDInst IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec :=
  ikSpec.toInst u (ikF F) F.th F.zero F.a0 chk (fun _ => sodhSourceA G F.xdh u)
    [.P1, .P2, .P3, .P4, .CK4, .P5]

/-- The graph of the instance is the graph of the stage list. -/
theorem ikInstA_G (G : DHGroup Sc W) (u : PMF Sec) (F : IKFun W A Hs Sec)
    (chk : IKName → GH IKName (IH W) A → A → Bool) : (ikInstA G u F chk).G = ikSpec.graph :=
  rfl

variable [DecidableEq A] [DecidableEq Hs]

/-- **Early sampling for Noise IK over the source with adaptive reveal.** -/
theorem ikA_run_split_early (G : DHGroup Sc W) (u : PMF Sec) (F : IKFun W A Hs Sec)
    (chk : IKName → GH IKName (IH W) A → A → Bool) {β : Type}
    (P : OracleAdv (HQ IKName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec)
      (HA IKName (IH W) (W ⊕ Option Sc) A Hs Sec) β)
    (hP : ∀ m ∈ ikSpec.keyNames, UsesOnce (nuL m) false P)
    (s : (gksSplit (ikInstA G u F chk) ikSpec.keyNames).State) :
    OracleAdv.run ((gksSplit (ikInstA G u F chk) ikSpec.keyNames).oracle ()) P s =
      (patchDist u (fun _ => none) ikSpec.keyNames).bind fun p' =>
        OracleAdv.run (ovTop (ikInstA G u F chk) ikSpec.keyNames p') P s :=
  run_split_early_spec ikSpec ikSpec_wf (ikInstA G u F chk) rfl P hP s

end NoiseIKA

end CatCrypt.Crypto.AKE.KSGen

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Source

/-!
# The salted oracle Diffie–Hellman source with stolen exponents

The source `sodhSourceI G xhs u C` is the salted oracle Diffie–Hellman source `sodhSource` with
a static set `C` of stolen exponents (ePrint 2026/3014 §4.1, `stolen(a_eph⟨i⟩)`). A handle `IH W`
is the index of the own exponent and a peer, which is the generated share of an index or a share
from outside. Its own query `inr i` answers the exponent `i` when `C i`; a handle is honest only
when it names a generated share by its index and neither index is in `C`; any other handle is
dishonest and is logged with its value.

## Main definitions

* `IH`, `SodhStI` — the handles and the state of the game.
* `honIdxI` — the peer index of a handle, when the handle is honest.
* `peerSh` — the peer share of a handle.
* `sortI` — the representative of an honest handle.
* `sodhStepI` — one query of the salted oracle Diffie–Hellman game with stolen exponents.
* `sodhSourceI` — the source with stolen exponents.
* `sodhRepsI` — its values of dishonest representatives.

## Main results

* `sodhStepI_flag`, `sodhStepI_some` — the honesty flag of an extract is static, and an extract
  at two generated exponents answers.
* `sodhSourceI_factors` — the ideal game of the source is its DH package under `idealExtL`.
* `sodhI_rinv`, `sodhI_dinv` — the real game and the DH package log each dishonest handle with
  its value.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.GameLang CatCrypt.GameLang.Lib

variable {W Sec : Type} [DecidableEq W] [DecidableEq Sec]
variable {Sc : Type} [Field Sc] [Fintype Sc]

/-- A handle of the source: the index of the own exponent, and the peer, which is the generated
share of an index or a share from outside. -/
abbrev IH (W : Type) : Type := ℕ × (ℕ ⊕ W)

/-- The state of the game: the generated exponents, the log of dishonest handles with their
values, and the sampled secrets at representatives and salts. -/
abbrev SodhStI (Sc W Sec : Type) : Type :=
  List Sc × List (IH W × W) × (IH W × Sec → Option Sec)

/-- **The peer index of an honest handle**: the handle names a generated share by its index,
and neither index is stolen. Honesty is a function of the handle and of `C` alone. -/
def honIdxI (C : ℕ → Bool) (s : IH W) : Option ℕ :=
  match s.2 with
  | .inl j => if C s.1 || C j then none else some j
  | .inr _ => none

/-- The peer share of a handle: the share of the named index, or a share from outside, which is
refused when it equals a generated share (the handle of that share names its index). -/
def peerSh (G : DHGroup Sc W) (l : List Sc) (s : IH W) : Option W :=
  match s.2 with
  | .inl j => l[j]?.map fun y => G.pub y
  | .inr Y => if l.any (fun y => decide (G.pub y = Y)) then none else some Y

/-- The representative of the honest handle `s` with the peer index `j`: the smaller index
first. -/
def sortI (s : IH W) (j : ℕ) : IH W := if s.1 ≤ j then s else (j, .inl s.1)

/-- **One query of the salted oracle Diffie–Hellman game with stolen exponents, handles by
index.** -/
noncomputable def sodhStepI (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (C : ℕ → Bool) (b : Bool) (σ : SodhStI Sc W Sec) :
    (Unit ⊕ ℕ) ⊕ IH W × Sec →
      PMF (((W ⊕ Option Sc) ⊕ Option (IH W × Sec × Bool)) × SodhStI Sc W Sec)
  | .inl (.inl _) =>
    (PMF.uniformFintype Sc).map fun x => (.inl (.inl (G.pub x)), (σ.1 ++ [x], σ.2))
  | .inl (.inr i) => PMF.pure (.inl (.inr (if C i then σ.1[i]? else none)), σ)
  | .inr x =>
    match σ.1[x.1.1]?, peerSh G σ.1 x.1 with
    | some e, some Y =>
      match honIdxI C x.1 with
      | some j =>
        let s := sortI x.1 j
        if b then
          match σ.2.2 (s, x.2) with
          | some v => PMF.pure (.inr (some (s, v, true)), σ)
          | none => u.map fun v =>
              (.inr (some (s, v, true)), (σ.1, σ.2.1, Function.update σ.2.2 (s, x.2) (some v)))
        else PMF.pure (.inr (some (s, xhs x.2 (G.exp Y e), true)), σ)
      | none =>
        let r := dhRep σ.2.1 x.1 (G.exp Y e)
        PMF.pure (.inr (some (r.1, xhs x.2 (G.exp Y e), false)), (σ.1, r.2, σ.2.2))
    | _, _ => PMF.pure (.inr none, σ)

/-- **The source with stolen exponents, handles by index**: the real and the ideal game run
`sodhStepI`; the DH package answers the own query as the games do and the value of a dishonest
handle. -/
noncomputable def sodhSourceI [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) (C : ℕ → Bool) : HsSource (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W Sec where
  game b :=
    { Key := Unit
      State := SodhStI Sc W Sec
      keyDist := PMF.pure ()
      oracle := fun _ σ q => sodhStepI G xhs u C b σ q
      init := ([], [], fun _ => none) }
  dh :=
    { Key := Unit
      State := List Sc × List (IH W × W)
      keyDist := PMF.pure ()
      oracle := fun _ σ q =>
        match q with
        | .inl (.inl _) =>
          (PMF.uniformFintype Sc).map fun x => (.inl (.inl (G.pub x)), (σ.1 ++ [x], σ.2))
        | .inl (.inr i) => PMF.pure (.inl (.inr (if C i then σ.1[i]? else none)), σ)
        | .inr s =>
          match σ.1[s.1]?, peerSh G σ.1 s with
          | some e, some Y =>
            match honIdxI C s with
            | some j => PMF.pure (.inr (some (sortI s j, none)), σ)
            | none =>
              let r := dhRep σ.2 s (G.exp Y e)
              PMF.pure (.inr (some (r.1, some (G.exp Y e))), (σ.1, r.2))
          | _, _ => PMF.pure (.inr none, σ)
      init := ([], []) }

/-- **The source fact that exposes the honesty flag**: an extract keeps the exponents, and its
flag is the honesty of the handle, which is static; the answer of an honest handle is at the
sorted handle. -/
theorem sodhStepI_flag (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (C : ℕ → Bool)
    (b : Bool) (σ : SodhStI Sc W Sec) (x : IH W × Sec) :
    ∀ y ∈ (sodhStepI G xhs u C b σ (.inr x)).support, y.2.1 = σ.1 ∧
      ∀ (r : IH W) (v : Sec) (fl : Bool), y.1 = .inr (some (r, v, fl)) →
        fl = (honIdxI C x.1).isSome ∧ ∀ j : ℕ, honIdxI C x.1 = some j → r = sortI x.1 j := by
  intro y hy
  simp only [sodhStepI] at hy
  rcases he : σ.1[x.1.1]? with _ | e <;> rcases hY : peerSh G σ.1 x.1 with _ | Y <;>
    simp only [he, hY] at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  · rcases hh : honIdxI C x.1 with _ | j <;> simp only [hh] at hy
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; simp
    · cases b
      · simp only [Bool.false_eq_true, ite_false, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy; simp
      · simp only [ite_true] at hy
        rcases h3 : σ.2.2 (sortI x.1 j, x.2) with _ | v <;> simp only [h3] at hy
        · simp only [PMF.support_map, Set.mem_image] at hy
          obtain ⟨v, -, rfl⟩ := hy; simp
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy; simp

/-- An extract at a handle of two generated exponents answers. -/
theorem sodhStepI_some (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (C : ℕ → Bool)
    (b : Bool) (σ : SodhStI Sc W Sec) (i j : ℕ) (salt : Sec) (hi : i < σ.1.length)
    (hj : j < σ.1.length) :
    ∀ y ∈ (sodhStepI G xhs u C b σ (.inr ((i, .inl j), salt))).support,
      ∃ (r : IH W) (v : Sec) (fl : Bool), y.1 = .inr (some (r, v, fl)) := by
  intro y hy
  obtain ⟨e, he⟩ : ∃ e, σ.1[i]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨Y, hY⟩ : ∃ Y, peerSh G σ.1 (i, .inl j) = some Y :=
    ⟨G.pub σ.1[j], by simp [peerSh, List.getElem?_eq_getElem hj]⟩
  simp only [sodhStepI, he, hY] at hy
  rcases hh : honIdxI C (i, .inl j) with _ | k <;> rw [hh] at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  · cases b
    · simp only [Bool.false_eq_true, ite_false, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; simp
    · simp only [ite_true] at hy
      rcases h3 : σ.2.2 (sortI (i, .inl j) k, salt) with _ | v <;> simp only [h3] at hy
      · simp only [PMF.support_map, Set.mem_image] at hy
        obtain ⟨v, -, rfl⟩ := hy; simp
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy; simp

/-- The value of the handle `h` under the generated exponents `xs`: the peer share of the
handle to the exponent of its index. -/
def sodhPI (G : DHGroup Sc W) (xs : List Sc) (h : IH W) (Z : W) : Prop :=
  ∃ (e : Sc) (Y : W), xs[h.1]? = some e ∧
    (match h.2 with | .inl j => xs[j]?.map (fun y => G.pub y) | .inr Y' => some Y') = some Y ∧
    Z = G.exp Y e

omit [Fintype Sc] [DecidableEq W] in
/-- A handle has at most one value under the generated exponents. -/
theorem sodhPI_fun (G : DHGroup Sc W) (xs : List Sc) (h : IH W) (Z Z' : W)
    (h₁ : sodhPI G xs h Z) (h₂ : sodhPI G xs h Z') : Z = Z' := by
  grind [sodhPI]

omit [Fintype Sc] [DecidableEq W] in
/-- A new exponent keeps the values of the handles. -/
theorem sodhPI_append (G : DHGroup Sc W) (xs : List Sc) (x : Sc) (h : IH W) (Z : W)
    (h₁ : sodhPI G xs h Z) : sodhPI G (xs ++ [x]) h Z := by
  rcases h₁ with ⟨e, Y, h1, h2, h3⟩
  refine ⟨e, Y, ?_, ?_, h3⟩
  · grind
  · rcases h with ⟨i, j | Y'⟩
    · grind
    · exact h2

/-- The state map from the ideal game to its DH package under `idealExtL`: the table of sampled
secrets is the state of the layer. -/
def sodhFI (σ : SodhStI Sc W Sec) :
    (IH W × Sec → Option Sec) × (List Sc × List (IH W × W)) :=
  (σ.2.2, (σ.1, σ.2.1))

/-- The ideal game is its DH package under `idealExtL` (the two games have the same lazy table
at the sorted handle and the salt). -/
theorem sodhSourceI_factors [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) (C : ℕ → Bool) : (sodhSourceI G xhs u C).Factors u xhs := by
  intro B
  have hO : ∀ (σ : SodhStI Sc W Sec) q,
      (sodhStepI G xhs u C true σ q).map (Prod.map id sodhFI) =
        OracleAdv.simOracle (idealExtL u xhs).impl
          ((sodhSourceI G xhs u C).dh.oracle ()) (sodhFI σ) q := by
    intro σ q
    obtain ⟨xs, L, t⟩ := σ
    rcases q with (_ | i) | ⟨⟨i, p⟩, salt⟩
    · simp [sodhStepI, sodhFI, OracleAdv.simOracle, OProt.impl, idealExtL, sodhSourceI,
        OracleAdv.bind, PMF.map]
    · simp [sodhStepI, sodhFI, OracleAdv.simOracle, OProt.impl, idealExtL, sodhSourceI,
        OracleAdv.bind, PMF.map]
    · simp only [sodhStepI, sodhFI, OracleAdv.simOracle, OProt.impl, idealExtL, sodhSourceI,
        OracleAdv.bind, OracleAdv.run_query]
      rcases h1 : xs[i]? with _ | e
      · simp [sodhFI, PMF.map]
      · rcases h4 : peerSh G xs (i, p) with _ | Y
        · simp [sodhFI, PMF.map]
        · rcases h2 : honIdxI C (i, p) with _ | j
          · simp [sodhFI, PMF.map]
          · rcases h3 : t (sortI (i, p) j, salt) with _ | v
            · simp [h3, sodhFI, PMF.map, OracleAdv.bind, PMF.bind_bind]
            · simp [h3, sodhFI, PMF.map]
  have hrun := OracleAdv.run_map_state_of_inv (fun σ q => sodhStepI G xhs u C true σ q)
    (((sodhSourceI G xhs u C).dh.over (idealExtL u xhs)).oracle ()) sodhFI (fun _ => True)
    (by simp) (fun σ q _ => hO σ q) B ([], [], fun _ => none) trivial
  have h2 := congrArg (fun p => (PMF.map Prod.fst p) true) hrun
  simp only [PMF.map_comp] at h2
  unfold KeyedGame.accept
  simp only [sodhSourceI, KeyedGame.over, PMF.pure_bind]
  exact h2

/-- The real game logs each dishonest handle with its value, the values distinct, and answers
`xhs` of the salt and the value of the representative. -/
theorem sodhI_rinv (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (C : ℕ → Bool) :
    RepInv (([], [], fun _ => none) : SodhStI Sc W Sec)
      (fun σ q => sodhStepI G xhs u C false σ q) (fun σ r => logVal σ.2.1 r)
      fun q a σ' => ∀ s salt r v, q = .inr (s, salt) → a = .inr (some (r, v, false)) →
        ∃ Z : W, logVal σ'.2.1 r = some Z ∧ v = xhs salt Z := by
  refine ⟨fun σ => RepLog (sodhPI G σ.1) σ.2.1, by simp [RepLog],
    fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro σ q hσ x hx
  rcases q with (_ | i) | ⟨⟨i, p⟩, salt⟩
  · simp only [sodhStepI, PMF.support_map, Set.mem_image] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact ⟨hσ.mono (sodhPI_append G _ e), fun _ _ h => h, by simp⟩
  · simp only [sodhStepI, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hσ, fun _ _ h => h, by simp⟩
  · simp only [sodhStepI] at hx
    split at hx
    · rename_i e Y he hY
      split at hx
      · simp only [Bool.false_eq_true, ite_false, PMF.support_pure,
          Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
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
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩

/-- The DH package logs each dishonest handle with its value, the values distinct, and answers
the value of the representative. -/
theorem sodhI_dinv [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (C : ℕ → Bool) :
    RepInv (sodhSourceI G xhs u C).dh.init ((sodhSourceI G xhs u C).dh.oracle ())
      (fun (σ : List Sc × List (IH W × W)) r => logVal σ.2 r)
      fun _ a σ' => ∀ r Z, a = .inr (some (r, some Z)) → logVal σ'.2 r = some Z := by
  refine ⟨fun (σ : List Sc × List (IH W × W)) => RepLog (sodhPI G σ.1) σ.2,
    by simp [RepLog, sodhSourceI], fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro (σ : List Sc × List (IH W × W)) q hσ
    (x : ((W ⊕ Option Sc) ⊕ Option (IH W × Option W)) × (List Sc × List (IH W × W))) hx
  rcases q with (_ | i) | ⟨i, p⟩ <;> dsimp only [sodhSourceI] at hx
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

/-- The values of the dishonest representatives of the salted oracle Diffie–Hellman source with
stolen exponents: the log of dishonest handles. -/
noncomputable def sodhRepsI [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) (C : ℕ → Bool) : SrcReps (sodhSourceI G xhs u C) xhs where
  rval := fun (σ : SodhStI Sc W Sec) r => logVal σ.2.1 r
  dval := fun (σ : List Sc × List (IH W × W)) r => logVal σ.2 r
  rinv := fun _ => sodhI_rinv G xhs u C
  dinv := fun _ => sodhI_dinv G xhs u C

/-- The handle by index: honest with the exponent `1` stolen, and dishonest exactly when one of
its two exponents is stolen. -/
example : honIdxI (W := ZMod 2) (fun i => i == 1) (2, .inl 3) = some 3 ∧
    honIdxI (W := ZMod 2) (fun i => i == 3) (2, .inl 3) = none ∧
    honIdxI (W := ZMod 2) (fun i => i == 2) (2, .inl 3) = none ∧
    sortI (W := ZMod 2) (3, .inl 2) 2 = (2, .inl 3) := by
  decide

end CatCrypt.Crypto.TLS.KeySchedule

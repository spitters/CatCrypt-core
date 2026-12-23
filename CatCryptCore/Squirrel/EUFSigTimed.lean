/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUFSig
public import CatCryptCore.Squirrel.EUFTimed
import CatCryptCore.Tactics.DeriveTimed

/-!
# Running time of the reduction of the signature rule

The costed forms of the forger `SigCheck.fsim`, of the check adversary
`SqProto.eufSigAdvFrom` and of the EUF-CMA reduction `SqProto.eufSigRedFrom`, derived by
`derive_timed` with their erasure theorems, the costed form of `SqProto.eufSigRed` as the
instance of `eufSigRedFrom.timed` at the initial states with `k[i₀]` hidden, and their time. No
module imports this file.

## Main results

* `SigCheck.fsim.timed`, `SqProto.eufSigAdvFrom.timed`, `SqProto.eufSigRedFrom.timed`,
  `SqProto.eufSigRed.timed` — the costed forms, with the erasure theorems `*.erase_timed`.
* `fsim_timeBound` — the forger of an adversary of time `T` takes `(16 + cv + 4 * W) * T + 1`
  when the verification costs at most `cv` and the signed messages and `T` are at most `W`
  together; the search of the signed messages makes the bound quadratic.
* `eufSigAdvFrom_timeBound` — the check adversary takes the draw of the names, the cost of the
  initial state and, per activation of the environment, the time of its steps, of a step of the
  protocol over the signature oracle and a constant.
* `eufSigRedFrom_timeBound`, `SqProto.eufSigRed.timeBound_timed` — the reduction takes
  `2 + T + (20 + cf + 4 * T) * T + 1` for a check adversary of time `T` and function costs at
  most `cf`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto OracleAdv OracleAdv.Timed

derive_timed SigCheck.fsim

derive_timed SqProto.eufSigAdvFrom

derive_timed SqProto.eufSigRedFrom

/-- Arithmetic of a node of the forger: an overhead `D ≤ K` and the step cost `c` in front of the
time `K * (T - 1 - c) + 1` of the continuation fit in `K * T + 1`. -/
theorem fsim_arith (K T c D : ℕ) (h1 : 1 ≤ T) (hc : c ≤ T - 1) (hD : D ≤ K) (hK : 1 ≤ K) :
    D + c + (K * (T - 1 - c) + 1) ≤ K * T + 1 := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 + c := ⟨T - 1 - c, by omega⟩
  have e : T' + 1 + c - 1 - c = T' := by omega
  have h2 : c ≤ K * c := Nat.le_mul_of_pos_left c hK
  rw [e, Nat.mul_add, Nat.mul_add, Nat.mul_one]
  omega

/-- **Running time of the forger.** From the signed messages `rev`, an adversary of time `T` with
`rev.length + T ≤ W` is simulated by the forger in time at most `(16 + cv + 4 * W) * T + 1`, the
verification costing at most `cv`: a check costs a verification and a search of the signed
messages, at most `W` of them. -/
theorem fsim_timeBound {M Sig α : Type} [DecidableEq M] (ver : M → Sig → Bool)
    (verCost : M → Sig → ℕ) {cv : ℕ} (hcv : ∀ m s, verCost m s ≤ cv) (x₀ : M × Sig) (W : ℕ) :
    ∀ (B : OracleAdv.Timed (RFCheck.Query M Sig) (Option Sig) α) (rev : List M) {T : ℕ},
      rev.length + T ≤ W → B.TimeBound T →
        StepTimeBound (SigCheck.fsim.timed ver verCost x₀ B rev) ((16 + cv + 4 * W) * T + 1) := by
  intro B
  induction B with
  | ret a =>
    intro rev T _ _
    rw [SigCheck.fsim.timed.eq_1]
    dsimp only
    exact ⟨by omega, trivial⟩
  | rand p c k ih =>
    intro rev T hW hT
    rw [SigCheck.fsim.timed.eq_1]
    dsimp only
    have h1 := hT.1
    have hK : 16 + cv + 4 * W ≤ (16 + cv + 4 * W) * T := Nat.le_mul_of_pos_right _ h1
    refine stepTimeBound_delay_rand p 1 (fun b => 2 + c b)
      (fun b => SigCheck.fsim.timed ver verCost x₀ (k b) rev) _ (by omega) (fun b => ?_)
      (fun b => ?_)
    · have := fsim_arith (16 + cv + 4 * W) T (c b) 4 h1 (hT.2 b).1 (by omega) (by omega)
      omega
    · have := fsim_arith (16 + cv + 4 * W) T (c b) 4 h1 (hT.2 b).1 (by omega) (by omega)
      exact (ih b rev (by omega) (hT.2 b).2).mono (by omega)
  | query d c k ih =>
    intro rev T hW hT
    rw [SigCheck.fsim.timed.eq_1]
    have h1 := hT.1
    have hK : 16 + cv + 4 * W ≤ (16 + cv + 4 * W) * T := Nat.le_mul_of_pos_right _ h1
    rcases d with m | q
    · dsimp only
      refine stepTimeBound_delay_query m 2 (fun σ => 2 + c (some σ))
        (fun σ => SigCheck.fsim.timed ver verCost x₀ (k (some σ)) (m :: rev)) _ (by omega)
        (fun σ => ?_) (fun σ => ?_)
      · have := fsim_arith (16 + cv + 4 * W) T (c (some σ)) 5 h1 (hT.2 _).1 (by omega)
          (by omega)
        omega
      · have := fsim_arith (16 + cv + 4 * W) T (c (some σ)) 5 h1 (hT.2 _).1 (by omega)
          (by omega)
        refine (ih (some σ) (m :: rev) ?_ (hT.2 _).2).mono (by omega)
        simp only [List.length_cons]
        have := (hT.2 (some σ)).1
        omega
    · dsimp only
      have hv := hcv q.1 q.2
      have he := List.elem.timedCost_le q.1 rev
      by_cases hver : ver q.1 q.2 = true
      · simp only [hver, ↓reduceIte]
        by_cases hm : q.1 ∈ rev
        · simp only [hm, ↓reduceIte]
          have ih' := ih (some q.2) rev (T := T - 1 - c (some q.2)) (by omega) (hT.2 _).2
          have := fsim_arith (16 + cv + 4 * W) T (c (some q.2)) (8 + verCost q.1 q.2 +
            List.elem.timedCost q.1 rev) h1 (hT.2 _).1 (by omega) (by omega)
          refine (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + verCost q.1 q.2)
            (stepTimeBound_delay (c := 2 + List.elem.timedCost q.1 rev)
              (stepTimeBound_delay (c := 2 + c (some q.2)) ih')))).mono (by omega)
        · simp only [hm, ↓reduceIte]
          have h0 : StepTimeBound ((0, OracleAdv.Timed.ret q) :
              ℕ × OracleAdv.Timed M Sig (M × Sig)) 0 := ⟨le_rfl, trivial⟩
          refine (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + verCost q.1 q.2)
            (stepTimeBound_delay (c := 2 + List.elem.timedCost q.1 rev) h0))).mono (by omega)
      · simp only [hver, Bool.false_eq_true, ↓reduceIte]
        have ih' := ih none rev (T := T - 1 - c none) (by omega) (hT.2 _).2
        have := fsim_arith (16 + cv + 4 * W) T (c none) (6 + verCost q.1 q.2) h1 (hT.2 _).1
          (by omega) (by omega)
        refine (stepTimeBound_delay (c := 2) (stepTimeBound_delay (c := 2 + verCost q.1 q.2)
          (stepTimeBound_delay (c := 2 + c none) ih'))).mono (by omega)

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the check adversary.** If the initial states cost at most `cI`, the
distinguisher of `Z` is charged one step, its steps `next` and `obs` cost at most `cn` and `co`,
the cost companion `stepCost` of the steps of the protocol over the signature oracle at most
`cs`, and the oracle program of each step runs in time `s`, then the costed check adversary takes
`4 + cI + Z.input.rounds * (cn + cs + s + co + 12) + 7` steps. -/
theorem eufSigAdvFrom_timeBound {N : NameSig} {F : FunSig N} {A : ActSig}
    (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × SqHist F A) (initCost : NameVal N → ℕ) (p : SqMsg F)
    (nextCost : ζ → ℕ) (stepCost : NameVal N × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cI cn cs co s : ℕ} (hI : ∀ ν, initCost ν ≤ cI)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.oprotS d i₀ p (Classical.arbitrary _)).step t e)).TimeBound s) :
    StepTimeBound (SqProto.eufSigAdvFrom.timed P d i₀ Z init initCost p nextCost stepCost obsCost)
      (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) := by
  have H := fun ν => OProt.reduce.timeBound_timed (P.oprotS d i₀ p (Classical.arbitrary _))
    Z.input (fun _ => Core.SPComp.pure true) (fun _ => 1) nextCost stepCost obsCost (cd := 1)
    (fun _ => le_rfl) hn hs ho hP Z.input.rounds Z.input.init (init ν) Z.heap
  unfold SqProto.eufSigAdvFrom.timed
  refine stepTimeBound_delay_rand (D₀ := 0) _ _ _ _ (by omega) (fun ν => ?_) (fun ν => ?_)
  · have := (H ν).1
    have := hI ν
    omega
  · exact (H ν).mono (by have := hI ν; omega)

open CatCrypt.Crypto.UCTransparent Classical in
/-- **Running time of the EUF-CMA reduction from given initial states.** For a check adversary of
time `T` and function costs at most `cf`, the reduction takes `2 + T` for the check adversary's
step cost and its delay and `(20 + cf + 4 * T) * T + 1` for the forger. -/
theorem eufSigRedFrom_timeBound {N : NameSig} {F : FunSig N} {A : ActSig}
    (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ)
    (init : NameVal N → NameVal N × SqHist F A) (initCost : NameVal N → ℕ) (p : SqMsg F)
    (fnCost : F.Fn → SqMsg F → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A → SqEv F A → ℕ) (obsCost : ζ → SqOut F → ℕ)
    {cf T : ℕ} (hf : ∀ f x, fnCost f x ≤ cf)
    (hA : StepTimeBound
      (SqProto.eufSigAdvFrom.timed P d i₀ Z init initCost p nextCost stepCost obsCost) T) :
    StepTimeBound
      (SqProto.eufSigRedFrom.timed P d i₀ Z init initCost p fnCost nextCost stepCost obsCost)
      (2 + T + ((16 + (4 + cf) + 4 * T) * T + 1)) := by
  have hcv : ∀ m s, 2 + (1 + fnCost d.fver (.pair s (.pair m p)) + 1) ≤ 4 + cf :=
    fun m s => by have := hf d.fver (.pair s (.pair m p)); omega
  have h1 := fsim_timeBound (d.ver p) _ hcv (Msg.empty, Msg.empty) T _ [] (by simp) hA.2
  have h2 := stepTimeBound_delay (c := 2 + (SqProto.eufSigAdvFrom.timed P d i₀ Z init initCost p
    nextCost stepCost obsCost).1) h1
  unfold SqProto.eufSigRedFrom.timed
  refine h2.mono ?_
  have h3 := hA.1
  have h4 := Nat.mul_le_mul_left (16 + (4 + cf) + 4 * T) (Nat.sub_le T
    (SqProto.eufSigAdvFrom.timed P d i₀ Z init initCost p nextCost stepCost obsCost).1)
  omega

open CatCrypt.Crypto.UCTransparent in
/-- The costed form of `SqProto.eufSigRed`: the costed form of `eufSigRedFrom` at the initial
states with `k[i₀]` hidden. -/
noncomputable def SqProto.eufSigRed.timed {N : NameSig} {F : FunSig N} {A : ActSig}
    (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (initCost : NameVal N → ℕ)
    (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A → SqEv F A → ℕ) (obsCost : ζ → SqOut F → ℕ) :
    ℕ × OracleAdv.Timed (SqMsg F) (SqMsg F) (SqMsg F × SqMsg F) :=
  SqProto.eufSigRedFrom.timed P d i₀ Z (fun ν => (d.hide i₀ ν, [])) initCost p fnCost nextCost
    stepCost obsCost

open CatCrypt.Crypto.UCTransparent in
/-- Erasure of the costed EUF-CMA reduction of the signature rule. -/
theorem SqProto.eufSigRed.erase_timed {N : NameSig} {F : FunSig N} {A : ActSig}
    (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (initCost : NameVal N → ℕ)
    (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A → SqEv F A → ℕ) (obsCost : ζ → SqOut F → ℕ) :
    (SqProto.eufSigRed.timed P d i₀ Z initCost p fnCost nextCost stepCost obsCost).2.erase =
      P.eufSigRed d i₀ Z p :=
  SqProto.eufSigRedFrom.erase_timed P d i₀ Z _ initCost p fnCost nextCost stepCost obsCost

open CatCrypt.Crypto.UCTransparent in
/-- **Running time of the EUF-CMA reduction of the signature rule.** Under the cost bounds of
`eufSigAdvFrom_timeBound` and function costs at most `cf`, the costed reduction takes
`2 + T + (20 + cf + 4 * T) * T + 1`, `T` the time of the check adversary: polynomial in the
number of activations of the environment. -/
theorem SqProto.eufSigRed.timeBound_timed {N : NameSig} {F : FunSig N} {A : ActSig}
    (P : SqProto N F A) (d : SigSpot N F) (i₀ : N.Idx d.k) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (initCost : NameVal N → ℕ)
    (p : SqMsg F) (fnCost : F.Fn → SqMsg F → ℕ) (nextCost : ζ → ℕ)
    (stepCost : NameVal N × SqHist F A → SqEv F A → ℕ) (obsCost : ζ → SqOut F → ℕ)
    {cI cf cn cs co s : ℕ} (hI : ∀ ν, initCost ν ≤ cI) (hf : ∀ f x, fnCost f x ≤ cf)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co)
    (hP : ∀ t e, (ofAdv ((P.oprotS d i₀ p (Classical.arbitrary _)).step t e)).TimeBound s) :
    StepTimeBound (SqProto.eufSigRed.timed P d i₀ Z initCost p fnCost nextCost stepCost obsCost)
      (2 + (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) +
        ((16 + (4 + cf) + 4 * (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6)))) *
          (4 + cI + (Z.input.rounds * (cn + cs + s + co + 12) + (1 + 6))) + 1)) :=
  eufSigRedFrom_timeBound P d i₀ Z _ initCost p fnCost nextCost stepCost obsCost hf
    (eufSigAdvFrom_timeBound P d i₀ Z _ initCost p nextCost stepCost obsCost hI hn hs ho hP)

end CatCrypt.Crypto.SquirrelLogic

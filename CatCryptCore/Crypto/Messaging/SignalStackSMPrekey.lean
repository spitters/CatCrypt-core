/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackSM
public import CatCryptCore.Crypto.Messaging.SMPrekey
public import CatCryptCore.Crypto.Messaging.SMCorruptPrekey
public import CatCryptCore.Crypto.AKE.X3DHSquarePrekey

/-!
# The Signal stack with the signed prekey realizes secure messaging with corruption

The Signal stack runs X3DH and keys the ratchet with the session key and the signed-prekey secret
of the responder of the session, a datum that both partners share. This module proves that the
stack realizes the secure-messaging functionality `F_SMK` with that datum behind the X3DH
simulator with the datum, in the sense of Canetti, Jain, Swanberg and Varia (CRYPTO 2022).

**The session.** A family of schemes `M : S → SMScheme Sst Pub Rand Wd Ct Leak` indexed by the
datum, each keyed by the session key through the keyed initialisation `ini · x₀` with
`(M x₀).init = SPComp.bind (SPComp.sample K) (ini · x₀)`. The real view of a session with the key
`k` and the datum `x₀` is `smRealViewK M ini Sch t n ΔFS ΔPCS (k, x₀)`, the real view of
`SignalStackSM` over `M x₀`; its ideal view at the datum `x₀` is `smIdealViewK`.

**The ideal functionality.** `F_SMK M ini Sch t n ΔFS ΔPCS` is the functionality with a datum
`F_SCK` of `SignalStackUC` at the split `prekeySplit K S` of a key `(k, x₀)` into the secret part
`k` and the datum `x₀`: a session that completed without exposure has the ideal view at its
datum, an exposed session the real view under the adversary key and datum.

**The real world.** `(x3dhRealPair G).seq (smCorruptLayerK M ini Sch t n ΔFS ΔPCS)`: X3DH whose
`getKey` answers carry the prekey secret of the responder, and the ratchet layer keyed by the
pair.

**The simulator.** `chanSim (simProtPair G) x3dhFwd`: the X3DH simulator with the datum of
`X3DHSquarePrekey`, its decisions read over `F_SMK`.

**The bound.** `fsmBoundPair`: the gap Diffie–Hellman bound of the X3DH square with the datum at
the environment reduced through an efficient layer `Leff` that reads the datum only through its
public value, and, per key of the run, the chosen-datum advantage of the two-stage reduction
`hopRedK` of `SignalStackUC`. That advantage is at most the expectation over the first stage of
the corruption advantages over `M x₀` of the hybrid adversaries `(smHopAdv Sch t D).hyb (M x₀) n j`
at the datum `x₀` chosen by the first stage (`CDAdv.advantage_le_tsum`). For the gated double
ratchet of ACD at the signed-prekey pair, the layer of `smPreView` is the efficient one
(`smSessView_pair_eq_pre`) and each corruption advantage has the bound of
`sm_dh_corrupt_advantage_le_pair` (`signal_stack_realizes_FSM_acd_prekey₁`). The term of a key
also contains the probability that the key is read twice, which is `1` when both partners of an
unexposed session always read their key; the bound is then at least `1`. Each `getKey` runs a
session of its own, and the partners share no channel.

## Main definitions

* `cdGuessAt`: the second stage of a two-stage adversary at a state and a heap.
* `prekeySplit`, `smRealViewK`, `smIdealViewK`, `F_SMK`, `smCorruptLayerK`: the split, the
  views, the functionality and the ratchet layer with the datum.
* `smKeyTermK`, `fsmBoundPair`: the term of a key and the bound of the stack with the probability
  of a second read of a key.
* `smPreView`, `smPairBound`: the efficient layer and the bound of the gated ACD ratchet at the
  signed-prekey pair.

## Main results

* `CDAdv.advantage_le_tsum`: the chosen-datum advantage is at most the expectation of the
  advantages at the chosen data.
* `signal_stack_realizes_FSM_prekey₁`: the stack with the datum and one transcript per context
  realizes `F_SMK₁`.
* `signal_stack_realizes_FSM_prekey_bad₁`: the same for a layer that reads the datum through the
  public value outside a set `Bad` of data, with `prekeyBadBound Bad` added to the bound.
* `signal_stack_realizes_FSM_acd_prekey₁`: the same for the gated ACD ratchet at the signed-prekey
  pair, with the bound of `sm_dh_corrupt_advantage_le_pair`.

## References

* R. Canetti, P. Jain, M. Swanberg, M. Varia, *Universally composable end-to-end secure
  messaging*, CRYPTO 2022.
* J. Alwen, S. Coretti, Y. Dodis, *The double ratchet: security notions, proofs, and
  modularization for the Signal protocol*, Eurocrypt 2019.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackSMPrekey

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.AKE.X3DHSquarePrekey
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.Messaging.SignalStackSM
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_sample pureNF_pure)
open CatCrypt.Crypto.PAKE.DHExtract
open scoped ENNReal

/-! ## Two-stage adversaries at a fixed state -/

section CD

/-- After a computation that does not touch the heap, the acceptance probability of `k` from the
heap `h₀` is the acceptance probability from the empty heap of the continuation that runs `k`
from `h₀`. -/
theorem prTrue_bind_isPure_heap {α : Type} {c : SPComp α} (hc : SPComp.IsPure c)
    (k : α → SPComp Bool) (h₀ : Heap) :
    prTrue (SPComp.bind c k) h₀ =
      prTrue (SPComp.bind c fun a => (fun _ => k a h₀ : SPComp Bool)) Heap.empty := by
  obtain ⟨μ, hμ⟩ := hc
  have e : ∀ (k' : α → SPComp Bool) (h : Heap),
      SPComp.bind c k' h = μ.bind fun a => k' a h := by
    intro k' h
    rw [SPComp.bind_def, hμ, SDistr.bind_assoc]
    simp only [SDistr.pure_bind]
  unfold prTrue
  grind

/-- The advantage between two continuations of one computation is at most the expectation over
the outcomes `(a, h)` of the computation of the gap between the acceptance probabilities of the
continuations at `a` from `h`. -/
theorem advantage_bind_le_tsum {α : Type} (c : SPComp α) (f g : α → SPComp Bool) :
    Advantage (SPComp.bind c f) (SPComp.bind c g) ≤
      ∑' p : Option (α × Heap), (c Heap.empty : PMF _) p *
        p.elim 0 fun q => (prTrue (f q.1) q.2 - prTrue (g q.1) q.2) ⊔
          (prTrue (g q.1) q.2 - prTrue (f q.1) q.2) := by
  have hw : ∀ k : α → SPComp Bool, prTrue (SPComp.bind c k) Heap.empty =
      ∑' p : Option (α × Heap), (c Heap.empty : PMF _) p *
        p.elim 0 fun q => prTrue (k q.1) q.2 := by
    intro k
    rw [ForkingLemma.prTrue_bind_eq_weighted]
    refine tsum_congr fun p => ?_
    rcases p with _ | ⟨a, h⟩ <;> rfl
  have key : ∀ a b : Option (α × Heap) → ℝ≥0∞,
      ∑' p, (c Heap.empty : PMF _) p * a p - ∑' p, (c Heap.empty : PMF _) p * b p ≤
        ∑' p, (c Heap.empty : PMF _) p * ((a p - b p) ⊔ (b p - a p)) := by
    intro a b
    rw [tsub_le_iff_left, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    calc a i ≤ (a i - b i) + b i := le_tsub_add
      _ ≤ _ := by rw [add_comm]; gcongr; exact le_sup_left
  simp only [Advantage, hw]
  refine max_le ((key _ _).trans (le_of_eq (tsum_congr fun p => ?_)))
    ((key _ _).trans (le_of_eq (tsum_congr fun p => ?_)))
  · rcases p with _ | q <;> simp
  · rcases p with _ | q <;> simp [max_comm]

variable {σ D V : Type}

/-- **The second stage of a two-stage adversary at a state and a heap**: the guess of `A` from
the state `s` on the view `v`, run from the heap `h` whatever the heap it is started from. -/
noncomputable def cdGuessAt (A : CDAdv σ D V) (s : σ) (h : Heap) (v : V) : SPComp Bool :=
  fun _ => A.guess s v h

/-- **The chosen-datum advantage is at most the expectation of the advantages at the chosen
data.** For views that do not touch the heap, the chosen-datum advantage of `A` is at most the
expectation over the outcomes `((s, d), h)` of the first stage of the advantage of the
distinguisher `cdGuessAt A s h` between `real d` and `ideal d`. -/
theorem CDAdv.advantage_le_tsum (A : CDAdv σ D V) (real ideal : D → SPComp V)
    (hr : ∀ d, SPComp.IsPure (real d)) (hi : ∀ d, SPComp.IsPure (ideal d)) :
    A.advantage real ideal ≤
      ∑' p : Option ((σ × D) × Heap), (A.pre Heap.empty : PMF _) p *
        p.elim 0 fun q => AdvantageA (real q.1.2) (ideal q.1.2) (cdGuessAt A q.1.1 q.2) := by
  unfold CDAdv.advantage CDAdv.game
  refine (advantage_bind_le_tsum A.pre _ _).trans (le_of_eq (tsum_congr fun p => ?_))
  rcases p with _ | ⟨⟨s, d⟩, h⟩
  · rfl
  · simp only [Option.elim, AdvantageA, Advantage]
    rw [prTrue_bind_isPure_heap (hr d), prTrue_bind_isPure_heap (hi d)]
    rfl

end CD

/-! ## The functionality and the ratchet layer with the datum -/

section Func

variable {K S Sst Pub Rand Wd Ct Leak V : Type} [Fintype Rand] [Nonempty Rand] [Fintype K]
  [Nonempty K] [Inhabited K] [Fintype S] [Inhabited S]

/-- **The split of a key with the prekey datum**: the key `(k, x₀)` has the secret part `k` and
the datum `x₀`. -/
def prekeySplit (K S : Type) : KeySplit (K × S) K S where
  key := Prod.mk
  dat := Prod.snd
  dat_key _ _ := rfl

/-- **The real view of a session with the datum**: the real view over the scheme `M x₀` of the
datum `x₀`, keyed by `k` through the keyed initialisation `ini · x₀`. -/
noncomputable def smRealViewK (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (p : K × S) : SPComp V :=
  smRealView (M p.2) (fun k => ini k p.2) Sch t n ΔFS ΔPCS p.1

/-- **The ideal view of a session at the datum `x₀`**: the ideal view over `M x₀`. -/
noncomputable def smIdealViewK (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (x₀ : S) : SPComp V :=
  smIdealView (M x₀) (fun k => ini k x₀) Sch t n ΔFS ΔPCS

/-- **The ideal secure-messaging functionality with the prekey datum `F_SMK`**: the secure
channel with a datum `F_SCK` at the split `prekeySplit K S`, whose completed sessions have the
ideal view `smIdealViewK` at their datum and whose exposed sessions have the real view
`smRealViewK` under the adversary key and datum. -/
noncomputable def F_SMK (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    Sys (St (K × S)) (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut) :=
  F_SCK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
    (smIdealViewK M ini Sch t n ΔFS ΔPCS)

/-- **The ratchet layer with the datum**: at the key and datum of every `getKey` answer, the
real view `smRealViewK`; every other output passes. -/
noncomputable def smCorruptLayerK {R : Type} (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    Sys Unit (HOut (K × S) ⊕ R) (HOut V ⊕ R) :=
  keyLayer (smRealViewK M ini Sch t n ΔFS ΔPCS)

/-- **The term of the key `i`** at an environment `Z` of the functionality, for a bound `β` of the
corruption advantages over `M x₀` at the datum `x₀`: the expectation over the outcomes
`((s, x₀), h)` of the first stage of the reduction `hopRedK i Z` of the sum over the `n`
challenges `j` of `β x₀` at the `j`-th hybrid of the multi-challenge adversary of its second stage
at `s` and `h`, plus the probability that the key `i` is read twice. -/
noncomputable def smKeyTermK (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) (β : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS i : ℕ)
    {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut)) ζ) : ℝ≥0∞ :=
  (∑' p, ((hopRedK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
      (smIdealViewK M ini Sch t n ΔFS ΔPCS) i Z).pre Heap.empty : PMF _) p *
    p.elim 0 fun q => ∑ j ∈ Finset.range n, β q.1.2
      ((smHopAdv Sch t (cdGuessAt (hopRedK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
        (smIdealViewK M ini Sch t n ΔFS ΔPCS) i Z) q.1.1 q.2)).hyb (M q.1.2) n j)) +
  prBad (hybK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
    (smIdealViewK M ini Sch t n ΔFS ΔPCS) i) (reuse i) Z

omit [Fintype S] in
/-- The term of a key is monotone in the bound of the corruption advantages. -/
theorem smKeyTermK_mono (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) {β β' : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞}
    (hβ : ∀ d A, β d A ≤ β' d A)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS i : ℕ)
    {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut)) ζ) :
    smKeyTermK M ini β Sch t n ΔFS ΔPCS i Z ≤ smKeyTermK M ini β' Sch t n ΔFS ΔPCS i Z := by
  unfold smKeyTermK
  refine add_le_add (tsum_le_tsum fun p => mul_le_mul' le_rfl ?_) le_rfl
  rcases p with _ | q
  · exact le_rfl
  · exact Finset.sum_le_sum fun j _ => hβ _ _

omit [Fintype S] in
/-- **The bound of the hybrid argument with the datum by corruption advantages.** For schemes
whose initialisations are the keyed initialisations at a uniform key, with `ini k x₀` neither
touching the heap nor failing, `scBoundK` at the split `prekeySplit K S` is at most the sum over
the keys of the run of `smKeyTermK` with the corruption advantages over `M x₀`. -/
theorem scBoundK_le_keyTermK (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (hM : ∀ x₀, (M x₀).init = SPComp.bind (SPComp.sample K) fun k => ini k x₀)
    (hini : ∀ k x₀, PureNF (ini k x₀))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut)) ζ) :
    scBoundK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
        (smIdealViewK M ini Sch t n ΔFS ΔPCS) Z ≤
      ∑ i ∈ Finset.range Z.input.rounds,
        smKeyTermK M ini (fun d => (M d).corruptAdvantage ΔFS ΔPCS) Sch t n ΔFS ΔPCS i Z := by
  rw [scBoundK, scBoundImp]
  refine Finset.sum_le_sum fun i _ => add_le_add ?_ le_rfl
  refine (CDAdv.advantage_le_tsum _ _ _ (fun d => ?_) (fun d => ?_)).trans
    (tsum_le_tsum fun p => mul_le_mul' le_rfl ?_)
  · exact ((pureNF_sample K).bind fun k =>
      smSessView_pureNF (fun k => hini k d) Sch t n ΔFS ΔPCS _ k).1
  · exact (smIdealView_pureNF (fun k => hini k d) Sch t n ΔFS ΔPCS).1
  · rcases p with _ | ⟨⟨s, d⟩, h⟩
    · exact le_rfl
    · exact (le_of_eq (advantageA_eq_multiAdvantage (M d) (fun k => ini k d) (hM d) Sch t n
        ΔFS ΔPCS _ fun _ _ => rfl)).trans ((M d).multiAdvantage_le ΔFS ΔPCS n _)

end Func

/-! ## The Signal stack with the datum -/

section Stack

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)
  {Sst Pub Rand Wd Ct Leak V : Type} [Fintype Rand] [Nonempty Rand]

/-- **The bound of the Signal stack with the prekey datum** at an environment `Z`, for a bound
`β` of the corruption advantages at a datum and an efficient layer `Leff` that never fails: the
gap Diffie–Hellman bound of the X3DH square with the datum at the environment reduced through
`Leff`, and, at the environment `Z'` reduced through the simulator, over the keys `i` below the
number of activations of `Z'`, the term `smKeyTermK` of the key `i`. -/
noncomputable def fsmBoundPair [Inhabited S] (P : Finset PartyId)
    (M : S → SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → S → SPComp (Pub × Sst × Sst))
    (β : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) : ℝ≥0∞ :=
  gdhBound G P ((withPub (S := S) (K := K)).reduction
      ((Hybrid.seqCtxR (E := OEv W) (keyLayer (R := ROut S W K) Leff)
        (keyLayer_noFail hLeff)).reduceEnv Z)) +
    ∑ i ∈ Finset.range
        ((simSCOver (V := V) (simProtPair (K := K) G) x3dhFwd).reduceEnv (.inr .idle)
          Z).input.rounds,
      smKeyTermK M ini β Sch t n ΔFS ΔPCS i
        ((simSCOver (simProtPair (K := K) G) x3dhFwd).reduceEnv (.inr .idle) Z)

/-- The bound of the stack is monotone in the bound of the corruption advantages. -/
theorem fsmBoundPair_mono [Inhabited S] (P : Finset PartyId)
    (M : S → SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → S → SPComp (Pub × Sst × Sst))
    {β β' : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞} (hβ : ∀ d A, β d A ≤ β' d A)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) :
    fsmBoundPair G P M ini β Sch t n ΔFS ΔPCS Leff hLeff ζ Z ≤
      fsmBoundPair G P M ini β' Sch t n ΔFS ΔPCS Leff hLeff ζ Z :=
  add_le_add le_rfl (Finset.sum_le_sum fun i _ => smKeyTermK_mono M ini hβ Sch t n ΔFS ΔPCS i _)

end Stack

/-! ## The sharing layer under an injective relabelling of the keys -/

section ShareMap

open CatCrypt.Crypto.Messaging.SignalStackShared

variable {K₁ K₂ V AE R τ : Type}

open Classical in
/-- **The state of the sharing layer with relabelled keys**: the transcript at a context and the
key `g k` is the transcript at that context and `k`; at a key outside the image of `g` there is
none. -/
noncomputable def shareStMapKey (g : K₁ → K₂) (s : ShareSt K₁ V) : ShareSt K₂ V :=
  ⟨s.who, fun ck => if h : ∃ k, g k = ck.2 then s.tr (ck.1, h.choose) else none, s.cur⟩

open Classical in
/-- The relabelled state at the key `g k` holds the transcript at `k`, for an injective `g`. -/
theorem shareStMapKey_tr {g : K₁ → K₂} (hg : Function.Injective g) (s : ShareSt K₁ V) (c : Ctx)
    (k : K₁) : (shareStMapKey g s).tr (c, g k) = s.tr (c, k) := by
  change (if h : ∃ k', g k' = g k then s.tr (c, h.choose) else none) = s.tr (c, k)
  split
  · next h => rw [hg h.choose_spec]
  · next h => exact absurd ⟨k, rfl⟩ h

open Classical in
/-- The relabelled state at a key outside the image of the relabelling holds no transcript. -/
theorem shareStMapKey_tr_none {g : K₁ → K₂} (s : ShareSt K₁ V) (c : Ctx) {k₂ : K₂}
    (h : ¬ ∃ k, g k = k₂) : (shareStMapKey g s).tr (c, k₂) = none := by
  change (if h : ∃ k, g k = k₂ then s.tr (c, h.choose) else none) = none
  split
  · next h' => exact absurd h' h
  · rfl

open Classical in
/-- Relabelling commutes with the storage of a transcript, for an injective relabelling. -/
theorem shareStMapKey_update {g : K₁ → K₂} (hg : Function.Injective g) (s : ShareSt K₁ V)
    (c : Ctx) (k : K₁) (v : V) :
    shareStMapKey g { s with tr := Function.update s.tr (c, k) (some v) } =
      { shareStMapKey g s with
        tr := Function.update (shareStMapKey g s).tr (c, g k) (some v) } := by
  change ShareSt.mk _ _ _ = ShareSt.mk _ _ _
  congr 1
  funext ck
  obtain ⟨c', k₂⟩ := ck
  by_cases h : ∃ k', g k' = k₂
  · obtain ⟨k', rfl⟩ := h
    change (shareStMapKey g { s with tr := Function.update s.tr (c, k) (some v) }).tr (c', g k') =
      Function.update (shareStMapKey g s).tr (c, g k) (some v) (c', g k')
    rw [shareStMapKey_tr hg]
    by_cases hck : (c', k') = (c, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hck
      simp
    · have hne : (c', g k') ≠ (c, g k) := fun he =>
        hck (Prod.ext (Prod.mk.inj he).1 (hg (Prod.mk.inj he).2))
      grind [Function.update_of_ne, shareStMapKey_tr]
  · change (shareStMapKey g { s with tr := Function.update s.tr (c, k) (some v) }).tr (c', k₂) =
      Function.update (shareStMapKey g s).tr (c, g k) (some v) (c', k₂)
    have hne : (c', k₂) ≠ (c, g k) := fun he => h ⟨k, (Prod.mk.inj he).2.symm⟩
    rw [Function.update_of_ne hne, shareStMapKey_tr_none _ _ h, shareStMapKey_tr_none _ _ h]

/-- Relabelling commutes with the input step of the sharing layer. -/
theorem shareStMapKey_shareIn (g : K₁ → K₂) (s : ShareSt K₁ V) (e : HEv ⊕ AE) :
    shareStMapKey g (shareIn s e) = shareIn (shareStMapKey g s) e := by
  rcases e with (_ | _) | _ <;> rfl

/-- **The answer of the sharing layer under an injective relabelling of the keys**: for
`sm₁ = sm₂ ∘ g`, the answer of the layer of `sm₁` to an output, with its state relabelled, is the
answer of the layer of `sm₂` at the relabelled state to the relabelled output. -/
theorem sharePost_mapKey {g : K₁ → K₂} (hg : Function.Injective g) (sm₁ : K₁ → SPComp V)
    (sm₂ : K₂ → SPComp V) (hsm : ∀ k, sm₁ k = sm₂ (g k)) (s : ShareSt K₁ V)
    (o : HOut K₁ ⊕ R) :
    SPComp.map (fun r => (shareStMapKey g r.1, r.2)) (sharePost sm₁ s o) =
      sharePost sm₂ (shareStMapKey g s) (Sum.map (HOut.mapKey g) id o) := by
  rcases o with (_ | (_ | k)) | r
  · simp [sharePost, SPComp.map, SPComp.pure_bind, HOut.mapKey]
  · simp [sharePost, SPComp.map, SPComp.pure_bind, HOut.mapKey]
  · have hc : (shareStMapKey g s).ctx = s.ctx := rfl
    simp only [Sum.map_inl, HOut.mapKey, Option.map_some, sharePost, shareKey, hc]
    rcases s.ctx with _ | c
    · simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, hsm]
    · dsimp only
      rw [shareStMapKey_tr hg]
      rcases s.tr (c, k) with _ | v
      · simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, hsm, shareStMapKey_update hg]
      · simp [SPComp.map, SPComp.pure_bind]
  · simp [sharePost, SPComp.map, SPComp.pure_bind]

/-- The key layer of a deterministic relabelling answers the relabelled output. -/
theorem keyLayer_pure_step (g : K₁ → K₂) (o : HOut K₁ ⊕ R) :
    (keyLayer (R := R) fun k => SPComp.pure (g k)).step () o =
      SPComp.pure ((), Sum.map (HOut.mapKey g) id o) := by
  rcases o with (_ | (_ | k)) | r <;> simp [keyLayer, HOut.mapKey, SPComp.map, SPComp.pure_bind]

/-- **The sharing layer under an injective relabelling of the keys.** For an injective `g` and
`sm₁ = sm₂ ∘ g`, the sharing layer of `sm₁` over `X` realizes, at distance `0`, the sharing
layer of `sm₂` over `X` followed by the key layer that relabels the keys by `g`. -/
theorem shareLayer_realizes_mapKey (X : Sys τ (HEv ⊕ AE) (HOut K₁ ⊕ R)) {g : K₁ → K₂}
    (hg : Function.Injective g) (sm₁ : K₁ → SPComp V) (sm₂ : K₂ → SPComp V)
    (h₁ : ∀ k, SPComp.NoFail (sm₁ k)) (h₂ : ∀ k, SPComp.NoFail (sm₂ k))
    (hsm : ∀ k, sm₁ k = sm₂ (g k)) :
    Realizes ((shareLayer (AE := AE) (R := R) sm₁ h₁).withSub X)
      ((shareLayer (AE := AE) (R := R) sm₂ h₂).withSub
        (X.seq (keyLayer fun k => SPComp.pure (g k))))
      (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun p => (shareStMapKey g p.1, (p.2, ()))) ?_ ?_
  · have h0 : shareStMapKey g (ShareSt.init : ShareSt K₁ V) = ShareSt.init := by
      simp [shareStMapKey, ShareSt.init]
    change (shareStMapKey g ShareSt.init, (X.init, ())) = (ShareSt.init, (X.init, ()))
    rw [h0]
  · rintro ⟨s, x⟩ e
    simp only [Hybrid.withSub, shareLayer, Sys.seq_step, keyLayer_pure_step, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
    funext q
    rw [← shareStMapKey_shareIn, ← sharePost_mapKey hg sm₁ sm₂ hsm]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

end ShareMap

/-! ## The X3DH simulator with the datum keeps a static forwarding invariant -/

section PairFwd

open CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.AKE.X3DHSquareHops (addSession_of_isSome)

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- **The static forwarding invariant of the X3DH simulator with the datum** at the state `c` of
its copy and the state `t` of `F_AKEK` over keys with the datum: the sessions of `F_AKEK` are
those of the copy, with their peers and roles, and every session of the copy names its party and
its peer. -/
def x3dhInvStPair (c : St K) (t : St (K × S)) : Prop :=
  (∀ x, (t.recs x).map recPR = (c.recs x).map recPR) ∧
    ∀ x r, c.recs x = some r → Named c x.2 = true ∧ Named c r.peer = true

/-- The static forwarding invariant at a state of the X3DH simulator with the datum. -/
def x3dhInvPair (p : SimSt S W K) (t : St (K × S)) : Prop := x3dhInvStPair p.1.st t

omit [Field S] [Fintype S] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The invariant after steps that keep the notices and the peers and roles of the records. -/
theorem x3dhInvStPair_of_copy {c c' : St K} {t t' : St (K × S)} (h : x3dhInvStPair c t)
    (hc : CopyOK c c') (ht : ∀ x, (t'.recs x).map recPR = (t.recs x).map recPR) :
    x3dhInvStPair c' t' := by
  have hN : ∀ pid, Named c' pid = Named c pid := fun pid => by simp only [Named, hc.1]
  refine ⟨fun x => (ht x).trans ((h.1 x).trans (hc.2 x).symm), fun x r hx => ?_⟩
  have h2 := hc.2 x
  rw [hx] at h2
  obtain ⟨r0, hr0, he⟩ := Option.map_eq_some_iff.mp h2.symm
  have hp : r0.peer = r.peer := congrArg Prod.fst he
  rw [hN, hN, ← hp]
  exact h.2 x r0 hr0

omit [Field S] [Fintype S] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The invariant after a new session in the copy and in `F_AKEK`. -/
theorem x3dhInvStPair_addSession {c : St K} {t : St (K × S)} (h : x3dhInvStPair c t) (x : Inst)
    (peer : PartyId) (role : Role) :
    x3dhInvStPair (addSession c x peer role) (addSession t x peer role) := by
  by_cases hc : (c.recs x).isSome = true
  · have ht : (t.recs x).isSome = true := by
      have := h.1 x
      rcases hcx : c.recs x with _ | r
      · simp [hcx] at hc
      · rw [hcx] at this
        rcases htx : t.recs x with _ | r'
        · rw [htx] at this; simp at this
        · rfl
    rw [addSession_of_isSome hc, addSession_of_isSome ht]
    exact h
  · have hc0 : c.recs x = none := by simpa using hc
    have ht0 : t.recs x = none := by
      have := h.1 x
      rw [hc0] at this
      simpa using this
    have hc' : (c.recs x).isSome = false := by simp [hc0]
    have ht' : (t.recs x).isSome = false := by simp [ht0]
    simp only [addSession, hc', ht', Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun y => ?_, fun y r hy => ?_⟩
    · by_cases hy : y = x
      · subst hy; simp [recPR]
      · simp only [Function.update_of_ne hy]; exact h.1 y
    · simp only [Named, List.any_append, Bool.or_eq_true]
      by_cases hyx : y = x
      · subst hyx
        simp only [Function.update_self, Option.some.injEq] at hy
        subst hy
        simp
      · simp only [Function.update_of_ne hyx] at hy
        obtain ⟨h1, h2⟩ := h.2 y r hy
        exact ⟨Or.inl h1, Or.inl h2⟩

/-- The start step of the simulator with the datum is the start step of the X3DH simulator with
its decision read by `pairDec`. -/
theorem simProtPair_start_outcome {p : SimSt S W K} {e : OEv W}
    {q : SimSt S W K × (FEv (K × S) ⊕ (HOut (K × S) ⊕ ROut S W K))}
    (hq : IsOutcome ((simProtPair (K := K) G).start p e) q) :
    ∃ q', IsOutcome (simStart G p e) q' ∧ q = (q'.1, pairDec q'.1 q'.2) := by
  change IsOutcome (SPComp.map (fun q => (q.1, pairDec q.1 q.2)) (simStart G p e)) q at hq
  obtain ⟨q', hq', rfl⟩ := isOutcome_map_iff.mp hq
  exact ⟨q', hq', rfl⟩

variable [Inhabited S]

/-- **The X3DH simulator with the datum keeps a static forwarding invariant** over
`F_AKEK (prekeySplit K S).fresh` with unlinked delivery: `x3dhInvPair`. -/
theorem simProtPair_staticFwdK :
    StaticFwdK (F_AKEK (prekeySplit K S).fresh true) (simProtPair (K := K) G) x3dhFwd
      (x3dhInvPair (S := S) (W := W)) where
  init := ⟨fun _ => rfl, fun _ _ h => by simp [simProtPair, rInit, initSt] at h⟩
  honest p h q hq := by
    obtain ⟨q', hq', rfl⟩ := simProtPair_start_outcome G hq
    obtain ⟨h1, h2, -⟩ := SignalStackShared.simStart_hon G hq'
    refine ⟨by rw [h1]; rfl, ?_⟩
    change phaseOut q'.1.2.2 = none
    rw [h2]; rfl
  advDec p a q h hq := by
    obtain ⟨q', hq', rfl⟩ := simProtPair_start_outcome G hq
    rcases (SignalStackShared.simStart_adv G hq').2 with ⟨o, ho⟩ | ⟨a', ha', -⟩
    · rw [ho]; rcases o with o | o <;> simp [pairDec]
    · rw [ha']; simp [pairDec]
  admissible p t e q a hI hq hd := by
    obtain ⟨q', hq', rfl⟩ := simProtPair_start_outcome G hq
    rcases e with h | e
    · rw [(SignalStackShared.simStart_hon G hq').1] at hd; cases hd
    rcases (SignalStackShared.simStart_adv G hq').2 with ⟨o, ho⟩ | ⟨a', ha', hn⟩
    · rw [ho] at hd; rcases o with o | o <;> cases hd
    rw [ha'] at hd
    cases hd
    cases a' with
    | corrupt pid =>
      intro x r hx
      have hN := hn pid rfl
      have h1 := hI.1 x
      rw [hx] at h1
      obtain ⟨r0, hr0, he⟩ := Option.map_eq_some_iff.mp h1.symm
      have hp : r0.peer = r.peer := congrArg Prod.fst he
      obtain ⟨n1, n2⟩ := hI.2 x r0 hr0
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h, hN] at n1; cases n1
      · rw [← hp] at h; rw [h, hN] at n2; cases n2
    | _ => trivial
  presOut p t e q o hI hq hd := by
    obtain ⟨q', hq', rfl⟩ := simProtPair_start_outcome G hq
    rcases e with h | e
    · rw [(SignalStackShared.simStart_hon G hq').1] at hd; cases hd
    exact x3dhInvStPair_of_copy hI (SignalStackShared.simStart_adv G hq').1 fun _ => rfl
  presCall p t e q g t' o hI hq hd ho := by
    obtain ⟨q', hq', rfl⟩ := simProtPair_start_outcome G hq
    change x3dhInvStPair q'.1.1.st t'
    rcases e with h | e
    · obtain ⟨h1, -, h3⟩ := SignalStackShared.simStart_hon G hq'
      rw [h1] at hd
      cases hd
      rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
      · simp only [F_AKEK, F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          SPComp.map, SPComp.pure_bind] at ho
        obtain ⟨rfl, -⟩ := Prod.mk.inj (isOutcome_pure ho)
        rw [h3]
        exact x3dhInvStPair_addSession hI _ _ _
      · simp only [F_AKEK, F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          SPComp.map, SPComp.pure_bind] at ho
        obtain ⟨rfl, -⟩ := Prod.mk.inj (isOutcome_pure ho)
        rw [h3]
        exact hI
    · obtain ⟨hc, hd'⟩ := SignalStackShared.simStart_adv G hq'
      rcases hd' with ⟨o', ho'⟩ | ⟨a', ha', -⟩
      · rw [ho'] at hd; rcases o' with o' | o' <;> cases hd
      rw [ha'] at hd
      cases hd
      have hstepF : (F_AKEK (prekeySplit K S).fresh true).step t (.inr (pairEv q'.1.1 a')) =
          SPComp.map (fun kf => (advSt t (pairEv q'.1.1 a') kf,
            .inr (advOut t (pairEv q'.1.1 a'))))
            (drawOfK (prekeySplit K S).fresh (pairEv q'.1.1 a')) := by
        simp only [F_AKEK, F_AKEImpK, Sys.ofPorts_step_inr, advSys_step_eqK, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
      rw [hstepF] at ho
      obtain ⟨kf, -, hkf⟩ := isOutcome_map_iff.mp ho
      obtain ⟨rfl, -⟩ := Prod.mk.inj hkf.symm
      exact x3dhInvStPair_of_copy hI hc (advSt_recPR t _ kf)

end PairFwd

/-! ## The Signal stack with the datum and one transcript per context -/

section Stack₁

open CatCrypt.Crypto.Messaging.SignalStackShared

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

omit [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The key `(k, G.pub s)` of the key `(k, s)` is injective in the key, since `G.pub` is a
bijection. -/
theorem pubKey_injective : Function.Injective (pubKey (K := K) G) := fun _ _ h =>
  Prod.ext (Prod.mk.inj h).1 (G.pub.injective (Prod.mk.inj h).2)

/-- **X3DH with the prekey datum under the sharing layer** (one transcript per context). For
every finite set of parties `P` and every layer of views `L` with `L (k, s) = Leff (k, G.pub s)`,
the real protocol with the datum behind the sharing layer of `L` realizes the simulator
`simProtPair G` running with `F_AKEK (prekeyFresh K S) true` behind the same layer, with the gap
Diffie–Hellman bound `gdhBound G P` at the oracle reduction through `withPub` of the environment
reduced through the sharing layer of `Leff` and the key layer of the identity. -/
theorem x3dhPair_seq_realizesSim₁ (P : Finset PartyId) {V : Type} (L : K × S → SPComp V)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (hLnf : ∀ p, SPComp.NoFail (L p)) (hL : ∀ k x₀, L (k, x₀) = Leff (k, G.pub x₀)) :
    Realizes ((shareLayer (AE := RAEv W) (R := ROut S W K) L hLnf).withSub
        (x3dhRealPair (K := K) G))
      ((shareLayer (AE := RAEv W) (R := ROut S W K) L hLnf).withSub
        ((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true)))
      (fun _ Z => gdhBound G P ((withPub (S := S) (K := K)).reduction
        ((Hybrid.seqCtxR (E := OEv W)
          (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure p)
          (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
          ((shareLayer (AE := RAEv W) (R := ROut S W K) Leff hLeff).reduceEnv Z)))) := by
  have hA := shareLayer_realizes_mapKey (AE := RAEv W) (R := ROut S W K)
    (x3dhRealPair (K := K) G) (pubKey_injective G) L Leff hLnf hLeff fun p => hL p.1 p.2
  have hB := shareLayer_realizes_mapKey (AE := RAEv W) (R := ROut S W K)
    ((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
      (F_AKEK (prekeyFresh K S) true)) (pubKey_injective G) L Leff hLnf hLeff
    fun p => hL p.1 p.2
  have hX := x3dhPair_seq_realizesSim G P (fun p => SPComp.pure (pubKey (K := K) G p))
    (fun p : K × W => SPComp.pure p) (fun _ => SPComp.pure_noFail _) (fun _ _ => rfl)
  have hC : Realizes ((shareLayer (AE := RAEv W) (R := ROut S W K) Leff hLeff).withSub
        ((x3dhRealPair (K := K) G).seq (keyLayer fun p => SPComp.pure (pubKey (K := K) G p))))
      ((shareLayer (AE := RAEv W) (R := ROut S W K) Leff hLeff).withSub
        (((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true)).seq
          (keyLayer fun p => SPComp.pure (pubKey (K := K) G p))))
      (fun _ Z => gdhBound G P ((withPub (S := S) (K := K)).reduction
        ((Hybrid.seqCtxR (E := OEv W)
          (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure p)
          (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
          ((shareLayer (AE := RAEv W) (R := ROut S W K) Leff hLeff).reduceEnv Z)))) := by
    intro ζ Z
    have h := Hybrid.adv_withSub (shareLayer (AE := RAEv W) (R := ROut S W K) Leff hLeff)
      ((x3dhRealPair (K := K) G).seq (keyLayer fun p => SPComp.pure (pubKey (K := K) G p)))
      (((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true)).seq
          (keyLayer fun p => SPComp.pure (pubKey (K := K) G p))) Z
    unfold adv at h
    change Env.gap _ _ Z ≤ _
    rw [h]
    exact hX _ _
  intro ζ Z
  refine (((hA.trans hC).trans (UCCoupling.realizes_symm hB)) ζ Z).trans (le_of_eq ?_)
  simp only [zero_add, add_zero]

/-- The tag of a key with the datum outside a set `Bad`: the key `k` with the public value of the
datum when the datum is outside `Bad`, the key with the datum otherwise. -/
def pubKeyBad (Bad : S → Prop) [DecidablePred Bad] (p : K × S) : (K × W) ⊕ (K × S) :=
  if Bad p.2 then .inr p else .inl (pubKey G p)

omit [Fintype S] [SampleableType W] [Fintype K] [Nonempty K] [Inhabited K] in
/-- The tag of a key with the datum is injective. -/
theorem pubKeyBad_injective (Bad : S → Prop) [DecidablePred Bad] :
    Function.Injective (pubKeyBad (K := K) G Bad) := by
  intro a b h
  unfold pubKeyBad at h
  by_cases ha : Bad a.2 <;> by_cases hb : Bad b.2 <;> simp only [ha, hb, ↓reduceIte] at h
  · exact Sum.inr_injective h
  · cases h
  · cases h
  · exact pubKey_injective G (Sum.inl_injective h)

/-- **X3DH with the prekey datum under the sharing layer, for a layer that reads the datum through
the public key outside a set of bad data** (one transcript per context). For every finite set of
parties `P`, every set `Bad` of data and every layer of views `L` that never fails with
`L (k, s) = Leff (k, G.pub s)` for `s ∉ Bad`, the real protocol with the datum behind the sharing
layer of `L` realizes the simulator `simProtPair G` running with `F_AKEK (prekeyFresh K S) true`
behind the same layer, with the gap Diffie–Hellman bound at the oracle reduction through `withPub`
of the environment reduced through the sharing layer of `Sum.elim Leff L` and the key layer of
`Sum.inl`, plus `prekeyBadBound Bad` at the number of activations. The reduction reads only
`Leff`: the key layer of `Sum.inl` passes no key to `L`. -/
theorem x3dhPair_seq_realizesSim_bad₁ (P : Finset PartyId) (Bad : S → Prop) [DecidablePred Bad]
    {V : Type} (L : K × S → SPComp V) (Leff : K × W → SPComp V)
    (hLeff : ∀ k, SPComp.NoFail (Leff k)) (hLnf : ∀ p, SPComp.NoFail (L p))
    (hL : ∀ k x₀, ¬ Bad x₀ → L (k, x₀) = Leff (k, G.pub x₀)) :
    Realizes ((shareLayer (AE := RAEv W) (R := ROut S W K) L hLnf).withSub
        (x3dhRealPair (K := K) G))
      ((shareLayer (AE := RAEv W) (R := ROut S W K) L hLnf).withSub
        ((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true)))
      (fun _ Z => gdhBound G P ((withPub (S := S) (K := K)).reduction
        ((Hybrid.seqCtxR (E := OEv W)
          (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure (Sum.inl p : _ ⊕ (K × S)))
          (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
          ((shareLayer (AE := RAEv W) (R := ROut S W K) (Sum.elim Leff L)
            (fun q => by rcases q with q | q; exacts [hLeff q, hLnf q])).reduceEnv Z))) +
        prekeyBadBound Bad Z.input.rounds) := by
  have hnf : ∀ q, SPComp.NoFail (Sum.elim Leff L q) := fun q => by
    rcases q with q | q; exacts [hLeff q, hLnf q]
  have hsm : ∀ p, L p = Sum.elim Leff L (pubKeyBad G Bad p) := fun p => by
    unfold pubKeyBad
    by_cases hb : Bad p.2
    · simp [hb]
    · simp only [hb, ↓reduceIte, Sum.elim_inl]
      exact hL p.1 p.2 hb
  have hA := shareLayer_realizes_mapKey (AE := RAEv W) (R := ROut S W K)
    (x3dhRealPair (K := K) G) (pubKeyBad_injective G Bad) L _ hLnf hnf hsm
  have hB := shareLayer_realizes_mapKey (AE := RAEv W) (R := ROut S W K)
    ((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
      (F_AKEK (prekeyFresh K S) true)) (pubKeyBad_injective G Bad) L _ hLnf hnf hsm
  have hX := x3dhPair_seq_realizesSim_bad G P Bad
    (fun p => SPComp.pure (pubKeyBad (K := K) G Bad p))
    (fun p : K × W => SPComp.pure (Sum.inl p : _ ⊕ (K × S))) (fun _ => SPComp.pure_noFail _)
    (fun _ => SPComp.pure_noFail _) (fun k x hx => by simp [pubKeyBad, hx, pubKey])
  have hC : Realizes ((shareLayer (AE := RAEv W) (R := ROut S W K) (Sum.elim Leff L) hnf).withSub
        ((x3dhRealPair (K := K) G).seq
          (keyLayer fun p => SPComp.pure (pubKeyBad (K := K) G Bad p))))
      ((shareLayer (AE := RAEv W) (R := ROut S W K) (Sum.elim Leff L) hnf).withSub
        (((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true)).seq
          (keyLayer fun p => SPComp.pure (pubKeyBad (K := K) G Bad p))))
      (fun _ Z => gdhBound G P ((withPub (S := S) (K := K)).reduction
        ((Hybrid.seqCtxR (E := OEv W)
          (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure (Sum.inl p : _ ⊕ (K × S)))
          (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
          ((shareLayer (AE := RAEv W) (R := ROut S W K) (Sum.elim Leff L) hnf).reduceEnv Z))) +
        prekeyBadBound Bad Z.input.rounds) := by
    intro ζ Z
    have h := Hybrid.adv_withSub
      (shareLayer (AE := RAEv W) (R := ROut S W K) (Sum.elim Leff L) hnf)
      ((x3dhRealPair (K := K) G).seq
        (keyLayer fun p => SPComp.pure (pubKeyBad (K := K) G Bad p)))
      (((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true)).seq
          (keyLayer fun p => SPComp.pure (pubKeyBad (K := K) G Bad p))) Z
    unfold adv at h
    change Env.gap _ _ Z ≤ _
    rw [h]
    exact hX _ _
  intro ζ Z
  refine (((hA.trans hC).trans (UCCoupling.realizes_symm hB)) ζ Z).trans (le_of_eq ?_)
  simp only [zero_add, add_zero]

variable [Inhabited S]

/-- **KE-then-channel composition for X3DH with the prekey datum and one transcript per
context.** For views `L` and `idealD` that neither touch the heap nor fail, a realization `hA`
of the simulator `simProtPair G` over `F_AKEK` by the real protocol with the datum under the
sharing layer of `L`, with the bound `ε`, gives the realization of `F_SC₁K (prekeySplit K S) L
idealD` behind `chanSim (simProtPair G) x3dhFwd` with the bound `ε`, `rounds / |K|` for the
collisions of fresh keys, and `memoBoundK` at the environment reduced through the simulator. -/
theorem stackPair_realizes₁ {V : Type} (L : K × S → SPComp V) (idealD : S → SPComp V)
    (hR : ∀ p, SPComp.IsPure (L p) ∧ SPComp.NoFail (L p))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d))
    {ε : (ζ : Type) → Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ → ℝ≥0∞}
    (hA : Realizes ((shareLayer (AE := RAEv W) (R := ROut S W K) L fun p => (hR p).2).withSub
        (x3dhRealPair (K := K) G))
      ((shareLayer (AE := RAEv W) (R := ROut S W K) L fun p => (hR p).2).withSub
        ((Simulator.ofMultiHybrid (simProtPair (K := K) G) (simProtPair_opaque G)).withSub
          (F_AKEK (prekeyFresh K S) true))) ε) :
    RealizesSim ((shareLayer (AE := RAEv W) (R := ROut S W K) L fun p => (hR p).2).withSub
        (x3dhRealPair (K := K) G))
      (F_SC₁K (prekeySplit K S) L idealD) (chanSim (simProtPair (K := K) G) x3dhFwd)
      (fun ζ Z => ε ζ Z + Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
        memoBoundK (prekeySplit K S) L idealD
          ((simSCOver (simProtPair (K := K) G) x3dhFwd).reduceEnv (.inr .idle) Z)) :=
  (hA.trans (shareStack_realizesK (prekeySplit K S) (prekeySplit K S).fresh
    (prekeySplit K S).ph_of_fresh
    (avoids_fresh (prekeySplit K S) fun _ _ _ h => (Prod.mk.inj h).1) L hR (simProtPair G)
    x3dhFwd (simProtPair_isFwd G) (simProtPair_staticFwdK G))).trans
    (simSCOver_memo_realizesK (simProtPair G) x3dhFwd (prekeySplit K S) L idealD hR hI)

end Stack₁

/-! ## Secure messaging with the datum and one transcript per context -/

section StackSM₁

open CatCrypt.Crypto.Messaging.SignalStackShared

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] [Inhabited S] (G : DHGroup S W)
  {Sst Pub Rand Wd Ct Leak V : Type} [Fintype Rand] [Nonempty Rand]

/-- **The ideal secure-messaging functionality with the prekey datum and one transcript per
context**: the functionality `F_SC₁K` of `SignalStackShared` at the split `prekeySplit K S`, whose
partners of a session completed without exposure read one ideal view `smIdealViewK` at their
datum, and whose exposed sessions read the real view `smRealViewK` under the adversary key and
datum once per context and key. -/
noncomputable def F_SMK₁ (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    Sys (MemoSt (K × S) V × St (K × S)) (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut) :=
  F_SC₁K (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
    (smIdealViewK M ini Sch t n ΔFS ΔPCS)

omit [Field S] [Fintype S] [Fintype K] [Nonempty K] [Inhabited K] [Inhabited S] in
/-- The real views with the datum neither touch the heap nor fail. -/
theorem smRealViewK_pureNF {M : S → SMScheme Sst Pub Rand Wd Ct Leak}
    {ini : K → S → SPComp (Pub × Sst × Sst)} (hini : ∀ k x₀, PureNF (ini k x₀))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (p : K × S) : PureNF (smRealViewK M ini Sch t n ΔFS ΔPCS p) :=
  smSessView_pureNF (fun k => hini k p.2) Sch t n ΔFS ΔPCS _ p.1

/-- **The ratchet layer with the datum and one transcript per context** over a key exchange with
adversary events `AE` and outputs `R`: the sharing layer of the real view `smRealViewK`, which
runs the schedule against the oracles of the scheme `M x₀` once per context and key `(k, x₀)`. -/
noncomputable def smCorruptLayerK₁ {AE R : Type} (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) (hini : ∀ k x₀, PureNF (ini k x₀))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ) :
    Hybrid (ShareSt (K × S) V) (HEv ⊕ AE) (HOut V ⊕ R) (HEv ⊕ AE) (HOut (K × S) ⊕ R) :=
  shareLayer (smRealViewK M ini Sch t n ΔFS ΔPCS) fun p =>
    (smRealViewK_pureNF hini Sch t n ΔFS ΔPCS p).2

/-- **The term of the key `i` without reuse** at an environment `Z` of the functionality, for a
bound `β` of the corruption advantages over `M x₀` at the datum `x₀`: the expectation over the
outcomes `((s, x₀), h)` of the first stage of the reduction `hopRedK i Z` of the sum over the `n`
challenges `j` of `β x₀` at the `j`-th hybrid of the multi-challenge adversary of the guess
`cdGuessAt` from `s` and `h`. -/
noncomputable def smKeyTermK₁ (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) (β : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS i : ℕ)
    {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut)) ζ) : ℝ≥0∞ :=
  ∑' p, ((hopRedK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
      (smIdealViewK M ini Sch t n ΔFS ΔPCS) i Z).pre Heap.empty : PMF _) p *
    p.elim 0 fun q => ∑ j ∈ Finset.range n, β q.1.2
      ((smHopAdv Sch t (cdGuessAt (hopRedK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
        (smIdealViewK M ini Sch t n ΔFS ΔPCS) i Z) q.1.1 q.2)).hyb (M q.1.2) n j)

omit [Field S] [Fintype S] in
/-- The term of a key without reuse is monotone in the bound of the corruption advantages. -/
theorem smKeyTermK₁_mono (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) {β β' : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞}
    (hβ : ∀ d A, β d A ≤ β' d A)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS i : ℕ)
    {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut)) ζ) :
    smKeyTermK₁ M ini β Sch t n ΔFS ΔPCS i Z ≤ smKeyTermK₁ M ini β' Sch t n ΔFS ΔPCS i Z := by
  unfold smKeyTermK₁
  refine tsum_le_tsum fun p => mul_le_mul' le_rfl ?_
  rcases p with _ | q
  · exact le_rfl
  · exact Finset.sum_le_sum fun j _ => hβ _ _

omit [Field S] [Fintype S] in
/-- **The chosen-datum advantage of the reduction of a key by corruption advantages.** For
schemes whose initialisations are the keyed initialisations at a uniform key, with `ini k x₀`
neither touching the heap nor failing, the chosen-datum advantage of `hopRedK i Z` at the split
`prekeySplit K S` is at most `smKeyTermK₁` with the corruption advantages over `M x₀`. -/
theorem hopRedK_advantage_le_keyTermK₁ (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst))
    (hM : ∀ x₀, (M x₀).init = SPComp.bind (SPComp.sample K) fun k => ini k x₀)
    (hini : ∀ k x₀, PureNF (ini k x₀))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS i : ℕ)
    {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv (K × S)) (HOut V ⊕ AOut)) ζ) :
    (hopRedK (prekeySplit K S) (smRealViewK M ini Sch t n ΔFS ΔPCS)
        (smIdealViewK M ini Sch t n ΔFS ΔPCS) i Z).advantage
        ((prekeySplit K S).real (smRealViewK M ini Sch t n ΔFS ΔPCS))
        (smIdealViewK M ini Sch t n ΔFS ΔPCS) ≤
      smKeyTermK₁ M ini (fun d => (M d).corruptAdvantage ΔFS ΔPCS) Sch t n ΔFS ΔPCS i Z := by
  refine (CDAdv.advantage_le_tsum _ _ _ (fun d => ?_) (fun d => ?_)).trans
    (tsum_le_tsum fun p => mul_le_mul' le_rfl ?_)
  · exact ((pureNF_sample K).bind fun k =>
      smSessView_pureNF (fun k => hini k d) Sch t n ΔFS ΔPCS _ k).1
  · exact (smIdealView_pureNF (fun k => hini k d) Sch t n ΔFS ΔPCS).1
  · rcases p with _ | ⟨⟨s, d⟩, h⟩
    · exact le_rfl
    · exact (le_of_eq (advantageA_eq_multiAdvantage (M d) (fun k => ini k d) (hM d) Sch t n
        ΔFS ΔPCS _ fun _ _ => rfl)).trans ((M d).multiAdvantage_le ΔFS ΔPCS n _)

/-- The secure-messaging term of the stack with the datum and one transcript per context at an
environment `Z`: at the environment `Z₁` reduced through the simulator and the memo `linkMemoK`,
over the keys `i` below the number of activations of `Z₁`, the term `smKeyTermK₁` of the key `i`
for the bound `β` of the corruption advantages. -/
noncomputable def smMemoTermPair₁ (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) (β : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range ((linkMemoK (K := K × S) (V := V) (prekeySplit K S)).reduceEnv
      ((simSCOver (V := V) (simProtPair (K := K) G) x3dhFwd).reduceEnv (.inr .idle)
        Z)).input.rounds,
    smKeyTermK₁ M ini β Sch t n ΔFS ΔPCS i
      ((linkMemoK (K := K × S) (V := V) (prekeySplit K S)).reduceEnv
        ((simSCOver (V := V) (simProtPair (K := K) G) x3dhFwd).reduceEnv (.inr .idle) Z))

/-- The secure-messaging term is monotone in the bound of the corruption advantages. -/
theorem smMemoTermPair₁_mono (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) {β β' : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞}
    (hβ : ∀ d A, β d A ≤ β' d A)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) :
    smMemoTermPair₁ G M ini β Sch t n ΔFS ΔPCS ζ Z ≤
      smMemoTermPair₁ G M ini β' Sch t n ΔFS ΔPCS ζ Z :=
  Finset.sum_le_sum fun i _ => smKeyTermK₁_mono M ini hβ Sch t n ΔFS ΔPCS i _

/-- **The bound of the Signal stack with the prekey datum and one transcript per context** at an
environment `Z`, for a bound `β` of the corruption advantages at a datum and an efficient layer
`Leff` that never fails: the gap Diffie–Hellman bound of the X3DH square with the datum at the
environment reduced through the sharing layer of `Leff`, `rounds / |K|` for the collisions of
fresh keys, and the secure-messaging term `smMemoTermPair₁`. It has no term for a second read of
a key. -/
noncomputable def fsmBoundPair₁ (P : Finset PartyId)
    (M : S → SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → S → SPComp (Pub × Sst × Sst))
    (β : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) : ℝ≥0∞ :=
  gdhBound G P ((withPub (S := S) (K := K)).reduction
      ((Hybrid.seqCtxR (E := OEv W)
        (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure p)
        (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
        ((shareLayer (AE := RAEv W) (R := ROut S W K) Leff hLeff).reduceEnv Z))) +
    Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
    smMemoTermPair₁ G M ini β Sch t n ΔFS ΔPCS ζ Z

/-- The bound of the stack with one transcript per context is monotone in the bound of the
corruption advantages. -/
theorem fsmBoundPair₁_mono (P : Finset PartyId)
    (M : S → SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → S → SPComp (Pub × Sst × Sst))
    {β β' : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞} (hβ : ∀ d A, β d A ≤ β' d A)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) :
    fsmBoundPair₁ G P M ini β Sch t n ΔFS ΔPCS Leff hLeff ζ Z ≤
      fsmBoundPair₁ G P M ini β' Sch t n ΔFS ΔPCS Leff hLeff ζ Z :=
  add_le_add le_rfl (smMemoTermPair₁_mono G M ini hβ Sch t n ΔFS ΔPCS ζ Z)

/-- **The Signal stack with the signed prekey and one transcript per context realizes secure
messaging with corruption** (genuine UC).

*Ideal functionality.* `F_SMK₁ M ini Sch t n ΔFS ΔPCS`: the transcript functionality `F_SC₁K`
over `F_AKEK` with unlinked delivery at the prekey split, whose partners of a session completed
without exposure read one ideal view of the schedule `Sch` over `M x₀` at their datum `x₀`, whose
exposed sessions read the real view under the adversary key and datum once per context and key,
and whose adversary port is that of `F_AKEK`.

*Real world.* The real X3DH protocol with the datum `x3dhRealPair G` behind the ratchet layer
`smCorruptLayerK₁ M ini hini Sch t n ΔFS ΔPCS`, which runs the schedule against the oracles of
the scheme `M x₀` once per context `(sid, initiator, responder)` and key `(k, x₀)`.

*Simulator.* `chanSim (simProtPair G) x3dhFwd`, the X3DH simulator with the datum.

*Bound.* For schemes whose initialisations are the keyed initialisations at a uniform key, with
`ini k x₀` neither touching the heap nor failing, and a layer `Leff` that never fails and gives
the real view at `(k, x₀)` from `(k, G.pub x₀)`, for every finite set of parties `P` and every
environment `Z`, the distance is at most `fsmBoundPair₁` with the corruption advantages over
`M x₀`: the gap Diffie–Hellman bound of X3DH at the environment reduced through the sharing layer
of `Leff`, `rounds / |K|`, and per key the expectation over the chosen datum of the corruption
advantages of the hybrid adversaries `(smHopAdv Sch t D).hyb (M x₀) n j`. It has no term for a
second read of a key. -/
theorem signal_stack_realizes_FSM_prekey₁ (P : Finset PartyId)
    (M : S → SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → S → SPComp (Pub × Sst × Sst))
    (hM : ∀ x₀, (M x₀).init = SPComp.bind (SPComp.sample K) fun k => ini k x₀)
    (hini : ∀ k x₀, PureNF (ini k x₀))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (hL : ∀ k x₀, smRealViewK M ini Sch t n ΔFS ΔPCS (k, x₀) = Leff (k, G.pub x₀)) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv W) (R := ROut S W K) M ini hini Sch t n ΔFS
        ΔPCS).withSub (x3dhRealPair (K := K) G))
      (F_SMK₁ M ini Sch t n ΔFS ΔPCS) (chanSim (simProtPair (K := K) G) x3dhFwd)
      (fsmBoundPair₁ G P M ini (fun d => (M d).corruptAdvantage ΔFS ΔPCS) Sch t n ΔFS ΔPCS Leff
        hLeff) := by
  have hR := smRealViewK_pureNF (M := M) hini Sch t n ΔFS ΔPCS
  have hI : ∀ d, SPComp.IsPure (smIdealViewK M ini Sch t n ΔFS ΔPCS d) ∧
      SPComp.NoFail (smIdealViewK M ini Sch t n ΔFS ΔPCS d) := fun d =>
    smIdealView_pureNF (fun k => hini k d) Sch t n ΔFS ΔPCS
  have h := stackPair_realizes₁ G _ _ hR hI
    (x3dhPair_seq_realizesSim₁ G P _ Leff hLeff (fun p => (hR p).2) hL)
  intro ζ Z
  refine (h ζ Z).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun i _ => hopRedK_advantage_le_keyTermK₁ M ini hM hini Sch t n ΔFS
    ΔPCS i _

/-- **The Signal stack with the signed prekey and one transcript per context realizes secure
messaging with corruption, for a layer that reads the datum through the public value outside a
set of bad data** (genuine UC).

The ideal functionality `F_SMK₁ M ini Sch t n ΔFS ΔPCS`, the real world and the simulator
`chanSim (simProtPair G) x3dhFwd` are those of `signal_stack_realizes_FSM_prekey₁`. The layer
`Leff` gives the real view at `(k, x₀)` from `(k, G.pub x₀)` only for data `x₀ ∉ Bad`. The bound
is the gap Diffie–Hellman bound at the oracle reduction through `withPub` of the environment
reduced through the sharing layer of `Sum.elim Leff (smRealViewK …)` and the key layer of
`Sum.inl` (which passes only keys with a public value, so the reduction runs `Leff` only),
`rounds / |K|`, the secure-messaging term `smMemoTermPair₁` with the corruption advantages over
`M x₀`, and `prekeyBadBound Bad` at the number of activations of the environment: the probability
that a signed-prekey secret in `Bad` is drawn in the real or in the simulated run of X3DH. -/
theorem signal_stack_realizes_FSM_prekey_bad₁ (P : Finset PartyId)
    (Bad : S → Prop) [DecidablePred Bad]
    (M : S → SMScheme Sst Pub Rand Wd Ct Leak) (ini : K → S → SPComp (Pub × Sst × Sst))
    (hM : ∀ x₀, (M x₀).init = SPComp.bind (SPComp.sample K) fun k => ini k x₀)
    (hini : ∀ k x₀, PureNF (ini k x₀))
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (hL : ∀ k x₀, ¬ Bad x₀ →
      smRealViewK M ini Sch t n ΔFS ΔPCS (k, x₀) = Leff (k, G.pub x₀)) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv W) (R := ROut S W K) M ini hini Sch t n ΔFS
        ΔPCS).withSub (x3dhRealPair (K := K) G))
      (F_SMK₁ M ini Sch t n ΔFS ΔPCS) (chanSim (simProtPair (K := K) G) x3dhFwd)
      (fun ζ Z => gdhBound G P ((withPub (S := S) (K := K)).reduction
          ((Hybrid.seqCtxR (E := OEv W)
            (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure (Sum.inl p : _ ⊕ (K × S)))
            (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
            ((shareLayer (AE := RAEv W) (R := ROut S W K)
              (Sum.elim Leff (smRealViewK M ini Sch t n ΔFS ΔPCS))
              (fun q => by
                rcases q with q | q
                exacts [hLeff q, (smRealViewK_pureNF hini Sch t n ΔFS ΔPCS q).2])).reduceEnv
              Z))) +
        prekeyBadBound Bad Z.input.rounds + Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
        smMemoTermPair₁ G M ini (fun d => (M d).corruptAdvantage ΔFS ΔPCS) Sch t n ΔFS ΔPCS ζ
          Z) := by
  have hR := smRealViewK_pureNF (M := M) hini Sch t n ΔFS ΔPCS
  have hI : ∀ d, SPComp.IsPure (smIdealViewK M ini Sch t n ΔFS ΔPCS d) ∧
      SPComp.NoFail (smIdealViewK M ini Sch t n ΔFS ΔPCS d) := fun d =>
    smIdealView_pureNF (fun k => hini k d) Sch t n ΔFS ΔPCS
  have h := stackPair_realizes₁ G _ _ hR hI
    (x3dhPair_seq_realizesSim_bad₁ G P Bad _ Leff hLeff (fun p => (hR p).2) hL)
  intro ζ Z
  refine (h ζ Z).trans (add_le_add le_rfl ?_)
  exact Finset.sum_le_sum fun i _ => hopRedK_advantage_le_keyTermK₁ M ini hM hini Sch t n ΔFS
    ΔPCS i _

end StackSM₁

/-! ## The gated ACD ratchet at the signed-prekey pair -/

section ACD

open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.PRPPRF CatCryptCore.Examples.CyclicGroupDDH

variable {S W : Type} [Field S] [Fintype S] [SampleableType W] (GX : DHGroup S W)
  {Gc : Type} [CG : CyclicGroup Gc] [DecidableEq Gc] {Sk : Type} [Fintype Sk] [Nonempty Sk]
  [Inhabited Sk] {RK Sa Wd Ct V : Type} [SampleableType Wd] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [Inhabited RK] [DecidableEq RK] [Fintype Sa] [Nonempty Sa]

/-- **The efficient layer of the gated ACD ratchet at the signed-prekey pair**: at the key `k`
and the public value `w` of the prekey, the real session view of the gated double ratchet over
`dhCKAPre decE (encW w)`, with the corruption answers read through `dhPreOpen`. It reads the
prekey only through its public value. -/
noncomputable def smPreView (decE : Sk → CG.Exp) (encW : W → Gc)
    (R : PRGDef (RK × Gc) (RK × Sa)) (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : Gc → OracleAdv (SMQuery Wd) (SMSchemeAns Gc Ct (Option (SMPartySt (Gc × Sk) RK Sa))) V)
    (t n ΔFS ΔPCS : ℕ) (p : RK × W) : SPComp V :=
  smSessView (acdSM (dhCKAPre decE (encW p.2)) R F D).gateB
    (gateIni (acdIni (Sa := Sa) (dhCKAPre decE (encW p.2))))
    (fun T => (Sch T).mapQueryAnswer id
      (SMSchemeAns.map id id (Option.map (SMPartySt.mapCk dhPreOpen))))
    t n ΔFS ΔPCS (fun _ => false) p.1

omit [SampleableType W] [DecidableEq Gc] [Inhabited RK] [DecidableEq RK] [Fintype Sa]
  [Nonempty Sa] in
/-- The efficient layer never fails. -/
theorem smPreView_noFail (decE : Sk → CG.Exp) (encW : W → Gc)
    (R : PRGDef (RK × Gc) (RK × Sa)) (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : Gc → OracleAdv (SMQuery Wd) (SMSchemeAns Gc Ct (Option (SMPartySt (Gc × Sk) RK Sa))) V)
    (t n ΔFS ΔPCS : ℕ) (p : RK × W) :
    SPComp.NoFail (smPreView decE encW R F D Sch t n ΔFS ΔPCS p) := by
  have hC : PureNF (dhCKAPre decE (encW p.2)).init := by
    simp only [dhCKAPre]
    refine PureNF.bind (pureNF_sample Sk) fun x => ?_
    exact pureNF_pure _
  exact (smSessView_pureNF (fun k => (acdIni_pureNF (C := dhCKAPre decE (encW p.2))
    hC k).bind fun _ => pureNF_pure _)
    _ t n ΔFS ΔPCS _ p.1).2

/-- **The bound of the gated ACD ratchet at the signed-prekey pair** of `x₀` at an adversary `A`
against the ungated scheme: the right-hand side of `sm_dh_corrupt_advantage_le_pair`. -/
noncomputable def smPairBound (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp)
    (R : PRGDef (RK × Gc) (RK × Sa)) (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (ΔFS ΔPCS : ℕ) (x₀ : Sk) (A : SMCorruptAdv (Gc × Sk) Gc RK Sa Wd Ct) : ℝ≥0∞ :=
  (∑ b : Bool, PRFPRNG_Advantage R
      (smcRootRedFirst (dhCKAOf Gc decE) R F D ΔFS ΔPCS b (dhPairInit decE x₀) A.first) +
    FSAEAD_Corrupt_Advantage F D
      (smcFSRed (dhCKAOf Gc decE) R F D ΔFS ΔPCS (PMF.pure (dhPairInit decE x₀)) A.first)) +
  (∑ b : Bool, DDH_Advantage Gc
      (ckaCorruptDDHRedAt decE x₀ ΔFS ΔPCS (smcCKARed (Rand := Sk) R F D b A.later)) +
    8 * c.δ +
    ∑ b : Bool, PRFPRNG_Advantage R
      (smcRootRed (dhCKAOf Gc decE) R F D ΔFS ΔPCS b (PMF.pure (dhPairInit decE x₀)) A.later) +
    FSAEAD_Corrupt_Advantage F D
      (smcFSRed (dhCKAOf Gc decE) R F D ΔFS ΔPCS (PMF.pure (dhPairInit decE x₀)) A.later))

omit [Inhabited RK] in
/-- **The corruption advantage of the gated ACD ratchet at the signed-prekey pair**: the
advantage of `A` is at most `smPairBound` at the gated adversary `A.gateB` read as an adversary of
`sm_corrupt_game`. -/
theorem gateB_corruptAdvantage_le_pair (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (R : PRGDef (RK × Gc) (RK × Sa))
    (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 2 ≤ ΔPCS) (x₀ : Sk) (A : SMSchemeAdv Gc Wd Ct (Option (SMPartySt (Gc × Sk) RK Sa))) :
    (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀)) R F D).gateB.corruptAdvantage
        ΔFS ΔPCS A ≤
      smPairBound decE c R F D ΔFS ΔPCS x₀ A.gateB.toSM := by
  have hg : (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀)) R F D).gateB.corruptAdvantage
      ΔFS ΔPCS A =
      (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀)) R F D).corruptAdvantage ΔFS ΔPCS
        A.gateB := by
    simp only [SMScheme.corruptAdvantage, smSchemeGame_gateB]
  rw [hg, acdSM_corruptAdvantage_eq ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀))
    (J := dhKeyRel Gc decE) ⟨(dhCKAOf_correct Gc decE).key, (dhCKAOf_correct Gc decE).next⟩
    (PMF.pure (dhPairInit decE x₀)) (liftPMF_pure _) (fun i hi => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hi
      subst hi
      rfl)]
  exact sm_dh_corrupt_advantage_le_pair decE c hμ hν R F D hFS hPCS x₀ _

variable [Inhabited S]

omit [Field S] [Fintype S] [DecidableEq Gc] [Fintype RK] [Nonempty RK] [Inhabited RK]
  [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [Inhabited S] in
/-- The keyed initialisation of the gated ACD ratchet at the signed-prekey pair neither touches
the heap nor fails. -/
theorem gateIni_acdIniPair_pureNF (decE : Sk → CG.Exp) (ι : S → Sk) (k : RK) (x₀ : S) :
    PureNF (gateIni (acdIniPair (Sa := Sa) (dhCKAOf Gc decE) (dhPairInit decE (ι x₀))) k) :=
  (acdIni_pureNF (pureNF_pure _) k).bind fun _ => pureNF_pure _

/-- **The Signal stack over the gated double ratchet of ACD at the signed-prekey pair with one
transcript per context realizes secure messaging with corruption** (genuine UC):
`signal_stack_realizes_FSM_prekey₁` at the schemes
`(acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D).gateB`, keyed by the root key
through `gateIni (acdIniPair …)`, for a map `ι` of the X3DH prekey secret to the secret key of the
ratchet and a map `encW` of the X3DH public values to the ratchet group with
`g ^ decE (ι x) = encW (GX.pub x)`.

*Ideal functionality.* `F_SMK₁` at these schemes: the partners of a session completed without
exposure read one ideal view of the gated ratchet at the prekey pair of their datum.

*Real world.* X3DH with the datum behind the ratchet layer with one transcript per context
`smCorruptLayerK₁`, whose first epoch starts from the prekey pair of the responder.

*Simulator.* `chanSim (simProtPair GX) x3dhFwd`.

*Bound.* `fsmBoundPair₁` with the efficient layer `smPreView` and, at each datum `x₀`, the bound
`smPairBound` at `ι x₀` of `sm_dh_corrupt_advantage_le_pair`: the gap Diffie–Hellman bound of
X3DH, `rounds / |RK|`, and PRF-PRNG advantages of the root KDF, FS-AEAD advantages and DDH
advantages of explicit reductions with `8 c.δ`, for `2 ≤ ΔFS` and `2 ≤ ΔPCS`. It has no term for
a second read of a key. -/
theorem signal_stack_realizes_FSM_acd_prekey₁ (P : Finset PartyId) (decE : Sk → CG.Exp)
    (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (ι : S → Sk) (encW : W → Gc)
    (hpub : ∀ x, CG.pow (decE (ι x)) = encW (GX.pub x)) (R : PRGDef (RK × Gc) (RK × Sa))
    (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct)
    (Sch : Gc → OracleAdv (SMQuery Wd) (SMSchemeAns Gc Ct (Option (SMPartySt (Gc × Sk) RK Sa))) V)
    {t n ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv W) (R := ROut S W RK)
        (fun x₀ => (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D).gateB)
        (fun k x₀ => gateIni (acdIniPair (Sa := Sa) (dhCKAOf Gc decE) (dhPairInit decE (ι x₀))) k)
        (gateIni_acdIniPair_pureNF decE ι) Sch t n ΔFS ΔPCS).withSub
        (x3dhRealPair (K := RK) GX))
      (F_SMK₁ (fun x₀ => (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D).gateB)
        (fun k x₀ => gateIni (acdIniPair (Sa := Sa) (dhCKAOf Gc decE) (dhPairInit decE (ι x₀))) k)
        Sch t n ΔFS ΔPCS)
      (chanSim (simProtPair (K := RK) GX) x3dhFwd)
      (fsmBoundPair₁ GX P
        (fun x₀ => (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D).gateB)
        (fun k x₀ => gateIni (acdIniPair (Sa := Sa) (dhCKAOf Gc decE) (dhPairInit decE (ι x₀))) k)
        (fun x₀ A => smPairBound decE c R F D ΔFS ΔPCS (ι x₀) A.gateB.toSM)
        Sch t n ΔFS ΔPCS (smPreView decE encW R F D Sch t n ΔFS ΔPCS)
        (smPreView_noFail decE encW R F D Sch t n ΔFS ΔPCS)) := by
  have hM : ∀ x₀ : S,
      (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D).gateB.init =
        SPComp.bind (SPComp.sample RK) fun k =>
          gateIni (acdIniPair (Sa := Sa) (dhCKAOf Gc decE) (dhPairInit decE (ι x₀))) k := by
    intro x₀
    simp only [SMScheme.gateB]
    rw [acdSM_init_eq _ R F D (SPComp.pure_isPure _), SPComp.bind_assoc]
    rfl
  have hL : ∀ k x₀, smRealViewK
      (fun x₀ => (acdSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D).gateB)
      (fun k x₀ => gateIni (acdIniPair (Sa := Sa) (dhCKAOf Gc decE) (dhPairInit decE (ι x₀))) k)
      Sch t n ΔFS ΔPCS (k, x₀) = smPreView decE encW R F D Sch t n ΔFS ΔPCS (k, GX.pub x₀) := by
    intro k x₀
    rw [smRealViewK, smRealView, smPreView, ← hpub]
    exact smSessView_pair_eq_pre decE R F D Sch t n ΔFS ΔPCS _ (ι x₀) k
  intro ζ Z
  exact (signal_stack_realizes_FSM_prekey₁ GX P _ _ hM (gateIni_acdIniPair_pureNF decE ι) Sch t n
    ΔFS ΔPCS _ (smPreView_noFail decE encW R F D Sch t n ΔFS ΔPCS) hL ζ Z).trans
    (fsmBoundPair₁_mono GX P _ _ (fun x₀ A => gateB_corruptAdvantage_le_pair decE c hμ hν R F D
      hFS hPCS (ι x₀) A) Sch t n ΔFS ΔPCS _ _ ζ Z)

end ACD

end CatCrypt.Crypto.Messaging.SignalStackSMPrekey

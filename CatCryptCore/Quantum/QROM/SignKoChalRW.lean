/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratCoinTable
public import CatCryptCore.Quantum.QROM.StratAbsorb
public import CatCryptCore.Quantum.QROM.SigGameStratNF
public import CatCryptCore.Quantum.QROM.MRGenFinalHIter

/-!
# Facts on the classical challenger of a read and write signer

The state of the classical challenger `chalRW` along a logged run is `foldRW` of the log, a
change of the signer state along a run, the read phase of the verifier against a challenger
that applies the oracle, and a union bound on the acceptance test.

## Main definitions

* `foldRW` — the signer state and the reprogrammed function after the rounds of a log

## Main results

* `run_rwMap`, `rwMap_ops` — the run and the operations of a mapped program
* `viewAcc_loggedStrat_fst`, `viewAcc_loggedStrat_query` — forgetting the log
* `viewAcc_post_le_add` — a union bound on the acceptance test
* `cloop_chalRW_map`, `viewAcc_chalRW_map` — a change of the signer state
* `cloop_chalRW_loggedStrat_fold` — the challenger state along a logged run is `foldRW`
* `trace_cloop_readStrat_read_at`, `viewAcc_chalRW_readStrat_logged` — the reads of the
  verifier at the classical challenger
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)
open CatCrypt.Quantum.QROM.SignProg

noncomputable section

namespace CatCrypt.Quantum.QROM.SignKoChalRW

variable {m n w c a : ℕ} [NeZero n]

variable {d : ℕ} {σ ζ' : Type}

/-- The state of the classical challenger of `sig` from `s₀` and `H` after the rounds of the
log `l`, the newest round first: the signer state and the reprogrammed function. -/
def foldRW (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (H : Fin m → Fin n) :
    List (Fin c) → σ × (Fin m → Fin n)
  | [] => (s₀, H)
  | y :: l => (((sig (foldRW s₀ sig H l).1 y).run (foldRW s₀ sig H l).2).1.1,
      ((sig (foldRW s₀ sig H l).1 y).run (foldRW s₀ sig H l).2).2)

omit [NeZero n] in
/-- The run of a mapped program is the run of the program with its result mapped. -/
theorem run_rwMap {α β : Type} (f : α → β) (p : RWProg m n α) (H : Fin m → Fin n) :
    (rwMap f p).run H = (f (p.run H).1, (p.run H).2) := by
  induction p generalizing H with
  | ret r => rfl
  | read x k ih => simp only [rwMap, RWProg.run, ih]
  | write x v k ih => simp only [rwMap, RWProg.run, ih]

/-- Forgetting the log of a logged environment whose acceptance does not read the log, against
a challenger with a trivial register. -/
theorem viewAcc_loggedStrat_fst {τ : Type} (S : QSys Unit τ (QROMEvent c) (QROMOut a) d)
    (st : τ → QROMEvent c → CPComp d (τ × QROMOut a))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e))
    (Z : QStrat ζ' (QROMEvent c) (QROMOut a) d) (ρ : DensityMatrix d)
    (post : ζ' → CPComp d Bool) :
    viewAcc S ⟨loggedStrat Z, ρ, fun s => post s.1⟩ = viewAcc S ⟨Z, ρ, post⟩ := by
  unfold viewAcc
  rw [qview_eq_cloop S st hS, qview_eq_cloop S st hS]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  rw [← CatCrypt.Quantum.QROM.cloop_loggedStrat_fst st Z Z.rounds Z.init [] S.init]
  simp only [loggedStrat, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- **A union bound on the acceptance test.** If the test `b₁` implies `b₂` or `b₃`, the
acceptance probability of `b₁` after the measurement `out` is at most the sum of those of
`b₂` and `b₃`. -/
theorem viewAcc_post_le_add {Hr τ E O γ : Type} [Fintype Hr] [DecidableEq Hr]
    (S : QSys Hr τ E O d) (Z : QStrat ζ' E O d) (ρ : DensityMatrix d)
    (out : ζ' → CPComp d γ) (b₁ b₂ b₃ : ζ' → γ → Bool)
    (h : ∀ s g, b₁ s g = true → b₂ s g = true ∨ b₃ s g = true) :
    viewAcc S ⟨Z, ρ, fun s => CPComp.qbind (out s) fun g => CPComp.qpure (b₁ s g)⟩ ≤
      viewAcc S ⟨Z, ρ, fun s => CPComp.qbind (out s) fun g => CPComp.qpure (b₂ s g)⟩ +
        viewAcc S ⟨Z, ρ, fun s => CPComp.qbind (out s) fun g => CPComp.qpure (b₃ s g)⟩ := by
  have key : ∀ b : ζ' → γ → Bool,
      viewAcc S ⟨Z, ρ, fun s => CPComp.qbind (out s) fun g => CPComp.qpure (b s g)⟩ =
        (CPComp.qbind (CPComp.qbind (qview S Z) fun s => CPComp.qbind (out s) fun g =>
          CPComp.qpure (s, g)) fun p => CPComp.qpure (b p.1 p.2)).prTrue ρ := by
    intro b
    unfold viewAcc
    simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  rw [key b₁, key b₂, key b₃]
  simp only [← CPComp.bind_eq_qbind, CPComp.prTrue_bind]
  rw [← tsum_add]
  refine tsum_le_tsum fun p => ?_
  have step : ∀ (M : Matrix (Fin d) (Fin d) ℂ), M.PosSemidef →
      ENNReal.ofReal
          (((CPComp.qpure (b₁ p.1 p.2) : CPComp d Bool).toQComp.branch true M).trace.re) ≤
        ENNReal.ofReal
          (((CPComp.qpure (b₂ p.1 p.2) : CPComp d Bool).toQComp.branch true M).trace.re) +
          ENNReal.ofReal
            (((CPComp.qpure (b₃ p.1 p.2) : CPComp d Bool).toQComp.branch true M).trace.re) := by
    intro M hM
    have h0 := _root_.Quantum.trace_re_nonneg_of_psd hM
    have := h p.1 p.2
    cases hb₁ : b₁ p.1 p.2 <;> cases hb₂ : b₂ p.1 p.2 <;> cases hb₃ : b₃ p.1 p.2 <;>
      simp_all [CPComp.toQComp_qpure, qpure_branch_apply]
  exact step _ ((CPComp.toQComp _).branch_psd p ρ.val ρ.psd)

/-- **A change of the signer state along a run.** The run against the classical challenger of
`sig'` from a mapped signer state is the run against the classical challenger of `sig`, with
the signer state mapped by `e`. -/
theorem cloop_chalRW_map {σ' : Type} (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (e : σ → σ') (sig' : σ' → Fin c → RWProg m n (σ' × Fin a)) (Inv : σ → Prop)
    (hInv : ∀ s y H, Inv s → Inv ((sig s y).run H).1.1)
    (hsig : ∀ s y H, Inv s → (sig' (e s) y).run H =
      ((e ((sig s y).run H).1.1, ((sig s y).run H).1.2), ((sig s y).run H).2))
    (Z : QStrat ζ' (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (z : ζ') (s : σ) (Hc : Fin m → Fin n), Inv s →
      cloop (absRWStep (w := w) sig') Z k (z, (e s, Hc)) =
        CPComp.qbind (cloop (absRWStep (w := w) sig) Z k (z, (s, Hc)))
          (fun p => CPComp.qpure (p.1, (e p.2.1, p.2.2))) := by
  intro k
  induction k with
  | zero =>
    intro z s Hc _
    simp only [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro z s Hc hs
    simp only [cloop, CPComp.qbind_assoc]
    refine congrArg _ (funext fun q => ?_)
    obtain ⟨z', ev⟩ := q
    cases ev with
    | query =>
      simp only [absRWStep, chalStep, CPComp.qbind_assoc, CPComp.qpure_qbind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun z'' => ih z'' s Hc hs))
    | round y =>
      simp only [absRWStep, chalStep, hsig s y Hc hs, CPComp.qpure_qbind]
      exact congrArg _ (funext fun z'' => ih z'' _ _ (hInv s y Hc hs))

/-- **The challenger state along a logged run is `foldRW` of the log.** The run of a logged
environment against the classical challenger ends in the state `foldRW` of the log it ends
with. -/
theorem cloop_chalRW_loggedStrat_fold (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (H : Fin m → Fin n) (Z : QStrat ζ' (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (z : ζ') (lg : List (Fin c)),
      cloop (absRWStep (w := w) sig) (loggedStrat Z) k ((z, lg), foldRW s₀ sig H lg) =
        CPComp.qbind (cloop (absRWStep (w := w) sig) (loggedStrat Z) k
            ((z, lg), foldRW s₀ sig H lg))
          (fun p => CPComp.qpure (p.1, foldRW s₀ sig H p.1.2)) := by
  intro k
  induction k with
  | zero =>
    intro z lg
    simp only [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro z lg
    have hN : ∀ s, (loggedStrat Z).next s = CPComp.qbind (Z.next s.1) fun p =>
      CPComp.qpure ((p.1, logEvent s.2 p.2), p.2) := fun _ => rfl
    have hO : ∀ s o, (loggedStrat Z).obs s o =
      CPComp.qbind (Z.obs s.1 o) fun z => CPComp.qpure (z, s.2) := fun _ _ => rfl
    simp only [cloop, hN, hO, CPComp.qbind_assoc, CPComp.qpure_qbind]
    refine congrArg _ (funext fun q => ?_)
    obtain ⟨z', ev⟩ := q
    cases ev with
    | query =>
      simp only [absRWStep, chalStep, logEvent, CPComp.qbind_assoc, CPComp.qpure_qbind]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun z'' => ih z'' lg))
    | round y =>
      simp only [absRWStep, chalStep, logEvent, CPComp.qpure_qbind]
      exact congrArg _ (funext fun z'' => ih z'' (y :: lg))

/-- One activation of the read phase against a challenger whose queries at the state `t` apply
the oracle of `H` and keep `t`. -/
theorem cloop_readStrat_read_succ_at [NeZero w] {γ τ : Type}
    (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a)) (H : Fin m → Fin n) (t : τ)
    (hq : st t .query = CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
      CPComp.qpure (t, QROMOut.done))
    (Z : QStrat ζ' (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ' → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V k : ℕ) (z : ζ') (g : γ)
    (acc : List (Fin n)) :
    (CPComp.qbind (cloop st (readStrat Z out key V) (k + 1) (.read z g acc, t))
        fun s => readPost out test s.1) = CPComp.qbind (readPrep (w := w) (key g acc)) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
        CPComp.qbind (basisMeas _) fun b => CPComp.qbind (cloop st (readStrat Z out key V) k
          (.read z g (acc ++ [valOf m n w b]), t)) fun s => readPost out test s.1 := by
  simp only [cloop, readStrat, readNext, readObs, hq, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- **The read phase reads the oracle at one challenger state.** Against a challenger whose
queries at the state `t` apply the oracle of `H` and keep `t`, `k` reads from the values `acc`
accept with the trace of the input when the test holds at the values `readChain` of `H`. -/
theorem trace_cloop_readStrat_read_at [NeZero w] {γ τ : Type}
    (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a)) (H : Fin m → Fin n) (t : τ)
    (hq : st t .query = CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
      CPComp.qpure (t, QROMOut.done))
    (Z : QStrat ζ' (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ' → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V : ℕ) (z : ζ') (g : γ) :
    ∀ (k : ℕ) (acc : List (Fin n)) (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ),
      ((CPComp.qbind (cloop st (readStrat Z out key V) k (.read z g acc, t)) fun s =>
        readPost out test s.1).toQComp.branch true M).trace =
          M.trace * (if test g (readChain H (key g) k acc) then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro acc M
    simp only [cloop, readPost, readChain, CPComp.qpure_qbind, CPComp.toQComp_qpure]
    by_cases h : test g acc = true <;> simp [h, qpure_branch_apply]
  | succ k ih =>
    intro acc M
    rw [cloop_readStrat_read_succ_at st H t hq]
    refine (trace_readStep H (key g acc) (fun y => CPComp.qbind (cloop st (readStrat Z out key V) k
      (.read z g (acc ++ [y]), t)) fun s => readPost out test s.1) M).trans ?_
    rw [ih (acc ++ [H (key g acc)]), (ketDM _).tr_one]
    simp only [readChain, one_mul]
    rfl

/-- **The reads of the verifier at the classical challenger.** Against the classical challenger,
the logged environment `Z` followed by `V` reads accepts with the probability with which the
logged environment accepts the test at the values `readChain` of the function reprogrammed by
the rounds of its log. -/
theorem viewAcc_chalRW_readStrat_logged [NeZero w] (s₀ : σ)
    (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (H : Fin m → Fin n) {γ : Type} (Z : QStrat ζ' (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : DensityMatrix (m * n * w)) (out : ζ' × List (Fin c) → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V : ℕ) :
    viewAcc (chalRW (w := w) s₀ sig H)
        ⟨readStrat (loggedStrat Z) out key V, ρ, readPost out test⟩ =
      viewAcc (chalRW (w := w) s₀ sig H) ⟨loggedStrat Z, ρ, fun s =>
        CPComp.qbind (out s) fun g =>
          CPComp.qpure (test g (readChain (foldRW s₀ sig H s.2).2 (key g) V []))⟩ := by
  unfold viewAcc
  rw [qview_eq_cloop _ (absRWStep (w := w) sig) (fun _ _ => rfl),
    qview_eq_cloop _ (absRWStep (w := w) sig) (fun _ _ => rfl)]
  have hL : (readStrat (loggedStrat Z) out key V).rounds = Z.rounds + V := rfl
  have hI : (readStrat (loggedStrat Z) out key V).init = .run (Z.init, []) Z.rounds := rfl
  rw [hL, hI, cloop_add, cloop_readStrat_run]
  have hb : cloop (absRWStep (w := w) sig) (loggedStrat Z) Z.rounds
      ((Z.init, []), (chalRW (w := w) s₀ sig H).init) =
      CPComp.qbind (cloop (absRWStep (w := w) sig) (loggedStrat Z) Z.rounds
          ((Z.init, []), (chalRW (w := w) s₀ sig H).init))
        (fun p => CPComp.qpure (p.1, foldRW s₀ sig H p.1.2)) :=
    cloop_chalRW_loggedStrat_fold s₀ sig H Z Z.rounds Z.init []
  rw [hb]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  refine prTrue_qbind_congr_trace _ _ _ (fun p M => ?_) _
  cases V with
  | zero => simp [cloop, readPost, readChain, CPComp.qpure_qbind]
  | succ V =>
    rw [cloop_readStrat_zero_succ, CPComp.qbind_assoc]
    refine trace_toQComp_qbind_congr _ _ _ (fun g M' => ?_) M
    rw [trace_cloop_readStrat_read_at (absRWStep (w := w) sig) (foldRW s₀ sig H p.1.2).2
      (foldRW s₀ sig H p.1.2) rfl (loggedStrat Z) out key test (V + 1) p.1 g (V + 1) [] M']
    by_cases h : test g (readChain (foldRW s₀ sig H p.1.2).2 (key g) (V + 1) []) = true <;>
      simp [h, qpure_branch_apply]

/-- **A change of the signer state.** Two classical challengers whose signer programs agree
through a map `e` of states, on an invariant that the runs keep, give the same acceptance
probability to every environment. -/
theorem viewAcc_chalRW_map {σ' : Type} (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (e : σ → σ') (sig' : σ' → Fin c → RWProg m n (σ' × Fin a)) (Inv : σ → Prop)
    (h0 : Inv s₀) (hInv : ∀ s y H, Inv s → Inv ((sig s y).run H).1.1)
    (hsig : ∀ s y H, Inv s → (sig' (e s) y).run H =
      ((e ((sig s y).run H).1.1, ((sig s y).run H).1.2), ((sig s y).run H).2))
    (H : Fin m → Fin n) (G : QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (chalRW (w := w) s₀ sig H) G = viewAcc (chalRW (w := w) (e s₀) sig' H) G := by
  obtain ⟨Z, ρ, post⟩ := G
  unfold viewAcc
  rw [qview_eq_cloop (chalRW (w := w) s₀ sig H) (absRWStep (w := w) sig) (fun _ _ => rfl),
    qview_eq_cloop (chalRW (w := w) (e s₀) sig' H) (absRWStep (w := w) sig') (fun _ _ => rfl)]
  have hb : cloop (absRWStep (w := w) sig') Z Z.rounds
      (Z.init, (chalRW (w := w) (e s₀) sig' H).init) =
      CPComp.qbind (cloop (absRWStep (w := w) sig) Z Z.rounds
          (Z.init, (chalRW (w := w) s₀ sig H).init))
        (fun p => CPComp.qpure (p.1, (e p.2.1, p.2.2))) :=
    cloop_chalRW_map sig e sig' Inv hInv hsig Z Z.rounds Z.init s₀ H h0
  rw [hb]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]

omit [NeZero n] in
/-- The operations of a mapped program are those of the program. -/
theorem rwMap_ops {α β : Type} (f : α → β) (p : RWProg m n α) : (rwMap f p).ops = p.ops := by
  induction p with
  | ret r => rfl
  | read x k ih => simp only [rwMap, RWProg.ops, ih]
  | write x v k ih => simp only [rwMap, RWProg.ops, ih]

/-- **A logged environment that issues only queries keeps its log**: its run is the run of the
environment with the log beside the final state. -/
theorem cloop_loggedStrat_query {τ : Type} (st : τ → QROMEvent c → CPComp d (τ × QROMOut a))
    (Z : QStrat ζ' (QROMEvent c) (QROMOut a) d)
    (hq : ∀ z, Z.next z = CPComp.qbind (Z.next z) fun p => CPComp.qpure (p.1, QROMEvent.query)) :
    ∀ (j : ℕ) (z : ζ') (lg : List (Fin c)) (t : τ),
      cloop st (loggedStrat Z) j ((z, lg), t) =
        CPComp.qbind (cloop st Z j (z, t)) fun p => CPComp.qpure ((p.1, lg), p.2) := by
  have hN : ∀ s, (loggedStrat Z).next s = CPComp.qbind (Z.next s.1) fun p =>
      CPComp.qpure ((p.1, logEvent s.2 p.2), p.2) := fun _ => rfl
  have hO : ∀ s o, (loggedStrat Z).obs s o =
      CPComp.qbind (Z.obs s.1 o) fun z => CPComp.qpure (z, s.2) := fun _ _ => rfl
  have hk : ∀ (z : ζ') {β : Type} (K : ζ' × QROMEvent c → CPComp d β),
      CPComp.qbind (Z.next z) K = CPComp.qbind (Z.next z) fun p => K (p.1, .query) := by
    intro z β K
    conv_lhs => rw [hq z]
    simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  intro j
  induction j with
  | zero => intro z lg t; simp only [cloop, CPComp.qpure_qbind]
  | succ j ih =>
    intro z lg t
    simp only [cloop, hN, hO, CPComp.qbind_assoc, CPComp.qpure_qbind]
    refine (hk _ _).trans (Eq.trans ?_ (hk _ _).symm)
    refine congrArg _ (funext fun p => ?_)
    simp only [logEvent, ih]

/-- The acceptance of a logged environment that issues only queries is its acceptance at the
empty log. -/
theorem viewAcc_loggedStrat_query {τ : Type} (S : QSys Unit τ (QROMEvent c) (QROMOut a) d)
    (st : τ → QROMEvent c → CPComp d (τ × QROMOut a))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e))
    (Z : QStrat ζ' (QROMEvent c) (QROMOut a) d)
    (hq : ∀ z, Z.next z = CPComp.qbind (Z.next z) fun p => CPComp.qpure (p.1, QROMEvent.query))
    (ρ : DensityMatrix d) (post : ζ' × List (Fin c) → CPComp d Bool) :
    viewAcc S ⟨loggedStrat Z, ρ, post⟩ = viewAcc S ⟨Z, ρ, fun z => post (z, [])⟩ := by
  unfold viewAcc
  rw [qview_eq_cloop _ st hS, qview_eq_cloop _ st hS]
  rw [show (loggedStrat Z).init = (Z.init, []) from rfl,
    show (loggedStrat Z).rounds = Z.rounds from rfl,
    cloop_loggedStrat_query st Z hq]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]


end CatCrypt.Quantum.QROM.SignKoChalRW

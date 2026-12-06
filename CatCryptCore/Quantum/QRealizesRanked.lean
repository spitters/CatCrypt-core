/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesPow
public import CatCryptCore.Quantum.QOTPInsecure

/-!
# Quantum instances addressed by an index

The instances of a quantum reactive system `X` addressed by an index of a type `ι` are the
`n + 1` parallel instances `QSysObj.pow X n` behind a classical router: the router keeps the
list of the indices seen and sends an event at the index `i` to the instance whose rank is the
position of `i` in that list. The room `n + 1` is a parameter. An environment with at most
`n + 1` activations addresses at most `n + 1` indices, so its view does not depend on the room
once the room covers its activations. For each environment this gives the bound of Theorem 13
of D. Unruh, *Universally Composable Quantum Multi-Party Computation* (EUROCRYPT 2010), at
every room that covers its activations.

## Main definitions

* `SumPow.inj`, `SumPow.out`: an event at the instance of a rank, and an output without its tag.
* `rankSim`: the router by rank, a classical simulator.
* `QSysObj.ranked`: the instances of a system addressed by an index, with room for `n + 1`.

## Main results

* `QRealizesQB.ranked`: if `X` realizes `X'`, the instances of `X` addressed by an index realize
  those of `X'`, at a fixed room.
* `qviewQ_ranked_mono`: room for more instances than the environment has activations does not
  change the view.
* `QRealizesQB.ranked_rounds`: the bound against an environment at every room that covers its
  activations is `powBound` at the number of its activations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open CatCrypt.Crypto.UCTransport (QSysObj)
open CatCrypt.Quantum.QOTPInsecure (padMem qviewQ_padMem)
open scoped ENNReal

/-! ## Classical simulators -/

section Classical

variable {σ E O EG OG : Type} {d : ℕ}

/-- The classical simulator with the one-point register: it translates a real event by the
function `pre` and an ideal output by the function `post`, and leaves the registers unchanged. -/
noncomputable def QSimQ.classical (init : σ) (pre : σ → E → σ × EG) (post : σ → OG → σ × O) :
    QSimQ Unit σ E O EG OG d where
  init := init
  initReg := ()
  pre s e := SubInstrument.pure (pre s e)
  post s o := SubInstrument.pure (post s o)

variable {H K : Type} [Fintype H] [Fintype K] {τ ζ : Type}

/-- The choice of the next event by an environment that absorbs a classical simulator. -/
theorem QSimQ.classical_absorb_next (init : σ) (pre : σ → E → σ × EG) (post : σ → OG → σ × O)
    (Z : QStratQ K ζ E O d) (c : ζ × σ) :
    ((QSimQ.classical init pre post).absorb Z).next c =
      (placeLeft K Unit (Z.next c.1)).bind fun a =>
        SubInstrument.pure ((a.1, (pre c.2 a.2).1), (pre c.2 a.2).2) := by
  simp only [QSimQ.absorb, QSimQ.classical, placeRight, SubInstrument.frame_pure, relabel_pure,
    SubInstrument.pure_bind]

/-- The observation of an output by an environment that absorbs a classical simulator. -/
theorem QSimQ.classical_absorb_obs (init : σ) (pre : σ → E → σ × EG) (post : σ → OG → σ × O)
    (Z : QStratQ K ζ E O d) (c : ζ × σ) (og : OG) :
    ((QSimQ.classical init pre post).absorb Z).obs c og =
      (placeLeft K Unit (Z.obs c.1 (post c.2 og).2)).bind fun z =>
        SubInstrument.pure (z, (post c.2 og).1) := by
  simp only [QSimQ.absorb, QSimQ.classical, placeRight, SubInstrument.frame_pure, relabel_pure,
    SubInstrument.pure_bind]

/-- Two classical simulators with the same translation of outputs give the same joint run for
`k` activations from a simulator state `s` with `P k s`, when their translations of events
agree at the states with `P (k + 1)` and the translations send `P (k + 1)` to `P k` and keep
`P k`. -/
theorem qloopQ_classical_absorb_congr (Y : QSys H τ EG OG d) (Z : QStratQ K ζ E O d) (init : σ)
    (pre₁ pre₂ : σ → E → σ × EG) (post : σ → OG → σ × O) (P : ℕ → σ → Prop)
    (hpre : ∀ k s e, P (k + 1) s → pre₁ s e = pre₂ s e)
    (hstep : ∀ k s e, P (k + 1) s → P k (pre₂ s e).1)
    (hpost : ∀ k s o, P k s → P k (post s o).1) (k : ℕ) (z : ζ) (s : σ) (y : τ) (hs : P k s) :
    qloopQ Y ((QSimQ.classical init pre₁ post).absorb Z) k ((z, s), y) =
      qloopQ Y ((QSimQ.classical init pre₂ post).absorb Z) k ((z, s), y) := by
  induction k generalizing z s y with
  | zero => simp only [qloopQ]
  | succ k ih =>
    have hp : ∀ e, pre₁ s e = pre₂ s e := fun e => hpre k s e hs
    simp only [qloopQ, QSimQ.classical_absorb_next, QSimQ.classical_absorb_obs, hp, envPlace_bind,
      envPlace_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      ih _ _ _ (hpost k _ _ (hstep k s _ hs))]

/-- Two classical simulators that agree as in `qloopQ_classical_absorb_congr` for the
activations of the environment `Z` give the same view of `Z`. -/
theorem qviewQ_classical_absorb_congr [DecidableEq H] [DecidableEq K] (Y : QSys H τ EG OG d)
    (Z : QStratQ K ζ E O d) (init : σ) (pre₁ pre₂ : σ → E → σ × EG) (post : σ → OG → σ × O)
    (P : ℕ → σ → Prop) (h0 : P Z.rounds init)
    (hpre : ∀ k s e, P (k + 1) s → pre₁ s e = pre₂ s e)
    (hstep : ∀ k s e, P (k + 1) s → P k (pre₂ s e).1)
    (hpost : ∀ k s o, P k s → P k (post s o).1) :
    qviewQ Y ((QSimQ.classical init pre₁ post).absorb Z) =
      qviewQ Y ((QSimQ.classical init pre₂ post).absorb Z) :=
  congrArg (fun L : SubInstrument ((Fin d × H) × (K × Unit)) ((Fin d × H) × (K × Unit))
      ((ζ × σ) × τ) => (appendBasis Y.initReg).bind fun _ =>
        (appendBasis (Z.initReg, ())).bind fun _ => L.bind fun c =>
          discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1)
    (qloopQ_classical_absorb_congr Y Z init pre₁ pre₂ post P hpre hstep hpost Z.rounds Z.init
      init Y.init h0)

end Classical

variable {E O : Type} {d : ℕ}

/-! ## The router by rank -/

/-- The event `e` at the instance of rank `i` among `n + 1` instances; a rank above `n` is sent
to the instance `0`. -/
def SumPow.inj {E : Type} : (n : ℕ) → ℕ → E → SumPow E n
  | 0, _, e => e
  | n + 1, i, e => if i = n + 1 then .inr e else .inl (SumPow.inj n i e)

/-- The output of `n + 1` instances without its instance tag. -/
def SumPow.out {O : Type} : (n : ℕ) → SumPow O n → O
  | 0, o => o
  | n + 1, .inl x => SumPow.out n x
  | _ + 1, .inr o => o

example (e : ℕ) : SumPow.inj 1 0 e = .inl e := rfl
example (e : ℕ) : SumPow.inj 1 1 e = .inr e := rfl
example (e : ℕ) : SumPow.inj 2 1 e = .inl (.inr e) := rfl

/-- The router by rank: a classical simulator whose state is the list of the indices seen. An
event at the index `i` goes to the instance whose rank is the position of `i` in that list;
an index beyond the `n + 1` instances is answered by the idle event. -/
noncomputable def rankSim (ι : Type) [DecidableEq ι] (idle : E) (n : ℕ) :
    QSimQ Unit (List ι) (ι × E) O (SumPow E n) (SumPow O n) d :=
  QSimQ.classical []
    (fun l x => (if x.1 ∈ l then l else l ++ [x.1],
      if l.idxOf x.1 ≤ n then SumPow.inj n (l.idxOf x.1) x.2 else SumPow.idle idle n))
    (fun l o => (l, SumPow.out n o))

/-- The router by rank with room for `n + 1` indices in front of the parallel composition of
`n + 1` instances and one more system, which it never addresses. -/
noncomputable def rankSimInl (ι : Type) [DecidableEq ι] (idle : E) (n : ℕ) :
    QSimQ Unit (List ι) (ι × E) O (SumPow E n ⊕ E) (SumPow O n ⊕ O) d :=
  QSimQ.classical []
    (fun l x => (if x.1 ∈ l then l else l ++ [x.1],
      .inl (if l.idxOf x.1 ≤ n then SumPow.inj n (l.idxOf x.1) x.2 else SumPow.idle idle n)))
    (fun l o => (l, SumPow.out (n + 1) o))

/-- The instances of `X` addressed by an index of `ι`, with room for `n + 1` distinct indices:
`QSysObj.pow X n` behind the router by rank. -/
noncomputable def QSysObj.ranked (X : QSysObj E O d) (ι : Type) [DecidableEq ι] (idle : E)
    (n : ℕ) : QSysObj (ι × E) O d :=
  (rankSim (O := O) (d := d) ι idle n).toQEnvPullbackQ.map (QSysObj.pow X n)

/-- **Quantum instances by rank.** If `X` realizes `X'` with bound `b`, both idle at `idle`,
the instances of `X` addressed by `ι` realize those of `X'` with `powBound` at the environment
that absorbs the router. -/
theorem QRealizesQB.ranked {X X' : QSysObj E O d} (ι : Type) [DecidableEq ι] (idle : E)
    {o o' : O} (hX : X.sys.IdleAt idle o) (hX' : X'.sys.IdleAt idle o')
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQB X.sys X'.sys b) (n : ℕ) :
    QRealizesQB (QSysObj.ranked X ι idle n).sys (QSysObj.ranked X' ι idle n).sys fun K _ _ ζ Z =>
      powBound X X' idle b n (K × Unit) (ζ × List ι) ((rankSim ι idle n).absorb Z) :=
  (rankSim (O := O) (d := d) ι idle n).toQEnvPullbackQ.realizes_map trivial trivial
    (QRealizesQB.pow idle hX hX' h n)

/-! ## The room does not matter beyond the activations -/

section Room

variable {H H' K : Type} [Fintype H] [Fintype H'] [Fintype K]
variable {τ υ ζ ι : Type} [DecidableEq ι]

/-- The router with room `n + 1` in front of the instances `Y` and one more system `X` that it
never addresses gives the view of the router in front of `Y`. -/
theorem qviewQ_rankSimInl [DecidableEq H] [DecidableEq H'] [DecidableEq K] {n : ℕ}
    (Y : QSys H τ (SumPow E n) (SumPow O n) d) (X : QSys H' υ E O d) (idle : E)
    {o : SumPow O n} (hY : Y.IdleAt (SumPow.idle idle n) o) (Z : QStratQ K ζ (ι × E) O d) :
    qviewQ ((rankSimInl ι idle n).attachQ (Y.par X)) Z =
      qviewQ ((rankSim ι idle n).attachQ Y) Z := by
  have hLb : ∀ {α β : Type} (p : SubInstrument (Fin d × (K × Unit)) (Fin d × (K × Unit)) α)
      (k : α → SubInstrument (Fin d × (K × Unit)) (Fin d × (K × Unit)) β),
      placeLeft (K × Unit) H' (p.bind k) =
        (placeLeft (K × Unit) H' p).bind fun a => placeLeft (K × Unit) H' (k a) := by
    intros
    simp only [placeLeft, SubInstrument.frame_bind, relabel_bind]
  have hLp : ∀ {α : Type} (a : α), placeLeft (K × Unit) H'
      (SubInstrument.pure a : SubInstrument (Fin d × (K × Unit)) (Fin d × (K × Unit)) α) =
        SubInstrument.pure a := by
    intros
    simp only [placeLeft, SubInstrument.frame_pure, relabel_pure]
  have hRp : ∀ {B C : Type} [Fintype B] [Fintype C] {α : Type} (a : α),
      placeRight B C (SubInstrument.pure a : SubInstrument (Fin d × C) (Fin d × C) α) =
        SubInstrument.pure a := by
    intros
    simp only [placeRight, SubInstrument.frame_pure, relabel_pure]
  have hrl : ∀ {α : Type}
      (q : SubInstrument (Fin d × ((K × Unit) × H')) (Fin d × ((K × Unit) × H')) α),
      relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.refl ((K × Unit) × H'))) q = q :=
    fun q => relabel_of_forall_eq _ (fun _ => rfl) q
  have hpar : qviewQ (Y.par X) ((rankSimInl ι idle n).absorb Z) =
      (qviewQ Y ((QSys.parSimL (SumPow O n) X (SumPow.idle idle n)).absorb
        ((rankSimInl ι idle n).absorb Z))).bind fun c => SubInstrument.pure c.1 :=
    (QSys.parLeft (SumPow O n) X (SumPow.idle idle n)).view_map
      (X := { H := H, τ := τ, sys := Y }) ⟨o, hY⟩ ((rankSimInl ι idle n).absorb Z)
  have hiso := qviewQ_iso Y (padMem ((rankSim ι idle n).absorb Z) H' X.initReg)
    ((QSys.parSimL (SumPow O n) X (SumPow.idle idle n)).absorb ((rankSimInl ι idle n).absorb Z))
    (Equiv.refl _) (fun c => (c, (X.init, none))) rfl rfl rfl
    (fun c => by
      simp only [padMem, rankSim, rankSimInl, QSimQ.classical, QSimQ.absorb,
        QSys.parSimL, hrl, hLb, hLp, hRp, SubInstrument.bind_assoc, SubInstrument.pure_bind,
        Sum.elim_inl])
    (fun c og => by
      simp only [padMem, rankSim, rankSimInl, QSimQ.classical, QSimQ.absorb,
        QSys.parSimL, hrl, hLb, hLp, hRp, SubInstrument.bind_assoc, SubInstrument.pure_bind,
        Option.elim_none, SumPow.out])
  have key := congrArg (fun v => v.bind fun c => SubInstrument.pure (A := Fin d) c.1.1) hiso
  have h2 := congrArg (fun v => v.bind fun c => SubInstrument.pure (A := Fin d) c.1) hpar
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, qviewQ_padMem] at key h2
  refine (QSimQ.qviewQ_attachQ _ _ Z).trans (Eq.trans ?_ (QSimQ.qviewQ_attachQ _ _ Z).symm)
  exact h2.trans key.symm

end Room

/-- Room for one more instance does not change the view of an environment with at most `n + 1`
activations. -/
theorem qviewQ_ranked_succ (X : QSysObj E O d) (ι : Type) [DecidableEq ι] (idle : E) {o : O}
    (hX : X.sys.IdleAt idle o) {K ζ : Type} [Fintype K] [DecidableEq K]
    (Z : QStratQ K ζ (ι × E) O d) {n : ℕ} (hn : Z.rounds ≤ n + 1) :
    qviewQ (QSysObj.ranked X ι idle n).sys Z = qviewQ (QSysObj.ranked X ι idle (n + 1)).sys Z := by
  obtain ⟨o', hY⟩ := QSysObj.pow_idleAt X idle hX n
  change qviewQ ((rankSim ι idle n).attachQ (QSysObj.pow X n).sys) Z =
    qviewQ ((QSimQ.classical (EG := SumPow E n ⊕ E) (OG := SumPow O n ⊕ O) []
      (fun (l : List ι) (x : ι × E) => (if x.1 ∈ l then l else l ++ [x.1],
        if l.idxOf x.1 ≤ n + 1 then SumPow.inj (n + 1) (l.idxOf x.1) x.2
        else SumPow.idle idle (n + 1)))
      (fun (l : List ι) o => (l, SumPow.out (n + 1) o))).attachQ
        ((QSysObj.pow X n).sys.par X.sys)) Z
  refine (qviewQ_rankSimInl (QSysObj.pow X n).sys X.sys idle hY Z).symm.trans ?_
  refine (QSimQ.qviewQ_attachQ _ _ Z).trans (Eq.trans ?_ (QSimQ.qviewQ_attachQ _ _ Z).symm)
  refine congrArg (fun v => v.bind fun c => SubInstrument.pure (A := Fin d) c.1)
    (qviewQ_classical_absorb_congr ((QSysObj.pow X n).sys.par X.sys) Z ([] : List ι) _ _ _
      (fun k l => l.length + k ≤ n + 1)
      (by simpa only [List.length_nil, zero_add] using hn) ?_ ?_ ?_).symm
  · intro k l x hl
    have h := List.idxOf_le_length (a := x.1) (l := l)
    have h1 : l.idxOf x.1 ≤ n := by omega
    have h2 : ¬ l.idxOf x.1 = n + 1 := by omega
    simp [SumPow.inj, h1, Nat.le_succ_of_le h1, h2]
  · intro k l x hl
    grind
  · intro k l o hl
    exact hl

/-- **Room for more instances does not change the view.** An environment with at most `n + 1`
activations addresses at most `n + 1` distinct indices, so its view against the instances with
room for `n + 1` indices is its view with room for `m + 1 ≥ n + 1`. -/
theorem qviewQ_ranked_mono (X : QSysObj E O d) (ι : Type) [DecidableEq ι] (idle : E) {o : O}
    (hX : X.sys.IdleAt idle o) {K ζ : Type} [Fintype K] [DecidableEq K]
    (Z : QStratQ K ζ (ι × E) O d) {n m : ℕ} (hn : Z.rounds ≤ n + 1) (hm : n ≤ m) :
    qviewQ (QSysObj.ranked X ι idle n).sys Z = qviewQ (QSysObj.ranked X ι idle m).sys Z := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih => exact ih.trans (qviewQ_ranked_succ X ι idle hX Z (by omega))

/-- **A number of quantum instances chosen by the environment.** Against an environment `Z`, the
instances with room for as many indices as `Z` has activations are within `powBound`; by
`qviewQ_ranked_mono` these views are those against the instances with any larger room. -/
theorem QRealizesQB.ranked_rounds {X X' : QSysObj E O d} (ι : Type) [DecidableEq ι] (idle : E)
    {o o' : O} (hX : X.sys.IdleAt idle o) (hX' : X'.sys.IdleAt idle o')
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQB X.sys X'.sys b) {K ζ : Type} [Fintype K] [DecidableEq K]
    (Z : QStratQ K ζ (ι × E) O d) (m : ℕ) (hm : Z.rounds ≤ m + 1) :
    cpDist (qviewQ (QSysObj.ranked X ι idle m).sys Z) (qviewQ (QSysObj.ranked X' ι idle m).sys Z) ≤
      powBound X X' idle b (Z.rounds - 1) (K × Unit) (ζ × List ι)
        ((rankSim ι idle (Z.rounds - 1)).absorb Z) := by
  rw [← qviewQ_ranked_mono X ι idle hX Z (n := Z.rounds - 1) (by omega) (by omega),
    ← qviewQ_ranked_mono X' ι idle hX' Z (n := Z.rounds - 1) (by omega) (by omega)]
  exact QRealizesQB.ranked ι idle hX hX' h (Z.rounds - 1) K ζ Z

end CatCrypt.Quantum.ReactiveUC

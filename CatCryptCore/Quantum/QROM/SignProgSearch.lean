/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.AdaptiveReprogramFiber

/-!
# Signer programs with a counter search

A signer program over the compressed oracle (`SearchProg`) has the nodes of `SignProg` (read,
write, a sampled attempt at one point) and a search node: draw `ω` from a law `μ`, obtain the
oracle values at the points of a duplicate-free list `pts ω` in order and stop at the first
value that passes a public test `acc` (`grindSign` / `grindProg`), then continue with `ω`,
the index of the accepted point and its value. This is the signer of a Fiat-Shamir signature
that grinds a counter: the points of the counters are determined by one fresh sample, so they
are charged as one fibre and not one by one. A deferred attempt (`attemptD`) draws `ω`, runs
a read program `pre ω` and then obtains the value at a point `pt ω b` that depends on the result
`b` of the reads; it is charged once for a fibre `fib ω` that contains the point and that
`pre ω` does not touch. A deferred attempt at a family (`attemptL`) draws `ω`, runs `pre ω` and
obtains the values at all points of an injective family `pts ω b` of `L` points inside one
fibre `fib ω`; it is charged once, as a deferred attempt, whatever `L` is.

A program carries three counts of reprogramming charges on a path: its attempts (`attCount`),
each charged `2 √(N εa)` for a law under which every point has probability at most `εa`, its
searches (`searchCount`), each charged `2 √(N εs)` for a law under which every point lies in
the list with probability at most `εs` (`sidistOn_grind_le`), and its deferred attempts
(`defCount`), each charged `2 √(N εd)` for a law under which every point lies in the fibre with
probability at most `εd` (`sidistOn_defAtt_le`). The length of the lists and the operations of
the read programs enter only the number of operations `ops`, which bounds the weight of the
database under the root.

## Main definitions

* `SearchProg` — signer programs with attempts, counter searches and deferred attempts
* `SearchProg.attCount`, `SearchProg.searchCount`, `SearchProg.defCount` — the charges of a
  program
* `defAtt` — the deferred attempt with an obtain step `obt` at a point
* `obtAll`, `defAttL` — the obtain step at every point of a family and the deferred attempt
  at a family
* `SignProg.toSearch` — a signer program with attempts as a program with searches
* `BindSwap W q` — running `W` before `q` is running `q` before `W`

## Main results

* `sidistOn_defAtt_le` — the reading and the programming deferred attempts are within `2 √(N εd)`
* `obtAll_agree`, `sidistOn_defAttL_le` — the same at an injective family of points inside the
  fibre, charged once
* `SearchProg.exec_sidistOn_le` — the runs of a program with reading and with programming
  nodes are within `attCount · 2 √((N + ops) εa) + searchCount · 2 √((N + ops) εs) +
  defCount · 2 √((N + ops) εd)`
* `SearchProg.exec_mapsSupp` — a run adds at most `ops` non-`⊥` entries
* `searchSignSys`, `searchProgSys` — the reading and the programming challengers of a signer
  program with searches
* `searchSignToProg_le` — the acceptance probabilities of an environment against the two
  challengers differ by at most `Ψa s₀ · 2 √((T + Φ s₀) εa) + Ψs s₀ · 2 √((T + Φ s₀) εs) +
  Ψd s₀ · 2 √((T + Φ s₀) εd)`
* `SignProg.exec_toSearch`, `searchSignSys_toSearch`, `searchProgSys_toSearch` — a signer
  program with attempts runs as its image among the programs with searches
* `bindSwap_writeOp_readOp`, `bindSwap_writeOp_writeOp` — a write commutes with a read and a
  write at another entry (`BindSwap`)
* `bindSwap_readAt`, `bindSwap_progAt`, `bindSwap_obtAll`, `RWProg.bindSwap_exec`,
  `bindSwap_defAttL` — a write at `x` commutes with reading and programming obtain steps at
  points other than `x`, with a read program that avoids `x` and with a deferred attempt at a
  family of points other than `x`

## References

* [Grilo, Hövelmanns, Hülsing, Majenz — Tight Adaptive Reprogramming in the QROM,
  ASIACRYPT 2021], Proposition 1
* [Kosuge, Xagawa — ePrint 2025/1999, IACR CiC 3(3)]: EUF-CMA of TC-in-the-Head signatures
  with rejection sampling and grinding in the QROM
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel
open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_bind frameLeft_pure)
open CatCrypt.Crypto.UCMonad.DiamondNorm
open UCMonad.QuantumUC

namespace CatCrypt.Quantum.QROM

/-! ## Read programs outside a fibre -/

namespace RWProg

variable {m n : ℕ} {β : Type}

/-- Every read and every write of the program is at a point outside `F`. -/
def Avoids (F : Finset (Fin m)) : RWProg m n β → Prop
  | ret _ => True
  | read x k => x ∉ F ∧ ∀ v, (k v).Avoids F
  | write x _ k => x ∉ F ∧ k.Avoids F

variable [NeZero n]

/-- A program returns a value on some path. -/
theorem nonempty (p : RWProg m n β) : Nonempty β := by
  induction p with
  | ret a => exact ⟨a⟩
  | read x k ih => exact ih 0
  | write x v k ih => exact ih

/-- The run of a program on the joint register adds at most its number of operations to the
weight of the database. -/
theorem exec_frameLeft_mapsSupp {d : ℕ} (p : RWProg m n β) (N : ℕ) :
    MapsSupp (p.exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d)))
      (Prod.snd ⁻¹' dbLe m n N) (fun _ => Prod.snd ⁻¹' dbLe m n (N + p.ops)) := by
  induction p generalizing N with
  | ret a => exact mapsSupp_pure a _
  | read x k ih =>
    rw [RWProg.exec]
    refine MapsSupp.bind' (readOp_mapsSupp x N) fun c =>
      MapsSupp.mono_right (ih (truncEntry n c) (N + 1)) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ (truncEntry n c))
    simp only [RWProg.ops]
    omega
  | write x v k ih =>
    rw [RWProg.exec]
    refine MapsSupp.bind' (writeOp_mapsSupp x v N) fun _ =>
      MapsSupp.mono_right (ih (N + 1)) fun _ => Set.preimage_mono (dbLe_mono ?_)
    simp only [RWProg.ops]
    omega

end RWProg

section Deferred

variable {m n : ℕ}

/-- Conjugation by an operator that commutes with a projector commutes with the compression by
the projector. -/
theorem conj_projOff_of_comm {X : Type} [Fintype X] [DecidableEq X] (S : Set X)
    (K M : Matrix X X ℂ) (hK : K * projOff S = projOff S * K) :
    K * (projOff S * M * projOff S) * Kᴴ = projOff S * (K * M * Kᴴ) * projOff S := by
  have hc' := congrArg conjTranspose hK
  rw [conjTranspose_mul, conjTranspose_mul, projOff_conjTranspose] at hc'
  simp only [Matrix.mul_assoc]
  rw [hc', ← Matrix.mul_assoc K (projOff S), hK, Matrix.mul_assoc]

/-- A sequencing with finitely many intermediate outcomes whose parts commute with the
compression by `Q` commutes with the compression by `Q`. -/
theorem bind_branch_conj {X α γ : Type} [Fintype X] [Finite α] (Q : Matrix X X ℂ)
    (s : SubInstrument X X α) (k : α → SubInstrument X X γ)
    (hs : ∀ a M, s.branch a (Q * M * Q) = Q * s.branch a M * Q) (c : γ)
    (hk : ∀ a M, (k a).branch c (Q * M * Q) = Q * (k a).branch c M * Q) (M : Matrix X X ℂ) :
    (s.bind k).branch c (Q * M * Q) = Q * (s.bind k).branch c M * Q := by
  have := Fintype.ofFinite α
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply,
    tsum_fintype, tsum_fintype, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [hs, hk]

variable [NeZero n]

/-- A read at a point outside `F` commutes with the compression to the fibre of `F`. -/
theorem readOp_branch_fiberSet (d : ℕ) (x : Fin m) (F : Finset (Fin m)) (hx : x ∉ F)
    (c : Fin (n + 1)) (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (frameLeft (readOp x) (Fin d)).branch c
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) =
      projOff (fiberSet (n := n) d F) * (frameLeft (readOp x) (Fin d)).branch c M *
        projOff (fiberSet (n := n) d F) := by
  rw [readOp, frameLeft_ofKraus]
  simp only [DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply]
  exact conj_projOff_of_comm _ _ _ (liftL_readK_mul_projOff_fiberSet d x c F hx)

/-- A write at a point outside `F` commutes with the compression to the fibre of `F`. -/
theorem writeOp_branch_fiberSet (d : ℕ) (x : Fin m) (v : Fin n) (F : Finset (Fin m))
    (hx : x ∉ F) (c : Unit)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (frameLeft (writeOp x v) (Fin d)).branch c
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) =
      projOff (fiberSet (n := n) d F) * (frameLeft (writeOp x v) (Fin d)).branch c M *
        projOff (fiberSet (n := n) d F) := by
  rw [writeOp, frameLeft_bind]
  simp only [frameLeft_pure, frameLeft_ofKraus, ofKraus_bind_pure_branch, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · exact conj_projOff_of_comm _ _ _ (liftL_writeK_mul_projOff_fiberSet d x v u F hx)
  · grind

/-- **A program outside the fibre commutes with the fibre projector.** The run of a read
program whose reads and writes avoid `F` commutes with the compression to the databases whose
entries on `F` are `⊥`. -/
theorem RWProg.exec_branch_fiberSet {β : Type} (d : ℕ) (F : Finset (Fin m))
    (p : RWProg m n β) (hp : p.Avoids F) (b : β)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (p.exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).branch b
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) =
      projOff (fiberSet (n := n) d F) *
        (p.exec (fun x => frameLeft (readOp x) (Fin d))
          (fun x v => frameLeft (writeOp x v) (Fin d))).branch b M *
        projOff (fiberSet (n := n) d F) := by
  classical
  induction p generalizing M with
  | ret a =>
    rw [RWProg.exec]
    by_cases h : b = a
    · subst h
      simp
    · simp [SubInstrument.branch_pure_of_ne h]
  | read x k ih =>
    rw [RWProg.exec]
    exact bind_branch_conj _ _ _ (readOp_branch_fiberSet d x F hp.1) b
      (fun c M => ih _ (hp.2 _) M) M
  | write x v k ih =>
    rw [RWProg.exec]
    exact bind_branch_conj _ _ _ (writeOp_branch_fiberSet d x v F hp.1) b
      (fun _ M => ih hp.2 M) M

variable {Ω : Type}

/-- Reading and programming at a point of `F`, followed by a common relabelling, have the same
branches on an input compressed to the fibre of `F`. -/
theorem obtain_agree (d : ℕ) {r : ℕ} (F : Finset (Fin m)) (x : Fin m) (hx : x ∈ F) (ω : Ω)
    (b : Fin r) (t : Ω × Fin r × Fin n)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    ((readAt d x ω).bind fun v => SubInstrument.pure (ω, b, v.2)).branch t
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) =
      ((progAt d x ω).bind fun v => SubInstrument.pure (ω, b, v.2)).branch t
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) := by
  classical
  refine bind_branch_congr (fun v => ?_) (fun _ _ => rfl) t
  have h := readAt_agree_fiberSet (n := n) d x F ω v M
  rwa [Finset.insert_eq_of_mem hx] at h

/-- The obtain step at every point of a family: run `obt` with the sample `ω` at the points
`xs 0, …, xs (L - 1)` in order and return the obtained values. -/
noncomputable def obtAll {d : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (ω : Ω) : (L : ℕ) → (Fin L → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Fin L → Fin n)
  | 0, _ => SubInstrument.pure Fin.elim0
  | L + 1, xs => (obt (xs 0) ω).bind fun v =>
      (obtAll obt ω L (Fin.tail xs)).bind fun vs => SubInstrument.pure (Fin.cons v.2 vs)

omit [NeZero n] in
/-- An obtain step at every point of a family of `L` points, each adding at most one non-`⊥`
entry, adds at most `L`. -/
theorem obtAll_mapsSupp {d : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hobt : ∀ x ω N, MapsSupp (obt x ω) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + 1)))
    (ω : Ω) (L : ℕ) (xs : Fin L → Fin m) (N : ℕ) :
    MapsSupp (obtAll obt ω L xs) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + L)) := by
  induction L generalizing N with
  | zero => simpa [obtAll] using mapsSupp_pure (Fin.elim0 : Fin 0 → Fin n) (Prod.snd ⁻¹' dbLe m n N)
  | succ L ih =>
    rw [obtAll]
    refine MapsSupp.bind' (hobt (xs 0) ω N) fun v => ?_
    refine MapsSupp.bind' (ih (Fin.tail xs) (N + 1)) fun vs => ?_
    exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ => Set.preimage_mono (dbLe_mono (by omega))

/-- **Reading and programming at every point of a family agree on a fibre.** On an input
compressed to the databases whose entries on `F` are `⊥`, reading and programming at the
points of an injective family inside `F` have the same branches. -/
theorem obtAll_agree (d : ℕ) (ω : Ω) (L : ℕ) (xs : Fin L → Fin m)
    (hxs : Function.Injective xs) (F : Finset (Fin m)) (hF : ∀ j, xs j ∈ F)
    (b : Fin L → Fin n)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (obtAll (readAt d) ω L xs).branch b
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) =
      (obtAll (progAt d) ω L xs).branch b
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) := by
  classical
  induction L generalizing F M with
  | zero => rfl
  | succ L ih =>
    have hx : xs 0 ∉ F.erase (xs 0) := Finset.notMem_erase _ _
    have htail : ∀ j, Fin.tail xs j ∈ F.erase (xs 0) := fun j =>
      Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero j (hxs h), hF _⟩
    have hinj : Function.Injective (Fin.tail xs) := fun i j h => Fin.succ_injective _ (hxs h)
    rw [← Finset.insert_erase (hF 0)]
    simp only [obtAll]
    refine bind_branch_congr (fun a => readAt_agree_fiberSet d (xs 0) _ ω a M) (fun a c => ?_) b
    rw [readAt_branch_fiberSet d (xs 0) _ hx]
    exact bind_branch_congr (fun r => ih (Fin.tail xs) hinj _ htail r _) (fun _ _ => rfl) c

variable [Fintype Ω]

/-- The deferred attempt with the obtain step `obt`: draw `ω` from `μ`, run the read program
`pre ω` on the database register, obtain a value at the point `pt ω b` of its result `b` with
`obt`, and return `ω`, `b` and the value. -/
noncomputable def defAtt {d r : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r))
    (pt : Ω → Fin r → Fin m) :
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin r × Fin n) :=
  (sampleLaw μ hμ).bind fun ω =>
    ((pre ω).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).bind fun b =>
      (obt (pt ω b) ω).bind fun v => SubInstrument.pure (ω, b, v.2)

/-- A deferred attempt whose obtain step adds at most one non-`⊥` entry adds at most the
operations of the read programs plus one. -/
theorem defAtt_mapsSupp {d r : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hobt : ∀ x ω N, MapsSupp (obt x ω) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + 1)))
    (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r))
    (pt : Ω → Fin r → Fin m) (N : ℕ) :
    MapsSupp (defAtt obt μ hμ pre pt) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + Finset.univ.sup (fun ω => (pre ω).ops) + 1)) := by
  refine MapsSupp.bind' (sampleLaw_mapsSupp _ _ _) fun ω => ?_
  refine MapsSupp.bind' ((pre ω).exec_frameLeft_mapsSupp N) fun b => ?_
  refine MapsSupp.bind' (hobt (pt ω b) ω _) fun _ =>
    MapsSupp.mono_right (mapsSupp_pure _ _) fun _ => Set.preimage_mono (dbLe_mono ?_)
  have := Finset.le_sup (f := fun ω => (pre ω).ops) (Finset.mem_univ ω)
  omega

/-- **Adaptive reprogramming after a read program, charged once.** Let the point `pt ω b` lie in
`fib ω` for every result `b`, let every point lie in `fib ω` with probability at most `ε` when
`ω` is drawn from `μ`, and let the read program `pre ω` avoid `fib ω`. Relative to the
databases with at most `N` non-`⊥` entries, the reading and the programming deferred attempts
are within `2 √(N ε)`. -/
theorem sidistOn_defAtt_le (d : ℕ) {r : ℕ} (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (pre : Ω → RWProg m n (Fin r)) (pt : Ω → Fin r → Fin m) (fib : Ω → Finset (Fin m))
    (hpt : ∀ ω b, pt ω b ∈ fib ω) (ε : ℝ≥0)
    (hε : ∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ ε)
    (hav : ∀ ω, (pre ω).Avoids (fib ω)) (N : ℕ) :
    sidistOn (Prod.snd ⁻¹' dbLe m n N) (defAtt (readAt d) μ hμ pre pt)
      (defAtt (progAt d) μ hμ pre pt) ≤ reprogCost ε N := by
  classical
  unfold defAtt
  exact sidistOn_subst_sparse_le μ hμ _ _ (fun ω => fiberSet d (fib ω))
    (fun ω t M => bind_branch_congr (fun _ => rfl) (fun b c => by
      rw [RWProg.exec_branch_fiberSet d (fib ω) (pre ω) (hav ω)]
      exact obtain_agree d (fib ω) (pt ω b) (hpt ω b) ω b c _) t)
    _ (N * ε) (by positivity) (fun y hy => sum_fiberSet_le d μ fib ε hε N y hy)

/-- The deferred attempt at every point of a family: draw `ω` from `μ`, run the read program
`pre ω` on the database register, obtain with `obt` the values at the `L` points `pts ω b` of
its result `b`, and return `ω`, `b` and the values. -/
noncomputable def defAttL {d r L : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r))
    (pts : Ω → Fin r → Fin L → Fin m) :
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
      (Ω × Fin r × (Fin L → Fin n)) :=
  (sampleLaw μ hμ).bind fun ω =>
    ((pre ω).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).bind fun b =>
      (obtAll obt ω L (pts ω b)).bind fun vs => SubInstrument.pure (ω, b, vs)

/-- A deferred attempt at `L` points whose obtain step adds at most one non-`⊥` entry adds at
most the operations of the read programs plus `L`. -/
theorem defAttL_mapsSupp {d r L : ℕ}
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hobt : ∀ x ω N, MapsSupp (obt x ω) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + 1)))
    (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r))
    (pts : Ω → Fin r → Fin L → Fin m) (N : ℕ) :
    MapsSupp (defAttL obt μ hμ pre pts) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + Finset.univ.sup (fun ω => (pre ω).ops) + L)) := by
  refine MapsSupp.bind' (sampleLaw_mapsSupp _ _ _) fun ω => ?_
  refine MapsSupp.bind' ((pre ω).exec_frameLeft_mapsSupp N) fun b => ?_
  refine MapsSupp.bind' (obtAll_mapsSupp obt hobt ω L (pts ω b) _) fun _ => ?_
  have := Finset.le_sup (f := fun ω => (pre ω).ops) (Finset.mem_univ ω)
  exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ => Set.preimage_mono (dbLe_mono (by omega))

/-- **Adaptive reprogramming at every point of a family after a read program, charged once.**
Let the points `pts ω b` form an injective family inside `fib ω` for every result `b`, let every
point lie in `fib ω` with probability at most `ε` when `ω` is drawn from `μ`, and let the read
program `pre ω` avoid `fib ω`. Relative to the databases with at most `N` non-`⊥` entries, the
reading and the programming deferred attempts at the family are within `2 √(N ε)`, whatever
the number `L` of points. -/
theorem sidistOn_defAttL_le (d : ℕ) {r L : ℕ} (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (pre : Ω → RWProg m n (Fin r)) (pts : Ω → Fin r → Fin L → Fin m)
    (fib : Ω → Finset (Fin m)) (hinj : ∀ ω b, Function.Injective (pts ω b))
    (hpt : ∀ ω b j, pts ω b j ∈ fib ω) (ε : ℝ≥0)
    (hε : ∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ ε)
    (hav : ∀ ω, (pre ω).Avoids (fib ω)) (N : ℕ) :
    sidistOn (Prod.snd ⁻¹' dbLe m n N) (defAttL (readAt d) μ hμ pre pts)
      (defAttL (progAt d) μ hμ pre pts) ≤ reprogCost ε N := by
  classical
  unfold defAttL
  refine sidistOn_subst_sparse_le μ hμ _ _ (fun ω => fiberSet d (fib ω)) ?_ _ (N * ε)
    (by positivity) ?_
  · exact fun ω t M => bind_branch_congr (fun _ => rfl) (fun b c => by
      rw [RWProg.exec_branch_fiberSet d (fib ω) (pre ω) (hav ω)]
      exact bind_branch_congr
        (fun vs => obtAll_agree d ω L (pts ω b) (hinj ω b) (fib ω) (hpt ω b) vs _)
        (fun _ _ => rfl) c) t
  · exact fun y hy => sum_fiberSet_le d μ fib ε hε N y hy

end Deferred

/-- The charge `ca · 2 √(M εa) + cs · 2 √(M εs) + cd · 2 √(M εd)` of `ca` attempts, `cs`
searches and `cd` deferred attempts at the weight `M`. -/
noncomputable def costOf (εa εs εd : ℝ≥0) (ca cs cd M : ℕ) : ℝ≥0∞ :=
  ca * reprogCost εa M + cs * reprogCost εs M + cd * reprogCost εd M

/-- The charge is monotone in the counts and in the weight. -/
theorem costOf_mono (εa εs εd : ℝ≥0) {ca cs cd M ca' cs' cd' M' : ℕ} (ha : ca ≤ ca')
    (hs : cs ≤ cs') (hd : cd ≤ cd') (hM : M ≤ M') :
    costOf εa εs εd ca cs cd M ≤ costOf εa εs εd ca' cs' cd' M' := by
  unfold costOf
  gcongr <;> exact reprogCost_mono _ hM

/-- The charges at one weight add. -/
theorem costOf_add (εa εs εd : ℝ≥0) (ca cs cd ca' cs' cd' M : ℕ) :
    costOf εa εs εd ca cs cd M + costOf εa εs εd ca' cs' cd' M =
      costOf εa εs εd (ca + ca') (cs + cs') (cd + cd') M := by
  unfold costOf
  push_cast
  ring

/-! ## Signer programs with searches -/

/-- A signer program over the compressed oracle with the nodes of `SignProg`, a search node
`search μ hμ pts acc L k`: draw `ω` from `μ`, search the points of `pts ω` for a value that
passes `acc`, and continue with `ω` and the index (clamped to `L`) and value of the accepted
point, or `none`; and a deferred attempt `attemptD μ hμ pre pt k`: draw `ω` from `μ`, run the
read program `pre ω` with result `b`, obtain a value at `pt ω b`, and continue with `ω`, `b` and
the value; and a deferred attempt at a family `attemptL μ hμ pre L pts k`, which obtains the
values at the `L` points `pts ω b`. -/
inductive SearchProg (m n : ℕ) (Ω : Type) [Fintype Ω] (α : Type) where
  /-- Return `a`. -/
  | ret (a : α)
  /-- Read the oracle at `x`, continue with the value. -/
  | read (x : Fin m) (k : Fin n → SearchProg m n Ω α)
  /-- Reprogram the oracle at `x` to `v`, continue. -/
  | write (x : Fin m) (v : Fin n) (k : SearchProg m n Ω α)
  /-- Draw `ω` from `μ`, obtain a value at `pt ω`, continue with the sample and the value. -/
  | attempt (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pt : Ω → Fin m)
      (k : Ω → Fin n → SearchProg m n Ω α)
  /-- Draw `ω` from `μ`, search the points of `pts ω` (of length at most `L`) for a value
  that passes `acc`, continue with the sample and the result of the search. -/
  | search (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pts : Ω → List (Fin m)) (acc : Fin n → Bool)
      (L : ℕ) (k : Ω → Option (Fin (L + 1) × Fin n) → SearchProg m n Ω α)
  /-- Draw `ω` from `μ`, run the read program `pre ω` with result `b`, obtain a value at
  `pt ω b`, continue with the sample, the result and the value. -/
  | attemptD {r : ℕ} (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r))
      (pt : Ω → Fin r → Fin m) (k : Ω → Fin r → Fin n → SearchProg m n Ω α)
  /-- Draw `ω` from `μ`, run the read program `pre ω` with result `b`, obtain the values at the
  `L` points `pts ω b`, continue with the sample, the result and the values. -/
  | attemptL {r : ℕ} (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r)) (L : ℕ)
      (pts : Ω → Fin r → Fin L → Fin m) (k : Ω → Fin r → (Fin L → Fin n) → SearchProg m n Ω α)

/-- The index of a search result clamped to `L`. -/
def clampIdx {β : Type} (L : ℕ) (p : ℕ × β) : Fin (L + 1) × β :=
  (⟨min p.1 L, by omega⟩, p.2)

namespace SearchProg

variable {m n : ℕ} {Ω : Type} [Fintype Ω] {α : Type}

/-- The largest number of operations on a path of the program; a search counts its bound `L`
on the length of the list, and a deferred attempt the operations of its read programs plus
one. -/
def ops : SearchProg m n Ω α → ℕ
  | ret _ => 0
  | read _ k => Finset.univ.sup (fun v => (k v).ops) + 1
  | write _ _ k => k.ops + 1
  | attempt _ _ _ k => Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).ops) + 1
  | search _ _ _ _ L k =>
      Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).ops) + L
  | attemptD _ _ pre _ k => Finset.univ.sup (fun ω => (pre ω).ops) +
      Finset.univ.sup (fun p : Ω × Fin _ × Fin n => (k p.1 p.2.1 p.2.2).ops) + 1
  | attemptL _ _ pre L _ k => Finset.univ.sup (fun ω => (pre ω).ops) +
      Finset.univ.sup (fun p : Ω × Fin _ × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).ops) + L

/-- The largest number of attempts on a path of the program. -/
def attCount : SearchProg m n Ω α → ℕ
  | ret _ => 0
  | read _ k => Finset.univ.sup (fun v => (k v).attCount)
  | write _ _ k => k.attCount
  | attempt _ _ _ k => Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).attCount) + 1
  | search _ _ _ _ L k =>
      Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).attCount)
  | attemptD _ _ _ _ k =>
      Finset.univ.sup (fun p : Ω × Fin _ × Fin n => (k p.1 p.2.1 p.2.2).attCount)
  | attemptL _ _ _ L _ k =>
      Finset.univ.sup (fun p : Ω × Fin _ × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).attCount)

/-- The largest number of searches on a path of the program. -/
def searchCount : SearchProg m n Ω α → ℕ
  | ret _ => 0
  | read _ k => Finset.univ.sup (fun v => (k v).searchCount)
  | write _ _ k => k.searchCount
  | attempt _ _ _ k => Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).searchCount)
  | search _ _ _ _ L k =>
      Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).searchCount) + 1
  | attemptD _ _ _ _ k =>
      Finset.univ.sup (fun p : Ω × Fin _ × Fin n => (k p.1 p.2.1 p.2.2).searchCount)
  | attemptL _ _ _ L _ k =>
      Finset.univ.sup (fun p : Ω × Fin _ × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).searchCount)

/-- The largest number of deferred attempts on a path of the program. -/
def defCount : SearchProg m n Ω α → ℕ
  | ret _ => 0
  | read _ k => Finset.univ.sup (fun v => (k v).defCount)
  | write _ _ k => k.defCount
  | attempt _ _ _ k => Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).defCount)
  | search _ _ _ _ L k =>
      Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).defCount)
  | attemptD _ _ _ _ k =>
      Finset.univ.sup (fun p : Ω × Fin _ × Fin n => (k p.1 p.2.1 p.2.2).defCount) + 1
  | attemptL _ _ _ L _ k =>
      Finset.univ.sup (fun p : Ω × Fin _ × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).defCount) + 1

/-- Every attempt draws its point so that each point has probability at most `εa`, every
search draws a duplicate-free list of length at most its bound so that each point lies in it
with probability at most `εs`, and every deferred attempt has a fibre `fib ω` that contains its
points, avoids the operations of its read program and contains each point with probability at
most `εd`. -/
def Sparse (εa εs εd : ℝ≥0) : SearchProg m n Ω α → Prop
  | ret _ => True
  | read _ k => ∀ v, (k v).Sparse εa εs εd
  | write _ _ k => k.Sparse εa εs εd
  | attempt μ _ pt k => (∀ z, ∑ ω, (μ ω : ℝ) * (if pt ω = z then 1 else 0) ≤ εa) ∧
      ∀ ω v, (k ω v).Sparse εa εs εd
  | search μ _ pts _ L k => (∀ ω, (pts ω).Nodup) ∧ (∀ ω, (pts ω).length ≤ L) ∧
      (∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ pts ω then 1 else 0) ≤ εs) ∧
      ∀ ω r, (k ω r).Sparse εa εs εd
  | attemptD μ _ pre pt k => ∃ fib : Ω → Finset (Fin m), (∀ ω b, pt ω b ∈ fib ω) ∧
      (∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ εd) ∧
      (∀ ω, (pre ω).Avoids (fib ω)) ∧ ∀ ω b v, (k ω b v).Sparse εa εs εd
  | attemptL μ _ pre _ pts k => ∃ fib : Ω → Finset (Fin m),
      (∀ ω b, Function.Injective (pts ω b)) ∧ (∀ ω b j, pts ω b j ∈ fib ω) ∧
      (∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ εd) ∧
      (∀ ω, (pre ω).Avoids (fib ω)) ∧ ∀ ω b v, (k ω b v).Sparse εa εs εd

/-- The program can return `b` on some path. -/
def Yields : SearchProg m n Ω α → α → Prop
  | ret a, b => b = a
  | read _ k, b => ∃ v, (k v).Yields b
  | write _ _ k, b => k.Yields b
  | attempt _ _ _ k, b => ∃ ω v, (k ω v).Yields b
  | search _ _ _ _ _ k, b => ∃ ω r, (k ω r).Yields b
  | attemptD _ _ _ _ k, b => ∃ ω c v, (k ω c v).Yields b
  | attemptL _ _ _ _ _ k, b => ∃ ω c v, (k ω c v).Yields b

variable [NeZero n]

/-- The run of a program on the joint register: `read` and `write` are the operations of the
compressed oracle, an attempt runs `att`, a search runs `srch`, and a deferred attempt runs
`defAtt obt`. -/
noncomputable def exec {d : ℕ} (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n)) :
    SearchProg m n Ω α → SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) α
  | ret a => SubInstrument.pure a
  | read x k => (frameLeft (readOp x) (Fin d)).bind fun c => (k (truncEntry n c)).exec att srch obt
  | write x v k => (frameLeft (writeOp x v) (Fin d)).bind fun _ => k.exec att srch obt
  | attempt μ hμ pt k => (att μ hμ pt).bind fun r => (k r.1 r.2).exec att srch obt
  | search μ hμ pts acc L k =>
      (srch μ hμ pts acc).bind fun r => (k r.1 (r.2.map (clampIdx L))).exec att srch obt
  | attemptD μ hμ pre pt k =>
      (defAtt obt μ hμ pre pt).bind fun t => (k t.1 t.2.1 t.2.2).exec att srch obt
  | attemptL μ hμ pre _ pts k =>
      (defAttL obt μ hμ pre pts).bind fun t => (k t.1 t.2.1 t.2.2).exec att srch obt

/-- Every program returns some value on some path. -/
theorem exists_yields (p : SearchProg m n Ω α) : ∃ a, p.Yields a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | read x k ih =>
    obtain ⟨a, h⟩ := ih 0
    exact ⟨a, 0, h⟩
  | write x v k ih => exact ih
  | attempt μ hμ pt k ih =>
    obtain ⟨ω, -⟩ : ∃ ω, μ ω ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hμ
    obtain ⟨a, h⟩ := ih ω 0
    exact ⟨a, ω, 0, h⟩
  | search μ hμ pts acc L k ih =>
    obtain ⟨ω, -⟩ : ∃ ω, μ ω ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hμ
    obtain ⟨a, h⟩ := ih ω none
    exact ⟨a, ω, none, h⟩
  | attemptD μ hμ pre pt k ih =>
    obtain ⟨ω, -⟩ : ∃ ω, μ ω ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hμ
    obtain ⟨b⟩ := (pre ω).nonempty
    obtain ⟨a, h⟩ := ih ω b 0
    exact ⟨a, ω, b, 0, h⟩
  | attemptL μ hμ pre L pts k ih =>
    obtain ⟨ω, -⟩ : ∃ ω, μ ω ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hμ
    obtain ⟨b⟩ := (pre ω).nonempty
    obtain ⟨a, h⟩ := ih ω b (fun _ => 0)
    exact ⟨a, ω, b, fun _ => 0, h⟩

/-- A nonzero branch of the run of a program is at a value the program yields. -/
theorem yields_of_branch_ne_zero {d : ℕ}
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (p : SearchProg m n Ω α) (a : α) (h : (p.exec att srch obt).branch a ≠ 0) :
    p.Yields a := by
  induction p with
  | ret b => exact eq_of_pure_branch_ne_zero h
  | read x k ih =>
    rw [exec] at h
    obtain ⟨c, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨_, ih _ hc⟩
  | write x v k ih =>
    rw [exec] at h
    obtain ⟨_, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ih hc
  | attempt μ hμ pt k ih =>
    rw [exec] at h
    obtain ⟨r, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨r.1, r.2, ih _ _ hc⟩
  | search μ hμ pts acc L k ih =>
    rw [exec] at h
    obtain ⟨r, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨r.1, _, ih _ _ hc⟩
  | attemptD μ hμ pre pt k ih =>
    rw [exec] at h
    obtain ⟨t, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨t.1, t.2.1, t.2.2, ih _ _ _ hc⟩
  | attemptL μ hμ pre L pts k ih =>
    rw [exec] at h
    obtain ⟨t, -, hc⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    exact ⟨t.1, t.2.1, t.2.2, ih _ _ _ hc⟩

/-- **Weight of a run.** The run of a program with programming attempts, searches and deferred
attempts adds at most its number of operations to the weight of the database. -/
theorem exec_mapsSupp {d : ℕ} (εa εs εd : ℝ≥0) (p : SearchProg m n Ω α)
    (hp : p.Sparse εa εs εd) (N : ℕ) :
    MapsSupp (p.exec (progAtt d) (grindProg d) (progAt d)) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + p.ops)) := by
  induction p generalizing N with
  | ret a => exact mapsSupp_pure a _
  | read x k ih =>
    rw [exec]
    refine MapsSupp.bind' (readOp_mapsSupp x N) fun c =>
      MapsSupp.mono_right (ih (truncEntry n c) (hp _) (N + 1)) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ (truncEntry n c))
    simp only [ops]
    omega
  | write x v k ih =>
    rw [exec]
    refine MapsSupp.bind' (writeOp_mapsSupp x v N) fun _ =>
      MapsSupp.mono_right (ih hp (N + 1)) fun _ => Set.preimage_mono (dbLe_mono ?_)
    simp only [ops]
    omega
  | attempt μ hμ pt k ih =>
    rw [exec]
    refine MapsSupp.bind' (progAtt_mapsSupp d μ hμ pt N) fun r =>
      MapsSupp.mono_right (ih r.1 r.2 (hp.2 r.1 r.2) (N + 1)) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun p : Ω × Fin n => (k p.1 p.2).ops) (Finset.mem_univ r)
    simp only [ops]
    omega
  | search μ hμ pts acc L k ih =>
    rw [exec]
    obtain ⟨-, hL, -, hk⟩ := hp
    refine MapsSupp.bind' (grindProg_mapsSupp d μ hμ pts acc L hL N) fun r =>
      MapsSupp.mono_right (ih r.1 _ (hk _ _) (N + L)) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).ops)
      (Finset.mem_univ (r.1, r.2.map (clampIdx L)))
    simp only [ops]
    grind
  | @attemptD r μ hμ pre pt k ih =>
    rw [exec]
    obtain ⟨-, -, -, -, hk⟩ := hp
    refine MapsSupp.bind'
      (defAtt_mapsSupp (progAt d) (fun x ω N => progAt_mapsSupp d x ω N) μ hμ pre pt N)
      fun t => MapsSupp.mono_right (ih t.1 t.2.1 t.2.2 (hk _ _ _) _) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).ops)
      (Finset.mem_univ t)
    simp only [ops]
    omega
  | @attemptL r μ hμ pre L pts k ih =>
    rw [exec]
    obtain ⟨-, -, -, -, -, hk⟩ := hp
    refine MapsSupp.bind'
      (defAttL_mapsSupp (progAt d) (fun x ω N => progAt_mapsSupp d x ω N) μ hμ pre pts N)
      fun t => MapsSupp.mono_right (ih t.1 t.2.1 t.2.2 (hk _ _ _) _) fun _ =>
        Set.preimage_mono (dbLe_mono ?_)
    have := Finset.le_sup (f := fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).ops)
      (Finset.mem_univ t)
    simp only [ops]
    omega

/-- **Reprogramming in a signer program with searches.** Relative to the databases with at most
`N` non-`⊥` entries, the runs of a sparse program with reading and with programming nodes are
within `attCount · 2 √((N + ops) εa) + searchCount · 2 √((N + ops) εs) +
defCount · 2 √((N + ops) εd)`. -/
theorem exec_sidistOn_le (d : ℕ) (εa εs εd : ℝ≥0) (p : SearchProg m n Ω α)
    (hp : p.Sparse εa εs εd) (N : ℕ) :
    sidistOn (Prod.snd ⁻¹' dbLe m n N) (p.exec (signAtt d) (grindSign d) (readAt d))
        (p.exec (progAtt d) (grindProg d) (progAt d)) ≤
      p.attCount * reprogCost εa (N + p.ops) + p.searchCount * reprogCost εs (N + p.ops) +
        p.defCount * reprogCost εd (N + p.ops) := by
  induction p generalizing N with
  | ret a =>
    rw [exec, exec, sidistOn_self]
    exact bot_le
  | read x k ih =>
    rw [exec, exec]
    refine (sidistOn_bind_left_of_support _ _ _ (readOp_mapsSupp x N)).trans
      (iSup₂_le fun c _ => ?_)
    refine (ih _ (hp _) (N + 1)).trans ?_
    have ho := Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ (truncEntry n c))
    have ha := Finset.le_sup (f := fun v => (k v).attCount) (Finset.mem_univ (truncEntry n c))
    have hb := Finset.le_sup (f := fun v => (k v).searchCount) (Finset.mem_univ (truncEntry n c))
    have hc := Finset.le_sup (f := fun v => (k v).defCount) (Finset.mem_univ (truncEntry n c))
    exact costOf_mono εa εs εd ha hb hc (by simp only [ops]; grind)
  | write x v k ih =>
    rw [exec, exec]
    refine (sidistOn_bind_left_of_support _ _ _ (writeOp_mapsSupp x v N)).trans
      (iSup₂_le fun _ _ => ?_)
    refine (ih hp (N + 1)).trans ?_
    exact costOf_mono εa εs εd le_rfl le_rfl le_rfl (by simp only [ops]; omega)
  | attempt μ hμ pt k ih =>
    obtain ⟨hε, hk⟩ := hp
    have hops : (attempt μ hμ pt k).ops =
        Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).ops) + 1 := rfl
    have hatt : (attempt μ hμ pt k).attCount =
        Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).attCount) + 1 := rfl
    have hsc : (attempt μ hμ pt k).searchCount =
        Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).searchCount) := rfl
    have hdc : (attempt μ hμ pt k).defCount =
        Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).defCount) := rfl
    rw [hops, hatt, hsc, hdc, exec, exec]
    refine (sidistOn_triangle _ _ ((progAtt d μ hμ pt).bind fun r =>
      (k r.1 r.2).exec (signAtt d) (grindSign d) (readAt d)) _).trans ?_
    have h1 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((signAtt d μ hμ pt).bind fun r => (k r.1 r.2).exec (signAtt d) (grindSign d) (readAt d))
        ((progAtt d μ hμ pt).bind fun r => (k r.1 r.2).exec (signAtt d) (grindSign d) (readAt d)) ≤
        reprogCost εa (N + (Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).ops) + 1)) :=
      (sidistOn_bind_right _ _ _ _).trans ((sidistOn_signAtt_progAtt_le d μ hμ pt εa hε N).trans
        (reprogCost_mono εa (by omega)))
    have h2 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((progAtt d μ hμ pt).bind fun r => (k r.1 r.2).exec (signAtt d) (grindSign d) (readAt d))
        ((progAtt d μ hμ pt).bind fun r => (k r.1 r.2).exec (progAtt d) (grindProg d) (progAt d)) ≤
        costOf εa εs εd (Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).attCount))
          (Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).searchCount))
          (Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).defCount))
          (N + (Finset.univ.sup (fun p : Ω × Fin n => (k p.1 p.2).ops) + 1)) := by
      refine (sidistOn_bind_left_of_support _ _ _ (progAtt_mapsSupp d μ hμ pt N)).trans
        (iSup₂_le fun r _ => ?_)
      refine (ih r.1 r.2 (hk r.1 r.2) (N + 1)).trans ?_
      have ho := Finset.le_sup (f := fun p : Ω × Fin n => (k p.1 p.2).ops) (Finset.mem_univ r)
      have ha := Finset.le_sup (f := fun p : Ω × Fin n => (k p.1 p.2).attCount)
        (Finset.mem_univ r)
      have hb := Finset.le_sup (f := fun p : Ω × Fin n => (k p.1 p.2).searchCount)
        (Finset.mem_univ r)
      have hc := Finset.le_sup (f := fun p : Ω × Fin n => (k p.1 p.2).defCount)
        (Finset.mem_univ r)
      exact costOf_mono εa εs εd ha hb hc (by grind)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    simp only [costOf]
    push_cast
    ring
  | search μ hμ pts acc L k ih =>
    obtain ⟨hnd, hL, hε, hk⟩ := hp
    have hops : (search μ hμ pts acc L k).ops =
        Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).ops) + L :=
      rfl
    have hatt : (search μ hμ pts acc L k).attCount =
        Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).attCount) :=
      rfl
    have hsc : (search μ hμ pts acc L k).searchCount =
        Finset.univ.sup
          (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).searchCount) + 1 := rfl
    have hdc : (search μ hμ pts acc L k).defCount =
        Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).defCount) :=
      rfl
    rw [hops, hatt, hsc, hdc, exec, exec]
    refine (sidistOn_triangle _ _ ((grindProg d μ hμ pts acc).bind fun r =>
      (k r.1 (r.2.map (clampIdx L))).exec (signAtt d) (grindSign d) (readAt d)) _).trans ?_
    have h1 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((grindSign d μ hμ pts acc).bind fun r =>
          (k r.1 (r.2.map (clampIdx L))).exec (signAtt d) (grindSign d) (readAt d))
        ((grindProg d μ hμ pts acc).bind fun r =>
          (k r.1 (r.2.map (clampIdx L))).exec (signAtt d) (grindSign d) (readAt d)) ≤
        reprogCost εs (N + (Finset.univ.sup
          (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).ops) + L)) :=
      (sidistOn_bind_right _ _ _ _).trans ((sidistOn_grind_le d μ hμ pts hnd εs hε acc N).trans
        (reprogCost_mono εs (by omega)))
    have h2 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((grindProg d μ hμ pts acc).bind fun r =>
          (k r.1 (r.2.map (clampIdx L))).exec (signAtt d) (grindSign d) (readAt d))
        ((grindProg d μ hμ pts acc).bind fun r =>
          (k r.1 (r.2.map (clampIdx L))).exec (progAtt d) (grindProg d) (progAt d)) ≤
        costOf εa εs εd
          (Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).attCount))
          (Finset.univ.sup
            (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).searchCount))
          (Finset.univ.sup (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).defCount))
          (N + (Finset.univ.sup
            (fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).ops) + L)) := by
      refine (sidistOn_bind_left_of_support _ _ _
        (grindProg_mapsSupp d μ hμ pts acc L hL N)).trans (iSup₂_le fun r _ => ?_)
      refine (ih r.1 _ (hk _ _) (N + L)).trans ?_
      have ho := Finset.le_sup
        (f := fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).ops)
        (Finset.mem_univ (r.1, r.2.map (clampIdx L)))
      have ha := Finset.le_sup
        (f := fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).attCount)
        (Finset.mem_univ (r.1, r.2.map (clampIdx L)))
      have hb := Finset.le_sup
        (f := fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).searchCount)
        (Finset.mem_univ (r.1, r.2.map (clampIdx L)))
      have hc := Finset.le_sup
        (f := fun p : Ω × Option (Fin (L + 1) × Fin n) => (k p.1 p.2).defCount)
        (Finset.mem_univ (r.1, r.2.map (clampIdx L)))
      exact costOf_mono εa εs εd ha hb hc (by grind)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    simp only [costOf]
    push_cast
    ring
  | @attemptD r μ hμ pre pt k ih =>
    obtain ⟨fib, hpt, hε, hav, hk⟩ := hp
    have hops : (attemptD μ hμ pre pt k).ops = Finset.univ.sup (fun ω => (pre ω).ops) +
        Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).ops) + 1 := rfl
    have hatt : (attemptD μ hμ pre pt k).attCount =
        Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).attCount) := rfl
    have hsc : (attemptD μ hμ pre pt k).searchCount =
        Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).searchCount) := rfl
    have hdc : (attemptD μ hμ pre pt k).defCount =
        Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).defCount) + 1 := rfl
    rw [hops, hatt, hsc, hdc, exec, exec]
    refine (sidistOn_triangle _ _ ((defAtt (progAt d) μ hμ pre pt).bind fun t =>
      (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d)) _).trans ?_
    have h1 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((defAtt (readAt d) μ hμ pre pt).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d))
        ((defAtt (progAt d) μ hμ pre pt).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d)) ≤
        reprogCost εd (N + (Finset.univ.sup (fun ω => (pre ω).ops) +
          Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).ops) + 1)) :=
      (sidistOn_bind_right _ _ _ _).trans
        ((sidistOn_defAtt_le d μ hμ pre pt fib hpt εd hε hav N).trans
          (reprogCost_mono εd (by omega)))
    have h2 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((defAtt (progAt d) μ hμ pre pt).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d))
        ((defAtt (progAt d) μ hμ pre pt).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (progAtt d) (grindProg d) (progAt d)) ≤
        costOf εa εs εd
          (Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).attCount))
          (Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).searchCount))
          (Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).defCount))
          (N + (Finset.univ.sup (fun ω => (pre ω).ops) +
            Finset.univ.sup (fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).ops) + 1)) := by
      refine (sidistOn_bind_left_of_support _ _ _ (defAtt_mapsSupp (progAt d)
        (fun x ω N => progAt_mapsSupp d x ω N) μ hμ pre pt N)).trans (iSup₂_le fun t _ => ?_)
      refine (ih t.1 t.2.1 t.2.2 (hk _ _ _) _).trans ?_
      have ho := Finset.le_sup (f := fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).ops)
        (Finset.mem_univ t)
      have ha := Finset.le_sup (f := fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).attCount)
        (Finset.mem_univ t)
      have hb := Finset.le_sup
        (f := fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).searchCount) (Finset.mem_univ t)
      have hc := Finset.le_sup (f := fun p : Ω × Fin r × Fin n => (k p.1 p.2.1 p.2.2).defCount)
        (Finset.mem_univ t)
      exact costOf_mono εa εs εd ha hb hc (by grind)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    simp only [costOf]
    push_cast
    ring
  | @attemptL r μ hμ pre L pts k ih =>
    obtain ⟨fib, hinj, hpt, hε, hav, hk⟩ := hp
    have hops : (attemptL μ hμ pre L pts k).ops = Finset.univ.sup (fun ω => (pre ω).ops) +
        Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).ops) + L := rfl
    have hatt : (attemptL μ hμ pre L pts k).attCount =
        Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).attCount) := rfl
    have hsc : (attemptL μ hμ pre L pts k).searchCount =
        Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) =>
          (k p.1 p.2.1 p.2.2).searchCount) := rfl
    have hdc : (attemptL μ hμ pre L pts k).defCount =
        Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) =>
          (k p.1 p.2.1 p.2.2).defCount) + 1 := rfl
    rw [hops, hatt, hsc, hdc, exec, exec]
    refine (sidistOn_triangle _ _ ((defAttL (progAt d) μ hμ pre pts).bind fun t =>
      (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d)) _).trans ?_
    have h1 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((defAttL (readAt d) μ hμ pre pts).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d))
        ((defAttL (progAt d) μ hμ pre pts).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d)) ≤
        reprogCost εd (N + (Finset.univ.sup (fun ω => (pre ω).ops) +
          Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).ops) + L)) :=
      (sidistOn_bind_right _ _ _ _).trans
        ((sidistOn_defAttL_le d μ hμ pre pts fib hinj hpt εd hε hav N).trans
          (reprogCost_mono εd (by omega)))
    have h2 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
        ((defAttL (progAt d) μ hμ pre pts).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (signAtt d) (grindSign d) (readAt d))
        ((defAttL (progAt d) μ hμ pre pts).bind fun t =>
          (k t.1 t.2.1 t.2.2).exec (progAtt d) (grindProg d) (progAt d)) ≤
        costOf εa εs εd
          (Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).attCount))
          (Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).searchCount))
          (Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).defCount))
          (N + (Finset.univ.sup (fun ω => (pre ω).ops) +
            Finset.univ.sup (fun p : Ω × Fin r × (Fin L → Fin n) =>
              (k p.1 p.2.1 p.2.2).ops) + L)) := by
      refine (sidistOn_bind_left_of_support _ _ _ (defAttL_mapsSupp (progAt d)
        (fun x ω N => progAt_mapsSupp d x ω N) μ hμ pre pts N)).trans (iSup₂_le fun t _ => ?_)
      refine (ih t.1 t.2.1 t.2.2 (hk _ _ _) _).trans ?_
      have ho := Finset.le_sup
        (f := fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).ops)
        (Finset.mem_univ t)
      have ha := Finset.le_sup
        (f := fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).attCount)
        (Finset.mem_univ t)
      have hb := Finset.le_sup
        (f := fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).searchCount)
        (Finset.mem_univ t)
      have hc := Finset.le_sup
        (f := fun p : Ω × Fin r × (Fin L → Fin n) => (k p.1 p.2.1 p.2.2).defCount)
        (Finset.mem_univ t)
      exact costOf_mono εa εs εd ha hb hc (by grind)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    simp only [costOf]
    push_cast
    ring

end SearchProg

/-! ## The reading and the programming challengers -/

section Systems

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω : Type} [Fintype Ω]

/-- The step of a compressed challenger whose rounds run the signer program `sig s y` with the
attempts `att`, the searches `srch` and the obtain step `obt` of the deferred attempts: a
query applies `cmpQuery`. -/
noncomputable def searchSignerStep
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
        (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
        (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
        (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) (s : σ) :
    QROMEvent c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) (σ × QROMOut a)
  | .query => (cmpQuery m n w).bind fun _ => SubInstrument.pure (s, .done)
  | .round y => ((sig s y).exec att srch obt).bind fun r => SubInstrument.pure (r.1, .answer r.2)

/-- **The reading challenger.** The compressed challenger whose signer reads the oracle in its
attempts, its searches and its deferred attempts. -/
noncomputable def searchSignSys (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step := searchSignerStep (signAtt (m * n * w)) (grindSign (m * n * w)) (readAt (m * n * w)) sig

/-- **The programming challenger.** The compressed challenger whose signer programs the oracle
with fresh uniform values in its attempts, its searches and its deferred attempts. -/
noncomputable def searchProgSys (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step := searchSignerStep (progAtt (m * n * w)) (grindProg (m * n * w)) (progAt (m * n * w)) sig

/-- The bound on the number of non-`⊥` entries after an event: a query adds one, a round adds
the number of operations of its signer program. -/
def searchStepLevel (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a)) :
    ℕ → σ → QROMEvent c → ℕ
  | N, _, .query => N + 1
  | N, s, .round y => N + (sig s y).ops

/-- The programming challenger raises the weight of the database to `searchStepLevel`. -/
theorem searchProgSys_mapsSupp (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (εa εs εd : ℝ≥0) (hsp : ∀ s y, (sig s y).Sparse εa εs εd) (N : ℕ) (s : σ)
    (e : QROMEvent c) :
    MapsSupp ((searchProgSys (w := w) s₀ sig).step s e) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (searchStepLevel sig N s e)) := by
  cases e with
  | query => exact MapsSupp.bind' (cmpQuery_mapsSupp N) fun _ => mapsSupp_pure _ _
  | round y =>
    exact MapsSupp.bind' ((sig s y).exec_mapsSupp εa εs εd (hsp s y) N) fun _ =>
      mapsSupp_pure _ _

/-- **Reading versus programming, summed over the attempts, the searches and the deferred
attempts.** Let every attempt of the signer draw its point so that each point has probability at
most `εa`, every search draw its list so that each point lies in it with probability at most
`εs`, and every deferred attempt have a fibre as in `SearchProg.Sparse` with probability at most
`εd`. Let the potentials `Φ`, `Ψa`, `Ψs` and `Ψd` of the signer state bound the operations, the
attempts, the searches and the deferred attempts of the remaining rounds: a round from `s`
reaches only states `s'` with `ops + Φ s' ≤ Φ s`, `attCount + Ψa s' ≤ Ψa s`,
`searchCount + Ψs s' ≤ Ψs s` and `defCount + Ψd s' ≤ Ψd s`. Then the acceptance probabilities of
an environment against the reading and the programming challengers differ by at most
`Ψa s₀ · 2 √((T + Φ s₀) εa) + Ψs s₀ · 2 √((T + Φ s₀) εs) + Ψd s₀ · 2 √((T + Φ s₀) εd)`, for
`T` the number of activations of the environment. -/
theorem searchSignToProg_le (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (εa εs εd : ℝ≥0) (hsp : ∀ s y, (sig s y).Sparse εa εs εd) (Φ Ψa Ψs Ψd : σ → ℕ)
    (hΦ : ∀ s y r, (sig s y).Yields r → (sig s y).ops + Φ r.1 ≤ Φ s)
    (hΨa : ∀ s y r, (sig s y).Yields r → (sig s y).attCount + Ψa r.1 ≤ Ψa s)
    (hΨs : ∀ s y r, (sig s y).Yields r → (sig s y).searchCount + Ψs r.1 ≤ Ψs s)
    (hΨd : ∀ s y r, (sig s y).Yields r → (sig s y).defCount + Ψd r.1 ≤ Ψd s)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    absDiff (viewAcc (searchSignSys (w := w) s₀ sig) G)
        (viewAcc (searchProgSys (w := w) s₀ sig) G) ≤
      Ψa s₀ * reprogCost εa (G.strat.rounds + Φ s₀) +
        Ψs s₀ * reprogCost εs (G.strat.rounds + Φ s₀) +
        Ψd s₀ * reprogCost εd (G.strat.rounds + Φ s₀) := by
  refine (absDiff_viewAcc_le_sidist _ _ G).trans ?_
  have h := sidist_qview_le_graded (searchSignSys (w := w) s₀ sig) (searchProgSys s₀ sig)
    G.strat (dbLe m n) (searchStepLevel sig) (searchProgSys_mapsSupp s₀ sig εa εs εd hsp)
    (fun k N s => costOf εa εs εd (Ψa s) (Ψs s) (Ψd s) (N + k + Φ s)) ?_ rfl rfl 0
    (by change dbWeight (m := m) (n := n) (dbEmptyIdx m n) ≤ 0; rw [dbWeight_dbEmptyIdx])
  · refine h.trans (le_of_eq ?_)
    simp only [zero_add]
    rfl
  · intro k N s e
    cases e with
    | query =>
      change sidistOn _ ((cmpQuery m n w).bind _) ((cmpQuery m n w).bind _) + _ ≤ _
      rw [sidistOn_self, zero_add]
      refine iSup₂_le fun p hp => ?_
      obtain ⟨_, -, hp'⟩ := exists_of_bind_branch_ne_zero _ _ _ hp
      have hpe := eq_of_pure_branch_ne_zero hp'
      subst hpe
      exact costOf_mono εa εs εd le_rfl le_rfl le_rfl (by simp only [searchStepLevel]; omega)
    | round y =>
      obtain ⟨r₀, hr₀⟩ := (sig s y).exists_yields
      have hle1 := hΨa s y r₀ hr₀
      have hle2 := hΨs s y r₀ hr₀
      have hle3 := hΨd s y r₀ hr₀
      change sidistOn _
        (((sig s y).exec (signAtt _) (grindSign _) (readAt _)).bind _)
        (((sig s y).exec (progAtt _) (grindProg _) (progAt _)).bind _) + _ ≤ _
      have h1 : sidistOn (Prod.snd ⁻¹' dbLe m n N)
          (((sig s y).exec (signAtt (m * n * w)) (grindSign (m * n * w))
            (readAt (m * n * w))).bind fun r => SubInstrument.pure (r.1, QROMOut.answer r.2))
          (((sig s y).exec (progAtt (m * n * w)) (grindProg (m * n * w))
            (progAt (m * n * w))).bind fun r => SubInstrument.pure (r.1, QROMOut.answer r.2)) ≤
          costOf εa εs εd (sig s y).attCount (sig s y).searchCount (sig s y).defCount
            (N + (k + 1) + Φ s) :=
        (sidistOn_bind_right _ _ _ _).trans
          ((SearchProg.exec_sidistOn_le _ εa εs εd _ (hsp s y) N).trans
            (costOf_mono εa εs εd le_rfl le_rfl le_rfl
              (by have := hΦ s y r₀ hr₀; omega)))
      have h2 : ⨆ (p : σ × QROMOut a) (_ : ((searchProgSys (w := w) s₀ sig).step s
            (.round y)).branch p ≠ 0),
            costOf εa εs εd (Ψa p.1) (Ψs p.1) (Ψd p.1)
              (searchStepLevel sig N s (.round y) + k + Φ p.1) ≤
          costOf εa εs εd (Ψa s - (sig s y).attCount) (Ψs s - (sig s y).searchCount)
            (Ψd s - (sig s y).defCount) (N + (k + 1) + Φ s) := by
        refine iSup₂_le fun p hp => ?_
        obtain ⟨r, hr, hp'⟩ := exists_of_bind_branch_ne_zero _ _ _ hp
        have hpe := eq_of_pure_branch_ne_zero hp'
        subst hpe
        have hyr := SearchProg.yields_of_branch_ne_zero _ _ _ _ _ hr
        have hy := hΦ s y r hyr
        have hy1 := hΨa s y r hyr
        have hy2 := hΨs s y r hyr
        have hy3 := hΨd s y r hyr
        exact costOf_mono εa εs εd (by grind) (by grind) (by grind)
          (by simp only [searchStepLevel]; omega)
      refine (add_le_add h1 h2).trans (le_of_eq ?_)
      rw [costOf_add, Nat.add_sub_cancel' (by omega), Nat.add_sub_cancel' (by omega),
        Nat.add_sub_cancel' (by omega)]

end Systems

/-! ## Signer programs with attempts as signer programs with searches -/

namespace SignProg

variable {m n : ℕ} {Ω : Type} [Fintype Ω] {α : Type}

/-- A signer program with attempts as a signer program with searches, node by node. -/
def toSearch : SignProg m n Ω α → SearchProg m n Ω α
  | ret a => .ret a
  | read x k => .read x fun v => (k v).toSearch
  | write x v k => .write x v k.toSearch
  | attempt μ hμ pt k => .attempt μ hμ pt fun ω v => (k ω v).toSearch

variable [NeZero n]

/-- A signer program with attempts runs as its image among the programs with searches, for every
search interpreter and every obtain step. -/
theorem exec_toSearch {d : ℕ}
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (srch : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → List (Fin m)) → (Fin n → Bool) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
        (Ω × Option (ℕ × Fin n)))
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (p : SignProg m n Ω α) : p.toSearch.exec att srch obt = p.exec att := by
  induction p with
  | ret a => rfl
  | read x k ih => simp only [toSearch, SearchProg.exec, SignProg.exec, ih]
  | write x v k ih => simp only [toSearch, SearchProg.exec, SignProg.exec, ih]
  | attempt μ hμ pt k ih => simp only [toSearch, SearchProg.exec, SignProg.exec, ih]

end SignProg

section Bridge

variable {m n w c a : ℕ} [NeZero n] {σ Ω : Type} [Fintype Ω]

/-- The reading challenger of the image of a signer with attempts is its reading challenger. -/
theorem searchSignSys_toSearch (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) :
    searchSignSys (w := w) s₀ (fun s y => (sig s y).toSearch) = signSys s₀ sig := by
  simp only [searchSignSys, signSys]
  congr 1
  funext s e
  cases e <;> simp only [searchSignerStep, signerStep, SignProg.exec_toSearch]

/-- The programming challenger of the image of a signer with attempts is its programming
challenger. -/
theorem searchProgSys_toSearch (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) :
    searchProgSys (w := w) s₀ (fun s y => (sig s y).toSearch) = progSys s₀ sig := by
  simp only [searchProgSys, progSys]
  congr 1
  funext s e
  cases e <;> simp only [searchSignerStep, signerStep, SignProg.exec_toSearch]

end Bridge

/-! ## Commutation of a write with operations at other entries -/

section Swap

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Running `W` before `q` is running `q` before `W`, with the outcome of `q`. -/
def BindSwap {γ α : Type} (W : SubInstrument X X γ) (q : SubInstrument X X α) : Prop :=
  (W.bind fun _ => q) = q.bind fun a => W.bind fun _ => SubInstrument.pure a

/-- Every subinstrument swaps with a return. -/
theorem bindSwap_pure {γ α : Type} (W : SubInstrument X X γ) (a : α) :
    BindSwap W (SubInstrument.pure a) := by
  simp only [BindSwap, SubInstrument.pure_bind]

/-- A sequencing whose parts swap with `W` swaps with `W`. -/
theorem BindSwap.bind {γ α β : Type} {W : SubInstrument X X γ} {q : SubInstrument X X α}
    {k : α → SubInstrument X X β} (hq : BindSwap W q) (hk : ∀ a, BindSwap W (k a)) :
    BindSwap W (q.bind k) := by
  unfold BindSwap at hq hk ⊢
  calc (W.bind fun _ => q.bind k) = (W.bind fun _ => q).bind k := by
        rw [SubInstrument.bind_assoc]
    _ = q.bind fun a => W.bind fun _ => k a := by
        rw [hq]
        simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
    _ = (q.bind k).bind fun b => W.bind fun _ => SubInstrument.pure b := by
        simp only [hk, SubInstrument.bind_assoc]

/-- Every subinstrument swaps with a draw from a classical law. -/
theorem bindSwap_sampleLaw {γ W' : Type} [Fintype W'] (W : SubInstrument X X γ)
    (μ : W' → ℝ≥0) (hμ : ∑ w, μ w = 1) : BindSwap W (sampleLaw μ hμ) := by
  unfold BindSwap
  simpa only [SubInstrument.bind_pure] using
    (sampleLaw_bind_comm μ hμ W fun w _ => SubInstrument.pure w).symm

/-- **Swapping two Kraus measurements.** Two Kraus measurements whose operators commute,
followed by a function of both outcomes, can be run in either order. -/
theorem ofKraus_bind_comm {ι κ β : Type} [Fintype ι] [Fintype κ] [DecidableEq β]
    (K : ι → Matrix X X ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (K' : κ → Matrix X X ℂ)
    (hK' : ∑ j, (K' j)ᴴ * K' j = 1) (hc : ∀ i j, K i * K' j = K' j * K i) (f : ι → κ → β) :
    ((SubInstrument.ofKraus K hK).bind fun i =>
        (SubInstrument.ofKraus K' hK').bind fun j => SubInstrument.pure (f i j)) =
      (SubInstrument.ofKraus K' hK').bind fun j =>
        (SubInstrument.ofKraus K hK).bind fun i => SubInstrument.pure (f i j) := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype, SubInstrument.bind,
    DSubInstrument.branch_bind_apply, tsum_fintype]
  simp only [DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply, ofKraus_bind_pure_branch]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [hc, Matrix.mul_assoc, ← conjTranspose_mul] <;>
    simp only [← Matrix.mul_assoc, hc]

end Swap

section Entries

variable {m n : ℕ} [NeZero n]

/-- The write Kraus operators at `x` commute with the read Kraus operators at `y ≠ x`. -/
theorem writeK_mul_readK_comm {x y : Fin m} (h : x ≠ y) (v : Fin n) (u c : Fin (n + 1)) :
    writeK x v u * readK y c = readK y c * writeK x v u := by
  rw [writeK, writeP, decompDB_mul_dbOp_update_mul, readK, readP, decompDB_mul_dbOp_update_mul]
  exact dbOp_update_mul_comm h _ _

/-- The write Kraus operators at `x` commute with the write Kraus operators at `y ≠ x`. -/
theorem writeK_mul_writeK_comm {x y : Fin m} (h : x ≠ y) (v w : Fin n) (u u' : Fin (n + 1)) :
    writeK x v u * writeK y w u' = writeK y w u' * writeK x v u := by
  rw [writeK, writeP, decompDB_mul_dbOp_update_mul, writeK, writeP, decompDB_mul_dbOp_update_mul]
  exact dbOp_update_mul_comm h _ _

/-- **A write commutes with a read at another entry.** -/
theorem bindSwap_writeOp_readOp (d : ℕ) {x y : Fin m} (h : x ≠ y) (v : Fin n) :
    BindSwap (frameLeft (writeOp x v) (Fin d)) (frameLeft (readOp y) (Fin d)) := by
  have key := fun hW hR => ofKraus_bind_comm (fun u => liftL (Fin d) (writeK x v u)) hW
    (fun c => liftL (Fin d) (readK y c)) hR
    (fun u c => by grind [liftL_mul, writeK_mul_readK_comm]) (fun _ c => c)
  simp only [SubInstrument.bind_pure] at key
  simp only [BindSwap, writeOp, readOp, frameLeft_bind, frameLeft_pure, frameLeft_ofKraus,
    SubInstrument.bind_assoc, SubInstrument.pure_bind]
  exact key _ _


/-- **A write commutes with a write at another entry.** -/
theorem bindSwap_writeOp_writeOp (d : ℕ) {x y : Fin m} (h : x ≠ y) (v w : Fin n) :
    BindSwap (frameLeft (writeOp x v) (Fin d)) (frameLeft (writeOp y w) (Fin d)) := by
  have key := fun hW hR => ofKraus_bind_comm (fun u => liftL (Fin d) (writeK x v u)) hW
    (fun u' => liftL (Fin d) (writeK y w u')) hR
    (fun u u' => by grind [liftL_mul, writeK_mul_writeK_comm]) (fun _ _ => ())
  simp only [BindSwap, writeOp, writeOp, frameLeft_bind, frameLeft_pure, frameLeft_ofKraus,
    SubInstrument.bind_assoc, SubInstrument.pure_bind]
  exact key _ _


variable {Ω : Type}

/-- A write at `x` commutes with reading at `y ≠ x`. -/
theorem bindSwap_readAt (d : ℕ) {x y : Fin m} (h : x ≠ y) (v : Fin n) (ω : Ω) :
    BindSwap (frameLeft (writeOp x v) (Fin d)) (readAt d y ω) :=
  (bindSwap_writeOp_readOp d h v).bind fun _ => bindSwap_pure _ _

/-- A write at `x` commutes with programming at `y ≠ x`. -/
theorem bindSwap_progAt (d : ℕ) {x y : Fin m} (h : x ≠ y) (v : Fin n) (ω : Ω) :
    BindSwap (frameLeft (writeOp x v) (Fin d)) (progAt d y ω) :=
  (bindSwap_sampleLaw _ _ _).bind fun _ =>
    (bindSwap_writeOp_writeOp d h v _).bind fun _ => bindSwap_pure _ _

omit [NeZero n] in
/-- A write at `x` commutes with the obtain step at every point of a family of points other
than `x`, if it commutes with the obtain step at each of them. -/
theorem bindSwap_obtAll {d : ℕ} {γ : Type}
    (W : SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) γ) (x : Fin m)
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hobt : ∀ y ω, y ≠ x → BindSwap W (obt y ω)) (ω : Ω) (L : ℕ) (xs : Fin L → Fin m)
    (hxs : ∀ j, xs j ≠ x) : BindSwap W (obtAll obt ω L xs) := by
  induction L with
  | zero => exact bindSwap_pure _ _
  | succ L ih =>
    rw [obtAll]
    exact (hobt _ ω (hxs 0)).bind fun _ =>
      (ih (Fin.tail xs) fun j => hxs _).bind fun _ => bindSwap_pure _ _

/-- A write at `x` commutes with the run of a read program that avoids `x`. -/
theorem RWProg.bindSwap_exec (d : ℕ) {β : Type} (x : Fin m) (v : Fin n) (p : RWProg m n β)
    (hp : p.Avoids {x}) :
    BindSwap (frameLeft (writeOp x v) (Fin d))
      (p.exec (fun y => frameLeft (readOp y) (Fin d))
        (fun y w => frameLeft (writeOp y w) (Fin d))) := by
  induction p with
  | ret a => exact bindSwap_pure _ _
  | read y k ih =>
    exact (bindSwap_writeOp_readOp d (Ne.symm (by simpa using hp.1)) v).bind fun c =>
      ih _ (hp.2 _)
  | write y w k ih =>
    exact (bindSwap_writeOp_writeOp d (Ne.symm (by simpa using hp.1)) v w).bind fun _ =>
      ih hp.2

variable [Fintype Ω]

/-- **A write commutes with a deferred attempt at points other than its entry.** A write at
`x` commutes with the deferred attempt at a family whose read programs avoid `x` and whose
points differ from `x`, if it commutes with the obtain step at each point other than `x`. -/
theorem bindSwap_defAttL {d r L : ℕ} (x : Fin m) (v : Fin n)
    (obt : Fin m → Ω →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hobt : ∀ y ω, y ≠ x → BindSwap (frameLeft (writeOp x v) (Fin d)) (obt y ω))
    (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pre : Ω → RWProg m n (Fin r))
    (pts : Ω → Fin r → Fin L → Fin m) (hpre : ∀ ω, (pre ω).Avoids {x})
    (hpts : ∀ ω b j, pts ω b j ≠ x) :
    BindSwap (frameLeft (writeOp x v) (Fin d)) (defAttL obt μ hμ pre pts) :=
  (bindSwap_sampleLaw _ _ _).bind fun ω =>
    (RWProg.bindSwap_exec d x v (pre ω) (hpre ω)).bind fun b =>
      (bindSwap_obtAll _ x obt hobt ω L (pts ω b) (hpts ω b)).bind fun _ => bindSwap_pure _ _

end Entries

end CatCrypt.Quantum.QROM

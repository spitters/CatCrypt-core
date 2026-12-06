/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCRealizesPure

/-!
# Indexed copies behind a simulator on the adversary ports

The indexed copies `Sys.indexed` of a system on the interface `EH ⊕ EA` have events
`ι × (EH ⊕ EA)`. `Sys.portIndexed` regroups them to `(ι × EH) ⊕ (ι × EA)`, the honest ports of
the copies beside their adversary ports, which is the interface that `UCRealizes` needs. Over a
functionality that answers every event on the port of the event, the copies of the simulator
`(idSim EH OH).tensor S` are the forwarded honest ports beside the indexed simulator
`S.indexed`, so realization behind `S` on the adversary port gives realization of the copies
behind `S.indexed` on the adversary ports of the copies. This is Theorem 13 of D. Unruh,
*Universally Composable Quantum Multi-Party Computation* (EUROCRYPT 2010), for a classical
protocol that addresses its instances by an index.

## Main definitions

* `idxPort`, `Sys.portIndexed`: the regrouping of the events and the copies on regrouped ports.

## Main results

* `Sys.portIndexed_isPure`, `Sys.portIndexed_portTyped`: the copies on regrouped ports are
  heap-independent, and answer every event on its port, if the system does.
* `realizes_tensor_indexed`: the copies of `(idSim EH OH).tensor S` over `F` and the forwarded
  honest ports beside `S.indexed` over the copies of `F` realize each other at distance `0`.
* `UCRealizes.indexed_rounds`: indexed copies behind the simulator on the adversary ports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open MultiHybrid
open scoped ENNReal

variable {ι σ₁ τ τρ τF EH OH EA OA EA' OA' O : Type}

/-- An event of the honest or of the adversary port of the copy `i` as an event of the copy. -/
def idxPort (ι EH EA : Type) : (ι × EH) ⊕ (ι × EA) → ι × (EH ⊕ EA)
  | .inl p => (p.1, .inl p.2)
  | .inr p => (p.1, .inr p.2)

example : idxPort ℕ Bool Unit (.inl (3, true)) = (3, .inl true) := rfl

example : idxPort ℕ Bool Unit (.inr (5, ())) = (5, .inr ()) := rfl

/-- The indexed copies of a system with an honest and an adversary port, with the honest ports
of the copies as honest port and their adversary ports as adversary port. -/
noncomputable def Sys.portIndexed (ι : Type) [DecidableEq ι] (X : Sys τ (EH ⊕ EA) O) :
    Sys (ι → τ) ((ι × EH) ⊕ (ι × EA)) O :=
  (X.indexed (ι := ι)).mapPorts (idxPort ι EH EA) id

/-- Unfolding lemma of `Sys.portIndexed`: an honest event of the copy `i` is the honest event
of `X` at the state of the copy. -/
theorem Sys.portIndexed_step_inl [DecidableEq ι] (X : Sys τ (EH ⊕ EA) O) (t : ι → τ) (i : ι)
    (h : EH) : (X.portIndexed ι).step t (.inl (i, h)) =
      SPComp.map (fun q => (Function.update t i q.1, q.2)) (X.step (t i) (.inl h)) := by
  simp [Sys.portIndexed, Sys.mapPorts, Sys.relabel, idxPort, SPComp.map]

/-- Unfolding lemma of `Sys.portIndexed`: an adversary event of the copy `i` is the adversary
event of `X` at the state of the copy. -/
theorem Sys.portIndexed_step_inr [DecidableEq ι] (X : Sys τ (EH ⊕ EA) O) (t : ι → τ) (i : ι)
    (e : EA) : (X.portIndexed ι).step t (.inr (i, e)) =
      SPComp.map (fun q => (Function.update t i q.1, q.2)) (X.step (t i) (.inr e)) := by
  simp [Sys.portIndexed, Sys.mapPorts, Sys.relabel, idxPort, SPComp.map]

/-- The port-indexed copies of a heap-independent system are heap-independent. -/
theorem Sys.portIndexed_isPure [DecidableEq ι] {X : Sys τ (EH ⊕ EA) O}
    (hX : ∀ t e, SPComp.IsPure (X.step t e)) (t : ι → τ) (e : (ι × EH) ⊕ (ι × EA)) :
    SPComp.IsPure ((X.portIndexed ι).step t e) :=
  SPComp.bind_isPure (Sys.indexed_isPure hX t _) fun _ => SPComp.pure_isPure _

/-- The port-indexed copies of a system that answers every event on the port of the event answer
every event on the port of the event. -/
theorem Sys.portIndexed_portTyped [DecidableEq ι] {X : Sys τ (EH ⊕ EA) (OH ⊕ OA)}
    (hX : X.PortTyped) : (X.portIndexed ι).PortTyped := by
  obtain ⟨KL, KR, hL, hR⟩ := hX
  refine ⟨KL.indexed (ι := ι), KR.indexed (ι := ι), ?_, ?_⟩
  · rintro t ⟨i, e⟩
    simp only [Sys.portIndexed_step_inl, hL, Sys.indexed_step, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]
  · rintro t ⟨i, e⟩
    simp only [Sys.portIndexed_step_inr, hR, Sys.indexed_step, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]

variable [DecidableEq ι] [Inhabited ι]

/-- The forwarded honest ports beside the indexed simulator over the port-indexed copies of `F`,
and the indexed copies of `(idSim EH OH).tensor S` over `F` on regrouped ports, realize each
other at distance `0`, for an `F` that answers every event on the port of the event. The state
map forgets the copy last started. -/
theorem realizes_tensor_indexed (S : MultiHybrid σ₁ EA OA EA' OA')
    (F : Sys τF (EH ⊕ EA') (OH ⊕ OA')) (hF : F.PortTyped) :
    Realizes ((((idSim EH OH).tensor S).withSub F).portIndexed ι)
      (((idSim (ι × EH) OH).tensor (S.indexed (ι := ι))).withSub (F.portIndexed ι))
      (fun _ _ => 0) := by
  obtain ⟨FL, FR, hL, hR⟩ := hF
  have hL' : ∀ (t : ι → τF) (e : ι × EH), (F.portIndexed ι).step t (.inl e) =
      SPComp.map (fun q => (q.1, .inl q.2)) ((FL.indexed (ι := ι)).step t e) := by
    rintro t ⟨i, e⟩
    simp only [Sys.portIndexed_step_inl, hL, Sys.indexed_step, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]
  have hR' : ∀ (t : ι → τF) (e : ι × EA'), (F.portIndexed ι).step t (.inr e) =
      SPComp.map (fun q => (q.1, .inr q.2)) ((FR.indexed (ι := ι)).step t e) := by
    rintro t ⟨i, e⟩
    simp only [Sys.portIndexed_step_inr, hR, Sys.indexed_step, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]
  have key : Realizes
      (((idSim (ι × EH) OH).tensor (S.indexed (ι := ι))).withSub (F.portIndexed ι))
      ((((idSim EH OH).tensor S).withSub F).portIndexed ι) (fun _ _ => 0) := by
    refine realizes_zero_of_stepMap _ _ (fun x k => (((), x.1.2.1 k), x.2 k)) rfl ?_
    rintro ⟨⟨u, ss, a⟩, ts⟩ (⟨i, h⟩ | ⟨i, e⟩)
    · have hu : ∀ y : τF, Function.update (fun k => (((), ss k), ts k)) i (((), ss i), y) =
          fun k => (((), ss k), Function.update ts i y k) := by
        intro y
        funext k
        rcases eq_or_ne k i with rfl | hk <;> simp [*]
      rw [tensor_idSim_withSub_step_inl _ _ _ hL', Sys.portIndexed_step_inl,
        tensor_idSim_withSub_step_inl S F FL hL]
      simp only [Sys.indexed_step, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, hu]
    · have hu : ∀ (x : σ₁) (y : τF),
          Function.update (fun k => (((), ss k), ts k)) i (((), x), y) =
            fun k => (((), Function.update ss i x k), Function.update ts i y k) := by
        intro x y
        funext k
        rcases eq_or_ne k i with rfl | hk <;> simp [*]
      rw [tensor_idSim_withSub_step_inr _ _ _ hR', Sys.portIndexed_step_inr,
        tensor_idSim_withSub_step_inr S F FR hR]
      simp only [MultiHybrid.withSub, indexed_start, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind, drive_indexed, Function.update_self, Function.update_idem, hu]
      rfl
  intro ζ
  exact (key ζ).symm

/-- **Indexed copies behind a simulator on the adversary ports** (composition lemma). If `ρ`
realizes `F` behind `S` on the adversary port with bound `b`, and `F` answers every event on the
port of the event, then the copies of `ρ` over `ι` realize the copies of `F` behind `S.indexed`
on the adversary ports of the copies, with the sum over the ranks below the number of rounds of
`b` at the environment reduced through the regrouping, the relabelling by rank and the context
of the copy. -/
theorem UCRealizes.indexed_rounds {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)}
    {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')} (S : MultiHybrid σ₁ EA OA EA' OA')
    (hS : S.Opaque VA WA) (hF : F.PortTyped) (hρ : ∀ t e, SPComp.NoFail (ρ.step t e))
    (hSF : ∀ t e, SPComp.NoFail ((((idSim EH OH).tensor S).withSub F).step t e))
    (idle : EH ⊕ EA) {oρ oSF : OH ⊕ OA} (hρi : IdleAt ρ idle oρ)
    (hSFi : IdleAt (((idSim EH OH).tensor S).withSub F) idle oSF)
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS b) :
    UCRealizes (VH.indexed ι) (ρ.portIndexed ι) (F.portIndexed ι) (S.indexed (ι := ι))
      hS.indexed
      (fun _ Z => ∑ n ∈ Finset.range Z.input.rounds,
        b _ ((indexedCtx (((idSim EH OH).tensor S).withSub F) ρ (fun i : ℕ => i < n) hSF hρ
            n).reduceEnv idle
          ((MultiHybrid.rank ι (EH ⊕ EA) (OH ⊕ OA)).reduceEnv (0, idle)
            ((Open.mapPorts (idxPort ι EH EA) id).reduceEnv Z)))) := by
  have h₁ := RealizesSimPure.indexed_rounds (ι := ι) ((idSim EH OH).tensor S)
    ((idSim_opaque VH).tensor hS) hρ hSF idle hρi hSFi h
  have h₂ := (Open.mapPorts (idxPort ι EH EA) id).realizes_withSub trivial trivial h₁.2
  have h₃ := Open.realizes_relabel () (fun e => ((), idxPort ι EH EA e))
    (fun _ => (id : OH ⊕ OA → OH ⊕ OA))
    (realizes_indexed_withSub (ι := ι) ((idSim EH OH).tensor S) F)
  refine ⟨Sys.portIndexed_isPure h.1, fun ζ Z => ?_⟩
  have h₄ := ((h₂.trans h₃).trans (realizes_tensor_indexed (ι := ι) S F hF)) ζ Z
  refine h₄.trans (le_of_eq ?_)
  simp only [add_zero]
  rfl

end CatCrypt.Crypto.UCTransparent

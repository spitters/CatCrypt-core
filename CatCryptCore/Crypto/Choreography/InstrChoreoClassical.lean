/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreo
public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.UCMonad.ElgotClassical

/-!
# The classical instance of the choreographies over an instrument monad

The instrument signature `cSig` of `SPComp`: an action is a computation with an outcome code,
its footprint records whether it is pure, and two actions are disjoint when one of them is
pure, so that the commutation law is the commutation of a pure computation with any
computation. A broadcast choreography (`BroadcastChor`) is a parametric choreography
(`ofBroadcast`) whose centralised run is its semantics `BroadcastChor.denote`.

## Main definitions

* `cSig`: the instrument signature of `SPComp`.
* `ofBroadcast`: a broadcast choreography as a parametric choreography.

## Main results

* `run_ofBroadcast`: the parametric run of a broadcast choreography is its centralised
  semantics.
* `project_eq_run`, `epp_sdist_zero_of_instr`: `BroadcastChor.project_eq_denote` and
  `epp_sdist_zero` at the parametric run.
* `cProjNetH_run`: the projection theorem at `cSig`. The first activation of the network of
  the projections of a classical choreography that satisfies knowledge of choice is its
  centralised run.

## References

* L. Cruz-Filipe, F. Montesi, M. Peressotti, *A Formal Theory of Choreographic Programming*,
  J. Autom. Reasoning 67 (2023): correctness of endpoint projection (`cProjNetH_run`).
* T. Carette, L. Lemonnier, V. Zamdzhiev, *Central submonads and notions of computation*,
  LICS 2023: the pure computations of `cSig` are central.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Elgot
open CatCrypt.Crypto.Party (ProgE)

section ClassicalInstance

open UCMonad.ITreeNUC UCMonad.StateTITreeN

/-- The instrument signature of `SPComp`: the footprint records whether an action is pure,
and two actions are disjoint when one of them is pure. -/
noncomputable def cSig : InstrSig SPComp where
  Foot := Bool
  Disj a b := a = true ∨ b = true
  Act b := {c : SPComp ℕ // b = true → SPComp.IsPure c}
  place _ a := a.1
  place_comm := by
    exact fun s t a b h => h.elim
      (fun h => SPComp.isPure_bind_comm_left a.1 b.1 (fun x y => pure (x, y)) (a.2 h))
      (fun h => SPComp.isPure_bind_comm_right a.1 b.1 (fun x y => pure (x, y)) (b.2 h))

variable {cfg : ChoreoConfig} {Out : Type} [Encodable cfg.Val] [Inhabited cfg.Val]

/-- A broadcast choreography as a parametric choreography: each action is an operation of its
party on outcome codes. -/
noncomputable def ofBroadcast : BroadcastChor cfg Out → IChor cSig (Party cfg) Out
  | .ret a => .ret a
  | .act p c k => .op p false ⟨SPComp.map Encodable.encode c, fun h => Bool.noConfusion h⟩
      fun n => ofBroadcast (k ((Encodable.decode n).getD default))

/-- The parametric run of a broadcast choreography is its centralised semantics. -/
theorem run_ofBroadcast (C : BroadcastChor cfg Out) : (ofBroadcast C).run = C.denote := by
  induction C with
  | ret a => rfl
  | act p c k ih =>
    simp only [ofBroadcast, IChor.run, BroadcastChor.denote, ih]
    change SPComp.bind (SPComp.bind c fun a => SPComp.pure (Encodable.encode a)) _ = _
    simp [SPComp.bind_assoc, SPComp.pure_bind]

/-- `BroadcastChor.project_eq_denote` at the parametric run. -/
theorem project_eq_run (p : Party cfg) (C : BroadcastChor cfg Out) :
    C.project p = (ofBroadcast C).run := by
  rw [run_ofBroadcast, BroadcastChor.project_eq_denote]

/-- `epp_sdist_zero` at the parametric run. -/
theorem epp_sdist_zero_of_instr (p : Party cfg) (n : Nat) (C : BroadcastChor cfg Out) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => C.projectITreeN p n)
      (fun () => embedSPComp n (ofBroadcast C).run) = 0 := by
  rw [run_ofBroadcast]
  exact epp_sdist_zero p n C

/-- The first activation of the network of the projections of a classical choreography that
satisfies knowledge of choice is its centralised run: the classical projection theorem. -/
theorem cProjNetH_run {P α : Type} [DecidableEq P] (c : IChor cSig P α) (hc : c.Known)
    (hio : c.IOFree) (p₀ : P) :
    (projNetH p₀ ()).run (initProg c p₀) =
      c.run >>= fun a => pure (a, fun _ => ProgE.ret ()) :=
  projNetH_run c hc hio p₀

end ClassicalInstance

end CatCrypt.Crypto.Choreography.Instr

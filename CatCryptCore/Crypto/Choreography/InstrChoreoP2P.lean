/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoClassical
public import CatCryptCore.Crypto.Choreography.PointToPoint

/-!
# Point-to-point choreographies as choreographies over the instrument signature of `SPComp`

A point-to-point choreography (`Chor`) is a parametric choreography over `cSig` (`ofChor`):
a broadcast is an action of its party, and a communication `comm s r c k k'` is an action of
the sender `s` followed by a `tell` of its outcome to the receiver `r`. The centralised run of
the translation is `Chor.denote`. The bystander branch `k'` of a communication does not occur
in `Chor.denote` and does not occur in the translation: a bystander runs the projection of
the receiver branch `k`, which under knowledge of choice does not depend on the value.

Knowledge of choice is a hypothesis on the choreography (`KnownChor`): the projection of a
continuation at a party that does not learn the value is the same at all values. The parties
that learn the value of a broadcast are its actor alone, and those of a communication are its
sender and its receiver. Under it the network of the projected parties computes
`Chor.denote`, for choreographies with `comm`; `Chor.flattenAll_bcastOnly_eq_denote` covers
`Chor.IsBcastOnly` only.

## Main definitions

* `ofChor`: a point-to-point choreography as a parametric choreography.
* `KnownChor`: knowledge of choice for a point-to-point choreography.
* `twoChor`: a two-party choreography with a communication and a branch on its value.

## Main results

* `run_ofChor`: the parametric run of a point-to-point choreography is `Chor.denote`.
* `ofChor_toChor`: the translation extends `ofBroadcast` along `BroadcastChor.toChor`.
* `known_ofChor`: `KnownChor C` implies `(ofChor C).Known`.
* `chorProjNetH_run`: the projection theorem for point-to-point choreographies. The first
  activation of the network of the projected parties is `Chor.denote`.
* `knownChor_twoChor`, `twoChor_projNetH_run`: the hypothesis holds at `twoChor`.

## References

* L. Cruz-Filipe, F. Montesi, M. Peressotti, *A Formal Theory of Choreographic Programming*,
  J. Autom. Reasoning 67 (2023): correctness of endpoint projection (`chorProjNetH_run`).
* F. Montesi, *Introduction to Choreographies*, Cambridge University Press 2023, ch. 4 and 6:
  merge and knowledge of choice (`KnownChor`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Elgot
open CatCrypt.Crypto.Party (ProgE)

section PointToPoint

variable {cfg : ChoreoConfig} {Out : Type} [Encodable cfg.Val] [Inhabited cfg.Val]

/-- A point-to-point choreography as a parametric choreography: a broadcast is an action of
its party on outcome codes, and a communication is an action of the sender followed by a
`tell` of the outcome to the receiver. -/
noncomputable def ofChor : Chor cfg Out → IChor cSig (Party cfg) Out
  | .ret a => .ret a
  | .bcast p c k => .op p false ⟨SPComp.map Encodable.encode c, fun h => Bool.noConfusion h⟩
      fun n => ofChor (k ((Encodable.decode n).getD default))
  | .comm s r c k _ => .op s false ⟨SPComp.map Encodable.encode c, fun h => Bool.noConfusion h⟩
      fun n => .tell s r n fun m => ofChor (k ((Encodable.decode m).getD default))

/-- The parametric run of a point-to-point choreography is its centralised semantics. -/
theorem run_ofChor (C : Chor cfg Out) : (ofChor C).run = C.denote := by
  induction C with
  | ret a => rfl
  | bcast p c k ih =>
    simp only [ofChor, IChor.run, Chor.denote, ih]
    change SPComp.bind (SPComp.bind c fun a => SPComp.pure (Encodable.encode a)) _ = _
    simp [SPComp.bind_assoc, SPComp.pure_bind]
  | comm s r c k k' ih _ =>
    simp only [ofChor, IChor.run, Chor.denote, ih]
    change SPComp.bind (SPComp.bind c fun a => SPComp.pure (Encodable.encode a)) _ = _
    simp [SPComp.bind_assoc, SPComp.pure_bind]

/-- The translation of point-to-point choreographies extends `ofBroadcast`. -/
theorem ofChor_toChor (C : BroadcastChor cfg Out) : ofChor C.toChor = ofBroadcast C := by
  induction C with
  | ret a => rfl
  | act p c k ih => simp only [BroadcastChor.toChor, ofChor, ofBroadcast, ih]

/-- **Knowledge of choice** for a point-to-point choreography: the projection of a
continuation at a party that does not learn the value is the same at all values. The value of
a broadcast is learnt by its actor, in control after the step; the value of a communication
is learnt by its sender and by its receiver, in control after the step. -/
inductive KnownChor : Chor cfg Out → Prop
  /-- The end of the run. -/
  | ret (a : Out) : KnownChor (.ret a)
  /-- The value of a broadcast is used by its party only. -/
  | bcast (p : Party cfg) (c : SPComp cfg.Val) (k : cfg.Val → Chor cfg Out) :
      (∀ v, KnownChor (k v)) →
      (∀ q, q ≠ p → ∀ v w, proj q (ofChor (k v)) p = proj q (ofChor (k w)) p) →
      KnownChor (.bcast p c k)
  /-- The value of a communication is used by its sender and its receiver only. -/
  | comm (s r : Party cfg) (c : SPComp cfg.Val) (k : cfg.Val → Chor cfg Out)
      (k' : Chor cfg Out) :
      (∀ v, KnownChor (k v)) →
      (∀ q, q ≠ s → q ≠ r → ∀ v w, proj q (ofChor (k v)) r = proj q (ofChor (k w)) r) →
      KnownChor (.comm s r c k k')

/-- The translation of a choreography that satisfies knowledge of choice satisfies knowledge
of choice. -/
theorem known_ofChor {C : Chor cfg Out} (hC : KnownChor C) : (ofChor C).Known := by
  induction hC with
  | ret a => exact .ret a
  | bcast p c k _ hinv ih =>
    simp only [ofChor]
    exact .op p false _ _ (fun n => ih _) fun q hq n => hinv q hq _ _
  | comm s r c k k' _ hinv ih =>
    simp only [ofChor]
    refine .op s false _ _
      (fun n => .tell s r n (fun m => ofChor (k ((Encodable.decode m).getD default))) (ih _)
        fun q hqs hqr => hinv q hqs hqr _ _) fun q hq n => ?_
    simp [proj, passTok_self, hq]

/-- The translation of a point-to-point choreography has no external output. -/
theorem ioFree_ofChor (C : Chor cfg Out) : (ofChor C).IOFree := by
  induction C with
  | ret a => exact .ret a
  | bcast p c k ih =>
    simp only [ofChor]
    exact .op p false _ _ fun n => ih _
  | comm s r c k k' ih ih' =>
    simp only [ofChor]
    exact .op s false _ _ fun n =>
      .tell s r n (fun m => ofChor (k ((Encodable.decode m).getD default))) (ih _)

/-- **The projection theorem for point-to-point choreographies.** The first activation of the
network of the projections of a choreography that satisfies knowledge of choice is its
centralised semantics, after which every party has returned. -/
theorem chorProjNetH_run (C : Chor cfg Out) (hC : KnownChor C) (p₀ : Party cfg) :
    (projNetH p₀ ()).run (initProg (ofChor C) p₀) =
      C.denote >>= fun a => pure (a, fun _ => ProgE.ret ()) := by
  rw [← run_ofChor]
  exact cProjNetH_run (ofChor C) (known_ofChor hC) (ioFree_ofChor C) p₀

end PointToPoint

section TwoParty

/-- The configuration of two parties with Boolean values. -/
abbrev twoCfg : ChoreoConfig := ⟨2, Bool⟩

/-- A two-party choreography with a communication and a branch: party `0` sends a bit to
party `1`, which returns `0` at `true` and otherwise broadcasts a second bit and returns
`1`. -/
noncomputable def twoChor (c c' : SPComp Bool) : Chor twoCfg ℕ :=
  .comm 0 1 c (fun v => if v then .ret 0 else .bcast 1 c' fun _ => .ret 1) (.ret 0)

/-- The two-party choreography with a branch satisfies knowledge of choice. -/
theorem knownChor_twoChor (c c' : SPComp Bool) : KnownChor (twoChor c c') := by
  refine KnownChor.comm (cfg := twoCfg) 0 1 c _ _ (fun v => ?_) fun q h0 h1 => ?_
  · cases v
    · exact KnownChor.bcast (cfg := twoCfg) 1 c' _ (fun _ => .ret 1) fun _ _ _ _ => rfl
    · exact .ret 0
  · grind

/-- The projection theorem at the two-party choreography with a branch. -/
theorem twoChor_projNetH_run (c c' : SPComp Bool) (p₀ : Party twoCfg) :
    (projNetH p₀ ()).run (initProg (ofChor (twoChor c c')) p₀) =
      (twoChor c c').denote >>= fun a => pure (a, fun _ => ProgE.ret ()) :=
  chorProjNetH_run _ (knownChor_twoChor c c') p₀

end TwoParty

end CatCrypt.Crypto.Choreography.Instr

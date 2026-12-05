/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ACD19.Session
public import CatCryptCore.Crypto.Messaging.SMScheme
public import CatCryptCore.Refinement.RRelWRP
public import RefinementWP.Compose

/-!
# Simulations of messaging schemes as refinement squares

The module has no counterpart in ACD19: it states simulations between schemes in the
refinement weakest precondition, a proof device of this development.

A simulation step of schemes is a refinement square of partial state transformers of the
refinement weakest precondition `wrp`. The total form `stepT f` of a partial step
`f : S → Option (S × C)` returns the optional output and keeps the state when the step fails;
`optD (stepT f')` refines `optD (stepT f)` at the concretization of a relation `ρ` of states
exactly when `f'` simulates `f` along `ρ` with outputs encoded by `enc`, failure included
(`optionRel_iff_refines`).

Two simulation judgments are stated as squares.

* `SMScheme.Sim` (core, `Messaging/SMScheme.lean`): the four operations that act on a party
  state, `ratchet`, `recv`, `send` and `expose`, each give a square
  (`smSim_ratchet_refines`, `smSim_recv_refines`, `smSim_send_refines`,
  `smSim_expose_refines`), and the squares with the equations of the initialisation and the
  ideal ciphertexts give the simulation back (`smSim_of_refines`). The fields `init`, `init_rel`
  and `idealCt` constrain a distribution, a relation of the encoded initial states and a
  distribution of ciphertexts, and are not steps of a state; they are the hypotheses of
  `smSim_of_refines` beside the squares.
* `SessionScheme.Sim` (`ACD19/Session.lean`): `Send` and `Rcv` give squares
  (`sessionSim_send_refines`, `sessionSim_rcv_refines`) and the squares give the simulation
  back (`sessionSim_of_refines`), at a constant invariant `Small n = Inv`. The fields `initA`,
  `initB` and `hdr` are equations of constants and not steps. At a family `Small n` that grows
  with `n`, a call leads from level `n` to level `n + 1`, and a single square has one relation
  of states before and after the call; the forward direction is therefore stated at the
  constant invariant, where the simulation and its squares are equivalent.

Squares of one operation paste vertically along state relations (`step_refines_vcomp`).

## Main definitions

* `stepT`, `totalStep` — the total form of a partial step, and a total operation as a step

## Main results

* `optionRel_iff_refines` — a simulation step is a refinement square
* `smSim_send_refines`, `smSim_ratchet_refines`, `smSim_recv_refines`, `smSim_expose_refines`
* `smSim_of_refines` — the squares give `SMScheme.Sim`
* `sessionSim_send_refines`, `sessionSim_rcv_refines`, `sessionSim_of_refines`
* `step_refines_vcomp` — vertical pasting of squares
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.ACD19.SessionRefines

open CatCrypt.Core CatCrypt.Prob CatCrypt.Relational CatCrypt.Crypto
open CatCrypt.Crypto.Messaging.ACD19 CatCrypt.Crypto.Messaging.ACD19.Session
open CatCrypt.Refinement.WRP RefinementWP Std.WP Lean.Order

/-! ## A simulation step is a refinement square -/

section Bridge

variable {S S' S'' C C' C'' : Type}

/-- The total form of a partial step: the result is the optional output, and a failed step
keeps the state. -/
def stepT (f : S → Option (S × C)) (s : S) : Option (Option C × S) :=
  some ((f s).map Prod.snd, ((f s).map Prod.fst).getD s)

/-- A total operation `g` as a partial step that always succeeds. -/
def totalStep (g : S → S × C) (s : S) : Option (S × C) := some (g s)

/-- The transformer of the total form of a step is the angelic transformer of its graph. -/
theorem wp_optD_stepT (f : S → Option (S × C)) (Q : Option C → S → Prop) (s : S) :
    wp (optD (stepT f)) Q (bot : Unit) s ↔ ∃ v s', stepT f s = some (v, s') ∧ Q v s' := by
  simp [wp_optD_apply, stepT]

/-- **A simulation step is a refinement square.** The step `f'` simulates `f` along `ρ` with
outputs encoded by `enc`, failure included, exactly when the total form of `f'` refines that
of `f` at the concretization of `ρ`. -/
theorem optionRel_iff_refines (ρ : S' → S → Prop) (enc : C → C') (f' : S' → Option (S' × C'))
    (f : S → Option (S × C)) :
    (∀ x' x, ρ x' x → Option.Rel (fun y' y => ρ y'.1 y.1 ∧ y'.2 = enc y.2) (f' x') (f x)) ↔
      Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
        (optD (stepT f')) (optD (stepT f))
        (fun v b _ => Option.Rel (fun c' c => c' = enc c) v b) := by
  rw [refines_optD_iff (T := fun s v s' => stepT f' s = some (v, s'))
    (Rv := fun b v => Option.Rel (fun c' c => c' = enc c) v b) (optD (stepT f'))
    (wp_optD_stepT f')]
  constructor
  · intro h s a p hs hf
    have h1 := h s a hs
    simp only [stepT, Option.some.injEq] at hf ⊢
    subst hf
    generalize f' s = u at h1 ⊢
    generalize f a = w at h1 ⊢
    cases h1 with
    | none => exact ⟨_, _, rfl, .none, hs⟩
    | some hy => exact ⟨_, _, rfl, .some hy.2, hy.1⟩
  · intro h x' x hx
    obtain ⟨v, s', hst, hv, hρ⟩ := h x' x _ hx rfl
    simp only [stepT, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    rcases hfa : f x with _ | y <;> rcases hfs : f' x' with _ | y' <;>
      simp only [hfa, hfs, Option.map_none, Option.map_some, Option.getD_none,
        Option.getD_some] at hv hρ ⊢ <;>
      first
        | exact .none
        | (cases hv with | some hc => exact .some ⟨hρ, hc⟩)
        | cases hv

/-- **Vertical pasting of two step squares** along state relations; the statement is at
arbitrary abstract programs, so it applies to the square of every operation. -/
theorem step_refines_vcomp {ρ₂ : S'' → S' → Prop} {ρ₁ : S' → S → Prop}
    {c : MonoPT S'' (Option C'')} {b : MonoPT S' (Option C')} {a : MonoPT S (Option C)}
    {Q₂ : Option C'' → Option C' → S'' → Prop} {Q₁ : Option C' → Option C → S' → Prop}
    (h₁ : Refines top (Concretization.ofStateRel ρ₁) (fun _ : Unit => (bot : Unit)) b a Q₁)
    (h₂ : Refines top (Concretization.ofStateRel ρ₂) (fun _ : Unit => (bot : Unit)) c b Q₂) :
    Refines top ((Concretization.ofStateRel ρ₂).comp (Concretization.ofStateRel ρ₁))
      (fun _ : Unit => (bot : Unit)) c a ((Concretization.ofStateRel ρ₂).relComp Q₂ Q₁) :=
  Refines.vcomp_top (γ₂ := Concretization.ofStateRel ρ₂) (γ₁ := Concretization.ofStateRel ρ₁)
    (eps₂ := fun _ : Unit => (bot : Unit)) (eps₁ := fun _ : Unit => (bot : Unit))
    (Concretization.ofStateRel_supPreserving ρ₂) h₁ h₂

end Bridge

/-! ## `SMScheme.Sim` -/

section SMSim

variable {St Pub Rand W Ct Leak St' Pub' Ct' Leak' : Type}
  {M' : Messaging.SMScheme St' Pub' Rand W Ct' Leak'}
  {M : Messaging.SMScheme St Pub Rand W Ct Leak}
  {ρ : St' → St → Prop} {encP : Pub → Pub'} {encC : Ct → Ct'} {encL : Leak → Leak'}
  {encI : St → St'}

/-- The sending step of a simulation of `SMScheme` as a refinement square. -/
theorem smSim_send_refines (h : M'.Sim M ρ encP encC encL encI) (m : W × W) :
    Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT fun x' => M'.send x' m)) (optD (stepT fun x => M.send x m))
      (fun v b _ => Option.Rel (fun c' c => c' = encC c) v b) :=
  (optionRel_iff_refines ρ encC _ _).1 fun x' x hx => h.send x' x m hx

/-- The epoch-opening step of a simulation of `SMScheme` as a refinement square, at the same
randomness. -/
theorem smSim_ratchet_refines (h : M'.Sim M ρ encP encC encL encI) (r : Rand) :
    Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT (totalStep fun x' => M'.ratchet x' r)))
      (optD (stepT (totalStep fun x => M.ratchet x r)))
      (fun v b _ => Option.Rel (fun c' c => c' = encP c) v b) :=
  (optionRel_iff_refines ρ encP _ _).1 fun x' x hx => .some (h.ratchet x' x r hx)

/-- The receiving step of a simulation of `SMScheme` as a refinement square, at the encoded
public value. -/
theorem smSim_recv_refines (h : M'.Sim M ρ encP encC encL encI) (T : Pub) :
    Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT (totalStep fun x' => (M'.recv x' (encP T), ()))))
      (optD (stepT (totalStep fun x => (M.recv x T, ()))))
      (fun v b _ => Option.Rel (fun c' c => c' = (id c : Unit)) v b) :=
  (optionRel_iff_refines ρ (id : Unit → Unit) _ _).1 fun x' x hx =>
    .some ⟨h.recv x' x T hx, rfl⟩

/-- The corruption of a simulation of `SMScheme` as a refinement square: the state is kept and
the answers are encoded. -/
theorem smSim_expose_refines (h : M'.Sim M ρ encP encC encL encI) :
    Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT (totalStep fun x' => (x', M'.expose x'))))
      (optD (stepT (totalStep fun x => (x, M.expose x))))
      (fun v b _ => Option.Rel (fun c' c => c' = encL c) v b) :=
  (optionRel_iff_refines ρ encL _ _).1 fun x' x hx => .some ⟨hx, h.expose x' x hx⟩

/-- **The squares of the four operations, the equation of the initialisation, the relation of
the encoded initial states and the equation of the ideal ciphertexts give the simulation.** The
converse of the four `smSim_*_refines`. -/
theorem smSim_of_refines
    (hinit : M'.init = SPComp.bind M.init fun i => SPComp.pure (encP i.1, encI i.2.1, encI i.2.2))
    (hrel : ∀ x, ρ (encI x) x)
    (hratchet : ∀ r, Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT (totalStep fun x' => M'.ratchet x' r)))
      (optD (stepT (totalStep fun x => M.ratchet x r)))
      (fun v b _ => Option.Rel (fun c' c => c' = encP c) v b))
    (hrecv : ∀ T, Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT (totalStep fun x' => (M'.recv x' (encP T), ()))))
      (optD (stepT (totalStep fun x => (M.recv x T, ()))))
      (fun v b _ => Option.Rel (fun c' c => c' = (id c : Unit)) v b))
    (hsend : ∀ m, Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT fun x' => M'.send x' m)) (optD (stepT fun x => M.send x m))
      (fun v b _ => Option.Rel (fun c' c => c' = encC c) v b))
    (hexpose : Refines top (Concretization.ofStateRel ρ) (fun _ : Unit => (bot : Unit))
      (optD (stepT (totalStep fun x' => (x', M'.expose x'))))
      (optD (stepT (totalStep fun x => (x, M.expose x))))
      (fun v b _ => Option.Rel (fun c' c => c' = encL c) v b))
    (hideal : M'.idealCt = M.idealCt.map encC) :
    M'.Sim M ρ encP encC encL encI where
  init := hinit
  init_rel := hrel
  ratchet x' x r hx := by
    have h1 := (optionRel_iff_refines _ _ _ _).2 (hratchet r) x' x hx
    simp only [totalStep] at h1
    cases h1 with | some hy => exact hy
  recv x' x T hx := by
    have h1 := (optionRel_iff_refines _ _ _ _).2 (hrecv T) x' x hx
    simp only [totalStep] at h1
    cases h1 with | some hy => exact hy.1
  send x' x m hx := (optionRel_iff_refines _ _ _ _).2 (hsend m) x' x hx
  expose x' x hx := by
    have h1 := (optionRel_iff_refines _ _ _ _).2 hexpose x' x hx
    simp only [totalStep] at h1
    cases h1 with | some hy => exact hy.2
  idealCt := hideal

end SMSim

/-! ## `SessionScheme.Sim` -/

section Session

variable {K CA CS CR S S' H : Type}

/-- The `Send` step of a simulation of session schemes at a constant invariant, as a refinement
square along `s' = enc s ∧ Inv s`, at equal ciphertexts. -/
theorem sessionSim_send_refines {SM' : SessionScheme K CA CS CR S' H}
    {SM : SessionScheme K CA CS CR S H} {enc : S → S'} {Inv : S → Prop} {N : ℕ} (hN : 0 < N)
    (h : SM'.Sim SM enc (fun _ => Inv) N) (P : Party) (m : Bytes) (cs : CS) :
    Refines top (Concretization.ofStateRel fun s' s => s' = enc s ∧ Inv s)
      (fun _ : Unit => (bot : Unit)) (optD (stepT fun s' => SM'.send P s' m cs))
      (optD (stepT fun s => SM.send P s m cs))
      (fun v b _ => Option.Rel (fun c' c => c' = id c) v b) := by
  refine (optionRel_iff_refines _ id _ _).1 fun x' x hx => ?_
  obtain ⟨rfl, hinv⟩ := hx
  have h1 := h.send 0 P x m cs hN hinv
  have h2 := h.small_send 0 P x m cs
  rw [h1]
  generalize SM.send P x m cs = w at h2 ⊢
  cases w with
  | none => exact .none
  | some y => exact .some ⟨⟨rfl, h2 y hinv rfl⟩, rfl⟩

/-- The `Rcv` step of a simulation of session schemes at a constant invariant, as a refinement
square along `s' = enc s ∧ Inv s`, at equal outputs. -/
theorem sessionSim_rcv_refines {SM' : SessionScheme K CA CS CR S' H}
    {SM : SessionScheme K CA CS CR S H} {enc : S → S'} {Inv : S → Prop} {N : ℕ} (hN : 0 < N)
    (h : SM'.Sim SM enc (fun _ => Inv) N) (P : Party) (c : Bytes) (cr : CR) :
    Refines top (Concretization.ofStateRel fun s' s => s' = enc s ∧ Inv s)
      (fun _ : Unit => (bot : Unit)) (optD (stepT fun s' => SM'.rcv P s' c cr))
      (optD (stepT fun s => SM.rcv P s c cr))
      (fun v b _ => Option.Rel (fun c' c => c' = id c) v b) := by
  refine (optionRel_iff_refines _ id _ _).1 fun x' x hx => ?_
  obtain ⟨rfl, hinv⟩ := hx
  have h1 := h.rcv 0 P x c cr hN hinv
  have h2 := h.small_rcv 0 P x c cr
  rw [h1]
  generalize SM.rcv P x c cr = w at h2 ⊢
  cases w with
  | none => exact .none
  | some y => exact .some ⟨⟨rfl, h2 y hinv rfl⟩, rfl⟩

/-- The squares of `Send` and `Rcv` at an encoding with an invariant, with the equations of the
initialisations and of the header, give the simulation of session schemes at every range; the
converse of `sessionSim_send_refines` and `sessionSim_rcv_refines`. -/
theorem sessionSim_of_refines (SM' : SessionScheme K CA CS CR S' H)
    (SM : SessionScheme K CA CS CR S H) (enc : S → S') (Inv : S → Prop)
    (hA : ∀ k ca, SM'.initA k ca = (SM.initA k ca).map enc)
    (hB : ∀ k, SM'.initB k = (SM.initB k).map enc) (hh : SM'.hdr = SM.hdr)
    (hiA : ∀ k ca s, SM.initA k ca = some s → Inv s)
    (hiB : ∀ k s, SM.initB k = some s → Inv s)
    (hs : ∀ P m cs, Refines top (Concretization.ofStateRel fun s' s => s' = enc s ∧ Inv s)
      (fun _ : Unit => (bot : Unit)) (optD (stepT fun s' => SM'.send P s' m cs))
      (optD (stepT fun s => SM.send P s m cs))
      (fun v b _ => Option.Rel (fun c' c => c' = id c) v b))
    (hr : ∀ P c cr, Refines top (Concretization.ofStateRel fun s' s => s' = enc s ∧ Inv s)
      (fun _ : Unit => (bot : Unit)) (optD (stepT fun s' => SM'.rcv P s' c cr))
      (optD (stepT fun s => SM.rcv P s c cr))
      (fun v b _ => Option.Rel (fun c' c => c' = id c) v b)) (N : ℕ) :
    SM'.Sim SM enc (fun _ => Inv) N where
  initA := hA
  initB := hB
  hdr := hh
  send n P s m cs _ hsm := by
    have h1 := (optionRel_iff_refines _ id _ _).2 (hs P m cs) (enc s) s ⟨rfl, hsm⟩
    generalize SM'.send P (enc s) m cs = u at h1 ⊢
    generalize SM.send P s m cs = w at h1 ⊢
    cases h1 with
    | none => rfl
    | some hy => exact congrArg some (Prod.ext hy.1.1 hy.2)
  rcv n P s c cr _ hsm := by
    have h1 := (optionRel_iff_refines _ id _ _).2 (hr P c cr) (enc s) s ⟨rfl, hsm⟩
    generalize SM'.rcv P (enc s) c cr = u at h1 ⊢
    generalize SM.rcv P s c cr = w at h1 ⊢
    cases h1 with
    | none => rfl
    | some hy => exact congrArg some (Prod.ext hy.1.1 hy.2)
  small_initA := hiA
  small_initB := hiB
  small_succ _ _ h := h
  small_send n P s m cs x hsm hx := by
    have h1 := (optionRel_iff_refines _ id _ _).2 (hs P m cs) (enc s) s ⟨rfl, hsm⟩
    generalize SM'.send P (enc s) m cs = u at h1
    rw [hx] at h1
    cases h1 with | some hy => exact hy.1.2
  small_rcv n P s c cr x hsm hx := by
    have h1 := (optionRel_iff_refines _ id _ _).2 (hr P c cr) (enc s) s ⟨rfl, hsm⟩
    generalize SM'.rcv P (enc s) c cr = u at h1
    rw [hx] at h1
    cases h1 with | some hy => exact hy.1.2

end Session

end CatCrypt.Crypto.Messaging.ACD19.SessionRefines

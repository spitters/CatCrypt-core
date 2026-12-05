/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody
public import CatCryptCore.CryptoVerif.Ctx
public import CatCryptCore.CryptoVerif.Event
public import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Games without an event

CryptoVerif's `success` for a query `event(e) ==> false` on the syntax of the game language: a
game none of whose bodies executes the event `e` (by `event e(M̃)` or `event_abort e`) executes it
with probability `0`, for an encoding of events that maps only `e` to the watched event.

The proof is an invariant of runs of bodies: the lowering of a body without `e` has no effect
`event e`, so the events of a run of a call program, which the memory handler appends one by one,
are not named `e`; the bound follows from `success_event_conf`.

## Main results

* `Body.hasEvent`, `Branches.hasEvent`, `OSet.hasEvent`, `Pkg.hasEvent` — whether a body, the
  branches of a `find`, an oracle set or a package executes the event `e`.
* `CvOp.NoEv`, `Body.lower_noEv`, `Prog.run_noEv` — effects other than the event `e`, the
  lowering of a body without `e`, and the events of its runs.
* `Pkg.eventBound_of_not_hasEvent` — the event bound `0` for a game without the event.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Occurrences of an event -/

mutual

/-- Whether a body executes the event `e`, by `event e(M̃)` or `event_abort e`. -/
def Body.hasEvent (e : S.EvName) : Body S Imp → Bool
  | .ret _ _ | .yield => false
  | .abort e' => e' == e
  | .event e' _ k => e' == e || k.hasEvent e
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .insert _ _ k | .call _ _ _ k => k.hasEvent e
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.hasEvent e || k₂.hasEvent e
  | .find bs k => Branches.hasEvent e bs || k.hasEvent e

/-- Whether a branch of a `find` executes the event `e`. -/
def Branches.hasEvent (e : S.EvName) : Branches S Imp → Bool
  | .nil => false
  | .cons _ _ _ k rest => k.hasEvent e || Branches.hasEvent e rest

end

/-- Whether a body of an oracle set executes the event `e`. -/
def OSet.hasEvent (e : S.EvName) : OSet S Imp I → Bool
  | .nil => false
  | .par Q₁ Q₂ => Q₁.hasEvent e || Q₂.hasEvent e
  | .repl _ _ Q => Q.hasEvent e
  | .decl _ _ b _ => b.hasEvent e

/-- Whether a body of a package, in its initial oracle set or in the oracle set of a site,
executes the event `e`. -/
def Pkg.hasEvent (e : S.EvName) (P : Pkg S Imp I) : Bool :=
  P.oracles.hasEvent e || P.sites.any fun s => s.2.hasEvent e

/-- An oracle set has no body with the event `e` exactly when it does not execute `e`. -/
theorem OSet.allDecl_not_hasEvent (e : S.EvName) :
    ∀ Q : OSet S Imp I, Q.allDecl (fun _ b _ => !b.hasEvent e) = !Q.hasEvent e
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp [OSet.allDecl, OSet.hasEvent, OSet.allDecl_not_hasEvent e Q₁,
      OSet.allDecl_not_hasEvent e Q₂]
  | .repl _ _ Q => OSet.allDecl_not_hasEvent e Q
  | .decl .. => rfl

/-- The body of an instance of a package without the event `e` does not execute `e`. -/
theorem Pkg.hasEvent_inst (ρ : ParamVal) {P : Pkg S Imp I} {e : S.EvName}
    (h : P.hasEvent e = false) {av : AvailMap} {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S Imp} (hi : P.inst? ρ av o ĩ = some (ι, xs, b)) :
    b.hasEvent e = false := by
  have hall : P.allDecl (fun _ b _ => !b.hasEvent e) = true := by
    simp only [Pkg.hasEvent, Bool.or_eq_false_iff, List.any_eq_false] at h
    simp only [Pkg.allDecl, OSet.allDecl_not_hasEvent, h.1, Bool.not_false, Bool.true_and,
      List.all_eq_true]
    intro s hs
    simpa using h.2 s hs
  obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P hall hi
  simpa using hg

/-! ## Runs without an event -/

/-- An effect other than the event `e`. -/
def CvOp.NoEv (e : S.EvName) : CvOp S Imp → Prop
  | .event e' _ => e' ≠ e
  | _ => True

section Run

variable (ρ : ParamVal) (e : S.EvName)

mutual

/-- The lowering of a body without the event `e` has no effect `event e`. -/
theorem Body.lower_noEv (ι : IdxEnv) : ∀ (b : Body S Imp), b.hasEvent e = false →
    ∀ s : HSt S, Prog.Safe (memH ρ) (fun op _ => op.NoEv e) (fun _ _ => True) (b.lower ρ ι) s
  | .ret _ _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .yield, _, _ => trivial
  | .abort e', h, _ => ⟨by simpa [Body.hasEvent, CvOp.NoEv] using h, fun _ _ => trivial⟩
  | .sample _ _ k, h, _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_noEv ι k h _⟩⟩
  | .assign _ _ k, h, _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_noEv ι k h _⟩⟩
  | .letPat _ _ k₁ k₂, h, _ => by
    simp only [Body.hasEvent, Bool.or_eq_false_iff] at h
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r _ => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_noEv ι k₂ h.2 _
    · exact ⟨trivial, fun _ _ => Body.lower_noEv ι k₁ h.1 _⟩
  | .setCell _ _ k, h, _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_noEv ι k h _⟩⟩
  | .ite _ k₁ k₂, h, _ => by
    simp only [Body.hasEvent, Bool.or_eq_false_iff] at h
    refine ⟨trivial, fun _ _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_noEv ι k₁ h.1 _
    · exact Body.lower_noEv ι k₂ h.2 _
  | .find bs k, h, _ => by
    simp only [Body.hasEvent, Bool.or_eq_false_iff] at h
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_noEv ι k h.2 _
    · exact ⟨trivial, fun _ _ => Branches.lower_noEv ι bs jv.1 h.1 _⟩
  | .event e' _ k, h, _ => by
    simp only [Body.hasEvent, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨trivial, fun _ _ => ⟨h.1, fun _ _ => Body.lower_noEv ι k h.2 _⟩⟩
  | .insert _ _ k, h, _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_noEv ι k h _⟩⟩
  | .get _ _ _ k₁ k₂, h, _ => by
    simp only [Body.hasEvent, Bool.or_eq_false_iff] at h
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_noEv ι k₂ h.2 _
    · exact ⟨trivial, fun _ _ => Body.lower_noEv ι k₁ h.1 _⟩
  | .call _ _ _ k, h, _ =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_noEv ι k h _⟩⟩⟩
  | .hybrid _ _ b₁ b₀, h, _ => by
    simp only [Body.hasEvent, Bool.or_eq_false_iff] at h
    simp only [Body.lower]
    split
    · exact Body.lower_noEv ι b₁ h.1 _
    · exact Body.lower_noEv ι b₀ h.2 _

/-- The lowering of a branch of a `find` without the event `e` has no effect `event e`. -/
theorem Branches.lower_noEv (ι : IdxEnv) : ∀ (bs : Branches S Imp) (j : ℕ),
    Branches.hasEvent e bs = false → ∀ s : HSt S,
    Prog.Safe (memH ρ) (fun op _ => op.NoEv e) (fun _ _ => True) (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _ => trivial
  | .cons _ _ _ k _, 0, h, s => by
    simp only [Branches.hasEvent, Bool.or_eq_false_iff] at h
    exact Body.lower_noEv ι k h.1 s
  | .cons _ _ _ _ rest, j + 1, h, s => by
    simp only [Branches.hasEvent, Bool.or_eq_false_iff] at h
    exact Branches.lower_noEv ι rest j h.2 s

end

/-- An effect of the memory handler other than the event `e` adds no event named `e`. -/
theorem memH_noEv {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hr : (memH ρ op s).Returns r) (hop : op.NoEv e) (hs : ∀ ev ∈ s.2, ev.1 ≠ e) :
    ∀ ev ∈ r.2.2, ev.1 ≠ e := by
  cases op <;> simp only [memH, OracleAdv.returns_ret_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_query_iff] at hr
  all_goals grind [CvOp.NoEv]

/-- A run whose effects are not the event `e`, from a state without an event named `e`, ends
in a state without an event named `e`. -/
theorem Prog.run_noEv {α : Type} (prog : Prog S Imp α) (s : HSt S)
    (hp : Prog.Safe (memH ρ) (fun op _ => op.NoEv e) (fun _ _ => True) prog s)
    (hs : ∀ ev ∈ s.2, ev.1 ≠ e) {x : α × HSt S} (hr : (Prog.run (memH ρ) prog s).Returns x) :
    ∀ ev ∈ x.2.2, ev.1 ≠ e := by
  induction prog generalizing s with
  | pure a => rw [(OracleAdv.returns_ret_iff _ _).1 hr]; exact hs
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    exact ih r.1 r.2 (hp.2 r hr1) (memH_noEv ρ e hr1 hp.1 hs) hr2

/-- The draws of the first activation have no effect `event e`. -/
theorem initFold_noEv : ∀ (l : List (Var × S.Ty)) (s : HSt S),
    Prog.Safe (memH ρ) (fun op _ => op.NoEv e) (fun _ _ => True)
      (initFold l (.pure ()) : Prog S Imp Unit) s
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, fun _ _ => ⟨trivial, fun r' _ => initFold_noEv l r'.2⟩⟩

/-- The call program of a body without the event `e` has no effect `event e`. -/
theorem Pkg.callProg_noEv (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (hb : b.hasEvent e = false)
    (s : HSt S) :
    Prog.Safe (memH ρ) (fun op _ => op.NoEv e) (fun _ _ => True)
      (P.callProg ρ started ι xs vs b) s := by
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_
    fun _ _ _ => ⟨trivial, fun r _ => Body.lower_noEv ρ e ι b hb r.2⟩
  cases started
  · exact initFold_noEv ρ e P.init s
  · trivial

end Run

/-! ## The event bound -/

/-- **`success` for an event on the syntax.** A game none of whose bodies executes the event
`e₀`, with an encoding of events that maps only `e₀` to the event `e'`, executes `e'` with
probability `0`. -/
theorem Pkg.eventBound_of_not_hasEvent (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)
    {e₀ : S.EvName} (hG : G.hasEvent e₀ = false) {e' : I.Ev}
    (henc : ∀ e args, enc.ev e args = e' → e = e₀) :
    CvEventBound (G.game ρ enc) e' fun _ _ => 0 := by
  refine success_event_conf e' (fun _ => True) trivial fun c a _ _ r hr => ⟨trivial, fun hmem => ?_⟩
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have hret := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
  simp only [Pkg.den] at hret
  split at hret
  · rw [(OracleAdv.returns_ret_iff _ _).1 hret] at hmem
    simp at hmem
  · rename_i ι xs b hi
    obtain ⟨y, hy1, hy2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hret
    rw [(OracleAdv.returns_ret_iff _ _).1 hy2] at hmem
    have hev := Prog.run_noEv ρ e₀ _ _
      (Pkg.callProg_noEv ρ e₀ G _ ι xs _ b (Pkg.hasEvent_inst ρ hG hi) _) (by simp) hy1
    simp only [List.mem_map] at hmem
    obtain ⟨ev, hev', heq⟩ := hmem
    exact hev ev hev' (henc _ _ heq)

end CatCrypt.GameLang

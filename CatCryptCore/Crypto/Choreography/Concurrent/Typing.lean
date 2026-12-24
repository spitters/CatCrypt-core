/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Label
public import CatCryptCore.Crypto.Choreography.Concurrent.Source

/-!
# Viaduct information-flow typing

The information-flow type system of Acay, Gancher, Recto and Myers, "Secure Synthesis of
Distributed Cryptographic Applications" (CSF 2024, §V-D1, Fig. 9), stated on the source
statements `Stmt LL H (Label H)` of `Source`. The downgrading rules enforce nonmalleable
information flow (Cecchetti, Myers and Arden, CCS 2017): declassified data is trusted
(robust declassification) and endorsed data is public (transparent endorsement), both
expressed by requiring the source and target labels to be uncompromised.

## Main definitions

* `Ctx H`: typing contexts, lists of variables with their labels; `Ctx.get`.
* `Label.Uncompromised`: `▼ℓ` of the paper, the integrity of `ℓ` is at least as strong
  as its confidentiality; `Label.confOfInteg` and `Label.integOfConf` are the reflection
  operators that view one component as the other, and `▼ℓ` is the flow from a projection
  of `ℓ` to the reflection of the other projection.
* `Policy H`: the label of each host and the guard label, the label every `if` guard
  must flow to.
* `ExprFlows Γ e l`: every variable `e` reads has a label in `Γ` that flows to `l`.
* `WellTyped P pc Γ s`: the typing judgment at program-counter label `pc`.
* `checkB`: the Boolean type checker.
* `Ctx.Refines`: refinement of contexts (Definition C.3 of the technical report, arXiv
  2401.04131); `Stmt.downgradeVars`: the free variables a statement downgrades.
* `Stmt.NoDowngrade`, `EnvLowEq`, `StLowEq`, `publicOutputs`: statements without
  downgrades, and agreement of environments and run states on the data public under an
  attack.

## Main results

* `checkB_iff`: `checkB P pc Γ s = true ↔ WellTyped P pc Γ s`.
* `WellTyped.wellScoped`: a well-typed statement is well scoped in the variables of `Γ`.
* `WellTyped.guard_public_trusted`, `WellTyped.output_flows`, `WellTyped.input_flows`,
  `WellTyped.declassify_robust`, `WellTyped.endorse_transparent`: inversion of the rules,
  with their reading under a static attack.
* `ExprFlows.subsumption`, `WellTyped.subsumption`, `WellTyped.subsumption_of_noDowngrade`:
  parts (1) and (2) of Lemma C.4 (subsumption) of the technical report, for statements with
  the program counter lowered as well; a refinement keeps the labels of the downgraded
  variables, which are the source labels of the downgrades. Part (3) is `SyncJ.mono`.
* `ni_no_declassify`: termination-insensitive noninterference for well-typed programs
  without downgrades: input assignments that agree on the hosts whose label is public
  under an attack give, when both runs terminate, the same outputs to those hosts.
* `TypingExample.millionaires_wellTyped`, `TypingExample.guessing_wellTyped`: the two
  running examples type-check; `TypingExample.leakSecret_illTyped` and
  `TypingExample.opaqueEndorse_illTyped`: an output of Alice's secret to Bob and an
  endorsement of data Bob controls but cannot read do not.

## Correspondence with Fig. 9

The source statements have no host annotations, so the rules of Fig. 9 are read with the
host premises `𝕃(h) ⇒ ℓ` removed; `ℓ-Communicate`, `ℓ-Select`, `ℓ-Send` and `ℓ-Receive`
concern choreographies and have no source counterpart. An expression has label `l` when
every variable it reads flows to `l` (`ExprFlows`), which is the closure of `ℓ-Value`,
`ℓ-Variable` and `ℓ-Operator`.

* `WellTyped.skip`: `ℓ-Skip`.
* `WellTyped.letE`: `ℓ-Let` with the expression typed by `ℓ-Value`, `ℓ-Variable` and
  `ℓ-Operator`.
* `WellTyped.input`: `ℓ-Let` with `ℓ-Input` (`𝕃(h) ⊑ ℓ`).
* `WellTyped.output`: `ℓ-Let` with `ℓ-Output` (the output expression has label `𝕃(h)`).
* `WellTyped.declassify`: `ℓ-Let` with `ℓ-Declassify` (`ℓ_f← = ℓ_t←`, `▼ℓ_f`, `▼ℓ_t`).
* `WellTyped.endorse`: `ℓ-Let` with `ℓ-Endorse` (`ℓ_f→ = ℓ_t→`, `▼ℓ_f`, `▼ℓ_t`).
* `WellTyped.ite`: `ℓ-If`.

Departures from the paper:

* The downgrades of the source carry one label, that of the bound variable: the source
  label `ℓ_f` is the declared label of the downgraded variable and the target label `ℓ_t`
  is the label of the binding. The equations `ℓ_f← = ℓ_t←` and `ℓ_f→ = ℓ_t→` hold up to
  equivalence of principal formulas (`PForm.Equiv`).
* `ℓ-If` requires the guard to have label `0←` (public and trusted for every principal).
  Here the guard must flow to `P.guard`, a parameter of the policy; `P.guard = Label.bot`
  is the paper's rule (`WellTyped.guard_public_trusted_bot`). A weaker guard label, such
  as one readable and trusted by all hosts of the program, makes the branch an implicit
  flow, so the judgment carries a program-counter label `pc`: the branches are typed at
  `pc ⊔ ℓ_x`, every binding and output requires `pc` to flow to its label, and an input
  from `h` requires `pc` to flow to `𝕃(h)` (the host observes that it is asked). With
  `P.guard = Label.bot` and `pc = Label.bot` these premises hold for every label.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

/-! ## Principal formulas and labels -/

namespace PForm

variable {H : Type}

/-- Equivalence of principal formulas in the trust order. -/
def Equiv (p q : PForm H) : Prop := p.le q ∧ q.le p

variable [DecidableEq H]

/-- Decision procedure for `PForm.Equiv`. -/
def equivB (p q : PForm H) : Bool := p.leB q && q.leB p

/-- The Boolean check `equivB` decides equivalence of principal formulas. -/
theorem equivB_iff (p q : PForm H) : p.equivB q = true ↔ p.Equiv q := by
  simp [equivB, Equiv, leB_iff]

end PForm

namespace Label

variable {H : Type}

/-- `▼ℓ`: the label is uncompromised, its integrity at least as strong as its
confidentiality (whoever can forge it can read it). -/
def Uncompromised (l : Label H) : Prop := l.conf.le l.integ

/-- The reflection of the integrity component into confidentiality. -/
def confOfInteg (l : Label H) : Label H := ⟨l.integ, .bot⟩

/-- The reflection of the confidentiality component into integrity. -/
def integOfConf (l : Label H) : Label H := ⟨.bot, l.conf⟩

/-- `▼ℓ` is the flow from the confidentiality projection to the reflected integrity. -/
theorem uncompromised_iff_confOnly_flowsTo (l : Label H) :
    l.Uncompromised ↔ l.confOnly.flowsTo l.confOfInteg :=
  ⟨fun h => ⟨h, PForm.le_refl _⟩, fun h => h.1⟩

/-- `▼ℓ` is the flow from the integrity projection to the reflected confidentiality. -/
theorem uncompromised_iff_integOnly_flowsTo (l : Label H) :
    l.Uncompromised ↔ l.integOnly.flowsTo l.integOfConf :=
  ⟨fun h => ⟨PForm.le_refl _, h⟩, fun h => h.2⟩

/-- Under a static attack, data of an uncompromised label that the attack can forge is
data it can read. -/
theorem Uncompromised.isPublic_of_isUntrusted {l : Label H} (hl : l.Uncompromised)
    (A : Attack H) (hu : isUntrusted A l) : isPublic A l :=
  hl _ (PForm.compromised_mono (fun _ hm => A.malicious_sub hm) l.integ hu)

variable [DecidableEq H]

/-- Decision procedure for `Label.Uncompromised`. -/
def uncompromisedB (l : Label H) : Bool := l.conf.leB l.integ

/-- The Boolean check `uncompromisedB` decides whether a label is uncompromised. -/
theorem uncompromisedB_iff (l : Label H) : l.uncompromisedB = true ↔ l.Uncompromised :=
  PForm.leB_iff _ _

end Label

/-! ## Contexts and policies -/

/-- Typing contexts: variables with their labels, the most recent binding first. -/
abbrev Ctx (H : Type) : Type := List (Var × Label H)

/-- The label of variable `x` in the context, from its most recent binding. -/
def Ctx.get {H : Type} : Ctx H → Var → Option (Label H)
  | [], _ => none
  | (y, l) :: Γ, x => if x = y then some l else Ctx.get Γ x

/-- A variable for which a context returns a label is among the bound variables of the context. -/
theorem Ctx.mem_of_get_eq_some {H : Type} {Γ : Ctx H} {x : Var} {l : Label H}
    (h : Γ.get x = some l) : x ∈ Γ.map Prod.fst := by
  fun_induction Ctx.get <;> grind only [= List.map_cons, = List.mem_cons]

/-- A typing policy: the label `𝕃(h)` of each host and the label every `if` guard must
flow to. -/
structure Policy (H : Type) where
  hostLabel : H → Label H
  guard : Label H

variable {LL : LocalLang} {H : Type}

/-- Variable `y` has a label in `Γ` that flows to `l`. -/
def VarFlows (Γ : Ctx H) (l : Label H) (y : Var) : Prop :=
  ∃ ly, Γ.get y = some ly ∧ ly.flowsTo l

/-- Expression `e` has label `l` in `Γ`: every variable it reads flows to `l`. -/
def ExprFlows (Γ : Ctx H) (e : Expr LL) (l : Label H) : Prop := ∀ y ∈ e.vars, VarFlows Γ l y

/-! ## The typing judgment -/

/-- The information-flow typing judgment `WellTyped P pc Γ s` of a statement `s` in
context `Γ` at program-counter label `pc` under policy `P`. -/
inductive WellTyped (P : Policy H) : Label H → Ctx H → Stmt LL H (Label H) → Prop
  | skip (pc : Label H) (Γ : Ctx H) : WellTyped P pc Γ .skip
  | letE (pc : Label H) (Γ : Ctx H) (x : Var) (l : Label H) (e : Expr LL)
      (s : Stmt LL H (Label H)) :
      pc.flowsTo l → ExprFlows Γ e l → WellTyped P pc ((x, l) :: Γ) s →
      WellTyped P pc Γ (.letE x l e s)
  | input (pc : Label H) (Γ : Ctx H) (x : Var) (l : Label H) (h : H)
      (s : Stmt LL H (Label H)) :
      pc.flowsTo (P.hostLabel h) → (P.hostLabel h).flowsTo l → WellTyped P pc ((x, l) :: Γ) s →
      WellTyped P pc Γ (.input x l h s)
  | output (pc : Label H) (Γ : Ctx H) (e : Expr LL) (h : H) (s : Stmt LL H (Label H)) :
      pc.flowsTo (P.hostLabel h) → ExprFlows Γ e (P.hostLabel h) → WellTyped P pc Γ s →
      WellTyped P pc Γ (.output e h s)
  | declassify (pc : Label H) (Γ : Ctx H) (x : Var) (l : Label H) (y : Var) (ly : Label H)
      (s : Stmt LL H (Label H)) :
      Γ.get y = some ly → pc.flowsTo l → ly.integ.Equiv l.integ → ly.Uncompromised →
      l.Uncompromised → WellTyped P pc ((x, l) :: Γ) s →
      WellTyped P pc Γ (.declassify x l y s)
  | endorse (pc : Label H) (Γ : Ctx H) (x : Var) (l : Label H) (y : Var) (ly : Label H)
      (s : Stmt LL H (Label H)) :
      Γ.get y = some ly → pc.flowsTo l → ly.conf.Equiv l.conf → ly.Uncompromised →
      l.Uncompromised → WellTyped P pc ((x, l) :: Γ) s →
      WellTyped P pc Γ (.endorse x l y s)
  | ite (pc : Label H) (Γ : Ctx H) (x : Var) (lx : Label H) (s₁ s₂ s : Stmt LL H (Label H)) :
      Γ.get x = some lx → lx.flowsTo P.guard → WellTyped P (Label.join pc lx) Γ s₁ →
      WellTyped P (Label.join pc lx) Γ s₂ → WellTyped P pc Γ s →
      WellTyped P pc Γ (.ite x s₁ s₂ s)

/-- A well-typed statement is well scoped in the variables of its context. -/
theorem WellTyped.wellScoped {P : Policy H} {pc : Label H} {Γ : Ctx H}
    {s : Stmt LL H (Label H)} (h : WellTyped P pc Γ s) : s.WellScoped (Γ.map Prod.fst) := by
  have hexpr : ∀ {Γ : Ctx H} {e : Expr LL} {l : Label H}, ExprFlows Γ e l →
      ∀ y ∈ e.vars, y ∈ Γ.map Prod.fst := fun he y hy => by
    obtain ⟨_, hg, _⟩ := he y hy
    exact Ctx.mem_of_get_eq_some hg
  induction h with
  | skip => exact .skip _
  | letE _ _ _ _ _ _ _ he _ ih => exact .letE _ _ _ _ _ (hexpr he) ih
  | input _ _ _ _ _ _ _ _ _ ih => exact .input _ _ _ _ _ ih
  | output _ _ _ _ _ _ he _ ih => exact .output _ _ _ _ (hexpr he) ih
  | declassify _ _ _ _ _ _ _ hg _ _ _ _ _ ih =>
    exact .declassify _ _ _ _ _ (Ctx.mem_of_get_eq_some hg) ih
  | endorse _ _ _ _ _ _ _ hg _ _ _ _ _ ih =>
    exact .endorse _ _ _ _ _ (Ctx.mem_of_get_eq_some hg) ih
  | ite _ _ _ _ _ _ _ hg _ _ _ _ ih₁ ih₂ ih =>
    exact .ite _ _ _ _ _ (Ctx.mem_of_get_eq_some hg) ih₁ ih₂ ih

/-! ## Inversion -/

/-- The guard of a well-typed `if` flows to the guard label: under every static attack it
is public when the guard label is, and untrusted only when the guard label is. -/
theorem WellTyped.guard_public_trusted {P : Policy H} {pc : Label H} {Γ : Ctx H} {x : Var}
    {s₁ s₂ s : Stmt LL H (Label H)} (h : WellTyped P pc Γ (.ite x s₁ s₂ s)) :
    ∃ lx, Γ.get x = some lx ∧ lx.flowsTo P.guard ∧
      ∀ A : Attack H, (Label.isPublic A P.guard → Label.isPublic A lx) ∧
        (Label.isUntrusted A lx → Label.isUntrusted A P.guard) := by
  cases h with
  | ite _ _ _ lx _ _ _ hg hf _ _ _ =>
    exact ⟨lx, hg, hf, fun _ => ⟨Label.isPublic_of_flowsTo hf, Label.isUntrusted_of_flowsTo hf⟩⟩

/-- With the paper's guard label `0←`, the guard of a well-typed `if` is public and
trusted under every static attack. -/
theorem WellTyped.guard_public_trusted_bot {P : Policy H} (hP : P.guard = Label.bot)
    {pc : Label H} {Γ : Ctx H} {x : Var} {s₁ s₂ s : Stmt LL H (Label H)}
    (h : WellTyped P pc Γ (.ite x s₁ s₂ s)) :
    ∃ lx, Γ.get x = some lx ∧
      ∀ A : Attack H, Label.isPublic A lx ∧ ¬ Label.isUntrusted A lx := by
  obtain ⟨lx, hg, _, hA⟩ := h.guard_public_trusted
  refine ⟨lx, hg, fun A => ⟨(hA A).1 ?_, fun hu => ?_⟩⟩
  · rw [hP]
    trivial
  · have hg' := (hA A).2 hu
    rw [hP] at hg'
    exact hg'

/-- An output to host `h` has label `𝕃(h)`, and the program counter flows to `𝕃(h)`. -/
theorem WellTyped.output_flows {P : Policy H} {pc : Label H} {Γ : Ctx H} {e : Expr LL}
    {h : H} {s : Stmt LL H (Label H)} (hw : WellTyped P pc Γ (.output e h s)) :
    ExprFlows Γ e (P.hostLabel h) ∧ pc.flowsTo (P.hostLabel h) := by
  cases hw with
  | output _ _ _ _ _ hpc he _ => exact ⟨he, hpc⟩

/-- An input from host `h` is bound at a label that `𝕃(h)` flows to, and the program
counter flows to `𝕃(h)`. -/
theorem WellTyped.input_flows {P : Policy H} {pc : Label H} {Γ : Ctx H} {x : Var}
    {l : Label H} {h : H} {s : Stmt LL H (Label H)} (hw : WellTyped P pc Γ (.input x l h s)) :
    (P.hostLabel h).flowsTo l ∧ pc.flowsTo (P.hostLabel h) := by
  cases hw with
  | input _ _ _ _ _ _ hpc hh _ => exact ⟨hh, hpc⟩

/-- Robust declassification: the declassified variable and the result are uncompromised
with equivalent integrity, so under every static attack the result is untrusted exactly
when the source is, and the attack can influence a declassification only of data it
already reads. -/
theorem WellTyped.declassify_robust {P : Policy H} {pc : Label H} {Γ : Ctx H} {x : Var}
    {l : Label H} {y : Var} {s : Stmt LL H (Label H)}
    (hw : WellTyped P pc Γ (.declassify x l y s)) :
    ∃ ly, Γ.get y = some ly ∧ ly.Uncompromised ∧ l.Uncompromised ∧
      ly.integ.Equiv l.integ ∧ pc.flowsTo l ∧
      ∀ A : Attack H, (Label.isUntrusted A l ↔ Label.isUntrusted A ly) ∧
        (Label.isUntrusted A ly → Label.isPublic A ly) := by
  cases hw with
  | declassify _ _ _ _ _ ly _ hg hpc he hly hl _ =>
    exact ⟨ly, hg, hly, hl, he, hpc, fun A =>
      ⟨⟨fun hu => he.1 _ hu, fun hu => he.2 _ hu⟩, hly.isPublic_of_isUntrusted A⟩⟩

/-- Transparent endorsement: the endorsed variable and the result are uncompromised with
equivalent confidentiality, so under every static attack the result is public exactly
when the source is, and the attack can have forged endorsed data only if it reads it. -/
theorem WellTyped.endorse_transparent {P : Policy H} {pc : Label H} {Γ : Ctx H} {x : Var}
    {l : Label H} {y : Var} {s : Stmt LL H (Label H)}
    (hw : WellTyped P pc Γ (.endorse x l y s)) :
    ∃ ly, Γ.get y = some ly ∧ ly.Uncompromised ∧ l.Uncompromised ∧
      ly.conf.Equiv l.conf ∧ pc.flowsTo l ∧
      ∀ A : Attack H, (Label.isPublic A l ↔ Label.isPublic A ly) ∧
        (Label.isUntrusted A ly → Label.isPublic A ly) := by
  cases hw with
  | endorse _ _ _ _ _ ly _ hg hpc he hly hl _ =>
    exact ⟨ly, hg, hly, hl, he, hpc, fun A =>
      ⟨⟨fun hu => he.1 _ hu, fun hu => he.2 _ hu⟩, hly.isPublic_of_isUntrusted A⟩⟩

/-! ## Subsumption -/

/-- Refinement of contexts (Definition C.3 of the technical report): every variable bound
in `Γ` has in `Γ'` a label that flows to its label in `Γ`. -/
def Ctx.Refines (Γ' Γ : Ctx H) : Prop :=
  ∀ x l, Γ.get x = some l → ∃ l', Γ'.get x = some l' ∧ l'.flowsTo l

/-- Refinement of typing contexts is reflexive. -/
theorem Ctx.Refines.refl (Γ : Ctx H) : Γ.Refines Γ :=
  fun _ l h => ⟨l, h, Label.flowsTo_refl l⟩

/-- Binding the same variable with the same label on both sides preserves refinement of contexts. -/
theorem Ctx.Refines.cons {Γ Γ' : Ctx H} (h : Γ'.Refines Γ) (x : Var) (l : Label H) :
    Ctx.Refines ((x, l) :: Γ') ((x, l) :: Γ) := by
  intro y ly hy
  by_cases hyx : y = x
  · simp only [Ctx.get, hyx, ↓reduceIte, Option.some.injEq] at hy ⊢
    exact ⟨l, rfl, hy ▸ Label.flowsTo_refl l⟩
  · simp only [Ctx.get, hyx, ↓reduceIte] at hy ⊢
    exact h y ly hy

/-- Two contexts that agree on the variables of `vs` other than `x` agree on `vs` after
binding `x` in both. -/
theorem Ctx.get_cons_agree {Γ Γ' : Ctx H} {x : Var} (l : Label H) {vs : List Var}
    (h : ∀ y ∈ vs.filter (· != x), Γ'.get y = Γ.get y) :
    ∀ y ∈ vs, Ctx.get ((x, l) :: Γ') y = Ctx.get ((x, l) :: Γ) y := by
  intro y hy
  by_cases hyx : y = x
  · simp only [Ctx.get, hyx, ↓reduceIte]
  · simp only [Ctx.get, hyx, ↓reduceIte]
    exact h y (by simp [hy, hyx])

/-- The free variables a statement downgrades: the sources of its `declassify` and
`endorse` statements that are not bound before them. -/
def Stmt.downgradeVars {L : Type} : Stmt LL H L → List Var
  | .skip => []
  | .letE x _ _ s => s.downgradeVars.filter (· != x)
  | .input x _ _ s => s.downgradeVars.filter (· != x)
  | .output _ _ s => s.downgradeVars
  | .declassify x _ y s => y :: s.downgradeVars.filter (· != x)
  | .endorse x _ y s => y :: s.downgradeVars.filter (· != x)
  | .ite _ s₁ s₂ s => s₁.downgradeVars ++ s₂.downgradeVars ++ s.downgradeVars

/-- Subsumption for expressions (Lemma C.4 (1) of the technical report): an expression of
label `l` in `Γ` has every label `l'` above `l` in every refinement `Γ'` of `Γ`. -/
theorem ExprFlows.subsumption {Γ Γ' : Ctx H} {e : Expr LL} {l l' : Label H}
    (he : ExprFlows Γ e l)
    (hΓ : Γ'.Refines Γ) (hl : l.flowsTo l') : ExprFlows Γ' e l' := by
  intro y hy
  obtain ⟨ly, hg, hf⟩ := he y hy
  obtain ⟨ly', hg', hf'⟩ := hΓ y ly hg
  exact ⟨ly', hg', Label.flowsTo_trans hf' (Label.flowsTo_trans hf hl)⟩

/-- Subsumption for statements (Lemma C.4 (2) of the technical report, with the program
counter): a statement well typed at `pc` in `Γ` is well typed at every `pc'` below `pc` in
every refinement `Γ'` of `Γ` that keeps the labels of the variables the statement
downgrades. The source label of a downgrade is the declared label of the downgraded
variable, so the premises of `declassify` and `endorse` fix that label; on the other
variables `Γ'` may assign any label that flows to the one of `Γ`. -/
theorem WellTyped.subsumption {P : Policy H} {pc pc' : Label H} {Γ Γ' : Ctx H}
    {s : Stmt LL H (Label H)} (hs : WellTyped P pc Γ s) (hpc : pc'.flowsTo pc)
    (hΓ : Γ'.Refines Γ) (hd : ∀ y ∈ s.downgradeVars, Γ'.get y = Γ.get y) :
    WellTyped P pc' Γ' s := by
  induction hs generalizing pc' Γ' with
  | skip => exact .skip _ _
  | letE _ _ x l _ _ h₁ h₂ _ ih =>
    exact .letE _ _ _ _ _ _ (Label.flowsTo_trans hpc h₁)
      (h₂.subsumption hΓ (Label.flowsTo_refl _))
      (ih hpc (hΓ.cons x l) (Ctx.get_cons_agree l hd))
  | input _ _ x l _ _ h₁ h₂ _ ih =>
    exact .input _ _ _ _ _ _ (Label.flowsTo_trans hpc h₁) h₂
      (ih hpc (hΓ.cons x l) (Ctx.get_cons_agree l hd))
  | output _ _ _ _ _ h₁ h₂ _ ih =>
    exact .output _ _ _ _ _ (Label.flowsTo_trans hpc h₁)
      (h₂.subsumption hΓ (Label.flowsTo_refl _))
      (ih hpc hΓ hd)
  | declassify _ _ x l y _ _ hg h₁ h₂ h₃ h₄ _ ih =>
    have hy : Γ'.get y = _ := (hd y List.mem_cons_self).trans hg
    exact .declassify _ _ _ _ _ _ _ hy (Label.flowsTo_trans hpc h₁) h₂ h₃ h₄
      (ih hpc (hΓ.cons x l)
        (Ctx.get_cons_agree l fun z hz => hd z (List.mem_cons_of_mem _ hz)))
  | endorse _ _ x l y _ _ hg h₁ h₂ h₃ h₄ _ ih =>
    have hy : Γ'.get y = _ := (hd y List.mem_cons_self).trans hg
    exact .endorse _ _ _ _ _ _ _ hy (Label.flowsTo_trans hpc h₁) h₂ h₃ h₄
      (ih hpc (hΓ.cons x l)
        (Ctx.get_cons_agree l fun z hz => hd z (List.mem_cons_of_mem _ hz)))
  | ite pc _ x lx _ _ _ hg hf _ _ _ ih₁ ih₂ ih =>
    obtain ⟨lx', hg', hf'⟩ := hΓ x lx hg
    have hj : (Label.join pc' lx').flowsTo (Label.join pc lx) :=
      Label.join_flowsTo (Label.flowsTo_trans hpc (Label.flowsTo_join_left _ _))
        (Label.flowsTo_trans hf' (Label.flowsTo_join_right _ _))
    exact .ite _ _ _ _ _ _ _ hg' (Label.flowsTo_trans hf' hf)
      (ih₁ hj hΓ fun y hy => hd y (by simp [Stmt.downgradeVars, hy]))
      (ih₂ hj hΓ fun y hy => hd y (by simp [Stmt.downgradeVars, hy]))
      (ih hpc hΓ fun y hy => hd y (by simp [Stmt.downgradeVars, hy]))

/-! ## The checker -/

variable [DecidableEq H]

/-- Decision procedure for `VarFlows`. -/
def varFlowsB (Γ : Ctx H) (l : Label H) (y : Var) : Bool :=
  match Γ.get y with
  | none => false
  | some ly => ly.flowsToB l

/-- The Boolean check `varFlowsB` decides `VarFlows`. -/
theorem varFlowsB_iff (Γ : Ctx H) (l : Label H) (y : Var) :
    varFlowsB Γ l y = true ↔ VarFlows Γ l y := by
  unfold varFlowsB VarFlows
  cases Γ.get y <;> simp [Label.flowsToB_iff]

/-- Decision procedure for `ExprFlows`. -/
def exprFlowsB (Γ : Ctx H) (e : Expr LL) (l : Label H) : Bool := e.vars.all (varFlowsB Γ l)

/-- The Boolean check `exprFlowsB` decides `ExprFlows`. -/
theorem exprFlowsB_iff (Γ : Ctx H) (e : Expr LL) (l : Label H) :
    exprFlowsB Γ e l = true ↔ ExprFlows Γ e l := by
  simp [exprFlowsB, ExprFlows, varFlowsB_iff]

/-- The type checker. -/
def checkB (P : Policy H) : Label H → Ctx H → Stmt LL H (Label H) → Bool
  | _, _, .skip => true
  | pc, Γ, .letE x l e s =>
      pc.flowsToB l && exprFlowsB Γ e l && checkB P pc ((x, l) :: Γ) s
  | pc, Γ, .input x l h s =>
      pc.flowsToB (P.hostLabel h) && (P.hostLabel h).flowsToB l &&
        checkB P pc ((x, l) :: Γ) s
  | pc, Γ, .output e h s =>
      pc.flowsToB (P.hostLabel h) && exprFlowsB Γ e (P.hostLabel h) && checkB P pc Γ s
  | pc, Γ, .declassify x l y s =>
      match Γ.get y with
      | none => false
      | some ly =>
          pc.flowsToB l && ly.integ.equivB l.integ && ly.uncompromisedB &&
            l.uncompromisedB && checkB P pc ((x, l) :: Γ) s
  | pc, Γ, .endorse x l y s =>
      match Γ.get y with
      | none => false
      | some ly =>
          pc.flowsToB l && ly.conf.equivB l.conf && ly.uncompromisedB &&
            l.uncompromisedB && checkB P pc ((x, l) :: Γ) s
  | pc, Γ, .ite x s₁ s₂ s =>
      match Γ.get x with
      | none => false
      | some lx =>
          lx.flowsToB P.guard && checkB P (Label.join pc lx) Γ s₁ &&
            checkB P (Label.join pc lx) Γ s₂ && checkB P pc Γ s

/-- The checker decides the typing judgment. -/
theorem checkB_iff (P : Policy H) (pc : Label H) (Γ : Ctx H) (s : Stmt LL H (Label H)) :
    checkB P pc Γ s = true ↔ WellTyped P pc Γ s := by
  induction s generalizing pc Γ with
  | skip => exact ⟨fun _ => .skip _ _, fun _ => rfl⟩
  | letE x l e s ih =>
    simp only [checkB, Bool.and_eq_true, Label.flowsToB_iff, exprFlowsB_iff, ih]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => .letE _ _ _ _ _ _ h₁ h₂ h₃,
      fun h => by cases h; exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩⟩
  | input x l h s ih =>
    simp only [checkB, Bool.and_eq_true, Label.flowsToB_iff, ih]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => .input _ _ _ _ _ _ h₁ h₂ h₃,
      fun h => by cases h; exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩⟩
  | output e h s ih =>
    simp only [checkB, Bool.and_eq_true, Label.flowsToB_iff, exprFlowsB_iff, ih]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => .output _ _ _ _ _ h₁ h₂ h₃,
      fun h => by cases h; exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩⟩
  | declassify x l y s ih =>
    cases hy : Γ.get y with
    | none =>
      simp only [checkB, hy, Bool.false_eq_true, false_iff]
      intro h
      cases h
      simp_all
    | some ly =>
      simp only [checkB, hy, Bool.and_eq_true, Label.flowsToB_iff, PForm.equivB_iff,
        Label.uncompromisedB_iff, ih]
      constructor
      · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
        exact .declassify _ _ _ _ _ _ _ hy h₁ h₂ h₃ h₄ h₅
      · intro h
        cases h with
        | declassify _ _ _ _ _ ly' _ hg h₁ h₂ h₃ h₄ h₅ =>
          rw [hy] at hg
          cases hg
          exact ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
  | endorse x l y s ih =>
    cases hy : Γ.get y with
    | none =>
      simp only [checkB, hy, Bool.false_eq_true, false_iff]
      intro h
      cases h
      simp_all
    | some ly =>
      simp only [checkB, hy, Bool.and_eq_true, Label.flowsToB_iff, PForm.equivB_iff,
        Label.uncompromisedB_iff, ih]
      constructor
      · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
        exact .endorse _ _ _ _ _ _ _ hy h₁ h₂ h₃ h₄ h₅
      · intro h
        cases h with
        | endorse _ _ _ _ _ ly' _ hg h₁ h₂ h₃ h₄ h₅ =>
          rw [hy] at hg
          cases hg
          exact ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
  | ite x s₁ s₂ s ih₁ ih₂ ih =>
    cases hx : Γ.get x with
    | none =>
      simp only [checkB, hx, Bool.false_eq_true, false_iff]
      intro h
      cases h
      simp_all
    | some lx =>
      simp only [checkB, hx, Bool.and_eq_true, Label.flowsToB_iff, ih₁, ih₂, ih]
      constructor
      · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
        exact .ite _ _ _ _ _ _ _ hx h₁ h₂ h₃ h₄
      · intro h
        cases h with
        | ite _ _ _ lx' _ _ _ hg h₁ h₂ h₃ h₄ =>
          rw [hx] at hg
          cases hg
          exact ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩

instance (P : Policy H) (pc : Label H) (Γ : Ctx H) (s : Stmt LL H (Label H)) :
    Decidable (WellTyped P pc Γ s) :=
  decidable_of_iff _ (checkB_iff P pc Γ s)

/-! ## Noninterference without downgrades -/

/-- The statement contains no `declassify` and no `endorse`. -/
def Stmt.NoDowngrade {L : Type} : Stmt LL H L → Prop
  | .skip => True
  | .letE _ _ _ s => s.NoDowngrade
  | .input _ _ _ s => s.NoDowngrade
  | .output _ _ s => s.NoDowngrade
  | .declassify .. => False
  | .endorse .. => False
  | .ite _ s₁ s₂ s => s₁.NoDowngrade ∧ s₂.NoDowngrade ∧ s.NoDowngrade

omit [DecidableEq H] in
/-- A statement without downgrades has no downgraded variables. -/
theorem Stmt.downgradeVars_eq_nil {L : Type} {s : Stmt LL H L} (h : s.NoDowngrade) :
    s.downgradeVars = [] := by
  induction s <;> simp_all [Stmt.NoDowngrade, Stmt.downgradeVars]

omit [DecidableEq H] in
/-- Subsumption for statements without downgrades (Lemma C.4 (2) of the technical report,
with the program counter): such a statement, well typed at `pc` in `Γ`, is well typed at
every `pc'` below `pc` in every refinement of `Γ`. -/
theorem WellTyped.subsumption_of_noDowngrade {P : Policy H} {pc pc' : Label H}
    {Γ Γ' : Ctx H} {s : Stmt LL H (Label H)} (hs : WellTyped P pc Γ s) (hn : s.NoDowngrade)
    (hpc : pc'.flowsTo pc) (hΓ : Γ'.Refines Γ) : WellTyped P pc' Γ' s :=
  hs.subsumption hpc hΓ (by simp [Stmt.downgradeVars_eq_nil hn])

/-- Two environments agree on the variables whose label in `Γ` is public under `A`. -/
def EnvLowEq (A : Attack H) (Γ : Ctx H) (ρ₁ ρ₂ : Env LL) : Prop :=
  ∀ y l, Γ.get y = some l → Label.isPublic A l → ρ₁ y = ρ₂ y

/-- The outputs to hosts whose label is public under `A`. -/
def publicOutputs (P : Policy H) (A : Attack H) (os : List (H × LL.Val)) :
    List (H × LL.Val) :=
  os.filter fun o => Label.isPublicB A (P.hostLabel o.1)

/-- Two run states agree on the input queues of hosts whose label is public under `A` and
on the outputs to those hosts. -/
def StLowEq (P : Policy H) (A : Attack H) (σ₁ σ₂ : HState LL H) : Prop :=
  (∀ h, Label.isPublic A (P.hostLabel h) → σ₁.1 h = σ₂.1 h) ∧
    publicOutputs P A σ₁.2 = publicOutputs P A σ₂.2

section NI

variable {P : Policy H} {A : Attack H}

/-- Low equivalence of run states is reflexive. -/
theorem StLowEq.refl (σ : HState LL H) : StLowEq P A σ σ := ⟨fun _ _ => rfl, rfl⟩

/-- Low equivalence of run states is symmetric. -/
theorem StLowEq.symm {σ₁ σ₂ : HState LL H} (h : StLowEq P A σ₁ σ₂) : StLowEq P A σ₂ σ₁ :=
  ⟨fun k hk => (h.1 k hk).symm, h.2.symm⟩

/-- Low equivalence of run states is transitive. -/
theorem StLowEq.trans {σ₁ σ₂ σ₃ : HState LL H} (h₁₂ : StLowEq P A σ₁ σ₂)
    (h₂₃ : StLowEq P A σ₂ σ₃) : StLowEq P A σ₁ σ₃ :=
  ⟨fun k hk => (h₁₂.1 k hk).trans (h₂₃.1 k hk), h₁₂.2.trans h₂₃.2⟩

omit [DecidableEq H] in
/-- Setting a variable to values that agree when its label is public preserves low equivalence of
environments. -/
theorem EnvLowEq.set {Γ : Ctx H} {ρ₁ ρ₂ : Env LL} (hρ : EnvLowEq A Γ ρ₁ ρ₂) (x : Var)
    (l : Label H) {v₁ v₂ : LL.Val} (hv : Label.isPublic A l → v₁ = v₂) :
    EnvLowEq A ((x, l) :: Γ) (Env.set ρ₁ x v₁) (Env.set ρ₂ x v₂) := by
  intro y ly hy hp
  by_cases hyx : y = x
  · subst hyx
    simp only [Ctx.get, ite_true, Option.some.injEq] at hy
    subst hy
    simp [Env.set, hv hp]
  · simp only [Ctx.get, ite_eq_right hyx] at hy
    simp [Env.set, hyx, hρ y ly hy hp]

omit [DecidableEq H] in
/-- An expression that flows to a public label evaluates equally in low-equivalent environments. -/
theorem ExprFlows.eval_eq {Γ : Ctx H} {ρ₁ ρ₂ : Env LL} {e : Expr LL} {l : Label H}
    (hρ : EnvLowEq A Γ ρ₁ ρ₂) (he : ExprFlows Γ e l) (hp : Label.isPublic A l) :
    e.eval ρ₁ = e.eval ρ₂ := by
  apply Expr.eval_congr
  intro y hy
  obtain ⟨ly, hg, hf⟩ := he y hy
  exact hρ y ly hg (Label.isPublic_of_flowsTo hf hp)

/-- Taking the next input of a host from low-equivalent states gives low-equivalent states, and
equal values when the label of the host is public. -/
theorem StLowEq.pop {σ₁ σ₂ : HState LL H} (hσ : StLowEq P A σ₁ σ₂) {h : H}
    {p₁ p₂ : LL.Val × HState LL H} (h₁ : σ₁.pop h = some p₁) (h₂ : σ₂.pop h = some p₂) :
    StLowEq P A p₁.2 p₂.2 ∧ (Label.isPublic A (P.hostLabel h) → p₁.1 = p₂.1) := by
  obtain ⟨q₁, os₁⟩ := σ₁
  obtain ⟨q₂, os₂⟩ := σ₂
  simp only [HState.pop] at h₁ h₂
  split at h₁
  · cases h₁
  rename_i v₁ vs₁ hq₁
  split at h₂
  · cases h₂
  rename_i v₂ vs₂ hq₂
  cases h₁
  cases h₂
  refine ⟨⟨fun k hk => ?_, hσ.2⟩, fun hh => ?_⟩
  · by_cases hkh : k = h
    · subst hkh
      have := hσ.1 k hk
      simp only at this
      rw [hq₁, hq₂] at this
      simp_all
    · simpa [Function.update_of_ne hkh] using hσ.1 k hk
  · have := hσ.1 h hh
    simp only at this
    rw [hq₁, hq₂] at this
    simp_all

/-- Taking an input from a host whose label is not public leaves a state low equivalent to the
original. -/
theorem StLowEq.pop_self {σ : HState LL H} {h : H} (hh : ¬ Label.isPublic A (P.hostLabel h))
    {p : LL.Val × HState LL H} (hp : σ.pop h = some p) : StLowEq P A σ p.2 := by
  obtain ⟨q, os⟩ := σ
  simp only [HState.pop] at hp
  split at hp
  · cases hp
  cases hp
  refine ⟨fun k hk => ?_, rfl⟩
  have hkh : k ≠ h := fun e => hh (e ▸ hk)
  simp [Function.update_of_ne hkh]

/-- Recording outputs that agree when the label of the host is public preserves low equivalence. -/
theorem StLowEq.emit {σ₁ σ₂ : HState LL H} (hσ : StLowEq P A σ₁ σ₂) (h : H)
    {v₁ v₂ : LL.Val} (hv : Label.isPublic A (P.hostLabel h) → v₁ = v₂) :
    StLowEq P A (σ₁.emit h v₁) (σ₂.emit h v₂) := by
  refine ⟨hσ.1, ?_⟩
  simp only [HState.emit, publicOutputs, List.filter_append, List.filter_cons, List.filter_nil]
  rw [← publicOutputs, ← publicOutputs, hσ.2]
  by_cases hh : Label.isPublic A (P.hostLabel h)
  · simp [hv hh]
  · have : Label.isPublicB A (P.hostLabel h) = false := by
      exact Bool.eq_false_iff.2 fun h' => hh ((Label.isPublicB_iff _ _).1 h')
    simp [this]

/-- Recording an output to a host whose label is not public leaves a state low equivalent to the
original. -/
theorem StLowEq.emit_self {σ : HState LL H} {h : H}
    (hh : ¬ Label.isPublic A (P.hostLabel h)) (v : LL.Val) :
    StLowEq P A σ (σ.emit h v) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  have : Label.isPublicB A (P.hostLabel h) = false := by
    exact Bool.eq_false_iff.2 fun h' => hh ((Label.isPublicB_iff _ _).1 h')
  simp [HState.emit, publicOutputs, List.filter_append, this]

/-- A well-typed statement at a program counter that is not public under `A` leaves the
public part of the run state unchanged. -/
theorem WellTyped.eval_lowEq_of_not_public {pc : Label H} {Γ : Ctx H}
    {s : Stmt LL H (Label H)} (hw : WellTyped P pc Γ s) (hpc : ¬ Label.isPublic A pc)
    {ρ : Env LL} {σ τ : HState LL H} (he : s.eval ρ σ = some τ) : StLowEq P A σ τ := by
  induction hw generalizing ρ σ τ with
  | skip =>
    simp only [Stmt.eval, Option.some.injEq] at he
    subst he
    exact .refl _
  | letE _ _ _ _ _ _ _ _ _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at he
    obtain ⟨_, _, he⟩ := he
    exact ih hpc he
  | input _ _ _ _ _ _ hph _ _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at he
    obtain ⟨_, hp, he⟩ := he
    exact (StLowEq.pop_self (fun h' => hpc (Label.isPublic_of_flowsTo hph h')) hp).trans
      (ih hpc he)
  | output _ _ _ _ _ hph _ _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at he
    obtain ⟨v, _, he⟩ := he
    exact (StLowEq.emit_self (fun h' => hpc (Label.isPublic_of_flowsTo hph h')) v).trans
      (ih hpc he)
  | declassify _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at he
    obtain ⟨_, _, he⟩ := he
    exact ih hpc he
  | endorse _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at he
    obtain ⟨_, _, he⟩ := he
    exact ih hpc he
  | ite pc _ _ lx _ _ _ _ _ _ _ _ ih₁ ih₂ ih =>
    have hpc' : ¬ Label.isPublic A (Label.join pc lx) :=
      fun h' => hpc ((Label.isPublic_join A pc lx).1 h').1
    simp only [Stmt.eval, Option.bind_eq_some_iff] at he
    obtain ⟨b, _, σ', hb, he⟩ := he
    have h1 : StLowEq P A σ σ' := by
      cases b
      · simp only [Bool.false_eq_true, ite_false] at hb
        exact ih₂ hpc' hb
      · simp only [ite_true] at hb
        exact ih₁ hpc' hb
    exact h1.trans (ih hpc he)

/-- Two terminating runs of a well-typed statement without downgrades from environments
and states that agree on public data end in states that agree on public data. -/
theorem WellTyped.eval_lowEq {pc : Label H} {Γ : Ctx H} {s : Stmt LL H (Label H)}
    (hw : WellTyped P pc Γ s) (hnd : s.NoDowngrade) {ρ₁ ρ₂ : Env LL}
    {σ₁ σ₂ τ₁ τ₂ : HState LL H} (hρ : EnvLowEq A Γ ρ₁ ρ₂) (hσ : StLowEq P A σ₁ σ₂)
    (h₁ : s.eval ρ₁ σ₁ = some τ₁) (h₂ : s.eval ρ₂ σ₂ = some τ₂) : StLowEq P A τ₁ τ₂ := by
  induction hw generalizing ρ₁ ρ₂ σ₁ σ₂ τ₁ τ₂ with
  | skip =>
    simp only [Stmt.eval, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact hσ
  | letE _ _ x l _ _ _ he _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨v₁, hv₁, h₁⟩ := h₁
    obtain ⟨v₂, hv₂, h₂⟩ := h₂
    refine ih hnd (hρ.set x l fun hp => ?_) hσ h₁ h₂
    have := ExprFlows.eval_eq hρ he hp
    rw [hv₁, hv₂] at this
    exact Option.some.inj this
  | input _ _ x l _ _ _ hhl _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨p₁, hp₁, h₁⟩ := h₁
    obtain ⟨p₂, hp₂, h₂⟩ := h₂
    have hpop := hσ.pop hp₁ hp₂
    exact ih hnd (hρ.set x l fun hp => hpop.2 (Label.isPublic_of_flowsTo hhl hp)) hpop.1 h₁ h₂
  | output _ _ _ h _ _ he _ ih =>
    simp only [Stmt.eval, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨v₁, hv₁, h₁⟩ := h₁
    obtain ⟨v₂, hv₂, h₂⟩ := h₂
    refine ih hnd hρ (hσ.emit h fun hp => ?_) h₁ h₂
    have := ExprFlows.eval_eq hρ he hp
    rw [hv₁, hv₂] at this
    exact Option.some.inj this
  | declassify => exact hnd.elim
  | endorse => exact hnd.elim
  | ite pc _ x lx _ _ _ hg _ hw₁ hw₂ _ ih₁ ih₂ ih =>
    obtain ⟨hnd₁, hnd₂, hnd⟩ := hnd
    simp only [Stmt.eval, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨b₁, ⟨a₁, ha₁, hb₁⟩, σ₁', hσ₁', h₁⟩ := h₁
    obtain ⟨b₂, ⟨a₂, ha₂, hb₂⟩, σ₂', hσ₂', h₂⟩ := h₂
    have hmid : StLowEq P A σ₁' σ₂' := by
      by_cases hp : Label.isPublic A lx
      · have hx := hρ x lx hg hp
        rw [ha₁, ha₂, Option.some.injEq] at hx
        subst hx
        rw [hb₁, Option.some.injEq] at hb₂
        subst hb₂
        cases b₁
        · simp only [Bool.false_eq_true, ite_false] at hσ₁' hσ₂'
          exact ih₂ hnd₂ hρ hσ hσ₁' hσ₂'
        · simp only [ite_true] at hσ₁' hσ₂'
          exact ih₁ hnd₁ hρ hσ hσ₁' hσ₂'
      · have hpc' : ¬ Label.isPublic A (Label.join pc lx) :=
          fun h' => hp ((Label.isPublic_join A pc lx).1 h').2
        have e₁ : StLowEq P A σ₁ σ₁' := by
          cases b₁
          · simp only [Bool.false_eq_true, ite_false] at hσ₁'
            exact hw₂.eval_lowEq_of_not_public hpc' hσ₁'
          · simp only [ite_true] at hσ₁'
            exact hw₁.eval_lowEq_of_not_public hpc' hσ₁'
        have e₂ : StLowEq P A σ₂ σ₂' := by
          cases b₂
          · simp only [Bool.false_eq_true, ite_false] at hσ₂'
            exact hw₂.eval_lowEq_of_not_public hpc' hσ₂'
          · simp only [ite_true] at hσ₂'
            exact hw₁.eval_lowEq_of_not_public hpc' hσ₂'
        exact (e₁.symm.trans hσ).trans e₂
    exact ih hnd hρ hmid h₁ h₂

/-- Termination-insensitive noninterference for programs without downgrades: two input
assignments that agree on the inputs of hosts whose label is public under `A` give, when
both runs terminate, the same outputs to those hosts. -/
theorem ni_no_declassify {pc : Label H} {s : Stmt LL H (Label H)}
    (hw : WellTyped P pc [] s) (hnd : s.NoDowngrade) {in₁ in₂ : H → List LL.Val}
    (hin : ∀ h, Label.isPublic A (P.hostLabel h) → in₁ h = in₂ h)
    {o₁ o₂ : List (H × LL.Val)} (h₁ : s.run in₁ = some o₁) (h₂ : s.run in₂ = some o₂) :
    publicOutputs P A o₁ = publicOutputs P A o₂ := by
  simp only [Stmt.run, Option.map_eq_some_iff] at h₁ h₂
  obtain ⟨τ₁, he₁, rfl⟩ := h₁
  obtain ⟨τ₂, he₂, rfl⟩ := h₂
  have hσ : StLowEq P A (in₁, []) (in₂, []) := ⟨hin, rfl⟩
  exact (hw.eval_lowEq hnd (fun _ _ hy _ => by simp [Ctx.get] at hy) hσ he₁ he₂).2

end NI

/-! ## The running examples -/

namespace TypingExample

open Host PForm

/-- Operators of the examples' local language. -/
inductive GameOp where
  | lt
  | eq

/-- The examples' local language on `ℕ`: `lt` and `eq` return `1` or `0`, and a guard is
true when nonzero. -/
def gameLang : LocalLang where
  Val := ℕ
  Op := GameOp
  eval
    | .lt, [a, b] => some (if a < b then 1 else 0)
    | .eq, [a, b] => some (if a = b then 1 else 0)
    | _, _ => none
  toBool n := some (n != 0)

/-- `{B}`: Bob's secret, trusted by Bob. -/
def labB : Label Host := ⟨atom bob, atom bob⟩

/-- `{A ∧ B←}`: Alice's secret, trusted by both. -/
def labATrusted : Label Host := ⟨atom alice, .and (atom alice) (atom bob)⟩

/-- `{B ∧ A←}`: Bob's secret, trusted by both. -/
def labBTrusted : Label Host := ⟨atom bob, .and (atom alice) (atom bob)⟩

/-- Readable by Alice and by Bob, trusted by both. -/
def labPub : Label Host := ⟨.or (atom alice) (atom bob), .and (atom alice) (atom bob)⟩

/-- Secret to Alice and Bob together, trusted by Bob only. -/
def labHidden : Label Host := ⟨.and (atom alice) (atom bob), atom bob⟩

/-- The policy of the millionaires' problem: both hosts trusted by both. -/
def millionairesPolicy : Policy Host where
  hostLabel
    | alice => labATrusted
    | bob => labBTrusted
    | chuck => Label.ofHost chuck
  guard := labPub

/-- The policy of the guessing game: Alice trusted by both, Bob by himself. -/
def guessingPolicy : Policy Host where
  hostLabel
    | alice => labATrusted
    | bob => labB
    | chuck => Label.ofHost chuck
  guard := labPub

/-- Yao's millionaires' problem: the comparison is computed at `MPC(Alice, Bob)` and
declassified to both hosts. -/
def millionaires : Stmt gameLang Host (Label Host) :=
  .input 0 labATrusted alice <|
  .input 1 labBTrusted bob <|
  .letE 2 (Label.mpc alice bob) (.op GameOp.lt [.var 0, .var 1]) <|
  .declassify 3 labPub 2 <|
  .output (.var 3) alice <|
  .output (.var 3) bob .skip

/-- The millionaires' problem with Alice's input output to Bob. -/
def leakSecret : Stmt gameLang Host (Label Host) :=
  .input 0 labATrusted alice <|
  .input 1 labBTrusted bob <|
  .output (.var 0) bob .skip

/-- The guessing game: Bob's guess is endorsed, compared with Alice's secret, and the
result declassified; after a miss Bob learns whether the guess is below the secret. -/
def guessing : Stmt gameLang Host (Label Host) :=
  .input 0 labATrusted alice <|
  .input 1 labB bob <|
  .endorse 2 labBTrusted 1 <|
  .letE 3 (Label.mpc alice bob) (.op GameOp.eq [.var 0, .var 2]) <|
  .declassify 4 labPub 3 <|
  .output (.var 4) alice <|
  .ite 4 (.output (.var 4) bob .skip)
    (.output (.var 4) bob <|
      .letE 5 (Label.mpc alice bob) (.op GameOp.lt [.var 2, .var 0]) <|
      .declassify 6 labPub 5 <|
      .output (.var 6) bob .skip)
    .skip

/-- The guessing game with Bob's guess first moved to a label secret to both and
trusted by Bob, then endorsed: Bob controls data he cannot read. -/
def opaqueEndorse : Stmt gameLang Host (Label Host) :=
  .input 0 labATrusted alice <|
  .input 1 labB bob <|
  .letE 7 labHidden (.var 1) <|
  .endorse 2 (Label.mpc alice bob) 7 <|
  .letE 3 (Label.mpc alice bob) (.op GameOp.eq [.var 0, .var 2]) <|
  .declassify 4 labPub 3 <|
  .output (.var 4) alice .skip

/-- The millionaires' program is well typed under its policy. -/
theorem millionaires_wellTyped : WellTyped millionairesPolicy Label.bot [] millionaires := by
  decide

/-- The guessing-game program is well typed under its policy. -/
theorem guessing_wellTyped : WellTyped guessingPolicy Label.bot [] guessing := by
  decide

/-- The program that outputs Alice's input to Bob is not well typed. -/
theorem leakSecret_illTyped : ¬ WellTyped millionairesPolicy Label.bot [] leakSecret := by
  decide

/-- The program that endorses a value Bob controls but cannot read is not well typed. -/
theorem opaqueEndorse_illTyped : ¬ WellTyped guessingPolicy Label.bot [] opaqueEndorse := by
  decide

end TypingExample

end CatCrypt.SecureSynthesis

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCConstruction
public import CatCryptCore.Crypto.UCCompiledCT

/-!
# Constructions of compiled systems

A compiled transition transports a construction of an ideal system from the source system to
the code system. Without leakage the simulator and the demand are those of the source. With a
leakage `ℓ` as extra output the simulator is augmented by `ℓ`, and the demand is that of the
source at the environment reduced through the augmentation. The transports of the realizations
are `RealizesSim.ofCompiled` and `RealizesSim.ofCompiledL`.

The clauses `compiled by` and `leaking` of the command `construction` define the construction of
a compiled system from a source construction.

## Main definitions

* `Construction.ofCompiled`: the construction from the code system of a compiled transition.
* `Construction.ofCompiledL`: the same for a compiled transition with leakage.
* `construction … compiled by … from …`: the command forms.

## Main results

* `Construction.ofCompiled_demand`: the demand is that of the source construction.
* `Construction.ofCompiledL_bound`: the bound is the source bound at the reduced environment.
* `Construction.square_ofCompiled`, `Construction.square_ofCompiledL`: the squares of closed
  systems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCConstruction

open CatCrypt.Core CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCDialecticaRealizes
open CatCrypt.Crypto.UCConcrete (Env)

universe u w

namespace Construction

variable {ι : Type w} {A : ι → Assumption.{u}} {τ υ E O C L EG OG : Type}
  {V : PubView E O} {W : PubView EG OG} {I : Sys υ EG OG} {init : τ}
  {coins : τ → E → SPComp C} {δ : τ → E → C → τ × O} {Inv : τ → Prop}

/-! ## Compiled transitions -/

section Compiled

variable {code : τ → E → C → Option (τ × O)}

/-- **The construction of a compiled system.** If `code` is a compiled step of `δ` under `Inv`
and `Inv init` holds, a construction of `I` from the source system is a construction of `I`
from the code system, with the same simulator and the same demand. -/
noncomputable def ofCompiled (h : CompiledStep δ code Inv) (h0 : Inv init)
    (K : Construction A (Sys.ofCore init coins δ) I V W) :
    Construction A (Sys.ofCode init coins code) I V W where
  sim := K.sim
  demand := K.demand
  sound := RealizesSim.ofCompiled h h0 K.sound

variable (h : CompiledStep δ code Inv) (h0 : Inv init)
  (K : Construction A (Sys.ofCore init coins δ) I V W)

/-- The simulator of a compiled system is that of the source construction. -/
@[simp, grind =]
theorem ofCompiled_sim : (ofCompiled h h0 K).sim = K.sim := rfl

/-- The demand of a compiled system is that of the source construction. -/
@[simp, grind =]
theorem ofCompiled_demand : (ofCompiled h h0 K).demand = K.demand := rfl

include h h0 in
/-- **The square of a compiled system**: the statement of `Square.ofCompiled` at the bound of
the demand of the source construction. -/
theorem square_ofCompiled {VU : PubView Unit Unit} :
    Square (Open.closed (Sys.ofCode init coins code)) (Open.closed I)
      (Simulator.id Unit Unit VU) K.sim (fun _ => True) (fun _ => K.demand.bound) :=
  (ofCompiled h h0 K).square

end Compiled

/-! ## Compiled transitions with leakage -/

section Leakage

variable {ℓ : E → O → L} {code : τ → E → C → Option (τ × (O × L))}

/-- **The construction of a compiled system with leakage.** If `code` is a compiled step of `δ`
augmented by the leakage `ℓ` and `ℓ` respects the outer view, a construction of `I` from the
source system gives one from the code system. The simulator is augmented by `ℓ`, and the demand
is that of the source at the environment reduced through the augmentation, which remembers the
pending event from the initial event `e₀`. -/
noncomputable def ofCompiledL (e₀ : E) (hℓ : RespectsView V ℓ)
    (h : CompiledStep (augmentCore δ ℓ) code Inv) (h0 : Inv init)
    (K : Construction A (Sys.ofCore init coins δ) I V W) :
    Construction A (Sys.ofCode init coins code) I (V.augmentOut L) W where
  sim := K.sim.augmentOut ℓ hℓ
  demand := fun c => K.demand ⟨c.1 × E, (Open.augmentOut e₀ ℓ).reduceEnv c.2⟩
  sound := RealizesSim.ofCompiledL e₀ hℓ h h0 K.sound

variable (e₀ : E) (hℓ : RespectsView V ℓ) (h : CompiledStep (augmentCore δ ℓ) code Inv)
  (h0 : Inv init) (K : Construction A (Sys.ofCore init coins δ) I V W)

/-- The simulator of a compiled system with leakage is the augmented source simulator. -/
@[simp, grind =]
theorem ofCompiledL_sim : (ofCompiledL e₀ hℓ h h0 K).sim = K.sim.augmentOut ℓ hℓ := rfl

/-- The bound of a compiled system with leakage is the bound of the source construction at the
environment reduced through the augmentation. -/
@[simp, grind =]
theorem ofCompiledL_bound (ζ : Type) (Z : Env (Strat ζ E (O × L)) ζ) :
    (ofCompiledL e₀ hℓ h h0 K).demand.bound ζ Z =
      K.demand.bound (ζ × E) ((Open.augmentOut e₀ ℓ).reduceEnv Z) := rfl

include h h0 in
/-- **The square of a compiled system with leakage**: the statement of `Square.ofCompiledL` at
the bound of the demand of the source construction. -/
theorem square_ofCompiledL {VU : PubView Unit Unit} :
    Square (Open.closed (Sys.ofCode init coins code)) (Open.closed I)
      (Simulator.id Unit Unit VU) (K.sim.augmentOut ℓ hℓ) (fun _ => True)
      (fun _ ζ Z => K.demand.bound (ζ × E) ((Open.augmentOut e₀ ℓ).reduceEnv Z)) :=
  (ofCompiledL e₀ hℓ h h0 K).square

end Leakage

end Construction

/-! ## The clauses `compiled by` and `leaking` -/

/-- `construction name binders : R realizes I compiled by h from K := h0` defines the
construction `name` of `I` from the compiled system `R`: `K` is the construction from the source
system, `h` the `CompiledStep` and `h0` the invariant at the initial state. The simulator and
the demand are those of `K`. With `leaking ℓ respecting hℓ at e₀` after `h`, the outputs of `R`
carry the leakage `ℓ`, `hℓ` proves that `ℓ` respects the outer view of `K`, and `e₀` is the
event from which the demand of `K` is reduced. -/
scoped syntax (docComment)? "construction " ident bracketedBinder* " : " term " realizes " term
  " compiled" " by " term (" leaking " term " respecting " term " at " term)?
  " from " term " := " term : command

scoped macro_rules
  | `($[$doc]? construction $n:ident $bs:bracketedBinder* : $R realizes $I
      compiled by $h from $K := $h0) =>
    `($[$doc:docComment]? noncomputable def $n:ident $bs:bracketedBinder* :=
        (Construction.ofCompiled $h $h0 $K : Construction _ $R $I _ _))
  | `($[$doc]? construction $n:ident $bs:bracketedBinder* : $R realizes $I
      compiled by $h leaking $l respecting $hl at $e from $K := $h0) =>
    `($[$doc:docComment]? noncomputable def $n:ident $bs:bracketedBinder* :=
        (Construction.ofCompiledL (ℓ := $l) $e $hl $h $h0 $K : Construction _ $R $I _ _))

/-! ## Examples -/

namespace Example

variable {τ E O C L : Type}

/-- The total code of a transition is a compiled step under the trivial invariant. -/
theorem compiledStep_some (δ : τ → E → C → τ × O) :
    CompiledStep δ (fun t e r => some (δ t e r)) fun _ => True :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => trivial⟩

/-- A leakage respects the view of equal events and outputs. -/
theorem respectsView_eq (ℓ : E → O → L) : RespectsView ⟨Eq, Eq⟩ ℓ := by
  grind [RespectsView]

/-- The system of a compiled transition, as a definition that the command unfolds. -/
noncomputable def codeSys (init : τ) (coins : τ → E → SPComp C) (δ : τ → E → C → τ × O) :
    Sys τ E O :=
  Sys.ofCode init coins fun t e r => some (δ t e r)

/-- The compiled system realizes the source system, with the demand of `selfPrim`. -/
construction compiledPrim (init : τ) (coins : τ → E → SPComp C) (δ : τ → E → C → τ × O) :
    codeSys init coins δ realizes Sys.ofCore init coins δ
    compiled by compiledStep_some δ from selfPrim (Sys.ofCore init coins δ) := trivial

/-- The compiled system with leakage realizes the source system, with the demand of `selfPrim`
at the reduced environment. -/
construction compiledPrimL (init : τ) (coins : τ → E → SPComp C) (δ : τ → E → C → τ × O)
    (ℓ : E → O → L) (e₀ : E) :
    codeSys init coins (augmentCore δ ℓ) realizes Sys.ofCore init coins δ
    compiled by compiledStep_some (augmentCore δ ℓ) leaking ℓ respecting respectsView_eq ℓ at e₀
    from selfPrim (Sys.ofCore init coins δ) := trivial

example (init : τ) (coins : τ → E → SPComp C) (δ : τ → E → C → τ × O) :
    compiledPrim init coins δ =
      Construction.ofCompiled (compiledStep_some δ) trivial
        (selfPrim (Sys.ofCore init coins δ)) := rfl

example (init : τ) (coins : τ → E → SPComp C) (δ : τ → E → C → τ × O) (ℓ : E → O → L)
    (e₀ : E) :
    compiledPrimL init coins δ ℓ e₀ =
      Construction.ofCompiledL e₀ (respectsView_eq ℓ) (compiledStep_some (augmentCore δ ℓ))
        trivial (selfPrim (Sys.ofCore init coins δ)) := rfl

/--
info: demand of compiledPrim at the environment Z:
assumptions:
  envAssumption E O ()
    reduction: ⟨ζ, Z⟩
statistical terms:
  2⁻¹
-/
#guard_msgs in
#demands compiledPrim

/--
info: demand of compiledPrimL at the environment Z:
assumptions:
  envAssumption E O ()
    reduction: ⟨ζ × E, (Open.augmentOut e₀ ℓ).reduceEnv Z⟩
statistical terms:
  2⁻¹
-/
#guard_msgs in
#demands compiledPrimL

end Example

end CatCrypt.Crypto.UCConstruction

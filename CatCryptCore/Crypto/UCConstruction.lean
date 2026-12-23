/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDialecticaRealizes
public import CatCryptCore.Crypto.UCSquare
public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.Simp.Main

/-!
# Constructions: realizations with a demand of named assumptions

Realization behind a simulator (`UCTransparent.RealizesSim R I S b`) admits every function `b`
of the environment as its bound. This file restricts the bound to the sum of the errors of a
demand: a multiset of primitive challenges for each environment. A primitive challenge is an
adversary against a named assumption, or a statistical term. A construction packages a
simulator, a demand and the realization at the bound of the demand. It is a sound
quantitative Diller–Nahm morphism with the simulator as forward and the demand as backward
component, and it is a square of closed systems; constructions compose by adding demands.

The command `construction` defines a construction from the two systems, the simulator, the
demand and the proof; the bound is computed from the demand. The command `#demands` prints the
assumptions, the reductions and the statistical terms of a demand. The surface syntax for claims
and the report of assumptions follow [ac-dsl](https://github.com/ac-dsl) by Romano Genovese.

## Main definitions

* `Assumption`: a type of adversaries with their advantage.
* `Challenge`, `Challenge.err`: a primitive challenge and its error.
* `Demand`, `Demand.bound`: a demand and its bound.
* `Construction`: a simulator, a demand and the realization at its bound.
* `Construction.trans`, `Construction.refl`: the composite and the identity construction.
* `construction`, `#demands`: the commands; `#demands` also reads the field `demand` of other
  structures, such as the quantum constructions.

## Main results

* `Construction.realizesSim`: a construction is a realization behind its simulator.
* `Construction.qdnSound`: a construction is a sound quantitative Diller–Nahm realiser.
* `Construction.square`: a construction is a square of closed systems.
* `Construction.trans_bound`: the bound of the composite.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCConstruction

open CatCrypt.Container PFunctor
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCDialecticaRealizes
open CatCrypt.Crypto.UCConcrete (Env DistC)
open scoped ENNReal

universe u w

/-! ## Assumptions, challenges and demands -/

/-- A computational assumption: the type of its adversaries and the advantage of each. -/
structure Assumption : Type (u + 1) where
  /-- The adversaries. -/
  Adv : Type u
  /-- The advantage of an adversary. -/
  err : Adv → ℝ≥0∞

/-- A primitive challenge over the family of assumptions `A`: a reduction to an assumption of
the family, or a statistical term. A computational term can only be stated as an adversary of
a named assumption. -/
inductive Challenge {ι : Type w} (A : ι → Assumption.{u}) : Type (max u w)
  /-- The adversary `B` against the assumption `A i`. -/
  | prim (i : ι) (B : (A i).Adv)
  /-- The statistical term `ε`. -/
  | stat (ε : ℝ≥0∞)

section Demand

variable {ι : Type w} {A : ι → Assumption.{u}} {E O : Type}

/-- The error of a challenge: the advantage of the adversary, or the statistical term. -/
def Challenge.err : Challenge A → ℝ≥0∞
  | .prim i B => (A i).err B
  | .stat ε => ε

/-- The error of a reduction is its advantage against the assumption. -/
@[simp, grind =]
theorem Challenge.err_prim (i : ι) (B : (A i).Adv) :
    (Challenge.prim i B : Challenge A).err = (A i).err B := rfl

/-- The error of a statistical term is the term. -/
@[simp, grind =]
theorem Challenge.err_stat (ε : ℝ≥0∞) : (Challenge.stat ε : Challenge A).err = ε := rfl

/-- A demand: the multiset of primitive challenges that answers each challenge `(ζ, Z)` of a
realization. -/
abbrev Demand (A : ι → Assumption.{u}) (E O : Type) : Type (max 1 u w) :=
  RChal E O → Multiset (Challenge A)

/-- The bound of a demand: the sum of the errors of its challenges. -/
noncomputable def Demand.bound (d : Demand A E O) (ζ : Type) (Z : Env (Strat ζ E O) ζ) : ℝ≥0∞ :=
  ((d ⟨ζ, Z⟩).map Challenge.err).sum

/-- The bound of the empty demand is `0`. -/
@[simp, grind =]
theorem Demand.bound_zero (ζ : Type) (Z : Env (Strat ζ E O) ζ) :
    Demand.bound (0 : Demand A E O) ζ Z = 0 := by
  simp [Demand.bound]

/-- The bound of a demand of one challenge is the error of the challenge. -/
@[simp]
theorem Demand.bound_singleton (c : RChal E O → Challenge A) (ζ : Type)
    (Z : Env (Strat ζ E O) ζ) :
    Demand.bound (fun x => {c x}) ζ Z = (c ⟨ζ, Z⟩).err := by
  simp [Demand.bound]

/-- A challenge added to a demand adds its error to the bound. -/
@[simp]
theorem Demand.bound_cons (c : RChal E O → Challenge A) (d : Demand A E O) (ζ : Type)
    (Z : Env (Strat ζ E O) ζ) :
    Demand.bound (fun x => c x ::ₘ d x) ζ Z = (c ⟨ζ, Z⟩).err + d.bound ζ Z := by
  simp [Demand.bound]

/-- The bound of a sum of demands is the sum of the bounds. -/
@[simp, grind =]
theorem Demand.bound_add (d d' : Demand A E O) (ζ : Type) (Z : Env (Strat ζ E O) ζ) :
    Demand.bound (d + d') ζ Z = d.bound ζ Z + d'.bound ζ Z := by
  simp [Demand.bound]

end Demand

/-! ## Constructions -/

section Construction

variable {ι : Type w} {A : ι → Assumption.{u}} {τ υ υ' E O EM OM EG OG : Type}
  {V : PubView E O} {U : PubView EM OM} {W : PubView EG OG}

/-- A construction of the ideal system `I` from the real system `R` under the assumptions
`A`: a simulator, a demand of primitive challenges, and the realization behind the simulator at
the bound of the demand. -/
structure Construction (A : ι → Assumption.{u}) (R : Sys τ E O) (I : Sys υ EG OG)
    (V : PubView E O) (W : PubView EG OG) where
  /-- The simulator. -/
  sim : Simulator E O EG OG V W
  /-- The demand of primitive challenges. -/
  demand : Demand A E O
  /-- The realization behind the simulator at the bound of the demand. -/
  sound : RealizesSim R I sim demand.bound

namespace Construction

variable {R : Sys τ E O} {J : Sys υ EM OM} {I : Sys υ' EG OG}

/-- (composition plumbing)
A construction is a realization behind its simulator at the bound of its demand. -/
theorem realizesSim (C : Construction A R I V W) : RealizesSim R I C.sim C.demand.bound :=
  C.sound

/-- (composition lemma)
**A construction is a sound quantitative Diller–Nahm morphism**: the realiser of its simulator
and its demand, from the object of primitive challenges with their errors, is sound. -/
theorem qdnSound (C : Construction A R I V W) :
    QDNSound (P := monomial PUnit.{1} (Challenge A)) (fun _ => Challenge.err) (rsErr R I)
      (rsRealiser C.sim C.demand) :=
  (realizesSim_iff_qdnSound_demand Challenge.err R I C.sim C.demand).1 C.sound

/-- (composition plumbing)
**A construction is a square** whose horizontal edges are the closed systems, with the identity
on the left and the simulator on the right, at the bound of the demand. -/
theorem square {VU : PubView Unit Unit} (C : Construction A R I V W) :
    Square (Open.closed R) (Open.closed I) (Simulator.id Unit Unit VU) C.sim (fun _ => True)
      (fun _ => C.demand.bound) :=
  Square.closed_iff.2 C.sound

/-- **Composition of constructions.** The first simulator is `S₁`, a simulator with an
environment reduction, for which `J` and the second simulator running with `I` are admissible.
The demand is that of `C₁` plus that of `C₂` at the environment reduced through `S₁`. -/
noncomputable def trans (C₁ : Construction A R J V U) (C₂ : Construction A J I U W)
    (S₁ : SimR E O EM OM V U) (hS : C₁.sim = S₁.toSimulator) (hJ : S₁.Adm J)
    (hI : S₁.Adm (C₂.sim.withSub I)) : Construction A R I V W where
  sim := S₁.toSimulator.comp C₂.sim
  demand := C₁.demand + fun c => C₂.demand ⟨S₁.Ctx c.1, S₁.toOpen.reduceEnv c.2⟩
  sound := by
    have h := RealizesSim.comp S₁ C₂.sim hJ hI (hS ▸ C₁.sound) C₂.sound
    intro ζ Z
    simpa [Demand.bound] using h ζ Z

/-- The bound of a composite construction: the bound of the first plus the bound of the second
at the environment reduced through the first simulator. -/
@[simp, grind =]
theorem trans_bound (C₁ : Construction A R J V U) (C₂ : Construction A J I U W)
    (S₁ : SimR E O EM OM V U) (hS : C₁.sim = S₁.toSimulator) (hJ : S₁.Adm J)
    (hI : S₁.Adm (C₂.sim.withSub I)) (ζ : Type) (Z : Env (Strat ζ E O) ζ) :
    (C₁.trans C₂ S₁ hS hJ hI).demand.bound ζ Z =
      C₁.demand.bound ζ Z + C₂.demand.bound (S₁.Ctx ζ) (S₁.toOpen.reduceEnv Z) := by
  simp [trans, Demand.bound]

end Construction

end Construction

/-! ## The command `construction` -/

/-- `construction name binders : R realizes I behind S under A demands d := proof` defines
`name : Construction A R I V W` with the simulator `S` and the demand `d`; `proof` is the
realization behind `S` at `d.bound`. Without `behind` the simulator is the identity, at the view
of equal events and outputs. Without `under` the family of assumptions is read from `d`. -/
scoped syntax (docComment)? "construction " ident bracketedBinder* " : " term " realizes " term
  (" behind " term)? (" under " term)? " demands " term " := " term : command

scoped macro_rules
  | `($[$doc]? construction $n:ident $bs:bracketedBinder* : $R realizes $I $[behind $S]?
      $[under $A]? demands $d := $prf) => do
    let sim ← match S with
      | some S => pure S
      | none => `(Simulator.id _ _ (PubView.ofProj _root_.id _root_.id))
    let fam ← match A with
      | some A => pure A
      | none => `(_)
    `($[$doc:docComment]? noncomputable def $n:ident $bs:bracketedBinder* :=
        (Construction.mk $sim $d $prf : Construction $fam $R $I _ _))

/-- The identity construction: a system realizes itself with the empty demand. -/
construction Construction.refl {ι : Type w} (A : ι → Assumption.{u}) {τ E O : Type}
    (R : Sys τ E O) : R realizes R under A demands 0 :=
  fun _ Z => (DistC.refl (view R) Z).trans bot_le

example {ι : Type w} (A : ι → Assumption.{u}) {τ E O : Type} (R : Sys τ E O) :
    Construction.refl A R =
      { sim := Simulator.id E O (PubView.ofProj id id)
        demand := 0
        sound := (Construction.refl A R).sound } := rfl

/-! ## The command `#demands` -/

section Report

open Lean Meta Elab Command

/-- An entry of a demand term, printed in its local context: a reduction to an assumption, a
statistical term, or a subterm that does not reduce to one of these. -/
meta inductive Entry
  /-- A reduction to an assumption. -/
  | prim (msg : MessageData)
  /-- A statistical term. -/
  | stat (msg : MessageData)
  /-- A challenge or a multiset of challenges that is not explicit. -/
  | opaque (msg : MessageData)

/-- A term in the report, simplified by `dsimp` with no lemmas. -/
meta def showTerm (e : Expr) : MetaM MessageData := do
  addMessageContextFull m!"{(← dsimp e (← Simp.mkContext)).1}"

/-- The entry of a term of type `Challenge A`, read from its weak head normal form. The lines
`quals` give the index families and the conditions under which the entry occurs. -/
meta def challengeEntry (quals : MessageData) (e : Expr) : MetaM Entry := do
  let c ← whnf e
  match c.getAppFnArgs with
  | (``Challenge.prim, #[_, A, i, B]) =>
    return .prim m!"\n  {← showTerm (mkApp A i).headBeta}\n    reduction: {← showTerm B}{quals}"
  | (``Challenge.stat, #[_, _, ε]) => return .stat m!"\n  {← showTerm ε}{quals}"
  | _ => return .opaque m!"\n  {← showTerm e}{quals}"

/-- The entries of a multiset of challenges built from `0`, singletons, `cons`, sums, families
`Multiset.map` and `Multiset.bind` over an index multiset, and conditionals, up to unfolding of
definitions. An entry of a family is printed once, with its index; an entry of a branch is printed
with its condition. A term that reaches none of these forms is one `opaque` entry. -/
meta partial def demandEntries (quals : MessageData) (e : Expr) : MetaM (Array Entry) := do
  let args := e.getAppArgs
  let rest (k : Nat) (f : Expr) : Expr := (mkAppN f (args.extract k args.size)).headBeta
  let opaqueE : MetaM (Array Entry) := return #[.opaque m!"\n  {← showTerm e}{quals}"]
  let family (f s : Expr) (k : MessageData → Expr → MetaM (Array Entry)) :
      MetaM (Array Entry) := do
    let .forallE n α _ _ ← whnf (← inferType f) | opaqueE
    let n := if f.isLambda then f.bindingName! else n
    withLocalDeclD n α fun x => do
      let q ← addMessageContextFull m!"{quals}\n    for each: {x} ∈ {← showTerm s}"
      k q (f.beta #[x])
  match e.getAppFn.constName?, args.size with
  | some ``HAdd.hAdd, 6 | some ``HAdd.hAdd, 7 =>
    return (← demandEntries quals (rest 6 args[4]!)) ++ (← demandEntries quals (rest 6 args[5]!))
  | some ``OfNat.ofNat, 3 | some ``OfNat.ofNat, 4 =>
    if args[1]!.nat? == some 0 || args[1]! == mkRawNatLit 0 then return #[] else opaqueE
  | some ``EmptyCollection.emptyCollection, 2 => return #[]
  | some ``Singleton.singleton, 4 => return #[← challengeEntry quals args[3]!]
  | some ``Insert.insert, 5 =>
    return #[← challengeEntry quals args[3]!] ++ (← demandEntries quals args[4]!)
  | some ``Multiset.cons, 3 =>
    return #[← challengeEntry quals args[1]!] ++ (← demandEntries quals args[2]!)
  | some ``Multiset.map, 4 =>
    family args[2]! args[3]! fun q c => return #[← challengeEntry q c]
  | some ``Multiset.bind, 4 => family args[3]! args[2]! demandEntries
  | some ``ite, n =>
    if n < 5 then opaqueE else
    let c ← showTerm args[1]!
    return (← demandEntries m!"{quals}\n    if: {c}" (rest 5 args[3]!)) ++
      (← demandEntries m!"{quals}\n    unless: {c}" (rest 5 args[4]!))
  | some ``Construction.demand, n =>
    let k := (← getConstInfoCtor ``Construction.mk).numParams
    if n ≤ k then opaqueE else
    let s ← whnf args[k]!
    unless s.isAppOf ``Construction.mk do return ← opaqueE
    demandEntries quals (rest (k + 1) s.getAppArgs[k + 1]!)
  | _, _ =>
    let e' ← whnfCore e
    if let .proj _ i s := e'.getAppFn then
      let s ← whnf s
      if let .const k _ := s.getAppFn then
        if let some (.ctorInfo cv) := (← getEnv).find? k then
          if let some f := s.getAppArgs[cv.numParams + i]? then
            return ← demandEntries quals (mkAppN f e'.getAppArgs).headBeta
    let some e' ← if e' == e then unfoldDefinition? e else pure (some e') | opaqueE
    match ← demandEntries quals e' with
    | #[.opaque _] => opaqueE
    | es => return es

/-- The report of `#demands` on the entries `es` of the demand of `n` at the challenge described
by `loc`. -/
meta def demandReport (n : Name) (loc : MessageData) (es : Array Entry) : MessageData :=
  let part (title : String) (ms : Array MessageData) : MessageData :=
    if ms.isEmpty then m!"" else m!"\n{title}:{MessageData.joinSep ms.toList m!""}"
  let body := if es.isEmpty then m!" is empty" else m!":"
  m!"demand of {.ofConstName n} at {loc}{body}\
    {part "assumptions" (es.filterMap fun | .prim m => some m | _ => none)}\
    {part "statistical terms" (es.filterMap fun | .stat m => some m | _ => none)}\
    {part "not reduced to explicit entries" (es.filterMap fun | .opaque m => some m | _ => none)}"

/-- `#demands name` prints the demand of the construction `name` at an environment `Z`: the
assumption and the reduction of each computational entry, and the statistical terms. The entries
of a family are printed once with their index, and those of a conditional with their condition. A
part of the demand that does not reduce to explicit entries is printed as such. The command also
accepts a constant whose type is a structure with a field `demand` of type
`X → Multiset (Challenge A)`: the demand is printed at a challenge of `X` whose fields are local
variables, at the environment given by its last field when `X` is a structure. -/
syntax (name := demandsCmd) "#demands " ident : command

@[command_elab demandsCmd, inherit_doc demandsCmd]
meta def elabDemands : CommandElab
  | `(#demands $id) => liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let info ← getConstInfo n
    let notC : MetaM Unit := throwErrorAt id m!"{.ofConstName n} is not a construction"
    forallTelescopeReducing info.type fun xs ty => do
      let ty ← whnfR ty
      let C := mkAppN (mkConst n (info.levelParams.map mkLevelParam)) xs
      if ty.isAppOf ``Construction then
        let #[_, _, _, _, E, O, _, _, _, _, _, _] := ty.getAppArgs | notC
        let .app (.app (.const _ us) α) β ← whnf (mkApp2 (mkConst ``RChal) E O)
          | throwError "unexpected type of challenges"
        withLocalDeclD `ζ α fun ζ => withLocalDeclD `Z (β.beta #[ζ]) fun Z => do
          let c := mkApp4 (mkConst ``Sigma.mk us) α β ζ Z
          let es ← demandEntries m!"" (mkApp (← mkAppM ``Construction.demand #[C]) c)
          logInfo (demandReport n m!"the environment {Z}" es)
      else
        let .const sn us := ty.getAppFn | notC
        let env ← getEnv
        unless isStructure env sn && (← getProjectionFnInfo? (sn ++ `demand)).isSome do
          return ← notC
        let dm := mkAppN (mkConst (sn ++ `demand) us) (ty.getAppArgs.push C)
        let .forallE _ X _ _ ← whnf (← inferType dm) | notC
        let X ← whnf X
        let atLocal : MetaM Unit := withLocalDeclD `c X fun c => do
          logInfo (demandReport n m!"the challenge {c}" (← demandEntries m!"" (mkApp dm c)))
        let .const sX uX := X.getAppFn | atLocal
        unless isStructure env sX do return ← atLocal
        let ctor := getStructureCtor env sX
        let ctorTy ← inferType (mkAppN (mkConst ctor.name uX) X.getAppArgs)
        forallTelescope ctorTy fun fs _ => do
          let some Z := fs.back? | atLocal
          let c := mkAppN (mkConst ctor.name uX) (X.getAppArgs ++ fs)
          logInfo (demandReport n m!"the environment {Z}" (← demandEntries m!"" (mkApp dm c)))
  | _ => throwUnsupportedSyntax

end Report

/-! ## Examples -/

namespace Example

variable {τ E O : Type}

/-- An example assumption, with environments as adversaries and advantage `1`. -/
def envAssumption (E O : Type) : Unit → Assumption := fun _ => ⟨RChal E O, fun _ => 1⟩

/-- A system realizes itself with one reduction and one statistical term. -/
construction selfPrim (R : Sys τ E O) : R realizes R behind Simulator.id E O ⟨Eq, Eq⟩
    demands fun c => {Challenge.prim (A := envAssumption E O) () c, Challenge.stat 2⁻¹} :=
  fun _ Z => (DistC.refl (view R) Z).trans bot_le

/-- A system realizes itself with an arbitrary demand. -/
construction selfAny (R : Sys τ E O) (d : Demand (envAssumption E O) E O) :
    R realizes R demands fun c => Challenge.stat 1 ::ₘ d c :=
  fun _ Z => (DistC.refl (view R) Z).trans bot_le

/-- A system realizes itself with a family of reductions, on a condition on the environment. -/
construction selfFamily (R : Sys τ E O) (n : ℕ) (p : RChal E O → Prop) [DecidablePred p] :
    R realizes R under envAssumption E O
    demands fun c => if p c then (Multiset.range n).map fun _ => .prim () c else {.stat ⊤} :=
  fun _ Z => (DistC.refl (view R) Z).trans bot_le

/-- The composite of `selfPrim` with itself, along the identity simulator. -/
noncomputable def selfTwice (R : Sys τ E O) :
    Construction (envAssumption E O) R R ⟨Eq, Eq⟩ ⟨Eq, Eq⟩ :=
  (selfPrim R).trans (selfPrim R) (SimR.id E O ⟨Eq, Eq⟩) rfl trivial trivial

/--
info: demand of Construction.refl at the environment Z is empty
-/
#guard_msgs in
#demands Construction.refl

/--
info: demand of selfPrim at the environment Z:
assumptions:
  envAssumption E O ()
    reduction: ⟨ζ, Z⟩
statistical terms:
  2⁻¹
-/
#guard_msgs in
#demands selfPrim

/--
info: demand of selfAny at the environment Z:
statistical terms:
  1
not reduced to explicit entries:
  d ⟨ζ, Z⟩
-/
#guard_msgs in
#demands selfAny

/--
info: demand of selfFamily at the environment Z:
assumptions:
  envAssumption E O ()
    reduction: ⟨ζ, Z⟩
    if: p ⟨ζ, Z⟩
    for each: x✝ ∈ Multiset.range n
statistical terms:
  ∞
    unless: p ⟨ζ, Z⟩
-/
#guard_msgs in
#demands selfFamily

/--
info: demand of selfTwice at the environment Z:
assumptions:
  envAssumption E O ()
    reduction: ⟨ζ, Z⟩
  envAssumption E O ()
    reduction: ⟨(SimR.id E O { ev := Eq, out := Eq }).Ctx ζ, (SimR.id E O { ev := Eq, out := Eq }).toOpen.reduceEnv Z⟩
statistical terms:
  2⁻¹
  2⁻¹
-/
#guard_msgs in
#demands selfTwice

/--
error: envAssumption is not a construction
-/
#guard_msgs in
#demands envAssumption

/-- A type of challenges with a finite register, an instance field and an environment. -/
structure ExChal : Type 1 where
  /-- The register. -/
  K : Type
  /-- The register is finite. -/
  [instFintype : Fintype K]
  /-- The environment. -/
  Z : K → Bool

attribute [instance] ExChal.instFintype

/-- A record with a field `demand` over the challenges `ExChal`. -/
structure ExRecord where
  /-- The demand. -/
  demand : ExChal → Multiset (Challenge (envAssumption Unit Unit))

/-- A record with a field `demand` over the natural numbers. -/
structure ExRecordNat where
  /-- The demand. -/
  demand : ℕ → Multiset (Challenge (envAssumption Unit Unit))

/-- A record whose demand at a challenge is the size of its register and the reduction `r`. -/
noncomputable def exRecord (r : RChal Unit Unit) : ExRecord :=
  ⟨fun c => {.stat (Fintype.card c.K), .prim () r}⟩

/-- A record whose demand at `n` is the statistical term `n`. -/
noncomputable def exRecordNat : ExRecordNat := ⟨fun n => {.stat n}⟩

/--
info: demand of exRecord at the environment Z:
assumptions:
  envAssumption Unit Unit ()
    reduction: r
statistical terms:
  ↑(Fintype.card K)
-/
#guard_msgs in
#demands exRecord

/--
info: demand of exRecordNat at the challenge c:
statistical terms:
  ↑c
-/
#guard_msgs in
#demands exRecordNat

end Example

end CatCrypt.Crypto.UCConstruction

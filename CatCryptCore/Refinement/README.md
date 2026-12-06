# Refinement by weakest preconditions

`CatCryptCore/Refinement/` relates two programs, possibly of different languages, through their
weakest preconditions. A program is observed as a monotone predicate transformer, as in Lean's
`Std.Do`, and a refinement states that every weakest-precondition fact of an abstract program
carries over to a concrete one. The judgment is the refinement weakest precondition `rwp` of
Sebastian Graf's [distillery](https://github.com/sgraf812/distillery), developed in the package
[refinement-wp](https://github.com/spitters/refinement-wp), and stated as Mathlib's arrow relation
`Relator.LiftFun`. The namespace is `CatCrypt.Refinement`.

## The judgment

An assertion map `γ` sends abstract assertions to concrete ones; it is monotone and preserves
existentials. With a relation `R` on values and a relation `RE` on exceptions it induces a relation
on assertions, and a transformer `wa` is refined by a transformer `wc` when related postconditions
give related preconditions. The judgment [`RRelPT`](RRel.lean) takes transformers, not monads, so
one side can be a deeply embedded language with its own weakest precondition and the other a
monadic program; [`RRel`](RRel.lean) is its form for two programs with `WP` instances.

The judgment is the closed form of `rwp`, `γ (wa Q E) ⊢ wc (post R γ Q) E'`, where `post R γ Q`
is the least concrete postcondition related to `Q`. A refinement carries a triple of the abstract
program to a triple of the concrete one ([`RRelPT.transport`](RRel.lean)), and refinements compose for assertion maps that preserve
existentials, with relational couplings of values and exceptions
([`RRelPT.trans`](RRel.lean)). Relative to the formulation of the distillery, the two sides may be
different monads or a monad and a deep embedding, and composition holds for couplings.

Refinement is preserved by `pure`, `bind`, `if` and `Functor.map` between two different monads
([`RRel.lean`](RRel.lean)). Two `for` loops over lists, ranges or `Std.Rco` are related by a
relational invariant indexed by the iteration, and two `while` loops by an invariant with a
variant on pairs of states ([`RRelLoop.lean`](RRelLoop.lean)).
A refinement follows from one check at the strongest postcondition of the abstract side, and
conversely for conjunctive transformers. A guarded abstract
update refined by the weakest precondition of a step relation is a forward simulation, total or
partial ([`Programs.lean`](Programs.lean)).

## Correspondences of the compiler

The ascent of the [CatCrypt compiler](https://github.com/spitters/catcrypt-compiler) relates a
program to a shallow function by a family of correspondence judgments, one for each semantics: the
source language of the extraction, `LowCT`, the `RustM` monad, and the x86, RISC-V and
instruction-set machines. Each judgment is equivalent to an instance of `RRelPT`, for example
[`corres_iff_rrelPT`](https://github.com/spitters/catcrypt-compiler/blob/master/HaxAscent/Ascent/CorresRRel.lean)
for source expressions with early exit, and `RRelPT.trans` composes correspondences across
semantics. The source-level judgment `Corres` is the weakest precondition of the eventual run of
the source semantics, with one postcondition for plain values and one for control flow; its rules
for sequencing, `let`, conditionals and counted loops follow from that weakest precondition and
mention no fuel.

## Refinement squares

The refinements of refinement-wp are the squares of a thin double category. A level is a category
of programs with a weakest-precondition functor into monotone predicate transformers over a
Heyting lattice ([`CatLevel`](WRPLevels.lean)). Over a family of levels, horizontal arrows are the
programs of one level, vertical arrows are a concretization that preserves suprema, binary meets,
top and bottom together with an exception map and a relation between return values, and squares
are refinements ([`WRPLevels.instThinDoubleCategoryObj`](WRPLevels.lean)).

The weakest precondition is a thin double functor into the double category of predicate
transformers, full on squares: a square of programs holds exactly when its image holds
([`wpDouble_sq_iff`](WRPLevels.lean)). A square with top `u`, bottom `w` and sides `f`, `g` is the
inequality `f* ∘ wp u ⊑ wp w ∘ g*`; since `f*` preserves suprema it has a right adjoint, and the
square is equivalently `wp u ⊑ f*ʳ ∘ wp w ∘ g*`: the abstract program is below the concrete
program between decoding and encoding. Monads
whose weakest precondition is exact at `pure` and bind are levels through their Kleisli
categories, and there a square is a family of refinements
([`WRPDouble.lean`](WRPDouble.lean)). At the trivial precondition a square is the data refinement
of predicate transformers of Gardiner and Morgan
([TCS 87, 1991](https://doi.org/10.1016/0304-3975(91)90029-2)).

## Quantum channels

A quantum channel has a weakest precondition on observations of states, the functions from
positive semidefinite matrices to `ℝ≥0∞`, by [precomposition](RRelWRPQuantum.lean). One channel
refines another along the identity exactly when the two are equal
([`channelRefines_iff`](RRelWRPQuantum.lean)), and refinements compose by pasting
([`ChannelRefines.trans`](RRelWRPQuantum.lean)). In the CatCrypt compiler, a pass of the quantum
optimizer that preserves channels is thereby a refinement in both directions. The channels of one
dimension are a level, with sequencing as composition ([`channelLevel`](WRPLevelsQuantum.lean)).

On expectations of effects, refinement up to an error ε composes additively
([`ChannelRefinesUpTo.trans`](RRelWRPQuantumUpTo.lean)), and two unitary channels whose matrices
differ by at most ε in operator norm, up to a global phase, refine each other up to 2ε
([`unitaryChannel_refinesUpTo_of_norm_sub_smul_le`](RRelWRPQuantumUpTo.lean)), by the trace-norm
bound [`traceNorm_mul_mul_conjTranspose_sub_le`](../ForMathlib/Matrix/TraceNormConj.lean).

## Parametricity

The value relation `R` and the arrow relation are the parametricity relations of Trocq:
ParamTransfer's `R_arrow` is `Relator.LiftFun`. In the compiler, ParamTransfer's Kleisli relations
`RComp` and `RCompOk` are the instances of `RRel` at the identity assertion map and at
purification, and a `Param` on values lifts to a `Param` on computations of two monads
(`Param.rrel`).

# Foundations: distributions, programs, relational logic and packages

The foundations of CatCrypt are sub-distributions, a stateful probabilistic program monad,
probabilistic relational Hoare logic over it, state-separated packages, the Kleisli category of
the monad, and a deep embedding of programs with a bridge to the shallow one. The program logic,
the package algebra and the `ssprove_*` tactics port the design of
[SSProve](https://github.com/SSProve/ssprove) (Haselwarter et al.,
[TOPLAS 2023](https://doi.org/10.1145/3594735)).
The modules are in `Prob/`, `Core/`, `Relational/`, `NonUniform/`, `Package/`, `Category/`,
`Deep/` and `Bridge/` under `CatCryptCore/`.

## Sub-distributions

A sub-distribution [`SDistr α`](../Prob/SDistr.lean) is a probability mass function on
`Option α`; the weight of `none` is the probability of failure. Ordered by the weights of values,
sub-distributions form an ω-complete partial order in which bind is ω-continuous in each
argument ([`SDistrChain`](../Prob/SDistrChain.lean)). A coupling of two sub-distributions lifts a
relation on values to one on sub-distributions ([`liftR`](../Prob/Coupling.lean)). The directory
also has the birthday bound ([`BirthdayBound`](../Prob/BirthdayBound.lean)), the
Chernoff–Hoeffding bound and a tail bound for sampling without replacement
([`Concentration`](../Prob/Concentration.lean)), and the Schwartz–Zippel lemma over finite fields
([`SchwartzZippel`](../Prob/SchwartzZippel.lean)) and over finite local rings whose maximal ideal
is principal and nilpotent ([`SchwartzZippelGaloisRing`](../Prob/SchwartzZippelGaloisRing.lean)).

## Programs

A program [`SPComp α`](Code.lean) is a function `Heap → SDistr (α × Heap)`. Its operations are
return, bind, uniform sampling from a finite nonempty type, reading and writing a heap location,
and failure. A location holds a value of a finite type ([`Location`](Location.lean),
[`Heap`](Heap.lean)) or of a countable type ([`GenHeap`](GenHeap.lean)).

A computation tree [`SPTree α`](SPTree.lean) keeps the syntax of a program, so that its cost is
defined by structural recursion. It is the free monad of a polynomial functor
([`SPTreeFree`](SPTreeFree.lean)), and its costed form [`SPTree.Timed`](SPTreeTimed.lean) carries
the cost of each step; time certificates are described in the
[complexity README](../Complexity/README.md). For functional correctness, `SPComp` has a
`Std.Do` weakest precondition, almost-sure satisfaction of the postcondition, under which
`mvcgen` applies to its `do` blocks ([`StdDoBridge`](StdDoBridge.lean)).

## Probabilistic relational Hoare logic

The judgment [`rHoare Φ c₁ c₂ Ψ`](../Relational/Judgment.lean) holds when, for all heaps related
by `Φ`, the output sub-distributions of `c₁` and `c₂` have a coupling whose pairs satisfy `Ψ`.
Its rules cover sequencing, sampling, reading and writing ([`Rules`](../Relational/Rules.lean)),
the same operation on both sides ([`Sync`](../Relational/Sync.lean)), commutation of independent
operations ([`Reorder`](../Relational/Reorder.lean)), loops over lists
([`ForLoop`](../Relational/ForLoop.lean)), removal of unused samples
([`DeadSample`](../Relational/DeadSample.lean)), a frame rule over sets of locations
([`Frame`](../Relational/Frame.lean)) and a separating conjunction of relational assertions with
its frame rule ([`Separation`](../Relational/Separation.lean)).

The graded judgment `rHoareApprox ε` adds its grades under sequential composition and bounds the
advantage between the two programs by the grade ([`Approx`](../Relational/Approx.lean)). The
quantitative relational weakest precondition `eRel d₁ d₂ post` is the supremum, over
sub-couplings, of the expected value of `post`
([`QuantCoupling`](../Relational/QuantCoupling.lean)).

## Non-uniform sampling and loops

[`sampleFrom d`](../NonUniform/Sample.lean) samples from an arbitrary sub-distribution `d`, with
unary and relational rules for it ([`UnaryRules`](../NonUniform/UnaryRules.lean),
[`CouplingRules`](../NonUniform/CouplingRules.lean)). Sub-distributions can be restricted,
rescaled and conditioned ([`Conditional`](../NonUniform/Conditional.lean)) and combined as
independent products ([`Product`](../NonUniform/Product.lean)); the biased coin and the centered
binomial distribution are worked instances.

The unbounded loop [`whileLoop guard body`](../NonUniform/While.lean) is the limit of its bounded
approximants. Its bounded approximants have an invariant rule, and the loop has a relational
rule: if a relational invariant forces
the two guards to agree and the two bodies preserve it while the guards hold, the two loops are
related by the invariant with both guards false
([`rHoare_whileLoop`](../NonUniform/WhileRelationalLimit.lean)).

## Packages

An interface is a set of operation signatures ([`Interface`](../Package/Interface.lean)). A raw
package is a finite collection of typed implementations, with parallel composition of packages
with disjoint operations ([`RawPackage`](../Package/RawPackage.lean)). A
[`ValidPackage L I E P`](../Package/ValidPackage.lean) implements the interface `E` from imports
in `I` and accesses only the locations in `L`, following the nominal state-separating proofs of
Larsen and Schürmann ([ePrint 2025/598](https://eprint.iacr.org/2025/598)).

## Categorical structure

The Kleisli category of `SPComp` is symmetric monoidal with the sum of types as tensor and the
empty type as unit ([`KlSPComp`](../Category/KlSPComp.lean)). Package implementations are
morphisms of the category of families over it ([`Fam`](../Category/Fam.lean),
[`PkgFam`](../Category/PkgFam.lean)), whose composition is Kleisli sequencing at each operation;
composition by oracle substitution is the package category of
[`SemPkg`](../Bridge/SemPkg.lean). The directory also has cocartesian and affine monoidal
categories, effectuses (Cho and Jacobs), and the protocol bicategory, the coPara construction of
Capucci and Gavranović over the cocartesian Kleisli category, whose 1-cells are protocols and whose
2-cells are simulators ([`ProtBicat`](../Category/ProtBicat.lean)); its use for composition is in
the [UC document](../Crypto/UC.md).

The graded weakest-precondition kernel, which extends `Std.Do` by a grade, a frame rule,
relational triples and transfer along monad morphisms, has its own
[README](../XDijkstra/README.md).

## Deep embedding and bridge

[`RawCode α`](../Deep/RawCode.lean) is the free monad of the program operations together with
oracle calls, and [`RawCode.eval`](../Deep/Eval.lean) interprets it in `SPComp`. The elaborator
`rawCode%` reifies a shallow `SPComp` program into a `RawCode` term
([`Reflect`](../Deep/Reflect.lean)). Deep packages compose by syntactic oracle substitution, form
a category ([`PkgCategory`](../Deep/PkgCategory.lean)), have a behavioural equivalence
([`PackageEquiv`](../Deep/PackageEquiv.lean)) and admit the code transformations of ProofFrog
([`ProofFrog`](../Deep/ProofFrog.lean)).

The bridge evaluates a deep package to a package implementation in the category of families over
`KlSPComp`, relating syntactic oracle substitution to semantic composition
([`PkgEval`](../Bridge/PkgEval.lean)), and relates parallel composition and linking of deep
packages to the symmetric monoidal structure ([`MonoidalBridge`](../Bridge/MonoidalBridge.lean)).

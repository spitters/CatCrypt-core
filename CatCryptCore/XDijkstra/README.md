# XDijkstra: a graded Dijkstra-monad kernel

`CatCryptCore/XDijkstra/` is a weakest-precondition kernel in the style of Lean's `Std.Do`. A
program is observed as a monotone predicate transformer, and a Hoare triple states that a
precondition entails the weakest precondition of a postcondition. The kernel adds four things that
a `Std.Do` triple does not state: a grade (a cost or an error bound in an additive monoid, stored in
the transformer and added under sequencing), a separating product on assertions with a frame rule,
relational triples over the product of two transformers with a coupling relation for probability
distributions, and transfer of triples along a monad morphism between different effect shapes. The
declarations are in the namespace `CatCrypt.XDijkstra`; [`Demo.lean`](Demo.lean) has one short
example per feature. The comparison with `mvcgen`, the module list and the construction of new
instances are in [REFERENCE.md](REFERENCE.md).

## Main results

The kernel is stated twice: over an arbitrary ordered assertion type ([`XPredCore`](XPredCore.lean)),
and at a post-shape in the manner of `Std.Do` ([`XPostShape`](XPostShape.lean)); the two are
equivalent ([`XPredTrans.equivCore`](XPostShape.lean)).

- Sequencing adds grades: a triple for `x` and one for `y` give a triple for `x` followed by `y`
  at the sum of the grades ([`xseq_triple`](XPostShape.lean)), also over arbitrary assertions.
- Triples are closed under frames: a separating conjunct that the program does not touch is
  preserved ([`xframe`](XPostShape.lean)).
- Relational triples compose along sequencing ([`xrel_seq`](XPostShape.lean)); on `PMF` a
  relational triple is a coupling ([`XRelatorPMF.lean`](XRelatorPMF.lean)).
- A morphism of monads transfers triples from the source to the target
  ([`xwp_morphism`](XPostShape.lean)).

## Graded monads and the two instances

A program monad that adds grades under `bind` is a family indexed by the grade. The class
`GradedMonad` ([`GradedDo`](GradedDo.lean)) has a return at grade `0` and a bind that takes grades
`g` and `h` to `g + h`, in the sense of Katsumata and of Orchard and Petricek; the block notation
`gdo` expands to its bind.

`CostM σ n`, a state monad with a tick counter bounded by `n`, is a graded monad whose observation
has the bound as grade. A triple with grade bound `n` means that the result satisfies the
postcondition and the run takes at most `n` ticks ([`CostM.sound`](XCostMonad.lean)). The arrows
into `CostM σ n` are the arrows of the unbounded tick monad of cost at most `n`
([`costBoundedEquiv`](XCostMonadModel.lean)).

`ErrM ε`, the sub-distributions that fail with weight at most `ε`, is a graded monad over the
failure weight. The failure weight of a bind is at most the sum of the bounds of the head and of
the continuations, the union bound ([`sdistr_bind_none_le`](XErrMonad.lean)). A triple with
postcondition `Q` and grade `b` says that every value of nonzero weight satisfies `Q` and that the
failure weight is at most `b` ([`ErrM.sound`](XErrMonad.lean)).

## Relational layer

The directory [`Rel/`](Rel) grades the relational triples over `PMF` and the sub-distribution
monad. `XRelTripleQ0 ε R m₁ m₂` couples two computations up to the error `ε`, errors add under
sequencing, and at error zero the triple is a coupling of `PMF`. At equality the coupling is a
statistical-distance bound on `SDistr`. Over a chain of games the
advantage obeys the triangle inequality ([`advChain_triangle`](XAdvantageHybrid.lean)), and a
hybrid argument of `n` hops is a chain of `n` couplings
([`XLargeReduction.lean`](Rel/XLargeReduction.lean)).

## Relation to `Std.WP`

`Std.WP` observes a monad by transformers over complete lattices. The kernel asks for a preorder
only, so an observation may take assertions that do not form a lattice, such as the effects of a
quantum instrument monad in the Löwner order. A `WPMonad` instance is an observation of the kernel
at the trivial grade ([`XCoreWP.ofWPMonad`](XStdWP.lean)), and conversely an observation whose
order agrees with the lattice order is a `WPMonad` instance
([`XCoreWP.toWPMonad`](XStdWP.lean)); weakest preconditions and triples agree under both
constructions ([`triple_iff_xcoreTriple`](XStdWP.lean)).

## Tactics

`xmvcgen`, `xmvcgen_ctl` and `xmvcgen!` reduce a triple to an entailment in the carrier or an
inequality between grades; the relational tactics `relmvcgen` and `advmvcgen` do the same for
couplings and advantage chains. The attribute `@[xspec]` registers reduction lemmas of new
operations.

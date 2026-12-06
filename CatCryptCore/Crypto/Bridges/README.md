# Separation logic for stateful programs

A monad with a weakest precondition on predicates of total states has a separation logic over the
heap propositions of [Iris-Lean](https://github.com/leanprover-community/iris-lean). The weakest
precondition is lifted to partial states and closed under frames, in the frame-quantified style of
Yang and O'Hearn, and the result satisfies the frame rule for every program
([`ownFWP_frame`](IrisBridge/OwnWP.lean)). This applies to `StateT` over any such monad and to free
monads of a polynomial functor through a handler ([instances](IrisBridge/OwnWPInstances.lean)).

## The heap of `SPComp`

The heaps of the program monad, partial finite maps, embed into the classical state model of
Iris-Lean, with disjoint union of heaps as the composition of states
([heap algebra](IrisBridge/HeapAlgebra.lean)). The embedding of a heap predicate is a homomorphism for
separating conjunction, and typed points-to assertions are defined on Iris states
([embedding](IrisBridge/Embedding.lean)). A weakest-precondition calculus parametric in a complete
bunched implication logic has Hoare triples whose rules for `pure`, `bind`, consequence and frame
reduce a triple to entailments discharged in the Iris proof mode
([calculus over a BI](IrisBridge/WPMonadBI.lean)).

## Separation logic and refinement

For `SPComp` the construction gives the weakest precondition [`slWP`](IrisBridge/SLWP.lean), whose
frame rule [`slWP_frame`](IrisBridge/SLWP.lean) holds for every computation. It is of partial
correctness: it constrains the outcomes in the support. Its total variant excludes failure
([`slWPTotal_noFail`](IrisBridge/SLWP.lean)).

The separating refinement [`swrp`](IrisBridge/SepWRP.lean) composes with frames
([`swrp_frame`](IrisBridge/SepWRP.lean)). At return relations that do not read the heap, closed
separating refinement is refinement in the sense of
[refinement-wp](https://github.com/spitters/refinement-wp)
([`emp_entails_swrp_iff_refines`](IrisBridge/SepWRP.lean)), and at persistent concretizations `swrp`
entails `wrp` ([`swrp_entails_wrp`](IrisBridge/SepWRP.lean)). Refinement between programs of
different languages is described in the [refinement README](../../Refinement/README.md).

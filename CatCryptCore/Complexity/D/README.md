# D: a deep call-by-value language with intrinsic cost

D is a typed call-by-value λ-calculus embedded in Lean, whose terms carry their own cost. A Lean
function carries no cost of its own, so a time measure on `SPComp` arrows collapses to query cost.
In D the cost of a program is the number of evaluation steps of its term. The cost model follows
the weak call-by-value λ-calculus L of Forster and Kunze
([ITP 2019](https://doi.org/10.4230/LIPIcs.ITP.2019.17)), in which time is the number of β-steps;
Forster, Kunze and Roth show that this measure is polynomially related to Turing-machine time
([POPL 2020](https://doi.org/10.1145/3371095)). D counts β-steps in the same way and adds
branches and effect nodes (`sample`, `get`, `set`, `query`) at one step each, and primitive
operations at the cost `Prim.cost`. Operations on `Bool` and on fixed-width words cost one step.
Operations on `ℕ` are charged by the bit length of their arguments, the logarithmic cost
criterion of Cook and Reckhow, under which RAM time and Turing-machine time are polynomially
related; unit cost on unbounded integers would decide PSPACE in polynomial time (Hartmanis and
Simon). The constructs, the cost lemmas and the interpretations are in
[REFERENCE.md](REFERENCE.md).

## Language

[`Tree`](Tree.lean) has the finite ground types and the effect trees `CTree`, whose cost is the
worst case over the branches and whose meaning is an `SPComp` computation. [`Syntax`](Syntax.lean)
has the intrinsically typed terms `Tm Γ τ` over de Bruijn variables, with dependent products and
sums over finite ground indices, stores, and inductive and indexed inductive types. Recursion is
structural, so every term denotes a total function. [`Semantics`](Semantics.lean) has the
evaluator, which places a tick at every step, the denotation, and the logical relation `ValRel`;
the evaluator and the denotation give related trees in related environments
([`Tm.interp_rel`](Semantics.lean)), and at first-order types the evaluator with its ticks erased
is the denotation. [`Cost`](Cost.lean) has the cost of terms
and its compositionality: an application costs the function, the argument, one β-step and the body,
and a left fold or `iter` costs at most the number of iterations times one plus the cost of one
application.

## Reflection and time certificates

The command `reflect_d f` ([`Reflect`](Reflect.lean)) extracts a Lean definition `f` into a D term
`f.d` and proves its denotation theorem, so that a bound on the cost of `f.d` is a time bound for
`f`; the certificate is a derivation of judgements assembled by the command and checked by the
kernel, in the manner of the certifying extraction of Forster and Kunze. The fragment covers
`ℕ`, `Bool`, words, products, sums, lists, structural recursion, `pure`, `bind`, sampling from
finite ground types and heap access.

[`Translate`](Translate.lean) reads a term as a costed tree whose time is the cost of the term and
which simulates the evaluation tree at factor 1.
[`TranslateDt`](TranslateDt.lean) has the charges that `derive_timed` assigns to a term and their
soundness theorem ([`Tm.dt_timedSim`](TranslateDt.lean)). With [`LinkDt`](LinkDt.lean) and
[`TimedLink`](TimedLink.lean), the time certificate of a definition reduces to the comparison of
two costed trees of the same shape ([`Tm.timedSim_of_costLe`](LinkDt.lean)).

## Time admissibility and asymptotic security

[`TimeAdm`](TimeAdm.lean) charges the time of a distinguisher in this cost model. A Kleisli arrow
on first-order types is admissible at time `n` when a closed D term evaluates to a closure whose
application to every input costs at most `n` steps and means the arrow. The laws of the class hold
in graded form: `pure` at time 1, bind at the sum of the times plus 3, the coproduct at the
maximum plus 2. The computational distance over the distinguishers admissible at time `t` is a
pseudometric with the composition bounds that these laws give. [`Size`](Size.lean) adds a bound on
the size of the realizing term, since a branch over a finite ground type can tabulate a map at one
step. [`Asymptotic`](Asymptotic.lean) defines polynomial-time families, time reductions and
asymptotic security, and proves that a polynomial-time reduction preserves polynomial time
and carries a concrete reduction to asymptotic security
([`asymSecure_of_reduction`](Asymptotic.lean)). The relation to the other cost classes is in
[Complexity.md](../../Crypto/Complexity.md).

## Interpretation in the Diller–Nahm category and the polynomial model

The charges of D are interpreted in the Diller–Nahm category of [containers](../../Container/README.md).
Substitution of a certified callee is simulated by the charges of the caller at the entry of the
callee; a pure term is a morphism whose backward map sends a data token to its demand
([`DillerNahm.lean`](DillerNahm.lean)); the hereditary objects, call
demands, open trees and price-soundness in the sense of Danner, Licata and Ramyaa extend the
interpretation to higher types ([`DNHered.lean`](DNHered.lean), [`Tm.priceHom`](PriceSound.lean)).
[`PolyModel`](PolyModel.lean) makes the codes of D universes of the polynomial model of type
theory; the values of inductive types are W-types, and a function type translates to a costed
function of the Diller–Nahm model.

## Free theorems

The results of this section, grouped by what they say about cryptographic code, are in
[PARAMETRICITY.md](PARAMETRICITY.md).

[`RGraphInterp`](RGraphInterp.lean) proves the abstraction theorem with cost: a base relation on
the finite ground types extends to every type, and a term that respects it gives related values at
equal cost ([`Tm.abstraction_cost`](RGraphInterp.lean)). The tactic `resp_b` proves that a concrete
term respects a base relation, and the command `free_theorem` states the consequence as
non-interference, as commutation with a group homomorphism, or as representation independence.
For the relation that is total at the secret types, a respecting term has equal cost on two
environments that differ only in the secret and equal
trees at a public result type ([`Tm.free_noninterference`](FreeNI.lean)). For the graph of a group
homomorphism, generic group algorithms commute with it at equal cost
([`GenericGroup.lean`](GenericGroup.lean)). The Montgomery ladder and x-only doubling on
Curve25519 run in time independent of the secret field elements ([`ladderT_ni`](FreeThmApps.lean)).

Further instances of the abstraction theorem treat other primitives as abstract types, each at equal
cost. A generic ring algorithm commutes with ring homomorphisms ([`ring_commute`](RingFree.lean)),
so Horner evaluation commutes with reduction modulo `q`; a generic field algorithm commutes with
injective field homomorphisms ([`field_commute`](FieldFree.lean)); a generic bilinear-group
algorithm gives the same answer on the images of its inputs, so the pairing-product check of KZG
and BLS has the same result and cost on two representations of the groups
([`checkT_commute`](PairingFree.lean)). A generic algorithm over a group with a scalar action is
algebraic in the sense of Fuchsbauer, Kiltz and Loss: its output is the combination of its inputs
with coefficients that a run on formal sums computes ([`agm_repr_of_generic`](AGMFree.lean)). A
term that respects the secret relation is constant time ([`IsConstantTime.of_respB`](ConstTime.lean)).

Oracles enter in two ways. An oracle given as a function variable is related to another oracle by
a relation of the answers, and a respecting term gives related trees at equal cost
([`oracle_free`](OracleFree.lean)); an oracle behind query nodes is changed by the adversary rule
of relational Hoare logic, for oracles whose answers are coupled under an invariant of the two heaps
([`oracle_commute`](OracleFree.lean)). A black-box reduction costs at most its cost against the
query node plus the number of calls times the cost of the adversary
([`blackBox_free`](BlackBoxFree.lean)). Relating query nodes at related questions, not only at
equal ones, gives the adaptive forms: a simulator that forwards secret values to an ideal
functionality behaves the same at every message ([`message_freeQ`](QueryFree.lean)), and an
adaptive generic adversary is algebraic ([`agm_adaptive_of_generic`](QueryFree.lean)). For an
oracle that keeps its own record of earlier answers, the invariant is restricted to the locations of
that record ([`adaptive_freeL`](QueryFree.lean)). The adaptive statement yields the bound of the
MAC\_n scheme with a helper oracle for every generic adversary
([`macN_sufCmvaHelp_generic_le`](../../Crypto/KVAC/MacNHelpAGMAdaptiveBound.lean)).

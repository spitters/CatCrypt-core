# Parametricity of cryptographic algorithms

An algorithm written in D without access to the representation of its inputs behaves the same on
every representation that a relation identifies, and it costs the same. This is the abstraction
theorem of Reynolds and Wadler with a cost component ([`Tm.abstraction_cost`](RGraphInterp.lean)).
It gives three kinds of statements about cryptographic code: independence of a secret, independence
of a representation, and structure of the output of an adversary. Each is an instance of the
theorem for a base relation on the finite ground types, with the term required to respect it by
the tactic `resp_b`; the command `free_theorem` states the consequence.

## Independence of a secret

With the relation that is total at the secret types, a respecting term has equal cost on two
environments that differ only in the secret, and equal trees at a public result type
([`Tm.free_noninterference`](FreeNI.lean), [`Tm.cost_eq_of_secret`](FreeNI.lean)). A term that
respects the secret relation is constant time ([`IsConstantTime.of_respB`](ConstTime.lean)).
The cost of the Montgomery ladder and of x-only doubling on Curve25519 does not depend on the
secret field elements ([`ladderT_cost_secret`](FreeThmApps.lean),
[`xdblT_cost_secret`](FreeThmApps.lean)).

## Independence of a representation

A generic group algorithm commutes with a group homomorphism at equal cost
([`hom_commute`](GenericGroup.lean)), and with an isomorphism ([`iso_commute`](GenericGroup.lean)).
The same holds for ring algorithms and ring homomorphisms ([`ring_commute`](RingFree.lean)), so
Horner evaluation commutes with reduction modulo `q` ([`hornerT_commute`](RingFree.lean)); for
field algorithms and injective field homomorphisms ([`field_commute`](FieldFree.lean)); and for
bilinear-group algorithms, whose answer is the same on the images of the inputs
([`pair_commute`](PairingFree.lean)). The pairing-product check of KZG and BLS has the same
result and cost on two representations of the groups ([`checkT_commute`](PairingFree.lean)).

The library [Transfer](https://github.com/spitters/ParamTransfer) treats the complementary case:
a representation relation registered once (`ℤ` and `ZMod p`, `ℕ` and its
binary encoding) transfers statements and terms across the relation, and each step is a
kernel-checked proof term.

## Structure of the output of an adversary

A generic algorithm over a group with a scalar action is algebraic in the sense of Fuchsbauer,
Kiltz and Loss: its output is a combination of its inputs with coefficients that a run on formal
sums computes ([`agm_repr_of_generic`](AGMFree.lean)). For an adversary that queries an oracle
whose answers are group elements, the same holds adaptively
([`agm_adaptive_of_generic`](QueryFree.lean)). Query nodes are related at related questions, not
only at equal ones, which gives the adaptive forms; a simulator that forwards secret values to an
ideal functionality behaves the same at every message ([`message_freeQ`](QueryFree.lean)).
For an oracle that keeps a record of its earlier answers, the invariant on the two heaps is
restricted to the locations of that record ([`adaptive_freeL`](QueryFree.lean)). The adaptive
statement gives the bound of the MAC\_n scheme with a helper oracle for every generic adversary
([`macN_sufCmvaHelp_generic_le`](../../Crypto/KVAC/MacNHelpAGMAdaptiveBound.lean)).

## Oracles and black boxes

An oracle given as a function variable is related to another oracle by a relation of the answers
([`oracle_free`](OracleFree.lean)); an oracle behind query nodes is changed by the adversary rule
of relational Hoare logic, under an invariant of the two heaps
([`oracle_commute`](OracleFree.lean)). A black-box reduction costs at most its cost against the
query node plus the number of calls times the cost of the adversary
([`blackBox_free`](BlackBoxFree.lean)).

The language, its cost model and the other results about D are in [README.md](README.md).

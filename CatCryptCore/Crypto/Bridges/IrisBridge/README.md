# Iris bridge

The bridge connects the program logics of CatCrypt to the separation logic of
[Iris](https://iris-project.org) (R. Jung et al., *Iris from the ground up*, JFP 2018) as
implemented in [Iris-Lean](https://github.com/leanprover-community/iris-lean). Assertions are
propositions of a bunched-implication logic, a weakest precondition satisfies the frame rule, and
verification conditions are entailments proved in the Iris proof mode. The first part covers
classical programs over heaps, the second quantum programs over partial states.

## Classical programs

A monad with a weakest precondition on predicates of total states has an ownership-lifted weakest
precondition over the classical heap propositions of Iris-Lean, closed under frames in the
frame-quantified style of H. Yang and P. O'Hearn (*A Semantic Basis for Local Reasoning*, FoSSaCS
2002). At it every program frames every resource ([`ownFWP_frame`](OwnWP.lean)), and it applies to
free monads of a polynomial functor through a handler ([instances](OwnWPInstances.lean)).

The heaps of the program monad embed into the Iris state model with disjoint union as composition
([`toIState_union`](HeapAlgebra.lean)), and the embedding of a heap predicate is a homomorphism
for separating conjunction ([`embed_hSep`](Embedding.lean)). The weakest precondition
[`slWP`](SLWP.lean) of the program monad satisfies the frame rule for every computation
([`slWP_frame`](SLWP.lean)), with a total variant that excludes failure
([`slWPTotal_noFail`](SLWP.lean)). A calculus parametric in a complete bunched-implication logic
has Hoare triples with rules for `pure`, `bind`, consequence and frame
([`WPMonadBI`](WPMonadBI.lean)). The separating refinement weakest precondition
([`swrp`](SepWRP.lean)) is the refinement weakest precondition of
[refinement-wp](https://github.com/spitters/refinement-wp) with the residual of the separating
conjunction in place of the implication; it composes with frames
([`swrp_frame`](SepWRP.lean)) and, at return relations that do not read the heap, closed
refinement is refinement in the sense of refinement-wp
([`emp_entails_swrp_iff_refines`](SepWRP.lean)).

## Quantum separation logic

The product separating conjunction of quantum separation logic (L. Zhou, G. Barthe, J. Hsu,
M. Ying, N. Yu, LICS 2021) splits a state on a composite register into a Kronecker product of
positive semidefinite states. It is commutative and associative up to reindexing of dimensions
([`qSep_comm`](QuantumSep.lean), [`qSep_assoc`](QuantumSep.lean)). A local instrument updates its
own factor and leaves the other untouched ([`qSep_localOp₁`](QuantumSep.lean)), and measuring a
factor of a product collapses it without disturbing the rest
([`qSep_measure_collapse`](QuantumSep.lean)). The matching Hoare triple over state predicates has
a frame rule and a tensor rule without a closure condition on the frame
([`sepTriple_frame`](../../../Quantum/SepTriple.lean),
[`sepTriple_tensor`](../../../Quantum/SepTriple.lean)).

### Partial states and their camera

A partial state on a register set is a matrix indexed by the basis labels of its qubits. The
Kronecker product of states on disjoint registers is positive semidefinite and multiplies traces
([`kronU_posSemidef`](QuantumRegState.lean), [`trace_kronU`](QuantumRegState.lean)), and the
product separating conjunction on partial states is `qSep` after reindexing
([`sepU_iff_qSep`](QuantumRegState.lean)). Unit-trace partial states form a camera whose
composition is the Kronecker product on disjoint registers and invalid otherwise, so that
ownership of a product state on disjoint registers is the separating conjunction of the two
ownerships, in Iris-Lean's uniform predicates ([`ownM_kronU`](QuantumRegBI.lean)) and in the
global resource logic ([`qown_kronU`](QuantumRegBI.lean)).

### Path-wise weakest precondition

A quantum program is read path by path: a gate maps the current state by its unitary branch, a
measurement continues separately on the two projected states, and `bind` substitutes at the
leaves ([`pathOuts_bind`](QuantumPathWP.lean)). The weakest precondition
[`qwp`](QuantumPathWP.lean) holds of a resource when every path from every completion to a full
state, with nonzero output trace, ends in a state that keeps the completion and satisfies the
postcondition. On embedded state predicates the triple holds exactly when the path triple holds on
product inputs with every frame on the complementary register
([`qslTriple_embed_iff_frame_pathTriple`](QuantumPathWP.lean)). It yields the `sepTriple` of the
denotation ([`sepTriple_denote_of_qslTriple`](QuantumPathWP.lean)); with support assertions of
projectors it is partial correctness in the sense of M. Ying (*Floyd–Hoare Logic for Quantum
Programs*, TOPLAS 2011) ([`qPartial_denote_of_qslTriple`](QuantumPathWP.lean)).

The same weakest precondition is defined over the global resource logic of any functor list that
contains the camera ([`qwpI`](QuantumPathWPIProp.lean)), and a triple there gives the triple over
the partial-state camera ([`qslTriple_of_qslTripleI`](QuantumPathWPIProp.lean)). Uniform predicates
over a unital camera form a complete lattice of separating assertions, so the frame closure of
refinement-wp applies, and the path weakest precondition is the frame closure of its form on full
states ([`qwpOf_eq_fwp`](UPredFrameClosure.lean)); its frame rule follows from the generic frame
law ([`qwpOf_frame_of_fwp`](UPredFrameClosure.lean)).

### Error credits

The error credits of Eris (A. Aguirre et al., ICFP 2024) are a splittable, spendable budget of
nonnegative reals with an authoritative supply ([`ec_split`](ErrorCredit.lean),
[`ec_decrease_supply`](ErrorCredit.lean)). In the quantum setting they pay for discarded
probability mass. An observation whose outcome is `(1 - ε)`-certain discards at most `ε` of the
mass ([`obsDeficit_le`](GentleCredit.lean)), sequential observations add their deficits
([`obsDeficit_seq`](GentleCredit.lean)), observing one factor of a product leaves the frame exactly
intact ([`gentle_local_frame`](GentleCredit.lean)), and spent credits cover the discarded mass
([`ec_pay_observation`](GentleCredit.lean)).

The credit-carrying weakest precondition [`qwpE`](QuantumPathCredits.lean) splits the credits of
a measurement between its two outcomes in proportion to the branch traces. One credit proves the
weakest precondition of every program ([`ec_one_qwpE`](QuantumPathCredits.lean)), and the mass on
outcomes satisfying a predicate is at least one minus the credits owned
([`qwpEH_adequacy`](QuantumPathCredits.lean)). Ownership of `ε` credits and of the full register
gives the total-correctness triple `{(1 - ε) · I} denote p {1_Φ}`
([`qTotal_of_qwpE`](QuantumPathCredits.lean)). Restricting frames to those that hold no
authoritative credit supply lets a measurement hand each branch more credits than are owned, as
long as the trace-weighted average is at most the credits owned
([`qwpS_meas`](QuantumPathCreditsBI.lean), [`qTotal_of_qwpS`](QuantumPathCreditsBI.lean)).

### Effects and duality of the triples

Quantum predicates are effects, and the Löwner order against the weakest precondition of an
instrument relates the three Hoare triples of Ying. The upper-bound and total-correctness triples
hold together exactly when the precondition is the weakest precondition
([`qHoare_and_qTotal_iff`](../../../Quantum/QHLDuality.lean)); partial correctness is the
upper-bound triple at the orthosupplements
([`qPartial_iff_qHoare_orthosupp`](../../../Quantum/QHLDuality.lean)); for a trace-preserving
instrument total and partial correctness coincide
([`qTotal_iff_qPartial_of_tp`](../../../Quantum/QHLDuality.lean)). Effects form an effect module
under guarded addition, in which `E ⊞ E` is defined exactly when `E` is below half the identity
([`orth_self_iff`](../../../Quantum/EffectModule.lean)), and the Heisenberg dual of a channel is a
morphism of effect modules ([`wpQ_isEffectModuleHom`](../../../Quantum/EffectModule.lean)).

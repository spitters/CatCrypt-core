# Time certificates and complexity

A concrete security theorem bounds the advantage of every adversary `A` by advantages of explicit
reductions `B A`; it says something about efficient adversaries only if `B A` runs in time close
to that of `A`. Every reduction and every simulator therefore carries a time certificate, in the
form of the cost judgment of EasyCrypt (Barbosa et al., CCS 2021):

- a costed form `B.timed`, a program in which each node also carries the cost of computing the
  next one;
- an erasure theorem `B.erase_timed`, checked by the kernel, stating that removing the costs
  gives `B`;
- a time theorem bounding the time of the costed form by the time of the costed adversary plus a
  constant. A simulator bounds each step by `a + b·Φ(s)` for a potential `Φ` on its state that
  each event `e` raises by at most `c·|e|`, so that its time is polynomial in the number of
  activations and in its import, the notion of polynomial time of universal composability
  (Canetti); a constant, `a + b·i` at activation `i` and `b·|e|` are instances.

The erasure theorem makes each certificate a statement about the named program, the property that
calf (Niu, Sterling, Grodin and Harper, POPL 2022) obtains from its extensional phase. The
conventions, the laws of the costed trees and the comparison with other cost analyses are in the
[concrete-security guide](../Crypto/ConcreteSecurity.md).

## A cost translation proved sound once

`derive_timed` and `derive_reduction` translate a program into its costed form by a
call-by-value translation: a function type `A → B` becomes `A → ℕ × B̂`, a closure carries the
cost of its body, and an effect tree carries the cost of each step as a tick. An operation
without a registered price is refused, never priced at zero. A condition is charged the cost of
the procedure that decides it, and an instance method is a cost companion of its class argument.

On the deep language [`D`](D/README.md), whose cost model is that of the weak call-by-value
λ-calculus L of Forster and Kunze (ITP 2019), reasonable for time (Forster, Kunze and Roth,
POPL 2020), the same charges form a translation `Tm.dt` of terms. For every term of the fragment,
`D`'s step count is at most the derived time plus an allowance fixed by the syntax
([`Tm.dt_timedSim`, `Tm.cost_le_dt`](D/TranslateDt.lean)), and erasing the costs gives the
term's denotation ([`Tm.dt_erase`](D/TranslateDt.lean)); the cost reading of `D`'s trees is a
morphism of trees ([`CTree.costTree_bind`](D/Translate.lean)). A reduction valued in
distributions is reflected into an oracle tree whose output distribution is the reduction's,
checked by the kernel ([`DerivePMF`](../Tactics/DerivePMF.lean)).

## Time bounds as charge folds

Sampling programs, oracle adversaries, oracle programs, quantum instruments and QROM circuits are
free monads of polynomial functors with tick operations, and the time bound of each is the bound
on the worst-case charge fold of PolyFun over its tree ([`TimeBoundCharge`](TimeBoundCharge.lean)):
for oracle adversaries
([`OracleAdv.Timed.timeBound_iff_wpFold_charge`](../Crypto/OracleAdversaryFree.lean)),
computation trees ([`SPTree.Timed.timeBound_iff_wpFold_chargeUnder`](../Core/SPTreeTimedFree.lean)),
oracle programs
([`OracleProg.Timed.timeBound_iff_wpFold_charge`](../Crypto/Signatures/OracleProgTimedFree.lean)),
quantum instruments ([`QInstrT.timeBound_iff_wpFold_charge`](../Quantum/QTreeKindFree.lean)) and
QROM circuits ([`QAdvT.timeBound_iff_wpFold_charge`](../Quantum/QROM/QAdvTreeKindFree.lean)).
At a sampling node the fold ranges over the support of the distribution only: it is the charge
fold of the program restricted along the inclusion of the sub-container of allowed answers
([`wpFold_chargeUnder_eq_restrict`](../ForMathlib/PFunctorRestrict.lean)).

Along this translation, substitution and simulation of an oracle adversary are interpretations by
handlers ([`OracleAdv.toFreeM_subst`, `OracleAdv.toFreeM_simulate`](../Crypto/OracleAdversaryFreeBridge.lean)),
and a query bound is the same fold at the query charge
([`OracleAdv.isQueryBoundBy_iff_wpFold_charge`](../Crypto/OracleAdversaryFreeBridge.lean)).
EasyCrypt's rule for a program run against oracle implementations, its own time plus its queries
times the cost of one answer, is the transfer of a charge bound along a handler
([`wpFold_chargeUnder_liftM_le`](../ForMathlib/PFunctorChargeVec.lean),
[`OracleAdv.Timed.timeBound_simulate`](../Crypto/OracleAdversaryTimed.lean)). A circuit-valued
or package-valued adversary is priced as a program run by a handler
([`HandlerCost`](HandlerCost.lean)).

## Query counts and provenance

A query bound is a bound on the cost fold of the adversary's tree at a charge, and per-oracle
counts, total counts and provenance are charges
([`OracleAdv.isQueryBoundBy_iff_cost_le`](../Crypto/OracleQueryVec.lean)). The query profile of
an adversary is the set of pairs of a multiset of queries and a result over its paths; at
nonempty answer types these notions are its evaluations
([`OracleAdv.isQueryBoundBy_iff_profile`, `OracleAdv.mayOnlyCall_iff_profile`, `OracleAdv.cost_eq_iSup_profile`](../Crypto/OracleProfile.lean)).
The profile of a simulation and of a substitution is computed from the traces
([`OracleAdv.mem_profile_simulate_iff`, `OracleAdv.mem_profile_subst_iff`](../Crypto/OracleProfile.lean)),
and when each program asks a fixed multiset of queries for each answer it is the Diller–Nahm
composite ([`OracleAdv.profile_subst_of_demand`](../Crypto/OracleProfile.lean)). The
budget-passing fold `Within` has an equation at every constructor and at `bind`
([`OracleAdv.within_bind`, `OracleAdv.isQueryBoundBy_iff_within`](../Crypto/OracleProfile.lean)).
The tactics `query_bound` and `query_fold` close query bounds
([`QueryBound`](../Tactics/QueryBound.lean), [`QueryFold`](../Tactics/QueryFold.lean)).

## Composition by use counts

A certificate is a vector bound with one component for each resource of a program: its own
ticks, each adversary, each oracle and each certified callee. Implementing a resource by a
certified program composes the bounds as morphisms of the Diller–Nahm category of containers
(Moss and von Glehn, LICS 2018): uses multiply, and the cost of a composite is `c₂ + n₂·c₁`
([`useBound_liftM`, `useBound_liftM_clocked`](../Container/DNCert.lean),
[`Clocked.toDN_comp`](../Container/DillerNahm.lean)). The derivation tactics use a certified
callee through its certificate instead of deriving it again at each call site
([`DeriveReduction`](../Tactics/DeriveReduction.lean)). The category and the logic over it are
described in the [containers README](../Container/README.md); the expected cost of retry loops,
with the geometric-retry bound, is in [`ExpectedCost`](../Unary/ExpectedCost.lean).

## Time of UC reductions

The joint run and the view of a strategy against a reactive system have costed forms, and so do
the environment reductions `envReduction` and `sysEnvTree`. Their time is the time of the
environment, the graded step bounds of the strategy and of the system over its activations, the
reset to the environment's heap and a constant per activation
([`envReduction.tree.timeBound_timed`](../Crypto/UCConcreteTimed.lean),
[`sysEnvTree.timeBound_timed`](../Crypto/UCPullbackCost.lean)). A costed simulator at other views
has erasure and time bounds
([`Simulator.mono.erase_timed`, `Simulator.mono.timeBound_timed`](../Crypto/UCSimulatorCostMono.lean)).

Realization against environments of bounded time is a relation indexed by budgets: the time of an
activation, the number of activations, the time of the distinguisher and the import. A context
acts on budgets by a monotone affine map: if `X` realizes `Y` at the budget that a context
assigns, the context applied to `X` realizes it applied to `Y`, sequentially and in parallel,
classical and quantum
([`realizesTime_map`, `realizes_map_comp`](../Crypto/UCPullbackCost.lean),
[`realizes_par_timed`](../Crypto/UCParallelTimed.lean),
[`QRealizesQB.cascade_timed`](../Quantum/QPullbackCost.lean)). Potential certificates of
simulators ([`PotentialBound`](../Crypto/UCSimulatorCostPot.lean)) compose by the constructors of
a simulator, the potentials adding and the import created between two composed simulators counted
at every activation
([`Simulator.comp.timeBoundPot_timed`](../Crypto/UCSimulatorCostPotComp.lean)); a reduction of an
environment through such a simulator stays within a budget whose import component bounds the
simulator's work
([`MultiHybrid.Timed.potCert_comp_runBound_import`](../Crypto/UCPullbackCostPot.lean)). The
composition laws themselves are described in the [UC document](../Crypto/UC.md).

## Closing bounds

`time_bound`, `derive_time_bound` and [`derive_time_rec`](../Tactics/DeriveTimeRec.lean) close
bounds that stay symbolic in the adversary's time and query counts, from registered costs and
length bounds; PolyFun's `cost_bound` closes concrete programs over finite answer types; both
prove the same charge-fold predicate. [`derive_simulator`](../Tactics/DeriveSimulator.lean) and
`derive_hybrid_time` assemble the certificate of a simulator from the bounds of its steps.

## Complexity classes of distinguishers

The computational distance of UC emulation is the supremum of the advantages over an
admissibility class of distinguishers. Classes arise from query cost, from total size and from
constant-time shape; the computational distance gives three levels of UC emulation, and the
dummy-adversary and constructive-cryptography equivalences hold at a bounded class. The
definitions and results are described in the
[complexity guide](../Crypto/Complexity.md).

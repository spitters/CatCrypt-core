# Squirrel

Syntax and flow descriptions for the logic of the Squirrel prover (Baelde, Delaune, Jacomme,
Koutsos, Moreau, IEEE S&P 2021; Baelde, Koutsos, Lallemand, LICS 2023).

## Terms and protocols

Messages are name values, data, Booleans, pairs and the empty message ([`Msg`](Syntax.lean)).
A term reads names, function symbols, keyed hashes, pairs, projections, conditionals, equalities,
the input of the current action and variables ([`STm`](Syntax.lean)); its value at a valuation of
the names is given by one equation per constructor ([`STm.eval`](Syntax.lean)), and substitution
of terms for variables commutes with evaluation ([`STm.eval_bind`](Syntax.lean)). A term that
reads no name evaluates independently of the valuation ([`STm.eval_nameFree`](Syntax.lean)). A
protocol assigns a condition and an output to every action instance and fixes a dependency
relation between instances ([`SqProto`](Syntax.lean)).

A history is a list of executed instances with their inputs and outputs, newest first
([`Entry`](History.lean)). Finite disjunctions and conjunctions of terms evaluate to the
disjunction and conjunction of the values ([`STm.isTrue_eval_anyOf`](History.lean),
[`STm.isTrue_eval_conj`](History.lean)).

## Flow descriptions

A flow description ([`FlowDesc`](Flow.lean)) states a protocol once, as roles whose blocks
receive an input, check equalities or search a list (Squirrel's `try find`), log at most one
event and output one term, or a failure output when a check fails. Its protocol
([`FlowDesc.toSq`](Flow.lean)) has one action per block and one per failure output in program
order. When no block reads an earlier input, the condition of a success action holds exactly when
every check of its block holds ([`FlowDesc.toSq_cond_isTrue`](Flow.lean)). A correspondence
between events is a local formula over the histories of that protocol ([`Corr`](Flow.lean)), and
it holds exactly when the event log before the entry satisfies it
([`Corr.comp_iff_log`](Flow.lean)).

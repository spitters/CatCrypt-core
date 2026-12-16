# Free theorems of D: working notes

Internal mechanics for editing the `*Free` modules of this directory.

## Choosing the module

- Cost-equal commutation of a term with a homomorphism (groups, rings, fields, pairings): the
  module of the structure (`GenericGroup`, `RingFree`, `FieldFree`, `PairingFree`). A new
  structure is a record of operations, a context, a `homRel`-style base relation and an
  environment-relatedness lemma; the free theorem is an instance of `Tm.abstraction_cost`.
- Algebraicity: `AGMFree` for the non-adaptive form (queries at equal questions), `QueryFree`
  for an adversary that queries an oracle whose answers are group elements.
- Oracle changes and black boxes: `OracleFree` and `BlackBoxFree`. A relation other than
  equality between the answers of two oracles is available only for an oracle given as a function
  variable.

## Query nodes at related questions

`CTree.Lift` relates two query nodes only at the same question. `QueryFree.LiftQ` relates them at
`B`-related questions and continues at `B`-related answers; the term must satisfy `RespQ`. The
adversary rule `LiftQ.run_rHoare_fam` needs an invariant over a family of relations.

`FamInv` quantifies its `get` and `set` clauses over every heap location, so it cannot hold an
oracle that keeps a record of earlier answers in the heap. `FamInvL` restricts the clauses to a
location set `L` (`LocsIn L t` says that `t` touches only `L`); use `run_rHoare_famL` and
`adaptive_freeL` for such oracles. The bridge to MAC\_n does not need them: it threads the heap
purely and sends every query through a wire of single-element queries (`parse`, with the lemmas
`parse_pushE`, `parse_pushS`, `parse_pop`, `parse_mac`, `parse_verify`, `parse_help`,
`parse_other`), so `adaptive_free` suffices.

## The MAC\_n bridge

`Crypto/KVAC/MacNHelpAGMAdaptive` translates a D tree into an `OracleAdv` (`asm` over an
`Interp` record). `toAdv_asm` says that the translation of a `LiftQ`-related pair of trees is
related, and `Crypto/KVAC/MacNHelpAGMAdaptiveBound` instantiates the bound of
`macN_sufCmvaHelpAGM_le`. Hypotheses of the final theorem: a ring isomorphism of the exponent ring
with `ZMod (q + 1)`, distinct generator and unit, a bound on the MAC commands of the group tree,
and `RespQ` of the tree for every map of the coefficient type. The adversary cannot test group
elements for equality, and `fail` or an unparsed query returns the buffer.

## Editing

`QueryFree` is imported by many modules: add to a new leaf module, not to it. `MacNHelpAGMAdaptive`
holds `liftQ_query_inv`, which belongs in `QueryFree`, and a local copy of the commutative-group
instance of `DetVE`.

# Consensus: Casper FFG over Nakamoto-style proof of stake

`CatCryptCore/Consensus/` formalizes the Casper FFG finality gadget running over a Nakamoto-style
proof-of-stake longest chain. It proves accountable safety of FFG for a fixed and for a changing
validator set. It ports the Coq development PoS-NSB of Thomsen and Spitters [TS21] (chain growth,
chain quality and common prefix for every execution whose lottery satisfies slot conditions) and
adds an honest block near the tip of every honest chain. It bounds the probability that these
properties fail for a random stake-weighted lottery, a keyed hash family and a signature scheme,
for every adversary, with the hash function entering through the collision-resistance advantage of
an explicit collision finder and the signature scheme through the EUF-CMA advantages of explicit
forgers [TS21, Remarks 1 and 2]. FFG over this chain is chain-forming, in agreement, v-valid and
Δ-updated, the last with high probability. The two layers compose in the universally composable
style of Afgjort [DMM+20] and Enig [KNTT22]: PoS-NSB realizes the tree functionality `F_Tree`,
FFG in the `F_Tree`-hybrid model realizes the finality functionality `F_FinTree` with advantage
`0` when the adversarial stake is below one third, and the stacked protocol realizes `F_FinTree`
with the failure bound of the chain layer. The numeric terms are information-theoretic: the
Chernoff-Hoeffding tail on the lottery and the birthday bound on the collision term. The namespace
is `CatCryptCore.Consensus`.

## Accountable safety of Casper FFG

Validators carry natural-number stake, thresholds are stated without division, and the block tree
is any reflexive and transitive ancestor relation. The slashing conditions are E1 (two distinct
votes with the same target epoch) and E2 (a vote surrounding another vote of the same validator)
[BG17, BHK+20].

Two sets each holding at least two thirds of the stake intersect in at least one third of it.
If two checkpoints on conflicting blocks are finalized, the
validators violating E1 or E2 hold at least one third of the stake ([`accountable_safety`](FFG.lean));
the same holds for `k`-finalization (Gasper, Definition 4.3 and Theorem 4.4), with possibly different
`k` for the two checkpoints. Plausible liveness: an
unslashable honest set holding two thirds of the stake, whose votes have sources not above a
justified checkpoint `j`, finalizes a new checkpoint descending from `j` and stays unslashable
([`plausible_liveness`](FFG.lean)).

With a validator set that changes between epochs, a link is weighed by the set active at its source
epoch. Let `churn` be the stake not held throughout the epochs up to the larger finalized epoch `E`.
Two conflicting finalized checkpoints give `W_stable ≤ 3 · stake_stable(slashable) + 2 · churn`
([`accountable_safety_dynamic`](FFGDynamic.lean)). With zero churn the fixed-set theorem is
recovered, and the churn is at most the
sum of the per-epoch `ℓ¹` changes of the validator set.

## PoS-NSB: chain growth, chain quality and common prefix

`PoSNSB/` ports the Coq development [PoS-NSB](https://github.com/AU-COBRA/PoS-NSB) of [TS21], a
Nakamoto-style proof of stake in the line of Ouroboros [KRDO17], with the chain properties of
Garay, Kiayias and Leonardos [GKL15]. Each file names the Coq file it ports. The model has blocks,
chains, block trees with an abstract chain-selection rule, honest baking and receiving, a network
with adversarial delays `1` or `2`, and the characteristic string of the lottery. Every reachable
state satisfies the invariant on the execution order, the local states and the message delays
([`Steps.lean`](PoSNSB/Steps.lean)). The theorems take forging freedom and collision freedom of
the broadcast blocks as hypotheses; the probability layer discharges them.

- Chain growth: between two states, the honest tree chain grows by at least the number of slots in
  between with an honest leader ([`ChainGrowth.lean`](PoSNSB/ChainGrowth.lean)), and so do the chains of
  two honest parties.
- Chain quality: if in every long enough interval the slots with an honest leader outnumber those
  with an adversarial leader by `w`, every fragment of an honest party's chain contains at least
  `w - 1` honest blocks ([`ChainQuality.lean`](PoSNSB/ChainQuality.lean)).
- Timed common prefix: the blocks of slot at most `k` of an honest chain form a suffix of every
  later honest chain, unless for some `t₁ ≤ k` and some later slot `t₂` the slots with one honest
  leader in `[t₁ + 1, t₂ - 1)` are at most twice the adversarial slots in `[t₁ + 1, t₂ + 1)`
  ([`CommonPrefix.lean`](PoSNSB/CommonPrefix.lean)).
- An honest block near the tip: if in every interval of at least `d` slots the honest slots
  outnumber the adversarial slots by `w ≥ 2`, the chain of an honest party at slot `t` contains an
  honest block `b` with `t < sl b + d + 2` ([`ChainQualityTip.lean`](PoSNSB/ChainQualityTip.lean)).

## Probability layer

A Hoeffding tail bounds the scores of the slots of an interval.
A lottery electing each slot leader independently violates the slot conditions of the chain
properties with probability at most `slotBound`, a union bound of such tails over the intervals
([`Slots.lean`](PoSNSB/Prob/Slots.lean)). Leader election is stake-weighted: a slot has a
leader with probability `φ`, honest with probability `φ` times the honest stake fraction. The seed
hash is a keyed hash family of CatCrypt under a uniformly random key, and the blocks are signed
with a deterministic signature scheme of CatCrypt.

The real execution with signed blocks coincides with the ideal execution, which is forging free by
construction, until the adversary forges ([`Protocol.lean`](PoSNSB/Prob/Protocol.lean)). Forging
reduces to EUF-CMA ([TS21], Remark 2): for every adversary, the explicit forger runs the execution
with the key of the game and asks the signing oracle for the signatures of the honest blocks
([`Reduction.lean`](PoSNSB/Prob/Reduction.lean)). Collisions reduce to collision resistance
([TS21], Remark 1): the explicit collision finder draws the lottery and the key pairs as its coins
and outputs the encoded inputs of two colliding blocks ([`Collision.lean`](PoSNSB/Prob/Collision.lean)).
A random oracle queried adaptively has a collision among its first `q` queries with probability at
most `q (q - 1) / 2 / |Hash|`.

Security of PoS-NSB: for every adversary, every keyed hash family and every deterministic signature
scheme, chain growth, chain quality, common prefix and an honest block within `d + 2` slots of the
current slot on the chain of every honest party hold for the first `K` phases, except with
probability at most the slot bound plus the collision-resistance advantage of the collision finder
plus the EUF-CMA advantages of the forgers ([`pos_nsb_security`](PoSNSB/Prob.lean)). In the
random-oracle model the collision term is the birthday bound in the number of hash queries
([`ROM.lean`](PoSNSB/Prob/ROM.lean)).

## Finality layer

An execution of the underlying chain is seen through the chain each party selects at each time.
Common prefix, chain growth and chain quality [GKL15] are hypotheses on these traces; the
conclusions are the finality properties of Afgjort [DMM+20] and Enig [KNTT22]. The rule that a
block is final once it is `k` deep is a finality layer on every trace with common prefix `k`
([`Finality.lean`](Finality.lean)). FFG over a chain: if the slashable validators hold less
than one third of the stake, the checkpoints finalized by all parties respect epochs, form a chain
and agree ([`ffg_agreement`](Finality.lean)). A finalized checkpoint is an epoch-boundary checkpoint
of the selected chains of honest validators of stake at least `(2/3 - β) W`, with `β` the
adversarial share ([`FinalityValidity.lean`](FinalityValidity.lean)). After the global stabilization time,
with honest validators holding two thirds of the stake and following the voting schedule, every
honest party holds a finalized epoch-boundary checkpoint of its chain at most `3 E + σ + d + Δ`
slots behind the current slot ([`finality_updated`](FinalityUpdated.lean)); on the real PoS-NSB
execution this fails with probability at most the bound of the chain layer
([`FinalityUpdatedProb.lean`](FinalityUpdatedProb.lean)). Concrete traces satisfy every hypothesis and
finalize a block ([`FinalityExamples.lean`](FinalityExamples.lean)).

## Universally composable stack

Composable treatments of Nakamoto-style ledgers in Canetti's framework [Can01] are those of
Badertscher, Maurer, Tschudi and Zikas [BMTZ17] and Ouroboros Genesis [BGK+18]. The functionalities
here are transparent functionalities in the sense of Afgjort and Enig: the adversary drives every
state change subject to a guard on the trace, and a violated guard explodes the functionality. The
framework is in [`UCTransparent.lean`](../Crypto/UCTransparent.lean), hybrid composition in
[`UCTransparentHybrid.lean`](../Crypto/UCTransparentHybrid.lean), the global clock and Δ-bounded
network of Afgjort in [`UCClockNetwork.lean`](../Crypto/UCClockNetwork.lean), and concrete UC
emulation in [`UCConcrete.lean`](../Crypto/UCConcrete.lean). Corruption is static.

The functionalities are the tree functionality `F_Tree` and the finality functionality `F_FinTree`
of Enig ([`fTree`](UC/FTree.lean), [`finTree`](UC/FTree.lean)). PoS-NSB with signed blocks, run over
the clock-and-network functionality, realizes `F_Tree` with the failure bound of the chain layer
([`chain_realizes`](UC/Chain.lean)). FFG in the `F_Tree`-hybrid model realizes `F_FinTree` with
advantage `0` when the adversarial validators hold less than one third of the stake
([`ffg_realizes`](UC/Finality.lean)). The stack, FFG over PoS-NSB, realizes `F_FinTree` with the
bound of `chain_realizes` ([`stack_realizes`](UC/Stack.lean)). At the lottery parameters of the
example, with the random function on `M` hash values and every deterministic signature scheme, the
stack realizes `F_FinTree` with bound `slotBound + q (q - 1) / 2 / M` for `q = 2 ^ (K + 2)`, which
is below `1` for `M = 4 ^ (K + 5)` ([`LotteryInstance.instance_realizes`](UC/StackExamples.lean)).

In the protocols driven by an environment, the environment supplies honest transactions, phase
entries that select the next adversary of a family by an index, and hash queries, so that the
adversary reacts adaptively. The bounds are stated per environment `Z`: the chain realizes the tree
functionality with bound `posFailE Z` ([`ChainEnvRealize.lean`](UC/ChainEnvRealize.lean)), and the stack
realizes `F_FinTree` with the bound of the chain layer at the environment obtained by running `Z`
with the gadget ([`StackEnv.lean`](UC/StackEnv.lean)).

## Relation to Ethereum

The FFG part corresponds to Gasper [BHK+20], including the dynamic validator set. Condition E2
here requires the surrounded vote to have its source below its target, so the surround condition
of Gasper slashes at least the validators slashed here and accountable safety carries over to it
([`FFG.lean`](FFG.lean)). The chain-selection rule is a parameter of the model; the composed
protocol has the structure of the ebb-and-flow protocols [NTT21], with the longest chain as the
available ledger and the FFG-finalized checkpoints as its finalized prefix [BG17].

## References

- [BG17] Vitalik Buterin and Virgil Griffith. Casper the Friendly Finality Gadget. 2017. arXiv:1710.09437.
- [BGK+18] Christian Badertscher, Peter Gaži, Aggelos Kiayias, Alexander Russell and Vassilis Zikas. Ouroboros Genesis: Composable Proof-of-Stake Blockchains with Dynamic Availability. ACM CCS 2018. doi:10.1145/3243734.3243848.
- [BHK+20] Vitalik Buterin, Diego Hernandez, Thor Kamphefner, Khiem Pham, Zhi Qiao, Danny Ryan, Juhyeok Sin, Ying Wang and Yan X Zhang. Combining GHOST and Casper. 2020. arXiv:2003.03052.
- [BMTZ17] Christian Badertscher, Ueli Maurer, Daniel Tschudi and Vassilis Zikas. Bitcoin as a Transaction Ledger: A Composable Treatment. CRYPTO 2017. doi:10.1007/978-3-319-63688-7_11.
- [Can01] Ran Canetti. Universally Composable Security: A New Paradigm for Cryptographic Protocols. FOCS 2001. doi:10.1109/SFCS.2001.959888.
- [DMM+20] Thomas Dinsdale-Young, Bernardo Magri, Christian Matt, Jesper Buus Nielsen and Daniel Tschudi. Afgjort: A Partially Synchronous Finality Layer for Blockchains. SCN 2020. doi:10.1007/978-3-030-57990-6_2.
- [GKL15] Juan Garay, Aggelos Kiayias and Nikos Leonardos. The Bitcoin Backbone Protocol: Analysis and Applications. EUROCRYPT 2015. doi:10.1007/978-3-662-46803-6_10.
- [KNTT22] Simon Holmgaard Kamp, Jesper Buus Nielsen, Søren Eller Thomsen and Daniel Tschudi. Enig: Player Replaceable Finality Layers with Optimal Validity. 2022.
- [KRDO17] Aggelos Kiayias, Alexander Russell, Bernardo David and Roman Oliynykov. Ouroboros: A Provably Secure Proof-of-Stake Blockchain Protocol. CRYPTO 2017. doi:10.1007/978-3-319-63688-7_12.
- [NTT21] Joachim Neu, Ertem Nusret Tas and David Tse. Ebb-and-Flow Protocols: A Resolution of the Availability-Finality Dilemma. IEEE S&P 2021. doi:10.1109/SP40001.2021.00045. arXiv:2009.04987.
- [TS21] Søren Eller Thomsen and Bas Spitters. Formalizing Nakamoto-Style Proof of Stake. IEEE CSF 2021. doi:10.1109/CSF51468.2021.00042. arXiv:2007.12105.

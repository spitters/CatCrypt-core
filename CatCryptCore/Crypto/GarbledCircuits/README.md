# Half-gates garbling

`CatCryptCore/Crypto/GarbledCircuits/` defines the half-gates garbling scheme of Zahur, Rosulek
and Evans ([Two Halves Make a Whole](https://eprint.iacr.org/2014/756), EUROCRYPT 2015) for
Boolean circuits of XOR and AND gates, with the free-XOR offset of Kolesnikov and Schneider
(ICALP 2008), and proves its correctness and its privacy from circular correlation robustness.
The namespace is `CatCrypt.Crypto.GarbledCircuits`.

## Label operations

A label type carries an XOR, labels `zero` and `one` and a least significant bit. The scheme is
stated for every label type whose operations satisfy the laws [`XorLaws`](HalfGates.lean): XOR
is associative and commutative with unit `zero`, every label is its own inverse, and the least
significant bit maps XOR to Boolean XOR, `zero` to `false` and `one` to `true`. The 128-bit
vectors with bitwise XOR and bit `0` satisfy these laws
([`xorLaws_bitVec128`](HalfGatesWitness.lean)).

## Correctness

For label operations satisfying the laws, every hash, every circuit, every input and all
samples of the offset and of the zero labels, decoding the evaluation of the garbled circuit
on the encoded input gives the plain output of the circuit
([`hgGarble_correct`](HalfGatesScheme.lean)). Wire by wire, the evaluated label of each wire is
the label of its plain value ([`evalRun_garbleRun`](HalfGates.lean)). A garbled circuit produced
by the simulator from an output decodes to that output
([`hgSim_correct`](HalfGatesScheme.lean)). The comparator circuit of Kolesnikov, Sadeghi and
Schneider (CANS 2009), one AND gate per bit, computes `a < b` on two words of `w` bits
([`cmp_plainRun`](HalfGates.lean)).

## Privacy

Privacy is the simulation-based game of Bellare, Hoang and Rogaway
([Foundations of Garbled Circuits](https://eprint.iacr.org/2012/265), CCS 2012): a
distinguisher receives either the garbled circuit with the input labels of a fixed circuit and
input, or the output of a simulator that sees only the plain output. The circuit and the input
are fixed before the garbling (static), and the distinguisher sees one garbling.

The hash `H` is circular correlation robust (Choi, Katz, Kumaresan and Zhou, TCC 2012;
Zahur, Rosulek and Evans, Definition 1) when no oracle adversary distinguishes the oracle
`(x, j, b) ↦ H (x ⊕ Δ) j ⊕ b·Δ` for a uniform offset `Δ` with least significant bit `1` from a
random function; its advantage is [`ccrAdvantage`](../Assumptions/CircularCR.lean). The hash is
a parameter of the standard model, and no random oracle enters.

For label operations satisfying the laws, every hash, every circuit, every input and every
distinguisher, the privacy advantage of half-gates garbling against its simulator is at most
the circular correlation robustness advantage of the explicit reduction `hgCcrRed`, with no
further term ([`hg_prv_le_ccr`](HalfGatesCCR.lean)). The reduction asks two oracle queries per
AND gate, with the distinct tweaks `2k` and `2k + 1` at gate `k`.

In the concrete UC model, where the environment chooses the circuit description, the input is
a fixed function of that description and the ideal functionality hands the simulator the plain
output of the circuit, half-gates garbling emulates the simulated garbling, and the bound for
adversary `A` and environment `Z` is the circular correlation robustness advantage of
`hgCcrRed` against the reduction obtained from `A` and `Z`
([`hg_e2e_uc_secure_ccr`](HalfGatesCCR.lean)). The adversary is passive and the protocol has one
session.

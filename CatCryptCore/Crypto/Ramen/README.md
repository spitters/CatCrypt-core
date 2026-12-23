# Distributed point functions

`CatCryptCore/Crypto/Ramen/` defines the tree construction of a distributed point function of
Boyle, Gilboa and Ishai ([Function Secret Sharing: Improvements and
Extensions](https://eprint.iacr.org/2018/707), CCS 2016, Figure 1) and proves its correctness
and the privacy of each key. The namespace is `CatCrypt.Crypto.Ramen.DPF`.

The construction is parametrised by a length-doubling PRG, from a seed to two child seeds and
two control bits, and a conversion PRG from a seed to an output. The domain is the set of bit
strings of a fixed length `n`, read from the root. Seeds lie in an additive group, whose
operation takes the place of the XOR of the paper (the two coincide for vectors over `ZMod 2`),
and outputs lie in an additive group. The dealer generates the two keys for the point function
`α ↦ β` from two root seeds ([`gen`](DPF.lean)).

## Correctness

For every point `α`, every output `β`, all root seeds and every string `x` of the length of
`α`, the outputs of the two parties at `x` sum to `β` if `x = α` and to `0` otherwise
([`eval_add_eval`](DPF.lean)).

## Key privacy

The adversary is one of the two parties, passive, and sees its own key for a point and an output
fixed in advance. The simulated key consists of a uniform root seed and uniform correction words
of the length of the domain.

For every party `b`, point `α`, output `β` and distinguisher `D`, the advantage of `D`
between the key of party `b` and the simulated key is at most the sum, over the `n` levels of
the tree, of the PRG advantages of the explicit reductions `levelRedAt`, plus the conversion-PRG
advantage of the reduction `leafRed`; the bound has no statistical term
([`realKey_advantage_le`](DPF.lean)). For two points of the same length and two outputs, the
advantage between the keys of party `b` for the two point functions is at most the sum of the
two key-privacy bounds ([`realKey_indist`](DPF.lean)).

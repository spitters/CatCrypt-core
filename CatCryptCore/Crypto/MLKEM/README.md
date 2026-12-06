# ML-KEM

ML-KEM is the key-encapsulation mechanism of FIPS 203: the Fujisaki–Okamoto transform with implicit
rejection over a public-key encryption scheme whose security rests on module-LWE. The library states
the scheme over `Z/3329Z`, proves its IND-CCA security against classical adversaries in the random-oracle
model and against quantum adversaries in the quantum random-oracle model, and bounds its correctness
error at the ML-KEM-512 parameters.

## Main theorem

The quantum IND-CCA advantage of the FIPS 203 KEM over the compressed ML-KEM-512 PKE, against every
quantum adversary that queries the hash oracles in superposition and makes classical decapsulation
queries, is at most an expression in the query counts, proved numbers, the correctness error δ of the
scheme and the quantum module-LWE and extended module-LWE advantages of explicit reductions
([`mlkem512_qindcca_fips_two_pow`](MLKEM512QROMNumeric.lean)). The correctness error is a defined
quantity, the expectation over key pairs of the largest decryption-failure probability over messages,
and enters as `√δ` times the query count. With the matrix sampled from the XOF by rejection
(FIPS 203, Algorithm 7) and the noise sampler `PRF_η` modelled as a quantum random oracle, the bound
has the same shape, with a collision term below `2^-136` and the statistical distance between the
rejection-sampled and the uniform matrix, below `2^-170`, added to the module-LWE terms
([`mlkem512_qindcca_prf_two_pow`](CollisionSpreadIdeal.lean)). At `2^30` queries per
round and one decapsulation round, the numeric remainder of each bound is below `1`
([FIPS form](MLKEM512QROMNumericWitness.lean), [PRF form](CollisionSpreadIdealWitness.lean)).

The [proof structure](QROM.md) describes the adversary model, the bound term by term, the game
sequence with the literature of each step, the collision term and the modelled scheme.

## The scheme

The ring `(Z/3329Z)[X]/(X^256 + 1)` of FIPS 203 is defined with Mathlib's `AdjoinRoot`
([ring](Libcrux/RqAlgebra.lean)). The coefficient representation, the layout of the NTT domain as 128
pairs and the round trip of compression are stated against FIPS 203 §4.2.1
([coefficients](Spec/Coeffs.lean)). The number-theoretic transform of FIPS 203 §4.3 is the
length-128 twisted transform at the root `ζ = 17`, applied to the even and odd coefficients, and it
maps the product of the ring to the base multiplication ([NTT](Spec/Ntt.lean)); the generic
negacyclic transforms are in [`Crypto/Lattice/`](../Lattice/NegacyclicTransformGeneric.lean).

The base public-key encryption scheme samples the matrix uniformly and the secret, error and
encryption noise from short distributions; FIPS 203 derives the noise from uniform seeds, so the scheme
takes seed samplers whose pushforward is the short distribution ([MLWE PKE](MLWE_PKE_Scheme.lean)).
The module-LWE assumption follows the EasyCrypt development
[formosa-mlkem](https://github.com/formosa-crypto/formosa-mlkem) ([module-LWE](MLWE.lean)). FIPS 203
K-PKE is this scheme with ciphertexts compressed coefficientwise, and its IND-CPA game is that of the
base scheme at the reduction that compresses the challenge ([compression](CompressedPKE.lean)).

## Classical security and correctness

In the classical random-oracle model, the IND-CCA advantage of the FIPS 203 KEM over the MLWE PKE is
at most eight module-LWE and extended module-LWE advantages of explicit reductions, the correctness
terms of the PKE, the message-space terms and a seed term, through the Fujisaki–Okamoto transforms of
[`Crypto/KEM/`](../KEM/FIPS203Security.lean) ([classical bound](FIPS203FromMLWE.lean)).

The correctness error of ML-KEM-512 with ciphertext compression is at most `2^-80`, by a bound on the
moment-generating function of each coefficient of the compressed noise and a union bound over the 256
coefficients ([correctness error](CorrectnessCompressed512.lean)).

## Incremental encapsulation

The encapsulation of FIPS 203 (Algorithm 17) splits into a step on the matrix and the public-key hash
and a step on the encapsulation-key vector, as in the incremental ML-KEM of the Signal post-quantum
ratchet ([incremental encapsulation](IncrementalEncaps.lean)).

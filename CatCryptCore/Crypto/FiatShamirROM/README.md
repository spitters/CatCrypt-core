# FiatShamirROM: Σ-protocols and the Fiat–Shamir transform

`CatCryptCore/Crypto/FiatShamirROM/` states Σ-protocols and the Fiat–Shamir transform in the
random-oracle model and proves their security with concrete bounds. Every bound holds for every
adversary through an explicit reduction defined in the file, with its running time. The
namespace is `CatCrypt.Crypto.FiatShamirROM`.

The constructions of the CFRG drafts
[draft-irtf-cfrg-sigma-protocols-03](https://datatracker.ietf.org/doc/draft-irtf-cfrg-sigma-protocols/)
and [draft-irtf-cfrg-fiat-shamir-03](https://datatracker.ietf.org/doc/draft-irtf-cfrg-fiat-shamir/)
are proved here; the comparison with the drafts and the extracted implementation of the crate
`sigma-proofs` are described in the
[SigmaProtocol README](../SigmaProtocol/README.md).

## What is proved

| Topic | What is proved |
|---|---|
| Σ-protocols | The interface [`Sigma`](Game.lean) with special soundness, perfect and statistical HVZK, completeness, unique responses and commitment min-entropy; a `Sigma` gives a protocol of `CatCrypt.Examples.Sigma` ([`toSigmaProtocol`](Bridge.lean)) |
| Fiat–Shamir signatures | EUF-CMA in the random-oracle model by the forking lemma ([`fiatShamir_rom_eufcma`](Reduction.lean)), with the signing oracle simulated under statistical HVZK and aborts ([`StatHVZK.lean`](StatHVZK.lean)), straight-line extraction ([`fiatShamir_rom_eufcma_sl`](StraightLineCls.lean)), key recovery ([`KeyRecovery`](KeyRecovery.lean)) and the running times of the reductions ([`Timed`](Timed.lean)) |
| MPC-in-the-head | EUF-CMA of the Fiat–Shamir signatures of MPC-in-the-head proofs with all-but-one opening ([`Params.eufcma_le`](MPCitH.lean)) |
| Linear relations (draft-irtf-cfrg-sigma-protocols-03 §3–4) | The Σ-protocol [`linearSigma`](LinearRelation.lean) is complete, special sound with an explicit extractor and perfectly HVZK, and has unique responses and the commitment bound `1/|Scalar^n|` for injective maps (`1/|Scalar|` for DLEQ); the compact verifier accepts exactly the proofs the batchable verifier accepts; AND composition by concatenation; dlog, DLEQ, Pedersen, Okamoto and ElGamal are instances, and Schnorr ([`schnorrSigma`](Schnorr.lean)) follows from the dlog instance |
| Fiat–Shamir for proofs (both drafts) | With session identifier and statement in the hash: knowledge soundness against adaptively chosen statements, ε(ε/(q+1) − 1/\|Ch\|) ≤ extraction probability, with the extractor's running time ([`ksExtractProb_ge`](NIZK.lean)); zero knowledge within qP·δ + qP·(qH+qP)·γ ([`zkReal_le_zkSim`](NIZK.lean)) |
| Duplex sponge and codecs (draft-irtf-cfrg-fiat-shamir-03 §3–6) | Absorb and squeeze laws, prefix-free transcripts, decoding within 2^-128 of uniform at Ns + 16 bytes, parsing that accepts exactly the serializations and rejects trailing bytes ([`DuplexSponge.lean`](DuplexSponge.lean)) |
| The duplex-sponge transform | Reduced to Fiat–Shamir for proofs with the decoding bias (qH+1)·M/256^L added, against adversaries that query the sponge at arbitrary byte strings, with the reduction's running time ([`dsRawKsExtractProb_ge`](DuplexSpongeRawOracle.lean)); zero knowledge with the oracle keyed by absorbed strings |

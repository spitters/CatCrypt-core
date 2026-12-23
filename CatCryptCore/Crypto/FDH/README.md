# FDH: full-domain-hash signatures in the random-oracle model

`CatCryptCore/Crypto/FDH/` treats full-domain hash (FDH) over a trapdoor permutation
([Bellare and Rogaway, EUROCRYPT 1996](https://doi.org/10.1007/3-540-68339-9_34)): the signature
on `m` is the preimage of `H m`, and `H` is a random oracle. Probabilistic FDH (PFDH,
[Coron, EUROCRYPT 2002](https://doi.org/10.1007/3-540-46035-7_18)) signs `(m, r)` for a fresh
uniform salt `r`. The namespaces are `CatCrypt.Crypto.FDHROM` and `CatCrypt.Crypto.PFDHROM`.

## What is proved

For every adaptive adversary with at most `qH` hash queries and `qS` signing queries, the EUF-CMA
advantage against FDH is at most `qH + qS + 1` times the one-wayness advantage of the permutation
against the explicit inverter [`fdhReduction`](ROMGame.lean), which runs the adversary once
([`eufcmaAdvantage_le`](ROMGame.lean)). The inverter guesses which random-oracle entry belongs to
the forgery, places its challenge there and answers all other entries with images of preimages that
it knows. There is no additive term.

The same bound holds for PFDH with the inverter [`pfdhReduction`](ROMGame.lean)
([`PFDHROM.eufcmaAdvantage_le`](ROMGame.lean)), because the PFDH advantage is at most the FDH
advantage of an adversary on salted messages ([`eufcmaAdvantage_le_fdh`](ROMGame.lean)).

Both bounds are instantiated at RSA with modulus `65537 * 257` and exponents `(3, 43691)`, with an
adversary that makes one hash query and one signing query, so the factor is 3
([`eufcmaAdvantage_le_witness`](ROMGameWitness.lean)). The modulus is small and of no
cryptographic strength.

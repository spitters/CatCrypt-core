# OT: oblivious transfer

`CatCryptCore/Crypto/OT/` states 1-out-of-2 oblivious transfer: ideal functionalities, the
dual-mode oblivious transfer of Peikert, Vaikuntanathan and Waters (CRYPTO 2008) over a
discrete-log group, and the plain-model bound. The namespace is `CatCrypt.Crypto.OT`.

## Functionalities and games

[`FOT.lean`](FOT.lean) defines the one-shot ideal functionality `F_OT`, which returns the
chosen message. [`FOTSched.lean`](FOTSched.lean) defines `F_OT` with delivery scheduled by the
adversary, following Canetti, Lindell, Ostrovsky and Sahai (STOC 2002), with its corrupt-sender,
corrupt-receiver, semi-honest and parallel forms. [`Games.lean`](Games.lean) defines the
semi-honest sender-privacy and receiver-privacy games and correlation-robust hashing in the sense
of Ishai, Kilian, Nissim and Petrank (CRYPTO 2003).

## What is proved

For a heap-independent real game whose advantage against every distinguisher is at most a given
bound, the protocol UC-emulates `F_OT` with the adversary as simulator and that bound at the
environment's distinguisher ([`fot_uc_from_advantage`](FOT.lean)).

Against a corrupt receiver, the sender step that encrypts each message under its own public key
leaks nothing beyond the chosen ciphertext: when both public keys are non-identity, it
UC-emulates the ideal world that reveals the choice bit and the chosen ciphertext, at distance
`0`, with a simulator that fills the other slot with a uniform group element
([`dualOT_uc_secure_zero`](DualModeOT.lean),
[`dualOT_uc_secure_zero_csim`](DualModeOTSquare.lean), [`dualOT_square`](DualModeOTSquare.lean)).

For `m` parallel transfers of the dual-mode OT against `F_OT` with scheduled delivery:

* with a corrupt receiver and a CRS in messy mode, the protocol realizes the ideal functionality
  at distance `0` behind a simulator that extracts the choices with the messy trapdoor
  ([`pvw_realizesSim_corruptReceiver`](PVWOTSquare.lean));
* with a corrupt sender and a CRS in decryption mode, it realizes the ideal functionality at
  distance `0` behind a simulator that extracts both messages with the decryption trapdoor
  ([`pvw_realizesSim_corruptSender`](PVWOTSquare.lean));
* every system run with a CRS of a Diffie–Hellman tuple and with a CRS of a random tuple differ,
  for each environment, by the DDH advantage of an explicit reduction of the environment
  ([`crs_ddh_hop`](PVWOTSquare.lean));
* with both parties honest, over a secure channel whose adversary sees only the presence of a
  message, the protocol realizes the ideal functionality at distance `0` for every CRS, with
  activation on delivery ([`pvwH_wake_realizesSim`](PVWHonest.lean),
  [`pvwH_realizesSim`](PVWHonest.lean)) and in pull form
  ([`pvwPull_realizesSim`](PVWPull.lean)).

Without a CRS, for a correct one-message OT with deterministic receiver output, no straight-line
simulator with finite coins, which must output the sender transcript before it learns the
sender's message, brings the real and the ideal experiment within statistical distance below
`1 - 1/|Msg|` ([`no_plain_model_uc_ot`](PlainModelOTImpossibility.lean)). The proof turns the
OT into a perfectly binding commitment and applies the bound of Canetti and Fischlin
(CRYPTO 2001) in [`Commitment`](../Commitment/README.md); the clear-text OT
[`exampleOT`](PlainModelOTImpossibility.lean) satisfies the hypotheses.

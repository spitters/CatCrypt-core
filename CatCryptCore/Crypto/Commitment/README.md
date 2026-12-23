# Commitment: Pedersen commitments in UC and the plain-model bound

`CatCryptCore/Crypto/Commitment/` states the Pedersen commitment over a discrete-log group with
a common reference string `h = g ^ t` (Pedersen, CRYPTO 1991), proves its security against a
corrupt receiver as UC emulation, and proves the plain-model bound of Canetti and Fischlin
(CRYPTO 2001). The namespace is `CatCrypt.Crypto.Commitment`.

## What is proved

For an honest committer and a corrupt receiver in a single activation of the commit phase, with
a CRS trapdoor `t ≠ 0`, the real commit phase, which leaks the commitment exponent `m + t · r`,
UC-emulates the ideal functionality that only announces a commitment, at distance `0`; the
simulator samples a uniform exponent and does not receive the message
([`pedersen_uc_commit_phase`](PedersenUC.lean)). This is perfect hiding.

For the same corruption and trapdoor, commit and open together emulate at distance `0` the ideal
world that hands the simulator a uniform exponent and the message; the simulator opens the
exponent to the message with the trapdoor, `r = (s - m) / t`
([`pedersen_uc_commit_open`](PedersenUC.lean)). The simulator receives the message, so this
statement expresses equivocation and not hiding.

The commit-phase result holds with an explicit straight-line simulator map
([`pedersen_uc_commit_phase_csim`](PedersenUCSquare.lean)) and as a realization of the
one-activation ideal system behind the bundled simulator, at distance `0`
([`pedersen_commit_phase_square`](PedersenUCSquare.lean)). The simulators run in the time of the
simulated adversary plus a constant
([`pedersen_commit_sim.tree.timeBound_timed`](PedersenUCTimed.lean),
[`pedersen_sim.tree.timeBound_timed`](PedersenUCTimed.lean)).

Without a CRS, for a correct and perfectly binding non-interactive commitment with a
deterministic opening check, no straight-line simulator with finite coins, which must output its
commitment before it learns the value, brings the real experiment (commit to a uniform value and
open honestly) and the ideal experiment (open the simulator's commitment to a uniform value
revealed afterwards) within statistical distance below `1 - 1/|Val|`
([`no_plain_model_uc_commitment`](PlainModelImpossibility.lean)); the distance is at least that
gap for every such simulator ([`sdist_real_ideal_ge`](PlainModelImpossibility.lean)). Neither
statement covers a corrupt committer.

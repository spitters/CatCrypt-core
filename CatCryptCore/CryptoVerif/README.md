# The semantic model of CryptoVerif games

A CryptoVerif game (Blanchet, [CryptoVerif](https://bblanche.gitlabpages.inria.fr/CryptoVerif/)) is an
oracle process with replicated oracles, each instance callable once, whose calls execute events. The
model is a transition system with an interface and a probabilistic call; its system records the called
instances, the executed events and the abort flag, and the environment of indistinguishability is
CryptoVerif's context and distinguisher ([`Game.lean`](Game.lean)). Games given by probability mass
functions, contexts over an oracle and state maps on an invariant are in [`Ctx.lean`](Ctx.lean).

The transformations that preserve probabilities (the removal of assignments, the merging of branches
and of arrays, the success of an absent event or of bit secrecy) are exact ([`Exact.lean`](Exact.lean)).
Eliminating a collision test on a random value costs the number of tests times the collision
probability ([`Collision.lean`](Collision.lean)), replacing a branch by an event abort costs the
probability of the event ([`UpToBad.lean`](UpToBad.lean)), and an event bound moves along a step at the
cost of the step at the environment that watches the event ([`Event.lean`](Event.lean)). The uniform
choice of a satisfying index, `find`, and the table lookup `get` are in [`Find.lean`](Find.lean); two
steps through an intermediate game give bit secrecy at the sum of the bounds ([`Secret.lean`](Secret.lean)).

The game language [GameLang](../GameLang/README.md) denotes its games in this model and proves its
passes sound against it.

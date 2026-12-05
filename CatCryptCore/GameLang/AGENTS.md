# GameLang: notes for proof work

`GameLang` is a first-order game language for CryptoVerif's oracle calculus, SSProve
packages with imports and Squirrel protocols. [`Syntax.lean`](Syntax.lean) defines its
terms, patterns, oracle bodies, oracle sets, packages (`Pkg`) and games (`Game`).
Declarations are in the namespace `CatCrypt.GameLang`, except the link layer, which is in
`CatCrypt.Crypto.UCTransparent`. Each module has its tests in the module of the same name
with the suffix `Test`.

## Reference semantics

[`Denotation.lean`](Denotation.lean) lowers a body to the free monad `Prog S Imp` over the
effects of a body and interprets each effect by the memory handler `memH` as an
`OracleAdv` program over the memory and the events of the call. `Pkg.den` is the
denotation of a package as a context over its import oracle; `Pkg.game` is the denotation
of a game. The soundness theorems of the passes are stated against this semantics.

## Checked passes

- [`Seq.lean`](Seq.lean): the steps `Step S I` of a game proof, `Step.run` and `Seq.run`
  (the game a step or a sequence of steps returns, if any), and `Step.sound`, `Seq.sound`
  (the input realizes the output within the bound of the steps, under their hypotheses).
- [`Check.lean`](Check.lean): `Seq.check` decides that a sequence of steps reaches the
  game whose code it is given; `Seq.check_sound` gives that game.
- [`Hop.lean`](Hop.lean): the search for one exact pass between two concrete games.
  `hopFree_sound` covers the passes without hypotheses; `hopSized_sound` covers the passes
  that need `enc.ArgsSized` of both games and `G.wfB`. `Step.sound_to` and `Step.boundTo`
  state one step towards a named game.
- [`Pass/`](Pass/): one module per pass, each with its soundness theorem. In
  [`Pass/Normalize.lean`](Pass/Normalize.lean), ProofFrog's normalisation is a pass:
  `normalize` inlines assignments and sorts the draws and assignments of each body;
  `normalize_sound` proves it exact, and `exactHop` relates two well-formed games with
  equal normal forms at bound `0`.
- [`Lib/`](Lib/): the library of equivalences (PRF, MAC, AEAD with nonces and keys,
  KEM, DDH, GDH, PRF-ODH, ROM, signatures with corruption). A game of the library is a
  `CvEquiv` built from two one-shot games by `CvEquiv.ofReuse`
  ([`Lib/Equiv.lean`](Lib/Equiv.lean)), which the `crypto` step uses.

## Bridges to packages and keyed games

- [`Deep.lean`](Deep.lean): a package as a `DeepPackage` of SSProve's deep code
  (`Pkg.toDeep`); `Pkg.deepGame_eq` states that its game is the reference game `Pkg.game`.
- [`Bridge.lean`](Bridge.lean): the run of a lowered body, one equation per constructor.
  `Pkg.accept_keyedGame_of_stateMap` turns a state map from the configurations of a game
  to the states of a hand-written `KeyedGame`, which commutes with one call on an
  invariant, into equal acceptance probabilities.

## The link layer

Reductions by linking use protocols over oracles, independent of the syntax of GameLang.
`OProt` and `KeyedGame` are declared in
[`../Crypto/UCOracleGame.lean`](../Crypto/UCOracleGame.lean); an `OProt` activation is an
oracle program `OracleAdv Q A (τ × O)`.

- [`Link.lean`](Link.lean): `OProt.link` runs each program of one protocol with its
  queries answered by another; `KeyedGame.over K R` is the keyed game `K` seen through
  `R`; `OProt.simRed R B` is the adversary of `K` that simulates `R` for `B`;
  `KeyedGame.accept_over` and `KeyedGame.advantage_over` give the hop from `K₀.over R` to
  `K₁.over R` at the adversary `R.simRed B`. `Pkg.exportProt` and `Pkg.link` link
  packages through an import encoding.
- [`LinkLaws.lean`](LinkLaws.lean): `OProt.link_assoc` and the unit laws.
- [`Pass/LinkOver.lean`](Pass/LinkOver.lean): `OProt.simRed_link` and
  `KeyedGame.accept_over_link`, reductions through a chain of links.

Routing: for adaptive oracle games, with sessions and corruption, state the reduction in
the `OProt`/`KeyedGame` link layer over `OracleAdv`. The heap-based `Deep` packages serve
one-shot games over `SPComp`; they have no connection to `OracleAdv.run`. A GameLang
package enters a hand-written `OProt` through `Pkg.exportProt`.

## Automation

[`../Tactics/AutoGameLang.lean`](../Tactics/AutoGameLang.lean) provides two tactics for
goals `Realizes (G.game ρ enc).sys (G'.game ρ enc).sys ε` between concrete games;
[`../Tactics/AGENTS.md`](../Tactics/AGENTS.md) lists their rows.

- `gamelang_hop` closes the goal at bound `0` by one exact pass found by a
  kernel-evaluated search (`hopFree_sound`, then `hopSized_sound` with `enc.ArgsSized` of
  both games in the context, then `erase_sound`). It is registered as the `catcrypt_auto`
  arm `gamelang realizes`.
- `gamelang_hops [s₁, …]` composes a script of hypothesis-free exact steps by
  `Seq.sound`; `gamelang_hops [s₁ ⇒ G₁, …, sₖ]` joins `Step.sound_to` at named
  intermediate games by `Realizes.trans` and compares the sum of the bounds with `ε`. It
  is not a `catcrypt_auto` arm.

Both tactics decide runs and `wfB` by `decide +kernel`.

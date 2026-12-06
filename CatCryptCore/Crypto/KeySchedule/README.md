# Key schedules

A key schedule is a key-derivation graph in the sense of Brzuska, Delignat-Lavaud, Egger, Fournet,
Kohbrok and Kohlweiss ([ePrint 2021/467](https://eprint.iacr.org/2021/467), Definition 4.1): a type of
names, each derived from parent names by an extract or an expand step at a label. The game, the hop
chain and the simulator are generated from the graph, and TLS 1.3 at one resumption level is an
instance ([parameters of TLS 1.3](Source.lean)).

## Structure of the game

The hub of the game is an indexed sum of the hash package, one key package per name and one package
per source of fresh secrets, closed by a latch that records the end of the game (an abort or a win)
([hub](Hub.lean)). A key package evaluates the derivation function of its name at the inputs that the
graph uses under that name only, so the pseudorandomness and collision terms are stated over the used
inputs. The layer of the graph performs the extract and expand steps by evaluation queries at the key
package of the keying parent, and the hops of the proof are generated from the order of the instance
([layer and hop table](Layer.lean)). A pseudorandomness hop at a parent replaces that component of the
hub by a random function, at the multi-key advantage of the derivation function of an explicit
reduction ([nodes](Node.lean)).

## Main results

For every adversary of the key-schedule game of TLS 1.3 at one resumption level, the advantage between
the real game and the ideal game with the simulator is at most the sum of the modular hop games at
explicit reductions, which is Theorem C.1 of that paper ([`tls_ks_modular`](TLS.lean)). For a
handshake source with one dishonest representative per value, the advantage is at most the
collision-search advantages of the hash, extract and expand functions at explicit collision finders,
the source term, the hop terms of the nodes and of the output names, and the probability of a win at
the early salt, which has the shape of Theorem 4.5 ([`tls_ks_t45`](TLS.lean)). When the output names
are expanded names and the hop reductions ask at most `q` queries, the hop term of the outputs is a
pre-image advantage of the expand functions at sampled targets plus a collision term of `q²` times the
collision probability of the sampler ([`tls_ks_t45_out`](OutputTLS.lean)).

A protocol over a key schedule realizes the package of its output keys behind a simulator that runs
the protocol, the adversary's interface and the components that are not output keys; the distance for
an environment is the modular bound at the protocol's reduction ([`ks_realizes`](UC.lean)). The key
schedule alone realizes the package of its output keys behind the same simulator
([realization without a protocol](UCSim.lean)).

The names computable from a set of revealed names form a closure of the graph, the knowledge set of
Singh, Ginesin, Gancher and Parno ([ePrint 2026/3014](https://eprint.iacr.org/2026/3014), §4)
([compromise closure](Leak.lean)). Revealing a set and sampling a name computed from it is
distinguished from the real game with advantage at least one minus the inverse of the size of the key
space ([`leak_tight`](LeakTight.lean)).

Each of these theorems is applied at concrete parameters, one-bit keys and an adversary that asks no
query, with every hypothesis discharged ([witnesses](HeadlineWitness.lean)).

The key schedule of the extracted Bertie handshake is the instance of [TLS 1.3 over
Bertie](../TLS/README.md), and the modular bound is stated as a reduction by linking in the
[game language](../../GameLang/README.md#reductions-by-linking).

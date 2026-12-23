# TLS 1.3 over Bertie

[Bertie](https://github.com/cryspen/bertie) is a Rust implementation of TLS 1.3 whose security and
functional correctness Bhargavan, Hansen, Kiefer, Schneider-Bensch and Spitters verify with hax
([CCS 2025, ePrint 2025/980](https://eprint.iacr.org/2025/980)). Its handshake and record layer are
extracted to Lean by hax ([extraction](Bertie/Extraction.lean)). The library bounds the distance
between the extracted code, from its key operations through its record layer, and an ideal key
schedule followed by ideal record views. The key schedule is the TLS 1.3 instance of the
[key-schedule games](../KeySchedule/README.md).

## Main theorem

For key operations of the extracted code under the provider contract of the extraction, an adversary
that asks key queries and opens `q` connections before its first record query, and a record schedule
over the opened connections, the probability that the extracted key operations followed by Bertie's
record layer output `true` differs from the acceptance of the ideal key-schedule game followed by
ideal record views by at most the sum of

- the number of scalar draws times the statistical distance of the image of the uniform coins under
  the coin map from the uniform scalars;
- the bound of Theorem 4.5 of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok and Kohlweiss
  ([ePrint 2021/467](https://eprint.iacr.org/2021/467)) at an explicit reduction;
- a collision term for keys read twice;
- the PRG advantage and the two AEAD advantages of explicit reductions at each connection

([`tls_bertie_e2e`](Bertie/EndToEnd.lean)). Records have a fixed plaintext length of at most 16384
bytes, a constant header and sequence numbers below a bound `L < 2^64`; the key schedule has the
labels of Bertie, SHA-256 and X25519, no pre-shared key and one resumption level.

At the specification dependencies of libcrux-specs (X25519, HKDF-SHA-256, AES-128-GCM), the coin
term is at most `nd · 2^-126` for `nd` scalar draws and the collision term is
`4 (n + 2q + 1)² / 2^256` for a query bound `n` of the reduction
([`tls_bertie_e2e_spec_num`](Bertie/EndToEnd.lean)). At one-byte records, one connection and an
adversary that returns `true` without a query, the hypotheses of the theorem hold and the numeric
remainder of the bound is below `1` ([witness](Bertie/EndToEndWitness.lean)).

```mermaid
flowchart LR
    R["Bertie (Rust)"] -->|"hax"| E["extracted handshake and record layer"]
    E -->|"hom record"| M["TLS 1.3 model"]
    E -->|"handle contract"| K["key-schedule game"]
    K -->|"Theorem 4.5 of BDEFKK"| I["ideal key schedule"]
    E -->|"record link"| V["ideal record views"]
```

## Secure channel

Behind a sharing layer that reads one transcript per session context and session key, the TLS 1.3
handshake and record layer realize the transcript functionality with impersonation of the servers
outside the honest set: for an injective transcript encoding and nonces injective below the sequence
bound, the distance under the forwarding simulator is at most the signature, gap Diffie-Hellman and
collision terms of the handshake, the PRG and AEAD advantages of the record reductions at each key,
and the probability that a freshly drawn session key collides with a context value
([`tls_stack_realizes_FSC₁`](../AKE/TLSStackShared.lean)). That collision probability is at most
`n(n+1)/|Sec|` for `n` activations and session keys drawn from `Sec`
([`tls_stack_ucRealizes_FSCN₁_num`](../AKE/TLSStackMixed.lean)). At X25519, ECDSA-P256 signatures and
a one-bit record pad, the hypotheses of both hold and the numeric remainder of the bound is below
`1` ([witness](../AKE/TLSStackSharedWitness.lean)).

## Correspondence of the extracted code

A hom record relates the operations of the extracted code to the model: the X25519 KEM is
Diffie–Hellman in a group at the scalar of the coins, the hash, HKDF and HMAC operations at SHA-256
are the key schedule of RFC 8446, `sign` and `verify` at ECDSA-P256 are a signature scheme, and the
key store is a lawful map ([hom record](Bertie/Hom.lean)). The dependencies of the extracted crate
are instantiated at the specification functions of libcrux-specs and of RFC 7748
([specification dependencies](Bertie/SurfaceDeps.lean)). The four steps of the extracted handshake
form a handshake scheme record, over which the TLS 1.3 game is stated
([extracted game](Bertie/ExtractedGame.lean)).

The record game at the extracted code, which runs an adversary of key operations, derives the
application keys from the final store and runs a record schedule against Bertie's record layer, is
the acceptance of a reduction in the real key-schedule game ([record link](Bertie/RecordLink.lean));
for `q` connections the bound is that of Theorem 4.5, a freshness term and one record bound per
connection ([multiple connections](Bertie/RecordMulti.lean)).

## Handle contract

The extracted key derivation reads keys by handle from a store. Under the
[handle contract](../Signal/README.md#handle-contract), each whole message function of the
handshake is the run of a program over the interface of the contract: the derivation of the
Finished keys and of the AEAD keys depends on the store through the value under its handle only,
and the expand queries of the key-derivation program have guards that hold when every SHA-256
output encodes a digest ([whole message functions](Bertie/HandleWhole.lean)).

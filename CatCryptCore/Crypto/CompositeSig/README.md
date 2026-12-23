# Composite signatures (RFC 10073)

`CatCryptCore/Crypto/CompositeSig/` models Composite ML-DSA,
[RFC 10073](https://www.rfc-editor.org/rfc/rfc10073.html), over two arbitrary signature schemes.
Both components sign one message representative, built from a fixed prefix, an algorithm label, a
context string and a keyed pre-hash of the message (§2.2, §3.2), and verification accepts when both
signatures verify (§3.3). The scheme is [`compositeSig`](Scheme.lean), in the namespace
`CatCrypt.Crypto.CompositeSig`.

## What is proved

For a fixed label, the representative determines the context and the digest
([`msgRep_inj`](Scheme.lean)).

Unforgeability (§9.2.1) follows from either component. The EUF-CMA advantage of a composite forger
is at most the EUF-CMA advantage of an explicit forger against the first component plus the
advantage of an explicit collision finder against the pre-hash
([`composite_euf_cma_left`](Security.lean)). The corresponding bound through the second component
holds when the key generation of the first does not read the heap
([`composite_euf_cma_right`](Security.lean)).

Weak non-separability (§9.2.3, in the sense of
[RFC 9955](https://www.rfc-editor.org/rfc/rfc9955.html) §1.3.3) means that an adversary with the
composite signing oracle cannot produce a signature of one component on a message without the
composite prefix and label. Its advantage is at most the EUF-CMA advantage of an explicit forger
against that component ([`composite_wns_left`](Security.lean),
[`composite_wns_right`](Security.lean)); the second statement has the same hypothesis on the key
generation of the first component.

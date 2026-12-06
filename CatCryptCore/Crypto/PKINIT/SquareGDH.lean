/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.Square
public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.AKE.X3DHSquareGDH
public import CatCryptCore.Crypto.HPKE.BaseCCA
public import CatCryptCore.Crypto.UCRoundHybrid
public import CatCryptCore.Crypto.SDistTelescope
public import CatCryptCore.GameLang.OneTimeAEADLinked

/-!
# PKINIT against the key-exchange functionality: encryption of EncASRepPart

The encryption of EncASRepPart as a one-time AEAD, the injectivity of the signed encodings in
the DH shares, and the one-time left-or-right hybrid over the reply keys.

**The reply-key AEAD.** `PkinitAlg.replyAEAD A` is the one-time AEAD whose key is a reply key
with a confounder (RFC 3961 §5.3): `enc (k, cf) _ p = A.encPart k cf p` and
`dec (k, cf) _ ct = A.decPart k ct`.

**Binding of the shares.** `ShareInj A`: the AuthPack determines its fields, among them the
client share `clientPublicValue`, and KDCDHKeyInfo determines the KDC share and the nonce `n2`.
A KDC that accepts an AuthPack its uncorrupted peer signed then uses a share of that peer, and a
client that accepts a KDCDHKeyInfo its uncorrupted peer signed uses a share of that peer.

The one-time left-or-right game `otLorGame` and its reduction `otLorRed` to one-time IND-CPA are
in `CatCrypt.GameLang.OneTimeAEADLinked`.

## Main definitions

* `PkinitAlg.replyAEAD`: the encryption of EncASRepPart as a one-time AEAD.
* `ShareInj`: injectivity of AuthPack and KDCDHKeyInfo.

## Main results

* `replyAEAD_correct`: the reply-key AEAD is correct when the encryption is.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD OTCPAAdversary otcpaGame otcpaAdvantage)
open scoped ENNReal

/-! ## The reply-key AEAD -/

section Reply

variable {S W N Tm M VK SK Sig Sec Ct : Type} (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The encryption of EncASRepPart as a one-time AEAD**: the key is a reply key with a
confounder, the associated data is empty, the plaintext is `(AK, n1, sname)`. -/
def PkinitAlg.replyAEAD : OTAEAD (Sec × A.Conf) Unit (Sec × N × PartyId) Ct :=
  ⟨fun k _ m => A.encPart k.1 k.2 m, fun k _ ct => A.decPart k.1 ct⟩

/-- The reply-key AEAD is correct when the encryption of EncASRepPart is. -/
theorem replyAEAD_correct (henc : ∀ k cf p, A.decPart k (A.encPart k cf p) = some p)
    (kd : Sec × A.Conf) (ad : Unit) (m : Sec × N × PartyId) :
    A.replyAEAD.dec kd ad (A.replyAEAD.enc kd ad m) = some m :=
  henc kd.1 kd.2 m

/-- **Injectivity of the signed encodings**: AuthPack determines `ctime`, `n2`, `paChecksum`
and the client share, and KDCDHKeyInfo determines the KDC share and `n2`. -/
structure ShareInj : Prop where
  /-- AuthPack is injective. -/
  authPack_inj : ∀ t n2 ck X t' n2' ck' X', A.authPack t n2 ck X = A.authPack t' n2' ck' X' →
    t = t' ∧ n2 = n2' ∧ ck = ck' ∧ X = X'
  /-- KDCDHKeyInfo is injective. -/
  dhKeyInfo_inj : ∀ Y n Y' n', A.dhKeyInfo Y n = A.dhKeyInfo Y' n' → Y = Y' ∧ n = n'

end Reply

end CatCrypt.Crypto.PKINIT

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapUCGeneral
public import CatCryptCore.Crypto.Signal.DoubleRatchet.SurfaceDeps

/-!
# Capability-Lattice Realization of the Signal Double Ratchet

The Signal Double Ratchet UC-emulates the ideal secure-messaging channel with
the bound for adversary `A` and environment `Z` the DDH, root-PRG and FS-AEAD advantages of
explicit reductions built from them: the Diffie–Hellman CKA over a cyclic group, the HKDF root
step and the libcrux HMAC symmetric ratchet (`DoubleRatchet/SurfaceDeps.lean`,
`DoubleRatchet_UC.dr_uc_secure` at `libcrux_fsaeadConfig`). This file pairs that emulation
with the capability order `secure ≤ auth` of the general layer
`Choreography/ChannelCapUC.lean`, the capability-lattice climb `auth → secure`
closing the `read` axis. `ChannelRealization` is graded by a number, so the
per-environment realization is stated as the conjunction of its two parts.

The ratchet runs from an initial shared secret established by an authenticated
key agreement, so it realizes the `secure` channel from the `auth` channel. The
realization pairs `dr_uc_secure` with the order fact
`secure ≤ auth`; no new cryptographic content is introduced. A downstream
construction over the ideal channel composes with the realization through
`channelUC_of_realization_opaque`.

Separated from the lighter realizations to isolate the import weight of
`Signal/DoubleRatchet_UC.lean` and the libcrux Signal primitives.

| Protocol       | Weaker cap | Bound at `A`, `Z`                       | Axis closed |
|----------------|------------|-----------------------------------------|-------------|
| Double Ratchet | `auth`     | `signalDRBound` at `envReduction A Z`   | `read`      |

## References

* Alwen, Coretti, Dodis. *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*. Eurocrypt 2019.
* Canetti et al. *Universally Composable Double Ratchet*. ePrint 2022/376.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.Messaging CatCrypt.Crypto.Signal.DoubleRatchet_CKA
open CatCrypt.Crypto.Signal.DoubleRatchet_UC
open CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps
open scoped ENNReal

/-- The Double Ratchet realizes the `secure` channel from the `auth` channel:
    the capability order `secure ≤ auth` together with the concrete UC
    emulation of the ideal secure-messaging channel by the Signal double ratchet with the
    libcrux symmetric ratchet, simulator `S = A`, at
    `signalDRBound G kdf libcrux_fsaeadConfig msgs (envReduction A Z)` for
    adversary `A` and environment `Z` (`dr_uc_secure`). -/
theorem doubleratchet_channel_realization (G : Type) [CyclicGroup G] {RK : Type}
    [Fintype RK] [Nonempty RK] (kdf : RK → G → RK × Vector UInt8 32)
    (msgs : List (List (Vector UInt8 32))) (V : Type) :
    ChannelCap.secure ≤ ChannelCap.auth ∧
      UCConcrete.UCEmulatesCSim (UCSpec.ofGame Unit (SMView G (Vector UInt8 32)) V)
        (UCProtocol.ofGame (signalDRReal G kdf libcrux_fsaeadConfig msgs))
        (UCProtocol.ofGame (signalDRIdeal G msgs)) id
        (UCConcrete.gameUCBound fun _ A => signalDRBound G kdf libcrux_fsaeadConfig msgs A) :=
  ⟨secure_le_auth, dr_uc_secure G kdf libcrux_fsaeadConfig msgs V⟩

end CatCrypt.Crypto.Choreography

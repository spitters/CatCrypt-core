/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.UC
public import CatCryptCore.GameLang.LinkLaws

/-!
# The key schedule realizes the package of its output keys behind its simulator

The realization of the key schedule alone, without a protocol over it (BDEFKK, IACR ePrint
2021/467, Theorem C.1 and Fig. 11). Ideal functionality: the oracle system of `outPkg I`, the
package of the output keys. Real world: the oracle system of the real key-schedule game. Simulator:
`ksSim I` (the adversary's interface, the layer of every name and `hubSim`) as a simulator from the
interface of the key schedule to the interface of the output keys. The environment is read as an
adversary of the key-schedule game through the forwarding protocol `OProt.oracle`.

## Main results

* `ks_realizes_sim` — the real key schedule realizes the package of the output keys behind
  `ksSim`.
* `tls_ks_realizes_sim` — the instance at TLS 1.3.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (KSName Par)
open scoped ENNReal

section Graph

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-- **The key schedule realizes the package of the output keys behind its simulator**
(genuine UC). Ideal functionality: the oracle system of `outPkg I`, in which every honest key is
sampled and a collision is answered by an abort. Real world: the oracle system of the real
key-schedule game `gks I (cfgReal I)`. Simulator: `ksSim I` (BDEFKK Fig. 11), the adversary's
interface, the layer of every name and the components of the hub that are not output keys. For
every environment `Z` the distance is at most `ksBound I` at `Z` read as an adversary of the
key-schedule game. The views are the equality views: the whole interface of the key schedule is
the adversary's and there is no honest input to hide, so opacity is not part of the claim. -/
theorem ks_realizes_sim (I : KDInst N L SH SQ SA W A Hs Sec) :
    RealizesSim (OProt.oracle.sys (gks I (cfgReal I))) (OProt.oracle.sys (outPkg I))
      (ksSim I).toSimulator fun _ Z => ksBound I (OProt.oracle.reduction Z) := by
  have h₁ := ks_realizes_sys I OProt.oracle
  have h₂ : Realizes (OProt.oracle.sys (gksIdeal I)) ((OProt.oracle.link (ksSim I)).sys (outPkg I))
      fun _ _ => 0 :=
    fun ζ => (OProt.link_realizes OProt.oracle (ksSim I) (outPkg I) ζ).symm
  have h₃ : Realizes ((OProt.oracle.link (ksSim I)).sys (outPkg I)) ((ksSim I).sys (outPkg I))
      fun _ _ => 0 :=
    Sys.traceEq_iff_realizes_zero.mp (OProt.link_oracle_left (ksSim I) (outPkg I))
  have h := h₁.trans (h₂.trans (h₃.trans (OProt.realizes_withSub_oracle (ksSim I) (outPkg I))))
  exact h.mono fun ζ Z => by simp

end Graph

section TLS

variable {SH SQ SA W A Hs Sec : Type}
variable [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- **The key schedule of TLS 1.3 realizes the package of its output keys behind its simulator**
(genuine UC). Ideal functionality: the oracle system of `outPkg (tlsInst π)`. Real world: the
oracle system of the real key-schedule game of TLS 1.3. Simulator: `ksSim (tlsInst π)`. For every
environment `Z` the distance is at most `ksBound (tlsInst π)` at `Z` read as an adversary of the
key-schedule game. The views are the equality views: the whole interface of the key schedule is
the adversary's. -/
theorem tls_ks_realizes_sim (π : Par SH SQ SA W A Hs Sec) :
    RealizesSim (OProt.oracle.sys (gks (tlsInst π) (cfgReal (tlsInst π))))
      (OProt.oracle.sys (outPkg (tlsInst π))) (ksSim (tlsInst π)).toSimulator
      fun _ Z => ksBound (tlsInst π) (OProt.oracle.reduction Z) :=
  ks_realizes_sim (tlsInst π)

end TLS

end CatCrypt.Crypto.KeySchedule

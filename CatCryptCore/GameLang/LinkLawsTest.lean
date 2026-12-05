/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkLaws
public import CatCryptCore.GameLang.LinkTest

/-!
# Tests of the laws of the link: three copies of a forwarding context

The context `tCtx` of `CryptoTest` exports `O'(y)` and imports the operation `O` of `tEquiv`;
`LinkTest` links it with a second copy that exports `O` through the stateless encoding
`tImpEnc.prot` (`tLink`). Linking a third copy gives the two bracketings of a link of three
packages, which are trace equivalent over the keyed game of the real side of `tEquiv`; the
forwarding protocol is a unit on both sides of `tCtx` and of `tLink`.

## Main results

* `t_den_link_assoc`, `t_link_assoc_realizes` — the two bracketings of the three-package link are
  trace equivalent, hence realize one another at distance `0`.
* `t_den_link_id_right`, `t_den_link_id_left` — the forwarding protocol as a unit of `tCtx`.
* `t_link_oracle_right` — the forwarding protocol as a right unit of `tLink`.
* `t_realizes_link_oracle` — the transfer of `tEquiv` through `tLink` followed by the forwarding
  protocol, from `LinkTest.t_realizes_link` and the unit law.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.LinkLawsTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete CatCrypt.GameLang.CryptoTest
open CatCrypt.GameLang.LinkTest

/-- **Test of `Pkg.den_link_assoc`.** `tLink` linked with a third copy of `tCtx`, and `tCtx`
linked with `tLink` through `tImpEnc.prot`, are trace equivalent over the real keyed game. -/
theorem t_den_link_assoc (ρ : ParamVal) :
    Sys.TraceEq (((tLink ρ).link (tCtx.exportProt ρ tEnc tImpEnc.prot)).sys tReal.keyed)
      (((tCtx.den ρ tEnc).prot.link (tImpEnc.prot.link (tLink ρ))).sys tReal.keyed) :=
  Pkg.den_link_assoc ρ tEnc tCtx tEnc tCtx tEnc tCtx tImpEnc.prot tImpEnc.prot tReal.keyed

/-- The two bracketings of the three-package link realize one another at distance `0`. -/
theorem t_link_assoc_realizes (ρ : ParamVal) :
    Realizes (((tLink ρ).link (tCtx.exportProt ρ tEnc tImpEnc.prot)).sys tReal.keyed)
      (((tCtx.den ρ tEnc).prot.link (tImpEnc.prot.link (tLink ρ))).sys tReal.keyed)
      fun _ _ => 0 :=
  Sys.traceEq_iff_realizes_zero.mp (t_den_link_assoc ρ)

/-- **Test of `Pkg.den_link_id_right`.** -/
theorem t_den_link_id_right (ρ : ParamVal) :
    Sys.TraceEq (((tCtx.den ρ tEnc).prot.link OProt.oracle).sys tReal.keyed)
      (tCtx.sysOver ρ tEnc tReal.keyed) :=
  Pkg.den_link_id_right ρ tEnc tCtx tReal.keyed

/-- **Test of `Pkg.den_link_id_left`.** -/
theorem t_den_link_id_left (ρ : ParamVal) :
    Sys.TraceEq ((OProt.oracle.link (tCtx.den ρ tEnc).prot).sys tIdeal.keyed)
      (tCtx.sysOver ρ tEnc tIdeal.keyed) :=
  Pkg.den_link_id_left ρ tEnc tCtx tIdeal.keyed

/-- **Test of `OProt.link_oracle_right`** at the two-package link. -/
theorem t_link_oracle_right (ρ : ParamVal) :
    Sys.TraceEq (((tLink ρ).link OProt.oracle).sys tReal.keyed) ((tLink ρ).sys tReal.keyed) :=
  OProt.link_oracle_right (tLink ρ) tReal.keyed

/-- The transfer of `tEquiv` through `tLink` holds for `tLink` followed by the forwarding
protocol: the unit law rewrites both sides of `LinkTest.t_realizes_link`. -/
theorem t_realizes_link_oracle (ρ : ParamVal) :
    Realizes (((tLink ρ).link OProt.oracle).sys tReal.keyed)
      (((tLink ρ).link OProt.oracle).sys tIdeal.keyed) fun _ Z =>
      tEquiv.bound 0 ((tCtx.exportProt ρ tEnc tImpEnc.prot).simRed
        ((tCtx.den ρ tEnc).prot.reduction Z)) := by
  have h₁ := Sys.traceEq_iff_realizes_zero.mp (OProt.link_oracle_right (tLink ρ) tReal.keyed)
  have h₂ := Sys.traceEq_iff_realizes_zero.mp (OProt.link_oracle_right (tLink ρ) tIdeal.keyed)
  refine Realizes.mono ((h₁.trans (t_realizes_link ρ)).trans fun ζ => (h₂ ζ).symm) fun ζ Z => ?_
  simp only [zero_add, add_zero, le_refl]

end CatCrypt.GameLang.LinkLawsTest

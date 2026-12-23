/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Interface
public import CatCryptCore.Crypto.KeySchedule.TLS

/-!
# Generic key-schedule square: TLS 1.3 as a stage list

The key schedule of TLS 1.3 at one resumption level (BDEFKK Fig. 10, `tlsInst`) as a stage list
of the generic square: three stages (early secret, handshake secret, master secret), the binder as
a code under the binder key, the handshake traffic secrets as MAC keys (their Finished values),
and the four application secrets as the session key.

* `tlsSpec`: the stage list with the labels of RFC 8446 §7.1.
* `tlsSpec_graph`: **its graph is the graph of `tlsInst`** at the labels `rfcLab` and the output
  names CHT, SHT, CAT, SAT, EAM, RM (the output names of `simGapKS_le`).
* `tlsSpec_keyNames`: its session-key names are the four application names `appKeyNames` of
  `TLSSquareKS`, in that order.
* `tlsSpec_wf`: the stage list is well formed (checked by `decide`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (KSName rfcLab)

/-- The use of a name of TLS 1.3 in the handshake. -/
def tlsUse : KSName → Use
  | .CAT | .SAT | .EAM | .RM => .key
  | .CHT | .SHT => .mac
  | .ESalt | .HSalt => .chain
  | _ => .internal

/-- **The key schedule of TLS 1.3 as a stage list.** -/
def tlsSpec : KSSpec KSName String where
  stages :=
    [⟨.ES, .ZeroSalt, .psk .PSK,
        [(.ESalt, "derived"), (.Bind, "ext binder"), (.EEM, "e exp master"),
          (.CET, "c e traffic")]⟩,
      ⟨.HS, .ESalt, .dh .KEM,
        [(.CHT, "c hs traffic"), (.SHT, "s hs traffic"), (.HSalt, "derived")]⟩,
      ⟨.AS, .HSalt, .cnst .ZeroIKM,
        [(.CAT, "c ap traffic"), (.SAT, "s ap traffic"), (.EAM, "exp master"),
          (.RM, "res master")]⟩]
  srcs := [.KEM]
  bases := [.PSK]
  consts := [.PSK, .ZeroSalt, .ZeroIKM]
  macs := [(.Binder, .Bind)]
  use := tlsUse

/-- The output names of the TLS square: the two handshake traffic secrets and the four
application secrets. -/
def tlsOut (n : KSName) : Bool := decide (n ∈ [KSName.CHT, .SHT, .CAT, .SAT, .EAM, .RM])

/-- **The graph of the stage list of TLS 1.3 is the graph of `tlsInst`** at the labels of
RFC 8446 and the output names of the square. -/
theorem tlsSpec_graph : tlsSpec.graph = tlsGraph rfcLab tlsOut := by
  unfold KSSpec.graph tlsGraph
  congr 1
  · funext n
    cases n <;> rfl
  · funext n
    cases n <;> rfl
  · funext n
    cases n <;> rfl
  · funext n
    cases n <;> rfl

/-- The session-key names of TLS 1.3 are the four application names, in the order of
`appKeyNames`. -/
theorem tlsSpec_keyNames : tlsSpec.keyNames = [.CAT, .SAT, .EAM, .RM] := rfl

/-- **The stage list of TLS 1.3 is well formed.** -/
theorem tlsSpec_wf : tlsSpec.WF where
  prks_nodup := by decide
  outs_nodup := by decide
  disj := by decide
  lab_nodup := by decide
  key_xpd := by
    intro n hn
    rw [tlsSpec_keyNames] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl <;> exact ⟨.AS, rfl⟩
  key_leaf := by
    intro n
    cases n <;> decide

open CatCrypt.Crypto.TLS.KeySchedule (Par)

/-- The kinds of the names of `tlsInst π` are those of the stage list, for every parameter. -/
theorem tlsInst_kind {SH SQ SA W A Hs Sec : Type} (π : Par SH SQ SA W A Hs Sec) :
    (tlsInst π).G.kind = tlsSpec.kind := by
  funext n
  cases n <;> rfl

/-- The session-key names of the stage list are derived in `tlsInst π`, for every parameter. -/
theorem tlsInst_derived_key {SH SQ SA W A Hs Sec : Type} (π : Par SH SQ SA W A Hs Sec)
    (m : KSName) (hm : m ∈ tlsSpec.keyNames) : (tlsInst π).G.derived m = true := by
  have h := KSSpec.derived_of_key tlsSpec_wf hm
  simp only [KDGraph.derived, KSSpec.graph] at h ⊢
  rw [tlsInst_kind]
  exact h

/-- **The early sampling of TLS (`run_ksCopy_early`) as an instance of the generic one**: for
every parameter, a program that asks the steps of each application name once runs against
`gksSplit (tlsInst π) [CAT, SAT, EAM, RM]` as the average over the four table values drawn
first. -/
theorem tls_run_split_early {SH SQ SA W A Hs Sec : Type} [DecidableEq SH] [DecidableEq W]
    [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] (π : Par SH SQ SA W A Hs Sec) {β : Type}
    (P : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) β)
    (hP : ∀ m ∈ tlsSpec.keyNames, UsesOnce (nuL m) false P)
    (s : (gksSplit (tlsInst π) tlsSpec.keyNames).State) :
    OracleAdv.run ((gksSplit (tlsInst π) tlsSpec.keyNames).oracle ()) P s =
      (patchDist π.u (fun _ => none) tlsSpec.keyNames).bind fun p' =>
        OracleAdv.run (ovTop (tlsInst π) tlsSpec.keyNames p') P s :=
  run_split_early (tlsInst π) tlsSpec.keyNames (KSSpec.keyNames_nodup tlsSpec_wf)
    (tlsInst_derived_key π) P hP s

end CatCrypt.Crypto.AKE.KSGen

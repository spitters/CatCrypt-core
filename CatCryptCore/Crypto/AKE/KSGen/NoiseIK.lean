/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Stage

/-!
# Generic key-schedule square: Noise IK and WireGuard as stage lists

The key schedule of the Noise pattern IK (Noise rev. 34 §7.5,
`<- s ... -> e, es, s, ss  <- e, ee, se`) and of WireGuard (Noise_IKpsk2, the WireGuard paper
§5.4) as stage lists of the generic square, and the key-schedule instance of Noise IK over the
salted oracle Diffie–Hellman source.

Noise's `HKDF(ck, ikm)` is `temp = HMAC(ck, ikm)`, `out₁ = HMAC(temp, 0x01)`,
`out₂ = HMAC(temp, out₁ ‖ 0x02)`. In the graph a `MixKey` is a stage: `Pᵢ = Extract(ckᵢ₋₁, ikmᵢ)`
and `ckᵢ = Expand(Pᵢ, one)`, `kᵢ = Expand(Pᵢ, two)`. The expand arguments are constant: Noise
binds the transcript hash `h` through the associated data of the authenticated encryption under
`kᵢ`, not through the key derivation. The four Diffie–Hellman values are values of one source
(one list of exponents, static and ephemeral) at four extract names with four salts. `Split()` is
the last stage, with the empty input key material as a constant.

* `IKName`, `HLab`, `ikUse`, `ikSpec`: the names, labels, uses and the stage list of Noise IK.
* `ikSpec_wf`, `ikSpec_keyNames`: it is well formed and its session keys are `T1`, `T2`.
* `IKFun`, `ikF`, `ikInst`, `ikInst_G`: the functions of the schedule and **the key-schedule
  instance of Noise IK** over `sodhSource`.
* `ikInH`, `ikKeys`, `usesOnce_ikKeys`: the key derivation of a session (the five stages from the
  initial chaining key and the four source handles) asks the steps of each session-key name once.
* `ik_run_split_early`: **early sampling for Noise IK**: the run of such a program against the
  split copy of the simulator is the average over the two session-key values drawn first.
* `WGName`, `wgSpec`, `wgSpec_wf`, `wgSpec_keyNames`: WireGuard, with the `MixKeyAndHash(psk)`
  stage between `se` and `Split()` (three outputs: chaining key, the value `τ` mixed into the hash,
  and the key of the empty payload of message 2). The cookie layer (`mac1`, `mac2`) uses no name of
  the schedule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (sodhSource)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

/-! ## Noise IK -/

/-- **The names of the Noise IK key schedule**: the initial chaining key `HASH(protocol name)`, the
source of Diffie–Hellman values, the empty input key material, and for each `MixKey` (es, ss, ee,
se) the extracted key `Pᵢ`, the chaining key `CKᵢ` and the cipher key `Kᵢ`, and for `Split()` the
extracted key `P5` and the two transport keys. -/
inductive IKName where
  | CK0 | DH | ZIKM
  | P1 | CK1 | K1
  | P2 | CK2 | K2
  | P3 | CK3 | K3
  | P4 | CK4 | K4
  | P5 | T1 | T2
  deriving DecidableEq

/-- The names of Noise IK are finitely many. -/
instance : Fintype IKName :=
  Fintype.ofList
    [.CK0, .DH, .ZIKM, .P1, .CK1, .K1, .P2, .CK2, .K2, .P3, .CK3, .K3, .P4, .CK4, .K4, .P5, .T1,
      .T2]
    (by intro n; cases n <;> simp)

/-- The labels of the HKDF outputs: the first, second and third output block. -/
inductive HLab where
  | one | two | three
  deriving DecidableEq

/-- The use of a name of Noise IK: the transport keys are the session key; `K1` (encrypting the
initiator's static key and payload 1 after `es`), `K2` (payload 1 after `ss`) and `K4` (payload 2
after `se`) are keys of the authenticated encryption; `K3` is overwritten before use. -/
def ikUse : IKName → Use
  | .T1 | .T2 => .key
  | .K1 | .K2 | .K4 => .mac
  | .CK1 | .CK2 | .CK3 | .CK4 => .chain
  | _ => .internal

/-- **The key schedule of Noise IK as a stage list.** The initial chaining key is a public
constant, registered as a dishonest key at a base name. -/
def ikSpec : KSSpec IKName HLab where
  stages :=
    [⟨.P1, .CK0, .dh .DH, [(.CK1, .one), (.K1, .two)]⟩,
      ⟨.P2, .CK1, .dh .DH, [(.CK2, .one), (.K2, .two)]⟩,
      ⟨.P3, .CK2, .dh .DH, [(.CK3, .one), (.K3, .two)]⟩,
      ⟨.P4, .CK3, .dh .DH, [(.CK4, .one), (.K4, .two)]⟩,
      ⟨.P5, .CK4, .cnst .ZIKM, [(.T1, .one), (.T2, .two)]⟩]
  srcs := [.DH]
  bases := [.CK0]
  consts := [.ZIKM]
  macs := []
  use := ikUse

/-- The session-key names of Noise IK are the two transport keys. -/
theorem ikSpec_keyNames : ikSpec.keyNames = [.T1, .T2] := rfl

/-- **The stage list of Noise IK is well formed.** -/
theorem ikSpec_wf : ikSpec.WF where
  prks_nodup := by decide
  outs_nodup := by decide
  disj := by decide
  lab_nodup := by decide
  key_xpd := by
    intro n hn
    rw [ikSpec_keyNames] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ⟨.P5, rfl⟩
  key_leaf := by
    intro n
    cases n <;> decide

/-- **The functions of the Noise IK schedule**: the extract at a Diffie–Hellman value (HMAC under
the chaining key), the extract at the empty input key material, the expand at an output block and
a digest, the hash of the expand arguments, the zero key and the default arguments. -/
structure IKFun (W A Hs Sec : Type) where
  /-- `HMAC(ck, dh)`. -/
  xdh : Sec → W → Sec
  /-- `HMAC(ck, ε)`. -/
  xz : Sec → Sec
  /-- The output block of `HKDF` at a label and a digest. -/
  xpd : Sec → HLab → Hs → Sec
  /-- The hash of the expand arguments. -/
  th : A → Hs
  /-- The zero key. -/
  zero : Sec
  /-- The default (constant) expand arguments. -/
  a0 : A

/-- The derivation function under a key of each name of Noise IK. -/
def ikF {W A Hs Sec : Type} (F : IKFun W A Hs Sec) : IKName → Sec → DIn HLab W Hs → Sec
  | _, k, .dh w => F.xdh k w
  | _, k, .xtr => F.xz k
  | _, k, .xpd l d => F.xpd k l d
  | _, k, .mac _ => k

variable {Sc W A Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Sec]

/-- **The key-schedule instance of Noise IK** over the salted oracle Diffie–Hellman source of the
group `G`, with honest keys from `u`, the functions `F` and the expand check `chk`. The order of
the proof is the keying names in topological order: the four extracted keys of the `MixKey`
stages, the last chaining key (which keys the extract of `Split()`) and the extracted key of
`Split()`. -/
noncomputable def ikInst (G : DHGroup Sc W) (u : PMF Sec) (F : IKFun W A Hs Sec)
    (chk : IKName → GH IKName (ℕ × W) A → A → Bool) :
    KDInst IKName HLab (ℕ × W) Unit W W A Hs Sec :=
  ikSpec.toInst u (ikF F) F.th F.zero F.a0 chk (fun _ => sodhSource G F.xdh u)
    [.P1, .P2, .P3, .P4, .CK4, .P5]

/-- The graph of the instance is the graph of the stage list. -/
theorem ikInst_G (G : DHGroup Sc W) (u : PMF Sec) (F : IKFun W A Hs Sec)
    (chk : IKName → GH IKName (ℕ × W) A → A → Bool) : (ikInst G u F chk).G = ikSpec.graph :=
  rfl

/-- The input handle of a stage of Noise IK: the source handle `sh p` of the stage with extracted
name `p` at a Diffie–Hellman stage, the constant handle of the empty input key material at
`Split()`. -/
def ikInH {SH : Type} (sh : IKName → SH) (st : Stage IKName HLab) : GH IKName SH A :=
  match st.inp with
  | .dh n => .src n (sh st.prk)
  | .psk n => .base n 0
  | .cnst n => .const n

variable {T VK SK Sig α : Type}

/-- **The key derivation of a session of Noise IK**: the five stages from the handle of the
initial chaining key, with the source handle `sh Pᵢ` of each Diffie–Hellman value. -/
def ikKeys {SH : Type} (a0 : A) (hck0 : GH IKName SH A) (sh : IKName → SH)
    (fail : KProg IKName HLab SH Unit W W A Hs Sec T VK SK Sig α)
    (k : List (List (GH IKName SH A)) → KProg IKName HLab SH Unit W W A Hs Sec T VK SK Sig α) :
    KProg IKName HLab SH Unit W W A Hs Sec T VK SK Sig α :=
  chainProg (fun _ => a0) (ikInH sh) fail ikSpec.stages hck0 k

/-- **The key derivation of a session asks the steps of each transport key once.** -/
theorem usesOnce_ikKeys {SH : Type} (Al : GAlg T VK SK Sig Sec) (a0 : A)
    (hck0 : GH IKName SH A) (sh : IKName → SH)
    (fail : KProg IKName HLab SH Unit W W A Hs Sec T VK SK Sig α)
    (k : List (List (GH IKName SH A)) → KProg IKName HLab SH Unit W W A Hs Sec T VK SK Sig α)
    (m : IKName) (hm : m ∈ ikSpec.keyNames) (hf : UsesOnce (nuL m) true (fail.toAdv Al))
    (hk : ∀ r, UsesOnce (nuL m) true ((k r).toAdv Al)) :
    UsesOnce (nuL m) false ((ikKeys a0 hck0 sh fail k).toAdv Al) :=
  usesOnce_chainProg_spec Al m _ _ fail ikSpec ikSpec_wf hm hf hck0 k hk

variable [DecidableEq A] [DecidableEq Hs]

/-- **Early sampling for Noise IK.** The run of a program that asks the steps of each transport
key once, against the split copy of the simulator for Noise IK, is the average over the two
transport-key values, drawn first from `u`, of its runs against the copy with them fixed. -/
theorem ik_run_split_early (G : DHGroup Sc W) (u : PMF Sec) (F : IKFun W A Hs Sec)
    (chk : IKName → GH IKName (ℕ × W) A → A → Bool) {β : Type}
    (P : OracleAdv (HQ IKName HLab (ℕ × W) Unit W A Hs Sec)
      (HA IKName (ℕ × W) W A Hs Sec) β)
    (hP : ∀ m ∈ ikSpec.keyNames, UsesOnce (nuL m) false P)
    (s : (gksSplit (ikInst G u F chk) ikSpec.keyNames).State) :
    OracleAdv.run ((gksSplit (ikInst G u F chk) ikSpec.keyNames).oracle ()) P s =
      (patchDist u (fun _ => none) ikSpec.keyNames).bind fun p' =>
        OracleAdv.run (ovTop (ikInst G u F chk) ikSpec.keyNames p') P s :=
  run_split_early_spec ikSpec ikSpec_wf (ikInst G u F chk) rfl P hP s

/-! ## WireGuard (Noise_IKpsk2) -/

/-- **The names of the WireGuard key schedule**: those of Noise IK with the `MixKeyAndHash(psk)`
stage (the pre-shared key `Q`, the extracted key `P5`, the chaining key `CK5`, the value `TAU`
mixed into the hash and the key `K5` of the empty payload of message 2) before `Split()` (`P6`,
`T1`, `T2`). -/
inductive WGName where
  | CK0 | DH | ZIKM | Q
  | P1 | CK1 | K1
  | P2 | CK2 | K2
  | P3 | CK3 | K3
  | P4 | CK4 | K4
  | P5 | CK5 | TAU | K5
  | P6 | T1 | T2
  deriving DecidableEq

/-- The names of WireGuard are finitely many. -/
instance : Fintype WGName :=
  Fintype.ofList
    [.CK0, .DH, .ZIKM, .Q, .P1, .CK1, .K1, .P2, .CK2, .K2, .P3, .CK3, .K3, .P4, .CK4, .K4, .P5,
      .CK5, .TAU, .K5, .P6, .T1, .T2]
    (by intro n; cases n <;> simp)

/-- The use of a name of WireGuard. -/
def wgUse : WGName → Use
  | .T1 | .T2 => .key
  | .K1 | .K2 | .K5 => .mac
  | .CK1 | .CK2 | .CK3 | .CK4 | .CK5 => .chain
  | .TAU => .pub
  | _ => .internal

/-- **The key schedule of WireGuard as a stage list.** The pre-shared key is a base name; its
extract is keyed by the chaining key as the salt and the key as input key material, which is the
`ikm` kind of the graph. -/
def wgSpec : KSSpec WGName HLab where
  stages :=
    [⟨.P1, .CK0, .dh .DH, [(.CK1, .one), (.K1, .two)]⟩,
      ⟨.P2, .CK1, .dh .DH, [(.CK2, .one), (.K2, .two)]⟩,
      ⟨.P3, .CK2, .dh .DH, [(.CK3, .one), (.K3, .two)]⟩,
      ⟨.P4, .CK3, .dh .DH, [(.CK4, .one), (.K4, .two)]⟩,
      ⟨.P5, .CK4, .psk .Q, [(.CK5, .one), (.TAU, .two), (.K5, .three)]⟩,
      ⟨.P6, .CK5, .cnst .ZIKM, [(.T1, .one), (.T2, .two)]⟩]
  srcs := [.DH]
  bases := [.CK0, .Q]
  consts := [.ZIKM]
  macs := []
  use := wgUse

/-- The session-key names of WireGuard are the two transport keys. -/
theorem wgSpec_keyNames : wgSpec.keyNames = [.T1, .T2] := rfl

/-- **The stage list of WireGuard is well formed.** -/
theorem wgSpec_wf : wgSpec.WF where
  prks_nodup := by decide
  outs_nodup := by decide
  disj := by decide
  lab_nodup := by decide
  key_xpd := by
    intro n hn
    rw [wgSpec_keyNames] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl <;> exact ⟨.P6, rfl⟩
  key_leaf := by
    intro n
    cases n <;> decide

end CatCrypt.Crypto.AKE.KSGen

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Stage

/-!
# Generic key-schedule square: EDHOC method 3 as a stage list

The key schedule of EDHOC (RFC 9528 §4.1) with authentication method 3 (static Diffie–Hellman keys
on both sides) as a stage list of the generic square, and its key-schedule instance over the salted
oracle Diffie–Hellman source.

| stage | extract | salt | input | outputs (`EDHOC_KDF` label) |
|---|---|---|---|---|
| 2e | `PRK_2e` | `TH_2` | `G_XY` | `KEYSTREAM_2` (0), `SALT_3e2m` (1) |
| 3e2m | `PRK_3e2m` | `SALT_3e2m` | `G_RX` | `MAC_2` (2), `K_3` (3), `IV_3` (4), `SALT_4e3m` (5) |
| 4e3m | `PRK_4e3m` | `SALT_4e3m` | `G_IY` | `MAC_3` (6), `PRK_out` (7), `K_4` (8), `IV_4` (9) |

The salt `TH_2` of the first extract is a public value; it is a base name whose key the protocol
registers as dishonest, so that the extract by the source is honest exactly when the
Diffie–Hellman value is. The session key is `PRK_out`; the exporter and the key update (labels 10
and 11) are expands under it and stay outside the square, so that `PRK_out` is a leaf. The three
Diffie–Hellman values (ephemeral–ephemeral, responder static–initiator ephemeral, initiator
static–responder ephemeral) are values of one source.

* `EDName`, `edUse`, `edSpec`, `edSpec_wf`, `edSpec_keyNames`: the stage list, well formed, with
  the one session-key name `PRKout`.
* `EDFun`, `edF`, `edInst`, `edInst_G`: the functions and the key-schedule instance.
* `edInH`, `edKeys`, `usesOnce_edKeys`, `ed_run_split_early`: the key derivation of a session asks
  the steps of `PRKout` once, and the early sampling of `PRKout` in the split copy.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (sodhSource)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

/-- **The names of the EDHOC method 3 key schedule.** -/
inductive EDName where
  | TH2 | DH
  | PRK2e | KS2 | SALT3e2m
  | PRK3e2m | MAC2 | K3 | IV3 | SALT4e3m
  | PRK4e3m | MAC3 | PRKout | K4 | IV4
  deriving DecidableEq

/-- The names of EDHOC method 3 are finitely many. -/
instance : Fintype EDName :=
  Fintype.ofList
    [.TH2, .DH, .PRK2e, .KS2, .SALT3e2m, .PRK3e2m, .MAC2, .K3, .IV3, .SALT4e3m, .PRK4e3m, .MAC3,
      .PRKout, .K4, .IV4]
    (by intro n; cases n <;> simp)

/-- The use of a name of EDHOC method 3: `PRK_out` is the session key; the keystream, the two MAC
keys and the keys and nonces of the authenticated encryption of messages 3 and 4 are read under a
transcript; the two salts chain the stages. -/
def edUse : EDName → Use
  | .PRKout => .key
  | .KS2 | .MAC2 | .MAC3 | .K3 | .IV3 | .K4 | .IV4 => .mac
  | .SALT3e2m | .SALT4e3m => .chain
  | _ => .internal

/-- **The key schedule of EDHOC method 3 as a stage list**, with the labels of `EDHOC_KDF`. -/
def edSpec : KSSpec EDName ℕ where
  stages :=
    [⟨.PRK2e, .TH2, .dh .DH, [(.KS2, 0), (.SALT3e2m, 1)]⟩,
      ⟨.PRK3e2m, .SALT3e2m, .dh .DH, [(.MAC2, 2), (.K3, 3), (.IV3, 4), (.SALT4e3m, 5)]⟩,
      ⟨.PRK4e3m, .SALT4e3m, .dh .DH, [(.MAC3, 6), (.PRKout, 7), (.K4, 8), (.IV4, 9)]⟩]
  srcs := [.DH]
  bases := [.TH2]
  consts := []
  macs := []
  use := edUse

/-- The session key of EDHOC is `PRK_out`. -/
theorem edSpec_keyNames : edSpec.keyNames = [.PRKout] := rfl

/-- **The stage list of EDHOC method 3 is well formed.** -/
theorem edSpec_wf : edSpec.WF where
  prks_nodup := by decide
  outs_nodup := by decide
  disj := by decide
  lab_nodup := by decide
  key_xpd := by
    intro n hn
    rw [edSpec_keyNames] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn
    exact ⟨.PRK4e3m, rfl⟩
  key_leaf := by
    intro n
    cases n <;> decide

/-- **The functions of the EDHOC schedule**: `EDHOC_Extract` at a Diffie–Hellman value,
`EDHOC_KDF` at a label and a digest of the context, the hash of the contexts, the zero key and the
default context. -/
structure EDFun (W A Hs Sec : Type) where
  /-- `EDHOC_Extract(salt, G)`. -/
  xdh : Sec → W → Sec
  /-- `EDHOC_KDF(prk, label, context)`. -/
  kdf : Sec → ℕ → Hs → Sec
  /-- The hash of the contexts. -/
  th : A → Hs
  /-- The zero key. -/
  zero : Sec
  /-- The default context. -/
  a0 : A

/-- The derivation function under a key of each name of EDHOC. -/
def edF {W A Hs Sec : Type} (F : EDFun W A Hs Sec) : EDName → Sec → DIn ℕ W Hs → Sec
  | _, k, .dh w => F.xdh k w
  | _, k, .xpd l d => F.kdf k l d
  | _, k, _ => k

variable {Sc W A Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Sec]

/-- **The key-schedule instance of EDHOC method 3** over the salted oracle Diffie–Hellman source
of `G`. The keying names in topological order are the three extracted keys. -/
noncomputable def edInst (G : DHGroup Sc W) (u : PMF Sec) (F : EDFun W A Hs Sec)
    (chk : EDName → GH EDName (ℕ × W) A → A → Bool) :
    KDInst EDName ℕ (ℕ × W) Unit W W A Hs Sec :=
  edSpec.toInst u (edF F) F.th F.zero F.a0 chk (fun _ => sodhSource G F.xdh u)
    [.PRK2e, .PRK3e2m, .PRK4e3m]

/-- The graph of the instance is the graph of the stage list. -/
theorem edInst_G (G : DHGroup Sc W) (u : PMF Sec) (F : EDFun W A Hs Sec)
    (chk : EDName → GH EDName (ℕ × W) A → A → Bool) : (edInst G u F chk).G = edSpec.graph :=
  rfl

/-- The input handle of a stage of EDHOC: the source handle `sh p` of the stage with extracted
name `p`. -/
def edInH {SH : Type} (sh : EDName → SH) (st : Stage EDName ℕ) : GH EDName SH A :=
  match st.inp with
  | .dh n => .src n (sh st.prk)
  | .psk n => .base n 0
  | .cnst n => .const n

variable {T VK SK Sig α : Type}

/-- **The key derivation of a session of EDHOC method 3**: the three stages from the handle of the
public salt `TH_2`, with the source handle `sh p` of each Diffie–Hellman value and the context
`ctx n` of each expanded name (`TH_2`, `context_2`, `TH_3`, `context_3`, `TH_4`). -/
def edKeys {SH : Type} (ctx : EDName → A) (hth2 : GH EDName SH A) (sh : EDName → SH)
    (fail : KProg EDName ℕ SH Unit W W A Hs Sec T VK SK Sig α)
    (k : List (List (GH EDName SH A)) → KProg EDName ℕ SH Unit W W A Hs Sec T VK SK Sig α) :
    KProg EDName ℕ SH Unit W W A Hs Sec T VK SK Sig α :=
  chainProg ctx (edInH sh) fail edSpec.stages hth2 k

/-- **The key derivation of a session asks the steps of `PRK_out` once.** -/
theorem usesOnce_edKeys {SH : Type} (Al : GAlg T VK SK Sig Sec) (ctx : EDName → A)
    (hth2 : GH EDName SH A) (sh : EDName → SH)
    (fail : KProg EDName ℕ SH Unit W W A Hs Sec T VK SK Sig α)
    (k : List (List (GH EDName SH A)) → KProg EDName ℕ SH Unit W W A Hs Sec T VK SK Sig α)
    (m : EDName) (hm : m ∈ edSpec.keyNames) (hf : UsesOnce (nuL m) true (fail.toAdv Al))
    (hk : ∀ r, UsesOnce (nuL m) true ((k r).toAdv Al)) :
    UsesOnce (nuL m) false ((edKeys ctx hth2 sh fail k).toAdv Al) :=
  usesOnce_chainProg_spec Al m _ _ fail edSpec edSpec_wf hm hf hth2 k hk

variable [DecidableEq A] [DecidableEq Hs]

/-- **Early sampling for EDHOC method 3**: the value of `PRK_out` in the split copy of the
simulator may be drawn first for a program that asks its steps once. -/
theorem ed_run_split_early (G : DHGroup Sc W) (u : PMF Sec) (F : EDFun W A Hs Sec)
    (chk : EDName → GH EDName (ℕ × W) A → A → Bool) {β : Type}
    (P : OracleAdv (HQ EDName ℕ (ℕ × W) Unit W A Hs Sec) (HA EDName (ℕ × W) W A Hs Sec) β)
    (hP : ∀ m ∈ edSpec.keyNames, UsesOnce (nuL m) false P)
    (s : (gksSplit (edInst G u F chk) edSpec.keyNames).State) :
    OracleAdv.run ((gksSplit (edInst G u F chk) edSpec.keyNames).oracle ()) P s =
      (patchDist u (fun _ => none) edSpec.keyNames).bind fun p' =>
        OracleAdv.run (ovTop (edInst G u F chk) edSpec.keyNames p') P s :=
  run_split_early_spec edSpec edSpec_wf (edInst G u F chk) rfl P hP s

end CatCrypt.Crypto.AKE.KSGen

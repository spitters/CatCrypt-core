/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.NoiseIK

/-!
# Noise IK and WireGuard: handle injectivity of the session keys

The obligation "injectivity of the expand arguments" of an instance (design note §4.2, `TrInj` and
`appHdl_inj` of TLS) asks that the handles of the session keys of a session determine the data
of the session. Noise IK expands at constant arguments, so the binding comes from the chain of
handles down to the source handles of the four Diffie–Hellman values.

The handles of a chain of stages are those the key-schedule layer answers: the extract of a stage
from the salt `hs` and the input `inH st` is `xtr prk hs (inH st)`, an expand at the name `n` is
`xpd n hp (arg n)` (as in `LeakTight`). `lastH` follows the chaining key (the first output of each
stage) through a list of stages.

## Main results

* `lastH_inj` — **generic**: for stages with non-empty outputs, the last chaining-key handle of a
  chain determines the first salt handle and the input handle of every stage.
* `ikKeyH`, `ikKeyH_inj` — the handle of a transport key of Noise IK determines the handle of the
  initial chaining key and the source handles of the four Diffie–Hellman extracts (es, ss, ee,
  se): two sessions with the same transport-key handle used the same four source handles.
* `ikKeyH_T1_ne_T2` — the two transport keys never share a handle, of the same session or of two
  sessions.
* `wgKeyH`, `wgKeyH_inj` — the same for WireGuard, where the pre-shared-key stage adds its base
  handle.
* Label injectivity (sibling labels distinct) is the field `lab_nodup` of `ikSpec_wf` and
  `wgSpec_wf`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Crypto.KeySchedule

section Chain

variable {N L SH A : Type}

/-- **The last chaining-key handle of a chain of stages**: the extract of each stage from the
salt handle and its input handle, the expand of its first output, which is the salt of the next
stage. -/
def lastH (arg : N → A) (inH : Stage N L → GH N SH A) : List (Stage N L) → GH N SH A → GH N SH A
  | [], hs => hs
  | st :: sts, hs => lastH arg inH sts
      ((st.outs.map fun o => GH.xpd o.1 (GH.xtr st.prk hs (inH st)) (arg o.1)).headD hs)

/-- **Handle injectivity of a chain of stages.** For stages with non-empty outputs, the last
chaining-key handle determines the first salt handle and the input handle of every stage. -/
theorem lastH_inj (arg : N → A) (inH inH' : Stage N L → GH N SH A) :
    ∀ (sts : List (Stage N L)) (hs hs' : GH N SH A), (∀ st ∈ sts, st.outs ≠ []) →
      lastH arg inH sts hs = lastH arg inH' sts hs' →
        hs = hs' ∧ ∀ st ∈ sts, inH st = inH' st
  | [], hs, hs', _, h => ⟨h, by simp⟩
  | st :: sts, hs, hs', hne, h => by
    obtain ⟨o, os, ho⟩ := List.exists_cons_of_ne_nil (hne st List.mem_cons_self)
    simp only [lastH, ho, List.map_cons, List.headD_cons] at h
    obtain ⟨h1, h2⟩ := lastH_inj arg inH inH' sts _ _ (fun st' hst => hne st' (by simp [hst])) h
    simp only [GH.xpd.injEq, GH.xtr.injEq, true_and, and_true] at h1
    obtain ⟨rfl, h3⟩ := h1
    refine ⟨rfl, fun st' hst => ?_⟩
    rcases List.mem_cons.mp hst with rfl | hst
    · exact h3
    · exact h2 st' hst

end Chain

/-! ## Noise IK -/

section IK

variable {SH A : Type}

/-- **The handle of the transport key `n` of a Noise IK session** from the handle `hck0` of the
initial chaining key, the source handles `sh Pᵢ` and the expand arguments `a0`: the expand at `n`
of the extract of `Split()` from the last chaining key and the empty input key material. -/
def ikKeyH (a0 : A) (hck0 : GH IKName SH A) (sh : IKName → SH) (n : IKName) : GH IKName SH A :=
  GH.xpd n (GH.xtr .P5 (lastH (fun _ => a0) (ikInH sh) (ikSpec.stages.take 4) hck0)
    (.const .ZIKM)) a0

/-- **Handle injectivity of Noise IK.** Two sessions whose transport keys at the name `n` have
the same handle started from the same initial chaining-key handle and used the same source handles
at the four Diffie–Hellman extracts. -/
theorem ikKeyH_inj (a0 : A) {hck0 hck0' : GH IKName SH A} {sh sh' : IKName → SH} {n n' : IKName}
    (h : ikKeyH a0 hck0 sh n = ikKeyH a0 hck0' sh' n') :
    n = n' ∧ hck0 = hck0' ∧ sh .P1 = sh' .P1 ∧ sh .P2 = sh' .P2 ∧ sh .P3 = sh' .P3 ∧
      sh .P4 = sh' .P4 := by
  simp only [ikKeyH, GH.xpd.injEq, GH.xtr.injEq, true_and, and_true] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨h0, hi⟩ := lastH_inj (fun _ => a0) (ikInH sh) (ikInH sh') (ikSpec.stages.take 4)
    hck0 hck0' (by decide) h
  have h1 := hi ⟨.P1, .CK0, .dh .DH, [(.CK1, .one), (.K1, .two)]⟩ (by simp [ikSpec])
  have h2 := hi ⟨.P2, .CK1, .dh .DH, [(.CK2, .one), (.K2, .two)]⟩ (by simp [ikSpec])
  have h3 := hi ⟨.P3, .CK2, .dh .DH, [(.CK3, .one), (.K3, .two)]⟩ (by simp [ikSpec])
  have h4 := hi ⟨.P4, .CK3, .dh .DH, [(.CK4, .one), (.K4, .two)]⟩ (by simp [ikSpec])
  simp only [ikInH, GH.src.injEq, true_and] at h1 h2 h3 h4
  exact ⟨rfl, h0, h1, h2, h3, h4⟩

/-- The two transport keys never share a handle. -/
theorem ikKeyH_T1_ne_T2 (a0 : A) (hck0 hck0' : GH IKName SH A) (sh sh' : IKName → SH) :
    ikKeyH a0 hck0 sh .T1 ≠ ikKeyH a0 hck0' sh' .T2 := fun h =>
  absurd (ikKeyH_inj a0 h).1 (by decide)

end IK

/-! ## WireGuard -/

section WG

variable {SH A : Type}

/-- The input handle of a stage of WireGuard: the source handle at a Diffie–Hellman stage, the
pre-shared key registered at the base name with the index `q`, the constant at `Split()`. -/
def wgInH (sh : WGName → SH) (q : ℕ) (st : Stage WGName HLab) : GH WGName SH A :=
  match st.inp with
  | .dh n => .src n (sh st.prk)
  | .psk n => .base n q
  | .cnst n => .const n

/-- The handle of the transport key `n` of a WireGuard session. -/
def wgKeyH (a0 : A) (hck0 : GH WGName SH A) (sh : WGName → SH) (q : ℕ) (n : WGName) :
    GH WGName SH A :=
  GH.xpd n (GH.xtr .P6 (lastH (fun _ => a0) (wgInH sh q) (wgSpec.stages.take 5) hck0)
    (.const .ZIKM)) a0

/-- **Handle injectivity of WireGuard**: the transport-key handle determines the initial
chaining-key handle, the four source handles and the index of the pre-shared key. -/
theorem wgKeyH_inj (a0 : A) {hck0 hck0' : GH WGName SH A} {sh sh' : WGName → SH} {q q' : ℕ}
    {n n' : WGName} (h : wgKeyH a0 hck0 sh q n = wgKeyH a0 hck0' sh' q' n') :
    n = n' ∧ hck0 = hck0' ∧ sh .P1 = sh' .P1 ∧ sh .P2 = sh' .P2 ∧ sh .P3 = sh' .P3 ∧
      sh .P4 = sh' .P4 ∧ q = q' := by
  simp only [wgKeyH, GH.xpd.injEq, GH.xtr.injEq, true_and, and_true] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨h0, hi⟩ := lastH_inj (fun _ => a0) (wgInH sh q) (wgInH sh' q') (wgSpec.stages.take 5)
    hck0 hck0' (by decide) h
  have h1 := hi ⟨.P1, .CK0, .dh .DH, [(.CK1, .one), (.K1, .two)]⟩ (by simp [wgSpec])
  have h2 := hi ⟨.P2, .CK1, .dh .DH, [(.CK2, .one), (.K2, .two)]⟩ (by simp [wgSpec])
  have h3 := hi ⟨.P3, .CK2, .dh .DH, [(.CK3, .one), (.K3, .two)]⟩ (by simp [wgSpec])
  have h4 := hi ⟨.P4, .CK3, .dh .DH, [(.CK4, .one), (.K4, .two)]⟩ (by simp [wgSpec])
  have h5 := hi ⟨.P5, .CK4, .psk .Q, [(.CK5, .one), (.TAU, .two), (.K5, .three)]⟩
    (by simp [wgSpec])
  simp only [wgInH, GH.src.injEq, GH.base.injEq, true_and] at h1 h2 h3 h4 h5
  exact ⟨rfl, h0, h1, h2, h3, h4, h5⟩

end WG

end CatCrypt.Crypto.AKE.KSGen

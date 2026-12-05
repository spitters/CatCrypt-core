/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Output
public import CatCryptCore.Crypto.KeySchedule.TLS

/-!
# The output step of the TLS 1.3 key schedule

The output node (`out_node_le`) at the generated game of TLS 1.3: its pre-image finder of the
derivation functions is a pre-image finder of the expand functions, the output names being
expanded names. The step is hop 9 of the generated second chain, and Theorem 4.5 of BDEFKK
(IACR ePrint 2021/467) at one resumption level holds with the pre-image advantage of the expand
functions at sampled targets and `q² · collProb u id` in place of the hop term of the output
names.

## Main definitions

* `tlsXpdPre` — a pre-image finder of the derivation functions as a finder of the expand
  functions.
* `tlsT45TailP`, `tlsT45BoundP` — the bound of `tls_ks_t45_out`.

## Main results

* `tls_pre_xpd_le` — a pre-image under the derivation function of an expanded name is a
  pre-image under the expand functions.
* `tls_out_le` — hop 9 of the generated second chain of TLS 1.3.
* `tls_ks_t45_out` — `tls_ks_t45` with the term of the output names at the expand functions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Adversary CR_Search_Advantage)
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KH KSF Par Lab LabOK SrcReps thScheme xtrScheme
  xpdScheme Pat patAct)
open scoped ENNReal

variable {SH SQ SA W A Hs Sec : Type}
variable [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
variable [Fintype Sec] [Nonempty Sec]

/-- **A pre-image finder of the derivation functions as a finder of the expand functions.** -/
def tlsXpdPre (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (Adv : OracleAdv Unit Sec (CollIn (tlsInst π) T)) :
    OracleAdv Unit Sec (xpdScheme π.F).Input :=
  Adv.bind fun x => .ret (tlsXpdIn π.F x.1)

omit [DecidableEq SH] [DecidableEq A] in
/-- The derivation function of an expanded name of TLS 1.3 at an input is the expand function at
the image of the input under `tlsXpdIn`. -/
theorem tls_hash_xpd (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (hT : ∀ n, T n = true → (tlsInst π).G.isXpd n = true) (a : CollIn (tlsInst π) T) :
    ((collScheme (tlsInst π) T).hash () a : Sec) =
      (xpdScheme π.F).hash () (tlsXpdIn π.F a.1) := by
  obtain ⟨⟨n, k, x⟩, hTn, hx⟩ := a
  have hxp := hT n hTn
  dsimp only at hx
  cases n <;> cases x <;>
    simp only [KDGraph.inK, KDGraph.isXpd, tlsInst, tlsGraph, tlsKind,
      Bool.false_eq_true] at hx hxp <;>
    simp_all [KDInst.fC, tlsInst, tlsGraph, tlsKind, KDGraph.keyName, tlsF, tlsXpdIn]

omit [DecidableEq SH] [DecidableEq A] in
/-- **A pre-image under the derivation function of an expanded name of TLS 1.3 is a pre-image
under the expand functions.** -/
theorem tls_pre_xpd_le (π : Par SH SQ SA W A Hs Sec) (T : KSName → Bool)
    (hT : ∀ n, T n = true → (tlsInst π).G.isXpd n = true)
    (Adv : OracleAdv Unit Sec (CollIn (tlsInst π) T)) :
    preAdv π.u ((collScheme (tlsInst π) T).hash ()) Adv ≤
      preAdv π.u ((xpdScheme π.F).hash ()) (tlsXpdPre π T Adv) := by
  unfold preAdv tlsXpdPre
  rw [OracleAdv.run_bind]
  simp only [OracleAdv.run_ret]
  refine le_of_eq ?_
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  refine congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _) (funext fun x => ?_))
  change PMF.pure (decide ((collScheme (tlsInst π) T).hash () x.1 ∈ x.2)) =
    PMF.pure (decide ((xpdScheme π.F).hash () (tlsXpdIn π.F x.1.1) ∈ x.2))
  rw [tls_hash_xpd π T hT x.1]

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
  [Fintype Sec] [Nonempty Sec] in
/-- **The configuration before the output step of TLS 1.3**: an expanded name has pattern `D`,
sampled honest keys and no constant handle. -/
theorem tls_out_cfg (π : Par SH SQ SA W A Hs Sec) (n : KSName)
    (hn : (tlsInst π).G.isXpd n = true) :
    (tlsSeq2 π 9).P n = .D ∧ (tlsSeq2 π 9).I n = true ∧ (tlsInst π).G.zeroH n = false := by
  cases n <;> first | exact ⟨rfl, rfl, rfl⟩ | cases hn

/-- **The output step of TLS 1.3** (BDEFKK Lemma D.7, second term, with Lemma E.9, Inequality
(13)), hop 9 of the generated second chain, for output names that are expanded names: the hop
is bounded by the pre-image advantage of the expand functions at sampled targets and
`q² · collProb u id`. -/
theorem tls_out_le (π : Par SH SQ SA W A Hs Sec)
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true) (q : ℕ)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool)
    (hq : (hopRed (tlsInst π) noN B).IsQueryBound q) :
    hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 9 B ≤
      preAdv π.u ((xpdScheme π.F).hash ())
          (tlsXpdPre π (tlsT2 π)
            (outPreRed (tlsInst π) (tlsSeq2 π 9) (tlsT2 π) (tlsD2 π)
              (hopRed (tlsInst π) noN B))) +
        (q : ℝ≥0∞) ^ 2 * collProb π.u id := by
  have h := out_node_le (tlsInst π) (tlsSeq2 π 9) (tlsT2 π) (tlsD2 π) hOx hOx
    (fun n hn => (tls_out_cfg π n (hOx n hn)).1)
    (fun n hn => (tls_out_cfg π n (hOx n hn)).2.1)
    (fun n hn => (tls_out_cfg π n (hOx n hn)).2.2) q B hq
  refine le_trans ?_ (h.trans (add_le_add (tls_pre_xpd_le π (tlsT2 π) (fun _ h => h) _) le_rfl))
  exact le_of_eq rfl

/-- **The terms of the second phase with the output step at the expand functions**: the terms
of `tlsT45Tail` with the pre-image advantage of the expand functions at sampled targets and
`q² · collProb u id` in place of the hop term of the output names. -/
noncomputable def tlsT45TailP (π : Par SH SQ SA W A Hs Sec) (q : ℕ)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    ℝ≥0∞ :=
  KeyedGame.advantage (π.src.game false) (π.src.game true)
      (srcRed (tlsInst π) (cfgResalt (tlsInst π)) .KEM (hopRed (tlsInst π) noN B)) +
    (hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 1 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 2 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 3 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 4 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 5 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 6 B +
      hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) 7 B +
      winPr (tlsInst π) (tlsSeq2 π 8) noN (hopRed (tlsInst π) noN B) +
      (preAdv π.u ((xpdScheme π.F).hash ())
          (tlsXpdPre π (tlsT2 π)
            (outPreRed (tlsInst π) (tlsSeq2 π 9) (tlsT2 π) (tlsD2 π)
              (hopRed (tlsInst π) noN B))) +
        (q : ℝ≥0∞) ^ 2 * collProb π.u id))

variable [Fintype Hs] [Nonempty Hs]

/-- **The bound of Theorem 4.5 with the output step at the expand functions**: the collision
terms of `tlsT45Bound` and the maximum over `advI i` of `tlsT45TailP`. -/
noncomputable def tlsT45BoundP (π : Par SH SQ SA W A Hs Sec) (rp : SrcReps π.src π.F.xhs)
    (q : ℕ)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool) :
    ℝ≥0∞ :=
  (CR_Search_Advantage (thScheme π.F)
        (hashAdv (tlsInst π) (cfgReal (tlsInst π)) (hopRed (tlsInst π) noN B)) +
      (CR_Search_Advantage (xtrScheme π.F)
          (tlsXtrAdv π (tlsT1 π)
            (collAdv (tlsInst π) (tlsSeq1 π 1) (tlsT1 π) (tlsD1 π) (fun _ => rp.rval) B)) +
        CR_Search_Advantage (xpdScheme π.F)
          (tlsXpdAdv π (tlsT1 π)
            (collAdv (tlsInst π) (tlsSeq1 π 1) (tlsT1 π) (tlsD1 π) (fun _ => rp.rval) B))) +
      CR_Search_Advantage (xpdScheme π.F)
        (tlsXpdAdv π (tlsT2 π)
          (collAdv (tlsInst π) (tlsSeq1 π 2) (tlsT2 π) (tlsD2 π) (fun _ => rp.rval) B))) +
    max (tlsT45TailP π q (advI false B)) (tlsT45TailP π q (advI true B))

/-- **Theorem 4.5 of BDEFKK at one resumption level for TLS 1.3, on the generated game, with
the output step at the expand functions.** For every adversary `B` of the key-schedule game
whose hop reductions at `advI i B` ask at most `q` queries, and output names that are expanded
names, the advantage between the real game and the ideal game with the simulator `ksSim` is at
most `tlsT45BoundP`: the bound of `tls_ks_t45` with the hop term of the output names replaced by
the pre-image advantage of the expand functions at sampled targets, at an explicit finder, and
`q² · collProb u id`. -/
theorem tls_ks_t45_out (π : Par SH SQ SA W A Hs Sec) (rp : SrcReps π.src π.F.xhs)
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true) (q : ℕ)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool)
    (hq : ∀ i, (hopRed (tlsInst π) noN (advI i B)).IsQueryBound q) :
    KeyedGame.advantage (gks (tlsInst π) (cfgReal (tlsInst π))) (gksIdeal (tlsInst π)) B ≤
      tlsT45BoundP π rp q B := by
  refine (tls_ks_t45 π rp B).trans ?_
  unfold tlsT45Bound tlsT45BoundP tlsT45Tail tlsT45TailP
  exact add_le_add le_rfl (max_le_max
    (add_le_add le_rfl (add_le_add le_rfl (tls_out_le π hOx q _ (hq false))))
    (add_le_add le_rfl (add_le_add le_rfl (tls_out_le π hOx q _ (hq true)))))

end CatCrypt.Crypto.KeySchedule

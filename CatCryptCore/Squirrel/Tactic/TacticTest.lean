/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.Auto
public import CatCryptCore.Squirrel.StructuralExamples
public import CatCryptCore.Squirrel.Examples.HashLock
public import CatCryptCore.Squirrel.Examples.BasicHash
public import CatCryptCore.Squirrel.Examples.YubiKey
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Squirrel.State.RFBirthday
public import CatCryptCore.Squirrel.State.NameGuess
public import CatCryptCore.Squirrel.State.CryptoS

/-!
# Tests of the step tactics of SquirrelLogic

The proofs of `guess_fa`, `guess_deduce`, `guess_rewrite`, `guess_fresh`, of the rule steps of
BasicHash and Hash Lock (`rewrite_cond`, `euf`, `prf_names`), and rule instances over protocols
with cells, written with the step tactics.

## Main results

* `guess_fresh_step`, `guess_rewrite_step`, `guess_fa_step`, `guess_deduce_step` — the structural
  proofs of `Structural.lean`.
* `guess_trans_step`, `hyb_equiv_step`, `echo_fresh_global_step` — transitivity, induction over
  the rounds and global freshness.
* `hl_equiv_rw_step`, `bh_equiv_fresh_step` — the rule steps of Hash Lock and BasicHash.
* `yubikey_injective_step`, `fresh_cells_step`, `intctxt_cells_step`, `trans_cells_step` — rules
  over protocols with cells.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Advantage)
open scoped ENNReal

/-- `guess_fresh` by `sq_fresh`; the bound `q / card Bool` is closed as `q / 2`. -/
theorem guess_fresh_step :
    SqHolds guessQ (freshFml (N := boolNames) () 1 fun _ _ => .input) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / 2 := by
  sq_fresh () 1 (fun _ _ => .input)

/-- `guess_rewrite` by `sq_sym`, `sq_rewrite_cond` and `sq_fresh`. -/
theorem guess_rewrite_step :
    Indist guessP.sys guessQ.sys fun _ Z => (Z.input.rounds : ℝ≥0∞) / 2 := by
  sq_sym
  sq_rewrite_cond
  sq_fresh () 1 (fun _ _ => .input)
  intro ν _ x hx
  sq_expand
  grind

/-- `guess_rewrite` with the last leaf by `sq_auto`. -/
theorem guess_rewrite_auto :
    Indist guessP.sys guessQ.sys fun _ Z => (Z.input.rounds : ℝ≥0∞) / 2 := by
  sq_sym
  sq_rewrite_cond
  sq_fresh () 1 (fun _ _ => .input)
  sq_auto

/-- `guess_fa` by `sq_fa`; the context is read from the goal. -/
theorem guess_fa_step :
    Indist (guessP.mapOut (.fst (.var ()))).sys (guessQ.mapOut (.fst (.var ()))).sys fun _ Z =>
      ((ctxEnv (A := oneAct) (.fst (.var ())) Z).input.rounds : ℝ≥0∞) / 2 := by
  sq_fa
  exact guess_rewrite

/-- `guess_deduce` by `sq_deduce`, the side conditions closed by the engine. -/
theorem guess_deduce_step :
    Indist guessP2.sys guessQ2.sys fun _ Z =>
      ((ctxEnv (A := oneAct) (.pair (.var ()) (.var ())) Z).input.rounds : ℝ≥0∞) / 2 := by
  sq_deduce (.pair (.var ()) (.var ())) (P := guessP) (Q := guessQ)
  exact guess_rewrite

/-- `guess_trans` by `sq_trans`. -/
theorem guess_trans_step :
    Indist guessP.sys guessQ1.sys fun _ Z => (Z.input.rounds : ℝ≥0∞) / 2 + 0 := by
  sq_trans guessQ
  · exact guess_rewrite
  · exact guessQ_fresh_global

/-- `hyb_equiv` by `sq_induction`. -/
theorem hyb_equiv_step :
    Indist (hyb 0).sys (hyb 2).sys fun ζ Z =>
      ∑ i ∈ Finset.range Z.input.rounds, hybBound i ζ Z + hybBound 1 ζ Z := by
  sq_induction hyb hybBound (hybBound 1) using hyb_succ, (by
    intro ζ Z
    rcases hr : Z.input.rounds with _ | _ | r
    · refine le_trans (Realizes.trans (hyb_succ 0) (hyb_succ 1) ζ Z) ?_
      simp [hybBound, hr]
    · exact hyb_succ 1 ζ Z
    · rw [hyb_stable (r + 1 + 1) (by omega)]
      exact le_trans ((fun _ => DistC.refl _ :
        Indist (hyb 2).sys (hyb 2).sys fun _ _ => 0) ζ Z) zero_le)

/-- `echo_fresh_global` by `sq_fresh` on an equivalence. -/
theorem echo_fresh_global_step :
    Indist (echoP.withOut () fun _ => .name () 0).sys
      (echoP.withOut () fun _ => .name () (Equiv.swap (0 : Fin 2) 1 0)).sys fun _ _ => 0 := by
  sq_fresh (P := echoP) () () (fun _ => 0) (Equiv.swap 0 1)

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- `sq_refl` at bound `0`. -/
theorem refl_step (P : SqProto N F A) : Indist P.sys P.sys fun _ _ => 0 := by
  sq_refl

/-- `sq_refl` at any bound. -/
theorem refl_le_step (P : SqProto N F A) (ε : SqBound F A) : Indist P.sys P.sys ε := by
  sq_refl

/-- `sq_enrich`. -/
theorem enrich_step {P Q : SqProto N F A} {ε : SqBound F A} (t : STm N F Unit)
    (h : Indist (P.mapOut (.pair (.var ()) t)).sys (Q.mapOut (.pair (.var ()) t)).sys ε) :
    Indist P.sys Q.sys fun ζ Z => ε (ζ × SqMsg F) (ctxEnv (.fst (.var ())) Z) := by
  sq_enrich t
  exact h

/-- `sq_collision` on a protocol without cells. -/
theorem collision_step (hs : HashScheme) (k : N.Sym) (i₀ : N.Idx k) (e : hs.Key ≃ N.Val k)
    (enc : SqMsg F → hs.Input) (u v : (a : A.Act) → A.Ix a → STm N F Empty)
    (P : SqProto N F A) :
    SqHolds P (crFml hs k i₀ e enc u v) fun _ Z =>
      CR_Search_Advantage hs (crRed hs k i₀ e enc u v P Z) := by
  sq_collision hs k i₀ e enc u v

/-- `sq_weaken`. -/
theorem weaken_step (P : SqProto N F A) (φ ψ : NameVal N → Entry A (SqMsg F) → Bool)
    (δ : SqBound F A) (h : SqHolds P φ δ) (hφ : ∀ ν x, φ ν x = true → ψ ν x = true) :
    SqHolds P ψ δ := by
  sq_weaken (φ := φ) using h, hφ

/-- `sq_fresh` over protocols with cells, by `fresh_localS`. -/
theorem fresh_cells_step (P : SqProtoS N F A C) (s : N.Sym) (y : N.Idx s)
    (t : (a : A.Act) → A.Ix a → STm N F Empty) (hP : P.Fresh s y)
    (ht : ∀ a i, (t a i).occurs s y = false) :
    SqHoldsHS P (fun ν _ x => freshFml s y t ν x) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  sq_fresh s y t using hP, ht

/-- `sq_intctxt` over protocols with cells. -/
theorem intctxt_cells_step (P : SqProtoS N F A C) (d : EncSpot N F) (hP : P.EncPos d) :
    SqHoldsHS P (P.ctxtFml d) fun _ Z => IntCtxt_Advantage d.sch (P.intCtxtRed d Z) := by
  sq_intctxt d using hP

/-- `sq_sym` and `sq_trans` over protocols with cells. -/
theorem trans_cells_step {C' C'' : CellSig} (P : SqProtoS N F A C) (Q : SqProtoS N F A C')
    (R : SqProtoS N F A C'') (ε₁ ε₂ : SqBound F A) (h₁ : Indist P.sysS Q.sysS ε₁)
    (h₂ : Indist Q.sysS R.sysS ε₂) :
    Indist R.sysS P.sysS fun ζ Z => ε₁ ζ Z + ε₂ ζ Z := by
  sq_sym
  sq_trans Q
  · exact h₁
  · exact h₂

variable {np nj ns : ℕ} {V : Type} [Fintype V] [Nonempty V]
  (H : YkHs → YkMsg np nj V → YkMsg np nj V → YkMsg np nj V)

/-- `yubikey_injective` by `sq_intctxt`. -/
theorem yubikey_injective_step :
    SqHoldsHS (yubikey (ns := ns) H) ((yubikey H).ctxtFml (ykSpot H)) fun _ Z =>
      IntCtxt_Advantage (ykSpot H).sch ((yubikey H).intCtxtRed (ykSpot H) Z) := by
  sq_intctxt (ykSpot H) using yubikey_encPos H

end CatCrypt.Crypto.SquirrelLogic.Examples

namespace CatCrypt.Crypto.SquirrelLogic.Examples.HashLock

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
  (H : V → Msg (hNames k m V) R → R)

open Classical in
/-- `hl_equiv_rw` by `sq_rewrite_cond` and `sq_euf`. -/
theorem hl_equiv_rw_step (κ : Fin k × Fin m → KIdx k m) :
    Indist (hl H κ).sys (hlRw H κ).sys fun _ Z =>
      PRF_q_Advantage (G H) (EUFCheck.prfAdv Msg.dat ((hl H κ).eufAdv HSym.key Msg.dat Z)) +
        ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  sq_rewrite_cond
  sq_euf HSym.key () using hl_keyPos H κ, (fun _ _ h => Msg.dat.inj h),
    (fun _ _ _ => by simp [nameValOf, G]), hl_chkCount H κ, condAgree_of_eufFml H κ

end CatCrypt.Crypto.SquirrelLogic.Examples.HashLock

namespace CatCrypt.Crypto.SquirrelLogic.Examples.BasicHash

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
  (H : V → Msg (uNames k m V R) R → R)

open Classical in
/-- `bh_equiv_fresh` by `sq_trans`, `sq_rewrite_cond`, `sq_euf` and `sq_prf`. -/
theorem bh_equiv_fresh_step (κ : Fin k × Fin m → KIdx k m) :
    Indist (bh H κ).sys (bhFresh H).sys fun _ Z =>
      (PRF_q_Advantage (G H) (EUFCheck.prfAdv Msg.dat ((bh H κ).eufAdv USym.key Msg.dat Z)) +
        ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) +
      (PRF_q_Advantage (G H) (prfRed (bhRw H κ) USym.key Msg.dat Z) +
        ((spot H κ).collCard : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹) := by
  sq_trans (bhRw H κ)
  · sq_rewrite_cond
    sq_euf USym.key () using bh_keyPos H κ, (fun _ _ h => Msg.dat.inj h),
      (fun _ _ _ => by simp [nameValOf, G]), bh_chkCount H κ, condAgree_of_eufFml H κ
  · rw [← bhRw_toFresh]
    sq_prf (spot H κ) using bhRw_namePos H κ, (by decide : USym.nonce ≠ USym.key),
      (by decide : USym.fresh ≠ USym.nonce), (fun v => by simp [nameValOf]),
      rho_injective κ, (fun _ _ _ => by simp [nameValOf, G])

end CatCrypt.Crypto.SquirrelLogic.Examples.BasicHash

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.PKE.Games CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

section DDHCCA

variable [DecidableEq F.Fn] [DecidableEq F.Hs] {W X : Type} [Fintype X] [Nonempty X]
  [SampleableType W]

/-- `ddh_rule` by `sq_ddh`. -/
theorem ddh_rule_step (P : SqProto N F A) (d : DHSpot N F) (hP : P.DHSep d) (femb : F.Fn)
    (c : N.Sym) (ic : N.Idx c) (hfresh : P.Fresh c ic) (hab : d.a ≠ d.b) (hca : c ≠ d.a)
    (hcb : c ≠ d.b) (ι : W → F.D) (priv pub : X → W) (ecdh : W → W → W)
    (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : W ≃ N.Val c)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = .dat (ι (pub x)))
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = .dat (ι (pub y)))
    (hAB : ∀ x y, F.hash d.hdh (.name d.a (ea x)) (.name d.b (eb y)) =
      .dat (ι (ecdh (priv x) (pub y))))
    (hC : ∀ w, F.fn femb (.name c (ec w)) = .dat (ι w)) :
    Indist P.sys (P.ddhIdeal d femb c ic).sys fun _ Z =>
      DDH_Advantage (expDDH X priv pub ecdh) (ddhRed P d ι Z) := by
  sq_ddh using hP, hfresh, hab, hca, hcb, hA, hB, hAB, hC

/-- `cca1_rule` by `sq_cca1`. -/
theorem cca1_rule_step [DecidableEq (SqMsg F)] {PK SK : Type}
    (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (m m' : STm N F Empty) (hc : P.CCAPos d a₀ i₀ m m')
    (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
    (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
    (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
    (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
    (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
      S.enc (kg v).1 x w)
    (q : ℕ) (hq : ∀ a i, d.qCount (P.cond a i) + d.qCount (P.out a i) + d.qCount m +
      d.qCount m' + 1 ≤ q) :
    Indist (P.ccaAt d a₀ i₀ m).sys (P.ccaAt d a₀ i₀ m').sys fun _ Z =>
      indccaAdvantage S (ccaSplit S .empty ((P.ccaOProt d a₀ i₀ m m' pkMsg decMsg).reduction Z)
        (Z.input.rounds * q) (P.isQueryBound_ccaReduction d a₀ i₀ m m' pkMsg decMsg q hq Z)) := by
  sq_cca1 using hc, hkg, hpk, hdec, henc, hq

end DDHCCA

/-- `crypto_ruleS` by `sq_crypto_cells`. -/
theorem crypto_cells_step (E : GameEquiv N F) (P Q : SqProtoS N F A C) (D : SimProtoS E.I A C)
    {InvL InvR : NameVal N → SqHist F A × SqStore F C → Prop}
    {σL : NameVal N → SqHist F A × SqStore F C → E.L.game.State}
    {σR : NameVal N → SqHist F A × SqStore F C → E.R.game.State}
    (hL : D.DeducesS E.L P InvL σL) (hR : D.DeducesS E.R Q InvR σR) :
    Indist P.sysS Q.sysS fun _ Z => E.adv (D.oprot.reduction Z) := by
  sq_crypto_cells E D using hL, hR

/-- `nameGuess_ruleS` by `sq_name_guess`. -/
theorem name_guess_step (P Q : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (s : N.Sym) (y : N.Idx s) (hP : P.PointFresh tbl a₀ i₀ kt s y)
    (hQ : P.FreshAnswerAt Q tbl a₀ i₀ kt) :
    Indist P.sysS Q.sysS fun _ Z => (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  sq_name_guess tbl a₀ i₀ kt s y using hP, hQ

/-- `SqHoldsHS.of_inv` by `sq_invariant`. -/
theorem invariant_step (P : SqProtoS N F A C)
    (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool)
    (Inv : NameVal N → SqHist F A × SqStore F C → Prop)
    (hinit : ∀ ν, Inv ν ([], fun _ => none))
    (hpres : ∀ ν t e, Inv ν t → Inv ν (P.stepKS ν t e).1)
    (hgood : ∀ ν t, Inv ν t → locBadH φ (some ν, t.1) = false) :
    SqHoldsHS P φ fun _ _ => 0 := by
  sq_invariant using hinit, hpres, hgood

/-- `SqHolds.forall` by `sq_forall`. -/
theorem forall_step {ι : Type} (P : SqProto N F A) (J : Finset ι)
    (φ : ι → NameVal N → Entry A (SqMsg F) → Bool) (δ : ι → SqBound F A)
    (h : ∀ j ∈ J, SqHolds P (φ j) (δ j)) :
    SqHolds P (fun ν x => decide (∀ j ∈ J, φ j ν x = true)) fun ζ Z => ∑ j ∈ J, δ j ζ Z := by
  sq_forall J using h

/-- `SqProtoS.noHit_ruleS` by `sq_no_hit`. -/
theorem no_hit_step (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (s : N.Sym) (y : N.Idx s) (hP : P.PointFresh tbl a₀ i₀ kt s y) :
    SqHoldsHS P (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  sq_no_hit tbl a₀ i₀ kt using hP

/-- `SqProtoS.rfBirthday_ruleS` by `sq_birthday`. -/
theorem birthday_step (P : SqProtoS N F A C) (tbl : CRef C) (s : N.Sym)
    (ans : (a : A.Act) → A.Ix a → Option (N.Idx s)) (hP : P.TableLazy tbl s ans) :
    SqHoldsHS P (SqProtoS.tblDistinctFml P tbl) fun _ Z =>
      ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  sq_birthday tbl using hP

/-- `SqProtoS.lazyAnswers_ruleS` by `sq_lazy_answers`. -/
theorem lazy_answers_step (P : SqProtoS N F A C) (s : N.Sym)
    (ans : (a : A.Act) → A.Ix a → Option (N.Idx s)) (hP : P.LazyAns s ans)
    (avoid : SqHist F A → SqEv F A → List (SqMsg F)) (c : ℕ)
    (hav : ∀ h e, (avoid h e).length ≤ c * (h.length + 1)) :
    SqHoldsHS P (SqProtoS.lazyFml s ans avoid) fun _ Z =>
      (((c + 1) * Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  sq_lazy_answers avoid c using hP, hav

end CatCrypt.Crypto.SquirrelLogic

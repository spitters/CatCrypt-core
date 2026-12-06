/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.UC
public import CatCryptCore.Crypto.KeySchedule.LeakTight
public import CatCryptCore.Crypto.KeySchedule.OutputTLS
public import CatCryptCore.Crypto.KeySchedule.TLS

/-!
# Witnesses of the key-schedule headlines

The headlines `tls_ks_modular`, `tls_ks_t45`, `tls_ks_t45_out`, `ks_realizes` and `leak_tight`
at concrete parameters.

The TLS 1.3 parameters `wPar` have one-bit keys (`Sec = Bool`, honest keys uniform), one-bit
shared values, a one-point transcript hash, the label table of RFC 8446, the four application
outputs `CAT`, `SAT`, `EAM`, `RM`, and the KEM source `kemSource` of a one-bit KEM whose
ciphertext is its shared value, with the representatives `kemReps`. The adversary `wAdv` outputs
`true` and asks no query.

The instance `wLeak` of `leak_tight` has two names: a base name `false` and the name `true`
expanded from it, with one-bit keys.

## Main results

* `tls_ks_modular_witness`, `tls_ks_t45_witness`, `tls_ks_t45_out_witness`,
  `ks_realizes_witness` — the bounds at `wPar` and `wAdv`, with the remainder below `1`.
* `leak_tight_witness` — the leak adversary of `wLeak` has advantage at least `1 / 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par HsSource SrcReps rfcLab kemSource kemReps)
open scoped ENNReal

/-! ## The TLS 1.3 parameters -/

/-- The functions of the witness key schedule on one-bit keys: the extract steps negate or add
the shared value, the expand step and the binder return the key, and the hash is constant. -/
def wF : KSF Bool Unit Unit Bool where
  xes k := !k
  xhs k w := xor k w
  xas k := !k
  xpd k _ _ := k
  mac k _ := k
  th _ := ()
  a0 := ()
  zero := false

/-- The key generation of the one-bit KEM: the unit key pair. -/
noncomputable def wGen : PMF (Unit × Unit) := PMF.pure ((), ())

/-- The encapsulation of the one-bit KEM: a uniform bit, as ciphertext and shared value. -/
noncomputable def wEnc (_ : Unit) : PMF (Bool × Bool) :=
  (PMF.uniformFintype Bool).map fun c => (c, c)

/-- The decapsulation of the one-bit KEM: the ciphertext. -/
def wDec (_ : Unit) (c : Bool) : Bool := c

/-- **The witness parameters of the TLS 1.3 key schedule**: uniform one-bit honest keys, the
labels of RFC 8446, the functions `wF`, the check that accepts every expand step, the KEM
source of `wGen`, `wEnc`, `wDec`, and the outputs `CAT`, `SAT`, `EAM`, `RM`. -/
noncomputable def wPar : Par (ℕ × Bool) (Option ℕ) (Unit ⊕ Bool) Bool Unit Unit Bool where
  u := PMF.uniformFintype Bool
  lab := rfcLab
  F := wF
  chk _ _ _ := true
  src := kemSource wGen wEnc wDec wF.xhs (PMF.uniformFintype Bool)
  O n := decide (n = .CAT) || decide (n = .SAT) || decide (n = .EAM) || decide (n = .RM)

/-- The representatives of the source of `wPar`: those of the KEM source. -/
noncomputable def wReps : SrcReps wPar.src wPar.F.xhs :=
  kemReps wGen wEnc wDec wF.xhs (PMF.uniformFintype Bool)

/-- The adversary of the witnesses: it outputs `true` and asks no query. -/
def wAdv : OracleAdv (HQ KSName String (ℕ × Bool) (Option ℕ) Bool Unit Unit Bool)
    (HA KSName (ℕ × Bool) (Unit ⊕ Bool) Unit Unit Bool) Bool :=
  .ret true

/-- The collision probability of a uniform bit is `1 / 2`. -/
theorem collProb_uniform_bool : collProb (PMF.uniformFintype Bool) id = 2⁻¹ := by
  unfold collProb
  simp [PMF.uniformFintype_apply]

/-! ## The bounds -/

/-- **`tls_ks_modular` at `wPar` and `wAdv`.** Every term of `ksBound` is the advantage of a
hop reduction of the adversary, so the remainder of the bound is `0`, and `0 < 1`. -/
theorem tls_ks_modular_witness :
    KeyedGame.advantage (gks (tlsInst wPar) (cfgReal (tlsInst wPar))) (gksIdeal (tlsInst wPar))
        wAdv ≤ ksBound (tlsInst wPar) wAdv ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨tls_ks_modular wPar wAdv, zero_lt_one⟩

/-- **`tls_ks_t45` at `wPar`, `wReps` and `wAdv`.** The terms of `tlsT45Bound` are collision
search advantages of explicit finders, the advantage of the source reduction, hop terms and
the win probability of a hop reduction: each is a term of the adversary, so the remainder of
the bound is `0`, and `0 < 1`. -/
theorem tls_ks_t45_witness :
    KeyedGame.advantage (gks (tlsInst wPar) (cfgReal (tlsInst wPar))) (gksIdeal (tlsInst wPar))
        wAdv ≤ tlsT45Bound wPar wReps wAdv ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨tls_ks_t45 wPar wReps wAdv, zero_lt_one⟩

/-- **`tls_ks_t45_out` at `wPar`, `wReps`, the query bound `q = 1` and `wAdv`.** The outputs
of `wPar` are expanded names, and the hop reductions of `wAdv` ask no query. The remainder of
`tlsT45BoundP` is the statistical term `q² · collProb u id = 1 / 2 < 1`. -/
theorem tls_ks_t45_out_witness :
    KeyedGame.advantage (gks (tlsInst wPar) (cfgReal (tlsInst wPar))) (gksIdeal (tlsInst wPar))
        wAdv ≤ tlsT45BoundP wPar wReps 1 wAdv ∧
      ((1 : ℕ) : ℝ≥0∞) ^ 2 * collProb wPar.u id < 1 := by
  refine ⟨tls_ks_t45_out wPar wReps ?_ 1 wAdv ?_, ?_⟩
  · intro n hn
    cases n <;> simp_all [wPar, tlsInst, tlsGraph, tlsKind, KDGraph.isXpd]
  · intro i
    trivial
  · change ((1 : ℕ) : ℝ≥0∞) ^ 2 * collProb (PMF.uniformFintype Bool) id < 1
    rw [collProb_uniform_bool]
    simp

/-- **`ks_realizes` at `tlsInst wPar` and the protocol `OProt.oracle`**, which forwards each
query to the key schedule. Every term of `ksBound` is the advantage of a hop reduction of the
environment, so the remainder of the bound is `0`, and `0 < 1`. -/
theorem ks_realizes_witness :
    RealizesSim ((OProt.oracle).sys (gks (tlsInst wPar) (cfgReal (tlsInst wPar))))
        (OProt.oracle.sys (outPkg (tlsInst wPar))) (ksSimulator (tlsInst wPar) OProt.oracle)
        (fun _ Z => ksBound (tlsInst wPar) (OProt.oracle.reduction Z)) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨ks_realizes (tlsInst wPar) OProt.oracle, zero_lt_one⟩

/-! ## Tightness of the closure -/

/-- The graph of `wLeak`: the base name `false` and the name `true` expanded from it. -/
def wLeakG : KDGraph Bool Unit where
  kind
    | true => .xpd false
    | false => .base
  lab _ := some ()
  out _ := false
  zeroH _ := false

/-- A source that answers no extract, for the instance `wLeak`, which has no source name. -/
noncomputable def wNoSrc : HsSource Unit Unit Unit Unit Bool where
  game _ :=
    { Key := Unit
      State := Unit
      keyDist := PMF.pure ()
      oracle := fun _ σ _ => PMF.pure (.inr none, σ)
      init := () }
  dh :=
    { Key := Unit
      State := Unit
      keyDist := PMF.pure ()
      oracle := fun _ σ _ => PMF.pure (.inr none, σ)
      init := () }

/-- **The instance of the witness of `leak_tight`**: the graph `wLeakG`, uniform one-bit
keys, derivations that return the key, and the check that accepts every expand step. -/
noncomputable def wLeak : KDInst Bool Unit Unit Unit Unit Unit Unit Unit Bool where
  G := wLeakG
  u := PMF.uniformFintype Bool
  f _ k _ := k
  th _ := ()
  zero := false
  a0 := ()
  chk _ _ _ := true
  src _ := wNoSrc
  srcs := []
  order := [false]

/-- **`leak_tight` at `wLeak`**, the revealed base name `false`, and the handle of `true`
expanded from the first key of `false`: revealing `false` and sampling `true` is told apart from
the real game with advantage at least `1 - 1 / |Bool| = 1 / 2`. -/
theorem leak_tight_witness :
    (2 : ℝ≥0∞)⁻¹ ≤
      KeyedGame.advantage
        (gks (wLeak.rev fun m => !m || decide (m = true)) (cfgReal wLeak))
        (gks (wLeak.rev fun m => !m || decide (m = true)) ((cfgReal wLeak).idl (isN true)))
        (leakAdv wLeak (fun m => !m) (.xpd true (.base false 0) ())) := by
  have h := leak_tight wLeak rfl (fun m => !m) (.xpd true (.base false 0) ()) (by decide)
    (by decide) rfl rfl (fun _ => rfl) (fun n => if n then 1 else 0)
    (by
      intro n p hp
      cases n <;> cases p <;> simp_all [KDGraph.prnt, wLeak, wLeakG])
  simp only [Fintype.card_bool, Nat.cast_ofNat, ENNReal.one_sub_inv_two] at h
  exact h

end CatCrypt.Crypto.KeySchedule

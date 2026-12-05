/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.Pass.Hybrid

/-!
# Key secrecy with test oracles

CryptoVerif's `query secret k public_vars v̄` (and its `[onesession]` form): the key variable `k`
is indistinguishable from a fresh random value for an adversary that reads the variables `v̄` and
calls test oracles. The game with the test oracle answering the key, `return(k[ĩ])`, is the real
game; the game with the test answering a fresh draw, `y <-R t; return(y)`, is the random game. The
variables `v̄` are public when the game reveals them through its oracles; no further construction is
needed for them.

* **One session** (`Seq.secretKey`): the real and the random game are related by two game
  sequences that meet, as for bit secrecy (`Seq.secret`): the key test is a bit secrecy query of
  the family `Pkg.keyTest`.
* **Several sessions** (`Seq.secretKeySessions`): the test oracle is replicated `foreach i ≤ n`.
  The hybrid game (`hybridIntro`, core `GameLang/Pass/Hybrid.lean`) answers a fresh draw at the
  sessions below the parameter `k` and the key at the others; at `k ↦ 0` it is the real game and at
  `k ↦ N ≥ n` the random game (`hybrid_ends`). The step from `k ↦ j` to `k ↦ j + 1` changes the
  test at the session `j`, where the key is fresh: two game sequences from the hybrid game, run at
  the two valuations, meet at a game without `k`, which is the same game at both valuations
  (`Pkg.game_update`). The bound is the sum of the bounds of the sequences over the sessions
  (`hybrid_sound`).

## Main definitions

* `keyTestReal`, `keyTestRand` — the bodies of the real and the random test.
* `Pkg.keyTest` — the family of the real (`false`) and the random (`true`) game.

## Main results

* `Seq.secretKey` — secrecy of a key with one test session from two meeting sequences.
* `Seq.hybridStep` — a step of a hybrid from two sequences that meet at a game without the
  parameter.
* `Seq.secretKeySessions` — secrecy of a key with a test at every session, by the hybrid over the
  sessions.

## References

* Blanchet, *A computationally sound mechanized prover for security protocols*, IEEE TDSC 2008
  (secrecy queries, `public_vars`, `onesession`).

Search words: key secrecy, real or random, test oracle, public variables, one session,
multi-session, hybrid over sessions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## The test oracles -/

/-- The real test: `return(x[ĩ])`, making the oracle set of the site `next` available. -/
def keyTestReal {Imp : ImpSig S} (x : Var) (ix : List (Exp S)) (next : Site) : Body S Imp :=
  .ret [.var x ix] next

/-- The random test: `y <-R t; return(y)`, the draw read at the current replication indices
`cur`. -/
def keyTestRand {Imp : ImpSig S} (y : Var) (t : S.Ty) (cur : List RepIdx) (next : Site) :
    Body S Imp :=
  .sample y t (.ret [.var y (cur.map Exp.idx)] next)

/-- **The real and the random game.** The game `G` with the body at the path `p` of the oracle
set of the site `s` replaced by the real test (`false`) or the random test (`true`). -/
def Pkg.keyTest (G : Game S I) (s : Option Site) (p : Path) (real rand : Body S (ImpSig.empty S))
    (b : Bool) : Game S I :=
  G.replace s p (if b then rand else real)

/-! ## One session -/

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Secrecy of a key with one test session.** If a sequence from the real game and a sequence
from the random game return the same game, the random test is indistinguishable from the real one
at the sum of the bounds of the two sequences. -/
theorem Seq.secretKey (G : Game S I) (s : Option Site) (p : Path)
    (real rand : Body S (ImpSig.empty S)) {H : Game S I} (ss ss' : List (Step S I))
    (h₀ : (G.keyTest s p real rand false).WF) (h₁ : (G.keyTest s p real rand true).WF)
    (hH₀ : Seq.Hyp ρ enc ss (G.keyTest s p real rand false))
    (hH₁ : Seq.Hyp ρ enc ss' (G.keyTest s p real rand true))
    (hr₀ : Seq.run ss (G.keyTest s p real rand false) = some H)
    (hr₁ : Seq.run ss' (G.keyTest s p real rand true) = some H) :
    CvSecretBit (fun b => (G.keyTest s p real rand b).game ρ enc) fun ζ Z =>
      Seq.bound ρ enc ss (G.keyTest s p real rand false) ζ Z +
        Seq.bound ρ enc ss' (G.keyTest s p real rand true) ζ Z :=
  Seq.secret ρ enc (G.keyTest s p real rand) ss ss' h₀ h₁ hH₀ hH₁ hr₀ hr₁

/-! ## Several sessions -/

/-- **A step of a hybrid from two meeting sequences.** If a sequence run at `ρ[k ↦ j]` and a
sequence run at `ρ[k ↦ j + 1]` take the game `H` to the same game `H'` without the parameter `k`,
then `H` at `ρ[k ↦ j]` realizes `H` at `ρ[k ↦ j + 1]` at the sum of the bounds of the two
sequences. -/
theorem Seq.hybridStep (k : ParamId) (j : ℕ) {H H' : Game S I} (ss ss' : List (Step S I))
    (hH : H.WF) (hHyp : Seq.Hyp (Function.update ρ k j) enc ss H)
    (hHyp' : Seq.Hyp (Function.update ρ k (j + 1)) enc ss' H) (hr : Seq.run ss H = some H')
    (hr' : Seq.run ss' H = some H') (hk : H'.usesParam k = false) :
    Realizes (H.game (Function.update ρ k j) enc).sys (H.game (Function.update ρ k (j + 1)) enc).sys
      fun ζ Z => Seq.bound (Function.update ρ k j) enc ss H ζ Z +
        Seq.bound (Function.update ρ k (j + 1)) enc ss' H ζ Z := by
  have h₁ := Seq.sound (Function.update ρ k j) enc ss hH hHyp hr
  have h₂ := Seq.sound (Function.update ρ k (j + 1)) enc ss' hH hHyp' hr'
  rw [Pkg.game_update enc H' hk] at h₁
  rw [Pkg.game_update enc H' hk] at h₂
  exact Realizes.trans h₁ fun ζ => (h₂ ζ).symm

/-- **Secrecy of a key with a test at every session.** The hybrid game `H` of `hybridIntro`
answers the random test `rand` at the sessions `i < k` of the test at the path `p` and the real
test of `G` at the others. If, for each session `j < N` with `N ≥ ρ n`, two sequences run at
`ρ[k ↦ j]` and `ρ[k ↦ j + 1]` take `H` to the same game without `k`, the real game realizes the
game with the random test at every session at the sum over the sessions of the bounds of the
sequences. -/
theorem Seq.secretKeySessions {G H : Game S I} {s : Option Site} {p : Path} {i : RepIdx}
    {n k : ParamId} {rand : Body S (ImpSig.empty S)} (hI : hybridIntro s p i n k rand G = some H)
    (hnk : n ≠ k) (hG : G.usesParam k = false) (hG' : (G.replace s p rand).usesParam k = false)
    (hH : H.WF) (N : ℕ) (hN : ρ n ≤ N) (H' : ℕ → Game S I) (ss ss' : ℕ → List (Step S I))
    (hHyp : ∀ j < N, Seq.Hyp (Function.update ρ k j) enc (ss j) H)
    (hHyp' : ∀ j < N, Seq.Hyp (Function.update ρ k (j + 1)) enc (ss' j) H)
    (hr : ∀ j < N, Seq.run (ss j) H = some (H' j))
    (hr' : ∀ j < N, Seq.run (ss' j) H = some (H' j))
    (hk : ∀ j < N, (H' j).usesParam k = false) :
    Realizes (G.game ρ enc).sys ((G.replace s p rand).game ρ enc).sys fun ζ Z =>
      ∑ j ∈ Finset.range N, (Seq.bound (Function.update ρ k j) enc (ss j) H ζ Z +
        Seq.bound (Function.update ρ k (j + 1)) enc (ss' j) H ζ Z) := by
  obtain ⟨hend₀, hend₁⟩ := hybrid_ends (enc := enc) hI
  have e₀ := hend₀ (Function.update ρ k 0) (by simp)
  have e₁ := hend₁ (Function.update ρ k N) (by simp [Function.update_of_ne hnk, hN])
  rw [Pkg.game_update enc G hG] at e₀
  rw [Pkg.game_update enc _ hG'] at e₁
  have hhyb := hybrid_sound (ρ := ρ) (enc := enc) H k N
    (fun j ζ Z => Seq.bound (Function.update ρ k j) enc (ss j) H ζ Z +
      Seq.bound (Function.update ρ k (j + 1)) enc (ss' j) H ζ Z)
    fun j hj => Seq.hybridStep ρ enc k j (ss j) (ss' j) hH (hHyp j hj) (hHyp' j hj) (hr j hj)
      (hr' j hj) (hk j hj)
  intro ζ
  refine (((e₀ ζ).symm.triangle (hhyb ζ)).triangle (e₁ ζ)).mono fun Z => ?_
  simp

end CatCrypt.GameLang

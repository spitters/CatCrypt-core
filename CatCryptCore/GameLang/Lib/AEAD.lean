/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.Crypto.KeyedGames.AEAD
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# The AEAD game of the library

The single-sample real-or-random assumption of an AEAD scheme `D` at the plaintext `pt` and the
associated data `ad`, as an equivalence of side packages through replication. A signature of the
assumption (`AeadSyms`) has a type of keys and a type of ciphertexts, each uniform under its
decoding, the encoding of ciphertexts, and the symbols of the encryption of `pt` with `ad` under a
key and of the embedding of a ciphertext. The two one-shot games are the one-shot games of
stateless sides (`Side.game`) with one challenge oracle of no argument:

```
aeadReal:   k <-R kTy;  chal() := enc(k)        (the encryption of pt with ad under k)
aeadIdeal:  c <-R cTy;  chal() := emb(c)
```

Against every adversary within the grade, the advantage between their replications is the AEAD
advantage (`AEAD_Advantage`) of `D` at `pt` and `ad` against the single-sample adversary of the
reduction `aeadRed`, which asks each call as the challenge and reads the answer as its encoding
(`aead_adv`); `aeadLib` is the equivalence.

## Main results

* `AeadSyms`, `aeadRealSide`, `aeadIdealSide`, `aeadReal`, `aeadIdeal` — the signature, the sides
  and the one-shot games.
* `aeadRed` — the reduction to the challenge games.
* `accept_aeadReal`, `accept_aeadIdeal` — the replications as the challenge games.
* `aead_adv` — the advantage between the replications is the AEAD advantage.
* `aeadLib` — the AEAD equivalence of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

variable {S : CvSig} {W C AD : Type} [SampleableType W] [SampleableType C]

/-- **The signature of the real-or-random assumption** of `D` at `pt` and `ad`: a type of keys and
a type of ciphertexts whose default distributions are uniform under their decodings, the
encoding of ciphertexts, and the symbols `enc(k)` and `emb(c)`. -/
structure AeadSyms (S : CvSig) (W C AD : Type) [SampleableType W] [SampleableType C]
    (D : AEADDef W C AD) (pt : W) (ad : AD) where
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The key of a value. -/
  kOf : Val S → W
  /-- Keys are drawn uniformly. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = PMF.uniformFintype W
  /-- The type of ciphertexts. -/
  cTy : S.Ty
  /-- The ciphertext of a value. -/
  cOf : Val S → C
  /-- Ciphertexts are drawn uniformly. -/
  dist_c : (S.dist cTy).map (fun v => cOf ⟨cTy, v⟩) = PMF.uniformFintype C
  /-- The encoding of ciphertexts. -/
  cVal : C → Val S
  /-- The symbol of the encryption of `pt` with `ad`. -/
  encFn : S.Fn
  /-- The symbol of the embedding of a ciphertext. -/
  embFn : S.Fn
  /-- `enc(k)` encodes the encryption of `pt` with `ad` under the decoded key. -/
  interp_enc : ∀ k, S.interp encFn [k] = cVal (D.encrypt (kOf k) pt ad)
  /-- `emb(c)` encodes the decoded ciphertext. -/
  interp_emb : ∀ c, S.interp embFn [c] = cVal (cOf c)

variable {D : AEADDef W C AD} {pt : W} {ad : AD} (Y : AeadSyms S W C AD D pt ad)

/-- The challenge oracle. -/
def aeadOps : List AEADOrc := [.chal]

/-- The challenge oracle has no argument. -/
abbrev aeadArgTy (_ : AEADOrc) : List S.Ty := []

/-- Every oracle is listed. -/
theorem mem_aeadOps (o : AEADOrc) : o ∈ aeadOps := by cases o; simp [aeadOps]

/-- **The real side**: the key `0` and the challenge returning `enc(k)`. -/
def aeadRealSide : Side S AEADOrc where
  keys := [(0, Y.kTy)]
  args _ := []
  res _ := [.app Y.encFn [.var 0 []]]

/-- **The ideal side**: the ciphertext `0` and the challenge returning `emb(c)`. -/
def aeadIdealSide : Side S AEADOrc where
  keys := [(0, Y.cTy)]
  args _ := []
  res _ := [.app Y.embFn [.var 0 []]]

/-- The one-shot real game. -/
def aeadReal : Game S (slotIface S AEADOrc fun _ => 1) := (aeadRealSide Y).game aeadOps aeadArgTy

/-- The one-shot ideal game. -/
def aeadIdeal : Game S (slotIface S AEADOrc fun _ => 1) :=
  (aeadIdealSide Y).game aeadOps aeadArgTy

/-- **The reduction to the challenge games**: each call is asked as the challenge and each answer
`c` is read as its encoding. -/
noncomputable def aeadRed (B : OracleAdv (AEADOrc × List (Val S)) (List (Val S)) Bool) :
    OracleAdv AEADOrc C Bool :=
  OracleAdv.mapQueryAnswer Prod.fst (fun c => [Y.cVal c]) B

/-- The real side satisfies the side conditions of its package. -/
theorem aeadRealSide_toPkgOk : (aeadRealSide Y).toPkgOk aeadOps = true := by
  simp [Side.toPkgOk, aeadRealSide, aeadOps, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem aeadIdealSide_toPkgOk : (aeadIdealSide Y).toPkgOk aeadOps = true := by
  simp [Side.toPkgOk, aeadIdealSide, aeadOps, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The answer of the real side: the encoding of the encryption under the decoded key. -/
theorem aeadRealSide_answer (v : S.Car Y.kTy) (o : AEADOrc) (vs : List (Val S)) :
    (aeadRealSide Y).answer [⟨Y.kTy, v⟩] o vs = [Y.cVal (D.encrypt (Y.kOf ⟨Y.kTy, v⟩) pt ad)] := by
  simp [Side.answer, Side.keyMem, Side.keyVars, aeadRealSide, Mem.write, Mem.env, Exp.evalList,
    Exp.eval, Mem.empty, Y.interp_enc]

/-- The answer of the ideal side: the encoding of the decoded ciphertext. -/
theorem aeadIdealSide_answer (u : S.Car Y.cTy) (o : AEADOrc) (vs : List (Val S)) :
    (aeadIdealSide Y).answer [⟨Y.cTy, u⟩] o vs = [Y.cVal (Y.cOf ⟨Y.cTy, u⟩)] := by
  simp [Side.answer, Side.keyMem, Side.keyVars, aeadIdealSide, Mem.write, Mem.env, Exp.evalList,
    Exp.eval, Mem.empty, Y.interp_emb]

variable (nq : AEADOrc → ParamId)

/-- **The replication of the real game is the real challenge game.** -/
theorem accept_aeadReal (q : AEADOrc → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (AEADOrc × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((aeadReal Y).reuse q 0 nq).repl ρ dflt).accept B =
      (aeadRealGame D pt ad).accept (aeadRed Y B) := by
  rw [aeadReal, Side.reuse_game, Side.accept_toPkg _ aeadOps _ _ q ρ hρ mem_aeadOps
    (aeadRealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, aeadRed, OracleAdv.run_mapQueryAnswer]
  rw [show (aeadRealSide Y).keys = [(0, Y.kTy)] from rfl]
  simp only [keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rw [← Y.dist_k, PMF.bind_map]
  congr 2
  funext v
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [aeadRealSide_answer]
  simp [aeadChalOracle, PMF.pure_map]

/-- **The replication of the ideal game is the ideal challenge game.** -/
theorem accept_aeadIdeal (q : AEADOrc → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (AEADOrc × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((aeadIdeal Y).reuse q 0 nq).repl ρ dflt).accept B =
      (aeadIdealGame C).accept (aeadRed Y B) := by
  rw [aeadIdeal, Side.reuse_game, Side.accept_toPkg _ aeadOps _ _ q ρ hρ mem_aeadOps
    (aeadIdealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, aeadRed, OracleAdv.run_mapQueryAnswer]
  rw [show (aeadIdealSide Y).keys = [(0, Y.cTy)] from rfl]
  simp only [keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rw [← Y.dist_c, PMF.bind_map]
  congr 2
  funext u
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [aeadIdealSide_answer]
  simp [aeadChalOracle, PMF.pure_map]

/-- **The advantage of the AEAD game of the library.** Against every adversary within a grade
admitted by the replication parameters, the advantage between the replications of `aeadReal` and
`aeadIdeal` is the single-sample real-or-random advantage of `D` at `pt` and `ad` against the
adversary `aeadChalRed` of the reduction `aeadRed`. -/
theorem aead_adv (q : AEADOrc → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (AEADOrc × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((aeadReal Y).reuse q 0 nq).repl ρ dflt)
      (((aeadIdeal Y).reuse q 0 nq).repl ρ dflt) B =
        AEAD_Advantage D pt ad (aeadChalRed (aeadRed Y B)) := by
  rw [KeyedGame.advantage, accept_aeadReal Y nq q ρ hρ dflt B hB,
    accept_aeadIdeal Y nq q ρ hρ dflt B hB, accept_aeadRealGame, accept_aeadIdealGame]
  rfl

/-- **The AEAD equivalence of the library**: the replications of `aeadReal` and `aeadIdeal` with
the replication parameters `nq`, and the bound the AEAD advantage of the adversary of `aeadRed`,
at every grade. -/
noncomputable def aeadLib (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse aeadArgTy (fun _ => [Y.cTy]) (aeadReal Y) (aeadIdeal Y) 0 nq
    (fun a b _ => by cases a; cases b; rfl) dflt (fun _ => rfl) (fun o => by cases o; rfl)
    (fun _ => rfl) (fun o => by cases o; rfl)
    (fun _ B => AEAD_Advantage D pt ad (aeadChalRed (aeadRed Y B))) (fun _ => monotone_const)
    fun q ρ hρ B hB => (aead_adv Y nq q ρ (fun o => (hρ o).ge) dflt B hB).le

end CatCrypt.GameLang.Lib

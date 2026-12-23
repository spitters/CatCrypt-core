/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.QROMGame
public import CatCryptCore.GameLang.DrawBijection

/-!
# The T transform in the QROM as a GameLang game

The one-way-to-hiding step of the T transform (`Quantum/QROM/TTransformQROM.lean`) is a
`QGame` over the input `((pk, sk), m*, r, G)`. This module writes its games as GameLang games
with a quantum random oracle (`GameLang/QROMGame.lean`). The game `tlGame chRet tbRet` has two
oracles: `chal()`, available at the start, draws the key pair and the block `(m*, r, G)` of the
challenge message, the coin and the oracle table as one draw, and returns the terms `chRet`;
`tbl()`, made available by the return of `chal`, returns the table term `tbRet`, which the
quantum random-oracle package fetches at the first query. A one-round T adversary is the
adversary package `tlAdvQPkg`: it asks the challenge, prepares its initial state, alternates its
unitaries with queries of the random oracle, and measures its output.

The game of the adversary package against the GameLang game is the completely positive program
`tlCP` that draws the input, prepares the initial state and runs the adversary
(`tlGame_play_eq`); its acceptance probability is the weighted sum of `prOut`
(`prTrue_tlCP`). At the real table `G` this is `tOwAdvantage` (`prTrue_play_real`), at the
reprogrammed table `G[m* ↦ r]` it is `tOwAdvantage'` (`prTrue_play_rep`).

The change of variables `(m*, r, G) ↦ (m*, G m*, G[m* ↦ r])` of `tOwAdvantage'_eq` is the
draw-bijection pass `drawBij` of `GameLang/DrawBijection.lean` at the block: the reprogrammed game
and the game the pass returns have the same game against every adversary package with quantum
access to the random oracle (`tlRep_play_eq_sub`), and the latter has the challenge
`enc pk m* r` and the table `G`. This gives `tOwAdvantage'_eq` (`tOwAdvantage'_eq_drawBij`) and
the T-transform hop over the GameLang games (`tl_ow_le_fresh_add_find`).

## Main definitions

* `TlTy`, `tlCar`, `TlFn`, `tlSig` — the type codes, carriers, function symbols and signature.
* `TlOrc`, `tlI`, `tlEnc` — the oracles, the interface and its encodings.
* `tlGame` — the T game as a GameLang game; `chRep`, `tbReal`, `tbRep`, `chSub`, `tbSub` — its
  returned terms in the real, reprogrammed and substituted games.
* `tlBlkPerm` — the change of variables on the block.
* `tlRef` — the reference context of the game.
* `tlSegProg`, `tlAdvProg`, `tlAdvQPkg` — a one-round T adversary as a quantum package.
* `tlPMF`, `tlDist`, `tlCP` — the input distribution and the completely positive experiment.

## Main results

* `tlGame_play_eq_ref` — the GameLang game is its reference context against quantum adversaries.
* `tlGame_play_eq`, `prTrue_tlCP` — the game of the adversary package and its acceptance
  probability.
* `prTrue_play_real`, `prTrue_play_rep`, `prTrue_play_sub` — the three games.
* `drawBij_tlRep`, `tlRep_play_eq_sub` — the change of variables as the pass `drawBij`.
* `tOwAdvantage'_eq_drawBij` — `tOwAdvantage'_eq` through the GameLang games.
* `tl_ow_le_reprogrammed_add_find`, `tl_ow_le_fresh_add_find` — the real game accepts with
  probability at most that of the reprogrammed, and of the substituted, game plus
  `4 √(q · tFind)`.

## References

* [Hofheinz, Hövelmanns, Kiltz, A Modular Analysis of the Fujisaki–Okamoto Transformation,
  TCC 2017], §4.1, Theorem 4.4
* [Ambainis, Hamburg, Unruh, Quantum Security Proofs Using Semi-Classical Oracles,
  CRYPTO 2019], §3
* [Barthe, Grégoire, Zanella Béguelin, Formal Certification of Code-Based Cryptographic Proofs,
  POPL 2009]

Search words: GameLang, T transform, QROM, quantum random oracle, one-way-to-hiding, O2H,
reprogramming, change of variables, draw bijection, swapAt, OW-CPA, quantum package.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang.QROMTTransform

open CatCrypt.GameLang CatCrypt.GameLang.QROMGame
open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Quantum.QuantumPackage CatCrypt.Quantum.QuantumPackage.QProg
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open CatCrypt.Quantum.QROM
open CatCrypt.Crypto.PKE.Games (Scheme)
open scoped ENNReal

/-! ## The signature -/

/-- The type codes of the T game: the key pair, the block of the challenge message, the coin and
the oracle table, the public key, the ciphertext, the encoded target message, the table,
Booleans and replication indices. -/
inductive TlTy : Type where
  | kp | blk | pk | ct | tgt | tbl | bool | idx
  deriving DecidableEq

/-- The carriers of the type codes of the T game. -/
@[reducible] def tlCar (PK SK M C R : Type) (m n : ℕ) : TlTy → Type
  | .kp => PK × SK
  | .blk => M × R × (Fin m → Fin n)
  | .pk => PK
  | .ct => C
  | .tgt => Fin m
  | .tbl => Fin m → Fin n
  | .bool => Bool
  | .idx => ℕ

/-- The function symbols of the T game: the public key, the challenge ciphertext
`enc pk m* (G m*)`, the encoded target `m*`, the table `G`, the reprogrammed table `G[m* ↦ r]`,
and the change of variables on the block. -/
inductive TlFn : Type where
  | pk | chal | tgt | tblR | tblP | sw
  deriving DecidableEq

section Sig

variable {m n : ℕ} {PK SK M C R : Type} [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]
  (P : Scheme PK SK M C R) (eM : M ≃ Fin m) (eR : R ≃ Fin n) [NeZero n]

local notation "TC" => tlCar PK SK M C R m n

omit [Fintype M] [Fintype R] in
include P eM in
/-- Every carrier of the T game is inhabited. -/
theorem tlCar_nonempty (t : TlTy) : Nonempty (TC t) := by
  have hkp : Nonempty (PK × SK) := Nonempty.intro (PMF.support_nonempty P.keygen).some
  have hC : Nonempty C := Nonempty.intro (P.enc (Classical.choice hkp).1
    (Classical.arbitrary M) (Classical.arbitrary R))
  cases t
  · exact hkp
  · exact Nonempty.intro (Classical.arbitrary M, Classical.arbitrary R, fun _ => 0)
  · exact Nonempty.intro (Classical.choice hkp).1
  · exact hC
  · exact Nonempty.intro (eM (Classical.arbitrary M))
  · exact Nonempty.intro fun _ => 0
  · exact Nonempty.intro false
  · exact Nonempty.intro (0 : ℕ)

/-- The default element of a carrier of the T game. -/
def tlDefault (t : TlTy) : TC t := Classical.choice (tlCar_nonempty P eM t)

/-- A value of the T game read at the type code `t`: its carrier element when it has the type
code `t`, the default element otherwise. -/
def tlValAs (t : TlTy) (v : (t' : TlTy) × TC t') : TC t :=
  if h : v.1 = t then h ▸ v.2 else tlDefault P eM t

omit [Fintype M] [Fintype R] in
/-- A value read at its own type code is its carrier element. -/
@[simp] theorem tlValAs_mk (t : TlTy) (x : TC t) : tlValAs P eM t ⟨t, x⟩ = x := by
  simp [tlValAs]

/-- The default value of the T game, read from a missing entry of a list of values. -/
def tlDflt : (t' : TlTy) × TC t' := ⟨.bool, false⟩

/-- **The change of variables on the block**: `(m*, r, G) ↦ (m*, G m*, G[m* ↦ r])`, the
involution `swapAt` at the point `m*`. -/
def tlBlkPerm : Equiv.Perm (M × R × (Fin m → Fin n)) :=
  Equiv.prodShear (Equiv.refl M) fun x => swapAt eR (eM x)

/-- The change of variables acting on values: values of type `blk` are mapped by `tlBlkPerm`,
the others are fixed. -/
def tlPermV (v : (t' : TlTy) × TC t') : (t' : TlTy) × TC t' :=
  if h : v.1 = .blk then ⟨.blk, tlBlkPerm eM eR (cast (congrArg TC h) v.2)⟩ else v

/-- The draws of the T game: the key pair under `keygen` and the block uniform. -/
def tlDistT (t : TlTy) : PMF (TC t) :=
  match t with
  | .kp => P.keygen
  | .blk => PMF.uniformFintype (M × R × (Fin m → Fin n))
  | t => PMF.pure (tlDefault P eM t)

/-- The interpretation of the function symbols of the T game, at the key pair read from the
first argument and the block read from the last argument. -/
def tlInterp (f : TlFn) (vs : List ((t' : TlTy) × TC t')) : (t' : TlTy) × TC t' :=
  match f with
  | .pk => ⟨.pk, (tlValAs P eM .kp (vs.getD 0 tlDflt)).1⟩
  | .chal => ⟨.ct, P.enc (tlValAs P eM .kp (vs.getD 0 tlDflt)).1
      (tlValAs P eM .blk (vs.getD 1 tlDflt)).1
      (eR.symm ((tlValAs P eM .blk (vs.getD 1 tlDflt)).2.2
        (eM (tlValAs P eM .blk (vs.getD 1 tlDflt)).1)))⟩
  | .tgt => ⟨.tgt, eM (tlValAs P eM .blk (vs.getD 0 tlDflt)).1⟩
  | .tblR => ⟨.tbl, (tlValAs P eM .blk (vs.getD 0 tlDflt)).2.2⟩
  | .tblP => ⟨.tbl, Function.update (tlValAs P eM .blk (vs.getD 0 tlDflt)).2.2
      (eM (tlValAs P eM .blk (vs.getD 0 tlDflt)).1)
      (eR (tlValAs P eM .blk (vs.getD 0 tlDflt)).2.1)⟩
  | .sw => tlPermV eM eR (vs.headD tlDflt)

/-- **The signature of the T game.** -/
@[reducible] def tlSig : CvSig where
  Ty := TlTy
  Car := TC
  decCar := fun _ => Classical.decEq _
  inhCar := fun t => Inhabited.mk (tlDefault P eM t)
  dist := tlDistT P eM
  Fn := TlFn
  dom
    | .pk => [.kp]
    | .chal => [.kp, .blk]
    | _ => [.blk]
  cod
    | .pk => .pk
    | .chal => .ct
    | .tgt => .tgt
    | .tblR => .tbl
    | .tblP => .tbl
    | .sw => .blk
  interp := tlInterp P eM eR
  boolTy := .bool
  ofBool := id
  idxTy := .idx
  ofIdx := id
  toIdx := id
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The symbol `sw` is interpreted as the change of variables at the type `blk` (an unfolding
lemma of `tlInterp` at `sw`). -/
theorem tlSig_interp_sw (v : Val (tlSig P eM eR)) :
    (tlSig P eM eR).interp TlFn.sw [v] = permVal TlTy.blk (tlBlkPerm eM eR) v :=
  rfl

/-- The change of variables fixes the default value. -/
theorem tlSig_permVal_dflt :
    permVal (S := tlSig P eM eR) TlTy.blk (tlBlkPerm eM eR) (tlSig P eM eR).dfltVal =
      (tlSig P eM eR).dfltVal :=
  permVal_of_ne _ _ _ (by simp [CvSig.dfltVal])

end Sig

/-! ## The interface and the game -/

/-- The oracles of the T game: the challenge and the oracle table. -/
inductive TlOrc : Type where
  | chal | tbl
  deriving DecidableEq

/-- The results of the oracles of the T game: the public key, the challenge ciphertext and the
encoded target message; the oracle table. -/
@[reducible] def TlOrc.Res (PK C : Type) (m n : ℕ) : TlOrc → Type
  | .chal => PK × C × Fin m
  | .tbl => Fin m → Fin n

/-- **The interface of the T game**: one instance of each oracle, without arguments. -/
@[reducible] def tlI (PK C : Type) (m n : ℕ) : CvIface where
  Orc := TlOrc
  Idx _ := Unit
  fin _ := inferInstanceAs (Fintype Unit)
  decOrc := inferInstance
  decIdx _ := inferInstanceAs (DecidableEq Unit)
  Arg _ := Unit
  Res := TlOrc.Res PK C m n
  Ev := Empty
  decEv := inferInstance

section Game

variable {m n : ℕ} {PK SK M C R : Type} [Fintype M] [Fintype R] [Nonempty M] [Nonempty R]
  (P : Scheme PK SK M C R) (eM : M ≃ Fin m) (eR : R ≃ Fin n) [NeZero n]

local notation "TS" => tlSig P eM eR

local notation "TI" => tlI PK C m n

/-- **The encodings of the T game**: no indices and no arguments, and the results read from the
returned values. -/
def tlEnc : ExportEnc TS TI where
  idx _ _ := []
  arg _ _ := []
  res
    | .chal, vs => ((tlValAs P eM .pk (vs.getD 0 tlDflt) : PK),
        (tlValAs P eM .ct (vs.getD 1 tlDflt) : C), (tlValAs P eM .tgt (vs.getD 2 tlDflt) : Fin m))
    | .tbl, vs => (tlValAs P eM .tbl (vs.getD 0 tlDflt) : Fin m → Fin n)
  ev e _ := e.elim

/-- The body of the challenge oracle: draw the key pair into `0` and the block into `1`, then
return `chRet`, making the table oracle available. -/
def tlChalBody (chRet : List (Exp TS)) : Body TS (ImpSig.empty TS) :=
  .sample 0 .kp (.sample 1 .blk (.ret chRet 1))

/-- **The T game as a GameLang game.** `chal()` draws the key pair and the block
`(m*, r, G)` and returns `chRet`; `tbl()`, available after `chal`, returns `tbRet`. -/
def tlGame (chRet tbRet : List (Exp TS)) : Game TS TI where
  init := []
  cells := []
  oracles := .decl TlOrc.chal [] (tlChalBody P eM eR chRet)
  sites := [(1, .decl TlOrc.tbl [] (.ret tbRet 1))]

/-- The returned terms of the challenge: `pk`, `enc pk m* (G m*)` and `m*` at the key pair `0`
and the block `1`. -/
def chRep : List (Exp TS) :=
  [.app TlFn.pk [.var 0 []], .app TlFn.chal [.var 0 [], .var 1 []], .app TlFn.tgt [.var 1 []]]

/-- The returned term of the table in the real game: `G`. -/
def tbReal : List (Exp TS) := [.app TlFn.tblR [.var 1 []]]

/-- The returned term of the table in the reprogrammed game: `G[m* ↦ r]`. -/
def tbRep : List (Exp TS) := [.app TlFn.tblP [.var 1 []]]

/-- The returned terms of the challenge with `sw(x[1])` substituted for the reads of the block. -/
def chSub : List (Exp TS) := Exp.substList (drawSubst 1 TlFn.sw) .idx (chRep P eM eR)

/-- The returned term of the table with `sw(x[1])` substituted for the reads of the block. -/
def tbSub : List (Exp TS) := Exp.substList (drawSubst 1 TlFn.sw) .idx (tbRep P eM eR)

/-- The parameter valuation of the T game. -/
def tlρ : ParamVal := fun _ => 1

variable (chRet tbRet : List (Exp (tlSig P eM eR)))

/-- The instance of the challenge while the initial oracle set is available. -/
theorem tlGame_instChal (av : AvailMap) (hav : av none [] = some []) :
    (tlGame P eM eR chRet tbRet).inst? tlρ av TlOrc.chal ((tlEnc P eM eR).idx TlOrc.chal ()) =
      some ([], [], tlChalBody P eM eR chRet) := by
  simp [Pkg.inst?, Pkg.siteList, tlGame, Pkg.oset?, OSet.inst?, hav, tlEnc]

/-- The instance of the table once it is available. -/
theorem tlGame_instTbl (av : AvailMap) (hav : av none [] = some [])
    (hav1 : av (some 1) [] = some []) :
    (tlGame P eM eR chRet tbRet).inst? tlρ av TlOrc.tbl ((tlEnc P eM eR).idx TlOrc.tbl ()) =
      some ([], [], .ret tbRet 1) := by
  simp [Pkg.inst?, Pkg.siteList, tlGame, Pkg.oset?, OSet.inst?, hav, hav1, tlEnc]

/-- The table has no instance before it is available. -/
theorem tlGame_instTbl_none (av : AvailMap) (hav : av none [] = some [])
    (hav1 : av (some 1) [] = none) :
    (tlGame P eM eR chRet tbRet).inst? tlρ av TlOrc.tbl ((tlEnc P eM eR).idx TlOrc.tbl ()) =
      none := by
  simp [Pkg.inst?, Pkg.siteList, tlGame, Pkg.oset?, OSet.inst?, hav, hav1, tlEnc]

/-- The memory after the draws of the challenge: the key pair `k` in `0` and the block `b`
in `1`. -/
def tlChalMem (mem : Mem TS) (k : PK × SK) (b : M × R × (Fin m → Fin n)) : Mem TS :=
  (mem.write [] [(0, ⟨TlTy.kp, k⟩)]).write [] [(1, ⟨TlTy.blk, b⟩)]

/-- **The challenge of the T game** draws the key pair and the block, writes them, and returns
the values of `chRet`. -/
theorem tlBody_chal (st : DenSt TS) (hst : st.avail none [] = some []) :
    ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).body st TlOrc.chal () () =
      .rand P.keygen fun k => .rand (PMF.uniformFintype (M × R × (Fin m → Fin n))) fun b =>
        .ret (st.after [] (some 1) (tlChalMem P eM eR st.mem k b),
          .ret ((tlEnc P eM eR).res TlOrc.chal
            (Exp.evalList ((tlChalMem P eM eR st.mem k b).env []) chRet)), []) := by
  simp only [Pkg.den]
  rw [tlGame_instChal P eM eR chRet tbRet st.avail hst]
  cases st.started <;> rfl

/-- **The table of the T game**, once available, returns the value of `tbRet`. -/
theorem tlBody_tbl (st : DenSt TS) (hst : st.avail none [] = some [])
    (hst1 : st.avail (some 1) [] = some []) (hs : st.started = true) :
    ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).body st TlOrc.tbl () () =
      .ret (st.after [] (some 1) st.mem,
        .ret ((tlEnc P eM eR).res TlOrc.tbl (Exp.evalList (st.mem.env []) tbRet)), []) := by
  simp only [Pkg.den]
  rw [tlGame_instTbl P eM eR chRet tbRet st.avail hst hst1]
  simp only [Pkg.callProg, hs]
  rfl

/-- The table of the T game yields before it is available. -/
theorem tlBody_tbl_none (st : DenSt TS) (hst : st.avail none [] = some [])
    (hst1 : st.avail (some 1) [] = none) :
    ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).body st TlOrc.tbl () () =
      .ret (st, .yield, []) := by
  simp only [Pkg.den]
  rw [tlGame_instTbl_none P eM eR chRet tbRet st.avail hst hst1]

/-- The invariant of the states of the T game: the initial oracle set is available; before the
first call the table is not, after it the table is available and the key pair and the block are
defined. -/
def TlInv (st : DenSt TS) : Prop :=
  st.avail none [] = some [] ∧ (st.started = false → st.avail (some 1) [] = none) ∧
    (st.started = true → st.avail (some 1) [] = some [] ∧
      ∃ k b, st.mem.arr 0 [] = some ⟨TlTy.kp, k⟩ ∧ st.mem.arr 1 [] = some ⟨TlTy.blk, b⟩)

/-- The initial state of the T game satisfies the invariant. -/
theorem tlInv_init : TlInv P eM eR (tlGame P eM eR chRet tbRet).initSt := by
  refine ⟨rfl, fun _ => rfl, fun h => ?_⟩
  simp [Pkg.initSt] at h

/-- The state after a call with the table made available keeps the invariant when the key pair
and the block are defined. -/
theorem tlInv_after (st : DenSt TS) (hst : st.avail none [] = some []) (mem : Mem TS)
    (k : PK × SK) (b : M × R × (Fin m → Fin n)) (h0 : mem.arr 0 [] = some ⟨TlTy.kp, k⟩)
    (h1 : mem.arr 1 [] = some ⟨TlTy.blk, b⟩) :
    TlInv P eM eR (st.after [] (some 1) mem) := by
  refine ⟨?_, fun h => by simp [DenSt.after] at h, fun _ => ⟨?_, k, b, h0, h1⟩⟩
  · simpa [DenSt.after] using hst
  · simp [DenSt.after, IdxEnv.vals]

/-- The memory after the draws of the challenge holds the key pair and the block. -/
theorem tlChalMem_arr (mem : Mem TS) (k : PK × SK) (b : M × R × (Fin m → Fin n)) :
    (tlChalMem P eM eR mem k b).arr 0 [] = some ⟨TlTy.kp, k⟩ ∧
      (tlChalMem P eM eR mem k b).arr 1 [] = some ⟨TlTy.blk, b⟩ := by
  simp [tlChalMem, arr_write_pair]

/-- **The calls of the T game keep the invariant.** -/
theorem tlInv_keep (st : DenSt TS) (o : TlOrc) (i : Unit) (a : Unit)
    (r : DenSt TS × CvRet ((tlI PK C m n).Res o) × List (tlI PK C m n).Ev)
    (hst : TlInv P eM eR st)
    (hr : (((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).body st o i a).Returns r) :
    TlInv P eM eR r.1 := by
  obtain ⟨hst0, hns, hs⟩ := hst
  cases o
  · rw [tlBody_chal P eM eR chRet tbRet st hst0] at hr
    obtain ⟨k, -, hr⟩ := (OracleAdv.returns_rand_iff _ _ _).1 hr
    obtain ⟨b, -, hr⟩ := (OracleAdv.returns_rand_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact tlInv_after P eM eR st hst0 _ k b (tlChalMem_arr P eM eR st.mem k b).1
      (tlChalMem_arr P eM eR st.mem k b).2
  · cases hsd : st.started
    · rw [tlBody_tbl_none P eM eR chRet tbRet st hst0 (hns hsd)] at hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact ⟨hst0, hns, hs⟩
    · obtain ⟨h1, k, b, h0, hb⟩ := hs hsd
      rw [tlBody_tbl P eM eR chRet tbRet st hst0 h1 hsd] at hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact tlInv_after P eM eR st hst0 _ k b h0 hb

end Game

/-! ## The reference context -/

section Transfer

variable {m n : ℕ} {PK SK M C R : Type} [Fintype PK] [Fintype SK] [Fintype M] [Fintype R]
  [Nonempty M] [Nonempty R] (P : Scheme PK SK M C R) (eM : M ≃ Fin m) (eR : R ≃ Fin n) [NeZero n]
  (chRet tbRet : List (Exp (tlSig P eM eR)))
  (chalA : TInput PK SK M R m n → PK × C × Fin m) (tblA : TInput PK SK M R m n → Fin m → Fin n)

local notation "TS" => tlSig P eM eR

local notation "TI" => tlI PK C m n

/-- The distribution of the input of the T game, with weight `tSample`. -/
def tlPMF : PMF (TInput PK SK M R m n) :=
  PMF.ofFintype (tSample P) (tSample_sum P eM eR)

omit [Fintype PK] [Fintype SK] in
include eM eR in
/-- The uniform weight of a block is the product of the uniform weights of the message, the
coin and the table. -/
theorem uniformFintype_blk_apply (b : M × R × (Fin m → Fin n)) :
    PMF.uniformFintype (M × R × (Fin m → Fin n)) b =
      (Fintype.card M : ℝ≥0∞)⁻¹ * (Fintype.card R : ℝ≥0∞)⁻¹ *
        ((Fintype.card R : ℝ≥0∞) ^ Fintype.card M)⁻¹ := by
  have hM : Fintype.card M = m := (Fintype.card_congr eM).trans (Fintype.card_fin m)
  have hR : Fintype.card R = n := (Fintype.card_congr eR).trans (Fintype.card_fin n)
  rw [PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, hM, hR]
  push_cast
  have hnt : ((n : ℝ≥0∞) * (n : ℝ≥0∞) ^ m) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  rw [ENNReal.mul_inv (Or.inr hnt) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)))
    (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]

/-- **The input of the T game is drawn component by component**: the key pair under `keygen`
and the block uniform. -/
theorem tlPMF_bind {β : Type} (f : TInput PK SK M R m n → PMF β) :
    (tlPMF P eM eR).bind f =
      P.keygen.bind fun k => (PMF.uniformFintype (M × R × (Fin m → Fin n))).bind fun b =>
        f (k, b) := by
  ext x
  simp only [PMF.bind_apply, tsum_fintype, tlPMF, PMF.ofFintype_apply, tSample,
    uniformFintype_blk_apply eM eR, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- The game input held by a state of the T game: none before the first call, then the key pair
and the block read from `0` and `1`. -/
def tlDecode (st : DenSt TS) : Option (TInput PK SK M R m n) :=
  if st.started then
    some (tlValAs P eM .kp ((st.mem.arr 0 []).getD tlDflt),
      tlValAs P eM .blk ((st.mem.arr 1 []).getD tlDflt))
  else none

/-- **The reference context of the T game** at the answers `chalA` and `tblA`: the challenge
draws the input from `tlPMF` and answers `chalA`; the table, available after the challenge,
answers `tblA` at the input drawn. -/
@[reducible] def tlRef : CvCtx TI Empty Empty where
  State := Option (TInput PK SK M R m n)
  init := none
  avail s o _ := match o with
    | .chal => true
    | .tbl => s.isSome
  body s o _ _ := match o, s with
    | .chal, _ => .rand (tlPMF P eM eR) fun i => .ret (some i, .ret (chalA i), [])
    | .tbl, some i => .ret (some i, .ret (tblA i), [])
    | .tbl, none => .ret (none, .yield, [])

/-- The returned terms evaluate to the answers `chalA` and `tblA` at every memory that holds the
key pair in `0` and the block in `1`. -/
def TlRetOk : Prop :=
  ∀ (mem : Mem TS) (k : PK × SK) (b : M × R × (Fin m → Fin n)),
    mem.arr 0 [] = some ⟨TlTy.kp, k⟩ → mem.arr 1 [] = some ⟨TlTy.blk, b⟩ →
      (tlEnc P eM eR).res TlOrc.chal (Exp.evalList (mem.env []) chRet) = chalA (k, b) ∧
        (tlEnc P eM eR).res TlOrc.tbl (Exp.evalList (mem.env []) tbRet) = tblA (k, b)

omit [Fintype PK] [Fintype SK] in
/-- The decoded state after a call with the key pair and the block defined. -/
theorem tlDecode_after (st : DenSt TS) (mem : Mem TS) (k : PK × SK)
    (b : M × R × (Fin m → Fin n)) (h0 : mem.arr 0 [] = some ⟨TlTy.kp, k⟩)
    (h1 : mem.arr 1 [] = some ⟨TlTy.blk, b⟩) :
    tlDecode P eM eR (st.after [] (some 1) mem) = some (k, b) := by
  simp [tlDecode, DenSt.after, h0, h1]

/-- **The bodies of the T game are those of the reference context**: on the invariant, the
probability mass function of each body, with the state decoded, is that of the reference
context. -/
theorem tlBody_run (hret : TlRetOk P eM eR chRet tbRet chalA tblA) (st : DenSt TS)
    (hst : TlInv P eM eR st) (o : TlOrc) :
    (OracleAdv.run (noOracle Unit) (((tlGame P eM eR chRet tbRet).den tlρ
        (tlEnc P eM eR)).body st o () ()) ()).map
        (fun y : (DenSt TS × CvRet ((tlI PK C m n).Res o) × List (tlI PK C m n).Ev) × Unit =>
          (tlDecode P eM eR y.1.1, y.1.2)) =
      (OracleAdv.run (noOracle Unit)
        ((tlRef P eM eR chalA tblA).body (tlDecode P eM eR st) o () ()) ()).map Prod.fst := by
  obtain ⟨hst0, hns, hs⟩ := hst
  cases o
  · have hrun : OracleAdv.run (noOracle Unit) (((tlGame P eM eR chRet tbRet).den tlρ
        (tlEnc P eM eR)).body st TlOrc.chal () ()) () =
        P.keygen.bind fun k => (PMF.uniformFintype (M × R × (Fin m → Fin n))).bind fun b =>
          PMF.pure ((st.after [] (some 1) (tlChalMem P eM eR st.mem k b),
            CvRet.ret ((tlEnc P eM eR).res TlOrc.chal
              (Exp.evalList ((tlChalMem P eM eR st.mem k b).env []) chRet)), []), ()) := by
      rw [tlBody_chal P eM eR chRet tbRet st hst0]; rfl
    rw [hrun]
    change _ = PMF.map Prod.fst (OracleAdv.run (noOracle Unit)
      (OracleAdv.rand (tlPMF P eM eR) fun i =>
        OracleAdv.ret (some i, CvRet.ret (chalA i), [])) ())
    simp only [OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map, tlPMF_bind]
    refine congrArg (P.keygen.bind ·) (funext fun k => congrArg (PMF.bind _) (funext fun b => ?_))
    obtain ⟨h0, h1⟩ := tlChalMem_arr P eM eR st.mem k b
    rw [tlDecode_after P eM eR st _ k b h0 h1, (hret _ k b h0 h1).1]
  · cases hsd : st.started
    · have hrun : OracleAdv.run (noOracle Unit) (((tlGame P eM eR chRet tbRet).den tlρ
          (tlEnc P eM eR)).body st TlOrc.tbl () ()) () = PMF.pure ((st, CvRet.yield, []), ()) := by
        rw [tlBody_tbl_none P eM eR chRet tbRet st hst0 (hns hsd)]; rfl
      have hd : tlDecode P eM eR st = none := by simp [tlDecode, hsd]
      simp only [hrun, hd, OracleAdv.run_ret, PMF.pure_map]
    · obtain ⟨h1, k, b, h0, hb⟩ := hs hsd
      have hrun : OracleAdv.run (noOracle Unit) (((tlGame P eM eR chRet tbRet).den tlρ
          (tlEnc P eM eR)).body st TlOrc.tbl () ()) () =
          PMF.pure ((st.after [] (some 1) st.mem,
            CvRet.ret ((tlEnc P eM eR).res TlOrc.tbl (Exp.evalList (st.mem.env []) tbRet)), []),
            ()) := by
        rw [tlBody_tbl P eM eR chRet tbRet st hst0 h1 hsd]; rfl
      have hd : tlDecode P eM eR st = some (k, b) := by simp [tlDecode, hsd, h0, hb]
      simp only [hrun, hd, OracleAdv.run_ret, PMF.pure_map, tlDecode_after P eM eR st _ k b h0 hb,
        (hret _ k b h0 hb).2]

/-- The configuration of the reference context at a configuration of the T game. -/
def tlConf (cf : CvConf ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).skel) :
    CvConf (tlRef P eM eR chalA tblA).skel :=
  ⟨tlDecode P eM eR cf.st, cf.used, cf.log, cf.stopped⟩

/-- **The available instances of the T game are those of the reference context** on the
invariant. -/
theorem tlGame_avail (st : DenSt TS) (hst : TlInv P eM eR st) (o : TlOrc) :
    ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).avail st o () =
      (tlRef P eM eR chalA tblA).avail (tlDecode P eM eR st) o () := by
  obtain ⟨hst0, hns, hs⟩ := hst
  change ((tlGame P eM eR chRet tbRet).inst? tlρ st.avail o ((tlEnc P eM eR).idx o ())).isSome = _
  cases o
  · rw [tlGame_instChal P eM eR chRet tbRet st.avail hst0]
    simp
  · cases hsd : st.started
    · rw [tlGame_instTbl_none P eM eR chRet tbRet st.avail hst0 (hns hsd)]
      simp [tlDecode, hsd]
    · rw [tlGame_instTbl P eM eR chRet tbRet st.avail hst0 (hs hsd).1]
      simp [tlDecode, hsd]

omit [Fintype PK] [Fintype SK] in
/-- **An available instance of the T game passes its argument check** on the invariant. -/
theorem tlGame_acc (st : DenSt TS) (hst : TlInv P eM eR st) (o : TlOrc)
    (hav : ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).avail st o () = true) :
    ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).acc st o () () = true := by
  obtain ⟨hst0, hns, hs⟩ := hst
  change (tlGame P eM eR chRet tbRet).guardOk tlρ st.mem st.avail o ((tlEnc P eM eR).idx o ())
    ((tlEnc P eM eR).arg o ()) = true
  change ((tlGame P eM eR chRet tbRet).inst? tlρ st.avail o
    ((tlEnc P eM eR).idx o ())).isSome = true at hav
  cases o
  · simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, tlGame, Pkg.oset?, OSet.guard?, hst0,
      Mem.guardHolds, tlEnc]
  · cases hsd : st.started
    · rw [tlGame_instTbl_none P eM eR chRet tbRet st.avail hst0 (hns hsd)] at hav
      simp at hav
    · simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, tlGame, Pkg.oset?, OSet.guard?, hst0,
        (hs hsd).1, Mem.guardHolds, tlEnc]

/-- **The steps of the T game are those of the reference context**: on the invariant, the
probability mass function of a step, with the configuration mapped by `tlConf`, is that of the
reference context. -/
theorem tlGame_step_run (hret : TlRetOk P eM eR chRet tbRet chalA tblA)
    (cf : CvConf ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).skel) (e : CvCall TI)
    (hcf : TlInv P eM eR cf.st) :
    (OracleAdv.run (noOracle Unit) ((tlRef P eM eR chalA tblA).prot.step
        (tlConf P eM eR chRet tbRet chalA tblA cf) e) ()).map Prod.fst =
      (OracleAdv.run (noOracle Unit) (((tlGame P eM eR chRet tbRet).den tlρ
        (tlEnc P eM eR)).prot.step cf e) ()).map
        fun x => (tlConf P eM eR chRet tbRet chalA tblA x.1.1, x.1.2) := by
  obtain ⟨o, ⟨⟩, ⟨⟩⟩ := e
  have hb : (tlRef P eM eR chalA tblA).skel.blocked (tlConf P eM eR chRet tbRet chalA tblA cf)
      ⟨o, (), ()⟩ =
      ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).skel.blocked cf ⟨o, (), ()⟩ := by
    change (cf.stopped || cf.used o () ||
        !(tlRef P eM eR chalA tblA).avail (tlDecode P eM eR cf.st) o () || !true) =
      (cf.stopped || cf.used o () ||
        !((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).avail cf.st o () ||
        !((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).acc cf.st o () ())
    rw [← tlGame_avail P eM eR chRet tbRet chalA tblA cf.st hcf o]
    cases hav : ((tlGame P eM eR chRet tbRet).den tlρ (tlEnc P eM eR)).avail cf.st o ()
    · simp
    · rw [tlGame_acc P eM eR chRet tbRet cf.st hcf o hav]
  simp only [CvCtx.prot, hb]
  split
  · erw [OracleAdv.run_ret, OracleAdv.run_ret]
    simp only [PMF.pure_map]
  · erw [run_bind_ret, run_bind_ret]
    rw [PMF.map_comp, PMF.map_comp]
    exact (PMF.map_comp Prod.fst _ fun z => (tlRef P eM eR chalA tblA).skel.ans
      (tlConf P eM eR chRet tbRet chalA tblA cf) ⟨o, (), ()⟩ z).symm.trans ((congrArg (PMF.map _)
        (tlBody_run P eM eR chRet tbRet chalA tblA hret cf.st hcf o)).symm.trans
          (PMF.map_comp _ _ _))

/-- **The T game against quantum adversaries is its reference context**: every quantum adversary
package has the same game against the embedded T game and against the embedded protocol of the
reference context. -/
theorem tlGame_play_eq_ref (hret : TlRetOk P eM eR chRet tbRet chalA tblA) {D : ℕ} {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall TI) (CvOut TI)) (QIface.main hon)) (x : hon) :
    (Ad.link ((tlGame P eM eR chRet tbRet).toQGame tlρ (tlEnc P eM eR))
        (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link (protQPkg (tlRef P eM eR chalA tblA).prot QIface.empty
        fun q => isEmptyElim q) (regsDisjoint_coinRegs_right _)).play x :=
  protQPkg_play_eq_of_run_on _ _ (tlConf P eM eR chRet tbRet chalA tblA)
    (fun cf => TlInv P eM eR cf.st) (tlInv_init P eM eR chRet tbRet) rfl
    (fun cf e r hcf hr => prot_returns_keep tlρ (tlEnc P eM eR) _ (TlInv P eM eR)
      (fun st o i a r hst hr => tlInv_keep P eM eR chRet tbRet st o i a r hst hr) cf e r hcf hr)
    (noOracle Unit) (fun cf e hcf => tlGame_step_run P eM eR chRet tbRet chalA tblA hret cf e hcf)
    _ Ad x

/-- The embedded protocol of the reference context of the T game. -/
abbrev tlRefQ (D : ℕ) : QPkg D QIface.empty (QIface.oneShot (CvCall TI) (CvOut TI)) :=
  protQPkg (tlRef P eM eR chalA tblA).prot QIface.empty fun q => isEmptyElim q

omit [NeZero n] in
/-- **The quantum semantics of the reference context** is the classical lift of its steps. -/
theorem tlRefQ_sem_run {D : ℕ} (e : CvCall TI) (cf : CvConf (tlRef P eM eR chalA tblA).skel) :
    ((tlRefQ P eM eR chalA tblA D).sem emptyImpl e).run (cf, ()) =
      (fun x => (x.2, (x.1, ()))) <$> pmfLift ((OracleAdv.run (noOracle Unit)
        ((tlRef P eM eR chalA tblA).prot.step cf e) ()).map Prod.fst) := by
  erw [protQPkg_sem_run, interpAdv_of_isEmpty _ _ (noOracle Unit) ()]
  simp only [liftStHom_app, pmfHom_app, StateT.run_lift, bind_pure_comp, Functor.map_map]

/-- The challenge call of the T game. -/
def tlChalCall : CvCall TI := ⟨TlOrc.chal, (), ()⟩

/-- The table call of the T game. -/
def tlTblCall : CvCall TI := ⟨TlOrc.tbl, (), ()⟩

omit [NeZero n] in
/-- **The table call of the reference context after the challenge** is answered by `tblA` at the
game input, when the table is unused and the game has not aborted. -/
theorem tlRef_step_tbl (cf : CvConf (tlRef P eM eR chalA tblA).skel)
    (i : TInput PK SK M R m n) (hst : cf.st = some i) (hstop : cf.stopped = false)
    (hu : cf.used TlOrc.tbl () = false) :
    (OracleAdv.run (noOracle Unit) ((tlRef P eM eR chalA tblA).prot.step cf tlTblCall) ()).map
        Prod.fst =
      PMF.pure ((tlRef P eM eR chalA tblA).skel.ans cf tlTblCall
        (some i, .ret (tblA i), [])) := by
  have hb : (tlRef P eM eR chalA tblA).skel.blocked cf tlTblCall = false := by
    simp [CvGame.blocked, hstop, hu, hst, tlTblCall]
  simp only [CvCtx.prot, hb, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret]
  simp only [tlRef, hst, tlTblCall, OracleAdv.run_ret, PMF.pure_map]

omit [NeZero n] in
/-- **The challenge call of the reference context at the start** draws the game input from
`tlPMF`. -/
theorem tlRef_step_init :
    (OracleAdv.run (noOracle Unit) ((tlRef P eM eR chalA tblA).prot.step
        (tlRef P eM eR chalA tblA).prot.init tlChalCall) ()).map Prod.fst =
      (tlPMF P eM eR).bind fun i => PMF.pure ((tlRef P eM eR chalA tblA).skel.ans
        (tlRef P eM eR chalA tblA).prot.init tlChalCall (some i, .ret (chalA i), [])) := by
  rw [show (tlRef P eM eR chalA tblA).prot.step (tlRef P eM eR chalA tblA).prot.init tlChalCall =
      .rand (tlPMF P eM eR) fun i => .ret ((tlRef P eM eR chalA tblA).skel.ans
        (tlRef P eM eR chalA tblA).prot.init tlChalCall (some i, .ret (chalA i), [])) from rfl]
  simp only [OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]

end Transfer

/-! ## The one-round T adversary as a quantum package -/

section Adversary

variable {m n w q : ℕ} {PK C : Type} [NeZero n]

local notation "AJ" => qroIface (m * n * (m * w)) (CvCall (tlI PK C m n)) (CvOut (tlI PK C m n))

local notation "DD" => m * n * (m * w)

/-- The challenge read from an answer of the T game. -/
def tlDecChal : CvOut (tlI PK C m n) → Option (PK × C × Fin m)
  | (some ⟨TlOrc.chal, CvRet.ret r⟩, _) => some r
  | _ => none

/-- The oracle table read from an answer of the T game. -/
def tlDecTbl : CvOut (tlI PK C m n) → Option (Fin m → Fin n)
  | (some ⟨TlOrc.tbl, CvRet.ret H⟩, _) => some H
  | _ => none

/-- The final measurement of an adversary as a completely positive instrument. -/
def tlMeasCP {w' : ℕ} (A : QAdv m n w' q) : CPComp (m * n * w') Bool :=
  CPComp.mk' A.measure (measProj_branch_isCPMap _ _ _)

/-- **The standard run is the chain of unitaries and oracle queries followed by the final
measurement.** -/
theorem cpRun_eq_chain {w' : ℕ} (A : QAdv m n w' q) (H : Fin m → Fin n) :
    cpRun A H = chainCP H q A.U >>= fun _ => tlMeasCP A :=
  CPComp.ext (by
    rw [toQComp_cpRun, CPComp.toQComp_bind, toQComp_chainCP]
    simp only [tlMeasCP]
    rfl)

/-- The unitaries of an adversary, each but the last followed by a query of the random
oracle. -/
def tlSegProg : (q₀ : ℕ) → (Fin (q₀ + 1) → Matrix.unitaryGroup (Fin DD) ℂ) →
    QProg DD (∅ : Set (QReg DD)) AJ Unit
  | 0, U => .call (.inl (.instU (CPComp.unitary (U 0)))) fun _ => .ret ()
  | q₀ + 1, U => .call (.inl (.instU (CPComp.unitary (U 0)))) fun _ =>
      .call (.inl .ro) fun _ => tlSegProg q₀ (Fin.tail U)

/-- **The program of a one-round T adversary**: ask the challenge, prepare the initial state of
the adversary at the public key, the ciphertext and the target, run its unitaries and queries,
and measure its output. -/
def tlAdvProg (adv : PK → C → Fin m → QAdv m n (m * w) q) :
    QProg DD (∅ : Set (QReg DD)) AJ Bool :=
  .call (.inr ⟨TlOrc.chal, (), ()⟩) fun o =>
    match tlDecChal o with
    | none => .ret false
    | some r =>
      .call (.inl (.instU (CPComp.prep (adv r.1 r.2.1 r.2.2).init))) fun _ =>
        tlSegProg q (adv r.1 r.2.1 r.2.2).U >>= fun _ =>
          .call (.inl (.instB (tlMeasCP (adv r.1 r.2.1 r.2.2)))) .ret

/-- **A one-round T adversary as a quantum package**: it owns no register, and its game runs
`tlAdvProg`. -/
def tlAdvQPkg (adv : PK → C → Fin m → QAdv m n (m * w) q) : QPkg DD AJ (QIface.main Unit) where
  S := Unit
  init := ()
  regs := ∅
  regs_disjoint := Set.pairwise_empty _
  oracle _ := fun s => (fun r => (r, s)) <$> tlAdvProg adv

end Adversary

/-! ## The run of the adversary against the random oracle and the reference context -/

section Run

variable {m n w q : ℕ} {PK SK M C R : Type} [Fintype PK] [Fintype SK] [Fintype M] [Fintype R]
  [Nonempty M] [Nonempty R] (P : Scheme PK SK M C R) (eM : M ≃ Fin m) (eR : R ≃ Fin n) [NeZero n]
  (chRet tbRet : List (Exp (tlSig P eM eR)))
  (chalA : TInput PK SK M R m n → PK × C × Fin m) (tblA : TInput PK SK M R m n → Fin m → Fin n)

local notation "AJ" => qroIface (m * n * (m * w)) (CvCall (tlI PK C m n)) (CvOut (tlI PK C m n))

/-- The states of the random-oracle package over the reference context of the T game. -/
abbrev TlRunSt : Type :=
  Option (Fin m → Fin n) × (CvConf (tlRef P eM eR chalA tblA).skel × Unit)

/-- The implementation of the interface of the adversary by the random-oracle package over the
reference context. -/
abbrev tlRunImpl (w : ℕ) : QImpl (m * n * (m * w)) (TlRunSt P eM eR chalA tblA)
    (qroIface (m * n * (m * w)) (CvCall (tlI PK C m n)) (CvOut (tlI PK C m n))) :=
  (roQPkg m n (m * w) (tlTblCall (PK := PK) (C := C) (m := m) (n := n)) tlDecTbl).sem
    ((tlRefQ P eM eR chalA tblA _).sem emptyImpl)

/-- The invariant of the run of the adversary: the game input is drawn and is `i`, the game has
not aborted, the table instance is unused until the table is fetched, and a fetched table is
`tblA i`. -/
def TlRunInv (i : TInput PK SK M R m n) (s : TlRunSt P eM eR chalA tblA) : Prop :=
  s.2.1.st = some i ∧ s.2.1.stopped = false ∧ (s.1 = none → s.2.1.used TlOrc.tbl () = false) ∧
    ∀ H, s.1 = some H → H = tblA i

/-- **A query of the random oracle in the run** applies the standard oracle unitary of `tblA i`
and keeps the invariant. -/
theorem tlRunImpl_ro (i : TInput PK SK M R m n) (s : TlRunSt P eM eR chalA tblA)
    (hs : TlRunInv P eM eR chalA tblA i s) :
    ∃ s', TlRunInv P eM eR chalA tblA i s' ∧
      ((tlRunImpl P eM eR chalA tblA w) (.inl .ro)).run s =
        ((fun u => (u, s')) <$> CPComp.unitary (oracleU m n (m * w) (tblA i)) :
          CPComp _ (Unit × TlRunSt P eM eR chalA tblA)) := by
  obtain ⟨cache, cf, ⟨⟩⟩ := s
  obtain ⟨hst, hstop, htbl, hH⟩ := hs
  cases cache with
  | some H =>
    obtain rfl := hH H rfl
    exact ⟨(some (tblA i), cf, ()), ⟨hst, hstop, fun h => absurd h (Option.some_ne_none _), hH⟩,
      roQPkg_sem_ro_some _ _ _ _ _ _ _ _⟩
  | none =>
    dsimp only at hst hstop htbl
    refine ⟨(some (tblA i), ((tlRef P eM eR chalA tblA).skel.ans cf tlTblCall
      (some i, .ret (tblA i), [])).1, ()),
      ⟨rfl, ?_, fun h => absurd h (Option.some_ne_none _), fun H h => (Option.some.inj h).symm⟩,
      ?_⟩
    · simp [CvGame.ans, CvGame.next, hstop, CvRet.isAbort]
    · rw [roQPkg_sem_ro_none, tlRefQ_sem_run,
        tlRef_step_tbl P eM eR chalA tblA cf i hst hstop (htbl rfl), pmfLift_pure,
        map_pure, pure_bind]
      rfl

/-- An instrument with a `Unit` outcome in the run is the instrument, with the state unchanged. -/
theorem tlRunImpl_instU (Cm : CPComp (m * n * (m * w)) Unit) (s : TlRunSt P eM eR chalA tblA) :
    ((tlRunImpl P eM eR chalA tblA w) (.inl (.instU Cm))).run s = (fun u => (u, s)) <$> Cm :=
  roQPkg_sem_instU _ _ _ _ _ _ _ s.1 s.2

/-- An instrument with a `Bool` outcome in the run is the instrument, with the state unchanged. -/
theorem tlRunImpl_instB (Cm : CPComp (m * n * (m * w)) Bool) (s : TlRunSt P eM eR chalA tblA) :
    ((tlRunImpl P eM eR chalA tblA w) (.inl (.instB Cm))).run s = (fun u => (u, s)) <$> Cm :=
  roQPkg_sem_instB _ _ _ _ _ _ _ s.1 s.2

/-- **The unitaries and queries of the adversary in the run** are `chainCP` with the table
`tblA i`, and keep the invariant. -/
theorem tlRun_segProg (i : TInput PK SK M R m n) :
    ∀ (q₀ : ℕ) (U : Fin (q₀ + 1) → Matrix.unitaryGroup (Fin (m * n * (m * w))) ℂ)
      (s : TlRunSt P eM eR chalA tblA), TlRunInv P eM eR chalA tblA i s →
      ∃ s', TlRunInv P eM eR chalA tblA i s' ∧
        (QuantumPackage.run (tlSegProg (PK := PK) (C := C) q₀ U)
            (tlRunImpl P eM eR chalA tblA w)).run s =
          (fun u => (u, s')) <$> chainCP (tblA i) q₀ U
  | 0, U, s, hs => ⟨s, hs, by
      simp only [tlSegProg, chainCP, run_call, run_ret]
      rw [StateT.run_bind, tlRunImpl_instU, bind_map_left]
      simp only [StateT.run_pure, bind_pure_comp]⟩
  | q₀ + 1, U, s, hs => by
    obtain ⟨s₁, hs₁, h₁⟩ := tlRunImpl_ro (w := w) P eM eR chalA tblA i s hs
    obtain ⟨s₂, hs₂, h₂⟩ := tlRun_segProg i q₀ (Fin.tail U) s₁ hs₁
    refine ⟨s₂, hs₂, ?_⟩
    simp only [tlSegProg, chainCP, run_call]
    rw [StateT.run_bind, tlRunImpl_instU, bind_map_left]
    simp only [StateT.run_bind]
    rw [h₁]
    simp only [bind_map_left]
    rw [h₂]
    simp only [map_bind]

/-- The distribution of the input of the T game as a sub-distribution. -/
def tlDist : SDistr (TInput PK SK M R m n) := CatCrypt.NonUniform.ofPMF (tlPMF P eM eR)

omit [NeZero n] in
/-- `tlDist` has weight `tSample`. -/
theorem tlDist_apply_some (i : TInput PK SK M R m n) : tlDist P eM eR (some i) = tSample P i := by
  rw [tlDist, CatCrypt.NonUniform.ofPMF_apply_some, tlPMF, PMF.ofFintype_apply]

/-- **The T experiment as a completely positive program** at the answers `chalA` and `tblA`:
draw the input, prepare the initial state of the adversary at the challenge `chalA i`, and run
it against the table `tblA i`. -/
def tlCP (adv : PK → C → Fin m → QAdv m n (m * w) q) : CPComp (m * n * (m * w)) Bool :=
  CPComp.sample (tlDist P eM eR) >>= fun i =>
    CPComp.prep (adv (chalA i).1 (chalA i).2.1 (chalA i).2.2).init >>= fun _ =>
      cpRun (adv (chalA i).1 (chalA i).2.1 (chalA i).2.2) (tblA i)

/-- **The acceptance probability of the T experiment** is the `tSample`-weighted sum of `prOut`,
on every input state. -/
theorem prTrue_tlCP (adv : PK → C → Fin m → QAdv m n (m * w) q)
    (ρ : DensityMatrix (m * n * (m * w))) :
    (tlCP P eM eR chalA tblA adv).prTrue ρ =
      ∑ i, tSample P i * prOut (adv (chalA i).1 (chalA i).2.1 (chalA i).2.2) (tblA i) := by
  rw [tlCP, CPComp.prTrue_sample_bind, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tlDist_apply_some, CPComp.prTrue_prep_bind]
  rfl

/-- **The run of the adversary program against the random oracle and the reference context** is
the T experiment `tlCP`. -/
theorem tlRun_advProg (adv : PK → C → Fin m → QAdv m n (m * w) q) :
    Prod.fst <$> (QuantumPackage.run (tlAdvProg adv) (tlRunImpl P eM eR chalA tblA w)).run
        (none, ((tlRef P eM eR chalA tblA).prot.init, ())) =
      tlCP P eM eR chalA tblA adv := by
  simp only [tlAdvProg, run_call]
  rw [StateT.run_bind, roQPkg_sem_inr]
  erw [tlRefQ_sem_run, tlRef_step_init, pmfLift_bind]
  simp only [pmfLift_pure, map_bind, map_pure, bind_assoc, pure_bind]
  rw [show (pmfLift (tlPMF P eM eR) : CPComp (m * n * (m * w)) _) =
    CPComp.sample (tlDist P eM eR) from rfl, tlCP]
  refine congrArg (CPComp.sample (tlDist P eM eR) >>= ·) (funext fun i => ?_)
  have hdc : tlDecChal ((tlRef P eM eR chalA tblA).skel.ans (tlRef P eM eR chalA tblA).prot.init
      tlChalCall (some i, .ret (chalA i), [])).2 = some (chalA i) := rfl
  erw [hdc]
  have hinv : TlRunInv P eM eR chalA tblA i
      (none, ((tlRef P eM eR chalA tblA).skel.ans (tlRef P eM eR chalA tblA).prot.init
        tlChalCall (some i, .ret (chalA i), [])).1, ()) :=
    ⟨rfl, rfl, fun _ => by simp only [CvGame.ans, CvGame.next, tlChalCall]; rfl,
      fun H h => by simp at h⟩
  obtain ⟨s₂, -, h₂⟩ := tlRun_segProg (w := w) P eM eR chalA tblA i q
    (adv (chalA i).1 (chalA i).2.1 (chalA i).2.2).U _ hinv
  rw [cpRun_eq_chain, run_call, StateT.run_bind, tlRunImpl_instU, bind_map_left, map_bind]
  refine congrArg (CPComp.prep (adv (chalA i).1 (chalA i).2.1 (chalA i).2.2).init >>= ·)
    (funext fun _ => ?_)
  rw [run_bind, StateT.run_bind]
  erw [h₂, bind_map_left, map_bind]
  refine congrArg (_ >>= ·) (funext fun _ => ?_)
  rw [run_call, StateT.run_bind, tlRunImpl_instB, bind_map_left]
  simp only [run_ret, StateT.run_pure, bind_pure_comp, Functor.map_map, id_map']

/-- **The T game with a quantum random oracle**: the quantum random-oracle package, whose table
is fetched by the table call, linked with the embedded GameLang game `tlGame chRet tbRet`. -/
def tlQROGame : QPkg (m * n * (m * w)) QIface.empty AJ :=
  qroGame tlρ (tlEnc P eM eR) m n (m * w) (tlTblCall (PK := PK) (C := C) (m := m) (n := n))
    tlDecTbl (tlGame P eM eR chRet tbRet)

/-- **The game of a one-round T adversary against the GameLang T game with a quantum random
oracle is the T experiment** at the answers `chalA` and `tblA`, when the returned terms evaluate
to them. -/
theorem tlGame_play_eq (hret : TlRetOk P eM eR chRet tbRet chalA tblA)
    (adv : PK → C → Fin m → QAdv m n (m * w) q) :
    ((tlAdvQPkg adv).link (tlQROGame P eM eR chRet tbRet (w := w))
        (fun r hr => (Set.notMem_empty r hr).elim)).play () =
      tlCP P eM eR chalA tblA adv := by
  have hAP : RegsDisjoint (tlAdvQPkg adv).regs
      (roQPkg m n (m * w) (tlTblCall (PK := PK) (C := C) (m := m) (n := n))
        (tlDecTbl (PK := PK) (C := C))).regs :=
    fun r hr => (Set.notMem_empty r hr).elim
  rw [tlQROGame, qroGame, QPkg.play_link_assoc _ _ _ hAP (regsDisjoint_coinRegs_right _)
      (regsDisjoint_coinRegs_right _) (fun r hr => (Set.notMem_empty r hr).elim),
    tlGame_play_eq_ref P eM eR chRet tbRet chalA tblA hret,
    play_link_eq _ _ (regsDisjoint_coinRegs_right _)]
  have e := QPkg.sem_link (tlAdvQPkg adv)
    (roQPkg m n (m * w) (tlTblCall (PK := PK) (C := C) (m := m) (n := n))
      (tlDecTbl (PK := PK) (C := C))) hAP
    ((tlRefQ P eM eR chalA tblA _).sem emptyImpl) ()
    ((), (none, ((tlRef P eM eR chalA tblA).prot.init, ())))
  dsimp only at e
  erw [e, QPkg.sem_run]
  rw [← tlRun_advProg P eM eR chalA tblA adv]
  simp only [tlAdvQPkg, stRun_fun, run_map, StateT.run_map, Functor.map_map]
  rfl

end Run

/-! ## The real, reprogrammed and substituted games -/

section TGames

variable {m n w q : ℕ} {PK SK M C R : Type} [Fintype PK] [Fintype SK] [Fintype M] [Fintype R]
  [Nonempty M] [Nonempty R] (P : Scheme PK SK M C R) (eM : M ≃ Fin m) (eR : R ≃ Fin n) [NeZero n]

/-- The challenge of the T game at the input `((pk, sk), m*, r, G)`: `pk`, `enc pk m* (G m*)` and
`m*`. -/
def tlChalReal (i : TInput PK SK M R m n) : PK × C × Fin m :=
  (i.1.1, P.enc i.1.1 i.2.1 (eR.symm (i.2.2.2 (eM i.2.1))), eM i.2.1)

/-- The challenge with fresh coins at the input `((pk, sk), m*, r, G)`: `pk`, `enc pk m* r` and
`m*`. -/
def tlChalFresh (i : TInput PK SK M R m n) : PK × C × Fin m :=
  (i.1.1, P.enc i.1.1 i.2.1 i.2.2.1, eM i.2.1)

/-- The game of a one-round T adversary against the GameLang T game with the returned terms
`chRet` and `tbRet` and a quantum random oracle. -/
def tlPlay (chRet tbRet : List (Exp (tlSig P eM eR))) (A : TAdv m n w q PK C) :
    CPComp (m * n * (m * w)) Bool :=
  ((tlAdvQPkg A.run).link (tlQROGame P eM eR chRet tbRet (w := w))
    (fun r hr => (Set.notMem_empty r hr).elim)).play ()

omit [Fintype PK] [Fintype SK] in
/-- The reads of the key pair and the block at a memory that holds them. -/
theorem tlRead_kp_blk (mem : Mem (tlSig P eM eR)) (k : PK × SK) (b : M × R × (Fin m → Fin n))
    (h0 : mem.arr 0 [] = some ⟨TlTy.kp, k⟩) (h1 : mem.arr 1 [] = some ⟨TlTy.blk, b⟩) :
    (mem.env []).read 0 [] = ⟨TlTy.kp, k⟩ ∧ (mem.env []).read 1 [] = ⟨TlTy.blk, b⟩ := by
  simp [Mem.env, h0, h1]

omit [Fintype PK] [Fintype SK] in
/-- The terms of the real game evaluate to the challenge `enc pk m* (G m*)` and the table `G`. -/
theorem tlRetOk_real :
    TlRetOk P eM eR (chRep P eM eR) (tbReal P eM eR) (tlChalReal P eM eR (C := C))
      fun i => i.2.2.2 := by
  intro mem k b h0 h1
  obtain ⟨r0, r1⟩ := tlRead_kp_blk P eM eR mem k b h0 h1
  refine ⟨?_, ?_⟩ <;>
    simp [chRep, tbReal, Exp.evalList, Exp.eval, r0, r1, tlInterp, tlEnc, tlChalReal]

omit [Fintype PK] [Fintype SK] in
/-- The terms of the reprogrammed game evaluate to the challenge `enc pk m* (G m*)` and the table
`G[m* ↦ r]`. -/
theorem tlRetOk_rep :
    TlRetOk P eM eR (chRep P eM eR) (tbRep P eM eR) (tlChalReal P eM eR (C := C))
      fun i => Function.update i.2.2.2 (eM i.2.1) (eR i.2.2.1) := by
  intro mem k b h0 h1
  obtain ⟨r0, r1⟩ := tlRead_kp_blk P eM eR mem k b h0 h1
  refine ⟨?_, ?_⟩ <;>
    simp [chRep, tbRep, Exp.evalList, Exp.eval, r0, r1, tlInterp, tlEnc, tlChalReal]

omit [Fintype PK] [Fintype SK] in
/-- The terms of the substituted game evaluate to the challenge `enc pk m* r` and the table `G`. -/
theorem tlRetOk_sub :
    TlRetOk P eM eR (chSub P eM eR) (tbSub P eM eR) (tlChalFresh P eM (C := C) (n := n))
      fun i => i.2.2.2 := by
  intro mem k b h0 h1
  obtain ⟨r0, r1⟩ := tlRead_kp_blk P eM eR mem k b h0 h1
  have hsw : tlInterp P eM eR TlFn.sw [⟨TlTy.blk, b⟩] = ⟨TlTy.blk, tlBlkPerm eM eR b⟩ := rfl
  refine ⟨?_, ?_⟩ <;>
    simp only [chSub, tbSub, chRep, tbRep, Exp.substList, Exp.subst, drawSubst, Exp.evalList,
      Exp.eval, r0, r1, ↓reduceIte, Nat.zero_ne_one, hsw] <;>
    simp [tlInterp, tlBlkPerm, swapAt, tlEnc, tlChalFresh]

/-- **The real GameLang T game accepts with probability `tOwAdvantage`**, on every input state. -/
theorem prTrue_play_real (A : TAdv m n w q PK C) (ρ : DensityMatrix (m * n * (m * w))) :
    (tlPlay P eM eR (chRep P eM eR) (tbReal P eM eR) A).prTrue ρ = tOwAdvantage P eM eR A := by
  rw [tlPlay, tlGame_play_eq P eM eR _ _ _ _ (tlRetOk_real P eM eR) A.run, prTrue_tlCP]
  rfl

/-- **The reprogrammed GameLang T game accepts with probability `tOwAdvantage'`**, on every input
state. -/
theorem prTrue_play_rep (A : TAdv m n w q PK C) (ρ : DensityMatrix (m * n * (m * w))) :
    (tlPlay P eM eR (chRep P eM eR) (tbRep P eM eR) A).prTrue ρ = tOwAdvantage' P eM eR A := by
  rw [tlPlay, tlGame_play_eq P eM eR _ _ _ _ (tlRetOk_rep P eM eR) A.run, prTrue_tlCP]
  rfl

/-- **The substituted GameLang T game** accepts with the probability of the OW-CPA game with
fresh coins and an independent oracle, on every input state. -/
theorem prTrue_play_sub (A : TAdv m n w q PK C) (ρ : DensityMatrix (m * n * (m * w))) :
    (tlPlay P eM eR (chSub P eM eR) (tbSub P eM eR) A).prTrue ρ =
      ∑ i : TInput PK SK M R m n,
        tSample P i * prOut (A.run i.1.1 (P.enc i.1.1 i.2.1 i.2.2.1) (eM i.2.1)) i.2.2.2 := by
  rw [tlPlay, tlGame_play_eq P eM eR _ _ _ _ (tlRetOk_sub P eM eR) A.run, prTrue_tlCP]
  rfl

omit [Fintype PK] [Fintype SK] in
/-- **The change of variables of the T transform is the pass `drawBij`** at the block `1`, the
type `blk` and the symbol `sw`: the checker accepts the reprogrammed game and the pass returns the
substituted game (an evaluation of `drawBij`). -/
theorem drawBij_tlRep :
    drawBij 1 TlTy.blk TlFn.sw (tlGame P eM eR (chRep P eM eR) (tbRep P eM eR)) =
      some (tlGame P eM eR (chSub P eM eR) (tbSub P eM eR)) :=
  rfl

omit [Fintype PK] [Fintype SK] in
/-- The change of variables keeps the uniform distribution of the block. -/
theorem tlBlkPerm_map_dist :
    ((tlSig P eM eR).dist TlTy.blk).map (tlBlkPerm eM eR) = (tlSig P eM eR).dist TlTy.blk :=
  PMF.uniformFintype_map_equiv _

omit [Fintype PK] [Fintype SK] in
/-- **The reprogrammed and the substituted GameLang T games are equal against every adversary
package with quantum access to the random oracle**, by the soundness of `drawBij` against
quantum adversaries. -/
theorem tlRep_play_eq_sub {hon : Type}
    (Ad : QPkg (m * n * (m * w)) (qroIface (m * n * (m * w)) (CvCall (tlI PK C m n))
      (CvOut (tlI PK C m n))) (QIface.main hon))
    (hAP : RegsDisjoint Ad.regs (roQPkg m n (m * w) (tlTblCall (PK := PK) (C := C) (m := m)
      (n := n)) (tlDecTbl (PK := PK) (C := C))).regs)
    (hA : RegsDisjoint Ad.regs (tlQROGame P eM eR (chRep P eM eR) (tbRep P eM eR) (w := w)).regs)
    (hA' : RegsDisjoint Ad.regs
      (tlQROGame P eM eR (chSub P eM eR) (tbSub P eM eR) (w := w)).regs) (x : hon) :
    (Ad.link (tlQROGame P eM eR (chRep P eM eR) (tbRep P eM eR)) hA).play x =
      (Ad.link (tlQROGame P eM eR (chSub P eM eR) (tbSub P eM eR)) hA').play x := by
  exact (qroGame_play tlρ (tlEnc P eM eR) m n (m * w) _ _ Ad hAP _ hA x).trans
    ((drawBij_quantum tlρ (tlEnc P eM eR) (tlBlkPerm_map_dist P eM eR)
      (tlSig_interp_sw P eM eR) (tlSig_permVal_dflt P eM eR) (drawBij_tlRep P eM eR) _ x).trans
      (qroGame_play tlρ (tlEnc P eM eR) m n (m * w) _ _ Ad hAP _ hA' x).symm)

/-- **`tOwAdvantage'_eq` through the GameLang games.** The reprogrammed game is the OW-CPA game
of `P` with fresh coins and an oracle independent of them: the reprogrammed GameLang game
accepts with probability `tOwAdvantage'`, the pass `drawBij` maps it to the substituted game with
the same game against the adversary package, and the substituted game accepts with the
probability of the fresh game. -/
theorem tOwAdvantage'_eq_drawBij (A : TAdv m n w q PK C) :
    tOwAdvantage' P eM eR A =
      ∑ i : TInput PK SK M R m n,
        tSample P i * prOut (A.run i.1.1 (P.enc i.1.1 i.2.1 i.2.2.1) (eM i.2.1)) i.2.2.2 := by
  have kp := (PMF.support_nonempty P.keygen).some
  have ρ := (A.run kp.1 (P.enc kp.1 (Classical.arbitrary M) (Classical.arbitrary R))
    (eM (Classical.arbitrary M))).init
  rw [← prTrue_play_rep P eM eR A ρ, ← prTrue_play_sub P eM eR A ρ, tlPlay, tlPlay,
    tlRep_play_eq_sub P eM eR (tlAdvQPkg A.run) (fun r hr => (Set.notMem_empty r hr).elim)
      (fun r hr => (Set.notMem_empty r hr).elim) (fun r hr => (Set.notMem_empty r hr).elim)]

/-- **The one-way-to-hiding step of the T transform over the reprogrammed GameLang game**
(Hofheinz–Hövelmanns–Kiltz, TCC 2017, Theorem 4.4): the real game accepts with probability at
most that of the reprogrammed game plus `4 √(q · tFind)`. -/
theorem tl_ow_le_reprogrammed_add_find (A : TAdv m n w q PK C)
    (ρ : DensityMatrix (m * n * (m * w))) :
    (tlPlay P eM eR (chRep P eM eR) (tbReal P eM eR) A).prTrue ρ ≤
      (tlPlay P eM eR (chRep P eM eR) (tbRep P eM eR) A).prTrue ρ +
        4 * ((q : ℝ≥0∞) * tFind P eM eR A) ^ (1 / 2 : ℝ) := by
  rw [prTrue_play_real, prTrue_play_rep]
  exact tOw_le_reprogrammed_add_find P eM eR A

/-- **The T-transform hop over the GameLang games**: the real game accepts with probability at
most that of the substituted game, the OW-CPA game with fresh coins and an independent oracle,
plus `4 √(q · tFind)`; the bound of `tOw_le_reprogrammed_add_find` composed with the change of
variables `drawBij`. -/
theorem tl_ow_le_fresh_add_find (A : TAdv m n w q PK C) (ρ : DensityMatrix (m * n * (m * w))) :
    (tlPlay P eM eR (chRep P eM eR) (tbReal P eM eR) A).prTrue ρ ≤
      (tlPlay P eM eR (chSub P eM eR) (tbSub P eM eR) A).prTrue ρ +
        4 * ((q : ℝ≥0∞) * tFind P eM eR A) ^ (1 / 2 : ℝ) := by
  rw [prTrue_play_real, prTrue_play_sub, ← tOwAdvantage'_eq_drawBij]
  exact tOw_le_reprogrammed_add_find P eM eR A

end TGames

end CatCrypt.GameLang.QROMTTransform

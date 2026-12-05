/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.AEADNonceCtxtGame
public import CatCryptCore.GameLang.TypedAdv
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# INT-CTXT of a nonce-based AEAD as an equivalence of side packages

The keyed games of `AEADNonceCtxtGame` (`ctxtGame`) as a pair of one-shot games over the
operations `enc`, `dec` and `corrupt`, whose replications are the sides of an equivalence of
the library. The state is the log of the encryptions in the cell `0` and the corruption flag in
the cell `1`:

```
aeadCtxtReal:   enc(n, a, m)  := if fresh(cell 0, n) then
                                   cell 0 := add(cell 0, k, n, a, m); return seal(k, n, a, m)
                                 else return refused()
                dec(n, a, c)  := dec(k, n, a, c)
                corrupt()     := cell 1 := set(); return corr(k)
aeadCtxtIdeal:  the same, except dec(n, a, c) := cdec(cell 1, cell 0, k, n, a, c)
```

The conditional decryption `cdec` is the ideal decryption `ctxtDecAns` of the decoded log and
flag. The replication of each one-shot game accepts every safe adversary within the grade as
the keyed game accepts the relabelled adversary (`accept_aeadCtxt_of_safeQ`), so the advantage
between the replications is at most the INT-CTXT advantage of the reduction `aeadCtxtLibRed`
(`aeadCtxt_adv`). `aeadNonceCtxtLib` is the equivalence, `aeadNonceCtxtLibTyped` the equivalence
against typed adversaries.

## Main results

* `AeadCtxtSyms`, `AeadCtxtOp`, `aeadCtxtBody`, `aeadCtxtOneShot` — the signature, the
  operations, the bodies and the one-shot games.
* `aeadCtxtDec`, `aeadCtxtEncA`, `aeadCtxtRelabel`, `aeadCtxtLibRed` — the relabelling of
  queries and answers, the relabelled adversary and the reduction.
* `aeadCtxtSide_oracle` — a call of the reusable reading is a call of the keyed game.
* `accept_aeadCtxt_of_safeQ` — the replications as the keyed games, for a safe adversary.
* `aeadCtxt_adv` — the advantage between the replications is at most the INT-CTXT advantage of
  the reduction.
* `aeadCtxt_inst?_corrupt` — at the grade `0` of `corrupt` the replication has no instance of
  `corrupt`.
* `aeadNonceCtxtLib`, `aeadNonceCtxtLibTyped` — the equivalences of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open scoped ENNReal

/-- **The signature of the ciphertext-integrity games** of a nonce-based AEAD `E`: the types of
keys, nonces, associated data, messages, ciphertexts, answers, logs and corruption flags with
their decodings and the encodings of answers; the symbols `fresh(l, n)`, `seal(k, n, a, m)`,
`refused()`, `dec(k, n, a, c)`, the conditional decryption `cdec(f, l, k, n, a, c)`, the log
operations `add` and `empty()`, the flag values `unset()` and `set()` and the answer `corr(k)` of
a corruption, with their interpretations; `Ok` is the admission of values at types. -/
structure AeadCtxtSyms (S : CvSig) {K Nn AD M CT : Type} [Fintype K] [Nonempty K] [DecidableEq Nn]
    [DecidableEq AD] [DecidableEq CT] (E : OTAEAD K (Nn × AD) M CT)
    (Ok : Val S → S.Ty → Prop := fun _ _ => True) where
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The type of nonces. -/
  nTy : S.Ty
  /-- The type of associated data. -/
  adTy : S.Ty
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of ciphertexts. -/
  cTy : S.Ty
  /-- The type of the answer of an encryption. -/
  ctResTy : S.Ty
  /-- The type of the answer of a decryption. -/
  msgResTy : S.Ty
  /-- The type of logs. -/
  logTy : S.Ty
  /-- The type of corruption flags. -/
  flagTy : S.Ty
  /-- The key of a value. -/
  kOf : Val S → K
  /-- The nonce of a value. -/
  nOf : Val S → Nn
  /-- The associated data of a value. -/
  adOf : Val S → AD
  /-- The message of a value. -/
  mOf : Val S → M
  /-- The ciphertext of a value. -/
  cOf : Val S → CT
  /-- The log of a value. -/
  logOf : Val S → List (((Nn × AD) × CT) × M)
  /-- The corruption flag of a value. -/
  flagOf : Val S → Bool
  /-- The encoding of the answer of an encryption. -/
  ctVal : Option CT → Val S
  /-- The encoding of the answer of a decryption. -/
  msgVal : Option M → Val S
  /-- The encoding of keys. -/
  keyVal : K → Val S
  /-- The freshness test of a nonce. -/
  freshFn : S.Fn
  /-- Encryption under a key. -/
  sealFn : S.Fn
  /-- The answer at a repeated nonce. -/
  refusedFn : S.Fn
  /-- Decryption under a key. -/
  decFn : S.Fn
  /-- The conditional decryption. -/
  cdecFn : S.Fn
  /-- The log with an encryption appended. -/
  addFn : S.Fn
  /-- The empty log. -/
  emptyFn : S.Fn
  /-- The cleared flag. -/
  unsetFn : S.Fn
  /-- The set flag. -/
  setFn : S.Fn
  /-- The answer of a corruption. -/
  corrFn : S.Fn
  /-- Keys are drawn uniformly. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = PMF.uniformFintype K
  /-- The two boolean values differ. -/
  bool_ne : S.boolVal false ≠ S.boolVal true
  /-- `fresh(l, n)` tests that the nonce is unused in the decoded log. -/
  interp_fresh : ∀ l n, Ok l logTy → Ok n nTy →
    S.interp freshFn [l, n] = S.boolVal (!nonceUsed (logOf l) (nOf n))
  /-- `seal(k, n, a, m)` is the encryption of the decoded message. -/
  interp_seal : ∀ k n a m, Ok k kTy → Ok n nTy → Ok a adTy → Ok m mTy →
    S.interp sealFn [k, n, a, m] = ctVal (some (E.enc (kOf k) (nOf n, adOf a) (mOf m)))
  /-- `refused()` encodes the refusal. -/
  interp_refused : S.interp refusedFn [] = ctVal none
  /-- `dec(k, n, a, c)` is the decryption of the decoded ciphertext. -/
  interp_dec : ∀ k n a c, Ok k kTy → Ok n nTy → Ok a adTy → Ok c cTy →
    S.interp decFn [k, n, a, c] = msgVal (E.dec (kOf k) (nOf n, adOf a) (cOf c))
  /-- `cdec(f, l, k, n, a, c)` is the ideal decryption from the decoded log and flag. -/
  interp_cdec : ∀ f l k n a c, Ok f flagTy → Ok l logTy → Ok k kTy → Ok n nTy →
    Ok a adTy → Ok c cTy → S.interp cdecFn [f, l, k, n, a, c] =
      msgVal (ctxtDecAns E true (kOf k) (logOf l, flagOf f) (nOf n) (adOf a) (cOf c))
  /-- `add(l, k, n, a, m)` appends the encryption of the decoded message. -/
  logOf_add : ∀ l k n a m, Ok l logTy → Ok k kTy → Ok n nTy → Ok a adTy → Ok m mTy →
    logOf (S.interp addFn [l, k, n, a, m]) =
      (((nOf n, adOf a), E.enc (kOf k) (nOf n, adOf a) (mOf m)), mOf m) :: logOf l
  /-- The empty log. -/
  logOf_empty : logOf (S.interp emptyFn []) = []
  /-- The cleared flag. -/
  flagOf_unset : flagOf (S.interp unsetFn []) = false
  /-- The set flag. -/
  flagOf_set : flagOf (S.interp setFn []) = true
  /-- `corr(k)` encodes the decoded key. -/
  interp_corr : ∀ k, Ok k kTy → S.interp corrFn [k] = keyVal (kOf k)
  /-- Values are admitted at their own type. -/
  ok_val : ∀ t v, Ok ⟨t, v⟩ t
  /-- Encodings of encryption answers are admitted. -/
  ok_ctVal : ∀ c, Ok (ctVal c) ctResTy
  /-- Encodings of decryption answers are admitted. -/
  ok_msgVal : ∀ m, Ok (msgVal m) msgResTy
  /-- Encodings of keys are admitted. -/
  ok_keyVal : ∀ k, Ok (keyVal k) kTy
  /-- The extended log is admitted. -/
  ok_add : ∀ l k n a m, Ok l logTy → Ok k kTy → Ok n nTy → Ok a adTy → Ok m mTy →
    Ok (S.interp addFn [l, k, n, a, m]) logTy
  /-- The empty log is admitted. -/
  ok_empty : Ok (S.interp emptyFn []) logTy
  /-- The cleared flag is admitted. -/
  ok_unset : Ok (S.interp unsetFn []) flagTy
  /-- The set flag is admitted. -/
  ok_set : Ok (S.interp setFn []) flagTy

/-- The operations of the ciphertext-integrity games. -/
inductive AeadCtxtOp
  /-- `enc(n, a, m)`. -/
  | enc
  /-- `dec(n, a, c)`. -/
  | dec
  /-- `corrupt()`. -/
  | corrupt
  deriving DecidableEq

/-- All operations of the ciphertext-integrity games. -/
def aeadCtxtOps : List AeadCtxtOp := [.enc, .dec, .corrupt]

variable {S : CvSig} {K Nn AD M CT : Type} [Fintype K] [Nonempty K] [DecidableEq Nn]
  [DecidableEq AD] [DecidableEq CT] {E : OTAEAD K (Nn × AD) M CT} {Ok : Val S → S.Ty → Prop}
  (Y : AeadCtxtSyms S E Ok)

/-- The argument types of the operations. -/
def aeadCtxtArgTy : AeadCtxtOp → List S.Ty
  | .enc => [Y.nTy, Y.adTy, Y.mTy]
  | .dec => [Y.nTy, Y.adTy, Y.cTy]
  | .corrupt => []

/-- The result types of the operations. -/
def aeadCtxtResTy : AeadCtxtOp → List S.Ty
  | .enc => [Y.ctResTy]
  | .dec => [Y.msgResTy]
  | .corrupt => [Y.kTy]

/-- The argument declarations of the operations: `1` to `3` for `enc`, `4` to `6` for `dec`. -/
def aeadCtxtArgs : AeadCtxtOp → List (Var × S.Ty)
  | .enc => [(1, Y.nTy), (2, Y.adTy), (3, Y.mTy)]
  | .dec => [(4, Y.nTy), (5, Y.adTy), (6, Y.cTy)]
  | .corrupt => []

/-- The argument variable `a` read at the call index `0`. -/
def aeadCtxtArg (a : Var) : Exp S := .var a [.idx 0]

/-- **The bodies of the ciphertext-integrity games.** `enc` appends to the log of the cell `0`
and returns the ciphertext at an unused nonce and refuses at a used one; `dec` returns the
decryption on the real side and the conditional decryption from the flag of the cell `1` and the
log on the ideal side (`ideal`); `corrupt` sets the flag and returns `corr(k)`. -/
def aeadCtxtBody (ideal : Bool) : AeadCtxtOp → Body S (ImpSig.empty S)
  | .enc =>
    .ite (.app Y.freshFn [.cell 0, aeadCtxtArg 1])
      (.setCell 0
        (.app Y.addFn [.cell 0, .var 0 [], aeadCtxtArg 1, aeadCtxtArg 2, aeadCtxtArg 3])
        (.ret [.app Y.sealFn [.var 0 [], aeadCtxtArg 1, aeadCtxtArg 2, aeadCtxtArg 3]] 0))
      (.ret [.app Y.refusedFn []] 0)
  | .dec => if ideal then
        .ret [.app Y.cdecFn [.cell 1, .cell 0, .var 0 [], aeadCtxtArg 4, aeadCtxtArg 5,
          aeadCtxtArg 6]] 0
      else .ret [.app Y.decFn [.var 0 [], aeadCtxtArg 4, aeadCtxtArg 5, aeadCtxtArg 6]] 0
  | .corrupt => .setCell 1 (.app Y.setFn []) (.ret [.app Y.corrFn [.var 0 []]] 0)

/-- The one-shot oracle set over the operations `ops`: a declaration per operation. -/
def aeadCtxtOSet (ideal : Bool) :
    List AeadCtxtOp → OSet S (ImpSig.empty S) (slotIface S AeadCtxtOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (aeadCtxtArgs Y o) (aeadCtxtBody Y ideal o)) (aeadCtxtOSet ideal os)

/-- **The one-shot ciphertext-integrity games**: the key `0`, the log in the cell `0`, initially
`empty()`, the flag in the cell `1`, initially `unset()`, and the oracle set over all
operations. -/
def aeadCtxtOneShot (ideal : Bool) : Game S (slotIface S AeadCtxtOp fun _ => 1) where
  init := [(0, Y.kTy)]
  cells := [(0, Y.logTy, .app Y.emptyFn []), (1, Y.flagTy, .app Y.unsetFn [])]
  oracles := aeadCtxtOSet Y ideal aeadCtxtOps
  sites := []

/-- The query of the keyed games asked by an operation on argument values. -/
def aeadCtxtDec : AeadCtxtOp × List (Val S) → CtxtQ Nn AD M CT
  | (.enc, vs) => .enc (Y.nOf (vs.getD 0 S.dfltVal)) (Y.adOf (vs.getD 1 S.dfltVal))
      (Y.mOf (vs.getD 2 S.dfltVal))
  | (.dec, vs) => .dec (Y.nOf (vs.getD 0 S.dfltVal)) (Y.adOf (vs.getD 1 S.dfltVal))
      (Y.cOf (vs.getD 2 S.dfltVal))
  | (.corrupt, _) => .corrupt

/-- The answer of the keyed games as a list of values. -/
def aeadCtxtEncA : CtxtA K M CT → List (Val S)
  | .ct c => [Y.ctVal c]
  | .msg m => [Y.msgVal m]
  | .key k => [Y.keyVal k]

/-- **The relabelled adversary** of the keyed games: each call is asked as its query
`aeadCtxtDec` and each answer is read as its encoding. -/
def aeadCtxtRelabel (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool :=
  OracleAdv.mapQueryAnswer (aeadCtxtDec Y) (aeadCtxtEncA Y) B

/-- **The reduction to INT-CTXT**: the reduction of the relabelled adversary. -/
def aeadCtxtLibRed (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × CT))
      (IcAns ((Nn × AD) × M) ((Nn × AD) × CT)) Bool :=
  ctxtRed (aeadCtxtRelabel Y B)

/-- The admission of the queries: the argument values have their types. -/
def aeadCtxtQOk (e : AeadCtxtOp × List (Val S)) : Prop :=
  ∀ p ∈ (aeadCtxtArgTy Y e.1).zipIdx, Ok (e.2.getD p.2 S.dfltVal) p.1

/-- The admission of the answers: the result values have their types. -/
def aeadCtxtAOk (e : AeadCtxtOp × List (Val S)) (r : List (Val S)) : Prop :=
  List.Forall₂ Ok r (aeadCtxtResTy Y e.1)

/-- The replications of the one-shot games are side packages. -/
theorem aeadCtxt_reuse_sideB (ideal : Bool) (q : AeadCtxtOp → ℕ) (nq : AeadCtxtOp → ParamId) :
    ((aeadCtxtOneShot Y ideal).reuse q 0 nq).SideB = true := by
  cases ideal <;> rfl

/-- The replications of the one-shot games pass the side conditions. -/
theorem aeadCtxt_reuse_sideOk (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) :
    ((aeadCtxtOneShot Y ideal).reuse q 0 nq).sideOk nq = true := by
  cases ideal <;>
    simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, aeadCtxtOneShot, aeadCtxtOSet, aeadCtxtOps,
      aeadCtxtBody, aeadCtxtArgs, aeadCtxtArg, OSet.sideOk, OSet.sideDecls, Body.idxCur,
      Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur,
      Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The declarations of the replications. -/
theorem aeadCtxt_sideDecl (ideal : Bool) (q : AeadCtxtOp → ℕ) (nq : AeadCtxtOp → ParamId)
    (o : AeadCtxtOp) :
    ((aeadCtxtOneShot Y ideal).reuse q 0 nq).oracles.sideDecl? o =
      some (0, nq o, aeadCtxtArgs Y o, aeadCtxtBody Y ideal o) := by
  cases o <;> rfl

/-- The key of a key of the games. -/
def aeadCtxtKey (k : TKey S [(0, Y.kTy)]) : K := Y.kOf ⟨Y.kTy, k.1⟩

/-- The log and the flag of a state of the reusable reading. -/
def aeadCtxtSt (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) :
    CtxtSt Nn AD M CT :=
  (Y.logOf (σ.1 0), Y.flagOf (σ.1 1))

/-- The keys of the games are uniform. -/
theorem tkeyDist_aeadCtxt_map :
    (tkeyDist [(0, Y.kTy)]).map (aeadCtxtKey Y) = PMF.uniformFintype K := by
  rw [← Y.dist_k]
  simp only [tkeyDist, PMF.map_bind]
  exact (congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _))).trans
    (PMF.bind_pure_comp _ _)

/-- The initial state of the reusable reading has the empty log and the flag cleared. -/
theorem aeadCtxtSt_init (ideal : Bool) (q : AeadCtxtOp → ℕ) (nq : AeadCtxtOp → ParamId) :
    aeadCtxtSt Y (((aeadCtxtOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((aeadCtxtOneShot Y ideal).reuse q 0 nq).initMem.tbl) = ([], false) := by
  simp [aeadCtxtSt, Pkg.initMem, Pkg.reuse, aeadCtxtOneShot, Exp.eval, Exp.evalList,
    Y.logOf_empty, Y.flagOf_unset]

set_option linter.flexible false in
/-- **A call of the reusable reading is a call of the keyed game.** At a state whose cells are
admitted and an admitted query, the call of the reusable reading of a replication, with the state
read as its log and flag, is the call of the keyed game at the decoded key, log, flag and query,
with the answer encoded; the answer is admitted and the cells stay admitted. -/
theorem aeadCtxtSide_oracle (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S [(0, Y.kTy)]) (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (e : AeadCtxtOp × List (Val S)) (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy)
    (hq : aeadCtxtQOk Y e) :
    ((((aeadCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e).map
        (Prod.map id (aeadCtxtSt Y)) =
      (ctxtOracle E ideal (aeadCtxtKey Y k) (aeadCtxtSt Y σ)
        (aeadCtxtDec Y e)).map (fun x => (aeadCtxtEncA Y x.1, x.2)) ∧
    ∀ z : List (Val S) × ((CellId → Val S) × (S.TblName → List (List (Val S)))),
      z ∈ ((((aeadCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e).support →
      aeadCtxtAOk Y e z.1 ∧ Ok (z.2.1 0) Y.logTy ∧ Ok (z.2.1 1) Y.flagTy := by
  rw [Pkg.sideKeyed_oracle ρ dflt _ k σ e (aeadCtxt_sideDecl Y ideal q nq e.1)]
  obtain ⟨o, vs⟩ := e
  cases o
  · have hbv : ∀ b, (S.boolVal b = S.boolVal true) ↔ b = true := by
      intro b; cases b <;> simp [Y.bool_ne]
    by_cases hu : nonceUsed (Y.logOf (σ.1 0)) (Y.nOf (vs.getD 0 S.dfltVal)) = true <;>
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
    · simp only [List.getD_nil, List.getD_cons_zero] at hu
      have h0 := hq (Y.nTy, 0) (by simp [aeadCtxtArgTy, List.zipIdx])
      have h1 := hq (Y.adTy, 1) (by simp [aeadCtxtArgTy, List.zipIdx])
      have h2 := hq (Y.mTy, 2) (by simp [aeadCtxtArgTy, List.zipIdx])
      simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      simp [aeadCtxtBody, ctxtOracle, aeadCtxtDec, aeadCtxtEncA, aeadCtxtArgs, aeadCtxtArg,
        Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds,
        Pkg.reuse, aeadCtxtOneShot, TKey.toList, Mem.empty, PMF.pure_map, aeadCtxtKey,
        aeadCtxtSt, retOf, IdxEnv.get, Y.interp_fresh, hbv, Y.interp_seal, Y.interp_refused,
        Y.logOf_add, h0, h1, h2, hl, Y.ok_val, aeadCtxtAOk, aeadCtxtResTy, hu]
      intro a a₁ b h
      erw [PMF.mem_support_pure_iff] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨.cons (Y.ok_ctVal _) .nil, ?_, ?_⟩ <;>
        simp [Y.ok_add, hl, hf, h0, h1, h2, Y.ok_val]
  · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
    · have h0 := hq (Y.nTy, 0) (by simp [aeadCtxtArgTy, List.zipIdx])
      have h1 := hq (Y.adTy, 1) (by simp [aeadCtxtArgTy, List.zipIdx])
      have h2 := hq (Y.cTy, 2) (by simp [aeadCtxtArgTy, List.zipIdx])
      simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2
      cases ideal <;>
      · simp [aeadCtxtBody, ctxtOracle, aeadCtxtDec, aeadCtxtEncA, aeadCtxtArgs, aeadCtxtArg,
          Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds,
          Pkg.reuse, aeadCtxtOneShot, TKey.toList, Mem.empty, PMF.pure_map, aeadCtxtKey,
          aeadCtxtSt, retOf, IdxEnv.get, Y.interp_dec, Y.interp_cdec, ctxtDecAns, h0, h1, h2, hl,
          hf, Y.ok_val, aeadCtxtAOk, aeadCtxtResTy]
        intro a a₁ b h
        erw [PMF.mem_support_pure_iff] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.cons (Y.ok_msgVal _) .nil, hl, hf⟩
  · simp [aeadCtxtBody, ctxtOracle, aeadCtxtDec, aeadCtxtEncA,
      aeadCtxtArgs, Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem,
      keyBinds, Pkg.reuse, aeadCtxtOneShot, TKey.toList, Mem.empty, PMF.pure_map, Y.interp_corr,
      Y.flagOf_set, aeadCtxtKey, aeadCtxtSt, retOf, Function.update, aeadCtxtAOk,
      Y.ok_val, aeadCtxtResTy]
    intro a a₁ b h
    erw [PMF.mem_support_pure_iff] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨.cons (Y.ok_keyVal _) .nil, by simpa using hl, by simpa using Y.ok_set⟩

/-- **The reusable reading is the keyed game, for a safe adversary.** -/
theorem accept_aeadCtxt_of_safeQ (ideal : Bool) {q : AeadCtxtOp → ℕ}
    {nq : AeadCtxtOp → ParamId} {ρ : ParamVal} (hρ : ∀ o, ρ (nq o) = q o)
    (dflt : List (Val S))
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (aeadCtxtQOk Y) (aeadCtxtAOk Y) fun _ => True) :
    (((aeadCtxtOneShot Y ideal).reuse q 0 nq).repl ρ dflt).accept B =
      (ctxtGame E ideal).accept (aeadCtxtRelabel Y B) := by
  rw [Pkg.accept_repl_sideKeyed ρ _ nq (aeadCtxt_reuse_sideOk Y ideal q nq)
    (aeadCtxt_reuse_sideB Y ideal q nq) hρ (fun o => by rw [aeadCtxt_sideDecl]; rfl) dflt B hB]
  unfold KeyedGame.accept
  change ((tkeyDist [(0, Y.kTy)]).bind fun k => (OracleAdv.run
      ((((aeadCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k) B
      (((aeadCtxtOneShot Y ideal).reuse q 0 nq).initMem.cell,
        ((aeadCtxtOneShot Y ideal).reuse q 0 nq).initMem.tbl)).map Prod.fst) true =
    ((PMF.uniformFintype K).bind fun r => (OracleAdv.run (ctxtOracle E ideal r)
      (aeadCtxtRelabel Y B) ([], false)).map Prod.fst) true
  rw [← tkeyDist_aeadCtxt_map Y, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, aeadCtxtRelabel, OracleAdv.run_mapQueryAnswer,
    ← aeadCtxtSt_init Y ideal q nq]
  have h := OracleAdv.run_map_state_budget_of_safeQ Prod.fst
    ((((aeadCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k)
    (fun s d => (ctxtOracle E ideal (aeadCtxtKey Y k) s (aeadCtxtDec Y d)).map
      fun x => (aeadCtxtEncA Y x.1, x.2))
    (aeadCtxtSt Y)
    (fun _ σ => Ok (σ.1 0) Y.logTy ∧ Ok (σ.1 1) Y.flagTy) ?hstep ?hpres B q
    (((aeadCtxtOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((aeadCtxtOneShot Y ideal).reuse q 0 nq).initMem.tbl) hB hT
    (by simpa [Pkg.initMem, Pkg.reuse, aeadCtxtOneShot, Exp.eval, Exp.evalList] using
      And.intro Y.ok_empty Y.ok_unset)
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r σ e ⟨hl, hf⟩ _ hq
    exact (aeadCtxtSide_oracle Y ideal q nq ρ dflt k σ e hl hf hq).1
  case hpres =>
    rintro r σ e ⟨hl, hf⟩ _ hq z hz
    obtain ⟨ha, hl', hf'⟩ := (aeadCtxtSide_oracle Y ideal q nq ρ dflt k σ e hl hf hq).2 z hz
    exact ⟨ha, hl', hf'⟩

/-- **The advantage of the ciphertext-integrity games of the library.** At a grade equal to the
replication parameters, the advantage of a safe adversary within the grade between the
replications of the real and the ideal one-shot games is at most the INT-CTXT advantage of the
reduction `aeadCtxtLibRed`. -/
theorem aeadCtxt_adv (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (q : AeadCtxtOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o)
    (dflt : List (Val S)) (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (aeadCtxtQOk Y) (aeadCtxtAOk Y) fun _ => True) :
    KeyedGame.advantage (((aeadCtxtOneShot Y false).reuse q 0 nq).repl ρ dflt)
      (((aeadCtxtOneShot Y true).reuse q 0 nq).repl ρ dflt) B ≤
        IntCtxt_Advantage (ctxtSEnc E) (aeadCtxtLibRed Y B) := by
  rw [KeyedGame.advantage, accept_aeadCtxt_of_safeQ Y false hρ dflt B hB hT,
    accept_aeadCtxt_of_safeQ Y true hρ dflt B hB hT]
  exact ctxt_adv_le E hc (aeadCtxtRelabel Y B)

/-- **Without corruption calls.** When the replication parameter of `corrupt` is `0`, the
replication of a one-shot game has no instance of `corrupt`. -/
theorem aeadCtxt_inst?_corrupt (ideal : Bool) (q : AeadCtxtOp → ℕ) (nq : AeadCtxtOp → ParamId)
    (ρ : ParamVal) (hρ : ρ (nq .corrupt) = 0) (av : AvailMap) (j : ℕ) :
    ((aeadCtxtOneShot Y ideal).reuse q 0 nq).inst? ρ av .corrupt [j] = none := by
  simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, Pkg.reuse, OSet.reuse, aeadCtxtOneShot,
    aeadCtxtOSet, aeadCtxtOps, OSet.inst?, hρ]

/-- At the default admission every adversary is safe. -/
theorem aeadCtxt_safeQ_every (Y : AeadCtxtSyms S E)
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool) :
    B.SafeQ (aeadCtxtQOk Y) (aeadCtxtAOk Y) fun _ => True :=
  OracleAdv.SafeQ.of_forall (fun _ _ _ => trivial) (fun _ => trivial) B

/-- **The ciphertext-integrity equivalence of the library**: the replications of the real and the
ideal one-shot games with the distinct replication parameters `nq`, and the bound the INT-CTXT
advantage of the reduction `aeadCtxtLibRed`, at every grade. -/
noncomputable def aeadNonceCtxtLib (Y : AeadCtxtSyms S E)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (aeadCtxtArgTy Y) (aeadCtxtResTy Y) (aeadCtxtOneShot Y false)
    (aeadCtxtOneShot Y true) 0 nq hnq dflt (fun q => aeadCtxt_reuse_sideB Y false q nq)
    (fun o => by rw [aeadCtxt_sideDecl]; rfl) (fun q => aeadCtxt_reuse_sideB Y true q nq)
    (fun o => by rw [aeadCtxt_sideDecl]; rfl)
    (fun _ B => IntCtxt_Advantage (ctxtSEnc E) (aeadCtxtLibRed Y B)) (fun _ => monotone_const)
    (fun q _ hρ B hB => aeadCtxt_adv Y hc nq q _ hρ dflt B hB (aeadCtxt_safeQ_every Y B))

/-- A query whose values have the argument types of its operation is admitted. -/
theorem aeadCtxtQOk_of_typed (Y : AeadCtxtSyms S E fun v t => v.1 = t)
    (e : AeadCtxtOp × List (Val S)) (he : e.2.map Sigma.fst = aeadCtxtArgTy Y e.1) :
    aeadCtxtQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o <;> rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
    simp_all [aeadCtxtQOk, aeadCtxtArgTy]

/-- Admitted answers have the result types of their operation. -/
theorem aeadCtxtAOk_typed (Y : AeadCtxtSyms S E fun v t => v.1 = t)
    (e : AeadCtxtOp × List (Val S)) (r : List (Val S)) (hr : aeadCtxtAOk Y e r) :
    r.map Sigma.fst = aeadCtxtResTy Y e.1 := by
  unfold aeadCtxtAOk at hr
  generalize aeadCtxtResTy Y e.1 = ts at hr ⊢
  induction hr with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- Typed adversaries are safe at the admission of values by their types. -/
theorem aeadCtxt_safeQ_of_typed (Y : AeadCtxtSyms S E fun v t => v.1 = t)
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (aeadCtxtArgTy Y) (aeadCtxtResTy Y) B) :
    B.SafeQ (aeadCtxtQOk Y) (aeadCtxtAOk Y) fun _ => True :=
  OracleAdv.SafeQ.imp (fun e he => aeadCtxtQOk_of_typed Y e he)
    (fun e r hr => aeadCtxtAOk_typed Y e r hr) hB

/-- **The ciphertext-integrity equivalence of the library against typed adversaries**: the
equivalence `aeadNonceCtxtLib` with the bound `typedBound`, at the admission of values by their
types. -/
noncomputable def aeadNonceCtxtLibTyped (Y : AeadCtxtSyms S E fun v t => v.1 = t)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (aeadCtxtArgTy Y) (aeadCtxtResTy Y) (aeadCtxtOneShot Y false)
    (aeadCtxtOneShot Y true) 0 nq hnq dflt (fun q => aeadCtxt_reuse_sideB Y false q nq)
    (fun o => by rw [aeadCtxt_sideDecl]; rfl) (fun q => aeadCtxt_reuse_sideB Y true q nq)
    (fun o => by rw [aeadCtxt_sideDecl]; rfl)
    (typedBound (aeadCtxtArgTy Y) (aeadCtxtResTy Y)
      fun _ B => IntCtxt_Advantage (ctxtSEnc E) (aeadCtxtLibRed Y B))
    (typedBound_mono _ _ fun _ => monotone_const)
    (fun q _ hρ B hB => adv_le_typedBound _ B fun hT =>
      aeadCtxt_adv Y hc nq q _ hρ dflt B hB (aeadCtxt_safeQ_of_typed Y B hT))

end CatCrypt.GameLang.Lib

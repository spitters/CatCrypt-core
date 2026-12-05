/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.MACGame
public import CatCryptCore.GameLang.TypedAdv
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# The MAC games with corruption of the library

CryptoVerif's macros `uf_cma_corrupt`, `suf_cma_corrupt`, `uf_cma` and `suf_cma` for one key of
an algebraic MAC `M` (`AlgMac`), as an equivalence of side packages through replication. The
keyed games are `macCmaGame` (`Lib/MACGame.lean`); here the one-shot games keep the key in the
variable `0`, the log of the tagging queries in the cell `0` and the corruption flag in the cell
`1`:

```
macOneShot false:  k <-R kTy;  cell 0 := empty();  cell 1 := unset()
                   tag(m)      := t <- mac(k, m); cell 0 := add(cell 0, m, t); return t
                   check(m, t) := verify(k, m, t)
                   corrupt()   := cell 1 := set(); return corr(k)
macOneShot true:   the same, except check(m, t) := ccheck(cell 1, cell 0, k, m, t)
```

The coins of a tag are drawn when the signature has a type of coins (`MacSyms.coinsTy`), and the
tag is a function of the key and the message otherwise. The conditional check `ccheck` is the
ideal check `macCheckAns` of the decoded log and flag. The signature has an admission predicate
`Ok` on values; the interpretations of the symbols are required on admitted arguments. Within the
grade, the replication of each one-shot game accepts every adversary whose queries and answers
are admitted as the keyed game accepts the relabelled adversary (`accept_mac_of_safeQ`), so the
advantage between the replications is at most the unforgeability advantage of the reduction
`macLibRed` (`mac_adv`). `macLib` is the equivalence for the admission `True`, and `macLibTyped`
the equivalence against typed adversaries, at the admission of values by their types.

## Main results

* `macTagDist`, `MacSyms` — the distribution of a tag and the signature of the games.
* `MacOp`, `macBody`, `macOneShot` — the operations, their bodies and the one-shot games.
* `macDec`, `macEncA`, `macRelabel`, `macLibRed` — the relabelling of queries and answers, the
  relabelled adversary and the reduction.
* `accept_mac_of_safeQ` — the replications as the keyed games, for safe adversaries.
* `mac_adv` — the advantage between the replications is at most the unforgeability advantage of
  the reduction.
* `mac_inst?_corrupt` — at the grade `0` of `corrupt` the replication has no instance of it.
* `macLib`, `macLibTyped` — the equivalences of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.KVAC
open CatCrypt.Crypto.MacCma
open scoped ENNReal

/-- The distribution of a tag of the key `k` on the message `m`: the point mass at `tagFn(k, m)`
without coins, and `tagFn(k, m, r)` at uniform coins `r` of the type `t` with coins. -/
noncomputable def macTagDist {S : CvSig} (coinsTy : Option S.Ty) (tagFn : S.Fn) (k m : Val S) :
    PMF (Val S) :=
  match coinsTy with
  | none => PMF.pure (S.interp tagFn [k, m])
  | some t => (S.dist t).map fun r => S.interp tagFn [k, m, ⟨t, r⟩]

/-- **The signature of the MAC games**: the types of the key, messages, tags, answers of a
corruption, logs and flags, the optional type of tag coins, the decodings and encodings of values,
the symbols of tagging, verification, the conditional check, the log operations, the flag values
and the answer of a corruption, with their interpretations on the values admitted by `Ok`. -/
structure MacSyms (S : CvSig) (M : AlgMac) (strong : Bool)
    (Ok : Val S → S.Ty → Prop := fun _ _ => True) where
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of tags. -/
  tTy : S.Ty
  /-- The type of the answers of a corruption. -/
  krTy : S.Ty
  /-- The type of logs. -/
  logTy : S.Ty
  /-- The type of corruption flags. -/
  flagTy : S.Ty
  /-- The type of tag coins, if a tag is randomized. -/
  coinsTy : Option S.Ty
  /-- The parameters and key coins of a value. -/
  kOf : Val S → M.Par × M.KeyCoins
  /-- The message of a value. -/
  mOf : Val S → M.Msg
  /-- The tag of a value. -/
  tOf : Val S → M.Tag
  /-- The log of a value. -/
  logOf : Val S → M.Log
  /-- The corruption flag of a value. -/
  flagOf : Val S → Bool
  /-- The encoding of tags. -/
  tagVal : M.Tag → Val S
  /-- The encoding of keys. -/
  keyVal : M.Key → Val S
  /-- Tagging. -/
  tagFn : S.Fn
  /-- Verification. -/
  verifyFn : S.Fn
  /-- The conditional check. -/
  ccheckFn : S.Fn
  /-- The log with a tagged pair added. -/
  addFn : S.Fn
  /-- The empty log. -/
  emptyFn : S.Fn
  /-- The cleared flag. -/
  unsetFn : S.Fn
  /-- The set flag. -/
  setFn : S.Fn
  /-- The answer of a corruption. -/
  corrFn : S.Fn
  /-- The keys are drawn from the setup of the MAC. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = M.setup
  /-- Tagging draws the tags of the MAC. -/
  dist_tag : ∀ k m, Ok k kTy → Ok m mTy → macTagDist coinsTy tagFn k m =
    (PMF.uniformFintype M.MacCoins).map fun r =>
      tagVal (M.mac (kOf k).1 (M.keyGen (kOf k).1 (kOf k).2) (mOf m) r)
  /-- Verification. -/
  interp_verify : ∀ k m t, Ok k kTy → Ok m mTy → Ok t tTy → S.interp verifyFn [k, m, t] =
    S.boolVal (M.verify (kOf k).1 (M.keyGen (kOf k).1 (kOf k).2) (mOf m) (tOf t))
  /-- The conditional check is the ideal check of the decoded log and flag. -/
  interp_ccheck : ∀ f l k m t, Ok f flagTy → Ok l logTy → Ok k kTy → Ok m mTy →
    Ok t tTy → S.interp ccheckFn [f, l, k, m, t] = S.boolVal (macCheckAns M strong true (kOf k).1
      (M.keyGen (kOf k).1 (kOf k).2) (logOf l, flagOf f) (mOf m) (tOf t))
  /-- `add` puts the decoded pair first. -/
  logOf_add : ∀ l m t, Ok l logTy → Ok m mTy → Ok t tTy →
    logOf (S.interp addFn [l, m, t]) = (mOf m, tOf t) :: logOf l
  /-- The empty log. -/
  logOf_empty : logOf (S.interp emptyFn []) = []
  /-- The cleared flag. -/
  flagOf_unset : flagOf (S.interp unsetFn []) = false
  /-- The set flag. -/
  flagOf_set : flagOf (S.interp setFn []) = true
  /-- The answer of a corruption is the encoded key. -/
  interp_corr : ∀ k, Ok k kTy →
    S.interp corrFn [k] = keyVal (M.keyGen (kOf k).1 (kOf k).2)
  /-- The tag of an encoded tag. -/
  tOf_tagVal : ∀ t, tOf (tagVal t) = t
  /-- A value is admitted at its own type. -/
  ok_val : ∀ t v, Ok ⟨t, v⟩ t
  /-- Booleans are admitted. -/
  ok_bool : ∀ b, Ok (S.boolVal b) S.boolTy
  /-- Encoded tags are admitted. -/
  ok_tagVal : ∀ t, Ok (tagVal t) tTy
  /-- Encoded keys are admitted. -/
  ok_keyVal : ∀ k, Ok (keyVal k) krTy
  /-- Logs with a pair added are admitted. -/
  ok_add : ∀ l m t, Ok l logTy → Ok m mTy → Ok t tTy → Ok (S.interp addFn [l, m, t]) logTy
  /-- The empty log is admitted. -/
  ok_empty : Ok (S.interp emptyFn []) logTy
  /-- The cleared flag is admitted. -/
  ok_unset : Ok (S.interp unsetFn []) flagTy
  /-- The set flag is admitted. -/
  ok_set : Ok (S.interp setFn []) flagTy

/-- The operations of the MAC games. -/
inductive MacOp
  /-- `tag(m)`. -/
  | tag
  /-- `check(m, t)`. -/
  | check
  /-- `corrupt()`. -/
  | corrupt
  deriving DecidableEq

/-- All operations of the MAC games. -/
def macOps : List MacOp := [.tag, .check, .corrupt]

variable {S : CvSig} {M : AlgMac} {strong : Bool} {Ok : Val S → S.Ty → Prop}
  (Y : MacSyms S M strong Ok)

/-- The argument types of the operations. -/
def macArgTy : MacOp → List S.Ty
  | .tag => [Y.mTy]
  | .check => [Y.mTy, Y.tTy]
  | .corrupt => []

/-- The result types of the operations. -/
def macResTy : MacOp → List S.Ty
  | .tag => [Y.tTy]
  | .check => [S.boolTy]
  | .corrupt => [Y.krTy]

/-- The argument declarations of the operations: `1` for `tag`, `2` and `3` for `check`. -/
def macArgs : MacOp → List (Var × S.Ty)
  | .tag => [(1, Y.mTy)]
  | .check => [(2, Y.mTy), (3, Y.tTy)]
  | .corrupt => []

/-- The argument variable `a` read at the call index `0`. -/
def macArg (a : Var) : Exp S := .var a [.idx 0]

/-- Store the tag `t` in the variable `5`, add the pair to the log of the cell `0` and return
the tag. -/
def macStore (t : Exp S) : Body S (ImpSig.empty S) :=
  .assign 5 t (.setCell 0 (.app Y.addFn [.cell 0, macArg 1, macArg 5]) (.ret [macArg 5] 0))

/-- The body of `tag`: the coins are sampled when the tag is randomized. -/
def macTagBody (coinsTy : Option S.Ty) : Body S (ImpSig.empty S) :=
  match coinsTy with
  | none => macStore Y (.app Y.tagFn [.var 0 [], macArg 1])
  | some t => .sample 4 t (macStore Y (.app Y.tagFn [.var 0 [], macArg 1, macArg 4]))

/-- **The bodies of the MAC games.** `tag(m)` tags and logs; `check(m, t)` returns the
verification on the real side and the conditional check from the flag of the cell `1` and the log
on the ideal side (`ideal`); `corrupt()` sets the flag and returns the key. -/
def macBody (ideal : Bool) : MacOp → Body S (ImpSig.empty S)
  | .tag => macTagBody Y Y.coinsTy
  | .check => if ideal then
        .ret [.app Y.ccheckFn [.cell 1, .cell 0, .var 0 [], macArg 2, macArg 3]] 0
      else .ret [.app Y.verifyFn [.var 0 [], macArg 2, macArg 3]] 0
  | .corrupt => .setCell 1 (.app Y.setFn []) (.ret [.app Y.corrFn [.var 0 []]] 0)

/-- The one-shot oracle set over the operations `ops`: a declaration per operation. -/
def macOSet (ideal : Bool) : List MacOp → OSet S (ImpSig.empty S) (slotIface S MacOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (macArgs Y o) (macBody Y ideal o)) (macOSet ideal os)

/-- **The one-shot MAC games**: the key `0`, the log in the cell `0`, initially `empty()`, the
flag in the cell `1`, initially `unset()`, and the oracle set over all operations. -/
def macOneShot (ideal : Bool) : Game S (slotIface S MacOp fun _ => 1) where
  init := [(0, Y.kTy)]
  cells := [(0, Y.logTy, .app Y.emptyFn []), (1, Y.flagTy, .app Y.unsetFn [])]
  oracles := macOSet Y ideal macOps
  sites := []

/-- The query of the keyed MAC games asked by an operation on argument values. -/
def macDec : MacOp × List (Val S) → MacQ M.Msg M.Tag
  | (.tag, vs) => .tag (Y.mOf (vs.getD 0 S.dfltVal))
  | (.check, vs) => .check (Y.mOf (vs.getD 0 S.dfltVal)) (Y.tOf (vs.getD 1 S.dfltVal))
  | (.corrupt, _) => .corrupt

/-- The answer of the keyed MAC games as a list of values. -/
def macEncA : MacA M.Key M.Tag → List (Val S)
  | .tag t => [Y.tagVal t]
  | .bool b => [S.boolVal b]
  | .key k => [Y.keyVal k]

/-- **The relabelled adversary** of the keyed MAC games: each call is asked as its query
`macDec` and each answer is read as its encoding. -/
def macRelabel (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool :=
  OracleAdv.mapQueryAnswer (macDec Y) (macEncA Y) B

/-- **The reduction to unforgeability**: the forger of the relabelled adversary. -/
def macLibRed [Inhabited M.Msg] [Inhabited M.Tag]
    (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) :
    M.Par → M.PK → OracleAdv M.CmvaQ M.CmvaA (M.Msg × M.Tag) :=
  macRed M strong (macRelabel Y B)

/-- The admitted queries: the arguments of an operation have the types of the operation. -/
def macQOk (e : MacOp × List (Val S)) : Prop :=
  ∀ p ∈ (macArgTy Y e.1).zipIdx, Ok (e.2.getD p.2 S.dfltVal) p.1

/-- The admitted answers: the results of an operation have the types of the operation. -/
def macAOk (e : MacOp × List (Val S)) (r : List (Val S)) : Prop :=
  List.Forall₂ Ok r (macResTy Y e.1)

/-- The replications of the one-shot MAC games are side packages. -/
theorem mac_reuse_sideB (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId) :
    ((macOneShot Y ideal).reuse q 0 nq).SideB = true := by
  obtain ⟨c, hc⟩ : ∃ c, Y.coinsTy = c := ⟨_, rfl⟩
  simp only [macOneShot, macOSet, macOps, macBody, hc]
  cases ideal <;> cases c <;> rfl

/-- The replications of the one-shot MAC games pass the side conditions. -/
theorem mac_reuse_sideOk (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId) :
    ((macOneShot Y ideal).reuse q 0 nq).sideOk nq = true := by
  obtain ⟨c, hc⟩ : ∃ c, Y.coinsTy = c := ⟨_, rfl⟩
  cases ideal <;> cases c <;>
    simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, macOneShot, macOSet, macOps, macBody, hc,
      macTagBody, macStore, macArgs, macArg, OSet.sideOk, OSet.sideDecls, Body.idxCur,
      Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur,
      Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The declarations of the replications. -/
theorem mac_sideDecl (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId) (o : MacOp) :
    ((macOneShot Y ideal).reuse q 0 nq).oracles.sideDecl? o =
      some (0, nq o, macArgs Y o, macBody Y ideal o) := by
  cases o <;> rfl

/-- The key of a key of the games. -/
def macKey (k : TKey S [(0, Y.kTy)]) : M.Par × M.KeyCoins := Y.kOf ⟨Y.kTy, k.1⟩

/-- The log and the flag of a state of the reusable reading. -/
def macSt (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) : M.Log × Bool :=
  (Y.logOf (σ.1 0), Y.flagOf (σ.1 1))

/-- The keys of the games are drawn from the setup of the MAC. -/
theorem tkeyDist_mac_map : (tkeyDist [(0, Y.kTy)]).map (macKey Y) = M.setup := by
  rw [← Y.dist_k]
  simp only [tkeyDist, PMF.map_bind]
  exact (congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _))).trans
    (PMF.bind_pure_comp _ _)

/-- The initial state of the reusable reading has the empty log and the flag cleared. -/
theorem macSt_init (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId) :
    macSt Y (((macOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((macOneShot Y ideal).reuse q 0 nq).initMem.tbl) = ([], false) := by
  simp [macSt, Pkg.initMem, Pkg.reuse, macOneShot, Exp.eval, Exp.evalList,
    Y.logOf_empty, Y.flagOf_unset]

/-- The tag distribution of a tagging call, bound to the answer and the new log and flag. -/
theorem mac_tag_core (kv m l : Val S) (f : Bool) (hm : Ok m Y.mTy)
    (hl : Ok l Y.logTy) (p : PMF (Val S))
    (hp : p = (PMF.uniformFintype M.MacCoins).map fun r =>
      Y.tagVal (M.mac (Y.kOf kv).1 (M.keyGen (Y.kOf kv).1 (Y.kOf kv).2) (Y.mOf m) r)) :
    p.bind (fun v => PMF.pure ([v], Y.logOf (S.interp Y.addFn [l, m, v]), f)) =
      (PMF.uniformFintype M.MacCoins).map fun x =>
        (macEncA Y (MacA.tag
          (M.mac (Y.kOf kv).1 (M.keyGen (Y.kOf kv).1 (Y.kOf kv).2) (Y.mOf m) x)),
          (Y.mOf m, M.mac (Y.kOf kv).1 (M.keyGen (Y.kOf kv).1 (Y.kOf kv).2) (Y.mOf m) x) ::
            Y.logOf l, f) := by
  subst hp
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  simp [macEncA, Y.logOf_add l m _ hl hm (Y.ok_tagVal _), Y.tOf_tagVal]

set_option linter.flexible false in
/-- **A call of the reusable reading is a call of the keyed MAC game.** With the key `k`, from a
state `σ` whose log and flag cells are admitted, the call `e` of an admitted query, with the state
read as its log and flag, is the call of the keyed game at the decoded key, the decoded state and
the decoded query, with the answer encoded. -/
theorem macSide_oracle (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId) (ρ : ParamVal)
    (dflt : List (Val S)) (k : TKey S [(0, Y.kTy)])
    (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy) (e : MacOp × List (Val S))
    (he : macQOk Y e) :
    ((((macOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e).map
        (Prod.map id (macSt Y)) =
      (macOracle M strong ideal (macKey Y k).1 (M.keyGen (macKey Y k).1 (macKey Y k).2)
        (macSt Y σ) (macDec Y e)).map fun x => (macEncA Y x.1, x.2) := by
  rw [Pkg.sideKeyed_oracle ρ dflt _ k σ e (mac_sideDecl Y ideal q nq e.1)]
  obtain ⟨o, vs⟩ := e
  cases o
  · have hm : Ok (vs.getD 0 S.dfltVal) Y.mTy := he (Y.mTy, 0) (by simp [macArgTy])
    obtain ⟨c, hc⟩ : ∃ c, Y.coinsTy = c := ⟨_, rfl⟩
    rcases vs with _ | ⟨v, vs⟩ <;> cases c <;>
      simp [macBody, macTagBody, macStore, macArg, macDec, macOracle, macArgs, hc, Exp.evalList,
        Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, macOneShot,
        TKey.toList, Mem.empty, PMF.pure_map, IdxEnv.get, retOf, IdxEnv.vals, AlgMac.macStep,
        Function.update_self, PMF.map_bind, PMF.map_comp, Function.comp_def, macSt, macKey]
    all_goals
      have hk : Ok (⟨Y.kTy, k.1⟩ : Val S) Y.kTy := Y.ok_val _ _
      simp only [List.getD_nil, List.getD_cons_zero] at hm
      have h := mac_tag_core Y ⟨Y.kTy, k.1⟩ _ (σ.1 0) (Y.flagOf (σ.1 1)) hm hl _
        (Y.dist_tag _ _ hk hm)
      simp only [macTagDist, hc, PMF.pure_bind, PMF.bind_map, Function.comp_def] at h
      exact h
  · have hm : Ok (vs.getD 0 S.dfltVal) Y.mTy := he (Y.mTy, 0) (by simp [macArgTy])
    have ht : Ok (vs.getD 1 S.dfltVal) Y.tTy := he (Y.tTy, 1) (by simp [macArgTy])
    have hk : Ok (⟨Y.kTy, k.1⟩ : Val S) Y.kTy := Y.ok_val _ _
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> cases ideal <;>
      simp [macBody, macArg, macDec, macOracle, macArgs, Exp.evalList,
        Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, macOneShot,
        TKey.toList, Mem.empty, PMF.pure_map, IdxEnv.get, retOf, macSt, macKey, macEncA]
    all_goals
      simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hm ht
      first
      | (rw [Y.interp_verify _ _ _ hk hm ht]; simp [macCheckAns])
      | rw [Y.interp_ccheck _ _ _ _ _ hf hl hk hm ht]
  · have hk : Ok (⟨Y.kTy, k.1⟩ : Val S) Y.kTy := Y.ok_val _ _
    simp [macBody, macDec, macOracle, macEncA, macArgs, Exp.evalList, Exp.eval, Mem.env,
      Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, macOneShot, TKey.toList,
      Mem.empty, PMF.pure_map, retOf, macSt, macKey, Y.flagOf_set, Function.update]
    rw [Y.interp_corr _ hk]

/-- A tag in the support of the tag distribution is admitted. -/
theorem mac_tag_ok (kv m v : Val S) (hk : Ok kv Y.kTy) (hm : Ok m Y.mTy)
    (hv : v ∈ (macTagDist Y.coinsTy Y.tagFn kv m).support) : Ok v Y.tTy := by
  rw [Y.dist_tag kv m hk hm, PMF.support_map] at hv
  obtain ⟨r, -, hr⟩ := hv
  rw [← hr]
  exact Y.ok_tagVal _

set_option linter.flexible false in
/-- The state of the reusable reading after a call has admitted cells and the answer is
admitted. -/
theorem macSide_ok (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId) (ρ : ParamVal)
    (dflt : List (Val S)) (k : TKey S [(0, Y.kTy)])
    (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy) (e : MacOp × List (Val S))
    (he : macQOk Y e) :
    ∀ z : List (Val S) × ((CellId → Val S) × (S.TblName → List (List (Val S)))),
      z ∈ PMF.support ((((macOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e) →
      macAOk Y e z.1 ∧ Ok (z.2.1 0) Y.logTy ∧ Ok (z.2.1 1) Y.flagTy := by
  intro z hz
  rw [Pkg.sideKeyed_oracle ρ dflt _ k σ e (mac_sideDecl Y ideal q nq e.1)] at hz
  obtain ⟨o, vs⟩ := e
  have hk : Ok (⟨Y.kTy, k.1⟩ : Val S) Y.kTy := Y.ok_val _ _
  cases o
  · have hm : Ok (vs.getD 0 S.dfltVal) Y.mTy := he (Y.mTy, 0) (by simp [macArgTy])
    obtain ⟨c, hc⟩ : ∃ c, Y.coinsTy = c := ⟨_, rfl⟩
    rcases vs with _ | ⟨v, vs⟩ <;> cases c <;>
      simp [macBody, macTagBody, macStore, macArg, macAOk, macResTy, macArgs, hc, Exp.evalList,
        Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, macOneShot,
        TKey.toList, Mem.empty, PMF.pure_map, IdxEnv.get, retOf, IdxEnv.vals] at hz ⊢
    all_goals
      simp only [List.getD_nil, List.getD_cons_zero] at hm
      first
      | (erw [PMF.support_pure, Set.mem_singleton_iff] at hz
         subst hz)
      | (erw [PMF.mem_support_map_iff] at hz
         obtain ⟨y, hy, rfl⟩ := hz
         erw [PMF.mem_support_bind_iff] at hy
         obtain ⟨a, ha, hy⟩ := hy
         erw [PMF.support_pure, Set.mem_singleton_iff] at hy
         subst hy)
      refine ⟨List.Forall₂.cons (mac_tag_ok Y _ _ _ hk hm ?_) .nil, ?_, ?_⟩
      · first
        | (simp [macTagDist, hc]; done)
        | (simp [macTagDist, hc]; exact ⟨a, (PMF.mem_support_iff _ _).1 ha, rfl⟩)
      · simp only [Function.update_self]
        refine Y.ok_add _ _ _ hl hm (mac_tag_ok Y _ _ _ hk hm ?_)
        first
        | (simp [macTagDist, hc]; done)
        | (simp [macTagDist, hc]; exact ⟨a, (PMF.mem_support_iff _ _).1 ha, rfl⟩)
      · simpa using hf
  · have hm : Ok (vs.getD 0 S.dfltVal) Y.mTy := he (Y.mTy, 0) (by simp [macArgTy])
    have ht : Ok (vs.getD 1 S.dfltVal) Y.tTy := he (Y.tTy, 1) (by simp [macArgTy])
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> cases ideal <;>
      simp [macBody, macArg, macArgs, Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem,
        Pkg.keyMem, keyBinds, Pkg.reuse, macOneShot, TKey.toList, Mem.empty, PMF.pure_map,
        IdxEnv.get, retOf] at hz
    all_goals
      simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hm ht
      erw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      first
      | exact ⟨List.Forall₂.cons (by rw [Y.interp_verify _ _ _ hk hm ht]; exact Y.ok_bool _)
          .nil, hl, hf⟩
      | exact ⟨List.Forall₂.cons
          (by rw [Y.interp_ccheck _ _ _ _ _ hf hl hk hm ht]; exact Y.ok_bool _) .nil, hl, hf⟩
  · simp [macBody, macArgs, Exp.evalList, Exp.eval, Mem.env, Mem.write, Pkg.sideMem,
      Pkg.keyMem, keyBinds, Pkg.reuse, macOneShot, TKey.toList, Mem.empty, PMF.pure_map,
      retOf] at hz
    erw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨List.Forall₂.cons (by rw [Y.interp_corr _ hk]; exact Y.ok_keyVal _) .nil,
      by simpa [Function.update] using hl, by simpa [Function.update] using Y.ok_set⟩

/-- **The reusable reading is the keyed MAC game, for a safe adversary.** -/
theorem accept_macSide_of_safeQ (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId)
    (ρ : ParamVal) (dflt : List (Val S))
    (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (macQOk Y) (macAOk Y) fun _ => True) :
    (((macOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).accept B =
      (macCmaGame M strong ideal).accept (macRelabel Y B) := by
  unfold KeyedGame.accept
  change ((tkeyDist [(0, Y.kTy)]).bind fun k => (OracleAdv.run
      ((((macOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k) B
      (((macOneShot Y ideal).reuse q 0 nq).initMem.cell,
        ((macOneShot Y ideal).reuse q 0 nq).initMem.tbl)).map Prod.fst) true =
    (M.setup.bind fun r => (OracleAdv.run (macOracle M strong ideal r.1 (M.keyGen r.1 r.2))
      (macRelabel Y B) ([], false)).map Prod.fst) true
  rw [← tkeyDist_mac_map Y, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, macRelabel, OracleAdv.run_mapQueryAnswer, ← macSt_init Y ideal q nq]
  have h := OracleAdv.run_map_state_budget_of_safeQ Prod.fst
    ((((macOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k)
    (fun s d => (macOracle M strong ideal (macKey Y k).1 (M.keyGen (macKey Y k).1 (macKey Y k).2)
      s (macDec Y d)).map fun x => (macEncA Y x.1, x.2))
    (macSt Y) (fun _ σ => Ok (σ.1 0) Y.logTy ∧ Ok (σ.1 1) Y.flagTy)
    (by
      intro _ σ e hinv _ he
      exact macSide_oracle Y ideal q nq ρ dflt k σ hinv.1 hinv.2 e he)
    (by
      intro _ σ e hinv _ he z hz
      exact macSide_ok Y ideal q nq ρ dflt k σ hinv.1 hinv.2 e he z hz)
    B q (((macOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((macOneShot Y ideal).reuse q 0 nq).initMem.tbl) hB hT
    (by simpa [Pkg.initMem, Pkg.reuse, macOneShot, Exp.eval, Exp.evalList] using
      And.intro Y.ok_empty Y.ok_unset)
  refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
  rw [PMF.map_comp]
  rfl

/-- **The replications are the keyed MAC games, for a safe adversary.** At a grade equal to the
replication parameters, the replication of a one-shot MAC game accepts every adversary within the
grade that asks admitted queries along admitted answers as the keyed MAC game accepts the
relabelled adversary. -/
theorem accept_mac_of_safeQ (ideal : Bool) {q : MacOp → ℕ} {nq : MacOp → ParamId}
    {ρ : ParamVal} (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (macQOk Y) (macAOk Y) fun _ => True) :
    (((macOneShot Y ideal).reuse q 0 nq).repl ρ dflt).accept B =
      (macCmaGame M strong ideal).accept (macRelabel Y B) := by
  rw [Pkg.accept_repl_sideKeyed ρ _ nq (mac_reuse_sideOk Y ideal q nq)
    (mac_reuse_sideB Y ideal q nq) hρ (fun o => by rw [mac_sideDecl]; rfl) dflt B hB,
    accept_macSide_of_safeQ Y ideal q nq ρ dflt B hB hT]

variable [Inhabited M.Msg] [Inhabited M.Tag]

/-- **The advantage of the MAC games of the library.** At a grade equal to the replication
parameters, the advantage of a safe adversary within the grade between the replications of the
one-shot MAC games is at most the unforgeability advantage of the reduction `macLibRed`. -/
theorem mac_adv (hc : strong = true → M.Correct) (nq : MacOp → ParamId) (q : MacOp → ℕ)
    (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (macQOk Y) (macAOk Y) fun _ => True) :
    KeyedGame.advantage (((macOneShot Y false).reuse q 0 nq).repl ρ dflt)
      (((macOneShot Y true).reuse q 0 nq).repl ρ dflt) B ≤
        macCmvaAdvantage M strong (macLibRed Y B) := by
  rw [KeyedGame.advantage, accept_mac_of_safeQ Y false hρ dflt B hB hT,
    accept_mac_of_safeQ Y true hρ dflt B hB hT]
  exact macCma_adv_le M strong hc (macRelabel Y B)

omit [Inhabited M.Msg] [Inhabited M.Tag] in
/-- **Without corruption calls.** When the replication parameter of `corrupt` is `0`, the
replication of a one-shot MAC game has no instance of `corrupt`: at the grade `0` of `corrupt` the
games are `suf_cma` (`strong = true`) and its existential variant. -/
theorem mac_inst?_corrupt (ideal : Bool) (q : MacOp → ℕ) (nq : MacOp → ParamId)
    (ρ : ParamVal) (hρ : ρ (nq .corrupt) = 0) (av : AvailMap) (j : ℕ) :
    ((macOneShot Y ideal).reuse q 0 nq).inst? ρ av .corrupt [j] = none := by
  simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, Pkg.reuse, OSet.reuse, macOneShot,
    macOSet, macOps, OSet.inst?, hρ]

omit [Inhabited M.Msg] [Inhabited M.Tag] in
/-- At the admission `True` every adversary is safe. -/
theorem mac_safeQ_every (Y : MacSyms S M strong)
    (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) :
    B.SafeQ (macQOk Y) (macAOk Y) fun _ => True :=
  OracleAdv.SafeQ.of_forall (fun _ _ _ => trivial) (fun _ => trivial) B

/-- **The MAC equivalence of the library**: the replications of `macOneShot false` and
`macOneShot true` with the distinct replication parameters `nq`, and the bound the unforgeability
advantage of the reduction `macLibRed`, at every grade. -/
noncomputable def macLib (Y : MacSyms S M strong) (hc : strong = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (macArgTy Y) (macResTy Y) (macOneShot Y false) (macOneShot Y true) 0 nq hnq dflt
    (fun q => mac_reuse_sideB Y false q nq) (fun o => by rw [mac_sideDecl]; rfl)
    (fun q => mac_reuse_sideB Y true q nq) (fun o => by rw [mac_sideDecl]; rfl)
    (fun _ B => macCmvaAdvantage M strong (macLibRed Y B)) (fun _ => monotone_const)
    (fun _ _ hρ B hB => mac_adv Y hc nq _ _ hρ dflt B hB (mac_safeQ_every Y B))

omit [Inhabited M.Msg] [Inhabited M.Tag] in
/-- Typed adversaries are safe at the admission of values by their types. -/
theorem mac_safeQ_of_typed (Y : MacSyms S M strong fun v t => v.1 = t)
    (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (macArgTy Y) (macResTy Y) B) :
    B.SafeQ (macQOk Y) (macAOk Y) fun _ => True := by
  refine OracleAdv.SafeQ.imp
    (Pq := fun d : MacOp × List (Val S) => d.2.map Sigma.fst = macArgTy Y d.1)
    (Pa := fun (d : MacOp × List (Val S)) (r : List (Val S)) => r.map Sigma.fst = macResTy Y d.1)
    ?_ ?_ hB
  · intro d hd p hp
    rw [← hd] at hp
    obtain ⟨t, i⟩ := p
    simp only [List.mem_zipIdx_iff_getElem?, List.getElem?_map] at hp
    simp only [List.getD_eq_getElem?_getD]
    cases h : d.2[i]? <;> simp_all
  · intro d r hr
    replace hr : List.Forall₂ (fun (v : Val S) (t : S.Ty) => v.1 = t) r (macResTy Y d.1) := hr
    generalize macResTy Y d.1 = tys at hr ⊢
    induction hr with
    | nil => rfl
    | cons h _ ih => simp [h, ih]

/-- **The MAC equivalence of the library against typed adversaries**: the equivalence `macLib`
with the bound `typedBound`, at the admission of values by their types. -/
noncomputable def macLibTyped (Y : MacSyms S M strong fun v t => v.1 = t)
    (hc : strong = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (macArgTy Y) (macResTy Y) (macOneShot Y false) (macOneShot Y true) 0 nq hnq dflt
    (fun q => mac_reuse_sideB Y false q nq) (fun o => by rw [mac_sideDecl]; rfl)
    (fun q => mac_reuse_sideB Y true q nq) (fun o => by rw [mac_sideDecl]; rfl)
    (typedBound (macArgTy Y) (macResTy Y) fun _ B => macCmvaAdvantage M strong (macLibRed Y B))
    (typedBound_mono _ _ fun _ => monotone_const)
    (fun _ _ hρ B hB => adv_le_typedBound _ B fun hT =>
      mac_adv Y hc nq _ _ hρ dflt B hB (mac_safeQ_of_typed Y B hT))

end CatCrypt.GameLang.Lib

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AKEMMU

/-!
# The n-user Outsider-CCA games of an authenticated KEM as an equivalence of the library

The equivalence of side packages `akemEquiv` is built by `CvEquiv.ofReuse` from the two one-shot
games `akemOneShot false` and `akemOneShot true`. The keys are two tables drawn at the first
activation: the ideal keys of the slots, the variable `7`, uniform over `Fin (N * N * Qe) → K`, and
the key pairs of the users, the variable `0`, drawn by `PMF.piFin` of the key generation. The
cell `0` holds the state of the n-user games, the counters of the users and the table of the
idealised encapsulations. An encapsulation draws coins of the type `coinTy`, whose image under the
encapsulation of a sender to a recipient is distributed as `AuthEncap` (`AkemSyms.dist_coin`). The
two games differ in the answer and the state after an encapsulation; the symbols of the signature
are given by `AkemSyms`.

The replication of each one-shot game, within the grade, accepts every adversary as the n-user game
`ocGame` with no slot ideal or every slot ideal against the relabelled adversary
(`accept_akemPkg`). The bound of the equivalence is the bound of `akemMU_adv_le` at the relabelled
adversary: the sum of the 2-user advantages of the reductions `akemRed` and `N² · P_AKEM`.

## Main results

* `ocEncStep`, `ocDecAns`, `ocOracle_enc` — the encapsulation of the n-user oracle as a map over
  `AuthEncap`, and the answer of a decapsulation.
* `AkemSyms` — the key tables, the state, the users, the keys, the encapsulations, the coins and
  the answers of the n-user games in a signature.
* `AkemOp`, `akemOneShot`, `akemPkg` — the operations, the one-shot games and the side packages
  as their replications.
* `akemDec`, `akemEncA`, `akemRelabel` — the relabelling of queries and answers.
* `accept_akemPkg` — the replication of a side accepts as the n-user game.
* `akemBound`, `akemEquiv_adv_le`, `akemEquiv` — the bound and the n-user Outsider-CCA games as an
  equivalence of side packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KEM.Games CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.KEM (AuthKem)
open scoped ENNReal

variable {PK SK K C : Type} [DecidableEq PK] [DecidableEq C]

/-! ## One query of a user -/

/-- **The encapsulation of the n-user oracle at its encapsulation `x`**: the answer and the state
after an encapsulation of `u` to `pkR` whose `AuthEncap` returned `x`. -/
def ocEncStep {N Qe : ℕ} (sel : Fin N → Fin N → Fin Qe → Bool) (κ : OcKey PK SK K N Qe)
    (s : OcState PK K C N) (u : Fin N) (pkR : PK) (x : K × C) :
    KemA PK K C × OcState PK K C N :=
  if h : s.1 u < Qe then
    match ocRcpt sel (fun w => (κ.1 w).1) u ⟨s.1 u, h⟩ pkR with
    | some v =>
      (.inl (some (κ.2 (ocKeyIdx u v ⟨s.1 u, h⟩), x.2)),
        (Function.update s.1 u (s.1 u + 1),
          s.2 ++ [(((κ.1 u).1, pkR, x.2), κ.2 (ocKeyIdx u v ⟨s.1 u, h⟩))]))
    | none => (.inl (some x), (Function.update s.1 u (s.1 u + 1), s.2))
  else (.inl none, s)

/-- The answer of a decapsulation of `c` at `u` under `pkS` in the n-user games with the key pairs
`ω` and the table `r`. -/
def ocDecAns (A : AuthKem PK SK K C) {N : ℕ} (ω : Fin N → PK × SK) (r : OcRec PK K C) (u : Fin N)
    (pkS : PK) (c : C) : Option K :=
  (ocFind r (pkS, (ω u).1, c)).orElse fun _ => A.authDecaps (ω u).2 pkS c

/-- An encapsulation of the n-user oracle is the map of `ocEncStep` over `AuthEncap`. -/
theorem ocOracle_enc (A : AuthKem PK SK K C) {N Qe : ℕ} (sel : Fin N → Fin N → Fin Qe → Bool)
    (κ : OcKey PK SK K N Qe) (s : OcState PK K C N) (u : Fin N) (pkR : PK) :
    ocOracle A sel κ s (u, .enc pkR) =
      (A.authEncaps (κ.1 u).2 pkR).map (ocEncStep sel κ s u pkR) := by
  by_cases h : s.1 u < Qe <;> simp only [ocOracle, h, ↓reduceDIte]
  · congr 1
    funext x
    unfold ocEncStep
    simp only [h, ↓reduceDIte]
    rfl
  · rw [show ocEncStep sel κ s u pkR = fun _ => (Sum.inl none, s) from
      funext fun _ => by simp [ocEncStep, h]]
    exact (PMF.map_const _ _).symm

/-! ## The n-user games in a signature -/

/-- **The keys, state, users, keys, encapsulations, coins and answers of the n-user games** of the
authenticated KEM `A` with `N` users and `Qe` slots each, in the signature `S`. Type codes of the
tables of key pairs, of the tables of ideal keys, of states, of users, of public keys, of
encapsulations, of answers and of coins; their decodings and the encoding of answers; the function
symbols `pk(kp, i)`, `enc(rk, kp, s, i, pkR, r)` and `st(rk, kp, s, i, pkR, r)` of each side,
`dec(kp, s, i, pkS, c)` and the initial state, with their interpretations. The coins `r` under
the encapsulation `encOf` are distributed as `AuthEncap`. -/
structure AkemSyms (S : CvSig) (A : AuthKem PK SK K C) (N Qe : ℕ) [Fintype K] [Nonempty K] where
  /-- The type of tables of key pairs. -/
  kpTy : S.Ty
  /-- The type of tables of ideal keys. -/
  rkTy : S.Ty
  /-- The type of states. -/
  stTy : S.Ty
  /-- The type of users. -/
  iTy : S.Ty
  /-- The type of public keys. -/
  pkTy : S.Ty
  /-- The type of encapsulations. -/
  cTy : S.Ty
  /-- The type of answers. -/
  aTy : S.Ty
  /-- The type of coins of an encapsulation. -/
  coinTy : S.Ty
  /-- The table of key pairs of a value. -/
  kpOf : Val S → Fin N → PK × SK
  /-- The table of ideal keys of a value. -/
  rkOf : Val S → Fin (N * N * Qe) → K
  /-- The state of a value. -/
  stOf : Val S → OcState PK K C N
  /-- The user of a value. -/
  keyOf : Val S → Fin N
  /-- The public key of a value. -/
  pkOf : Val S → PK
  /-- The encapsulation of a value. -/
  cOf : Val S → C
  /-- The key and encapsulation of the coins of a value, of a sender secret key to a recipient
  public key. -/
  encOf : Val S → SK → PK → K × C
  /-- The encoding of answers. -/
  aVal : KemA PK K C → Val S
  /-- Tables of key pairs are drawn by the key generation at every user. -/
  dist_kp : (S.dist kpTy).map (fun v => kpOf ⟨kpTy, v⟩) = PMF.piFin fun _ => A.keygen
  /-- Tables of ideal keys are drawn uniformly. -/
  dist_rk : (S.dist rkTy).map (fun v => rkOf ⟨rkTy, v⟩) =
    PMF.uniformFintype (Fin (N * N * Qe) → K)
  /-- The encapsulation of drawn coins is distributed as `AuthEncap`. -/
  dist_coin : ∀ sk pkR, (S.dist coinTy).map (fun v => encOf ⟨coinTy, v⟩ sk pkR) =
    A.authEncaps sk pkR
  /-- The public key of a user. -/
  pkFn : S.Fn
  /-- The answer of an encapsulation, on each side. -/
  encFn : Bool → S.Fn
  /-- The state after an encapsulation, on each side. -/
  stFn : Bool → S.Fn
  /-- The decapsulation of a user. -/
  decFn : S.Fn
  /-- The initial state. -/
  zeroFn : S.Fn
  /-- `pk(kp, i)` is the public key of the user of `i`. -/
  interp_pk : ∀ w i, S.interp pkFn [w, i] = aVal (.inr (.inr (kpOf w (keyOf i)).1))
  /-- `enc(rk, kp, s, i, pkR, r)` is the answer of an encapsulation of the user of `i` with the
  coins `r`. -/
  interp_enc : ∀ ideal r w n i p x, S.interp (encFn ideal) [r, w, n, i, p, x] =
    aVal (ocEncStep (fun _ _ _ => ideal) (kpOf w, rkOf r) (stOf n) (keyOf i) (pkOf p)
      (encOf x (kpOf w (keyOf i)).2 (pkOf p))).1
  /-- `st(rk, kp, s, i, pkR, r)` is the state after an encapsulation of the user of `i` with the
  coins `r`. -/
  interp_st : ∀ ideal r w n i p x, stOf (S.interp (stFn ideal) [r, w, n, i, p, x]) =
    (ocEncStep (fun _ _ _ => ideal) (kpOf w, rkOf r) (stOf n) (keyOf i) (pkOf p)
      (encOf x (kpOf w (keyOf i)).2 (pkOf p))).2
  /-- `dec(kp, s, i, pkS, c)` is the decapsulation of `c` by the user of `i` under `pkS`. -/
  interp_dec : ∀ w n i p c, S.interp decFn [w, n, i, p, c] =
    aVal (.inr (.inl (ocDecAns A (kpOf w) (stOf n).2 (keyOf i) (pkOf p) (cOf c))))
  /-- The initial state counts no encapsulation and has the empty table. -/
  stOf_zero : stOf (S.interp zeroFn []) = (fun _ => 0, [])

/-- The operations of the n-user games: the public key, an encapsulation and a decapsulation. -/
inductive AkemOp
  /-- `pk(i)`. -/
  | pk
  /-- `enc(i, pkR)`. -/
  | enc
  /-- `dec(i, pkS, c)`. -/
  | dec
  deriving DecidableEq

/-- All operations of the n-user games. -/
def akemOps : List AkemOp := [.pk, .enc, .dec]

variable {S : CvSig} {A : AuthKem PK SK K C} {N Qe : ℕ} [Fintype K] [Nonempty K]
  (Y : AkemSyms S A N Qe)

/-- The argument types of the operations. -/
def akemArgTy : AkemOp → List S.Ty
  | .pk => [Y.iTy]
  | .enc => [Y.iTy, Y.pkTy]
  | .dec => [Y.iTy, Y.pkTy, Y.cTy]

/-- The result types of the operations: one answer. -/
def akemResTy : AkemOp → List S.Ty := fun _ => [Y.aTy]

/-- The argument declarations of the operations: `1` for `pk`, `2` and `3` for `enc`, `4`, `8`
and `9` for `dec`, distinct from the keys `0`, `7` and the temporaries `5`, `6` of `enc`. -/
def akemArgs : AkemOp → List (Var × S.Ty)
  | .pk => [(1, Y.iTy)]
  | .enc => [(2, Y.iTy), (3, Y.pkTy)]
  | .dec => [(4, Y.iTy), (8, Y.pkTy), (9, Y.cTy)]

/-- The argument variable `a` read at the call index. -/
def akemArg (a : Var) : Exp S := .var a [.idx 0]

/-- The arguments of the symbols of an encapsulation: the two key tables, the state, the user, the
recipient key and the coins. -/
def akemEncArgs : List (Exp S) :=
  [.var 7 [], .var 0 [], .cell 0, akemArg 2, akemArg 3, akemArg 5]

/-- **The bodies of the n-user games**, with the ideal keys in the variable `7`, the key pairs in
the variable `0` and the state in the cell `0`. `pk(i)` returns `pk(kp, i)`; `enc(i, pkR)` draws
coins into `5`, computes the answer into `6`, moves the cell to `st(..)` and returns the answer;
`dec(i, pkS, c)` returns `dec(kp, s, i, pkS, c)`. The side `ideal` selects the symbols of
`enc`. -/
def akemBody (ideal : Bool) : AkemOp → Body S (ImpSig.empty S)
  | .pk => .ret [.app Y.pkFn [.var 0 [], akemArg 1]] 0
  | .enc => .sample 5 Y.coinTy (.assign 6 (.app (Y.encFn ideal) akemEncArgs)
      (.setCell 0 (.app (Y.stFn ideal) akemEncArgs) (.ret [akemArg 6] 0)))
  | .dec => .ret [.app Y.decFn [.var 0 [], .cell 0, akemArg 4, akemArg 8, akemArg 9]] 0

/-- The one-shot oracle set over the operations `ops`: a declaration per operation. -/
def akemOneOSet (ideal : Bool) :
    List AkemOp → OSet S (ImpSig.empty S) (slotIface S AkemOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (akemArgs Y o) (akemBody Y ideal o)) (akemOneOSet ideal os)

/-- The keys of the n-user games: the table `7` of the ideal keys, then the table `0` of the key
pairs. -/
abbrev akemInit : List (Var × S.Ty) := [(7, Y.rkTy), (0, Y.kpTy)]

/-- **The one-shot n-user games.** The key `akemInit`, the cell `0` of the state, initially the
initial state, and the one-shot oracle set over all operations. -/
def akemOneShot (ideal : Bool) : Game S (slotIface S AkemOp fun _ => 1) where
  init := akemInit Y
  cells := [(0, Y.stTy, .app Y.zeroFn [])]
  oracles := akemOneOSet Y ideal akemOps
  sites := []

/-- **The side packages of the n-user games**: the replications of the one-shot games. -/
def akemPkg (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) :
    Game S (slotIface S AkemOp q) :=
  (akemOneShot Y ideal).reuse q 0 nq

/-- The packages of the n-user games are side packages. -/
theorem akemPkg_sideB (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) :
    (akemPkg Y ideal nq q).SideB = true := by
  cases ideal <;> rfl

/-- The packages of the n-user games pass the side conditions. -/
theorem akemPkg_sideOk (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) :
    (akemPkg Y ideal nq q).sideOk nq = true := by
  cases ideal <;>
    simp [akemPkg, Pkg.sideOk, Pkg.reuse, OSet.reuse, akemOneShot, akemOneOSet, akemOps,
      akemBody, akemArgs, akemArg, akemEncArgs, OSet.sideOk, OSet.sideDecls, Body.idxCur,
      Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur,
      Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The declarations of the packages of the n-user games. -/
theorem akemPkg_sideDecl (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) (o : AkemOp) :
    (akemPkg Y ideal nq q).oracles.sideDecl? o =
      some (0, nq o, akemArgs Y o, akemBody Y ideal o) := by
  cases o <;> rfl

/-! ## Relabelling to the n-user games -/

/-- The query of the n-user games asked by an operation on argument values. -/
def akemDec : AkemOp × List (Val S) → Fin N × OcQ PK C
  | (.pk, vs) => (Y.keyOf (vs.getD 0 S.dfltVal), .pk)
  | (.enc, vs) => (Y.keyOf (vs.getD 0 S.dfltVal), .enc (Y.pkOf (vs.getD 1 S.dfltVal)))
  | (.dec, vs) => (Y.keyOf (vs.getD 0 S.dfltVal),
      .dec (Y.pkOf (vs.getD 1 S.dfltVal)) (Y.cOf (vs.getD 2 S.dfltVal)))

/-- The answer of the n-user games as a list of values. -/
def akemEncA (a : KemA PK K C) : List (Val S) := [Y.aVal a]

/-- **The relabelled adversary** of the n-user games: each call is asked as its query `akemDec`
and each answer is read as its encoding. -/
def akemRelabel (B : OracleAdv (AkemOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (Fin N × OcQ PK C) (KemA PK K C) Bool :=
  OracleAdv.mapQueryAnswer (akemDec Y) (akemEncA Y) B

/-- The keys of the n-user games of a key of the packages. -/
def akemKey (k : TKey S (akemInit Y)) : OcKey PK SK K N Qe :=
  (Y.kpOf ⟨Y.kpTy, k.2.1⟩, Y.rkOf ⟨Y.rkTy, k.1⟩)

/-- The state of the n-user games of a state of the side game: the decoding of its cell `0`. -/
def akemSt (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) : OcState PK K C N :=
  Y.stOf (σ.1 0)

/-- The keys of the packages are distributed as the keys of the n-user games. -/
theorem tkeyDist_akemInit_map :
    (tkeyDist (akemInit Y)).map (akemKey Y) = ocKeyDist A N Qe := by
  have hL : (tkeyDist (akemInit Y)).map (akemKey Y) = (S.dist Y.rkTy).bind fun a =>
      (S.dist Y.kpTy).bind fun b =>
        PMF.pure (Y.kpOf ⟨Y.kpTy, b⟩, Y.rkOf ⟨Y.rkTy, a⟩) := by
    simp only [tkeyDist, PMF.map_bind]
    exact congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans ((PMF.map_bind _ _ _).trans
      (congrArg _ (funext fun b => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)))))
  rw [hL, PMF.bind_comm, ocKeyDist, ← Y.dist_kp, ← Y.dist_rk]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  exact congrArg _ (funext fun b => PMF.bind_pure_comp _ _)

/-- The initial state of the side game is the initial state of the n-user games. -/
theorem akemSt_init (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) :
    akemSt Y ((akemPkg Y ideal nq q).initMem.cell, (akemPkg Y ideal nq q).initMem.tbl) =
      (fun _ => 0, []) := by
  simp [akemSt, akemPkg, Pkg.initMem, Pkg.reuse, akemOneShot, Exp.eval, Exp.evalList,
    Y.stOf_zero]

/-- **A call of the side game is a call of the n-user oracle.** With the key `k`, from the state
`σ`, the call `e` with the state read by `akemSt` is the call of the n-user oracle of the side at
the decoded key, state and query, with the answer encoded. -/
theorem akemSide_oracle (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) (ρ : ParamVal)
    (dflt : List (Val S)) (k : TKey S (akemInit Y))
    (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) (e : AkemOp × List (Val S)) :
    (((akemPkg Y ideal nq q).sideKeyed ρ dflt).oracle k σ e).map (Prod.map id (akemSt Y)) =
      (ocOracle A (fun _ _ _ => ideal) (akemKey Y k) (akemSt Y σ) (akemDec Y e)).map
        fun x => (akemEncA Y x.1, x.2) := by
  rw [Pkg.sideKeyed_oracle ρ dflt _ k σ e (akemPkg_sideDecl Y ideal nq q e.1)]
  obtain ⟨o, vs⟩ := e
  cases o
  · rcases vs with _ | ⟨v, vs⟩ <;>
      simp [akemBody, akemArg, akemDec, ocOracle, akemArgs, Exp.evalList, Exp.eval, Mem.env,
        Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, akemPkg, Pkg.reuse, akemOneShot,
        TKey.toList, Mem.empty, PMF.pure_map, IdxEnv.get, retOf, akemSt, akemKey, akemEncA,
        Y.interp_pk]
  · rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;>
      simp [akemBody, akemArg, akemEncArgs, akemDec, ocOracle_enc, akemArgs, Exp.evalList,
        Exp.eval, Mem.env, Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, akemPkg, Pkg.reuse,
        akemOneShot, TKey.toList, Mem.empty, IdxEnv.get, IdxEnv.vals, retOf, akemSt, akemKey,
        akemEncA, Y.interp_enc, Y.interp_st, Function.comp_def, ← Y.dist_coin,
        ← PMF.bind_pure_comp]
  · rcases vs with _ | ⟨v, _ | ⟨w, _ | ⟨x, vs⟩⟩⟩ <;>
      simp [akemBody, akemArg, akemDec, ocOracle, akemArgs, Exp.evalList, Exp.eval, Mem.env,
        Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, akemPkg, Pkg.reuse, akemOneShot,
        TKey.toList, Mem.empty, PMF.pure_map, IdxEnv.get, retOf, akemSt, akemKey, akemEncA,
        Y.interp_dec, ocDecAns]

/-- **The side game is the n-user game.** -/
theorem accept_akemSide (ideal : Bool) (nq : AkemOp → ParamId) (q : AkemOp → ℕ) (ρ : ParamVal)
    (dflt : List (Val S)) (B : OracleAdv (AkemOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    ((akemPkg Y ideal nq q).sideKeyed ρ dflt).accept B =
      (ocGame A N Qe fun _ _ _ => ideal).accept (akemRelabel Y B) := by
  unfold KeyedGame.accept
  change ((tkeyDist (akemInit Y)).bind fun k => (OracleAdv.run
      (((akemPkg Y ideal nq q).sideKeyed ρ dflt).oracle k) B
      ((akemPkg Y ideal nq q).initMem.cell, (akemPkg Y ideal nq q).initMem.tbl)).map
        Prod.fst) true =
    ((ocKeyDist A N Qe).bind fun κ => (OracleAdv.run (ocOracle A (fun _ _ _ => ideal) κ)
      (akemRelabel Y B) (fun _ => 0, [])).map Prod.fst) true
  rw [← tkeyDist_akemInit_map Y, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, akemRelabel, OracleAdv.run_mapQueryAnswer,
    ← akemSt_init Y ideal nq q]
  have h := OracleAdv.run_map_state_budget Prod.fst
    (((akemPkg Y ideal nq q).sideKeyed ρ dflt).oracle k)
    (fun s d => (ocOracle A (fun _ _ _ => ideal) (akemKey Y k) s (akemDec Y d)).map
      fun x : KemA PK K C × OcState PK K C N => (akemEncA Y x.1, x.2))
    (akemSt Y) (fun _ _ => True)
    (fun _ σ e _ _ => akemSide_oracle Y ideal nq q ρ dflt k σ e)
    (fun _ _ _ _ _ _ _ => trivial) B q
    ((akemPkg Y ideal nq q).initMem.cell, (akemPkg Y ideal nq q).initMem.tbl) hB trivial
  refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
  rw [PMF.map_comp]
  rfl

/-- **The replication of a side of the n-user games is the n-user game.** At a grade equal to the
replication parameters, the replication of the package of the side `ideal` accepts every
adversary within the grade as the n-user game with every slot ideal or none accepts the relabelled
adversary. -/
theorem accept_akemPkg (ideal : Bool) {nq : AkemOp → ParamId} {q : AkemOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (AkemOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((akemPkg Y ideal nq q).repl ρ dflt).accept B =
      (ocGame A N Qe fun _ _ _ => ideal).accept (akemRelabel Y B) := by
  rw [Pkg.accept_repl_sideKeyed ρ _ nq (akemPkg_sideOk Y ideal nq q) (akemPkg_sideB Y ideal nq q)
    hρ (fun o => by rw [akemPkg_sideDecl]; rfl) dflt B hB,
    accept_akemSide Y ideal nq q ρ dflt B hB]

/-! ## The n-user games as an equivalence of side packages -/

/-- The bound of the equivalence at an adversary of the packages: the bound of `akemMU_adv_le`
at the relabelled adversary, the sum of the 2-user advantages of the reductions `akemRed` and
`N² · P_AKEM`. -/
noncomputable def akemBound (B : OracleAdv (AkemOp × List (Val S)) (List (Val S)) Bool) :
    ℝ≥0∞ :=
  ∑ u : Fin N, ∑ v : Fin N, ∑ i : Fin Qe,
    KeyedGame.advantage (oc2Game A false) (oc2Game A true)
      (akemRed A N Qe u v i (akemRelabel Y B)) +
  (N * N : ℕ) * pkColl A

/-- **The advantage between the packages of the n-user games.** At a grade equal to the
replication parameters, the advantage of an adversary within the grade between the replications
of the two sides is at most `akemBound`. -/
theorem akemEquiv_adv_le (nq : AkemOp → ParamId) (q : AkemOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (AkemOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((akemPkg Y false nq q).repl ρ dflt) ((akemPkg Y true nq q).repl ρ dflt) B ≤
      akemBound Y B := by
  rw [KeyedGame.advantage, accept_akemPkg Y false hρ dflt B hB,
    accept_akemPkg Y true hρ dflt B hB]
  exact akemMU_adv_le A N Qe (akemRelabel Y B)

/-- **The n-user Outsider-CCA games of an authenticated KEM as an equivalence of side packages**,
from the one-shot games `akemOneShot false` and `akemOneShot true`, with the distinct replication
parameters `nq o` of the operations and the answer `dflt` past the grade; the bound is
`akemBound`. -/
noncomputable def akemEquiv (nq : AkemOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (akemArgTy Y) (akemResTy Y) (akemOneShot Y false) (akemOneShot Y true) 0 nq hnq
    dflt (fun q => akemPkg_sideB Y false nq q) (fun o => by cases o <;> rfl)
    (fun q => akemPkg_sideB Y true nq q) (fun o => by cases o <;> rfl)
    (fun _ B => akemBound Y B) (fun _ => monotone_const)
    (fun q ρ hρ B hB => akemEquiv_adv_le Y nq q ρ hρ dflt B hB)

end CatCrypt.GameLang.Lib

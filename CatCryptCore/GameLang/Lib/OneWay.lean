/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.TrapdoorPerm
public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.TypedAdv
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# CryptoVerif's `ow` as an equivalence of the library

CryptoVerif's equivalence `ow(f)` for a one-way trapdoor permutation `f`: `nK` key pairs, each
with `nF` uniform preimages `x[i, j]`; the oracles `Opk(i)`, `Oy(i, j) := f(pk i, x[i, j])`, the
opening `Ox(i, j)`, which returns `x[i, j]`, and the comparison `Oeq(i, j, x')`. The left side
answers `Oeq` by `x' = x[i, j]`; the right side answers `false` until `x[i, j]` has been opened.

The equivalence of side packages `owEquiv` is built by `CvEquiv.ofReuse` from the two one-shot
games `owOneShot false` and `owOneShot true`. In a one-shot game the key pairs and the preimages
are two keys of types whose carriers are the functions `Fin nK → PK × SK` and
`Fin nK × Fin nF → X`, and the opened preimages are the value of the cell `0`, a function
`Fin nK × Fin nF → Bool`. `Ox` marks its preimage in the cell and `Oeq` of the right side reads
it. Both sides keep the cell, so the two games differ only in the returned term of `Oeq`. The
symbols of the signature are given by `OwSyms`.

The replication of each one-shot game, within the grade, accepts every adversary as the game
`owGame` of `Lib/TrapdoorPerm.lean` against the relabelled adversary (`accept_owPkg`): the map
from the configurations of the package to the opened set read from the cell commutes with the calls. The
advantage between the replications is therefore bounded by `ow_adv_le`: the sum over the keys and
preimages of the one-wayness advantages of `owGuessRed` at the relabelled adversary.

## Main results

* `OwSyms` — a trapdoor permutation, its key pairs, preimage tables and opened sets in a
  signature, with the admission `Ok` of the arguments (by default every value).
* `OwOp`, `owOneShot`, `owPkg`, `owPkg_sideB` — the operations, the one-shot games and the side
  packages of `ow`.
* `owDec`, `owEncA` — the relabelling of queries and answers to those of `owGame`.
* `accept_owPkg` — the replication of a side accepts as `owGame` against the relabelled
  adversary.
* `owEquiv_adv_le`, `owEquiv` — the advantage bound by the reduction `owGuessRed`, and `ow` as an
  equivalence of side packages.
* `owQOk`, `owAOk`, `accept_owPkg_of_safeQ`, `owEquiv_adv_le_of_safeQ` — the admitted queries and
  answers, and the acceptance and the bound for adversaries asking admitted queries.
* `owEquivTyped` — `ow` against typed adversaries, at a signature whose symbols of `ow` are read
  at the values of their types (a signature of typed primitives), with the bound `owBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## `ow` in a signature -/

/-- **A trapdoor permutation `T` with `nK` key pairs and `nF` preimages each, in the signature
`S`.** Type codes of the tables of key pairs, of the tables of preimages, of the opened sets, of
public keys, of domain elements and of the two parts of an index; the decodings of tables,
opened sets, indices and domain elements from values, and the encodings of public keys and domain
elements; the function symbols `pkAt(ks, i)`, `f(pk, x)`, `at(xs, i, j)`, `eq(x', x)`,
`and(a, b)`, `open(o, i, j)`, `opened(o, i, j)` and the empty opened set, with their
interpretations. Tables of key pairs are drawn by key generation at every key, tables of preimages
uniformly.

The interpretations are asked at the arguments `Ok` admits at their types: by default every value
(`fun _ _ => True`), so that every argument value, of the expected type or not, is decoded; at a
signature of typed primitives (`PrimSig.toCvSig`), where a symbol is the default element of its
result type on ill-typed arguments, the values of the types (`fun v t => v.1 = t`), against typed
adversaries (`OracleAdv.Typed`). The drawn tables, the encodings of public keys, domain elements
and Booleans, the marked and the empty opened set are admitted at their types. -/
structure OwSyms (S : CvSig) (T : TrapdoorPerm) (nK nF : ℕ)
    (Ok : Val S → S.Ty → Prop := fun _ _ => True) where
  /-- The type of tables of key pairs. -/
  ksTy : S.Ty
  /-- The type of tables of preimages. -/
  tabTy : S.Ty
  /-- The type of opened sets. -/
  opTy : S.Ty
  /-- The type of public keys. -/
  pkTy : S.Ty
  /-- The type of domain elements. -/
  xTy : S.Ty
  /-- The type of key indices. -/
  iTy : S.Ty
  /-- The type of preimage indices. -/
  jTy : S.Ty
  /-- The table of key pairs of a value. -/
  ksOf : Val S → Fin nK → T.PK × T.SK
  /-- The table of preimages of a value. -/
  tabOf : Val S → OwIdx nK nF → T.X
  /-- The opened set of a value. -/
  opOf : Val S → OwIdx nK nF → Bool
  /-- The key index of a value. -/
  keyOf : Val S → Fin nK
  /-- The preimage index of a value. -/
  preOf : Val S → Fin nF
  /-- The domain element of a value. -/
  xOf : Val S → T.X
  /-- The encoding of public keys. -/
  pkVal : T.PK → Val S
  /-- The encoding of domain elements. -/
  xVal : T.X → Val S
  /-- Tables of key pairs are drawn by key generation at every key. -/
  dist_ks : (S.dist ksTy).map (fun v => ksOf ⟨ksTy, v⟩) = PMF.piFin fun _ => T.keygen
  /-- Tables of preimages are drawn uniformly. -/
  dist_tab :
    (S.dist tabTy).map (fun v => tabOf ⟨tabTy, v⟩) = PMF.uniformFintype (OwIdx nK nF → T.X)
  /-- The public key at a key index. -/
  pkAtFn : S.Fn
  /-- The permutation. -/
  fFn : S.Fn
  /-- The entry of a table of preimages. -/
  atFn : S.Fn
  /-- The equality of domain elements. -/
  eqFn : S.Fn
  /-- The conjunction. -/
  andFn : S.Fn
  /-- The opened set with an index marked. -/
  openFn : S.Fn
  /-- Whether an index is in an opened set. -/
  openedFn : S.Fn
  /-- The empty opened set. -/
  emptyFn : S.Fn
  /-- `pkAt(ks, i)` is the public key at the key index of `i`. -/
  interp_pkAt : ∀ v i, Ok v ksTy → Ok i iTy → S.interp pkAtFn [v, i] = pkVal (ksOf v (keyOf i)).1
  /-- `f(pk, x)` is the permutation of `x` under `pk`. -/
  interp_f : ∀ pk x, S.interp fFn [pkVal pk, xVal x] = xVal (T.f pk x)
  /-- `at(xs, i, j)` is the entry of `xs` at the index of `i` and `j`. -/
  interp_at : ∀ v i j, Ok v tabTy → Ok i iTy → Ok j jTy →
    S.interp atFn [v, i, j] = xVal (tabOf v (keyOf i, preOf j))
  /-- `eq(x', x)` compares the domain element of `x'` with `x`. -/
  interp_eq : ∀ v x, Ok v xTy → S.interp eqFn [v, xVal x] = S.boolVal (decide (xOf v = x))
  /-- `and(a, b)` is the conjunction. -/
  interp_and : ∀ a b, S.interp andFn [S.boolVal a, S.boolVal b] = S.boolVal (a && b)
  /-- `open(o, i, j)` marks the index of `i` and `j` in the opened set of `o`. -/
  interp_open : ∀ v i j, Ok v opTy → Ok i iTy → Ok j jTy →
    opOf (S.interp openFn [v, i, j]) = Function.update (opOf v) (keyOf i, preOf j) true
  /-- `opened(o, i, j)` is whether the index of `i` and `j` is in the opened set of `o`. -/
  interp_opened : ∀ v i j, Ok v opTy → Ok i iTy → Ok j jTy →
    S.interp openedFn [v, i, j] = S.boolVal (opOf v (keyOf i, preOf j))
  /-- The empty opened set marks no index. -/
  opOf_empty : opOf (S.interp emptyFn []) = fun _ => false
  /-- The drawn tables of key pairs are admitted. -/
  ok_ks : ∀ v : S.Car ksTy, Ok ⟨ksTy, v⟩ ksTy := by intros; trivial
  /-- The drawn tables of preimages are admitted. -/
  ok_tab : ∀ v : S.Car tabTy, Ok ⟨tabTy, v⟩ tabTy := by intros; trivial
  /-- The encodings of public keys are admitted. -/
  ok_pk : ∀ pk, Ok (pkVal pk) pkTy := by intros; trivial
  /-- The encodings of domain elements are admitted. -/
  ok_x : ∀ x, Ok (xVal x) xTy := by intros; trivial
  /-- The Booleans are admitted. -/
  ok_bool : ∀ b, Ok (S.boolVal b) S.boolTy := by intros; trivial
  /-- A marked opened set is admitted. -/
  ok_open : ∀ v i j, Ok v opTy → Ok i iTy → Ok j jTy → Ok (S.interp openFn [v, i, j]) opTy := by
    intros; trivial
  /-- The empty opened set is admitted. -/
  ok_empty : Ok (S.interp emptyFn []) opTy := by trivial

/-- The operations of `ow`: the public key, the image, the opening and the comparison. -/
inductive OwOp
  /-- `Opk(i)`. -/
  | pk
  /-- `Oy(i, j)`. -/
  | y
  /-- `Ox(i, j)`. -/
  | x
  /-- `Oeq(i, j, x')`. -/
  | eq
  deriving DecidableEq

/-- All operations of `ow`. -/
def owOps : List OwOp := [.pk, .y, .x, .eq]

/-- Every operation of `ow` is in `owOps`. -/
theorem mem_owOps (o : OwOp) : o ∈ owOps := by
  cases o <;> simp [owOps]

/-- The argument variables of the operations of `ow`, distinct across operations and from the
keys `0` (key pairs) and `1` (preimages). -/
def owVars : OwOp → List Var
  | .pk => [2]
  | .y => [3, 4]
  | .x => [5, 6]
  | .eq => [7, 8, 9]

/-- The argument variables of two distinct operations are disjoint. -/
theorem owVars_disjoint {o o' : OwOp} (h : o ≠ o') {b : Var} (hb : b ∈ owVars o) :
    b ∉ owVars o' := by
  cases o <;> cases o' <;> simp_all [owVars] <;> grind

section Admitted

variable {S : CvSig} {T : TrapdoorPerm} {nK nF : ℕ} {Ok : Val S → S.Ty → Prop}
  (Y : OwSyms S T nK nF Ok)

/-- The argument types of the operations of `ow`. -/
def owArgTy : OwOp → List S.Ty
  | .pk => [Y.iTy]
  | .y | .x => [Y.iTy, Y.jTy]
  | .eq => [Y.iTy, Y.jTy, Y.xTy]

/-- The result types of the operations of `ow`. -/
def owResTy : OwOp → List S.Ty
  | .pk => [Y.pkTy]
  | .y | .x => [Y.xTy]
  | .eq => [S.boolTy]

/-- The argument declarations of an operation of `ow`. -/
def owArgs (o : OwOp) : List (Var × S.Ty) := (owVars o).zip (owArgTy Y o)

/-- The argument variable `a` read at the call index. -/
def owArg (a : Var) : Exp S := .var a [.idx 0]

/-- The term `at(xs, i, j)` of the preimage at the arguments `i` and `j`. -/
def owAt (i j : Var) : Exp S := .app Y.atFn [.var 1 [], owArg i, owArg j]

/-- **The bodies of `ow`.** `Opk(i)` returns `pkAt(ks, i)`, `Oy(i, j)` returns
`f(pkAt(ks, i), at(xs, i, j))`, `Ox(i, j)` marks `(i, j)` in the cell `0` and returns
`at(xs, i, j)`, and `Oeq(i, j, x')` returns `eq(x', at(xs, i, j))` on the left side and
`and(opened(cell 0, i, j), eq(x', at(xs, i, j)))` on the right side (`ideal`). -/
def owBody (ideal : Bool) : OwOp → Body S (ImpSig.empty S)
  | .pk => .ret [.app Y.pkAtFn [.var 0 [], owArg 2]] 0
  | .y => .ret [.app Y.fFn [.app Y.pkAtFn [.var 0 [], owArg 3], owAt Y 3 4]] 0
  | .x => .setCell 0 (.app Y.openFn [.cell 0, owArg 5, owArg 6]) (.ret [owAt Y 5 6] 0)
  | .eq => if ideal then
      .ret [.app Y.andFn [.app Y.openedFn [.cell 0, owArg 7, owArg 8],
        .app Y.eqFn [owArg 9, owAt Y 7 8]]] 0
    else .ret [.app Y.eqFn [owArg 9, owAt Y 7 8]] 0

/-- The one-shot oracle set of `ow` over the operations `ops`: a declaration per operation. -/
def owOneOSet (ideal : Bool) :
    List OwOp → OSet S (ImpSig.empty S) (slotIface S OwOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (owArgs Y o) (owBody Y ideal o)) (owOneOSet ideal os)

/-- The keys of `ow`: the table of key pairs `0` and the table of preimages `1`. -/
abbrev owInit : List (Var × S.Ty) := [(0, Y.ksTy), (1, Y.tabTy)]

/-- **The one-shot games of `ow`.** The keys `owInit`, the cell `0` of the opened set, initially
empty, and the one-shot oracle set over all operations. -/
def owOneShot (ideal : Bool) : Game S (slotIface S OwOp fun _ => 1) where
  init := owInit Y
  cells := [(0, Y.opTy, .app Y.emptyFn [])]
  oracles := owOneOSet Y ideal owOps
  sites := []

/-- The oracle set of `ow` over the operations `ops`: the replication of the one-shot oracle
set, each declaration under the replication `0` bounded by the parameter `nq o`. -/
abbrev owOset (ideal : Bool) (nq : OwOp → ParamId) (q : OwOp → ℕ) (ops : List OwOp) :
    OSet S (ImpSig.empty S) (slotIface S OwOp q) :=
  (owOneOSet Y ideal ops).reuse q 0 nq

/-- **The side packages of `ow`**: the replications of the one-shot games. -/
def owPkg (ideal : Bool) (nq : OwOp → ParamId) (q : OwOp → ℕ) : Game S (slotIface S OwOp q) :=
  (owOneShot Y ideal).reuse q 0 nq

/-- The packages of `ow` are side packages. -/
theorem owPkg_sideB (ideal : Bool) (nq : OwOp → ParamId) (q : OwOp → ℕ) :
    (owPkg Y ideal nq q).SideB = true := by
  cases ideal <;> rfl

/-! ## Relabelling to `owGame` -/

/-- The query of `owGame` asked by an operation on argument values. -/
def owDec : OwOp × List (Val S) → OwQ T.X nK nF
  | (.pk, vs) => .pk (Y.keyOf (vs.getD 0 S.dfltVal))
  | (.y, vs) => .y (Y.keyOf (vs.getD 0 S.dfltVal), Y.preOf (vs.getD 1 S.dfltVal))
  | (.x, vs) => .opn (Y.keyOf (vs.getD 0 S.dfltVal), Y.preOf (vs.getD 1 S.dfltVal))
  | (.eq, vs) => .eq (Y.keyOf (vs.getD 0 S.dfltVal), Y.preOf (vs.getD 1 S.dfltVal))
      (Y.xOf (vs.getD 2 S.dfltVal))

/-- The answer of `owGame` as a list of values. -/
def owEncA : OwA T → List (Val S)
  | .inl pk => [Y.pkVal pk]
  | .inr (.inl x) => [Y.xVal x]
  | .inr (.inr b) => [S.boolVal b]

/-- The key material of `owGame` of a key of the package. -/
def owKey (k : TKey S (owInit Y)) : OwKey T nK nF :=
  (Y.ksOf ⟨Y.ksTy, k.1⟩, Y.tabOf ⟨Y.tabTy, k.2.1⟩)

/-- The keys of the packages of `ow` are distributed as the key material of `owGame`. -/
theorem tkeyDist_owInit_map :
    (tkeyDist (owInit Y)).map (owKey Y) = owKeyDist T nK nF := by
  rw [owKeyDist, ← Y.dist_ks, ← Y.dist_tab]
  simp only [tkeyDist, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun v => ?_)
  refine (PMF.map_comp _ _ _).trans ((PMF.map_bind _ _ _).trans ?_)
  refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_pure_comp _ _)
  exact (PMF.map_comp _ _ _).trans (PMF.pure_map _ _)

/-! ## A call of the replicated packages -/

section Step

variable (ideal : Bool) (nq : OwOp → ParamId) (q : OwOp → ℕ) (ρ : ParamVal)

/-- The instance of an operation of the oracle set of `ow` at a call index below its bound. -/
theorem owOset_inst? (ι : IdxEnv) (o : OwOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List OwOp, o ∈ ops →
      (owOset Y ideal nq q ops).inst? ρ ι o [v] =
        some (ι ++ [(0, v)], owArgs Y o, owBody Y ideal o)
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [owOset, owOneOSet, OSet.reuse, OSet.inst?, hv]
    · have h' : o ∈ os := by grind
      simp [owOset, owOneOSet, OSet.reuse, OSet.inst?, ho, owOset_inst? ι o v hv os h']

/-- The guard of an operation of the oracle set of `ow` at a call index below its bound is
empty. -/
theorem owOset_guard? (ι : IdxEnv) (o : OwOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List OwOp, o ∈ ops →
      (owOset Y ideal nq q ops).guard? ρ ι o [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [owOset, owOneOSet, OSet.reuse, OSet.guard?, hv]
    · have h' : o ∈ os := by grind
      simp [owOset, owOneOSet, OSet.reuse, OSet.guard?, ho, owOset_guard? ι o v hv os h']

/-- The opened set of a configuration of a package of `ow`: the decoding of its cell `0`. -/
def owOpened (c : CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q))) :
    OwIdx nK nF → Bool :=
  Y.opOf (c.st.1.mem.cell 0)

/-- **The invariant of the replicated package of `ow`** with the key `k` and the counts `cnt`:
the game has not aborted, the used instances of an operation are those below its count, the
initial oracle set is available, and the memory with the keys fixed holds the keys at the empty
index list and no argument of an operation at an index from its count on. -/
def OwInv (k : TKey S (owInit Y)) (cnt : OwOp → ℕ)
    (c : CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    (c.st.1.fixKey (owInit Y) k.toList).mem.arr 0 [] = some ⟨Y.ksTy, k.1⟩ ∧
    (c.st.1.fixKey (owInit Y) k.toList).mem.arr 1 [] = some ⟨Y.tabTy, k.2.1⟩ ∧
    ∀ o, ∀ a ∈ owVars o, ∀ n, cnt o ≤ n →
      (c.st.1.fixKey (owInit Y) k.toList).mem.arr a [n] = none

/-- The invariant holds at the initial configuration with the counts `0`, whose opened set is
empty. -/
theorem owInv_init (k : TKey S (owInit Y)) :
    OwInv Y ideal nq q ρ k (fun _ => 0) ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)).sys.init ∧
      owOpened Y ideal nq q ρ ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)).sys.init =
        fun _ => false := by
  refine ⟨⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, ?_, ?_, ?_⟩, ?_⟩
  · simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, keyBinds, Mem.write, owPkg, owOneShot,
      Pkg.reuse, TKey.toList]
  · simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, keyBinds, Mem.write, owPkg, owOneShot,
      Pkg.reuse, TKey.toList]
  · intro o a ha n _
    cases o <;> simp only [owVars, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;>
      simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, keyBinds, Mem.write,
        owPkg, owOneShot, Pkg.reuse, TKey.toList, Function.update]
  · simp [owOpened, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, owPkg, owOneShot, Pkg.reuse,
      Exp.eval, Exp.evalList, Y.opOf_empty]

/-- The argument variables of the declaration of an operation of `ow` are `owVars`. -/
theorem owArgs_fst (o : OwOp) : (owArgs Y o).map Prod.fst = owVars o := by
  cases o <;> rfl

/-- The queries whose arguments `Ok` admits at the argument types of their operation. -/
def owQOk : OwOp × List (Val S) → Prop
  | (.pk, vs) => Ok (vs.getD 0 S.dfltVal) Y.iTy
  | (.y, vs) => Ok (vs.getD 0 S.dfltVal) Y.iTy ∧ Ok (vs.getD 1 S.dfltVal) Y.jTy
  | (.x, vs) => Ok (vs.getD 0 S.dfltVal) Y.iTy ∧ Ok (vs.getD 1 S.dfltVal) Y.jTy
  | (.eq, vs) => Ok (vs.getD 0 S.dfltVal) Y.iTy ∧ Ok (vs.getD 1 S.dfltVal) Y.jTy ∧
      Ok (vs.getD 2 S.dfltVal) Y.xTy

/-- The answers that `Ok` admits at the result types of their operation. -/
def owAOk (d : OwOp × List (Val S)) (r : List (Val S)) : Prop :=
  List.Forall₂ Ok r (owResTy Y d.1)

/-- The encoded answers of `owGame` at a decoded query are admitted. -/
theorem owAOk_owEncA (κ : OwKey T nK nF) (op : OwIdx nK nF → Bool) (d : OwOp × List (Val S)) :
    owAOk Y d (owEncA Y (owAns T ideal κ op (owDec Y d))) := by
  rcases d with ⟨o, vs⟩
  cases o <;> simp [owAOk, owResTy, owEncA, owAns, owDec, Y.ok_pk, Y.ok_x, Y.ok_bool]

/-- **The run of a body of `ow` at an admitted query**, from a memory holding admitted keys `u₀`
and `u₁` of the key material `κ` at the empty index list, an admitted opened set in the cell `0`
and no argument of the operation at the call index `n`, with the arguments `vs` written there: it
returns the encoded answer of `owGame` at the decoded query, from the opened set of the cell `0`,
and moves the cell as `owGame` moves its state, to an admitted opened set, keeping the arrays. -/
theorem owBody_run_of_ok (κ : OwKey T nK nF) (M₀ : Mem S) (n : ℕ) (o : OwOp) (vs : List (Val S))
    (u₀ u₁ : Val S) (hk0 : M₀.arr 0 [] = some u₀) (hk1 : M₀.arr 1 [] = some u₁)
    (hks : Y.ksOf u₀ = κ.1) (htab : Y.tabOf u₁ = κ.2)
    (hfresh : ∀ a ∈ owVars o, M₀.arr a [n] = none) (hu₀ : Ok u₀ Y.ksTy) (hu₁ : Ok u₁ Y.tabTy)
    (hq : owQOk Y (o, vs)) (hc : Ok (M₀.cell 0) Y.opTy) :
    ∃ vals M', runL ρ ((owBody Y ideal o).lower ρ [(0, n)])
        (M₀.write [n] (((owArgs Y o).map Prod.fst).zip vs), []) =
          PMF.pure (((.ret vals, some 0), (M', [])), ()) ∧
      M'.arr = (M₀.write [n] (((owArgs Y o).map Prod.fst).zip vs)).arr ∧
      vals = owEncA Y (owAns T ideal κ (Y.opOf (M₀.cell 0)) (owDec Y (o, vs))) ∧
      Y.opOf (M'.cell 0) = owNext T (Y.opOf (M₀.cell 0)) (owDec Y (o, vs)) ∧
      Ok (M'.cell 0) Y.opTy := by
  rw [owArgs_fst]
  cases o
  · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, rfl, ?_, ?_, ?_⟩
    · have h2 := hfresh 2 (by simp [owVars])
      rcases vs with _ | ⟨v0, vs⟩ <;>
        simp only [owQOk, List.getD_nil, List.getD_cons_zero] at hq <;>
        simp [Exp.evalList, Exp.eval, owArg, Mem.env, Mem.write, Function.update_apply, hk0, hks,
          h2, Y.interp_pkAt, hu₀, hq, owEncA, owAns, owDec, IdxEnv.get, owVars]
    · simp [owNext, owDec]
    · simpa [Mem.write] using hc
  · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, rfl, ?_, ?_, ?_⟩
    · have h3 := hfresh 3 (by simp [owVars])
      have h4 := hfresh 4 (by simp [owVars])
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
        simp only [owQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hq <;>
        simp [Exp.evalList, Exp.eval, owArg, owAt, Mem.env, Mem.write, Function.update_apply,
          hk0, hk1, hks, htab, h3, h4, Y.interp_pkAt, Y.interp_at, Y.interp_f, hu₀, hu₁, hq,
          owEncA, owAns, owDec, IdxEnv.get, owVars]
    · simp [owNext, owDec]
    · simpa [Mem.write] using hc
  · refine ⟨_, _, (Body.runL_lower_setCell _ _ _ _ _ _).trans (Body.runL_lower_ret _ _ _ _ _),
      rfl, ?_, ?_, ?_⟩
    · have h5 := hfresh 5 (by simp [owVars])
      have h6 := hfresh 6 (by simp [owVars])
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
        simp only [owQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hq <;>
        simp [Exp.evalList, Exp.eval, owArg, owAt, Mem.env, Mem.write, Function.update_apply,
          hk1, htab, h5, h6, Y.interp_at, hu₁, hq, owEncA, owAns, owDec, IdxEnv.get, owVars]
    · have h5 := hfresh 5 (by simp [owVars])
      have h6 := hfresh 6 (by simp [owVars])
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
        simp only [owQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hq <;>
        simp [Exp.evalList, Exp.eval, owArg, Mem.env, Mem.write, Function.update_apply,
          h5, h6, Y.interp_open, hc, hq, owNext, owDec, IdxEnv.get, owVars]
    · have h5 := hfresh 5 (by simp [owVars])
      have h6 := hfresh 6 (by simp [owVars])
      rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
        simp only [owQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hq <;>
        simp [Exp.evalList, Exp.eval, owArg, Mem.env, Mem.write, Function.update_apply,
          h5, h6, Y.ok_open, hc, hq, IdxEnv.get, owVars]
  · have h7 := hfresh 7 (by simp [owVars])
    have h8 := hfresh 8 (by simp [owVars])
    have h9 := hfresh 9 (by simp [owVars])
    cases ideal
    · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, rfl, ?_, ?_, ?_⟩
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp only [owQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hq <;>
          simp [Exp.evalList, Exp.eval, owArg, owAt, Mem.env, Mem.write,
            Function.update_apply, hk1, htab, h7, h8, h9, Y.interp_at, Y.interp_eq, hu₁, hq,
            owEncA, owAns, owDec, IdxEnv.get, owVars]
      · simp [owNext, owDec]
      · simpa [Mem.write] using hc
    · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, rfl, ?_, ?_, ?_⟩
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp only [owQOk, List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at hq <;>
          simp [Exp.evalList, Exp.eval, owArg, owAt, Mem.env, Mem.write,
            Function.update_apply, hk1, htab, h7, h8, h9, Y.interp_at, Y.interp_eq,
            Y.interp_opened, Y.interp_and, hu₁, hc, hq, owEncA, owAns, owDec, IdxEnv.get,
            owVars]
      · simp [owNext, owDec]
      · simpa [Mem.write] using hc

/-- The oracle of the replication of a package of `ow`, on its states as pairs of counts and
configurations of the game. -/
noncomputable def owReplOracle (dflt : List (Val S)) (k : TKey S (owInit Y)) :
    (OwOp → ℕ) × CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)) → OwOp × List (Val S) →
      PMF (List (Val S) ×
        ((OwOp → ℕ) × CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)))) :=
  ((owPkg Y ideal nq q).repl ρ dflt).oracle k

/-- **One call of the replicated package of `ow` at an admitted query** within the grade, from
a configuration whose opened set is admitted: the point mass at the answer of `owGame` to the
decoded query, encoded, with the count of the operation incremented; the opened set moves as in
`owGame` to an admitted opened set, and the invariant is kept. -/
theorem owPkg_repl_oracle_of_ok {nq : OwOp → ParamId} {q : OwOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S)) (k : TKey S (owInit Y)) (cnt : OwOp → ℕ)
    (c : CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)))
    (hinv : OwInv Y ideal nq q ρ k cnt c) (hcok : Ok (c.st.1.mem.cell 0) Y.opTy)
    (e : OwOp × List (Val S)) (he : cnt e.1 < q e.1) (hq : owQOk Y e) :
    ∃ c' : CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)),
      owReplOracle Y ideal nq q ρ dflt k (cnt, c) e =
        PMF.pure (owEncA Y (owAns T ideal (owKey Y k) (owOpened Y ideal nq q ρ c) (owDec Y e)),
          (Function.update cnt e.1 (cnt e.1 + 1), c')) ∧
      owOpened Y ideal nq q ρ c' = owNext T (owOpened Y ideal nq q ρ c) (owDec Y e) ∧
      OwInv Y ideal nq q ρ k (Function.update cnt e.1 (cnt e.1 + 1)) c' ∧
      Ok (c'.st.1.mem.cell 0) Y.opTy := by
  obtain ⟨hst, hused, hav, hk0, hk1, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ (nq e.1) := lt_of_lt_of_le he (hρ e.1)
  let a : CvCall (slotIface S OwOp q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (owPkg Y ideal nq q).inst? ρ c.st.1.avail a.1 ((slotEnc S OwOp q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], owArgs Y e.1, owBody Y ideal e.1) := by
    simp [Pkg.inst?, Pkg.siteList, owPkg, owOneShot, Pkg.reuse, Pkg.oset?, hav, a, slotEnc,
      owOset_inst? Y ideal nq q ρ [] e.1 _ hv owOps (mem_owOps _)]
  have hb : ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)).blocked c a = false := by
    have hg : (owPkg Y ideal nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S OwOp q).idx a.1 a.2.1) ((slotEnc S OwOp q).arg a.1 a.2.2) = true := by
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, owPkg, owOneShot, Pkg.reuse, Pkg.oset?, hav, a,
        slotEnc, owOset_guard? Y ideal nq q ρ [] e.1 _ hv owOps (mem_owOps _), Mem.guardHolds]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : owReplOracle Y ideal nq q ρ dflt k (cnt, c) e =
      (((owPkg Y ideal nq q).keyedGame ρ (slotEnc S OwOp q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [owReplOracle, Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
      OProt.number, he, ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hcell : Y.opOf ((c.st.1.fixKey (owInit Y) k.toList).mem.cell 0) =
      owOpened Y ideal nq q ρ c := by
    unfold DenSt.fixKey owOpened
    by_cases h : c.st.1.started <;> simp [h]
  have hcok' : Ok ((c.st.1.fixKey (owInit Y) k.toList).mem.cell 0) Y.opTy := by
    unfold DenSt.fixKey
    by_cases h : c.st.1.started <;> simp [h, hcok]
  obtain ⟨vals, M', hrun, harr, hvals, hnext, hok⟩ := owBody_run_of_ok Y ideal ρ (owKey Y k)
    (c.st.1.fixKey (owInit Y) k.toList).mem (cnt e.1) e.1 e.2 _ _ hk0 hk1 rfl rfl
    (fun b hb => hfresh e.1 b hb _ le_rfl) (Y.ok_ks _) (Y.ok_tab _) hq hcok'
  rw [hcell] at hvals hnext
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  erw [hrun]
  refine ⟨_, Eq.trans (PMF.map_comp _ _ _) (Eq.trans (PMF.pure_map _ _)
    (congrArg PMF.pure (Prod.ext ?_ rfl))), ?_, ?_, ?_⟩
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode,
      CvRet.map, a, slotEnc]
    exact hvals
  · simpa only [owOpened, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after] using hnext
  · rw [owArgs_fst] at harr
    simp only [OwInv, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, List.map_nil, a, slotEnc]
    have hfix : ∀ st : DenSt S, st.started = true → st.fixKey (owInit Y) k.toList = st :=
      fun st h => by simp [DenSt.fixKey, h]
    have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
      by_cases ho : o = e.1
      · subst ho
        simp
      · simp [Function.update_of_ne ho]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, ?_, ?_,
      fun o b hb n hn => ?_⟩
    · by_cases ho : o = e.1
      · subst ho
        by_cases hj : j = ⟨cnt e.1, he⟩
        · subst hj
          simp
        · have hj' : j.val ≠ cnt e.1 := fun h => hj (Fin.ext h)
          simp only [Function.update_self, Function.update_of_ne hj, hused]
          grind
      · simp [Function.update_of_ne ho, hused]
    · simp only [DenSt.after, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
      exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr, Mem.write_arr_of_ne 0 [cnt e.1] [] (by simp), hk0]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr, Mem.write_arr_of_ne 1 [cnt e.1] [] (by simp), hk1]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr]
      by_cases hn' : n = cnt e.1
      · subst hn'
        have ho : o ≠ e.1 := by
          rintro rfl
          simp at hn
        rw [Mem.write_arr_eq_of_not_mem _ b _ _ (fun h => owVars_disjoint ho hb (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1))]
        exact hfresh o b hb _ (by simpa [Function.update_of_ne ho] using hn)
      · rw [Mem.write_arr_of_ne b [cnt e.1] [n] (by simpa using hn')]
        exact hfresh o b hb n ((hup o).trans hn)
  · simpa only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after] using hok

/-- The opened set of the initial configuration is admitted. -/
theorem owCell_ok_init :
    Ok (((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)).sys.init.st.1.mem.cell 0) Y.opTy := by
  simpa [CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, owPkg, owOneShot, Pkg.reuse, Exp.eval,
    Exp.evalList] using Y.ok_empty

end Step

/-! ## `ow` as an equivalence of side packages -/

/-- **The replication of a side of `ow` is `owGame`, for a safe adversary.** At a grade `q`
within the replication parameters, the replication of the package of `ow` accepts every adversary
within the grade that asks admitted queries along admitted answers as `owGame` accepts the
adversary with its queries decoded by `owDec` and its answers encoded by `owEncA`. -/
theorem accept_owPkg_of_safeQ (ideal : Bool) {nq : OwOp → ParamId} {q : OwOp → ℕ}
    {ρ : ParamVal} (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hB' : B.SafeQ (owQOk Y) (owAOk Y) fun _ => True) :
    ((owPkg Y ideal nq q).repl ρ dflt).accept B =
      (owGame T nK nF ideal).accept (OracleAdv.mapQueryAnswer (owDec Y) (owEncA Y) B) := by
  unfold KeyedGame.accept
  change ((tkeyDist (owInit Y)).bind fun k => (OracleAdv.run
      (owReplOracle Y ideal nq q ρ dflt k) B
      ((fun _ => 0), ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)).sys.init)).map
        Prod.fst) true =
    ((owKeyDist T nK nF).bind fun κ => (OracleAdv.run (owOracle T ideal κ)
      (OracleAdv.mapQueryAnswer (owDec Y) (owEncA Y) B) (fun _ => false)).map Prod.fst) true
  rw [← tkeyDist_owInit_map Y, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, OracleAdv.run_mapQueryAnswer,
    ← (owInv_init Y ideal nq q ρ k).2]
  have h := OracleAdv.run_map_state_budget_of_safeQ Prod.fst
    (owReplOracle Y ideal nq q ρ dflt k)
    (fun s d => (owOracle T ideal (owKey Y k) s (owDec Y d)).map fun x => (owEncA Y x.1, x.2))
    (fun p => owOpened Y ideal nq q ρ p.2)
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ OwInv Y ideal nq q ρ k p.1 p.2 ∧
      Ok (p.2.st.1.mem.cell 0) Y.opTy)
    ?hstep ?hpres B q ((fun _ => 0), ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)).sys.init)
    hB hB' ⟨by simp, (owInv_init Y ideal nq q ρ k).1, owCell_ok_init Y ideal nq q ρ⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv, hcok⟩ hpos hq
    obtain ⟨c', heq, hop, -⟩ := owPkg_repl_oracle_of_ok Y ideal hρ dflt k cnt c hinv hcok e
      (by have := hr e.1; simp only at this; omega) hq
    rw [heq, PMF.pure_map]
    simp [owOracle, hop, PMF.pure_map]
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv, hcok⟩ hpos hq z hz
    obtain ⟨c', heq, -, hinv', hcok'⟩ := owPkg_repl_oracle_of_ok Y ideal hρ dflt k cnt c hinv
      hcok e (by have := hr e.1; simp only at this; omega) hq
    rw [heq, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨owAOk_owEncA Y ideal _ _ e, fun o => ?_, hinv', hcok'⟩
    have := hr o
    by_cases ho : o = e.1
    · subst ho
      simp only [Function.update_self] at this ⊢
      omega
    · simp only [Function.update_of_ne ho] at this ⊢
      omega

/-- The bound of `ow` at an adversary of the package: the sum over the keys and preimages of the
one-wayness advantages of the reduction `owGuessRed` at the relabelled adversary. -/
noncomputable def owBound (B : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool) : ℝ≥0∞ :=
  ∑ i : Fin nK, ∑ j : Fin nF,
    T.OW_Advantage (owGuessRed T (i, j) (OracleAdv.mapQueryAnswer (owDec Y) (owEncA Y) B))

/-- **The `ow` equivalence of side packages, for a safe adversary.** At a grade `q` equal to the
replication parameters, the advantage of an adversary within the grade that asks admitted queries
along admitted answers between the replications of the left and right packages of `ow` is at most
the sum over the keys and preimages of the one-wayness advantages of `owGuessRed` at the
relabelled adversary. -/
theorem owEquiv_adv_le_of_safeQ (nq : OwOp → ParamId) (q : OwOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hB' : B.SafeQ (owQOk Y) (owAOk Y) fun _ => True) :
    KeyedGame.advantage ((owPkg Y false nq q).repl ρ dflt) ((owPkg Y true nq q).repl ρ dflt) B ≤
      owBound Y B := by
  have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage]
  rw [accept_owPkg_of_safeQ Y false hρ' dflt B hB hB',
    accept_owPkg_of_safeQ Y true hρ' dflt B hB hB']
  exact ow_adv_le T nK nF _

end Admitted

/-! ## `ow` at every argument -/

section Every

variable {S : CvSig} {T : TrapdoorPerm} {nK nF : ℕ} (Y : OwSyms S T nK nF)

/-- At the default admission every query is admitted. -/
theorem owQOk_every (e : OwOp × List (Val S)) : owQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o <;> simp [owQOk]

section Step

variable (ideal : Bool) (nq : OwOp → ParamId) (q : OwOp → ℕ) (ρ : ParamVal)

/-- **The run of a body of `ow`** from a memory holding the keys `u₀` and `u₁` of the key
material `κ` at the empty index list and no argument of the operation at the call index `n`, with
the arguments `vs` written there: it returns the encoded answer of `owGame` at the decoded query,
from the opened set of the cell `0`, and moves the cell as `owGame` moves its state, keeping the
arrays. -/
theorem owBody_run (κ : OwKey T nK nF) (M₀ : Mem S) (n : ℕ) (o : OwOp) (vs : List (Val S))
    (u₀ u₁ : Val S) (hk0 : M₀.arr 0 [] = some u₀) (hk1 : M₀.arr 1 [] = some u₁)
    (hks : Y.ksOf u₀ = κ.1) (htab : Y.tabOf u₁ = κ.2)
    (hfresh : ∀ a ∈ owVars o, M₀.arr a [n] = none) :
    ∃ vals M', runL ρ ((owBody Y ideal o).lower ρ [(0, n)])
        (M₀.write [n] (((owArgs Y o).map Prod.fst).zip vs), []) =
          PMF.pure (((.ret vals, some 0), (M', [])), ()) ∧
      M'.arr = (M₀.write [n] (((owArgs Y o).map Prod.fst).zip vs)).arr ∧
      vals = owEncA Y (owAns T ideal κ (Y.opOf (M₀.cell 0)) (owDec Y (o, vs))) ∧
      Y.opOf (M'.cell 0) = owNext T (Y.opOf (M₀.cell 0)) (owDec Y (o, vs)) := by
  obtain ⟨vals, M', h₁, h₂, h₃, h₄, -⟩ := owBody_run_of_ok Y ideal ρ κ M₀ n o vs u₀ u₁ hk0 hk1 hks
    htab hfresh trivial trivial (owQOk_every Y (o, vs)) trivial
  exact ⟨vals, M', h₁, h₂, h₃, h₄⟩

/-- **One call of the replicated package of `ow`** within the grade: the point mass at the
answer of `owGame` to the decoded query, encoded, with the count of the operation incremented;
the opened set moves as in `owGame`, and the invariant is kept. -/
theorem owPkg_repl_oracle {nq : OwOp → ParamId} {q : OwOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S)) (k : TKey S (owInit Y)) (cnt : OwOp → ℕ)
    (c : CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)))
    (hinv : OwInv Y ideal nq q ρ k cnt c) (e : OwOp × List (Val S)) (he : cnt e.1 < q e.1) :
    ∃ c' : CvConf ((owPkg Y ideal nq q).game ρ (slotEnc S OwOp q)),
      owReplOracle Y ideal nq q ρ dflt k (cnt, c) e =
        PMF.pure (owEncA Y (owAns T ideal (owKey Y k) (owOpened Y ideal nq q ρ c) (owDec Y e)),
          (Function.update cnt e.1 (cnt e.1 + 1), c')) ∧
      owOpened Y ideal nq q ρ c' = owNext T (owOpened Y ideal nq q ρ c) (owDec Y e) ∧
      OwInv Y ideal nq q ρ k (Function.update cnt e.1 (cnt e.1 + 1)) c' := by
  obtain ⟨c', h₁, h₂, h₃, -⟩ :=
    owPkg_repl_oracle_of_ok Y ideal hρ dflt k cnt c hinv trivial e he (owQOk_every Y e)
  exact ⟨c', h₁, h₂, h₃⟩

end Step

/-- **The replication of a side of `ow` is `owGame`.** At a grade `q` within the replication
parameters, the replication of the package of `ow` accepts every adversary within the grade as
`owGame` accepts the adversary with its queries decoded by `owDec` and its answers encoded by
`owEncA`. -/
theorem accept_owPkg (ideal : Bool) {nq : OwOp → ParamId} {q : OwOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((owPkg Y ideal nq q).repl ρ dflt).accept B =
      (owGame T nK nF ideal).accept (OracleAdv.mapQueryAnswer (owDec Y) (owEncA Y) B) :=
  accept_owPkg_of_safeQ Y ideal hρ dflt B hB
    (OracleAdv.SafeQ.of_forall (owQOk_every Y) (fun _ => trivial) B)

/-- **The `ow` equivalence of side packages.** At a grade `q` equal to the replication
parameters, the advantage of an adversary within the grade between the replications of the left
and right packages of `ow` is at most the sum over the keys and preimages of the one-wayness
advantages of `owGuessRed` at the relabelled adversary. -/
theorem owEquiv_adv_le (nq : OwOp → ParamId) (q : OwOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((owPkg Y false nq q).repl ρ dflt) ((owPkg Y true nq q).repl ρ dflt) B ≤
      owBound Y B :=
  owEquiv_adv_le_of_safeQ Y nq q ρ hρ dflt B hB
    (OracleAdv.SafeQ.of_forall (owQOk_every Y) (fun _ => trivial) B)

/-- **CryptoVerif's `ow(f)` as an equivalence of side packages**, from the one-shot games
`owOneShot false` and `owOneShot true`, with the distinct replication parameters `nq o` of the
operations and the answer `dflt` past the grade; the bound is `owBound`. -/
noncomputable def owEquiv (nq : OwOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (owArgTy Y) (owResTy Y) (owOneShot Y false) (owOneShot Y true) 0 nq hnq dflt
    (fun q => owPkg_sideB Y false nq q) (fun o => by cases o <;> rfl)
    (fun q => owPkg_sideB Y true nq q) (fun o => by cases o <;> rfl)
    (fun _ B => owBound Y B) (fun _ => monotone_const)
    (fun q ρ hρ B hB => owEquiv_adv_le Y nq q ρ hρ dflt B hB)

/-! ## Test T40: comparisons before and after an opening -/

section Test

/-- The adversary of test T40: it compares the guess `vx` with the preimage at `vi, vj`, opens
that preimage, compares again, and outputs whether the two comparisons differ. -/
def owTestAdv (vi vj vx : Val S) : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool :=
  .query (.eq, [vi, vj, vx]) fun r₁ => .query (.x, [vi, vj]) fun _ =>
    .query (.eq, [vi, vj, vx]) fun r₂ => .ret (r₁ != r₂)

/-- The adversary of test T40 makes at most two calls of each operation. -/
theorem owTestAdv_isSlotBound (vi vj vx : Val S) :
    (owTestAdv (S := S) vi vj vx).IsSlotBound Prod.fst fun _ => 2 := by
  intro s
  cases s <;> simp [owTestAdv, OracleAdv.IsQueryBoundBy]

/-- `accept_owPkg` at the adversary of test T40, on the right side. -/
example (nq : OwOp → ParamId) (ρ : ParamVal) (hρ : ∀ o, 2 ≤ ρ (nq o)) (dflt : List (Val S))
    (vi vj vx : Val S) :
    ((owPkg Y true nq fun _ => 2).repl ρ dflt).accept (owTestAdv vi vj vx) =
      (owGame T nK nF true).accept
        (OracleAdv.mapQueryAnswer (owDec Y) (owEncA Y) (owTestAdv vi vj vx)) :=
  accept_owPkg Y true hρ dflt _ (owTestAdv_isSlotBound vi vj vx)

/-- On the right side, the first comparison of test T40, before the opening, is answered
`false`. -/
example (κ : OwKey T nK nF) (vi vj vx : Val S) :
    owAns T true κ (fun _ => false) (owDec Y (.eq, [vi, vj, vx])) = .inr (.inr false) := by
  simp [owAns, owDec]

/-- On the right side, the second comparison of test T40, after the opening, is the comparison of
the guess with the preimage. -/
example (κ : OwKey T nK nF) (vi vj vx : Val S) :
    owAns T true κ (owNext T (fun _ => false) (owDec Y (.x, [vi, vj])))
        (owDec Y (.eq, [vi, vj, vx])) =
      .inr (.inr (decide (Y.xOf vx = κ.2 (Y.keyOf vi, Y.preOf vj)))) := by
  simp [owAns, owNext, owDec]

end Test

end Every

/-! ## `ow` against typed adversaries -/

section Typed

variable {S : CvSig} {T : TrapdoorPerm} {nK nF : ℕ} (Y : OwSyms S T nK nF (fun v t => v.1 = t))

/-- A query whose values have the argument types of its operation is admitted. -/
theorem owQOk_of_typed (e : OwOp × List (Val S)) (he : e.2.map Sigma.fst = owArgTy Y e.1) :
    owQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o <;> rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩ <;>
    simp_all [owQOk, owArgTy]

/-- Admitted answers have the result types of their operation. -/
theorem owAOk_typed (e : OwOp × List (Val S)) (r : List (Val S)) (hr : owAOk Y e r) :
    r.map Sigma.fst = owResTy Y e.1 := by
  unfold owAOk at hr
  generalize owResTy Y e.1 = ts at hr ⊢
  induction hr with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- **A typed adversary of `ow` asks admitted queries along admitted answers.** -/
theorem owSafeQ_of_typed (B : OracleAdv (OwOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (owArgTy Y) (owResTy Y) B) :
    B.SafeQ (owQOk Y) (owAOk Y) fun _ => True :=
  OracleAdv.SafeQ.imp (fun e he => owQOk_of_typed Y e he) (fun e r hr => owAOk_typed Y e r hr) hB

/-- **CryptoVerif's `ow(f)` as an equivalence of side packages against typed adversaries**, at
a signature whose symbols of `ow` are read at the values of their types (a signature of typed
primitives, `PrimSig.toCvSig`): the packages of `owEquiv`, and the bound `owBound` asked of the
typed adversaries (`typedBound`), `⊤` at the others. -/
noncomputable def owEquivTyped (nq : OwOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (owArgTy Y) (owResTy Y) (owOneShot Y false) (owOneShot Y true) 0 nq hnq dflt
    (fun q => owPkg_sideB Y false nq q) (fun o => by cases o <;> rfl)
    (fun q => owPkg_sideB Y true nq q) (fun o => by cases o <;> rfl)
    (typedBound (owArgTy Y) (owResTy Y) fun _ B => owBound Y B)
    (typedBound_mono _ _ fun _ => monotone_const)
    (fun q ρ hρ B hB => adv_le_typedBound q B fun hT =>
      owEquiv_adv_le_of_safeQ Y nq q ρ hρ dflt B hB (owSafeQ_of_typed Y B hT))

end Typed

end CatCrypt.GameLang.Lib

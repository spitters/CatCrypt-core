/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Squirrel.CryptoRule.SideMap
public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.GameLang.RandomFunction
public import CatCryptCore.Crypto.Constructions.NMACPRF
public import CatCryptCore.Crypto.KeyedGames.PRF

/-!
# The PRF equivalence and its simulator

The equivalence `hash[i](x) := h₀(x, k[i])` over the raw interface of one oracle of one argument
at the offsets of the name symbol `k`, with sides that are packages of the game language over the
signature `sqSigX N F (prfExt k enc)`. On the left the replicated slot package `prfSpec`: it
draws the names of `k` and the slot `i` returns `h₀(x, k[i])`. On the right the replicated
package of the lazily sampled random function `rfPkg`, whose table is a message, behind the
relabelling `prfRel` that writes the offset of a raw query as its first argument. Against an
adversary whose queries are calls (`wfSlot`) and that asks at most `q` queries, the advantage
between the sides is the PRF advantage of a keyed function `G` with
`h₀(m, k[κ i]) = enc (G κ (i, m))` against the reduction `prfRawAdv` (`prfEquiv_adv`).

The simulator of a protocol for this equivalence replaces every hash `h(t, k[i])` of its terms by
the call of `hash` at the offset `i` with argument `t`; `STm.prfSim` is that simulator over the
interface `prfIface` of the queries `(i, m)` of the PRF game.

## Main results

* `HQuery`, `STm.keyIdx` — the queries `(i, m)` of the hash under the names of `k`, and the
  index `i` of a term that is the name `k[i]`.
* `prfKeyedGame`, `rfKeyedGame` — the PRF games of `CatCryptCore.Crypto.PRPPRFSwitching` as
  keyed oracle games (`advantage_prfKeyedGame`).
* `prfIface` — one oracle `hash` of one argument at the offsets `N.Idx k`, with the queries of
  the PRF game.
* `prfExt`, `prfRfSyms` — the PRF signature and the random function in it.
* `prfSpec`, `prfEquiv` — the real side and the PRF equivalence; `accept_prfL`, `accept_prfR`
  — its sides as the PRF games; `prfRawAdv`, `prfEquiv_adv` — the reduction and the advantage.
* `STm.prfSim`, `SqProto.prfSim` — the simulator term of a protocol term and the simulator of a
  protocol over `prfIface`; `DTm.sim_call_prfIface` — the program of a call of `hash`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.PRPPRF
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- Queries of the hash under the names of symbol `k`: an index and a message. -/
abbrev HQuery (F : FunSig N) (k : N.Sym) := N.Idx k × SqMsg F

namespace STm

variable {V : Type}

/-- The index `i` when the term is the name `k[i]`. -/
def keyIdx (k : N.Sym) : STm N F V → Option (N.Idx k)
  | name s i => if h : s = k then some (h ▸ i) else none
  | _ => none

/-- A term whose key index is `i` is the name `k[i]`. -/
theorem eq_name_of_keyIdx {k : N.Sym} {t : STm N F V} {i : N.Idx k}
    (h : t.keyIdx k = some i) : t = name k i := by
  cases t <;> simp only [keyIdx, reduceCtorEq] at h
  rename_i s j
  by_cases hs : s = k
  · subst hs
    simp only [dite_true, Option.some.injEq] at h
    rw [h]
  · simp [hs] at h

end STm

/-! ## The PRF equivalence -/

/-- The query interface of `prf`: one oracle `hash` of one argument, at the offsets `N.Idx k`;
its query is the pair of the offset and the argument, and its answer stands for `enc` of it.
It is reducible: `(prfIface k enc).Q` unfolds to `HQuery F k` and `(prfIface k enc).A` to `R`. -/
abbrev prfIface {R : Type} (k : N.Sym) (enc : R → SqMsg F) : GameIface N F where
  Orc := Unit
  arity _ := 1
  Ix _ := N.Idx k
  Q := HQuery F k
  A := R
  query _ i args := (i, args 0)
  read := enc

section RawPRF

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic

/-! ### The PRF signature -/

/-- The extra type codes of the PRF signature: offsets and answers. -/
inductive PrfTy where
  /-- Offsets. -/
  | off
  /-- Answers. -/
  | ans
  deriving DecidableEq

/-- The carriers of the extra type codes: the offsets of the symbol `k` with a default, and the
answers. -/
def PrfTy.Car (k : N.Sym) (R : Type) : PrfTy → Type
  | .off => Option (N.Idx k)
  | .ans => R

/-- The carriers of the extra type codes are finite. -/
instance PrfTy.fintypeCar (k : N.Sym) (R : Type) [Fintype R] : ∀ t, Fintype (PrfTy.Car k R t)
  | .off => inferInstanceAs (Fintype (Option (N.Idx k)))
  | .ans => inferInstanceAs (Fintype R)

/-- The carriers of the extra type codes are nonempty. -/
instance PrfTy.nonemptyCar (k : N.Sym) (R : Type) [Nonempty R] :
    ∀ t, Nonempty (PrfTy.Car k R t)
  | .off => inferInstanceAs (Nonempty (Option (N.Idx k)))
  | .ans => inferInstanceAs (Nonempty R)

/-- The extra function symbols of the PRF signature: `mem(t, i, x)`, `lookup(t, i, x)`,
`cons(i, x, r, t)`, `enc(r)` and the empty table. -/
inductive PrfFn where
  /-- Whether an entry is in a table. -/
  | mem
  /-- The recorded answer of an entry. -/
  | lookup
  /-- The table extended by an entry. -/
  | cons
  /-- The encoding of an answer. -/
  | enc
  /-- The empty table. -/
  | empty

/-- The message of a natural number `n`: `n` nested pairs ending in the empty message. -/
def natMsg : ℕ → SqMsg F
  | 0 => .empty
  | n + 1 => .pair .empty (natMsg n)

/-- The natural number of a message: the depth of its nested second components. -/
def msgNat : SqMsg F → ℕ
  | .pair _ b => msgNat b + 1
  | _ => 0

/-- The natural number of the message of `n` is `n`. -/
theorem msgNat_natMsg : ∀ n, msgNat (natMsg (F := F) n) = n
  | 0 => rfl
  | n + 1 => by simp [natMsg, msgNat, msgNat_natMsg n]

/-- The message of an element of a finite type: the message of its index. -/
noncomputable def finMsg {α : Type} [Fintype α] (a : α) : SqMsg F :=
  natMsg (Fintype.equivFin α a)

/-- The element of a finite type of a message: the element of its index, `d` beyond. -/
noncomputable def msgFin {α : Type} [Fintype α] (d : α) (m : SqMsg F) : α :=
  if h : msgNat m < Fintype.card α then (Fintype.equivFin α).symm ⟨msgNat m, h⟩ else d

/-- Decoding the message of an element gives the element. -/
theorem msgFin_finMsg {α : Type} [Fintype α] (d a : α) : msgFin d (finMsg (F := F) a) = a := by
  simp [msgFin, finMsg, msgNat_natMsg]

variable (F) in
/-- The values of the PRF signature of the symbol `k` and the answers `R`. -/
abbrev PrfV (k : N.Sym) (R : Type) : Type := (t : SqTy N PrfTy) × t.Car F (PrfTy.Car k R)

/-- The offset of a value: the offset of a value of the offset code, `none` otherwise. -/
def offOfV {k : N.Sym} {R : Type} : PrfV F k R → Option (N.Idx k)
  | ⟨.ext .off, o⟩ => o
  | _ => none

/-- The answer of a value: the answer of a value of the answer code, the decoding of a
message. -/
noncomputable def rOfV {k : N.Sym} {R : Type} [Fintype R] [Nonempty R] : PrfV F k R → R
  | ⟨.ext .ans, r⟩ => r
  | ⟨.msg, m⟩ => msgFin (Classical.arbitrary R) m
  | _ => Classical.arbitrary R

/-- The table of a message, newest entry first: each entry a pair of the message of its offset
and the pair of its argument and the message of its answer. -/
noncomputable def msgTab (k : N.Sym) (R : Type) [Fintype R] [Nonempty R] :
    SqMsg F → List ((Option (N.Idx k) × SqMsg F) × R)
  | .pair (.pair a (.pair x b)) t =>
    ((msgFin none a, x), msgFin (Classical.arbitrary R) b) :: msgTab k R t
  | _ => []

/-- The value of a Boolean message is the value of `true` exactly at `true`. -/
theorem msgVal_bool_eq_true {X : SqExt N F} (b : Bool) :
    msgVal (X := X) (Msg.bool b) = msgVal (Msg.bool true) ↔ b = true := by
  cases b
  · exact ⟨fun h => Bool.noConfusion (Msg.bool.inj (eq_of_heq (Sigma.mk.inj h).2)),
      Bool.noConfusion⟩
  · simp

/-- The recorded answer of an entry of a table, with the equality of entries decided per
component. -/
def tabLookup [DecidableEq (SqMsg F)] {k : N.Sym} {R : Type}
    (l : List ((Option (N.Idx k) × SqMsg F) × R)) (key : Option (N.Idx k) × SqMsg F) : Option R :=
  @List.lookup _ _ (@instBEqProd _ _ (@instBEqOfDecidableEq _
    (inferInstanceAs (DecidableEq (Option (N.Idx k))))) instBEqOfDecidableEq) key l

/-- **The extension of the PRF signature**: the codes of offsets and answers, and the symbols of
the random function with its table encoded as a message. -/
noncomputable def prfExt [DecidableEq (SqMsg F)] (k : N.Sym) {R : Type} [Fintype R] [Nonempty R]
    (enc : R → SqMsg F) : SqExt N F where
  Ty := PrfTy
  Car := PrfTy.Car k R
  Fn := PrfFn
  dom
    | .mem | .lookup => [.msg, .ext .off, .msg]
    | .cons => [.ext .off, .msg, .ext .ans, .msg]
    | .enc => [.ext .ans]
    | .empty => []
  interp
    | .mem, [t, i, x] => .bool (tabLookup (msgTab k R (asMsg t)) (offOfV i, asMsg x)).isSome
    | .lookup, [t, i, x] =>
      (tabLookup (msgTab k R (asMsg t)) (offOfV i, asMsg x)).elim .empty finMsg
    | .cons, [i, x, r, t] =>
      .pair (.pair (finMsg (offOfV i)) (.pair (asMsg x) (finMsg (rOfV r)))) (asMsg t)
    | .enc, [r] => enc (rOfV r)
    | _, _ => .empty

/-- **The random function in the PRF signature**: offsets of `k` (with a default), message
arguments and answers `R`, the table a message. -/
noncomputable def prfRfSyms [DecidableEq (SqMsg F)] (k : N.Sym) {R : Type} [Fintype R]
    [Nonempty R] (enc : R → SqMsg F) :
    RfSyms (sqSigX N F (prfExt k enc)) (Option (N.Idx k)) (SqMsg F) R where
  offTy := .ext PrfTy.off
  dTy := .msg
  rTy := .ext PrfTy.ans
  tabTy := .msg
  offOf := offOfV
  dOf := asMsg
  rOf := rOfV
  tabOf v := msgTab k R (asMsg v)
  encVal r := msgVal (enc r)
  dist_r := PMF.map_id _
  memFn := .ext PrfFn.mem
  lookupFn := .ext PrfFn.lookup
  consFn := .ext PrfFn.cons
  encFn := .ext PrfFn.enc
  emptyFn := .ext PrfFn.empty
  interp_mem t i x :=
    msgVal_bool_eq_true (tabLookup (msgTab k R (asMsg t)) (offOfV i, asMsg x)).isSome
  interp_lookup t i x r h := by
    change rOfV (msgVal (X := prfExt k enc) (Option.elim
      (tabLookup (msgTab k R (asMsg t)) (offOfV i, asMsg x)) Msg.empty finMsg)) = r
    rw [show tabLookup (msgTab k R (asMsg t)) (offOfV i, asMsg x) = some r from h]
    exact msgFin_finMsg _ _
  interp_cons i x r t := by
    change msgTab k R (Msg.pair (Msg.pair (finMsg (offOfV i))
      (Msg.pair (asMsg x) (finMsg (rOfV r)))) (asMsg t)) = _
    simp only [msgTab, msgFin_finMsg]
  interp_enc r := rfl
  tabOf_empty := rfl

/-! ### The real side -/

/-- The names of the symbol `k`, in the order of `Fintype.equivFin`. -/
noncomputable def prfNames (k : N.Sym) : List ((s : N.Sym) × N.Idx s) :=
  List.ofFn fun j : Fin (Fintype.card (N.Idx k)) => ⟨k, (Fintype.equivFin (N.Idx k)).symm j⟩

/-- The names of `k` are distinct. -/
theorem prfNames_nodup (k : N.Sym) : (prfNames k).Nodup := by
  refine List.nodup_ofFn.2 fun a b h => ?_
  simpa using h

/-- A name is a name of `k` exactly when its symbol is `k`. -/
@[simp] theorem mem_prfNames (k : N.Sym) (s : N.Sym) (i : N.Idx s) :
    (⟨s, i⟩ : (s : N.Sym) × N.Idx s) ∈ prfNames k ↔ s = k := by
  simp only [prfNames, List.mem_ofFn]
  constructor
  · rintro ⟨j, hj⟩
    exact (congrArg Sigma.fst hj).symm
  · rintro rfl
    exact ⟨Fintype.equivFin _ i, by simp⟩

/-- The number of names of `k`. -/
@[simp] theorem prfNames_length (k : N.Sym) : (prfNames k).length = Fintype.card (N.Idx k) := by
  simp [prfNames]

/-- The name at the position of the offset `i` is `k[i]`. -/
theorem prfNames_get (k : N.Sym) (i : N.Idx k) :
    (prfNames k).get ⟨Fintype.equivFin _ i, by simp⟩ = ⟨k, i⟩ := by
  simp [prfNames]

/-- The template of the hash `h₀(x, k[i])` at the offset `i`. -/
def prfTmpl (k : N.Sym) (h₀ : F.Hs) (i : N.Idx k) : STm N F (Fin 1) :=
  .hash h₀ (.var 0) (.name k i)

/-- **The slot specification of the real PRF side**: the names of `k` drawn at the first call,
one oracle of one argument at the offsets of `k` with at most `q` calls per offset, no cell and
the condition `true`; the slot `i` returns `h₀(x, k[i])`. -/
noncomputable def prfSpec (X : SqExt N F) (k : N.Sym) (h₀ : F.Hs) (q : ℕ) :
    SlotSpec X Unit (fun _ => 1) (fun _ => N.Idx k) where
  names := prfNames k
  names_nodup := prfNames_nodup k
  ops := List.ofFn fun j => ⟨(), (Fintype.equivFin (N.Idx k)).symm j⟩
  mem_ops op := List.mem_ofFn.2 ⟨Fintype.equivFin _ op.2, by simp⟩
  q _ := q
  cells := []
  cond _ _ := .app (SqFn.bool true) []
  writes _ _ := []
  ret _ i := .app (SqFn.hash h₀) [.var (prfNames k).length [.idx 0],
    .app (SqFn.nameMsg k) [.var (Fintype.equivFin _ i) []]]
  tmpl _ i := prfTmpl k h₀ i
  argOk _ _ _ := True
  ret_eval := by
    intro o i ν args M n _ hn ha
    have h1 := ha 0
    have h2 := hn ⟨Fintype.equivFin _ i, by simp⟩
    rw [prfNames_get] at h2
    simp only [Fin.val_zero, Nat.add_zero] at h1
    simp only [Exp.eval, Exp.evalList, sqSig_interp, Mem.env, IdxEnv.get, List.map_cons,
      List.map_nil, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
      CvSig.valIdx_idxVal, h1] at h2 ⊢
    rw [h2]
    rfl

/-! ### The PRF equivalence -/

/-- The raw interface of the PRF equivalence: one oracle of one argument at the offsets of `k`,
over the PRF signature. -/
noncomputable abbrev prfRawIface [DecidableEq (SqMsg F)] (k : N.Sym) {R : Type} [Fintype R]
    [Nonempty R] (enc : R → SqMsg F) : GameIface N F :=
  GameIface.raw (prfExt k enc) Unit (fun _ => 1) (fun _ => N.Idx k)

/-- The query of the random-function package of a raw query: the offset value followed by the
argument values. -/
noncomputable def prfRel [DecidableEq (SqMsg F)] (k : N.Sym) {R : Type} [Fintype R]
    [Nonempty R] (enc : R → SqMsg F) (x : (prfRawIface k enc).Q) :
    Unit × List (Val (sqSigX N F (prfExt k enc))) :=
  ((), ⟨SqTy.ext PrfTy.off, (some x.1.2 : Option (N.Idx k))⟩ :: x.2)

open Classical in
/-- **The PRF equivalence** `hash[i](x) := h₀(x, k[i])` over the raw interface: on the left the
replicated slot package `prfSpec` that draws the names of `k` and returns `h₀(x, k[i])`, on the
right the replicated package of the lazily sampled random function `rfPkg` behind the relabelling
`prfRel`, whose oracle computes no term. Both sides answer at most `q` calls: per offset on the
left, in total on the right. -/
noncomputable def prfEquiv (k : N.Sym) (h₀ : F.Hs) {R : Type} [Fintype R] [Nonempty R]
    (enc : R → SqMsg F) (q : ℕ) : GameEquiv N F where
  I := prfRawIface k enc
  L := EquivSide.ofTmpl (prfSpec (prfExt k enc) k h₀ q) (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl)
  R := EquivSide.ofMap (rfPkg (prfRfSyms k enc) 0 fun _ => q) (fun _ => q) (prfRel k enc) id
    NameLens.empty (PMF.map_const _ _).symm fun _ i => prfTmpl k h₀ i

/-- The query of the PRF game of a raw query: its offset and the message of its first value. -/
noncomputable def prfDec [DecidableEq (SqMsg F)] (k : N.Sym) {R : Type} [Fintype R]
    [Nonempty R] (enc : R → SqMsg F) (x : (prfRawIface k enc).Q) : HQuery F k :=
  (x.1.2, asMsg (x.2.getD 0 (sqSigX N F (prfExt k enc)).dfltVal))

/-- **The reduction to the PRF game**: the adversary `B` over the raw interface with each raw
query asked as its query `prfDec` of the PRF game and each answer `r` read as the value of
`enc r`. -/
noncomputable def prfRawAdv [DecidableEq (SqMsg F)] (k : N.Sym) {R : Type} [Fintype R]
    [Nonempty R] (enc : R → SqMsg F)
    (B : OracleAdv (prfRawIface k enc).Q (prfRawIface k enc).A Bool) :
    OracleAdv (HQuery F k) R Bool :=
  OracleAdv.mapQueryAnswer (prfDec k enc) (fun r => [msgVal (enc r)]) B

/-- The values of the names of `k` of a typed key of the real side. -/
noncomputable def prfKey (X : SqExt N F) (k : N.Sym) (h₀ : F.Hs) (q : ℕ)
    (key : TKey (sqSigX N F X) (nameKeys X 0 (prfNames k))) : N.Idx k → N.Val k :=
  (prfSpec X k h₀ q).lens.set (fun _ _ => Classical.arbitrary _) key k

/-- The values of the names of `k` of the key of a valuation are its values. -/
theorem prfKey_get (X : SqExt N F) (k : N.Sym) (h₀ : F.Hs) (q : ℕ) (ν : NameVal N) :
    prfKey X k h₀ q ((prfSpec X k h₀ q).lens.get ν) = ν k := by
  funext i
  have h := nameKeySet_mem X 0 (prfNames k) (fun _ _ => Classical.arbitrary _) ν
    ((prfSpec X k h₀ q).lens.get ν) k i (by simp)
  exact h.trans (congrFun (congrFun ((prfSpec X k h₀ q).lens.set_get ν) k) i)

/-- The key of the real PRF game is distributed as the values of the names of `k` of the typed
key of the real side. -/
theorem prfKey_dist (X : SqExt N F) (k : N.Sym) (h₀ : F.Hs) (q : ℕ) :
    PMF.uniformFintype (N.Idx k → N.Val k) =
      (tkeyDist (nameKeys X 0 (prfNames k))).map (prfKey X k h₀ q) := by
  rw [tkeyDist_nameKeys_eq_map X 0 (prfNames k) (prfNames_nodup k), PMF.map_comp,
    show prfKey X k h₀ q ∘ (nameLens X 0 (prfNames k) (prfNames_nodup k)).get =
      (NameLens.sym k).get from funext (prfKey_get X k h₀ q), NameLens.map_get_nameDist]

open Classical in
/-- **The real PRF side as the real PRF game.** Against every adversary whose queries are calls
within `q` calls per offset, the real side accepts as the real PRF game of `G` accepts the
reduction `prfRawAdv`. -/
theorem accept_prfL (k : N.Sym) (h₀ : F.Hs) {R : Type} [Fintype R] [Nonempty R]
    (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (q : ℕ)
    (B : OracleAdv (prfRawIface k enc).Q (prfRawIface k enc).A Bool)
    (hB : B.IsSlotBound (wfSlot (prfExt k enc) fun _ : Unit => 1) (wfBudget fun _ => q)) :
    (prfEquiv k h₀ enc q).L.game.accept B = (prfKeyedGame G).accept (prfRawAdv k enc B) :=
  (prfSpec (prfExt k enc) k h₀ q).accept_repl_argVals (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (fun _ _ _ => trivial) (fun _ _ _ => rfl) (prfKeyedGame G) G
    (fun _ _ _ => rfl) (prfKey _ k h₀ q) (prfKey_dist _ k h₀ q) (prfDec k enc) enc
    (fun ν o i args => by
      rw [prfKey_get]
      exact (hG (ν k) i (args 0)).symm) B hB

open Classical in
/-- **The ideal PRF side as the random-function game.** Against every adversary with at most `q`
queries, the ideal side accepts as the lazily sampled random function of the queries of the PRF
game accepts the reduction `prfRawAdv`. -/
theorem accept_prfR (k : N.Sym) (h₀ : F.Hs) {R : Type} [Fintype R] [Nonempty R]
    (enc : R → SqMsg F) (q : ℕ) (B : OracleAdv (prfRawIface k enc).Q (prfRawIface k enc).A Bool)
    (hB : B.IsQueryBound q) :
    (prfEquiv k h₀ enc q).R.game.accept B =
      (rfKeyedGame (HQuery F k) R).accept (prfRawAdv k enc B) := by
  change KeyedGame.accept (((rfPkg (prfRfSyms k enc) 0 fun _ => q).repl (fun _ => q) []).relabel
    (prfRel k enc) id) B = _
  rw [KeyedGame.accept_relabel, accept_rfPkg (prfRfSyms k enc) le_rfl [] _,
    OracleAdv.cap_eq_of_isQueryBound [] (OracleAdv.isQueryBound_mapQueryAnswer _ _ hB)
      fun _ => le_rfl, OracleAdv.mapQueryAnswer_mapQueryAnswer]
  have hdec : rfDec (prfRfSyms k enc) ∘ prfRel k enc =
      (Prod.map some id : HQuery F k → Option (N.Idx k) × SqMsg F) ∘ prfDec k enc := rfl
  have hinj : Function.Injective (Prod.map some id : HQuery F k → Option (N.Idx k) × SqMsg F) :=
    Function.Injective.prodMap (Option.some_injective _) Function.injective_id
  have h := Constructions.NMACPRF.run_rfOracle_comp_injective (R := R) hinj id (prfRawAdv k enc B)
  rw [hdec, show OracleAdv.mapQueryAnswer (Prod.map some id ∘ prfDec k enc)
      (id ∘ rfEncA (prfRfSyms k enc)) B =
        OracleAdv.mapQueryAnswer (Prod.map some id) id (prfRawAdv k enc B) from
      (OracleAdv.mapQueryAnswer_mapQueryAnswer (prfDec k enc) (fun r => [msgVal (enc r)])
        (Prod.map some id) id B).symm, OracleAdv.run_mapQueryAnswer]
  have hid : ∀ {α : Type} (p : PMF α), PMF.map (fun x => x) p = p := fun p => PMF.map_id p
  simp only [KeyedGame.accept, rfKeyedGame, PMF.pure_bind, id_eq, Prod.mk.eta, hid] at h ⊢
  rw [h]

open Classical in
/-- **The advantage of the PRF equivalence is a PRF advantage.** Against every adversary whose
queries are calls and that asks at most `q` queries, the advantage between the two sides of the
PRF equivalence at the bound `q` is the PRF advantage of `G` against the reduction `prfRawAdv`. -/
theorem prfEquiv_adv (k : N.Sym) (h₀ : F.Hs) {R : Type} [Fintype R] [Nonempty R]
    (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (q : ℕ)
    (B : OracleAdv (prfRawIface k enc).Q (prfRawIface k enc).A Bool)
    (hwf : B.IsQueryBoundBy
      (fun x => if wfSlot (prfExt k enc) (fun _ : Unit => 1) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (prfEquiv k h₀ enc q).adv B = PRF_q_Advantage G (prfRawAdv k enc B) := by
  have hB : B.IsSlotBound (wfSlot (prfExt k enc) fun _ : Unit => 1) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((prfEquiv k h₀ enc q).L.game.accept B)
    ((prfEquiv k h₀ enc q).R.game.accept B) = _
  rw [accept_prfL k h₀ enc G hG q B hB,
    accept_prfR k h₀ enc q B hq, ← advantage_prfKeyedGame]
  rfl

end RawPRF

/-! ## The simulator -/

/-- The program of a call of `hash` at the offset `i` runs the program of its argument and asks
the query `(i, m)` of its value `m`. -/
theorem DTm.sim_call_prfIface {R : Type} (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N)
    (h : SqHist F A) (inp : SqMsg F) (env : List (SqMsg F)) (i : N.Idx k)
    (t : DTm (prfIface k enc) A) :
    (DTm.call () i fun _ => t).sim ν h inp env =
      (t.sim ν h inp env).bind fun m => .query (i, m) fun r => .ret (enc r) := by
  simp [DTm.sim, DTm.seqArgs, OracleAdv.bind_assoc, prfIface]

namespace STm

/-- The simulator term of a protocol term for the PRF equivalence: every hash under a name of
the symbol `k`, `h(t, k[i])`, becomes the call of `hash` at the offset `i` with argument `t`. -/
def prfSim {R : Type} (k : N.Sym) (enc : R → SqMsg F) :
    STm N F Empty → DTm (prfIface k enc) A
  | name s i => .name s i
  | cst d => .cst d
  | bool b => .bool b
  | fn f t => .fn f (prfSim k enc t)
  | hash h t u => match u.keyIdx k with
    | some i => .call () i fun _ => prfSim k enc t
    | none => .hash h (prfSim k enc t) (prfSim k enc u)
  | pair t u => .pair (prfSim k enc t) (prfSim k enc u)
  | fst t => .fst (prfSim k enc t)
  | snd t => .snd (prfSim k enc t)
  | ite c t e => .ite (prfSim k enc c) (prfSim k enc t) (prfSim k enc e)
  | eq t u => .eq (prfSim k enc t) (prfSim k enc u)
  | input => .input
  | var x => x.elim

/-- The simulator term of a protocol term has no `prev` node. -/
theorem prevFree_prfSim {R : Type} (k : N.Sym) (enc : R → SqMsg F) (t : STm N F Empty) :
    (t.prfSim (A := A) k enc).PrevFree := by
  induction t with
  | hash h t u iht ihu =>
    simp only [prfSim]
    split
    · exact fun _ => iht
    · exact ⟨iht, ihu⟩
  | var x => exact x.elim
  | _ => simp_all [prfSim, DTm.PrevFree]

end STm

/-- The simulator of a protocol for the PRF equivalence: the simulator terms `STm.prfSim` of
its conditions and outputs. -/
def SqProto.prfSim {R : Type} (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    SimProto (prfIface k enc) A where
  cond a i := (P.cond a i).prfSim k enc
  out a i := (P.out a i).prfSim k enc
  dep := P.dep

end CatCrypt.Crypto.SquirrelLogic

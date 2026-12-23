/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.SideState
public import CatCryptCore.Squirrel.CryptoRule.SideRaw
public import CatCryptCore.Squirrel.CryptoRule.Games.ODH
public import CatCryptCore.Crypto.PKE.Games
public import CatCryptCore.Crypto.PKE.KeyPrivacy

/-!
# Key privacy of public-key encryption and its equivalence

The key-privacy game IK-CPA of Bellare, Boldyreva, Desai and Pointcheval (ASIACRYPT 2001,
Def. 1) for a public-key scheme `PKE.Games.Scheme`: two key pairs are generated, the adversary
receives both public keys and chooses a message, and guesses which of the two keys encrypts it
in the challenge; `keyPrivGame`, `keyPrivAdvantage` and `KeyPrivAdversary` are in core
`CatCryptCore.Crypto.PKE.KeyPrivacy`.

The equivalence `enckpEquiv` of Squirrel's `enckp` rule: the oracles
`pk₀ := fpk(k[i₀])`, `pk₁ := fpk(k[i₁])` and, once, `chal(m) := henc(m, ⟨fpk(k[i₀]), r[ir]⟩)`
on the left and `henc(m, ⟨fpk(k[i₁]), r[ir]⟩)` on the right. Each side is the replicated package
of a slot specification over the raw interface: the names `k[i₀]`, `k[i₁]`, `r[ir]`, one slot
per oracle, and one cell, the flag of the asked challenge. Against every adversary whose queries
are calls within the call bound, the sides accept as the key-privacy oracle games with queries
decoded and answers encoded, and the advantage of the equivalence is the IK-CPA advantage of the
two-stage adversary `keyPrivSplit`.

## Main results

* `KeyPrivAdversary`, `keyPrivGame`, `keyPrivAdvantage` — the IK-CPA game.
* `kpGame` — the key-privacy oracle game with challenge bit `b`.
* `keyPrivSplit` — the two-stage IK-CPA adversary of an oracle adversary;
  `advantage_kpGame` — the advantage between the oracle games is its IK-CPA advantage.
* `kpSpec`, `kpSide`, `enckpEquiv` — the slot specification of a side with its flag cell, the
  sides `EquivSide.ofTmpl` and the equivalence on the raw interface `kpRawIface`.
* `kpSpec_pre_iff`, `kpSpec_next_abs` — the user precondition is the precondition `kpPre` of the
  game at the flag, and an answered call moves the flag as `kpNext`.
* `accept_kpSide`, `enckpEquiv_adv` — the sides accept as the oracle games, and the advantage of
  the equivalence is the IK-CPA advantage against every adversary whose queries are calls.
* `kpProto_enckp` — the rule at a protocol that outputs a public key and a challenge.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PKE.Games
open CatCrypt.GameLang (Val CellId TKey tkeyDist)
open scoped ENNReal

/-! ## The IK-CPA game -/

export CatCrypt.Crypto.PKE.Games (KeyPrivAdversary keyPrivGame keyPrivAdvantage)

/-! ## The key-privacy oracle game -/

/-- Queries of the key-privacy oracle game: the two public keys and the challenge. -/
inductive KPQuery (M : Type)
  /-- The first public key. -/
  | pk₀
  /-- The second public key. -/
  | pk₁
  /-- The challenge on a message. -/
  | chal (m : M)

/-- Answers of the key-privacy oracle game. -/
inductive KPAns (PK C : Type)
  /-- A public key. -/
  | pk (p : PK)
  /-- A ciphertext. -/
  | chal (c : C)
  /-- A refused query. -/
  | refused

section Game

variable {PK SK M C R V : Type} [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]

/-- The oracle of the key-privacy game with challenge bit `b`, key seeds `κ.1` and coins `κ.2`;
the state records whether the challenge has been asked. -/
noncomputable def kpOracle (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool)
    (κ : (V × V) × R) : Bool → KPQuery M → PMF (KPAns PK C × Bool)
  | s, .pk₀ => PMF.pure (.pk (kg κ.1.1).1, s)
  | s, .pk₁ => PMF.pure (.pk (kg κ.1.2).1, s)
  | false, .chal m =>
    PMF.pure (.chal (S.enc (if b then (kg κ.1.1).1 else (kg κ.1.2).1) m κ.2), true)
  | true, .chal _ => PMF.pure (.refused, true)

/-- **The key-privacy oracle game** with challenge bit `b`: two uniform key seeds and uniform
coins, and the oracle `kpOracle` from the state before the challenge. -/
noncomputable def kpGame (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool) :
    KeyedGame (KPQuery M) (KPAns PK C) where
  Key := (V × V) × R
  State := Bool
  keyDist := PMF.uniformFintype ((V × V) × R)
  oracle := kpOracle S kg b
  init := false

/-- The oracle after the challenge, with the public keys `pk₀` and `pk₁`: the challenge is
refused. -/
noncomputable def kpPost (pk₀ pk₁ : PK) (_ : Unit) : KPQuery M → PMF (KPAns PK C × Unit)
  | .pk₀ => PMF.pure (.pk pk₀, ())
  | .pk₁ => PMF.pure (.pk pk₁, ())
  | .chal _ => PMF.pure (.refused, ())

/-- The first stage of `keyPrivSplit`: the adversary `B` run with the public keys answered
directly, up to the challenge; it returns the challenge message and the distribution of the bit
of `B` after the challenge, as a function of the challenge ciphertext. Without a challenge, the
message is `m`. -/
noncomputable def kpChoose (pk₀ pk₁ : PK) (m : M) :
    OracleAdv (KPQuery M) (KPAns PK C) Bool → PMF (M × (C → PMF Bool))
  | .ret x => PMF.pure (m, fun _ => PMF.pure x)
  | .rand p k => p.bind fun y => kpChoose pk₀ pk₁ m (k y)
  | .query .pk₀ k => kpChoose pk₀ pk₁ m (k (.pk pk₀))
  | .query .pk₁ k => kpChoose pk₀ pk₁ m (k (.pk pk₁))
  | .query (.chal m') k =>
    PMF.pure (m', fun c => (OracleAdv.run (kpPost pk₀ pk₁) (k (.chal c)) ()).map Prod.fst)

/-- **Split at the challenge.** An oracle adversary of the key-privacy game as a two-stage
IK-CPA adversary. -/
noncomputable def keyPrivSplit (m : M) (B : OracleAdv (KPQuery M) (KPAns PK C) Bool) :
    KeyPrivAdversary PK M C where
  St := C → PMF Bool
  choose pk₀ pk₁ := kpChoose pk₀ pk₁ m B
  guess st c := st c

omit [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] in
/-- After the challenge, the oracle of the game answers as `kpPost`. -/
theorem run_kpOracle_post (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool)
    (κ : (V × V) × R) (B : OracleAdv (KPQuery M) (KPAns PK C) Bool) :
    (OracleAdv.run (kpOracle S kg b κ) B true).map Prod.fst =
      (OracleAdv.run (kpPost (kg κ.1.1).1 (kg κ.1.2).1) B ()).map Prod.fst := by
  induction B with
  | ret x => simp [PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k ih =>
    cases d <;> simp [kpOracle, kpPost, ih]

omit [Fintype V] [Nonempty V] in
/-- The game with fixed key seeds, averaged over the coins, is the IK-CPA game with those key
pairs run against `keyPrivSplit`. -/
theorem kp_seed_eq (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool) (m : M) (v₀ v₁ : V)
    (B : OracleAdv (KPQuery M) (KPAns PK C) Bool) :
    (PMF.uniformFintype R).bind (fun w =>
        (OracleAdv.run (kpOracle S kg b ((v₀, v₁), w)) B false).map Prod.fst) =
      (kpChoose (kg v₀).1 (kg v₁).1 m B).bind fun x =>
        (S.encDist (if b then (kg v₀).1 else (kg v₁).1) x.1).bind fun c => x.2 c := by
  induction B with
  | ret x => simp [kpChoose, PMF.pure_map, PMF.bind_const]
  | rand p k ih =>
    simp only [kpChoose, OracleAdv.run_rand, PMF.map_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    simp only [ih]
  | query d k ih =>
    cases d with
    | pk₀ => simpa [kpChoose, kpOracle] using ih (.pk (kg v₀).1)
    | pk₁ => simpa [kpChoose, kpOracle] using ih (.pk (kg v₁).1)
    | chal m' =>
      simp [kpChoose, kpOracle, run_kpOracle_post, Scheme.encDist, PMF.bind_map,
        Function.comp_def]

/-- **The oracle game is IK-CPA.** When the key generation of `S` is `kg` of a uniform seed,
the advantage of an oracle adversary `B` between the key-privacy oracle games is the IK-CPA
advantage of `keyPrivSplit m B`. -/
theorem advantage_kpGame (S : Scheme PK SK M C R) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg) (m : M)
    (B : OracleAdv (KPQuery M) (KPAns PK C) Bool) :
    KeyedGame.advantage (kpGame S kg true) (kpGame S kg false) B =
      keyPrivAdvantage S (keyPrivSplit m B) := by
  have hacc : ∀ b, KeyedGame.accept (kpGame S kg b) B =
      keyPrivGame S (keyPrivSplit m B) b true := by
    intro b
    simp only [KeyedGame.accept, kpGame, PMF.uniform_prod_eq_bind, PMF.bind_bind,
      PMF.bind_map, Function.comp_def, kp_seed_eq S kg b m, keyPrivGame, hkg]
    rfl
  simp only [KeyedGame.advantage, keyPrivAdvantage, Advantage, prTrue_liftPMF, hacc, absDiff]

end Game

/-! ## The equivalence -/

/-- The oracles of the key-privacy game. -/
inductive KPOrc
  /-- The first public key, of no argument. -/
  | pk₀
  /-- The second public key, of no argument. -/
  | pk₁
  /-- The challenge, of one argument. -/
  | chal
  deriving DecidableEq

/-- The number of arguments of an oracle of the key-privacy game. -/
abbrev KPOrc.arity : KPOrc → ℕ
  | .pk₀ => 0
  | .pk₁ => 0
  | .chal => 1

/-- The query of a call of an oracle of the key-privacy game on its arguments. -/
def KPOrc.query {M' : Type} : (o : KPOrc) → (Fin o.arity → M') → KPQuery M'
  | .pk₀, _ => .pk₀
  | .pk₁, _ => .pk₁
  | .chal, args => .chal (args 0)

variable {N : NameSig} {F : FunSig N} {PK SK : Type}

/-- The message an answer of the key-privacy game stands for: a public key read by `pkMsg`, a
ciphertext as itself, a refusal as the empty message. -/
def kpRead (pkMsg : PK → SqMsg F) : KPAns PK (SqMsg F) → SqMsg F
  | .pk p => pkMsg p
  | .chal c => c
  | .refused => .empty

/-- The raw answer of an answer of the key-privacy game: the value of the message of a public key
or a ciphertext, and no value for a refusal. -/
noncomputable def kpEnc (pkMsg : PK → SqMsg F) : KPAns PK (SqMsg F) → List (Val (sqSig N F))
  | .pk p => [msgVal (pkMsg p)]
  | .chal c => [msgVal c]
  | .refused => []

/-- The raw answer of an answer reads as the message the answer stands for. -/
theorem ansMsg_kpEnc (pkMsg : PK → SqMsg F) (a : KPAns PK (SqMsg F)) :
    ansMsg SqExt.none (kpEnc pkMsg a) = kpRead pkMsg a := by
  cases a <;> rfl

/-- The query interface of `enckp`: the oracles of `KPOrc` with no offset. -/
abbrev kpIface (pkMsg : PK → SqMsg F) : GameIface N F where
  Orc := KPOrc
  arity := KPOrc.arity
  Ix _ := Unit
  Q := KPQuery (SqMsg F)
  A := KPAns PK (SqMsg F)
  query o _ args := o.query args
  read := kpRead pkMsg

/-- The raw interface of the key-privacy equivalence, the raw form of `kpIface`: the oracles of
`KPOrc` with no offset, a query a list of values and an answer a list of values. -/
abbrev kpRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) KPOrc KPOrc.arity fun _ => Unit

/-- The shapes of `enckp` over `F`: the function symbol `fpk` of the public key, the hash
symbol `henc` of encryption (`henc(m, ⟨pk, r⟩)`), the two key seeds `k[i₀]`, `k[i₁]` of one
symbol and the coins `r[ir]`. -/
structure KPSpot (N : NameSig) (F : FunSig N) where
  /-- The public key of a key seed. -/
  fpk : F.Fn
  /-- Encryption. -/
  henc : F.Hs
  /-- Symbol of the key seeds. -/
  k : N.Sym
  /-- Index of the first key seed. -/
  i₀ : N.Idx k
  /-- Index of the second key seed. -/
  i₁ : N.Idx k
  /-- Symbol of the coins. -/
  r : N.Sym
  /-- Index of the coins. -/
  ir : N.Idx r

namespace KPSpot

open CatCrypt.GameLang

variable (d : KPSpot N F)

/-- The public key `fpk(k[i])`. -/
def pkT {V : Type} (i : N.Idx d.k) : STm N F V := .fn d.fpk (.name d.k i)

/-- The encryption `henc(t, ⟨fpk(k[i]), r[ir]⟩)`. -/
def encT {V : Type} (i : N.Idx d.k) (t : STm N F V) : STm N F V :=
  .hash d.henc t (.pair (d.pkT i) (.name d.r d.ir))

/-- The templates of the side `b`: the two public keys, and the challenge under `k[i₀]`
(`b = true`) or `k[i₁]` (`b = false`). -/
def tmpl (b : Bool) : (o : KPOrc) → STm N F (Fin o.arity)
  | .pk₀ => d.pkT d.i₀
  | .pk₁ => d.pkT d.i₁
  | .chal => d.encT (if b then d.i₀ else d.i₁) (.var 0)

/-- The names drawn by the sides: `k[i₀]`, `k[i₁]` and `r[ir]`, at the variables `0`, `1`,
`2`. -/
def names : List ((s : N.Sym) × N.Idx s) := [⟨d.k, d.i₀⟩, ⟨d.k, d.i₁⟩, ⟨d.r, d.ir⟩]

/-- The public key `fpk(k)` of the key seed drawn at the variable `j`, as an expression. -/
noncomputable def pkE (j : ℕ) : Exp (sqSig N F) :=
  .app (SqFn.fn d.fpk) [.app (SqFn.nameMsg d.k) [.var j []]]

/-- The condition of a slot: `true` at `pk₀` and `pk₁`; at `chal`, the cell `0` holds
`false`. -/
noncomputable def condE (_ : KPSpot N F) : KPOrc → Exp (sqSig N F)
  | .chal => .app SqFn.eq [.cell 0, .app (SqFn.bool false) []]
  | _ => .app (SqFn.bool true) []

/-- The cell writes of a slot: the flag `true` at `chal`, none at `pk₀` and `pk₁`. -/
noncomputable def writesE (_ : KPSpot N F) : KPOrc → List (CellId × Exp (sqSig N F))
  | .chal => [(0, .app (SqFn.bool true) [])]
  | _ => []

/-- The returned term of a slot of the side `b`: its template over the drawn names and the
argument at the variable `3`. -/
noncomputable def retE (b : Bool) : KPOrc → Exp (sqSig N F)
  | .pk₀ => d.pkE 0
  | .pk₁ => d.pkE 1
  | .chal => .app (SqFn.hash d.henc) [.var 3 [.idx 0],
      .app SqFn.pair [d.pkE (if b then 0 else 1), .app (SqFn.nameMsg d.r) [.var 2 []]]]

end KPSpot

/-- The precondition of a key-privacy call: the challenge before the challenge. -/
def kpPre (s : Bool) : KPOrc → Prop
  | .chal => s = false
  | _ => True

/-- The game state after a key-privacy call: the challenge sets it. -/
def kpNext (s : Bool) : KPOrc → Bool
  | .chal => true
  | _ => s

/-! ### The flag of the challenge in the cell -/

open Classical in
/-- The state of the key-privacy game held by the cells: whether the cell `0` holds `true`. -/
noncomputable def kpAbs (c : CellId → Val (sqSig N F)) : Bool :=
  decide (ansMsg SqExt.none [c 0] = .bool true)

/-- The cells hold a state of the key-privacy game: a flag in the cell `0`. -/
def KpCells (c : CellId → Val (sqSig N F)) : Prop :=
  ∃ s : Bool, c 0 = msgVal (.bool s)

/-- Cells holding the flag `s` hold `s`. -/
theorem kpAbs_eq {c : CellId → Val (sqSig N F)} {s : Bool} (h0 : c 0 = msgVal (.bool s)) :
    kpAbs c = s := by
  cases s <;> simp [kpAbs, h0]

/-! ### The slot specification and the sides -/

section Spec

open CatCrypt.GameLang

variable (d : KPSpot N F) (h01 : d.i₀ ≠ d.i₁) (hkr : d.k ≠ d.r)

/-- Unfolding lemma of `CvSig.boolVal` at `sqSig`: the value of the message `b`. -/
private theorem boolVal_sq (b : Bool) : (sqSig N F).boolVal b = msgVal (.bool b) :=
  rfl

include h01 hkr in
/-- **The slot specification of the side `b`** of the key-privacy equivalence: the names `k[i₀]`,
`k[i₁]`, `r[ir]`, the slots of `pk₀`, `pk₁` and `chal`, each answered at most `q` times, the flag
cell `0`, initially `false`, the conditions `condE`, the writes `writesE`, and the templates
`tmpl b` returned by `retE b`. -/
noncomputable def kpSpec (b : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) KPOrc KPOrc.arity (fun _ => Unit) where
  names := d.names
  names_nodup := by
    simp [KPSpot.names, h01, hkr]
  ops := [⟨.pk₀, ()⟩, ⟨.pk₁, ()⟩, ⟨.chal, ()⟩]
  mem_ops := by rintro ⟨_ | _ | _, ⟨⟩⟩ <;> simp
  q _ := q
  cells := [(0, SqTy.msg, .app (SqFn.bool false) [])]
  cond o _ := d.condE o
  writes o _ := d.writesE o
  ret o _ := d.retE b o
  tmpl o _ := d.tmpl b o
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM hA
    have h0 := hM ⟨0, by simp [KPSpot.names]⟩
    have h1 := hM ⟨1, by simp [KPSpot.names]⟩
    have h2 := hM ⟨2, by simp [KPSpot.names]⟩
    simp only [KPSpot.names, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1 h2
    have hA' : ∀ j : Fin o.arity, M.arr (3 + j) [n] = some (msgVal (args j)) := hA
    cases o
    · simp only [KPSpot.retE, KPSpot.pkE, KPSpot.tmpl, KPSpot.pkT, Exp.eval, Exp.evalList,
        Mem.env, h0, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · simp only [KPSpot.retE, KPSpot.pkE, KPSpot.tmpl, KPSpot.pkT, Exp.eval, Exp.evalList,
        Mem.env, h1, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      cases b <;>
        simp [KPSpot.retE, KPSpot.pkE, KPSpot.tmpl, KPSpot.encT, KPSpot.pkT, Exp.eval,
          Exp.evalList, Mem.env, STm.eval, IdxEnv.get, h0, h1, h2, a0] <;>
        rfl

/-- **The condition of a slot against the flag in the cells.** At a memory whose cell `0` holds
the flag `s`, the condition of a slot holds exactly under `kpPre s`. -/
theorem KPSpot.condE_eval_iff (o : KPOrc) (M : Mem (sqSig N F)) (ι : IdxEnv) (s : Bool)
    (h0 : M.cell 0 = msgVal (.bool s)) :
    (d.condE o).eval (M.env ι) = (sqSig N F).boolVal true ↔ kpPre s o := by
  cases o
  · exact iff_of_true rfl trivial
  · exact iff_of_true rfl trivial
  · cases s <;>
      simp [KPSpot.condE, Exp.eval, Exp.evalList, Mem.env, h0, kpPre, sqInterp, boolVal_sq]

/-- **The side `b`** of the key-privacy equivalence at the call bound `q`: the replication of the
package of `kpSpec b q`, each slot parameter at `q`. -/
noncomputable def kpSide (b : Bool) (q : ℕ) : EquivSide (kpRawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (kpSpec d h01 hkr b q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The key-privacy equivalence** (`enckp`) at the call bound `q`: the challenge under `k[i₀]`
on the left and under `k[i₁]` on the right, on the raw interface `kpRawIface`. -/
noncomputable def enckpEquiv (q : ℕ) : GameEquiv N F where
  I := kpRawIface
  L := kpSide d h01 hkr true q
  R := kpSide d h01 hkr false q

/-- A call of `pk₀` or `pk₁` keeps the cells, within the bound or not. -/
theorem kpSpec_cellsOf_next_pub (b : Bool) (q : ℕ)
    (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (kpSpec d h01 hkr b q).St (fun _ => q) (fun _ => 0)) (o : KPOrc) (ho : o ≠ .chal)
    (args : Fin o.arity → SqMsg F) :
    (kpSpec d h01 hkr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((kpSpec d h01 hkr b q).next (fun _ => q) (fun _ => 0) k s o () args) =
      (kpSpec d h01 hkr b q).cellsOf (fun _ => q) (fun _ => 0) s := by
  by_cases hlt : s.1 ⟨o, ()⟩ < (kpSpec d h01 hkr b q).q o
  · cases o
    · rw [(kpSpec d h01 hkr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s _ ()
        args hlt rfl]
      exact (kpSpec d h01 hkr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
    · rw [(kpSpec d h01 hkr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s _ ()
        args hlt rfl]
      exact (kpSpec d h01 hkr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
    · exact absurd rfl ho
  · simp only [SlotSpec.next, hlt, ↓reduceDIte]

/-- **The condition of a call against the flag in the cells.** From a state whose cell `0` holds
the flag `st`, the user part of the precondition of a call holds exactly under `kpPre st`. -/
theorem kpSpec_pre_iff (b : Bool) (q : ℕ) (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (kpSpec d h01 hkr b q).St (fun _ => q) (fun _ => 0)) (o : KPOrc)
    (args : Fin o.arity → SqMsg F) (st : Bool)
    (h0 : (kpSpec d h01 hkr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool st)) :
    (kpSpec d h01 hkr b q).preU (fun _ => q) (fun _ => 0) k s o () args ↔ kpPre st o := by
  have hc := (kpSpec d h01 hkr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ()⟩) args
  refine (and_iff_right trivial).trans (d.condE_eval_iff o _ _ st ?_)
  rw [hc]
  exact h0

/-- **The cell after an answered call** holds the flag `kpNext` of the flag it held. -/
theorem kpSpec_next_abs (b : Bool) (q : ℕ) (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (kpSpec d h01 hkr b q).St (fun _ => q) (fun _ => 0)) (o : KPOrc)
    (args : Fin o.arity → SqMsg F) (st : Bool) (hlt : s.1 ⟨o, ()⟩ < q)
    (h0 : (kpSpec d h01 hkr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool st))
    (hpre : kpPre st o) :
    (kpSpec d h01 hkr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((kpSpec d h01 hkr b q).next (fun _ => q) (fun _ => 0) k s o () args) 0 =
      msgVal (.bool (kpNext st o)) := by
  cases o
  · rw [kpSpec_cellsOf_next_pub d h01 hkr b q k s _ (by simp) args]
    exact h0
  · rw [kpSpec_cellsOf_next_pub d h01 hkr b q k s _ (by simp) args]
    exact h0
  · have hU := (kpSpec_pre_iff d h01 hkr b q k s .chal args st h0).2 hpre
    rw [(kpSpec d h01 hkr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) _ s .chal ()
      args hlt hU.2]
    have hw : (kpSpec d h01 hkr b q).writes .chal () = [(0, .app (SqFn.bool true) [])] := rfl
    rw [hw]
    simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, kpNext, sqInterp]

end Spec

/-! ### The sides as the oracle game -/

section Side

variable (d : KPSpot N F) (h01 : d.i₀ ≠ d.i₁) (hkr : d.k ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.k → PK × SK)
  (pkMsg : PK → SqMsg F) (hpk : ∀ v, F.fn d.fpk (.name d.k v) = pkMsg (kg v).1)
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)

/-- The key of the oracle game of a typed key of the names: the key seeds of `k[i₀]` and `k[i₁]`
and the coins of `r[ir]`. -/
def kpKey (t : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names)) :
    (N.Val d.k × N.Val d.k) × N.Val d.r :=
  ((t.1, t.2.1), t.2.2.1)

/-- The key of the oracle game is distributed as the image of the initial draws. -/
theorem kpKey_dist :
    PMF.uniformFintype ((N.Val d.k × N.Val d.k) × N.Val d.r) =
      (tkeyDist (nameKeys SqExt.none 0 d.names)).map (kpKey d) := by
  rw [tkeyDist_nameKeys]
  let e : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names) ≃
      (N.Val d.k × N.Val d.k) × N.Val d.r :=
    { toFun := kpKey d
      invFun := fun p => (p.1.1, p.1.2, p.2, ())
      left_inv := fun t => by
        rcases t with ⟨x, y, z, ⟨⟩⟩
        rfl
      right_inv := fun _ => rfl }
  exact (PMF.uniformFintype_map_equiv e).symm

open Classical in
include hpk henc in
/-- **A side accepts as the oracle game.** Against every adversary whose queries are calls within
`q` calls of each slot, the side `b` accepts as `kpGame S kg b` accepts the adversary with its raw
queries decoded and its answers encoded by `kpEnc`. -/
theorem accept_kpSide (b : Bool) (q : ℕ)
    (B : OracleAdv (kpRawIface (N := N) (F := F)).Q (kpRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) KPOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q)) :
    (kpSide d h01 hkr b q).game.accept B =
      (kpGame S kg b).accept (OracleAdv.mapQueryAnswer
        ((kpIface (N := N) pkMsg).rawDec SqExt.none) (kpEnc pkMsg) B) := by
  refine (kpSpec d h01 hkr b q).accept_repl_stateMap (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (kpGame S kg b) (kpKey d) (kpKey_dist d)
    ((kpIface (N := N) pkMsg).rawDec SqExt.none) (kpEnc pkMsg) (fun _ c => kpAbs c)
    (fun _ c => KpCells c) (fun _ => ⟨⟨false, rfl⟩, kpAbs_eq rfl⟩) ?_ B hwf
  intro k s o ix args hR hJ hlt
  obtain ⟨ν, rfl⟩ : ∃ ν, (kpSpec d h01 hkr b q).lens.get ν = k :=
    ⟨(kpSpec d h01 hkr b q).lens.set (fun _ _ => Classical.arbitrary _) k,
      (kpSpec d h01 hkr b q).lens.get_set _ _⟩
  cases ix
  obtain ⟨st, h0⟩ := hJ
  have habs := kpAbs_eq h0
  have hq : (kpIface (N := N) pkMsg).rawDec SqExt.none
      (⟨o, ()⟩, SlotSpec.argVals SqExt.none args) = o.query args :=
    GameIface.rawDec_query SqExt.none (kpIface (N := N) pkMsg) o () args
  by_cases hp : kpPre st o
  · have hU := (kpSpec_pre_iff d h01 hkr b q ((kpSpec d h01 hkr b q).lens.get ν) s o args st
      h0).2 hp
    have n0 := kpSpec_next_abs d h01 hkr b q ((kpSpec d h01 hkr b q).lens.get ν) s o args st
      hlt h0 hp
    rw [(kpSpec d h01 hkr b q).callAns_of_preU (fun _ => q) (fun _ => 0) ν s o () args
      hR hU, kpAbs_eq n0, habs, hq]
    refine ⟨?_, ⟨_, n0⟩⟩
    have hk : kpKey d ((kpSpec d h01 hkr b q).lens.get ν) =
        ((ν d.k d.i₀, ν d.k d.i₁), ν d.r d.ir) := rfl
    have ht : (kpSpec d h01 hkr b q).tmpl o () = d.tmpl b o := rfl
    change (kpOracle S kg b _ st (o.query args)).map _ = _
    rw [hk, ht]
    cases o <;> cases b <;> cases st <;>
      simp_all only [KPOrc.query, Fin.isValue, KPSpot.tmpl, KPSpot.encT, KPSpot.pkT,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, kpPre, kpNext, kpOracle, STm.eval] <;>
      exact PMF.pure_map _ _
  · have hc : ((kpSpec d h01 hkr b q).cond o ()).eval
        (((kpSpec d h01 hkr b q).callMem ((kpSpec d h01 hkr b q).lens.get ν)
          s.2.st.1 (s.1 ⟨o, ()⟩) args).env [(0, s.1 ⟨o, ()⟩)]) ≠ (sqSig N F).boolVal true :=
      fun h => hp ((kpSpec_pre_iff d h01 hkr b q _ s o args st h0).1 ⟨trivial, h⟩)
    rw [(kpSpec d h01 hkr b q).callAns_of_cond_ne (fun _ => q) (fun _ => 0) _ s o ()
      args hc, (kpSpec d h01 hkr b q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0) _
      s o () args hc, habs, hq]
    refine ⟨?_, ⟨st, h0⟩⟩
    change (kpOracle S kg b _ st (o.query args)).map _ = _
    obtain ⟨rfl, rfl⟩ : o = .chal ∧ st = true := by
      cases o <;> cases st <;> simp_all [kpPre]
    exact PMF.pure_map _ _

open Classical in
include hpk henc in
/-- **The advantage of the key-privacy equivalence** at an adversary whose queries are calls and
that asks at most `q` queries is the IK-CPA advantage of `keyPrivSplit m` of the adversary with
its raw queries decoded and its answers encoded by `kpEnc`, when the key generation of `S` is
`kg` of a uniform seed. -/
theorem enckpEquiv_adv (hkg : S.keygen = (PMF.uniformFintype (N.Val d.k)).map kg)
    (m : SqMsg F) (q : ℕ)
    (B : OracleAdv (kpRawIface (N := N) (F := F)).Q (kpRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) KPOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (enckpEquiv d h01 hkr q).adv B = keyPrivAdvantage S (keyPrivSplit m
      (OracleAdv.mapQueryAnswer ((kpIface (N := N) pkMsg).rawDec SqExt.none) (kpEnc pkMsg) B)) := by
  have hB' : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) KPOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((kpSide d h01 hkr true q).game.accept B)
    ((kpSide d h01 hkr false q).game.accept B) = _
  rw [accept_kpSide d h01 hkr S kg pkMsg hpk henc true q B hB',
    accept_kpSide d h01 hkr S kg pkMsg hpk henc false q B hB']
  exact advantage_kpGame S kg hkg m _

end Side

/-! ## The rule at a protocol with one challenge -/

section Rule

open CatCrypt.GameLang (Exp Mem)

variable (d : KPSpot N F) (h01 : d.i₀ ≠ d.i₁) (hkr : d.k ≠ d.r) (pkMsg : PK → SqMsg F)

/-- The protocol that outputs the first public key (action `false`) and the encryption of the
constant `d₀` under `k[i₀]` (`b = true`) or `k[i₁]` (`b = false`) (action `true`). -/
def kpProto (d₀ : F.D) (b : Bool) : SqProto N F ⟨Bool, fun _ => Unit⟩ where
  cond _ _ := .bool true
  out a _ := if a then d.encT (if b then d.i₀ else d.i₁) (.cst d₀) else d.pkT d.i₀
  dep _ _ _ _ := false

/-- The simulator of `kpProto`: the call of `pk₀` and the call of `chal` on the constant. -/
def kpProtoSim (d₀ : F.D) : SimProto (kpIface (N := N) pkMsg) ⟨Bool, fun _ => Unit⟩ where
  cond _ _ := .bool true
  out a _ := if a then .call KPOrc.chal () ![.cst d₀] else .call KPOrc.pk₀ () Fin.elim0
  dep _ _ _ _ := false

/-- Before the challenge action, the replayed state of the raw form of `kpProtoSim` against the
side `b` holds the initial cells. -/
theorem kpProtoSim_replay_cells (d₀ : F.D) (b : Bool) (q : ℕ) (ν : NameVal N) :
    ∀ h : SqHist F ⟨Bool, fun _ => Unit⟩,
      (⟨true, ()⟩ : (_ : Bool) × Unit) ∉ h.map Entry.key →
      (kpSpec d h01 hkr b q).cellsOf (fun _ => q) (fun _ => 0)
          (((kpProtoSim (N := N) pkMsg d₀).toRaw SqExt.none).replay (kpSide d h01 hkr b q) ν h) =
        ((kpSpec d h01 hkr b q).pkg (fun _ => 0)).initMem.cell
  | [], _ => rfl
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := kpProtoSim_replay_cells d₀ b q ν h hx.2
    rw [SimProto.replay]
    cases hxa : x.act
    · simp only [SimProto.stepPost, SimProto.toRaw, kpProtoSim, DTm.toRaw, DTm.post,
        DTm.postSeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact (kpSpec_cellsOf_next_pub d h01 hkr b q _ _ .pk₀ (by simp) _).trans ih
      · exact ih
    · exact (hx.1 (by simp [Entry.key, hxa])).elim

/-- **The raw form of the simulator of `kpProto` deduces the protocol of bit `b`** against the
side `b` at a call bound of at least its budget. -/
theorem kpProtoSim_deduces (d₀ : F.D) (b : Bool) (q : ℕ)
    (hq : (kpProtoSim (N := N) pkMsg d₀).budget ≤ q) :
    ∃ Inv, ((kpProtoSim (N := N) pkMsg d₀).toRaw SqExt.none).Deduces
      (kpSide d h01 hkr b q) (kpProto d d₀ b) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kpSpec d h01 hkr b q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True)
    (fun _ => (SimProto.budget_toRaw _ _).trans_le hq) ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases b <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => by fin_cases j; trivial⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> cases b <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => by fin_cases j; trivial⟩
  · intro ν h e _ hen
    rcases e with ⟨a, ⟨⟩, inp⟩
    cases a
    · exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩
    · have hr := kpProtoSim_replay_cells d h01 hkr pkMsg d₀ b q ν h hen.1
      refine ⟨trivial, fun _ => ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
      have hcond : ∀ (s : (kpSpec d h01 hkr b q).St (fun _ => q) (fun _ => 0)) (n : ℕ)
          (args : Fin 1 → SqMsg F), (kpSpec d h01 hkr b q).cellsOf (fun _ => q)
            (fun _ => 0) s = ((kpSpec d h01 hkr b q).pkg (fun _ => 0)).initMem.cell →
          ((kpSpec d h01 hkr b q).cond .chal ()).eval
            (((kpSpec d h01 hkr b q).callMem ((kpSpec d h01 hkr b q).lens.get ν)
              s.2.st.1 n (o := .chal) args).env [(0, n)]) = (sqSig N F).boolVal true := by
        intro s n args hs
        have hc := (kpSpec d h01 hkr b q).callMem_cell
          ((kpSpec d h01 hkr b q).lens.get ν) s.2.st.1 n (o := .chal) args
        have h0 : ((kpSpec d h01 hkr b q).pkg (fun _ => 0)).initMem.cell 0 =
            msgVal (.bool false) := rfl
        change s.2.st.1.mem.cell = _ at hs
        exact (d.condE_eval_iff .chal _ _ false (by rw [hc, hs, h0])).2 rfl
      exact hcond _ _ _ hr

include h01 hkr in
open Classical in
/-- **The rule at `kpProto`.** The protocol that encrypts under `k[i₀]` is equivalent to the
protocol that encrypts under `k[i₁]`, with bound at the environment `Z` the IK-CPA advantage of
`keyPrivSplit m` of the reduction of `Z`, when the key generation of `S` is `kg` of a uniform
seed. -/
theorem kpProto_enckp (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r))
    (kg : N.Val d.k → PK × SK) (hpk : ∀ v, F.fn d.fpk (.name d.k v) = pkMsg (kg v).1)
    (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
      S.enc (kg v).1 x w)
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.k)).map kg) (m : SqMsg F) (d₀ : F.D) :
    Indist (kpProto d d₀ true).sys (kpProto d d₀ false).sys fun _ Z =>
      keyPrivAdvantage S (keyPrivSplit m ((kpProtoSim pkMsg d₀).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := kpProtoSim_deduces d h01 hkr pkMsg d₀ true _ le_rfl
  obtain ⟨_, hR⟩ := kpProtoSim_deduces d h01 hkr pkMsg d₀ false _ le_rfl
  have h := crypto_rule (enckpEquiv d h01 hkr (kpProtoSim (N := N) pkMsg d₀).budget) _ _ _ hL hR
  have hc : ∀ (o : KPOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) KPOrc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((kpRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) KPOrc.arity
      (⟨o, ix⟩ : (_ : KPOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) KPOrc.arity
      ((⟨o, ix⟩ : (_ : KPOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => le_of_eq ((enckpEquiv_adv d h01 hkr S kg pkMsg hpk henc
    hkg m _ _
    (((kpProtoSim (N := N) pkMsg d₀).toRaw SqExt.none).isQueryBoundBy_reduction_zero _ hc Z)
    (by simpa using ((kpProtoSim (N := N) pkMsg d₀).toRaw
      SqExt.none).isQueryBound_reduction_budget Z)).trans ?_)
  dsimp only
  rw [SimProto.reduction_toRaw_enc SqExt.none (kpProtoSim (N := N) pkMsg d₀) (kpEnc pkMsg)
    (ansMsg_kpEnc pkMsg) Z]

end Rule

end CatCrypt.Crypto.SquirrelLogic

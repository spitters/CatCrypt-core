/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Crypto.PKE.OracleCCA

/-!
# The IND-CCA2 equivalence

The equivalence of a public-key scheme `S` with decryptions before and after the challenge:
`pk := fpk(sk[isk])`, `dec(c) := hdec(c, sk[isk])` before the challenge,
`chal(m₀, m₁) := henc(m_b, ⟨pk, r[ir]⟩)` once, and after the challenge
`decPost(c, m₀, m₁) := if c = henc(m_b, ⟨pk, r[ir]⟩) then false else hdec(c, sk[isk])`, whose
message arguments are the challenge messages.

Each side is the replicated package of a slot specification over the raw interface: the names
`sk[isk]` and `r[ir]`, one slot per oracle, and one cell holding `false` before the challenge and
the pair of the challenge messages after it. The conditions are those of the IND-CCA2 game:
`dec` and `chal` before the challenge, `decPost` after it at the logged challenge messages.

The IND-CCA oracle game of core (`CatCryptCore.Crypto.PKE.OracleCCA`, Bellare, Desai,
Pointcheval, Rogaway, CRYPTO 1998) answers some calls outside these conditions (a decryption at
other messages after the challenge), so a side is the oracle game behind the guard filter
`cca2Filter`, which keeps the challenge messages and answers the other calls with no value
(`accept_cca2Side`). The advantage of the equivalence is the IND-CCA oracle advantage
`indccaOracleAdvantage S` of the filter's reduction of the adversary.

## Main results

* `cca2KeyedGame` — the IND-CCA oracle game of core as a keyed game on the key seed and the
  coins; `advantage_cca2KeyedGame` — its advantage is `indccaOracleAdvantage`.
* `cca2Spec`, `cca2Side`, `cca2Equiv` — the slot specification of a side with its challenge cell,
  the sides `EquivSide.ofTmpl` and the equivalence on the raw interface `cca2RawIface`.
* `cca2Spec_pre_iff`, `cca2Spec_next_abs` — the user precondition is `cca2Pre` at the state held
  by the cell, and an answered call moves that state as `cca2Next`.
* `cca2Filter`, `accept_cca2Side`, `cca2Equiv_adv` — the guard filter, the sides as the oracle
  game behind it, and the advantage of the equivalence.
* `cca2Proto_cca2` — the rule at a protocol that outputs the public key and a challenge.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PKE.Games
open CatCrypt.GameLang (Val CellId TKey tkeyDist)
open scoped ENNReal

/-! ## The IND-CCA oracle game keyed by a seed -/

section Game

variable {PK SK M C R V : Type} [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]
  [DecidableEq C]

/-- The IND-CCA oracle game of `S` (`CatCryptCore.Crypto.PKE.OracleCCA`) with challenge bit `b`
as a keyed oracle game whose key is a key seed `κ.1`, mapped to the key pair by `kg`, and the
challenge coins `κ.2`, both uniform. -/
noncomputable abbrev cca2KeyedGame (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool) :
    KeyedGame (INDCCAQuery M C) (INDCCAAns PK M C) where
  Key := V × R
  State := Option (M × M)
  keyDist := PMF.uniformFintype (V × R)
  oracle κ := ccaOracle S b (kg κ.1) κ.2
  init := none

/-- For a scheme whose key generation is `kg` of a uniform seed, the keyed game
`cca2KeyedGame S kg b` accepts with the probability that the IND-CCA oracle game outputs
`true`. -/
theorem accept_cca2KeyedGame (S : Scheme PK SK M C R) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg) (b : Bool)
    (B : OracleAdv (INDCCAQuery M C) (INDCCAAns PK M C) Bool) :
    (cca2KeyedGame S kg b).accept B = indccaOracleGame S B b true := by
  simp only [KeyedGame.accept, indccaOracleGame, hkg, PMF.uniform_prod_eq_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def]

/-- The advantage between the keyed games `cca2KeyedGame S kg true` and `false` is the IND-CCA
oracle advantage of `S`. -/
theorem advantage_cca2KeyedGame (S : Scheme PK SK M C R) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg)
    (B : OracleAdv (INDCCAQuery M C) (INDCCAAns PK M C) Bool) :
    KeyedGame.advantage (cca2KeyedGame S kg true) (cca2KeyedGame S kg false) B =
      indccaOracleAdvantage S B := by
  simp only [KeyedGame.advantage, accept_cca2KeyedGame S kg hkg, indccaOracleAdvantage,
    Advantage, prTrue_liftPMF, absDiff]

end Game

/-! ## The IND-CCA2 query interface -/

/-- The oracles of the IND-CCA2 game. -/
inductive CCA2Orc
  /-- The public key, of no argument. -/
  | pk
  /-- Decryption before the challenge, of one argument. -/
  | dec
  /-- Decryption after the challenge, of the ciphertext and the two challenge messages. -/
  | decPost
  /-- The challenge, of two arguments. -/
  | chal
  deriving DecidableEq

/-- The number of arguments of an oracle of the IND-CCA2 game. -/
abbrev CCA2Orc.arity : CCA2Orc → ℕ
  | .pk => 0
  | .dec => 1
  | .decPost => 3
  | .chal => 2

/-- The query of a call of an oracle of the IND-CCA2 game on its arguments. -/
def CCA2Orc.query {M' : Type} : (o : CCA2Orc) → (Fin o.arity → M') → INDCCAQuery M' M'
  | .pk, _ => .pk
  | .dec, args => .dec (args 0)
  | .decPost, args => .dec (args 0)
  | .chal, args => .chal (args 0) (args 1)

variable {N : NameSig} {F : FunSig N} {A : ActSig} {PK SK : Type}

/-- The message an answer of the IND-CCA2 game stands for: a public key read by `pkMsg`, a
decryption result read by `decMsg`, a ciphertext as itself, a refusal as `false`. -/
def cca2Read (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    INDCCAAns PK (SqMsg F) (SqMsg F) → SqMsg F
  | .pk p => pkMsg p
  | .dec o => decMsg o
  | .chal c => c
  | .refused => .bool false

/-- The query interface of `cca2` over the messages of `F`: the oracles of `CCA2Orc` with no
offset. -/
abbrev cca2Iface (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    GameIface N F where
  Orc := CCA2Orc
  arity := CCA2Orc.arity
  Ix _ := Unit
  Q := INDCCAQuery (SqMsg F) (SqMsg F)
  A := INDCCAAns PK (SqMsg F) (SqMsg F)
  query o _ args := o.query args
  read := cca2Read pkMsg decMsg

/-- The raw interface of the IND-CCA2 equivalence, the raw form of `cca2Iface`: the oracles of
`CCA2Orc` with no offset, a query a list of values and an answer a list of values. -/
abbrev cca2RawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) CCA2Orc CCA2Orc.arity fun _ => Unit

namespace CCASpot

/-- The challenge encryption `henc(t, ⟨fpk(sk[isk]), r[ir]⟩)` of a term over any variables. -/
def encV (d : CCASpot N F) {V : Type} (t : STm N F V) : STm N F V :=
  .hash d.henc t (.pair (.fn d.fpk (.name d.sk d.isk)) (.name d.r d.ir))

/-- The templates of the IND-CCA2 side with challenge bit `b`. -/
def cca2Tmpl (d : CCASpot N F) (b : Bool) : (o : CCA2Orc) → STm N F (Fin o.arity)
  | .pk => .fn d.fpk (.name d.sk d.isk)
  | .dec => .hash d.hdec (.var 0) (.name d.sk d.isk)
  | .decPost => .ite (.eq (.var 0) (d.encV (.var (if b then 1 else 2)))) (.bool false)
      (.hash d.hdec (.var 0) (.name d.sk d.isk))
  | .chal => d.encV (.var (if b then 0 else 1))

end CCASpot

/-- The precondition of an IND-CCA2 call: decryption and the challenge before the challenge,
decryption after the challenge with the challenge messages as arguments. -/
def cca2Pre (s : Option (SqMsg F × SqMsg F)) : (o : CCA2Orc) → (Fin o.arity → SqMsg F) → Prop
  | .pk, _ => True
  | .dec, _ => s = none
  | .decPost, args => s = some (args 1, args 2)
  | .chal, _ => s = none

/-- The game state after an IND-CCA2 call: the challenge logs its messages. -/
def cca2Next (s : Option (SqMsg F × SqMsg F)) :
    (o : CCA2Orc) → (Fin o.arity → SqMsg F) → Option (SqMsg F × SqMsg F)
  | .chal, args => some (args 0, args 1)
  | _, _ => s

/-! ## The slot specification -/

namespace CCASpot

open CatCrypt.GameLang

variable (d : CCASpot N F)

/-- The challenge encryption of the value of the expression `e` under the public key of the key
seed drawn at the variable `0` and the coins drawn at the variable `1`, as an expression. -/
noncomputable def cca2EncE (e : Exp (sqSig N F)) : Exp (sqSig N F) :=
  .app (SqFn.hash d.henc) [e, .app SqFn.pair [d.pkE, .app (SqFn.nameMsg d.r) [.var 1 []]]]

/-- The decryption of the first argument under the key seed drawn at the variable `0`, as an
expression. -/
noncomputable def cca2DecE : Exp (sqSig N F) :=
  .app (SqFn.hash d.hdec) [.var 2 [.idx 0], .app (SqFn.nameMsg d.sk) [.var 0 []]]

/-- The returned term of a slot of the side `b`: its template over the drawn names and the
arguments at the variables `2`, `3` and `4`. -/
noncomputable def cca2RetE (b : Bool) : CCA2Orc → Exp (sqSig N F)
  | .pk => d.pkE
  | .dec => d.cca2DecE
  | .decPost => .app SqFn.ite
      [.app SqFn.eq [.var 2 [.idx 0], d.cca2EncE (.var (if b then 3 else 4) [.idx 0])],
        .app (SqFn.bool false) [], d.cca2DecE]
  | .chal => d.cca2EncE (.var (if b then 2 else 3) [.idx 0])

end CCASpot

open CatCrypt.GameLang in
/-- The condition of a slot: `true` at `pk`; at `dec` and `chal`, the cell `0` holds `false`; at
`decPost`, the cell `0` holds the pair of the second and the third argument. -/
noncomputable def cca2CondE : CCA2Orc → Exp (sqSig N F)
  | .pk => .app (SqFn.bool true) []
  | .decPost => .app SqFn.eq [.cell 0, .app SqFn.pair [.var 3 [.idx 0], .var 4 [.idx 0]]]
  | _ => .app SqFn.eq [.cell 0, .app (SqFn.bool false) []]

open CatCrypt.GameLang in
/-- The cell writes of a slot: the pair of the challenge messages at `chal`, none otherwise. -/
noncomputable def cca2WritesE : CCA2Orc → List (CellId × Exp (sqSig N F))
  | .chal => [(0, .app SqFn.pair [.var 2 [.idx 0], .var 3 [.idx 0]])]
  | _ => []

/-- The message the cell `0` holds for a state of the IND-CCA2 game: `false` before the
challenge, the pair of the challenge messages after it. -/
def cca2CellMsg : Option (SqMsg F × SqMsg F) → SqMsg F
  | none => .bool false
  | some m => .pair m.1 m.2

/-- The state of the IND-CCA2 game held by the cells: the challenge messages when the cell `0`
holds a pair, no challenge otherwise. -/
noncomputable def cca2Abs (c : CellId → Val (sqSig N F)) : Option (SqMsg F × SqMsg F) :=
  match ansMsg SqExt.none [c 0] with
  | .pair m₀ m₁ => some (m₀, m₁)
  | _ => none

/-- The cells hold a state of the IND-CCA2 game in the cell `0`. -/
def Cca2Cells (c : CellId → Val (sqSig N F)) : Prop :=
  ∃ φ : Option (SqMsg F × SqMsg F), c 0 = msgVal (cca2CellMsg φ)

/-- Cells holding the state `φ` hold `φ`. -/
theorem cca2Abs_eq {c : CellId → Val (sqSig N F)} {φ : Option (SqMsg F × SqMsg F)}
    (h0 : c 0 = msgVal (cca2CellMsg φ)) : cca2Abs c = φ := by
  rcases φ with _ | ⟨m₀, m₁⟩ <;> simp [cca2Abs, cca2CellMsg, h0]

section Spec

open CatCrypt.GameLang

variable (d : CCASpot N F) (hskr : d.sk ≠ d.r)

/-- Unfolding lemma of `CvSig.boolVal` at `sqSig`: the value of the message `b`. -/
private theorem boolVal_sq (b : Bool) : (sqSig N F).boolVal b = msgVal (.bool b) :=
  rfl

include hskr in
/-- **The slot specification of the side `b`** of the IND-CCA2 equivalence: the names `sk[isk]`
and `r[ir]`, the slots of `pk`, `dec`, `decPost` and `chal`, each answered at most `q` times, the
cell `0` of the challenge messages, initially `false`, the conditions `cca2CondE`, the writes
`cca2WritesE`, and the templates `cca2Tmpl b` returned by `cca2RetE b`. -/
noncomputable def cca2Spec (b : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) CCA2Orc CCA2Orc.arity (fun _ => Unit) where
  names := d.names
  names_nodup := by
    simp [CCASpot.names, hskr]
  ops := [⟨.pk, ()⟩, ⟨.dec, ()⟩, ⟨.decPost, ()⟩, ⟨.chal, ()⟩]
  mem_ops := by rintro ⟨_ | _ | _ | _, ⟨⟩⟩ <;> simp
  q _ := q
  cells := [(0, SqTy.msg, .app (SqFn.bool false) [])]
  cond o _ := cca2CondE o
  writes o _ := cca2WritesE o
  ret o _ := d.cca2RetE b o
  tmpl o _ := d.cca2Tmpl b o
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM hA
    have h0 := hM ⟨0, by simp [CCASpot.names]⟩
    have h1 := hM ⟨1, by simp [CCASpot.names]⟩
    simp only [CCASpot.names, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1
    have hA' : ∀ j : Fin o.arity, M.arr (2 + j) [n] = some (msgVal (args j)) := hA
    cases o
    · simp only [CCASpot.cca2RetE, CCASpot.pkE, CCASpot.cca2Tmpl, Exp.eval, Exp.evalList,
        Mem.env, h0, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · have a0 : M.arr 2 [n] = some (msgVal (args 0)) := hA' 0
      simp [CCASpot.cca2RetE, CCASpot.cca2DecE, CCASpot.cca2Tmpl, Exp.eval, Exp.evalList,
        Mem.env, STm.eval, IdxEnv.get, h0, a0]
      rfl
    · have a0 : M.arr 2 [n] = some (msgVal (args 0)) := hA' 0
      have a1 : M.arr 3 [n] = some (msgVal (args 1)) := hA' 1
      have a2 : M.arr 4 [n] = some (msgVal (args 2)) := hA' 2
      cases b <;>
        simp [CCASpot.cca2RetE, CCASpot.cca2DecE, CCASpot.cca2EncE, CCASpot.pkE,
          CCASpot.cca2Tmpl, CCASpot.encV, Exp.eval, Exp.evalList, Mem.env, STm.eval, IdxEnv.get,
          h0, h1, a0, a1, a2, sqInterp, asName, Msg.isTrue] <;>
        congr 1
    · have a0 : M.arr 2 [n] = some (msgVal (args 0)) := hA' 0
      have a1 : M.arr 3 [n] = some (msgVal (args 1)) := hA' 1
      cases b <;>
        simp [CCASpot.cca2RetE, CCASpot.cca2EncE, CCASpot.pkE, CCASpot.cca2Tmpl, CCASpot.encV,
          Exp.eval, Exp.evalList, Mem.env, STm.eval, IdxEnv.get, h0, h1, a0, a1] <;>
        rfl

/-- **The condition of a slot against the state in the cell.** At a memory whose cell `0` holds
the state `φ` and whose arrays hold the arguments at the call index `n`, the condition of a slot
holds exactly under `cca2Pre φ`. -/
theorem cca2CondE_eval_iff (o : CCA2Orc) (M : Mem (sqSig N F)) (n : ℕ)
    (args : Fin o.arity → SqMsg F) (φ : Option (SqMsg F × SqMsg F))
    (h0 : M.cell 0 = msgVal (cca2CellMsg φ))
    (hA : ∀ j : Fin o.arity, M.arr (2 + j) [n] = some (msgVal (args j))) :
    (cca2CondE o).eval (M.env [(0, n)]) = (sqSig N F).boolVal true ↔ cca2Pre φ o args := by
  cases o
  · exact iff_of_true rfl trivial
  · rcases φ with _ | ⟨m₀, m₁⟩ <;>
      simp [cca2CondE, Exp.eval, Exp.evalList, Mem.env, h0, cca2Pre, cca2CellMsg, sqInterp,
        boolVal_sq]
  · have a1 : M.arr 3 [n] = some (msgVal (args 1)) := hA 1
    have a2 : M.arr 4 [n] = some (msgVal (args 2)) := hA 2
    rcases φ with _ | ⟨m₀, m₁⟩ <;>
      simp [cca2CondE, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h0, a1, a2, cca2Pre,
        cca2CellMsg, sqInterp, boolVal_sq]
    grind
  · rcases φ with _ | ⟨m₀, m₁⟩ <;>
      simp [cca2CondE, Exp.eval, Exp.evalList, Mem.env, h0, cca2Pre, cca2CellMsg, sqInterp,
        boolVal_sq]

/-- **The side of challenge bit `b`** of the IND-CCA2 equivalence at the call bound `q`: the
replication of the package of `cca2Spec b q`, each slot parameter at `q`. -/
noncomputable def cca2Side (b : Bool) (q : ℕ) : EquivSide (cca2RawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (cca2Spec d hskr b q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The IND-CCA2 equivalence** at the call bound `q`: the side of challenge bit `true` on the
left and of `false` on the right, on the raw interface `cca2RawIface`. -/
noncomputable def cca2Equiv (q : ℕ) : GameEquiv N F where
  I := cca2RawIface
  L := cca2Side d hskr true q
  R := cca2Side d hskr false q

variable (b : Bool) (q : ℕ)

/-- A call other than `chal` keeps the cells, within the bound or not. -/
theorem cca2Spec_cellsOf_next_ne (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (cca2Spec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCA2Orc) (ho : o ≠ .chal)
    (args : Fin o.arity → SqMsg F) :
    (cca2Spec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((cca2Spec d hskr b q).next (fun _ => q) (fun _ => 0) k s o () args) =
      (cca2Spec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s := by
  by_cases hlt : s.1 ⟨o, ()⟩ < (cca2Spec d hskr b q).q o
  · by_cases hc : ((cca2Spec d hskr b q).cond o ()).eval
        (((cca2Spec d hskr b q).callMem k s.2.st.1 (s.1 ⟨o, ()⟩) args).env
          [(0, s.1 ⟨o, ()⟩)]) = (sqSig N F).boolVal true
    · rw [(cca2Spec d hskr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s _ ()
        args hlt hc]
      cases o
      · exact (cca2Spec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
      · exact (cca2Spec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
      · exact (cca2Spec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
      · exact absurd rfl ho
    · exact (cca2Spec d hskr b q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0) k s _ ()
        args hc
  · simp only [SlotSpec.next, hlt, ↓reduceDIte]

/-- **The condition of a call against the state in the cells.** From a state whose cell `0`
holds the state `φ`, the user part of the precondition of a call holds exactly under
`cca2Pre φ`. -/
theorem cca2Spec_pre_iff (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (cca2Spec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCA2Orc)
    (args : Fin o.arity → SqMsg F) (φ : Option (SqMsg F × SqMsg F))
    (h0 : (cca2Spec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (cca2CellMsg φ)) :
    (cca2Spec d hskr b q).preU (fun _ => q) (fun _ => 0) k s o () args ↔ cca2Pre φ o args := by
  have hc := (cca2Spec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ()⟩) args
  refine (and_iff_right trivial).trans (cca2CondE_eval_iff o _ _ args φ ?_
    fun j => (cca2Spec d hskr b q).callMem_arg k s.2.st.1 _ args j)
  rw [hc]
  exact h0

/-- **The cell after an answered call** holds the state `cca2Next` of the state it held. -/
theorem cca2Spec_next_abs (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (cca2Spec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCA2Orc)
    (args : Fin o.arity → SqMsg F) (φ : Option (SqMsg F × SqMsg F)) (hlt : s.1 ⟨o, ()⟩ < q)
    (h0 : (cca2Spec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (cca2CellMsg φ))
    (hpre : cca2Pre φ o args) :
    (cca2Spec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((cca2Spec d hskr b q).next (fun _ => q) (fun _ => 0) k s o () args) 0 =
      msgVal (cca2CellMsg (cca2Next φ o args)) := by
  cases o
  · rw [cca2Spec_cellsOf_next_ne d hskr b q k s _ (by simp) args]
    exact h0
  · rw [cca2Spec_cellsOf_next_ne d hskr b q k s _ (by simp) args]
    exact h0
  · rw [cca2Spec_cellsOf_next_ne d hskr b q k s _ (by simp) args]
    exact h0
  · have hU := (cca2Spec_pre_iff d hskr b q k s .chal args φ h0).2 hpre
    rw [(cca2Spec d hskr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) _ s .chal ()
      args hlt hU.2]
    have hw : (cca2Spec d hskr b q).writes .chal () =
        [(0, .app SqFn.pair [.var 2 [.idx 0], .var 3 [.idx 0]])] := rfl
    have a0 : ((cca2Spec d hskr b q).callMem k s.2.st.1 (s.1 ⟨.chal, ()⟩) args).arr 2
        [s.1 ⟨.chal, ()⟩] = some (msgVal (args 0)) :=
      (cca2Spec d hskr b q).callMem_arg k s.2.st.1 (s.1 ⟨.chal, ()⟩) args 0
    have a1 : ((cca2Spec d hskr b q).callMem k s.2.st.1 (s.1 ⟨.chal, ()⟩) args).arr 3
        [s.1 ⟨.chal, ()⟩] = some (msgVal (args 1)) :=
      (cca2Spec d hskr b q).callMem_arg k s.2.st.1 (s.1 ⟨.chal, ()⟩) args 1
    rw [hw]
    simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, a0, a1, cca2Next,
      cca2CellMsg, sqInterp]

end Spec

/-! ## The guard filter -/

section Filter

open CatCrypt.GameLang

/-- The arguments of a raw query: the messages of its values, the empty message past them. -/
def cca2Args (x : (cca2RawIface (N := N) (F := F)).Q) : Fin (CCA2Orc.arity x.1.1) → SqMsg F :=
  fun j => asMsg (x.2.getD j (msgVal .empty))

/-- The arguments of the raw query of a call are its arguments. -/
theorem cca2Args_argVals (o : CCA2Orc) (args : Fin o.arity → SqMsg F) :
    cca2Args (N := N) (⟨o, ()⟩, SlotSpec.argVals SqExt.none args) = args := by
  funext j
  simp only [cca2Args, SlotSpec.argVals, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [Fin.is_lt, Fin.eta]
  rfl

open Classical in
/-- The guard of the filter: the precondition `cca2Pre` of the call at the filter's state. -/
noncomputable def cca2Guard (φ : Option (SqMsg F × SqMsg F))
    (x : (cca2RawIface (N := N) (F := F)).Q) : Bool :=
  decide (cca2Pre φ x.1.1 (cca2Args x))

/-- The update of the filter's state: the state `cca2Next` after the call. -/
def cca2Upd (φ : Option (SqMsg F × SqMsg F)) (x : (cca2RawIface (N := N) (F := F)).Q) :
    Option (SqMsg F × SqMsg F) :=
  cca2Next φ x.1.1 (cca2Args x)

/-- **The guard filter of the IND-CCA2 sides**: from no challenge, a raw call meeting `cca2Pre`
at the logged challenge messages is forwarded as its query to the IND-CCA oracle and its answer
returned as the value of the message it stands for (`cca2Read`), the log moving as `cca2Next`;
any other call is answered with no value. -/
noncomputable def cca2Filter (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    OProt (Option (SqMsg F × SqMsg F)) (cca2RawIface (N := N) (F := F)).Q
      (cca2RawIface (N := N) (F := F)).A (INDCCAQuery (SqMsg F) (SqMsg F))
      (INDCCAAns PK (SqMsg F) (SqMsg F)) :=
  OProt.guardFilter none cca2Guard cca2Upd []
    ((cca2Iface (N := N) pkMsg decMsg).rawDec SqExt.none)
    fun a => [msgVal (cca2Read pkMsg decMsg a)]

end Filter

/-! ## The sides as the oracle game behind the filter -/

section Side

open CatCrypt.GameLang

variable (d : CCASpot N F) (hskr : d.sk ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)

open Classical in
include hpk hdec henc in
/-- **A call within the precondition** is answered by the IND-CCA oracle with the template of
the side at the valuation `ν`, read as a message, and moves the state as `cca2Next`. -/
theorem ccaOracle_cca2Pre (b : Bool) (ν : NameVal N) (φ : Option (SqMsg F × SqMsg F))
    (o : CCA2Orc) (args : Fin o.arity → SqMsg F) (hp : cca2Pre φ o args) :
    (ccaOracle S b (kg (ν d.sk d.isk)) (ν d.r d.ir) φ (o.query args)).map
        (Prod.map (cca2Read pkMsg decMsg) id) =
      PMF.pure ((d.cca2Tmpl b o).eval ν .empty args, cca2Next φ o args) := by
  cases o with
  | pk =>
    simp [CCA2Orc.query, cca2Read, ccaOracle, CCASpot.cca2Tmpl, cca2Next, STm.eval, hpk,
      PMF.pure_map]
  | dec =>
    simp only [cca2Pre] at hp
    subst hp
    simp [CCA2Orc.query, cca2Read, ccaOracle, CCASpot.cca2Tmpl, cca2Next, STm.eval, hdec,
      PMF.pure_map]
  | decPost =>
    simp only [cca2Pre] at hp
    subst hp
    cases b <;>
      simp [CCA2Orc.query, cca2Read, ccaOracle, chalCt, CCASpot.cca2Tmpl, CCASpot.encV,
        cca2Next, STm.eval, Msg.isTrue, hpk, hdec, henc, PMF.pure_map] <;>
      split_ifs <;> rfl
  | chal =>
    simp only [cca2Pre] at hp
    subst hp
    cases b <;>
      simp [CCA2Orc.query, cca2Read, ccaOracle, chalCt, CCASpot.cca2Tmpl, CCASpot.encV,
        cca2Next, STm.eval, hpk, henc, PMF.pure_map]

open Classical in
include hpk hdec henc in
/-- **A side accepts as the oracle game behind the filter.** Against every adversary whose
queries are calls within `q` calls of each slot, the side `b` accepts as `cca2KeyedGame S kg b`
accepts the reduction of the adversary through `cca2Filter`. -/
theorem accept_cca2Side (b : Bool) (q : ℕ)
    (B : OracleAdv (cca2RawIface (N := N) (F := F)).Q (cca2RawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) CCA2Orc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q)) :
    (cca2Side d hskr b q).game.accept B =
      (cca2KeyedGame S kg b).accept ((cca2Filter pkMsg decMsg).simRed B) := by
  refine (cca2Spec d hskr b q).accept_repl_guard (fun _ => q) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ _ => trivial) (cca2KeyedGame S kg b) (ccaKey d) (ccaKey_dist d)
    ((cca2Iface (N := N) pkMsg decMsg).rawDec SqExt.none) (cca2Read pkMsg decMsg)
    cca2Abs cca2Guard cca2Upd (fun _ c => cca2Abs c) (fun _ c => Cca2Cells c)
    (fun _ => ⟨⟨none, rfl⟩, cca2Abs_eq (φ := none) rfl⟩) ?_ ?_ ?_ B hwf
  · intro k s o ix args hR hJ hlt
    cases ix
    obtain ⟨φ, h0⟩ := hJ
    rw [cca2Abs_eq h0]
    have hc := (cca2Spec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ()⟩) args
    refine (cca2CondE_eval_iff o _ _ args φ (by rw [hc]; exact h0)
      fun j => (cca2Spec d hskr b q).callMem_arg k s.2.st.1 _ args j).trans ?_
    grind only [cca2Guard, cca2Args_argVals]
  · intro k s o ix args hR hJ hpre
    cases ix
    obtain ⟨φ, h0⟩ := hJ
    obtain ⟨hlt, -, -, -, -, -, hc⟩ := hpre
    have hp := (cca2Spec_pre_iff d hskr b q k s o args φ h0).1 ⟨trivial, hc⟩
    rw [cca2Abs_eq (cca2Spec_next_abs d hskr b q k s o args φ hlt h0 hp), cca2Abs_eq h0]
    simp only [cca2Upd, cca2Args_argVals]
  · intro ν s o ix args hR hJ hpre
    cases ix
    obtain ⟨φ, h0⟩ := hJ
    obtain ⟨hlt, -, -, -, -, -, hc⟩ := hpre
    have hp := (cca2Spec_pre_iff d hskr b q _ s o args φ h0).1 ⟨trivial, hc⟩
    have n0 := cca2Spec_next_abs d hskr b q ((cca2Spec d hskr b q).lens.get ν) s o args φ hlt
      h0 hp
    refine ⟨?_, ⟨_, n0⟩⟩
    have hq : (cca2Iface (N := N) pkMsg decMsg).rawDec SqExt.none
        (⟨o, ()⟩, SlotSpec.argVals SqExt.none args) = o.query args :=
      GameIface.rawDec_query SqExt.none (cca2Iface (N := N) pkMsg decMsg) o () args
    rw [cca2Abs_eq n0, cca2Abs_eq h0, hq]
    exact ccaOracle_cca2Pre d S kg pkMsg decMsg hpk hdec henc b ν φ o args hp

open Classical in
include hpk hdec henc in
/-- **The advantage of the IND-CCA2 equivalence** at an adversary whose queries are calls and
that asks at most `q` queries is the IND-CCA oracle advantage of its reduction through
`cca2Filter`, when the key generation of `S` is `kg` of a uniform seed. -/
theorem cca2Equiv_adv (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg) (q : ℕ)
    (B : OracleAdv (cca2RawIface (N := N) (F := F)).Q (cca2RawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) CCA2Orc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (cca2Equiv d hskr q).adv B =
      indccaOracleAdvantage S ((cca2Filter pkMsg decMsg).simRed B) := by
  have hB' : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) CCA2Orc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((cca2Side d hskr true q).game.accept B)
    ((cca2Side d hskr false q).game.accept B) = _
  rw [accept_cca2Side d hskr S kg pkMsg decMsg hpk hdec henc true q B hB',
    accept_cca2Side d hskr S kg pkMsg decMsg hpk hdec henc false q B hB']
  exact advantage_cca2KeyedGame S kg hkg _

end Side

/-! ## The rule at a protocol with one challenge -/

section Rule

open CatCrypt.GameLang (Exp Mem)

variable (d : CCASpot N F) (hskr : d.sk ≠ d.r)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)

/-- The protocol that outputs the public key (action `false`) and the challenge encryption of
the constant `d₀` (`b = true`) or `d₁` (`b = false`) (action `true`). -/
def cca2Proto (d₀ d₁ : F.D) (b : Bool) : SqProto N F ⟨Bool, fun _ => Unit⟩ where
  cond _ _ := .bool true
  out a _ := if a then d.encV (.cst (if b then d₀ else d₁)) else .fn d.fpk (.name d.sk d.isk)
  dep _ _ _ _ := false

/-- The simulator of `cca2Proto`: the call of `pk` and the call of `chal` on the two
constants. -/
def cca2ProtoSim (d₀ d₁ : F.D) :
    SimProto (cca2Iface (N := N) pkMsg decMsg) ⟨Bool, fun _ => Unit⟩ where
  cond _ _ := .bool true
  out a _ := if a then .call CCA2Orc.chal () ![.cst d₀, .cst d₁]
    else .call CCA2Orc.pk () Fin.elim0
  dep _ _ _ _ := false

/-- Before the challenge action, the replayed state of the raw form of `cca2ProtoSim` against
the side `b` holds the initial cells. -/
theorem cca2ProtoSim_replay_cells (d₀ d₁ : F.D) (b : Bool) (q : ℕ) (ν : NameVal N) :
    ∀ h : SqHist F ⟨Bool, fun _ => Unit⟩,
      (⟨true, ()⟩ : (_ : Bool) × Unit) ∉ h.map Entry.key →
      (cca2Spec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
          (((cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).toRaw SqExt.none).replay
            (cca2Side d hskr b q) ν h) =
        ((cca2Spec d hskr b q).pkg (fun _ => 0)).initMem.cell
  | [], _ => rfl
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := cca2ProtoSim_replay_cells d₀ d₁ b q ν h hx.2
    rw [SimProto.replay]
    cases hxa : x.act
    · simp only [SimProto.stepPost, SimProto.toRaw, cca2ProtoSim, DTm.toRaw, DTm.post,
        DTm.postSeq, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · exact (cca2Spec_cellsOf_next_ne d hskr b q _ _ .pk (by simp) _).trans ih
      · exact ih
    · exact (hx.1 (by simp [Entry.key, hxa])).elim

/-- **The raw form of the simulator of `cca2Proto` deduces the protocol of bit `b`** against the
side `b` at a call bound of at least its budget. -/
theorem cca2ProtoSim_deduces (d₀ d₁ : F.D) (b : Bool) (q : ℕ)
    (hq : (cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).budget ≤ q) :
    ∃ Inv, ((cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).toRaw SqExt.none).Deduces
      (cca2Side d hskr b q) (cca2Proto d d₀ d₁ b) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (cca2Spec d hskr b q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True)
    (fun _ => (SimProto.budget_toRaw _ _).trans_le hq) ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases b <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => by fin_cases j <;> trivial⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> cases b <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => by fin_cases j <;> trivial⟩
  · intro ν h e _ hen
    rcases e with ⟨a, ⟨⟩, inp⟩
    cases a
    · exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩
    · have hr := cca2ProtoSim_replay_cells d hskr pkMsg decMsg d₀ d₁ b q ν h hen.1
      refine ⟨trivial, fun _ => ⟨by trivial, trivial, ?_⟩⟩
      have hcond : ∀ (s : (cca2Spec d hskr b q).St (fun _ => q) (fun _ => 0)) (n : ℕ)
          (args : Fin 2 → SqMsg F), (cca2Spec d hskr b q).cellsOf (fun _ => q)
            (fun _ => 0) s = ((cca2Spec d hskr b q).pkg (fun _ => 0)).initMem.cell →
          ((cca2Spec d hskr b q).cond .chal ()).eval
            (((cca2Spec d hskr b q).callMem ((cca2Spec d hskr b q).lens.get ν)
              s.2.st.1 n (o := .chal) args).env [(0, n)]) = (sqSig N F).boolVal true := by
        intro s n args hs
        have hc := (cca2Spec d hskr b q).callMem_cell
          ((cca2Spec d hskr b q).lens.get ν) s.2.st.1 n (o := .chal) args
        have h0 : ((cca2Spec d hskr b q).pkg (fun _ => 0)).initMem.cell 0 =
            msgVal (cca2CellMsg none) := rfl
        change s.2.st.1.mem.cell = _ at hs
        exact (cca2CondE_eval_iff .chal _ n args none (by rw [hc, hs, h0])
          fun j => (cca2Spec d hskr b q).callMem_arg _ s.2.st.1 n args j).2 rfl
      exact hcond _ _ _ hr

include hskr in
open Classical in
/-- **The rule at `cca2Proto`.** The protocol whose challenge encrypts `d₀` is equivalent to the
protocol whose challenge encrypts `d₁`, with bound at the environment `Z` the IND-CCA oracle
advantage of the reduction through `cca2Filter` of the reduction of `Z` against the raw form of
`cca2ProtoSim`, when the key generation of `S` is `kg` of a uniform seed. -/
theorem cca2Proto_cca2 (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r))
    (kg : N.Val d.sk → PK × SK) (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
    (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
    (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
      S.enc (kg v).1 x w)
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg) (d₀ d₁ : F.D) :
    Indist (cca2Proto d d₀ d₁ true).sys (cca2Proto d d₀ d₁ false).sys fun _ Z =>
      indccaOracleAdvantage S ((cca2Filter pkMsg decMsg).simRed
        (((cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).toRaw SqExt.none).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := cca2ProtoSim_deduces d hskr pkMsg decMsg d₀ d₁ true _ le_rfl
  obtain ⟨_, hR⟩ := cca2ProtoSim_deduces d hskr pkMsg decMsg d₀ d₁ false _ le_rfl
  have h := crypto_rule (cca2Equiv d hskr (cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).budget)
    _ _ _ hL hR
  have hc : ∀ (o : CCA2Orc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) CCA2Orc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((cca2RawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) CCA2Orc.arity
      (⟨o, ix⟩ : (_ : CCA2Orc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) CCA2Orc.arity
      ((⟨o, ix⟩ : (_ : CCA2Orc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  exact DistC.mono (h ζ) fun Z => le_of_eq (cca2Equiv_adv d hskr S kg pkMsg decMsg hpk hdec
    henc hkg _ _
    (((cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).toRaw SqExt.none).isQueryBoundBy_reduction_zero
      _ hc Z)
    (by
      have hb := ((cca2ProtoSim (N := N) pkMsg decMsg d₀ d₁).toRaw
        SqExt.none).isQueryBound_reduction_budget Z
      rwa [SimProto.budget_toRaw] at hb))

end Rule

end CatCrypt.Crypto.SquirrelLogic

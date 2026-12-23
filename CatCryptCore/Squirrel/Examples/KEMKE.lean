/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Squirrel.CryptoRule.Games.XOR
public import CatCryptCore.Squirrel.Tactic.Attr

/-!
# KEM-based key exchange: real-or-random session keys

The key exchange of Boyd, Cliff, González Nieto and Paterson (ACISP 2008) from a key
encapsulation mechanism, in `m` sessions between an initiator with key seed `skI` and a
responder with key seed `skR`. Both public keys are published. In session `j` the initiator
encapsulates to the responder, `hencap(fpk(skR), r[j])`, and outputs the ciphertext; the
responder encapsulates to the initiator, `hencap(fpk(skI), r₂[j])`, and outputs the ciphertext;
the session key is the sum `K_I + K_R` of the two encapsulated keys in a finite group `K`, the
XOR of the two keys when `K` is a group of bit strings. The session keys are output.

The real protocol `kemke true` is equivalent to the protocol `kemkeX false`, whose session key
of session `j` is the random key `kk[j]`, with bound the sum over the sessions of the IND-CPA
advantages of the KEM against the explicit reductions `kemCpaRed` of the environment run
against the simulator `kemSim`. The proof is three steps: the `crypto` rule at the sides of
`kemCpaEquiv` at the call bound of the budget of `kemSim` (`crypto_rule_toRaw`; every key
encapsulated to the responder becomes the random key `kk[j]`), a rewriting by equal
values, and the `crypto` rule at the one-time-pad equivalence `xorEquiv` with the random keys as
pads, of advantage `0`.

## Main results

* `kNames`, `kFun` — the names and the function signature over a KEM given by its key
  generation `kg` of a seed and its encapsulation `ec` of coins.
* `proto`, `kemke`, `kemkeX` — the protocol with the encapsulations to the responder and the
  session keys as parameters; the protocol with the real (`kemke true`) or ideal
  (`kemke false`) encapsulations; the protocol with the session key `K_I + kk[j]`
  (`kemkeX true`) or `kk[j]` (`kemkeX false`).
* `kemSim`, `kemSim_deduces` — the simulator of the KEM step and its deduction on both sides.
* `xorSim`, `xorSim_replay`, `xorSim_stepPreP`, `xorSim_deduces` — the simulator of the
  one-time-pad step, the flag of an unused pad in the replayed state, the precondition at its
  calls and its deduction against the sides `xSide` of the slot specifications `xSpec`.
* `kemke_real_or_random` — the real protocol and the protocol with random session keys are
  equivalent with bound `∑ i < m, indcpaAdvantage S (kemCpaRed … ((kemSim kg ec).oprot.reduction
  Z) i)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Names and function symbols -/

/-- Name symbols: the key seeds of the responder and of the initiator, the coins of the
encapsulations to the responder and to the initiator, and the random keys. -/
inductive KSym
  | skR
  | skI
  | r
  | r₂
  | kk
  deriving DecidableEq

/-- The five name symbols. -/
instance KSym.fintype : Fintype KSym :=
  ⟨{.skR, .skI, .r, .r₂, .kk}, fun x => by cases x <;> simp⟩

/-- Index types: one key seed per party; coins and random keys per session. -/
abbrev kIdx (m : ℕ) : KSym → Type
  | .skR => Unit
  | .skI => Unit
  | .r => Fin m
  | .r₂ => Fin m
  | .kk => Fin m

/-- Value types: seeds in `V`, coins in `Rc`, keys in `K`. -/
abbrev kVal (V Rc K : Type) : KSym → Type
  | .skR => V
  | .skI => V
  | .r => Rc
  | .r₂ => Rc
  | .kk => K

/-- The index types are finite. -/
instance kIdx.fintype (m : ℕ) (s : KSym) : Fintype (kIdx m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance kIdx.decEq (m : ℕ) (s : KSym) : DecidableEq (kIdx m s) := by
  cases s <;> infer_instance

variable {m : ℕ} {V Rc K PK SK C : Type} [Fintype V] [Nonempty V] [Fintype Rc] [Nonempty Rc]
  [Fintype K] [Nonempty K] [AddGroup K]

/-- The value types are finite. -/
instance kVal.fintype (s : KSym) : Fintype (kVal V Rc K s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance kVal.nonempty (s : KSym) : Nonempty (kVal V Rc K s) := by
  cases s <;> infer_instance

/-- The random keys form the group `K`. -/
instance kVal.addGroup : AddGroup (kVal V Rc K KSym.kk) := ‹AddGroup K›

variable (m V Rc K) in
/-- The names of `m` sessions. -/
noncomputable abbrev kNames : NameSig where
  Sym := KSym
  Idx := kIdx m
  Val := kVal V Rc K

/-- Data of the messages: public keys, ciphertexts and keys. -/
inductive KDat (PK C K : Type)
  /-- A public key. -/
  | pk (p : PK)
  /-- A ciphertext. -/
  | ct (c : C)
  /-- A key. -/
  | key (k : K)

/-- Function symbols: the public key of a seed, and a random key name as a key. -/
inductive KFn
  | fpk
  | femb

/-- Hash symbols: encapsulation and the group operation on keys. -/
inductive KHs
  | encap
  | xor

/-- The key a message stands for: a key datum, or the value of a random key name. -/
def keyOf : Msg (kNames m V Rc K) (KDat PK C K) → Option K
  | .dat (.key a) => some a
  | .name KSym.kk w => some w
  | _ => none

variable (m V Rc K) in
/-- The function signature over the KEM of key generation `kg` and encapsulation `ec`:
`fpk(sk[v])` is the public key of `kg v`, `femb(kk[w])` is the key `w`,
`hencap(pk, r[w])` is the pair of the ciphertext and the key of `ec pk w`, and
`hxor(x, y)` is the sum of the keys `x` and `y` stand for. -/
noncomputable abbrev kFun (kg : V → PK × SK) (ec : PK → Rc → K × C) :
    FunSig (kNames m V Rc K) where
  D := KDat PK C K
  Fn := KFn
  Hs := KHs
  fn f x := match f, x with
    | .fpk, .name KSym.skR v => .dat (.pk (kg v).1)
    | .fpk, .name KSym.skI v => .dat (.pk (kg v).1)
    | .femb, .name KSym.kk w => .dat (.key w)
    | _, _ => .empty
  hash h x y := match h, x, y with
    | .encap, .dat (.pk p), .name KSym.r w => .pair (.dat (.ct (ec p w).2)) (.dat (.key (ec p w).1))
    | .encap, .dat (.pk p), .name KSym.r₂ w =>
      .pair (.dat (.ct (ec p w).2)) (.dat (.key (ec p w).1))
    | .encap, _, _ => .empty
    | .xor, x, y => match keyOf x, keyOf y with
      | some a, some b => .dat (.key (a + b))
      | _, _ => .empty

/-! ## The protocols -/

section Protocols

variable (kg : V → PK × SK) (ec : PK → Rc → K × C)

/-- Terms of the protocols. -/
abbrev KTm := STm (kNames m V Rc K) (kFun m V Rc K kg ec) Empty

/-- The message of a public key. -/
def pkMsg (p : PK) : SqMsg (kFun m V Rc K kg ec) := .dat (.pk p)

/-- The message of a ciphertext. -/
def cMsg (c : C) : SqMsg (kFun m V Rc K kg ec) := .dat (.ct c)

/-- The message of a key. -/
def kMsg (k : K) : SqMsg (kFun m V Rc K kg ec) := .dat (.key k)

/-- The encapsulation shapes of the encapsulations to the responder: the seed `skR`, the coins
`r[j]` and the random key `kk[j]` of the session `j`. -/
noncomputable abbrev spot : KemSpot (kNames m V Rc K) (kFun m V Rc K kg ec) :=
  ⟨KFn.fpk, KHs.encap, KFn.femb, KSym.skR, (), KSym.r, KSym.kk, fun j => j⟩

/-- The public key of the initiator, `fpk(skI)`. -/
noncomputable def pkI : KTm (m := m) kg ec := .fn KFn.fpk (.name KSym.skI ())

/-- The encapsulation of the session `j` to the initiator, `hencap(fpk(skI), r₂[j])`. -/
noncomputable def encI (j : Fin m) : KTm (m := m) kg ec :=
  .hash KHs.encap (pkI kg ec) (.name KSym.r₂ j)

/-- The actions: publication of the public keys, the messages of the initiator and of the
responder, and the session key. -/
inductive KAct
  | pub
  | init
  | resp
  | key
  deriving DecidableEq

/-- The four actions. -/
instance KAct.fintype : Fintype KAct :=
  ⟨{.pub, .init, .resp, .key}, fun x => by cases x <;> simp⟩

variable (m) in
/-- One publication; the other actions in every session. -/
abbrev kIx : KAct → Type
  | .pub => Unit
  | _ => Fin m

/-- The index types of the actions are finite. -/
instance kIx.fintype (m : ℕ) (a : KAct) : Fintype (kIx m a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance kIx.decEq (m : ℕ) (a : KAct) : DecidableEq (kIx m a) := by
  cases a <;> infer_instance

variable (m) in
/-- The actions of `m` sessions. -/
abbrev kActs : ActSig where
  Act := KAct
  Ix := kIx m

/-- The protocol with the encapsulation `E j` to the responder and the session key `key j` of
the session `j`: the public keys `⟨fpk(skI), fpk(skR)⟩`, the ciphertext `fst(E j)` of the
initiator, the ciphertext `fst(hencap(fpk(skI), r₂[j]))` of the responder, and the session
key. -/
noncomputable def proto (E key : Fin m → KTm (m := m) kg ec) :
    SqProto (kNames m V Rc K) (kFun m V Rc K kg ec) (kActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (pkI kg ec) (spot kg ec).pkT
    | .init => fun j => .fst (E j)
    | .resp => fun j => .fst (encI kg ec j)
    | .key => key
  dep _ _ _ _ := false

/-- The encapsulation to the responder of the session `j`: real, or with the random key
`kk[j]`. -/
noncomputable def encR (real : Bool) (j : Fin m) : KTm (m := m) kg ec :=
  if real then (spot kg ec).encT j else (spot kg ec).idealT j

/-- **The KEM-based key exchange**, with the real (`real = true`) or ideal encapsulations to
the responder: the session key is `hxor(K_I, K_R)` of the key `K_I` encapsulated to the
initiator and the key `K_R` encapsulated to the responder. -/
noncomputable def kemke (real : Bool) :
    SqProto (kNames m V Rc K) (kFun m V Rc K kg ec) (kActs m) :=
  proto kg ec (encR kg ec real) fun j =>
    .hash KHs.xor (.snd (encI kg ec j)) (.snd (encR kg ec real j))

/-- The protocol with the session key `hxor(K_I, kk[j])` (`b = true`) or the random key
`femb(kk[j])` (`b = false`), the templates of `xorEquiv` at the pad `kk[j]`. -/
noncomputable def kemkeX (b : Bool) :
    SqProto (kNames m V Rc K) (kFun m V Rc K kg ec) (kActs m) :=
  proto kg ec (fun j => (spot kg ec).encT j) fun j =>
    (xorTmpl KSym.kk KHs.xor KFn.femb b j).bind fun _ => .snd (encI kg ec j)

end Protocols

/-! ## The KEM step -/

section KEMStep

variable (kg : V → PK × SK) (ec : PK → Rc → K × C)

/-- The side `real` of the KEM equivalence at the encapsulations to the responder, at the call
bound `q`. -/
noncomputable abbrev kSide (real : Bool) (q : ℕ) :=
  kemSide (spot (m := m) kg ec) (by simp) (by simp) (by simp) real q

/-- The KEM equivalence at the encapsulations to the responder, at the call bound `q`. -/
noncomputable abbrev kemE (q : ℕ) :=
  kemCpaEquiv (spot (m := m) kg ec) (by simp) (by simp) (by simp) q

/-- The simulator of the KEM step: the public key of the responder and the encapsulations to
the responder are calls of `pk` and `encap`; the rest is computed from the names of the
initiator. -/
noncomputable def kemSim : SimProto (kemIface (N := kNames m V Rc K) KSym.r (pkMsg kg ec)
    (cMsg kg ec) (kMsg kg ec)) (kActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (.fn KFn.fpk (.name KSym.skI ())) (.call KemOrc.pk () Fin.elim0)
    | .init => fun j => .fst (.call KemOrc.encap j Fin.elim0)
    | .resp => fun j =>
        .fst (.hash KHs.encap (.fn KFn.fpk (.name KSym.skI ())) (.name KSym.r₂ j))
    | .key => fun j => .hash KHs.xor
        (.snd (.hash KHs.encap (.fn KFn.fpk (.name KSym.skI ())) (.name KSym.r₂ j)))
        (.snd (.call KemOrc.encap j Fin.elim0))
  dep _ _ _ _ := false

/-- The raw form of the simulator of the KEM step deduces `kemke real` against the side `real`
at the call bound of the budget of `kemSim`. -/
theorem kemSim_deduces (real : Bool) :
    ∃ Inv, ((kemSim (m := m) kg ec).toRaw SqExt.none).Deduces
      (kSide kg ec real (kemSim (m := m) kg ec).budget) (kemke kg ec real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kemSpec (spot (m := m) kg ec) (by simp) (by simp)
    (by simp) real (kemSim (m := m) kg ec).budget) (fun _ => (kemSim (m := m) kg ec).budget)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_
    (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw]
    rfl
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    cases a <;> simp [kemSim, SimProto.toRaw, DTm.toRaw, DTm.PrevFree]
  · intro a i
    rfl
  · intro a i
    cases a <;> cases real <;> rfl
  · intro a i
    cases a <;> simp [kemSim, SimProto.toRaw, DTm.toRaw, DTm.SimNames, EquivSide.ofTmpl,
      SlotSpec.lens, nameLens, kemSpec, kemNames]
  · rintro ν h ⟨a, i, inp⟩ _ _
    cases a
    · exact ⟨trivial, fun _ => ⟨trivial, trivial, trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
    · exact ⟨trivial, fun _ => ⟨⟨trivial, trivial⟩, trivial, trivial, rfl⟩⟩

/-- **The ideal encapsulations, cleaned.** The protocol with the ideal encapsulations to the
responder and the protocol whose session key is `hxor(K_I, kk[j])` have the same values. -/
theorem kemke_false_equiv :
    Indist (kemke (m := m) kg ec false).sys (kemkeX kg ec true).sys fun _ _ => 0 := by
  intro ζ
  have h : (view (kemke (m := m) kg ec false).sys : Strat ζ (SqEv _ _) (SqOut _) → SPComp ζ) =
      view (kemkeX kg ec true).sys :=
    funext <| SqProto.view_sys_eq_of_vals (P := kemke (m := m) kg ec false)
      (Q := kemkeX kg ec true) (fun _ _ _ _ => rfl) (fun ν a i inp => by cases a <;> rfl) rfl
  rw [h]
  exact DistC.refl _

end KEMStep

/-! ## The one-time-pad step -/

section XORStep

variable (kg : V → PK × SK) (ec : PK → Rc → K × C)

/-- The key a message stands for, `0` for a message that stands for no key. -/
def kDec (x : SqMsg (kFun m V Rc K kg ec)) : K := (keyOf x).getD 0

/-- The slot specification of the side `b` of the one-time-pad equivalence with the random keys
`kk[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xSpec (b : Bool) (q : ℕ) :=
  xorSpec (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk KHs.xor KFn.femb
    (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The side `b` of the one-time-pad equivalence with the random keys `kk[j]` as pads, at the
call bound `q`. -/
noncomputable abbrev xSide (b : Bool) (q : ℕ) :=
  xorSide (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk KHs.xor KFn.femb
    (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The one-time-pad equivalence with the random keys `kk[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xE (q : ℕ) :=
  xorEquiv (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk KHs.xor KFn.femb
    (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) q

/-- The simulator of the one-time-pad step: the session key of the session `j` is the call of
`xor` at the offset `j` on the key encapsulated to the initiator; the rest is computed. -/
noncomputable def xorSim : SimProto (xorIface (N := kNames m V Rc K) KSym.kk (kDec kg ec)
    KDat.key) (kActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ =>
        .pair (.fn KFn.fpk (.name KSym.skI ())) (.fn KFn.fpk (.name KSym.skR ()))
    | .init => fun j =>
        .fst (.hash KHs.encap (.fn KFn.fpk (.name KSym.skR ())) (.name KSym.r j))
    | .resp => fun j =>
        .fst (.hash KHs.encap (.fn KFn.fpk (.name KSym.skI ())) (.name KSym.r₂ j))
    | .key => fun j => .call () j fun _ =>
        .snd (.hash KHs.encap (.fn KFn.fpk (.name KSym.skI ())) (.name KSym.r₂ j))
  dep _ _ _ _ := false

/-- The signature extension of the one-time-pad step: the decoding of a message to a key. -/
noncomputable abbrev xExt :=
  xorExt (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk (kDec kg ec) KDat.key

/-- Before the session key of the session `j`, the flag of the pad `kk[j]` holds `false` in the
replayed state of the raw form of `xorSim` against the side `b` at the call bound `q`. -/
theorem xorSim_replay (b : Bool) (q : ℕ) (ν : NameVal (kNames m V Rc K)) (j : Fin m) :
    ∀ h : SqHist (kFun m V Rc K kg ec) (kActs m),
      (⟨KAct.key, j⟩ : (a : KAct) × kIx m a) ∉ h.map Entry.key →
      (xSpec kg ec b q).cellsOf (fun _ => q) (fun _ => 0)
          (((xorSim kg ec).toRaw (xExt kg ec)).replay (xSide kg ec b q) ν h) (offNum j) =
        msgVal (.bool false)
  | [], _ => xorSpec_initMem_cell (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk
      KHs.xor KFn.femb (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q _ j
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := xorSim_replay b q ν j h hx.2
    have hcells : ∀ k s (i : Fin m) args, i ≠ j →
        (xSpec kg ec b q).cellsOf (fun _ => q) (fun _ => 0)
          ((xSpec kg ec b q).next (fun _ => q) (fun _ => 0) k s () i args) (offNum j) =
        (xSpec kg ec b q).cellsOf (fun _ => q) (fun _ => 0) s (offNum j) := by
      intro k s i args hi
      rw [xorSpec_cellsOf_next (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk
        KHs.xor KFn.femb (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _ _
        b q k s i args]
      split
      · exact Function.update_of_ne (fun h' => hi ((Fintype.equivFin _).injective
          (Fin.ext h'.symm))) _ _
      · rfl
    rw [SimProto.replay]
    unfold SimProto.stepPost
    rcases x with ⟨a, i, inp, ex, o⟩
    cases a with
    | key =>
      have hij : i ≠ j := fun h' => hx.1 (by subst h'; rfl)
      split
      · simp only [SimProto.toRaw, DTm.toRaw, xorSim, DTm.post, DTm.postSeq]
        exact (hcells _ _ i _ hij).trans ih
      · exact ih
    | _ => split <;> exact ih

/-- Every enabled activation of `kemkeX b` meets the user precondition of the side `b` at the
call bound `q` at the calls of the raw form of `xorSim`, from the replayed state: the flag of
the pad of its session holds `false`. -/
@[sq_equiv]
theorem xorSim_stepPreP (b : Bool) (q : ℕ) (ν : NameVal (kNames m V Rc K))
    (h : SqHist (kFun m V Rc K kg ec) (kActs m)) (e : SqEv (kFun m V Rc K kg ec) (kActs m))
    (hen : (kemkeX kg ec b).Enabled h e.act e.ix) :
    ((xorSim kg ec).toRaw (xExt kg ec)).StepPreP (xSide kg ec b q)
      ((xSpec kg ec b q).preU (fun _ => q) (fun _ => 0)) ν h e := by
  rcases e with ⟨a, i, inp⟩
  cases a with
  | key =>
    have hr := xorSim_replay kg ec b q ν i h hen.1
    refine ⟨trivial, fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨_, rfl⟩, ?_⟩⟩
    exact (xorSpec_cond_eval (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk
      KHs.xor KFn.femb (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b
      _ i _ _).2
      ((congrArg (fun c => asMsg (c (offNum i)))
        ((xSpec kg ec b q).callMem_cell _ _ _ _)).trans (congrArg asMsg hr))
  | _ => exact ⟨trivial, fun _ => by simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.PreP]⟩

/-- The raw form of the simulator of the one-time-pad step deduces `kemkeX b` against the side
`b` at the call bound of the budget of `xorSim`. -/
theorem xorSim_deduces (b : Bool) :
    ∃ Inv, ((xorSim (m := m) kg ec).toRaw (xExt kg ec)).Deduces
      (xSide kg ec b (xorSim (m := m) kg ec).budget) (kemkeX kg ec b) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (xSpec kg ec b (xorSim (m := m) kg ec).budget)
    (fun _ => (xorSim (m := m) kg ec).budget) (fun _ => 0) (fun _ => le_rfl) _ _
    (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw]
    rfl
  · intro o ix ν inp ρ
    cases b <;> rfl
  · intro a i
    cases a <;> simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.PrevFree]
  · intro a i
    rfl
  · intro a i
    cases a <;> cases b <;> rfl
  · intro a i
    cases a <;> simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.SimNames, EquivSide.ofTmpl,
      SlotSpec.lens, nameLens, xSpec, xorSpec, mem_prfNames (N := kNames m V Rc K)]
  · exact fun ν h e _ hen => xorSim_stepPreP kg ec b _ ν h e hen

end XORStep

/-! ## Real-or-random session keys -/

/-- **Real-or-random session keys of the KEM-based key exchange.** The protocol with the real
session keys `hxor(K_I, K_R)` and the protocol whose session keys are the random keys `kk[j]`
are equivalent with bound, at the environment `Z`, the sum over the `m` sessions of the IND-CPA
advantages of the KEM `S` against the reductions `kemCpaRed` of the hybrid steps, run on the
reduction of `Z` against the simulator `kemSim`. The one-time-pad step adds `0`. -/
theorem kemke_real_or_random (kg : V → PK × SK) (ec : PK → Rc → K × C)
    (S : KEM.Games.Scheme PK SK K C) (hkg : S.keygen = (PMF.uniformFintype V).map kg)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype Rc).map (ec pk)) :
    Indist (kemke (m := m) kg ec true).sys (kemkeX kg ec false).sys fun _ Z =>
      ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
        (kemCpaRed ec (fun j : Fin m => j) ((kemSim kg ec).oprot.reduction Z) i) := by
  obtain ⟨_, hL⟩ := kemSim_deduces (m := m) kg ec true
  obtain ⟨_, hR⟩ := kemSim_deduces (m := m) kg ec false
  have h1 := crypto_rule_toRaw SqExt.none (kSide kg ec true (kemSim (m := m) kg ec).budget)
    (kSide kg ec false (kemSim (m := m) kg ec).budget) _ _ (kemSim kg ec) hL hR
    (fun B => KeyedGame.advantage (kemHybGame (fun v => (kg v).1) ec (spot (m := m) kg ec).jk 0)
      (kemHybGame (fun v => (kg v).1) ec (spot (m := m) kg ec).jk
        (Fintype.card (kIdx m KSym.r)))
      B) fun B hB => ?_
  swap
  · have hc : B.cap (fun _ => (kemSim (m := m) kg ec).budget) Prod.fst [] = B :=
      OracleAdv.cap_eq_of_isQueryBound [] hB fun _ => le_rfl
    unfold KeyedGame.advantage
    rw [accept_kemSide (spot (m := m) kg ec) (by simp) (by simp) (by simp) kg ec (pkMsg kg ec)
        (cMsg kg ec) (kMsg kg ec) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
      accept_kemSide (spot (m := m) kg ec) (by simp) (by simp) (by simp) kg ec (pkMsg kg ec)
        (cMsg kg ec) (kMsg kg ec) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl), hc,
      GameIface.subst_rawImpl]
    rfl
  obtain ⟨_, hXL⟩ := xorSim_deduces (m := m) kg ec true
  obtain ⟨_, hXR⟩ := xorSim_deduces (m := m) kg ec false
  have h3 := crypto_rule (xE (m := m) kg ec (xorSim (m := m) kg ec).budget) _ _ _ hXL hXR
  have h := (h1.trans (kemke_false_equiv kg ec)).trans h3
  have hc : ∀ (o : Unit) (ix : Fin m) (ms : Fin 1 → SqMsg (kFun m V Rc K kg ec)),
      (fun y => if wfSlot (xExt (m := m) kg ec) (fun _ : Unit => 1) y = none then 1 else 0)
        (((xorIface KSym.kk (kDec kg ec) KDat.key).toRaw (xExt (m := m) kg ec)).query o ix
          ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (xExt (m := m) kg ec) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × Fin m) ms
    change (if wfSlot (xExt (m := m) kg ec) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × Fin m), SlotSpec.argVals (xExt (m := m) kg ec) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  have hk := advantage_kemHybGame_le S kg hkg ec henc (spot (m := m) kg ec).jk (fun _ _ h => h)
    ((kemSim kg ec).oprot.reduction Z)
  have hq := ((xorSim kg ec).toRaw (xExt (m := m) kg ec)).isQueryBound_reduction_budget Z
  rw [SimProto.budget_toRaw] at hq
  have hx := xorEquiv_adv (N := kNames m V Rc K) (F := kFun m V Rc K kg ec) KSym.kk KHs.xor
    KFn.femb (kDec kg ec) KDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (xorSim (m := m) kg ec).budget
    (((xorSim kg ec).toRaw (xExt (m := m) kg ec)).oprot.reduction Z)
    (((xorSim kg ec).toRaw (xExt (m := m) kg ec)).isQueryBoundBy_reduction_zero _ hc Z) hq
  beta_reduce
  refine (add_le_add (add_le_add hk le_rfl) hx.le).trans (le_of_eq ?_)
  simp

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMKE

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Squirrel.CryptoRule.Games.XOR
public import CatCryptCore.Squirrel.Quantum
public import CatCryptCore.Squirrel.Tactic.Attr

/-!
# The XOR combiner of two KEMs: CPA robustness

The XOR combiner of Giacon, Heuer and Poettering (PKC 2018, "KEM Combiners") of a first KEM
`(kg₁, ec₁)` and a second KEM `(kg₂, ec₂)` with keys in a finite group `K`: the public key is the
pair of the two public keys, the encapsulation of session `j` is the pair of the ciphertexts of
`hencap₁(fpk₁(sk₁), r₁[j])` and `hencap₂(fpk₂(sk₂), r₂[j])`, and the shared key is the sum
`K₂ + K₁` of the two encapsulated keys, their XOR when `K` is a group of bit strings. The second
KEM is broken: its key seed and its coins are output. This is the case study
`bikem/biKEM_from_KEM_xor_cpa.sp` of Baelde, Dallon, Delaune, Jacomme and Koutsos, "Robust
Logical Foundations for Mechanizing Post-Quantum Cryptography in Squirrel" (CCS 2026), for `m`
sessions.

The real combiner `comb true` is equivalent to the protocol `combX false`, whose shared key of
session `j` is the random key `kk[j]`, with bound the sum over the sessions of the IND-CPA
advantages of the first KEM against the reductions `kemCpaRed` of the environment run against the
simulator `kemSim`. The proof is the `crypto` rule at the KEM equivalence `kemCpaEquiv` of the
first KEM, a rewriting by equal values, and the `crypto` rule at the one-time-pad equivalence
`xorEquiv`, of advantage `0`. The bound holds against quantum environments with a classical
interface at their behavioral environments (`comb_real_or_random_quantum`).

## Main results

* `cNames`, `cFun` — the names and the function signature of the two KEMs.
* `proto`, `comb`, `combX` — the combiner with the first encapsulations and the shared keys as
  parameters, the combiner with real or ideal first encapsulations, and the combiner with shared
  key `K₂ + kk[j]` or `kk[j]`.
* `kemSim`, `xorSim` — the simulators of the KEM step and of the one-time-pad step.
* `comb_real_or_random` — the classical bound.
* `comb_real_or_random_quantum` — the bound against quantum environments.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXor

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Names and function symbols -/

/-- Name symbols: the key seeds of the two KEMs, their coins, and the random keys. -/
inductive CSym
  | sk₁
  | sk₂
  | r₁
  | r₂
  | kk
  deriving DecidableEq

/-- The five name symbols. -/
instance CSym.fintype : Fintype CSym :=
  ⟨{.sk₁, .sk₂, .r₁, .r₂, .kk}, fun x => by cases x <;> simp⟩

/-- Index types: one key seed per KEM; coins and random keys per session. -/
abbrev cIdx (m : ℕ) : CSym → Type
  | .sk₁ => Unit
  | .sk₂ => Unit
  | .r₁ => Fin m
  | .r₂ => Fin m
  | .kk => Fin m

/-- Value types: seeds in `V₁`, `V₂`, coins in `R₁`, `R₂`, keys in `K`. -/
abbrev cVal (V₁ V₂ R₁ R₂ K : Type) : CSym → Type
  | .sk₁ => V₁
  | .sk₂ => V₂
  | .r₁ => R₁
  | .r₂ => R₂
  | .kk => K

/-- The index types are finite. -/
instance cIdx.fintype (m : ℕ) (s : CSym) : Fintype (cIdx m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance cIdx.decEq (m : ℕ) (s : CSym) : DecidableEq (cIdx m s) := by
  cases s <;> infer_instance

variable {m : ℕ} {V₁ V₂ R₁ R₂ K PK₁ SK₁ C₁ PK₂ SK₂ C₂ : Type} [Fintype V₁] [Nonempty V₁]
  [Fintype V₂] [Nonempty V₂] [Fintype R₁] [Nonempty R₁] [Fintype R₂] [Nonempty R₂]
  [Fintype K] [Nonempty K] [AddGroup K]

/-- The value types are finite. -/
instance cVal.fintype (s : CSym) : Fintype (cVal V₁ V₂ R₁ R₂ K s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance cVal.nonempty (s : CSym) : Nonempty (cVal V₁ V₂ R₁ R₂ K s) := by
  cases s <;> infer_instance

/-- The random keys form the group `K`. -/
instance cVal.addGroup : AddGroup (cVal V₁ V₂ R₁ R₂ K CSym.kk) := ‹AddGroup K›

variable (m V₁ V₂ R₁ R₂ K) in
/-- The names of `m` sessions. -/
noncomputable abbrev cNames : NameSig where
  Sym := CSym
  Idx := cIdx m
  Val := cVal V₁ V₂ R₁ R₂ K

/-- Data of the messages: public keys and ciphertexts of both KEMs, and keys. -/
inductive CDat (PK₁ C₁ PK₂ C₂ K : Type)
  /-- A public key of the first KEM. -/
  | pk₁ (p : PK₁)
  /-- A public key of the second KEM. -/
  | pk₂ (p : PK₂)
  /-- A ciphertext of the first KEM. -/
  | ct₁ (c : C₁)
  /-- A ciphertext of the second KEM. -/
  | ct₂ (c : C₂)
  /-- A key. -/
  | key (k : K)

/-- Function symbols: the public keys of the seeds, and a random key name as a key. -/
inductive CFn
  | fpk₁
  | fpk₂
  | femb

/-- Hash symbols: the two encapsulations and the group operation on keys. -/
inductive CHs
  | encap₁
  | encap₂
  | xor

/-- The key a message stands for: a key datum, or the value of a random key name. -/
def keyOf : Msg (cNames m V₁ V₂ R₁ R₂ K) (CDat PK₁ C₁ PK₂ C₂ K) → Option K
  | .dat (.key a) => some a
  | .name CSym.kk w => some w
  | _ => none

variable (m V₁ V₂ R₁ R₂ K) in
/-- The function signature over the KEMs `(kg₁, ec₁)` and `(kg₂, ec₂)`: `fpkᵢ(skᵢ[v])` is the
public key of `kgᵢ v`, `femb(kk[w])` is the key `w`, `hencapᵢ(pk, rᵢ[w])` is the pair of the
ciphertext and the key of `ecᵢ pk w`, and `hxor(x, y)` is the sum of the keys `x` and `y` stand
for. -/
noncomputable abbrev cFun (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁)
    (kg₂ : V₂ → PK₂ × SK₂) (ec₂ : PK₂ → R₂ → K × C₂) : FunSig (cNames m V₁ V₂ R₁ R₂ K) where
  D := CDat PK₁ C₁ PK₂ C₂ K
  Fn := CFn
  Hs := CHs
  fn f x := match f, x with
    | .fpk₁, .name CSym.sk₁ v => .dat (.pk₁ (kg₁ v).1)
    | .fpk₂, .name CSym.sk₂ v => .dat (.pk₂ (kg₂ v).1)
    | .femb, .name CSym.kk w => .dat (.key w)
    | _, _ => .empty
  hash h x y := match h, x, y with
    | .encap₁, .dat (.pk₁ p), .name CSym.r₁ w =>
      .pair (.dat (.ct₁ (ec₁ p w).2)) (.dat (.key (ec₁ p w).1))
    | .encap₂, .dat (.pk₂ p), .name CSym.r₂ w =>
      .pair (.dat (.ct₂ (ec₂ p w).2)) (.dat (.key (ec₂ p w).1))
    | .encap₁, _, _ => .empty
    | .encap₂, _, _ => .empty
    | .xor, x, y => match keyOf x, keyOf y with
      | some a, some b => .dat (.key (a + b))
      | _, _ => .empty

/-! ## The protocols -/

section Protocols

variable (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁) (kg₂ : V₂ → PK₂ × SK₂)
  (ec₂ : PK₂ → R₂ → K × C₂)

/-- Terms of the protocols. -/
abbrev CTm := STm (cNames m V₁ V₂ R₁ R₂ K) (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) Empty

/-- The message of a public key of the first KEM. -/
def pkMsg (p : PK₁) : SqMsg (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) := .dat (.pk₁ p)

/-- The message of a ciphertext of the first KEM. -/
def cMsg (c : C₁) : SqMsg (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) := .dat (.ct₁ c)

/-- The message of a key. -/
def kMsg (k : K) : SqMsg (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) := .dat (.key k)

/-- The encapsulation shapes of the first KEM: the seed `sk₁`, the coins `r₁[j]` and the random
key `kk[j]` of the session `j`. -/
noncomputable abbrev spot :
    KemSpot (cNames m V₁ V₂ R₁ R₂ K) (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) :=
  ⟨CFn.fpk₁, CHs.encap₁, CFn.femb, CSym.sk₁, (), CSym.r₁, CSym.kk, fun j => j⟩

/-- The public key of the second KEM, `fpk₂(sk₂)`. -/
noncomputable def pk₂T : CTm (m := m) kg₁ ec₁ kg₂ ec₂ := .fn CFn.fpk₂ (.name CSym.sk₂ ())

/-- The encapsulation of the session `j` of the second KEM, `hencap₂(fpk₂(sk₂), r₂[j])`. -/
noncomputable def enc₂ (j : Fin m) : CTm (m := m) kg₁ ec₁ kg₂ ec₂ :=
  .hash CHs.encap₂ (pk₂T kg₁ ec₁ kg₂ ec₂) (.name CSym.r₂ j)

/-- The actions: publication of the public keys, the encapsulation of a session, and the
corruption of the second KEM in a session. -/
inductive CAct
  | pub
  | encap
  | brk
  deriving DecidableEq

/-- The three actions. -/
instance CAct.fintype : Fintype CAct :=
  ⟨{.pub, .encap, .brk}, fun x => by cases x <;> simp⟩

variable (m) in
/-- One publication; the other actions in every session. -/
abbrev cIx : CAct → Type
  | .pub => Unit
  | _ => Fin m

/-- The index types of the actions are finite. -/
instance cIx.fintype (m : ℕ) (a : CAct) : Fintype (cIx m a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance cIx.decEq (m : ℕ) (a : CAct) : DecidableEq (cIx m a) := by
  cases a <;> infer_instance

variable (m) in
/-- The actions of `m` sessions. -/
abbrev cActs : ActSig where
  Act := CAct
  Ix := cIx m

/-- The combiner with the first encapsulation `E j` and the shared key `key j` of the session
`j`: the public keys `⟨fpk₁(sk₁), fpk₂(sk₂)⟩`, the encapsulation
`⟨⟨fst(E j), fst(hencap₂(fpk₂(sk₂), r₂[j]))⟩, key j⟩`, and the corruption `⟨sk₂, r₂[j]⟩` of the
second KEM. -/
noncomputable def proto (E key : Fin m → CTm (m := m) kg₁ ec₁ kg₂ ec₂) :
    SqProto (cNames m V₁ V₂ R₁ R₂ K) (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (spot kg₁ ec₁ kg₂ ec₂).pkT (pk₂T kg₁ ec₁ kg₂ ec₂)
    | .encap => fun j => .pair (.pair (.fst (E j)) (.fst (enc₂ kg₁ ec₁ kg₂ ec₂ j))) (key j)
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The first encapsulation of the session `j`: real, or with the random key `kk[j]`. -/
noncomputable def enc₁ (real : Bool) (j : Fin m) : CTm (m := m) kg₁ ec₁ kg₂ ec₂ :=
  if real then (spot kg₁ ec₁ kg₂ ec₂).encT j else (spot kg₁ ec₁ kg₂ ec₂).idealT j

/-- **The XOR combiner**, with the real (`real = true`) or ideal first encapsulations: the shared
key is `hxor(K₂, K₁)` of the two encapsulated keys. -/
noncomputable def comb (real : Bool) :
    SqProto (cNames m V₁ V₂ R₁ R₂ K) (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m) :=
  proto kg₁ ec₁ kg₂ ec₂ (enc₁ kg₁ ec₁ kg₂ ec₂ real) fun j =>
    .hash CHs.xor (.snd (enc₂ kg₁ ec₁ kg₂ ec₂ j)) (.snd (enc₁ kg₁ ec₁ kg₂ ec₂ real j))

/-- The combiner with the shared key `hxor(K₂, kk[j])` (`b = true`) or the random key
`femb(kk[j])` (`b = false`), the templates of `xorEquiv` at the pad `kk[j]`. -/
noncomputable def combX (b : Bool) :
    SqProto (cNames m V₁ V₂ R₁ R₂ K) (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m) :=
  proto kg₁ ec₁ kg₂ ec₂ (fun j => (spot kg₁ ec₁ kg₂ ec₂).encT j) fun j =>
    (xorTmpl CSym.kk CHs.xor CFn.femb b j).bind fun _ => .snd (enc₂ kg₁ ec₁ kg₂ ec₂ j)

end Protocols

/-! ## The KEM step -/

section KEMStep

variable (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁) (kg₂ : V₂ → PK₂ × SK₂)
  (ec₂ : PK₂ → R₂ → K × C₂)

/-- The side `real` of the KEM equivalence of the first KEM, at the call bound `q`. -/
noncomputable abbrev kSide (real : Bool) (q : ℕ) :=
  kemSide (spot (m := m) kg₁ ec₁ kg₂ ec₂) (by simp) (by simp) (by simp) real q

/-- The encapsulation of the second KEM as a simulator term. -/
noncomputable abbrev enc₂D {I : GameIface (cNames m V₁ V₂ R₁ R₂ K)
    (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂)} (j : Fin m) : DTm I (cActs m) :=
  .hash CHs.encap₂ (.fn CFn.fpk₂ (.name CSym.sk₂ ())) (.name CSym.r₂ j)

/-- The simulator of the KEM step: the public key and the encapsulations of the first KEM are
calls of `pk` and `encap`; the rest is computed from the names of the second KEM. -/
noncomputable def kemSim : SimProto (kemIface (N := cNames m V₁ V₂ R₁ R₂ K) CSym.r₁
    (pkMsg kg₁ ec₁ kg₂ ec₂) (cMsg kg₁ ec₁ kg₂ ec₂) (kMsg kg₁ ec₁ kg₂ ec₂)) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (.call KemOrc.pk () Fin.elim0) (.fn CFn.fpk₂ (.name CSym.sk₂ ()))
    | .encap => fun j => .pair
        (.pair (.fst (.call KemOrc.encap j Fin.elim0)) (.fst (enc₂D kg₁ ec₁ kg₂ ec₂ j)))
        (.hash CHs.xor (.snd (enc₂D kg₁ ec₁ kg₂ ec₂ j)) (.snd (.call KemOrc.encap j Fin.elim0)))
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The raw form of the simulator of the KEM step deduces `comb real` against the side `real`
at the call bound of the budget of `kemSim`. -/
theorem kemSim_deduces (real : Bool) :
    ∃ Inv, ((kemSim (m := m) kg₁ ec₁ kg₂ ec₂).toRaw SqExt.none).Deduces
      (kSide kg₁ ec₁ kg₂ ec₂ real (kemSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
      (comb kg₁ ec₁ kg₂ ec₂ real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kemSpec (spot (m := m) kg₁ ec₁ kg₂ ec₂) (by simp)
    (by simp) (by simp) real (kemSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
    (fun _ => (kemSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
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
    · exact ⟨trivial, fun _ => ⟨⟨trivial, trivial, rfl⟩, trivial⟩⟩
    · exact ⟨trivial, fun _ =>
        ⟨⟨⟨trivial, trivial, rfl⟩, trivial, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩

/-- **The ideal first encapsulations, cleaned.** The combiner with the ideal first
encapsulations and the combiner whose shared key is `hxor(K₂, kk[j])` have the same values. -/
theorem comb_false_equiv :
    Indist (comb (m := m) kg₁ ec₁ kg₂ ec₂ false).sys (combX kg₁ ec₁ kg₂ ec₂ true).sys
      fun _ _ => 0 := by
  intro ζ
  have h : (view (comb (m := m) kg₁ ec₁ kg₂ ec₂ false).sys :
      Strat ζ (SqEv _ _) (SqOut _) → SPComp ζ) = view (combX kg₁ ec₁ kg₂ ec₂ true).sys :=
    funext <| SqProto.view_sys_eq_of_vals (P := comb (m := m) kg₁ ec₁ kg₂ ec₂ false)
      (Q := combX kg₁ ec₁ kg₂ ec₂ true) (fun _ _ _ _ => rfl)
      (fun ν a i inp => by cases a <;> rfl) rfl
  rw [h]
  exact DistC.refl _

end KEMStep

/-! ## The one-time-pad step -/

section XORStep

variable (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁) (kg₂ : V₂ → PK₂ × SK₂)
  (ec₂ : PK₂ → R₂ → K × C₂)

/-- The key a message stands for, `0` for a message that stands for no key. -/
def kDec (x : SqMsg (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂)) : K := (keyOf x).getD 0

/-- The slot specification of the side `b` of the one-time-pad equivalence with the random keys
`kk[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xSpec (b : Bool) (q : ℕ) :=
  xorSpec (N := cNames m V₁ V₂ R₁ R₂ K) (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk
    CHs.xor CFn.femb (kDec kg₁ ec₁ kg₂ ec₂) CDat.key (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) b q

/-- The side `b` of the one-time-pad equivalence with the random keys `kk[j]` as pads, at the
call bound `q`. -/
noncomputable abbrev xSide (b : Bool) (q : ℕ) :=
  xorSide (N := cNames m V₁ V₂ R₁ R₂ K) (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk
    CHs.xor CFn.femb (kDec kg₁ ec₁ kg₂ ec₂) CDat.key (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) b q

/-- The one-time-pad equivalence with the random keys `kk[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xE (q : ℕ) :=
  xorEquiv (N := cNames m V₁ V₂ R₁ R₂ K) (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk
    CHs.xor CFn.femb (kDec kg₁ ec₁ kg₂ ec₂) CDat.key (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) q

/-- The simulator of the one-time-pad step: the shared key of the session `j` is the call of
`xor` at the offset `j` on the key of the second KEM; the rest is computed. -/
noncomputable def xorSim : SimProto (xorIface (N := cNames m V₁ V₂ R₁ R₂ K) CSym.kk
    (kDec kg₁ ec₁ kg₂ ec₂) CDat.key) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ =>
        .pair (.fn CFn.fpk₁ (.name CSym.sk₁ ())) (.fn CFn.fpk₂ (.name CSym.sk₂ ()))
    | .encap => fun j => .pair
        (.pair (.fst (.hash CHs.encap₁ (.fn CFn.fpk₁ (.name CSym.sk₁ ())) (.name CSym.r₁ j)))
          (.fst (enc₂D kg₁ ec₁ kg₂ ec₂ j)))
        (.call () j fun _ => .snd (enc₂D kg₁ ec₁ kg₂ ec₂ j))
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The signature extension of the one-time-pad step: the decoding of a message to a key. -/
noncomputable abbrev xExt :=
  xorExt (N := cNames m V₁ V₂ R₁ R₂ K) (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk
    (kDec kg₁ ec₁ kg₂ ec₂) CDat.key

/-- Before the encapsulation of the session `j`, the flag of the pad `kk[j]` holds `false` in the
replayed state of the raw form of `xorSim` against the side `b` at the call bound `q`. -/
theorem xorSim_replay (b : Bool) (q : ℕ) (ν : NameVal (cNames m V₁ V₂ R₁ R₂ K)) (j : Fin m) :
    ∀ h : SqHist (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m),
      (⟨CAct.encap, j⟩ : (a : CAct) × cIx m a) ∉ h.map Entry.key →
      (xSpec kg₁ ec₁ kg₂ ec₂ b q).cellsOf (fun _ => q) (fun _ => 0)
          (((xorSim kg₁ ec₁ kg₂ ec₂).toRaw (xExt kg₁ ec₁ kg₂ ec₂)).replay
            (xSide kg₁ ec₁ kg₂ ec₂ b q) ν h) (offNum j) =
        msgVal (.bool false)
  | [], _ => xorSpec_initMem_cell (N := cNames m V₁ V₂ R₁ R₂ K)
      (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk CHs.xor CFn.femb
      (kDec kg₁ ec₁ kg₂ ec₂) CDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q _ j
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := xorSim_replay b q ν j h hx.2
    have hcells : ∀ k s (i : Fin m) args, i ≠ j →
        (xSpec kg₁ ec₁ kg₂ ec₂ b q).cellsOf (fun _ => q) (fun _ => 0)
          ((xSpec kg₁ ec₁ kg₂ ec₂ b q).next (fun _ => q) (fun _ => 0) k s () i args)
            (offNum j) =
        (xSpec kg₁ ec₁ kg₂ ec₂ b q).cellsOf (fun _ => q) (fun _ => 0) s (offNum j) := by
      intro k s i args hi
      rw [xorSpec_cellsOf_next (N := cNames m V₁ V₂ R₁ R₂ K)
        (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk CHs.xor CFn.femb
        (kDec kg₁ ec₁ kg₂ ec₂) CDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _ _
        b q k s i args]
      split
      · exact Function.update_of_ne (fun h' => hi ((Fintype.equivFin _).injective
          (Fin.ext h'.symm))) _ _
      · rfl
    rw [SimProto.replay]
    unfold SimProto.stepPost
    rcases x with ⟨a, i, inp, ex, o⟩
    cases a with
    | encap =>
      have hij : i ≠ j := fun h' => hx.1 (by subst h'; rfl)
      split
      · simp only [SimProto.toRaw, DTm.toRaw, xorSim, DTm.post, DTm.postSeq]
        exact (hcells _ _ i _ hij).trans ih
      · exact ih
    | _ => split <;> exact ih

/-- Every enabled activation of `combX b` meets the user precondition of the side `b` at the
call bound `q` at the calls of the raw form of `xorSim`, from the replayed state: the flag of
the pad of its session holds `false`. -/
theorem xorSim_stepPreP (b : Bool) (q : ℕ) (ν : NameVal (cNames m V₁ V₂ R₁ R₂ K))
    (h : SqHist (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m))
    (e : SqEv (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m))
    (hen : (combX kg₁ ec₁ kg₂ ec₂ b).Enabled h e.act e.ix) :
    ((xorSim kg₁ ec₁ kg₂ ec₂).toRaw (xExt kg₁ ec₁ kg₂ ec₂)).StepPreP (xSide kg₁ ec₁ kg₂ ec₂ b q)
      ((xSpec kg₁ ec₁ kg₂ ec₂ b q).preU (fun _ => q) (fun _ => 0)) ν h e := by
  rcases e with ⟨a, i, inp⟩
  cases a with
  | encap =>
    have hr := xorSim_replay kg₁ ec₁ kg₂ ec₂ b q ν i h hen.1
    refine ⟨trivial, fun _ => ⟨⟨⟨trivial, trivial⟩, trivial, trivial⟩,
      ⟨⟨trivial, trivial⟩, trivial⟩, ⟨_, rfl⟩, ?_⟩⟩
    exact (xorSpec_cond_eval (N := cNames m V₁ V₂ R₁ R₂ K)
      (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk CHs.xor CFn.femb
      (kDec kg₁ ec₁ kg₂ ec₂) CDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b
      _ i _ _).2
      ((congrArg (fun c => asMsg (c (offNum i)))
        ((xSpec kg₁ ec₁ kg₂ ec₂ b q).callMem_cell _ _ _ _)).trans (congrArg asMsg hr))
  | _ => exact ⟨trivial, fun _ => by simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.PreP]⟩

/-- The raw form of the simulator of the one-time-pad step deduces `combX b` against the side
`b` at the call bound of the budget of `xorSim`. -/
theorem xorSim_deduces (b : Bool) :
    ∃ Inv, ((xorSim (m := m) kg₁ ec₁ kg₂ ec₂).toRaw (xExt kg₁ ec₁ kg₂ ec₂)).Deduces
      (xSide kg₁ ec₁ kg₂ ec₂ b (xorSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
      (combX kg₁ ec₁ kg₂ ec₂ b) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget
    (xSpec kg₁ ec₁ kg₂ ec₂ b (xorSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
    (fun _ => (xorSim (m := m) kg₁ ec₁ kg₂ ec₂).budget) (fun _ => 0) (fun _ => le_rfl) _ _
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
      SlotSpec.lens, nameLens, xSpec, xorSpec, mem_prfNames (N := cNames m V₁ V₂ R₁ R₂ K)]
  · exact fun ν h e _ hen => xorSim_stepPreP kg₁ ec₁ kg₂ ec₂ b _ ν h e hen

end XORStep

/-! ## Real-or-random shared keys -/

/-- **CPA robustness of the XOR combiner.** The combiner with the real shared keys
`hxor(K₂, K₁)` and the combiner whose shared keys are the random keys `kk[j]` are equivalent with
bound, at the environment `Z`, the sum over the `m` sessions of the IND-CPA advantages of the
first KEM `S` against the reductions `kemCpaRed` of the hybrid steps, run on the reduction of `Z`
against the simulator `kemSim`. The second KEM is arbitrary and its seed and coins are output; the
one-time-pad step adds `0`. -/
theorem comb_real_or_random (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁)
    (kg₂ : V₂ → PK₂ × SK₂) (ec₂ : PK₂ → R₂ → K × C₂)
    (S : KEM.Games.Scheme PK₁ SK₁ K C₁) (hkg : S.keygen = (PMF.uniformFintype V₁).map kg₁)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R₁).map (ec₁ pk)) :
    Indist (comb (m := m) kg₁ ec₁ kg₂ ec₂ true).sys (combX kg₁ ec₁ kg₂ ec₂ false).sys
      fun _ Z => ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
        (kemCpaRed ec₁ (fun j : Fin m => j) ((kemSim kg₁ ec₁ kg₂ ec₂).oprot.reduction Z) i) := by
  obtain ⟨_, hL⟩ := kemSim_deduces (m := m) kg₁ ec₁ kg₂ ec₂ true
  obtain ⟨_, hR⟩ := kemSim_deduces (m := m) kg₁ ec₁ kg₂ ec₂ false
  have h1 := crypto_rule_toRaw SqExt.none
    (kSide kg₁ ec₁ kg₂ ec₂ true (kemSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
    (kSide kg₁ ec₁ kg₂ ec₂ false (kemSim (m := m) kg₁ ec₁ kg₂ ec₂).budget) _ _
    (kemSim kg₁ ec₁ kg₂ ec₂) hL hR
    (fun B => KeyedGame.advantage
      (kemHybGame (fun v => (kg₁ v).1) ec₁ (spot (m := m) kg₁ ec₁ kg₂ ec₂).jk 0)
      (kemHybGame (fun v => (kg₁ v).1) ec₁ (spot (m := m) kg₁ ec₁ kg₂ ec₂).jk
        (Fintype.card (cIdx m CSym.r₁)))
      B) fun B hB => ?_
  swap
  · have hc : B.cap (fun _ => (kemSim (m := m) kg₁ ec₁ kg₂ ec₂).budget) Prod.fst [] = B :=
      OracleAdv.cap_eq_of_isQueryBound [] hB fun _ => le_rfl
    unfold KeyedGame.advantage
    rw [accept_kemSide (spot (m := m) kg₁ ec₁ kg₂ ec₂) (by simp) (by simp) (by simp) kg₁ ec₁
        (pkMsg kg₁ ec₁ kg₂ ec₂) (cMsg kg₁ ec₁ kg₂ ec₂) (kMsg kg₁ ec₁ kg₂ ec₂) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl),
      accept_kemSide (spot (m := m) kg₁ ec₁ kg₂ ec₂) (by simp) (by simp) (by simp) kg₁ ec₁
        (pkMsg kg₁ ec₁ kg₂ ec₂) (cMsg kg₁ ec₁ kg₂ ec₂) (kMsg kg₁ ec₁ kg₂ ec₂) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl), hc,
      GameIface.subst_rawImpl]
    rfl
  obtain ⟨_, hXL⟩ := xorSim_deduces (m := m) kg₁ ec₁ kg₂ ec₂ true
  obtain ⟨_, hXR⟩ := xorSim_deduces (m := m) kg₁ ec₁ kg₂ ec₂ false
  have h3 := crypto_rule (xE (m := m) kg₁ ec₁ kg₂ ec₂ (xorSim (m := m) kg₁ ec₁ kg₂ ec₂).budget)
    _ _ _ hXL hXR
  have h := (h1.trans (comb_false_equiv kg₁ ec₁ kg₂ ec₂)).trans h3
  have hc : ∀ (o : Unit) (ix : Fin m) (ms : Fin 1 → SqMsg (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂)),
      (fun y => if wfSlot (xExt (m := m) kg₁ ec₁ kg₂ ec₂) (fun _ : Unit => 1) y = none then 1
        else 0)
        (((xorIface CSym.kk (kDec kg₁ ec₁ kg₂ ec₂) CDat.key).toRaw
          (xExt (m := m) kg₁ ec₁ kg₂ ec₂)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (xExt (m := m) kg₁ ec₁ kg₂ ec₂) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × Fin m) ms
    change (if wfSlot (xExt (m := m) kg₁ ec₁ kg₂ ec₂) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × Fin m), SlotSpec.argVals (xExt (m := m) kg₁ ec₁ kg₂ ec₂) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  have hk := advantage_kemHybGame_le S kg₁ hkg ec₁ henc (spot (m := m) kg₁ ec₁ kg₂ ec₂).jk
    (fun _ _ h => h) ((kemSim kg₁ ec₁ kg₂ ec₂).oprot.reduction Z)
  have hq := ((xorSim kg₁ ec₁ kg₂ ec₂).toRaw
    (xExt (m := m) kg₁ ec₁ kg₂ ec₂)).isQueryBound_reduction_budget Z
  rw [SimProto.budget_toRaw] at hq
  have hx := xorEquiv_adv (N := cNames m V₁ V₂ R₁ R₂ K)
    (F := cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) CSym.kk CHs.xor CFn.femb (kDec kg₁ ec₁ kg₂ ec₂)
    CDat.key (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (xorSim (m := m) kg₁ ec₁ kg₂ ec₂).budget
    (((xorSim kg₁ ec₁ kg₂ ec₂).toRaw (xExt (m := m) kg₁ ec₁ kg₂ ec₂)).oprot.reduction Z)
    (((xorSim kg₁ ec₁ kg₂ ec₂).toRaw
      (xExt (m := m) kg₁ ec₁ kg₂ ec₂)).isQueryBoundBy_reduction_zero _ hc Z) hq
  beta_reduce
  refine (add_le_add (add_le_add hk le_rfl) hx.le).trans (le_of_eq ?_)
  simp

/-- The events of the combiner are inhabited: the publication with the empty input. -/
instance sqEv_nonempty (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁)
    (kg₂ : V₂ → PK₂ × SK₂) (ec₂ : PK₂ → R₂ → K × C₂) :
    Nonempty (SqEv (cFun m V₁ V₂ R₁ R₂ K kg₁ ec₁ kg₂ ec₂) (cActs m)) :=
  ⟨⟨CAct.pub, (), .empty⟩⟩

/-- **CPA robustness of the XOR combiner against quantum environments.** At every quantum
environment `Z` with a classical interface, the gap between the real combiner and the combiner
with random shared keys is at most the sum over the sessions of the IND-CPA advantages of the
first KEM against the reductions `kemCpaRed`, run on the reduction against `kemSim` of the
behavioral environment of `Z`. -/
theorem comb_real_or_random_quantum (kg₁ : V₁ → PK₁ × SK₁) (ec₁ : PK₁ → R₁ → K × C₁)
    (kg₂ : V₂ → PK₂ × SK₂) (ec₂ : PK₂ → R₂ → K × C₂)
    (S : KEM.Games.Scheme PK₁ SK₁ K C₁) (hkg : S.keygen = (PMF.uniformFintype V₁).map kg₁)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R₁).map (ec₁ pk)) :
    QEnvRealizes (comb (m := m) kg₁ ec₁ kg₂ ec₂ true).sys (combX kg₁ ec₁ kg₂ ec₂ false).sys
      fun _ Z => ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
        (kemCpaRed ec₁ (fun j : Fin m => j) ((kemSim kg₁ ec₁ kg₂ ec₂).oprot.reduction
          (Z.behavEnv (Classical.arbitrary _))) i) :=
  QEnvRealizes.ofIndist (comb_real_or_random kg₁ ec₁ kg₂ ec₂ S hkg henc)

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXor

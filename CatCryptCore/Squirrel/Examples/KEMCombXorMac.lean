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
# The XOR-then-MAC combiner of two KEMs: CPA robustness

The XOR-then-MAC combiner of Bindel, Brendel, Fischlin, Goncalves and Stebila ("Hybrid Key
Encapsulation Mechanisms and Authenticated Key Exchange", PQCrypto 2019) of a first KEM
`(kg₁, ec₁)` and a second KEM `(kg₂, ec₂)` whose encapsulated keys have two parts, a session part
in a finite group `Ke` and a MAC part: the public key is the pair of the two public keys, the
public encapsulation of session `j` is `⟨⟨c₁, c₂⟩, hmac(⟨c₁, c₂⟩, ⟨p₂(K₁), p₂(K₂)⟩)⟩`, and the
shared key is the sum `p₁(K₂) + p₁(K₁)` of the session parts. The second KEM is broken: its key
seed and its coins are output. This is the case study `bikem/biKEM_from_KEM_xormac_cpa.sp` of
Baelde, Dallon, Delaune, Jacomme and Koutsos, "Robust Logical Foundations for Mechanizing
Post-Quantum Cryptography in Squirrel" (CCS 2026), for `m` sessions; the MAC `mac` is an arbitrary
function.

The real combiner `comb true` is equivalent to the combiner `combR true`, which keeps the real
public encapsulations, MAC keys included, and whose shared key of session `j` is the fresh name
`ke[j]`. The proof is the `crypto` rule at the KEM equivalence of the first KEM (random keys
`kk[j]` in `Ke × Km`), the split of `kk[j]` into the independent names `ke[j]` and the MAC part of
`kk[j]` (`indist_of_valEquiv` at the bijection `splitVal`), the `crypto` rule at the
one-time-pad equivalence with the pads `ke[j]`, and the `crypto` rule at the KEM equivalence of the
first KEM backwards. The bound is the sum of the IND-CPA advantages of the first KEM against the
reductions `kemCpaRed` run on the reductions of the environment against the two KEM simulators
`kemSim` and `kemSimR`. It holds against quantum environments with a classical interface at their
behavioral environments (`comb_real_or_random_quantum`).

## Main results

* `cNames`, `Prims`, `cFun` — the names, the primitives and the function signature.
* `proto`, `comb`, `combX`, `combR` — the combiner with the first encapsulations and the shared
  keys as parameters, the combiner with real or ideal first encapsulations, the templates of the
  one-time-pad step, and the combiner with the fresh shared keys `ke[j]`.
* `splitVal` — the bijection of the valuations exchanging the session part of `kk[j]` and `ke[j]`.
* `kemSim`, `xorSim`, `kemSimR` — the simulators of the three steps.
* `comb_real_or_random` — the classical bound.
* `comb_real_or_random_quantum` — the bound against quantum environments.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Protocols equal up to a bijection of the valuations -/

section ValEquiv

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- Two protocols whose conditions and outputs have the same values, at the valuation `e ν` for
the first and `ν` for the second, for a bijection `e` of the valuations, and whose dependencies are
equal, have the same views: the valuation is drawn uniformly. -/
theorem view_sys_eq_of_valEquiv {P Q : SqProto N F A} (e : NameVal N ≃ NameVal N)
    (hc : ∀ ν a i inp, P.condVal (e ν) a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.outVal (e ν) a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep)
    {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) : view P.sys Z = view Q.sys Z := by
  have hs : ∀ ν, P.stepK (e ν) = Q.stepK ν := by
    intro ν
    funext h ev
    simp only [SqProto.stepK, SqProto.Enabled, hc, ho, hd]
    congr 1
  rw [P.view_sys, Q.view_sys,
    ← SPComp.sample_bind_equiv e (fun ν => view (P.keyed.withKey ν) Z)]
  congr 1
  funext ν
  simp only [KeyedSys.withKey, SqProto.keyed, hs]

/-- **Protocols equal up to a bijection of the valuations.** Two protocols whose conditions and
outputs have the same values, at the valuation `e ν` for the first and `ν` for the second, for a
bijection `e` of the valuations, and whose dependencies are equal, are equivalent with bound
`0`. -/
theorem indist_of_valEquiv {P Q : SqProto N F A} (e : NameVal N ≃ NameVal N)
    (hc : ∀ ν a i inp, P.condVal (e ν) a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.outVal (e ν) a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep) :
    Indist P.sys Q.sys fun _ _ => 0 := by
  intro ζ
  have h : (view P.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view Q.sys :=
    funext (view_sys_eq_of_valEquiv e hc ho hd)
  rw [h]
  exact DistC.refl _

end ValEquiv

/-! ## Names and function symbols -/

/-- Name symbols: the key seeds of the two KEMs, their coins, the random keys of the first KEM and
the fresh shared keys. -/
inductive CSym
  | sk₁
  | sk₂
  | r₁
  | r₂
  | kk
  | ke
  deriving DecidableEq

/-- The six name symbols. -/
instance CSym.fintype : Fintype CSym :=
  ⟨{.sk₁, .sk₂, .r₁, .r₂, .kk, .ke}, fun x => by cases x <;> simp⟩

/-- Index types: one key seed per KEM; the other names per session. -/
abbrev cIdx (m : ℕ) : CSym → Type
  | .sk₁ => Unit
  | .sk₂ => Unit
  | .r₁ => Fin m
  | .r₂ => Fin m
  | .kk => Fin m
  | .ke => Fin m

/-- Value types: seeds in `V₁`, `V₂`, coins in `R₁`, `R₂`, keys of the first KEM in `Ke × Km`,
shared keys in `Ke`. -/
abbrev cVal (V₁ V₂ R₁ R₂ Ke Km : Type) : CSym → Type
  | .sk₁ => V₁
  | .sk₂ => V₂
  | .r₁ => R₁
  | .r₂ => R₂
  | .kk => Ke × Km
  | .ke => Ke

/-- The index types are finite. -/
instance cIdx.fintype (m : ℕ) (s : CSym) : Fintype (cIdx m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance cIdx.decEq (m : ℕ) (s : CSym) : DecidableEq (cIdx m s) := by
  cases s <;> infer_instance

variable {m : ℕ} {V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ SK₁ C₁ PK₂ SK₂ C₂ : Type} [Fintype V₁]
  [Nonempty V₁] [Fintype V₂] [Nonempty V₂] [Fintype R₁] [Nonempty R₁] [Fintype R₂] [Nonempty R₂]
  [Fintype Ke] [Nonempty Ke] [AddGroup Ke] [Fintype Km] [Nonempty Km]

/-- The value types are finite. -/
instance cVal.fintype (s : CSym) : Fintype (cVal V₁ V₂ R₁ R₂ Ke Km s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance cVal.nonempty (s : CSym) : Nonempty (cVal V₁ V₂ R₁ R₂ Ke Km s) := by
  cases s <;> infer_instance

/-- The shared keys form the group `Ke`. -/
instance cVal.addGroup : AddGroup (cVal V₁ V₂ R₁ R₂ Ke Km CSym.ke) := ‹AddGroup Ke›

variable (m V₁ V₂ R₁ R₂ Ke Km) in
/-- The names of `m` sessions. -/
noncomputable abbrev cNames : NameSig where
  Sym := CSym
  Idx := cIdx m
  Val := cVal V₁ V₂ R₁ R₂ Ke Km

/-- Data of the messages: public keys and ciphertexts of both KEMs, keys of both KEMs, their
session parts and MAC parts, and tags. -/
inductive CDat (PK₁ C₁ PK₂ C₂ Ke Km Km₂ T : Type)
  /-- A public key of the first KEM. -/
  | pk₁ (p : PK₁)
  /-- A public key of the second KEM. -/
  | pk₂ (p : PK₂)
  /-- A ciphertext of the first KEM. -/
  | ct₁ (c : C₁)
  /-- A ciphertext of the second KEM. -/
  | ct₂ (c : C₂)
  /-- A key of the first KEM. -/
  | key (k : Ke × Km)
  /-- A key of the second KEM. -/
  | key₂ (k : Ke × Km₂)
  /-- A session part. -/
  | ke (a : Ke)
  /-- A MAC part of a key of the first KEM. -/
  | mk (b : Km)
  /-- A MAC part of a key of the second KEM. -/
  | mk₂ (b : Km₂)
  /-- A tag. -/
  | tag (t : T)

variable (m V₁ V₂ R₁ R₂ Ke Km PK₁ C₁ PK₂ C₂ Km₂ T) in
/-- The messages. -/
abbrev CMsg := Msg (cNames m V₁ V₂ R₁ R₂ Ke Km) (CDat PK₁ C₁ PK₂ C₂ Ke Km Km₂ T)

/-- Function symbols: the public keys of the seeds, the embeddings of the names `kk` and `ke`
into the keys, and the two projections of a key. -/
inductive CFn
  | fpk₁
  | fpk₂
  | femb
  | fembE
  | fp₁
  | fp₂

/-- Hash symbols: the two encapsulations, the group operation on session parts, and the MAC. -/
inductive CHs
  | encap₁
  | encap₂
  | xor
  | hmac

variable (m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ SK₁ C₁ PK₂ SK₂ C₂) in
/-- The primitives: the two KEMs, whose keys have a session part in `Ke` and a MAC part, and the
MAC of a message under the pair of the MAC parts. -/
structure Prims where
  /-- Key generation of the first KEM. -/
  kg₁ : V₁ → PK₁ × SK₁
  /-- Encapsulation of the first KEM: the key and the ciphertext. -/
  ec₁ : PK₁ → R₁ → (Ke × Km) × C₁
  /-- Key generation of the second KEM. -/
  kg₂ : V₂ → PK₂ × SK₂
  /-- Encapsulation of the second KEM: the key and the ciphertext. -/
  ec₂ : PK₂ → R₂ → (Ke × Km₂) × C₂
  /-- The MAC. -/
  mac : Km × Km₂ → CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → T

variable (π : Prims m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ SK₁ C₁ PK₂ SK₂ C₂)

/-- The session part a message stands for: a session part datum, or the value of a name
`ke`. -/
def keyOf : CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → Option Ke
  | .dat (.ke a) => some a
  | .name CSym.ke w => some w
  | _ => none

/-- The group operation on session parts. -/
def xorSem (x y : CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂) :
    CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ :=
  match keyOf x, keyOf y with
  | some a, some b => .dat (.ke (a + b))
  | _, _ => .empty

/-- The MAC of `x` under the pair of MAC parts `y`. -/
def macSem (x : CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂) :
    CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .pair (.dat (.mk a)) (.dat (.mk₂ b)) => .dat (.tag (π.mac (a, b) x))
  | _ => .empty

/-- The encapsulation of the first KEM. -/
def enc₁Sem : CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .dat (.pk₁ p), .name CSym.r₁ w =>
    .pair (.dat (.ct₁ (π.ec₁ p w).2)) (.dat (.key (π.ec₁ p w).1))
  | _, _ => .empty

/-- The encapsulation of the second KEM. -/
def enc₂Sem : CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .dat (.pk₂ p), .name CSym.r₂ w =>
    .pair (.dat (.ct₂ (π.ec₂ p w).2)) (.dat (.key₂ (π.ec₂ p w).1))
  | _, _ => .empty

/-- The function symbols. -/
def fnSem : CFn → CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsg m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .fpk₁, .name CSym.sk₁ v => .dat (.pk₁ (π.kg₁ v).1)
  | .fpk₂, .name CSym.sk₂ v => .dat (.pk₂ (π.kg₂ v).1)
  | .femb, .name CSym.kk w => .dat (.key w)
  | .fembE, .name CSym.ke w => .dat (.ke w)
  | .fp₁, .dat (.key k) => .dat (.ke k.1)
  | .fp₁, .dat (.key₂ k) => .dat (.ke k.1)
  | .fp₂, .dat (.key k) => .dat (.mk k.2)
  | .fp₂, .dat (.key₂ k) => .dat (.mk₂ k.2)
  | _, _ => .empty

/-- The function signature over the primitives `π`. -/
noncomputable abbrev cFun : FunSig (cNames m V₁ V₂ R₁ R₂ Ke Km) where
  D := CDat PK₁ C₁ PK₂ C₂ Ke Km Km₂ T
  Fn := CFn
  Hs := CHs
  fn := fnSem π
  hash h := match h with
    | .encap₁ => enc₁Sem π
    | .encap₂ => enc₂Sem π
    | .xor => xorSem
    | .hmac => macSem π

/-! ## The protocols -/

/-- Terms of the protocols. -/
abbrev CTm := STm (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) Empty

/-- The message of a public key of the first KEM. -/
def pkMsg (p : PK₁) : SqMsg (cFun π) := .dat (.pk₁ p)

/-- The message of a ciphertext of the first KEM. -/
def cMsg (c : C₁) : SqMsg (cFun π) := .dat (.ct₁ c)

/-- The message of a key of the first KEM. -/
def kMsg (k : Ke × Km) : SqMsg (cFun π) := .dat (.key k)

/-- The encapsulation shapes of the first KEM: the seed `sk₁`, the coins `r₁[j]` and the random
key `kk[j]` of the session `j`. -/
noncomputable abbrev spot : KemSpot (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) :=
  ⟨CFn.fpk₁, CHs.encap₁, CFn.femb, CSym.sk₁, (), CSym.r₁, CSym.kk, fun j => j⟩

/-- The public key of the second KEM, `fpk₂(sk₂)`. -/
noncomputable def pk₂T : CTm π := .fn CFn.fpk₂ (.name CSym.sk₂ ())

/-- The encapsulation of the session `j` of the second KEM, `hencap₂(fpk₂(sk₂), r₂[j])`. -/
noncomputable def enc₂ (j : Fin m) : CTm π :=
  .hash CHs.encap₂ (pk₂T π) (.name CSym.r₂ j)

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

/-- The pair of ciphertexts `⟨fst(E), fst(hencap₂(fpk₂(sk₂), r₂[j]))⟩` of the session `j`. -/
noncomputable def ctT (E : CTm π) (j : Fin m) : CTm π :=
  .pair (.fst E) (.fst (enc₂ π j))

/-- The MAC key `⟨fp₂(snd(E)), fp₂(snd(hencap₂(fpk₂(sk₂), r₂[j])))⟩` of the session `j`. -/
noncomputable def macKT (E : CTm π) (j : Fin m) : CTm π :=
  .pair (.fn CFn.fp₂ (.snd E)) (.fn CFn.fp₂ (.snd (enc₂ π j)))

/-- The public encapsulation `⟨ctT E j, hmac(ctT E j, macKT E j)⟩` of the session `j`. -/
noncomputable def pubT (E : CTm π) (j : Fin m) : CTm π :=
  .pair (ctT π E j) (.hash CHs.hmac (ctT π E j) (macKT π E j))

/-- The combiner with the first encapsulation `E j` and the shared key `key j` of the session
`j`: the public keys `⟨fpk₁(sk₁), fpk₂(sk₂)⟩`, the encapsulation `⟨pubT (E j) j, key j⟩`, and the
corruption `⟨sk₂, r₂[j]⟩` of the second KEM. -/
noncomputable def proto (E key : Fin m → CTm π) :
    SqProto (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (spot π).pkT (pk₂T π)
    | .encap => fun j => .pair (pubT π (E j) j) (key j)
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The first encapsulation of the session `j`: real, or with the random key `kk[j]`. -/
noncomputable def enc₁ (real : Bool) (j : Fin m) : CTm π :=
  if real then (spot π).encT j else (spot π).idealT j

/-- **The XOR-then-MAC combiner**, with the real (`real = true`) or ideal first encapsulations:
the shared key is `hxor(fp₁(K₂), fp₁(K₁))`. -/
noncomputable def comb (real : Bool) :
    SqProto (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) (cActs m) :=
  proto π (enc₁ π real) fun j =>
    .hash CHs.xor (.fn CFn.fp₁ (.snd (enc₂ π j))) (.fn CFn.fp₁ (.snd (enc₁ π real j)))

/-- The combiner with the ideal first encapsulations and the shared key `hxor(fp₁(K₂), ke[j])`
(`b = true`) or `fembE(ke[j])` (`b = false`), the templates of `xorEquiv` at the pad `ke[j]`. -/
noncomputable def combX (b : Bool) :
    SqProto (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) (cActs m) :=
  proto π (fun j => (spot π).idealT j) fun j =>
    (xorTmpl CSym.ke CHs.xor CFn.fembE b j).bind fun _ => .fn CFn.fp₁ (.snd (enc₂ π j))

/-- **The combiner with random shared keys**, with the real (`real = true`) or ideal first
encapsulations: the shared key of the session `j` is the fresh name `ke[j]`. -/
noncomputable def combR (real : Bool) :
    SqProto (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) (cActs m) :=
  proto π (enc₁ π real) fun j => .fn CFn.fembE (.name CSym.ke j)

/-! ## The KEM steps -/

/-- The side `real` of the KEM equivalence of the first KEM, at the call bound `q`. -/
noncomputable abbrev kSide (real : Bool) (q : ℕ) :=
  kemSide (spot (m := m) π) (by simp) (by simp) (by simp) real q

/-- The encapsulation of the second KEM as a simulator term. -/
noncomputable abbrev enc₂D {I : GameIface (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π)} (j : Fin m) :
    DTm I (cActs m) :=
  .hash CHs.encap₂ (.fn CFn.fpk₂ (.name CSym.sk₂ ())) (.name CSym.r₂ j)

/-- The public encapsulation of the session `j` with the first encapsulation `E`, as a simulator
term. -/
noncomputable abbrev pubD {I : GameIface (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π)}
    (E : DTm I (cActs m)) (j : Fin m) : DTm I (cActs m) :=
  .pair (.pair (.fst E) (.fst (enc₂D π j)))
    (.hash CHs.hmac (.pair (.fst E) (.fst (enc₂D π j)))
      (.pair (.fn CFn.fp₂ (.snd E)) (.fn CFn.fp₂ (.snd (enc₂D π j)))))

/-- The simulator of the KEM step of `comb`: the public key and the encapsulations of the first
KEM are calls of `pk` and `encap`; the rest is computed from the names of the second KEM. -/
noncomputable def kemSim : SimProto (kemIface (N := cNames m V₁ V₂ R₁ R₂ Ke Km) CSym.r₁
    (pkMsg π) (cMsg π) (kMsg π)) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (.call KemOrc.pk () Fin.elim0) (.fn CFn.fpk₂ (.name CSym.sk₂ ()))
    | .encap => fun j => .pair (pubD π (.call KemOrc.encap j Fin.elim0) j)
        (.hash CHs.xor (.fn CFn.fp₁ (.snd (enc₂D π j)))
          (.fn CFn.fp₁ (.snd (.call KemOrc.encap j Fin.elim0))))
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The raw form of the simulator of the KEM step deduces `comb real` against the side `real`
at the call bound of the budget of `kemSim`. -/
theorem kemSim_deduces (real : Bool) :
    ∃ Inv, ((kemSim (m := m) π).toRaw SqExt.none).Deduces
      (kSide π real (kemSim (m := m) π).budget) (comb π real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kemSpec (spot (m := m) π) (by simp)
    (by simp) (by simp) real (kemSim (m := m) π).budget)
    (fun _ => (kemSim (m := m) π).budget)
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
    · exact ⟨trivial, fun _ => by repeat' (first | exact trivial | rfl | constructor)⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩

/-- The simulator of the KEM step of `combR`: the public key and the encapsulations of the first
KEM are calls of `pk` and `encap`; the rest is computed from the names of the second KEM and the
fresh names `ke[j]`. -/
noncomputable def kemSimR : SimProto (kemIface (N := cNames m V₁ V₂ R₁ R₂ Ke Km) CSym.r₁
    (pkMsg π) (cMsg π) (kMsg π)) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (.call KemOrc.pk () Fin.elim0) (.fn CFn.fpk₂ (.name CSym.sk₂ ()))
    | .encap => fun j => .pair (pubD π (.call KemOrc.encap j Fin.elim0) j)
        (.fn CFn.fembE (.name CSym.ke j))
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The raw form of the simulator of the KEM step of `combR` deduces `combR real` against the
side `real` at the call bound of the budget of `kemSimR`. -/
theorem kemSimR_deduces (real : Bool) :
    ∃ Inv, ((kemSimR (m := m) π).toRaw SqExt.none).Deduces
      (kSide π real (kemSimR (m := m) π).budget) (combR π real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kemSpec (spot (m := m) π) (by simp)
    (by simp) (by simp) real (kemSimR (m := m) π).budget)
    (fun _ => (kemSimR (m := m) π).budget)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_
    (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw]
    rfl
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    cases a <;> simp [kemSimR, SimProto.toRaw, DTm.toRaw, DTm.PrevFree]
  · intro a i
    rfl
  · intro a i
    cases a <;> cases real <;> rfl
  · intro a i
    cases a <;> simp [kemSimR, SimProto.toRaw, DTm.toRaw, DTm.SimNames, EquivSide.ofTmpl,
      SlotSpec.lens, nameLens, kemSpec, kemNames]
  · rintro ν h ⟨a, i, inp⟩ _ _
    cases a
    · exact ⟨trivial, fun _ => ⟨⟨trivial, trivial, rfl⟩, trivial⟩⟩
    · exact ⟨trivial, fun _ => by repeat' (first | exact trivial | rfl | constructor)⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩

/-- Two protocols with the same values of conditions and outputs and the same dependencies are
equivalent with bound `0`. -/
theorem indist_of_vals {P Q : SqProto (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π) (cActs m)}
    (hc : ∀ ν a i inp, P.condVal ν a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep) :
    Indist P.sys Q.sys fun _ _ => 0 :=
  indist_of_valEquiv (Equiv.refl _) hc ho hd

/-! ## The split of the random keys -/

variable (m V₁ V₂ R₁ R₂ Ke Km) in
/-- The valuation `ν` with the session part of `kk[j]` and the value of `ke[j]` exchanged. -/
def splitFun (ν : NameVal (cNames m V₁ V₂ R₁ R₂ Ke Km)) : NameVal (cNames m V₁ V₂ R₁ R₂ Ke Km)
  | .sk₁ => ν .sk₁
  | .sk₂ => ν .sk₂
  | .r₁ => ν .r₁
  | .r₂ => ν .r₂
  | .kk => fun j => (ν .ke j, (ν .kk j).2)
  | .ke => fun j => (ν .kk j).1

variable (m V₁ V₂ R₁ R₂ Ke Km) in
/-- **The split of the random keys.** The bijection of the valuations exchanging the session part
of `kk[j]` and the value of `ke[j]`, an involution. -/
def splitVal : NameVal (cNames m V₁ V₂ R₁ R₂ Ke Km) ≃ NameVal (cNames m V₁ V₂ R₁ R₂ Ke Km) where
  toFun := splitFun m V₁ V₂ R₁ R₂ Ke Km
  invFun := splitFun m V₁ V₂ R₁ R₂ Ke Km
  left_inv ν := by funext s; cases s <;> rfl
  right_inv ν := by funext s; cases s <;> rfl

/-- **The ideal first encapsulations, split.** The combiner with the ideal first encapsulations
and the combiner whose shared key is `hxor(fp₁(K₂), ke[j])` are equivalent with bound `0`: the
session part of the random key `kk[j]` is the independent name `ke[j]`. -/
theorem comb_false_split :
    Indist (comb (m := m) π false).sys (combX π true).sys fun _ _ => 0 :=
  indist_of_valEquiv (splitVal m V₁ V₂ R₁ R₂ Ke Km) (fun _ _ _ _ => rfl)
    (fun ν a i inp => by cases a <;> rfl) rfl

/-- **The random shared keys, cleaned.** The ideal side of the one-time-pad step and the combiner
with random shared keys and ideal first encapsulations have the same values. -/
theorem combX_false_equiv :
    Indist (combX (m := m) π false).sys (combR π false).sys fun _ _ => 0 :=
  indist_of_vals π (fun _ _ _ _ => rfl) (fun ν a i inp => by cases a <;> rfl) rfl

/-! ## The one-time-pad step -/

/-- The session part a message stands for, `0` for a message that stands for none. -/
def kDec (x : SqMsg (cFun (m := m) π)) : Ke := (keyOf x).getD 0

/-- The slot specification of the side `b` of the one-time-pad equivalence with the names `ke[j]`
as pads, at the call bound `q`. -/
noncomputable abbrev xSpec (b : Bool) (q : ℕ) :=
  xorSpec (N := cNames m V₁ V₂ R₁ R₂ Ke Km) (F := cFun π) CSym.ke CHs.xor CFn.fembE (kDec π)
    CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The side `b` of the one-time-pad equivalence with the names `ke[j]` as pads, at the call
bound `q`. -/
noncomputable abbrev xSide (b : Bool) (q : ℕ) :=
  xorSide (N := cNames m V₁ V₂ R₁ R₂ Ke Km) (F := cFun π) CSym.ke CHs.xor CFn.fembE (kDec π)
    CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The one-time-pad equivalence with the names `ke[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xE (q : ℕ) :=
  xorEquiv (N := cNames m V₁ V₂ R₁ R₂ Ke Km) (F := cFun π) CSym.ke CHs.xor CFn.fembE (kDec π)
    CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) q

/-- The ideal first encapsulation of the session `j` as a simulator term. -/
noncomputable abbrev idealD {I : GameIface (cNames m V₁ V₂ R₁ R₂ Ke Km) (cFun π)} (j : Fin m) :
    DTm I (cActs m) :=
  .pair (.fst (.hash CHs.encap₁ (.fn CFn.fpk₁ (.name CSym.sk₁ ())) (.name CSym.r₁ j)))
    (.fn CFn.femb (.name CSym.kk j))

/-- The simulator of the one-time-pad step: the shared key of the session `j` is the call of
`xor` at the offset `j` on the session part of the key of the second KEM; the rest is
computed. -/
noncomputable def xorSim : SimProto (xorIface (N := cNames m V₁ V₂ R₁ R₂ Ke Km) CSym.ke
    (kDec π) CDat.ke) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ =>
        .pair (.fn CFn.fpk₁ (.name CSym.sk₁ ())) (.fn CFn.fpk₂ (.name CSym.sk₂ ()))
    | .encap => fun j => .pair (pubD π (idealD π j) j)
        (.call () j fun _ => .fn CFn.fp₁ (.snd (enc₂D π j)))
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The signature extension of the one-time-pad step: the decoding of a message to a session
part. -/
noncomputable abbrev xExt :=
  xorExt (N := cNames m V₁ V₂ R₁ R₂ Ke Km) (F := cFun π) CSym.ke (kDec π) CDat.ke

/-- Before the encapsulation of the session `j`, the flag of the pad `ke[j]` holds `false` in the
replayed state of the raw form of `xorSim` against the side `b` at the call bound `q`. -/
theorem xorSim_replay (b : Bool) (q : ℕ) (ν : NameVal (cNames m V₁ V₂ R₁ R₂ Ke Km)) (j : Fin m) :
    ∀ h : SqHist (cFun π) (cActs m),
      (⟨CAct.encap, j⟩ : (a : CAct) × cIx m a) ∉ h.map Entry.key →
      (xSpec π b q).cellsOf (fun _ => q) (fun _ => 0)
          (((xorSim π).toRaw (xExt π)).replay (xSide π b q) ν h) (offNum j) =
        msgVal (.bool false)
  | [], _ => xorSpec_initMem_cell (N := cNames m V₁ V₂ R₁ R₂ Ke Km)
      (F := cFun π) CSym.ke CHs.xor CFn.fembE
      (kDec π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q _ j
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := xorSim_replay b q ν j h hx.2
    have hcells : ∀ k s (i : Fin m) args, i ≠ j →
        (xSpec π b q).cellsOf (fun _ => q) (fun _ => 0)
          ((xSpec π b q).next (fun _ => q) (fun _ => 0) k s () i args)
            (offNum j) =
        (xSpec π b q).cellsOf (fun _ => q) (fun _ => 0) s (offNum j) := by
      intro k s i args hi
      rw [xorSpec_cellsOf_next (N := cNames m V₁ V₂ R₁ R₂ Ke Km)
        (F := cFun π) CSym.ke CHs.xor CFn.fembE
        (kDec π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _ _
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
theorem xorSim_stepPreP (b : Bool) (q : ℕ) (ν : NameVal (cNames m V₁ V₂ R₁ R₂ Ke Km))
    (h : SqHist (cFun π) (cActs m)) (e : SqEv (cFun π) (cActs m))
    (hen : (combX π b).Enabled h e.act e.ix) :
    ((xorSim π).toRaw (xExt π)).StepPreP (xSide π b q)
      ((xSpec π b q).preU (fun _ => q) (fun _ => 0)) ν h e := by
  rcases e with ⟨a, i, inp⟩
  cases a with
  | encap =>
    have hr := xorSim_replay π b q ν i h hen.1
    refine ⟨trivial, fun _ => ⟨?_, ⟨⟨trivial, trivial⟩, trivial⟩, ⟨_, rfl⟩, ?_⟩⟩
    · simp [DTm.toRaw, DTm.PreP]
    · exact (xorSpec_cond_eval (N := cNames m V₁ V₂ R₁ R₂ Ke Km) (F := cFun π) CSym.ke CHs.xor
        CFn.fembE (kDec π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b _ i _ _).2
        ((congrArg (fun c => asMsg (c (offNum i))) ((xSpec π b q).callMem_cell _ _ _ _)).trans
          (congrArg asMsg hr))
  | _ => exact ⟨trivial, fun _ => by simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.PreP]⟩

/-- The raw form of the simulator of the one-time-pad step deduces `combX b` against the side
`b` at the call bound of the budget of `xorSim`. -/
theorem xorSim_deduces (b : Bool) :
    ∃ Inv, ((xorSim (m := m) π).toRaw (xExt π)).Deduces
      (xSide π b (xorSim (m := m) π).budget) (combX π b) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget
    (xSpec π b (xorSim (m := m) π).budget)
    (fun _ => (xorSim (m := m) π).budget) (fun _ => 0) (fun _ => le_rfl) _ _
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
      SlotSpec.lens, nameLens, xSpec, xorSpec, mem_prfNames (N := cNames m V₁ V₂ R₁ R₂ Ke Km)]
  · exact fun ν h e _ hen => xorSim_stepPreP π b _ ν h e hen

/-! ## Real-or-random shared keys -/

/-- **CPA robustness of the XOR-then-MAC combiner.** The combiner with the real shared keys
`hxor(fp₁(K₂), fp₁(K₁))` and the combiner with the same public encapsulations, MAC keys
included, whose shared keys are the fresh names `ke[j]`, are equivalent with bound, at the
environment `Z`, the sum over the `m` sessions of the IND-CPA advantages of the first KEM `S`
against the reductions `kemCpaRed` of the hybrid steps run on the reduction of `Z` against
`kemSim`, plus the same sum run on the reduction of `Z` against `kemSimR`. The second KEM and the
MAC are arbitrary, and the seed and the coins of the second KEM are output; the split of the
random keys and the one-time-pad step add `0`. -/
theorem comb_real_or_random (S : KEM.Games.Scheme PK₁ SK₁ (Ke × Km) C₁)
    (hkg : S.keygen = (PMF.uniformFintype V₁).map π.kg₁)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R₁).map (π.ec₁ pk)) :
    Indist (comb (m := m) π true).sys (combR π true).sys fun _ Z =>
      ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
          (kemCpaRed π.ec₁ (fun j : Fin m => j) ((kemSim π).oprot.reduction Z) i) +
        ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
          (kemCpaRed π.ec₁ (fun j : Fin m => j) ((kemSimR π).oprot.reduction Z) i) := by
  obtain ⟨_, hL⟩ := kemSim_deduces (m := m) π true
  obtain ⟨_, hR⟩ := kemSim_deduces (m := m) π false
  have h1 := crypto_rule_toRaw SqExt.none
    (kSide π true (kemSim (m := m) π).budget)
    (kSide π false (kemSim (m := m) π).budget) _ _
    (kemSim π) hL hR
    (fun B => KeyedGame.advantage
      (kemHybGame (fun v => (π.kg₁ v).1) π.ec₁ (spot (m := m) π).jk 0)
      (kemHybGame (fun v => (π.kg₁ v).1) π.ec₁ (spot (m := m) π).jk
        (Fintype.card (cIdx m CSym.r₁)))
      B) fun B hB => ?_
  swap
  · have hc : B.cap (fun _ => (kemSim (m := m) π).budget) Prod.fst [] = B :=
      OracleAdv.cap_eq_of_isQueryBound [] hB fun _ => le_rfl
    unfold KeyedGame.advantage
    rw [accept_kemSide (spot (m := m) π) (by simp) (by simp) (by simp) π.kg₁ π.ec₁
        (pkMsg π) (cMsg π) (kMsg π) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
      accept_kemSide (spot (m := m) π) (by simp) (by simp) (by simp) π.kg₁ π.ec₁
        (pkMsg π) (cMsg π) (kMsg π) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl), hc,
      GameIface.subst_rawImpl]
    rfl
  obtain ⟨_, hRL⟩ := kemSimR_deduces (m := m) π true
  obtain ⟨_, hRR⟩ := kemSimR_deduces (m := m) π false
  have h5 := crypto_rule_toRaw SqExt.none
    (kSide π true (kemSimR (m := m) π).budget)
    (kSide π false (kemSimR (m := m) π).budget) _ _
    (kemSimR π) hRL hRR
    (fun B => KeyedGame.advantage
      (kemHybGame (fun v => (π.kg₁ v).1) π.ec₁ (spot (m := m) π).jk 0)
      (kemHybGame (fun v => (π.kg₁ v).1) π.ec₁ (spot (m := m) π).jk
        (Fintype.card (cIdx m CSym.r₁)))
      B) fun B hB => ?_
  swap
  · have hc : B.cap (fun _ => (kemSimR (m := m) π).budget) Prod.fst [] = B :=
      OracleAdv.cap_eq_of_isQueryBound [] hB fun _ => le_rfl
    unfold KeyedGame.advantage
    rw [accept_kemSide (spot (m := m) π) (by simp) (by simp) (by simp) π.kg₁ π.ec₁
        (pkMsg π) (cMsg π) (kMsg π) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl),
      accept_kemSide (spot (m := m) π) (by simp) (by simp) (by simp) π.kg₁ π.ec₁
        (pkMsg π) (cMsg π) (kMsg π) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl), hc,
      GameIface.subst_rawImpl]
    rfl
  obtain ⟨_, hXL⟩ := xorSim_deduces (m := m) π true
  obtain ⟨_, hXR⟩ := xorSim_deduces (m := m) π false
  have h3 := crypto_rule (xE (m := m) π (xorSim (m := m) π).budget) _ _ _ hXL hXR
  have h := (((h1.trans (comb_false_split π)).trans h3).trans (combX_false_equiv π)).trans
    fun ζ => (h5 ζ).symm
  have hc : ∀ (o : Unit) (ix : Fin m) (ms : Fin 1 → SqMsg (cFun π)),
      (fun y => if wfSlot (xExt (m := m) π) (fun _ : Unit => 1) y = none then 1 else 0)
        (((xorIface CSym.ke (kDec π) CDat.ke).toRaw (xExt (m := m) π)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (xExt (m := m) π) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × Fin m) ms
    change (if wfSlot (xExt (m := m) π) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × Fin m), SlotSpec.argVals (xExt (m := m) π) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  have hk := advantage_kemHybGame_le S π.kg₁ hkg π.ec₁ henc (spot (m := m) π).jk
    (fun _ _ h => h) ((kemSim π).oprot.reduction Z)
  have hk' := advantage_kemHybGame_le S π.kg₁ hkg π.ec₁ henc (spot (m := m) π).jk
    (fun _ _ h => h) ((kemSimR π).oprot.reduction Z)
  have hq := ((xorSim π).toRaw (xExt (m := m) π)).isQueryBound_reduction_budget Z
  rw [SimProto.budget_toRaw] at hq
  have hx := xorEquiv_adv (N := cNames m V₁ V₂ R₁ R₂ Ke Km) (F := cFun π) CSym.ke CHs.xor
    CFn.fembE (kDec π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (xorSim (m := m) π).budget
    (((xorSim π).toRaw (xExt (m := m) π)).oprot.reduction Z)
    (((xorSim π).toRaw (xExt (m := m) π)).isQueryBoundBy_reduction_zero _ hc Z) hq
  beta_reduce
  refine (add_le_add (add_le_add (add_le_add (add_le_add hk le_rfl) hx.le) le_rfl) hk').trans
    (le_of_eq ?_)
  simp

/-- The events of the combiner are inhabited: the publication with the empty input. -/
instance sqEv_nonempty : Nonempty (SqEv (cFun (m := m) π) (cActs m)) :=
  ⟨⟨CAct.pub, (), .empty⟩⟩

/-- **CPA robustness of the XOR-then-MAC combiner against quantum environments.** At every
quantum environment `Z` with a classical interface, the gap between the real combiner and the
combiner with fresh shared keys and real MAC keys is at most the bound of `comb_real_or_random`
at the behavioral environment of `Z`. -/
theorem comb_real_or_random_quantum (S : KEM.Games.Scheme PK₁ SK₁ (Ke × Km) C₁)
    (hkg : S.keygen = (PMF.uniformFintype V₁).map π.kg₁)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R₁).map (π.ec₁ pk)) :
    QEnvRealizes (comb (m := m) π true).sys (combR π true).sys fun _ Z =>
      ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
          (kemCpaRed π.ec₁ (fun j : Fin m => j)
            ((kemSim π).oprot.reduction (Z.behavEnv (Classical.arbitrary _))) i) +
        ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S
          (kemCpaRed π.ec₁ (fun j : Fin m => j)
            ((kemSimR π).oprot.reduction (Z.behavEnv (Classical.arbitrary _))) i) :=
  QEnvRealizes.ofIndist (comb_real_or_random π S hkg henc)

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac

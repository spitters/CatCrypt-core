/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.KEMCombXorMac
public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCCAPost
public import CatCryptCore.Squirrel.EUFRevealed

/-!
# The XOR-then-MAC combiner of two KEMs: CCA robustness

The XOR-then-MAC combiner of `KEMCombXorMac` with a decapsulation oracle: a decapsulation of
`C' = ⟨⟨c₁', c₂'⟩, t'⟩` refuses every challenge encapsulation, checks the tag `t'` against the MAC
of `⟨c₁', c₂'⟩` under the MAC parts of the two decapsulated keys, and outputs the sum of their
session parts. The second KEM is broken (its seed and coins are output) and its decapsulation is
total. The real combiner is `combC`; the ideal combiner `combCS` has the fresh shared keys
`ke[j]` and the same decapsulation.

The proof runs from both ends to the protocol `protoK` whose decapsulation refuses every
ciphertext with the first component of a challenge. From each end: the `m`-session KEM IND-CCA
rule of the first KEM with post-processed decapsulation (`kcpProto_kemCca`); the split of the
random keys `kk[j]`, whose session part becomes the name `ke[j]` (real end) or `kd[j]` (ideal
end) and whose MAC part is used only as the key of the hash `hmacN`; the `euf` rule at the
checks of the decapsulation (`SqProto.indist_of_euf_repl`); the removal of the decapsulation
branches that the refusal makes unreachable. In the middle, the one-time-pad step at the pads
`ke[j]`.

## Main results

* `PrimsC`, `cNamesC`, `cFunC`, `spotC`, `postC`, `postS` — the primitives, the names, the
  function signature, the shapes of the first KEM and the post-processing contexts of the real
  and the ideal combiner.
* `combC`, `combCS` — the real and the ideal combiner.
* `protoB`, `protoE`, `protoQ`, `protoK`, `xorSimC` — the intermediate protocols and the
  simulator of the one-time-pad step.
* `combC_cca` — the bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.SecurityDefs
open scoped ENNReal

namespace Examples.KEMCombXorMacCCA

open CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombXorMac

/-! ## The names -/

/-- Name symbols: the key seeds of the two KEMs, their coins, the random keys of the first KEM,
the fresh shared keys and the session parts of the random keys at the ideal end. -/
inductive CSymC
  | sk₁
  | sk₂
  | r₁
  | r₂
  | kk
  | ke
  | kd
  deriving DecidableEq

/-- The seven name symbols. -/
instance CSymC.fintype : Fintype CSymC :=
  ⟨{.sk₁, .sk₂, .r₁, .r₂, .kk, .ke, .kd}, fun x => by cases x <;> simp⟩

/-- Index types: one key seed per KEM; the other names per session. -/
abbrev cIdxC (m : ℕ) : CSymC → Type
  | .sk₁ => Unit
  | .sk₂ => Unit
  | .r₁ => Fin m
  | .r₂ => Fin m
  | .kk => Fin m
  | .ke => Fin m
  | .kd => Fin m

/-- Value types: seeds in `V₁`, `V₂`, coins in `R₁`, `R₂`, keys of the first KEM in `Ke × Km`,
shared keys and session parts in `Ke`. -/
abbrev cValC (V₁ V₂ R₁ R₂ Ke Km : Type) : CSymC → Type
  | .sk₁ => V₁
  | .sk₂ => V₂
  | .r₁ => R₁
  | .r₂ => R₂
  | .kk => Ke × Km
  | .ke => Ke
  | .kd => Ke

/-- The index types are finite. -/
instance cIdxC.fintype (m : ℕ) (s : CSymC) : Fintype (cIdxC m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance cIdxC.decEq (m : ℕ) (s : CSymC) : DecidableEq (cIdxC m s) := by
  cases s <;> infer_instance

variable {m : ℕ} {V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ SK₁ C₁ PK₂ SK₂ C₂ : Type} [Fintype V₁]
  [Nonempty V₁] [Fintype V₂] [Nonempty V₂] [Fintype R₁] [Nonempty R₁] [Fintype R₂] [Nonempty R₂]
  [Fintype Ke] [Nonempty Ke] [AddGroup Ke] [Fintype Km] [Nonempty Km] [Nonempty Km₂]

/-- The value types are finite. -/
instance cValC.fintype (s : CSymC) : Fintype (cValC V₁ V₂ R₁ R₂ Ke Km s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance cValC.nonempty (s : CSymC) : Nonempty (cValC V₁ V₂ R₁ R₂ Ke Km s) := by
  cases s <;> infer_instance

/-- The shared keys form the group `Ke`. -/
instance cValC.addGroup : AddGroup (cValC V₁ V₂ R₁ R₂ Ke Km CSymC.ke) := ‹AddGroup Ke›

variable (m V₁ V₂ R₁ R₂ Ke Km) in
/-- The names of `m` sessions. -/
noncomputable abbrev cNamesC : NameSig where
  Sym := CSymC
  Idx := cIdxC m
  Val := cValC V₁ V₂ R₁ R₂ Ke Km

variable (m V₁ V₂ R₁ R₂ Ke Km PK₁ C₁ PK₂ C₂ Km₂ T) in
/-- The messages. -/
abbrev CMsgC := Msg (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (CDat PK₁ C₁ PK₂ C₂ Ke Km Km₂ T)

/-! ## The primitives and the function signature -/

variable (m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ SK₁ C₁ PK₂ SK₂ C₂) in
/-- The primitives of the CCA combiner: the two KEMs with their decapsulations, the second total
on optional ciphertexts (implicit rejection), and the MAC of a message under the pair of the MAC
parts. -/
structure PrimsC where
  /-- Key generation of the first KEM. -/
  kg₁ : V₁ → PK₁ × SK₁
  /-- Encapsulation of the first KEM: the key and the ciphertext. -/
  ec₁ : PK₁ → R₁ → (Ke × Km) × C₁
  /-- Key generation of the second KEM. -/
  kg₂ : V₂ → PK₂ × SK₂
  /-- Encapsulation of the second KEM: the key and the ciphertext. -/
  ec₂ : PK₂ → R₂ → (Ke × Km₂) × C₂
  /-- The MAC. -/
  mac : Km × Km₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → T
  /-- Decapsulation of the first KEM. -/
  dk₁ : SK₁ → C₁ → Option (Ke × Km)
  /-- Decapsulation of the second KEM. -/
  dk₂ : SK₂ → Option C₂ → Ke × Km₂

variable (π : PrimsC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ SK₁ C₁ PK₂ SK₂ C₂)

/-- The session part a message stands for: a session part datum, or the value of a name
`ke`. -/
def keyOfC : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → Option Ke
  | .dat (.ke a) => some a
  | .name CSymC.ke w => some w
  | _ => none

/-- The group operation on session parts. -/
def xorSemC (x y : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂) :
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ :=
  match keyOfC x, keyOfC y with
  | some a, some b => .dat (.ke (a + b))
  | _, _ => .empty

/-- The MAC of `x` under the pair of MAC parts `y`. -/
def macSemC (x : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂) :
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .pair (.dat (.mk a)) (.dat (.mk₂ b)) => .dat (.tag (π.mac (a, b) x))
  | _ => .empty

/-- The encapsulation of the first KEM. -/
def enc₁SemC : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .dat (.pk₁ p), .name CSymC.r₁ w =>
    .pair (.dat (.ct₁ (π.ec₁ p w).2)) (.dat (.key (π.ec₁ p w).1))
  | _, _ => .empty

/-- The encapsulation of the second KEM. -/
def enc₂SemC : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .dat (.pk₂ p), .name CSymC.r₂ w =>
    .pair (.dat (.ct₂ (π.ec₂ p w).2)) (.dat (.key₂ (π.ec₂ p w).1))
  | _, _ => .empty

/-- The function symbols. -/
def fnSemC : CFn → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | .fpk₁, .name CSymC.sk₁ v => .dat (.pk₁ (π.kg₁ v).1)
  | .fpk₂, .name CSymC.sk₂ v => .dat (.pk₂ (π.kg₂ v).1)
  | .femb, .name CSymC.kk w => .dat (.key w)
  | .fembE, .name CSymC.ke w => .dat (.ke w)
  | .fembE, .name CSymC.kd w => .dat (.ke w)
  | .fp₁, .dat (.key k) => .dat (.ke k.1)
  | .fp₁, .dat (.key₂ k) => .dat (.ke k.1)
  | .fp₂, .dat (.key k) => .dat (.mk k.2)
  | .fp₂, .dat (.key₂ k) => .dat (.mk₂ k.2)
  | _, _ => .empty

/-- The ciphertext of the first KEM a message stands for. -/
def c₁Of : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → Option C₁
  | .dat (.ct₁ c) => some c
  | _ => none

/-- The ciphertext of the second KEM a message stands for. -/
def c₂Of : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → Option C₂
  | .dat (.ct₂ c) => some c
  | _ => none

/-- The message of a decapsulation result of the first KEM: the key, or `false`. -/
def dMsg : Option (Ke × Km) → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | some k => .dat (.key k)
  | none => .bool false

/-- The decapsulation of the first KEM. -/
def dec₁Sem : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | x, .name CSymC.sk₁ v => dMsg ((c₁Of x).bind (π.dk₁ (π.kg₁ v).2))
  | _, _ => .empty

/-- The decapsulation of the second KEM. -/
def dec₂Sem : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | x, .name CSymC.sk₂ v => .dat (.key₂ (π.dk₂ (π.kg₂ v).2 (c₂Of x)))
  | _, _ => .empty

open Classical in
/-- The tag of `x` under the random key `w` of the first KEM: for `x = ⟨y, b⟩` with `b` the MAC
part of a key of the second KEM, the MAC of `y` under the MAC parts `(w.2, b)`. -/
noncomputable def macG (w : Ke × Km) : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → T
  | .pair y (.dat (.mk₂ b)) => π.mac (w.2, b) y
  | x => π.mac (w.2, Classical.arbitrary Km₂) x

/-- The MAC keyed by a name `kk[j]`: the tag `macG`. -/
noncomputable def macNSem : CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ →
    CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂ → CMsgC m V₁ V₂ R₁ R₂ Ke Km Km₂ T PK₁ C₁ PK₂ C₂
  | x, .name CSymC.kk w => .dat (.tag (macG π w x))
  | _, _ => .empty

/-- Hash symbols: the two encapsulations and decapsulations, the group operation, the MAC under
a pair of MAC parts, and the MAC keyed by a name `kk[j]`. -/
inductive CHsC
  | encap₁
  | encap₂
  | decap₁
  | decap₂
  | xor
  | hmac
  | hmacN
  deriving DecidableEq

/-- The function signature of the CCA combiner over the primitives `π`. -/
noncomputable abbrev cFunC : FunSig (cNamesC m V₁ V₂ R₁ R₂ Ke Km) where
  D := CDat PK₁ C₁ PK₂ C₂ Ke Km Km₂ T
  Fn := CFn
  Hs := CHsC
  fn := fnSemC π
  hash h := match h with
    | .encap₁ => enc₁SemC π
    | .encap₂ => enc₂SemC π
    | .decap₁ => dec₁Sem π
    | .decap₂ => dec₂Sem π
    | .xor => xorSemC
    | .hmac => macSemC π
    | .hmacN => macNSem π

/-- The message of a public key of the first KEM. -/
def pkMsgC (p : PK₁) : SqMsg (cFunC π) := .dat (.pk₁ p)

/-- The message of a ciphertext of the first KEM. -/
def cMsgC (c : C₁) : SqMsg (cFunC π) := .dat (.ct₁ c)

/-- The message of a key of the first KEM. -/
def kMsgC (k : Ke × Km) : SqMsg (cFunC π) := .dat (.key k)

/-- The message of a decapsulation result of the first KEM. -/
def dMsgC (o : Option (Ke × Km)) : SqMsg (cFunC π) := dMsg o

/-- The ciphertext of the first KEM a message stands for. -/
def cDecC (x : SqMsg (cFunC π)) : Option C₁ := c₁Of x

/-- The tag message. -/
def tagMsg (t : T) : SqMsg (cFunC π) := .dat (.tag t)

/-- The keyed function of the `euf` rule: the tag of `x` under the key `κ i`. -/
noncomputable def gC (κ : Fin m → Ke × Km) (q : HQuery (cFunC π) CSymC.kk) : T :=
  macG π (κ q.1) q.2

/-- The encapsulation shapes of the first KEM over `m` sessions. -/
noncomputable abbrev spotC : KcmSpot (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) m :=
  ⟨CFn.fpk₁, CHsC.encap₁, CFn.femb, CHsC.decap₁, CSymC.sk₁, (), CSymC.r₁, fun j => j, CSymC.kk,
    fun j => j, fun _ _ h => h, fun _ _ h => h⟩

/-! ## Terms -/

section Terms

variable {V : Type}

/-- The public key of the second KEM. -/
def pk₂C : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V := .fn CFn.fpk₂ (.name CSymC.sk₂ ())

/-- The encapsulation of the session `j` of the second KEM. -/
def enc₂C (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .hash CHsC.encap₂ (pk₂C π) (.name CSymC.r₂ j)

/-- The pair of ciphertexts of the session `j` with the first encapsulation `E`. -/
def ctC (E : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) (j : Fin m) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .pair (.fst E) (.fst (enc₂C π j))

/-- The public encapsulation `⟨ctC E j, hmac(ctC E j, ⟨fp₂(snd E), fp₂(snd(enc₂C j))⟩)⟩`. -/
def pubC (E : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) (j : Fin m) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .pair (ctC π E j) (.hash CHsC.hmac (ctC π E j)
    (.pair (.fn CFn.fp₂ (.snd E)) (.fn CFn.fp₂ (.snd (enc₂C π j)))))

/-- The shared key `hxor(fp₁(snd(enc₂C j)), fp₁(snd E))` of the session `j`. -/
def keyC (E : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) (j : Fin m) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .hash CHsC.xor (.fn CFn.fp₁ (.snd (enc₂C π j))) (.fn CFn.fp₁ (.snd E))

/-- The ciphertext of the first KEM of the input. -/
def c₁In : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V := .fst (.fst .input)

/-- The tag of the input. -/
def tgIn : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V := .snd .input

/-- The decapsulated key of the second KEM of the input. -/
def k₂In : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .hash CHsC.decap₂ (.snd (.fst .input)) (.name CSymC.sk₂ ())

/-- The decapsulated key of the first KEM of the input. -/
def k₁In : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .hash CHsC.decap₁ (c₁In π) (.name CSymC.sk₁ ())

/-- The tag check of the input with the decapsulated key `D` of the first KEM. -/
def chkC (D : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .eq (tgIn π) (.hash CHsC.hmac (.fst .input) (.pair (.fn CFn.fp₂ D) (.fn CFn.fp₂ (k₂In π))))

/-- The shared key of a decapsulation with the decapsulated key `D` of the first KEM. -/
def dkeyC (D : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .hash CHsC.xor (.fn CFn.fp₁ (k₂In π)) (.fn CFn.fp₁ D)

/-- The refusal of the inputs `E j`: `false` at an input equal to some `E j`, `base` else. -/
def refuseC (E : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (base : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  (List.finRange m).foldr (fun j t => .ite (.eq .input (E j)) (.bool false) t) base

/-- The first KEM ciphertext of the challenge of the session `j`. -/
noncomputable def c₁J (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  .fst ((spotC π).spot j).encT

/-- The guard over the sessions: `B j` at the first session `j` whose first KEM ciphertext is
that of the input, `base` when there is none. -/
noncomputable def guardC (B : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (base : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V :=
  (List.finRange m).foldr (fun j t => .ite (.eq (c₁In π) (c₁J π j)) (B j) t) base

end Terms

/-! ## The real and the ideal combiner -/

/-- The post-processing of the combiner with the shared key `key E j` of the session `j` at the
challenge pair `E`: the publication of both public keys and of the seed of the second KEM, the
public encapsulation, the shared key and the coins of the second KEM of each session, and the
decapsulation refusing the challenges, checking the tag and outputting the sum of the session
parts. -/
noncomputable def postK (key : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (KcHole m) → Fin m →
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (KcHole m)) :
    KcPost (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) m where
  pubO := .pair (.pair (.var .pk) (pk₂C π)) (.name CSymC.sk₂ ())
  encO j := .pair (.pair (pubC π (.var (.ch j)) j) (key (.var (.ch j)) j)) (.name CSymC.r₂ j)
  ct := c₁In π
  decC := refuseC π (fun j => pubC π (.var (.ch j)) j) (chkC π (.var .dk))
  decO := dkeyC π (.var .dk)

/-- The post-processing of the real combiner: the shared key `hxor(fp₁(K₂), fp₁(K₁))`. -/
noncomputable def postC : KcPost (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) m :=
  postK π (keyC π)

/-- The post-processing of the ideal combiner: the shared key of the session `j` is the fresh
name `ke[j]`. -/
noncomputable def postS : KcPost (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) m :=
  postK π fun _ j => .fn CFn.fembE (.name CSymC.ke j)

/-- **The XOR-then-MAC combiner with a decapsulation oracle**, over `m` sessions and `n`
decapsulations. -/
noncomputable def combC (n : ℕ) :
    SqProto (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (kcpActs m n) :=
  kcpProtoU (postC π) (spotC π) n

/-- **The ideal combiner**: real public encapsulations, the fresh shared keys `ke[j]`, and the
decapsulation of every ciphertext that is not a challenge. -/
noncomputable def combCS (n : ℕ) :
    SqProto (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (kcpActs m n) :=
  kcpProtoU (postS π) (spotC π) n

/-! ## The intermediate protocols -/

/-- The MAC message `⟨⟨c₁, c₂⟩, fp₂(snd(enc₂C j))⟩` of the challenge of the session `j`. -/
noncomputable def mJ (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .pair (.pair (c₁J π j) (.fst (enc₂C π j))) (.fn CFn.fp₂ (.snd (enc₂C π j)))

/-- The tag `hmacN(mJ j, kk[j])` of the challenge of the session `j`. -/
noncomputable def tJ (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .hash CHsC.hmacN (mJ π j) (.name CSymC.kk j)

/-- The public encapsulation of the session `j`, its tag keyed by the name `kk[j]`. -/
noncomputable def pubJ (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .pair (.pair (c₁J π j) (.fst (enc₂C π j))) (tJ π j)

/-- The MAC message of the input: its pair of ciphertexts and the MAC part of the decapsulated
key of the second KEM. -/
noncomputable def uIn : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .pair (.fst .input) (.fn CFn.fp₂ (k₂In π))

/-- The tag check of the input against the key `kk[j]`. -/
noncomputable def chkN (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .eq (tgIn π) (.hash CHsC.hmacN (uIn π) (.name CSymC.kk j))

/-- The comparison of the MAC message and the tag of the input with those of the challenge of
the session `j`. -/
noncomputable def chkQ (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .eq (.pair (uIn π) (tgIn π)) (.pair (mJ π j) (tJ π j))

/-- The decapsulation output of the session `j` with the shared key `ke[j]`. -/
def outE (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .hash CHsC.xor (.fn CFn.fp₁ (k₂In π)) (.name CSymC.ke j)

/-- The decapsulation output of the session `j` with the session part `kd[j]`. -/
def outD (j : Fin m) : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .hash CHsC.xor (.fn CFn.fp₁ (k₂In π)) (.fn CFn.fembE (.name CSymC.kd j))

/-- The condition of a decapsulation with the check `cj j` at the sessions `j`. -/
noncomputable def decCond (cj : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  refuseC π (pubJ π) (guardC π cj (chkC π (k₁In π)))

/-- The output of a decapsulation with the output `oj j` at the sessions `j`. -/
noncomputable def decOut (oj : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  guardC π oj (dkeyC π (k₁In π))

/-- The output of the publication. -/
noncomputable def pubO : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  .pair (.pair (spotC π).pkT (pk₂C π)) (.name CSymC.sk₂ ())

/-- The protocol with the decapsulation check `cj j` and output `oj j` on the inputs whose first
KEM ciphertext is that of the session `j`, and the shared key `key j` of the session `j`. -/
noncomputable def protoB (cj oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (n : ℕ) : SqProto (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (kcpActs m n) where
  cond a := match a with
    | .dec => fun _ => decCond π cj
    | _ => fun _ => .bool true
  out a := match a with
    | .pub => fun _ => pubO π
    | .encap => fun j => .pair (.pair (pubJ π j) (key j)) (.name CSymC.r₂ j)
    | .dec => fun _ => decOut π oj
  dep _ _ _ _ := false

/-- The shared key of the side `b` of the one-time-pad step at the pad `ke[j]`. -/
noncomputable def keyX (b : Bool) (j : Fin m) :
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty :=
  (xorTmpl CSymC.ke CHsC.xor CFn.fembE b j).bind fun _ => .fn CFn.fp₁ (.snd (enc₂C π j))

/-- The protocol of an `euf` step: tag checks keyed by the names `kk[j]`. -/
noncomputable def protoE (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (n : ℕ) : SqProto (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (kcpActs m n) :=
  protoB π (chkN π) oj key n

/-- The protocol after an `euf` step: the tag checks compare with the challenges. -/
noncomputable def protoQ (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (n : ℕ) : SqProto (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (kcpActs m n) :=
  protoB π (chkQ π) oj key n

/-- The protocol of the one-time-pad step, side `b`: decapsulations refuse the first KEM
ciphertexts of the challenges. -/
noncomputable def protoK (b : Bool) (n : ℕ) :
    SqProto (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (kcpActs m n) :=
  protoB π (fun _ => .bool false) (fun _ => dkeyC π (k₁In π)) (keyX π b) n

/-! ## The steps -/

/-- The parse of the first KEM ciphertext inverts its message. -/
theorem cDecC_iff (x : SqMsg (cFunC π)) (c : C₁) : cDecC π x = some c ↔ x = cMsgC π c := by
  rcases x with _ | d | _ | _ | _
  all_goals try cases d
  all_goals simp [cDecC, c₁Of, cMsgC]

/-- A name occurs in no chain of conditionals over a list whose conditions, branches and base it
does not occur in. -/
theorem occurs_foldr_ite {V : Type} (s : CSymC) (x : cIdxC m s)
    (c t : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (hc : ∀ j, (c j).occurs s x = false) (ht : ∀ j, (t j).occurs s x = false)
    (hb : b.occurs s x = false) (l : List (Fin m)) :
    (l.foldr (fun j r => .ite (c j) (t j) r) b).occurs s x = false := by
  induction l <;> simp_all [STm.occurs]

/-- No context of the post-processing with a shared key that mentions no name of the shapes
mentions a name of the shapes. -/
theorem postK_avoids (key : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (KcHole m) → Fin m →
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (KcHole m))
    (hkey : ∀ j, (spotC π).AvoidsT (key (.var (.ch j)) j)) :
    (postK π key).Avoids (spotC π) := by
  refine ⟨?_, fun j => ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun i => ⟨?_, ?_⟩⟩ <;> simp [postK, pk₂C, STm.occurs]
  · refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · simp [postK, pubC, ctC, enc₂C, pk₂C, STm.occurs, (hkey j).1]
    · simp [postK, pubC, ctC, enc₂C, pk₂C, STm.occurs, ((hkey j).2 i).1]
    · simp [postK, pubC, ctC, enc₂C, pk₂C, STm.occurs, ((hkey j).2 i).2]
  · refine ⟨?_, fun i => ⟨?_, ?_⟩⟩ <;> simp [postK, c₁In, STm.occurs]
  · refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    all_goals
      simp only [postK, refuseC]
      exact occurs_foldr_ite π _ _ _ _ _
        (fun _ => by simp [pubC, ctC, enc₂C, pk₂C, STm.occurs]) (fun _ => rfl)
        (by simp [chkC, tgIn, k₂In, STm.occurs]) _
  · refine ⟨?_, fun i => ⟨?_, ?_⟩⟩ <;> simp [postK, dkeyC, k₂In, STm.occurs]

/-- No context of the real post-processing mentions a name of the shapes. -/
theorem postC_avoids : (postC (m := m) π).Avoids (spotC π) :=
  postK_avoids π _ fun j => ⟨by simp [keyC, enc₂C, pk₂C, STm.occurs],
    fun i => ⟨by simp [keyC, enc₂C, pk₂C, STm.occurs], by simp [keyC, enc₂C, pk₂C, STm.occurs]⟩⟩

/-- No context of the ideal post-processing mentions a name of the shapes. -/
theorem postS_avoids : (postS (m := m) π).Avoids (spotC π) :=
  postK_avoids π _ fun j => ⟨by simp [STm.occurs], fun i => ⟨by simp [STm.occurs],
    by simp [STm.occurs]⟩⟩

/-! ## Values of chains -/

/-- Substitution into a chain of conditionals is the chain of the substituted parts. -/
theorem bind_foldr_ite {V W : Type} (σ : V → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) W)
    (c t : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V) (l : List (Fin m)) :
    (l.foldr (fun j r => .ite (c j) (t j) r) b).bind σ =
      l.foldr (fun j r => .ite ((c j).bind σ) ((t j).bind σ) r) (b.bind σ) := by
  induction l <;> simp_all [STm.bind]

/-- Two chains of conditionals over a list, at two valuations, whose conditions have the same
truth values and whose branches and bases have values related by `Φ`, have values related by
`Φ`. -/
theorem eval_foldr_ite_congr (ν ν' : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km))
    (inp : SqMsg (cFunC π)) (c c' t t' : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (b b' : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (Φ : SqMsg (cFunC π) → SqMsg (cFunC π))
    (hc : ∀ j, ((c j).eval ν inp Empty.elim).isTrue = ((c' j).eval ν' inp Empty.elim).isTrue)
    (ht : ∀ j, Φ ((t j).eval ν inp Empty.elim) = (t' j).eval ν' inp Empty.elim)
    (hb : Φ (b.eval ν inp Empty.elim) = b'.eval ν' inp Empty.elim) (l : List (Fin m)) :
    Φ ((l.foldr (fun j r => .ite (c j) (t j) r) b).eval ν inp Empty.elim) =
      (l.foldr (fun j r => .ite (c' j) (t' j) r) b').eval ν' inp Empty.elim := by
  induction l with
  | nil => exact hb
  | cons j l ih =>
    simp only [List.foldr_cons, STm.eval, hc j]
    split
    · exact ht j
    · exact ih

/-! ## The `euf` steps -/

/-- A chain of conditionals over a list with at most `d` check sites in each condition and
branch has at most `d` check sites per element of the list beyond those of the base. -/
theorem chkCount_foldr_ite {V : Type} (k : CSymC) (d : ℕ)
    (c t : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (hd : ∀ j, (c j).chkCount k + (t j).chkCount k ≤ d) (l : List (Fin m)) :
    (l.foldr (fun j r => .ite (c j) (t j) r) b).chkCount k ≤ l.length * d + b.chkCount k := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, STm.chkCount, List.length_cons]
    have := hd j
    grind

/-- A chain of conditionals over a list whose conditions, branches and base have the name `k`
only as the key of `h₀` has `k` only as the key of `h₀`. -/
theorem keyPos_foldr_ite {V : Type} (k : CSymC) (h₀ : CHsC)
    (c t : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) V)
    (hc : ∀ j, (c j).KeyPos k h₀ = true) (ht : ∀ j, (t j).KeyPos k h₀ = true)
    (hb : b.KeyPos k h₀ = true) (l : List (Fin m)) :
    (l.foldr (fun j r => .ite (c j) (t j) r) b).KeyPos k h₀ = true := by
  induction l <;> simp_all [STm.KeyPos]

/-- The name `kk` occurs in `protoE` only as the key of `hmacN`. -/
theorem protoE_keyPos (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (hoj : ∀ j i, (oj j).occurs CSymC.kk i = false)
    (hkey : ∀ j i, (key j).occurs CSymC.kk i = false) (n : ℕ) :
    (protoE π oj key n).KeyPos CSymC.kk CHsC.hmacN := by
  have hJ : ∀ j : Fin m, (pubJ π j).KeyPos CSymC.kk CHsC.hmacN = true := by
    intro j
    simp [pubJ, tJ, mJ, c₁J, enc₂C, pk₂C, STm.KeyPos, STm.keyIdx, KccSpot.encT, KccSpot.pkT]
  intro a i
  cases a
  · simp [protoE, protoB, pubO, pk₂C, KcmSpot.pkT, STm.KeyPos]
  · refine ⟨rfl, ?_⟩
    simp only [protoE, protoB, STm.KeyPos, hJ i, STm.keyPos_of_occurs _ _ _ (hkey i),
      Bool.true_and, Bool.and_true]
    simp
  · refine ⟨keyPos_foldr_ite π _ _ _ _ _ (fun j => by simpa [STm.KeyPos] using hJ j)
      (fun _ => rfl) (keyPos_foldr_ite π _ _ _ _ _ (fun j => ?_) (fun j => ?_) ?_ _) _,
      keyPos_foldr_ite π _ _ _ _ _ (fun j => ?_) (fun j => STm.keyPos_of_occurs _ _ _ (hoj j))
        ?_ _⟩
    all_goals simp [chkN, uIn, chkC, dkeyC, k₁In, k₂In, c₁In, tgIn, c₁J, KccSpot.encT,
      KccSpot.pkT, STm.KeyPos, STm.keyIdx]

/-- Every action of `protoE` has at most `m` check sites at `kk`. -/
theorem protoE_chkCount (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (hoj : ∀ j i, (oj j).occurs CSymC.kk i = false)
    (hkey : ∀ j i, (key j).occurs CSymC.kk i = false) (n : ℕ) (a : (kcpActs m n).Act)
    (i : (kcpActs m n).Ix a) :
    ((protoE π oj key n).cond a i).chkCount CSymC.kk +
      ((protoE π oj key n).out a i).chkCount CSymC.kk ≤ m := by
  cases a
  · simp [protoE, protoB, pubO, pk₂C, KcmSpot.pkT, STm.chkCount]
  · simp [protoE, protoB, pubJ, tJ, mJ, c₁J, enc₂C, pk₂C, KccSpot.encT, KccSpot.pkT,
      STm.chkCount, STm.chkCount_of_occurs _ _ (hkey i)]
  · have h1 := chkCount_foldr_ite π CSymC.kk 0 (fun j => .eq .input (pubJ π j))
      (fun _ => .bool false) (guardC π (chkN π) (chkC π (k₁In π)))
      (fun j => by simp [pubJ, tJ, mJ, c₁J, enc₂C, pk₂C, KccSpot.encT, KccSpot.pkT,
        STm.chkCount]) (List.finRange m)
    have h2 := chkCount_foldr_ite π CSymC.kk 1 (fun j => .eq (c₁In π) (c₁J π j)) (chkN π)
      (chkC π (k₁In π))
      (fun j => by simp [chkN, uIn, c₁In, c₁J, tgIn, k₂In, KccSpot.encT, KccSpot.pkT,
        STm.chkCount, STm.keyIdx]) (List.finRange m)
    have h3 := chkCount_foldr_ite π CSymC.kk 0 (fun j => .eq (c₁In π) (c₁J π j)) oj
      (dkeyC π (k₁In π))
      (fun j => by simp [c₁In, c₁J, KccSpot.encT, KccSpot.pkT, STm.chkCount,
        STm.chkCount_of_occurs _ _ (hoj j)])
      (List.finRange m)
    have hb1 : (chkC (V := Empty) π (k₁In π)).chkCount CSymC.kk = 0 := by
      simp [chkC, tgIn, k₂In, k₁In, c₁In, STm.chkCount, STm.keyIdx]
    have hb2 : (dkeyC (V := Empty) π (k₁In π)).chkCount CSymC.kk = 0 := by
      simp [dkeyC, k₂In, k₁In, c₁In, STm.chkCount]
    simp only [List.length_finRange, hb1, hb2, mul_zero, mul_one, zero_add, add_zero] at h1 h2 h3
    change (refuseC π (pubJ π) (guardC π (chkN π) (chkC π (k₁In π)))).chkCount CSymC.kk +
      (guardC π oj (dkeyC π (k₁In π))).chkCount CSymC.kk ≤ m
    unfold refuseC guardC at *
    omega

/-- The revealed message of the session `j`: the MAC message of its challenge. -/
noncomputable def mstarC (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (j : Fin m) :
    SqMsg (cFunC π) :=
  (mJ π j).eval ν .empty Empty.elim

open Classical in
/-- Every reveal of `protoE` at a key `kk[j]` is of the challenge message of the session `j`. -/
theorem protoE_rev (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (hoj : ∀ j i, (oj j).occurs CSymC.kk i = false)
    (hkey : ∀ j i, (key j).occurs CSymC.kk i = false) (n : ℕ)
    (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (y : Entry (kcpActs m n) (SqMsg (cFunC π)))
    (d : HQuery (cFunC π) CSymC.kk) (hd : Sum.inl d ∈ (protoE π oj key n).entLog CSymC.kk ν y) :
    d.2 = mstarC π ν d.1 := by
  have hnil : ∀ t : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty,
      (∀ i, t.occurs CSymC.kk i = false) → ∀ inp',
        Sum.inl d ∉ t.chkLog CSymC.kk ν inp' Empty.elim := fun t ht inp' h => by
    rw [STm.chkLog_of_occurs _ _ _ _ t ht] at h
    simp at h
  have hJ : ∀ j inp', Sum.inl d ∈ (pubJ π j).chkLog CSymC.kk ν inp' Empty.elim →
      d.2 = mstarC π ν d.1 := by
    intro j inp' h
    simp only [pubJ, c₁J, KccSpot.encT, KccSpot.pkT, KcmSpot.spot, enc₂C, pk₂C, tJ, mJ,
      STm.chkLog, STm.keyIdx, reduceCtorEq, ↓reduceDIte, List.append_nil, List.nil_append,
      List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    subst h
    rfl
  have hG : ∀ (B : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
      (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty) inp',
      (∀ j, Sum.inl d ∉ (B j).chkLog CSymC.kk ν inp' Empty.elim) →
      Sum.inl d ∉ b.chkLog CSymC.kk ν inp' Empty.elim →
      Sum.inl d ∉ (guardC π B b).chkLog CSymC.kk ν inp' Empty.elim := by
    intro B b inp' hB hb h
    rcases STm.mem_chkLog_foldr _ _ _ _ _ _ _ _ _ h with ⟨j, h | h⟩ | h
    · exact hnil _ (fun i => by simp [c₁In, c₁J, KccSpot.encT, KccSpot.pkT, STm.occurs]) _ h
    · exact hB j h
    · exact hb h
  have hk₁ : ∀ i, (chkC (V := Empty) π (k₁In π)).occurs CSymC.kk i = false := fun i => by
    simp [chkC, tgIn, k₂In, k₁In, c₁In, STm.occurs]
  have hd₁ : ∀ i, (dkeyC (V := Empty) π (k₁In π)).occurs CSymC.kk i = false := fun i => by
    simp [dkeyC, k₂In, k₁In, c₁In, STm.occurs]
  rcases y with ⟨a, i, inp, ex, o⟩
  simp only [SqProto.entLog, List.mem_append] at hd
  rcases hd with hd | hd
  · cases a
    · simp [protoE, protoB, STm.chkLog] at hd
    · simp [protoE, protoB, STm.chkLog] at hd
    · change Sum.inl d ∈ (refuseC π (pubJ π) (guardC π (chkN π) (chkC π (k₁In π)))).chkLog
        CSymC.kk ν inp Empty.elim at hd
      rcases STm.mem_chkLog_foldr _ _ _ _ _ _ _ _ _ hd with ⟨j, h | h⟩ | h
      · rw [STm.chkLog_eq_of_not_hash _ _ _ _ _ _ (fun _ _ _ e => by cases e)] at h
        simp only [STm.chkLog, List.nil_append] at h
        exact hJ j inp h
      · simp [STm.chkLog] at h
      · exact absurd h (hG _ _ inp (fun j h' => by
          simp [chkN, uIn, tgIn, k₂In, STm.chkLog, STm.keyIdx] at h') (hnil _ hk₁ inp))
  · split at hd
    · cases a
      · exact absurd hd (hnil _ (fun i => by simp [protoE, protoB, pubO, pk₂C, KcmSpot.pkT,
          STm.occurs]) _)
      · change Sum.inl d ∈ (STm.pair (.pair (pubJ π i) (key i)) (.name CSymC.r₂ i)).chkLog
          CSymC.kk ν inp Empty.elim at hd
        simp only [STm.chkLog, List.mem_append] at hd
        rcases hd with (hd | hd) | hd
        · exact hJ i inp hd
        · exact absurd hd (hnil _ (hkey i) _)
        · simp at hd
      · exact absurd hd (hG _ _ inp (fun j => hnil _ (hoj j) inp) (hnil _ hd₁ inp))
    · simp at hd

/-- **The `euf` step.** A tag check keyed by `kk[j]` succeeds only at the challenge of the
session `j`. -/
theorem protoE_euf [NeZero m] [Fintype T] [Nonempty T] [DecidableEq T]
    (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (hoj : ∀ j i, (oj j).occurs CSymC.kk i = false)
    (hkey : ∀ j i, (key j).occurs CSymC.kk i = false) (n : ℕ) :
    Indist (protoE π oj key n).sys (protoQ π oj key n).sys fun _ Z =>
      ((Z.input.rounds * m : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC (gC π)) (eufRed (protoE π oj key n) CSymC.kk (tagMsg π) Z
          (Z.input.rounds * m)) :=
  SqProto.indist_of_euf_repl (protoE π oj key n) (protoQ π oj key n) CSymC.kk CHsC.hmacN
    (protoE_keyPos π oj key hoj hkey n) (tagMsg π) (fun _ _ h => by cases h; rfl) (gC π)
    (fun _ _ _ => rfl) m (protoE_chkCount π oj key hoj hkey n) rfl (mstarC π)
    (fun a i => by
      cases a
      · exact .refl _
      · exact .refl _
      · exact ChkRepl.foldr _ _ _ _ _ _ (fun _ => .refl _) (fun _ => .refl _)
          (ChkRepl.foldr _ _ _ _ _ _ (fun _ => .refl _)
            (fun j => ChkRepl.chk (k := CSymC.kk) (h₀ := CHsC.hmacN) (mstar := mstarC π)
              (tgIn π) (uIn π) (mJ π j) (tJ π j) j (fun _ _ => rfl) (fun _ _ => rfl))
            (.refl _) _) _)
    (fun _ _ _ _ => rfl) (protoE_rev π oj key hoj hkey n)

open Classical in
/-- A refusal chain over a list is `false` at an input equal to one of the refused values. -/
theorem eval_foldr_refuse_mem (E : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (inp : SqMsg (cFunC π)) :
    ∀ l : List (Fin m), (∃ j ∈ l, inp = (E j).eval ν inp Empty.elim) →
      (l.foldr (fun j t => .ite (.eq .input (E j)) (.bool false) t) b).eval ν inp Empty.elim =
        .bool false
  | [], h => by simp at h
  | j :: l, h => by
    rw [List.foldr_cons]
    change (if (Msg.bool (decide (inp = (E j).eval ν inp Empty.elim))).isTrue then Msg.bool false
      else (l.foldr (fun j t => .ite (.eq .input (E j)) (.bool false) t) b).eval ν inp
        Empty.elim) = _
    by_cases hj : inp = (E j).eval ν inp Empty.elim
    · grind [Msg.isTrue]
    · simp only [hj, decide_false, Msg.isTrue, Bool.false_eq_true, ite_false]
      obtain ⟨j', hj', h'⟩ := h
      rcases List.mem_cons.1 hj' with rfl | hj'
      · exact absurd h' hj
      · exact eval_foldr_refuse_mem E b ν inp l ⟨j', hj', h'⟩

/-- A chain of conditionals whose conditions all fail has the value of its base. -/
theorem eval_foldr_ite_of_false (c t : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (inp : SqMsg (cFunC π))
    (hc : ∀ j, ((c j).eval ν inp Empty.elim).isTrue = false) (l : List (Fin m)) :
    (l.foldr (fun j r => .ite (c j) (t j) r) b).eval ν inp Empty.elim =
      b.eval ν inp Empty.elim := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [STm.eval, hc j, ih]

/-- A chain of conditionals with `false` in every branch that holds has every condition
failing. -/
theorem isTrue_foldr_false (c : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (b : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (inp : SqMsg (cFunC π)) (l : List (Fin m))
    (h : ((l.foldr (fun j r => .ite (c j) (.bool false) r) b).eval ν inp Empty.elim).isTrue) :
    ∀ j ∈ l, ((c j).eval ν inp Empty.elim).isTrue = false := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, STm.eval] at h
    split at h
    · simp [Msg.isTrue] at h
    · rename_i hj
      intro j' hj'
      rcases List.mem_cons.1 hj' with rfl | hj'
      · simpa using hj
      · exact ih h j' hj'

open Classical in
/-- The comparison of the input with the challenge of the session `j` fails at an input other
than the public encapsulation of the session `j`. -/
theorem eval_chkQ (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (inp : SqMsg (cFunC π)) (j : Fin m)
    (h : inp ≠ (pubJ π j).eval ν inp Empty.elim) :
    (chkQ π j).eval ν inp Empty.elim = .bool false := by
  have hne : ¬ ((uIn π).pair (tgIn π)).eval ν inp Empty.elim =
      ((mJ π j).pair (tJ π j)).eval ν inp Empty.elim := by
    intro heq
    apply h
    simp only [STm.eval, uIn, tgIn, mJ, Msg.pair.injEq] at heq
    obtain ⟨⟨h1, -⟩, h2⟩ := heq
    simp only [pubJ, STm.eval]
    rcases inp with _ | _ | _ | ⟨a, b⟩ | _
    all_goals simp only [Msg.fst, Msg.snd] at h1 h2
    all_goals first | cases h1 | (conv_lhs => rw [h1, h2]); rfl
  change Msg.bool (decide (_ = _)) = _
  simp [hne]

open Classical in
/-- At an input that is no public encapsulation, every condition of the refusal fails. -/
theorem refuse_false (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (inp : SqMsg (cFunC π))
    (hex : ¬ ∃ j, inp = (pubJ π j).eval ν inp Empty.elim) (j : Fin m) :
    ((STm.eq STm.input (pubJ π j)).eval ν inp Empty.elim).isTrue = false := by
  change (Msg.bool (decide (inp = (pubJ π j).eval ν inp Empty.elim))).isTrue = false
  simp only [Msg.isTrue, decide_eq_false_iff_not]
  exact fun h => hex ⟨j, h⟩

open Classical in
/-- The decapsulation condition with the comparisons and the one with `false` at the sessions
have the same values. -/
theorem condVal_decCond_chkQ (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km))
    (inp : SqMsg (cFunC π)) :
    (decCond π (chkQ π)).eval ν inp Empty.elim =
      (decCond π (fun _ => .bool false)).eval ν inp Empty.elim := by
  simp only [decCond, refuseC]
  by_cases hex : ∃ j, inp = (pubJ π j).eval ν inp Empty.elim
  · obtain ⟨j, hj⟩ := hex
    rw [eval_foldr_refuse_mem π _ _ ν inp _ ⟨j, List.mem_finRange j, hj⟩,
      eval_foldr_refuse_mem π _ _ ν inp _ ⟨j, List.mem_finRange j, hj⟩]
  · rw [eval_foldr_ite_of_false π _ _ _ ν inp (refuse_false π ν inp hex),
      eval_foldr_ite_of_false π _ _ _ ν inp (refuse_false π ν inp hex)]
    refine eval_foldr_ite_congr π ν ν inp _ _ _ _ _ _ id (fun _ => rfl) (fun j => ?_) rfl _
    exact eval_chkQ π ν inp j fun h => hex ⟨j, h⟩

/-- The decapsulation branches that the refusal makes unreachable are removed. -/
theorem protoQ_dead (oj key : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (n : ℕ) :
    Indist (protoQ π oj key n).sys
      (protoB π (fun _ => .bool false) (fun _ => dkeyC π (k₁In π)) key n).sys fun _ _ => 0 := by
  have hcv : ∀ ν a i inp, (protoQ π oj key n).condVal ν a i inp =
      (protoB π (fun _ => .bool false) (fun _ => dkeyC π (k₁In π)) key n).condVal ν a i inp := by
    intro ν a i inp
    cases a
    · rfl
    · rfl
    · exact congrArg Msg.isTrue (condVal_decCond_chkQ π ν inp)
  refine SqProto.indist_of_condVal_outVal hcv (fun ν a i inp hc => ?_) rfl
  cases a
  · rfl
  · rfl
  · rw [hcv] at hc
    change ((decCond π fun _ => .bool false).eval ν inp Empty.elim).isTrue = true at hc
    simp only [decCond, refuseC] at hc
    by_cases hex : ∃ j, inp = (pubJ π j).eval ν inp Empty.elim
    · obtain ⟨j, hj⟩ := hex
      rw [eval_foldr_refuse_mem π _ _ ν inp _ ⟨j, List.mem_finRange j, hj⟩] at hc
      simp [Msg.isTrue] at hc
    · rw [eval_foldr_ite_of_false π _ _ _ ν inp (refuse_false π ν inp hex)] at hc
      have hj := isTrue_foldr_false π _ _ ν inp _ hc
      change (decOut π oj).eval ν inp Empty.elim = (decOut π _).eval ν inp Empty.elim
      simp only [decOut, guardC]
      rw [eval_foldr_ite_of_false π _ _ _ ν inp (fun j => hj j (List.mem_finRange j)),
        eval_foldr_ite_of_false π _ _ _ ν inp (fun j => hj j (List.mem_finRange j))]

/-! ## The split of the random keys -/

variable (m V₁ V₂ R₁ R₂ Ke Km) in
/-- The valuation `ν` with the session part of `kk[j]` and the value of `s[j]` exchanged, for
`s` the symbol `ke` or `kd`. -/
def splitFunC (s : CSymC) (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) :
    NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)
  | .sk₁ => ν .sk₁
  | .sk₂ => ν .sk₂
  | .r₁ => ν .r₁
  | .r₂ => ν .r₂
  | .kk => fun j => (if s = .ke then ν .ke j else ν .kd j, (ν .kk j).2)
  | .ke => fun j => if s = .ke then (ν .kk j).1 else ν .ke j
  | .kd => fun j => if s = .ke then ν .kd j else (ν .kk j).1

variable (m V₁ V₂ R₁ R₂ Ke Km) in
/-- **The split of the random keys.** The bijection of the valuations exchanging the session part
of `kk[j]` and the value of `s[j]`, an involution. -/
def splitC (s : CSymC) :
    NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km) ≃ NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km) where
  toFun := splitFunC m V₁ V₂ R₁ R₂ Ke Km s
  invFun := splitFunC m V₁ V₂ R₁ R₂ Ke Km s
  left_inv ν := by
    funext t; cases t <;> funext j <;> by_cases hs : s = .ke <;> simp [splitFunC, hs]
  right_inv ν := by
    funext t; cases t <;> funext j <;> by_cases hs : s = .ke <;> simp [splitFunC, hs]

open Classical in
/-- After a split of the random keys, the conditions of the protocol with the ideal challenges
are those of `protoE`: the tag check of a decapsulation whose first KEM ciphertext is that of the
session `j` is keyed by the MAC part of `kk[j]`. -/
theorem condVal_split (key : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (KcHole m) → Fin m →
    STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) (KcHole m))
    (oj key' : Fin m → STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty) (s : CSymC) (n : ℕ)
    (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km)) (a : (kcpActs m n).Act) (i : (kcpActs m n).Ix a)
    (inp : SqMsg (cFunC π)) :
    (kcpProto (postK π key) (spotC π) (fun _ => false) n).condVal
        (splitC m V₁ V₂ R₁ R₂ Ke Km s ν) a i inp = (protoE π oj key' n).condVal ν a i inp := by
  cases a
  · rfl
  · rfl
  · simp only [SqProto.condVal, kcpProto, kcpProtoB, kcpProtoH, protoE, protoB, postK, decCond,
      refuseC, guardC, bind_foldr_ite]
    refine congrArg Msg.isTrue (eval_foldr_ite_congr π (splitC m V₁ V₂ R₁ R₂ Ke Km s ν) ν inp
      _ _ _ _ _ _ id (fun j => ?_) (fun j => rfl) ?_ _)
    · simp only [STm.eval, STm.bind, pubC, ctC, enc₂C, pk₂C, pubJ, tJ, mJ, c₁J, KcmSpot.holeT,
        KcmSpot.chT, KccSpot.idealT, KccSpot.encT, KccSpot.pkT, KcmSpot.spot, ite_false,
        Bool.false_eq_true]
      rfl
    · simp only [id, chkC, STm.bind, KcmSpot.holeT, kcDch, tgIn, k₂In, c₁In]
      simp only [STm.eval]
      refine eval_foldr_ite_congr π (splitC m V₁ V₂ R₁ R₂ Ke Km s ν) ν inp _ _ _ _ _ _
        (fun v => Msg.bool (decide (Msg.snd inp = macSemC π (Msg.fst inp)
          (Msg.pair (fnSemC π CFn.fp₂ v) (fnSemC π CFn.fp₂
            (dec₂Sem π (Msg.fst inp).snd
              (Msg.name CSymC.sk₂ (splitC m V₁ V₂ R₁ R₂ Ke Km s ν CSymC.sk₂ ()))))))))
        (fun j => ?_) (fun j => ?_) ?_ _
      · simp only [STm.eval, KcmSpot.chT, KccSpot.idealT, KccSpot.encT, KccSpot.pkT,
          KcmSpot.spot, c₁J, ite_false, Bool.false_eq_true]
        rfl
      · simp only [macSemC, fnSemC, STm.eval, splitC, Equiv.coe_fn_mk, KcmSpot.chT,
          Bool.false_eq_true, ↓reduceIte, KccSpot.idealT, splitFunC, dec₂Sem, chkN, tgIn, uIn,
          k₂In, macNSem, macG, Msg.bool.injEq]
        bool_cases <;> rfl
      · simp [STm.eval, k₁In, c₁In, splitC, splitFunC]
        grind

open Classical in
/-- The split of the random keys at the real end: the session part of `kk[j]` is the name
`ke[j]`, the MAC part the key of `hmacN`. -/
theorem protoE_splitE (n : ℕ) :
    Indist (kcpProto (postC (m := m) π) (spotC π) (fun _ => false) n).sys
      (protoE π (outE π) (keyX π true) n).sys fun _ _ => 0 := by
  refine indist_of_valEquiv (splitC m V₁ V₂ R₁ R₂ Ke Km .ke) (fun ν a i inp => ?_)
    (fun ν a i inp => ?_) rfl
  · exact condVal_split π _ _ _ .ke n ν a i inp
  · cases a
    · rfl
    · simp only [SqProto.outVal, kcpProto, kcpProtoB, kcpProtoH, protoE, protoB, postC, postK,
        STm.bind, STm.eval]
      refine congrArg₂ Msg.pair (congrArg₂ Msg.pair ?_ ?_) rfl
      · simp only [STm.eval, STm.bind, pubC, ctC, enc₂C, pk₂C, pubJ, tJ, mJ, c₁J,
          KcmSpot.holeT, KcmSpot.chT, KccSpot.idealT, KccSpot.encT, KccSpot.pkT, KcmSpot.spot,
          ite_false, Bool.false_eq_true]
        rfl
      · simp [STm.eval, STm.bind, keyC, keyX, xorTmpl, enc₂C, pk₂C, KcmSpot.holeT, KcmSpot.chT,
          KccSpot.idealT, fnSemC, splitC, splitFunC, xorSemC, keyOfC, Msg.snd]
    · simp only [SqProto.outVal, kcpProto, kcpProtoB, kcpProtoH, protoE, protoB, postC, postK,
        decOut, guardC, dkeyC, STm.bind, KcmSpot.holeT, kcDch]
      simp only [STm.eval]
      refine eval_foldr_ite_congr π (splitC m V₁ V₂ R₁ R₂ Ke Km .ke ν) ν inp _ _ _ _ _ _
        (fun v => xorSemC (fnSemC π CFn.fp₁ ((k₂In π).eval ν inp Empty.elim))
          (fnSemC π CFn.fp₁ v)) (fun j => ?_) (fun j => ?_) ?_ _
      · simp only [STm.eval, KcmSpot.chT, KccSpot.idealT, KccSpot.encT, KccSpot.pkT,
          KcmSpot.spot, c₁J, c₁In, ite_false, Bool.false_eq_true]
        rfl
      · simp [STm.eval, outE, KcmSpot.chT, KccSpot.idealT, fnSemC, splitC, splitFunC, xorSemC,
          keyOfC, Msg.snd]
      · rfl
theorem protoE_splitD (n : ℕ) :
    Indist (kcpProto (postS (m := m) π) (spotC π) (fun _ => false) n).sys
      (protoE π (outD π) (keyX π false) n).sys fun _ _ => 0 := by
  refine indist_of_valEquiv (splitC m V₁ V₂ R₁ R₂ Ke Km .kd) (fun ν a i inp => ?_)
    (fun ν a i inp => ?_) rfl
  · exact condVal_split π _ _ _ .kd n ν a i inp
  · cases a
    · rfl
    · simp only [SqProto.outVal, kcpProto, kcpProtoB, kcpProtoH, protoE, protoB, postS, postK,
        STm.bind, STm.eval]
      refine congrArg₂ Msg.pair (congrArg₂ Msg.pair ?_ ?_) rfl
      · simp only [STm.eval, STm.bind, pubC, ctC, enc₂C, pk₂C, pubJ, tJ, mJ, c₁J,
          KcmSpot.holeT, KcmSpot.chT, KccSpot.idealT, KccSpot.encT, KccSpot.pkT, KcmSpot.spot,
          ite_false, Bool.false_eq_true]
        rfl
      · simp [STm.eval, STm.bind, keyX, xorTmpl, fnSemC, splitC, splitFunC]
    · simp only [SqProto.outVal, kcpProto, kcpProtoB, kcpProtoH, protoE, protoB, postS, postK,
        decOut, guardC, dkeyC, STm.bind, KcmSpot.holeT, kcDch]
      simp only [STm.eval]
      refine eval_foldr_ite_congr π (splitC m V₁ V₂ R₁ R₂ Ke Km .kd ν) ν inp _ _ _ _ _ _
        (fun v => xorSemC (fnSemC π CFn.fp₁ ((k₂In π).eval ν inp Empty.elim))
          (fnSemC π CFn.fp₁ v)) (fun j => ?_) (fun j => ?_) ?_ _
      · simp only [STm.eval, KcmSpot.chT, KccSpot.idealT, KccSpot.encT, KccSpot.pkT,
          KcmSpot.spot, c₁J, c₁In, ite_false, Bool.false_eq_true]
        rfl
      · simp [STm.eval, outD, KcmSpot.chT, KccSpot.idealT, fnSemC, splitC, splitFunC, xorSemC,
          keyOfC, Msg.snd]
      · rfl

/-! ## The one-time-pad step -/

/-- The session part a message stands for, `0` for a message that stands for none. -/
def kDecC (x : SqMsg (cFunC π)) : Ke := (keyOfC x).getD 0

/-- The slot specification of the side `b` of the one-time-pad equivalence with the names
`ke[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xSpecC (b : Bool) (q : ℕ) :=
  xorSpec (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km) (F := cFunC π) CSymC.ke CHsC.xor CFn.fembE
    (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The side `b` of the one-time-pad equivalence with the names `ke[j]` as pads. -/
noncomputable abbrev xSideC (b : Bool) (q : ℕ) :=
  xorSide (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km) (F := cFunC π) CSymC.ke CHsC.xor CFn.fembE
    (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The one-time-pad equivalence with the names `ke[j]` as pads, at the call bound `q`. -/
noncomputable abbrev xEC (q : ℕ) :=
  xorEquiv (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km) (F := cFunC π) CSymC.ke CHsC.xor CFn.fembE
    (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) q

/-- The signature extension of the one-time-pad step. -/
noncomputable abbrev xExtC :=
  xorExt (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km) (F := cFunC π) CSymC.ke (kDecC π) CDat.ke

/-- **The simulator of the one-time-pad step**: the shared key of the session `j` is the call of
`xor` at the offset `j` on the session part of the key of the second KEM; everything else is
computed from the names, which do not include the pads. -/
noncomputable def xorSimC (n : ℕ) : SimProto (xorIface (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km)
    CSymC.ke (kDecC π) CDat.ke) (kcpActs m n) where
  cond a := match a with
    | .dec => fun _ => (decCond π fun _ => .bool false).toDTm Empty.elim
    | _ => fun _ => .bool true
  out a := match a with
    | .pub => fun _ => (pubO π).toDTm Empty.elim
    | .encap => fun j => .pair (.pair ((pubJ π j).toDTm Empty.elim)
        (.call () j fun _ => (STm.fn CFn.fp₁ (.snd (enc₂C π j))).toDTm Empty.elim))
        (.name CSymC.r₂ j)
    | .dec => fun _ => (decOut π fun _ => dkeyC π (k₁In π)).toDTm Empty.elim
  dep _ _ _ _ := false

/-- Before the encapsulation of the session `j`, the flag of the pad `ke[j]` holds `false` in the
replayed state of the raw form of `xorSimC` against the side `b`. -/
theorem xorSimC_replay (n : ℕ) (b : Bool) (q : ℕ) (ν : NameVal (cNamesC m V₁ V₂ R₁ R₂ Ke Km))
    (j : Fin m) :
    ∀ h : SqHist (cFunC π) (kcpActs m n),
      (⟨KcpAct.encap, j⟩ : (a : KcpAct) × kcpIx m n a) ∉ h.map Entry.key →
      (xSpecC π b q).cellsOf (fun _ => q) (fun _ => 0)
          (((xorSimC π n).toRaw (xExtC π)).replay (xSideC π b q) ν h) (offNum j) =
        msgVal (.bool false)
  | [], _ => xorSpec_initMem_cell (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km)
      (F := cFunC π) CSymC.ke CHsC.xor CFn.fembE
      (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q _ j
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := xorSimC_replay n b q ν j h hx.2
    have hcells : ∀ k s (i : Fin m) args, i ≠ j →
        (xSpecC π b q).cellsOf (fun _ => q) (fun _ => 0)
          ((xSpecC π b q).next (fun _ => q) (fun _ => 0) k s () i args)
            (offNum j) =
        (xSpecC π b q).cellsOf (fun _ => q) (fun _ => 0) s (offNum j) := by
      intro k s i args hi
      rw [xorSpec_cellsOf_next (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km)
        (F := cFunC π) CSymC.ke CHsC.xor CFn.fembE
        (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _ _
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
      · simp only [SimProto.toRaw, DTm.toRaw, xorSimC, DTm.post, DTm.postSeq, post_toDTm]
        exact (hcells _ _ i _ hij).trans ih
      · exact ih
    | pub =>
      split <;> simp only [SimProto.toRaw, DTm.toRaw, xorSimC, DTm.post, post_toDTm] <;> exact ih
    | dec =>
      split <;> simp only [SimProto.toRaw, xorSimC, post_toDTm] <;> exact ih

/-- The raw form of a simulator term of a term without the pads `ke[j]` samples no name of a side
of the one-time-pad step. -/
theorem simNames_xor (n : ℕ) (b : Bool) (q : ℕ)
    (t : STm (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) Empty)
    (ht : ∀ i, t.occurs CSymC.ke i = false) :
    ((t.toDTm (I := xorIface CSymC.ke (kDecC π) CDat.ke) (A := kcpActs m n) Empty.elim).toRaw
      (xExtC π)).SimNames (xSideC π b q) := by
  rw [STm.toRaw_toDTm]
  refine STm.simNames_toDTm _ _ (fun x => x.elim) t (fun s j hs => ?_)
  have hs' : s ≠ CSymC.ke := by
    rintro rfl
    rw [ht j] at hs
    exact Bool.false_ne_true hs
  simp [xSideC, xorSide, EquivSide.ofTmpl, SlotSpec.lens, nameLens, xorSpec, hs',
    mem_prfNames (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km)]

/-- The pads `ke[j]` occur in no decapsulation condition of `protoK`. -/
theorem occurs_decCond (i : Fin m) :
    (decCond π fun _ => .bool false).occurs CSymC.ke i = false := by
  unfold decCond refuseC guardC
  refine occurs_foldr_ite π _ _ _ _ _ (fun j => ?_) (fun _ => rfl) ?_ _
  · simp [pubJ, tJ, mJ, c₁J, enc₂C, pk₂C, KccSpot.encT, KccSpot.pkT, STm.occurs]
  · refine occurs_foldr_ite π _ _ _ _ _ (fun j => ?_) (fun _ => rfl) ?_ _
    · simp [c₁In, c₁J, KccSpot.encT, KccSpot.pkT, STm.occurs]
    · simp [chkC, tgIn, k₂In, k₁In, c₁In, STm.occurs]

/-- The pads `ke[j]` occur in no decapsulation output of `protoK`. -/
theorem occurs_decOut (i : Fin m) :
    (decOut π fun _ => dkeyC π (k₁In π)).occurs CSymC.ke i = false := by
  unfold decOut guardC
  refine occurs_foldr_ite π _ _ _ _ _ (fun j => ?_) (fun _ => ?_) ?_ _
  · simp [c₁In, c₁J, KccSpot.encT, KccSpot.pkT, STm.occurs]
  all_goals simp [dkeyC, k₂In, k₁In, c₁In, STm.occurs]

/-- The raw form of the simulator of the one-time-pad step deduces `protoK b` against the side
`b` at the call bound of the budget of `xorSimC`. -/
theorem xorSimC_deduces (n : ℕ) (b : Bool) :
    ∃ Inv, ((xorSimC (m := m) π n).toRaw (xExtC π)).Deduces
      (xSideC π b (xorSimC (m := m) π n).budget) (protoK π b n) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget
    (xSpecC π b (xorSimC (m := m) π n).budget)
    (fun _ => (xorSimC (m := m) π n).budget) (fun _ => 0) (fun _ => le_rfl) _ _
    (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw]
    rfl
  · intro o ix ν inp ρ
    cases b <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, prevFree_toDTm_empty _ _⟩
    · exact ⟨trivial, ⟨⟨prevFree_toDTm_empty _ _, fun _ => prevFree_toDTm_empty _ _⟩, trivial⟩⟩
    · exact ⟨prevFree_toDTm_empty _ _, prevFree_toDTm_empty _ _⟩
  · intro a i
    cases a
    · rfl
    · rfl
    · simp only [SimProto.toRaw, xorSimC]
      exact proj_toDTm_empty (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _
  · intro a i
    cases a
    · simp only [SimProto.toRaw, xorSimC]
      exact proj_toDTm_empty (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _
    · simp only [SimProto.toRaw, xorSimC, DTm.toRaw, DTm.proj, protoK, protoB]
      cases b <;> rfl
    · simp only [SimProto.toRaw, xorSimC]
      exact proj_toDTm_empty (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _
  · intro a i
    cases a
    · exact ⟨trivial, simNames_xor π n b _ _ fun _ => by
        simp [pubO, pk₂C, KcmSpot.pkT, STm.occurs]⟩
    · refine ⟨trivial, ⟨⟨simNames_xor π n b _ _ fun _ => by
        simp [pubJ, tJ, mJ, c₁J, enc₂C, pk₂C, KccSpot.encT, KccSpot.pkT, STm.occurs], ?_⟩, ?_⟩⟩
      · exact fun _ => simNames_xor π n b _ _ fun _ => by simp [enc₂C, pk₂C, STm.occurs]
      · simp [DTm.toRaw, DTm.SimNames, EquivSide.ofTmpl, SlotSpec.lens, nameLens, xSpecC,
          xorSpec, mem_prfNames (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km)]
    · exact ⟨simNames_xor π n b _ _ (occurs_decCond π), simNames_xor π n b _ _ (occurs_decOut π)⟩
  · intro ν h e _ hen
    rcases e with ⟨a, i, inp⟩
    cases a with
    | encap =>
      have hr := xorSimC_replay π n b (xorSimC π n).budget ν i h hen.1
      refine ⟨trivial, fun _ => ?_⟩
      simp only [SimProto.toRaw, xorSimC, DTm.toRaw, DTm.PreP, DTm.post]
      refine ⟨⟨preP_toDTm (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _ _ _ _ _ _ _,
        ⟨⟨preP_toDTm (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _ _ _ _ _ _ _,
          trivial⟩, ⟨_, rfl⟩, ?_⟩⟩, trivial⟩
      exact (xorSpec_cond_eval (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km) (F := cFunC π) CSymC.ke
        CHsC.xor CFn.fembE (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b _ i
        _ _).2 ((congrArg (fun c => asMsg (c (offNum i)))
          ((xSpecC π b _).callMem_cell _ _ _ _)).trans (congrArg asMsg hr))
    | pub =>
      refine ⟨trivial, fun _ => ?_⟩
      simp only [SimProto.toRaw, xorSimC]
      exact preP_toDTm (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _ _ _ _ _ _ _
    | dec =>
      simp only [SimProto.StepPreP, SimProto.toRaw, xorSimC]
      exact ⟨preP_toDTm (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _ _ _ _ _ _ _,
        fun _ => preP_toDTm (I := xorIface CSymC.ke (kDecC π) CDat.ke) (xExtC π) _ _ _ _ _ _ _ _⟩

/-- **The one-time-pad step** at the pads `ke[j]`. -/
theorem protoK_xor (n : ℕ) :
    Indist (protoK (m := m) π true n).sys (protoK π false n).sys fun _ _ => 0 := by
  obtain ⟨_, hXL⟩ := xorSimC_deduces (m := m) π n true
  obtain ⟨_, hXR⟩ := xorSimC_deduces (m := m) π n false
  have h3 := crypto_rule (xEC (m := m) π (xorSimC (m := m) π n).budget) _ _ _ hXL hXR
  have hc : ∀ (o : Unit) (ix : Fin m) (ms : Fin 1 → SqMsg (cFunC π)),
      (fun y => if wfSlot (xExtC (m := m) π) (fun _ : Unit => 1) y = none then 1 else 0)
        (((xorIface CSymC.ke (kDecC π) CDat.ke).toRaw (xExtC (m := m) π)).query o ix ms) =
          0 := by
    intro o ix ms
    have := wfSlot_argVals (xExtC (m := m) π) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × Fin m) ms
    change (if wfSlot (xExtC (m := m) π) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × Fin m), SlotSpec.argVals (xExtC (m := m) π) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h3 ζ) fun Z => ?_
  have hq := ((xorSimC π n).toRaw (xExtC (m := m) π)).isQueryBound_reduction_budget Z
  rw [SimProto.budget_toRaw] at hq
  have hx := xorEquiv_adv (N := cNamesC m V₁ V₂ R₁ R₂ Ke Km) (F := cFunC π) CSymC.ke CHsC.xor
    CFn.fembE (kDecC π) CDat.ke (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (xorSimC (m := m) π n).budget
    (((xorSimC π n).toRaw (xExtC (m := m) π)).oprot.reduction Z)
    (((xorSimC π n).toRaw (xExtC (m := m) π)).isQueryBoundBy_reduction_zero _ hc Z) hq
  exact hx.le

/-! ## The bound -/

section KEMSteps

variable [DecidableEq C₁] (S : KEM.Games.Scheme PK₁ SK₁ (Ke × Km) C₁)
  (hkg : S.keygen = (PMF.uniformFintype V₁).map π.kg₁)
  (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R₁).map (π.ec₁ pk))
  (hdk : S.decaps = π.dk₁)

omit [DecidableEq C₁] in
include hdk in
/-- The combiner of a post-processing is the protocol with the guard, under perfect correctness
of the first KEM. -/
theorem postK_guard (P : KcPost (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) m) (n : ℕ)
    (hcorr : ∀ v w, π.dk₁ (π.kg₁ v).2 (π.ec₁ (π.kg₁ v).1 w).2 = some (π.ec₁ (π.kg₁ v).1 w).1) :
    Indist (kcpProtoU P (spotC π) n).sys (kcpProto P (spotC π) (fun _ => true) n).sys
      fun _ _ => 0 :=
  kcpProtoU_guard P (spotC π) S π.kg₁ π.ec₁ (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π)
    (cDecC π) (fun _ => rfl) (fun _ _ => rfl) (fun v x => by rw [hdk]; rfl) (cDecC_iff π) n
    (by rw [hdk]; exact hcorr) (fun _ => rfl)

include hkg henc hdk in
/-- **The KEM IND-CCA step** of a post-processing that avoids the shapes: the challenges of the
first KEM become ideal. -/
theorem postK_kem (P : KcPost (cNamesC m V₁ V₂ R₁ R₂ Ke Km) (cFunC π) m)
    (hP : P.Avoids (spotC π)) (n : ℕ) :
    Indist (kcpProto P (spotC π) (fun _ => true) n).sys
      (kcpProto P (spotC π) (fun _ => false) n).sys fun _ Z =>
      ∑ j : Fin m, KEM.Games.indccaAdvantage S (kemCcaRed (cDecC π)
        (kcpSim (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) P (spotC π) n j
          (hybSelK j.val)).budget
        ((kcpSim (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) P (spotC π) n j
          (hybSelK j.val)).oprot.reduction Z)) :=
  kcpProto_kemCca P (spotC π) (by grind) (by grind) (by grind) hP S
    π.kg₁ π.ec₁ (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) (cDecC π) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun v x => by rw [hdk]; rfl) rfl (cDecC_iff π) hkg henc n

include hkg henc hdk in
/-- **CCA robustness of the XOR-then-MAC combiner.** The real combiner with a decapsulation
oracle and the combiner with the fresh shared keys `ke[j]` and the same decapsulation oracle are
equivalent with bound, at the environment `Z`, the sum over the sessions of the IND-CCA
advantages of the first KEM against `kemCcaRed` run on the reductions of `Z` against the hybrid
simulators `kcpSim` of the real and of the ideal combiner, plus `t * m` times the EUF-CMA
advantages of `eufRed` against the MAC `gC` at the two `euf` steps, `t` the number of
activations. The second KEM is arbitrary and its seed and coins are output; the first KEM is
perfectly correct. -/
theorem combC_cca [NeZero m] [Fintype T] [Nonempty T] [DecidableEq T] (n : ℕ)
    (hcorr : ∀ v w, π.dk₁ (π.kg₁ v).2 (π.ec₁ (π.kg₁ v).1 w).2 = some (π.ec₁ (π.kg₁ v).1 w).1) :
    Indist (combC (m := m) π n).sys (combCS π n).sys fun _ Z =>
      ∑ j : Fin m, KEM.Games.indccaAdvantage S (kemCcaRed (cDecC π)
          (kcpSim (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) (postC π) (spotC π) n j
            (hybSelK j.val)).budget
          ((kcpSim (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) (postC π) (spotC π) n j
            (hybSelK j.val)).oprot.reduction Z)) +
        ((Z.input.rounds * m : ℕ) : ℝ≥0∞) *
          EUF_CMA_Adv (hashMAC (gC π)) (eufRed (protoE π (outE π) (keyX π true) n) CSymC.kk
            (tagMsg π) Z (Z.input.rounds * m)) +
        ((Z.input.rounds * m : ℕ) : ℝ≥0∞) *
          EUF_CMA_Adv (hashMAC (gC π)) (eufRed (protoE π (outD π) (keyX π false) n) CSymC.kk
            (tagMsg π) Z (Z.input.rounds * m)) +
        ∑ j : Fin m, KEM.Games.indccaAdvantage S (kemCcaRed (cDecC π)
          (kcpSim (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) (postS π) (spotC π) n j
            (hybSelK j.val)).budget
          ((kcpSim (pkMsgC π) (cMsgC π) (kMsgC π) (dMsgC π) (postS π) (spotC π) n j
            (hybSelK j.val)).oprot.reduction Z)) := by
  have hoE : ∀ (j : Fin m) i, (outE π j).occurs CSymC.kk i = false := by
    intro j i; simp [outE, k₂In, STm.occurs]
  have hoD : ∀ (j : Fin m) i, (outD π j).occurs CSymC.kk i = false := by
    intro j i; simp [outD, k₂In, STm.occurs]
  have hkX : ∀ b (j : Fin m) i, (keyX π b j).occurs CSymC.kk i = false := by
    intro b j i; cases b <;> simp [keyX, xorTmpl, STm.bind, enc₂C, pk₂C, STm.occurs]
  have h1 := ((((((postK_guard π S hdk (postC π) n hcorr).trans
    (postK_kem π S hkg henc hdk (postC π) (postC_avoids π) n)).trans
    (protoE_splitE π n)).trans (protoE_euf π (outE π) (keyX π true) hoE (hkX true) n)).trans
    (protoQ_dead π (outE π) (keyX π true) n)).trans (protoK_xor π n))
  have h2 := ((((postK_guard π S hdk (postS π) n hcorr).trans
    (postK_kem π S hkg henc hdk (postS π) (postS_avoids π) n)).trans
    (protoE_splitD π n)).trans (protoE_euf π (outD π) (keyX π false) hoD (hkX false) n)).trans
    (protoQ_dead π (outD π) (keyX π false) n)
  intro ζ
  refine DistC.mono ((h1.trans fun ζ => (h2 ζ).symm) ζ) fun Z => le_of_eq ?_
  simp only [zero_add, add_zero]
  ac_rfl

end KEMSteps

end Examples.KEMCombXorMacCCA

end CatCrypt.Crypto.SquirrelLogic

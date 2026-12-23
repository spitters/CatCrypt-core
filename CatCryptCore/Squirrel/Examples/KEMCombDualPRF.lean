/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.PRFOnce
public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Squirrel.Quantum

/-!
# The dual-PRF combiner of two KEMs: CPA robustness

The dual-PRF combiner of Bindel, Brendel, Fischlin, Goncalves and Stebila ("Hybrid Key
Encapsulation Mechanisms and Authenticated Key Exchange", PQCrypto 2019) of a first KEM
`(kg₁, ec₁)` and a second KEM `(kg₂, ec₂)`: the public key is the pair of the two public keys,
the public encapsulation of session `j` is the pair `⟨c₁, c₂⟩` of the two ciphertexts, and the
shared key is `kdf(⟨c₁, c₂⟩, dprf(K₂, K₁))`. The dual PRF is written with its key in the second
argument, `dualprf(K₁, K₂) = dprf(K₂, K₁)`, so that both hashes are PRFs keyed by their second
argument, `dprf(m, k) = H₁ k m` and `kdf(m, k) = H₂ k m`. The second KEM is broken: its key seed
and its coins are output. This is the case study `bikem/biKEM_from_KEM_dualPRF_cpa.sp` of
Baelde, Dallon, Delaune, Jacomme and Koutsos, "Robust Logical Foundations for Mechanizing
Post-Quantum Cryptography in Squirrel" (CCS 2026), for `m` sessions.

The real combiner `comb true` is equivalent to the combiner `combI`, whose shared key of session
`j` is the fresh name `rnd[j]`, with bound the sum of the IND-CPA advantages of the first KEM
against the reductions `kemCpaRed`, the PRF advantage of `H₁` against `prfRed` at the protocol
`protoK`, and the PRF advantage of `H₂` against `prfRed` at the protocol `protoM`. The proof is
the `crypto` rule at the KEM equivalence of the first KEM, a rewriting by equal values, the rule
`prf_once` at the keys `kk[j]` of `dprf`, each used once, a rewriting by equal values, the rule
`prf_once` at the keys `kk'[j]` of `kdf`, each used once, and a rewriting by equal values. The
bound holds against quantum environments with a classical interface at their behavioral
environments (`comb_real_or_random_quantum`).

## Main results

* `cNames`, `Prims`, `cFun` — the names, the primitives and the function signature.
* `proto`, `comb`, `combI` — the combiner with the first encapsulations and the shared keys as
  parameters, the combiner with real or ideal first encapsulations, and the combiner with fresh
  shared keys.
* `kemSim` — the simulator of the KEM step.
* `protoK`, `protoM` — the protocols at which the two PRF steps apply.
* `comb_real_or_random` — the classical bound.
* `comb_real_or_random_quantum` — the bound against quantum environments.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombDualPRF

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## Names and function symbols -/

/-- Name symbols: the key seeds of the two KEMs, their coins, the random keys of the first KEM,
the fresh dual-PRF outputs and the fresh shared keys. -/
inductive CSym
  | sk₁
  | sk₂
  | r₁
  | r₂
  | kk
  | kk'
  | rnd
  deriving DecidableEq

/-- The seven name symbols. -/
instance CSym.fintype : Fintype CSym :=
  ⟨{.sk₁, .sk₂, .r₁, .r₂, .kk, .kk', .rnd}, fun x => by cases x <;> simp⟩

/-- Index types: one key seed per KEM; the other names per session. -/
abbrev cIdx (m : ℕ) : CSym → Type
  | .sk₁ => Unit
  | .sk₂ => Unit
  | .r₁ => Fin m
  | .r₂ => Fin m
  | .kk => Fin m
  | .kk' => Fin m
  | .rnd => Fin m

/-- Value types: seeds in `V₁`, `V₂`, coins in `R₁`, `R₂`, keys of the first KEM in `K`,
dual-PRF outputs in `Kd`, shared keys in `Ks`. -/
abbrev cVal (V₁ V₂ R₁ R₂ K Kd Ks : Type) : CSym → Type
  | .sk₁ => V₁
  | .sk₂ => V₂
  | .r₁ => R₁
  | .r₂ => R₂
  | .kk => K
  | .kk' => Kd
  | .rnd => Ks

/-- The index types are finite. -/
instance cIdx.fintype (m : ℕ) (s : CSym) : Fintype (cIdx m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance cIdx.decEq (m : ℕ) (s : CSym) : DecidableEq (cIdx m s) := by
  cases s <;> infer_instance

variable {m : ℕ} {V₁ V₂ R₁ R₂ K Kd Ks PK₁ SK₁ C₁ PK₂ SK₂ C₂ K₂ : Type} [Fintype V₁]
  [Nonempty V₁] [Fintype V₂] [Nonempty V₂] [Fintype R₁] [Nonempty R₁] [Fintype R₂] [Nonempty R₂]
  [Fintype K] [Nonempty K] [Fintype Kd] [Nonempty Kd] [Fintype Ks] [Nonempty Ks]

/-- The value types are finite. -/
instance cVal.fintype (s : CSym) : Fintype (cVal V₁ V₂ R₁ R₂ K Kd Ks s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance cVal.nonempty (s : CSym) : Nonempty (cVal V₁ V₂ R₁ R₂ K Kd Ks s) := by
  cases s <;> infer_instance

variable (m V₁ V₂ R₁ R₂ K Kd Ks) in
/-- The names of `m` sessions. -/
noncomputable abbrev cNames : NameSig where
  Sym := CSym
  Idx := cIdx m
  Val := cVal V₁ V₂ R₁ R₂ K Kd Ks

/-- Data of the messages: public keys and ciphertexts of both KEMs, keys of both KEMs, dual-PRF
outputs and shared keys. -/
inductive CDat (PK₁ C₁ PK₂ C₂ K K₂ Kd Ks : Type)
  /-- A public key of the first KEM. -/
  | pk₁ (p : PK₁)
  /-- A public key of the second KEM. -/
  | pk₂ (p : PK₂)
  /-- A ciphertext of the first KEM. -/
  | ct₁ (c : C₁)
  /-- A ciphertext of the second KEM. -/
  | ct₂ (c : C₂)
  /-- A key of the first KEM. -/
  | key₁ (k : K)
  /-- A key of the second KEM. -/
  | key₂ (k : K₂)
  /-- A dual-PRF output. -/
  | mid (k : Kd)
  /-- A shared key. -/
  | sh (k : Ks)

variable (m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂) in
/-- The messages. -/
abbrev CMsg := Msg (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (CDat PK₁ C₁ PK₂ C₂ K K₂ Kd Ks)

/-- Function symbols: the public keys of the seeds, and the embeddings of the names `kk`, `kk'`
and `rnd` into the keys. -/
inductive CFn
  | fpk₁
  | fpk₂
  | femb
  | fembM
  | fembS

/-- Hash symbols: the two encapsulations, the dual PRF keyed by its second argument, and the
key derivation keyed by its second argument. -/
inductive CHs
  | encap₁
  | encap₂
  | dprf
  | kdf
  deriving DecidableEq

variable (m V₁ V₂ R₁ R₂ K Kd Ks PK₁ SK₁ C₁ PK₂ SK₂ C₂ K₂) in
/-- The primitives: the two KEMs, the dual PRF `H₁` keyed by a key of the first KEM, and the
key derivation `H₂` keyed by a dual-PRF output. -/
structure Prims where
  /-- Key generation of the first KEM. -/
  kg₁ : V₁ → PK₁ × SK₁
  /-- Encapsulation of the first KEM: the key and the ciphertext. -/
  ec₁ : PK₁ → R₁ → K × C₁
  /-- Key generation of the second KEM. -/
  kg₂ : V₂ → PK₂ × SK₂
  /-- Encapsulation of the second KEM: the key and the ciphertext. -/
  ec₂ : PK₂ → R₂ → K₂ × C₂
  /-- The dual PRF with the key of the first KEM as its key. -/
  H₁ : K → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ → Kd
  /-- The key derivation with a dual-PRF output as its key. -/
  H₂ : Kd → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ → Ks

variable (π : Prims m V₁ V₂ R₁ R₂ K Kd Ks PK₁ SK₁ C₁ PK₂ SK₂ C₂ K₂)

/-- The dual PRF: `dprf(x, k) = H₁ k x` at a key of the first KEM or a random key name. -/
def dprfSem (x : CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂) :
    CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂
  | .dat (.key₁ a) => .dat (.mid (π.H₁ a x))
  | .name CSym.kk a => .dat (.mid (π.H₁ a x))
  | _ => .empty

/-- The key derivation: `kdf(x, k) = H₂ k x` at a dual-PRF output or a name `kk'`. -/
def kdfSem (x : CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂) :
    CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂
  | .dat (.mid a) => .dat (.sh (π.H₂ a x))
  | .name CSym.kk' a => .dat (.sh (π.H₂ a x))
  | _ => .empty

/-- The encapsulation of the first KEM. -/
def enc₁Sem : CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ →
    CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂
  | .dat (.pk₁ p), .name CSym.r₁ w =>
    .pair (.dat (.ct₁ (π.ec₁ p w).2)) (.dat (.key₁ (π.ec₁ p w).1))
  | _, _ => .empty

/-- The encapsulation of the second KEM. -/
def enc₂Sem : CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ →
    CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂
  | .dat (.pk₂ p), .name CSym.r₂ w =>
    .pair (.dat (.ct₂ (π.ec₂ p w).2)) (.dat (.key₂ (π.ec₂ p w).1))
  | _, _ => .empty

/-- The function symbols. -/
def fnSem : CFn → CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂ →
    CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂
  | .fpk₁, .name CSym.sk₁ v => .dat (.pk₁ (π.kg₁ v).1)
  | .fpk₂, .name CSym.sk₂ v => .dat (.pk₂ (π.kg₂ v).1)
  | .femb, .name CSym.kk w => .dat (.key₁ w)
  | .fembM, .name CSym.kk' w => .dat (.mid w)
  | .fembS, .name CSym.rnd w => .dat (.sh w)
  | _, _ => .empty

/-- The function signature over the primitives `π`. -/
noncomputable abbrev cFun : FunSig (cNames m V₁ V₂ R₁ R₂ K Kd Ks) where
  D := CDat PK₁ C₁ PK₂ C₂ K K₂ Kd Ks
  Fn := CFn
  Hs := CHs
  fn := fnSem π
  hash h := match h with
    | .encap₁ => enc₁Sem π
    | .encap₂ => enc₂Sem π
    | .dprf => dprfSem π
    | .kdf => kdfSem π

/-! ## The protocols -/

/-- Terms of the protocols. -/
abbrev CTm := STm (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) Empty

/-- The message of a public key of the first KEM. -/
def pkMsg (p : PK₁) : SqMsg (cFun π) := .dat (.pk₁ p)

/-- The message of a ciphertext of the first KEM. -/
def cMsg (c : C₁) : SqMsg (cFun π) := .dat (.ct₁ c)

/-- The message of a key of the first KEM. -/
def kMsg (k : K) : SqMsg (cFun π) := .dat (.key₁ k)

/-- The encapsulation shapes of the first KEM: the seed `sk₁`, the coins `r₁[j]` and the random
key `kk[j]` of the session `j`. -/
noncomputable abbrev spot : KemSpot (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) :=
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

/-- The public encapsulation `⟨fst(E), fst(hencap₂(fpk₂(sk₂), r₂[j]))⟩` of the session `j`. -/
noncomputable def pubT (E : CTm π) (j : Fin m) : CTm π :=
  .pair (.fst E) (.fst (enc₂ π j))

/-- The combiner with the first encapsulation `E j` and the shared key `key j` of the session
`j`: the public keys `⟨fpk₁(sk₁), fpk₂(sk₂)⟩`, the encapsulation `⟨pubT (E j) j, key j⟩`, and the
corruption `⟨sk₂, r₂[j]⟩` of the second KEM. -/
noncomputable def proto (E key : Fin m → CTm π) :
    SqProto (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (spot π).pkT (pk₂T π)
    | .encap => fun j => .pair (pubT π (E j) j) (key j)
    | .brk => fun j => .pair (.name CSym.sk₂ ()) (.name CSym.r₂ j)
  dep _ _ _ _ := false

/-- The first encapsulation of the session `j`: real, or with the random key `kk[j]`. -/
noncomputable def enc₁ (real : Bool) (j : Fin m) : CTm π :=
  if real then (spot π).encT j else (spot π).idealT j

/-- **The dual-PRF combiner**, with the real (`real = true`) or ideal first encapsulations: the
shared key is `kdf(⟨c₁, c₂⟩, dprf(K₂, K₁))`. -/
noncomputable def comb (real : Bool) :
    SqProto (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) (cActs m) :=
  proto π (enc₁ π real) fun j =>
    .hash CHs.kdf (pubT π (enc₁ π real j) j)
      (.hash CHs.dprf (.snd (enc₂ π j)) (.snd (enc₁ π real j)))

/-- The combiner with the shared key `kdf(⟨c₁, c₂⟩, dprf(K₂, kk[j]))`: the dual PRF keyed by
the name `kk[j]`. -/
noncomputable def protoK : SqProto (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) (cActs m) :=
  proto π (fun j => (spot π).encT j) fun j =>
    .hash CHs.kdf (pubT π ((spot π).encT j) j)
      (.hash CHs.dprf (.snd (enc₂ π j)) (.name CSym.kk j))

/-- The combiner with the shared key `kdf(⟨c₁, c₂⟩, kk'[j])`: the key derivation keyed by the
name `kk'[j]`. -/
noncomputable def protoM : SqProto (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) (cActs m) :=
  proto π (fun j => (spot π).encT j) fun j =>
    .hash CHs.kdf (pubT π ((spot π).encT j) j) (.name CSym.kk' j)

/-- **The ideal combiner**: the shared key of the session `j` is the fresh name `rnd[j]`. -/
noncomputable def combI : SqProto (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) (cActs m) :=
  proto π (fun j => (spot π).encT j) fun j => .fn CFn.fembS (.name CSym.rnd j)

/-! ## The KEM step -/

/-- The side `real` of the KEM equivalence of the first KEM, at the call bound `q`. -/
noncomputable abbrev kSide (real : Bool) (q : ℕ) :=
  kemSide (spot (m := m) π) (by simp) (by simp) (by simp) real q

/-- The encapsulation of the second KEM as a simulator term. -/
noncomputable abbrev enc₂D {I : GameIface (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π)} (j : Fin m) :
    DTm I (cActs m) :=
  .hash CHs.encap₂ (.fn CFn.fpk₂ (.name CSym.sk₂ ())) (.name CSym.r₂ j)

/-- The simulator of the KEM step: the public key and the encapsulations of the first KEM are
calls of `pk` and `encap`; the rest is computed from the names of the second KEM. -/
noncomputable def kemSim : SimProto (kemIface (N := cNames m V₁ V₂ R₁ R₂ K Kd Ks) CSym.r₁
    (pkMsg π) (cMsg π) (kMsg π)) (cActs m) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (.call KemOrc.pk () Fin.elim0) (.fn CFn.fpk₂ (.name CSym.sk₂ ()))
    | .encap => fun j => .pair
        (.pair (.fst (.call KemOrc.encap j Fin.elim0)) (.fst (enc₂D π j)))
        (.hash CHs.kdf (.pair (.fst (.call KemOrc.encap j Fin.elim0)) (.fst (enc₂D π j)))
          (.hash CHs.dprf (.snd (enc₂D π j)) (.snd (.call KemOrc.encap j Fin.elim0))))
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
    · exact ⟨trivial, fun _ =>
        ⟨⟨⟨trivial, trivial, rfl⟩, trivial, trivial⟩, ⟨⟨trivial, trivial, rfl⟩, trivial, trivial⟩,
          ⟨trivial, trivial⟩, trivial, trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩

/-- Two protocols with the same values of conditions and outputs and the same dependencies are
equivalent with bound `0`. -/
theorem indist_of_vals {P Q : SqProto (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) (cActs m)}
    (hc : ∀ ν a i inp, P.condVal ν a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep) :
    Indist P.sys Q.sys fun _ _ => 0 := by
  intro ζ
  have h : (view P.sys : Strat ζ (SqEv _ _) (SqOut _) → SPComp ζ) = view Q.sys :=
    funext <| SqProto.view_sys_eq_of_vals hc ho hd
  rw [h]
  exact DistC.refl _

/-- **The ideal first encapsulations, cleaned.** The combiner with the ideal first
encapsulations and `protoK` have the same values. -/
theorem comb_false_equiv : Indist (comb (m := m) π false).sys (protoK π).sys fun _ _ => 0 :=
  indist_of_vals π (fun _ _ _ _ => rfl) (fun ν a i inp => by cases a <;> rfl) rfl

/-! ## The PRF steps -/

/-- The keys `kk[j]` of the dual PRF and its fresh outputs `kk'[j]`. -/
noncomputable abbrev spotK : OnceSpot (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) :=
  ⟨CSym.kk, CSym.kk', CHs.dprf, CFn.fembM, fun j => j⟩

/-- The keys `kk'[j]` of the key derivation and its fresh outputs `rnd[j]`. -/
noncomputable abbrev spotM : OnceSpot (cNames m V₁ V₂ R₁ R₂ K Kd Ks) (cFun π) :=
  ⟨CSym.kk', CSym.rnd, CHs.kdf, CFn.fembS, fun j => j⟩

/-- The dual PRF as a keyed function of a session and a message. -/
def G₁ (κ : Fin m → K) (q : Fin m × CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂) : Kd :=
  π.H₁ (κ q.1) q.2

/-- The key derivation as a keyed function of a session and a message. -/
def G₂ (κ : Fin m → Kd) (q : Fin m × CMsg m V₁ V₂ R₁ R₂ K Kd Ks PK₁ C₁ PK₂ C₂ K₂) : Ks :=
  π.H₂ (κ q.1) q.2

/-- The message of a dual-PRF output. -/
def encM (a : Kd) : SqMsg (cFun (m := m) π) := .dat (.mid a)

/-- The message of a shared key. -/
def encS (a : Ks) : SqMsg (cFun (m := m) π) := .dat (.sh a)

/-- The names `kk[j]` occur in `protoK` only as keys of `dprf`. -/
theorem protoK_oncePos : (protoK (m := m) π).OncePos (spotK π) := by
  intro a i
  cases a <;> simp [protoK, proto, pubT, enc₂, pk₂T, KemSpot.encT, KemSpot.pkT, STm.OncePos,
    STm.keyIdx]

/-- Each name `kk[j]` is the key of one hash call, of the encapsulation of the session `j`. -/
theorem protoK_keyOnce : (protoK (m := m) π).KeyOnce CSym.kk := by
  have hu : ∀ (i : Fin m) (a : CAct) (j : cIx m a), (protoK π).keyUses CSym.kk i a j =
      match a, j with
      | .encap, j => if j = i then 1 else 0
      | _, _ => 0 := by
    intro i a j
    cases a <;> simp [SqProto.keyUses, protoK, proto, pubT, enc₂, pk₂T, KemSpot.encT,
      KemSpot.pkT, STm.keyCount, STm.keyIdx]
  refine ⟨fun i a j => ?_, fun i a j a' j' h h' => ?_⟩
  · rw [hu]
    cases a <;> simp only [] <;> first | omega | (split <;> omega)
  · rw [hu] at h h'
    cases a <;> cases a' <;> simp at h h' ⊢
    grind

/-- The names `kk'[j]` occur in `protoM` only as keys of `kdf`. -/
theorem protoM_oncePos : (protoM (m := m) π).OncePos (spotM π) := by
  intro a i
  cases a <;> simp [protoM, proto, pubT, enc₂, pk₂T, KemSpot.encT, KemSpot.pkT, STm.OncePos,
    STm.keyIdx]

/-- Each name `kk'[j]` is the key of one hash call, of the encapsulation of the session `j`. -/
theorem protoM_keyOnce : (protoM (m := m) π).KeyOnce CSym.kk' := by
  have hu : ∀ (i : Fin m) (a : CAct) (j : cIx m a), (protoM π).keyUses CSym.kk' i a j =
      match a, j with
      | .encap, j => if j = i then 1 else 0
      | _, _ => 0 := by
    intro i a j
    cases a <;> simp [SqProto.keyUses, protoM, proto, pubT, enc₂, pk₂T, KemSpot.encT,
      KemSpot.pkT, STm.keyCount, STm.keyIdx]
  refine ⟨fun i a j => ?_, fun i a j a' j' h h' => ?_⟩
  · rw [hu]
    cases a <;> simp only [] <;> first | omega | (split <;> omega)
  · rw [hu] at h h'
    cases a <;> cases a' <;> simp at h h' ⊢
    grind

open Classical in
/-- The dual-PRF step: `protoK` and `protoK` with fresh dual-PRF outputs. -/
theorem protoK_prf :
    Indist (protoK (m := m) π).sys ((protoK π).toFreshOnce (spotK π)).sys fun _ Z =>
      PRF_q_Advantage (G₁ π) (prfRed (protoK π) CSym.kk (encM π) Z) :=
  prf_once (protoK π) (spotK π) (protoK_oncePos π) (protoK_keyOnce π) (encM π)
    (fun _ => rfl) (fun _ _ h => h) (G₁ π) fun _ _ _ => rfl

/-- The fresh dual-PRF outputs, cleaned: the protocol of the dual-PRF step and `protoM` have the
same values. -/
theorem protoK_fresh_equiv :
    Indist ((protoK (m := m) π).toFreshOnce (spotK π)).sys (protoM π).sys fun _ _ => 0 :=
  indist_of_vals π (fun _ _ _ _ => rfl) (fun ν a i inp => by cases a <;> rfl) rfl

open Classical in
/-- The key-derivation step: `protoM` and `protoM` with fresh shared keys. -/
theorem protoM_prf :
    Indist (protoM (m := m) π).sys ((protoM π).toFreshOnce (spotM π)).sys fun _ Z =>
      PRF_q_Advantage (G₂ π) (prfRed (protoM π) CSym.kk' (encS π) Z) :=
  prf_once (protoM π) (spotM π) (protoM_oncePos π) (protoM_keyOnce π) (encS π)
    (fun _ => rfl) (fun _ _ h => h) (G₂ π) fun _ _ _ => rfl

/-- The fresh shared keys, cleaned: the protocol of the key-derivation step and `combI` have the
same values. -/
theorem protoM_fresh_equiv :
    Indist ((protoM (m := m) π).toFreshOnce (spotM π)).sys (combI π).sys fun _ _ => 0 :=
  indist_of_vals π (fun _ _ _ _ => rfl) (fun ν a i inp => by cases a <;> rfl) rfl

/-! ## Real-or-random shared keys -/

open Classical in
/-- **CPA robustness of the dual-PRF combiner.** The combiner with the real shared keys
`kdf(⟨c₁, c₂⟩, dprf(K₂, K₁))` and the combiner whose shared keys are the fresh names `rnd[j]` are
equivalent with bound, at the environment `Z`, the sum over the `m` sessions of the IND-CPA
advantages of the first KEM `S₁` against the reductions `kemCpaRed` of the hybrid steps run on
the reduction of `Z` against `kemSim`, plus the PRF advantage of the dual PRF `H₁` against
`prfRed` at `protoK`, plus the PRF advantage of the key derivation `H₂` against `prfRed` at
`protoM`. The second KEM is arbitrary and its seed and coins are output. -/
theorem comb_real_or_random (S₁ : KEM.Games.Scheme PK₁ SK₁ K C₁)
    (hkg : S₁.keygen = (PMF.uniformFintype V₁).map π.kg₁)
    (henc : ∀ pk, S₁.encaps pk = (PMF.uniformFintype R₁).map (π.ec₁ pk)) :
    Indist (comb (m := m) π true).sys (combI π).sys fun _ Z =>
      ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S₁
          (kemCpaRed π.ec₁ (fun j : Fin m => j) ((kemSim π).oprot.reduction Z) i) +
        PRF_q_Advantage (G₁ π) (prfRed (protoK π) CSym.kk (encM π) Z) +
        PRF_q_Advantage (G₂ π) (prfRed (protoM π) CSym.kk' (encS π) Z) := by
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
  have h := ((((h1.trans (comb_false_equiv π)).trans (protoK_prf π)).trans
    (protoK_fresh_equiv π)).trans (protoM_prf π)).trans (protoM_fresh_equiv π)
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  have hk := advantage_kemHybGame_le S₁ π.kg₁ hkg π.ec₁ henc (spot (m := m) π).jk
    (fun _ _ h => h) ((kemSim π).oprot.reduction Z)
  beta_reduce
  simp only [add_zero]
  gcongr
  exact hk.trans (le_of_eq (by simp))

/-- The events of the combiner are inhabited: the publication with the empty input. -/
instance sqEv_nonempty : Nonempty (SqEv (cFun (m := m) π) (cActs m)) :=
  ⟨⟨CAct.pub, (), .empty⟩⟩

open Classical in
/-- **CPA robustness of the dual-PRF combiner against quantum environments.** At every quantum
environment `Z` with a classical interface, the gap between the real combiner and the combiner
with fresh shared keys is at most the bound of `comb_real_or_random` at the behavioral
environment of `Z`. -/
theorem comb_real_or_random_quantum (S₁ : KEM.Games.Scheme PK₁ SK₁ K C₁)
    (hkg : S₁.keygen = (PMF.uniformFintype V₁).map π.kg₁)
    (henc : ∀ pk, S₁.encaps pk = (PMF.uniformFintype R₁).map (π.ec₁ pk)) :
    QEnvRealizes (comb (m := m) π true).sys (combI π).sys fun _ Z =>
      ∑ i ∈ Finset.range m, KEM.Games.indcpaAdvantage S₁
          (kemCpaRed π.ec₁ (fun j : Fin m => j)
            ((kemSim π).oprot.reduction (Z.behavEnv (Classical.arbitrary _))) i) +
        PRF_q_Advantage (G₁ π)
          (prfRed (protoK π) CSym.kk (encM π) (Z.behavEnv (Classical.arbitrary _))) +
        PRF_q_Advantage (G₂ π)
          (prfRed (protoM π) CSym.kk' (encS π) (Z.behavEnv (Classical.arbitrary _))) :=
  QEnvRealizes.ofIndist (comb_real_or_random π S₁ hkg henc)

end CatCrypt.Crypto.SquirrelLogic.Examples.KEMCombDualPRF

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Squirrel.CryptoRule.SideMap
public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Crypto.OracleSubst
public import CatCryptCore.GameLang.CryptoPkg

/-!
# The KEM IND-CCA equivalence

The equivalence of a key encapsulation mechanism `S` with one challenge encapsulation and a
decapsulation oracle: `pk := fpk(sk[isk])`, `encap := hencap(fpk(sk[isk]), r[ir])` on the left and
`⟨fst(hencap(fpk(sk[isk]), r[ir])), femb(kk[ik])⟩` on the right, and
`dec(x) := if x = fst(hencap(fpk(sk[isk]), r[ir])) then false else hdec(x, sk[isk])`, the
decapsulation refusing the challenge ciphertext. This is the game `KEM1_CCA_SINGLE` of Baelde,
Dallon, Delaune, Jacomme and Koutsos, "Robust Logical Foundations for Mechanizing Post-Quantum
Cryptography in Squirrel" (CCS 2026).

Each side is the replicated package of a slot specification over the raw interface, with the
names `sk[isk]`, `r[ir]`, `kk[ik]`, no cell and the condition `true`. Against every adversary whose
queries are calls within the call bound, a side accepts as the keyed game `kccGame` with the raw
queries decoded (`accept_kccSide`). The advantage between the two keyed games is the IND-CCA
advantage of core (`CatCryptCore.Crypto.KEM.Games.indccaAdvantage`) of the reduction
`kemCcaRed`, which answers the public key and the challenge itself and forwards each
decapsulation query whose message decodes to a ciphertext to the decapsulation oracle of the core
game (`advantage_kccGame`).

## Main results

* `kccGame` — the KEM IND-CCA game as a keyed game on the key seed, the coins and a random key.
* `kemCcaRed` — the reduction to `KEM.Games.indccaAdvantage`; `accept_kccGame`,
  `advantage_kccGame` — the keyed games accept as the core game of the reduction.
* `kccIface`, `kccRawIface` — the interface of the oracles `pk`, `encap`, `dec` and its raw form.
* `kccSpec`, `kccSide`, `kccEquiv` — the slot specification of a side, the sides and the
  equivalence; `accept_kccSide`, `kccEquiv_adv` — the sides as the keyed games and the advantage
  of the equivalence.
* `kccProto`, `kccProtoSim`, `kccProto_kemCca` — the rule at a protocol that outputs the public
  key, the challenge encapsulation and the answers of `n` decapsulations of its inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## The keyed game and the reduction -/

/-- Queries of the KEM IND-CCA game: the public key, the challenge encapsulation and the
decapsulation of a message. -/
inductive KccQuery (M : Type)
  /-- The public key. -/
  | pk
  /-- The challenge encapsulation. -/
  | encap
  /-- The decapsulation of the message `x`. -/
  | dec (x : M)

/-- Answers of the KEM IND-CCA game. -/
inductive KccAns (PK K C : Type)
  /-- A public key. -/
  | pk (p : PK)
  /-- A ciphertext and a key. -/
  | encap (c : C) (k : K)
  /-- A decapsulation result; `none` rejects. -/
  | dec (o : Option K)

section Game

variable {V R K PK SK C M : Type}

/-- The decapsulation of the message `x` under `sk`, refusing the challenge `cstar`: `none` when
`x` decodes to no ciphertext or to `cstar`, the decapsulation `dk sk c` of its ciphertext `c`
otherwise. -/
def kccDec [DecidableEq C] (dk : SK → C → Option K) (cDec : M → Option C) (sk : SK) (cstar : C)
    (x : M) : Option K :=
  match cDec x with
  | none => none
  | some c => if c = cstar then none else dk sk c

/-- The answer of the KEM IND-CCA game at the public key `pk`, the secret key `sk`, the challenge
ciphertext `c` and the challenge key `k`: the decapsulation is `kccDec`. -/
def kccAnsAt [DecidableEq C] (dk : SK → C → Option K) (cDec : M → Option C) (pk : PK) (sk : SK)
    (c : C) (k : K) : KccQuery M → KccAns PK K C
  | .pk => .pk pk
  | .encap => .encap c k
  | .dec x => .dec (kccDec dk cDec sk c x)

/-- The answer of the KEM IND-CCA game at the key `((v, w), k₁)`: the key pair of the seed `v`,
the challenge ciphertext of the coins `w` with its key (`real`) or `k₁`. -/
def kccAns [DecidableEq C] (kg : V → PK × SK) (ec : PK → R → K × C) (dk : SK → C → Option K)
    (cDec : M → Option C) (real : Bool) (κ : (V × R) × K) : KccQuery M → KccAns PK K C :=
  kccAnsAt dk cDec (kg κ.1.1).1 (kg κ.1.1).2 (ec (kg κ.1.1).1 κ.1.2).2
    (if real then (ec (kg κ.1.1).1 κ.1.2).1 else κ.2)

/-- **The KEM IND-CCA game** with real (`real = true`) or random challenge key: a uniform key
seed, uniform coins of the challenge and a uniform random key, and the stateless oracle
`kccAns`. -/
noncomputable def kccGame [DecidableEq C] [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
    [Fintype K] [Nonempty K] (kg : V → PK × SK) (ec : PK → R → K × C) (dk : SK → C → Option K)
    (cDec : M → Option C) (real : Bool) : KeyedGame (KccQuery M) (KccAns PK K C) where
  Key := (V × R) × K
  State := Unit
  keyDist := PMF.uniformFintype _
  oracle κ s q := PMF.pure (kccAns kg ec dk cDec real κ q, s)
  init := ()

/-- The program of the reduction for one query, at the public key `pk`, the challenge
ciphertext `c` and the challenge key `k`: the public key and the challenge are answered at once,
a decapsulation of a message that decodes to a ciphertext is asked to the decapsulation oracle,
of any other message answered `none`. -/
def kccImpl (cDec : M → Option C) (pk : PK) (c : C) (k : K) :
    KccQuery M → OracleAdv C (Option K) (KccAns PK K C)
  | .pk => .ret (.pk pk)
  | .encap => .ret (.encap c k)
  | .dec x => match cDec x with
    | none => .ret (.dec none)
    | some c' => .query c' fun o => .ret (.dec o)

/-- The program of the reduction for one query asks at most one query. -/
theorem isQueryBound_kccImpl (cDec : M → Option C) (pk : PK) (c : C) (k : K)
    (d : KccQuery M) : (kccImpl (K := K) cDec pk c k d).IsQueryBound 1 := by
  cases d with
  | pk => trivial
  | encap => trivial
  | dec x =>
    simp only [kccImpl]
    split
    · trivial
    · exact fun _ => trivial

/-- The cut of an adversary of the KEM IND-CCA game at `q` queries in total, a query beyond
answered `dec none`. -/
def kccCap (q : ℕ) (B : OracleAdv (KccQuery M) (KccAns PK K C) Bool) :
    OracleAdv (KccQuery M) (KccAns PK K C) Bool :=
  B.cap (fun _ : Unit => q) (fun _ => ()) (.dec none)

/-- The reduction run on the cut of `B` asks at most `q` queries. -/
theorem isQueryBound_subst_kccCap (cDec : M → Option C) (q : ℕ)
    (B : OracleAdv (KccQuery M) (KccAns PK K C) Bool) (pk : PK) (c : C) (k : K) :
    (OracleAdv.subst (kccImpl cDec pk c k) (kccCap q B)).IsQueryBound q := by
  refine OracleAdv.isQueryBound_subst_of_isQueryBoundBy
    (fun d => if (fun _ : KccQuery M => ()) d = () then 1 else 0) (fun d => ?_)
    (by exact OracleAdv.isSlotBound_cap (fun _ => ()) (KccAns.dec none) B (fun _ : Unit => q) ())
  simpa using isQueryBound_kccImpl cDec pk c k d

/-- **The reduction to the KEM IND-CCA game of core.** On the public key, the challenge
ciphertext and the challenge key, it runs the cut of `B` at `q` queries with each query answered
by `kccImpl`, which forwards the decapsulations to the decapsulation oracle. -/
noncomputable def kemCcaRed (cDec : M → Option C) (q : ℕ)
    (B : OracleAdv (KccQuery M) (KccAns PK K C) Bool) : KEM.Games.INDCCAAdversary PK K C q where
  run pk c k := OracleAdv.subst (kccImpl cDec pk c k) (kccCap q B)
  isQueryBound pk c k := isQueryBound_subst_kccCap cDec q B pk c k

variable [DecidableEq C]

/-- Running a program of the reduction against the decapsulation oracle answers `kccAnsAt`. -/
theorem run_kccImpl (S : KEM.Games.Scheme PK SK K C) (cDec : M → Option C) (pk : PK) (sk : SK)
    (c : C) (k : K) (d : KccQuery M) :
    OracleAdv.run (KEM.Games.decapsOracle S sk c) (kccImpl cDec pk c k d) () =
      PMF.pure (kccAnsAt S.decaps cDec pk sk c k d, ()) := by
  cases d with
  | pk => rfl
  | encap => rfl
  | dec x =>
    simp only [kccImpl, kccAnsAt, kccDec]
    split <;> simp [KEM.Games.decapsOracle, *]

variable [Fintype V] [Nonempty V] [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]

/-- **The keyed game accepts as the core game of the reduction.** For a scheme whose key
generation is `kg` of a uniform seed and whose encapsulation is `ec` of uniform coins, the
keyed game of bit `real` accepts every adversary with at most `q` queries with the probability
that the IND-CCA game of core with challenge bit `real` outputs `true` on `kemCcaRed`. -/
theorem accept_kccGame (S : KEM.Games.Scheme PK SK K C) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg) (ec : PK → R → K × C)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R).map (ec pk)) (cDec : M → Option C)
    (real : Bool) (q : ℕ) (B : OracleAdv (KccQuery M) (KccAns PK K C) Bool)
    (hB : B.IsQueryBound q) :
    (kccGame kg ec S.decaps cDec real).accept B =
      KEM.Games.indccaGame S (kemCcaRed cDec q B) real true := by
  have hc : kccCap q B = B := OracleAdv.cap_eq_of_isQueryBound _ hB fun _ => le_rfl
  have ho : ∀ (pk : PK) (sk : SK) (c : C) (k : K),
      (fun (s : Unit) d => OracleAdv.run (KEM.Games.decapsOracle S sk c)
        (kccImpl cDec pk c k d) s) =
        fun s d => PMF.pure (kccAnsAt S.decaps cDec pk sk c k d, s) := by
    intro pk sk c k
    funext s d
    exact run_kccImpl S cDec pk sk c k d
  unfold KeyedGame.accept KEM.Games.indccaGame kemCcaRed
  simp only [hc, OracleAdv.run_subst, ho, kccGame, kccAns, hkg, henc, PMF.uniform_prod_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-- **The advantage of the keyed games is the IND-CCA advantage of core** of the reduction, at
every adversary with at most `q` queries. -/
theorem advantage_kccGame (S : KEM.Games.Scheme PK SK K C) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg) (ec : PK → R → K × C)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype R).map (ec pk)) (cDec : M → Option C)
    (q : ℕ) (B : OracleAdv (KccQuery M) (KccAns PK K C) Bool) (hB : B.IsQueryBound q) :
    KeyedGame.advantage (kccGame kg ec S.decaps cDec true) (kccGame kg ec S.decaps cDec false) B =
      KEM.Games.indccaAdvantage S (kemCcaRed cDec q B) := by
  simp only [KeyedGame.advantage, accept_kccGame S kg hkg ec henc cDec _ q B hB,
    KEM.Games.indccaAdvantage, Advantage, prTrue_liftPMF, absDiff]

end Game

/-! ## The interface -/

/-- The oracles of the KEM IND-CCA game. -/
inductive KccOrc
  /-- The public key, of no argument. -/
  | pk
  /-- The challenge encapsulation, of no argument. -/
  | encap
  /-- The decapsulation, of one argument. -/
  | dec
  deriving DecidableEq

/-- The number of arguments of an oracle of the KEM IND-CCA game. -/
abbrev KccOrc.arity : KccOrc → ℕ
  | .pk => 0
  | .encap => 0
  | .dec => 1

/-- The query of a call of an oracle on its arguments. -/
def KccOrc.query {M : Type} : (o : KccOrc) → (Fin o.arity → M) → KccQuery M
  | .pk, _ => .pk
  | .encap, _ => .encap
  | .dec, args => .dec (args 0)

variable {N : NameSig} {F : FunSig N} {PK SK K C : Type}

/-- The message an answer stands for: the public key, the pair of the ciphertext and the key,
the message of a decapsulation result. -/
def kccRead (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : K → SqMsg F)
    (decMsg : Option K → SqMsg F) : KccAns PK K C → SqMsg F
  | .pk p => pkMsg p
  | .encap c k => .pair (cMsg c) (kMsg k)
  | .dec o => decMsg o

/-- The query interface of the KEM IND-CCA equivalence: the oracles of `KccOrc` with no offset,
the decapsulation queries messages. -/
abbrev kccIface (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : K → SqMsg F)
    (decMsg : Option K → SqMsg F) : GameIface N F where
  Orc := KccOrc
  arity := KccOrc.arity
  Ix _ := Unit
  Q := KccQuery (SqMsg F)
  A := KccAns PK K C
  query o _ args := o.query args
  read := kccRead pkMsg cMsg kMsg decMsg

/-- The raw interface of the KEM IND-CCA equivalence, the raw form of `kccIface`. -/
abbrev kccRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) KccOrc KccOrc.arity fun _ => Unit

/-- The shapes of the KEM IND-CCA equivalence over `F`: the function symbol `fpk` of the public
key, the hash symbol `hencap` of encapsulation (the pair of the ciphertext and the key), the
function symbol `femb` reading a name as a key, the hash symbol `hdec` of decapsulation, the key
seed `sk[isk]`, the coins `r[ir]` and the random key `kk[ik]`. -/
structure KccSpot (N : NameSig) (F : FunSig N) where
  /-- The public key of a key seed. -/
  fpk : F.Fn
  /-- Encapsulation. -/
  hencap : F.Hs
  /-- A name as a key. -/
  femb : F.Fn
  /-- Decapsulation. -/
  hdec : F.Hs
  /-- Symbol of the key seed. -/
  sk : N.Sym
  /-- Index of the key seed. -/
  isk : N.Idx sk
  /-- Symbol of the coins. -/
  r : N.Sym
  /-- Index of the coins. -/
  ir : N.Idx r
  /-- Symbol of the random key. -/
  kk : N.Sym
  /-- Index of the random key. -/
  ik : N.Idx kk

namespace KccSpot

variable (d : KccSpot N F)

/-- The public key `fpk(sk[isk])`. -/
def pkT {V : Type} : STm N F V := .fn d.fpk (.name d.sk d.isk)

/-- The challenge encapsulation `hencap(fpk(sk[isk]), r[ir])`. -/
def encT {V : Type} : STm N F V := .hash d.hencap d.pkT (.name d.r d.ir)

/-- The challenge ciphertext with the random key `femb(kk[ik])`. -/
def idealT {V : Type} : STm N F V := .pair (.fst d.encT) (.fn d.femb (.name d.kk d.ik))

/-- The decapsulation of `x` refusing the challenge ciphertext:
`if x = fst(hencap(fpk(sk[isk]), r[ir])) then false else hdec(x, sk[isk])`. -/
def decT {V : Type} (x : STm N F V) : STm N F V :=
  .ite (.eq x (.fst d.encT)) (.bool false) (.hash d.hdec x (.name d.sk d.isk))

/-- The templates of the side `real`. -/
def tmpl (real : Bool) : (o : KccOrc) → STm N F (Fin o.arity)
  | .pk => d.pkT
  | .encap => if real then d.encT else d.idealT
  | .dec => d.decT (.var 0)

/-- The names of the sides: the key seed, the coins and the random key. -/
def names : List ((s : N.Sym) × N.Idx s) := [⟨d.sk, d.isk⟩, ⟨d.r, d.ir⟩, ⟨d.kk, d.ik⟩]

open CatCrypt.GameLang in
/-- The public key of the key seed drawn at the variable `0`, as an expression. -/
noncomputable def pkE : Exp (sqSig N F) :=
  .app (SqFn.fn d.fpk) [.app (SqFn.nameMsg d.sk) [.var 0 []]]

open CatCrypt.GameLang in
/-- The challenge encapsulation under the public key of the variable `0` with the coins of the
variable `1`, as an expression. -/
noncomputable def encE : Exp (sqSig N F) :=
  .app (SqFn.hash d.hencap) [d.pkE, .app (SqFn.nameMsg d.r) [.var 1 []]]

open CatCrypt.GameLang in
/-- The returned term of a slot of the side `real`: its template over the names drawn at the
variables `0`, `1`, `2` and the argument at the variable `3`. -/
noncomputable def retE (real : Bool) : KccOrc → Exp (sqSig N F)
  | .pk => d.pkE
  | .encap => if real then d.encE else
      .app SqFn.pair [.app SqFn.fst [d.encE],
        .app (SqFn.fn d.femb) [.app (SqFn.nameMsg d.kk) [.var 2 []]]]
  | .dec => .app SqFn.ite [.app SqFn.eq [.var 3 [.idx 0], .app SqFn.fst [d.encE]],
      .app (SqFn.bool false) [],
      .app (SqFn.hash d.hdec) [.var 3 [.idx 0], .app (SqFn.nameMsg d.sk) [.var 0 []]]]

/-- The lens onto the key seed `sk[isk]`, the coins `r[ir]` and the random key `kk[ik]`, of
distinct symbols. -/
def lens (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk) :
    NameLens N ((N.Val d.sk × N.Val d.r) × N.Val d.kk) :=
  ((NameLens.name d.sk d.isk (Equiv.refl _)).prod (NameLens.name d.r d.ir (Equiv.refl _))
    (fun ν κ => by
      simp only [NameLens.name]
      rw [NameVal.set_apply_of_ne _ _ _ _ _ _ fun h => hsr (congrArg Sigma.fst h)])
    (fun ν κ₁ κ₂ => NameVal.set_comm _ _ _ _ _ fun h => hsr (congrArg Sigma.fst h).symm)).prod
    (NameLens.name d.kk d.ik (Equiv.refl _))
    (fun ν κ => by
      simp only [NameLens.prod, NameLens.name]
      rw [NameVal.set_apply_of_ne _ _ _ _ _ _ fun h => hsk (congrArg Sigma.fst h),
        NameVal.set_apply_of_ne _ _ _ _ _ _ fun h => hrk (congrArg Sigma.fst h)])
    (fun ν κ₁ κ₂ => by
      simp only [NameLens.prod, NameLens.name]
      rw [NameVal.set_comm _ _ _ _ _ fun h => hsk (congrArg Sigma.fst h).symm,
        NameVal.set_comm (ν.set d.sk d.isk _) _ _ _ _ fun h => hrk (congrArg Sigma.fst h).symm])

end KccSpot

/-! ## The slot specification and the sides -/

section Spec

open CatCrypt.GameLang

variable (d : KccSpot N F) (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk)

include hsr hsk hrk in
/-- **The slot specification of the side `real`** of the KEM IND-CCA equivalence: the names
`sk[isk]`, `r[ir]`, `kk[ik]`, the slots of `pk`, `encap` and `dec`, each answered at most `q`
times, no cell, the condition `true`, and the templates `KccSpot.tmpl d real` returned by
`KccSpot.retE d real`. -/
noncomputable def kccSpec (real : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) KccOrc KccOrc.arity (fun _ => Unit) where
  names := d.names
  names_nodup := by simp [KccSpot.names, hsr, hsk, hrk]
  ops := [⟨.pk, ()⟩, ⟨.encap, ()⟩, ⟨.dec, ()⟩]
  mem_ops := by rintro ⟨_ | _ | _, ⟨⟩⟩ <;> simp
  q _ := q
  cells := []
  cond _ _ := .app (SqFn.bool true) []
  writes _ _ := []
  ret o _ := d.retE real o
  tmpl o _ := d.tmpl real o
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM hA
    have h0 := hM ⟨0, by simp [KccSpot.names]⟩
    have h1 := hM ⟨1, by simp [KccSpot.names]⟩
    have h2 := hM ⟨2, by simp [KccSpot.names]⟩
    simp only [KccSpot.names, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1 h2
    have hA' : ∀ j : Fin o.arity, M.arr (3 + j) [n] = some (msgVal (args j)) := hA
    cases o
    · simp [KccSpot.retE, KccSpot.pkE, KccSpot.tmpl, KccSpot.pkT, Exp.eval, Exp.evalList,
        Mem.env, STm.eval, h0]
      rfl
    · cases real <;>
        simp [KccSpot.retE, KccSpot.pkE, KccSpot.encE, KccSpot.tmpl, KccSpot.pkT,
          KccSpot.encT, KccSpot.idealT, Exp.eval, Exp.evalList, Mem.env, STm.eval, h0, h1, h2] <;>
        rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      simp [KccSpot.retE, KccSpot.pkE, KccSpot.encE, KccSpot.tmpl, KccSpot.pkT, KccSpot.encT,
        KccSpot.decT, Exp.eval, Exp.evalList, Mem.env, STm.eval, IdxEnv.get, h0, h1, a0,
        sqInterp, Msg.isTrue]
      rfl

/-- **The side `real`** of the KEM IND-CCA equivalence at the call bound `q`: the replication of
the package of `kccSpec real q`, each slot parameter at `q`. -/
noncomputable def kccSide (real : Bool) (q : ℕ) : EquivSide (kccRawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (kccSpec d hsr hsk hrk real q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The KEM IND-CCA equivalence** at the call bound `q`: the challenge encapsulation returns
its key on the left and a random key on the right, and the decapsulation refuses the challenge
ciphertext, on the raw interface `kccRawIface`. -/
noncomputable def kccEquiv (q : ℕ) : GameEquiv N F where
  I := kccRawIface
  L := kccSide d hsr hsk hrk true q
  R := kccSide d hsr hsk hrk false q

/-- The key of the keyed game read from a typed key of the side: the seed, the coins and the
random key of the valuation that the lens of `kccSpec` sets from it over `ν₀`. -/
noncomputable def kccKey (real : Bool) (q : ℕ) (ν₀ : NameVal N)
    (t : TKey (sqSig N F) (nameKeys SqExt.none 0 (kccSpec d hsr hsk hrk real q).names)) :
    (N.Val d.sk × N.Val d.r) × N.Val d.kk :=
  ((((kccSpec d hsr hsk hrk real q).lens.set ν₀ t) d.sk d.isk,
    ((kccSpec d hsr hsk hrk real q).lens.set ν₀ t) d.r d.ir),
    ((kccSpec d hsr hsk hrk real q).lens.set ν₀ t) d.kk d.ik)

/-- The key read from the typed key of a valuation is the key of the valuation. -/
theorem kccKey_get (real : Bool) (q : ℕ) (ν₀ ν : NameVal N) :
    kccKey d hsr hsk hrk real q ν₀ ((kccSpec d hsr hsk hrk real q).lens.get ν) =
      (d.lens hsr hsk hrk).get ν := by
  have hag : ∀ s i, (⟨s, i⟩ : (s : N.Sym) × N.Idx s) ∈ d.names →
      ((kccSpec d hsr hsk hrk real q).lens.set ν₀ ((kccSpec d hsr hsk hrk real q).lens.get ν))
        s i = ν s i := fun s i h =>
    (nameKeySet_mem SqExt.none 0 d.names ν₀ ν _ s i h).trans
      (congrFun (congrFun (nameKeySet_get SqExt.none 0 d.names ν) s) i)
  simp only [kccKey, KccSpot.lens, NameLens.prod, NameLens.name, Equiv.refl_symm,
    Equiv.refl_apply]
  refine Prod.ext (Prod.ext (hag _ _ ?_) (hag _ _ ?_)) (hag _ _ ?_) <;> simp [KccSpot.names]

/-- The key read from the typed key drawn by the side is uniform. -/
theorem kccKey_dist (real : Bool) (q : ℕ) (ν₀ : NameVal N) :
    PMF.uniformFintype ((N.Val d.sk × N.Val d.r) × N.Val d.kk) =
      (tkeyDist (nameKeys SqExt.none 0 (kccSpec d hsr hsk hrk real q).names)).map
        (kccKey d hsr hsk hrk real q ν₀) := by
  rw [tkeyDist_nameKeys_eq_map SqExt.none 0 _ (kccSpec d hsr hsk hrk real q).names_nodup,
    PMF.map_comp]
  exact (NameLens.map_get_nameDist (d.lens hsr hsk hrk)).symm.trans
    (congrArg (fun f => PMF.map f (nameDist N))
      (funext fun ν => (kccKey_get d hsr hsk hrk real q ν₀ ν).symm))

end Spec

/-! ## The sides as the keyed games -/

section Side

open CatCrypt.GameLang

variable (d : KccSpot N F) (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk)
  [DecidableEq C] (S : KEM.Games.Scheme PK SK (N.Val d.kk) C) (kg : N.Val d.sk → PK × SK)
  (ec : PK → N.Val d.r → N.Val d.kk × C)
  (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : N.Val d.kk → SqMsg F)
  (decMsg : Option (N.Val d.kk) → SqMsg F) (cDec : SqMsg F → Option C)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hencap : ∀ pk w, F.hash d.hencap (pkMsg pk) (.name d.r w) =
    .pair (cMsg (ec pk w).2) (kMsg (ec pk w).1))
  (hemb : ∀ w, F.fn d.femb (.name d.kk w) = kMsg w)
  (hdec : ∀ v x, F.hash d.hdec x (.name d.sk v) = decMsg ((cDec x).bind (S.decaps (kg v).2)))
  (hrej : decMsg none = .bool false)
  (hcDec : ∀ x c, cDec x = some c ↔ x = cMsg c)

include hcDec in
/-- For a decoding `cDec` of the messages of ciphertexts, the decapsulation refusing the
challenge is `none` at the message of the challenge. -/
theorem kccDec_cMsg (sk : SK) (cs : C) :
    kccDec S.decaps cDec sk cs (cMsg cs) = none := by
  simp [kccDec, (hcDec (cMsg cs) cs).2 rfl]

include hcDec in
/-- For a decoding `cDec` of the messages of ciphertexts, the decapsulation refusing the
challenge is the decapsulation of the decoded message at every other message. -/
theorem kccDec_of_ne (sk : SK) (cs : C) (x : SqMsg F) (hx : x ≠ cMsg cs) :
    kccDec S.decaps cDec sk cs x = (cDec x).bind (S.decaps sk) := by
  cases hc : cDec x with
  | none => simp [kccDec, hc]
  | some c =>
    have hne : c ≠ cs := fun h => hx (h ▸ (hcDec x c).1 hc)
    simp [kccDec, hc, hne]

include hpk hencap hemb hdec hrej hcDec in
/-- **The answers of the keyed game are the templates.** At the key of a valuation, the answer
of the keyed game of bit `real` to the query of a call reads as the template of its slot. -/
theorem kccRead_kccAns (real : Bool) (ν : NameVal N) (o : KccOrc)
    (args : Fin o.arity → SqMsg F) :
    kccRead pkMsg cMsg kMsg decMsg
        (kccAns kg ec S.decaps cDec real ((d.lens hsr hsk hrk).get ν) (o.query args)) =
      (d.tmpl real o).eval ν .empty args := by
  cases o with
  | pk =>
    simp [KccOrc.query, kccRead, kccAns, kccAnsAt, KccSpot.lens, NameLens.prod, NameLens.name,
      KccSpot.tmpl, KccSpot.pkT, STm.eval, hpk]
  | encap =>
    cases real <;>
      simp [KccOrc.query, kccRead, kccAns, kccAnsAt, KccSpot.lens, NameLens.prod, NameLens.name,
        KccSpot.tmpl, KccSpot.pkT, KccSpot.encT, KccSpot.idealT, STm.eval, Msg.fst, hpk, hencap,
        hemb]
  | dec =>
    simp only [KccOrc.query, kccRead, kccAns, kccAnsAt, KccSpot.lens, NameLens.prod,
      NameLens.name, Equiv.refl_symm, Equiv.refl_apply]
    by_cases hx : args 0 = cMsg (ec (kg (ν d.sk d.isk)).1 (ν d.r d.ir)).2
    · rw [hx, kccDec_cMsg d S cMsg cDec hcDec, hrej]
      simp [KccSpot.tmpl, KccSpot.decT, KccSpot.encT, KccSpot.pkT, STm.eval, Msg.fst, Msg.isTrue,
        hpk, hencap, hx]
    · rw [kccDec_of_ne d S cMsg cDec hcDec _ _ _ hx]
      simp [KccSpot.tmpl, KccSpot.decT, KccSpot.encT, KccSpot.pkT, STm.eval, Msg.fst, Msg.isTrue,
        hpk, hencap, hx, hdec]

include hpk hencap hemb hdec hrej hcDec in
/-- **A side accepts as the keyed game.** Against every adversary whose queries are calls within
`q` calls of each slot, the side `real` accepts as `kccGame` of bit `real` accepts the adversary
with its raw queries decoded and its answers encoded. -/
theorem accept_kccSide (real : Bool) (q : ℕ)
    (B : OracleAdv (kccRawIface (N := N) (F := F)).Q (kccRawIface (N := N) (F := F)).A Bool)
    (hB : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q)) :
    (kccSide d hsr hsk hrk real q).game.accept B =
      (kccGame kg ec S.decaps cDec real).accept
        (B.subst ((kccIface (N := N) pkMsg cMsg kMsg decMsg).rawImpl SqExt.none)) := by
  rw [GameIface.subst_rawImpl]
  let ν₀ : NameVal N := fun _ _ => Classical.arbitrary _
  refine (kccSpec d hsr hsk hrk real q).accept_repl_argVals (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (fun _ _ _ => trivial) (fun _ _ _ => rfl) (kccGame kg ec S.decaps cDec real)
    (kccAns kg ec S.decaps cDec real) (fun _ _ _ => rfl) (kccKey d hsr hsk hrk real q ν₀)
    (kccKey_dist d hsr hsk hrk real q ν₀)
    ((kccIface (N := N) pkMsg cMsg kMsg decMsg).rawDec SqExt.none)
    (kccRead pkMsg cMsg kMsg decMsg) (fun ν o ix args => ?_) B hB
  have hq : (kccIface (N := N) pkMsg cMsg kMsg decMsg).rawDec SqExt.none
      (⟨o, ix⟩, SlotSpec.argVals SqExt.none args) = o.query args :=
    GameIface.rawDec_query SqExt.none (kccIface (N := N) pkMsg cMsg kMsg decMsg) o ix args
  rw [kccKey_get, hq]
  exact kccRead_kccAns d hsr hsk hrk S kg ec pkMsg cMsg kMsg decMsg cDec hpk hencap hemb hdec hrej
    hcDec real ν o args

include hpk hencap hemb hdec hrej hcDec in
/-- **The advantage of the KEM IND-CCA equivalence** at an adversary whose queries are calls and
that asks at most `q` queries is the IND-CCA advantage of core of the reduction `kemCcaRed` run on
the adversary with its raw queries decoded, when the key generation of `S` is `kg` of a uniform
seed and its encapsulation `ec` of uniform coins. -/
theorem kccEquiv_adv (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype (N.Val d.r)).map (ec pk)) (q : ℕ)
    (B : OracleAdv (kccRawIface (N := N) (F := F)).Q (kccRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (kccEquiv d hsr hsk hrk q).adv B =
      KEM.Games.indccaAdvantage S (kemCcaRed cDec q
        (B.subst ((kccIface (N := N) pkMsg cMsg kMsg decMsg).rawImpl SqExt.none))) := by
  have hB' : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((kccSide d hsr hsk hrk true q).game.accept B)
    ((kccSide d hsr hsk hrk false q).game.accept B) = _
  rw [accept_kccSide d hsr hsk hrk S kg ec pkMsg cMsg kMsg decMsg cDec hpk hencap hemb hdec hrej
      hcDec true q B hB',
    accept_kccSide d hsr hsk hrk S kg ec pkMsg cMsg kMsg decMsg cDec hpk hencap hemb hdec hrej
      hcDec false q B hB']
  refine advantage_kccGame S kg hkg ec henc cDec q _ ?_
  rw [GameIface.subst_rawImpl]
  exact OracleAdv.isQueryBound_mapQueryAnswer _ _ hq

end Side

/-! ## The rule at a protocol with decapsulations -/

/-- The actions of the KEM IND-CCA protocol: the publication of the public key, the challenge
and the decapsulations. -/
inductive KccAct
  /-- The publication of the public key. -/
  | pub
  /-- The challenge encapsulation. -/
  | chal
  /-- A decapsulation of the input. -/
  | dec
  deriving DecidableEq

/-- The three actions. -/
instance KccAct.fintype : Fintype KccAct :=
  ⟨{.pub, .chal, .dec}, fun x => by cases x <;> simp⟩

/-- One publication and one challenge; `n` decapsulations. -/
abbrev kccIx (n : ℕ) : KccAct → Type
  | .dec => Fin n
  | _ => Unit

/-- The index types of the actions are finite. -/
instance kccIx.fintype (n : ℕ) (a : KccAct) : Fintype (kccIx n a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance kccIx.decEq (n : ℕ) (a : KccAct) : DecidableEq (kccIx n a) := by
  cases a <;> infer_instance

/-- The actions of the KEM IND-CCA protocol with `n` decapsulations. -/
abbrev kccActs (n : ℕ) : ActSig where
  Act := KccAct
  Ix := kccIx n

section Rule

variable (d : KccSpot N F) (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk)
  (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : N.Val d.kk → SqMsg F)
  (decMsg : Option (N.Val d.kk) → SqMsg F)

/-- The protocol that outputs the public key, the challenge encapsulation (`real = true`) or its
ciphertext with the random key `kk[ik]`, and at each of `n` decapsulations the decapsulation of
its input refusing the challenge ciphertext. -/
def kccProto (n : ℕ) (real : Bool) : SqProto N F (kccActs n) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => d.pkT
    | .chal => fun _ => if real then d.encT else d.idealT
    | .dec => fun _ => d.decT .input
  dep _ _ _ _ := false

/-- The simulator of `kccProto`: the calls of `pk`, of `encap` and of `dec` on the input. -/
def kccProtoSim (n : ℕ) :
    SimProto (kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) (kccActs n) where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .call KccOrc.pk () Fin.elim0
    | .chal => fun _ => .call KccOrc.encap () Fin.elim0
    | .dec => fun _ => .call KccOrc.dec () fun _ => .input
  dep _ _ _ _ := false

/-- **The raw form of the simulator of `kccProto` deduces the protocol of side `real`** against
the side `real` at a call bound of at least its budget. -/
theorem kccProtoSim_deduces (n : ℕ) (real : Bool) (q : ℕ)
    (hq : (kccProtoSim d pkMsg cMsg kMsg decMsg n).budget ≤ q) :
    ∃ Inv, ((kccProtoSim d pkMsg cMsg kMsg decMsg n).toRaw SqExt.none).Deduces
      (kccSide d hsr hsk hrk real q) (kccProto d n real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kccSpec d hsr hsk hrk real q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True)
    (fun _ => (SimProto.budget_toRaw _ _).trans_le hq) ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun _ => trivial⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> cases real <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun _ => trivial⟩
  · rintro ν h ⟨a, i, inp⟩ _ _
    cases a <;> exact ⟨trivial, fun _ => by repeat' (first | exact trivial | rfl | constructor)⟩

include hsr hsk hrk in
/-- **The rule at `kccProto`.** The protocol whose challenge encapsulation returns its key is
equivalent to the protocol whose challenge returns a random key, both answering `n`
decapsulations that refuse the challenge ciphertext, with bound at the environment `Z` the
IND-CCA advantage of core of the reduction `kemCcaRed` run on the reduction of `Z` against
`kccProtoSim`, when the key generation of `S` is `kg` of a uniform seed and its encapsulation
`ec` of uniform coins. -/
theorem kccProto_kemCca [DecidableEq C] (S : KEM.Games.Scheme PK SK (N.Val d.kk) C)
    (kg : N.Val d.sk → PK × SK) (ec : PK → N.Val d.r → N.Val d.kk × C)
    (cDec : SqMsg F → Option C)
    (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
    (hencap : ∀ pk w, F.hash d.hencap (pkMsg pk) (.name d.r w) =
      .pair (cMsg (ec pk w).2) (kMsg (ec pk w).1))
    (hemb : ∀ w, F.fn d.femb (.name d.kk w) = kMsg w)
    (hdec : ∀ v x, F.hash d.hdec x (.name d.sk v) = decMsg ((cDec x).bind (S.decaps (kg v).2)))
    (hrej : decMsg none = .bool false) (hcDec : ∀ x c, cDec x = some c ↔ x = cMsg c)
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
    (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype (N.Val d.r)).map (ec pk)) (n : ℕ) :
    Indist (kccProto d n true).sys (kccProto d n false).sys fun _ Z =>
      KEM.Games.indccaAdvantage S
        (kemCcaRed cDec (kccProtoSim d pkMsg cMsg kMsg decMsg n).budget
          ((kccProtoSim d pkMsg cMsg kMsg decMsg n).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := kccProtoSim_deduces d hsr hsk hrk pkMsg cMsg kMsg decMsg n true _ le_rfl
  obtain ⟨_, hR⟩ := kccProtoSim_deduces d hsr hsk hrk pkMsg cMsg kMsg decMsg n false _ le_rfl
  have h := crypto_rule (kccEquiv d hsr hsk hrk
    (kccProtoSim d pkMsg cMsg kMsg decMsg n).budget) _ _ _ hL hR
  have hc : ∀ (o : KccOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((kccRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) KccOrc.arity
      (⟨o, ix⟩ : (_ : KccOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity
      ((⟨o, ix⟩ : (_ : KccOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => le_of_eq ((kccEquiv_adv d hsr hsk hrk S kg ec pkMsg cMsg kMsg
    decMsg cDec hpk hencap hemb hdec hrej hcDec hkg henc _ _
    (((kccProtoSim d pkMsg cMsg kMsg decMsg n).toRaw SqExt.none).isQueryBoundBy_reduction_zero
      _ hc Z)
    (by
      have hb := ((kccProtoSim d pkMsg cMsg kMsg decMsg n).toRaw
        SqExt.none).isQueryBound_reduction_budget Z
      rwa [SimProto.budget_toRaw] at hb)).trans ?_)
  exact congrArg (fun B => KEM.Games.indccaAdvantage S (kemCcaRed cDec _ B))
    (SimProto.reduction_toRaw SqExt.none (kccProtoSim d pkMsg cMsg kMsg decMsg n) Z).symm

end Rule

end CatCrypt.Crypto.SquirrelLogic

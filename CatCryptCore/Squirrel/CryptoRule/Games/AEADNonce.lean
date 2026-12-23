/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Squirrel.Tactic.Attr
public import CatCryptCore.Crypto.AEAD.NonceBased
public import CatCryptCore.Crypto.OracleAdversaryTimed
import CatCryptCore.Tactics.DeriveTimed

/-!
# The nonce-based AEAD equivalence with many encryptions

The equivalence `enc[j]() := henc(⟨n[j], ⟨m[j], a[j]⟩⟩, k[ik])` of a nonce-based AEAD scheme
`S : StreamMAC K Nn AD Blk HK T` (core `CatCryptCore.Crypto.AEAD.NonceBased`): on the left every
encryption at the offset `j` returns the encryption under the key `k[ik]` of the message
`msg j` with the nonce `nc j` and the associated data `ad j`; on the right it returns the
uniform ciphertext `femb[j](c[j])`, the name `c[j]` read through `cut j` as ciphertext blocks
and a tag. The nonces `nc j` are pairwise distinct and the messages have at most `ℓ` blocks.

The ideal oracle of core samples a fresh ciphertext at each answered query. The right side of
the equivalence draws the ciphertexts of all offsets in advance. The reduction `nonceRed`
keeps a cache of the answered offsets and asks the core oracle once per offset; against the
core ideal oracle its runs have the output distribution of the eager game
(`accept_nonceEagerGame`), and against the core real oracle that of the real game
(`accept_nonceRealGame`).

## Main results

* `nonceRed` — the reduction of an offset adversary to a nonce-respecting IND-CPA adversary.
* `nonceRealGame`, `nonceEagerGame` — the two sides as keyed games.
* `run_idealOracle_nonceRed` — lazy and eager sampling: the run of the reduction against the
  core ideal oracle from a cache is the run against the eager table completed by the cache.
* `accept_nonceEagerGame`, `accept_nonceRealGame` — the eager and real games accept with the
  probabilities of `cpaIdealGame` and `cpaRealGame` of `nonceRed`.
* `AEADNonceSpot`, `aeadNonceSpecL`, `aeadNonceSpecR`, `aeadNonceSideL`, `aeadNonceSideR`,
  `aeadNonceEquiv` — the equivalence, its sides the replicated packages of slot specifications
  over the raw interface `aeadNonceRawIface`; `accept_aeadNonceSideL`, `accept_aeadNonceSideR`
  — the sides accept as the real and the eager game at the cut of the adversary, its queries
  read as their offsets; `aeadNonceEquiv_adv` — its advantage at `B` is `INDCPA_Advantage S ℓ`
  of the reduction at that relabelled cut.
* `nonceRed.timed`, `nonceRed.timeBound_timed` — the costed reduction and its time.
* `aeadNonceProto_two` — two records under one key with distinct nonces are indistinguishable
  from two uniform ciphertexts.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.AEAD.NonceBased (StreamMAC EncQuery EncAnswer Refused realOracle
  idealOracle cpaRealGame cpaIdealGame INDCPA_Advantage unifList)
open scoped ENNReal

/-! ## The reduction and the games -/

section Games

variable {J Nn AD Blk T : Type} [DecidableEq J] [AddCommGroup T]

/-- **The reduction** of an offset adversary to a nonce-respecting IND-CPA adversary, from the
cache `c` of answered offsets: a cached offset is answered from the cache, a new offset `j` by
the encryption query `(nc j, ad j, msg j)`, whose answer is cached. -/
def nonceRed (nc : J → Nn) (ad : J → AD) (msg : J → List Blk) :
    (J → Option (List Blk × T)) → OracleAdv J (List Blk × T) Bool →
      OracleAdv (EncQuery Nn AD Blk) (EncAnswer Blk T) Bool
  | _, .ret b => .ret b
  | c, .rand p k => .rand p fun x => nonceRed nc ad msg c (k x)
  | c, .query j k =>
    match c j with
    | some a => nonceRed nc ad msg c (k a)
    | none => .query (nc j, ad j, msg j) fun r =>
      match r with
      | some a => nonceRed nc ad msg (Function.update c j (some a)) (k a)
      | none => nonceRed nc ad msg c (k ([], 0))

/-- The stateless oracle answering `g j` at the offset `j`. -/
noncomputable def nonceTabOracle (g : J → List Blk × T) (_ : Unit) (j : J) :
    PMF ((List Blk × T) × Unit) :=
  PMF.pure (g j, ())

/-- The real game: a uniform key `κ`, and at the offset `j` the encryption of `msg j` with the
nonce `nc j` and the associated data `ad j`. -/
noncomputable def nonceRealGame {K HK : Type} [Fintype K] [Nonempty K] [CryptoWord Blk]
    [Fintype HK] [Nonempty HK] [Fintype T] [Nonempty T] (S : StreamMAC K Nn AD Blk HK T)
    (nc : J → Nn) (ad : J → AD) (msg : J → List Blk) : KeyedGame J (List Blk × T) where
  Key := K
  State := Unit
  keyDist := PMF.uniformFintype K
  oracle κ := nonceTabOracle fun j => S.encrypt κ (nc j) (ad j) (msg j)
  init := ()

/-- The eager ideal game: a uniform value `f j` for every offset, and at the offset `j` the
ciphertext `cut j (f j)`. -/
noncomputable def nonceEagerGame {V : Type} [Fintype J] [Fintype V] [Nonempty V]
    (cut : J → V → List Blk × T) : KeyedGame J (List Blk × T) where
  Key := J → V
  State := Unit
  keyDist := PMF.uniformFintype (J → V)
  oracle f := nonceTabOracle fun j => cut j (f j)
  init := ()

/-- The distribution of an ideal ciphertext of `L` blocks: uniform blocks and a uniform tag. -/
noncomputable def idealCt [Fintype Blk] [Nonempty Blk] [Fintype T] [Nonempty T] (L : ℕ) :
    PMF (List Blk × T) :=
  (unifList Blk L).bind fun cs => (PMF.uniformFintype T).map fun t => (cs, t)

/-- The invariant of the reduction: every logged nonce is the nonce of a cached offset. -/
def NonceInv (nc : J → Nn) (c : J → Option (List Blk × T))
    (log : List (AEAD.NonceBased.Entry Nn AD Blk T)) : Prop :=
  ∀ e ∈ log, ∃ j, e.1 = nc j ∧ c j ≠ none

omit [DecidableEq J] [AddCommGroup T] in
/-- The invariant holds from the empty cache and log. -/
theorem nonceInv_nil (nc : J → Nn) :
    NonceInv (AD := AD) nc (fun _ => (none : Option (List Blk × T))) [] := by
  simp [NonceInv]

omit [AddCommGroup T] in
/-- Caching the answer of a new offset `j` and logging its entry keeps the invariant. -/
theorem nonceInv_update (nc : J → Nn) (ad : J → AD) (c : J → Option (List Blk × T))
    (log : List (AEAD.NonceBased.Entry Nn AD Blk T)) (h : NonceInv nc c log) (j : J)
    (a : List Blk × T) :
    NonceInv nc (Function.update c j (some a)) ((nc j, ad j, a.1, a.2) :: log) := by
  unfold NonceInv
  hyp_unfold
  grind

omit [DecidableEq J] [AddCommGroup T] in
/-- Under the invariant, the encryption query of an offset that is not cached is answered. -/
theorem not_refused_of_nonceInv (nc : J → Nn) (hnc : Function.Injective nc)
    (ad : J → AD) (msg : J → List Blk) (ℓ : ℕ) (hlen : ∀ j, (msg j).length ≤ ℓ)
    (c : J → Option (List Blk × T)) (log : List (AEAD.NonceBased.Entry Nn AD Blk T))
    (h : NonceInv nc c log) (j : J) (hj : c j = none) :
    ¬ Refused ℓ log (nc j, ad j, msg j) := by
  unfold Refused
  hyp_unfold
  grind

omit [DecidableEq J] [AddCommGroup T] in
/-- The core ideal oracle at an answered query draws an ideal ciphertext and logs it. -/
theorem idealOracle_of_not_refused [DecidableEq Nn] [CryptoWord Blk]
    [Fintype T] [Nonempty T] (ℓ : ℕ) (log : List (AEAD.NonceBased.Entry Nn AD Blk T))
    (q : EncQuery Nn AD Blk) (hq : ¬ Refused ℓ log q) :
    idealOracle ℓ log q = (idealCt q.2.2.length).map fun a =>
      (some a, (q.1, q.2.1, a.1, a.2) :: log) := by
  simp only [idealOracle, hq, ite_false, idealCt, PMF.map_bind, PMF.map_comp]
  rfl

omit [AddCommGroup T] in
/-- Resampling an offset that is not cached: the table completed by the cache, with the value
of `j` set to `v`, is the table completed by the cache with `cut j v` at `j`. -/
theorem getD_update_eq {V : Type} (c : J → Option (List Blk × T))
    (cut : J → V → List Blk × T) (f : J → V) (j : J) (v : V) (hj : c j = none) :
    (fun i => (c i).getD (cut i (Function.update f j v i))) =
      fun i => (Function.update c j (some (cut j v)) i).getD (cut i (f i)) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [hj]
  · simp [Function.update_of_ne hi]

/-- **Lazy and eager sampling.** Against the core ideal oracle, the run of the reduction from
the cache `c` and the log `log` has the output distribution of the run of `B` against the table
drawn in advance, `cut j (f j)` for a uniform `f`, completed by the cache. -/
theorem run_idealOracle_nonceRed [DecidableEq Nn] [CryptoWord Blk]
    [Fintype T] [Nonempty T] [Fintype J] {V : Type} [Fintype V] [Nonempty V]
    (nc : J → Nn) (hnc : Function.Injective nc) (ad : J → AD) (msg : J → List Blk) (ℓ : ℕ)
    (hlen : ∀ j, (msg j).length ≤ ℓ) (cut : J → V → List Blk × T)
    (hcut : ∀ j, (PMF.uniformFintype V).map (cut j) = idealCt (msg j).length)
    (B : OracleAdv J (List Blk × T) Bool) (c : J → Option (List Blk × T))
    (log : List (AEAD.NonceBased.Entry Nn AD Blk T)) (h : NonceInv nc c log) :
    (OracleAdv.run (idealOracle ℓ) (nonceRed nc ad msg c B) log).map Prod.fst =
      (PMF.uniformFintype (J → V)).bind fun f =>
        (OracleAdv.run (nonceTabOracle fun j => (c j).getD (cut j (f j))) B ()).map
          Prod.fst := by
  induction B generalizing c log with
  | ret b => simp [nonceRed, PMF.pure_map]
  | rand p k ih =>
    simp only [nonceRed, OracleAdv.run_rand, PMF.map_bind, ih _ c log h]
    exact PMF.bind_comm _ _ _
  | query j k ih =>
    cases hj : c j with
    | some a =>
      simp only [nonceRed, hj, ih a c log h]
      simp [nonceTabOracle, hj]
    | none =>
      have hq := not_refused_of_nonceInv nc hnc ad msg ℓ hlen c log h j hj
      simp only [nonceRed, hj, OracleAdv.run_query, idealOracle_of_not_refused ℓ log _ hq,
        PMF.bind_map, PMF.map_bind, Function.comp_def]
      simp only [ih _ _ _ (nonceInv_update nc ad c log h j _)]
      conv_rhs => rw [bind_uniform_update j]
      simp only [nonceTabOracle, PMF.pure_bind, getD_update_eq c cut _ j _ hj,
        Function.update_self]
      rw [PMF.bind_comm, ← hcut j]
      simp only [hj, Option.getD_none, PMF.bind_map, Function.comp_def]

/-- **The eager game is the core ideal game of the reduction.** -/
theorem accept_nonceEagerGame [DecidableEq Nn] [CryptoWord Blk]
    [Fintype T] [Nonempty T] [Fintype J] {V : Type} [Fintype V] [Nonempty V]
    (nc : J → Nn) (hnc : Function.Injective nc) (ad : J → AD) (msg : J → List Blk) (ℓ : ℕ)
    (hlen : ∀ j, (msg j).length ≤ ℓ) (cut : J → V → List Blk × T)
    (hcut : ∀ j, (PMF.uniformFintype V).map (cut j) = idealCt (msg j).length)
    (B : OracleAdv J (List Blk × T) Bool) :
    (nonceEagerGame cut).accept B =
      prTrue (cpaIdealGame ℓ (nonceRed nc ad msg (fun _ => none) B)) Heap.empty := by
  have h := run_idealOracle_nonceRed nc hnc ad msg ℓ hlen cut hcut B (fun _ => none) []
    (nonceInv_nil nc)
  simp only [cpaIdealGame, prTrue_liftPMF, KeyedGame.accept, nonceEagerGame]
  rw [h]
  rfl

/-- Against the core real oracle under the key `k`, the run of the reduction from a cache of
encryptions has the output distribution of the run of `B` against the real table. -/
theorem run_realOracle_nonceRed [DecidableEq Nn] [CryptoWord Blk]
    {K HK : Type} [Fintype HK] [Nonempty HK] [Fintype T] [Nonempty T]
    (S : StreamMAC K Nn AD Blk HK T) (k : K)
    (nc : J → Nn) (hnc : Function.Injective nc) (ad : J → AD) (msg : J → List Blk) (ℓ : ℕ)
    (hlen : ∀ j, (msg j).length ≤ ℓ) (B : OracleAdv J (List Blk × T) Bool)
    (c : J → Option (List Blk × T)) (log : List (AEAD.NonceBased.Entry Nn AD Blk T))
    (h : NonceInv nc c log) (hc : ∀ j a, c j = some a → a = S.encrypt k (nc j) (ad j) (msg j)) :
    (OracleAdv.run (realOracle S ℓ k) (nonceRed nc ad msg c B) log).map Prod.fst =
      (OracleAdv.run (nonceTabOracle fun j => S.encrypt k (nc j) (ad j) (msg j)) B ()).map
        Prod.fst := by
  induction B generalizing c log with
  | ret b => simp [nonceRed, PMF.pure_map]
  | rand p k' ih =>
    simp only [nonceRed, OracleAdv.run_rand, PMF.map_bind, ih _ c log h hc]
  | query j k' ih =>
    cases hj : c j with
    | some a =>
      simp only [nonceRed, hj, ih a c log h hc]
      simp [nonceTabOracle, hc j a hj]
    | none =>
      have hq := not_refused_of_nonceInv nc hnc ad msg ℓ hlen c log h j hj
      simp only [nonceRed, hj, OracleAdv.run_query, realOracle, hq, ite_false, PMF.pure_bind]
      rw [ih _ _ _ (nonceInv_update nc ad c log h j _)]
      · simp [nonceTabOracle]
      · intro i a hi
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, Option.some.injEq] at hi
          exact hi.symm
        · rw [Function.update_of_ne hij] at hi
          exact hc i a hi

/-- **The real game is the core real game of the reduction.** -/
theorem accept_nonceRealGame [DecidableEq Nn] [CryptoWord Blk]
    {K HK : Type} [Fintype K] [Nonempty K] [Fintype HK] [Nonempty HK]
    [Fintype T] [Nonempty T] (S : StreamMAC K Nn AD Blk HK T)
    (nc : J → Nn) (hnc : Function.Injective nc) (ad : J → AD) (msg : J → List Blk) (ℓ : ℕ)
    (hlen : ∀ j, (msg j).length ≤ ℓ) (B : OracleAdv J (List Blk × T) Bool) :
    (nonceRealGame S nc ad msg).accept B =
      prTrue (cpaRealGame S ℓ (nonceRed nc ad msg (fun _ => none) B)) Heap.empty := by
  simp only [cpaRealGame, prTrue_liftPMF, KeyedGame.accept, nonceRealGame]
  congr 2
  funext k
  exact (run_realOracle_nonceRed S k nc hnc ad msg ℓ hlen B _ [] (nonceInv_nil nc)
    (by simp)).symm

end Games

/-! ## The equivalence -/

/-- The oracle of the nonce-based AEAD equivalence: the encryption. -/
inductive AEADNonceOrc
  /-- The encryption, at the offsets of the ciphertext symbol. -/
  | enc
  deriving DecidableEq

variable {N : NameSig} {F : FunSig N}

/-- The query interface of the nonce-based AEAD equivalence: the encryption oracle of no
argument at the offsets of the symbol `c`, whose answers are ciphertexts read as messages
through `ctMsg`. -/
abbrev aeadNonceIface (c : N.Sym) {Ct : Type} (ctMsg : Ct → SqMsg F) : GameIface N F where
  Orc := AEADNonceOrc
  arity _ := 0
  Ix _ := N.Idx c
  Q := N.Idx c
  A := Ct
  query _ j _ := j
  read := ctMsg

/-- The symbols of the nonce-based AEAD equivalence in a protocol: the key name `k[ik]`, the
encryption hash `henc`, the symbol `c` of the uniform ciphertexts, whose indices are the offsets,
the reading `femb j` of the ciphertext name `c[j]`, and the constants of the nonce, the message
and the associated data of the offset `j`. -/
structure AEADNonceSpot (N : NameSig) (F : FunSig N) where
  /-- The key symbol. -/
  k : N.Sym
  /-- The index of the key name. -/
  ik : N.Idx k
  /-- The encryption `henc(⟨n, ⟨m, a⟩⟩, key)`. -/
  henc : F.Hs
  /-- The symbol of the uniform ciphertexts; its indices are the offsets. -/
  c : N.Sym
  /-- The reading of the uniform ciphertext name of an offset as a message. -/
  femb : N.Idx c → F.Fn
  /-- The nonce of an offset. -/
  nT : N.Idx c → F.D
  /-- The message of an offset. -/
  mT : N.Idx c → F.D
  /-- The associated data of an offset. -/
  aT : N.Idx c → F.D

namespace AEADNonceSpot

variable (d : AEADNonceSpot N F)

/-- The encryption `henc(⟨n[j], ⟨m[j], a[j]⟩⟩, k[ik])` at the offset `j`. -/
def realT {V : Type} (j : N.Idx d.c) : STm N F V :=
  .hash d.henc (.pair (.cst (d.nT j)) (.pair (.cst (d.mT j)) (.cst (d.aT j)))) (.name d.k d.ik)

/-- The uniform ciphertext `femb[j](c[j])` at the offset `j`. -/
def idealT {V : Type} (j : N.Idx d.c) : STm N F V := .fn (d.femb j) (.name d.c j)

/-- The term of the side `real` at the offset `j`. -/
def tmpl {V : Type} (real : Bool) (j : N.Idx d.c) : STm N F V :=
  if real then d.realT j else d.idealT j

end AEADNonceSpot

section Side

variable {K Nn AD Blk HK T : Type} [Fintype K] [Nonempty K] [CryptoWord Blk] [Fintype HK]
  [Nonempty HK] [AddCommGroup T] [Fintype T] [Nonempty T]
  (d : AEADNonceSpot N F) (S : StreamMAC K Nn AD Blk HK T)
  (nc : N.Idx d.c → Nn) (ad : N.Idx d.c → AD) (msg : N.Idx d.c → List Blk)
  (ek : K ≃ N.Val d.k) (cut : N.Idx d.c → N.Val d.c → List Blk × T)
  (ctMsg : List Blk × T → SqMsg F)
  (henc : ∀ κ j, F.hash d.henc (.pair (.dat (d.nT j)) (.pair (.dat (d.mT j)) (.dat (d.aT j))))
    (.name d.k (ek κ)) = ctMsg (S.encrypt κ (nc j) (ad j) (msg j)))
  (hemb : ∀ j w, F.fn (d.femb j) (.name d.c w) = ctMsg (cut j w))

/-- The raw form of the nonce-based AEAD interface: the encryption slots at the offsets of `c`,
of no argument. -/
abbrev aeadNonceRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) AEADNonceOrc (fun _ => 0) (fun _ => N.Idx d.c)

/-- The encryption slots at every offset. -/
noncomputable def aeadNonceOps : List ((_ : AEADNonceOrc) × N.Idx d.c) :=
  (Finset.univ : Finset (N.Idx d.c)).toList.map fun j => ⟨.enc, j⟩

/-- Every encryption slot is listed. -/
theorem mem_aeadNonceOps (op : (_ : AEADNonceOrc) × N.Idx d.c) : op ∈ aeadNonceOps d := by
  rcases op with ⟨⟨⟩, j⟩
  simp [aeadNonceOps]

/-- **The slot specification of the real side** of the nonce-based AEAD equivalence: the key
name `k[ik]`, the encryption slot at every offset answered at most `q` times, no cell, the
condition `true`, and the template `henc(⟨n[j], ⟨m[j], a[j]⟩⟩, k[ik])` returned at the key read
from its draw. -/
noncomputable def aeadNonceSpecL (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) AEADNonceOrc (fun _ => 0) (fun _ => N.Idx d.c) where
  names := [⟨d.k, d.ik⟩]
  names_nodup := List.nodup_singleton _
  ops := aeadNonceOps d
  mem_ops := mem_aeadNonceOps d
  q _ := q
  cells := []
  cond _ _ := .app (SqFn.bool true) []
  writes _ _ := []
  ret _ j := (d.realT j : STm N F (Fin 0)).toExp (fun _ _ => .var 0 [])
    (.app (SqFn.bool false) []) Fin.elim0
  tmpl _ j := d.realT j
  argOk _ _ _ := True
  ret_eval := by
    intro _ j ν args M n _ hM _
    have h0 := hM ⟨0, by simp⟩
    simp only [List.get_eq_getElem, List.getElem_cons_zero] at h0
    simp only [AEADNonceSpot.realT, STm.toExp, GameLang.Exp.eval, GameLang.Exp.evalList,
      sqSig_interp]
    have hr : (M.env [(0, n)]).read 0 [] = ⟨SqTy.name d.k, ν d.k d.ik⟩ := by
      simp [GameLang.Mem.env, h0]
    rw [hr]
    exact congrArg msgVal rfl

/-- The names of the ideal side: the ciphertext names `c[j]` of every offset. -/
noncomputable def aeadNonceNamesR : List ((s : N.Sym) × N.Idx s) :=
  (Finset.univ : Finset (N.Idx d.c)).toList.map (Sigma.mk d.c)

/-- **The slot specification of the ideal side** of the nonce-based AEAD equivalence: the
ciphertext names `c[j]` of every offset, the encryption slots, and the template `femb[j](c[j])`
returned at the name read from its draw. -/
noncomputable def aeadNonceSpecR (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) AEADNonceOrc (fun _ => 0) (fun _ => N.Idx d.c) where
  names := aeadNonceNamesR d
  names_nodup := (Finset.nodup_toList _).map sigma_mk_injective
  ops := aeadNonceOps d
  mem_ops := mem_aeadNonceOps d
  q _ := q
  cells := []
  cond _ _ := .app (SqFn.bool true) []
  writes _ _ := []
  ret _ j := (d.idealT j : STm N F (Fin 0)).toExp
    (fun s i => .var ((aeadNonceNamesR d).idxOf ⟨s, i⟩) []) (.app (SqFn.bool false) [])
    Fin.elim0
  tmpl _ j := d.idealT j
  argOk _ _ _ := True
  ret_eval := by
    intro _ j ν args M n _ hM _
    have hx : (⟨d.c, j⟩ : (s : N.Sym) × N.Idx s) ∈ aeadNonceNamesR d := by
      simp [aeadNonceNamesR]
    have h := hM ⟨_, List.idxOf_lt_length_of_mem hx⟩
    simp only [List.get_eq_getElem] at h
    rw [List.getElem_idxOf] at h
    simp only [AEADNonceSpot.idealT, STm.toExp, GameLang.Exp.eval, GameLang.Exp.evalList,
      sqSig_interp]
    have hr : (M.env [(0, n)]).read ((aeadNonceNamesR d).idxOf ⟨d.c, j⟩) [] =
        ⟨SqTy.name d.c, ν d.c j⟩ := by
      simp [GameLang.Mem.env, h]
    rw [hr]
    exact congrArg msgVal rfl

/-- **The real side** of the nonce-based AEAD equivalence: the replication of the package of
`aeadNonceSpecL q`, each slot parameter at `q`. -/
noncomputable def aeadNonceSideL (q : ℕ) : EquivSide (aeadNonceRawIface (N := N) (F := F) d) :=
  EquivSide.ofTmpl (aeadNonceSpecL d q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The ideal side** of the nonce-based AEAD equivalence: the replication of the package of
`aeadNonceSpecR q`, each slot parameter at `q`. -/
noncomputable def aeadNonceSideR (q : ℕ) : EquivSide (aeadNonceRawIface (N := N) (F := F) d) :=
  EquivSide.ofTmpl (aeadNonceSpecR d q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The nonce-based AEAD equivalence** at the call bound `q`: the encryption at every offset
on the left and a uniform ciphertext at every offset on the right, on the raw interface
`aeadNonceRawIface`. -/
noncomputable def aeadNonceEquiv (q : ℕ) : GameEquiv N F where
  I := aeadNonceRawIface d
  L := aeadNonceSideL d q
  R := aeadNonceSideR d q

include ek henc in
/-- **The real side accepts as the real game**: at every adversary `B`, as the real game
accepts the cut of `B` at `q` with every query read as its offset and every ciphertext as its
message. -/
theorem accept_aeadNonceSideL (q : ℕ)
    (B : OracleAdv (aeadNonceRawIface d).Q (aeadNonceRawIface d).A Bool) :
    (aeadNonceSideL d q).game.accept B =
      (nonceRealGame S nc ad msg).accept (OracleAdv.mapQueryAnswer (fun x => x.1.2)
        (fun c => [msgVal (ctMsg c)]) (B.cap (fun _ => q) Prod.fst [])) := by
  refine (aeadNonceSpecL d q).accept_repl_nil (fun _ => q) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ => trivial) (fun _ _ _ => rfl) (nonceRealGame S nc ad msg)
    (fun κ j => S.encrypt κ (nc j) (ad j) (msg j)) (fun _ _ _ => rfl) (fun t => ek.symm t.1) ?_
    (fun op => op.2) ctMsg ?_ B
  · rw [tkeyDist_nameKeys]
    exact (PMF.uniformFintype_map_equiv ((Equiv.prodPUnit _).trans ek.symm)).symm
  · intro ν o j
    have h := henc (ek.symm (ν d.k d.ik)) j
    simp only [Equiv.apply_symm_apply] at h
    simp [AEADNonceSpot.realT, STm.eval, h, SlotSpec.lens, nameLens, nameKeyGet, aeadNonceSpecL]

omit [CryptoWord Blk] [AddCommGroup T] [Fintype T] [Nonempty T] in
/-- The ciphertext names read from the typed key drawn by the ideal side, at the key of `ν`,
are the ciphertext names of `ν`. -/
theorem aeadNonceSpecR_key (q : ℕ) (ν₀ ν : NameVal N) :
    (fun j => ((aeadNonceSpecR d q).lens.set ν₀ ((aeadNonceSpecR d q).lens.get ν)) d.c j) =
      ν d.c := by
  funext j
  have hx : (⟨d.c, j⟩ : (s : N.Sym) × N.Idx s) ∈ aeadNonceNamesR d := by
    simp [aeadNonceNamesR]
  exact (nameKeySet_mem SqExt.none 0 (aeadNonceNamesR d) ν₀ ν _ d.c j hx).trans
    (congrFun (congrFun (nameKeySet_get SqExt.none 0 (aeadNonceNamesR d) ν) d.c) j)

omit [CryptoWord Blk] [AddCommGroup T] [Fintype T] [Nonempty T] in
/-- The ciphertext names read from the typed key drawn by the ideal side are uniform. -/
theorem aeadNonceSpecR_keyDist (q : ℕ) (ν₀ : NameVal N) :
    PMF.uniformFintype (N.Idx d.c → N.Val d.c) =
      (GameLang.tkeyDist (nameKeys SqExt.none 0 (aeadNonceSpecR d q).names)).map
        fun t j => ((aeadNonceSpecR d q).lens.set ν₀ t) d.c j := by
  rw [tkeyDist_nameKeys_eq_map SqExt.none 0 _ (aeadNonceSpecR d q).names_nodup, PMF.map_comp]
  exact (NameLens.map_get_nameDist (NameLens.sym d.c)).symm.trans
    (congrArg (fun f => PMF.map f (nameDist N))
      (funext fun ν => (aeadNonceSpecR_key d q ν₀ ν).symm))

omit [CryptoWord Blk] [AddCommGroup T] [Fintype T] [Nonempty T] in
include hemb in
/-- **The ideal side accepts as the eager game**, at the same relabelling of the cut. -/
theorem accept_aeadNonceSideR (q : ℕ)
    (B : OracleAdv (aeadNonceRawIface d).Q (aeadNonceRawIface d).A Bool) :
    (aeadNonceSideR d q).game.accept B =
      (nonceEagerGame cut).accept (OracleAdv.mapQueryAnswer (fun x => x.1.2)
        (fun c => [msgVal (ctMsg c)]) (B.cap (fun _ => q) Prod.fst [])) := by
  let ν₀ : NameVal N := fun _ _ => Classical.arbitrary _
  refine (aeadNonceSpecR d q).accept_repl_nil (fun _ => q) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ => trivial) (fun _ _ _ => rfl) (nonceEagerGame cut)
    (fun f j => cut j (f j)) (fun _ _ _ => rfl)
    (fun t j => ((aeadNonceSpecR d q).lens.set ν₀ t) d.c j)
    (aeadNonceSpecR_keyDist d q ν₀) (fun op => op.2) ctMsg ?_ B
  intro ν o j
  have h := congrFun (aeadNonceSpecR_key d q ν₀ ν) j
  rw [h]
  exact (hemb j _).symm

include ek henc hemb in
/-- **The advantage of the nonce-based AEAD equivalence** at the adversary `B` is the IND-CPA
advantage against `S` on messages of at most `ℓ` blocks of `nonceRed` at the cut of `B` at `q`,
with every query read as its offset and every ciphertext as its message, when the nonces of the
offsets are distinct and `cut j` maps a uniform name value to an ideal ciphertext of the length
of `msg j`. -/
@[sq_equiv]
theorem aeadNonceEquiv_adv [DecidableEq Nn] (hnc : Function.Injective nc) (ℓ : ℕ)
    (hlen : ∀ j, (msg j).length ≤ ℓ)
    (hcut : ∀ j, (PMF.uniformFintype (N.Val d.c)).map (cut j) = idealCt (msg j).length)
    (q : ℕ) (B : OracleAdv (aeadNonceRawIface d).Q (aeadNonceRawIface d).A Bool) :
    (aeadNonceEquiv d q).adv B =
      INDCPA_Advantage S ℓ (nonceRed nc ad msg (fun _ => none)
        (OracleAdv.mapQueryAnswer (fun x => x.1.2) (fun c => [msgVal (ctMsg c)])
          (B.cap (fun _ => q) Prod.fst []))) := by
  change absDiff ((aeadNonceSideL d q).game.accept B) ((aeadNonceSideR d q).game.accept B) = _
  rw [accept_aeadNonceSideL d S nc ad msg ek ctMsg henc,
    accept_aeadNonceSideR d cut ctMsg hemb, accept_nonceRealGame S nc hnc ad msg ℓ hlen,
    accept_nonceEagerGame nc hnc ad msg ℓ hlen cut hcut]
  rfl

/-! ## The rule at a protocol with two records -/

/-- The protocol that outputs the record of the offset `j₀` and then the record of the offset
`j₁`: their encryptions (`real = true`) or their uniform ciphertexts (`real = false`). -/
def aeadNonceProto (j₀ j₁ : N.Idx d.c) (real : Bool) : SqProto N F twoActs where
  cond _ _ := .bool true
  out a _ := d.tmpl real (if a then j₁ else j₀)
  dep _ _ _ _ := false

/-- The simulator of `aeadNonceProto`: the calls of the encryption at `j₀` and at `j₁`. -/
def aeadNonceProtoSim (j₀ j₁ : N.Idx d.c) :
    SimProto (aeadNonceIface (N := N) d.c ctMsg) twoActs where
  cond _ _ := .bool true
  out a _ := .call AEADNonceOrc.enc (if a then j₁ else j₀) Fin.elim0
  dep _ _ _ _ := false

omit [Fintype K] [Nonempty K] [CryptoWord Blk] [Fintype HK] [Nonempty HK] [AddCommGroup T]
  [Fintype T] [Nonempty T] in
/-- The simulator of `aeadNonceProto` asks two queries. -/
theorem aeadNonceProtoSim_budget (j₀ j₁ : N.Idx d.c) :
    (aeadNonceProtoSim d ctMsg j₀ j₁).budget = 2 := by
  simp [SimProto.budget, SimProto.instCalls, aeadNonceProtoSim, DTm.calls]

omit [Fintype K] [Nonempty K] [CryptoWord Blk] [Fintype HK] [Nonempty HK] [AddCommGroup T]
  [Fintype T] [Nonempty T] in
/-- The raw form of the simulator of `aeadNonceProto` deduces the two encryptions against the
real side at the call bound `2`. -/
theorem aeadNonceProtoSim_deduces_real (j₀ j₁ : N.Idx d.c) :
    ∃ Inv, ((aeadNonceProtoSim d ctMsg j₀ j₁).toRaw SqExt.none).Deduces (aeadNonceSideL d 2)
      (aeadNonceProto d j₀ j₁ true) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (aeadNonceSpecL d 2) (fun _ => 2) (fun _ => 0)
    (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw, aeadNonceProtoSim_budget]
    rfl
  · intro o ix ν inp ρ
    rfl
  · intro a i
    cases a <;> exact ⟨trivial, fun j => j.elim0⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> rfl
  · intro a i
    cases a <;> exact ⟨trivial, fun j => j.elim0⟩
  · rintro ν h ⟨a, ⟨⟩, inp⟩ _ _
    exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩

omit [Fintype K] [Nonempty K] [CryptoWord Blk] [Fintype HK] [Nonempty HK] [AddCommGroup T]
  [Fintype T] [Nonempty T] in
/-- The raw form of the simulator of `aeadNonceProto` deduces the two uniform ciphertexts
against the ideal side at the call bound `2`. -/
theorem aeadNonceProtoSim_deduces_ideal (j₀ j₁ : N.Idx d.c) :
    ∃ Inv, ((aeadNonceProtoSim d ctMsg j₀ j₁).toRaw SqExt.none).Deduces (aeadNonceSideR d 2)
      (aeadNonceProto d j₀ j₁ false) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (aeadNonceSpecR d 2) (fun _ => 2) (fun _ => 0)
    (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw, aeadNonceProtoSim_budget]
    rfl
  · intro o ix ν inp ρ
    rfl
  · intro a i
    cases a <;> exact ⟨trivial, fun j => j.elim0⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> rfl
  · intro a i
    cases a <;> exact ⟨trivial, fun j => j.elim0⟩
  · rintro ν h ⟨a, ⟨⟩, inp⟩ _ _
    exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩

include ek henc hemb in
/-- **Two records under one key.** The protocol that outputs the encryptions of the records of
the offsets `j₀` and `j₁` under the key `k[ik]`, with the distinct nonces `nc j₀` and `nc j₁`
when `j₀ ≠ j₁`, is equivalent to the protocol that outputs two uniform ciphertexts, with bound
the IND-CPA advantage of the reduction of the environment against `aeadNonceProtoSim`. -/
theorem aeadNonceProto_two [DecidableEq Nn] (hnc : Function.Injective nc) (ℓ : ℕ)
    (hlen : ∀ j, (msg j).length ≤ ℓ)
    (hcut : ∀ j, (PMF.uniformFintype (N.Val d.c)).map (cut j) = idealCt (msg j).length)
    (j₀ j₁ : N.Idx d.c) :
    Indist (aeadNonceProto d j₀ j₁ true).sys (aeadNonceProto d j₀ j₁ false).sys fun _ Z =>
      INDCPA_Advantage S ℓ (nonceRed nc ad msg (fun _ => none)
        ((aeadNonceProtoSim d ctMsg j₀ j₁).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := aeadNonceProtoSim_deduces_real d ctMsg j₀ j₁
  obtain ⟨_, hR⟩ := aeadNonceProtoSim_deduces_ideal d ctMsg j₀ j₁
  refine crypto_rule_toRaw SqExt.none (aeadNonceSideL d 2) (aeadNonceSideR d 2) _ _
    (aeadNonceProtoSim d ctMsg j₀ j₁) hL hR
    (fun B => INDCPA_Advantage S ℓ (nonceRed nc ad msg (fun _ => none) B)) fun B hB => ?_
  have h := aeadNonceEquiv_adv d S nc ad msg ek cut ctMsg henc hemb hnc ℓ hlen hcut 2 B
  rw [OracleAdv.cap_eq_of_isQueryBound [] hB
    (fun _ => (aeadNonceProtoSim_budget d ctMsg j₀ j₁).le)] at h
  rw [GameIface.subst_rawImpl]
  exact h

end Side

/-! ## Running time of the reduction -/

section Timed

open OracleAdv.Timed

derive_timed nonceRed

/-- The arithmetic of one node of the reduction: a node of cost `cb` before a remainder of time
`n'` within the time `n`, a step of cost `E` below the factor `A`, and a remainder bound with
factor `A' ≤ A`. -/
theorem nonceRed_step_le {A A' n n' cb E : ℕ} (hE : E + 1 ≤ A) (hA' : A' ≤ A)
    (hn : n' + 1 + cb ≤ n) : A' * n' + 1 + E + cb ≤ A * n + 1 := by
  nlinarith

/-- **Time of the reduction.** If the costed adversary `Bt` takes time `n`, the costs of the
nonce, the associated data and the message of every offset sum to at most `M`, and every
lookup in the cache costs at most `X`, the costed reduction takes time at most
`(M + X + 3 n + 12) n + 1`: a step of at most `M + X + 12` units per node of the adversary, and a
lookup cost that grows by at most three units per cached offset. -/
theorem nonceRed.timeBound_timed {J Nn AD Blk T : Type} [DecidableEq J] [AddCommGroup T]
    (nc : J → Nn) (ncCost : J → ℕ) (ad : J → AD) (adCost : J → ℕ) (msg : J → List Blk)
    (msgCost : J → ℕ) {M : ℕ} (hM : ∀ j, ncCost j + adCost j + msgCost j ≤ M) :
    ∀ (Bt : OracleAdv.Timed J (List Blk × T) Bool) (x : J → Option (List Blk × T))
      (xCost : J → ℕ) {X n : ℕ}, (∀ j, xCost j ≤ X) → Bt.TimeBound n →
      StepTimeBound (nonceRed.timed nc ncCost ad adCost msg msgCost x xCost Bt)
        ((M + X + 3 * n + 12) * n + 1) := by
  intro Bt
  induction Bt with
  | ret a =>
    intro x xCost X n _ _
    rw [nonceRed.timed.eq_1]
    exact ⟨by dsimp only; omega, trivial⟩
  | rand p c k ih =>
    intro x xCost X n hX hT
    rw [nonceRed.timed.eq_1]
    dsimp only
    obtain ⟨h1, h2⟩ := hT
    have hA : M + X + 3 * n + 12 ≤ (M + X + 3 * n + 12) * n := Nat.le_mul_of_pos_right _ h1
    refine ⟨by omega, (timeBound_rand_iff _ _ _ _).2 ⟨by omega, fun b => ?_⟩⟩
    have hs := ih b x xCost hX (h2 b).2
    have hcb := (h2 b).1
    have hk : (M + X + 3 * (n - 1 - c b) + 12) * (n - 1 - c b) + 1 + 4 + c b ≤
        (M + X + 3 * n + 12) * n + 1 :=
      nonceRed_step_le (by omega) (by omega) (by omega)
    exact (stepTimeBound_delay (c := 2 + c b) hs).mono (by omega)
  | query d c k ih =>
    intro x xCost X n hX hT
    rw [nonceRed.timed.eq_1]
    dsimp only
    obtain ⟨h1, h2⟩ := hT
    have hd := hX d
    have hMd := hM d
    split
    · rename_i a _
      have hs := ih a x xCost hX (h2 a).2
      have hca := (h2 a).1
      have hk : (M + X + 3 * (n - 1 - c a) + 12) * (n - 1 - c a) + 1 + (5 + X) + c a ≤
          (M + X + 3 * n + 12) * n + 1 :=
        nonceRed_step_le (by omega) (by omega) (by omega)
      exact (stepTimeBound_delay (c := 3 + xCost d)
        (stepTimeBound_delay (c := 2 + c a) hs)).mono (by omega)
    · have hA : M + X + 3 * n + 12 ≤ (M + X + 3 * n + 12) * n := Nat.le_mul_of_pos_right _ h1
      refine (stepTimeBound_delay (c := 3 + xCost d)
        (n := (M + X + 3 * n + 12) * n + 1 - (3 + xCost d)) ⟨by omega,
          (timeBound_query_iff _ _ _ _).2 ⟨by omega, fun r => ?_⟩⟩).mono (by omega)
      cases r with
      | some a =>
        have hX' : ∀ j, (2 + if _ : j = d then 0 else 1 + xCost j) ≤ X + 3 := by
          intro j
          have := hX j
          split <;> omega
        have hs := ih a (Function.update x d (some a)) _ hX' (h2 a).2
        have hca := (h2 a).1
        have hk : (M + (X + 3) + 3 * (n - 1 - c a) + 12) * (n - 1 - c a) + 1 + (10 + X + M) +
            c a ≤ (M + X + 3 * n + 12) * n + 1 :=
          nonceRed_step_le (by omega) (by omega) (by omega)
        exact (stepTimeBound_delay (c := 1)
          (stepTimeBound_delay (c := 2 + c a) hs)).mono (by omega)
      | none =>
        have hs := ih ([], 0) x xCost hX (h2 ([], 0)).2
        have hca := (h2 ([], 0)).1
        have hk : (M + X + 3 * (n - 1 - c ([], 0)) + 12) * (n - 1 - c ([], 0)) + 1 +
            (10 + X + M) + c ([], 0) ≤ (M + X + 3 * n + 12) * n + 1 :=
          nonceRed_step_le (by omega) (by omega) (by omega)
        exact (stepTimeBound_delay (c := 1)
          (stepTimeBound_delay (c := 2 + c ([], 0)) hs)).mono (by omega)

end Timed

end CatCrypt.Crypto.SquirrelLogic

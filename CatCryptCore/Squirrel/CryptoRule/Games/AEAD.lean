/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.CryptoRule.SideNil
public import CatCryptCore.Squirrel.CryptoRule.SideRaw
public import CatCryptCore.Squirrel.Tactic.Attr
public import CatCryptCore.Crypto.Assumptions.AEAD
public import CatCryptCore.Crypto.KeyedGames.AEAD
public import CatCryptCore.Crypto.OracleAdversaryTimed

/-!
# The AEAD real-or-random equivalence

The confidentiality equivalence of an authenticated encryption scheme with associated data
`D : AEADDef W C AD` (core `CatCryptCore.Crypto.Assumptions.AEAD`): the oracle
`chal() := henc(⟨m, a⟩, k[ik])`, the encryption of the constant message `m` with the constant
associated data `a` under the key name `k[ik]`, on the left, and `chal() := femb(c[ic])`, a
uniform ciphertext `c[ic]` read as a message, on the right. Both sides are the single-sample
real-or-random game of core: the left game draws the key and answers the encryption of the
plaintext `pt` with the associated data `ad`, the right game draws a uniform ciphertext. The
advantage of the equivalence at an oracle adversary `B` is `AEAD_Advantage D pt ad` of the
adversary `aeadChalRed B`, which answers every challenge query with its input ciphertext.

## Main results

* `AEADOrc`, `aeadIface` — the challenge oracle and the query interface.
* `aeadChalOracle`, `aeadChalRed` — the stateless oracle answering a fixed ciphertext and the
  reduction of an oracle adversary to a single-sample AEAD adversary.
* `aeadRealGame`, `aeadIdealGame` — the two sides as keyed games;
  `accept_aeadRealGame`, `accept_aeadIdealGame` — they accept with the probabilities of
  `AEAD_Game_Real` and `AEAD_Game_Ideal` of `aeadChalRed B`.
* `AEADSpot`, `aeadSpec`, `aeadSide`, `aeadEquiv` — the equivalence, its sides the replicated
  packages of slot specifications over the raw interface `aeadRawIface`;
  `accept_aeadSide_true`, `accept_aeadSide_false` — the sides accept as the real and the ideal
  game at the cut of the adversary, its queries read as the challenge;
  `aeadEquiv_adv` — the advantage at `B` is `AEAD_Advantage D pt ad` of `aeadChalRed` at that
  relabelled cut.
* `aeadProto`, `aeadProtoSim` — the protocol of one action that outputs a term, and the
  simulator that calls the challenge oracle.
* `aeadProto_aead` — the rule at the protocol that outputs one ciphertext under a fresh key.
* `aeadProto_lr` — the ciphertexts of two messages under a fresh key are indistinguishable,
  with bound the sum of the two AEAD advantages of the reduction.
* `aeadChalRed.timed`, `aeadChalRed.run_erase_timed`, `aeadChalRed.timeBound_timed` — the
  costed reduction, its erasure and its time: the time of the adversary plus one unit per
  query.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The real-or-random games as keyed games -/

/-! ## The equivalence -/

variable {N : NameSig} {F : FunSig N}

/-- The query interface of the AEAD equivalence: the challenge oracle of no argument and no
offset, whose answers are ciphertexts read as messages through `ctMsg`. -/
abbrev aeadIface {C : Type} (ctMsg : C → SqMsg F) : GameIface N F where
  Orc := AEADOrc
  arity _ := 0
  Ix _ := Unit
  Q := AEADOrc
  A := C
  query o _ _ := o
  read := ctMsg

/-- The symbols of the AEAD equivalence in a protocol: the key name `k[ik]`, the encryption
hash `henc`, the ciphertext name `c[ic]` of the ideal side and its reading `femb`. -/
structure AEADSpot (N : NameSig) (F : FunSig N) where
  /-- The key symbol. -/
  k : N.Sym
  /-- The index of the key name. -/
  ik : N.Idx k
  /-- The encryption `henc(⟨m, a⟩, key)`. -/
  henc : F.Hs
  /-- The symbol of the uniform ciphertext. -/
  c : N.Sym
  /-- The index of the uniform ciphertext name. -/
  ic : N.Idx c
  /-- The reading of the uniform ciphertext name as a message. -/
  femb : F.Fn

namespace AEADSpot

variable (d : AEADSpot N F)

/-- The encryption `henc(⟨m, a⟩, k[ik])` of the constant message `m` with the constant
associated data `a`. -/
def realT {V : Type} (m a : F.D) : STm N F V :=
  .hash d.henc (.pair (.cst m) (.cst a)) (.name d.k d.ik)

/-- The uniform ciphertext `femb(c[ic])`. -/
def idealT {V : Type} : STm N F V := .fn d.femb (.name d.c d.ic)

end AEADSpot

section Side

variable {W C AD : Type} [SampleableType W] [SampleableType C]
  (d : AEADSpot N F) (D : AEADDef W C AD) (pt : W) (ad : AD) (m a : F.D)
  (ek : W ≃ N.Val d.k) (ec : C ≃ N.Val d.c) (ctMsg : C → SqMsg F)
  (henc : ∀ κ, F.hash d.henc (.pair (.dat m) (.dat a)) (.name d.k (ek κ)) =
    ctMsg (D.encrypt κ pt ad))
  (hemb : ∀ w, F.fn d.femb (.name d.c (ec w)) = ctMsg w)

/-- The raw form of the AEAD interface: the challenge slot, of no argument. -/
abbrev aeadRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) AEADOrc (fun _ => 0) (fun _ => Unit)

/-- The template of the side `real`: the encryption `henc(⟨m, a⟩, k[ik])` or the uniform
ciphertext `femb(c[ic])`. -/
def aeadTmpl (real : Bool) : STm N F (Fin 0) := if real then d.realT m a else d.idealT

/-- **The slot specification of the side `real`** of the AEAD equivalence: the name `k[ik]`
(`real = true`) or `c[ic]`, the challenge slot answered at most `q` times, no cell, the
condition `true`, and the template `aeadTmpl real` returned at the name read from its draw. -/
noncomputable def aeadSpec (real : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) AEADOrc (fun _ => 0) (fun _ => Unit) where
  names := [if real then ⟨d.k, d.ik⟩ else ⟨d.c, d.ic⟩]
  names_nodup := List.nodup_singleton _
  ops := [⟨.chal, ()⟩]
  mem_ops := by rintro ⟨⟨⟩, ⟨⟩⟩; simp
  q _ := q
  cells := []
  cond _ _ := .app (SqFn.bool true) []
  writes _ _ := []
  ret _ _ := (aeadTmpl d m a real).toExp (fun _ _ => .var 0 []) (.app (SqFn.bool false) [])
    Fin.elim0
  tmpl _ _ := aeadTmpl d m a real
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM _
    have h0 := hM ⟨0, by simp⟩
    cases real
    · simp only [List.get_eq_getElem, List.getElem_cons_zero] at h0
      simp [aeadTmpl, AEADSpot.idealT, STm.toExp, GameLang.Exp.eval, GameLang.Exp.evalList,
        GameLang.Mem.env, h0, STm.eval]
      rfl
    · simp only [List.get_eq_getElem, List.getElem_cons_zero] at h0
      simp [aeadTmpl, AEADSpot.realT, STm.toExp, GameLang.Exp.eval, GameLang.Exp.evalList,
        GameLang.Mem.env, h0, STm.eval]
      rfl

/-- **The side `real`** of the AEAD equivalence: the replication of the package of
`aeadSpec real q`, each slot parameter at `q`. -/
noncomputable def aeadSide (real : Bool) (q : ℕ) : EquivSide (aeadRawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (aeadSpec d m a real q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The AEAD equivalence** at the call bound `q`: the encryption of `m` under a fresh key on
the left and a uniform ciphertext on the right, on the raw interface `aeadRawIface`. -/
noncomputable def aeadEquiv (q : ℕ) : GameEquiv N F where
  I := aeadRawIface
  L := aeadSide d m a true q
  R := aeadSide d m a false q

omit [SampleableType C] in
include ek henc in
/-- **The real side accepts as the real game**: at every adversary `B`, as the real game accepts
the cut of `B` at `q` with every query read as the challenge and every ciphertext as its
message. -/
theorem accept_aeadSide_true (q : ℕ) (B : OracleAdv aeadRawIface.Q aeadRawIface.A Bool) :
    (aeadSide d m a true q).game.accept B =
      (aeadRealGame D pt ad).accept (OracleAdv.mapQueryAnswer (fun _ => AEADOrc.chal)
        (fun c => [msgVal (ctMsg c)]) (B.cap (fun _ => q) Prod.fst [])) := by
  refine (aeadSpec d m a true q).accept_repl_nil (fun _ => q) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ => trivial) (fun _ _ _ => rfl) (aeadRealGame D pt ad)
    (fun κ _ => D.encrypt κ pt ad) (fun _ _ _ => rfl) (fun t => ek.symm t.1) ?_ (fun _ => .chal)
    ctMsg ?_ B
  · rw [tkeyDist_nameKeys]
    exact (PMF.uniformFintype_map_equiv ((Equiv.prodPUnit _).trans ek.symm)).symm
  · intro ν o ix
    have h := henc (ek.symm (ν d.k d.ik))
    simp only [Equiv.apply_symm_apply] at h
    simp [aeadTmpl, AEADSpot.realT, STm.eval, h, SlotSpec.lens, nameLens, nameKeyGet, aeadSpec]

include ec hemb in
/-- **The ideal side accepts as the ideal game**, at the same relabelling of the cut. -/
theorem accept_aeadSide_false (q : ℕ) (B : OracleAdv aeadRawIface.Q aeadRawIface.A Bool) :
    (aeadSide d m a false q).game.accept B =
      (aeadIdealGame C).accept (OracleAdv.mapQueryAnswer (fun _ => AEADOrc.chal)
        (fun c => [msgVal (ctMsg c)]) (B.cap (fun _ => q) Prod.fst [])) := by
  refine (aeadSpec d m a false q).accept_repl_nil (fun _ => q) (fun _ => 0) (fun _ => le_rfl)
    (fun _ _ => trivial) (fun _ _ _ => rfl) (aeadIdealGame C)
    (fun κ _ => κ) (fun _ _ _ => rfl) (fun t => ec.symm t.1) ?_ (fun _ => .chal)
    ctMsg ?_ B
  · rw [tkeyDist_nameKeys]
    exact (PMF.uniformFintype_map_equiv ((Equiv.prodPUnit _).trans ec.symm)).symm
  · intro ν o ix
    have h := hemb (ec.symm (ν d.c d.ic))
    simp only [Equiv.apply_symm_apply] at h
    simp [aeadTmpl, AEADSpot.idealT, STm.eval, h, SlotSpec.lens, nameLens, nameKeyGet, aeadSpec]

include ek ec henc hemb in
/-- **The advantage of the AEAD equivalence** at the adversary `B` is the single-sample
real-or-random AEAD advantage of `aeadChalRed` at the cut of `B` at `q`, with every query read
as the challenge and every ciphertext as its message. -/
@[sq_equiv]
theorem aeadEquiv_adv (q : ℕ) (B : OracleAdv aeadRawIface.Q aeadRawIface.A Bool) :
    (aeadEquiv d m a q).adv B =
      AEAD_Advantage D pt ad (aeadChalRed (OracleAdv.mapQueryAnswer (fun _ => AEADOrc.chal)
        (fun c => [msgVal (ctMsg c)]) (B.cap (fun _ => q) Prod.fst []))) := by
  change absDiff ((aeadSide d m a true q).game.accept B) ((aeadSide d m a false q).game.accept B) =
    _
  rw [accept_aeadSide_true d D pt ad m a ek ctMsg henc, accept_aeadSide_false d m a ec ctMsg hemb,
    accept_aeadRealGame, accept_aeadIdealGame]
  rfl

/-! ## The rule at a protocol with one ciphertext -/

/-- The signature of one action without indices. -/
abbrev oneAct : ActSig := ⟨Unit, fun _ => Unit⟩

/-- The protocol of one action that outputs the term `t`. -/
def aeadProto (t : STm N F Empty) : SqProto N F oneAct where
  cond _ _ := .bool true
  out _ _ := t
  dep _ _ _ _ := false

/-- The simulator of `aeadProto`: the output is the call of the challenge oracle. -/
def aeadProtoSim : SimProto (aeadIface (N := N) ctMsg) oneAct where
  cond _ _ := .bool true
  out _ _ := .call AEADOrc.chal () Fin.elim0
  dep _ _ _ _ := false

omit [SampleableType C] in
/-- The simulator of `aeadProto` asks one query. -/
theorem aeadProtoSim_budget : (aeadProtoSim (N := N) ctMsg).budget = 1 := by
  simp [SimProto.budget, SimProto.instCalls, aeadProtoSim, DTm.calls]

omit [SampleableType C] in
/-- The raw form of the simulator of `aeadProto` deduces the template of the side `real` against
the side `real` at the call bound `1`. -/
theorem aeadProtoSim_deduces (real : Bool) :
    ∃ Inv, ((aeadProtoSim (N := N) ctMsg).toRaw SqExt.none).Deduces (aeadSide d m a real 1)
      (aeadProto (if real then d.realT m a else d.idealT)) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (aeadSpec d m a real 1) (fun _ => 1) (fun _ => 0)
    (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw, aeadProtoSim_budget]
    rfl
  · intro o ix ν inp ρ
    cases real <;> rfl
  · intro a i
    exact ⟨trivial, fun j => j.elim0⟩
  · intro a i
    rfl
  · intro a i
    cases real <;> rfl
  · intro a i
    exact ⟨trivial, fun j => j.elim0⟩
  · intro ν h e _ _
    exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩

include ek ec henc hemb in
/-- **The rule at `aeadProto`.** The protocol that outputs the encryption of `m` under a fresh
key is equivalent to the protocol that outputs a uniform ciphertext, with bound the AEAD
advantage of the reduction of the environment against `aeadProtoSim`. -/
theorem aeadProto_aead :
    Indist (aeadProto (d.realT m a)).sys (aeadProto d.idealT).sys fun _ Z =>
      AEAD_Advantage D pt ad (aeadChalRed ((aeadProtoSim ctMsg).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := aeadProtoSim_deduces d m a ctMsg true
  obtain ⟨_, hR⟩ := aeadProtoSim_deduces d m a ctMsg false
  refine crypto_rule_toRaw SqExt.none (aeadSide d m a true 1) (aeadSide d m a false 1) _ _
    (aeadProtoSim ctMsg) hL hR (fun B => AEAD_Advantage D pt ad (aeadChalRed B)) fun B hB => ?_
  have h := aeadEquiv_adv d D pt ad m a ek ec ctMsg henc hemb 1 B
  rw [OracleAdv.cap_eq_of_isQueryBound [] hB (fun _ => (aeadProtoSim_budget ctMsg).le)] at h
  have hf : (aeadIface (N := N) ctMsg).rawDec SqExt.none = fun _ => AEADOrc.chal :=
    funext fun x => by rcases x with ⟨⟨⟨⟩, _⟩, _⟩; rfl
  rw [GameIface.subst_rawImpl, hf]
  exact h

end Side

/-- **Left-or-right from real-or-random.** Under a fresh key, the encryption of the message `m₀`
(plaintext `pt₀`) and the encryption of the message `m₁` (plaintext `pt₁`), with the same
associated data, are indistinguishable, with bound the sum of the AEAD advantages of the
reduction at the two plaintexts. -/
theorem aeadProto_lr {W C AD : Type} [SampleableType W] [SampleableType C]
    (d : AEADSpot N F) (D : AEADDef W C AD) (pt₀ pt₁ : W) (ad : AD) (m₀ m₁ a : F.D)
    (ek : W ≃ N.Val d.k) (ec : C ≃ N.Val d.c) (ctMsg : C → SqMsg F)
    (henc₀ : ∀ κ, F.hash d.henc (.pair (.dat m₀) (.dat a)) (.name d.k (ek κ)) =
      ctMsg (D.encrypt κ pt₀ ad))
    (henc₁ : ∀ κ, F.hash d.henc (.pair (.dat m₁) (.dat a)) (.name d.k (ek κ)) =
      ctMsg (D.encrypt κ pt₁ ad))
    (hemb : ∀ w, F.fn d.femb (.name d.c (ec w)) = ctMsg w) :
    Indist (aeadProto (d.realT m₀ a)).sys (aeadProto (d.realT m₁ a)).sys fun _ Z =>
      AEAD_Advantage D pt₀ ad (aeadChalRed ((aeadProtoSim ctMsg).oprot.reduction Z)) +
        AEAD_Advantage D pt₁ ad (aeadChalRed ((aeadProtoSim ctMsg).oprot.reduction Z)) :=
  (aeadProto_aead d D pt₀ ad m₀ a ek ec ctMsg henc₀ hemb).trans
    (UCCoupling.realizes_symm (aeadProto_aead d D pt₁ ad m₁ a ek ec ctMsg henc₁ hemb))

/-! ## Running time of the reduction -/

section Timed

open CatCrypt.Crypto.OracleAdv.Timed

variable {C : Type}

/-- The step of the costed reduction answering a challenge query: one unit, and the
ciphertext `ct`. -/
def aeadChalAnsTimed (ct : C) (s : Unit) (_ : AEADOrc) :
    ℕ × OracleAdv.Timed Empty Empty (C × Unit) :=
  (1, .ret (ct, s))

/-- **The costed reduction of the AEAD equivalence** on the ciphertext `ct`: the costed
adversary `Bt` with every challenge query answered by `aeadChalAnsTimed ct`. -/
noncomputable def aeadChalRed.timed (Bt : OracleAdv.Timed AEADOrc C Bool) (ct : C) :
    ℕ × OracleAdv.Timed Empty Empty (Bool × Unit) :=
  simulate (aeadChalAnsTimed ct) Bt ()

/-- Answering every challenge query by `ct` and running against any oracle gives the output of
the run against `aeadChalOracle ct`. -/
theorem run_simulate_aeadChalAns (ct : C) {U : Type} (O' : U → Empty → PMF (Empty × U))
    (B : OracleAdv AEADOrc C Bool) (s : Unit) (u : U) :
    (OracleAdv.run O' (OracleAdv.simulate (fun s o => (aeadChalAnsTimed ct s o).2.erase) B s)
        u).map (fun p => p.1.1) = (OracleAdv.run (aeadChalOracle ct) B ()).map Prod.fst := by
  induction B generalizing s u with
  | ret a => simp [OracleAdv.simulate, PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.run_rand, PMF.map_bind, ih]
  | query o k ih =>
    simp only [OracleAdv.simulate, OracleAdv.run_query, aeadChalOracle, PMF.pure_bind]
    exact ih _ s u

/-- **Erasure of the costed reduction.** Run against any oracle and lifted to a computation,
the erasure of `aeadChalRed.timed Bt ct` is `aeadChalRed` of the erased adversary at `ct`. -/
theorem aeadChalRed.run_erase_timed (Bt : OracleAdv.Timed AEADOrc C Bool) (ct : C) {U : Type}
    (O' : U → Empty → PMF (Empty × U)) (u : U) :
    liftPMF ((OracleAdv.run O' (aeadChalRed.timed Bt ct).2.erase u).map fun p => p.1.1) =
      aeadChalRed Bt.erase ct := by
  rw [aeadChalRed.timed, erase_simulate, run_simulate_aeadChalAns]
  rfl

/-- **Time of the reduction.** If the costed adversary `Bt` takes time `T` and asks at most `q`
queries, the costed reduction takes time `T + q`: one unit per query. -/
theorem aeadChalRed.timeBound_timed (Bt : OracleAdv.Timed AEADOrc C Bool) {T q : ℕ}
    (hT : Bt.TimeBound T) (hq : Bt.erase.IsQueryBound q) (ct : C) :
    StepTimeBound (aeadChalRed.timed Bt ct) (T + q * 1) :=
  timeBound_simulate (aeadChalAnsTimed ct) (fun _ _ => ⟨le_rfl, trivial⟩) hT hq ()

end Timed

end CatCrypt.Crypto.SquirrelLogic

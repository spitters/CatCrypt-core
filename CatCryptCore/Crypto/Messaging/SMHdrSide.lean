/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMHdr
public import CatCryptCore.Crypto.Messaging.TripleRatchetDeployedPrim
public import CatCryptCore.Crypto.Messaging.SaltedAEAD
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# The ACD construction with message headers and a deterministic sidecar

`acdHdrSideSM C R G D hdrAD P` is the ACD construction with message headers `acdHdrSM` whose
party state carries the state of a deterministic sidecar key schedule `P : SidecarDef PSt PHdr S`
beside the header data. A send from sidecar state `y` encrypts with associated data
`hdrAD ad (hdr, P.hdr y, (P.next y).2)`, so that the sidecar header and the salt of the send
reach the AEAD's associated data in its own type `AD`, and moves the sidecar to `(P.next y).1`;
an opening and a receive keep the sidecar state; a corruption reveals it. The libsignal triple
ratchet, whose post-quantum ratchet (SPQR) is the sidecar and whose message key is salted with
the SPQR key, is the motivating instance.

## The reduction to `sm_corrupt_game`

The header data and the sidecar state of a party are functions of the public transcript, as in
`CatCryptCore.Crypto.Messaging.SMHdr`: the sidecar of a party takes one step for each answered
send. The wrapper adversary `A.toHdrSide hdrAD P` keeps the header data and the sidecar states
of both parties, asks each send and challenge of `A` with the associated data of its party, and
completes each corruption answer. The step lemma reduces to `acdHdr_step` at the header layout
`sideHdrAD hdrAD P y` of the sidecar state `y` of the query's party. The bound holds for every
sidecar `P`, including one known to the adversary.

## Main definitions

* `SMHdrSideSt`, `sideHdrAD`, `acdHdrSideSM` — the party state, the header layout at a sidecar
  state, and the construction
* `smHdrSideImpl`, `SMSchemeAdv.toHdrSide` — the wrapper adversary

## Main results

* `smCorruptGame_acdHdrSide`, `acdHdrSideSM_corruptAdvantage_eq` — the corruption game over
  `acdHdrSideSM` is `sm_corrupt_game` at the wrapper adversary
* `acdHdrSideSM_corruptAdvantage_le_prim` — the bound from CKA, PRF-PRNG, PRG and AEAD security,
  every term an advantage of an explicit reduction of `A.toHdrSide hdrAD P`
* `acdHdrSideSM_corruptAdvantage_le_salt` — the bound at the AEAD `saltedAEAD D₀ F`, with the
  AEAD term split into the left dual-PRF term of `F` and one AEAD term of `D₀` per salt
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The party state -/

/-- The party state of the ACD construction with headers and a sidecar: the state of the ACD
construction with headers and the sidecar state. -/
structure SMHdrSideSt (Sc RK Sa Msg PSt : Type) where
  /-- The state of the ACD construction with headers. -/
  base : SMHdrSt Sc RK Sa Msg
  /-- The sidecar state. -/
  side : PSt

/-- The game state over the construction with a sidecar from a game state over the construction
with headers and the sidecar states `sd` of the parties. -/
def SMHdrSideSt.join {Sc RK Sa Msg PSt : Type} (sd : CKAParty → PSt)
    (σ : SMSchemeSt (SMHdrSt Sc RK Sa Msg) Msg) : SMSchemeSt (SMHdrSideSt Sc RK Sa Msg PSt) Msg :=
  ⟨⟨fun p => ⟨σ.ck.st p, sd p⟩, σ.ck.t, σ.ck.msg⟩, σ.done⟩

/-- The initial sidecar states: the first sender `A` and the first receiver `B`. -/
def sideInit {PSt PHdr S : Type} (P : SidecarDef PSt PHdr S) : CKAParty → PSt
  | .A => P.init.1
  | .B => P.init.2

/-- The sidecar state after a query of its party with answer `a`: a ciphertext advances the
sidecar, every other answer keeps it. -/
def sideStep {PSt PHdr S Pub Ct L : Type} (P : SidecarDef PSt PHdr S) (y : PSt) :
    SMSchemeAns Pub Ct L → PSt
  | .ct _ => (P.next y).1
  | .none => y
  | .msg _ => y
  | .state _ => y

/-! ## The construction -/

/-- The header layout at the sidecar state `y`: the associated data of a message with associated
data `ad` and header `h` are `hdrAD ad (h, P.hdr y, (P.next y).2)`. -/
def sideHdrAD {Msg W AD PSt PHdr S : Type} (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (y : PSt) : W → (Msg × ℕ) × ℕ → AD :=
  fun ad h => hdrAD ad (h, P.hdr y, (P.next y).2)

section Construction

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] {Kt : Type}
  [SampleableType Kt]

/-- **The ACD construction with message headers and a sidecar.** Both parties start with the
state of `acdHdrSM` and the initial sidecar states of `P`. At the sidecar state `y`, opening an
epoch and receiving are those of `acdHdrSM` and keep `y`; sending is the sending of `acdHdrSM`
at the header layout `sideHdrAD hdrAD P y` and moves the sidecar to `(P.next y).1`; a corruption
reveals the state with the sidecar state. -/
noncomputable def acdHdrSideSM (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S) :
    SMScheme (SMHdrSideSt Sc RK Sa Msg PSt) Msg Rand W Ct (SMHdrSideSt Sc RK Sa Msg PSt) where
  init := SPComp.bind C.init fun i => SPComp.bind (SPComp.sample RK) fun rk =>
    SPComp.pure (i.1, ⟨⟨⟨i.2.1, rk, none, none⟩, ⟨i.1, 0, 0⟩⟩, P.init.1⟩,
      ⟨⟨⟨i.2.2, rk, none, none⟩, ⟨i.1, 0, 0⟩⟩, P.init.2⟩)
  ratchet x r :=
    (⟨((acdHdrSM C R G D (sideHdrAD hdrAD P x.side)).ratchet x.base r).1, x.side⟩,
      ((acdHdrSM C R G D (sideHdrAD hdrAD P x.side)).ratchet x.base r).2)
  recv x T := ⟨(acdHdrSM C R G D (sideHdrAD hdrAD P x.side)).recv x.base T, x.side⟩
  send x m := ((acdHdrSM C R G D (sideHdrAD hdrAD P x.side)).send x.base m).map fun y =>
    (⟨y.1, (P.next x.side).1⟩, y.2)
  expose := id
  idealCt := PMF.uniformFintype Ct

end Construction

/-! ## The wrapper adversary -/

section Wrapper

variable {Sc Msg RK Sa W Ct AD PSt PHdr S : Type}

/-- The step of the wrapper adversary from the header data `x.1` and the sidecar states `x.2` of
the parties: the query `d` is asked with the associated data of the header and the sidecar state
of its party, a corruption answer is completed with the header data and the sidecar state of the
party, and both take the step of the answer. -/
def smHdrSideImpl (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (x : (CKAParty → SMHdrData Msg) × (CKAParty → PSt)) (d : SMQuery W) :
    OracleAdv (SMQuery W AD) (SMAns Sc Msg RK Sa Ct)
      (SMSchemeAns Msg Ct (SMHdrSideSt Sc RK Sa Msg PSt) ×
        ((CKAParty → SMHdrData Msg) × (CKAParty → PSt))) :=
  .query (d.mapAD fun ad => hdrAD ad ((x.1 d.party).hdr, P.hdr (x.2 d.party),
      (P.next (x.2 d.party)).2)) fun a =>
    .ret (a.toScheme.map id id fun b => ⟨⟨b, x.1 d.party⟩, x.2 d.party⟩,
      (Function.update x.1 d.party ((x.1 d.party).step a.toScheme),
        Function.update x.2 d.party (sideStep P (x.2 d.party) a.toScheme)))

/-- **The wrapper adversary.** An adversary of the game over `acdHdrSideSM C R G D hdrAD P` as
an adversary of `sm_corrupt_game` with associated data in `AD`: it starts with the header data
of the public value `T` of the initialisation and the initial sidecar states, and answers each
query of `A` by `smHdrSideImpl hdrAD P`. -/
def SMSchemeAdv.toHdrSide (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)) :
    SMCorruptAdv Sc Msg RK Sa W Ct AD where
  tStar := A.tStar
  play t T := (OracleAdv.simulate (smHdrSideImpl hdrAD P) (A.play t T)
    (fun _ => ⟨T, 0, 0⟩, sideInit P)).bind fun x => .ret x.1

time_cert_try derive_reduction smHdrSideImpl

time_cert_try derive_reduction SMSchemeAdv.toHdrSide

/-- The wrapper adversary keeps the query bound of `A`. -/
theorem SMSchemeAdv.toHdrSide_play_isQueryBound (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) {A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)}
    {q : ℕ} (hA : ∀ t T, (A.play t T).IsQueryBound q) (t : ℕ) (T : Msg) :
    ((A.toHdrSide hdrAD P).play t T).IsQueryBound q := by
  have himpl : ∀ x d, (smHdrSideImpl (Sc := Sc) (RK := RK) (Sa := Sa) (Ct := Ct) hdrAD P x
      d).IsQueryBound 1 := by
    intro x d
    exact fun _ => trivial
  simp only [SMSchemeAdv.toHdrSide]
  simpa using OracleAdv.isQueryBound_bind (n := 0) (f := fun x => OracleAdv.ret x.1)
    (OracleAdv.isQueryBound_simulate _ (fun _ => 1) himpl (hA t T).isQueryBoundBy_one _)
    (fun _ => trivial)

end Wrapper

/-! ## The game over the construction is `sm_corrupt_game` at the wrapper -/

section Join

variable {Sc RK Sa Msg PSt : Type} (sd : CKAParty → PSt) (σ : SMSchemeSt (SMHdrSt Sc RK Sa Msg) Msg)

/-- The sidecar join has the counters of `σ` (an unfolding lemma of `SMHdrSideSt.join`). -/
theorem SMHdrSideSt.join_ck_t : (SMHdrSideSt.join sd σ).ck.t = σ.ck.t := rfl

/-- The sidecar join has the party states of `σ` with the sidecar states of `sd` (an unfolding
lemma of `SMHdrSideSt.join`). -/
theorem SMHdrSideSt.join_ck_st (p : CKAParty) :
    (SMHdrSideSt.join sd σ).ck.st p = ⟨σ.ck.st p, sd p⟩ := rfl

/-- The sidecar join has the challenge flag of `σ` (an unfolding lemma of
`SMHdrSideSt.join`). -/
theorem SMHdrSideSt.join_done : (SMHdrSideSt.join sd σ).done = σ.done := rfl

/-- An opening commutes with the sidecar join. -/
theorem SMHdrSideSt.join_sent (p : CKAParty) (x : SMHdrSt Sc RK Sa Msg) (y : PSt) (T : Msg)
    (d : Bool) :
    SMHdrSideSt.join (Function.update sd p y) ⟨σ.ck.sent p x T, d⟩ =
      ⟨(SMHdrSideSt.join sd σ).ck.sent p ⟨x, y⟩ T, d⟩ := by
  simp only [SMHdrSideSt.join, CKAGameSt.sent, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq, and_true]
  funext q
  by_cases hq : q = p
  · subst hq; simp
  · simp [Function.update_of_ne hq]

/-- A receive commutes with the sidecar join. -/
theorem SMHdrSideSt.join_recvd (p : CKAParty) (x : SMHdrSt Sc RK Sa Msg) (d : Bool) :
    SMHdrSideSt.join sd ⟨σ.ck.recvd p x, d⟩ =
      ⟨(SMHdrSideSt.join sd σ).ck.recvd p ⟨x, sd p⟩, d⟩ := by
  simp only [SMHdrSideSt.join, CKAGameSt.recvd, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq,
    and_true]
  funext q
  by_cases hq : q = p
  · subst hq; simp
  · simp [Function.update_of_ne hq]

/-- A send commutes with the sidecar join. -/
theorem SMHdrSideSt.join_upd (p : CKAParty) (x : SMHdrSt Sc RK Sa Msg) (y : PSt) (d : Bool) :
    SMHdrSideSt.join (Function.update sd p y) (σ.upd p x d) =
      (SMHdrSideSt.join sd σ).upd p ⟨x, y⟩ d := by
  simp only [SMHdrSideSt.join, SMSchemeSt.upd, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq, and_true]
  funext q
  by_cases hq : q = p
  · subst hq; simp
  · simp [Function.update_of_ne hq]

end Join

section Game

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] {Kt : Type}
  [SampleableType Kt]

omit [SampleableType Kt] in
/-- **The oracle over the construction with a sidecar at a joined state** is the oracle over
`acdHdrSM` at the header layout of the sidecar state of the query's party, with the corruption
answer completed by the sidecar state and the sidecar of the party stepped by the answer. -/
theorem smSchemeOracle_acdHdrSideSM_join (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (sd : CKAParty → PSt)
    (σ : SMSchemeSt (SMHdrSt Sc RK Sa Msg) Msg) (d : SMQuery W) :
    smSchemeOracle (acdHdrSideSM C R G D hdrAD P) ΔFS ΔPCS t ideal (SMHdrSideSt.join sd σ) d =
      (smSchemeOracle (acdHdrSM C R G D (sideHdrAD hdrAD P (sd d.party))) ΔFS ΔPCS t ideal σ
          d).map
        fun y => (y.1.map id id fun b => ⟨b, sd d.party⟩,
          SMHdrSideSt.join (Function.update sd d.party (sideStep P (sd d.party) y.1)) y.2) := by
  cases d with
  | ratchet p =>
    simp only [smSchemeOracle, SMQuery.party, CKAGameSt.canSend, SMHdrSideSt.join_ck_t,
      SMHdrSideSt.join_ck_st, SMHdrSideSt.join_done]
    split_ifs with hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · simp only [PMF.map_bind, PMF.pure_map, SMSchemeAns.map, sideStep,
        SMHdrSideSt.join_sent, acdHdrSideSM]
      rfl
    · simp only [PMF.pure_map, SMSchemeAns.map, sideStep, Function.update_eq_self]
  | recv p =>
    simp only [smSchemeOracle, SMQuery.party, CKAGameSt.canRecv, SMHdrSideSt.join_ck_t,
      SMHdrSideSt.join_ck_st, SMHdrSideSt.join_done]
    split_ifs with hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · simp only [PMF.pure_map, SMSchemeAns.map, sideStep, Function.update_eq_self,
        SMHdrSideSt.join_recvd, acdHdrSideSM]
      rfl
    · simp only [PMF.pure_map, SMSchemeAns.map, sideStep, Function.update_eq_self]
  | send p m =>
    simp only [smSchemeOracle, SMQuery.party, SMHdrSideSt.join_ck_t, SMHdrSideSt.join_ck_st,
      SMHdrSideSt.join_done, acdHdrSideSM]
    split_ifs with hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · cases (acdHdrSM C R G D (sideHdrAD hdrAD P (sd p))).send (σ.ck.st p) m with
      | none =>
        simp only [Option.map_none, PMF.pure_map, SMSchemeAns.map, sideStep,
          Function.update_eq_self]
      | some y =>
        simp only [Option.map_some, PMF.pure_map, SMSchemeAns.map, sideStep,
          SMHdrSideSt.join_upd, id_eq]
    · simp only [PMF.pure_map, SMSchemeAns.map, sideStep, Function.update_eq_self]
  | chall p m =>
    simp only [smSchemeOracle, SMQuery.party, SMHdrSideSt.join_ck_t, SMHdrSideSt.join_ck_st,
      SMHdrSideSt.join_done, acdHdrSideSM]
    split_ifs with hc <;> simp only [hc, Bool.false_eq_true, ↓reduceIte]
    · cases (acdHdrSM C R G D (sideHdrAD hdrAD P (sd p))).send (σ.ck.st p) m with
      | none =>
        simp only [Option.map_none, PMF.pure_map, SMSchemeAns.map, sideStep,
          Function.update_eq_self]
      | some y =>
        simp only [Option.map_some, PMF.map_bind, PMF.pure_map, SMSchemeAns.map, sideStep,
          SMHdrSideSt.join_upd]
        rfl
    · simp only [PMF.pure_map, SMSchemeAns.map, sideStep, Function.update_eq_self]
  | corrupt p =>
    have he : ckaAllowCorr ΔFS ΔPCS t (SMHdrSideSt.join sd σ).ck p =
        ckaAllowCorr ΔFS ΔPCS t σ.ck p := rfl
    simp only [smSchemeOracle, SMQuery.party, he, SMHdrSideSt.join_ck_st, PMF.pure_map]
    by_cases hc : ckaAllowCorr ΔFS ΔPCS t σ.ck p = true
    · simp only [hc, ↓reduceIte, SMSchemeAns.map, sideStep, Function.update_eq_self,
        acdHdrSideSM, acdHdrSM, id]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, SMSchemeAns.map, sideStep,
        Function.update_eq_self]

omit [Fintype RK] [Nonempty RK] [SampleableType Kt] in
/-- The composite oracle of the wrapper against the oracle of `sm_corrupt_game` asks the query
with the associated data of the header and sidecar state of its party. -/
theorem simOracle_smHdrSideImpl (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) (tr : CKAParty → SMHdrData Msg) (sd : CKAParty → PSt)
    (s : SMSt Sc Msg RK Sa) (d : SMQuery W) :
    OracleAdv.simOracle (smHdrSideImpl hdrAD P)
        (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R)) ((tr, sd), s) d =
      (OracleAdv.simOracle (smHdrImpl (sideHdrAD hdrAD P (sd d.party)))
          (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R)) (tr, s) d).map fun x =>
        (x.1.map id id fun b => ⟨b, sd d.party⟩,
          (x.2.1, Function.update sd d.party (sideStep P (sd d.party) x.1)), x.2.2) := by
  simp only [OracleAdv.simOracle, smHdrSideImpl, smHdrImpl, OracleAdv.run_query,
    OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  congr 1
  funext a
  generalize a.1.toScheme = b
  cases b <;> rfl

omit [SampleableType Kt] in
/-- **The step of the reduction.** Under `ACDInv`, each call of the composite oracle of the
wrapper, with the state joined, is the call of the oracle over `acdHdrSideSM`. -/
theorem acdHdrSide_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t : ℕ) (ideal : Bool)
    (x : ((CKAParty → SMHdrData Msg) × (CKAParty → PSt)) × SMSt Sc Msg RK Sa)
    (hs : ACDInv C R J x.2) (d : SMQuery W) :
    (OracleAdv.simOracle (smHdrSideImpl hdrAD P)
        (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R)) x d).map
        (fun y => (id y.1, SMHdrSideSt.join y.2.1.2 (SMHdrSt.join y.2.1.1 y.2.2.toScheme))) =
      smSchemeOracle (acdHdrSideSM C R G D hdrAD P) ΔFS ΔPCS t ideal
        (SMHdrSideSt.join x.1.2 (SMHdrSt.join x.1.1 x.2.toScheme)) d := by
  obtain ⟨⟨tr, sd⟩, s⟩ := x
  rw [simOracle_smHdrSideImpl, smSchemeOracle_acdHdrSideSM_join,
    ← acdHdr_step C R G D (sideHdrAD hdrAD P (sd d.party)) J ΔFS ΔPCS t ideal (tr, s) hs d,
    PMF.map_comp, PMF.map_comp]
  rfl

omit [Fintype RK] [Nonempty RK] in
/-- The initial state of the wrapper joined with the initial state of `sm_corrupt_game` is the
initial state of the game over `acdHdrSideSM`. -/
theorem smHdrSide_join_init (P : SidecarDef PSt PHdr S) (i : Msg × Sc × Sc) (rk : RK) :
    SMHdrSideSt.join (sideInit P)
        (SMHdrSt.join (fun _ => ⟨i.1, 0, 0⟩) (smInit (Sa := Sa) i rk).toScheme) =
      SMSchemeSt.init (i.1, ⟨⟨⟨i.2.1, rk, none, none⟩, ⟨i.1, 0, 0⟩⟩, P.init.1⟩,
        ⟨⟨⟨i.2.2, rk, none, none⟩, ⟨i.1, 0, 0⟩⟩, P.init.2⟩) := by
  rw [smHdr_join_init]
  simp only [SMHdrSideSt.join, SMSchemeSt.init, CKAGameSt.init, SMSchemeSt.mk.injEq,
    CKAGameSt.mk.injEq, and_true]
  funext q
  cases q <;> rfl

omit [SampleableType Kt] in
/-- **The corruption game over `acdHdrSideSM` is `sm_corrupt_game` at the wrapper.** For a CKA
`C` correct along `J`, with an initialisation that is the lift of `initP` and initial states
related by `J`, the corruption game over the ACD construction with headers and the sidecar `P`
against `A` is the game `sm_corrupt_game C R G D` against `A.toHdrSide hdrAD P`. -/
theorem smCorruptGame_acdHdrSide (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (ΔFS ΔPCS : ℕ) (ideal : Bool) (A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)) :
    smCorruptGame (acdHdrSideSM C R G D hdrAD P) ΔFS ΔPCS ideal A =
      sm_corrupt_game C R G D ΔFS ΔPCS ideal (A.toHdrSide hdrAD P) := by
  rw [sm_corrupt_game, sm_corrupt_gameOf_eq_liftPMF C initP hinit]
  simp only [smCorruptGame, acdHdrSideSM, hinit, sample_eq_liftPMF, SPComp.bind_assoc,
    SPComp.pure_bind, liftPMF_bind_liftPMF]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  refine PMF.bind_congr_support _ _ _ fun i hi => congrArg _ (funext fun rk => ?_)
  simp only [SMSchemeAdv.toHdrSide]
  rw [OracleAdv.run_simulate_fst, ← smHdrSide_join_init (Sa := Sa) P i rk]
  have h := OracleAdv.run_map_fst_mapQueryAnswer_of_map_state_inv
    (OracleAdv.simOracle (smHdrSideImpl hdrAD P)
      (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R)))
    (smSchemeOracle (acdHdrSideSM C R G D hdrAD P) ΔFS ΔPCS t ideal) id
    (fun x => SMHdrSideSt.join x.1.2 (SMHdrSt.join x.1.1 x.2.toScheme))
    (fun x => ACDInv C R J x.2)
    (fun x d hx y hy => by
      obtain ⟨⟨tr, sd⟩, s⟩ := x
      rw [simOracle_smHdrSideImpl, PMF.support_map, simOracle_smHdrImpl, PMF.support_map] at hy
      obtain ⟨z, ⟨w, hw, rfl⟩, rfl⟩ := hy
      exact acdInv_step C R G D hJ ΔFS ΔPCS t ideal s hx _ w hw)
    (fun x d hx => acdHdrSide_step C R G D hdrAD P J ΔFS ΔPCS t ideal x hx d) (A.play t i.1)
    ((fun _ => ⟨i.1, 0, 0⟩, sideInit P), smInit i rk) (acdInv_smInit C R i (hJi i hi) rk)
  rw [OracleAdv.mapQueryAnswer_id_id] at h
  exact h

omit [SampleableType Kt] in
/-- **The advantage of an adversary against `acdHdrSideSM`** is the advantage of the wrapper
adversary `A.toHdrSide hdrAD P` in `sm_corrupt_game` with associated data in `AD`. -/
theorem acdHdrSideSM_corruptAdvantage_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc))
    (hinit : C.init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (ΔFS ΔPCS : ℕ)
    (A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)) :
    (acdHdrSideSM C R G D hdrAD P).corruptAdvantage ΔFS ΔPCS A =
      SM_Corrupt_Advantage C R G D ΔFS ΔPCS (A.toHdrSide hdrAD P) := by
  simp only [SMScheme.corruptAdvantage, SM_Corrupt_Advantage,
    smCorruptGame_acdHdrSide C hJ initP hinit hJi]

end Game

section Prim

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Fintype Key] [Nonempty Key]
  [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] [DecidableEq AD] {Kt : Type}
  [SampleableType Kt]

/-- **The ACD construction with headers and a sidecar from CKA, PRF-PRNG, PRG and AEAD
security.** For a CKA correct along `J` with a sound explicit-randomness sending algorithm,
`2 ≤ ΔFS`, `1 ≤ ΔPCS`, every sidecar `P` and an adversary `A` whose interactions ask at most
`q` queries, the advantage against `acdHdrSideSM C R G D hdrAD P` is at most the CKA and
PRF-PRNG advantages of `smcCKARed` and `smcRootRed`, the PRG advantages of `fsCorrPRGRed G D b i`
for `i < q` and both bits `b`, and the AEAD advantage of `fsCorrAEADRed G D`, all at the wrapper
adversary `A.toHdrSide hdrAD P`. -/
theorem acdHdrSideSM_corruptAdvantage_le_prim (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdHdrSideSM C R G D hdrAD P).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b (A.toHdrSide hdrAD P)) +
        ∑ b : Bool, PRFPRNG_Advantage R
          (smcRootRed C R G D ΔFS ΔPCS b initP (A.toHdrSide hdrAD P)) +
        (∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) +
          ∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) +
          AEAD_CCA_Advantage D
            (fsCorrAEADRed G D (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdrSide hdrAD P)))) := by
  rw [acdHdrSideSM_corruptAdvantage_eq C hJ initP hinit hJi]
  exact sm_corrupt_advantage_le_prim C hS initP hinit R G D hFS hPCS _ q
    (SMSchemeAdv.toHdrSide_play_isQueryBound hdrAD P hA)

/-- **The ACD construction with headers and a sidecar under a salted key.** Under the
hypotheses of `acdHdrSideSM_corruptAdvantage_le_prim`, for the AEAD `saltedAEAD D₀ F` with
associated data `S × AD₀` and key type `Kt`, the AEAD term of the bound is at most the left
dual-PRF advantage of `F` against `saltedPRFRed` and the sum over `j < q` of the AEAD
advantages of `D₀` against `saltedAEADRed j`, both at the AEAD reduction
`fsCorrAEADRed G (saltedAEAD D₀ F)` of `smcFSRed` at the wrapper adversary. -/
theorem acdHdrSideSM_corruptAdvantage_le_salt {AD₀ : Type} [DecidableEq S] [DecidableEq AD₀]
    (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D₀ : AEADDef W Ct AD₀ Kt) (F : Kt → S → Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → S × AD₀) (P : SidecarDef PSt PHdr S)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdHdrSideSM C R G (saltedAEAD D₀ F) hdrAD P).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS
          (smcCKARed R G (saltedAEAD D₀ F) b (A.toHdrSide hdrAD P)) +
        ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G (saltedAEAD D₀ F)
          ΔFS ΔPCS b initP (A.toHdrSide hdrAD P)) +
        (∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G (saltedAEAD D₀ F) false i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) +
          ∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G (saltedAEAD D₀ F) true i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) +
          (DualPRF_Left_Advantage F (saltedPRFRed D₀
              (fsCorrAEADRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P)))) +
            ∑ j ∈ Finset.range q, AEAD_CCA_Advantage D₀ (saltedAEADRed D₀
              (fsCorrAEADRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) j))) := by
  have hB := smcFSRed_isQueryBoundBy C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP _ q
    (SMSchemeAdv.toHdrSide_play_isQueryBound hdrAD P hA)
  have hX := fsCorrAEADRed_isQueryBound G (saltedAEAD D₀ F) _ q hB
  have hI := OracleAdv.indexBound_of_isQueryBound querySalt hX ∅
  rw [Finset.card_empty, zero_add] at hI
  refine (acdHdrSideSM_corruptAdvantage_le_prim C hS hJ initP hinit hJi R G _ hdrAD P hFS hPCS
    A q hA).trans ?_
  gcongr
  exact saltedAEAD_advantage_le D₀ F _ q hI

end Prim

end CatCrypt.Crypto.Messaging

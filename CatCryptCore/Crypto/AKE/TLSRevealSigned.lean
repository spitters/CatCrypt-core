/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSReveal

/-!
# The TLS 1.3 handshake with an early state reveal, up to forgery of CertificateVerify

The real game with a reveal `realGameRK lazyKDF A` and the filtered game with a reveal
`filtGameRK lazyKDF A` of `TLSReveal` differ, as the games of `TLSSquareSigned` do, at one
transition: a client accepts a CertificateVerify signature that verifies under the key of its
uncorrupted peer `q` on a transcript that `q` did not sign (`BadAtR`). A reveal reads no key
pair, so it is no such transition, and the forger `tlsForgeRedR A p B` of the server `p` answers
it from its own state.

**Transfer.** On an event of `TOEv` the step of a game with a reveal is the step of the game of
`TLSSquare` followed by the deterministic record of the received share (`gameRK_oracle_embE`),
and a reveal is a deterministic step that reads no key pair. Every one-step lemma of
`TLSSquareSigned` transfers through this factorization; the two inductions (`flag_le_forgeR`,
the trigger argument of `flag_lazyR`) are restated.

## Main definitions

* `embE`, `projE`, `embO`, `projO`, `liftX`: the events and outputs of `TLSSquare` inside the
  interface with a reveal.
* `BadAtR`, `RealBadR`, `SrvInR`, `SrvNamesInR`: the forbidden transitions and the naming
  condition.
* `forgeStepR`, `forgeryAtR`, `forgeLoopR`, `tlsForgeRedR`: the forger.
* `tlsSigBoundR`: the bound of the signatures.

## Main results

* `real_eq_filtR`: the two games agree off the forbidden acceptances.
* `flag_le_eufcmaR`: a forbidden acceptance at `p` is a forgery against the key of `p`.
* `advantage_realR_filtR_le`: the advantage between the real and the filtered game with a reveal
  is at most `tlsSigBoundR`.
* `tlsRev_realizesSim_oracleGame`: the real protocol with a reveal realizes
  `F_AKERImpK … srvImp true` behind `tlsRevSim`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSRevealSigned

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF)
open CatCrypt.Crypto.AKE.TLSSquare CatCrypt.Crypto.AKE.TLSSquareSigned
open CatCrypt.Crypto.AKE.TLSReveal
open CatCrypt.Crypto.AKE.X3DHSquareSigned (stopRed run_flagWhen_le_of_inv_on run_flagWhen_false
  run_flagWhen_union_le run_map_obs_eq_bind_run_set_of_trigger)
open CatCrypt.Crypto.AKE.X3DHSquareGDH (toOuterMeasure_le_one)
open scoped ENNReal

/-! ## The interface of `TLSSquare` inside the interface with a reveal -/

section Emb

variable {S W Tr VK SK Sig Sec T : Type}

/-- An event of `TLSSquare` as an event with a reveal. -/
def embE : TOEv W Tr Sig Sec → TROEv W Tr Sig Sec
  | .inl h => .inl h
  | .inr e => .inr (.inl e)

/-- An event with a reveal read as an event of `TLSSquare`: a reveal reads as `idle`. -/
def projE : TROEv W Tr Sig Sec → TOEv W Tr Sig Sec
  | .inl h => .inl h
  | .inr (.inl e) => .inr e
  | .inr (.inr _) => .inr .idle

/-- An output of `TLSSquare` as an output with a reveal. -/
def embO : TOOut W VK SK Sig Sec → TROOut S W VK SK Sig Sec := Sum.map id Sum.inl

/-- An output with a reveal read as an output of `TLSSquare`: a reveal answer reads as `ack`. -/
def projO : TROOut S W VK SK Sig Sec → TOOut W VK SK Sig Sec
  | .inl h => .inl h
  | .inr (.inl o) => .inr o
  | .inr (.inr _) => .inr .ack

@[simp] theorem projE_embE (e : TOEv W Tr Sig Sec) : projE (embE e) = e := by
  rcases e with h | e <;> rfl

@[simp] theorem projO_embO (o : TOOut W VK SK Sig Sec) : projO (embO (S := S) o) = o := by
  rcases o with h | o <;> rfl

/-- Every event with a reveal is an event of `TLSSquare` or a reveal. -/
theorem embE_or_reveal (e : TROEv W Tr Sig Sec) :
    (∃ e', e = embE e') ∨ ∃ sid pid, e = .inr (.inr (.reveal sid pid)) := by
  rcases e with h | e | ⟨sid, pid⟩
  · exact Or.inl ⟨.inl h, rfl⟩
  · exact Or.inl ⟨.inr e, rfl⟩
  · exact Or.inr ⟨sid, pid, rfl⟩

/-- The record of the received share after the event `e` of `TLSSquare`. -/
def updE (s s' : TRStT S W Tr VK SK Sec T) (xs : XSt W) : TOEv W Tr Sig Sec → XSt W
  | .inl _ => xs
  | .inr e => rcvUpd s s' xs e

/-- The answer and next state of `TLSSquare` lifted to the interface with a reveal. -/
def liftX (s : TRStT S W Tr VK SK Sec T) (xs : XSt W) (e : TOEv W Tr Sig Sec)
    (y : TOOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T) :
    TROOut S W VK SK Sig Sec × TRXStT S W Tr VK SK Sec T :=
  (embO y.1, (y.2, updE s y.2 xs e))

/-- The record of the received share reads only the server flights. -/
theorem updE_congr {s₁ s₂ s₁' s₂' : TRStT S W Tr VK SK Sec T} (h : s₁.srv = s₂.srv)
    (h' : s₁'.srv = s₂'.srv) (xs : XSt W) (e : TOEv W Tr Sig Sec) :
    updE s₁ s₁' xs e = updE s₂ s₂' xs e := by
  rcases e with _ | e
  · rfl
  · simp only [updE, rcvUpd, h, h']

end Emb

/-! ## The steps with a reveal -/

section Steps

variable {S W Tr VK SK Sig Sec T : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  (κ : KDFOp T (TInp Tr W) Sec) (A : TLSAlg S W Tr VK SK Sig Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The factorization.** On an event of `TLSSquare` the step of a game with a reveal is the step
of the game of `TLSSquare`, lifted by `liftX`. -/
theorem gameRK_oracle_embE (filt : Bool) (t : TRXStT S W Tr VK SK Sec T)
    (e : TOEv W Tr Sig Sec) :
    (gameRK κ A filt).oracle () t (embE e) =
      ((gameK κ A filt).oracle () t.1 e).map (liftX t.1 t.2 e) := by
  rcases e with h | e
  · simp only [gameRK, gameK, embE, PMF.map_comp]
    rfl
  · simp only [gameRK, gameK, embE, realRevK, PMF.map_comp]
    rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- A reveal is `revealStep` and keeps the state of `TLSSquare`. -/
theorem gameRK_oracle_reveal (filt : Bool) (t : TRXStT S W Tr VK SK Sec T) (sid : SessionId)
    (pid : PartyId) :
    (gameRK κ A filt).oracle () t (.inr (.inr (.reveal sid pid))) =
      PMF.pure (.inr (.inr (revealStep A t.1 t.2 (sid, pid)).1),
        (t.1, (revealStep A t.1 t.2 (sid, pid)).2)) := by
  simp only [gameRK, realRevK, PMF.pure_map]

end Steps

/-! ## Gates and transitions with a reveal -/

section Defs

variable {S W Tr VK SK Sig Sec T : Type}

/-- **A forbidden acceptance at the server `q`** with a reveal: `BadAt` at the event read in
`TLSSquare`. A reveal reads as `idle` and is never forbidden. -/
def BadAtR (A : TLSAlg S W Tr VK SK Sig Sec) (q : PartyId) (t : TRXStT S W Tr VK SK Sec T)
    (e : TROEv W Tr Sig Sec) (x : TROOut S W VK SK Sig Sec × TRXStT S W Tr VK SK Sec T) : Prop :=
  BadAt A q t.1 (projE e) (projO x.1, x.2.1)

/-- A forbidden acceptance at some server, with a reveal. -/
def RealBadR (A : TLSAlg S W Tr VK SK Sig Sec) (t : TRXStT S W Tr VK SK Sec T)
    (e : TROEv W Tr Sig Sec) (x : TROOut S W VK SK Sig Sec × TRXStT S W Tr VK SK Sec T) : Prop :=
  ∃ q, BadAtR A q t e x

/-- The events with a reveal that start client sessions only with servers of `P` and server
sessions only of parties of `P`. -/
def SrvInR (P : Finset PartyId) (e : TROEv W Tr Sig Sec) : Prop := SrvIn P (projE e)

/-- `SrvNamesInR P B`: on every path, the oracle adversary `B` names only servers of `P`. -/
def SrvNamesInR {α : Type} (P : Finset PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) α) : Prop :=
  AllQ (SrvInR P) B

end Defs

/-- The image of a distribution at a point depends only on the weights of the preimages. -/
theorem map_apply_congr {α β : Type} (f : α → β) (μ ν : PMF α) (b : β)
    (h : ∀ a, f a = b → μ a = ν a) : μ.map f b = ν.map f b := by
  simp only [PMF.map_apply]
  refine tsum_congr fun a => ?_
  split_ifs with hb
  · exact h a hb.symm
  · rfl

/-! ## One-step transfers -/

section Forger

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]

/-- The state of the protocol with a reveal and the lazily sampled key derivation. -/
abbrev TRXSt (S W Tr VK SK Sec : Type) :=
  TRXStT S W Tr VK SK Sec (List (TInp Tr W × Sec))

/-- The step of the filtered protocol with a reveal. -/
noncomputable abbrev filtOR (A : TLSAlg S W Tr VK SK Sig Sec) :
    TRXSt S W Tr VK SK Sec → TROEv W Tr Sig Sec →
      PMF (TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) :=
  (filtGameRK lazyKDF A).oracle ()

/-- The step of the real protocol with a reveal. -/
noncomputable abbrev realOR (A : TLSAlg S W Tr VK SK Sig Sec) :
    TRXSt S W Tr VK SK Sec → TROEv W Tr Sig Sec →
      PMF (TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) :=
  (realGameRK lazyKDF A).oracle ()

variable (A : TLSAlg S W Tr VK SK Sig Sec)

theorem filtOR_embE (t : TRXSt S W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) :
    filtOR A t (embE e) = (filtO A t.1 e).map (liftX t.1 t.2 e) :=
  gameRK_oracle_embE _ A true t e

theorem realOR_embE (t : TRXSt S W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) :
    realOR A t (embE e) = (realO A t.1 e).map (liftX t.1 t.2 e) :=
  gameRK_oracle_embE _ A false t e

theorem filtOR_reveal (t : TRXSt S W Tr VK SK Sec) (sid : SessionId) (pid : PartyId) :
    filtOR A t (.inr (.inr (.reveal sid pid))) =
      PMF.pure (.inr (.inr (revealStep A t.1 t.2 (sid, pid)).1),
        (t.1, (revealStep A t.1 t.2 (sid, pid)).2)) :=
  gameRK_oracle_reveal _ A true t sid pid

theorem realOR_reveal (t : TRXSt S W Tr VK SK Sec) (sid : SessionId) (pid : PartyId) :
    realOR A t (.inr (.inr (.reveal sid pid))) =
      PMF.pure (.inr (.inr (revealStep A t.1 t.2 (sid, pid)).1),
        (t.1, (revealStep A t.1 t.2 (sid, pid)).2)) :=
  gameRK_oracle_reveal _ A false t sid pid

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- `BadAtR` at a lifted transition is `BadAt`. -/
theorem badAtR_liftX {T : Type} (q : PartyId) (t : TRXStT S W Tr VK SK Sec T)
    (e : TOEv W Tr Sig Sec) (y : TOOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T) :
    BadAtR A q t (embE e) (liftX t.1 t.2 e y) ↔ BadAt A q t.1 e y := by
  simp only [BadAtR, liftX, projE_embE, projO_embO]

/-- **The real and the filtered game with a reveal agree off the forbidden acceptances.** -/
theorem real_eq_filtR (t : TRXSt S W Tr VK SK Sec) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) (hx : ¬ RealBadR A t e x) :
    realOR A t e x = filtOR A t e x := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · rw [realOR_embE, filtOR_embE]
    refine map_apply_congr _ _ _ _ fun a ha => real_eq_filt A t.1 e' a fun ⟨q, hq⟩ => hx ⟨q, ?_⟩
    rw [← ha]
    exact (badAtR_liftX A q t e' a).mpr hq
  · rw [realOR_reveal, filtOR_reveal]

/-- **A step of the filtered protocol with a reveal extends the state**, but for a new
session. -/
theorem filtOR_support (t : TRXSt S W Tr VK SK Sec) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) (hx : x ∈ (filtOR A t e).support) :
    Grows t.1 x.2.1 ∨ ∃ sid pid peer role, e = .inl (.newSession sid pid peer role) ∧
      x.2.1.st = addSession t.1.st (sid, pid) peer role ∧ x.2.1.lt = t.1.lt ∧
        x.2.1.log = t.1.log := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · rw [filtOR_embE, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases filtO_support A t.1 e' y hy with h | ⟨sid, pid, peer, role, rfl, h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨sid, pid, peer, role, rfl, h1, h2, h3⟩
  · rw [filtOR_reveal, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact Or.inl (Grows.refl _)

/-- A step with a reveal keeps every key pair. -/
theorem filtOR_lt (t : TRXSt S W Tr VK SK Sec) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) (hx : x ∈ (filtOR A t e).support)
    (q : PartyId) (v : VK × SK) (h : t.1.lt q = some v) : x.2.1.lt q = some v := by
  rcases filtOR_support A t e x hx with hg | ⟨-, -, -, -, -, -, hlt, -⟩
  · exact hg.2.2.2 q v h
  · rw [hlt]
    exact h

/-- A step with a reveal keeps every corruption. -/
theorem filtOR_corrupt (t : TRXSt S W Tr VK SK Sec) (e : TROEv W Tr Sig Sec)
    (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) (hx : x ∈ (filtOR A t e).support)
    (q : PartyId) (h : t.1.st.corrupt q = true) : x.2.1.st.corrupt q = true := by
  rcases filtOR_support A t e x hx with hg | ⟨sid, pid, peer, role, -, hst, -, -⟩
  · exact hg.2.1 q h
  · rw [hst]
    simp only [addSession]
    split_ifs
    · exact h
    · exact h

/-- **The step with a reveal does not depend on the signing key of `p` at an event that does not
read it.** -/
theorem filtOR_modLt (t : TRXSt S W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK))
    (e : TROEv W Tr Sig Sec)
    (hC : ¬ TrigAt p t.1 (projE e) ∨ ∃ kp kp', t.1.lt p = some kp ∧ v = some kp' ∧
      kp.1 = kp'.1 ∧ ¬ SignAt p t.1 (projE e)) :
    filtOR A (modLt p v t.1, t.2) e = (filtOR A t e).map (Prod.map id (Prod.map (modLt p v) id)) := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · rw [filtOR_embE, filtOR_embE]
    rw [projE_embE] at hC
    rw [filtO_modLt A t.1 p v e' hC, PMF.map_comp, PMF.map_comp]
    congr 1
  · rw [filtOR_reveal, filtOR_reveal, PMF.pure_map]
    rfl

/-- **The key pair of `p` drawn at its first use**, with a reveal. -/
theorem filtOR_trigger (t : TRXSt S W Tr VK SK Sec) (p : PartyId) (e : TROEv W Tr Sig Sec)
    (hk : t.1.lt p = none) (he : TrigAt p t.1 (projE e)) :
    filtOR A t e = (PMF.uniformFintype A.sig.KR).bind fun kr =>
      filtOR A (modLt p (some (A.sig.keygen kr)) t.1, t.2) e := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · rw [projE_embE] at he
    rw [filtOR_embE, filtO_trigger A t.1 p e' hk he, PMF.map_bind]
    congr 1
    funext kr
    rw [filtOR_embE]
    congr 1
  · exact he.elim

/-- A step with a reveal at an event that does not read the key pair of `p` keeps it. -/
theorem filtOR_lt_of_not_trig (t : TRXSt S W Tr VK SK Sec) (p : PartyId) (e : TROEv W Tr Sig Sec)
    (he : ¬ TrigAt p t.1 (projE e)) (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec)
    (hx : x ∈ (filtOR A t e).support) : x.2.1.lt p = t.1.lt p := by
  have h := filtOR_modLt A t p (t.1.lt p) e (Or.inl he)
  rw [modLt_eq_self t.1 p _ rfl] at h
  rw [h, PMF.support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp

open Classical in
/-- **The key pair of `p` drawn at the start**, with a reveal. -/
theorem flag_lazyR (p : PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (t : TRXSt S W Tr VK SK Sec) (ht : t.1.lt p = none) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B
        (t, false)).toOuterMeasure {y | y.2.2 = true} =
      ∑' kr, PMF.uniformFintype A.sig.KR kr *
        (OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B
          ((modLt p (some (A.sig.keygen kr)) t.1, t.2), false)).toOuterMeasure
          {y | y.2.2 = true} := by
  have h := run_map_obs_eq_bind_run_set_of_trigger (PMF.uniformFintype A.sig.KR)
    (OracleAdv.flagWhen (BadAtR A p) (filtOR A))
    (fun kr (s : TRXSt S W Tr VK SK Sec × Bool) =>
      ((modLt p (some (A.sig.keygen kr)) s.1.1, s.1.2), s.2))
    Prod.snd (fun _ _ => rfl) (fun s => s.1.1.lt p = none) (fun s d => TrigAt p s.1.1 (projE d))
    (fun s d hs hcs => by
      simp only [OracleAdv.flagWhen]
      rw [filtOR_trigger A s.1 p d hs hcs, PMF.map_bind]
      rfl)
    (fun k s d hs hcs => by
      simp only [OracleAdv.flagWhen]
      rw [filtOR_modLt A s.1 p _ d (Or.inl hcs), PMF.map_comp, PMF.map_comp]
      congr 1
      funext x
      have h1 : ¬ BadAtR A p s.1 d x := fun h => hcs (trigAt_of_badAt A p _ _ _ h)
      have h2 : ¬ BadAtR A p (modLt p (some (A.sig.keygen k)) s.1.1, s.1.2) d
          (x.1, (modLt p (some (A.sig.keygen k)) x.2.1, x.2.2)) := fun h =>
        hcs (trigAt_of_badAt A p _ _ _ h)
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, h1, decide_false,
        Bool.or_false]
      simp only [Prod.map, id_eq] at h2 ⊢
      simp [h2])
    (fun s d hs hcs x hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (filtOR_lt_of_not_trig A s.1 p d hcs y hy).trans hs)
    B (t, false) ht
  have hm : ∀ s, (OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B
      s).toOuterMeasure {y | y.2.2 = true} =
      ((OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B s).map
        fun y => (y.1, y.2.2)).toOuterMeasure {z | z.2 = true} := fun s => by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hm, h, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun kr => ?_
  rw [hm]

/-! ## The forger with a reveal -/

/-- **A step of the filtered world with a reveal simulated by the forger of `p`** with the
challenge key `pk`: an event of `TLSSquare` is `forgeStep` lifted by `liftX`; a reveal is answered
by rule E on the forger's state. -/
noncomputable def forgeStepR (p : PartyId) (pk : VK) (t : TRXSt S W Tr VK SK Sec) :
    TROEv W Tr Sig Sec → OracleAdv Tr Sig (TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec)
  | .inl h => (forgeStep A p pk t.1 (.inl h)).bind fun y => .ret (liftX t.1 t.2 (.inl h) y)
  | .inr (.inl a) => (forgeStep A p pk t.1 (.inr a)).bind fun y => .ret (liftX t.1 t.2 (.inr a) y)
  | .inr (.inr (.reveal sid pid)) =>
    .ret (.inr (.inr (revealStep A t.1 t.2 (sid, pid)).1), (t.1, (revealStep A t.1 t.2 (sid, pid)).2))

/-- The forgery found at a step with a reveal: `forgeryAt` at the event read in `TLSSquare`. -/
noncomputable def forgeryAtR (p : PartyId) (pk : VK) (t : TRXSt S W Tr VK SK Sec)
    (e : TROEv W Tr Sig Sec) : Option (Tr × Sig) :=
  forgeryAt A p pk t.1 (projE e)

/-- **The loop of the forger with a reveal.** -/
noncomputable def forgeLoopR (p : PartyId) (pk : VK) (m₀ : Tr) :
    OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool → TRXSt S W Tr VK SK Sec →
      OracleAdv Tr Sig (Tr × Sig) :=
  stopRed (forgeStepR A p pk) (fun t e => forgeryAtR A p pk t e)
    (.query m₀ fun σ => .ret (m₀, σ))

/-- **The forger of the server `p` with a reveal**: on the verification key `pk` it runs
`forgeLoopR` from the initial state. -/
noncomputable def tlsForgeRedR (p : PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) (vk : VK) :
    OracleAdv Tr Sig (Tr × Sig) :=
  forgeLoopR A p vk (A.tr1 0 0 0 (A.pub (Classical.arbitrary S)) (A.pub (Classical.arbitrary S)))
    B (tInitK lazyKDF, xInit)

open Classical in
/-- **The bound of the signatures with a reveal**: the sum over `P` of the EUF-CMA advantages of
the forgers `tlsForgeRedR A p B`, when `B` names only servers of `P`, and `⊤` otherwise. -/
noncomputable def tlsSigBoundR (P : Finset PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : ℝ≥0∞ :=
  if SrvNamesInR P B then
    ∑ p ∈ P, eufcmaAdvantage A.sig.toSigScheme (toEUFAdversary (tlsForgeRedR A p B))
  else ⊤

/-- The signing log of the forger with a reveal: `logNext` at the event and answer read in
`TLSSquare`. -/
def logNextR (p : PartyId) (pk : VK) (t : TRXSt S W Tr VK SK Sec) (L : List (Tr × Sig))
    (e : TROEv W Tr Sig Sec) (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec) :
    List (Tr × Sig) :=
  logNext A p pk t.1 L (projE e) (projO x.1, x.2.1)

/-- **The forger simulates the filtered world with a reveal.** -/
theorem run_forgeStepR (p : PartyId) (pk : VK) (sk : SK) (t : TRXSt S W Tr VK SK Sec)
    (e : TROEv W Tr Sig Sec) (L : List (Tr × Sig)) (hk : t.1.lt p = none)
    (he : ¬ (projE e = .inr (.corrupt p) ∧ Pending t.1 p = false)) :
    OracleAdv.run (signOracle A.sig sk) (forgeStepR A p pk t e) L =
      (filtOR A (modLt p (some (pk, sk)) t.1, t.2) e).map fun x =>
        ((x.1, (modLt p none x.2.1, x.2.2)), logNextR A p pk t L e x) := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · have hf : forgeStepR A p pk t (embE e') =
        (forgeStep A p pk t.1 e').bind fun y => .ret (liftX t.1 t.2 e' y) := by
      rcases e' with h | a <;> rfl
    rw [projE_embE] at he
    rw [hf, OracleAdv.run_bind, run_forgeStep A p pk sk t.1 e' L hk he, filtOR_embE,
      PMF.map_comp, PMF.bind_map]
    simp only [OracleAdv.run_ret]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, liftX, logNextR, projE_embE, projO_embO]
    congr 2
  · rw [filtOR_reveal, PMF.pure_map]
    simp only [forgeStepR, OracleAdv.run_ret, modLt_modLt, modLt_eq_self t.1 p none hk]
    rfl

/-- A forbidden acceptance at `p` with a reveal, from a state with the key pair `(pk, sk)` of `p`,
is a forgery found by the forger. -/
theorem forgeryAtR_of_badAtR (p : PartyId) (pk : VK) (sk : SK) (t : TRXSt S W Tr VK SK Sec)
    (e : TROEv W Tr Sig Sec) (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec)
    (hx : x ∈ (filtOR A (modLt p (some (pk, sk)) t.1, t.2) e).support)
    (h : BadAtR A p (modLt p (some (pk, sk)) t.1, t.2) e x) : forgeryAtR A p pk t e ≠ none := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · rw [filtOR_embE, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h' := (badAtR_liftX A p _ e' y).mp h
    simp only [forgeryAtR, projE_embE]
    exact forgeryAt_of_badAt A p pk sk t.1 e' y hy h'
  · obtain ⟨sid, pid, Y, σ, sf, r, xs, kp, he, -⟩ := h
    cases he

/-- **The signing log of the forger with a reveal stays inside the log of `p`.** -/
theorem logNextR_mem (p : PartyId) (pk : VK) (sk : SK) (t : TRXSt S W Tr VK SK Sec)
    (e : TROEv W Tr Sig Sec) (L : List (Tr × Sig)) (hL : ∀ y ∈ L, y.1 ∈ t.1.log p)
    (he : ¬ (projE e = .inr (.corrupt p) ∧ Pending t.1 p = false))
    (x : TROOut S W VK SK Sig Sec × TRXSt S W Tr VK SK Sec)
    (hx : x ∈ (filtOR A (modLt p (some (pk, sk)) t.1, t.2) e).support) :
    ∀ y ∈ logNextR A p pk t L e x, y.1 ∈ x.2.1.log p := by
  rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
  · rw [filtOR_embE, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [projE_embE] at he
    simp only [logNextR, liftX, projE_embE, projO_embO]
    exact logNext_mem A p pk sk t.1 e' L hL he y hy
  · rw [filtOR_reveal, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    simpa [logNextR, projE, logNext] using hL

open Classical in
/-- **After the corruption of `p` no forbidden acceptance at `p` happens**, with a reveal. -/
theorem flag_zero_of_corruptR (p : PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (s : TRXSt S W Tr VK SK Sec) (hs : s.1.st.corrupt p = true) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B (s, false)).toOuterMeasure
      {y | y.2.2 = true} = 0 := by
  refine le_antisymm ?_ zero_le
  refine (OracleAdv.run_flagWhen_le_of_inv (filtOR A) (BadAtR A p) (fun _ _ _ => False)
    (fun t => t.1.st.corrupt p = true) (fun t d ht x hx => Or.inr ⟨?_, ?_⟩) B s hs).trans
      (run_flagWhen_false (filtOR A) B s).le
  · rintro ⟨sid, pid, Y, σ, sf, r, xs, kp, -, -, -, -, -, -, -, -, hc, -⟩
    rw [ht] at hc
    cases hc
  · exact filtOR_corrupt A t d x hx p ht

open Classical in
/-- **The forger with a reveal simulates the filtered world with a reveal.** -/
theorem flag_le_forgeR (p : PartyId) (pk : VK) (sk : SK) (m₀ : Tr)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (t : TRXSt S W Tr VK SK Sec) (L : List (Tr × Sig)) (hk : t.1.lt p = none)
    (hL : ∀ y ∈ L, y.1 ∈ t.1.log p) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B
        ((modLt p (some (pk, sk)) t.1, t.2), false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (signOracle A.sig sk) (forgeLoopR A p pk m₀ B t) L).toOuterMeasure
        {x | (A.sig.verify pk x.1.1 x.1.2 && !(x.2.map Prod.fst).contains x.1.1) = true} := by
  induction B generalizing t L with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    simp
  | rand μ k ih =>
    rw [OracleAdv.run_rand, forgeLoopR, stopRed, ← forgeLoopR, OracleAdv.run_rand,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    exact tsum_le_tsum fun b => mul_le_mul_right (ih b t L hk hL) _
  | query e k ih =>
    by_cases hc : projE e = .inr (.corrupt p) ∧ Pending t.1 p = false
    · obtain ⟨he, hP⟩ := hc
      obtain rfl : e = .inr (.inl (.corrupt p)) := by
        rcases embE_or_reveal e with ⟨e', rfl⟩ | ⟨sid, pid, rfl⟩
        · rw [projE_embE] at he
          subst he
          rfl
        · cases he
      refine le_of_eq_of_le ?_ zero_le
      rw [OracleAdv.run_query, PMF.toOuterMeasure_bind_apply]
      refine tsum_eq_zero_iff.mpr fun x => ?_
      by_cases hx : x ∈ (OracleAdv.flagWhen (BadAtR A p) (filtOR A)
        ((modLt p (some (pk, sk)) t.1, t.2), false) (.inr (.inl (.corrupt p)))).support
      · simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hb : ¬ BadAtR A p (modLt p (some (pk, sk)) t.1, t.2) (.inr (.inl (.corrupt p))) y := by
          rintro ⟨sid, pid, Y, σ, sf, r, xs, kp, h, -⟩
          cases h
        have hcor : y.2.1.st.corrupt p = true := by
          have hy' : y ∈ (filtOR A (modLt p (some (pk, sk)) t.1, t.2)
              (embE (.inr (.corrupt p)))).support := hy
          rw [filtOR_embE, PMF.support_map] at hy'
          obtain ⟨z, hz, rfl⟩ := hy'
          simp only [filtO, filtGameK, gameK, realAdvK, corruptK, pending_modLt, hP,
            Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image] at hz
          obtain ⟨_, ⟨l, -, rfl⟩, rfl⟩ := hz
          simp [liftX, corruptStep]
        simp only [hb, decide_false, Bool.or_false]
        rw [flag_zero_of_corruptR A p (k y.1) y.2 hcor, mul_zero]
      · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hx, zero_mul]
    rw [OracleAdv.run_query, forgeLoopR, stopRed, ← forgeLoopR, OracleAdv.run_bind,
      run_forgeStepR A p pk sk t e L hk hc, PMF.bind_map]
    rcases hf : forgeryAtR A p pk t e with _ | f
    · simp only [OracleAdv.flagWhen, PMF.bind_map]
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (filtOR A (modLt p (some (pk, sk)) t.1, t.2) e).support
      · refine mul_le_mul_right ?_ _
        have hb : ¬ BadAtR A p (modLt p (some (pk, sk)) t.1, t.2) e x := fun h =>
          forgeryAtR_of_badAtR A p pk sk t e x hx h hf
        have hxk := filtOR_lt A _ e x hx p (pk, sk) (modLt_lt_self _ _ _)
        have hx2 : modLt p (some (pk, sk)) (modLt p none x.2.1) = x.2.1 := by
          rw [modLt_modLt, modLt_eq_self _ _ _ hxk]
        have := ih x.1 (modLt p none x.2.1, x.2.2) (logNextR A p pk t L e x) (modLt_lt_self _ _ _)
          (logNextR_mem A p pk sk t e L hL hc x hx)
        rw [hx2] at this
        simpa [hb] using this
      · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hx, zero_mul, zero_mul]
    · obtain ⟨sid, pid, Y, σ, sf, hpe, -, hv, hs⟩ := forgeryAt_some A p pk t.1 _ f hf
      have hnot : ∀ σ', (f.1, σ') ∉ L := fun σ' h => hs (hL (f.1, σ') h)
      refine (toOuterMeasure_le_one _ _).trans (le_of_eq ?_)
      rw [eq_comm, PMF.toOuterMeasure_apply_eq_one_iff]
      intro y hy
      simp only [PMF.mem_support_bind_iff, OracleAdv.run_ret] at hy
      obtain ⟨x, -, hy⟩ := hy
      simp only [Function.comp_apply, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [logNextR, hpe, logNext, hv, hnot]

open Classical in
/-- **A forbidden acceptance at `p` with a reveal is a forgery.** -/
theorem flag_le_eufcmaR (p : PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtR A p) (filtOR A)) B
        ((tInitK lazyKDF, xInit), false)).toOuterMeasure {y | y.2.2 = true} ≤
      eufcmaAdvantage A.sig.toSigScheme (toEUFAdversary (tlsForgeRedR A p B)) := by
  rw [flag_lazyR A p B _ rfl, eufcmaAdvantage_toEUFAdversary, eufDist, PMF.bind_apply]
  refine tsum_le_tsum fun kr => mul_le_mul_right ?_ _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact flag_le_forgeR A p _ _ _ B (tInitK lazyKDF, xInit) [] rfl (by simp)

open Classical in
/-- **The forbidden acceptances with a reveal happen at servers of `P`** when the adversary
names only servers of `P`. -/
theorem realBad_flag_leR (P : Finset PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) (hB : SrvNamesInR P B) :
    (OracleAdv.run (OracleAdv.flagWhen (RealBadR A) (filtOR A)) B
        ((tInitK lazyKDF, xInit), false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (OracleAdv.flagWhen (fun s d x => ∃ q ∈ P, BadAtR A q s d x) (filtOR A)) B
        ((tInitK lazyKDF, xInit), false)).toOuterMeasure {y | y.2.2 = true} := by
  refine run_flagWhen_le_of_inv_on (filtOR A) (SrvInR P)
    (fun t => ∀ y r, t.1.st.recs y = some r → r.role = .initiator → r.peer ∈ P) (RealBadR A)
    (fun s d x => ∃ q ∈ P, BadAtR A q s d x) ?_ B hB _ ?_ |>.trans_eq ?_
  rotate_left 2
  · congr
  · intro s d hs hd x hx
    by_cases hb : ∃ q ∈ P, BadAtR A q s d x
    · exact Or.inl hb
    refine Or.inr ⟨fun ⟨q, hq⟩ => hb ⟨q, ?_, hq⟩, ?_⟩
    · obtain ⟨sid, pid, Y, σ, sf, r, xs, kp, -, hr, -, hro, -, hpe, -⟩ := hq
      exact hpe ▸ hs _ _ hr hro
    intro y r' hy hro
    rcases filtOR_support A s d x hx with hg | ⟨sid, pid, peer, role, rfl, hst, -, -⟩
    · obtain ⟨r, hr, hp, hrr⟩ := hg.1 y r' hy
      rw [← hp]
      exact hs y r hr (hrr ▸ hro)
    · rw [hst] at hy
      simp only [addSession] at hy
      split_ifs at hy
      · exact hs y r' hy hro
      · by_cases hyx : y = (sid, pid)
        · subst hyx
          simp only [Function.update_self, Option.some.injEq] at hy
          subst hy
          cases role
          · exact hd
          · cases hro
        · grind
  · intro y r h
    simp [tInitK, initSt] at h

/-- **The real and the filtered game with a reveal, up to forgery.** For every oracle adversary
`B` and every finite set of servers `P`, the advantage of `B` between the real game with a reveal
and the filtered game with a reveal is at most `tlsSigBoundR A P B`. -/
theorem advantage_realR_filtR_le (P : Finset PartyId)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    KeyedGame.advantage (realGameRK lazyKDF A) (filtGameRK lazyKDF A) B ≤
      tlsSigBoundR A P B := by
  classical
  unfold tlsSigBoundR
  split_ifs with hN
  swap
  · exact le_top
  have hgap := OracleAdv.run_gap_le_flagWhen (RealBadR A) (realOR A) (filtOR A)
    (fun s d x hx => real_eq_filtR A s d x hx) B (tInitK lazyKDF, xInit) {true}
  change absDiff (((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (realOR A) B (tInitK lazyKDF, xInit)).map Prod.fst) true)
    (((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (filtOR A) B (tInitK lazyKDF, xInit)).map Prod.fst) true) ≤ _
  simp only [PMF.pure_bind]
  rw [OracleGameUpToBad.map_fst_apply_true, OracleGameUpToBad.map_fst_apply_true]
  refine hgap.trans ((realBad_flag_leR A P B hN).trans ?_)
  refine (run_flagWhen_union_le (filtOR A) (fun q => BadAtR A q) P B _).trans ?_
  exact Finset.sum_le_sum fun p _ => flag_le_eufcmaR A p B

end Forger

/-! ## The square -/

section Main

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]

/-- **The real TLS protocol with an early state reveal realizes `F_AKERImpK … srvImp true` behind
`tlsRevSim`, in oracle-game form.** Ideal functionality: `F_AKERImpK (fun _ => SPComp.sample
(TKey Sec)) srvImp true`, the unilaterally authenticated key exchange with the reveal port. Real
world: the real protocol with a reveal under rule E, `tlsRevRealOf A`. Simulator: `tlsRevSim A`.
For every finite set of servers `P` and every environment `Z`, the distance is at most
`tlsSigBoundR A P` at the oracle reduction of `Z` plus the advantage of the reduction between the
filtered game with a reveal and the simulated game with a reveal. -/
theorem tlsRev_realizesSim_oracleGame (A : TLSAlg S W Tr VK SK Sig Sec) (P : Finset PartyId) :
    RealizesSim (tlsRevRealOf A) (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)
      (tlsRevSim A)
      (fun _ Z =>
        tlsSigBoundR A P
          ((OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).reduction Z) +
        KeyedGame.advantage (filtGameRK lazyKDF A) (simGameR A)
          ((OProt.oracle (Q := TROEv W Tr Sig Sec)
            (A := TROOut S W VK SK Sig Sec)).reduction Z)) :=
  Realizes.trans
    (fun _ Z => (Realizes.ofOracleGame OProt.oracle (realGameRK lazyKDF A)
      (filtGameRK lazyKDF A) _ Z).trans (advantage_realR_filtR_le A P _))
    (tlsRev_filt_realizesSim_oracleGame A)

end Main

end CatCrypt.Crypto.AKE.TLSRevealSigned

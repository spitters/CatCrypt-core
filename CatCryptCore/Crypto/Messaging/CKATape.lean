/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.KEMCKACorrupt

/-!
# Tapes of coins for oracles in normal form

An oracle in normal form (`OracleAdv.nfOracle μ δ`) draws a fresh value from `μ` at every
query. If an index `ix` on the states grows at every step that reads its value and never
decreases, the values can be drawn in advance on a tape of `N` independent draws, the step at
state `s` reading the coordinate `ix s` (eager sampling; Bellare and Rogaway, EUROCRYPT 2006).
The composite of the CKA simulator `smCKAImplOf` of the secure-messaging reduction with an
oracle in normal form is itself in normal form, over the pair of the coin of the CKA oracle and
the challenge ciphertext of the secure-messaging layer.

## Main definitions

* `OracleAdv.tape` — the tape of `N` independent draws from `μ`.
* `smCKACoin` — the coin of the composite: a draw of `μ` and a uniform ciphertext.
* `smCKANFStep` — the step of the composite of `smCKAImplOf` with a step `δ` in normal form.

## Main results

* `OracleAdv.tape_bind_update` — a coordinate below `N` can be drawn again.
* `OracleAdv.run_nf_eq_tape` — eager sampling of the values of a step in normal form.
* `smCKAImplOf_simOracle_nf` — the composite of `smCKAImplOf` with an oracle in normal form is
  the oracle in normal form of `smCKANFStep`.
* `smCKAImplOf_simOracle_kemSim` — the instance at the simulator step `kemSimStepOf`.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions

namespace OracleAdv

variable {S D R E β : Type}

/-- The tape of `N` independent draws from `μ`: the coordinates below `N` are independent
draws, and the coordinates from `N` on hold one further common draw. -/
noncomputable def tape (μ : PMF E) : ℕ → PMF (ℕ → E)
  | 0 => μ.map fun e _ => e
  | n + 1 => (tape μ n).bind fun τ => μ.map fun e => Function.update τ n e

/-- **Redrawing a coordinate.** A coordinate `i` below `N` of the tape can be replaced by a
fresh draw from `μ` without changing the distribution. -/
theorem tape_bind_update (μ : PMF E) (N i : ℕ) (hi : i < N) (f : (ℕ → E) → PMF β) :
    (tape μ N).bind f =
      μ.bind fun e => (tape μ N).bind fun τ => f (Function.update τ i e) := by
  induction N generalizing f with
  | zero => omega
  | succ n ih =>
    simp only [tape, PMF.bind_bind, PMF.bind_map]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [ih h]
      simp only [Function.comp_def, Function.update_comm (Nat.ne_of_lt h)]
    · simp only [Function.comp_def, Function.update_idem, PMF.bind_const]
      exact PMF.bind_comm _ _ _

/-- The deterministic oracle of the step `δ` that reads the coordinate `ix s` of the tape `τ`
at the state `s`. -/
noncomputable abbrev tapeOracle (δ : S → D → E → R × S) (ix : S → ℕ) (τ : ℕ → E) :
    S → D → PMF (R × S) :=
  fun s d => PMF.pure (δ s d (τ (ix s)))

/-- From a state of index above `i`, the run against the tape oracle does not read the
coordinate `i`, when no step decreases the index. -/
theorem run_tapeOracle_update (δ : S → D → E → R × S) (ix : S → ℕ)
    (hmono : ∀ s d e, ix s ≤ ix (δ s d e).2) (τ : ℕ → E) (i : ℕ) (e : E)
    (A : OracleAdv D R β) (s : S) (hs : i < ix s) :
    OracleAdv.run (tapeOracle δ ix (Function.update τ i e)) A s =
      OracleAdv.run (tapeOracle δ ix τ) A s := by
  refine CatCrypt.Crypto.OracleAdv.run_eq_run_of_inv _ _ (fun s => i < ix s)
    (fun s d hs x hx => ?_) (fun s d hs => ?_) A s hs
  · grind [PMF.support_pure]
  · simp only [tapeOracle, Function.update_of_ne (Nat.ne_of_lt hs).symm]

/-- **Eager sampling on a tape.** If no step decreases the index `ix`, and every step either
ignores its drawn value or reads it at an index below `N` and raises the index, then the run
against the oracle in normal form is the run against the tape oracle at a tape drawn in
advance. -/
theorem run_nf_eq_tape (μ : PMF E) (δ : S → D → E → R × S) (ix : S → ℕ) (N : ℕ)
    (hmono : ∀ s d e, ix s ≤ ix (δ s d e).2)
    (hstep : ∀ s d, (∀ e e', δ s d e = δ s d e') ∨ (ix s < N ∧ ∀ e, ix s < ix (δ s d e).2))
    (A : OracleAdv D R β) (s : S) :
    OracleAdv.run (nfOracle μ δ) A s =
      (tape μ N).bind fun τ => OracleAdv.run (tapeOracle δ ix τ) A s := by
  induction A generalizing s with
  | ret a => simp only [OracleAdv.run_ret, PMF.bind_const]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, ih]
    exact PMF.bind_comm _ _ _
  | query d k ih =>
    simp only [OracleAdv.run_query, nfOracle, tapeOracle, PMF.bind_map, PMF.pure_bind,
      Function.comp_def, ih]
    rcases hstep s d with hc | ⟨hN, hup⟩
    · rw [← PMF.bind_const μ ((tape μ N).bind _)]
      refine congrArg μ.bind (funext fun x => congrArg (tape μ N).bind (funext fun τ => ?_))
      rw [hc x (τ (ix s))]
    · rw [tape_bind_update μ N (ix s) hN]
      simp only [Function.update_self]
      refine congrArg μ.bind (funext fun e => congrArg _ (funext fun τ => ?_))
      exact (run_tapeOracle_update δ ix hmono τ (ix s) e _ _ (hup e)).symm

end OracleAdv

/-! ## The composite of the CKA simulator with an oracle in normal form -/

section SMNF

variable {Sc Msg Key Rand RK Sa W Ct AD : Type} [SampleableType W]
  {Kt : Type} [SampleableType Kt] [SampleableType Ct] {U E : Type}

/-- The coin of the composite of `smCKAImplOf` with an oracle in normal form: a draw of `μ`
for the CKA oracle and a uniform ciphertext for the challenge of the secure-messaging layer. -/
noncomputable def smCKACoin (μ : PMF E) : PMF (E × Ct) :=
  μ.bind fun e => (PMF.uniformFintype Ct).map fun c => (e, c)

/-- The opening of an epoch by party `p` in the composite, on the CKA answer `a.1` and the
next state `a.2` of the CKA oracle: the root step on the returned key. -/
def smCKARatchetAns (R : PRGDef (RK × Key) (RK × Sa)) (σ : SMLoc RK Sa × CKAGameSt Unit Unit)
    (p : CKAParty) (a : CKAAns Sc Msg Key Rand × U) :
    SMAns Sc Msg RK Sa Ct × ((SMLoc RK Sa × CKAGameSt Unit Unit) × U) :=
  match a.1 with
  | .out T I => (.msg T, ((σ.1.opened p (R.stretch (σ.1.rk p, I)), σ.2.sent p () ()), a.2))
  | .none => (.none, (σ, a.2))
  | .state _ => (.none, (σ, a.2))
  | .leak _ _ _ => (.none, (σ, a.2))

/-- The corruption of party `p` in the composite, on the CKA answer `a.1` and the next state
`a.2` of the CKA oracle: the root key and the chains are added to a returned CKA state. -/
def smCKACorrAns (σ : SMLoc RK Sa × CKAGameSt Unit Unit) (p : CKAParty)
    (a : CKAAns Sc Msg Key Rand × U) :
    SMAns Sc Msg RK Sa Ct × ((SMLoc RK Sa × CKAGameSt Unit Unit) × U) :=
  match a.1 with
  | .state γ => (.state γ (σ.1.rk p) (σ.1.snd p) (σ.1.rcv p), (σ, a.2))
  | .none => (.none, (σ, a.2))
  | .out _ _ => (.none, (σ, a.2))
  | .leak _ _ _ => (.none, (σ, a.2))

/-- **The step of the composite** of `smCKAImplOf` with the CKA step `δ` in normal form, on the
coin `c`: `c.1` is the value drawn by the CKA oracle and `c.2` the uniform ciphertext of the
challenge in the ideal game. -/
def smCKANFStep (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (t : ℕ) (ideal : Bool)
    (δ : U → CKAQuery → E → CKAAns Sc Msg Key Rand × U)
    (x : (SMLoc RK Sa × CKAGameSt Unit Unit) × U) (q : SMQuery W AD) (c : E × Ct) :
    SMAns Sc Msg RK Sa Ct × ((SMLoc RK Sa × CKAGameSt Unit Unit) × U) :=
  match q with
  | .ratchet p =>
    if x.1.2.canSend p then
      smCKARatchetAns R x.1 p
        (δ x.2 (if x.1.2.t p + 1 == t then .chall p else .send p) c.1)
    else (.none, x)
  | .recv p =>
    if x.1.2.canRecv p then
      match x.1.1.out with
      | some y => (.none, ((x.1.1.recvY p y, x.1.2.recvd p ()), (δ x.2 (.recv p) c.1).2))
      | none => (.none, ((x.1.1, x.1.2.recvd p ()), (δ x.2 (.recv p) c.1).2))
    else (.none, x)
  | .send p m =>
    match x.1.1.snd p with
    | some sa =>
      if ckaSender (x.1.2.t p) == p then
        (.ct (D.encrypt (G.stretch sa).1 m.1 m.2),
          ((x.1.1.advanced p (G.stretch sa).2, x.1.2), x.2))
      else (.none, x)
    | none => (.none, x)
  | .chall p m =>
    match x.1.1.snd p with
    | some sa =>
      if challOk x.1.1 t (x.1.2.t p) p then
        (.ct (if ideal then c.2 else D.encrypt (G.stretch sa).1 m.1 m.2),
          (({ x.1.1.advanced p (G.stretch sa).2 with done := true }, x.1.2), x.2))
      else (.none, x)
    | none => (.none, x)
  | .corrupt p => smCKACorrAns x.1 p (δ x.2 (.corrupt p) c.1)

omit [SampleableType Kt] in
/-- **The composite in normal form.** The composite oracle of the CKA simulator `smCKAImplOf`
with an oracle in normal form of step `δ` is the oracle in normal form of `smCKANFStep`, over
the pair of the coin of the CKA oracle and the uniform ciphertext of the challenge. -/
theorem smCKAImplOf_simOracle_nf (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (t : ℕ) (ideal : Bool) (μ : PMF E)
    (δ : U → CKAQuery → E → CKAAns Sc Msg Key Rand × U) :
    OracleAdv.simOracle (smCKAImplOf R G D t ideal) (OracleAdv.nfOracle μ δ) =
      OracleAdv.nfOracle (smCKACoin μ) (smCKANFStep R G D t ideal δ) := by
  funext x q
  rcases x with ⟨σ, u⟩
  have hc : ∀ {X : Type} (b : X), (PMF.uniformFintype Ct).map (fun _ => b) = PMF.pure b :=
    fun b => PMF.map_const _ b
  have hb : ∀ {X : Type} (f : Ct → X),
      (PMF.uniformFintype Ct).bind (fun c => PMF.pure (f c)) = (PMF.uniformFintype Ct).map f :=
    fun f => PMF.bind_pure_comp f _
  simp only [OracleAdv.simOracle, smCKACoin, OracleAdv.nfOracle, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  cases q with
  | ratchet p =>
    simp only [smCKAImplOf, smCKARatchet, smCKANFStep]
    split_ifs
    · simp only [OracleAdv.run_query, PMF.bind_map, PMF.map_bind, Function.comp_def, hc]
      refine congrArg μ.bind (funext fun a => ?_)
      split <;> simp_all [PMF.pure_map, smCKARatchetAns]
    · simp only [OracleAdv.run_query, PMF.bind_map, PMF.map_bind, Function.comp_def, hc]
      refine congrArg μ.bind (funext fun a => ?_)
      split <;> simp_all [PMF.pure_map, smCKARatchetAns]
    · simp [hc, PMF.pure_map]
  | recv p =>
    simp only [smCKAImplOf, smCKARecvT, smCKANFStep]
    split_ifs
    · simp only [OracleAdv.run_query, PMF.bind_map, PMF.map_bind, Function.comp_def, hc]
      split <;> simp_all [PMF.pure_map]
    · simp [hc, PMF.pure_map]
  | send p m =>
    simp only [smCKAImplOf, smCKASendT, smCKANFStep]
    split <;> split_ifs <;> simp_all [PMF.pure_map]
  | chall p m =>
    simp only [smCKAImplOf, smCKAChallT, smCKANFStep, challCt]
    split <;> split_ifs <;> simp_all [PMF.pure_map, PMF.map_comp, Function.comp_def]
  | corrupt p =>
    simp only [smCKAImplOf, smCKACorrT, smCKANFStep]
    simp only [OracleAdv.run_query, PMF.bind_map, PMF.map_bind, Function.comp_def, hc]
    refine congrArg μ.bind (funext fun a => ?_)
    split <;> simp_all [PMF.pure_map, smCKACorrAns]

end SMNF

section SMNFKem

variable {PK SK K Ek Rg Re RK Sa W Ct AD Kt : Type} [SampleableType W] [SampleableType Ct]

/-- **The composite at the KEM simulator step.** The composite oracle of `smCKAImplOf` with the
oracle in normal form of the KEM-CPA simulator step `kemSimStepOf` is the oracle in normal form
of `smCKANFStep` at that step. -/
theorem smCKAImplOf_simOracle_kemSim (kg : Rg → PK × SK) (en : PK → Re → K × Ek)
    (ΔFS ΔPCS t' : ℕ) (pk : PK) (ek : Ek) (kc : K) (ra : Re) (rb : Rg)
    (R : PRGDef (RK × K) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (t : ℕ)
    (ideal : Bool) (μ : PMF ((Re × Rg) × K)) :
    OracleAdv.simOracle (smCKAImplOf R G D t ideal)
        (OracleAdv.nfOracle μ (kemSimStepOf kg en ΔFS ΔPCS t' pk ek kc ra rb)) =
      OracleAdv.nfOracle (smCKACoin μ)
        (smCKANFStep R G D t ideal (kemSimStepOf kg en ΔFS ΔPCS t' pk ek kc ra rb)) :=
  smCKAImplOf_simOracle_nf R G D t ideal μ _

end SMNFKem

end CatCrypt.Crypto.Messaging

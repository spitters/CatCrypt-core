/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.SignedDHForgery
public import CatCryptCore.Crypto.OracleSimulation

/-!
# Signed Diffie–Hellman: the signature reduction for a party

`sigReduction ns b j A` is an EUF-CMA adversary against the signature scheme. On
the challenge public key `pk` it samples the long-term coins of all parties, the
session coins and the random test key, uses `pk` as the public key of party `j`,
and runs `A` once against the challenger with test bit `b`. Signatures of party `j`
are obtained from the signing oracle; the signatures of the other parties are
computed with the generated keys. Along the run it keeps the reason of `j`
(`reasonJ j`): at the first forgery event for `j` it records the verified message
and the received signature, and from then on it makes no signing query; a
corruption of `j` before a forgery is answered with a default key and recorded.
At the end it outputs the recorded forgery.

Until the reason is set, the reduction's challenger is the game's challenger, so
the probability of the reason `forged` is the same in both
(`OracleAdv.run_map_reason_eq`). A recorded forgery is on a message that `j` had
not signed when it was recorded and verifies under `pk`, so it wins the EUF-CMA
game.

## Main definitions

* `sigEnv`, `sigImpl`, `sigReduction`

## Main results

* `sig_forgery_le` — for every test bit and party `j`, the probability that the
  final state of the game is fresh, has no matching slots, and has a tested
  session with peer `j` is at most the EUF-CMA advantage of `sigReduction ns b j A`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

variable {Pty : Type} [DecidableEq Pty] {cg : CyclicGroupDef} {PK SK Sig : Type}
  [Inhabited Sig] [Inhabited SK] {S : PSigScheme (SigMsg Pty cg.G) PK SK Sig}

local notation "SP" => sdhProtocol cg S
local notation "Rsn" => FReason Pty cg.G Sig

/-- The signing request of a query. -/
def reqOf (e : Env cg S) (g : GState SP) : Query SP → Option (Pty × SigMsg Pty cg.G)
  | .send k m => sendReq e g k m
  | _ => none

omit [DecidableEq Pty] [Inhabited SK] in
theorem reqDist_eq (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig) (g : GState SP)
    (d : Query SP) :
    reqDist e sgn g d =
      match reqOf e g d with
      | none => PMF.pure none
      | some (p, μ) => (sgn p μ).map some := by
  cases d <;> rfl

/-- The finishing function of a transition with the reason of `j`. -/
noncomputable def finR (e : Env cg S) (j : Pty) (g : GState SP) (o : Option Rsn)
    (d : Query SP) (σ' : Option Sig) : Reply SP × (GState SP × Option Rsn) :=
  let x := stepResult e g d σ'
  (x.1, (x.2, o.or (reasonJ j g d x.1 x.2)))

variable (S)

/-- The environment of the signature reduction for party `j` with challenge key `pk`:
the public key of `j` is `pk` and its corruption answer is a default key. -/
noncomputable def sigEnv (ns : ℕ) (b : Bool) (j : Pty) (pk : PK) (kr : Pty → S.KR)
    (rs : Fin ns → cg.S) (K : cg.G) : Env cg S where
  ns := ns
  b := b
  pk p := if p = j then pk else pkOf (P := SP) kr p
  sk p := if p = j then default else skOf (P := SP) kr p
  sh k := cg.exp (rsAt (P := SP) rs k)
  ky k s := sessionKey (P := SP) kr rs k s
  tk := K

/-- The challenger of the signature reduction for party `j`: a signing request of
`j` goes to the signing oracle while no reason is recorded, and is answered by a
default signature afterwards; other signing requests use the generated keys. -/
noncomputable def sigImpl (e : Env cg S) (kr : Pty → S.KR) (j : Pty) :
    GState SP × Option Rsn → Query SP →
      OracleAdv (SigMsg Pty cg.G) Sig (Reply SP × (GState SP × Option Rsn))
  | (g, o), d =>
    match reqOf e g d with
    | none => .ret (finR e j g o d none)
    | some (p, μ) =>
      if p = j then
        match o with
        | none => .query μ fun σ => .ret (finR e j g o d (some σ))
        | some _ => .ret (finR e j g o d (some default))
      else .rand (S.sign (skOf (P := SP) kr p) μ) fun σ => .ret (finR e j g o d (some σ))

/-- The output of the signature reduction: the recorded forgery, or a default pair. -/
def forgeryOut (j : Pty) : Option Rsn → SigMsg Pty cg.G × Sig
  | some (.forged μ σ) => (μ, σ)
  | _ => ((.init, cg.gone, cg.gone, j), default)

variable [Fintype Pty]

/-- **The signature reduction for party `j`.** On the challenge public key it samples
the long-term coins of all parties, the session coins and the random test key, runs
`A` once against the challenger with test bit `b` in which `j` has the challenge
key, forwards the signing requests of `j` to the signing oracle until a forgery
event or a corruption of `j` occurs, and outputs the recorded forgery. -/
noncomputable def sigReduction (ns : ℕ) (b : Bool) (j : Pty) (A : AKEAdversary SP) :
    PK → OracleAdv (SigMsg Pty cg.G) Sig (SigMsg Pty cg.G × Sig) :=
  fun pk =>
    .rand (PMF.uniformFintype (Pty → S.KR)) fun kr =>
    .rand (PMF.uniformFintype (Fin ns → cg.S)) fun rs =>
    .rand (PMF.uniformFintype cg.G) fun K =>
      OracleAdv.bind
        (OracleAdv.simulate (sigImpl S (sigEnv S ns b j pk kr rs K) kr j)
          (A (sigEnv S ns b j pk kr rs K).pk) (GState.init SP, none))
        fun x => .ret (forgeryOut j x.2.2)

variable {S}

/-- The challenger of the signature reduction with the signing oracle's list removed. -/
noncomputable def sigProj (e : Env cg S) (kr : Pty → S.KR) (j : Pty) (skj : SK) :
    GState SP × Option Rsn → Query SP → PMF (Reply SP × (GState SP × Option Rsn))
  | (g, o), d =>
    match reqOf e g d with
    | none => PMF.pure (finR e j g o d none)
    | some (p, μ) =>
      if p = j then
        match o with
        | none => (S.sign skj μ).map fun σ => finR e j g o d (some σ)
        | some _ => PMF.pure (finR e j g o d (some default))
      else (S.sign (skOf (P := SP) kr p) μ).map fun σ => finR e j g o d (some σ)

omit [Inhabited SK] [Fintype Pty] in
/-- Removing the signing oracle's list from the composite oracle of `sigImpl` gives
`sigProj`. -/
theorem simOracle_sigImpl_map (e : Env cg S) (kr : Pty → S.KR) (j : Pty) (skj : SK)
    (s : GState SP × Option Rsn) (log : List (SigMsg Pty cg.G × Sig)) (d : Query SP) :
    (OracleAdv.simOracle (sigImpl S e kr j) (signOracle S skj) (s, log) d).map
        (Prod.map id Prod.fst) = sigProj e kr j skj s d := by
  obtain ⟨g, o⟩ := s
  simp only [OracleAdv.simOracle, sigImpl, sigProj, PMF.map_comp]
  split
  · simp [OracleAdv.run_ret, PMF.pure_map]
  · rename_i p μ _
    split_ifs
    · cases o
      · simp only [OracleAdv.run_query, OracleAdv.run_ret, signOracle, PMF.bind_map,
          Function.comp_def, PMF.map_bind, PMF.pure_map]
        exact PMF.bind_pure_comp _ _
      · simp [OracleAdv.run_ret, PMF.pure_map]
    · simp only [OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
      exact PMF.bind_pure_comp _ _

omit [Inhabited SK] [Fintype Pty] in
/-- Two environments that agree except for the corruption answers give the same
transitions on every query other than the corruption of a party whose answers
differ. -/
theorem stepResult_congr_sk (e₁ e₂ : Env cg S) (hns : e₁.ns = e₂.ns) (hb : e₁.b = e₂.b)
    (hpk : e₁.pk = e₂.pk) (hsh : e₁.sh = e₂.sh) (hky : e₁.ky = e₂.ky) (htk : e₁.tk = e₂.tk)
    (g : GState SP) (d : Query SP) (hd : ∀ p, d = .corrupt p → e₁.sk p = e₂.sk p)
    (σ' : Option Sig) : stepResult e₁ g d σ' = stepResult e₂ g d σ' := by
  cases d with
  | newSession o p r => simp only [stepResult, newFin, hns, hsh]
  | send k m => simp only [stepResult, sendFin, hpk, hsh]
  | reveal k => simp only [stepResult, revealFin, hky]
  | corrupt p => simp only [stepResult, corruptFin, hd p rfl]
  | test k => simp only [stepResult, testFin, hb, hky, htk]

omit [DecidableEq Pty] [Inhabited SK] [Fintype Pty] in
theorem reqOf_congr (e₁ e₂ : Env cg S) (hpk : e₁.pk = e₂.pk) (hsh : e₁.sh = e₂.sh)
    (g : GState SP) (d : Query SP) : reqOf e₁ g d = reqOf e₂ g d := by
  cases d with
  | send k m => simp only [reqOf, sendReq, hpk, hsh]
  | _ => rfl

omit [Inhabited SK] [Fintype Pty] in
theorem pkOf_update (j : Pty) (kr : Pty → S.KR) (krj : S.KR) (p : Pty) :
    pkOf (P := SP) (Function.update kr j krj) p =
      if p = j then (S.keygen krj).1 else pkOf (P := SP) kr p := by
  by_cases hp : p = j
  · subst hp; simp [pkOf]
  · simp [pkOf, hp]

omit [Inhabited SK] [Fintype Pty] in
theorem skOf_update (j : Pty) (kr : Pty → S.KR) (krj : S.KR) (p : Pty) :
    skOf (P := SP) (Function.update kr j krj) p =
      if p = j then (S.keygen krj).2 else skOf (P := SP) kr p := by
  by_cases hp : p = j
  · subst hp; simp [skOf]
  · simp [skOf, hp]

omit [Fintype Pty] in
/-- From a state without a reason, the game with the reason of `j` and the
signature reduction's challenger agree on every query other than the corruption
of `j`. -/
theorem game_sigProj_eq (ns : ℕ) (b : Bool) (j : Pty) (kr : Pty → S.KR) (krj : S.KR)
    (rs : Fin ns → cg.S) (K : cg.G) (g : GState SP) (d : Query SP)
    (hd : ∀ p, d = .corrupt p → p ≠ j) :
    OracleAdv.withReason (sdhOracle (gameEnv cg S ns b (Function.update kr j krj) rs K)
        (honestSign cg S (Function.update kr j krj))) (reasonJ j) (g, none) d =
      sigProj (sigEnv S ns b j (S.keygen krj).1 kr rs K) kr j (S.keygen krj).2 (g, none) d := by
  set gE := gameEnv cg S ns b (Function.update kr j krj) rs K
  set bE := sigEnv S ns b j (S.keygen krj).1 kr rs K
  have hpk : gE.pk = bE.pk := funext fun p => pkOf_update j kr krj p
  have hsh : gE.sh = bE.sh := rfl
  have hstep : ∀ σ', stepResult gE g d σ' = stepResult bE g d σ' :=
    stepResult_congr_sk gE bE rfl rfl hpk hsh rfl rfl g d (fun p hp => by
      have := hd p hp
      simp only [gE, bE, gameEnv, sigEnv, skOf_update, this, ite_false])
  have hfin : ∀ σ', finR gE j g none d σ' = finR bE j g none d σ' := by
    intro σ'; simp only [finR, hstep σ']
  simp only [OracleAdv.withReason, sdhOracle_eq_map, PMF.map_comp, reqDist_eq, sigProj]
  rw [reqOf_congr gE bE hpk hsh g d]
  split
  · rw [PMF.pure_map]
    exact congrArg PMF.pure (hfin none)
  · rename_i p μ _
    rw [PMF.map_comp]
    split_ifs with hp
    · subst hp
      simp only [honestSign, skOf_update, ite_true]
      refine congrArg (fun f => PMF.map f _) (funext fun σ => ?_)
      exact hfin (some σ)
    · simp only [honestSign, skOf_update, hp, ite_false]
      refine congrArg (fun f => PMF.map f _) (funext fun σ => ?_)
      exact hfin (some σ)

omit [Inhabited SK] [Fintype Pty] in
/-- The outcome of a transition of the game with the reason of `j` from a state
without a reason on the corruption of `j`. -/
theorem withReason_corrupt_j (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig) (j : Pty)
    (g : GState SP) :
    OracleAdv.withReason (sdhOracle e sgn) (reasonJ j) (g, none) (.corrupt j) =
      PMF.pure ((corruptFin e g j).1, ((corruptFin e g j).2, some .corrupted)) := by
  simp [OracleAdv.withReason, sdhOracle, PMF.pure_map, reasonJ]

omit [Inhabited SK] [Fintype Pty] in
theorem sigProj_corrupt_j (e : Env cg S) (kr : Pty → S.KR) (j : Pty) (skj : SK) (g : GState SP) :
    sigProj e kr j skj (g, none) (.corrupt j) =
      PMF.pure ((corruptFin e g j).1, ((corruptFin e g j).2, some .corrupted)) := by
  simp [sigProj, reqOf, finR, stepResult, reasonJ]

omit [Inhabited SK] [Fintype Pty] in
theorem sigProj_sticky (e : Env cg S) (kr : Pty → S.KR) (j : Pty) (skj : SK) (g : GState SP)
    (c : Rsn) (d : Query SP) (x : Reply SP × (GState SP × Option Rsn))
    (hx : x ∈ (sigProj e kr j skj (g, some c) d).support) : x.2.2 = some c := by
  simp only [sigProj] at hx
  split at hx
  · simp only [PMF.mem_support_pure_iff] at hx; subst hx; rfl
  · split_ifs at hx
    · simp only [PMF.mem_support_pure_iff] at hx; subst hx; rfl
    · simp only [PMF.support_map, Set.mem_image] at hx
      obtain ⟨σ, -, rfl⟩ := hx; rfl

omit [Fintype Pty] in
/-- **Reason agreement.** The runs of the game with the reason of `j` and of the
signature reduction's challenger give the same distribution of the final reason. -/
theorem game_sig_reason_eq (ns : ℕ) (b : Bool) (j : Pty) (kr : Pty → S.KR) (krj : S.KR)
    (rs : Fin ns → cg.S) (K : cg.G) (B : OracleAdv (Query SP) (Reply SP) Bool) :
    (OracleAdv.run (OracleAdv.withReason
        (sdhOracle (gameEnv cg S ns b (Function.update kr j krj) rs K)
          (honestSign cg S (Function.update kr j krj))) (reasonJ j)) B
        (GState.init SP, none)).map (fun x => x.2.2) =
      (OracleAdv.run (sigProj (sigEnv S ns b j (S.keygen krj).1 kr rs K) kr j (S.keygen krj).2)
        B (GState.init SP, none)).map (fun x => x.2.2) := by
  refine OracleAdv.run_map_reason_eq _ _ (OracleAdv.withReason_sticky _ _)
    (fun t c d x hx => sigProj_sticky _ _ _ _ t c d x hx) ?_ ?_ B _
  · intro t d r t'
    by_cases hd : d = .corrupt j
    · subst hd
      rw [withReason_corrupt_j, sigProj_corrupt_j, PMF.pure_apply, PMF.pure_apply]
      simp
    · rw [game_sigProj_eq ns b j kr krj rs K t d (fun p hp h => hd (h ▸ hp))]
  · intro t d c
    by_cases hd : d = .corrupt j
    · subst hd
      rw [withReason_corrupt_j, sigProj_corrupt_j, PMF.pure_map, PMF.pure_map]
    · rw [game_sigProj_eq ns b j kr krj rs K t d (fun p hp h => hd (h ▸ hp))]

/-! ## The recorded forgery wins -/

omit [DecidableEq Pty] [Inhabited SK] [Fintype Pty] in
theorem sendFin_lookup_self (e : Env cg S) (g : GState SP) (k : ℕ) (m : Msg cg.G Sig)
    (σ' : Option Sig) (s : Session SP) (hk : g.sessions[k]? = some s)
    (hr : s.status.isRunning = true) :
    (sendFin e g k m σ').2.sessions[k]? = some
      { s with st := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').1,
               status := (stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ').2.2,
               peerCorrupt := g.corrupted s.peer } := by
  have hl : k < g.sessions.length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [sendFin, hk, hr, ite_true]
  rw [List.getElem?_set_self hl]

omit [Inhabited SK] [Fintype Pty] in
/-- A signing request of party `j` is recorded as a message signed by `j`. -/
theorem signedBy_of_req (e : Env cg S) (g : GState SP) (d : Query SP) (σ' : Option Sig)
    (j : Pty) (μ : SigMsg Pty cg.G) (h : reqOf e g d = some (j, μ)) :
    signedBy (stepResult e g d σ').2 j μ := by
  cases d with
  | send k m =>
    simp only [reqOf, sendReq] at h
    cases hk : g.sessions[k]? with
    | none => simp [hk] at h
    | some s =>
      simp only [hk] at h
      split_ifs at h with hr
      obtain ⟨μ', hμ', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨k, _, sendFin_lookup_self e g k m σ' s hk hr, rfl, ?_⟩
      obtain ⟨o, p, role, st, status, rv, pc⟩ := s
      cases role <;> cases st <;> cases m <;> simp only [stepReq, reduceCtorEq] at hμ' <;>
        (try split_ifs at hμ' with hver) <;>
        simp only [Option.some.injEq] at hμ' <;> subst hμ' <;>
        simp [stepOut, signedMsg, *]
  | _ => simp [reqOf] at h

omit [Inhabited SK] [Fintype Pty] in
/-- A forgery event for `j` is on a message that `j` had not signed, carries a
signature that verifies under the public key of `j`, and differs from the message
signed in the same transition. -/
theorem forgery_facts (e : Env cg S) (j : Pty) (g : GState SP) (d : Query SP)
    (σ' : Option Sig) (μ' : SigMsg Pty cg.G) (σ₀ : Sig)
    (h : reasonJ j g d (stepResult e g d σ').1 (stepResult e g d σ').2 = some (.forged μ' σ₀)) :
    S.verify (e.pk j) μ' σ₀ = true ∧ ¬ signedBy g j μ' ∧
      ∀ μq, reqOf e g d = some (j, μq) → μq ≠ μ' := by
  cases d with
  | send k m =>
    simp only [reasonJ, forgeryAt] at h
    split at h
    · rename_i s s' hs hs'
      split at h
      · rename_i μ hv
        split_ifs at h with hc
        obtain ⟨hr, hacc, hpeer, -, hns⟩ := hc
        simp only [Option.some.injEq, FReason.forged.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hs'' : s' = _ := Option.some.inj (hs'.symm.trans
          (sendFin_lookup_self e g k m σ' s hs hr))
        subst hs'' hpeer
        refine ⟨?_, hns, ?_⟩
        · obtain ⟨o, p, role, st, status, rv, pc⟩ := s
          cases role <;> cases st <;> cases m <;>
            simp [stepOut, verifiedMsg, Status.sid?] at hv hacc ⊢ <;>
            (try split_ifs at hv hacc with hver) <;> simp_all [sigOf]
        · intro μq hq heq
          subst heq
          simp only [reqOf, sendReq, hs, hr, ite_true] at hq
          obtain ⟨μ'', hμ'', he⟩ := Option.map_eq_some_iff.mp hq
          simp only [Prod.mk.injEq] at he
          obtain ⟨-, rfl⟩ := he
          obtain ⟨o, p, role, st, status, rv, pc⟩ := s
          cases role <;> cases st <;> cases m <;> simp only [stepReq, reduceCtorEq] at hμ'' <;>
            simp only [stepOut] at hv <;> (try split_ifs at hv hμ'') <;>
            simp_all [verifiedMsg] <;> (rw [← hμ''] at hv; simp at hv)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  | corrupt p => simp only [reasonJ] at h; split_ifs at h <;> exact absurd h (by simp)
  | newSession => simp [reasonJ] at h
  | reveal => simp [reasonJ] at h
  | test => simp [reasonJ] at h

omit [Inhabited SK] [Fintype Pty] in
/-- Every outcome of the composite oracle of `sigImpl` is a finished transition; the
signing oracle's list grows only by a signing request of `j` made without a
recorded reason. -/
theorem simOracle_sigImpl_support (e : Env cg S) (kr : Pty → S.KR) (j : Pty) (skj : SK)
    (g : GState SP) (o : Option Rsn) (log : List (SigMsg Pty cg.G × Sig)) (d : Query SP)
    (y : Reply SP × ((GState SP × Option Rsn) × List (SigMsg Pty cg.G × Sig)))
    (hy : y ∈ (OracleAdv.simOracle (sigImpl S e kr j) (signOracle S skj) ((g, o), log) d).support) :
    ∃ σ', y.1 = (finR e j g o d σ').1 ∧ y.2.1 = (finR e j g o d σ').2 ∧
      (y.2.2 = log ∨ ∃ μ σ, o = none ∧ reqOf e g d = some (j, μ) ∧ σ' = some σ ∧
        y.2.2 = log ++ [(μ, σ)]) := by
  simp only [OracleAdv.simOracle, PMF.support_map, Set.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp only [sigImpl] at hx
  split at hx
  · simp only [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨none, rfl, rfl, Or.inl rfl⟩
  · rename_i p μ hreq
    split_ifs at hx with hp
    · subst hp
      cases o with
      | none =>
        simp only [OracleAdv.run_query, OracleAdv.run_ret, signOracle, PMF.bind_map,
          PMF.mem_support_bind_iff, Function.comp_apply, PMF.mem_support_pure_iff] at hx
        obtain ⟨σ, -, rfl⟩ := hx
        exact ⟨some σ, rfl, rfl, Or.inr ⟨μ, σ, rfl, hreq, rfl, rfl⟩⟩
      | some c =>
        simp only [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
        subst hx
        exact ⟨some default, rfl, rfl, Or.inl rfl⟩
    · simp only [OracleAdv.run_rand, OracleAdv.run_ret, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hx
      obtain ⟨σ, -, rfl⟩ := hx
      exact ⟨some σ, rfl, rfl, Or.inl rfl⟩

/-- The invariant of the signature reduction for party `j`: reachability; without a
reason every logged message was signed by `j`; a recorded forgery verifies under the
public key of `j` and is not in the log. -/
def SigInv (e : Env cg S) (j : Pty)
    (y : (GState SP × Option Rsn) × List (SigMsg Pty cg.G × Sig)) : Prop :=
  Reach e.sh y.1.1 ∧ (y.1.2 = none → ∀ μ ∈ y.2.map Prod.fst, signedBy y.1.1 j μ) ∧
    (∀ μ σ, y.1.2 = some (.forged μ σ) → S.verify (e.pk j) μ σ = true ∧ μ ∉ y.2.map Prod.fst)

omit [Inhabited SK] [Fintype Pty] in
theorem sigInv_step (e : Env cg S) (kr : Pty → S.KR) (j : Pty) (skj : SK)
    (s : (GState SP × Option Rsn) × List (SigMsg Pty cg.G × Sig)) (hs : SigInv e j s)
    (d : Query SP) (y : Reply SP × ((GState SP × Option Rsn) × List (SigMsg Pty cg.G × Sig)))
    (hy : y ∈ (OracleAdv.simOracle (sigImpl S e kr j) (signOracle S skj) s d).support) :
    SigInv e j y.2 := by
  obtain ⟨⟨g, o⟩, log⟩ := s
  obtain ⟨hR, hN, hF⟩ := hs
  obtain ⟨σ', -, hy2, hlog⟩ := simOracle_sigImpl_support e kr j skj g o log d y hy
  obtain ⟨r, ⟨g', o'⟩, log'⟩ := y
  simp only [finR, Prod.mk.injEq] at hy2 hlog ⊢
  obtain ⟨rfl, rfl⟩ := hy2
  refine ⟨(reach_stepResult e g hR d σ').1, ?_, ?_⟩
  · intro hnone μ hμ
    have ho : o = none := by cases o <;> simp_all
    subst ho
    rcases hlog with rfl | ⟨μq, σq, -, hq, -, rfl⟩
    · exact signedBy_step e g hR d σ' j μ (hN rfl μ hμ)
    · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at hμ
      rcases hμ with hμ | hμ
      · exact signedBy_step e g hR d σ' j μ (hN rfl μ hμ)
      · rw [hμ]
        exact signedBy_of_req e g d σ' j μq hq
  · intro μ σ hfg
    cases o with
    | some c =>
      simp only [Option.some_or, Option.some.injEq] at hfg
      subst hfg
      rcases hlog with rfl | ⟨-, -, h, -⟩
      · exact hF μ σ rfl
      · exact absurd h (by simp)
    | none =>
      simp only [Option.none_or] at hfg
      obtain ⟨hver, hns, hne⟩ := forgery_facts e j g d σ' μ σ hfg
      refine ⟨hver, ?_⟩
      have hnot : μ ∉ log.map Prod.fst := fun h => hns (hN rfl μ h)
      rcases hlog with rfl | ⟨μq, σq, -, hq, -, rfl⟩
      · exact hnot
      · simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton, not_or]
        exact ⟨hnot, fun h => hne μq hq h.symm⟩

/-! ## The bound -/

variable (S)

open Classical in
/-- The output distribution of the game with bit `b` for the event that the final
state is fresh, has no pair of matching slots, and has a tested session with
peer `j`. -/
noncomputable def unmatchedDist (mode : FreshMode) (ns : ℕ) (b : Bool) (j : Pty)
    (A : AKEAdversary SP) : PMF Bool :=
  (PMF.uniformFintype (Pty → S.KR)).bind fun kr =>
  (PMF.uniformFintype (Fin ns → cg.S)).bind fun rs =>
  (PMF.uniformFintype cg.G).bind fun K =>
    (OracleAdv.run (oracle ns b kr rs K) (A (pkOf kr)) (GState.init SP)).map fun x =>
      decide (fresh mode x.2 = true ∧ (∀ i r, ¬ pairE i r x.2) ∧ peerOfTested x.2 = some j)

variable {S}

omit [DecidableEq Pty] [Inhabited Sig] [Inhabited SK] [Fintype Pty] in
theorem bind_apply_le {α β : Type} (p : PMF α) (f g : α → PMF β) (c : β)
    (h : ∀ a, f a c ≤ g a c) : (p.bind f) c ≤ (p.bind g) c := by
  simp only [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

/-- **The signature hop for party `j`.** For every adversary `A`, test bit `b` and
freshness mode, the probability that the final state of the game is fresh, has no
pair of matching slots, and has a tested session with peer `j` is at most the EUF-CMA
advantage of `sigReduction ns b j A`. -/
theorem sig_forgery_le (mode : FreshMode) (ns : ℕ) (b : Bool) (j : Pty)
    (A : AKEAdversary SP) :
    unmatchedDist S mode ns b j A true ≤
      eufcmaAdvantage S.toSigScheme (toEUFAdversary (sigReduction S ns b j A)) := by
  classical
  rw [eufcmaAdvantage_toEUFAdversary]
  unfold unmatchedDist eufDist
  conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update j, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm]
  refine bind_apply_le _ _ _ _ fun krj => ?_
  simp only [sigReduction, OracleAdv.run_rand, PMF.map_bind, Function.comp_def]
  refine bind_apply_le _ _ _ _ fun kr => ?_
  refine bind_apply_le _ _ _ _ fun rs => ?_
  refine bind_apply_le _ _ _ _ fun K => ?_
  set gE := gameEnv cg S ns b (Function.update kr j krj) rs K
  set bE := sigEnv S ns b j (S.keygen krj).1 kr rs K
  set B := A bE.pk
  have hpk : pkOf (P := SP) (Function.update kr j krj) = bE.pk :=
    funext fun p => pkOf_update j kr krj p
  set O := OracleAdv.simOracle (sigImpl S bE kr j) (signOracle S (S.keygen krj).2)
  -- the game side
  have hL : ((OracleAdv.run (oracle ns b (Function.update kr j krj) rs K)
      (A (pkOf (Function.update kr j krj))) (GState.init SP)).map fun x =>
        decide (fresh mode x.2 = true ∧ (∀ i r, ¬ pairE i r x.2) ∧
          peerOfTested x.2 = some j)) true ≤
      (OracleAdv.run O B ((GState.init SP, none), [])).toOuterMeasure
        {y | ∃ μ σ, y.2.1.2 = some (.forged μ σ)} := by
    rw [map_apply_true, hpk, funext₂ (oracle_eq_sdhOracle cg S ns b _ rs K)]
    refine le_trans ?_ (le_trans (run_fresh_unmatched_le gE
      (honestSign cg S (Function.update kr j krj)) j mode B) (le_of_eq ?_))
    · exact le_of_eq (congrArg _ (by ext x; simp))
    · have hreason := game_sig_reason_eq ns b j kr krj rs K B
      have e₁ := PMF.toOuterMeasure_map_apply (fun x : Bool × (GState SP × Option Rsn) =>
        x.2.2) (OracleAdv.run (OracleAdv.withReason (sdhOracle gE (honestSign cg S
          (Function.update kr j krj))) (reasonJ j)) B (GState.init SP, none))
        {o | ∃ μ σ, o = some (FReason.forged μ σ)}
      have e₂ := PMF.toOuterMeasure_map_apply (fun x : Bool × (GState SP × Option Rsn) =>
        x.2.2) (OracleAdv.run (sigProj bE kr j (S.keygen krj).2) B (GState.init SP, none))
        {o | ∃ μ σ, o = some (FReason.forged μ σ)}
      have hproj := OracleAdv.run_map_state O (sigProj bE kr j (S.keygen krj).2) Prod.fst
        (fun s d => by obtain ⟨s, log⟩ := s; exact simOracle_sigImpl_map bE kr j _ s log d) B
        ((GState.init SP, none), [])
      have e₃ := PMF.toOuterMeasure_map_apply (Prod.map id Prod.fst)
        (OracleAdv.run O B ((GState.init SP, none), []))
        {x : Bool × (GState SP × Option Rsn) | ∃ μ σ, x.2.2 = some (FReason.forged μ σ)}
      simp only at hproj
      rw [hproj] at e₃
      calc _ = _ := e₁.symm
        _ = _ := by rw [hreason]
        _ = _ := e₂
        _ = _ := e₃
        _ = _ := rfl
  refine le_trans hL ?_
  -- the reduction side
  rw [OracleAdv.run_bind, OracleAdv.run_simulate, PMF.bind_map]
  simp only [Function.comp_def, OracleAdv.run_ret]
  have hbp : ∀ (p : PMF (Bool × (GState SP × Option Rsn) × List (SigMsg Pty cg.G × Sig))),
      (p.bind fun x => PMF.pure (forgeryOut j x.2.1.2, x.2.2)) =
        p.map fun x => (forgeryOut j x.2.1.2, x.2.2) := fun p => PMF.bind_pure_comp _ p
  rw [hbp, PMF.map_comp, map_apply_true]
  refine toOuterMeasure_mono_support _ _ _ fun y hy hf => ?_
  have hinv : SigInv bE j y.2 := by
    refine OracleAdv.run_support_inv O (SigInv bE j) ?_ B _ ?_ y hy
    · intro s d y' hs hy'
      exact sigInv_step bE kr j _ s hs d y' hy'
    · exact ⟨reach_init bE.sh, fun _ μ hμ => by simp at hμ, fun μ σ h => by simp at h⟩
  obtain ⟨μ, σ, hμσ⟩ := hf
  obtain ⟨-, -, hF⟩ := hinv
  obtain ⟨hver, hnot⟩ := hF μ σ hμσ
  simp only [Set.mem_ofPred_eq, Function.comp_apply, hμσ, forgeryOut]
  simp only [bE, sigEnv, ite_true] at hver
  simp [hver, hnot]

end CatCrypt.Crypto.AKE.SignedDH

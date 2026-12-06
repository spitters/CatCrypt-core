/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.Spec
public import CatCryptCore.Crypto.PKINIT.ForgeSim

/-!
# PKINIT up to forgery of the client and the KDC signatures

**The signature hop** (G1 → G2 of the PKINIT game sequence). The real game `pkinitRealGameK
lazyKDF A` and the filtered game `pkinitFiltGameK lazyKDF A` of `Spec.lean` differ at two
transitions: a KDC session accepts an AuthPack whose client signature verifies under the client
key of its uncorrupted peer `q` while `q` did not sign it (`BadC`), and a client session accepts a
KDCDHKeyInfo whose KDC signature verifies under the KDC key of its uncorrupted peer `q` while `q`
did not sign it (`BadK`).

**The forgers.** `pkinitCliForgeRed A p B` runs the oracle adversary `B` against the filtered game
with the EUF-CMA challenge key in place of the client key of `p`, signs the AuthPacks of `p` by
the signing oracle, and outputs the first AuthPack and signature of a `BadC` transition at `p`.
`pkinitKdcForgeRed A p B` does the same for the KDC key of `p`, the KDCDHKeyInfos of `p` and the
`BadK` transitions. Each is an instance of the forger of a key slot of
`CatCrypt.Crypto.PKINIT.ForgeSim` (`simC`, `simK`).

## Main definitions

* `PeerIn`, `PeersIn`: the events and the oracle adversaries that start sessions only with peers
  of a finite set.
* `forgeStepC`, `forgeryC`, `pkinitCliForgeRed`, `simC`: the forger of a client key.
* `forgeStepK`, `forgeryK`, `pkinitKdcForgeRed`, `simK`: the forger of a KDC key.
* `pkinitSigBound`: the bound of the signatures.

## Main results

* `flagC_le_eufcma`, `flagK_le_eufcma`: a forbidden acceptance under `p` is a forgery against the
  client or the KDC key of `p`.
* `real_eq_filt`: the real and the filtered game agree off the forbidden acceptances.
* `advantage_real_filt_le`: the advantage between the real and the filtered game is at most the
  sum over the parties of the EUF-CMA advantages of the client and the KDC forgers.
* `advantage_real_filt_le_sigBound`: the same bound as `pkinitSigBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF)
open CatCrypt.Crypto.AKE.X3DHSquareSigned (stopRed run_flagWhen_le_of_inv_on
  run_flagWhen_union_le)
open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt)
open scoped ENNReal

/-! ## Adversaries naming parties of a finite set -/

section Peers

variable {W N Tm M VK SK Sig Sec Ct : Type}

/-- The events that start sessions only with peers of `P`. -/
def PeerIn (P : Finset PartyId) : POEv W N Tm M Sig Ct → Prop
  | .inl (.newSession _ _ peer _) => peer ∈ P
  | _ => True

/-- `PeersIn P B`: on every path, the oracle adversary `B` starts sessions only with peers of
`P`. -/
def PeersIn {α : Type} (P : Finset PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) α) : Prop :=
  AllQ (PeerIn P) B

end Peers

/-! ## The forger of a client key -/

section ForgerC

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- A client signing key of `A`: the key generation at some coins. -/
noncomputable def skDummyC : SK :=
  (A.sigC.keygen (Classical.arbitrary A.sigC.KR)).2

/-- The step of the filtered protocol run by the forger of the client `p` with the key pair
`(pk, skDummyC A)` in place of the client key pair of `p`, which is removed afterwards. -/
noncomputable def genC (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) :
    OracleAdv M Sig (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  .rand (filtO A (modC p (some (pk, skDummyC A)) s) e) fun y => .ret (y.1, modC p none y.2)

/-- The AS-REQ of the client session `x` with the record `r` and `ctime = t`, its AuthPack
signed by a query to the signing oracle. -/
noncomputable def asReqQ (s : PRSt S W N Tm M VK SK Sec) (x : Inst) (r : Rec Sec) (t : Tm) :
    OracleAdv M Sig (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  .rand (PMF.uniformFintype S) fun xs => .rand (PMF.uniformFintype N) fun n1 =>
    .rand (PMF.uniformFintype N) fun n2 =>
      .query (A.authPack t n2 (A.cksum (A.body x.1 x.2 r.peer n1)) (A.pub xs)) fun σ =>
        .ret (Sum.inr (.req (some (n1, n2, A.pub xs, σ))),
          { s with
            cli := Function.update s.cli x (some (xs, n1, n2,
              A.asReq (A.body x.1 x.2 r.peer n1)
                (A.authPack t n2 (A.cksum (A.body x.1 x.2 r.peer n1)) (A.pub xs)) σ))
            logC := Function.update s.logC x.2
              (A.authPack t n2 (A.cksum (A.body x.1 x.2 r.peer n1)) (A.pub xs) :: s.logC x.2) })

/-- **A step of the filtered world simulated by the forger of the client `p`** with the
challenge key `pk`: the AuthPack of a client session of `p` is signed by a query to the signing
oracle; every other event is `genC`. -/
noncomputable def forgeStepC (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) :
    OracleAdv M Sig (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  match e with
  | .inr (.asReq sid q t) =>
    match s.st.recs (sid, q) with
    | some r =>
      if q = p ∧ r.role = .initiator ∧ r.key.isNone ∧ (s.cli (sid, q)).isNone then
        asReqQ A s (sid, q) r t
      else genC A p pk s e
    | none => genC A p pk s e
  | _ => genC A p pk s e

/-- The forgery found at a step: an AuthPack and a client signature that verifies under `pk`,
delivered to a KDC session with peer `p`, `p` not corrupt, on an AuthPack that `p` did not
sign. -/
def forgeryC (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec) :
    POEv W N Tm M Sig Ct → Option (M × Sig)
  | .inr (.kdcRecv sid pid t n1 n2 X σ) =>
    match s.st.recs (sid, pid) with
    | some r =>
      if r.role = .responder ∧ r.key.isNone ∧ (s.ak (sid, pid)).isNone ∧ r.peer = p ∧
          A.sigC.verify pk (A.authPack t n2 (A.cksum (A.body sid p pid n1)) X) σ = true ∧
          s.st.corrupt p = false ∧ A.authPack t n2 (A.cksum (A.body sid p pid n1)) X ∉ s.logC p then
        some (A.authPack t n2 (A.cksum (A.body sid p pid n1)) X, σ)
      else none
    | none => none
  | _ => none

/-- The signing log of the forger of the client `p` after a step from `s` at `e` with answer
`x.1`: the AuthPack of a client session of `p` is appended to `L`. -/
def logNextC (p : PartyId) (s : PRSt S W N Tm M VK SK Sec) (L : List (M × Sig))
    (e : POEv W N Tm M Sig Ct) (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :
    List (M × Sig) :=
  match e, x.1 with
  | .inr (.asReq sid q t), .inr (.req (some (n1, n2, X, σ))) =>
    match s.st.recs (sid, q) with
    | some r =>
      if q = p ∧ r.role = .initiator ∧ r.key.isNone ∧ (s.cli (sid, q)).isNone then
        L ++ [(A.authPack t n2 (A.cksum (A.body sid p r.peer n1)) X, σ)]
      else L
    | none => L
  | _, _ => L

/-- **The forger of the client `p`** against the client signature scheme of `A`, for the oracle
adversary `B` of the real protocol: on the verification key `pk` it runs `B` against the
simulated filtered world from the initial state and stops at the first forgery; without a
forgery it asks the signing oracle at a fixed message and outputs the answer. -/
noncomputable def pkinitCliForgeRed (p : PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) (pk : VK) :
    OracleAdv M Sig (M × Sig) :=
  stopRed (forgeStepC A p pk) (forgeryC A p pk)
    (.query (A.body 0 0 0 (Classical.arbitrary N)) fun σ =>
      .ret (A.body 0 0 0 (Classical.arbitrary N), σ))
    B (pInitK lazyKDF)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The gate of `asReq` as the condition of `asReqStep`. -/
theorem asReqGate_iff {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec)
    (hr : s.st.recs x = some r) :
    AsReqGate s x ↔ r.role = .initiator ∧ r.key.isNone = true ∧ (s.cli x).isNone = true := by
  simp [AsReqGate, hr, Option.isNone_iff_eq_none]

/-- Off the signing of `p`, the forger runs `genC`. -/
theorem forgeStepC_of_not_signC (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (he : ¬ SignC p s e) :
    forgeStepC A p pk s e = genC A p pk s e := by
  rcases e with h | a
  · rfl
  cases a with
  | asReq sid q t =>
    simp only [forgeStepC]
    rcases hr : s.st.recs (sid, q) with _ | r
    · rfl
    simp only
    split_ifs with hc
    · obtain ⟨rfl, hg⟩ := hc
      exact absurd ⟨rfl, (asReqGate_iff s _ r hr).mpr hg⟩ he
    · rfl
  | _ => rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- Off the signing of `p`, the log of the forger is unchanged. -/
theorem logNextC_of_not_signC (p : PartyId) (s : PRSt S W N Tm M VK SK Sec)
    (L : List (M × Sig)) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) (he : ¬ SignC p s e) :
    logNextC A p s L e x = L := by
  unfold logNextC
  split
  · rename_i sid q t n1 n2 X σ _ _
    split
    · rename_i r hr
      split_ifs with hc
      · obtain ⟨rfl, hg⟩ := hc
        exact absurd ⟨rfl, (asReqGate_iff s _ r hr).mpr hg⟩ he
      · rfl
    · rfl
  · rfl

/-- **The forger simulates the filtered world.** From a state without a client key pair for
`p`, at an event other than an unrefused `corrupt p`, the step of the forger against the signing
oracle of `sk` is the step of the filtered world with the key pair `(pk, sk)` in place for `p`,
the key pair removed afterwards, and the signing log extended by `logNextC`. -/
theorem run_forgeStepC (p : PartyId) (pk : VK) (sk : SK) (t : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (L : List (M × Sig)) (hk : t.ltC p = none)
    (he : ¬ (e = .inr (.corrupt p) ∧ Pending t p = false)) :
    OracleAdv.run (signOracle A.sigC sk) (forgeStepC A p pk t e) L =
      (filtO A (modC p (some (pk, sk)) t) e).map fun x =>
        ((x.1, modC p none x.2), logNextC A p t L e x) := by
  by_cases hS : SignC p t e
  · rcases e with h | a
    · exact hS.elim
    cases a with
    | asReq sid q tm =>
      obtain ⟨rfl, r, hr, h1, h2, h3⟩ := hS
      have hg : r.role = .initiator ∧ r.key.isNone = true ∧ (t.cli (sid, q)).isNone = true :=
        (asReqGate_iff t _ r hr).mp ⟨r, hr, h1, h2, h3⟩
      simp only [forgeStepC, hr, hg, and_self, ↓reduceIte, filtO, pkinitFiltGameK, pkinitGameK,
        realAdvK, asReqStep, modC_fields]
      rw [ltCAt_of_some A _ q (pk, sk) (modC_ltC_self _ _ _)]
      simp only [asReqQ, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, signOracle,
        PMF.pure_bind, PMF.map_bind, PMF.bind_map]
      congr 1
      funext xs
      congr 1
      funext n1
      congr 1
      funext n2
      rw [PMF.map_comp, PMF.map_comp, ← PMF.bind_pure_comp]
      congr 1
      funext σ
      simp only [Function.comp_apply, logNextC, hr, hg, and_self, ↓reduceIte]
      simp [modC, ← hk]
    | corrupt q =>
      obtain ⟨rfl, hP⟩ := hS
      exact absurd ⟨rfl, hP⟩ he
    | _ => exact hS.elim
  · rw [forgeStepC_of_not_signC A p pk t e hS]
    have hm : modC p (some (pk, sk)) t =
        modC p (some (pk, sk)) (modC p (some (pk, skDummyC A)) t) := by simp
    rw [hm, filtO_modC A (modC p (some (pk, skDummyC A)) t) p (some (pk, sk)) e
      (Or.inr ⟨(pk, skDummyC A), (pk, sk), modC_ltC_self _ _ _, rfl, rfl, hS⟩), PMF.map_comp]
    simp only [genC, OracleAdv.run_rand, OracleAdv.run_ret]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext y
    simp [logNextC_of_not_signC A p t L e _ hS]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- A forgery found at a step is an AuthPack that `p` did not sign, with a client signature that
verifies under `pk`, delivered by a `kdcRecv`. -/
theorem forgeryC_some (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (f : M × Sig) (h : forgeryC A p pk s e = some f) :
    (∃ sid pid t n1 n2 X σ, e = .inr (.kdcRecv sid pid t n1 n2 X σ)) ∧
      A.sigC.verify pk f.1 f.2 = true ∧ f.1 ∉ s.logC p := by
  rcases e with h' | a
  · simp [forgeryC] at h
  cases a with
  | kdcRecv sid pid t n1 n2 X σ =>
    simp only [forgeryC] at h
    split at h
    · split_ifs at h with hc
      cases h
      exact ⟨⟨sid, pid, t, n1, n2, X, σ, rfl⟩, hc.2.2.2.2.1, hc.2.2.2.2.2.2⟩
    · cases h
  | _ => simp [forgeryC] at h

/-- A forbidden acceptance at `p` from a state with the client key pair `(pk, sk)` of `p` is a
forgery found by the forger. -/
theorem forgeryC_of_badC (p : PartyId) (pk : VK) (sk : SK) (t : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A (modC p (some (pk, sk)) t) e).support)
    (h : BadC A p (modC p (some (pk, sk)) t) e x) : forgeryC A p pk t e ≠ none := by
  obtain ⟨sid, pid, tm, n1, n2, X, σ, kp, rfl, ⟨r, hr, h1, h2, h3, h4⟩, hlt, hv, hc, hn⟩ := h
  have hkp : kp = (pk, sk) := by
    have := filtO_ltC A _ _ x hx p (pk, sk) (modC_ltC_self _ _ _)
    rw [hlt] at this
    exact Option.some.inj this
  subst hkp
  simp only [modC_fields] at hr h3 hc hn
  simp [forgeryC, hr, h1, h2, h3, h4, hv, hc, hn]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- At a step with a forgery, the log of the forger is unchanged. -/
theorem logNextC_of_forgeryC (p : PartyId) (s : PRSt S W N Tm M VK SK Sec)
    (L : List (M × Sig)) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (he : ∃ sid pid t n1 n2 X σ, e = .inr (.kdcRecv sid pid t n1 n2 X σ)) :
    logNextC A p s L e x = L := by
  obtain ⟨sid, pid, t, n1, n2, X, σ, rfl⟩ := he
  rfl

/-- **The signing log of the forger stays inside the log of `p`.** -/
theorem logNextC_mem (p : PartyId) (pk : VK) (sk : SK) (t : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (L : List (M × Sig)) (hL : ∀ y ∈ L, y.1 ∈ t.logC p)
    (he : ¬ (e = .inr (.corrupt p) ∧ Pending t p = false))
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A (modC p (some (pk, sk)) t) e).support) :
    ∀ y ∈ logNextC A p t L e x, y.1 ∈ x.2.logC p := by
  have hgrow : ∀ m, m ∈ t.logC p → m ∈ x.2.logC p := by
    intro m hm
    rcases filtO_support A _ e x hx with hg | ⟨-, -, -, -, -, -, -, -, hlog, -⟩
    · exact hg.2.2.1 p m hm
    · rw [hlog]
      exact hm
  by_cases hS : SignC p t e
  · rcases e with h | a
    · exact hS.elim
    cases a with
    | asReq sid q tm =>
      obtain ⟨rfl, r, hr, h1, h2, h3⟩ := hS
      have hg : r.role = .initiator ∧ r.key.isNone = true ∧ (t.cli (sid, q)).isNone = true :=
        (asReqGate_iff t _ r hr).mp ⟨r, hr, h1, h2, h3⟩
      simp only [filtO, pkinitFiltGameK, pkinitGameK, realAdvK, asReqStep, modC_fields, hr, hg,
        and_self, ↓reduceIte] at hx
      rw [ltCAt_of_some A _ q (pk, sk) (modC_ltC_self _ _ _)] at hx
      simp only [PMF.pure_bind, PMF.support_map, PMF.support_bind, Set.mem_iUnion,
        Set.mem_image] at hx
      obtain ⟨_, ⟨xs, -, n1, -, n2, -, σ, -, rfl⟩, rfl⟩ := hx
      intro z hz
      simp only [logNextC, hr, hg, and_self, ↓reduceIte, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with hz | rfl
      · simp [hL z hz]
      · simp
    | corrupt q =>
      obtain ⟨rfl, hP⟩ := hS
      exact absurd ⟨rfl, hP⟩ he
    | _ => exact hS.elim
  · rw [logNextC_of_not_signC A p t L e x hS]
    exact fun y hy => hgrow _ (hL y hy)

/-- After an unrefused corruption of `p`, `p` is corrupt and the step is no forbidden
acceptance at `p`. -/
theorem corrupt_deadC (p : PartyId) (t : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (he : e = .inr (.corrupt p) ∧ Pending t p = false)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A t e).support) : ¬ BadC A p t e x ∧ x.2.st.corrupt p = true := by
  obtain ⟨rfl, hP⟩ := he
  refine ⟨?_, ?_⟩
  · rintro ⟨sid, pid, tm, n1, n2, X, σ, kp, h, -⟩
    cases h
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, realAdvK, corruptK, hP,
      Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image, PMF.support_bind,
      Set.mem_iUnion] at hx
    obtain ⟨_, ⟨c, -, _, -, rfl⟩, rfl⟩ := hx
    simp [corruptStep]

/-- **The forger simulation of the client key of `p`.** -/
noncomputable def simC (p : PartyId) : ForgeSim A.sigC (filtO A) where
  get s := s.ltC p
  set v s := modC p v s
  bad := BadC A p
  signed s m := m ∈ s.logC p
  cor s d := d = .inr (.corrupt p) ∧ Pending s p = false
  dead s := s.st.corrupt p = true
  trig := TrigC p
  step := forgeStepC A p
  forgery := forgeryC A p
  logNext _ := logNextC A p
  get_set v s := modC_ltC_self s p v
  set_set v w s := modC_modC s p v w
  set_get s := modC_eq_self s p
  keep s d x hx v h := filtO_ltC A s d x hx p v h
  run_step pk sk t d L hk hc := run_forgeStepC A p pk sk t d L hk hc
  forgery_of_bad pk sk t d x hx h := forgeryC_of_badC A p pk sk t d x hx h
  forgery_some pk t d f h := (forgeryC_some A p pk t d f h).2
  logNext_forgery pk t d f L x h := logNextC_of_forgeryC A p t L d x
    (forgeryC_some A p pk t d f h).1
  logNext_signed pk sk t d L hL hc x hx := logNextC_mem A p pk sk t d L hL hc x hx
  cor_dead pk sk t d hc x hx := corrupt_deadC A p (modC p (some (pk, sk)) t) d hc x hx
  dead_step s d hs x hx := by
    refine ⟨fun h => ?_, filtO_corrupt A s d x hx p hs⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := h
    rw [hs] at hc
    cases hc
  trig_draw s d hk ht := filtO_triggerC A s p d hk ht
  set_comm k s d _ ht := filtO_modC A s p (some k) d (Or.inl ht)
  get_of_not_trig s d hk ht x hx := by
    have h := filtO_modC A s p (s.ltC p) d (Or.inl ht)
    rw [modC_eq_self] at h
    rw [h, PMF.support_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simpa using hk
  trig_of_bad s d x h := by
    obtain ⟨sid, pid, tm, n1, n2, X, σ, kp, rfl, hg, -⟩ := h
    exact hg
  bad_set v s d x := Iff.rfl

open Classical in
/-- **A forbidden acceptance under the client `p` is a forgery.** -/
theorem flagC_le_eufcma (p : PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (BadC A p) (filtO A)) B
        (pInitK lazyKDF, false)).toOuterMeasure {y | y.2.2 = true} ≤
      eufcmaAdvantage A.sigC.toSigScheme (toEUFAdversary (pkinitCliForgeRed A p B)) :=
  (simC A p).flag_le_eufcma _ B (pInitK lazyKDF) rfl

end ForgerC

/-! ## The forger of a KDC key -/

section ForgerK

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- A KDC signing key of `A`: the key generation at some coins. -/
noncomputable def skDummyK : SK :=
  (A.sigK.keygen (Classical.arbitrary A.sigK.KR)).2

/-- The step of the filtered protocol run by the forger of the KDC `p` with the key pair
`(pk, skDummyK A)` in place of the KDC key pair of `p`, which is removed afterwards. -/
noncomputable def genK (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) :
    OracleAdv M Sig (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  .rand (filtO A (modK p (some (pk, skDummyK A)) s) e) fun y => .ret (y.1, modK p none y.2)

/-- The answer of an accepting KDC session `x` with peer record `r`, its KDCDHKeyInfo signed by
a query to the signing oracle. -/
noncomputable def kdcAnsQ (s : PRSt S W N Tm M VK SK Sec) (x : Inst) (r : Rec Sec) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) :
    OracleAdv M Sig (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  .rand (PMF.uniformFintype S) fun y => .query (A.dhKeyInfo (A.pub y) n2) fun σk =>
    .rand ((roAt s.ro (kdfIn A r.peer x.2
        (A.asReq (A.body x.1 r.peer x.2 n1)
          (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ)
        (A.asRep (A.dhKeyInfo (A.pub y) n2) σk) (A.dh y X))).bind fun rk =>
      (PMF.uniformFintype Sec).bind fun a => (A.encDist rk.1 (a, n1, x.2)).map fun ct =>
        ((Sum.inr (.rep (some (A.pub y, σk, ct))) : POOut W N VK SK Sig Sec Ct),
          setKeyAK (signedK { s with
            cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) } x.2
            (A.dhKeyInfo (A.pub y) n2)) x a rk.2)) .ret

/-- **A step of the filtered world simulated by the forger of the KDC `p`** with the challenge
key `pk`: the KDCDHKeyInfo of an accepting KDC session of `p` is signed by a query to the
signing oracle; every other event is `genK`. -/
noncomputable def forgeStepK (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) :
    OracleAdv M Sig (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  match e with
  | .inr (.kdcRecv sid q t n1 n2 X σ) =>
    match s.st.recs (sid, q) with
    | some r =>
      if q = p ∧ r.role = .responder ∧ r.key.isNone ∧ (s.ak (sid, q)).isNone then
        .rand (kdcCheck A true s (sid, q) r t n1 n2 X σ) fun c =>
          if c.1 then kdcAnsQ A c.2 (sid, q) r t n1 n2 X σ else .ret (Sum.inr (.rep none), c.2)
      else genK A p pk s e
    | none => genK A p pk s e
  | _ => genK A p pk s e

/-- The forgery found at a step: a KDCDHKeyInfo and a KDC signature that verifies under `pk`,
delivered to a client session with peer `p`, `p` not corrupt, on a KDCDHKeyInfo that `p` did not
sign. -/
def forgeryK (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec) :
    POEv W N Tm M Sig Ct → Option (M × Sig)
  | .inr (.cliRecv sid pid Y σ _) =>
    match s.st.recs (sid, pid), s.cli (sid, pid) with
    | some r, some c =>
      if r.role = .initiator ∧ r.key.isNone ∧ r.peer = p ∧
          A.sigK.verify pk (A.dhKeyInfo Y c.2.2.1) σ = true ∧ s.st.corrupt p = false ∧
          A.dhKeyInfo Y c.2.2.1 ∉ s.logK p then
        some (A.dhKeyInfo Y c.2.2.1, σ)
      else none
    | _, _ => none
  | _ => none

/-- The signing log of the forger of the KDC `p` after a step from `s` at `e` with answer
`x.1`: the KDCDHKeyInfo of an accepting KDC session of `p` is appended to `L`. -/
def logNextK (p : PartyId) (s : PRSt S W N Tm M VK SK Sec) (L : List (M × Sig))
    (e : POEv W N Tm M Sig Ct) (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :
    List (M × Sig) :=
  match e, x.1 with
  | .inr (.kdcRecv sid q _ _ n2 _ _), .inr (.rep (some (Y, σk, _))) =>
    match s.st.recs (sid, q) with
    | some r =>
      if q = p ∧ r.role = .responder ∧ r.key.isNone ∧ (s.ak (sid, q)).isNone then
        L ++ [(A.dhKeyInfo Y n2, σk)]
      else L
    | none => L
  | _, _ => L

/-- **The forger of the KDC `p`** against the KDC signature scheme of `A`, for the oracle
adversary `B` of the real protocol: on the verification key `pk` it runs `B` against the
simulated filtered world from the initial state and stops at the first forgery; without a
forgery it asks the signing oracle at a fixed message and outputs the answer. -/
noncomputable def pkinitKdcForgeRed (p : PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) (pk : VK) :
    OracleAdv M Sig (M × Sig) :=
  stopRed (forgeStepK A p pk) (forgeryK A p pk)
    (.query (A.body 0 0 0 (Classical.arbitrary N)) fun σ =>
      .ret (A.body 0 0 0 (Classical.arbitrary N), σ))
    B (pInitK lazyKDF)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The gate of `kdcRecv` as the condition of `kdcRecvK`. -/
theorem kdcGate_iff {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec)
    (hr : s.st.recs x = some r) :
    KdcGate s x ↔ r.role = .responder ∧ r.key.isNone = true ∧ (s.ak x).isNone = true := by
  simp [KdcGate, hr, Option.isNone_iff_eq_none]

/-- Off the signing of `p`, the forger runs `genK`. -/
theorem forgeStepK_of_not_signK (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (he : ¬ SignK p s e) :
    forgeStepK A p pk s e = genK A p pk s e := by
  rcases e with h | a
  · rfl
  cases a with
  | kdcRecv sid q t n1 n2 X σ =>
    simp only [forgeStepK]
    rcases hr : s.st.recs (sid, q) with _ | r
    · rfl
    simp only
    split_ifs with hc
    · obtain ⟨rfl, hg⟩ := hc
      exact absurd ⟨rfl, (kdcGate_iff s _ r hr).mpr hg⟩ he
    · rfl
  | _ => rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- Off the signing of `p`, the log of the forger is unchanged. -/
theorem logNextK_of_not_signK (p : PartyId) (s : PRSt S W N Tm M VK SK Sec)
    (L : List (M × Sig)) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) (he : ¬ SignK p s e) :
    logNextK A p s L e x = L := by
  unfold logNextK
  split
  · split
    · rename_i r hr
      split_ifs with hc
      · obtain ⟨rfl, hg⟩ := hc
        exact absurd ⟨rfl, (kdcGate_iff s _ r hr).mpr hg⟩ he
      · rfl
    · rfl
  · rfl

/-- **The forger simulates the filtered world.** From a state without a KDC key pair for `p`,
at an event other than an unrefused `corrupt p`, the step of the forger against the signing
oracle of `sk` is the step of the filtered world with the key pair `(pk, sk)` in place for `p`,
the key pair removed afterwards, and the signing log extended by `logNextK`. -/
theorem run_forgeStepK (p : PartyId) (pk : VK) (sk : SK) (t : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (L : List (M × Sig)) (hk : t.ltK p = none)
    (he : ¬ (e = .inr (.corrupt p) ∧ Pending t p = false)) :
    OracleAdv.run (signOracle A.sigK sk) (forgeStepK A p pk t e) L =
      (filtO A (modK p (some (pk, sk)) t) e).map fun x =>
        ((x.1, modK p none x.2), logNextK A p t L e x) := by
  by_cases hS : SignK p t e
  · rcases e with h | a
    · exact hS.elim
    cases a with
    | kdcRecv sid q tm n1 n2 X σ =>
      obtain ⟨rfl, r, hr, h1, h2, h3⟩ := hS
      have hg : r.role = .responder ∧ r.key.isNone = true ∧ (t.ak (sid, q)).isNone = true :=
        (kdcGate_iff t _ r hr).mp ⟨r, hr, h1, h2, h3⟩
      simp only [forgeStepK, hr, hg, and_self, ↓reduceIte, filtO, pkinitFiltGameK, pkinitGameK,
        realAdvK, kdcRecvK, modK_fields]
      rw [kdcCheck_modK, PMF.bind_map]
      simp only [OracleAdv.run_rand, PMF.map_bind]
      refine PMF.bind_congr_support _ _ _ fun c hc => ?_
      have hck : c.2.ltK q = none := by
        simp only [kdcCheck, PMF.support_map, Set.mem_image] at hc
        obtain ⟨l, hl, rfl⟩ := hc
        rw [(ltCAt_support A t _ l hl).1]
        exact hk
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
      rw [ltKAt_of_some A _ q (pk, sk) (modK_ltK_self _ _ _), PMF.pure_bind]
      split_ifs with hc1
      · simp only [kdcAnsQ, kdcAnswer]
        rw [ltKAt_of_some A _ q (pk, sk) (by simp [modK])]
        simp only [OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, signOracle,
          PMF.pure_bind, PMF.map_bind, PMF.bind_map, lazyKDF]
        congr 1
        funext y
        congr 1
        funext σk
        simp only [Function.comp_apply, PMF.bind_bind, modK_fields]
        congr 1
        funext rk
        congr 1
        funext a
        rw [PMF.map_comp, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
        congr 1
        funext ct
        simp [logNextK, hr, h1, h2, h3, modK, ← hck, setKeyAK, signedK]
      · simp only [OracleAdv.run_ret, PMF.pure_map, logNextK]
        simp [modK, ← hck]
    | corrupt q =>
      obtain ⟨rfl, hP⟩ := hS
      exact absurd ⟨rfl, hP⟩ he
    | _ => exact hS.elim
  · rw [forgeStepK_of_not_signK A p pk t e hS]
    have hm : modK p (some (pk, sk)) t =
        modK p (some (pk, sk)) (modK p (some (pk, skDummyK A)) t) := by simp
    rw [hm, filtO_modK A (modK p (some (pk, skDummyK A)) t) p (some (pk, sk)) e
      (Or.inr ⟨(pk, skDummyK A), (pk, sk), modK_ltK_self _ _ _, rfl, rfl, hS⟩), PMF.map_comp]
    simp only [genK, OracleAdv.run_rand, OracleAdv.run_ret]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext y
    simp [logNextK_of_not_signK A p t L e _ hS]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- An entry of the signing log of the forger of the KDC `p` is an entry of `L` or the
KDCDHKeyInfo and KDC signature answered by a KDC session of `p` at the step. -/
theorem mem_logNextK (p : PartyId) (s : PRSt S W N Tm M VK SK Sec) (L : List (M × Sig))
    (e : POEv W N Tm M Sig Ct) (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (z : M × Sig) (h : z ∈ logNextK A p s L e x) :
    z ∈ L ∨ ∃ sid t n1 n2 X σ Y ct, e = .inr (.kdcRecv sid p t n1 n2 X σ) ∧
      x.1 = .inr (.rep (some (Y, z.2, ct))) ∧ z.1 = A.dhKeyInfo Y n2 := by
  unfold logNextK at h
  split at h
  · split at h
    · split_ifs at h with hc
      · rw [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact Or.inl h
        · obtain ⟨rfl, -⟩ := hc
          grind
      · exact Or.inl h
    · exact Or.inl h
  · exact Or.inl h

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W] in
/-- A KDCDHKeyInfo answered by a KDC session is in the log of the KDC. -/
theorem kdcRecvK_signed {T : Type} (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ (kdcRecvK κ A filt s x t n1 n2 X σ).support) (Y : W) (σk : Sig) (ct : Ct)
    (h : y.1 = .rep (some (Y, σk, ct))) : A.dhKeyInfo Y n2 ∈ y.2.logK x.2 := by
  unfold kdcRecvK at hy
  split at hy
  · split_ifs at hy
    · simp only [PMF.mem_support_bind_iff] at hy
      obtain ⟨c, -, l, -, hy⟩ := hy
      split_ifs at hy
      · simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
        obtain ⟨l', -, y', -, σk', -, rk, -, a, -, ct', -, rfl⟩ := hy
        simp only [POut.rep.injEq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -⟩ := h
        simp [setKeyAK, signedK]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        cases h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      cases h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    cases h

/-- **The signing log of the forger stays inside the log of `p`.** -/
theorem logNextK_mem (p : PartyId) (pk : VK) (sk : SK) (t : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (L : List (M × Sig)) (hL : ∀ y ∈ L, y.1 ∈ t.logK p)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A (modK p (some (pk, sk)) t) e).support) :
    ∀ y ∈ logNextK A p t L e x, y.1 ∈ x.2.logK p := by
  intro z hz
  rcases mem_logNextK A p t L e x z hz with h | ⟨sid, tm, n1, n2, X, σ, Y, ct, rfl, hx1, hz1⟩
  · rcases filtO_support A _ _ x hx with hg | ⟨-, -, -, -, -, -, -, -, -, hlog⟩
    · exact hg.2.2.2.1 p _ (hL z h)
    · rw [hlog]
      exact hL z h
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, realAdvK, PMF.support_map,
      Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [Sum.inr.injEq] at hx1
    rw [hz1]
    exact kdcRecvK_signed A _ true _ (sid, p) tm n1 n2 X σ y hy Y z.2 ct hx1

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- A forgery found at a step is a KDCDHKeyInfo that `p` did not sign, with a KDC signature
that verifies under `pk`, delivered by a `cliRecv`. -/
theorem forgeryK_some (p : PartyId) (pk : VK) (s : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (f : M × Sig) (h : forgeryK A p pk s e = some f) :
    (∃ sid pid Y σ ct, e = .inr (.cliRecv sid pid Y σ ct)) ∧
      A.sigK.verify pk f.1 f.2 = true ∧ f.1 ∉ s.logK p := by
  rcases e with h' | a
  · simp [forgeryK] at h
  cases a with
  | cliRecv sid pid Y σ ct =>
    simp only [forgeryK] at h
    split at h
    · split_ifs at h with hc
      cases h
      exact ⟨⟨sid, pid, Y, σ, ct, rfl⟩, hc.2.2.2.1, hc.2.2.2.2.2⟩
    · cases h
  | _ => simp [forgeryK] at h

/-- A forbidden acceptance at `p` from a state with the KDC key pair `(pk, sk)` of `p` is a
forgery found by the forger. -/
theorem forgeryK_of_badK (p : PartyId) (pk : VK) (sk : SK) (t : PRSt S W N Tm M VK SK Sec)
    (e : POEv W N Tm M Sig Ct) (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A (modK p (some (pk, sk)) t) e).support)
    (h : BadK A p (modK p (some (pk, sk)) t) e x) : forgeryK A p pk t e ≠ none := by
  obtain ⟨sid, pid, Y, σ, ct, r, c, kp, rfl, hr, hc, h1, h2, h3, hlt, hv, hco, hn⟩ := h
  have hkp : kp = (pk, sk) := by
    have := filtO_ltK A _ _ x hx p (pk, sk) (modK_ltK_self _ _ _)
    rw [hlt] at this
    exact Option.some.inj this
  subst hkp
  simp only [modK_fields] at hr hc hco hn
  simp [forgeryK, hr, hc, h1, h2, h3, hv, hco, hn]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- At a step with a forgery, the log of the forger is unchanged. -/
theorem logNextK_of_forgeryK (p : PartyId) (s : PRSt S W N Tm M VK SK Sec)
    (L : List (M × Sig)) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (he : ∃ sid pid Y σ ct, e = .inr (.cliRecv sid pid Y σ ct)) :
    logNextK A p s L e x = L := by
  obtain ⟨sid, pid, Y, σ, ct, rfl⟩ := he
  rfl

/-- After an unrefused corruption of `p`, `p` is corrupt and the step is no forbidden
acceptance at `p`. -/
theorem corrupt_deadK (p : PartyId) (t : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (he : e = .inr (.corrupt p) ∧ Pending t p = false)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A t e).support) : ¬ BadK A p t e x ∧ x.2.st.corrupt p = true := by
  obtain ⟨rfl, hP⟩ := he
  refine ⟨?_, ?_⟩
  · rintro ⟨sid, pid, Y, σ, ct, r, c, kp, h, -⟩
    cases h
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, realAdvK, corruptK, hP,
      Bool.false_eq_true, ↓reduceIte, PMF.support_map, Set.mem_image, PMF.support_bind,
      Set.mem_iUnion] at hx
    obtain ⟨_, ⟨c, -, _, -, rfl⟩, rfl⟩ := hx
    simp [corruptStep]

/-- **The forger simulation of the KDC key of `p`.** -/
noncomputable def simK (p : PartyId) : ForgeSim A.sigK (filtO A) where
  get s := s.ltK p
  set v s := modK p v s
  bad := BadK A p
  signed s m := m ∈ s.logK p
  cor s d := d = .inr (.corrupt p) ∧ Pending s p = false
  dead s := s.st.corrupt p = true
  trig := TrigK p
  step := forgeStepK A p
  forgery := forgeryK A p
  logNext _ := logNextK A p
  get_set v s := modK_ltK_self s p v
  set_set v w s := modK_modK s p v w
  set_get s := modK_eq_self s p
  keep s d x hx v h := filtO_ltK A s d x hx p v h
  run_step pk sk t d L hk hc := run_forgeStepK A p pk sk t d L hk hc
  forgery_of_bad pk sk t d x hx h := forgeryK_of_badK A p pk sk t d x hx h
  forgery_some pk t d f h := (forgeryK_some A p pk t d f h).2
  logNext_forgery pk t d f L x h := logNextK_of_forgeryK A p t L d x
    (forgeryK_some A p pk t d f h).1
  logNext_signed pk sk t d L hL _ x hx := logNextK_mem A p pk sk t d L hL x hx
  cor_dead pk sk t d hc x hx := corrupt_deadK A p (modK p (some (pk, sk)) t) d hc x hx
  dead_step s d hs x hx := by
    refine ⟨fun h => ?_, filtO_corrupt A s d x hx p hs⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := h
    rw [hs] at hc
    cases hc
  trig_draw s d hk ht := filtO_triggerK A s p d hk ht
  set_comm k s d _ ht := filtO_modK A s p (some k) d (Or.inl ht)
  get_of_not_trig s d hk ht x hx := by
    have h := filtO_modK A s p (s.ltK p) d (Or.inl ht)
    rw [modK_eq_self] at h
    rw [h, PMF.support_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simpa using hk
  trig_of_bad s d x h := by
    obtain ⟨sid, pid, Y, σ, ct, r, c, kp, rfl, hr, hc, h1, h2, h3, -⟩ := h
    exact ⟨r, c, hr, hc, h1, h2, h3⟩
  bad_set v s d x := Iff.rfl

open Classical in
/-- **A forbidden acceptance under the KDC `p` is a forgery.** -/
theorem flagK_le_eufcma (p : PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (BadK A p) (filtO A)) B
        (pInitK lazyKDF, false)).toOuterMeasure {y | y.2.2 = true} ≤
      eufcmaAdvantage A.sigK.toSigScheme (toEUFAdversary (pkinitKdcForgeRed A p B)) :=
  (simK A p).flag_le_eufcma _ B (pInitK lazyKDF) rfl

end ForgerK

/-! ## The real and the filtered game up to forgery -/

section Hop

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] in
/-- The answer of an accepting KDC session keeps the client key pairs. -/
theorem kdcCont_ltC {T : Type} (κ : KDFOp T (KInp W M) Sec)
    (c : Bool × PRStT S W N Tm M VK SK Sec T)
    (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ ((ltKAt A c.2 x.2).bind fun lk =>
      if c.1 then kdcAnswer κ A lk.2 x r t n1 n2 X σ else PMF.pure (.rep none, lk.2)).support) :
    y.2.ltC = c.2.ltC := by
  simp only [PMF.mem_support_bind_iff] at hy
  obtain ⟨lk, hlk, hy⟩ := hy
  have h1 : lk.2.ltC = c.2.ltC := by rw [(ltKAt_support A _ _ lk hlk).1]; rfl
  split_ifs at hy
  · simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
    obtain ⟨l, hl, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hy
    rw [← h1, (ltKAt_support A _ _ l hl).1]
    simp only [setKeyAK, signedK, modK]
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact h1

/-- **The real and the filtered step agree at `kdcRecv`** off the forbidden acceptances of an
AuthPack. -/
theorem real_eq_filt_kdc (s : PRSt S W N Tm M VK SK Sec) (sid : SessionId) (pid : PartyId)
    (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (z : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hz : ∀ q, ¬ BadC A q s (.inr (.kdcRecv sid pid t n1 n2 X σ)) z) :
    realO A s (.inr (.kdcRecv sid pid t n1 n2 X σ)) z =
      filtO A s (.inr (.kdcRecv sid pid t n1 n2 X σ)) z := by
  simp only [realO, filtO, pkinitRealGameK, pkinitFiltGameK, pkinitGameK, realAdvK, kdcRecvK]
  rcases hr : s.st.recs (sid, pid) with _ | r
  · rfl
  simp only
  split_ifs with hg
  swap
  · rfl
  simp only [kdcCheck, PMF.bind_map, Function.comp_def]
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun l => ?_
  by_cases hl : l ∈ (ltCAt A s r.peer).support
  swap
  · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hl, zero_mul, zero_mul]
  congr 1
  obtain ⟨hl2, -⟩ := ltCAt_support A s r.peer l hl
  by_cases hb : A.sigC.verify l.1.1 (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X) σ =
      true ∧ s.st.corrupt r.peer = false ∧
      A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X ∉ s.logC r.peer
  · have hne : z.2.ltC r.peer ≠ some l.1 := fun h =>
      hz r.peer ⟨sid, pid, t, n1, n2, X, σ, l.1, rfl,
        ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2, rfl⟩, h, hb⟩
    have hzero : ∀ (μ : PMF (POut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)),
        (∀ y ∈ μ.support, y.2.ltC = l.2.ltC) →
        (μ.map fun p => ((Sum.inr p.1 : POOut W N VK SK Sig Sec Ct), p.2)) z = 0 :=
      fun μ hμ => (PMF.apply_eq_zero_iff _ _).mpr fun h => by
        rw [PMF.support_map] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact hne (by rw [hμ y hy, hl2]; simp [modC])
    rw [hzero, hzero]
    · exact fun y hy => kdcCont_ltC A lazyKDF (_, l.2) (sid, pid) r t n1 n2 X σ y hy
    · exact fun y hy => kdcCont_ltC A lazyKDF (_, l.2) (sid, pid) r t n1 n2 X σ y hy
  · have hor : A.sigC.verify l.1.1 (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X) σ =
        true → (l.2.st.corrupt r.peer ||
          decide (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X ∈ l.2.logC r.peer)) =
          true := by
      intro hv
      rw [hl2]
      by_contra hc
      simp only [modC_fields, Bool.or_eq_true, decide_eq_true_eq, not_or,
        Bool.not_eq_true] at hc
      exact hb ⟨hv, hc.1, hc.2⟩
    have hcond : ∀ a : Bool,
        (a && A.sigC.verify l.1.1 (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X) σ &&
          (!false || l.2.st.corrupt r.peer ||
            decide (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X ∈ l.2.logC r.peer))) =
        (a && A.sigC.verify l.1.1 (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X) σ &&
          (!true || l.2.st.corrupt r.peer ||
            decide (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X ∈
              l.2.logC r.peer))) := by
      intro a
      cases hv : A.sigC.verify l.1.1 (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X) σ
      · simp only [Bool.and_false, Bool.false_and]
      · rw [Bool.not_true, Bool.false_or, hor hv]
        simp only [Bool.not_false, Bool.true_or]
    rw [hcond (A.skew t && !decide ((r.peer, t) ∈ l.2.cache pid))]

/-- **The real and the filtered step agree at `cliRecv`** off the forbidden acceptances of a
KDCDHKeyInfo. -/
theorem real_eq_filt_cli (s : PRSt S W N Tm M VK SK Sec) (sid : SessionId) (pid : PartyId)
    (Y : W) (σ : Sig) (ct : Ct) (z : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hz : ∀ q, ¬ BadK A q s (.inr (.cliRecv sid pid Y σ ct)) z) :
    realO A s (.inr (.cliRecv sid pid Y σ ct)) z =
      filtO A s (.inr (.cliRecv sid pid Y σ ct)) z := by
  simp only [realO, filtO, pkinitRealGameK, pkinitFiltGameK, pkinitGameK, realAdvK, cliRecvK]
  rcases hr : s.st.recs (sid, pid) with _ | r
  · rfl
  rcases hc : s.cli (sid, pid) with _ | ⟨xs, n1, n2, rq⟩
  · rfl
  simp only
  split_ifs with hg
  swap
  · rfl
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun l => ?_
  by_cases hl : l ∈ (ltKAt A s r.peer).support
  swap
  · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hl, zero_mul, zero_mul]
  congr 1
  obtain ⟨hl2, -⟩ := ltKAt_support A s r.peer l hl
  by_cases hb : A.sigK.verify l.1.1 (A.dhKeyInfo Y n2) σ = true ∧
      s.st.corrupt r.peer = false ∧ A.dhKeyInfo Y n2 ∉ s.logK r.peer
  · have hne : z.2.ltK r.peer ≠ some l.1 := fun h =>
      hz r.peer ⟨sid, pid, Y, σ, ct, r, (xs, n1, n2, rq), l.1, rfl, hr, hc, hg.1,
        by simpa using hg.2, rfl, h, hb⟩
    have hzero : ∀ (μ : PMF (POut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)),
        (∀ y ∈ μ.support, y.2.ltK = l.2.ltK) →
        (μ.map fun p => ((Sum.inr p.1 : POOut W N VK SK Sig Sec Ct), p.2)) z = 0 :=
      fun μ hμ => (PMF.apply_eq_zero_iff _ _).mpr fun h => by
        rw [PMF.support_map] at h
        obtain ⟨y, hy, rfl⟩ := h
        exact hne (by rw [hμ y hy, hl2]; simp [modK])
    rw [hzero, hzero]
    all_goals
      intro y hy
      split_ifs at hy
      · simp only [PMF.support_map, Set.mem_image] at hy
        obtain ⟨rk, -, rfl⟩ := hy
        split
        · split_ifs <;> rfl
        · rfl
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
  · have hor : A.sigK.verify l.1.1 (A.dhKeyInfo Y n2) σ = true →
        (l.2.st.corrupt r.peer || decide (A.dhKeyInfo Y n2 ∈ l.2.logK r.peer)) = true := by
      intro hv
      rw [hl2]
      by_contra hc
      simp only [modK_fields, Bool.or_eq_true, decide_eq_true_eq, not_or,
        Bool.not_eq_true] at hc
      exact hb ⟨hv, hc.1, hc.2⟩
    have hcond : (A.sigK.verify l.1.1 (A.dhKeyInfo Y n2) σ = true ∧
        (!false || l.2.st.corrupt r.peer || decide (A.dhKeyInfo Y n2 ∈ l.2.logK r.peer)) =
          true) ↔ (A.sigK.verify l.1.1 (A.dhKeyInfo Y n2) σ = true ∧
        (!true || l.2.st.corrupt r.peer || decide (A.dhKeyInfo Y n2 ∈ l.2.logK r.peer)) =
          true) := by
      constructor
      · rintro ⟨hv, -⟩
        exact ⟨hv, by rw [Bool.not_true, Bool.false_or]; exact hor hv⟩
      · rintro ⟨hv, -⟩
        exact ⟨hv, by rw [Bool.not_false, Bool.true_or, Bool.true_or]⟩
    simp only [hcond]

/-- **The real and the filtered game agree off the forbidden acceptances.** -/
theorem real_eq_filt (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) (hx : ¬ RealBad A s e x) :
    realO A s e x = filtO A s e x := by
  rcases e with h | a
  · rfl
  cases a with
  | kdcRecv sid pid t n1 n2 X σ =>
    exact real_eq_filt_kdc A s sid pid t n1 n2 X σ x fun q h => hx ⟨q, Or.inl h⟩
  | cliRecv sid pid Y σ ct =>
    exact real_eq_filt_cli A s sid pid Y σ ct x fun q h => hx ⟨q, Or.inr h⟩
  | _ => rfl

open Classical in
/-- **The forbidden acceptances happen under parties of `P`** when the adversary starts sessions
only with peers of `P`. -/
theorem realBad_flag_le (P : Finset PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) (hB : PeersIn P B) :
    (OracleAdv.run (OracleAdv.flagWhen (RealBad A) (filtO A)) B
        (pInitK lazyKDF, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (OracleAdv.flagWhen
        (fun s d x => ∃ q ∈ P, BadC A q s d x ∨ BadK A q s d x) (filtO A)) B
        (pInitK lazyKDF, false)).toOuterMeasure {y | y.2.2 = true} := by
  refine (run_flagWhen_le_of_inv_on (filtO A) (PeerIn P)
    (fun t => ∀ y r, t.st.recs y = some r → r.peer ∈ P) (RealBad A)
    (fun s d x => ∃ q ∈ P, BadC A q s d x ∨ BadK A q s d x) ?_ B hB _ ?_).trans_eq ?_
  rotate_left 2
  · congr
  · intro s d hs hd x hx
    by_cases hb : ∃ q ∈ P, BadC A q s d x ∨ BadK A q s d x
    · exact Or.inl hb
    refine Or.inr ⟨fun ⟨q, hq⟩ => hb ⟨q, ?_, hq⟩, ?_⟩
    · rcases hq with ⟨_, _, _, _, _, _, _, _, -, ⟨r, hr, -, -, -, hpe⟩, -⟩ |
        ⟨_, _, _, _, _, r, _, _, -, hr, -, -, -, hpe, -⟩
      · exact hpe ▸ hs _ _ hr
      · exact hpe ▸ hs _ _ hr
    intro y r' hy
    rcases filtO_support A s d x hx with hg | ⟨sid, pid, peer, role, rfl, hst, -⟩
    · obtain ⟨r, hr, hp, -⟩ := hg.1 y r' hy
      rw [← hp]
      exact hs y r hr
    · rw [hst] at hy
      simp only [addSession] at hy
      split_ifs at hy
      · exact hs y r' hy
      · by_cases hyx : y = (sid, pid)
        · subst hyx
          simp only [Function.update_self, Option.some.injEq] at hy
          subst hy
          exact hd
        · grind
  · intro y r h
    simp [pInitK, initSt] at h

/-- **The real and the filtered game of PKINIT, up to forgery** (hop G1 → G2). For every oracle
adversary `B` that starts sessions only with peers of the finite set `P`, the advantage of `B`
between the real and the filtered game is at most the sum over `P` of the EUF-CMA advantages of
the client forgers `pkinitCliForgeRed A p B` against the client signature scheme and of the KDC
forgers `pkinitKdcForgeRed A p B` against the KDC signature scheme. -/
theorem advantage_real_filt_le (P : Finset PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) (hB : PeersIn P B) :
    KeyedGame.advantage (pkinitRealGameK lazyKDF A) (pkinitFiltGameK lazyKDF A) B ≤
      ∑ p ∈ P, eufcmaAdvantage A.sigC.toSigScheme (toEUFAdversary (pkinitCliForgeRed A p B)) +
        ∑ p ∈ P, eufcmaAdvantage A.sigK.toSigScheme (toEUFAdversary (pkinitKdcForgeRed A p B)) := by
  classical
  have hgap := OracleAdv.run_gap_le_flagWhen (RealBad A) (realO A) (filtO A)
    (fun s d x hx => real_eq_filt A s d x hx) B (pInitK lazyKDF) {true}
  change absDiff (((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (realO A) B (pInitK lazyKDF)).map Prod.fst) true)
    (((PMF.pure ()).bind fun _ => (OracleAdv.run (filtO A) B (pInitK lazyKDF)).map Prod.fst)
      true) ≤ _
  simp only [PMF.pure_bind]
  rw [OracleGameUpToBad.map_fst_apply_true, OracleGameUpToBad.map_fst_apply_true]
  refine hgap.trans ((realBad_flag_le A P B hB).trans ((le_of_eq ?_).trans
    ((run_flagWhen_union_le (filtO A) (fun q s d x => BadC A q s d x ∨ BadK A q s d x) P B
      (pInitK lazyKDF)).trans ?_)))
  · congr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => (le_of_eq (by congr)).trans
    ((OracleAdv.run_flagWhen_or_le _ _ _ B _).trans
      (add_le_add (flagC_le_eufcma A p B) (flagK_le_eufcma A p B)))

open Classical in
/-- **The bound of the signatures** at the oracle adversary `B` and the finite set of parties
`P`: the sum over `P` of the EUF-CMA advantages of the client and the KDC forgers when `B`
starts sessions only with peers of `P`, and `⊤` otherwise. -/
noncomputable def pkinitSigBound (P : Finset PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) : ℝ≥0∞ :=
  if PeersIn P B then
    ∑ p ∈ P, eufcmaAdvantage A.sigC.toSigScheme (toEUFAdversary (pkinitCliForgeRed A p B)) +
      ∑ p ∈ P, eufcmaAdvantage A.sigK.toSigScheme (toEUFAdversary (pkinitKdcForgeRed A p B))
  else ⊤

/-- The advantage between the real and the filtered game is at most `pkinitSigBound`. -/
theorem advantage_real_filt_le_sigBound (P : Finset PartyId)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    KeyedGame.advantage (pkinitRealGameK lazyKDF A) (pkinitFiltGameK lazyKDF A) B ≤
      pkinitSigBound A P B := by
  classical
  unfold pkinitSigBound
  split_ifs with hB
  · exact advantage_real_filt_le A P B hB
  · exact le_top

end Hop

end CatCrypt.Crypto.PKINIT

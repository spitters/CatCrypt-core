/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import CatCryptCore.Crypto.AKE.TLSRevealInv

/-!
# The TLS 1.3 handshake with an early state reveal, the world of the gap-DH reduction

The gap Diffie–Hellman hop of the design note (section 5.2), up to the coupling of the steps.

`DeadR x a`: the collision flag is set or the share `A.pub x` is tainted. It is kept by every step
of `hOxR j x` and excludes the bad event `bad₁` of `keyProbR_le_untainted`, on all states.

The world of the reduction with a reveal, `redOR`, is the world `redO` of `TLSSquareGDH` with the
state of rule E beside it: rule E is evaluated on the symbolic copy (`revealOfW`), whose client
shares are public values; a reveal that the reduction cannot answer (the client secret of the
challenge share, the symbolic value of a server) is answered by a default value, and it taints the
challenge share, so it happens in a dead state. A completion of a session that is not exposed and
whose client share is tainted receives the key derivation of the symbolic table, passed to the
functionality by `revealNewKey`, as in the simulator.

`keyProbR_le_gapDH_of_coupling` assembles the bound: given, for every index `j` and challenge
exponents `x`, `y`, a relation between the states of `hOxR j x` and of `redOR` that holds
initially and couples each step up to `DeadR`, the extraction event or equal answers without
`bad₁`, `keyProbR` is at most the gap-DH bound of the new reductions.

The coupling is `redCplR`, with the relation `IR`: `RCpl` of `TLSSquareGDH` at the list of the
tainted shares on the projected states, equal states of rule E, the invariants `SInvR` and
`IdxInv`, and `SrvSym` (a symbolic server value belongs to a server that received the challenge
share). The steps off the completions are the `red_*` lemmas of `TLSSquareGDH`, transferred by
`hOxR_embE` and `redOR_embE`; the reveal is `red_reveal`; the completions go by `red_deliverTR`,
where a tainted completion of an unexposed session is compromised in the functionality and so the
third alternative of `RCpl.comp`.

## Main definitions

* `DeadR`: the dead states of the gap-DH hop.
* `revealOfW`, `deliverTR`, `cliRecvTR`, `redOR`, `rwInitR`: the world of the reduction with a
  reveal.
* `tlsGdhOutR`, `tlsGdhRedR`, `tlsGdhBoundR`: the reduction and its bound.
* `RedCplR`: the coupling property of the gap-DH hop with a reveal.
* `IR`, `PostR`: the relation of the coupling and the relation after a step.

## Main results

* `deadR_step`, `deadR_not_bad`: the two obligations on `DeadR` of `flag_le_final_of_coupled`.
* `redOR_mono`: the world of the reduction with a reveal keeps its table and its exponents.
* `keyProbR_le_gapDH_of_coupling`: the gap-DH bound of `keyProbR`, from `RedCplR`.
* `redR_embE`, `red_reveal`, `redR_compl`: the coupling of the steps.
* `redCplR`: `RedCplR` for every index and challenge.
* `tlsRev_realizesSim_gapDH`: TLS 1.3 with an early state reveal realizes `F_AKERImpK` behind
  `tlsRevSim` with the signature, gap Diffie–Hellman and collision bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSRevealRed

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut subView)
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareGDH
open CatCrypt.Crypto.AKE.TLSReveal
open CatCrypt.Crypto.AKE.TLSRevealSigned
open CatCrypt.Crypto.AKE.TLSRevealCpl
open CatCrypt.Crypto.AKE.TLSRevealInv
open CatCrypt.Crypto.OracleGameUpToBad
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open scoped ENNReal

/-! ## The dead states -/

section Dead

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- **The tainted shares only grow** in the simulated world with a reveal. -/
theorem simOR_taint (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (y : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (simOR A t e).support) : ∀ X ∈ t.1.2.taint, X ∈ y.2.1.2.taint := by
  intro X hX
  rw [simOR_core, PMF.mem_support_bind_iff] at hy
  obtain ⟨q, hq, hy⟩ := hy
  have hq' : X ∈ q.1.2.taint := by
    rcases tlsRevSimProt_taint A t.1 e q hq with h | ⟨-, -, -, X', -, -, h⟩
    · rw [h]; exact hX
    · rw [h]; exact List.mem_cons_of_mem _ hX
  rcases q with ⟨q1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨kf, -, rfl⟩ := hy
    exact hq'
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hq'

/-- **The dead states** of the gap-DH hop: the collision flag is set, or the share of `x` is
tainted. -/
def DeadR (x : S) (a : HStR S W Tr VK SK Sig Sec) : Prop :=
  a.1.2 = true ∨ A.pub x ∈ a.1.1.1.2.taint

/-- **A dead state stays dead** under every step of `hOxR j x`. -/
theorem deadR_step (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec) (e : TROEv W Tr Sig Sec)
    (h : DeadR A x a) : ∀ y ∈ (hOxR A j x a e).support, DeadR A x y.2 := by
  intro y hy
  have hy' := hOxR_sub A hy
  have hfl : a.1.2 = true → y.2.1.2 = true := by
    intro ha
    simp only [hOR, collOR, OracleAdv.flagWhen, PMF.map_comp, PMF.support_map,
      Set.mem_image] at hy'
    obtain ⟨u, -, rfl⟩ := hy'
    simp [ha]
  obtain ⟨y0, hy0, h1, -⟩ := hOR_support A hy'
  rcases h with h | h
  · exact Or.inl (hfl h)
  · refine Or.inr ?_
    rw [h1]
    exact simOR_taint A _ e y0 hy0 _ h

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **A dead state excludes the bad event** of the gap-DH hop. -/
theorem deadR_not_bad (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec) (h : DeadR A x a) :
    ¬ (KeyHitJR A j a ∧ A.pub x ∉ a.1.1.1.2.taint) := by
  rintro ⟨hk, hn⟩
  rcases h with h | h
  · have h0 : a.1.2 = false := hk.1
    rw [h] at h0
    cases h0
  · exact hn h

end Dead

/-! ## The world of the reduction with a reveal -/

section RedR

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]

/-- The state of the world of the reduction with a reveal: the state of `redO` and the state of
rule E. -/
abbrev RWR (S W Tr VK SK Sec : Type) := RW S W Tr VK SK Sec × XSt W

variable (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)
  (i : ℕ) (O : W → W → W → Bool) (X Y : W)

/-- The client share of the session `z` with record `r` in the world of the reduction. -/
def cshareW {K : Type} (s : RW S W Tr VK SK Sec) (z : Inst) (r : Rec K) : Option W :=
  shareR G X s (clientOf z r)

/-- Whether a session of the notices with a key has the client share `Xc`, in the world of the
reduction. -/
def KeyedShareW (s : RW S W Tr VK SK Sec) (Xc : W) : Bool :=
  s.c.st.notices.any fun n =>
    match s.c.st.recs (n.sid, n.pid) with
    | some r => r.key.isSome && decide (cshareW G X s (n.sid, n.pid) r = some Xc)
    | none => false

/-- The answer of the reduction at a server value: a known value is its value, a symbolic value
is answered by `g^0`. -/
def symAns (Z : W ⊕ W) : W :=
  match Z with
  | .inl w => w
  | .inr _ => G.pub 0

/-- **Rule E in the world of the reduction**, with the clauses of `revealOf` on the public values
of the symbolic copy. The client secret of the challenge share is answered by `0`, the symbolic
value of a server by `g^0`. -/
def revealOfW (s : RW S W Tr VK SK Sec) (xs : XSt W) (w : Inst) : Option ((S ⊕ W) × W) :=
  match s.c.st.recs w with
  | some r =>
    if r.key.isSome then none else
    match cshareW G X s w r with
    | some Xc =>
      if Xc ∉ xs.taint ∧ KeyedShareW G X s Xc = true then none else
      if r.role = .initiator then (s.c.eph w).map fun e => (.inl (e.getD 0), Xc)
      else
        match s.c.srv w with
        | some p => if xs.rcv w = some Xc then some (.inr (symAns G p.2.1), Xc) else none
        | none => none
    | none => none
  | none => none

/-- A reveal in the world of the reduction. -/
def revealStepW (s : RW S W Tr VK SK Sec) (xs : XSt W) (w : Inst) : Option (S ⊕ W) × XSt W :=
  match revealOfW G X s xs w with
  | some (a, Xc) => (some a, { xs with taint := Xc :: xs.taint })
  | none => (none, xs)

/-- The record of the received share in the world of the reduction. -/
def rcvUpdW (s s' : RW S W Tr VK SK Sec) (xs : XSt W) (e : TEv W Tr Sig Sec) : XSt W :=
  match recvdOf e with
  | some (x, X') =>
    if (s.c.srv x).isNone ∧ (s'.c.srv x).isSome then
      { xs with rcv := Function.update xs.rcv x (some X') }
    else xs
  | none => xs

/-- Whether the client share of the session `z` with record `r` is tainted, in the world of the
reduction. -/
def TaintedW {K : Type} (s : RW S W Tr VK SK Sec) (xs : XSt W) (z : Inst) (r : Rec K) : Bool :=
  match cshareW G X s z r with
  | some Xc => decide (Xc ∈ xs.taint)
  | none => false

/-- **The completion with a reveal in the world of the reduction**: a session that is not exposed
and whose client share is tainted receives its key of the symbolic table, passed by
`revealNewKey`; every other session is completed by `deliverR`. -/
noncomputable def deliverTR (s : RW S W Tr VK SK Sec) (xs : XSt W) (x : Inst) (tSF : Tr)
    (Z : W ⊕ W) (cf : Sec) (o : TOut W VK SK Sig Sec) :
    PMF (TOOut W VK SK Sig Sec × RW S W Tr VK SK Sec) :=
  match s.c.st.recs x with
  | some r =>
    if ¬ Exposed s.c.st x r ∧ TaintedW G X s xs x r = true then
      (skeys G trs O X s.c.ro tSF Z cf).map fun k =>
        (.inr o, { s with c := setKey s.c x k.1 k.2,
                          inp := Function.update s.inp x (some ⟨.cap, tSF, Z⟩),
                          f := newKeyStep (impStep s.f x) x k.1 k.1 })
    else deliverR G trs O X s x tSF Z cf o
  | none => PMF.pure (.inr o, s)

/-- `cliRecv` in the world of the reduction with a reveal: `cliRecvR` with the completion
`deliverTR`. -/
noncomputable def cliRecvTR (s : RW S W Tr VK SK Sec) (xs : XSt W) (x : Inst) (Y' : W) (σ : Sig)
    (sf : Sec) : PMF (TOOut W VK SK Sig Sec × RW S W Tr VK SK Sec) :=
  match s.c.st.recs x, s.c.eph x with
  | some r, some o =>
    if r.role = .initiator ∧ r.key.isNone then
      (rlt Sg s r.peer).bind fun l =>
        let Xc : W := match o with
          | some xs => G.pub xs
          | none => X
        let Z : W ⊕ W := match o with
          | some xs => .inl (G.exp Y' xs)
          | none => .inr Y'
        let tC := trs.trCert (trs.tr1 x.1 x.2 r.peer Xc Y') l.1.1
        (sro G O X l.2.c.ro ⟨.sfin, trs.trCV tC σ, Z⟩).bind fun sv =>
          if Sg.verify l.1.1 tC σ ∧ sf = sv.1 ∧
              (l.2.c.st.corrupt r.peer || decide (tC ∈ l.2.c.log r.peer)) then
            (sro G O X sv.2 ⟨.cfin, trs.trSF (trs.trCV tC σ) sf, Z⟩).bind fun cf =>
              deliverTR G trs O X { l.2 with c := { l.2.c with ro := cf.2 } } xs x
                (trs.trSF (trs.trCV tC σ) sf) Z cf.1 (.cliFin (some cf.1))
          else PMF.pure (.inr (.cliFin none), { l.2 with c := { l.2.c with ro := sv.2 } })
    else PMF.pure (.inr (.cliFin none), s)
  | _, _ => PMF.pure (.inr (.cliFin none), s)

/-- An event of `TEv` other than a completion in the world of the reduction with a reveal: the
step of `redO` and the record of the received share. -/
noncomputable def redOE (s : RWR S W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    PMF (TROOut S W VK SK Sig Sec × RWR S W Tr VK SK Sec) :=
  (redO G Sg trs i O X Y s.1 (.inr e)).map fun p => (embO p.1, (p.2, rcvUpdW s.1 p.2 s.2 e))

/-- **The world of the reduction with a reveal** for the `i`-th client share, on the challenge
`(X, Y)` with the decision oracle `O`. -/
noncomputable def redOR (s : RWR S W Tr VK SK Sec) :
    TROEv W Tr Sig Sec → PMF (TROOut S W VK SK Sig Sec × RWR S W Tr VK SK Sec)
  | .inl h => (redO G Sg trs i O X Y s.1 (.inl h)).map fun p => (embO p.1, (p.2, s.2))
  | .inr (.inl .idle) => redOE G Sg trs i O X Y s .idle
  | .inr (.inl .poll) => redOE G Sg trs i O X Y s .poll
  | .inr (.inl (.pub pid)) => redOE G Sg trs i O X Y s (.pub pid)
  | .inr (.inl (.corrupt pid)) => redOE G Sg trs i O X Y s (.corrupt pid)
  | .inr (.inl (.hello sid pid)) => redOE G Sg trs i O X Y s (.hello sid pid)
  | .inr (.inl (.srvRecv sid pid X')) => redOE G Sg trs i O X Y s (.srvRecv sid pid X')
  | .inr (.inl (.cliRecv sid pid Y' σ sf)) =>
      (cliRecvTR G Sg trs O X s.1 s.2 (sid, pid) Y' σ sf).map fun p => (embO p.1, (p.2, s.2))
  | .inr (.inl (.srvFin sid pid cfin)) =>
      match srvFinCheck s.1.c (sid, pid) cfin with
      | some p => (deliverTR G trs O X s.1 s.2 (sid, pid) p.1 p.2.1 p.2.2 .ack).map fun q =>
          (embO q.1, (q.2, s.2))
      | none => PMF.pure (.inr (.inl .ack), s)
  | .inr (.inl (.kdf z)) => redOE G Sg trs i O X Y s (.kdf z)
  | .inr (.inr (.reveal sid pid)) =>
      PMF.pure (.inr (.inr (revealStepW G X s.1 s.2 (sid, pid)).1),
        (s.1, (revealStepW G X s.1 s.2 (sid, pid)).2))

/-- The initial state of the world of the reduction with a reveal. -/
def rwInitR : RWR S W Tr VK SK Sec := (rwInit, xInit)

/-- **The output distribution of the reduction with a reveal**: the extraction from the final
state of a run of `B` against the world of the reduction with a reveal. -/
noncomputable def tlsGdhOutR
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : PMF W :=
  (OracleAdv.run (redOR G Sg trs i O X Y) B rwInitR).map fun p => extractT G O X Y p.2.1

omit [Fintype S] [DecidableEq Sec] in
/-- The completion with a reveal keeps the table and the exponents. -/
theorem deliverTR_mono (s : RW S W Tr VK SK Sec) (xs : XSt W) (x : Inst) (tSF : Tr) (Z : W ⊕ W)
    (cf : Sec) (o : TOut W VK SK Sig Sec) :
    ∀ z ∈ (deliverTR G trs O X s xs x tSF Z cf o).support, RMono s z.2 := by
  intro z hz
  unfold deliverTR at hz
  split at hz
  · split_ifs at hz
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨fun p hp => skeys_mono G trs O X _ _ _ _ k hk p hp, fun _ h => h⟩
    · exact deliverR_mono G trs O X s x tSF Z cf o z hz
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact rMono_refl _

omit [Fintype S] in
/-- `cliRecv` with a reveal keeps the table and the exponents. -/
theorem cliRecvTR_mono (s : RW S W Tr VK SK Sec) (xs : XSt W) (x : Inst) (Y' : W) (σ : Sig)
    (sf : Sec) : ∀ z ∈ (cliRecvTR G Sg trs O X s xs x Y' σ sf).support, RMono s z.2 := by
  intro z hz
  unfold cliRecvTR at hz
  split at hz
  · rename_i r o _ _
    by_cases hc : r.role = .initiator ∧ r.key.isNone
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hz
      simp only [PMF.mem_support_bind_iff] at hz
      obtain ⟨l, hl, sv, hsv, hz⟩ := hz
      obtain ⟨hro, hvs⟩ := rlt_mono Sg s _ l hl
      have hsv' : ∀ p ∈ s.c.ro, p ∈ sv.2 := fun p hp =>
        sro_mono G O X _ _ sv hsv p (by rw [hro]; exact hp)
      split_ifs at hz
      · simp only [PMF.mem_support_bind_iff] at hz
        obtain ⟨cf, hcf, hz⟩ := hz
        refine (?_ : RMono s _).trans (deliverTR_mono G trs O X _ xs x _ _ _ _ z hz)
        exact ⟨fun p hp => sro_mono G O X _ _ cf hcf p (hsv' p hp),
          fun w hw => by rw [← hvs] at hw; exact hw⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨hsv', fun w hw => by rw [← hvs] at hw; exact hw⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact rMono_refl _
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact rMono_refl _

/-- **The world of the reduction with a reveal keeps its table and its exponents.** -/
theorem redOR_mono (s : RWR S W Tr VK SK Sec) (e : TROEv W Tr Sig Sec) :
    ∀ z ∈ (redOR G Sg trs i O X Y s e).support, RMono s.1 z.2.1 := by
  intro z hz
  have hE : ∀ e', z ∈ (redOE G Sg trs i O X Y s e').support → RMono s.1 z.2.1 := by
    intro e' hz
    simp only [redOE, PMF.support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact redO_mono G Sg trs i O X Y s.1 _ p hp
  rcases e with h | (e | ⟨sid, pid⟩)
  · simp only [redOR, PMF.support_map, Set.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact redO_mono G Sg trs i O X Y s.1 _ p hp
  · cases e with
    | idle => exact hE _ hz
    | poll => exact hE _ hz
    | pub pid => exact hE _ hz
    | corrupt pid => exact hE _ hz
    | hello sid pid => exact hE _ hz
    | srvRecv sid pid X' => exact hE _ hz
    | kdf w => exact hE _ hz
    | cliRecv sid pid Y' σ sf =>
      simp only [redOR, PMF.support_map, Set.mem_image] at hz
      obtain ⟨p, hp, rfl⟩ := hz
      exact cliRecvTR_mono G Sg trs O X s.1 s.2 _ _ _ _ p hp
    | srvFin sid pid cfin =>
      simp only [redOR] at hz
      split at hz
      · simp only [PMF.support_map, Set.mem_image] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        exact deliverTR_mono G trs O X s.1 s.2 _ _ _ _ _ p hp
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact rMono_refl _
  · simp only [redOR, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact rMono_refl _

end RedR

/-! ## The bound from the coupling -/

section BoundR

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **The gap Diffie–Hellman reduction with a reveal for the `i`-th ClientHello** of the oracle
adversary `B`: `tlsGdhRed` over the world of the reduction with a reveal. -/
noncomputable def tlsGdhRedR (i : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : GapDH_Adversary W :=
  fun O X Y => liftPMF (tlsGdhOutR G Sg trs i O X Y B)

/-- **The gap Diffie–Hellman bound with a reveal** of an oracle adversary `B` with at most `n`
queries: the sum over the guessed client sessions of the advantages of the reductions. -/
noncomputable def tlsGdhBoundR (n : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, GapDH_Advantage (gapDHDef G) (tlsGdhRedR G Sg trs i B)

/-- **The advantage of the reduction with a reveal** as a probability over the challenge
exponents. -/
theorem gapDH_advantage_tlsGdhRedR (i : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    GapDH_Advantage (gapDHDef G) (tlsGdhRedR G Sg trs i B) =
      ((PMF.uniformFintype S).bind fun x => (PMF.uniformFintype S).bind fun y =>
        (tlsGdhOutR G Sg trs i (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
          fun c => decide (c = G.pub (x * y))) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  have hk : (gapDHDef G).keygen =
      liftPMF ((PMF.uniformFintype S).map fun s => (G.pub s, G.pub s)) := rfl
  simp only [SPComp.monad_bind_eq, tlsGdhRedR, hk]
  rw [liftPMF_bind_apply, PMF.bind_map]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.map_comp, X3DHSquareGDH.cdh_pub]
  exact PMF.bind_pure_comp _ _

/-- **The coupling that the gap-DH hop with a reveal needs**, for the index `j` and the challenge
exponents `x`, `y`: a relation between the states of `hOxR j x` and of the world of the reduction
with a reveal, holding at the initial states, such that each step from related states is coupled
so that the first world reaches `DeadR`, or the second reaches the extraction event, or the answers
agree, the states are related and the bad event `bad₁` fails. This is the statement of
`red_coupling` of `TLSSquareGDH` over the worlds with a reveal; it is proved by `redCplR`. -/
def RedCplR (j : ℕ) (x y : S) : Prop :=
  ∃ I : HStR S W Tr VK SK Sig Sec → RWR S W Tr VK SK Sec → Prop,
    I (hInitR (tlsDHAlg G Sg trs)) rwInitR ∧
    ∀ s₁ s₂ d, I s₁ s₂ → Coupled (hOxR (tlsDHAlg G Sg trs) j x s₁ d)
      (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) s₂ d) fun z₁ z₂ =>
        DeadR (tlsDHAlg G Sg trs) x z₁.2 ∨ RGood G x y z₂.2.1 ∨
          (z₁.1 = z₂.1 ∧ I z₁.2 z₂.2 ∧
            ¬ (KeyHitJR (tlsDHAlg G Sg trs) j z₁.2 ∧ G.pub x ∉ z₁.2.1.1.1.2.taint))

open Classical in
/-- **The world with the `j`-th client share fixed, against the world of the reduction with a
reveal**, from the coupling `RedCplR j x y`: the flag of `bad₁` in `hOxR j x` is set at most with
the probability that the reduction outputs `g^{xy}`. -/
theorem bad_le_redR_of_coupling (j : ℕ) (x y : S) (hc : RedCplR G Sg trs j x y)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen
      (fun _ _ z => KeyHitJR (tlsDHAlg G Sg trs) j z.2 ∧ G.pub x ∉ z.2.1.1.1.2.taint)
        (hOxR (tlsDHAlg G Sg trs) j x)) B (hInitR (tlsDHAlg G Sg trs), false)).toOuterMeasure
        {z | z.2.2 = true} ≤
      ((tlsGdhOutR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
        fun c => decide (c = G.pub (x * y))) true := by
  obtain ⟨I, hI0, hcp⟩ := hc
  have h := flag_le_final_of_coupled (hOxR (tlsDHAlg G Sg trs) j x)
    (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y))
    (fun a => KeyHitJR (tlsDHAlg G Sg trs) j a ∧ G.pub x ∉ a.1.1.1.2.taint)
    (DeadR (tlsDHAlg G Sg trs) x) (fun s => RGood G x y s.1) I
    (fun a d ha => deadR_step _ j x a d ha) (fun a ha => deadR_not_bad _ j x a ha)
    (fun s d hs z hz => hs.mono G (redOR_mono G Sg trs j _ _ _ s d z hz)) hcp B _ _ hI0
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · congr
  rw [tlsGdhOutR, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun z hz => ?_
  simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, decide_eq_true_eq]
  exact extractT_of_good G hz.1

open Classical in
/-- **A query at the key of a fresh session with a reveal under gap Diffie–Hellman, from the
coupling.** If `RedCplR j x y` holds for all `j`, `x`, `y`, then for an oracle adversary `B` with
at most `n` queries, `keyProbR` is at most the gap-DH bound of the reductions with a reveal. The
hypothesis is the open part of the gap-DH hop; this theorem is the assembly around it. -/
theorem keyProbR_le_gapDH_of_coupling (hc : ∀ j x y, RedCplR G Sg trs j x y) (n : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (hB : B.IsQueryBound n) :
    keyProbR (tlsDHAlg G Sg trs) B ≤ tlsGdhBoundR G Sg trs n B := by
  refine (keyProbR_le_untainted _ n B hB).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [gapDH_advantage_tlsGdhRedR, PMF.bind_apply]
  refine tsum_le_tsum fun x => ?_
  gcongr
  rw [PMF.bind_apply]
  calc _ = ∑' y : S, PMF.uniformFintype S y * (OracleAdv.run (OracleAdv.flagWhen
        (fun _ _ z => KeyHitJR (tlsDHAlg G Sg trs) j z.2 ∧ G.pub x ∉ z.2.1.1.1.2.taint)
          (hOxR (tlsDHAlg G Sg trs) j x)) B (hInitR (tlsDHAlg G Sg trs), false)).toOuterMeasure
          {z | z.2.2 = true} := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun y => by
        gcongr
        exact bad_le_redR_of_coupling G Sg trs j x y (hc j x y) B

end BoundR

/-! ## The steps off the completions and the reveal, transferred -/

section Transfer

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The answer and state of `hOxR` after a step of `hOx` at an event of `TLSSquare`: the state of
rule E records the received share. -/
def liftH (a : HStR S W Tr VK SK Sig Sec) (e : TOEv W Tr Sig Sec)
    (y : TOOut W VK SK Sig Sec × HSt S W Tr VK SK Sig Sec) :
    TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec :=
  (embO y.1, ((((y.2.1.1.1, updE a.1.1.1.1.1 y.2.1.1.1.1 a.1.1.1.2 e), y.2.1.1.2), y.2.1.2), y.2.2))

open Classical in
/-- **Off the completions, `hOR` is `hO` of `TLSSquareGDH`** on the projected state, lifted. -/
theorem hOR_embE (a : HStR S W Tr VK SK Sig Sec) (e : TOEv W Tr Sig Sec)
    (he : isCompl e = false) :
    hOR A a (embE e) = (hO A (projH a) e).map (liftH a e) := by
  simp only [hOR, hO, collOR, collO, OracleAdv.flagWhen, simOR_embE A a.1.1 e he, PMF.map_comp]
  congr 1
  funext y
  simp only [Function.comp_apply, liftH, liftS, projH, CollAtR, idxStepR, projE_embE, projO_embO]
  rfl

open Classical in
/-- **Off the completions, `hOxR j x` is `hOx j x`** on the projected state, lifted. -/
theorem hOxR_embE (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec) (e : TOEv W Tr Sig Sec)
    (he : isCompl e = false) :
    hOxR A j x a (embE e) = (hOx A j x (projH a) e).map (liftH a e) := by
  rcases e with h | (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X'⟩ | ⟨sid, pid, Y', σ, sf⟩ |
    ⟨sid, pid, cfin⟩ | w)
  · exact hOR_embE A a _ he
  · exact hOR_embE A a _ he
  · exact hOR_embE A a _ he
  · exact hOR_embE A a _ he
  · exact hOR_embE A a _ he
  · change (if HUseR j a sid pid then PMF.pure (helloResR A a sid pid x)
      else hOR A a (embE (.inr (.hello sid pid)))) =
      (if HUse j (projH a) sid pid then PMF.pure (helloRes A (projH a) sid pid x)
      else hO A (projH a) (.inr (.hello sid pid))).map _
    by_cases hu : HUse j (projH a) sid pid
    · have hu' : HUseR j a sid pid := hu
      simp only [hu, hu', ↓reduceIte, PMF.pure_map]
      rfl
    · have hu' : ¬ HUseR j a sid pid := hu
      simp only [hu, hu', ↓reduceIte]
      exact hOR_embE A a _ he
  · exact hOR_embE A a _ he
  · simp [isCompl] at he
  · simp [isCompl] at he
  · exact hOR_embE A a _ he

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- A coupling also records that both outcomes lie in the supports. -/
theorem coupled_supp {α β : Type} {p : PMF α} {q : PMF β} {R : α → β → Prop}
    (h : Coupled p q R) : Coupled p q fun a b => R a b ∧ a ∈ p.support ∧ b ∈ q.support := by
  obtain ⟨J, h1, h2, h3⟩ := h
  refine ⟨J, h1, h2, fun z hz => ⟨h3 z hz, ?_, ?_⟩⟩
  · rw [← h1, PMF.support_map]; exact ⟨z, hz, rfl⟩
  · rw [← h2, PMF.support_map]; exact ⟨z, hz, rfl⟩

end Transfer

section CplR

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- The record of the received share in the world of the reduction after an event of
`TLSSquare`. -/
def updW (s s' : RW S W Tr VK SK Sec) (xs : XSt W) : TOEv W Tr Sig Sec → XSt W
  | .inl _ => xs
  | .inr e => rcvUpdW s s' xs e

/-- **Off the completions, the world of the reduction with a reveal is `redO`**, with the record
of the received share. -/
theorem redOR_embE (i : ℕ) (O : W → W → W → Bool) (X Y : W) (s : RWR S W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) (he : isCompl e = false) :
    redOR G Sg trs i O X Y s (embE e) =
      (redO G Sg trs i O X Y s.1 e).map fun p => (embO p.1, (p.2, updW s.1 p.2 s.2 e)) := by
  rcases e with h | (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X'⟩ | ⟨sid, pid, Y', σ, sf⟩ |
    ⟨sid, pid, cfin⟩ | w) <;> first | rfl | simp [isCompl] at he

omit [Field S] [Fintype S] [SampleableType W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The records of the received share agree when the server flights agree in presence. -/
theorem updE_eq_updW [DecidableEq W] {c c' : TRSt S W Tr VK SK Sec} {s s' : RW S W Tr VK SK Sec}
    {α : Type} (f f' : (Tr × (W ⊕ W) × Sec) → α)
    (hs : ∀ z, (c.srv z).isSome = ((s.c.srv z).map f).isSome)
    (hs' : ∀ z, (c'.srv z).isSome = ((s'.c.srv z).map f').isSome) (xs : XSt W)
    (e : TOEv W Tr Sig Sec) : updE c c' xs e = updW s s' xs e := by
  rcases e with _ | e
  · rfl
  · simp only [updE, updW, rcvUpd, rcvUpdW]
    cases recvdOf e with
    | none => rfl
    | some p =>
      have h1 := hs p.1
      have h2 := hs' p.1
      rw [Option.isSome_map] at h1 h2
      simp only [← Option.not_isSome, h1, h2]

/-- A symbolic server value of the copy belongs to a server session that received the share `X`. -/
def SrvSym (X : W) (s : RW S W Tr VK SK Sec) (xs : XSt W) : Prop :=
  ∀ z tSF E cf, s.c.srv z = some (tSF, .inr E, cf) → xs.rcv z = some X

omit [Field S] [Fintype S] [SampleableType W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- A step that keeps the server flights keeps `SrvSym`. -/
theorem srvSym_of_srv_eq {X : W} {s s' : RW S W Tr VK SK Sec} {xs : XSt W} (e : TOEv W Tr Sig Sec)
    (h : SrvSym X s xs) (hs : s'.c.srv = s.c.srv) : SrvSym X s' (updW s s' xs e) := by
  have hu : updW s s' xs e = xs := by
    rcases e with _ | e
    · rfl
    · simp only [updW, rcvUpdW]
      cases recvdOf e with
      | none => rfl
      | some p =>
        dsimp only
        refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
        rintro ⟨h1, h2⟩
        rw [Option.isNone_iff_eq_none] at h1
        rw [hs, h1] at h2
        cases h2
  rw [hu]
  intro z tSF E cf hz
  rw [hs] at hz
  exact h z tSF E cf hz

omit [Field S] [Fintype S] [SampleableType W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The signing key pair at its first use keeps the server flights. -/
theorem rlt_srv (s : RW S W Tr VK SK Sec) (pid : PartyId) :
    ∀ z ∈ (rlt Sg s pid).support, z.2.c.srv = s.c.srv := by
  intro z hz
  unfold rlt at hz
  split at hz
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  · rw [PMF.support_map] at hz
    obtain ⟨l, -, rfl⟩ := hz
    rfl

/-- **The world of the reduction keeps `SrvSym` off the completions**: a server flight is only
added by `srvRecv`, with a symbolic value exactly when the received share is the challenge
share, and the received share is recorded. -/
theorem srvSym_redO (i : ℕ) (O : W → W → W → Bool) (X Y : W) (s : RW S W Tr VK SK Sec)
    (xs : XSt W) (e : TOEv W Tr Sig Sec) (he : isCompl e = false) (h : SrvSym X s xs) :
    ∀ p ∈ (redO G Sg trs i O X Y s e).support, SrvSym X p.2 (updW s p.2 xs e) := by
  intro z hz
  have hpure : ∀ (o : TOOut W VK SK Sig Sec) (s' : RW S W Tr VK SK Sec), s'.c.srv = s.c.srv →
      z ∈ (PMF.pure (o, s')).support → SrvSym X z.2 (updW s z.2 xs e) := by
    intro o s' h1 hz
    rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact srvSym_of_srv_eq e h h1
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) |
    (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X'⟩ | ⟨sid, pid, Y', σ, sf⟩ | ⟨sid, pid, cfin⟩ |
      w)
  · simp only [redO] at hz
    exact hpure _ _ (by rfl) hz
  · exact hpure _ _ (by rfl) hz
  · exact hpure _ _ (by rfl) hz
  · simp only [redO] at hz
    exact hpure _ _ (by rfl) hz
  · simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    exact srvSym_of_srv_eq _ h (rlt_srv Sg s pid l hl)
  · simp only [redO] at hz
    split_ifs at hz
    · exact hpure _ _ (by rfl) hz
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨l, hl, rfl⟩ := hz
      exact srvSym_of_srv_eq _ h (rlt_srv Sg s pid l hl)
  · simp only [redO] at hz
    repeat' split at hz
    all_goals first
      | exact hpure _ _ (by rfl) hz
      | (simp only [PMF.support_map, Set.mem_image] at hz
         obtain ⟨_, _, rfl⟩ := hz
         exact srvSym_of_srv_eq _ h rfl)
  · change z ∈ (srvRecvR G Sg trs O X Y s (sid, pid) X').support at hz
    unfold srvRecvR at hz
    split at hz
    · rename_i r hr
      by_cases hc : r.role = .responder ∧ r.key.isNone ∧ (s.c.srv (sid, pid)).isNone
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hz
        simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hz
        obtain ⟨l, hl, v, -, σ, -, sf, -, cf, -, rfl⟩ := hz
        have hls := rlt_srv Sg s _ l hl
        simp only [updW, rcvUpdW, recvdOf, Function.update_self, Option.isSome_some, and_true,
          hc.2.2, ↓reduceIte]
        intro z' tSF E cf' hz'
        by_cases hzz : z' = (sid, pid)
        · subst hzz
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hz' ⊢
          obtain ⟨-, hZ, -⟩ := hz'
          by_cases hX : X' = X
          · exact hX
          · simp [hX] at hZ
        · simp only [Function.update_of_ne hzz] at hz' ⊢
          rw [hls] at hz'
          exact h z' tSF E cf' hz'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hz
        exact hpure _ _ (by rfl) hz
    · exact hpure _ _ (by rfl) hz
  · simp [isCompl] at he
  · simp [isCompl] at he
  · simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨p, -, rfl⟩ := hz
    exact srvSym_of_srv_eq _ h rfl

/-- **The relation of the gap-DH coupling with a reveal** between a state of `hOxR j x` and a
state of the world of the reduction with a reveal: `RCpl` at the tainted shares on the projected
states, equal states of rule E, and the invariants of rule E and of the indices. -/
structure IR (j : ℕ) (x y : S) (s₁ : HStR S W Tr VK SK Sig Sec) (s₂ : RWR S W Tr VK SK Sec) :
    Prop where
  /-- `RCpl` at the tainted shares. -/
  rc : RCpl G Sg trs s₁.1.1.1.2.taint x y j (projH s₁) s₂.1
  /-- The states of rule E agree. -/
  xs : s₂.2 = s₁.1.1.1.2
  /-- The invariant of rule E. -/
  sinv : SInvR (tlsDHAlg G Sg trs) s₁.1.1
  /-- The invariant of the indices. -/
  idx : IdxInv j x s₁
  /-- A symbolic server value belongs to a server that received the challenge share. -/
  sym : SrvSym (G.pub x) s₂.1 s₂.2

/-- The relation after a step of the coupling with a reveal. -/
def PostR (j : ℕ) (x y : S)
    (z₁ : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec)
    (z₂ : TROOut S W VK SK Sig Sec × RWR S W Tr VK SK Sec) : Prop :=
  DeadR (tlsDHAlg G Sg trs) x z₁.2 ∨ RGood G x y z₂.2.1 ∨
    (z₁.1 = z₂.1 ∧ IR G Sg trs j x y z₁.2 z₂.2 ∧
      ¬ (KeyHitJR (tlsDHAlg G Sg trs) j z₁.2 ∧ G.pub x ∉ z₁.2.1.1.1.2.taint))

/-- **A step off the completions from related states**, for any list `T` of tainted shares: the
steps of `TLSSquareGDH` other than `cliRecv` and `srvFin`. -/
theorem red_stepNC (j : ℕ) (x y : S) {T : List W} (s₁ : HSt S W Tr VK SK Sig Sec)
    (s₂ : RW S W Tr VK SK Sec) (d : TOEv W Tr Sig Sec) (hd : isCompl d = false)
    (h : RCpl G Sg trs T x y j s₁ s₂) :
    Coupled (hOx (tlsDHAlg G Sg trs) j x s₁ d)
      (redO G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) s₂ d) fun z₁ z₂ =>
        z₁.2.1.2 = true ∨ (z₁.1 = z₂.1 ∧ RCpl G Sg trs T x y j z₁.2 z₂.2) := by
  rcases d with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) |
    (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X'⟩ | ⟨sid, pid, Y', σ, sf⟩ | ⟨sid, pid, cfin⟩ |
      w)
  · exact red_newSession G Sg trs j x y s₁ s₂ sid pid peer role h
  · exact red_getKey G Sg trs j x y s₁ s₂ sid pid h
  · exact red_idle G Sg trs j x y s₁ s₂ h
  · exact red_poll G Sg trs j x y s₁ s₂ h
  · exact red_pub G Sg trs j x y s₁ s₂ pid h
  · exact red_corrupt G Sg trs j x y s₁ s₂ pid h
  · exact red_hello G Sg trs j x y s₁ s₂ sid pid h
  · exact red_srvRecv G Sg trs j x y s₁ s₂ sid pid X' h
  · simp [isCompl] at hd
  · simp [isCompl] at hd
  · exact red_kdf G Sg trs j x y s₁ s₂ w h

/-- **The coupling of a step off the completions and the reveal**, from related states. -/
theorem redR_embE (hT : TrInj trs) (j : ℕ) (x y : S) (s₁ : HStR S W Tr VK SK Sig Sec)
    (s₂ : RWR S W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) (he : isCompl e = false)
    (h : IR G Sg trs j x y s₁ s₂) :
    Coupled (hOxR (tlsDHAlg G Sg trs) j x s₁ (embE e))
      (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) s₂ (embE e))
      (PostR G Sg trs j x y) := by
  rw [hOxR_embE _ j x s₁ e he, redOR_embE G Sg trs _ _ _ _ s₂ e he]
  refine coupled_map _ _ ((coupled_supp (red_stepNC G Sg trs j x y _ s₂.1 e he h.rc)).mono ?_)
  rintro a b ⟨hab, ha, hb⟩
  have hsupp : liftH s₁ e a ∈ (hOxR (tlsDHAlg G Sg trs) j x s₁ (embE e)).support := by
    rw [hOxR_embE _ j x s₁ e he, PMF.support_map]
    exact ⟨a, ha, rfl⟩
  rcases hab with hf | ⟨hab, hR⟩
  · exact Or.inl (Or.inl hf)
  · by_cases hk : KeyHitJ (tlsDHAlg G Sg trs) j a.2
    · exact Or.inr (Or.inl (rgood_of_keyHitJ G Sg trs hT hR hk))
    · refine Or.inr (Or.inr ⟨by simp only [liftH, hab], ?_, fun hk' => hk hk'.1⟩)
      have htaint : (updE s₁.1.1.1.1.1 a.2.1.1.1.1 s₁.1.1.1.2 e).taint = s₁.1.1.1.2.taint :=
        updE_taint _ _ _ e
      refine ⟨?_, ?_, sInvR_hOxR _ h.sinv _ hsupp, idxInv_hOxR _ h.idx _ hsupp,
        srvSym_redO G Sg trs _ _ _ _ s₂.1 s₂.2 e he h.sym b hb⟩
      · change RCpl G Sg trs (updE s₁.1.1.1.1.1 a.2.1.1.1.1 s₁.1.1.1.2 e).taint x y j a.2 b.2
        rw [htaint]
        exact hR
      · change updW s₂.1 b.2 s₂.2 e = updE s₁.1.1.1.1.1 a.2.1.1.1.1 s₁.1.1.1.2 e
        rw [h.xs]
        refine (updE_eq_updW (fun p => (p.1, X3DHSquareGDH.ev G x p.2.1, p.2.2))
          (fun p => (p.1, X3DHSquareGDH.ev G x p.2.1, p.2.2)) (fun z => ?_) (fun z => ?_) _ e).symm
        · have := h.rc.srv z
          exact congrArg Option.isSome this
        · rw [hR.srv z]

omit [Fintype S] [SampleableType W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- `RCpl` is kept by a larger list of tainted shares. -/
theorem rCpl_mono_T {T T' : List W} (hTT : ∀ X ∈ T, X ∈ T') {j : ℕ} {x y : S}
    {s₁ : HSt S W Tr VK SK Sig Sec} {s₂ : RW S W Tr VK SK Sec} (h : RCpl G Sg trs T x y j s₁ s₂) :
    RCpl G Sg trs T' x y j s₁ s₂ :=
  { h with
    comp := fun z r hr hc => (h.comp z r hr hc).imp id (Or.imp id (Or.imp id
      fun ⟨rc, X, h1, h2, h3⟩ => ⟨rc, X, h1, h2, hTT X h3⟩)) }

/-- The answers of rule E in the two worlds agree: both refuse, or both answer with the same
client share and the same value unless the client share is the challenge share. -/
def RevRel (x : S) : Option ((S ⊕ W) × W) → Option ((S ⊕ W) × W) → Prop
  | none, none => True
  | some (a, X), some (a', X') => X = X' ∧ (X ≠ G.pub x → a = a')
  | _, _ => False

omit [Fintype S] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **Rule E in the world of the reduction** answers as rule E in the simulated world, except at
the challenge share. -/
theorem revealOf_red {T : List W} {j : ℕ} {x y : S}
    {s₁ : HSt S W Tr VK SK Sig Sec} {s₂ : RW S W Tr VK SK Sec} (h : RCpl G Sg trs T x y j s₁ s₂)
    (xs : XSt W) (hsym : SrvSym (G.pub x) s₂ xs) (w : Inst) :
    RevRel G x (revealOf (tlsDHAlg G Sg trs) s₁.1.1.1.1 xs w) (revealOfW G (G.pub x) s₂ xs w) := by
  have hst : s₁.1.1.1.1.st = s₂.c.st := h.st
  have hcs : ∀ z (r : Rec (TKey Sec)),
      cshare (tlsDHAlg G Sg trs) s₁.1.1.1.1 z r = cshareW G (G.pub x) s₂ z r := by
    intro z r
    simp only [cshare, cshareW, shareOf, shareR, h.eph, Option.map_map]
    cases s₂.c.eph (clientOf z r) with
    | none => rfl
    | some o => cases o <;> rfl
  have hks : ∀ X, KeyedShare (tlsDHAlg G Sg trs) s₁.1.1.1.1 X = KeyedShareW G (G.pub x) s₂ X := by
    intro X
    simp only [KeyedShare, KeyedShareW, hst, hcs]
    first
      | rfl
      | (congr 1; funext n; split <;> simp)
  unfold revealOf revealOfW
  rw [hst]
  rcases hr : s₂.c.st.recs w with _ | r
  · simp [RevRel]
  · dsimp only
    by_cases hk : r.key.isSome = true
    · simp [hk, RevRel]
    · simp only [hk, ↓reduceIte, Bool.false_eq_true, hcs, hks]
      rcases hX : cshareW G (G.pub x) s₂ w r with _ | Xc
      · simp [RevRel]
      · dsimp only
        by_cases hq : Xc ∉ xs.taint ∧ KeyedShareW G (G.pub x) s₂ Xc = true
        · simp [hq, RevRel]
        · simp only [hq, ↓reduceIte]
          by_cases hrole : r.role = .initiator
          · simp only [hrole, ↓reduceIte, h.eph w]
            rcases he : s₂.c.eph w with _ | o
            · simp [RevRel]
            · cases o with
              | none =>
                have hXc : Xc = G.pub x := by
                  simp only [cshareW, shareR, clientOf, hrole, ↓reduceIte, he, Option.map_some,
                    Option.some.injEq] at hX
                  exact hX.symm
                simp [RevRel, hXc]
              | some e => simp [RevRel]
          · simp only [hrole, ↓reduceIte, h.srv w]
            rcases hs : s₂.c.srv w with _ | p
            · simp [RevRel]
            · simp only [Option.map_some]
              by_cases hrc : xs.rcv w = some Xc
              · simp only [hrc, ↓reduceIte, RevRel, true_and]
                intro hne
                obtain ⟨tSF, Z, cf⟩ := p
                cases Z with
                | inl v => rfl
                | inr E =>
                  have h1 := hsym w tSF E cf hs
                  rw [hrc, Option.some.injEq] at h1
                  exact absurd h1 hne
              · simp [hrc, RevRel]

open Classical in
/-- `hOxR j x` at a reveal: rule E on the copy, no collision and no draw. -/
theorem hOxR_reveal (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec) (sid : SessionId)
    (pid : PartyId) :
    hOxR (tlsDHAlg G Sg trs) j x a (.inr (.inr (.reveal sid pid))) =
      PMF.pure (.inr (.inr (revealStep (tlsDHAlg G Sg trs) a.1.1.1.1.1 a.1.1.1.2 (sid, pid)).1),
        (((((a.1.1.1.1.1, a.1.1.1.1.2.1, none),
          (revealStep (tlsDHAlg G Sg trs) a.1.1.1.1.1 a.1.1.1.2 (sid, pid)).2), a.1.1.2), a.1.2),
          a.2)) := by
  change hOR _ a _ = _
  simp only [hOR, collOR, OracleAdv.flagWhen, simOR_reveal, PMF.pure_map]
  congr
  simp [CollAtR, CollAt, projE]

/-- **The coupling of a reveal** from related states: the answers of rule E agree unless the
challenge share becomes tainted, a dead state. -/
theorem red_reveal (hT : TrInj trs) (j : ℕ) (x y : S) (s₁ : HStR S W Tr VK SK Sig Sec)
    (s₂ : RWR S W Tr VK SK Sec) (sid : SessionId) (pid : PartyId)
    (h : IR G Sg trs j x y s₁ s₂) :
    Coupled (hOxR (tlsDHAlg G Sg trs) j x s₁ (.inr (.inr (.reveal sid pid))))
      (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) s₂
        (.inr (.inr (.reveal sid pid))))
      (PostR G Sg trs j x y) := by
  have hsupp := hOxR_reveal G Sg trs j x s₁ sid pid
  rw [hsupp]
  refine coupled_pure ?_
  have hph : s₁.1.1.1.1.2.2 = none := h.rc.ph
  have hrel : RevRel G x (revealOf (tlsDHAlg G Sg trs) s₁.1.1.1.1.1 s₁.1.1.1.2 (sid, pid))
      (revealOfW G (G.pub x) s₂.1 s₂.2 (sid, pid)) := by
    have h0 := revealOf_red G Sg trs h.rc s₂.2 h.sym (sid, pid)
    rw [h.xs] at h0 ⊢
    exact h0
  have hmem : ∀ q, hOxR (tlsDHAlg G Sg trs) j x s₁ (.inr (.inr (.reveal sid pid))) = PMF.pure q →
      q ∈ (hOxR (tlsDHAlg G Sg trs) j x s₁ (.inr (.inr (.reveal sid pid)))).support := by
    intro q hq; rw [hq]; simp
  have hfin : ∀ (T' : List W), (∀ X ∈ s₁.1.1.1.2.taint, X ∈ T') →
      ∀ q : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec,
      q ∈ (hOxR (tlsDHAlg G Sg trs) j x s₁ (.inr (.inr (.reveal sid pid)))).support →
      projH q.2 = projH s₁ → q.2.1.1.1.2.taint = T' → ∀ (b : TROOut S W VK SK Sig Sec)
      (xs' : XSt W), xs' = q.2.1.1.1.2 → xs'.rcv = s₂.2.rcv → q.1 = b →
      PostR G Sg trs j x y q (b, (s₂.1, xs')) := by
    intro T' hTT q hq hpq hT' b xs' hxs' hrcv hb
    by_cases hk : KeyHitJ (tlsDHAlg G Sg trs) j (projH s₁)
    · exact Or.inr (Or.inl (rgood_of_keyHitJ G Sg trs hT h.rc hk))
    · refine Or.inr (Or.inr ⟨hb, ⟨?_, hxs', sInvR_hOxR _ h.sinv _ hq, idxInv_hOxR _ h.idx _ hq,
        fun z tSF E cf hz => by rw [hrcv]; exact h.sym z tSF E cf hz⟩, fun hk' => hk ?_⟩)
      · rw [hT', hpq]
        exact rCpl_mono_T G Sg trs hTT h.rc
      · have := hk'.1
        unfold KeyHitJR at this
        rw [hpq] at this
        exact this
  have hproj : ∀ xs' : XSt W, projH ((((((s₁.1.1.1.1.1, s₁.1.1.1.1.2.1, none), xs'), s₁.1.1.2),
      s₁.1.2), s₁.2) : HStR S W Tr VK SK Sig Sec) = projH s₁ := by
    intro xs'
    simp only [projH, ← hph]
  have hsupp' := hmem _ hsupp
  simp only [revealStep, revealStepW] at hsupp' ⊢
  revert hrel hsupp'
  generalize revealOf (tlsDHAlg G Sg trs) s₁.1.1.1.1.1 s₁.1.1.1.2 (sid, pid) = r1
  generalize revealOfW G (G.pub x) s₂.1 s₂.2 (sid, pid) = r2
  intro hrel hsupp'
  rcases r1 with _ | ⟨a, X⟩ <;> rcases r2 with _ | ⟨a', X'⟩ <;> simp only [RevRel] at hrel
  · exact hfin _ (fun X hX => hX) _ hsupp' (hproj _) rfl _ _ h.xs rfl rfl
  · obtain ⟨rfl, ha⟩ := hrel
    by_cases hX : X = G.pub x
    · exact Or.inl (Or.inr (by subst hX; exact List.mem_cons_self))
    · cases ha hX
      dsimp only at hsupp' ⊢
      refine hfin _ (fun Z hZ => List.mem_cons_of_mem _ hZ) _ hsupp' (hproj _) rfl _ _ ?_ ?_ ?_
      · simp only [h.xs]
      · simp only [h.xs]
      · rfl

omit [Fintype S] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- The client share of a session agrees in related copies. -/
theorem cshare_red {T : List W} {j : ℕ} {x y : S} {s₁ : HSt S W Tr VK SK Sig Sec}
    {s₂ : RW S W Tr VK SK Sec} (h : RCpl G Sg trs T x y j s₁ s₂) (z : Inst)
    (r : Rec (TKey Sec)) :
    cshare (tlsDHAlg G Sg trs) s₁.1.1.1.1 z r = cshareW G (G.pub x) s₂ z r := by
  simp only [cshare, cshareW, shareOf, shareR, h.eph, Option.map_map]
  cases s₂.c.eph (clientOf z r) with
  | none => rfl
  | some o => cases o <;> rfl

omit [DecidableEq Sec] in
/-- **The completion of a session from related states, with a reveal**: `deliverT` of the
simulator followed by the answer of the functionality, against `deliverTR`. A session that is not
exposed and whose client share is tainted receives its key of the symbolic table and becomes
compromised in the functionality; the relation holds at the tainted shares by `InvT`. Every other
session is `red_deliverT`. -/
theorem red_deliverTR (hT : TrInj trs) {j : ℕ} {x y : S} {c : TRSt S W Tr VK SK Sec}
    {inp : Inst → Option (TInp Tr W)} {cnt : ℕ} {idx : Inst → Option ℕ} {xs : XSt W}
    {s₂ : RW S W Tr VK SK Sec}
    (h : RCpl G Sg trs xs.taint x y j ((((c, inp, none), s₂.f), false), cnt, idx) s₂)
    (hinv : SInv (tlsDHAlg G Sg trs) xs.taint ((c, inp, none), s₂.f)) {z : Inst}
    {r : Rec (TKey Sec)} (hx : s₂.c.st.recs z = some r) (hk : r.key = none) {tSF : Tr}
    {Z : W ⊕ W} {X' Ys : W} {vk : VK} {σ : Sig} {sf : Sec}
    (htr : tSF = trs.trSF (trs.trCV (trs.trCert (trs.tr1 z.1
      (if r.role = .initiator then z.2 else r.peer) (if r.role = .initiator then r.peer else z.2)
      X' Ys) vk) σ) sf)
    (hinit : r.role = .initiator → shareR G (G.pub x) s₂ z = some X')
    (hresp : r.role = .responder → ∃ cf', s₂.c.srv z = some (tSF, Z, cf'))
    (hkey : ¬ Exposed s₂.c.st z r → ∃ o, s₂.c.eph (clientOf z r) = some o ∧
      (o = none → ∃ v ∈ s₂.vs, Z = .inr (G.mul (G.pub y) (G.pub v))))
    (cf : Sec) (o : TOut W VK SK Sig Sec) :
    Coupled (((deliverT (tlsDHAlg G Sg trs) c inp xs z tSF (X3DHSquareGDH.ev G x Z) cf o).bind
        fun q => match q.2 with
          | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
              (fwdOutR q.1.1.2.2 (fStepDR s₂.f g kf).2, (simResetR q.1, (fStepDR s₂.f g kf).1))
          | .inr o => PMF.pure (.inr o, (q.1, s₂.f))).map
        fun p => (p.1, ((p.2, false), cnt, idx)))
      (deliverTR G trs (ddhOracle (gapDHDef G)) (G.pub x) s₂ xs z tSF Z cf o) fun z₁ z₂ =>
        z₁.2.1.2 = true ∨ (z₁.1 = embO z₂.1 ∧ z₁.2.1.1.1.2 = xs ∧
          RCpl G Sg trs xs.taint x y j (projH z₁.2) z₂.2) := by
  have hst : c.st = s₂.c.st := h.st
  have hro : c.ro = s₂.c.ro.map (tinterpE G x) := h.ro
  have hc : c.st.recs z = some r := by rw [hst, hx]
  obtain ⟨rf, hf⟩ : ∃ rf, s₂.f.recs z = some rf := by
    have hsh := h.rsh z
    rw [hx] at hsh
    cases h' : s₂.f.recs z <;> simp_all
  have hkf : rf.key = none := by
    have hsh := h.rsh z
    rw [hx, hf] at hsh
    simp only [Option.map_some, Option.some.injEq, shp, Prod.mk.injEq, hk] at hsh
    cases h' : rf.key <;> simp_all
  have hTa : Tainted (tlsDHAlg G Sg trs) c xs z r = TaintedW G (G.pub x) s₂ xs z r := by
    have h0 : cshare (tlsDHAlg G Sg trs) c z r = cshareW G (G.pub x) s₂ z r :=
      cshare_red G Sg trs h z r
    unfold Tainted TaintedW
    rw [h0]
    cases cshareW G (G.pub x) s₂ z r <;> simp
  unfold deliverT deliverTR
  simp only [hc, hx]
  by_cases hTn : ¬ Exposed s₂.c.st z r ∧ TaintedW G (G.pub x) s₂ xs z r = true
  · -- the tainted completion
    have hTn' : ¬ Exposed c.st z r ∧ Tainted (tlsDHAlg G Sg trs) c xs z r = true := by
      rw [hst, hTa]; exact hTn
    rw [ite_eq_left_of_eq_true _ _ (eq_true hTn'), ite_eq_left_of_eq_true _ _ (eq_true hTn)]
    have hnc : rf.status ≠ .completed := by
      have h1 := h.rst z r rf hx hf hkf
      have h2 := h.ncomp z r hx
      rw [h1] at h2
      exact h2
    have hsim : ∀ k : TKey Sec, newKeyStep (impStep s₂.f (z.1, z.2)) (z.1, z.2) k k =
        setRec s₂.f z { rf with key := some k, status := .compromised } := fun k => by
      rw [Prod.mk.eta]
      exact revealNewKey_step hf hkf hnc k
    have hc' : ∀ {β : Type} (c : β), (PMF.uniformFintype (TKey Sec)).map (fun _ => c) =
        PMF.pure c := fun c => PMF.map_const _ c
    have hbp : ∀ {α β : Type} (p : PMF α) (f : α → β),
        p.bind (fun a => PMF.pure (f a)) = p.map f := fun p f => PMF.bind_pure_comp f p
    simp only [PMF.bind_map, Function.comp_def, fStepDR, hsim, hc', PMF.pure_bind, hro,
      keysK_tinterp, PMF.map_comp, hbp]
    refine coupled_map _ _ ((coupled_same_supp _).mono ?_)
    rintro k _ ⟨rfl, hk'⟩
    refine Or.inr ⟨rfl, rfl, ?_⟩
    obtain ⟨X, hXs, hXT⟩ : ∃ X, shareR G (G.pub x) s₂ (clientOf z r) = some X ∧ X ∈ xs.taint := by
      have h2 := hTn.2
      simp only [TaintedW, cshareW] at h2
      cases h3 : shareR G (G.pub x) s₂ (clientOf z r) with
      | none => rw [h3] at h2; cases h2
      | some X => rw [h3] at h2; exact ⟨X, rfl, of_decide_eq_true h2⟩
    have hEE := rCpl_exposed_iff G Sg trs h hx hf hk
    have hR := rCpl_deliverT G Sg trs hT h hx hf hk htr hinit hresp hkey k.1 k.1 .compromised
      (Or.inr ⟨rfl, Or.inr ⟨X, hXT, hXs⟩⟩)
      (fun _ _ w rw hw hcw X'' hX'' hs => by
        obtain ⟨X₀, h1, h2⟩ := hinv.invT w rw hw hcw
        have h3 := cshare_red G Sg trs h w rw
        rw [show cshare (tlsDHAlg G Sg trs) c w rw = _ from h3] at h1
        simp only [cshareW] at h1
        rw [hs, Option.some.injEq] at h1
        exact h2 (h1 ▸ hX''))
      k.2 (fun p hp => by
        rcases skeys_mem G trs _ _ _ _ _ _ k hk' p hp with hp | hp | hp | hp | hp
        · exact Or.inl hp
        all_goals
          refine Or.inr ⟨rfl, ?_⟩
          rw [hp]
          have := extIn_stages (tlsDHAlg G Sg trs) tSF (X3DHSquareGDH.ev G x Z) cf
          simp only [tinterp]
          tauto)
    simp only [simResetR, simReset, projH, setKey_of hc, setKey_of hx]
    exact hR
  · -- every other completion: `red_deliverT`, lifted
    have hTn' : ¬ (¬ Exposed c.st z r ∧ Tainted (tlsDHAlg G Sg trs) c xs z r = true) := by
      rw [hst, hTa]; exact hTn
    rw [ite_eq_right_of_eq_false _ _ (eq_false hTn'), ite_eq_right_of_eq_false _ _ (eq_false hTn)]
    have hM : ∀ q : TSimSt S W Tr VK SK Sig Sec × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec),
        (match liftF (S := S) q.2 with
          | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
              (fwdOutR (q.1, xs).1.2.2 (fStepDR s₂.f g kf).2,
                (simResetR (q.1, xs), (fStepDR s₂.f g kf).1))
          | .inr o => PMF.pure (.inr o, ((q.1, xs), s₂.f))) =
        (match q.2 with
          | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
              (fwdOut TOut.ack q.1.2.2 (fStepD s₂.f g kf).2, (simReset q.1, (fStepD s₂.f g kf).1))
          | .inr o => PMF.pure (.inr o, (q.1, s₂.f))).map
          fun (y : TOOut W VK SK Sig Sec × (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec))) =>
            (embO (S := S) y.1, ((y.2.1, xs), y.2.2)) := by
      rintro ⟨q1, g | o'⟩
      · have hg : liftF (S := S) (.inl g : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) =
            .inl (revEv g) := by
          rcases g with h | a <;> rfl
        simp only [hg, PMF.map_comp]
        congr 1
        funext kf
        simp only [Function.comp_apply, fStepDR_revEv, fwdOutR_revOut, simResetR, simReset]
      · simp only [liftF, PMF.pure_map]
        rfl
    rw [PMF.bind_map]
    simp only [Function.comp_def, hM]
    rw [← PMF.map_bind]
    have hcomm : ∀ (X : PMF (TOOut W VK SK Sig Sec ×
        (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))),
        (X.map fun y => (embO (S := S) y.1, ((y.2.1, xs), y.2.2))).map
          (fun p => (p.1, ((p.2, false), cnt, idx))) =
        (X.map fun p => (p.1, ((p.2, false), cnt, idx))).map fun p =>
          (embO (S := S) p.1, ((((p.2.1.1.1, xs), p.2.1.1.2), p.2.1.2), p.2.2)) := by
      intro X
      simp only [PMF.map_comp]
      rfl
    rw [hcomm]
    have hTz : ¬ Exposed s₂.c.st z r → ∀ X ∈ xs.taint,
        shareR G (G.pub x) s₂ (clientOf z r) ≠ some X := by
      intro hE X hX hs
      apply hTn
      refine ⟨hE, ?_⟩
      simp only [TaintedW, cshareW, hs]
      exact decide_eq_true hX
    have hD := red_deliverT G Sg trs hT h hx hk htr hinit hresp hkey hTz cf o
    rw [← PMF.map_id (deliverR G trs (ddhOracle (gapDHDef G)) (G.pub x) s₂ z tSF Z cf o)]
    refine coupled_map _ _ (hD.mono ?_)
    rintro a b (hb | ⟨hab, hR⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨by simp only [id, hab], rfl, hR⟩

omit [Fintype S] [DecidableEq Sec] in
/-- The completion in the world of the reduction keeps the server flights. -/
theorem deliverR_srv (O : W → W → W → Bool) (X : W) (s : RW S W Tr VK SK Sec) (x : Inst)
    (tSF : Tr) (Z : W ⊕ W) (cf : Sec) (o : TOut W VK SK Sig Sec) :
    ∀ z ∈ (deliverR G trs O X s x tSF Z cf o).support, z.2.c.srv = s.c.srv := by
  intro z hz
  unfold deliverR at hz
  split at hz
  · rename_i r _
    by_cases hE : Exposed s.c.st x r
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hE)] at hz
      simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨k, -, kf, -, rfl⟩ := hz
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hE)] at hz
      simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨kf, -, rfl⟩ := hz
      rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

omit [Fintype S] [DecidableEq Sec] in
/-- The completion with a reveal keeps the server flights. -/
theorem deliverTR_srv (O : W → W → W → Bool) (X : W) (s : RW S W Tr VK SK Sec) (xs : XSt W)
    (x : Inst) (tSF : Tr) (Z : W ⊕ W) (cf : Sec) (o : TOut W VK SK Sig Sec) :
    ∀ z ∈ (deliverTR G trs O X s xs x tSF Z cf o).support, z.2.c.srv = s.c.srv := by
  intro z hz
  unfold deliverTR at hz
  split at hz
  · split_ifs at hz
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨k, -, rfl⟩ := hz
      rfl
    · exact deliverR_srv G trs O X s x tSF Z cf o z hz
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

omit [Fintype S] in
/-- `cliRecv` with a reveal keeps the server flights. -/
theorem cliRecvTR_srv (O : W → W → W → Bool) (X : W) (s : RW S W Tr VK SK Sec) (xs : XSt W)
    (x : Inst) (Y' : W) (σ : Sig) (sf : Sec) :
    ∀ z ∈ (cliRecvTR G Sg trs O X s xs x Y' σ sf).support, z.2.c.srv = s.c.srv := by
  intro z hz
  unfold cliRecvTR at hz
  split at hz
  · rename_i r o _ _
    by_cases hc : r.role = .initiator ∧ r.key.isNone
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hz
      simp only [PMF.mem_support_bind_iff] at hz
      obtain ⟨l, hl, sv, hsv, hz⟩ := hz
      have hls := rlt_srv Sg s _ l hl
      split_ifs at hz
      · simp only [PMF.mem_support_bind_iff] at hz
        obtain ⟨cf, hcf, hz⟩ := hz
        rw [deliverTR_srv G trs O X _ xs x _ _ _ _ z hz]
        exact hls
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hls
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

omit [Fintype S] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- The invariant of rule E reads only the states of the sessions, the server flights and the
client secrets of the copy. -/
theorem sInv_congr [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
    {T : List W} {c c' : TRSt S W Tr VK SK Sec} {i i' : Inst → Option (TInp Tr W)}
    {p p' : Option (TOut W VK SK Sig Sec)} {f : St (TKey Sec)} (hst : c'.st = c.st)
    (hsrv : c'.srv = c.srv) (heph : c'.eph = c.eph)
    (h : SInv (tlsDHAlg G Sg trs) T ((c, i, p), f)) :
    SInv (tlsDHAlg G Sg trs) T ((c', i', p'), f) where
  fcor := by dsimp only; rw [hst]; exact h.fcor
  rsh := by dsimp only; rw [hst]; exact h.rsh
  rst := by dsimp only; rw [hst]; exact h.rst
  ncomp := by dsimp only; rw [hst]; exact h.ncomp
  noticed := by dsimp only; rw [hst]; exact h.noticed
  srvRec := by dsimp only; rw [hst, hsrv]; exact h.srvRec
  drew := by dsimp only; rw [hst, hsrv, heph]; exact h.drew
  invT := by
    dsimp only
    simp only [cshare_congr (tlsDHAlg G Sg trs) heph]
    exact h.invT

omit [Fintype S] [SampleableType W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- A coupling with a map on the right. -/
theorem coupled_map_r {α β β' : Type} {p : PMF α} {q : PMF β} {R : α → β' → Prop} (g : β → β')
    (h : Coupled p q fun a b => R a (g b)) : Coupled p (q.map g) R := by
  have h' := coupled_map (R := R) id g h
  rwa [PMF.map_id] at h'

open Classical in
/-- `hOxR j x` at a completion: the simulated world with a reveal, no collision and no draw. -/
theorem hOxR_compl (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec) (e : TOEv W Tr Sig Sec)
    (he : isCompl e = true) :
    hOxR (tlsDHAlg G Sg trs) j x a (embE e) =
      (simOR (tlsDHAlg G Sg trs) a.1.1 (embE e)).map fun p => (p.1, ((p.2, a.1.2), a.2)) := by
  rcases e with h | (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X'⟩ | ⟨sid, pid, Y', σ, sf⟩ |
    ⟨sid, pid, cfin⟩ | w) <;> simp only [isCompl, Bool.false_eq_true] at he
  all_goals
    change hOR _ a _ = _
    simp only [hOR, collOR, OracleAdv.flagWhen, PMF.map_comp]
    congr 1
    funext p
    simp [CollAtR, CollAt, projE, embE, idxStepR, idxStep, drawAt]

/-- The relation after a completion of the coupling with a reveal, before the invariants. -/
def CQ (j : ℕ) (x y : S) (xs : XSt W)
    (z₁ : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec)
    (z₂ : TROOut S W VK SK Sig Sec × RWR S W Tr VK SK Sec) : Prop :=
  z₁.2.1.2 = true ∨ (z₁.1 = z₂.1 ∧ z₁.2.1.1.1.2 = xs ∧ z₂.2.2 = xs ∧
    RCpl G Sg trs xs.taint x y j (projH z₁.2) z₂.2.1)

/-- **From the relation after a completion to `PostR`**, by the invariants on the supports. -/
theorem postR_of (hT : TrInj trs) {j : ℕ} {x y : S} {s₁ : HStR S W Tr VK SK Sig Sec}
    {s₂ : RWR S W Tr VK SK Sec} {e : TROEv W Tr Sig Sec} (h : IR G Sg trs j x y s₁ s₂)
    (z₁ : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec)
    (z₂ : TROOut S W VK SK Sig Sec × RWR S W Tr VK SK Sec)
    (hz₁ : z₁ ∈ (hOxR (tlsDHAlg G Sg trs) j x s₁ e).support) (hsrv : z₂.2.1.c.srv = s₂.1.c.srv)
    (hc : CQ G Sg trs j x y s₁.1.1.1.2 z₁ z₂) : PostR G Sg trs j x y z₁ z₂ := by
  rcases hc with hf | ⟨hab, hxs1, hxs2, hR⟩
  · exact Or.inl (Or.inl hf)
  · by_cases hk : KeyHitJ (tlsDHAlg G Sg trs) j (projH z₁.2)
    · exact Or.inr (Or.inl (rgood_of_keyHitJ G Sg trs hT hR hk))
    · refine Or.inr (Or.inr ⟨hab, ⟨?_, ?_, sInvR_hOxR _ h.sinv _ hz₁, idxInv_hOxR _ h.idx _ hz₁,
        ?_⟩, fun hk' => hk hk'.1⟩)
      · rw [hxs1]; exact hR
      · rw [hxs1, hxs2]
      · intro w tSF E cf hw
        rw [hsrv] at hw
        rw [hxs2, ← h.xs]
        exact h.sym w tSF E cf hw

/-- **The step of `srvFin` with a reveal**, before the invariants. -/
theorem redR_srvFin_core (hT : TrInj trs) (j : ℕ) (x y : S) (s₁ : HStR S W Tr VK SK Sig Sec)
    (s₂ : RW S W Tr VK SK Sec) (sid : SessionId) (pid : PartyId) (cfin : Sec)
    (h : RCpl G Sg trs s₁.1.1.1.2.taint x y j (projH s₁) s₂)
    (hinv : SInvR (tlsDHAlg G Sg trs) s₁.1.1) :
    Coupled (hOxR (tlsDHAlg G Sg trs) j x s₁ (embE (.inr (.srvFin sid pid cfin))))
      (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) (s₂, s₁.1.1.1.2)
        (embE (.inr (.srvFin sid pid cfin))))
      (CQ G Sg trs j x y s₁.1.1.1.2) := by
  obtain ⟨⟨⟨⟨⟨c, inp, ph⟩, xs⟩, f⟩, fl⟩, cnt, idx⟩ := s₁
  have hph : ph = none := h.ph
  have hfl : fl = false := h.fl
  have hst : c.st = s₂.c.st := h.st
  have hf : f = s₂.f := h.f
  subst hph hfl hf
  have hsrv : ∀ w, c.srv w =
      (s₂.c.srv w).map fun p => (p.1, X3DHSquareGDH.ev G x p.2.1, p.2.2) := h.srv
  have hF : srvFinCheck c (sid, pid) cfin = (srvFinCheck s₂.c (sid, pid) cfin).map
      fun p => (p.1, X3DHSquareGDH.ev G x p.2.1, p.2.2) := by
    unfold srvFinCheck
    rw [hst, hsrv]
    cases s₂.c.st.recs (sid, pid) <;> cases s₂.c.srv (sid, pid) <;> simp only [Option.map_none,
      Option.map_some]
    split_ifs <;> rfl
  rw [hOxR_compl G Sg trs _ _ _ _ rfl, simOR_core]
  simp only [embE, simCoreR, redOR, hF]
  cases hsf : srvFinCheck s₂.c (sid, pid) cfin with
  | none =>
    simp only [Option.map_none, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure (Or.inr ⟨rfl, rfl, rfl, h⟩)
  | some p =>
    obtain ⟨tSF, Z, cfp⟩ := p
    obtain ⟨r, hr, hk, hs⟩ : ∃ r, s₂.c.st.recs (sid, pid) = some r ∧ r.key = none ∧
        s₂.c.srv (sid, pid) = some (tSF, Z, cfp) := by
      unfold srvFinCheck at hsf
      split at hsf
      · rename_i r q h1 h2
        split_ifs at hsf with hc
        cases hsf
        exact ⟨r, h1, Option.isNone_iff_eq_none.mp hc.2.1, h2⟩
      · cases hsf
    obtain ⟨r', hr', hrole, X', Ys, vk, σ, sf, htr⟩ := h.srvTr (sid, pid) _ hs
    rw [hr, Option.some.injEq] at hr'
    subst hr'
    simp only [Option.map_some]
    refine coupled_map_r _ ((red_deliverTR G Sg trs hT h hinv hr hk (X' := X') (Ys := Ys)
      (vk := vk) (σ := σ) (sf := sf)
      (by simp only [hrole, reduceCtorEq, ite_false]; exact htr)
      (fun hi => absurd (hi.symm.trans hrole) (by simp)) (fun _ => ⟨cfp, hs⟩) ?_ cfp .ack).mono ?_)
    · intro hE
      have hnc : r.status ≠ .compromised := fun hc => hE (Or.inr (Or.inr hc))
      obtain ⟨o, ho, hv⟩ := h.srvY (sid, pid) r tSF Z cfp hr hs hnc
      refine ⟨o, ?_, hv⟩
      simp only [clientOf, hrole, reduceCtorEq, ite_false]
      exact ho
    · rintro a b (hb | ⟨hab, hxs, hR⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨hab, hxs, rfl, hR⟩

/-- **The step of `cliRecv` with a reveal**, before the invariants. -/
theorem redR_cliRecv_core (hT : TrInj trs) (j : ℕ) (x y : S) (s₁ : HStR S W Tr VK SK Sig Sec)
    (s₂ : RW S W Tr VK SK Sec) (sid : SessionId) (pid : PartyId) (Y' : W) (σ : Sig) (sf : Sec)
    (h : RCpl G Sg trs s₁.1.1.1.2.taint x y j (projH s₁) s₂)
    (hinv : SInvR (tlsDHAlg G Sg trs) s₁.1.1) :
    Coupled (hOxR (tlsDHAlg G Sg trs) j x s₁ (embE (.inr (.cliRecv sid pid Y' σ sf))))
      (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) (s₂, s₁.1.1.1.2)
        (embE (.inr (.cliRecv sid pid Y' σ sf))))
      (CQ G Sg trs j x y s₁.1.1.1.2) := by
  obtain ⟨⟨⟨⟨⟨c, inp, ph⟩, xs⟩, f⟩, fl⟩, cnt, idx⟩ := s₁
  have hph : ph = none := h.ph
  have hfl : fl = false := h.fl
  have hst : c.st = s₂.c.st := h.st
  have hlt : c.lt = s₂.c.lt := h.lt
  have hlog : c.log = s₂.c.log := h.log
  have hro : c.ro = s₂.c.ro.map (tinterpE G x) := h.ro
  have hf : f = s₂.f := h.f
  subst hph hfl hf
  have heph : ∀ w, c.eph w = (s₂.c.eph w).map fun o => o.getD x := h.eph
  rw [hOxR_compl G Sg trs _ _ _ _ rfl, simOR_core]
  change Coupled _ ((cliRecvTR G Sg trs (ddhOracle (gapDHDef G)) (G.pub x) s₂ xs (sid, pid) Y' σ
    sf).map fun p => (embO (S := S) p.1, (p.2, xs))) _
  refine coupled_map_r _ ?_
  simp only [embE, simCoreR, cliRecvTR, cliCheckK]
  cases hx : s₂.c.st.recs (sid, pid) with
  | none =>
    have hc : c.st.recs (sid, pid) = none := by rw [hst, hx]
    simp only [hc, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure (Or.inr ⟨rfl, rfl, rfl, h⟩)
  | some r =>
    have hc : c.st.recs (sid, pid) = some r := by rw [hst, hx]
    cases he : s₂.c.eph (sid, pid) with
    | none =>
      have hce : c.eph (sid, pid) = none := by rw [heph, he]; rfl
      simp only [hc, hce, PMF.pure_bind, PMF.pure_map]
      exact coupled_pure (Or.inr ⟨rfl, rfl, rfl, h⟩)
    | some o =>
      have hce : c.eph (sid, pid) = some (o.getD x) := by rw [heph, he]; rfl
      by_cases hcond : r.role = .initiator ∧ r.key.isNone = true
      swap
      · simp only [hc, hce, ite_eq_right hcond, PMF.pure_bind, PMF.pure_map]
        exact coupled_pure (Or.inr ⟨rfl, rfl, rfl, h⟩)
      simp only [hc, hce, ite_eq_left hcond, ltAt_eq, rlt_eq, hlt, PMF.bind_map, PMF.bind_bind,
        PMF.map_bind]
      refine coupled_bind (coupled_same _) ?_
      rintro l _ rfl
      have hk : r.key = none := Option.isNone_iff_eq_none.mp hcond.2
      have hcl : clientOf (sid, pid) r = (sid, pid) := by simp [clientOf, hcond.1]
      have hro2 : ∀ (sv cf : Sec × List (TInp Tr (W ⊕ W) × Sec)) (i₁ i₂ : TInp Tr (W ⊕ W)),
          i₁.lbl = .sfin → i₂.lbl = .cfin →
          sv ∈ (sro G (ddhOracle (gapDHDef G)) (G.pub x) s₂.c.ro i₁).support →
          cf ∈ (sro G (ddhOracle (gapDHDef G)) (G.pub x) sv.2 i₂).support →
          (∀ p ∈ cf.2, p ∈ s₂.c.ro ∨ p.1.lbl = .sfin ∨ p.1.lbl = .cfin) := by
        intro sv cf i₁ i₂ h₁ h₂ hsv hcf p hp
        rcases sro_mem G _ _ _ _ cf hcf p hp with hp | hp
        · rcases sro_mem G _ _ _ _ sv hsv p hp with hp | hp
          · exact Or.inl hp
          · exact Or.inr (Or.inl (by rw [hp, h₁]))
        · exact Or.inr (Or.inr (by rw [hp, h₂]))
      have hro1 : ∀ (sv : Sec × List (TInp Tr (W ⊕ W) × Sec)) (i₁ : TInp Tr (W ⊕ W)),
          i₁.lbl = .sfin →
          sv ∈ (sro G (ddhOracle (gapDHDef G)) (G.pub x) s₂.c.ro i₁).support →
          ∀ p ∈ sv.2, p ∈ s₂.c.ro ∨ p.1.lbl = .sfin ∨ p.1.lbl = .cfin := by
        intro sv i₁ h₁ hsv p hp
        rcases sro_mem G _ _ _ _ sv hsv p hp with hp | hp
        · exact Or.inl hp
        · exact Or.inr (Or.inl (by rw [hp, h₁]))
      have hpost : ∀ (a : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec)
          (b : TOOut W VK SK Sig Sec × RW S W Tr VK SK Sec),
          (a.2.1.2 = true ∨ (a.1 = embO b.1 ∧ a.2.1.1.1.2 = xs ∧
          RCpl G Sg trs xs.taint x y j (projH a.2) b.2)) →
          CQ G Sg trs j x y xs a ((fun (p : TOOut W VK SK Sig Sec × RW S W Tr VK SK Sec) =>
            ((embO (S := S) p.1 : TROOut S W VK SK Sig Sec), (p.2, xs))) b) := by
        rintro a b (hb | ⟨hab, hxs, hR⟩)
        · exact Or.inl hb
        · exact Or.inr ⟨hab, hxs, rfl, hR⟩
      simp only [Function.comp_apply, lazyKDF]
      rcases o with _ | xo
      · simp only [Option.getD_none]
        rw [show G.exp Y' x = X3DHSquareGDH.ev G x (.inr Y') from rfl]
        simp only [hro, roAt_tinterp', PMF.bind_map, PMF.bind_bind]
        refine coupled_bind (coupled_same_supp _) ?_
        rintro sv _ ⟨rfl, hsv⟩
        simp only [Function.comp_apply]
        split_ifs with hv1 hv2 hv2
        · simp only [roAt_tinterp', PMF.bind_map]
          refine coupled_bind (coupled_same_supp _) ?_
          rintro cf _ ⟨rfl, hcf⟩
          simp only [Function.comp_apply]
          have h' := rCpl_lt_ro G Sg trs h (Function.update s₂.c.lt r.peer (some l)) cf.2
            (hro2 sv cf _ _ rfl rfl hsv hcf)
          rw [← PMF.map_bind]
          refine ((red_deliverTR G Sg trs hT h'
            (sInv_congr G Sg trs (c := c) (i := inp) (p := none) rfl rfl rfl hinv)
            (z := (sid, pid))
            (s₂ := { s₂ with
              c := { s₂.c with
                lt := Function.update s₂.c.lt r.peer (some l)
                ro := cf.2 } }) hx hk (Z := .inr Y') (X' := G.pub x) (Ys := Y')
            (vk := l.1) (σ := σ) (sf := sf) (by rw [ite_eq_left hcond.1, ite_eq_left hcond.1])
            (fun _ => by simp [shareR, he]) (fun hr => absurd (hcond.1.symm.trans hr) (by simp))
            ?_ cf.1 _).mono hpost)
          intro hE
          refine ⟨none, by rw [hcl]; exact he, fun _ => ?_⟩
          have hcor : s₂.c.st.corrupt r.peer = false := by
            cases hcp : s₂.c.st.corrupt r.peer
            · rfl
            · exact absurd (Or.inr (Or.inl hcp)) hE
          obtain ⟨-, -, hlg⟩ := hv2
          simp only [hcor, Bool.false_or, decide_eq_true_eq] at hlg
          obtain ⟨a, b, d, X'', Ys', vk', htC, himp⟩ := h.logY _ _ hlg
          obtain ⟨h1, -⟩ := hT.2.1 _ _ _ _ htC
          obtain ⟨-, -, -, hX, hY⟩ := hT.1 _ _ _ _ _ _ _ _ _ _ h1
          obtain ⟨v, hv, hYs⟩ := himp hX.symm
          exact ⟨v, hv, by rw [hY, hYs]⟩
        · exact absurd (by rw [hst, hlog] at hv1; simpa using hv1) hv2
        · exact absurd (by rw [← hst, ← hlog] at hv2; simpa using hv2) hv1
        · simp only [PMF.pure_bind, PMF.pure_map]
          exact coupled_pure (Or.inr ⟨rfl, rfl, rfl,
            rCpl_lt_ro G Sg trs h _ sv.2 (hro1 sv _ rfl hsv)⟩)
      · simp only [Option.getD_some]
        simp only [hro, roAt_tinterp_inl, PMF.bind_map, PMF.bind_bind]
        refine coupled_bind (coupled_same_supp _) ?_
        rintro sv _ ⟨rfl, hsv⟩
        simp only [Function.comp_apply]
        split_ifs with hv1 hv2 hv2
        · simp only [roAt_tinterp_inl, PMF.bind_map]
          refine coupled_bind (coupled_same_supp _) ?_
          rintro cf _ ⟨rfl, hcf⟩
          simp only [Function.comp_apply]
          have h' := rCpl_lt_ro G Sg trs h (Function.update s₂.c.lt r.peer (some l)) cf.2
            (hro2 sv cf _ _ rfl rfl hsv hcf)
          rw [← PMF.map_bind]
          exact ((red_deliverTR G Sg trs hT h'
            (sInv_congr G Sg trs (c := c) (i := inp) (p := none) rfl rfl rfl hinv)
            (z := (sid, pid))
            (s₂ := { s₂ with
              c := { s₂.c with
                lt := Function.update s₂.c.lt r.peer (some l)
                ro := cf.2 } }) hx hk (Z := .inl (G.exp Y' xo)) (X' := G.pub xo) (Ys := Y')
            (vk := l.1) (σ := σ) (sf := sf) (by rw [ite_eq_left hcond.1, ite_eq_left hcond.1])
            (fun _ => by simp [shareR, he]) (fun hr => absurd (hcond.1.symm.trans hr) (by simp))
            (fun _ => ⟨some xo, by rw [hcl]; exact he, fun h' => by cases h'⟩) cf.1 _).mono hpost)
        · exact absurd (by rw [hst, hlog] at hv1; simpa using hv1) hv2
        · exact absurd (by rw [← hst, ← hlog] at hv2; simpa using hv2) hv1
        · simp only [PMF.pure_bind, PMF.pure_map]
          exact coupled_pure (Or.inr ⟨rfl, rfl, rfl,
            rCpl_lt_ro G Sg trs h _ sv.2 (hro1 sv _ rfl hsv)⟩)

/-- **The coupling of a completion** from related states. -/
theorem redR_compl (hT : TrInj trs) (j : ℕ) (x y : S) (s₁ : HStR S W Tr VK SK Sig Sec)
    (s₂ : RWR S W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) (he : isCompl e = true)
    (h : IR G Sg trs j x y s₁ s₂) :
    Coupled (hOxR (tlsDHAlg G Sg trs) j x s₁ (embE e))
      (redOR G Sg trs j (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) s₂ (embE e))
      (PostR G Sg trs j x y) := by
  obtain ⟨s₂, xs₂⟩ := s₂
  have hxs : xs₂ = s₁.1.1.1.2 := h.xs
  subst hxs
  rcases e with h' | (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X'⟩ | ⟨sid, pid, Y', σ, sf⟩ |
    ⟨sid, pid, cfin⟩ | w) <;> simp only [isCompl, Bool.false_eq_true] at he
  · refine (coupled_supp (redR_cliRecv_core G Sg trs hT j x y s₁ s₂ sid pid Y' σ sf h.rc
      h.sinv)).mono ?_
    rintro a b ⟨hab, ha, hb⟩
    refine postR_of G Sg trs hT h a b ha ?_ hab
    change b ∈ ((cliRecvTR G Sg trs (ddhOracle (gapDHDef G)) (G.pub x) s₂ s₁.1.1.1.2 (sid, pid)
      Y' σ sf).map fun p => (embO (S := S) p.1, (p.2, s₁.1.1.1.2))).support at hb
    rw [PMF.support_map] at hb
    obtain ⟨p, hp, rfl⟩ := hb
    exact cliRecvTR_srv G Sg trs _ _ s₂ _ _ _ _ _ p hp
  · refine (coupled_supp (redR_srvFin_core G Sg trs hT j x y s₁ s₂ sid pid cfin h.rc
      h.sinv)).mono ?_
    rintro a b ⟨hab, ha, hb⟩
    refine postR_of G Sg trs hT h a b ha ?_ hab
    simp only [embE, redOR] at hb
    split at hb
    · rw [PMF.support_map] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact deliverTR_srv G trs _ _ s₂ _ _ _ _ _ _ p hp
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hb
      subst hb
      rfl

/-- **The coupling of the gap-DH hop with a reveal**, for every index `j` and challenge exponents
`x`, `y`, with the relation `IR`. -/
theorem redCplR (hT : TrInj trs) (j : ℕ) (x y : S) : RedCplR G Sg trs j x y := by
  refine ⟨IR G Sg trs j x y, ⟨rCpl_init G Sg trs x y j, rfl, sInvR_init _, idxInv_init _ j x,
    fun _ _ _ _ h => by cases h⟩, fun s₁ s₂ d h => ?_⟩
  rcases embE_or_reveal d with ⟨e, rfl⟩ | ⟨sid, pid, rfl⟩
  · cases hc : isCompl e
    · exact redR_embE G Sg trs hT j x y s₁ s₂ e hc h
    · exact redR_compl G Sg trs hT j x y s₁ s₂ e hc h
  · exact red_reveal G Sg trs hT j x y s₁ s₂ sid pid h

end CplR

/-! ## The realization with a reveal under gap Diffie–Hellman -/

section Final

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **TLS 1.3 with an early state reveal realizes the unilaterally authenticated key exchange with
the reveal port behind `tlsRevSim`, under gap Diffie–Hellman.** Ideal functionality:
`F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true`. Real world: the real protocol with a
reveal `tlsRevRealOf (tlsDHAlg G Sg trs)`. Simulator: `tlsRevSim`. For injective transcript
operations, every finite set of servers `P` and every environment `Z`, the distance is at most the
EUF-CMA bound `tlsSigBoundR` plus the gap Diffie–Hellman bound `tlsGdhBoundR` of the oracle
reduction of `Z` plus the collision bound. -/
theorem tlsRev_realizesSim_gapDH (hT : TrInj trs) (P : Finset PartyId) :
    RealizesSim (tlsRevRealOf (tlsDHAlg G Sg trs))
      (F_AKERImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true) (tlsRevSim (tlsDHAlg G Sg trs))
      (fun _ Z =>
        tlsSigBoundR (tlsDHAlg G Sg trs) P
          ((OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).reduction Z) +
        tlsGdhBoundR G Sg trs Z.input.rounds
          ((OProt.oracle (Q := TROEv W Tr Sig Sec) (A := TROOut S W VK SK Sig Sec)).reduction Z) +
        tlsCollBound S Z.input.rounds) :=
  fun ζ Z => (tlsRev_realizesSim_keyColl G Sg trs hT P ζ Z).trans
    (by
      dsimp only
      gcongr
      exact keyProbR_le_gapDH_of_coupling G Sg trs (fun j x y => redCplR G Sg trs hT j x y) _ _
        (OProt.isQueryBound_oracle_reduction Z))

end Final

end CatCrypt.Crypto.AKE.TLSRevealRed

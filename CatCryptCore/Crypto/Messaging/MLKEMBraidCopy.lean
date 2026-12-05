/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidSys
public import CatCryptCore.Crypto.Messaging.MLKEMBraid

/-!
# The typed Braid game with relabelled receives

The typed SCKA game `sckaTKeyed C q ideal` and the game `sckaTKeyedCopy C q ideal` whose
receives record, for a key `(t, I)` they output, the key of epoch `t` of the peer when the peer
has one. For the ML-KEM Braid, under the split law and the correctness of the incremental KEM,
the two games are indistinguishable: the relabelling is the identity on every reachable state.

* `SckaData.conf`, `SckaData.ofConf` — typed cells as a configuration of the runs of Figure 1,
  and back.
* `sckaTSendTail_ok`, `sckaTRecv_ok` — a send or receive whose step of Figure 1 keeps every
  assertion returns with the cells of that step.
* `sckaTChall_support`, `sckaTCorr_support` — challenges and corruptions never abort and change
  only `Challenged` and `Exposed`.
* `sckaTRecvCopy`, `sckaTBodyCopy`, `sckaTKeyedCopy`, `sckaTSysCopy` — the game with
  relabelled receives.
* `braidRecv_key_peer`, `sckaTRecvCopy_eq_braid` — under `BraidInv`, the key a receive outputs
  is the peer's key of its epoch when the peer has one, so the relabelled receive is the
  receive.
* `BraidTStInv`, `braidTStInv_pres` — the invariant of the typed Braid game (no abort; initial
  cells before the initialisation, `BraidInv` after it), kept by every call.
* `sckaTKeyedCopy_accept`, `braid_adv_sckaTSysCopy` — the exact hop: under `K.SplitLaw` and
  `K.Correct`, no environment distinguishes `sckaTSys (mlkemBraid K E kdf) q ideal` from
  `sckaTSysCopy (mlkemBraid K E kdf) q ideal`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Steps

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- The configuration of the runs of Figure 1 read from typed cells, with every assertion
held. -/
def SckaData.conf (d : SckaData St Msg Key) : SCKAConf St Msg Key :=
  ⟨d.st, d.tcur, d.keys, d.msgs, true⟩

/-- Typed cells with the states, epochs, keys and messages of a configuration. -/
def SckaData.ofConf (d : SckaData St Msg Key) (c : SCKAConf St Msg Key) :
    SckaData St Msg Key :=
  { d with st := c.st, tcur := c.tcur, keys := c.keys, msgs := c.msgs }

/-- **A send that keeps the assertions.** When the step of Figure 1 keeps every assertion, the
typed end of the send returns, and its cells are those of the step. -/
theorem sckaTSendTail_ok (P : SCKAParty) (r : Co) (leak : Bool) (d : SckaData St Msg Key)
    (h : (C.step d.conf (.send P r)).ok = true) :
    ∃ vs, sckaTSendTail C P (C.send P (d.st P) r) r leak d =
      PMF.pure (.ret vs, d.ofConf (C.step d.conf (.send P r)), []) := by
  rcases hs : C.send P (d.st P) r with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩ <;>
  simp only [SCKADef.step, SckaData.conf, SckaData.ofConf, hs, SCKAConf.record, Bool.true_and,
    Bool.and_eq_true, decide_eq_true_eq, Function.update_self] at h ⊢ <;>
  simp only [sckaTSendTail, sckaTRecord, h, ite_true, Function.update_self] <;>
  exact ⟨_, rfl⟩

/-- **A receive that keeps the assertions.** When the step of Figure 1 keeps every assertion,
the typed receive yields with unchanged cells when the message was not sent, and otherwise
returns with the cells of the step. -/
theorem sckaTRecv_ok (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key)
    (h : (C.step d.conf (.recv P n)).ok = true) :
    sckaTRecv C P n d = PMF.pure (.yield, d, []) ∨
      ∃ vs, sckaTRecv C P n d =
        PMF.pure (.ret vs, d.ofConf (C.step d.conf (.recv P n)), []) := by
  cases hm : msgAt (d.msgs P.other) n with
  | none =>
    left
    simp only [sckaTRecv, hm, sckaTYield]
  | some p =>
    right
    obtain ⟨ρ, ts⟩ := p
    rcases hro : C.recv P (d.st P) ρ with ⟨o, tr, s'⟩
    rcases o with _ | ⟨t, I⟩ <;>
    simp only [SCKADef.step, SckaData.conf, SckaData.ofConf, hm, hro, SCKAConf.record,
      Bool.true_and, Bool.and_eq_true, beq_iff_eq, Function.update_self] at h ⊢ <;>
    (have htr : tr = ts := by first | exact h.1 | exact h.1.1) <;>
    subst htr <;>
    simp only [sckaTRecv, sckaTRecord, hm, hro, h, ite_true, Function.update_self] <;>
    exact ⟨_, rfl⟩

omit [DecidableEq St] [Inhabited St] [DecidableEq Msg] [Inhabited Msg] [DecidableEq Key]
  [Inhabited Key] [Fintype Key] [Nonempty Key] in
/-- Reading back the configuration of typed cells built from a configuration whose assertions
hold. -/
theorem SckaData.conf_ofConf (d : SckaData St Msg Key) (c : SCKAConf St Msg Key)
    (h : c.ok = true) : (d.ofConf c).conf = c := by
  cases c
  simp only [SckaData.ofConf, SckaData.conf] at h ⊢
  rw [h]

/-- The receive of typed cells with a recorded key relabelled: a key `(t, I)` output by the
receive is recorded as the key of epoch `t` of the peer when the peer has one. -/
noncomputable def sckaTRecvCopy (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    PMF (SckaTRes C) :=
  match msgAt (d.msgs P.other) n with
  | none => sckaTYield C d
  | some (ρ, ts) =>
    let ro := C.recv P (d.st P) ρ
    let d₁ := { d with st := Function.update d.st P ro.2.2 }
    if ro.2.1 = ts then
      let d₂ := { d₁ with tcur := Function.update d₁.tcur P (max (d₁.tcur P) ro.2.1) }
      let rest : SckaData St Msg Key → PMF (SckaTRes C) := fun d =>
        if keysPrefix (d.keys P) (d.tcur P) = true then
          PMF.pure (.ret [⟨SckaTy.nat, ro.2.1⟩, ⟨SckaTy.bool, ro.1.isSome⟩,
            ⟨SckaTy.nat, (ro.1.map Prod.fst).getD 0⟩], d, [])
        else sckaTViol C d
      match ro.1 with
      | some (t, I) => sckaTRecord C P t (((d₂.keys P.other).lookup t).getD I) d₂ rest
      | none => rest d₂
    else sckaTViol C d₁

/-- The typed bodies with the relabelled receive. -/
noncomputable def sckaTBodyCopy (ideal : Bool) : (o : SckaOrc) → sckaArg o →
    SckaData St Msg Key → PMF (SckaTRes C)
  | .init, _ => sckaTInit C
  | .send P, b => sckaTSend C P b
  | .recv P, n => sckaTRecvCopy C P n
  | .chall, t => sckaTChall C ideal t
  | .corr P, _ => sckaTCorr C P

variable (q : ℕ)

/-- **The typed SCKA game with relabelled receives**: the game `sckaTKeyed C q ideal` whose
receives record the peer's key of the epoch when the peer has one. -/
noncomputable def sckaTKeyedCopy (ideal : Bool) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) where
  Key := Unit
  State := SckaTSt IK St Msg Key Co q
  keyDist := PMF.pure ()
  oracle _ s a :=
    if s.stopped || s.used a.1 a.2.1 || !s.avail q a.1 then PMF.pure ((none, []), s)
    else (sckaTBodyCopy C ideal a.1 a.2.2 s.data).map fun x =>
      ((some ⟨a.1, x.1⟩, x.2.2),
        { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
          stopped := s.stopped || x.1.isAbort
          data := x.2.1 })
  init := ⟨fun _ _ => false, false, sckaData0⟩

/-- A challenge never aborts and changes only the set `Challenged`. -/
theorem sckaTChall_support (ideal : Bool) (t : ℕ) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTChall C ideal t d).support, y.1.isAbort = false ∧ y.2.1.conf = d.conf := by
  intro y hy
  unfold sckaTChall at hy
  split_ifs at hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl⟩
  · have hout : ∀ I, ∀ y ∈ (sckaTChallOut C ideal t I d).support,
        y.1.isAbort = false ∧ y.2.1.conf = d.conf := by
      intro I y hy
      unfold sckaTChallOut at hy
      split_ifs at hy
      · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hy
        obtain ⟨_, _, rfl⟩ := hy
        exact ⟨rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨rfl, rfl⟩
    revert hy
    rcases (d.keys .A).lookup t with _ | I <;> rcases (d.keys .B).lookup t with _ | I' <;>
      intro hy
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨rfl, rfl⟩
    · exact hout I' y hy
    · exact hout I y hy
    · exact hout I y hy

/-- A corruption never aborts and changes only the set `Exposed`. -/
theorem sckaTCorr_support (P : SCKAParty) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTCorr C P d).support, y.1.isAbort = false ∧ y.2.1.conf = d.conf := by
  intro y hy
  unfold sckaTCorr at hy
  split_ifs at hy <;>
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl⟩

/-- The system of the typed SCKA game with relabelled receives. -/
noncomputable def sckaTSysCopy (ideal : Bool) :=
  OProt.oracle.sys (sckaTKeyedCopy C q ideal)

end Steps

/-- An identity map of oracle states under an invariant: two oracles that agree on the states of
an invariant kept by the first give equal runs from such a state. -/
private theorem run_eq_of_inv {S D R α : Type} (O O' : S → D → PMF (R × S)) (Inv : S → Prop)
    (hInv : ∀ s d, Inv s → ∀ x ∈ (O s d).support, Inv x.2)
    (hO : ∀ s d, Inv s → O s d = O' s d) (A : OracleAdv D R α) (s : S) (hs : Inv s) :
    OracleAdv.run O A s = OracleAdv.run O' A s := by
  induction A generalizing s with
  | ret a => rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    exact congrArg _ (funext fun b => ih b s hs)
  | query d k ih =>
    simp only [OracleAdv.run_query]
    rw [← hO s d hs]
    exact PMF.bind_congr_support _ _ _ fun x hx => ih x.1 x.2 (hInv s d hs x hx)

/-- A delivered message is a recorded message. -/
theorem msgAt_mem_of_eq_some {M : Type} {ms : List (M × ℕ)} {n : ℕ} {x : M × ℕ}
    (h : msgAt ms n = some x) : x ∈ ms := by
  cases n with
  | zero => simp [msgAt] at h
  | succ n => exact List.mem_of_getElem? h

section Braid

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] in
/-- **Relabelling is the identity on Braid runs.** Under the invariant of the Braid runs, a key
`(t, I)` output by a receive of a recorded message is the key of epoch `t` of the peer when the
peer has one. -/
theorem braidRecv_key_peer {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key}
    (hinv : BraidInv K E kdf c) (P : SCKAParty) {n : ℕ} {ρ : BraidMsg Ch} {ts t : ℕ} {I : Key}
    (hm : msgAt (c.msgs P.other) n = some (ρ, ts))
    (hk : (braidRecv K E kdf (c.st P) ρ).1 = some (t, I)) :
    ((c.keys P.other).lookup t).getD I = I := by
  obtain ⟨κ, -, hpos, -, hkeys, hpair, hmsgs⟩ := hinv
  have hmsg := hmsgs P.other _ (msgAt_mem_of_eq_some hm)
  rw [party_other_other] at hmsg
  obtain ⟨⟨κ', -, hks⟩, -⟩ := braidRecv_step (hpos P) (pairOr_party hpair P)
    (e' := ρ.epoch) (body := ρ.body) (ts := ts) hmsg
  simp only [braidRecv] at hk
  rw [hk] at hks
  obtain ⟨-, -, -, hle, -⟩ := hks
  rw [hkeys, lookup_keyList]
  split_ifs with h
  · simp only [Option.getD_some]
    exact hle (by omega)
  · rfl

/-- Under the invariant of the Braid runs, the relabelled receive is the receive. -/
theorem sckaTRecvCopy_eq_braid (P : SCKAParty) (n : ℕ)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hinv : BraidInv K E kdf d.conf) :
    sckaTRecvCopy (mlkemBraid K E kdf) P n d = sckaTRecv (mlkemBraid K E kdf) P n d := by
  unfold sckaTRecvCopy sckaTRecv
  cases hm : msgAt (d.msgs P.other) n with
  | none => rfl
  | some p =>
    obtain ⟨ρ, ts⟩ := p
    rcases hro : (mlkemBraid K E kdf).recv P (d.st P) ρ with ⟨o, tr, s'⟩
    rcases o with _ | ⟨t, I⟩
    · simp only [hro]
    · have hpeer := braidRecv_key_peer K E kdf hinv P (c := d.conf) hm
        (t := t) (I := I) (congrArg Prod.fst hro)
      simp only [SckaData.conf] at hpeer
      simp only [hro, hpeer]

/-- Under the invariant of the Braid runs, a send never aborts and keeps the invariant. -/
theorem braid_sckaTSend_support (hs : K.SplitLaw) (hc : K.Correct) (P : SCKAParty)
    (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hinv : BraidInv K E kdf d.conf) :
    ∀ y ∈ (sckaTSend (mlkemBraid K E kdf) P leak d).support,
      y.1.isAbort = false ∧ BraidInv K E kdf y.2.1.conf := by
  intro y hy
  simp only [sckaTSend, PMF.mem_support_bind_iff] at hy
  obtain ⟨r, -, hy⟩ := hy
  have hstep := braidInv_step hs hc hinv (.send P r)
  have hok : ((mlkemBraid K E kdf).step d.conf (.send P r)).ok = true := by
    obtain ⟨κ, hok, -⟩ := hstep
    exact hok
  have htail : ∀ (d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) (lk : Bool),
      d'.conf = d.conf → d'.st = d.st →
      ∀ y ∈ (sckaTSendTail (mlkemBraid K E kdf) P ((mlkemBraid K E kdf).send P (d.st P) r) r
        lk d').support, y.1.isAbort = false ∧ BraidInv K E kdf y.2.1.conf := by
    intro d' lk hd hst y hy
    have hok' : ((mlkemBraid K E kdf).step d'.conf (.send P r)).ok = true := by
      rw [hd]
      exact hok
    obtain ⟨vs, hvs⟩ := sckaTSendTail_ok (mlkemBraid K E kdf) P r lk d' hok'
    rw [hst] at hvs
    rw [hvs, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨rfl, ?_⟩
    rw [SckaData.conf_ofConf _ _ hok', hd]
    exact hstep
  cases leak
  · exact htail d false rfl rfl y hy
  · simp only [ite_true] at hy
    split_ifs at hy
    · exact htail _ true (by rfl) (by rfl) y hy
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨rfl, hinv⟩

/-- Under the invariant of the Braid runs, a receive never aborts and keeps the invariant. -/
theorem braid_sckaTRecv_support (P : SCKAParty) (n : ℕ)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hinv : BraidInv K E kdf d.conf) :
    ∀ y ∈ (sckaTRecv (mlkemBraid K E kdf) P n d).support,
      y.1.isAbort = false ∧ BraidInv K E kdf y.2.1.conf := by
  intro y hy
  have hstep := braidInv_recv hinv P n
  have hok : ((mlkemBraid K E kdf).step d.conf (.recv P n)).ok = true := by
    obtain ⟨κ, hok, -⟩ := hstep
    exact hok
  rcases sckaTRecv_ok (mlkemBraid K E kdf) P n d hok with h | ⟨vs, h⟩ <;>
    rw [h, PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy
  · exact ⟨rfl, hinv⟩
  · refine ⟨rfl, ?_⟩
    rw [SckaData.conf_ofConf _ _ hok]
    exact hstep

/-- The initialisation of the Braid from the initial cells never aborts and establishes the
invariant of the Braid runs. -/
theorem braid_sckaTInit_support :
    ∀ y ∈ (sckaTInit (mlkemBraid K E kdf)
        (sckaData0 : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)).support,
      y.1.isAbort = false ∧ BraidInv K E kdf y.2.1.conf := by
  intro y hy
  simp only [sckaTInit, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hy
  obtain ⟨k, -, rfl⟩ := hy
  exact ⟨rfl, braidInv_init⟩

variable (q : ℕ)

/-- **The invariant of the typed Braid game**: the game has not aborted; either the
initialisation has not been called and the cells are the initial ones, or it has been called
and the cells satisfy the invariant of the Braid runs. -/
def BraidTStInv (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) :
    Prop :=
  s.stopped = false ∧ ((s.used .init () = false ∧ s.data = sckaData0) ∨
    (s.used .init () = true ∧ BraidInv K E kdf s.data.conf))

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] in
/-- A call of an oracle other than the initialisation leaves whether the initialisation has
been called. -/
theorem sckaTSt_used_update_init
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (o : (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q).Orc)
    (ho : o ≠ SckaOrc.init)
    (v : (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q).Idx o → Bool) :
    Function.update s.used o v SckaOrc.init () = s.used SckaOrc.init () := by
  rw [Function.update_of_ne (Ne.symm ho)]

/-- **The invariant of the typed Braid game is kept** by every call: the calls never abort, and
the cells keep the invariant of the Braid runs once the initialisation has been called. -/
theorem braidTStInv_pres (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (h : BraidTStInv K E kdf q s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    ∀ x ∈ ((sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle () s a).support,
      BraidTStInv K E kdf q x.2 := by
  intro x hx
  obtain ⟨o, i, arg⟩ := a
  by_cases hb : (s.stopped || s.used o i || !s.avail q o) = true
  · simp only [sckaTKeyed] at hx
    rw [ite_eq_left hb, PMF.support_pure] at hx
    have hx' : x = ((none, []), s) := hx
    subst hx'
    exact h
  · simp only [sckaTKeyed] at hx
    rw [ite_eq_right hb] at hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    obtain ⟨hst, ⟨hu, hd⟩ | ⟨hu, hinv⟩⟩ := h
    · rcases o with _ | P | P | _ | P
      · rw [hd] at hy
        obtain ⟨hab, hinv'⟩ := braid_sckaTInit_support K E kdf y hy
        refine ⟨by simp only [hst, hab, Bool.or_self], Or.inr ⟨?_, hinv'⟩⟩
        cases i
        rfl
      all_goals
        exfalso
        apply hb
        simp only [SckaTSt.avail, hu, Bool.not_false, Bool.or_true]
    · rcases o with _ | P | P | _ | P
      · exfalso
        apply hb
        cases i
        simp only [hu, Bool.or_true, Bool.true_or]
      · obtain ⟨hab, hinv'⟩ := braid_sckaTSend_support K E kdf hs hc P arg s.data hinv y hy
        refine ⟨by simp only [hst, hab, Bool.or_self], Or.inr ⟨?_, hinv'⟩⟩
        grind [sckaTSt_used_update_init]
      · obtain ⟨hab, hinv'⟩ := braid_sckaTRecv_support K E kdf P arg s.data hinv y hy
        refine ⟨by simp only [hst, hab, Bool.or_self], Or.inr ⟨?_, hinv'⟩⟩
        grind [sckaTSt_used_update_init]
      · obtain ⟨hab, hconf⟩ := sckaTChall_support (mlkemBraid K E kdf) ideal arg s.data y hy
        refine ⟨by simp only [hst, hab, Bool.or_self], Or.inr ⟨?_, hconf ▸ hinv⟩⟩
        grind [sckaTSt_used_update_init]
      · obtain ⟨hab, hconf⟩ := sckaTCorr_support (mlkemBraid K E kdf) P s.data y hy
        refine ⟨by simp only [hst, hab, Bool.or_self], Or.inr ⟨?_, hconf ▸ hinv⟩⟩
        grind [sckaTSt_used_update_init]

/-- Under the invariant of the typed Braid game, a call of the game with relabelled receives
is a call of the game. -/
theorem sckaTKeyedCopy_oracle_eq (ideal : Bool)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (h : BraidTStInv K E kdf q s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    (sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle () s a =
      (sckaTKeyedCopy (mlkemBraid K E kdf) q ideal).oracle () s a := by
  obtain ⟨o, i, arg⟩ := a
  simp only [sckaTKeyed, sckaTKeyedCopy]
  by_cases hb : (s.stopped || s.used o i || !s.avail q o) = true
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]
    rcases o with _ | P | P | _ | P
    · rfl
    · rfl
    · obtain ⟨-, ⟨hu, -⟩ | ⟨-, hinv⟩⟩ := h
      · exfalso
        apply hb
        simp only [SckaTSt.avail, hu, Bool.not_false, Bool.or_true]
      · change PMF.map _ (sckaTRecv (mlkemBraid K E kdf) P arg s.data) =
          PMF.map _ (sckaTRecvCopy (mlkemBraid K E kdf) P arg s.data)
        rw [sckaTRecvCopy_eq_braid K E kdf P arg s.data hinv]
    · rfl
    · rfl

/-- The initial state of the typed Braid game satisfies its invariant. -/
theorem braidTStInv_init (ideal : Bool) :
    BraidTStInv K E kdf q (sckaTKeyed (mlkemBraid K E kdf) q ideal).init :=
  ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- **The relabelling hop.** Under the split law and the correctness of the incremental KEM,
the typed Braid game and the game with relabelled receives accept every adversary with the same
probability. -/
theorem sckaTKeyedCopy_accept (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (sckaTKeyed (mlkemBraid K E kdf) q ideal).accept B =
      (sckaTKeyedCopy (mlkemBraid K E kdf) q ideal).accept B := by
  have hrun := run_eq_of_inv ((sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle ())
    ((sckaTKeyedCopy (mlkemBraid K E kdf) q ideal).oracle ()) (BraidTStInv K E kdf q)
    (fun s a h => braidTStInv_pres K E kdf q hs hc ideal s h a)
    (fun s a h => sckaTKeyedCopy_oracle_eq K E kdf q ideal s h a) B _
    (braidTStInv_init K E kdf q ideal)
  unfold KeyedGame.accept
  change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle k) B
        (sckaTKeyed (mlkemBraid K E kdf) q ideal).init).map Prod.fst) true =
    ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedCopy (mlkemBraid K E kdf) q ideal).oracle k) B
        (sckaTKeyed (mlkemBraid K E kdf) q ideal).init).map Prod.fst) true
  rw [PMF.pure_bind, PMF.pure_bind, hrun]
  rfl

/-- **The exact correctness hop.** Under the split law and the correctness of the incremental
KEM, no environment distinguishes the typed Braid system from the system with relabelled
receives. -/
theorem braid_adv_sckaTSysCopy (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool) {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key
      (KC × EC) q)) (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key
      (KC × EC) q))) ζ) :
    adv (sckaTSys (mlkemBraid K E kdf) q ideal) (sckaTSysCopy (mlkemBraid K E kdf) q ideal) Z =
      0 := by
  rw [sckaTSys, sckaTSysCopy, OProt.adv_sys, KeyedGame.advantage,
    sckaTKeyedCopy_accept K E kdf q hs hc ideal, absDiff_self]

end Braid

end CatCrypt.Crypto.Messaging

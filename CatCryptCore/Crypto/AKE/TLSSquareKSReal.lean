/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKS

/-!
# Key-schedule real game: corner A of the square

The handshake over the real key schedule (`tlsRealKS`) realizes, at distance zero, the real
handshake with the fixed key derivation `ksFixed` (the closed forms of the schedule), in which the
`kdf` event is answered `ack` without a change of state (`gameKAck`). The main result is
`tlsRealKS_realizes_fixed`, generic in the group, the key-schedule functions, the labels, the
source distribution and the algorithms; its hypotheses are that the labels of the eight expanded
names are present (`LabsOK`), that the six traffic and application names are outputs
(`OutsOK`), and the hello law `HelloLaw` on the transcript operations.

Contents.
* `HubSteps`: the hub steps (`hub_oracle`, `run_xpd_chain`, `gks_xtr_pure`, ...), generic in the
  instance.
* `SodhLogOK`, `dhRep_spec`, `sodh_xtr_real`: the DH-source step returns a representative whose
  exponent relates to the queried share, and keeps the log invariant.
* `sodhPar`, `sI`: the instance `tlsInst` over the DH source with the handle chain checker `true`.
* `hub_srcXtr`, `hub_srcOwn`: the source queries at hub level.
* `gks_q_xpd`, `gks_q_xtr`, `gks_q_get`, `gks_q_xtrSrc`: the key-schedule queries as point
  masses, with the resulting update of the key packages.

* `hv`, `HubOK`, `run_hsSecrets`, `run_appKeys`: the closed forms of the handshake and the
  application secrets and the invariant of the components of the key schedule under the seven and
  the ten queries of an activation.
* `tlsOf`, `KInv`, `EvSpec`, `tlsRealKS_realizes_fixed_of_events`: the state map and the
  reduction of the realization to the event specification.
* `evSpec`: the event specification at the eleven events, from `ev_inl`, `ev_idle`, `ev_poll`,
  `ev_pub`, `ev_corrupt`, `ev_hello`, `ev_srvRecv`, `ev_cliRecv`, `ev_srvFin`, `ev_kdf`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par SrcReps sodhSource sodhStep SodhSt Pat patAct sortH dhRep Lab KH)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

section HubSteps

variable {N L SH SQ SA Wt At Ht St : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq Wt] [DecidableEq At] [DecidableEq Ht] [DecidableEq St] [Fintype N]
  {I : KDInst N L SH SQ SA Wt At Ht St} {g : Cfg N}

/-- The state of the key package of `n` in a state of the components of the hub. -/
def kp (s : isumState (comp I g)) (n : N) : KPSt N L SH Wt At Ht St := (s (.key n)).2

/-- The state of the components with the state `σ` of the key package of `n`. -/
def putK (s : isumState (comp I g)) (n : N) (σ : KPSt N L SH Wt At Ht St) :
    isumState (comp I g) :=
  Function.update s (.key n) (some (), σ)

/-- The state of the components with the list `l` of hashed arguments. -/
def putH (s : isumState (comp I g)) (l : List At) : isumState (comp I g) :=
  Function.update s .hash (some (), l)

/-- The state of the source of `n` in a state of the components of the hub. -/
def srcSt (s : isumState (comp I g)) (n : N) : ((I.src n).game (g.s n)).State := (s (.src n)).2.2

/-- The state of the components with the key `k` and the state `σ` of the source of `n`. -/
def putS (s : isumState (comp I g)) (n : N) (k : ((I.src n).game (g.s n)).Key)
    (σ : ((I.src n).game (g.s n)).State) : isumState (comp I g) :=
  Function.update s (.src n) (some k, ((), σ))

/-- The key package of `m` after a write of the key package of `n`. -/
@[simp] theorem kp_putK (s : isumState (comp I g)) (n m : N) (σ : KPSt N L SH Wt At Ht St) :
    kp (putK s n σ) m = if m = n then σ else kp s m := by
  by_cases h : m = n
  · subst h
    simp [kp, putK]
  · simp only [h, ↓reduceIte]
    unfold kp putK
    rw [Function.update_of_ne (by simpa using h)]

/-- The key packages after a write of the hash. -/
@[simp] theorem kp_putH (s : isumState (comp I g)) (l : List At) (m : N) :
    kp (putH s l) m = kp s m := by
  unfold kp putH
  rw [Function.update_of_ne (by simp)]

/-- The key packages after a write of a source. -/
@[simp] theorem kp_putS (s : isumState (comp I g)) (n m : N) (k : ((I.src n).game (g.s n)).Key)
    (σ : ((I.src n).game (g.s n)).State) : kp (putS s n k σ) m = kp s m := by
  unfold kp putS
  rw [Function.update_of_ne (by simp)]

/-- The sources after a write of a key package. -/
@[simp] theorem srcSt_putK (s : isumState (comp I g)) (n m : N) (σ : KPSt N L SH Wt At Ht St) :
    srcSt (putK s n σ) m = srcSt s m := by
  unfold srcSt putK
  rw [Function.update_of_ne (by simp)]

/-- The sources after a write of the hash. -/
@[simp] theorem srcSt_putH (s : isumState (comp I g)) (l : List At) (m : N) :
    srcSt (putH s l) m = srcSt s m := by
  unfold srcSt putH
  rw [Function.update_of_ne (by simp)]

/-- The source of `n` after its write. -/
@[simp] theorem srcSt_putS (s : isumState (comp I g)) (n : N) (k : ((I.src n).game (g.s n)).Key)
    (σ : ((I.src n).game (g.s n)).State) : srcSt (putS s n k σ) n = σ := by
  unfold srcSt putS
  rw [Function.update_self]

/-- **One query of the hub** that has not ended: the lazy step of the component, with the end of
the game read off the answer. -/
theorem hub_oracle (k : (hub I g).Key) (s : isumState (comp I g))
    (q : HQ N L SH SQ Wt At Ht St) :
    (hub I g).oracle k (none, s) q =
      (lazyStep (comp I g q.1) (s q.1) q.2).map fun r =>
        (⟨q.1, r.1⟩, (endA ⟨q.1, r.1⟩, Function.update s q.1 r.2)) := by
  change OracleAdv.simOracle (latchProt endA deadA).impl (isumOracle (comp I g)) (none, s) q = _
  rw [simOracle_latch_none, isumOracle, PMF.map_comp]
  rfl

/-- **A deterministic step of a key package** as a query of the hub. -/
theorem hub_key (k : (hub I g).Key) (s : isumState (comp I g)) (n : N)
    (c : CQ N L SH SQ Wt At Ht St) (r : CA N SH SA At Ht St × KPSt N L SH Wt At Ht St)
    (h : keyStep I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) (kp s n) c = PMF.pure r) :
    (hub I g).oracle k (none, s) ⟨.key n, c⟩ =
      PMF.pure (⟨.key n, r.1⟩, (endA ⟨.key n, r.1⟩, putK s n r.2)) := by
  have he : ∀ o : Option (comp I g (.key n)).Key,
      o.elim (comp I g (.key n)).keyDist PMF.pure = PMF.pure () := by
    intro o
    cases o <;> rfl
  have h2 : lazyStep (comp I g (.key n)) (s (.key n)) c = PMF.pure (r.1, (some (), r.2)) := by
    unfold lazyStep
    rw [he]
    exact (PMF.pure_bind _ _).trans ((congrArg (PMF.map _) h).trans (PMF.pure_map _ _))
  refine (hub_oracle k s _).trans ?_
  change (lazyStep (comp I g (.key n)) (s (.key n)) c).map _ = _
  rw [h2]
  exact PMF.pure_map _ _

/-- **The hash query of the hub** without the collision check. -/
theorem hub_hash (hc : g.c = false) (k : (hub I g).Key) (s : isumState (comp I g)) (a : At) :
    (hub I g).oracle k (none, s) ⟨.hash, .hash a⟩ =
      PMF.pure (⟨.hash, .dig (I.th a)⟩, (none, putH s (a :: (s .hash).2))) := by
  have he : ∀ o : Option (comp I g .hash).Key,
      o.elim (comp I g .hash).keyDist PMF.pure = PMF.pure () := by
    intro o
    cases o <;> rfl
  have h1 : (comp I g .hash).oracle () (s .hash).2 (.hash a) =
      PMF.pure (.dig (I.th a), a :: (s .hash).2) := by
    simp [comp, hashPkg, hc]
  have h2 : lazyStep (comp I g .hash) (s .hash) (.hash a) =
      PMF.pure (.dig (I.th a), (some (), a :: (s .hash).2)) := by
    unfold lazyStep
    rw [he]
    exact (PMF.pure_bind _ _).trans ((congrArg (PMF.map _) h1).trans (PMF.pure_map _ _))
  refine (hub_oracle k s _).trans ?_
  change (lazyStep (comp I g .hash) (s .hash) (.hash a)).map _ = _
  rw [h2]
  exact PMF.pure_map _ _

/-- The run of an evaluation under a key at a deterministic step of its key package. -/
theorem run_evalK (k : (hub I g).Key) (s : isumState (comp I g)) (h : GH N SH At) (n : N)
    (hn : h.name = n) (x : DIn L Wt Ht) (K : St → Bool → Pg N L SH SQ SA Wt At Ht St) (v : St)
    (hon : Bool) (σ' : KPSt N L SH Wt At Ht St)
    (hs : keyStep (SQ := SQ) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) (kp s n)
      (.eval h x) = PMF.pure ((.key v hon : CA N SH SA At Ht St), σ')) :
    OracleAdv.run ((hub I g).oracle k) (evalK h x K) (none, s) =
      OracleAdv.run ((hub I g).oracle k) (K v hon) (none, putK s n σ') := by
  subst hn
  erw [evalK, OracleAdv.run_query, hub_key k s _ _ _ hs, PMF.pure_bind]
  rfl

/-- The run of a read of a key at a deterministic step of its key package. -/
theorem run_getK (k : (hub I g).Key) (s : isumState (comp I g)) (h : GH N SH At) (n : N)
    (hn : h.name = n) (K : St → Bool → Pg N L SH SQ SA Wt At Ht St) (v : St)
    (hon : Bool) (σ' : KPSt N L SH Wt At Ht St)
    (hs : keyStep (SQ := SQ) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) (kp s n)
      (.get h) = PMF.pure ((.key v hon : CA N SH SA At Ht St), σ')) :
    OracleAdv.run ((hub I g).oracle k) (getK h K) (none, s) =
      OracleAdv.run ((hub I g).oracle k) (K v hon) (none, putK s n σ') := by
  subst hn
  erw [getK, OracleAdv.run_query, hub_key k s _ _ _ hs, PMF.pure_bind]
  rfl

/-- The run of a presence test at a deterministic step of its key package. -/
theorem run_hasK (k : (hub I g).Key) (s : isumState (comp I g)) (h h' : GH N SH At) (n : N)
    (hn : h.name = n) (K : Pg N L SH SQ SA Wt At Ht St) (σ' : KPSt N L SH Wt At Ht St)
    (hs : keyStep (SQ := SQ) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) (kp s n)
      (.has h) = PMF.pure ((.hdl h' : CA N SH SA At Ht St), σ')) :
    OracleAdv.run ((hub I g).oracle k) (hasK h K) (none, s) =
      OracleAdv.run ((hub I g).oracle k) K (none, putK s n σ') := by
  subst hn
  erw [hasK, OracleAdv.run_query, hub_key k s _ _ _ hs, PMF.pure_bind]
  rfl

/-- The run of a hash without the collision check. -/
theorem run_digK (hc : g.c = false) (k : (hub I g).Key) (s : isumState (comp I g)) (a : At)
    (K : Ht → Pg N L SH SQ SA Wt At Ht St) :
    OracleAdv.run ((hub I g).oracle k) (digK a K) (none, s) =
      OracleAdv.run ((hub I g).oracle k) (K (I.th a)) (none, putH s (a :: (s .hash).2)) := by
  erw [digK, OracleAdv.run_query, hub_hash hc, PMF.pure_bind]

/-- The run of a registration at a deterministic step of its key package. -/
theorem run_setK (k : (hub I g).Key) (s : isumState (comp I g)) (h h' : GH N SH At) (n : N)
    (hn : h.name = n) (hon : Bool) (v : St) (σ' : KPSt N L SH Wt At Ht St)
    (hs : keyStep (SQ := SQ) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) (kp s n)
      (.set h hon v) = PMF.pure ((.hdl h' : CA N SH SA At Ht St), σ')) :
    OracleAdv.run ((hub I g).oracle k) (setK h hon v) (none, s) =
      PMF.pure (((), ⟨.key n, .hdl h'⟩), (none, putK s n σ')) := by
  subst hn
  erw [setK, fwd, OracleAdv.run_query, hub_key k s _ _ _ hs, PMF.pure_bind]
  rfl

/-- **An extract query of the game** is the run of the extract step against the hub. -/
theorem gks_xtr (k : (hub I g).Key) (hs : (hub I g).State) (n : N) (h₁ h₂ : GH N SH At) :
    (gks I g).oracle k ((), (), hs) ⟨.key n, .xtr h₁ h₂⟩ =
      (OracleAdv.run ((hub I g).oracle k) (doXtr I n h₁ h₂) hs).map fun x =>
        (x.1.2, ((), (), x.2)) := by
  change OracleAdv.simOracle (outL I).impl
    (OracleAdv.simOracle (layer I allN).impl ((hub I g).oracle k)) ((), (), hs) _ = _
  simp only [OracleAdv.simOracle, OProt.impl, outL, layer, allN, fwd, ite_true, OracleAdv.bind,
    OracleAdv.run_query, OracleAdv.run_ret, OracleAdv.run_bind, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- **An expand query of the game** is the run of the expand step against the hub. -/
theorem gks_xpd (k : (hub I g).Key) (hs : (hub I g).State) (n : N) (h : GH N SH At) (a : At) :
    (gks I g).oracle k ((), (), hs) ⟨.key n, .xpd h a⟩ =
      (OracleAdv.run ((hub I g).oracle k) (doXpd I n h a) hs).map fun x =>
        (x.1.2, ((), (), x.2)) := by
  change OracleAdv.simOracle (outL I).impl
    (OracleAdv.simOracle (layer I allN).impl ((hub I g).oracle k)) ((), (), hs) _ = _
  simp only [OracleAdv.simOracle, OProt.impl, outL, layer, allN, fwd, ite_true, OracleAdv.bind,
    OracleAdv.run_query, OracleAdv.run_ret, OracleAdv.run_bind, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- **An own query of a source** of the game is the query of the hub. -/
theorem gks_srcOwn (k : (hub I g).Key) (hs : (hub I g).State) (n : N)
    (hk : I.G.kind n = .source) (q : SQ) :
    (gks I g).oracle k ((), (), hs) ⟨.src n, .srcOwn q⟩ =
      ((hub I g).oracle k hs ⟨.src n, .srcOwn q⟩).map fun x => (x.1, ((), (), x.2)) := by
  change OracleAdv.simOracle (outL I).impl
    (OracleAdv.simOracle (layer I allN).impl ((hub I g).oracle k)) ((), (), hs) _ = _
  simp only [OracleAdv.simOracle, OProt.impl, outL, layer, allN, fwd, hk, ite_true,
    OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- **A read of an output key** of the game is the query of the hub. -/
theorem gks_get (k : (hub I g).Key) (hs : (hub I g).State) (n : N) (h : GH N SH At)
    (hn : h.name = n) (ho : I.G.out n = true) :
    (gks I g).oracle k ((), (), hs) ⟨.key n, .get h⟩ =
      ((hub I g).oracle k hs ⟨.key n, .get h⟩).map fun x => (x.1, ((), (), x.2)) := by
  subst hn
  change OracleAdv.simOracle (outL I).impl
    (OracleAdv.simOracle (layer I allN).impl ((hub I g).oracle k)) ((), (), hs) _ = _
  simp only [OracleAdv.simOracle, OProt.impl, outL, layer, allN, fwd, ho, and_self, ite_true,
    OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- An extract query of the game at a deterministic run of the extract step. -/
theorem gks_xtr_pure (k : (hub I g).Key) (hs hs' : (hub I g).State) (n : N)
    (h₁ h₂ : GH N SH At) (a : HA N SH SA At Ht St)
    (hrun : OracleAdv.run ((hub I g).oracle k) (doXtr I n h₁ h₂) hs = PMF.pure (((), a), hs')) :
    (gks I g).oracle k ((), (), hs) ⟨.key n, .xtr h₁ h₂⟩ = PMF.pure (a, ((), (), hs')) := by
  rw [gks_xtr, hrun, PMF.pure_map]

/-- An expand query of the game at a deterministic run of the expand step. -/
theorem gks_xpd_pure (k : (hub I g).Key) (hs hs' : (hub I g).State) (n : N)
    (h : GH N SH At) (d : At) (a : HA N SH SA At Ht St)
    (hrun : OracleAdv.run ((hub I g).oracle k) (doXpd I n h d) hs = PMF.pure (((), a), hs')) :
    (gks I g).oracle k ((), (), hs) ⟨.key n, .xpd h d⟩ = PMF.pure (a, ((), (), hs')) := by
  rw [gks_xpd, hrun, PMF.pure_map]

/-! ## Steps of a real key package without a pattern -/

/-- The state of a key package after a registration without a pattern: kept when the handle
has a key, extended by the key otherwise. -/
def setZ (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At) (hon : Bool) (k : St) :
    KPSt N L SH Wt At Ht St :=
  match σ.tab h with
  | some _ => σ
  | none =>
    { σ with tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] }

omit [Fintype N] in
/-- A registration in a real key package without a pattern answers the handle. -/
theorem keyStep_set (u : PMF St) (f : St → DIn L Wt Ht → St) (dom : DIn L Wt Ht → Bool)
    (evl : Bool) (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At) (hon : Bool) (k : St) :
    keyStep (SQ := SQ) (SA := SA) u f dom false evl .Z σ (.set h hon k) =
      PMF.pure ((.hdl h : CA N SH SA At Ht St), setZ σ h hon k) := by
  cases hh : σ.tab h with
  | some y => simp only [keyStep, setZ, hh]
  | none =>
    simp only [keyStep, setZ, hh, Bool.false_and, Bool.false_eq_true, ite_false, PMF.pure_map,
      regK]
    cases logHonP σ.log k <;> rfl

omit [DecidableEq L] [DecidableEq Wt] [DecidableEq Ht] [DecidableEq St] [Fintype N] in
/-- The handle of a registration has a key afterwards: the key it had, or the registered one. -/
theorem setZ_tab_self (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At) (hon : Bool) (k : St) :
    ∃ w, (setZ σ h hon k).tab h = some w ∧ (σ.tab h = some w ∨ w.1 = k) := by
  unfold setZ
  cases hh : σ.tab h with
  | some y => exact ⟨y, hh, .inl rfl⟩
  | none => exact ⟨(k, hon), by simp, .inr rfl⟩

omit [DecidableEq L] [DecidableEq Wt] [DecidableEq Ht] [DecidableEq St] [Fintype N] in
/-- A key after a registration is at the registered handle or was there before. -/
theorem setZ_tab_of (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At) (hon : Bool) (k : St)
    (g' : GH N SH At) (w : St × Bool) (hw : (setZ σ h hon k).tab g' = some w) :
    g' = h ∨ σ.tab g' = some w := by
  unfold setZ at hw
  by_cases hg : g' = h
  · exact .inl hg
  · right
    cases hh : σ.tab h with
    | some y => simpa [hh] using hw
    | none => simpa [hh, Function.update_of_ne hg] using hw

omit [Fintype N] in
/-- An evaluation under a registered key of a real key package is the function of the key. -/
theorem keyStep_eval (u : PMF St) (f : St → DIn L Wt Ht → St) (dom : DIn L Wt Ht → Bool)
    (ideal : Bool) (pat : Pat) (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At)
    (x : DIn L Wt Ht) (y : St × Bool) (hy : σ.tab h = some y) (hd : dom x = true) :
    keyStep (SQ := SQ) (SA := SA) u f dom ideal false pat σ (.eval h x) =
      PMF.pure ((.key (f y.1 x) y.2 : CA N SH SA At Ht St), σ) := by
  simp [keyStep, hy, hd]

omit [Fintype N] in
/-- A read of a registered key answers the key. -/
theorem keyStep_get (u : PMF St) (f : St → DIn L Wt Ht → St) (dom : DIn L Wt Ht → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At)
    (y : St × Bool) (hy : σ.tab h = some y) :
    keyStep (SQ := SQ) (SA := SA) u f dom ideal evl pat σ (.get h) =
      PMF.pure ((.key y.1 y.2 : CA N SH SA At Ht St), σ) := by
  simp [keyStep, hy]

omit [Fintype N] in
/-- A presence test of a registered key answers the handle. -/
theorem keyStep_has (u : PMF St) (f : St → DIn L Wt Ht → St) (dom : DIn L Wt Ht → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At)
    (y : St × Bool) (hy : σ.tab h = some y) :
    keyStep (SQ := SQ) (SA := SA) u f dom ideal evl pat σ (.has h) =
      PMF.pure ((.hdl h : CA N SH SA At Ht St), σ) := by
  simp [keyStep, hy]

/-- A key package read through a write of the same state at another name. -/
@[simp] theorem ite_kp_self (s : isumState (comp I g)) (n m : N) :
    (if m = n then kp s n else kp s m) = kp s m := by
  split_ifs with h
  · rw [h]
  · rfl

/-- **The run of an evaluation followed by a registration** against the hub: the answer is the
registered handle, the key packages other than that of the registered name and the sources are
kept, and the key package of the registered name is extended by the evaluated key. -/
theorem run_eval_set (k : (hub I g).Key) (s : isumState (comp I g)) (h H : GH N SH At)
    (p n : N) (hp : h.name = p) (hH : H.name = n) (x : DIn L Wt Ht) (y : St × Bool) (v : St)
    (hv : I.f p y.1 x = v) (hE : g.E p = false) (htab : (kp s p).tab h = some y)
    (hdom : I.G.dom p x = true)
    (hset : ∀ σ hon v, keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n)
      (g.P n) σ (.set H hon v) = PMF.pure ((.hdl H : CA N SH SA At Ht St), setZ σ H hon v)) :
    ∃ s₁ : isumState (comp I g),
      (∀ m, kp s₁ m = kp s m) ∧ (∀ m, srcSt s₁ m = srcSt s m) ∧
      OracleAdv.run ((hub I g).oracle k) (evalK h x fun v hon => setK H hon v) (none, s) =
        PMF.pure (((), ⟨.key n, .hdl H⟩), (none, putK s₁ n (setZ (kp s₁ n) H y.2 v))) := by
  subst hv
  refine ⟨putK s p (kp s p), by simp, by simp, ?_⟩
  have h2 : keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) (g.I p) (g.E p) (g.P p)
      (kp s p) (.eval h x) =
      PMF.pure ((.key (I.f p y.1 x) y.2 : CA N SH SA At Ht St), kp s p) := by
    rw [hE]
    exact keyStep_eval _ _ _ _ _ _ _ _ y htab hdom
  erw [run_evalK k s h p hp _ _ _ _ _ h2]
  exact run_setK k _ H H n hH _ _ _ (hset _ _ _)

/-- **The run of the expand step** against the hub without the collision check: a presence
test, the hash, an evaluation and a registration. The answer is the registered handle, the key
packages other than that of the registered name and the sources are kept, and the key package of
the registered name is extended by the evaluated key. -/
theorem run_xpd_chain (k : (hub I g).Key) (s : isumState (comp I g)) (h H : GH N SH At)
    (p n : N) (hp : h.name = p) (hH : H.name = n) (a : At) (l : L) (y : St × Bool) (d : Ht)
    (hd : I.th a = d) (v : St) (hv : I.f p y.1 (.xpd l d) = v) (hc : g.c = false)
    (hE : g.E p = false) (htab : (kp s p).tab h = some y)
    (hdom : I.G.dom p (DIn.xpd l d : DIn L Wt Ht) = true)
    (hset : ∀ σ hon v, keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n)
      (g.P n) σ (.set H hon v) = PMF.pure ((.hdl H : CA N SH SA At Ht St), setZ σ H hon v)) :
    ∃ s₁ : isumState (comp I g),
      (∀ m, kp s₁ m = kp s m) ∧ (∀ m, srcSt s₁ m = srcSt s m) ∧
      OracleAdv.run ((hub I g).oracle k)
          (hasK h (digK a fun d => evalK h (.xpd l d) fun v hon => setK H hon v)) (none, s) =
        PMF.pure (((), ⟨.key n, .hdl H⟩), (none, putK s₁ n (setZ (kp s₁ n) H y.2 v))) := by
  subst hd hv
  refine ⟨putK (putH (putK s p (kp s p)) (a :: ((putK s p (kp s p)) .hash).2)) p (kp s p),
    by simp, by simp, ?_⟩
  have h1 := keyStep_has (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) (g.I p) (g.E p) (g.P p)
    (kp s p) h y htab
  have h2 : keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) (g.I p) (g.E p) (g.P p)
      (kp (putH (putK s p (kp s p)) (a :: ((putK s p (kp s p)) .hash).2)) p)
      (.eval h (.xpd l (I.th a))) =
      PMF.pure ((.key (I.f p y.1 (.xpd l (I.th a))) y.2 : CA N SH SA At Ht St), kp s p) := by
    rw [hE]
    simp only [kp_putH, kp_putK, ite_true]
    exact keyStep_eval _ _ _ _ _ _ _ _ y htab hdom
  erw [run_hasK k s h h p hp _ _ h1]
  erw [run_digK hc]
  erw [run_evalK k _ h p hp _ _ _ _ _ h2]
  exact run_setK k _ H H n hH _ _ _ (hset _ _ _)

end HubSteps

/-! ## The salted oracle Diffie–Hellman source -/

section Sodh

variable {Sc W Sec : Type} [Field Sc] [Fintype Sc] [DecidableEq W] [DecidableEq Sec]

/-- The log of the dishonest handles of the source holds, at each entry, the value of the handle
at the exponents generated so far. -/
def SodhLogOK (G : DHGroup Sc W) (xs : List Sc) (log : List ((ℕ × W) × W)) : Prop :=
  ∀ x ∈ log, ∃ b, xs[x.1.1]? = some b ∧ G.exp x.1.2 b = x.2

theorem dhRep_spec (G : DHGroup Sc W) (xs : List Sc) (L : List ((ℕ × W) × W)) (s : ℕ × W) (Z : W)
    (hL : SodhLogOK G xs L) (hs : ∃ b, xs[s.1]? = some b ∧ G.exp s.2 b = Z) :
    SodhLogOK G xs (dhRep L s Z).2 ∧
      ∃ b, xs[(dhRep L s Z).1.1]? = some b ∧ G.exp (dhRep L s Z).1.2 b = Z := by
  unfold dhRep
  cases hf : L.find? (fun e => decide (e.2 = Z)) with
  | some e =>
    have hm := List.mem_of_find?_eq_some hf
    have hz : e.2 = Z := by simpa using List.find?_some hf
    obtain ⟨b, hb, hexp⟩ := hL e hm
    exact ⟨hL, b, hb, by rw [hexp, hz]⟩
  | none =>
    refine ⟨?_, hs⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hL x hx
    · obtain rfl := List.mem_singleton.1 hx
      exact hs

theorem sodh_xtr_real (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec)
    (σ : SodhSt Sc W Sec) (hlog : SodhLogOK G σ.1 σ.2.1) (i : ℕ) (Y : W) (salt : Sec) (e : Sc)
    (he : σ.1[i]? = some e) :
    ∃ (r : ℕ × W) (hon : Bool) (σ' : SodhSt Sc W Sec),
      sodhStep G xhs u false σ (Sum.inr ((i, Y), salt)) =
        PMF.pure (Sum.inr (some (r, xhs salt (G.exp Y e), hon)), σ') ∧
      σ'.1 = σ.1 ∧ σ'.2.2 = σ.2.2 ∧ SodhLogOK G σ'.1 σ'.2.1 ∧
      ∃ e', σ.1[r.1]? = some e' ∧ G.exp r.2 e' = G.exp Y e := by
  unfold sodhStep
  simp only [he]
  cases hf : σ.1.findIdx? (fun y => decide (G.pub y = Y)) with
  | some j =>
    simp only [hf]
    refine ⟨sortH G (i, Y) e j, true, σ, ?_, rfl, rfl, hlog, ?_⟩
    · simp
    · obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hf
      have hy : G.pub σ.1[j] = Y := of_decide_eq_true hp
      have hj' : σ.1[j]? = some σ.1[j] := List.getElem?_eq_getElem hj
      unfold sortH
      split_ifs with hij
      · exact ⟨e, he, rfl⟩
      · refine ⟨σ.1[j], hj', ?_⟩
        rw [← hy, G.exp_pub, G.exp_pub, mul_comm]
  | none =>
    obtain ⟨hL, hb⟩ := dhRep_spec G σ.1 σ.2.1 (i, Y) (G.exp Y e) hlog ⟨e, he, rfl⟩
    exact ⟨_, false, (σ.1, (dhRep σ.2.1 (i, Y) (G.exp Y e)).2, σ.2.2), rfl, rfl, rfl, hL, hb⟩

end Sodh

/-! ## The parameters over the salted oracle Diffie–Hellman source -/

section Real

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]

/-- **The parameters of the key-schedule game over the salted oracle Diffie–Hellman source** of the
group `G`, with the functions `F`, the label table `lab`, the sampler `u` of honest keys and the
output names `O`. Every expand step passes the check. -/
noncomputable def sodhPar (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec)
    (O : KSName → Bool) : Par (ℕ × W) Unit W W Tr Hs Sec where
  u := u
  lab := lab
  F := F
  chk _ _ _ := true
  src := sodhSource G F.xhs u
  O := O

variable (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

/-- The instance of the key-schedule game over the source of `G`. -/
noncomputable abbrev sI : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec :=
  tlsInst (sodhPar G F lab u O)

/-- The state of the source of the instance `sI` in a state of the components. -/
noncomputable def srcS {G : DHGroup Sc W} {F : KSF W Tr Hs Sec} {lab : Lab} {u : PMF Sec} {O : KSName → Bool}
    (s : isumState (comp (sI G F lab u O) (cfgReal (sI G F lab u O)))) : SodhSt Sc W Sec :=
  srcSt s .KEM

end Real

section SrcHub

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

theorem comp_src_xtr
    (s : isumState (comp (sI G F lab u O) (cfgReal (sI G F lab u O))))
    (sh : ℕ × W) (salt : Sec) (r : ℕ × W) (hon : Bool) (v : Sec) (σ' : SodhSt Sc W Sec)
    (hstep : sodhStep G F.xhs u false (srcS s) (Sum.inr (sh, salt)) =
      PMF.pure (Sum.inr (some (r, v, hon)), σ')) :
    (comp (sI G F lab u O) (cfgReal (sI G F lab u O)) (.src .KEM)).oracle ()
        (s (.src .KEM)).2 (.srcXtr sh salt) =
      PMF.pure (.srcX (some (r, v, hon)), ((), σ')) := by
  show OracleAdv.simOracle srcAdapt.impl
    (((sodhSource G F.xhs u).game false).oracle ()) (s (.src .KEM)).2 (.srcXtr sh salt) = _
  simp only [OracleAdv.simOracle, OProt.impl, srcAdapt, OracleAdv.bind, OracleAdv.run_query]
  have h0 : ((sodhSource G F.xhs u).game false).oracle () (s (Ix.src KSName.KEM)).2.2
      (Sum.inr (sh, salt)) = PMF.pure (Sum.inr (some (r, v, hon)), σ') := hstep
  erw [h0, PMF.pure_bind]
  erw [OracleAdv.run_ret, PMF.pure_map]
  rfl

theorem hub_srcXtr
    (k : (hub (sI G F lab u O) (cfgReal (sI G F lab u O))).Key)
    (s : isumState (comp (sI G F lab u O) (cfgReal (sI G F lab u O))))
    (sh : ℕ × W) (salt : Sec) (e : Sc) (he : (srcS s).1[sh.1]? = some e)
    (hlog : SodhLogOK G (srcS s).1 (srcS s).2.1) :
    ∃ (r : ℕ × W) (hon : Bool) (σ' : SodhSt Sc W Sec),
      (hub (sI G F lab u O) (cfgReal (sI G F lab u O))).oracle k (none, s)
          ⟨.src .KEM, .srcXtr sh salt⟩ =
        PMF.pure (⟨.src .KEM, .srcX (some (r, F.xhs salt (G.exp sh.2 e), hon))⟩,
          (none, putS s .KEM () σ')) ∧
      σ'.1 = (srcS s).1 ∧ SodhLogOK G σ'.1 σ'.2.1 ∧
      ∃ e', (srcS s).1[r.1]? = some e' ∧ G.exp r.2 e' = G.exp sh.2 e := by
  obtain ⟨r, hon, σ', hstep, h1, h2, h3, h4⟩ :=
    sodh_xtr_real G F.xhs u (srcS s) hlog sh.1 sh.2 salt e he
  refine ⟨r, hon, σ', ?_, h1, h3, h4⟩
  have hc := comp_src_xtr G F lab u O s sh salt r hon _ σ' hstep
  have hk : ∀ o : Option (comp (sI G F lab u O) (cfgReal (sI G F lab u O)) (.src .KEM)).Key,
      o.elim (comp (sI G F lab u O) (cfgReal (sI G F lab u O)) (.src .KEM)).keyDist PMF.pure =
        PMF.pure () := by
    intro o
    cases o <;> rfl
  rw [hub_oracle]
  unfold lazyStep
  rw [hk]
  erw [PMF.pure_bind]
  erw [hc]
  erw [PMF.pure_map, PMF.pure_map]
  rfl

theorem comp_src_own
    (s : isumState (comp (sI G F lab u O) (cfgReal (sI G F lab u O)))) :
    (comp (sI G F lab u O) (cfgReal (sI G F lab u O)) (.src .KEM)).oracle ()
        (s (.src .KEM)).2 (.srcOwn ()) =
      (PMF.uniformFintype Sc).map fun x =>
        (CA.srcA (G.pub x), ((), ((srcS s).1 ++ [x], (srcS s).2))) := by
  show OracleAdv.simOracle srcAdapt.impl
    (((sodhSource G F.xhs u).game false).oracle ()) (s (.src .KEM)).2 (.srcOwn ()) = _
  simp only [OracleAdv.simOracle, OProt.impl, srcAdapt, OracleAdv.bind, OracleAdv.run_query]
  have h0 : ((sodhSource G F.xhs u).game false).oracle () (s (Ix.src KSName.KEM)).2.2
      (Sum.inl ()) = (PMF.uniformFintype Sc).map fun x =>
        (Sum.inl (G.pub x), ((srcS s).1 ++ [x], (srcS s).2)) := rfl
  erw [h0, PMF.bind_map, PMF.map_comp]
  rfl

theorem hub_srcOwn
    (k : (hub (sI G F lab u O) (cfgReal (sI G F lab u O))).Key)
    (s : isumState (comp (sI G F lab u O) (cfgReal (sI G F lab u O)))) :
    (hub (sI G F lab u O) (cfgReal (sI G F lab u O))).oracle k (none, s)
        ⟨.src .KEM, .srcOwn ()⟩ =
      (PMF.uniformFintype Sc).map fun x =>
        (⟨.src .KEM, .srcA (G.pub x)⟩,
          (none, putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2))) := by
  have hk : ∀ o : Option (comp (sI G F lab u O) (cfgReal (sI G F lab u O)) (.src .KEM)).Key,
      o.elim (comp (sI G F lab u O) (cfgReal (sI G F lab u O)) (.src .KEM)).keyDist PMF.pure =
        PMF.pure () := by
    intro o
    cases o <;> rfl
  rw [hub_oracle]
  unfold lazyStep
  rw [hk]
  erw [PMF.pure_bind]
  erw [comp_src_own]
  erw [PMF.map_comp, PMF.map_comp]
  rfl

end SrcHub

section Queries

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

theorem gks_q_xpd (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (n p : KSName)
    (h : GH KSName (ℕ × W) Tr) (a : Tr) (l : String) (hkind : (𝕀).G.kind n = .xpd p)
    (hlab : (𝕀).G.lab n = some l) (hh : h.name = p) (y : Sec × Bool)
    (htab : (kp s p).tab h = some y) :
    ∃ s₂ : isumState (comp 𝕀 𝕘),
      (∀ m, srcSt s₂ m = srcSt s m) ∧
      (∀ m, kp s₂ m = if m = n then setZ (kp s n) (.xpd n h a) y.2 (F.xpd y.1 l (F.th a))
        else kp s m) ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key n, .xpd h a⟩ =
        PMF.pure (⟨.key n, .hdl (.xpd n h a)⟩, ((), (), (none, s₂))) := by
  have hdom : (𝕀).G.dom p (DIn.xpd l ((𝕀).th a) : DIn String W Hs) = true := by
    simp only [KDGraph.dom, decide_eq_true_eq]
    refine ⟨n, ?_, ?_⟩
    · simp [KDGraph.keyName, hkind]
    · simp [KDGraph.inK, hkind, hlab]
  have hset : ∀ (σ : KPSt KSName String (ℕ × W) W Tr Hs Sec) (hon : Bool) (v : Sec),
      keyStep (SQ := Unit) (SA := W) (𝕀).u ((𝕀).f n) ((𝕀).G.dom n) ((𝕘).I n) ((𝕘).E n) ((𝕘).P n) σ
        (CQ.set (.xpd n h a) hon v) = PMF.pure (CA.hdl (.xpd n h a), setZ σ (.xpd n h a) hon v) := by
    intro σ hon v
    have h1 : (𝕘).I n = false := by simp [cfgReal, hkind]
    have h2 : (𝕘).P n = .Z := by simp [cfgReal, hkind]
    rw [h1, h2]
    exact keyStep_set (N := KSName) (SQ := Unit) (SA := W) _ _ _ _ _ _ _ _
  obtain ⟨s₁, hk1, hs1, hrun⟩ := run_xpd_chain (I := 𝕀) (g := 𝕘) k s h (.xpd n h a) p n hh rfl a l y
    ((𝕀).th a) rfl _ rfl rfl rfl htab hdom hset
  have hf : (𝕀).f p y.1 (DIn.xpd l ((𝕀).th a)) = F.xpd y.1 l (F.th a) := by
    cases p <;> rfl
  have hd : doXpd 𝕀 n h a =
      hasK h (digK a fun d => evalK h (.xpd l d) fun v hon => setK (.xpd n h a) hon v) := by
    have hkind' : (tlsGraph lab O).kind n = NodeKind.xpd p := hkind
    have hlab' : (tlsGraph lab O).lab n = some l := hlab
    simp only [doXpd, sI, tlsInst, hkind', hlab', hh, sodhPar]
    simp
  rw [hf] at hrun
  refine ⟨putK s₁ n (setZ (kp s₁ n) (.xpd n h a) y.2 (F.xpd y.1 l (F.th a))), ?_, ?_, ?_⟩
  · intro m; simp [hs1]
  · intro m
    by_cases hm : m = n
    · subst hm; simp [hk1]
    · simp [hm, hk1]
  · exact gks_xpd_pure k (none, s) (none, _) n h a _ (by rw [hd]; exact hrun)

end Queries

section Queries2

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

theorem gks_q_xtr (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (n p : KSName)
    (h₁ h₂ he : GH KSName (ℕ × W) Tr) (hn : n ≠ .PSK)
    (hkind : ((𝕀).G.kind n = .xtr .ZeroSalt .PSK .ikm ∧ p = .PSK ∧ he = h₂) ∨
      ((𝕀).G.kind n = .xtr .HSalt .ZeroIKM .salt ∧ p = .HSalt ∧ he = h₁))
    (hdo : doXtr 𝕀 n h₁ h₂ = evalK he .xtr fun v hon => setK (.xtr n h₁ h₂) hon v)
    (hh : he.name = p) (y : Sec × Bool) (htab : (kp s p).tab he = some y) :
    ∃ s₂ : isumState (comp 𝕀 𝕘),
      (∀ m, srcSt s₂ m = srcSt s m) ∧
      (∀ m, kp s₂ m = if m = n then setZ (kp s n) (.xtr n h₁ h₂) y.2 ((𝕀).f p y.1 .xtr)
        else kp s m) ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key n, .xtr h₁ h₂⟩ =
        PMF.pure (⟨.key n, .hdl (.xtr n h₁ h₂)⟩, ((), (), (none, s₂))) := by
  have hdom : (𝕀).G.dom p (DIn.xtr : DIn String W Hs) = true := by
    simp only [KDGraph.dom, decide_eq_true_eq]
    rcases hkind with ⟨hk, hp, -⟩ | ⟨hk, hp, -⟩
    · refine ⟨n, ?_, ?_⟩ <;> simp [KDGraph.keyName, KDGraph.inK, hk, hp]
    · refine ⟨n, ?_, ?_⟩ <;> simp [KDGraph.keyName, KDGraph.inK, hk, hp]
  have hset : ∀ (σ : KPSt KSName String (ℕ × W) W Tr Hs Sec) (hon : Bool) (v : Sec),
      keyStep (SQ := Unit) (SA := W) (𝕀).u ((𝕀).f n) ((𝕀).G.dom n) ((𝕘).I n) ((𝕘).E n) ((𝕘).P n) σ
        (CQ.set (.xtr n h₁ h₂) hon v) =
          PMF.pure (CA.hdl (.xtr n h₁ h₂), setZ σ (.xtr n h₁ h₂) hon v) := by
    intro σ hon v
    have hk : ∃ a b c, (𝕀).G.kind n = .xtr a b c := by
      rcases hkind with ⟨hk, -⟩ | ⟨hk, -⟩ <;> exact ⟨_, _, _, hk⟩
    obtain ⟨a, b, c, hk⟩ := hk
    have h1 : (𝕘).I n = false := by simp [cfgReal, hk]
    have h2 : (𝕘).P n = .Z := by simp [cfgReal, hk]
    rw [h1, h2]
    exact keyStep_set (N := KSName) (SQ := Unit) (SA := W) _ _ _ _ _ _ _ _
  obtain ⟨s₁, hk1, hs1, hrun⟩ := run_eval_set (I := 𝕀) (g := 𝕘) k s he (.xtr n h₁ h₂) p n hh rfl
    .xtr y _ rfl rfl htab hdom hset
  refine ⟨putK s₁ n (setZ (kp s₁ n) (.xtr n h₁ h₂) y.2 ((𝕀).f p y.1 .xtr)), ?_, ?_, ?_⟩
  · intro m; simp [hs1]
  · intro m
    by_cases hm : m = n
    · subst hm; simp [hk1]
    · simp [hm, hk1]
  · exact gks_xtr_pure k (none, s) (none, _) n h₁ h₂ _ (by rw [hdo]; exact hrun)

end Queries2

section Queries3

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

theorem gks_q_get (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (n : KSName)
    (h : GH KSName (ℕ × W) Tr) (hh : h.name = n) (ho : (𝕀).G.out n = true) (y : Sec × Bool)
    (htab : (kp s n).tab h = some y) :
    ∃ s₂ : isumState (comp 𝕀 𝕘),
      (∀ m, srcSt s₂ m = srcSt s m) ∧ (∀ m, kp s₂ m = kp s m) ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key n, .get h⟩ =
        PMF.pure (⟨.key n, .key y.1 y.2⟩, ((), (), (none, s₂))) := by
  refine ⟨putK s n (kp s n), by simp, by simp, ?_⟩
  rw [gks_get k (none, s) n h hh ho]
  have h1 := keyStep_get (SQ := Unit) (SA := W) (𝕀).u ((𝕀).f n) ((𝕀).G.dom n) ((𝕘).I n) ((𝕘).E n)
    ((𝕘).P n) (kp s n) h y htab
  rw [hub_key k s n (.get h) _ h1]
  erw [PMF.pure_map]
  rfl

end Queries3

section Queries4

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

theorem gks_q_xtrSrc (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (h₁ : GH KSName (ℕ × W) Tr) (sh : ℕ × W) (salt : Sec) (hon₁ : Bool) (e : Sc)
    (hh : h₁.name = .ESalt) (htab : (kp s .ESalt).tab h₁ = some (salt, hon₁))
    (he : (srcS s).1[sh.1]? = some e) (hlog : SodhLogOK G (srcS s).1 (srcS s).2.1) :
    ∃ (s₂ : isumState (comp 𝕀 𝕘)) (r : ℕ × W) (hon : Bool),
      (srcS s₂).1 = (srcS s).1 ∧ SodhLogOK G (srcS s₂).1 (srcS s₂).2.1 ∧
      (∃ e', (srcS s).1[r.1]? = some e' ∧ G.exp r.2 e' = G.exp sh.2 e) ∧
      (∀ m, kp s₂ m = if m = .HS then
          setZ (kp s .HS) (.xtr .HS h₁ (.src .KEM r)) (hon₁ || hon) (F.xhs salt (G.exp sh.2 e))
        else kp s m) ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key .HS, .xtr h₁ (.src .KEM sh)⟩ =
        PMF.pure (⟨.key .HS, .hdl (.xtr .HS h₁ (.src .KEM r))⟩, ((), (), (none, s₂))) := by
  obtain ⟨r, hon, σ', hsrc, h1, h3, h4⟩ := hub_srcXtr G F lab u O k (putK s .ESalt (kp s .ESalt)) sh
    salt e (by simpa [srcS] using he) (by simpa [srcS] using hlog)
  have hget := keyStep_get (SQ := Unit) (SA := W) (𝕀).u ((𝕀).f .ESalt) ((𝕀).G.dom .ESalt)
    ((𝕘).I .ESalt) ((𝕘).E .ESalt) ((𝕘).P .ESalt) (kp s .ESalt) h₁ (salt, hon₁) htab
  have hset : ∀ (σ : KPSt KSName String (ℕ × W) W Tr Hs Sec) (hon : Bool) (v : Sec)
      (H : GH KSName (ℕ × W) Tr),
      keyStep (SQ := Unit) (SA := W) (𝕀).u ((𝕀).f .HS) ((𝕀).G.dom .HS) ((𝕘).I .HS) ((𝕘).E .HS)
        ((𝕘).P .HS) σ (CQ.set H hon v) = PMF.pure (CA.hdl H, setZ σ H hon v) := by
    intro σ hon v H
    have h1 : (𝕘).I .HS = false := rfl
    have h2 : (𝕘).P .HS = .Z := rfl
    rw [h1, h2]
    exact keyStep_set (N := KSName) (SQ := Unit) (SA := W) _ _ _ _ _ _ _ _
  have hd : doXtr 𝕀 .HS h₁ (.src .KEM sh) = getK h₁ fun salt hon₁ =>
      .query ⟨.src .KEM, .srcXtr sh salt⟩ fun a =>
        match a.2 with
        | .srcX (some v) => setK (.xtr .HS h₁ (.src .KEM v.1)) (hon₁ || v.2.2) v.2.1
        | _ => refuse := by
    simp [doXtr, sI, tlsInst, tlsGraph, tlsKind, hh]
    congr 1
    funext salt hon₁
    congr 1
    funext a
    obtain ⟨i, c⟩ := a
    cases c <;> first | rfl | (rename_i o; cases o <;> rfl)
  have hrun := run_getK (I := 𝕀) (g := 𝕘) k s h₁ .ESalt hh
    (fun salt hon₁ => .query ⟨.src .KEM, .srcXtr sh salt⟩ fun a =>
        match a.2 with
        | .srcX (some v) => setK (.xtr .HS h₁ (.src .KEM v.1)) (hon₁ || v.2.2) v.2.1
        | _ => refuse) salt hon₁ (kp s .ESalt) hget
  set s₃ := putS (putK s .ESalt (kp s .ESalt)) .KEM () σ' with hs₃
  have hsrc3 : srcS s₃ = σ' := srcSt_putS _ _ _ _
  have hk3 : ∀ m, kp s₃ m = kp s m := by
    intro m
    erw [kp_putS]
    simp
  have hq : OracleAdv.run ((hub 𝕀 𝕘).oracle k)
      (OracleAdv.query ⟨.src .KEM, .srcXtr sh salt⟩ fun a =>
        match a.snd with
        | .srcX (some v) => setK (.xtr .HS h₁ (.src .KEM v.1)) (hon₁ || v.2.2) v.2.1
        | _ => refuse)
      (none, putK s .ESalt (kp s .ESalt)) =
      PMF.pure (((), ⟨.key .HS, .hdl (.xtr .HS h₁ (.src .KEM r))⟩),
        (none, putK s₃ .HS (setZ (kp s₃ .HS) (.xtr .HS h₁ (.src .KEM r)) (hon₁ || hon)
          (F.xhs salt (G.exp sh.2 e))))) := by
    erw [OracleAdv.run_query, hsrc, PMF.pure_bind]
    exact run_setK (I := 𝕀) (g := 𝕘) k s₃ _ _ .HS rfl _ _ _ (hset _ _ _ _)
  refine ⟨putK s₃ .HS (setZ (kp s₃ .HS) (.xtr .HS h₁ (.src .KEM r)) (hon₁ || hon)
    (F.xhs salt (G.exp sh.2 e))), r, hon, ?_, ?_, ?_, ?_, ?_⟩
  · have h5 : srcS (putK s₃ .HS (setZ (kp s₃ .HS) (.xtr .HS h₁ (.src .KEM r)) (hon₁ || hon)
        (F.xhs salt (G.exp sh.2 e)))) = srcS s₃ := srcSt_putK _ _ _ _
    rw [h5, hsrc3, h1]
    simp [srcS]
  · have h5 : srcS (putK s₃ .HS (setZ (kp s₃ .HS) (.xtr .HS h₁ (.src .KEM r)) (hon₁ || hon)
        (F.xhs salt (G.exp sh.2 e)))) = srcS s₃ := srcSt_putK _ _ _ _
    rw [h5, hsrc3]
    exact h3
  · simpa [srcS] using h4
  · intro m
    by_cases hm : m = .HS
    · subst hm; simp [hk3]
    · simp [hm, hk3]
  · exact gks_xtr_pure k (none, s) (none, _) .HS h₁ (.src .KEM sh) _ (by rw [hd, hrun]; erw [hq]; rfl)

end Queries4


/-! ## Closed forms of the handshake secrets -/

section Closed

open CatCrypt.Crypto.AKE.TLSSquare (TInp TLabel)

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab)

/-- The label string of a name of the label table; the empty string where the table has none. -/
def labS (lab : Lab) (n : KSName) : String := (lab n).getD ""

/-- **The value of a handle** of the key schedule over the exponents `xs` of the source: the
constant handles hold the zero key, an extract holds the function of the key schedule at the
values of its parents, with the shared value read from the representative of the source, and an
expand holds the expand function at the label of its name and the hash of its arguments. -/
def hv (xs : List Sc) : GH KSName (ℕ × W) Tr → Option Sec
  | .const _ => some F.zero
  | .base _ _ => none
  | .src _ _ => none
  | .xtr n h₁ h₂ =>
    match n, h₂ with
    | .ES, _ => (hv xs h₂).map F.xes
    | .AS, _ => (hv xs h₁).map F.xas
    | .HS, .src _ r => (hv xs h₁).bind fun a => (xs[r.1]?).map fun e => F.xhs a (G.exp r.2 e)
    | _, _ => none
  | .xpd n h a => (hv xs h).map fun v => F.xpd v (labS lab n) (F.th a)

/-- The early secret. -/
def esV : Sec := F.xes F.zero

/-- The early salt. -/
def esaltV : Sec := F.xpd (esV F) (labS lab .ESalt) (F.th F.a0)

/-- The handshake secret at the shared value `Z`. -/
def hsV (Z : W) : Sec := F.xhs (esaltV F lab) Z

/-- The client handshake traffic secret at the shared value `Z` and the transcript `t`. -/
def chtV (Z : W) (t : Tr) : Sec := F.xpd (hsV F lab Z) (labS lab .CHT) (F.th t)

/-- The server handshake traffic secret. -/
def shtV (Z : W) (t : Tr) : Sec := F.xpd (hsV F lab Z) (labS lab .SHT) (F.th t)

/-- The handshake salt. -/
def hsaltV (Z : W) : Sec := F.xpd (hsV F lab Z) (labS lab .HSalt) (F.th F.a0)

/-- The master secret. -/
def asV (Z : W) : Sec := F.xas (hsaltV F lab Z)

/-- The client application traffic secret. -/
def catV (Z : W) (t : Tr) : Sec := F.xpd (asV F lab Z) (labS lab .CAT) (F.th t)

/-- The server application traffic secret. -/
def satV (Z : W) (t : Tr) : Sec := F.xpd (asV F lab Z) (labS lab .SAT) (F.th t)

/-- The exporter master secret. -/
def eamV (Z : W) (t : Tr) : Sec := F.xpd (asV F lab Z) (labS lab .EAM) (F.th t)

/-- The resumption master secret. -/
def rmV (Z : W) (t : Tr) : Sec := F.xpd (asV F lab Z) (labS lab .RM) (F.th t)

/-- **The key derivation of the handshake over the key schedule as a function of the raw
input**: the traffic secrets at the closed forms, and the Finished values as `fin` of the
handshake traffic secret at the ClientHello...ServerHello prefix `hl` of the transcript. -/
def ksKDF (fin : Sec → Tr → Sec) (hl : Tr → Tr) (x : TInp Tr W) : Sec :=
  match x.lbl with
  | .chs => chtV F lab x.dhe x.tr
  | .shs => shtV F lab x.dhe x.tr
  | .sfin => fin (shtV F lab x.dhe (hl x.tr)) x.tr
  | .cfin => fin (chtV F lab x.dhe (hl x.tr)) x.tr
  | .cap => catV F lab x.dhe x.tr
  | .sap => satV F lab x.dhe x.tr
  | .exp => eamV F lab x.dhe x.tr
  | .res => rmV F lab x.dhe x.tr

/-- The handle of the early secret. -/
abbrev hES : GH KSName (ℕ × W) Tr := .xtr .ES (.const .ZeroSalt) (.const .PSK)

/-- The handle of the early salt. -/
abbrev hESalt (a : Tr) : GH KSName (ℕ × W) Tr := .xpd .ESalt hES a

/-- The handle of the handshake secret at the representative `r`. -/
abbrev hHS (a : Tr) (r : ℕ × W) : GH KSName (ℕ × W) Tr := .xtr .HS (hESalt a) (.src .KEM r)

end Closed


section HubOKSec

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- **The invariant of the state of the components**: the log of the source relates to its
exponents, every registered key is the value of its handle, and the zero key of the absent PSK is
registered. -/
def HubOK (s : isumState (comp 𝕀 𝕘)) : Prop :=
  SodhLogOK G (srcS s).1 (srcS s).2.1 ∧
    (∀ n h y, (kp s n).tab h = some y → hv G F lab (srcS s).1 h = some y.1) ∧
    ∃ b, (kp s .PSK).tab (.const .PSK) = some (F.zero, b)

/-- The registrations of `s` are registrations of `s₂`. -/
def HubMono (s s₂ : isumState (comp 𝕀 𝕘)) : Prop :=
  ∀ n h y, (kp s n).tab h = some y → (kp s₂ n).tab h = some y

theorem HubMono.refl (s : isumState (comp 𝕀 𝕘)) : HubMono G F lab u O s s := fun _ _ _ h => h

theorem HubMono.trans {s s₂ s₃ : isumState (comp 𝕀 𝕘)} (h₁ : HubMono G F lab u O s s₂)
    (h₂ : HubMono G F lab u O s₂ s₃) : HubMono G F lab u O s s₃ :=
  fun n h y hy => h₂ n h y (h₁ n h y hy)

theorem setZ_tab_mono {N L SH Wt At Ht St : Type} [DecidableEq N] [DecidableEq SH]
    [DecidableEq At] (σ : KPSt N L SH Wt At Ht St) (h : GH N SH At) (hon : Bool) (k : St)
    (g : GH N SH At) (w : St × Bool) (hw : σ.tab g = some w) : (setZ σ h hon k).tab g = some w := by
  unfold setZ
  cases hh : σ.tab h with
  | some y => simpa using hw
  | none =>
    by_cases hg : g = h
    · subst hg; rw [hh] at hw; exact absurd hw (by simp)
    · simpa [Function.update_of_ne hg] using hw

/-- **A registration keeps the invariant.** The source keeps its exponents, its log keeps the
relation, the key package of `n` registers the value `v` of the handle `H`, and the others are
unchanged. -/
theorem hubOK_set (s s₂ : isumState (comp 𝕀 𝕘)) (n : KSName) (H : GH KSName (ℕ × W) Tr)
    (hon : Bool) (v : Sec) (hs : HubOK G F lab u O s) (hx : (srcS s₂).1 = (srcS s).1)
    (hl : SodhLogOK G (srcS s₂).1 (srcS s₂).2.1) (hn : n ≠ .PSK)
    (hkp : ∀ m, kp s₂ m = if m = n then setZ (kp s n) H hon v else kp s m)
    (hH : hv G F lab (srcS s).1 H = some v) :
    HubOK G F lab u O s₂ ∧ HubMono G F lab u O s s₂ ∧ ∃ w, (kp s₂ n).tab H = some w ∧ w.1 = v := by
  obtain ⟨-, hv0, b, hb⟩ := hs
  have hmono : HubMono G F lab u O s s₂ := by
    intro m h y hy
    rw [hkp m]
    by_cases hm : m = n
    · subst hm; simpa using setZ_tab_mono _ H hon v h y hy
    · simpa [hm] using hy
  have hself : ∃ w, (kp s₂ n).tab H = some w ∧ w.1 = v := by
    rw [hkp n]
    obtain ⟨w, hw, hw'⟩ := setZ_tab_self (kp s n) H hon v
    refine ⟨w, by simpa using hw, ?_⟩
    rcases hw' with h | h
    · have := hv0 n H w h
      rw [hH] at this
      exact (Option.some.inj this).symm
    · exact h
  refine ⟨⟨hl, ?_, ⟨b, ?_⟩⟩, hmono, hself⟩
  · intro m h y hy
    rw [hx]
    rw [hkp m] at hy
    by_cases hm : m = n
    · subst hm
      simp only [ite_true] at hy
      rcases setZ_tab_of _ _ _ _ _ _ hy with rfl | hy'
      · obtain ⟨w, hw, hwv⟩ := hself
        have e : kp s₂ m = setZ (kp s m) h hon v := by rw [hkp m]; simp
        rw [e] at hw
        have := Option.some.inj (hw.symm.trans hy)
        rw [hH, ← this, hwv]
      · exact hv0 m h y hy'
    · simp only [hm, ite_false] at hy
      exact hv0 m h y hy
  · rw [hkp .PSK]
    simpa [Ne.symm hn] using hb

end HubOKSec


section HubQueries

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- A state of the components with the same sources and key packages keeps the invariant. -/
theorem hubOK_of_eq {s s₂ : isumState (comp 𝕀 𝕘)} (hs : HubOK G F lab u O s)
    (hsrc : ∀ m, srcSt s₂ m = srcSt s m) (hkp : ∀ m, kp s₂ m = kp s m) : HubOK G F lab u O s₂ := by
  have h1 : srcS s₂ = srcS s := hsrc .KEM
  obtain ⟨a, b, c⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact a
  · intro n h y hy; rw [h1]; rw [hkp n] at hy; exact b n h y hy
  · rw [hkp .PSK]; exact c

/-- A value of a handle stays the value when exponents are appended. -/
theorem hv_append (xs ys : List Sc) (h : GH KSName (ℕ × W) Tr) :
    ∀ v, hv G F lab xs h = some v → hv G F lab (xs ++ ys) h = some v := by
  induction h with
  | const n => intro v hv'; simpa [hv] using hv'
  | base n x => intro v hv'; simp [hv] at hv'
  | src n x => intro v hv'; simp [hv] at hv'
  | xtr n h₁ h₂ ih₁ ih₂ =>
    intro v hv'
    cases n with
    | ES =>
      simp only [hv, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      exact ⟨w, ih₂ w hw, rfl⟩
    | AS =>
      simp only [hv, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      exact ⟨w, ih₁ w hw, rfl⟩
    | HS =>
      cases h₂ with
      | src m r =>
        simp only [hv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv' ⊢
        obtain ⟨a, ha, e, he, rfl⟩ := hv'
        refine ⟨a, ih₁ a ha, e, ?_, rfl⟩
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]
      | _ => simp [hv] at hv'
    | _ => simp [hv] at hv'
  | xpd n h a ih =>
    intro v hv'
    simp only [hv, Option.map_eq_some_iff] at hv' ⊢
    obtain ⟨w, hw, rfl⟩ := hv'
    exact ⟨w, ih w hw, rfl⟩

/-- A new exponent of the source keeps the invariant. -/
theorem hubOK_own (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s) (x : Sc) :
    HubOK G F lab u O (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)) := by
  have h1 : srcS (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)) =
      ((srcS s).1 ++ [x], (srcS s).2) := srcSt_putS _ _ _ _
  have hkp : ∀ m, kp (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)) m = kp s m :=
    fun m => kp_putS s .KEM m _ _
  obtain ⟨a, b, c⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    intro y hy
    obtain ⟨e, he, hexp⟩ := a y hy
    exact ⟨e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he], hexp⟩
  · intro n h y hy
    rw [h1]
    rw [hkp] at hy
    exact hv_append G F lab (srcS s).1 [x] h _ (b n h y hy)
  · rw [hkp]; exact c

/-- An expand query of the key schedule. -/
theorem hq_xpd (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s)
    (n p : KSName) (h : GH KSName (ℕ × W) Tr) (a : Tr) (l : String) (hkind : (𝕀).G.kind n = .xpd p)
    (hlab : (𝕀).G.lab n = some l) (hh : h.name = p) (hn : n ≠ .PSK) (y : Sec × Bool)
    (htab : (kp s p).tab h = some y) :
    ∃ (s₂ : isumState (comp 𝕀 𝕘)) (y' : Sec × Bool), HubOK G F lab u O s₂ ∧
      HubMono G F lab u O s s₂ ∧ (srcS s₂).1 = (srcS s).1 ∧
      (kp s₂ n).tab (.xpd n h a) = some y' ∧ y'.1 = F.xpd y.1 l (F.th a) ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key n, .xpd h a⟩ =
        PMF.pure (⟨.key n, .hdl (.xpd n h a)⟩, ((), (), (none, s₂))) := by
  obtain ⟨s₂, hsrc, hkp, hor⟩ := gks_q_xpd G F lab u O k s n p h a l hkind hlab hh y htab
  have h1 : srcS s₂ = srcS s := hsrc .KEM
  have hl' : lab n = some l := hlab
  have hH : hv G F lab (srcS s).1 (.xpd n h a) = some (F.xpd y.1 l (F.th a)) := by
    simp [hv, hs.2.1 p h y htab, labS, hl']
  obtain ⟨h2, h3, w, hw, hwv⟩ := hubOK_set G F lab u O s s₂ n _ y.2 _ hs (by rw [h1])
    (by rw [h1]; exact hs.1) hn hkp hH
  exact ⟨s₂, w, h2, h3, by rw [h1], hw, hwv, hor⟩

/-- The extract of the early secret. -/
theorem hq_xtrES (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s) :
    ∃ (s₂ : isumState (comp 𝕀 𝕘)) (y' : Sec × Bool), HubOK G F lab u O s₂ ∧
      HubMono G F lab u O s s₂ ∧ (srcS s₂).1 = (srcS s).1 ∧
      (kp s₂ .ES).tab hES = some y' ∧ y'.1 = esV F ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key .ES, .xtr (.const .ZeroSalt) (.const .PSK)⟩ =
        PMF.pure (⟨.key .ES, .hdl hES⟩, ((), (), (none, s₂))) := by
  obtain ⟨b, hb⟩ := hs.2.2
  obtain ⟨s₂, hsrc, hkp, hor⟩ := gks_q_xtr G F lab u O k s .ES .PSK (.const .ZeroSalt) (.const .PSK)
    (.const .PSK) (by decide) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by simp [doXtr, sI, tlsInst, tlsGraph, tlsKind, GH.name]) rfl (F.zero, b) hb
  have h1 : srcS s₂ = srcS s := hsrc .KEM
  have hH : hv G F lab (srcS s).1 (hES (W := W) (Tr := Tr)) = some (F.xes F.zero) := by
    simp [hv]
  obtain ⟨h2, h3, w, hw, hwv⟩ := hubOK_set G F lab u O s s₂ .ES hES b (F.xes F.zero) hs
    (by rw [h1]) (by rw [h1]; exact hs.1) (by decide) (fun m => by rw [hkp m]; rfl) hH
  exact ⟨s₂, w, h2, h3, by rw [h1], hw, hwv, hor⟩

/-- The extract of the master secret at the handshake salt at the handle `h₁`. -/
theorem hq_xtrAS (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s)
    (h₁ : GH KSName (ℕ × W) Tr) (hh : h₁.name = .HSalt) (y : Sec × Bool)
    (htab : (kp s .HSalt).tab h₁ = some y) :
    ∃ (s₂ : isumState (comp 𝕀 𝕘)) (y' : Sec × Bool), HubOK G F lab u O s₂ ∧
      HubMono G F lab u O s s₂ ∧ (srcS s₂).1 = (srcS s).1 ∧
      (kp s₂ .AS).tab (.xtr .AS h₁ (.const .ZeroIKM)) = some y' ∧ y'.1 = F.xas y.1 ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key .AS, .xtr h₁ (.const .ZeroIKM)⟩ =
        PMF.pure (⟨.key .AS, .hdl (.xtr .AS h₁ (.const .ZeroIKM))⟩, ((), (), (none, s₂))) := by
  obtain ⟨s₂, hsrc, hkp, hor⟩ := gks_q_xtr G F lab u O k s .AS .HSalt h₁ (.const .ZeroIKM)
    h₁ (by decide) (Or.inr ⟨rfl, rfl, rfl⟩)
    (by simp [doXtr, sI, tlsInst, tlsGraph, tlsKind, hh]) hh y htab
  have h1 : srcS s₂ = srcS s := hsrc .KEM
  have hH : hv G F lab (srcS s).1 (.xtr .AS h₁ (.const .ZeroIKM)) = some (F.xas y.1) := by
    simp [hv, hs.2.1 _ h₁ y htab]
  obtain ⟨h2, h3, w, hw, hwv⟩ := hubOK_set G F lab u O s s₂ .AS _ y.2 _ hs
    (by rw [h1]) (by rw [h1]; exact hs.1) (by decide) (fun m => by rw [hkp m]; rfl) hH
  exact ⟨s₂, w, h2, h3, by rw [h1], hw, hwv, hor⟩

/-- A read of an output key. -/
theorem hq_get (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s)
    (n : KSName) (h : GH KSName (ℕ × W) Tr) (hh : h.name = n) (ho : O n = true)
    (y : Sec × Bool) (htab : (kp s n).tab h = some y) :
    ∃ s₂ : isumState (comp 𝕀 𝕘), HubOK G F lab u O s₂ ∧ HubMono G F lab u O s s₂ ∧
      (srcS s₂).1 = (srcS s).1 ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key n, .get h⟩ =
        PMF.pure (⟨.key n, .key y.1 y.2⟩, ((), (), (none, s₂))) := by
  obtain ⟨s₂, hsrc, hkp, hor⟩ := gks_q_get G F lab u O k s n h hh ho y htab
  have h1 : srcS s₂ = srcS s := hsrc .KEM
  refine ⟨s₂, hubOK_of_eq G F lab u O hs hsrc hkp, ?_, by rw [h1], hor⟩
  intro m h' y' hy
  rw [hkp m]; exact hy

/-- The extract of the handshake secret at the source handle `sh` and the early salt at `h₁`. -/
theorem hq_xtrSrc (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s)
    (h₁ : GH KSName (ℕ × W) Tr) (sh : ℕ × W) (salt : Sec) (hon₁ : Bool) (e : Sc)
    (hh : h₁.name = .ESalt) (htab : (kp s .ESalt).tab h₁ = some (salt, hon₁))
    (he : (srcS s).1[sh.1]? = some e) :
    ∃ (s₂ : isumState (comp 𝕀 𝕘)) (r : ℕ × W) (y' : Sec × Bool), HubOK G F lab u O s₂ ∧
      HubMono G F lab u O s s₂ ∧ (srcS s₂).1 = (srcS s).1 ∧
      (∃ e', (srcS s).1[r.1]? = some e' ∧ G.exp r.2 e' = G.exp sh.2 e) ∧
      (kp s₂ .HS).tab (.xtr .HS h₁ (.src .KEM r)) = some y' ∧
      y'.1 = F.xhs salt (G.exp sh.2 e) ∧
      (gks 𝕀 𝕘).oracle k ((), (), (none, s)) ⟨.key .HS, .xtr h₁ (.src .KEM sh)⟩ =
        PMF.pure (⟨.key .HS, .hdl (.xtr .HS h₁ (.src .KEM r))⟩, ((), (), (none, s₂))) := by
  obtain ⟨s₂, r, hon, hx, hlog, ⟨e', he', hexp⟩, hkp, hor⟩ :=
    gks_q_xtrSrc G F lab u O k s h₁ sh salt hon₁ e hh htab he hs.1
  have hH : hv G F lab (srcS s).1 (.xtr .HS h₁ (.src .KEM r)) =
      some (F.xhs salt (G.exp sh.2 e)) := by
    simp [hv, hs.2.1 _ h₁ _ htab, he', hexp]
  obtain ⟨h2, h3, w, hw, hwv⟩ := hubOK_set G F lab u O s s₂ .HS _ _ _ hs hx hlog (by decide) hkp hH
  exact ⟨s₂, r, w, h2, h3, hx, ⟨e', he', hexp⟩, hw, hwv, hor⟩

end HubQueries


section Chains

variable {Sc W Tr Hs VK SK Sig Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)
  (A : KSAlg W Tr VK SK Sig Sec)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- A query of the key-schedule game from a state of the components, with the state in the form
of the lemmas on the queries. -/
theorem run_query_g {β : Type} (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (kont : HA KSName (ℕ × W) W Tr Hs Sec → OracleAdv (HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
      (HA KSName (ℕ × W) W Tr Hs Sec) β) :
    OracleAdv.run ((gks 𝕀 𝕘).oracle k) (.query q kont) ((), (), (none, s)) =
      ((gks 𝕀 𝕘).oracle k ((), (), (none, s)) q).bind fun x =>
        OracleAdv.run ((gks 𝕀 𝕘).oracle k) (kont x.1) x.2 :=
  OracleAdv.run_query _ _ _ _

/-- The labels of the eight expanded names that the handshake uses are present. -/
def LabsOK (lab : Lab) : Prop :=
  ∀ n ∈ ([.ESalt, .CHT, .SHT, .HSalt, .CAT, .SAT, .EAM, .RM] : List KSName), (lab n).isSome = true

/-- The six output names that the handshake reads are outputs. -/
def OutsOK (O : KSName → Bool) : Prop :=
  ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), O n = true

/-- **The seven queries of the handshake secrets** at the source handle `sh` (exponent `e`) and
the transcript `t1`: the run of the program from a state of the invariant is the run of its
continuation at the closed forms of the secrets, from a state of the invariant that registers
the handle of the handshake secret. -/
theorem run_hsSecrets (hlabs : LabsOK lab) (hO : OutsOK O) {α : Type}
    (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s)
    (sh : ℕ × W) (e : Sc) (he : (srcS s).1[sh.1]? = some e) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (kont : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α) :
    ∃ (s₂ : isumState (comp 𝕀 𝕘)) (r : ℕ × W) (honC honS : Bool), HubOK G F lab u O s₂ ∧
      HubMono G F lab u O s s₂ ∧ (srcS s₂).1 = (srcS s).1 ∧
      (∃ e', (srcS s).1[r.1]? = some e' ∧ G.exp r.2 e' = G.exp sh.2 e) ∧
      (∃ y, (kp s₂ .HS).tab (hHS F.a0 r) = some y) ∧
      OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsSecrets F.a0 sh t1 fail kont).toAdv A)
          ((), (), (none, s)) =
        OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((kont ⟨hHS F.a0 r, .xpd .CHT (hHS F.a0 r) t1, chtV F lab (G.exp sh.2 e) t1, honC,
            .xpd .SHT (hHS F.a0 r) t1, shtV F lab (G.exp sh.2 e) t1, honS⟩).toAdv A)
          ((), (), (none, s₂)) := by
  obtain ⟨lE, hlE⟩ := Option.isSome_iff_exists.1 (hlabs .ESalt (by simp))
  obtain ⟨lC, hlC⟩ := Option.isSome_iff_exists.1 (hlabs .CHT (by simp))
  obtain ⟨lS, hlS⟩ := Option.isSome_iff_exists.1 (hlabs .SHT (by simp))
  obtain ⟨s₁, y₁, hs₁, hm₁, hx₁, ht₁, hv₁, hor₁⟩ := hq_xtrES G F lab u O k s hs
  obtain ⟨s₂, y₂, hs₂, hm₂, hx₂, ht₂, hv₂, hor₂⟩ := hq_xpd G F lab u O k s₁ hs₁ .ESalt .ES hES F.a0 lE
    (by rfl) hlE rfl (by decide) y₁ ht₁
  obtain ⟨salt, hon₁⟩ := y₂
  obtain ⟨s₃, r, y₃, hs₃, hm₃, hx₃, ⟨e', he', hexp⟩, ht₃, hv₃, hor₃⟩ :=
    hq_xtrSrc G F lab u O k s₂ hs₂ (hESalt F.a0) sh salt hon₁ e rfl ht₂ (by rw [hx₂, hx₁]; exact he)
  obtain ⟨s₄, y₄, hs₄, hm₄, hx₄, ht₄, hv₄, hor₄⟩ := hq_xpd G F lab u O k s₃ hs₃ .CHT .HS (hHS F.a0 r)
    t1 lC (by rfl) hlC rfl (by decide) y₃ ht₃
  obtain ⟨s₅, y₅, hs₅, hm₅, hx₅, ht₅, hv₅, hor₅⟩ := hq_xpd G F lab u O k s₄ hs₄ .SHT .HS (hHS F.a0 r)
    t1 lS (by rfl) hlS rfl (by decide) y₃ (hm₄ _ _ _ ht₃)
  obtain ⟨s₆, hs₆, hm₆, hx₆, hor₆⟩ := hq_get G F lab u O k s₅ hs₅ .CHT _ rfl (hO _ (by simp)) y₄
    (hm₅ _ _ _ ht₄)
  obtain ⟨s₇, hs₇, hm₇, hx₇, hor₇⟩ := hq_get G F lab u O k s₆ hs₆ .SHT _ rfl (hO _ (by simp)) y₅ (hm₆ _ _ _ ht₅)
  have hy4 : y₄.1 = chtV F lab (G.exp sh.2 e) t1 := by
    rw [hv₄, hv₃]
    simp only at hv₂
    rw [hv₂, hv₁]
    simp [chtV, hsV, esaltV, esV, labS, hlC, hlE]
  have hy5 : y₅.1 = shtV F lab (G.exp sh.2 e) t1 := by
    rw [hv₅, hv₃]
    simp only at hv₂
    rw [hv₂, hv₁]
    simp [shtV, hsV, esaltV, esV, labS, hlS, hlE]
  have hxs : (srcS s₇).1 = (srcS s).1 := by rw [hx₇, hx₆, hx₅, hx₄, hx₃, hx₂, hx₁]
  refine ⟨s₇, r, y₄.2, y₅.2, hs₇, ?_, hxs, ⟨e', ?_, hexp⟩, ⟨y₃, ?_⟩, ?_⟩
  · exact HubMono.trans G F lab u O (HubMono.trans G F lab u O (HubMono.trans G F lab u O
      (HubMono.trans G F lab u O (HubMono.trans G F lab u O (HubMono.trans G F lab u O hm₁ hm₂)
        hm₃) hm₄) hm₅) hm₆) hm₇
  · rw [← hx₁, ← hx₂]; exact he'
  · exact hm₇ _ _ _ (hm₆ _ _ _ (hm₅ _ _ _ (hm₄ _ _ _ ht₃)))
  · simp only [hsSecrets, askHdl, askKey, HProg.toAdv]
    erw [run_query_g, hor₁]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₂]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₃]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₄]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₅]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₆]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₇]
    erw [PMF.pure_bind]
    simp only [hy4, hy5]
    rfl


/-- The handshake secret registered at the handle of a representative is the closed form. -/
theorem hv_hHS (lE : String) (hlE : lab .ESalt = some lE) (xs : List Sc) (r : ℕ × W) (e' : Sc)
    (he' : xs[r.1]? = some e') :
    hv G F lab xs (hHS F.a0 r) = some (hsV F lab (G.exp r.2 e')) := by
  simp [hv, hHS, hESalt, hES, hsV, esaltV, esV, labS, hlE, he']

/-- **The ten queries of the key of a session** from the handle of the handshake secret at the
representative `r` with exponent `e'`: the run of the program from a state of the invariant is
the run of its continuation at the closed forms of the four secrets, from a state of the
invariant. -/
theorem run_appKeys (hlabs : LabsOK lab) (hO : OutsOK O) {α : Type}
    (k : (hub 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s)
    (r : ℕ × W) (e' : Sc) (he' : (srcS s).1[r.1]? = some e')
    (hy : ∃ y, (kp s .HS).tab (hHS F.a0 r) = some y) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (kont : TLSSquare.TKey Sec → HProg W Tr Hs VK SK Sig Sec α) :
    ∃ s₂ : isumState (comp 𝕀 𝕘), HubOK G F lab u O s₂ ∧ HubMono G F lab u O s s₂ ∧
      (srcS s₂).1 = (srcS s).1 ∧
      OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((appKeys F.a0 (hHS F.a0 r) tSF tCF fail kont).toAdv A)
          ((), (), (none, s)) =
        OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((kont (catV F lab (G.exp r.2 e') tSF, satV F lab (G.exp r.2 e') tSF,
            eamV F lab (G.exp r.2 e') tSF, rmV F lab (G.exp r.2 e') tCF)).toAdv A)
          ((), (), (none, s₂)) := by
  obtain ⟨lE, hlE⟩ := Option.isSome_iff_exists.1 (hlabs .ESalt (by simp))
  obtain ⟨lH, hlH⟩ := Option.isSome_iff_exists.1 (hlabs .HSalt (by simp))
  obtain ⟨l₁, hl₁⟩ := Option.isSome_iff_exists.1 (hlabs .CAT (by simp))
  obtain ⟨l₂, hl₂⟩ := Option.isSome_iff_exists.1 (hlabs .SAT (by simp))
  obtain ⟨l₃, hl₃⟩ := Option.isSome_iff_exists.1 (hlabs .EAM (by simp))
  obtain ⟨l₄, hl₄⟩ := Option.isSome_iff_exists.1 (hlabs .RM (by simp))
  obtain ⟨y₀, hy₀⟩ := hy
  have hv₀ : y₀.1 = hsV F lab (G.exp r.2 e') := by
    have := hs.2.1 _ _ _ hy₀
    rw [hv_hHS G F lab lE hlE _ r e' he'] at this
    exact (Option.some.inj this).symm
  obtain ⟨s₁, y₁, hs₁, hm₁, hx₁, ht₁, hv₁, hor₁⟩ := hq_xpd G F lab u O k s hs .HSalt .HS
    (hHS F.a0 r) F.a0 lH (by rfl) hlH rfl (by decide) y₀ hy₀
  obtain ⟨s₂, y₂, hs₂, hm₂, hx₂, ht₂, hv₂, hor₂⟩ := hq_xtrAS G F lab u O k s₁ hs₁
    (.xpd .HSalt (hHS F.a0 r) F.a0) rfl y₁ ht₁
  obtain ⟨s₃, y₃, hs₃, hm₃, hx₃, ht₃, hv₃, hor₃⟩ := hq_xpd G F lab u O k s₂ hs₂ .CAT .AS
    (.xtr .AS (.xpd .HSalt (hHS F.a0 r) F.a0) (.const .ZeroIKM)) tSF l₁ (by rfl) hl₁ rfl
    (by decide) y₂ ht₂
  obtain ⟨s₄, y₄, hs₄, hm₄, hx₄, ht₄, hv₄, hor₄⟩ := hq_xpd G F lab u O k s₃ hs₃ .SAT .AS
    (.xtr .AS (.xpd .HSalt (hHS F.a0 r) F.a0) (.const .ZeroIKM)) tSF l₂ (by rfl) hl₂ rfl
    (by decide) y₂ (hm₃ _ _ _ ht₂)
  obtain ⟨s₅, y₅, hs₅, hm₅, hx₅, ht₅, hv₅, hor₅⟩ := hq_xpd G F lab u O k s₄ hs₄ .EAM .AS
    (.xtr .AS (.xpd .HSalt (hHS F.a0 r) F.a0) (.const .ZeroIKM)) tSF l₃ (by rfl) hl₃ rfl
    (by decide) y₂ (hm₄ _ _ _ (hm₃ _ _ _ ht₂))
  obtain ⟨s₆, y₆, hs₆, hm₆, hx₆, ht₆, hv₆, hor₆⟩ := hq_xpd G F lab u O k s₅ hs₅ .RM .AS
    (.xtr .AS (.xpd .HSalt (hHS F.a0 r) F.a0) (.const .ZeroIKM)) tCF l₄ (by rfl) hl₄ rfl
    (by decide) y₂ (hm₅ _ _ _ (hm₄ _ _ _ (hm₃ _ _ _ ht₂)))
  obtain ⟨s₇, hs₇, hm₇, hx₇, hor₇⟩ := hq_get G F lab u O k s₆ hs₆ .CAT _ rfl (hO _ (by simp)) y₃
    (hm₆ _ _ _ (hm₅ _ _ _ (hm₄ _ _ _ ht₃)))
  obtain ⟨s₈, hs₈, hm₈, hx₈, hor₈⟩ := hq_get G F lab u O k s₇ hs₇ .SAT _ rfl (hO _ (by simp)) y₄
    (hm₇ _ _ _ (hm₆ _ _ _ (hm₅ _ _ _ ht₄)))
  obtain ⟨s₉, hs₉, hm₉, hx₉, hor₉⟩ := hq_get G F lab u O k s₈ hs₈ .EAM _ rfl (hO _ (by simp)) y₅
    (hm₈ _ _ _ (hm₇ _ _ _ (hm₆ _ _ _ ht₅)))
  obtain ⟨s₁₀, hs₁₀, hm₁₀, hx₁₀, hor₁₀⟩ := hq_get G F lab u O k s₉ hs₉ .RM _ rfl (hO _ (by simp)) y₆
    (hm₉ _ _ _ (hm₈ _ _ _ (hm₇ _ _ _ ht₆)))
  have hy1 : y₁.1 = hsaltV F lab (G.exp r.2 e') := by
    rw [hv₁, hv₀]; simp [hsaltV, labS, hlH]
  have hy2 : y₂.1 = asV F lab (G.exp r.2 e') := by
    rw [hv₂, hy1]; rfl
  have hy3 : y₃.1 = catV F lab (G.exp r.2 e') tSF := by
    rw [hv₃, hy2]; simp [catV, labS, hl₁]
  have hy4 : y₄.1 = satV F lab (G.exp r.2 e') tSF := by
    rw [hv₄, hy2]; simp [satV, labS, hl₂]
  have hy5 : y₅.1 = eamV F lab (G.exp r.2 e') tSF := by
    rw [hv₅, hy2]; simp [eamV, labS, hl₃]
  have hy6 : y₆.1 = rmV F lab (G.exp r.2 e') tCF := by
    rw [hv₆, hy2]; simp [rmV, labS, hl₄]
  refine ⟨s₁₀, hs₁₀, ?_, ?_, ?_⟩
  · exact HubMono.trans G F lab u O (HubMono.trans G F lab u O (HubMono.trans G F lab u O
      (HubMono.trans G F lab u O (HubMono.trans G F lab u O (HubMono.trans G F lab u O
      (HubMono.trans G F lab u O (HubMono.trans G F lab u O (HubMono.trans G F lab u O hm₁ hm₂)
        hm₃) hm₄) hm₅) hm₆) hm₇) hm₈) hm₉) hm₁₀
  · rw [hx₁₀, hx₉, hx₈, hx₇, hx₆, hx₅, hx₄, hx₃, hx₂, hx₁]
  · simp only [appKeys, askHdl, askKey, HProg.toAdv]
    erw [run_query_g, hor₁]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₂]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₃]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₄]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₅]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₆]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₇]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₈]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₉]
    erw [PMF.pure_bind]
    simp only [HProg.toAdv]
    erw [run_query_g, hor₁₀]
    erw [PMF.pure_bind]
    simp only [hy3, hy4, hy5, hy6]
    rfl

end Chains


/-! ## The real handshake over the key schedule against the fixed key derivation -/

section Bridge

/-- The step of the system of a protocol over a game at a state with a key: the lift of the run
of the protocol against the oracle of the key. -/
theorem sys_step_some {τ E O Q A : Type} (P : OProt τ E O Q A) (G : KeyedGame Q A) (k : G.Key)
    (t : τ) (st : G.State) (e : E) :
    (P.sys G).step (some k, (t, st)) e =
      liftPMF ((OracleAdv.run (G.oracle k) (P.step t e) st).map fun x =>
        ((some k, (x.1.1, x.2)), x.1.2)) := by
  simp only [OProt.sys, KeyedSys.lazy, KeyedSys.lazyStep, OProt.keyed, OProt.plugStep,
    CatCrypt.Crypto.PAKE.CPaceSquare.sampleFrom_ofPMF_eq_liftPMF, SPComp.bind_assoc, SPComp.pure_bind, liftPMF_bind_pure]
  rw [PMF.map_comp]
  rfl

/-- The step of the system of a protocol over a game at a state without a key: the key is drawn
first. -/
theorem sys_step_none {τ E O Q A : Type} (P : OProt τ E O Q A) (G : KeyedGame Q A)
    (t : τ) (st : G.State) (e : E) :
    (P.sys G).step (none, (t, st)) e =
      liftPMF (G.keyDist.bind fun k => (OracleAdv.run (G.oracle k) (P.step t e) st).map fun x =>
        ((some k, (x.1.1, x.2)), x.1.2)) := by
  simp only [OProt.sys, KeyedSys.lazy, KeyedSys.lazyStep, OProt.keyed, OProt.plugStep,
    CatCrypt.Crypto.PAKE.CPaceSquare.sampleFrom_ofPMF_eq_liftPMF, SPComp.bind_assoc, SPComp.pure_bind, liftPMF_bind_pure,
    SPComp.bind_assoc, liftPMF_bind_liftPMF]
  rw [ite_eq_left trivial]
  congr 2
  funext a
  rw [PMF.map_comp]
  rfl

end Bridge


section Corner

open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp fixedKDF)

variable {Sc W Tr Hs VK SK Sig Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)
  (A : KSAlg W Tr VK SK Sig Sec) (hl : Tr → Tr)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- **The game of the real handshake with the key derivation `κ`, with the event `kdf` answered
`ack`**: the game `gameK κ A false` with an unchanged state at `kdf`. -/
noncomputable def gameKAck {S T : Type} [Fintype S] [Nonempty S]
    (κ : KDFOp T (TInp Tr W) Sec) (B : TLSAlg S W Tr VK SK Sig Sec) :
    KeyedGame (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) :=
  { gameK κ B false with
    oracle := fun k s e =>
      match e with
      | .inr (.kdf _) => PMF.pure (.inr .ack, s)
      | e => (gameK κ B false).oracle k s e }

/-- The algorithms of the real handshake over the group `G`: the transcript operations and the
signature scheme of `A`. -/
abbrev realAlg : TLSAlg Sc W Tr VK SK Sig Sec := tlsDHAlg G A.sig A.toTrOps

/-- **The fixed key derivation of the handshake over the key schedule** at the closed forms. -/
noncomputable abbrev ksFixed : KDFOp Unit (TInp Tr W) Sec :=
  fixedKDF (ksKDF F lab A.fin hl)

/-- The shared value of the handle of a handshake secret at the representative `r`, read from
the exponents. -/
def dhOf (xs : List Sc) : GH KSName (ℕ × W) Tr → W
  | .xtr _ _ (.src _ r) => G.exp r.2 (xs.getD r.1 0)
  | _ => G.pub 0

/-- **The state of the real handshake of a state of the handshake over the key schedule**, at the
exponents `xs` of the source: the shares of the sessions are read as their exponents, and the
handle of a server session as its shared value. -/
def tlsOf (xs : List Sc) (t : KRSt W Tr VK SK Sec) : TRStT Sc W Tr VK SK Sec Unit where
  st := t.st
  lt := t.lt
  eph x := (t.eph x).bind fun p => xs[p.1]?
  srv x := (t.srv x).map fun p => (p.1, dhOf G xs p.2.1, p.2.2)
  log := t.log
  ro := ()

/-- **The invariant of the handshake state against the state of the components**: the counter is
the number of exponents, the share of a client session is the share of an exponent, and the handle
of a server session is the handle of a handshake secret that the components hold. -/
def KInv (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) : Prop :=
  t.cnt = (srcS s).1.length ∧
    (∀ x p, t.eph x = some p → ∃ e, (srcS s).1[p.1]? = some e ∧ G.pub e = p.2) ∧
    (∀ x p, t.srv x = some p → ∃ r e', p.2.1 = hHS F.a0 r ∧ (srcS s).1[r.1]? = some e' ∧
      ∃ y, (kp s .HS).tab p.2.1 = some y)

end Corner


section Assembly

open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp fixedKDF)

variable {Sc W Tr Hs VK SK Sig Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)
  (A : KSAlg W Tr VK SK Sig Sec) (hl : Tr → Tr)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- The state of the components in a state of the key-schedule game. -/
def stS (st : (gks 𝕀 𝕘).State) : isumState (comp 𝕀 𝕘) := st.2.2.2

/-- **The event specification**: from a state of the invariant, the run of the activation of the
handshake against the key-schedule game keeps the invariant at every outcome, and its image under
the output and the state of the real handshake is the step of the real handshake. -/
def EvGood (e : TOEv W Tr Sig Sec) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) : Prop :=
  (∀ x ∈ (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep A F.a0 false t e).toAdv A)
      ((), (), (none, s))).support,
    ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧ KInv G F lab u O s' x.1.1) ∧
  (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep A F.a0 false t e).toAdv A)
      ((), (), (none, s))).map (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) =
    (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t) e

/-- The event specification at every event. -/
def EvSpec : Prop :=
  ∀ (e : TOEv W Tr Sig Sec) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec), HubOK G F lab u O s → KInv G F lab u O s t →
    EvGood G F lab u O A hl e k s t

end Assembly


section Init

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

theorem gks_init : ∃ s₀ : isumState (comp 𝕀 𝕘), (gks 𝕀 𝕘).init = ((), (), (none, s₀)) ∧
    srcS s₀ = ([], [], fun _ => none) ∧ ∀ n, kp s₀ n = kpInit ((𝕀).zeroOf n) :=
  ⟨_, rfl, rfl, fun _ => rfl⟩

end Init


section InitOK

variable {Sc W Tr Hs Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- The initial state of the components satisfies the invariant. -/
theorem hubOK_init (s₀ : isumState (comp 𝕀 𝕘)) (h1 : srcS s₀ = ([], [], fun _ => none))
    (h2 : ∀ n, kp s₀ n = kpInit ((𝕀).zeroOf n)) : HubOK G F lab u O s₀ := by
  refine ⟨?_, ?_, false, ?_⟩
  · rw [h1]
    intro x hx
    simp at hx
  · intro n h y hy
    rw [h2] at hy
    unfold kpInit KDInst.zeroOf at hy
    by_cases hz : (𝕀).G.zeroH n = true
    · simp only [hz, ite_true, Option.bind_some] at hy
      by_cases hh : h = .const n
      · subst hh
        simp only [ite_true] at hy
        obtain rfl := Option.some.inj hy
        rw [h1]
        simp [hv]
        rfl
      · simp [hh] at hy
    · simp [hz] at hy
  · rw [h2]
    simp [kpInit, KDInst.zeroOf, sI, tlsInst, tlsGraph]
    rfl

end InitOK


/-- A possible outcome of a lifted distribution is in its support. -/
theorem mem_support_of_isOutcome_liftPMF {α : Type} {p : PMF α} {a : α}
    (h : IsOutcome (liftPMF p) a) : a ∈ p.support := by
  obtain ⟨hp, hp', h⟩ := h
  have hm : some (a, hp') ∈ (p.map fun x => some (x, hp)).support := h
  rw [PMF.support_map] at hm
  obtain ⟨x, hx, e⟩ := hm
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e.1 ▸ hx

/-- The image of a lifted distribution under a map. -/
theorem spcomp_map_liftPMF {α β : Type} (p : PMF α) (g : α → β) :
    SPComp.map g (liftPMF p) = liftPMF (p.map g) :=
  liftPMF_bind_pure p g

/-- The step of the oracle protocol over a game at a state with a key. -/
theorem oracle_sys_step_some {E O : Type} (G' : KeyedGame E O) (k : G'.Key) (st : G'.State)
    (e : E) :
    ((OProt.oracle (Q := E) (A := O)).sys G').step (some k, ((), st)) e =
      liftPMF ((G'.oracle k st e).map fun x => ((some k, ((), x.2)), x.1)) := by
  rw [sys_step_some]
  congr 1
  simp only [OProt.oracle, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- The step of the oracle protocol over a game at a state without a key. -/
theorem oracle_sys_step_none {E O : Type} (G' : KeyedGame E O) (st : G'.State) (e : E) :
    ((OProt.oracle (Q := E) (A := O)).sys G').step (none, ((), st)) e =
      liftPMF (G'.keyDist.bind fun k => (G'.oracle k st e).map fun x => ((some k, ((), x.2)), x.1)) := by
  rw [sys_step_none]
  congr 1
  refine congrArg _ (funext fun k => ?_)
  simp only [OProt.oracle, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

section Realization

/-- The invariant of a state of the system of the handshake over the key schedule. -/
def SInv {W Tr Hs VK SK Sec Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
    [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] (G : DHGroup Sc W) (F : KSF W Tr Hs Sec)
    (lab : Lab) (u : PMF Sec) (O : KSName → Bool)
    (q : Option (gks (sI G F lab u O) (cfgReal (sI G F lab u O))).Key ×
      KRSt W Tr VK SK Sec × (gks (sI G F lab u O) (cfgReal (sI G F lab u O))).State) : Prop :=
  ∃ s, q.2.2 = ((), (), (none, s)) ∧ HubOK G F lab u O s ∧ KInv G F lab u O s q.2.1

open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp fixedKDF)

variable {Sc W Tr Hs VK SK Sig Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)
  (A : KSAlg W Tr VK SK Sig Sec) (hl : Tr → Tr)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The handshake over the real key schedule realizes the real handshake at the fixed key
derivation**, at distance `0`, from the specification of the events. -/
theorem tlsRealKS_realizes_fixed_of_events (hev : EvSpec G F lab u O A hl) :
    Realizes (tlsRealKS A (sodhPar G F lab u O))
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).sys
        (gameKAck (ksFixed F lab A hl) (realAlg G A))) (fun _ _ => 0) := by
  obtain ⟨s₀, h0, h1, h2⟩ := gks_init G F lab u O
  refine realizes_zero_of_stepMap_on _ _
    (SInv G F lab u O)
    (fun p => (p.1.map fun _ => (), ((), tlsOf G (srcS (stS G F lab u O p.2.2)).1 p.2.1)))
    ?_ ?_ ?_ ?_
  · refine ⟨s₀, h0, hubOK_init G F lab u O s₀ h1 h2, ?_, ?_, ?_⟩
    · rw [h1]; rfl
    · intro x p hp; cases hp
    · intro x p hp; cases hp
  · have hx : (srcS (stS G F lab u O (gks 𝕀 𝕘).init)).1 = [] := by
      rw [h0]
      exact congrArg Prod.fst h1
    show (none, (), tlsOf G (srcS (stS G F lab u O (gks 𝕀 𝕘).init)).1 kInit) = _
    rw [hx]
    have : tlsOf G [] (kInit (W := W) (Tr := Tr) (VK := VK) (SK := SK) (Sec := Sec)) =
        tInitK (ksFixed F lab A hl) := by
      unfold tlsOf kInit tInitK
      congr
    exact congrArg (fun z => ((none : Option Unit), (), z)) this
  · rintro ⟨o, kt, st⟩ e ⟨s, hst, hs, hk⟩
    simp only at hst
    subst hst
    refine exists_bind_pure_of_isOutcome _ (fun q => SInv G F lab u O (Prod.fst q)) ?_
    intro q hq
    cases o with
    | some k =>
      have hq' : IsOutcome (liftPMF ((OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((hsStep A F.a0 false kt e).toAdv A) ((), (), (none, s))).map fun x =>
            ((some k, (x.1.1, x.2)), x.1.2))) q := by
        have := sys_step_some (hsKS A F.a0 false) (gks 𝕀 𝕘) k kt ((), (), (none, s)) e
        exact (congrArg (fun c => IsOutcome c q) this).mp hq
      have hm := mem_support_of_isOutcome_liftPMF hq'
      rw [PMF.support_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      obtain ⟨s', h1, h2, h3⟩ := (hev e k s kt hs hk).1 x hx
      exact ⟨s', h1, h2, h3⟩
    | none =>
      have hq' : IsOutcome (liftPMF ((gks 𝕀 𝕘).keyDist.bind fun k =>
          (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep A F.a0 false kt e).toAdv A)
            ((), (), (none, s))).map fun x => ((some k, (x.1.1, x.2)), x.1.2))) q := by
        have := sys_step_none (hsKS A F.a0 false) (gks 𝕀 𝕘) kt ((), (), (none, s)) e
        exact (congrArg (fun c => IsOutcome c q) this).mp hq
      have hm := mem_support_of_isOutcome_liftPMF hq'
      rw [PMF.mem_support_bind_iff] at hm
      obtain ⟨k, -, hm⟩ := hm
      rw [PMF.support_map] at hm
      obtain ⟨x, hx, rfl⟩ := hm
      obtain ⟨s', h1, h2, h3⟩ := (hev e k s kt hs hk).1 x hx
      exact ⟨s', h1, h2, h3⟩
  · rintro ⟨o, kt, st⟩ e ⟨s, hst, hs, hk⟩
    simp only at hst
    subst hst
    have hC : ∀ k : (gks 𝕀 𝕘).Key,
        (((OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep A F.a0 false kt e).toAdv A)
          ((), (), (none, s))).map fun x => ((some k, (x.1.1, x.2)), x.1.2)).map fun p =>
            ((Option.map (fun _ => ()) p.1.1, (),
              tlsOf G (srcS (stS G F lab u O p.1.2.2)).1 p.1.2.1), p.2)) =
          ((gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle ()
            (tlsOf G (srcS s).1 kt) e).map fun x => ((some (), ((), x.2)), x.1) := by
      intro k
      erw [PMF.map_comp, ← (hev e k s kt hs hk).2, PMF.map_comp]
      rfl
    cases o with
    | some k =>
      show SPComp.map _ (((hsKS A F.a0 false).sys (gks 𝕀 𝕘)).step
        (some k, (kt, ((), (), (none, s)))) e) = _
      erw [sys_step_some, spcomp_map_liftPMF]
      show _ = ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).sys
        (gameKAck (ksFixed F lab A hl) (realAlg G A))).step
        (some (), ((), tlsOf G (srcS s).1 kt)) e
      erw [oracle_sys_step_some]
      exact congrArg liftPMF (hC k)
    | none =>
      show SPComp.map _ (((hsKS A F.a0 false).sys (gks 𝕀 𝕘)).step
        (none, (kt, ((), (), (none, s)))) e) = _
      erw [sys_step_none, spcomp_map_liftPMF]
      show _ = ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).sys
        (gameKAck (ksFixed F lab A hl) (realAlg G A))).step
        (none, ((), tlsOf G (srcS s).1 kt)) e
      erw [oracle_sys_step_none]
      refine congrArg liftPMF ?_
      erw [PMF.map_bind]
      refine (congrArg (PMF.bind (gks 𝕀 𝕘).keyDist) (funext hC)).trans ?_
      erw [PMF.bind_const]

end Realization


section EventTools

open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp fixedKDF)

namespace HProg

variable {W Tr Hs VK SK Sig Sec α β : Type}

private theorem bind_ret_left' (a : α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.ret a).bind f = f a := rfl

private theorem bind_ask' (q : KQ W Tr Hs Sec) (k : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.ask q k).bind f = .ask q fun a => (k a).bind f := rfl

private theorem bind_keygen' (pid : PartyId) (k : VK × SK → HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.keygen pid k).bind f = .keygen pid fun l => (k l).bind f := rfl

private theorem bind_sign' (pid : PartyId) (sk : SK) (t : Tr)
    (k : Sig → HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.sign pid sk t k).bind f = .sign pid sk t fun s => (k s).bind f := rfl

private theorem bind_fin' (h : KHd W Tr) (key : Sec) (hon : Bool) (t : Tr)
    (k : Sec → HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.fin h key hon t k).bind f = .fin h key hon t fun v => (k v).bind f := rfl

end HProg

variable {W Tr Hs VK SK Sig Sec : Type}

private theorem ltProg_bind' {α β : Type} (s : KRSt W Tr VK SK Sec) (q : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (ltProg s q k).bind g = ltProg s q fun l s₁ => (k l s₁).bind g := by
  unfold ltProg
  split <;> rfl

private theorem bind_ite' {α β : Type} (c : Prop) [Decidable c]
    (P Q : HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (if c then P else Q).bind g = if c then P.bind g else Q.bind g := by
  split_ifs <;> rfl

private theorem askHdl_bind' {α β : Type} (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (askHdl q fail k).bind g = askHdl q (fail.bind g) fun h => (k h).bind g := by
  unfold askHdl
  simp only [HProg.bind_ask']
  congr 1
  funext a
  split <;> rfl

private theorem askKey_bind' {α β : Type} (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (askKey q fail k).bind g = askKey q (fail.bind g) fun v b => (k v b).bind g := by
  unfold askKey
  simp only [HProg.bind_ask']
  congr 1
  funext a
  split <;> rfl

private theorem askShare_bind' {α β : Type} (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : W → HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (askShare fail k).bind g = askShare (fail.bind g) fun X => (k X).bind g := by
  unfold askShare
  simp only [HProg.bind_ask']
  congr 1
  funext a
  split <;> rfl

private theorem hsSecrets_bind' {α β : Type} (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (hsSecrets a0 sh t1 fail k).bind g =
      hsSecrets a0 sh t1 (fail.bind g) fun hk => (k hk).bind g := by
  simp only [hsSecrets, askHdl_bind', askKey_bind']

private theorem appKeys_bind' {α β : Type} (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (appKeys a0 hHS tSF tCF fail k).bind g =
      appKeys a0 hHS tSF tCF (fail.bind g) fun v => (k v).bind g := by
  simp only [appKeys, askHdl_bind', askKey_bind']

/-- **A distribution that is the image of the real step and keeps an invariant**: the image of
`P` under `Φ` is `Q`, and every point of the support of `P` satisfies `Inv`. -/
def Good {X Y : Type} (P : PMF X) (Φ : X → Y) (Q : PMF Y) (Inv : X → Prop) : Prop :=
  (∀ x ∈ P.support, Inv x) ∧ P.map Φ = Q

theorem Good.pure {X Y : Type} {Φ : X → Y} {Inv : X → Prop} {x : X} {y : Y} (h : Φ x = y)
    (hi : Inv x) : Good (PMF.pure x) Φ (PMF.pure y) Inv := by
  refine ⟨fun z hz => ?_, by rw [PMF.pure_map, h]⟩
  rw [PMF.mem_support_pure_iff] at hz
  exact hz ▸ hi

theorem Good.bind {X Y A : Type} {Φ : X → Y} {Inv : X → Prop} {P : PMF A} {f : A → PMF X}
    {g : A → PMF Y} (h : ∀ a, Good (f a) Φ (g a) Inv) : Good (P.bind f) Φ (P.bind g) Inv := by
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨a, -, ha⟩ := hz
    exact (h a).1 z ha
  · rw [PMF.map_bind]
    exact congrArg _ (funext fun a => (h a).2)

theorem Good.bind' {X Y A : Type} {Φ : X → Y} {Inv : X → Prop} {P : PMF A} {f : A → PMF X}
    {g : A → PMF Y} (h : ∀ a ∈ P.support, Good (f a) Φ (g a) Inv) :
    Good (P.bind f) Φ (P.bind g) Inv := by
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨a, ha, hz⟩ := hz
    exact (h a ha).1 z hz
  · rw [PMF.map_bind]
    exact PMF.bind_congr_support _ _ _ fun a ha => (h a ha).2

theorem Good.congr {X Y : Type} {Φ : X → Y} {Inv : X → Prop} {P P' : PMF X} {Q Q' : PMF Y}
    (hP : P = P') (hQ : Q = Q') (h : Good P' Φ Q' Inv) : Good P Φ Q Inv := by
  subst hP; subst hQ; exact h

end EventTools


section Events

open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp fixedKDF)

variable {Sc W Tr Hs VK SK Sig Sec : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  (G : DHGroup Sc W) (F : KSF W Tr Hs Sec) (lab : Lab) (u : PMF Sec) (O : KSName → Bool)
  (A : KSAlg W Tr VK SK Sig Sec) (hl : Tr → Tr)

local notation "𝕀" => sI G F lab u O
local notation "𝕘" => cfgReal (sI G F lab u O)

/-- A state of the handshake with the same counter, shares and handles keeps the invariant. -/
theorem KInv.of_fields {s : isumState (comp 𝕀 𝕘)} {t t' : KRSt W Tr VK SK Sec}
    (h : KInv G F lab u O s t) (h1 : t'.cnt = t.cnt) (h2 : t'.eph = t.eph) (h3 : t'.srv = t.srv) :
    KInv G F lab u O s t' := by
  obtain ⟨a, b, c⟩ := h
  exact ⟨by rw [h1]; exact a, by rw [h2]; exact b, by rw [h3]; exact c⟩

/-- The invariant is kept by a state of the components with the same exponents and more
registrations. -/
theorem KInv.mono {s s₂ : isumState (comp 𝕀 𝕘)} {t : KRSt W Tr VK SK Sec}
    (h : KInv G F lab u O s t) (hx : (srcS s₂).1 = (srcS s).1) (hm : HubMono G F lab u O s s₂) :
    KInv G F lab u O s₂ t := by
  obtain ⟨c0, c1, c2⟩ := h
  unfold KInv
  rw [hx]
  refine ⟨c0, c1, fun y p hp => ?_⟩
  obtain ⟨r, e', h₁, he, z, hz⟩ := c2 y p hp
  exact ⟨r, e', h₁, he, z, hm .HS _ _ hz⟩

/-- The state with the share of the exponent `x` for the session `sess`. -/
def ownSt (t : KRSt W Tr VK SK Sec) (sess : Inst) (x : Sc) : KRSt W Tr VK SK Sec :=
  { t with eph := Function.update t.eph sess (some (t.cnt, G.pub x)), cnt := t.cnt + 1 }

/-- A new exponent of the source and a new share of a session. -/
theorem kinv_own (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) (hk : KInv G F lab u O s t)
    (x : Sc) (sess : Inst) :
    KInv G F lab u O (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2))
      { t with eph := Function.update t.eph sess (some (t.cnt, G.pub x)), cnt := t.cnt + 1 } := by
  have h1 : srcS (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)) =
      ((srcS s).1 ++ [x], (srcS s).2) := srcSt_putS _ _ _ _
  have hkp : ∀ m, kp (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)) m = kp s m :=
    fun m => kp_putS s .KEM m _ _
  obtain ⟨c0, c1, c2⟩ := hk
  unfold KInv
  rw [h1]
  refine ⟨by simp [c0], ?_, ?_⟩
  · intro y p hp
    by_cases hy : y = sess
    · subst hy
      simp only [Function.update_self, Option.some.injEq] at hp
      subst hp
      exact ⟨x, by simp [c0], rfl⟩
    · simp only [Function.update_of_ne hy] at hp
      obtain ⟨e, he, hpe⟩ := c1 y p hp
      exact ⟨e, by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he], hpe⟩
  · intro y p hp
    obtain ⟨r, e', h₁, he, z, hz⟩ := c2 y p hp
    refine ⟨r, e', h₁, ?_, z, by rw [hkp]; exact hz⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]

/-- The real state of a state with a new exponent and a new share of a session. -/
theorem tlsOf_own (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) (hk : KInv G F lab u O s t)
    (x : Sc) (sess : Inst) :
    tlsOf G ((srcS s).1 ++ [x])
        { t with eph := Function.update t.eph sess (some (t.cnt, G.pub x)), cnt := t.cnt + 1 } =
      { tlsOf G (srcS s).1 t with
        eph := Function.update (tlsOf G (srcS s).1 t).eph sess (some x) } := by
  obtain ⟨c0, c1, c2⟩ := hk
  have e1 : (fun y => (Function.update t.eph sess (some (t.cnt, G.pub x)) y).bind
      fun p => ((srcS s).1 ++ [x])[p.1]?) =
      Function.update (fun y => (t.eph y).bind fun p => (srcS s).1[p.1]?) sess (some x) := by
    funext y
    by_cases hy : y = sess
    · subst hy; simp [c0]
    · simp only [Function.update_of_ne hy]
      cases hy' : t.eph y with
      | none => rfl
      | some p =>
        obtain ⟨e, he, -⟩ := c1 y p hy'
        simp only [Option.bind_some]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
  have e2 : ∀ y, (t.srv y).map (fun p => (p.1, dhOf G ((srcS s).1 ++ [x]) p.2.1, p.2.2)) =
      (t.srv y).map (fun p => (p.1, dhOf G (srcS s).1 p.2.1, p.2.2)) := by
    intro y
    cases hy : t.srv y with
    | none => rfl
    | some p =>
      obtain ⟨r, e', h₁, he, -⟩ := c2 y p hy
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      rw [h₁]
      simp only [hHS, dhOf]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
  simp only [tlsOf]
  rw [e1]
  congr 1
  funext y
  exact e2 y

/-- The honest port at the real handshake over the state of a state of the handshake over the key
schedule is the honest port of the latter. -/
theorem realHonK_tlsOf (xs : List Sc) (t : KRSt W Tr VK SK Sec) (h : HEv) :
    realHonK (ksFixed F lab A hl) (tlsOf G xs t) h =
      PMF.pure ((kHon t h).1, tlsOf G xs (kHon t h).2) := by
  cases h with
  | newSession sid pid peer role =>
    by_cases hc : (t.st.recs (sid, pid)).isNone = true
    · simp [realHonK, kHon, tlsOf, ksFixed, fixedKDF, hc, PMF.pure_map]
    · simp [realHonK, kHon, tlsOf, ksFixed, fixedKDF, hc]
  | getKey sid pid => simp [realHonK, kHon, tlsOf]

theorem kHon_fields (t : KRSt W Tr VK SK Sec) (h : HEv) :
    (kHon t h).2.cnt = t.cnt ∧ (kHon t h).2.eph = t.eph ∧ (kHon t h).2.srv = t.srv := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | getKey sid pid => exact ⟨rfl, rfl, rfl⟩

/-- The honest events. -/
theorem ev_inl (h : HEv) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s) (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inl h) k s t := by
  have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep A F.a0 false t (.inl h)).toAdv A)
      ((), (), (none, s)) =
      PMF.pure (((kHon t h).2, .inl (kHon t h).1), ((), (), (none, s))) := rfl
  have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t)
      (.inl h) = PMF.pure (.inl (kHon t h).1, tlsOf G (srcS s).1 (kHon t h).2) := by
    show (realHonK _ _ h).map _ = _
    rw [realHonK_tlsOf, PMF.pure_map]
  obtain ⟨f1, f2, f3⟩ := kHon_fields t h
  unfold EvGood
  exact Good.congr hP hQ (Good.pure rfl ⟨s, rfl, hs, KInv.of_fields G F lab u O hk f1 f2 f3⟩)

/-- The signing key pair of the party `pid` at a state, generated at its first use. -/
noncomputable def ltAtK (t : KRSt W Tr VK SK Sec) (pid : PartyId) :
    PMF ((VK × SK) × KRSt W Tr VK SK Sec) :=
  match t.lt pid with
  | some l => PMF.pure (l, t)
  | none => A.sig.keyDist.map fun l => (l, { t with lt := Function.update t.lt pid (some l) })

theorem ltProg_run {α σ : Type} (orac : σ → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × σ)) (st : σ)
    (t : KRSt W Tr VK SK Sec) (pid : PartyId)
    (f : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α) :
    OracleAdv.run orac ((ltProg t pid f).toAdv A) st =
      (ltAtK A t pid).bind fun p => OracleAdv.run orac ((f p.1 p.2).toAdv A) st := by
  unfold ltProg ltAtK
  cases t.lt pid with
  | some l => simp
  | none =>
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.bind_map]
    rfl

theorem ltAt_tlsOf (xs : List Sc) (t : KRSt W Tr VK SK Sec) (pid : PartyId) :
    ltAt (realAlg G A) (tlsOf G xs t) pid =
      (ltAtK A t pid).map fun p => (p.1, tlsOf G xs p.2) := by
  unfold ltAt ltAtK
  simp only [tlsOf]
  cases t.lt pid with
  | some l => simp [PMF.pure_map]
  | none =>
    simp only [PMF.map_comp]
    rfl

theorem ltAtK_spec (t : KRSt W Tr VK SK Sec) (pid : PartyId) :
    ∀ p ∈ (ltAtK A t pid).support, p.2.lt pid = some p.1 ∧ p.2.cnt = t.cnt ∧ p.2.eph = t.eph ∧
      p.2.srv = t.srv ∧ p.2.st = t.st ∧ p.2.log = t.log ∧ p.2.done = t.done := by
  intro p hp
  unfold ltAtK at hp
  cases hlt : t.lt pid with
  | some l =>
    rw [hlt] at hp
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨hlt, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [hlt] at hp
    simp only [PMF.support_map, Set.mem_image] at hp
    obtain ⟨l, -, rfl⟩ := hp
    exact ⟨by simp, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An event whose program returns without a query. -/
theorem ev_ret (e : TOEv W Tr Sig Sec) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t t' : KRSt W Tr VK SK Sec) (o : TOOut W VK SK Sig Sec)
    (hp : hsStep (Hs := Hs) A F.a0 false t e = HProg.ret (t', o)) (hs : HubOK G F lab u O s)
    (hk : KInv G F lab u O s t')
    (hq : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t) e =
      PMF.pure (o, tlsOf G (srcS s).1 t')) :
    EvGood G F lab u O A hl e k s t := by
  have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep A F.a0 false t e).toAdv A)
      ((), (), (none, s)) = PMF.pure ((t', o), ((), (), (none, s))) := by
    rw [hp]; rfl
  unfold EvGood
  exact Good.congr hP hq (Good.pure (x := ((t', o), ((), (), (none, s)))) rfl ⟨s, rfl, hs, hk⟩)

/-- The idle event. -/
theorem ev_idle (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s) (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr .idle) k s t :=
  ev_ret G F lab u O A hl _ k s t t (.inr .ack) rfl hs hk (by
    show (PMF.pure _).map _ = _
    rw [PMF.pure_map])

/-- The poll event. -/
theorem ev_poll (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s) (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr .poll) k s t :=
  ev_ret G F lab u O A hl _ k s t { t with st := (pollStep t.st).1 }
    (.inr (.notice (pollStep t.st).2)) rfl hs (KInv.of_fields G F lab u O hk rfl rfl rfl) (by
    show (PMF.pure _).map _ = _
    rw [PMF.pure_map]; rfl)

/-- The public-key event. -/
theorem ev_pub (pid : PartyId) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s) (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.pub pid)) k s t := by
  unfold EvGood
  cases hlt : t.lt pid with
  | some l =>
    have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep (Hs := Hs) A F.a0 false t (.inr (.pub pid))).toAdv A)
        ((), (), (none, s)) = PMF.pure ((t, .inr (.pub l.1)), ((), (), (none, s))) := by
      simp only [hsStep, kAdv, ltProg, hlt, HProg.bind, HProg.toAdv, OracleAdv.run_ret]
      rfl
    refine Good.congr hP ?_ (Good.pure rfl ⟨s, rfl, hs, hk⟩)
    show (PMF.map _ (ltAt _ _ _)).map _ = _
    simp only [ltAt, tlsOf, hlt, PMF.pure_map]
    rfl
  | none =>
    have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsStep (Hs := Hs) A F.a0 false t (.inr (.pub pid))).toAdv A)
        ((), (), (none, s)) = A.sig.keyDist.bind fun l =>
          PMF.pure (({ t with lt := Function.update t.lt pid (some l) }, .inr (.pub l.1)),
            ((), (), (none, s))) := by
      simp only [hsStep, kAdv, ltProg, hlt, HProg.bind, HProg.toAdv, OracleAdv.run_rand,
        OracleAdv.run_ret]
      rfl
    have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t)
        (.inr (.pub pid)) = A.sig.keyDist.bind fun l => PMF.pure (.inr (.pub l.1),
          tlsOf G (srcS s).1 { t with lt := Function.update t.lt pid (some l) }) := by
      show (PMF.map _ (ltAt _ _ _)).map _ = _
      simp only [ltAt, tlsOf, hlt]
      rw [PMF.map_comp, PMF.map_comp]
      exact PMF.bind_pure_comp _ _ |>.symm
    refine Good.congr hP hQ (Good.bind fun l => Good.pure rfl ⟨s, rfl, hs, ?_⟩)
    exact KInv.of_fields G F lab u O hk rfl rfl rfl

/-- The corruption event. -/
theorem ev_corrupt (pid : PartyId) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s) (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.corrupt pid)) k s t := by
  by_cases hp : kPending t pid = true
  · refine ev_ret G F lab u O A hl _ k s t t (.inr .ack) ?_ hs hk ?_
    · simp only [hsStep, kAdv, hp, ite_true, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, corruptK]
      have : Pending (tlsOf G (srcS s).1 t) pid = true := hp
      simp only [this, ite_true, PMF.pure_map]
  · have hp' : kPending t pid = false := by simpa using hp
    have hp'' : Pending (tlsOf G (srcS s).1 t) pid = false := hp'
    unfold EvGood
    cases hlt : t.lt pid with
    | some l =>
      have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((hsStep (Hs := Hs) A F.a0 false t (.inr (.corrupt pid))).toAdv A) ((), (), (none, s)) =
          PMF.pure (({ t with st := corruptStep t.st pid }, .inr (.secret l.2)),
            ((), (), (none, s))) := by
        simp only [hsStep, kAdv, hp', ltProg, hlt, HProg.bind, HProg.toAdv, OracleAdv.run_ret]
        simp
        rfl
      refine Good.congr hP ?_ (Good.pure rfl ⟨s, rfl, hs, KInv.of_fields G F lab u O hk rfl rfl rfl⟩)
      show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, corruptK, hp'', Bool.false_eq_true, ite_false]
      simp only [ltAt, tlsOf, hlt, PMF.pure_map]
      rfl
    | none =>
      have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((hsStep (Hs := Hs) A F.a0 false t (.inr (.corrupt pid))).toAdv A) ((), (), (none, s)) =
          A.sig.keyDist.bind fun l => PMF.pure
            (({ t with st := corruptStep t.st pid, lt := Function.update t.lt pid (some l) }, .inr (.secret l.2)), ((), (), (none, s))) := by
        simp only [hsStep, kAdv, hp', ltProg, hlt, HProg.bind, HProg.toAdv, OracleAdv.run_rand,
          OracleAdv.run_ret]
        simp
        rfl
      have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t)
          (.inr (.corrupt pid)) = A.sig.keyDist.bind fun l => PMF.pure (.inr (.secret l.2),
            tlsOf G (srcS s).1 { t with st := corruptStep t.st pid, lt := Function.update t.lt pid (some l) }) := by
        show (realAdvK _ _ _ _ _).map _ = _
        simp only [realAdvK, corruptK, hp'', Bool.false_eq_true, ite_false]
        simp only [ltAt, tlsOf, hlt]
        rw [PMF.map_comp, PMF.map_comp]
        exact PMF.bind_pure_comp _ _ |>.symm
      refine Good.congr hP hQ (Good.bind fun l => Good.pure rfl ⟨s, rfl, hs, ?_⟩)
      exact KInv.of_fields G F lab u O hk rfl rfl rfl

/-- The hello event. -/
theorem ev_hello (sid : SessionId) (pid : PartyId) (k : (gks 𝕀 𝕘).Key)
    (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s)
    (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.hello sid pid)) k s t := by
  rcases hr : t.st.recs (sid, pid) with _ | r
  · refine ev_ret G F lab u O A hl _ k s t t (.inr (.share none)) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kHello, hr, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, helloStep, tlsOf, hr, PMF.pure_map]
  · by_cases hro : r.role = .initiator
    · rcases he : t.eph (sid, pid) with _ | p
      · have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k)
            ((hsStep (Hs := Hs) A F.a0 false t (.inr (.hello sid pid))).toAdv A)
            ((), (), (none, s)) = (PMF.uniformFintype Sc).bind fun x => PMF.pure
              ((ownSt G t (sid, pid) x, .inr (.share (some (G.pub x)))),
                ((), (), (none, putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)))) := by
          simp only [hsStep, kAdv, kHello, hr, hro, ite_true, he, askShare, HProg.bind,
            HProg.toAdv]
          erw [run_query_g]
          erw [gks_srcOwn k (none, s) .KEM rfl ()]
          erw [hub_srcOwn G F lab u O k s]
          erw [PMF.map_comp, PMF.bind_map]
          refine congrArg _ (funext fun x => ?_)
          rfl
        have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle ()
            (tlsOf G (srcS s).1 t) (.inr (.hello sid pid)) =
            (PMF.uniformFintype Sc).bind fun x => PMF.pure (.inr (.share (some (G.pub x))),
              tlsOf G ((srcS s).1 ++ [x]) (ownSt G t (sid, pid) x)) := by
          show (realAdvK _ _ _ _ _).map _ = _
          have he' : (tlsOf G (srcS s).1 t).eph (sid, pid) = none := by simp [tlsOf, he]
          simp only [realAdvK, helloStep, show (tlsOf G (srcS s).1 t).st = t.st from rfl, hr, hro,
            ite_true, he']
          refine Eq.trans ?_ (PMF.bind_pure_comp _ _).symm
          rw [PMF.map_comp]
          refine congrArg (fun g => PMF.map g (PMF.uniformFintype Sc)) (funext fun x => ?_)
          exact Prod.ext rfl (tlsOf_own G F lab u O s t hk x (sid, pid)).symm
        have hxs : ∀ x : Sc, srcS (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2)) =
            ((srcS s).1 ++ [x], (srcS s).2) := fun x => srcSt_putS _ _ _ _
        unfold EvGood
        refine Good.congr hP hQ (Good.bind fun x => Good.pure ?_
          ⟨putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2), rfl, hubOK_own G F lab u O s hs x,
            kinv_own G F lab u O s t hk x (sid, pid)⟩)
        show (_, tlsOf G (srcS (putS s .KEM () ((srcS s).1 ++ [x], (srcS s).2))).1 _) = _
        rw [hxs]
      · obtain ⟨e, hpe, hpub⟩ := hk.2.1 _ p he
        refine ev_ret G F lab u O A hl _ k s t t (.inr (.share (some p.2))) ?_ hs hk ?_
        · simp only [hsStep, kAdv, kHello, hr, hro, ite_true, he, HProg.bind]
        · show (realAdvK _ _ _ _ _).map _ = _
          simp only [realAdvK, helloStep, tlsOf, hr, hro, ite_true, he, hpe, Option.bind_some,
            PMF.pure_map]
          rw [hpub]
    · refine ev_ret G F lab u O A hl _ k s t t (.inr (.share none)) ?_ hs hk ?_
      · simp only [hsStep, kAdv, kHello, hr, hro, ite_false, HProg.bind]
      · show (realAdvK _ _ _ _ _).map _ = _
        simp only [realAdvK, helloStep, tlsOf, hr, hro, ite_false, PMF.pure_map]

/-- **The hello law**: the prefix of a transcript up to the ServerHello is recovered from the
transcripts of CertificateVerify and of server Finished. -/
def HelloLaw (A : KSAlg W Tr VK SK Sig Sec) (hl : Tr → Tr) : Prop :=
  (∀ a b c X Y vk sg, hl (A.trCV (A.trCert (A.tr1 a b c X Y) vk) sg) = A.tr1 a b c X Y) ∧
    ∀ a b c X Y vk sg sf, hl (A.trSF (A.trCV (A.trCert (A.tr1 a b c X Y) vk) sg) sf) =
      A.tr1 a b c X Y

/-- A program that starts with the key pair of a party: the invariant over the draws of the key
pair. -/
theorem good_ltProg (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec)
    (pid : PartyId)
    (f : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec
      (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (Q : VK × SK → KRSt W Tr VK SK Sec → PMF (TOOut W VK SK Sig Sec × TRStT Sc W Tr VK SK Sec Unit))
    (h : ∀ q ∈ (ltAtK A t pid).support,
      Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((f q.1 q.2).toAdv A) ((), (), (none, s)))
        (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) (Q q.1 q.2)
        (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
          KInv G F lab u O s' x.1.1)) :
    Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((ltProg t pid f).toAdv A) ((), (), (none, s)))
      (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1))
      ((ltAtK A t pid).bind fun q => Q q.1 q.2)
      (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
        KInv G F lab u O s' x.1.1) := by
  erw [ltProg_run]
  exact Good.bind' h

/-- The seven queries of the handshake secrets, in the form of a distribution that keeps the
invariant. -/
theorem good_hsSecrets (hlabs : LabsOK lab) (hO : OutsOK O) (k : (gks 𝕀 𝕘).Key)
    (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s) (sh : ℕ × W) (e : Sc)
    (he : (srcS s).1[sh.1]? = some e) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (kont : HsKeys W Tr Sec →
      HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (Q : PMF (TOOut W VK SK Sig Sec × TRStT Sc W Tr VK SK Sec Unit))
    (h : ∀ (s₂ : isumState (comp 𝕀 𝕘)) (ρ : ℕ × W) (honC honS : Bool), HubOK G F lab u O s₂ →
      HubMono G F lab u O s s₂ → (srcS s₂).1 = (srcS s).1 →
      (∃ e', (srcS s).1[ρ.1]? = some e' ∧ G.exp ρ.2 e' = G.exp sh.2 e) →
      (∃ y, (kp s₂ .HS).tab (hHS F.a0 ρ) = some y) →
      Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((kont ⟨hHS F.a0 ρ, .xpd .CHT (hHS F.a0 ρ) t1, chtV F lab (G.exp sh.2 e) t1, honC,
            .xpd .SHT (hHS F.a0 ρ) t1, shtV F lab (G.exp sh.2 e) t1, honS⟩).toAdv A)
          ((), (), (none, s₂)))
        (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) Q
        (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
          KInv G F lab u O s' x.1.1)) :
    Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((hsSecrets F.a0 sh t1 fail kont).toAdv A)
        ((), (), (none, s)))
      (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) Q
      (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
        KInv G F lab u O s' x.1.1) := by
  obtain ⟨s₂, ρ, honC, honS, hs₂, hm, hx, hρ, hy, hrun⟩ :=
    run_hsSecrets G F lab u O A hlabs hO k s hs sh e he t1 fail kont
  rw [hrun]
  exact h s₂ ρ honC honS hs₂ hm hx hρ hy

/-- The ten queries of the key of a session, in the form of a distribution that keeps the
invariant. -/
theorem good_appKeys (hlabs : LabsOK lab) (hO : OutsOK O) (k : (gks 𝕀 𝕘).Key)
    (s : isumState (comp 𝕀 𝕘)) (hs : HubOK G F lab u O s) (ρ : ℕ × W) (e' : Sc)
    (he' : (srcS s).1[ρ.1]? = some e') (hy : ∃ y, (kp s .HS).tab (hHS F.a0 ρ) = some y)
    (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (kont : TLSSquare.TKey Sec →
      HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (Q : PMF (TOOut W VK SK Sig Sec × TRStT Sc W Tr VK SK Sec Unit))
    (h : ∀ s₂ : isumState (comp 𝕀 𝕘), HubOK G F lab u O s₂ → HubMono G F lab u O s s₂ →
      (srcS s₂).1 = (srcS s).1 →
      Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k)
          ((kont (catV F lab (G.exp ρ.2 e') tSF, satV F lab (G.exp ρ.2 e') tSF,
            eamV F lab (G.exp ρ.2 e') tSF, rmV F lab (G.exp ρ.2 e') tCF)).toAdv A)
          ((), (), (none, s₂)))
        (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) Q
        (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
          KInv G F lab u O s' x.1.1)) :
    Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k)
        ((appKeys F.a0 (hHS F.a0 ρ) tSF tCF fail kont).toAdv A) ((), (), (none, s)))
      (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) Q
      (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
        KInv G F lab u O s' x.1.1) := by
  obtain ⟨s₂, hs₂, hm, hx, hrun⟩ :=
    run_appKeys G F lab u O A hlabs hO k s hs ρ e' he' hy tSF tCF fail kont
  rw [hrun]
  exact h s₂ hs₂ hm hx

/-- A share drawn from the source. -/
theorem good_askShare (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (fail : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (kont : W → HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec))
    (Qy : Sc → PMF (TOOut W VK SK Sig Sec × TRStT Sc W Tr VK SK Sec Unit))
    (h : ∀ y : Sc, Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((kont (G.pub y)).toAdv A)
        ((), (), (none, putS s .KEM () ((srcS s).1 ++ [y], (srcS s).2))))
        (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1)) (Qy y)
        (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
          KInv G F lab u O s' x.1.1)) :
    Good (OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((askShare fail kont).toAdv A) ((), (), (none, s)))
      (fun x => (x.1.2, tlsOf G (srcS (stS G F lab u O x.2)).1 x.1.1))
      ((PMF.uniformFintype Sc).bind Qy)
      (fun x => ∃ s', x.2 = ((), (), (none, s')) ∧ HubOK G F lab u O s' ∧
        KInv G F lab u O s' x.1.1) := by
  have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((askShare fail kont).toAdv A)
      ((), (), (none, s)) = (PMF.uniformFintype Sc).bind fun y =>
        OracleAdv.run ((gks 𝕀 𝕘).oracle k) ((kont (G.pub y)).toAdv A)
          ((), (), (none, putS s .KEM () ((srcS s).1 ++ [y], (srcS s).2))) := by
    simp only [askShare, HProg.toAdv]
    erw [run_query_g]
    erw [gks_srcOwn k (none, s) .KEM rfl ()]
    erw [hub_srcOwn G F lab u O k s]
    erw [PMF.map_comp, PMF.bind_map]
    refine congrArg _ (funext fun x => ?_)
    rfl
  rw [hP]
  exact Good.bind h

/-- The real state of a state after the server session `x` records its flight. -/
theorem tlsOf_srvSet (s : isumState (comp 𝕀 𝕘)) (t₁ : KRSt W Tr VK SK Sec)
    (hk : KInv G F lab u O s t₁) (y : Sc) (x : Inst) (tr : Tr) (ρ : ℕ × W) (e'' : Sc)
    (hρ : ((srcS s).1 ++ [y])[ρ.1]? = some e'') (cf : Sec) (n : ℕ)
    (lg : PartyId → List Tr) :
    tlsOf G ((srcS s).1 ++ [y])
        { t₁ with
          cnt := n
          srv := Function.update t₁.srv x (some (tr, hHS F.a0 ρ, cf))
          log := lg } =
      { tlsOf G (srcS s).1 t₁ with
        srv := Function.update (tlsOf G (srcS s).1 t₁).srv x (some (tr, G.exp ρ.2 e'', cf))
        log := lg } := by
  obtain ⟨c0, c1, c2⟩ := hk
  have e1 : (fun x' => (t₁.eph x').bind fun p => ((srcS s).1 ++ [y])[p.1]?) =
      fun x' => (t₁.eph x').bind fun p => (srcS s).1[p.1]? := by
    funext x'
    cases hx' : t₁.eph x' with
    | none => rfl
    | some p =>
      obtain ⟨e, he, -⟩ := c1 x' p hx'
      simp only [Option.bind_some]
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
  have e2 : (fun x' => (Function.update t₁.srv x (some (tr, hHS F.a0 ρ, cf)) x').map
      fun p => (p.1, dhOf G ((srcS s).1 ++ [y]) p.2.1, p.2.2)) =
      Function.update (fun x' => (t₁.srv x').map fun p => (p.1, dhOf G (srcS s).1 p.2.1, p.2.2))
        x (some (tr, G.exp ρ.2 e'', cf)) := by
    funext x'
    by_cases hx : x' = x
    · subst hx
      simp only [Function.update_self, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        true_and, and_true, dhOf, hHS]
      rw [List.getD_eq_getElem?_getD, hρ]
      rfl
    · simp only [Function.update_of_ne hx]
      cases hy : t₁.srv x' with
      | none => rfl
      | some p =>
        obtain ⟨r, e', h₁, he, -⟩ := c2 x' p hy
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        rw [h₁]
        simp only [hHS, dhOf]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]
  simp only [tlsOf]
  rw [e1, e2]

/-- The invariant after the server session `x` records its flight. -/
theorem kinv_srvSet (s s₃ : isumState (comp 𝕀 𝕘)) (t₁ : KRSt W Tr VK SK Sec)
    (hk : KInv G F lab u O s t₁) (y : Sc) (hx3 : (srcS s₃).1 = (srcS s).1 ++ [y])
    (hm : HubMono G F lab u O s s₃) (x : Inst) (tr : Tr) (ρ : ℕ × W) (cf : Sec)
    (lg : PartyId → List Tr) (hρ : ∃ e'', (srcS s₃).1[ρ.1]? = some e'')
    (hy : ∃ yv, (kp s₃ .HS).tab (hHS F.a0 ρ) = some yv) :
    KInv G F lab u O s₃
      { t₁ with
        cnt := t₁.cnt + 1
        srv := Function.update t₁.srv x (some (tr, hHS F.a0 ρ, cf))
        log := lg } := by
  obtain ⟨c0, c1, c2⟩ := hk
  refine ⟨by simp [hx3, c0], ?_, ?_⟩
  · intro x' p hp
    obtain ⟨e, he, hpe⟩ := c1 x' p hp
    exact ⟨e, by rw [hx3, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he], hpe⟩
  · intro x' p hp
    by_cases hx : x' = x
    · subst hx
      simp only [Function.update_self, Option.some.injEq] at hp
      subst hp
      obtain ⟨e'', he''⟩ := hρ
      exact ⟨ρ, e'', rfl, he'', hy⟩
    · simp only [Function.update_of_ne hx] at hp
      obtain ⟨r, e', h₁, he, z, hz⟩ := c2 x' p hp
      exact ⟨r, e', h₁, by rw [hx3, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1,
        he], z, hm .HS _ _ hz⟩

/-- The client Finished event. -/
theorem ev_cliRecv (hlabs : LabsOK lab) (hO : OutsOK O) (hh : HelloLaw A hl) (sid : SessionId)
    (pid : PartyId) (Y : W) (sg : Sig) (sf : Sec) (k : (gks 𝕀 𝕘).Key)
    (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s)
    (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.cliRecv sid pid Y sg sf)) k s t := by
  rcases hr : t.st.recs (sid, pid) with _ | r
  · refine ev_ret G F lab u O A hl _ k s t t (.inr (.cliFin none)) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kCliRecv, hr, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, cliCheckK, tlsOf, hr, PMF.pure_bind, PMF.pure_map]
  rcases he : t.eph (sid, pid) with _ | p
  · refine ev_ret G F lab u O A hl _ k s t t (.inr (.cliFin none)) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kCliRecv, hr, he, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, cliCheckK, tlsOf, hr, he, Option.bind_none, PMF.pure_bind,
        PMF.pure_map]
  by_cases hg : r.role = .initiator ∧ r.key.isNone
  · obtain ⟨e, hpe, hpub⟩ := hk.2.1 _ p he
    unfold EvGood
    simp only [hsStep, kAdv, kCliRecv, hr, he, ite_eq_left hg, ltProg_bind', hsSecrets_bind',
      HProg.bind_fin', bind_ite', appKeys_bind', HProg.bind_ret_left']
    have hr' : (tlsOf G (srcS s).1 t).st.recs (sid, pid) = some r := hr
    have he' : (tlsOf G (srcS s).1 t).eph (sid, pid) = some e := by simp [tlsOf, he, hpe]
    let T1 : Tr := A.tr1 sid pid r.peer p.2 Y
    let QL : VK × SK → KRSt W Tr VK SK Sec → TOOut W VK SK Sig Sec × TRStT Sc W Tr VK SK Sec Unit :=
      fun l t₁ =>
        if A.sig.verify l.1 (A.trCert T1 l.1) sg = true ∧
            sf = A.fin (shtV F lab (G.exp Y e) T1) (A.trCV (A.trCert T1 l.1) sg) ∧
            (!false || (tlsOf G (srcS s).1 t₁).st.corrupt r.peer ||
              decide (A.trCert T1 l.1 ∈ (tlsOf G (srcS s).1 t₁).log r.peer)) = true
        then
          (.inr (.cliFin (some (A.fin (chtV F lab (G.exp Y e) T1)
              (A.trSF (A.trCV (A.trCert T1 l.1) sg) sf)))),
            setKey (tlsOf G (srcS s).1 t₁) (sid, pid)
              (catV F lab (G.exp Y e) (A.trSF (A.trCV (A.trCert T1 l.1) sg) sf),
                satV F lab (G.exp Y e) (A.trSF (A.trCV (A.trCert T1 l.1) sg) sf),
                eamV F lab (G.exp Y e) (A.trSF (A.trCV (A.trCert T1 l.1) sg) sf),
                rmV F lab (G.exp Y e) (A.trCF (A.trSF (A.trCV (A.trCert T1 l.1) sg) sf)
                  (A.fin (chtV F lab (G.exp Y e) T1) (A.trSF (A.trCV (A.trCert T1 l.1) sg) sf))))
              ())
        else (.inr (.cliFin none), tlsOf G (srcS s).1 t₁)
    have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t)
        (.inr (.cliRecv sid pid Y sg sf)) =
        (ltAtK A t r.peer).bind fun q => PMF.pure (QL q.1 q.2) := by
      show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, cliCheckK, hr', he', ite_eq_left hg, ltAt_tlsOf]
      rw [PMF.bind_map, PMF.bind_bind, PMF.map_bind]
      refine congrArg _ (funext fun q => ?_)
      simp only [Function.comp, ksFixed, fixedKDF, ksKDF, PMF.pure_bind, hh.1, hh.2, keysK, hpub]
      simp only [QL, T1]
      split_ifs with hc
      · simp only [PMF.pure_map, PMF.pure_bind]
      · simp only [PMF.pure_map, PMF.pure_bind]
    refine Good.congr rfl hQ (good_ltProg G F lab u O A k s t r.peer _
      (fun l t₁ => PMF.pure (QL l t₁)) ?_)
    intro q hq
    obtain ⟨hlt, hc0, hee, hsr, hst, hlog, hdone⟩ := ltAtK_spec A t r.peer q hq
    have hk₁ : KInv G F lab u O s q.2 := KInv.of_fields G F lab u O hk hc0 hee hsr
    refine good_hsSecrets G F lab u O A hlabs hO k s hs (p.1, Y) e hpe _ _ _ _ ?_
    intro s₂ ρ honC honS hs₂ hm hx hρ hy
    obtain ⟨e', he', hexp⟩ := hρ
    simp only [HProg.toAdv]
    simp only [QL, T1]
    split_ifs with h1 h2 h2
    · simp only [HProg.toAdv]
      refine good_appKeys G F lab u O A hlabs hO k s₂ hs₂ ρ e' (by rw [hx]; exact he') hy
        _ _ _ _ _ ?_
      intro s₃ hs₃ hm₃ hx₃
      refine Good.pure ?_ ⟨s₃, rfl, hs₃,
        KInv.of_fields G F lab u O
          (KInv.mono G F lab u O (KInv.mono G F lab u O hk₁ hx hm) hx₃ hm₃) rfl rfl rfl⟩
      show (_, tlsOf G (srcS s₃).1 _) = _
      rw [hx₃, hx, show G.exp ρ.2 e' = G.exp Y e from hexp]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · refine Good.pure ?_ ⟨s₂, rfl, hs₂, KInv.mono G F lab u O hk₁ hx hm⟩
      show (_, tlsOf G (srcS s₂).1 _) = _
      rw [hx]
  · refine ev_ret G F lab u O A hl _ k s t t (.inr (.cliFin none)) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kCliRecv, hr, he, hg, ite_false, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      obtain ⟨e, hpe, hpub⟩ := hk.2.1 _ p he
      simp only [realAdvK, cliCheckK, tlsOf, hr, he, hpe, Option.bind_some, hg, ite_false,
        PMF.pure_bind, PMF.pure_map]

/-- The server hello event. -/
theorem ev_srvRecv (hlabs : LabsOK lab) (hO : OutsOK O) (hh : HelloLaw A hl) (sid : SessionId)
    (pid : PartyId) (X : W) (k : (gks 𝕀 𝕘).Key)
    (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s)
    (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.srvRecv sid pid X)) k s t := by
  rcases hr : t.st.recs (sid, pid) with _ | r
  · refine ev_ret G F lab u O A hl _ k s t t (.inr (.srvMsg none)) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kSrvRecv, hr, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, srvRecvK, tlsOf, hr, PMF.pure_map]
  by_cases hg : r.role = .responder ∧ r.key.isNone ∧ (t.srv (sid, pid)).isNone
  · have hr' : (tlsOf G (srcS s).1 t).st.recs (sid, pid) = some r := hr
    have hg' : r.role = .responder ∧ r.key.isNone ∧ ((tlsOf G (srcS s).1 t).srv (sid, pid)).isNone := by
      refine ⟨hg.1, hg.2.1, ?_⟩
      have h3 := hg.2.2
      show (Option.map _ (t.srv (sid, pid))).isNone = true
      cases hh : t.srv (sid, pid) <;> simp_all
    unfold EvGood
    simp only [hsStep, kAdv, kSrvRecv, hr, ite_eq_left hg, ltProg_bind', askShare_bind',
      HProg.bind_sign', hsSecrets_bind', HProg.bind_fin', HProg.bind_ret_left']
    let T1 : W → Tr := fun Y => A.tr1 sid r.peer pid X Y
    let QL : VK × SK → KRSt W Tr VK SK Sec → Sc → Sig →
        TOOut W VK SK Sig Sec × TRStT Sc W Tr VK SK Sec Unit :=
      fun l t₁ y σ =>
        (.inr (.srvMsg (some (G.pub y, l.1, σ,
          A.fin (shtV F lab (G.exp X y) (T1 (G.pub y))) (A.trCV (A.trCert (T1 (G.pub y)) l.1) σ)))),
          { tlsOf G (srcS s).1 t₁ with
            srv := Function.update (tlsOf G (srcS s).1 t₁).srv (sid, pid)
              (some (A.trSF (A.trCV (A.trCert (T1 (G.pub y)) l.1) σ)
                (A.fin (shtV F lab (G.exp X y) (T1 (G.pub y)))
                  (A.trCV (A.trCert (T1 (G.pub y)) l.1) σ)), G.exp X y,
                A.fin (chtV F lab (G.exp X y) (T1 (G.pub y)))
                  (A.trSF (A.trCV (A.trCert (T1 (G.pub y)) l.1) σ)
                    (A.fin (shtV F lab (G.exp X y) (T1 (G.pub y)))
                      (A.trCV (A.trCert (T1 (G.pub y)) l.1) σ)))))
            log := Function.update (tlsOf G (srcS s).1 t₁).log pid
              (A.trCert (T1 (G.pub y)) l.1 :: (tlsOf G (srcS s).1 t₁).log pid) })
    have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t)
        (.inr (.srvRecv sid pid X)) =
        (ltAtK A t pid).bind fun q => (PMF.uniformFintype Sc).bind fun y =>
          (A.sig.sign q.1.2 (A.trCert (T1 (G.pub y)) q.1.1)).bind fun σ =>
            PMF.pure (QL q.1 q.2 y σ) := by
      show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, srvRecvK, hr', ite_eq_left hg', ltAt_tlsOf]
      rw [PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun q => ?_)
      show PMF.map _ (PMF.bind _ _) = _
      rw [PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      show PMF.map _ (PMF.bind _ _) = _
      rw [PMF.map_bind]
      refine congrArg _ (funext fun σ => ?_)
      simp only [Function.comp, ksFixed, fixedKDF, ksKDF, PMF.pure_bind, hh.1, hh.2,
        PMF.pure_map, QL, T1]
    refine Good.congr rfl hQ (good_ltProg G F lab u O A k s t pid _
      (fun l t₁ => (PMF.uniformFintype Sc).bind fun y =>
        (A.sig.sign l.2 (A.trCert (T1 (G.pub y)) l.1)).bind fun σ => PMF.pure (QL l t₁ y σ)) ?_)
    intro q hq
    obtain ⟨hlt, hc0, hee, hsr, hst, hlog, hdone⟩ := ltAtK_spec A t pid q hq
    have hk₁ : KInv G F lab u O s q.2 := KInv.of_fields G F lab u O hk hc0 hee hsr
    refine good_askShare G F lab u O A k s _ _
      (fun y => (A.sig.sign q.1.2 (A.trCert (T1 (G.pub y)) q.1.1)).bind fun σ =>
        PMF.pure (QL q.1 q.2 y σ)) ?_
    intro y
    have h1 : srcS (putS s .KEM () ((srcS s).1 ++ [y], (srcS s).2)) =
        ((srcS s).1 ++ [y], (srcS s).2) := srcSt_putS _ _ _ _
    have hkp : ∀ m, kp (putS s .KEM () ((srcS s).1 ++ [y], (srcS s).2)) m = kp s m :=
      fun m => kp_putS s .KEM m _ _
    have hms : HubMono G F lab u O s (putS s .KEM () ((srcS s).1 ++ [y], (srcS s).2)) :=
      fun n h yv hy' => by rw [hkp n]; exact hy'
    simp only [HProg.toAdv, OracleAdv.run_rand]
    refine Good.bind fun σ => ?_
    refine good_hsSecrets G F lab u O A hlabs hO k _ (hubOK_own G F lab u O s hs y)
      (q.2.cnt, X) y (by rw [h1, hc0, hk.1]; simp) _ _ _ _ ?_
    intro s₂ ρ honC honS hs₂ hm hx hρ hy
    obtain ⟨e'', he'', hexp⟩ := hρ
    simp only [HProg.toAdv]
    have hx3 : (srcS s₂).1 = (srcS s).1 ++ [y] := by rw [hx, h1]
    have he3 : ((srcS s).1 ++ [y])[ρ.1]? = some e'' := by rw [h1] at he''; exact he''
    have hexp' : G.exp ρ.2 e'' = G.exp X y := hexp
    refine Good.pure ?_ ⟨s₂, rfl, hs₂, kinv_srvSet G F lab u O s s₂ q.2 hk₁ y hx3
      (HubMono.trans G F lab u O hms hm) (sid, pid) _ ρ _ _ ⟨e'', by rw [hx3]; exact he3⟩ hy⟩
    refine Prod.ext rfl ?_
    show tlsOf G (srcS s₂).1 _ = _
    rw [hx3, tlsOf_srvSet G F lab u O s q.2 hk₁ y (sid, pid) _ ρ e'' he3 _ _ _, hexp']
    rfl

  · refine ev_ret G F lab u O A hl _ k s t t (.inr (.srvMsg none)) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kSrvRecv, hr, hg, ite_false, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      have hr' : (tlsOf G (srcS s).1 t).st.recs (sid, pid) = some r := hr
      have hg' : ¬ (r.role = .responder ∧ r.key.isNone ∧
          ((tlsOf G (srcS s).1 t).srv (sid, pid)).isNone) := by
        intro h3
        apply hg
        refine ⟨h3.1, h3.2.1, ?_⟩
        have h4 := h3.2.2
        change (Option.map _ (t.srv (sid, pid))).isNone = true at h4
        cases hh : t.srv (sid, pid) <;> simp_all
      simp only [realAdvK, srvRecvK, hr', ite_eq_right hg', PMF.pure_map]

/-- The server Finished event. -/
theorem ev_srvFin (hlabs : LabsOK lab) (hO : OutsOK O) (sid : SessionId) (pid : PartyId)
    (cfin : Sec) (k : (gks 𝕀 𝕘).Key)
    (s : isumState (comp 𝕀 𝕘)) (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s)
    (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.srvFin sid pid cfin)) k s t := by
  rcases hr : t.st.recs (sid, pid) with _ | r
  · refine ev_ret G F lab u O A hl _ k s t t (.inr .ack) ?_ hs hk ?_
    · simp only [hsStep, kAdv, kSrvFin, hr, HProg.bind]
    · show (realAdvK _ _ _ _ _).map _ = _
      simp only [realAdvK, srvFinCheck, tlsOf, hr, PMF.pure_map]
  · rcases hsv : t.srv (sid, pid) with _ | p
    · refine ev_ret G F lab u O A hl _ k s t t (.inr .ack) ?_ hs hk ?_
      · simp only [hsStep, kAdv, kSrvFin, hr, hsv, HProg.bind]
      · show (realAdvK _ _ _ _ _).map _ = _
        simp only [realAdvK, srvFinCheck, tlsOf, hr, hsv, Option.map_none, PMF.pure_map]
    · by_cases hg : r.role = .responder ∧ r.key.isNone ∧ cfin = p.2.2
      · obtain ⟨ρ, e', h₁, he', y0, hy0⟩ := hk.2.2 _ p hsv
        obtain ⟨s₂, hs₂, hm, hx, hrun⟩ := run_appKeys G F lab u O A hlabs hO k s hs ρ e' he'
          ⟨y0, by rw [← h₁]; exact hy0⟩ p.1 (A.trCF p.1 p.2.2)
          ((HProg.ret (t, TOut.ack)).bind fun q => HProg.ret (q.1, Sum.inr q.2))
          (fun kk => (HProg.ret (kSetKey t (sid, pid) kk (hHS F.a0 ρ) p.1, TOut.ack)).bind
            fun q => HProg.ret (q.1, Sum.inr q.2))
        have e1 : hsStep (Hs := Hs) A F.a0 false t (.inr (.srvFin sid pid cfin)) =
            appKeys F.a0 (hHS F.a0 ρ) p.1 (A.trCF p.1 p.2.2)
              ((HProg.ret (t, TOut.ack)).bind fun q => HProg.ret (q.1, Sum.inr q.2))
              (fun kk => (HProg.ret (kSetKey t (sid, pid) kk (hHS F.a0 ρ) p.1, TOut.ack)).bind
                fun q => HProg.ret (q.1, Sum.inr q.2)) := by
          simp only [hsStep, kAdv, kSrvFin, hr, hsv, ite_eq_left hg, appKeys_bind', h₁]
        have hP : OracleAdv.run ((gks 𝕀 𝕘).oracle k)
            ((hsStep (Hs := Hs) A F.a0 false t (.inr (.srvFin sid pid cfin))).toAdv A)
            ((), (), (none, s)) = PMF.pure
              ((kSetKey t (sid, pid) (catV F lab (G.exp ρ.2 e') p.1, satV F lab (G.exp ρ.2 e') p.1,
                eamV F lab (G.exp ρ.2 e') p.1, rmV F lab (G.exp ρ.2 e') (A.trCF p.1 p.2.2))
                (hHS F.a0 ρ) p.1, Sum.inr TOut.ack), ((), (), (none, s₂))) := by
          rw [e1, hrun]
          rfl
        have hz : dhOf G (srcS s).1 p.2.1 = G.exp ρ.2 e' := by
          rw [h₁]; simp [hHS, dhOf, List.getD_eq_getElem?_getD, he']
        have hQ : (gameKAck (ksFixed F lab A hl) (realAlg G A)).oracle () (tlsOf G (srcS s).1 t)
            (.inr (.srvFin sid pid cfin)) = PMF.pure (.inr .ack, tlsOf G (srcS s).1
              (kSetKey t (sid, pid) (catV F lab (G.exp ρ.2 e') p.1, satV F lab (G.exp ρ.2 e') p.1,
                eamV F lab (G.exp ρ.2 e') p.1, rmV F lab (G.exp ρ.2 e') (A.trCF p.1 p.2.2))
                (hHS F.a0 ρ) p.1)) := by
          show (realAdvK _ _ _ _ _).map _ = _
          simp only [realAdvK, srvFinCheck, tlsOf, hr, hsv, Option.map_some, hg, ite_true, keysK,
            ksFixed, fixedKDF, hz, PMF.pure_bind, PMF.pure_map, and_self, ite_true, ksKDF]
          rfl
        unfold EvGood
        refine Good.congr hP hQ (Good.pure ?_ ⟨s₂, rfl, hs₂,
          KInv.of_fields G F lab u O (KInv.mono G F lab u O hk hx hm) rfl rfl rfl⟩)
        show (_, tlsOf G (srcS s₂).1 _) = _
        rw [hx]
      · refine ev_ret G F lab u O A hl _ k s t t (.inr .ack) ?_ hs hk ?_
        · simp only [hsStep, kAdv, kSrvFin, hr, hsv, hg, ite_false, HProg.bind]
        · show (realAdvK _ _ _ _ _).map _ = _
          simp only [realAdvK, srvFinCheck, tlsOf, hr, hsv, Option.map_some, hg, ite_false,
            PMF.pure_map]

/-- The key-derivation event of the adversary port. -/
theorem ev_kdf (x : TInp Tr W) (k : (gks 𝕀 𝕘).Key) (s : isumState (comp 𝕀 𝕘))
    (t : KRSt W Tr VK SK Sec) (hs : HubOK G F lab u O s) (hk : KInv G F lab u O s t) :
    EvGood G F lab u O A hl (.inr (.kdf x)) k s t :=
  ev_ret G F lab u O A hl _ k s t t (.inr .ack) rfl hs hk rfl

/-- **The event specification** at every event, for labels that are present, outputs that are
outputs and a hello law. -/
theorem evSpec (hlabs : LabsOK lab) (hO : OutsOK O) (hh : HelloLaw A hl) :
    EvSpec G F lab u O A hl := by
  intro e k s t hs hk
  rcases e with h | e
  · exact ev_inl G F lab u O A hl h k s t hs hk
  · cases e with
    | idle => exact ev_idle G F lab u O A hl k s t hs hk
    | poll => exact ev_poll G F lab u O A hl k s t hs hk
    | pub pid => exact ev_pub G F lab u O A hl pid k s t hs hk
    | corrupt pid => exact ev_corrupt G F lab u O A hl pid k s t hs hk
    | hello sid pid => exact ev_hello G F lab u O A hl sid pid k s t hs hk
    | srvRecv sid pid X => exact ev_srvRecv G F lab u O A hl hlabs hO hh sid pid X k s t hs hk
    | cliRecv sid pid Y sg sf =>
      exact ev_cliRecv G F lab u O A hl hlabs hO hh sid pid Y sg sf k s t hs hk
    | srvFin sid pid cfin => exact ev_srvFin G F lab u O A hl hlabs hO sid pid cfin k s t hs hk
    | kdf x => exact ev_kdf G F lab u O A hl x k s t hs hk

/-- **Corner A of the square over the key schedule.** The real handshake over the real key
schedule realizes, at distance zero, the real handshake over the fixed key derivation of the
closed forms of the schedule, with the adversary port `kdf` answered `ack`. -/
theorem tlsRealKS_realizes_fixed (hlabs : LabsOK lab) (hO : OutsOK O) (hh : HelloLaw A hl) :
    Realizes (tlsRealKS A (sodhPar G F lab u O))
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).sys
        (gameKAck (ksFixed F lab A hl) (realAlg G A))) (fun _ _ => 0) :=
  tlsRealKS_realizes_fixed_of_events G F lab u O A hl (evSpec G F lab u O A hl hlabs hO hh)

end Events

end CatCrypt.Crypto.AKE.TLSSquareKS

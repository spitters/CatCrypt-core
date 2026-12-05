/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleKem
public import CatCryptCore.Crypto.KeySchedule.TLS
public import CatCryptCore.Crypto.KeySchedule.Source
public import CatCryptCore.Crypto.HandleContractCoupled

/-!
# The real packages of Bertie's key interface as the key-schedule game

The step `mStepP` of the real packages on the key interface `PQG` (extract, expand, the three
KEM queries of `HandleKem`, and the read of a key by name) is identified with the key-schedule
game `gks` of `tlsInst` at the labels of Bertie and the salted oracle Diffie–Hellman source,
seen through the name layer `nameLG` and the encoding `secL` of the read. The layer keeps the
current graph handle of each name, the source index of each generated KEM key and the number of
generated shares; it translates a query at handles of names into the query of the game at the
current graph handles, and the read of a name into `GET` at its current graph handle.

The anchor is Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss, *Key-schedule
security for the TLS 1.3 standard* (ePrint 2021/467): the game is that of Fig. 11 with the
packages of Figs. 12 and 22, and the bound of `hub_t45` is that of Theorem 4.5.

## Main definitions

* `nm`, `ksfOf`, `bertiePar` — the names, functions and parameters of the game for Bertie
* `NameSt`, `nameL`, `nameLG` — the name layer on `PQ`, and with the read query
* `hubN` — the real key-schedule game on `PQ`
* `hubNG`, `hubIdealG` — the real and the ideal key-schedule game with the read query
* `secL`, `hubNB`, `hubIdealB` — the encoding of the read, and the real and the ideal game on
  `PQG`
* `valOf`, `LogOK`, `HubInv`, `HubRel`, `HubRelB` — the value of a graph handle and the relation
  of a state of the real packages with a state of `hubN` and of `hubNB`
* `HGuard`, `HGuardG` — the guards of the identification on `PQ` and on `PQG`

## Main results

* `hubRel_init` — the initial states are related
* `hub_square_key`, `square_get`, `hub_square` — per-query couplings of the step of the real
  packages at uniform scalars with the oracles of `hubN` and `hubNB`
* `hub_link` — an adversary of the key interface accepts against the provider of the extraction
  with the probability of its acceptance in `hubNB`
* `hubG_t45`, `hub_t45` — the advantage between the real and the ideal game is at most the bound
  of Theorem 4.5 at the reduction `(nameLG e a0).simRed ((secL e).simRed B)`
* `isum_tab_mono`, `gks_tab_mono`, `hubN_tab_mono` — a query of the components, of the game and of
  `hubN` keeps the entries `TabGe` of the key tables
* `hub_hdl`, `doXpd_hdl`, `gks_xpd_hdl` — a handle answered by the hub, by an expand step and by
  an expand query of the game is a handle of a registration, a source or the expand handle
* `gks_get_tab` — the read of a registered output key of the game answers the key
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleHub

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par Pat patAct bertieLab rfcLab sodhSource
  sodhStep sodhReps SodhSt sortH dhRep xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open CatCrypt.GameLang (isumState isumOracle lazyStep latchProt simOracle_latch_none)
open Spec

/-! ## Steps of the hub and of the game -/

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

/-! ## The game for Bertie -/

/-- The name of the key-schedule graph of a name of Bertie. -/
def nm : TLSnames → KSName
  | .ES => .ES
  | .EEM => .EEM
  | .CET => .CET
  | .Bind => .Bind
  | .Binder => .Binder
  | .HS => .HS
  | .SHT => .SHT
  | .CHT => .CHT
  | .HSalt => .HSalt
  | .AS => .AS
  | .RM => .RM
  | .CAT => .CAT
  | .SAT => .SAT
  | .EAM => .EAM
  | .PSK => .PSK
  | .ZeroSalt => .ZeroSalt
  | .ESalt => .ESalt
  | .KEM => .KEM
  | .ZeroIKM => .ZeroIKM

/-- Different names of Bertie have different names in the graph. -/
theorem nm_injective : Function.Injective nm := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-- The functions of the key-schedule game from the specification functions `ks`, with digests
as expand arguments: the early secret of the absent PSK, and `ks.der` at the label
`"derived"`. -/
def ksfOf (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs) : KSF W Hs Hs Sec where
  xes _ := ks.es
  xhs := ks.ext
  xas := ks.ext0
  xpd s l h := if l = "derived" then ks.der s else ks.ds s l h
  mac := ks.hmac
  th := id
  a0 := a0
  zero := zero

variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec]

/-- **The parameters of the key-schedule game for Bertie**: the labels of Bertie, the functions
`ksfOf ks`, no check on an expand step, and the salted oracle Diffie–Hellman source over `G`
with the extract `ks.ext`. -/
noncomputable def bertiePar (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) : Par (ℕ × W) Unit W W Hs Hs Sec where
  u := u
  lab := bertieLab
  F := ksfOf ks zero a0
  chk _ _ _ := true
  src := sodhSource G ks.ext u
  O := O

/-- **The instance of the key-schedule game for Bertie.** -/
noncomputable abbrev bI (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec :=
  tlsInst (bertiePar G ks zero a0 u O)

/-- The states of the components of the hub of the real game for Bertie. -/
abbrev HSt (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : Type :=
  isumState (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O)))

/-- Queries of the hub at the types of Bertie. -/
abbrev HQb (W Hs Sec : Type) : Type := HQ KSName String (ℕ × W) Unit W Hs Hs Sec

/-- Answers of the hub at the types of Bertie. -/
abbrev HAb (W Hs Sec : Type) : Type := HA KSName (ℕ × W) W Hs Hs Sec

/-- The state of the name layer: the current graph handle of each name, the source indices of
the generated KEM keys, and the number of shares the source has generated. -/
structure NameSt (W Hs : Type) where
  /-- The current handle of each name. -/
  cur : KSName → Option (GH KSName (ℕ × W) Hs)
  /-- The source index of each generated KEM key. -/
  ix : List ℕ
  /-- The number of generated shares. -/
  cnt : ℕ

/-- The answer of a derivation step of the hub as an answer of the key interface: the handle
of the name on success, with the answered graph handle recorded. -/
def putCur (st : NameSt W Hs) (n : TLSnames) (a : HAb W Hs Sec) :
    NameSt W Hs × Except Int Handle_T :=
  match a.2 with
  | .hdl g => ({ st with cur := Function.update st.cur (nm n) (some g) }, .ok (hdl n))
  | _ => (st, .error INCORRECT_STATE)

variable [BertieDeps]

/-- The expand argument of the hub for the context bytes of an expand query: the decoded
transcript hash at a name with a label of its own, the default argument at a `"derived"`
name. -/
noncomputable def xpdArg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (n : TLSnames)
    (args : Bytes_T) : Option Hs :=
  match xpdLabel n with
  | some _ => hsDec e args
  | Option.none => some a0

/-- **The name layer**: the translation of the queries of `PQ` into queries of the
key-schedule game. An extract or expand at handles of names is the step of the game at the
current graph handles; key generation and encapsulation are share generations of the source;
encapsulation and decapsulation set the current KEM handle to the source handle of the own
index and the peer share. -/
noncomputable def nameL (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) :
    OProt (NameSt W Hs) PQ PA (HQb W Hs Sec) (HAb W Hs Sec) where
  init :=
    { cur := fun n =>
        match n with
        | .PSK | .ZeroSalt | .ZeroIKM => some (.const n)
        | _ => Option.none
      ix := []
      cnt := 0 }
  step st q :=
    match q with
    | .inl (.xtr n h₁ h₂) =>
      match st.cur (nm h₂.1), st.cur (nm h₁.1) with
      | some g₂, some g₁ => .query ⟨.key (nm n), .xtr g₂ g₁⟩ fun a =>
          .ret ((putCur st n a).1, .inl (putCur st n a).2)
      | _, _ => .ret (st, .inl (.error INCORRECT_STATE))
    | .inl (.xpd n p args) =>
      match st.cur (nm p.1), xpdArg e a0 n args with
      | some g, some d => .query ⟨.key (nm n), .xpd g d⟩ fun a =>
          .ret ((putCur st n a).1, .inl (putCur st n a).2)
      | _, _ => .ret (st, .inl (.error INCORRECT_STATE))
    | .inr .gen => .query ⟨.src .KEM, .srcOwn ()⟩ fun a =>
        match a.2 with
        | .srcA X => .ret ({ st with ix := st.ix ++ [st.cnt], cnt := st.cnt + 1 },
            .inr (.gen (.ok (st.ix.length, e.w X))))
        | _ => .ret (st, .inr (.gen (.error INCORRECT_STATE)))
    | .inr (.encap pk) =>
      match wDec e pk with
      | some X => .query ⟨.src .KEM, .srcOwn ()⟩ fun a =>
          match a.2 with
          | .srcA Y => .ret ({ st with
                cur := Function.update st.cur .KEM (some (.src .KEM (st.cnt, X)))
                cnt := st.cnt + 1 }, .inr (.enc (.ok (hdl .KEM, e.w Y))))
          | _ => .ret (st, .inr (.enc (.error INCORRECT_STATE)))
      | Option.none => .ret (st, .inr (.enc (.error INCORRECT_STATE)))
    | .inr (.decap i ct) =>
      match st.ix[i]?, wDec e ct with
      | some j, some Y => .ret ({ st with
            cur := Function.update st.cur .KEM (some (.src .KEM (j, Y))) },
          .inr (.dec (.ok (hdl .KEM))))
      | _, _ => .ret (st, .inr (.dec (.error INCORRECT_STATE)))

/-- **The real key-schedule game on `PQ`**: the real game of `tlsInst` at the parameters of
Bertie, under the name layer. -/
noncomputable def hubN (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQ PA :=
  (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).over (nameL e a0)

/-- Answers of the read query: the key and its honesty, or `none` at a name without a key. -/
abbrev GA (Sec : Type) : Type := Option (Sec × Bool)

/-- Answers of the key interface with the read of a key and its honesty by name. -/
abbrev PAG (Sec : Type) : Type := PA ⊕ GA Sec

/-- **The name layer with the read query**: the name layer `nameL` on the queries of `PQ`; the
read of the name `n` is `GET` at the current graph handle of `n` (BDEFKK Fig. 11). -/
noncomputable def nameLG (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) :
    OProt (NameSt W Hs) PQG (PAG Sec) (HQb W Hs Sec) (HAb W Hs Sec) where
  init := (nameL e a0).init
  step st q :=
    match q with
    | .inl q => ((nameL e a0).step st q).bind fun x => .ret (x.1, .inl x.2)
    | .inr n =>
      match st.cur (nm n) with
      | some g => .query ⟨.key (nm n), .get g⟩ fun a =>
          .ret (st, .inr (match a.2 with
            | .key k hon => some (k, hon)
            | _ => Option.none))
      | Option.none => .ret (st, .inr Option.none)

/-- The real key-schedule game on the key interface with the read query. -/
noncomputable def hubNG (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQG (PAG Sec) :=
  (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).over (nameLG e a0)

/-- The ideal key-schedule game on the key interface with the read query. -/
noncomputable def hubIdealG (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQG (PAG Sec) :=
  (gksIdeal (bI G ks zero a0 u O)).over (nameLG e a0)

/-- **The encoding of the read**: every query is forwarded, and the answer of a read is the
encoding `e.sec` of the key read, without its honesty. -/
def secL (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    OProt Unit PQG PAB PQG (PAG Sec) where
  init := ()
  step _ q := .query q fun a => .ret ((), Sum.map id (Option.map fun p => e.sec p.1) a)

/-- **The real key-schedule game on `PQG`**: the real game of `tlsInst` at the parameters of
Bertie, under the name layer with the read query and the encoding of the read. -/
noncomputable def hubNB (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQG PAB :=
  (hubNG G ks e zero a0 u O).over (secL e)

/-- **The ideal key-schedule game on `PQG`**: the ideal game of `tlsInst` at the parameters of
Bertie, under the name layer with the read query and the encoding of the read. -/
noncomputable def hubIdealB (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQG PAB :=
  (hubIdealG G ks e zero a0 u O).over (secL e)

/-! ## The relation -/

/-- The value of an extracted handle of the name `n` from the value `r` of its first parent:
the early secret, the handshake secret at the value of a source handle, the master secret. -/
def xtrV (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (xs : List Sc) :
    KSName → Option Sec → GH KSName (ℕ × W) Hs → Option Sec
  | .ES, _, _ => some ks.es
  | .HS, r, .src _ s => r.bind fun salt => xs[s.1]?.map fun a => ks.ext salt (G.exp s.2 a)
  | .AS, r, _ => r.map ks.ext0
  | _, _, _ => Option.none

/-- **The value of a graph handle** at the exponents `xs` of the source: the zero key at a
constant handle, the extract and expand functions along the handle. -/
def valOf (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (xs : List Sc) :
    GH KSName (ℕ × W) Hs → Option Sec
  | .const _ => some zero
  | .base _ _ => Option.none
  | .src _ _ => Option.none
  | .xtr n h₁ h₂ => xtrV G ks xs n (valOf G ks zero xs h₁) h₂
  | .xpd n h a => (valOf G ks zero xs h).bind fun s =>
      (bertieLab n).map fun l => if l = "derived" then ks.der s else ks.ds s l a

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The value of a handle is kept when the source generates an exponent. -/
theorem valOf_append (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (xs : List Sc)
    (x : Sc) (g : GH KSName (ℕ × W) Hs) (v : Sec) (h : valOf G ks zero xs g = some v) :
    valOf G ks zero (xs ++ [x]) g = some v := by
  induction g generalizing v with
  | const n => simpa [valOf] using h
  | base n i => simp [valOf] at h
  | src n s => simp [valOf] at h
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [valOf] at h ⊢
    cases hv : valOf G ks zero xs h₁ with
    | none =>
      rw [hv] at h
      cases n <;> cases h₂ <;> simp_all [xtrV]
    | some w =>
      rw [hv] at h
      rw [ih₁ w hv]
      cases n <;> cases h₂ <;> first | (simp_all [xtrV]; done) | (simp_all [xtrV]; grind)
  | xpd n h' a ih =>
    simp only [valOf] at h ⊢
    cases hv : valOf G ks zero xs h' with
    | none => simp [hv] at h
    | some w =>
      rw [hv] at h
      rw [ih w hv]
      exact h

/-- **The log of the source is sound**: each logged handle has its logged value at the exponent
of its index. -/
def LogOK (G : DHGroup Sc W) (xs : List Sc) (log : List ((ℕ × W) × W)) : Prop :=
  ∀ x ∈ log, ∃ b, xs[x.1.1]? = some b ∧ G.exp x.1.2 b = x.2

/-- The state of the source in a state of the components of the hub. -/
noncomputable def sx {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec} {zero : Sec} {a0 : Hs}
    {u : PMF Sec} {O : KSName → Bool} (s : HSt G ks zero a0 u O) : SodhSt Sc W Sec :=
  srcSt s .KEM

/-- **The invariant** of a state of the real packages, a state of the name layer and a state of
the components of the hub. A name with a secret has a current handle of that name whose key
package holds the secret; a name without secret and without public constant has no current
handle; a public constant has its constant handle. The KEM value is the value of the current
source handle at the exponent of its index. The scalars are the exponents at the indices of the
generated KEM keys, and the layer counts the shares of the source. The name `KEM` has no secret,
the key package of the PSK holds the zero key, every key of a key package is the value of its
handle, and the log of the source is sound. -/
structure HubInv {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec} {zero : Sec} {a0 : Hs}
    {u : PMF Sec} {O : KSName → Bool} (st : PSt Sc W Sec) (nst : NameSt W Hs)
    (s : HSt G ks zero a0 u O) : Prop where
  /-- A secret is the key at the current handle of its name. -/
  sec : ∀ n v, st.1.σ n = some v → ∃ g hon, nst.cur (nm n) = some g ∧ g.name = nm n ∧
    (kp s (nm n)).tab g = some (v, hon)
  /-- A name without secret and without public constant has no current handle. -/
  emp : ∀ n, st.1.σ n = Option.none → bPub n = Option.none → n ≠ .KEM →
    nst.cur (nm n) = Option.none
  /-- A public constant has its constant handle. -/
  pub : ∀ n, bPub n ≠ Option.none → nst.cur (nm n) = some (.const (nm n))
  /-- The KEM value is the value of the current source handle. -/
  kem : match st.1.z with
    | some Z => ∃ j X a, nst.cur .KEM = some (.src .KEM (j, X)) ∧ (sx s).1[j]? = some a ∧
        G.exp X a = Z
    | Option.none => nst.cur .KEM = Option.none
  /-- The scalars are the exponents at the indices of the generated KEM keys. -/
  keys : st.2.map some = nst.ix.map fun j => (sx s).1[j]?
  /-- The layer counts the shares of the source. -/
  cnt : nst.cnt = (sx s).1.length
  /-- The name `KEM` has no secret. -/
  nokem : st.1.σ .KEM = Option.none
  /-- The key package of the PSK holds the zero key at the constant handle. -/
  psk : (kp s .PSK).tab (.const .PSK) = some (zero, false)
  /-- A key of a key package is the value of its handle. -/
  tabv : ∀ n g w, (kp s n).tab g = some w → valOf G ks zero (sx s).1 g = some w.1
  /-- The log of the source is sound. -/
  logv : LogOK G (sx s).1 (sx s).2.1

/-- **The relation** of a state of the real packages and a state of `hubN`: the game has not
ended, and `HubInv` holds of the state of the name layer and the states of the components. -/
def HubRel {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {zero : Sec} {a0 : Hs} {u : PMF Sec}
    {O : KSName → Bool} (st : PSt Sc W Sec) (t : (hubN G ks e zero a0 u O).State) : Prop :=
  t.2.2.2.1 = Option.none ∧
    HubInv (G := G) (ks := ks) (zero := zero) (a0 := a0) (u := u) (O := O) st t.1 t.2.2.2.2

/-- **The relation** of a state of the real packages and a state of `hubNB`: `HubRel` at the
state of `hubN` it contains. -/
def HubRelB {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {zero : Sec} {a0 : Hs} {u : PMF Sec}
    {O : KSName → Bool} (st : PSt Sc W Sec) (t : (hubNB G ks e zero a0 u O).State) : Prop :=
  HubRel (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O) st t.2

/-- **The guard of the identification on `PQ`**: `KGuard` and `KemGuard`, and an expand query is
at the parent of its name in the graph. -/
def HGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) : PQ → Prop
  | .inl (.xpd n p args) => KGuard e dE (.xpd n p args) ∧ xpdPrnt (nm n) = some (nm p.1)
  | .inl q => KGuard e dE q
  | .inr q => KemGuard e q

/-- **The guard of the identification on `PQG`**: `HGuard`, and a read is at a name of
`GetGuard` whose key is an output key of the game. -/
def HGuardG (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (O : KSName → Bool) :
    PQG → Prop
  | .inl q => HGuard e dE q
  | .inr n => GetGuard n ∧ O (nm n) = true

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] in
/-- A query of `HGuardG` satisfies `PGuard` at the names of output keys. -/
theorem pGuard_of_hGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (O : KSName → Bool) (q : PQG) (hq : HGuardG e dE O q) :
    PGuard e dE (fun n => O (nm n) = true) q := by
  rcases q with ((_ | _) | _) | _
  · exact hq
  · exact hq.1
  · exact hq
  · exact hq

omit [BertieDeps] in
/-- **The initial states are related.** -/
theorem hubRel_init (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) :
    HubRel (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O)
      (⟨fun _ => Option.none, Option.none⟩, []) (hubN G ks e zero a0 u O).init := by
  refine ⟨rfl, ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
  · intro n v h
    cases h
  · intro n _ hb hk
    cases n <;> first | rfl | simp [bPub] at hb
  · intro n hb
    cases n <;> first | rfl | exact absurd rfl hb
  · change (kpInit ((bI G ks zero a0 u O).zeroOf .PSK)).tab (.const .PSK) = _
    simp [kpInit, KDInst.zeroOf, tlsInst, tlsGraph, bertiePar, ksfOf]
  · intro n g w hw
    change (kpInit ((bI G ks zero a0 u O).zeroOf n)).tab g = some w at hw
    simp only [kpInit, KDInst.zeroOf] at hw
    split_ifs at hw with hz
    · simp only [Option.bind_some] at hw
      split_ifs at hw with hg
      subst hg
      obtain rfl := Option.some.inj hw
      rfl
    · simp at hw
  · intro x hx
    cases hx

/-- **The step of the real packages on `PQ`**: `ksStep`, and the KEM step at a scalar drawn
from `ν`. -/
noncomputable def mStepK (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) (st : PSt Sc W Sec) :
    PQ → PMF (PA × PSt Sc W Sec)
  | .inl q => PMF.pure (.inl (ksStep ks e st.1 q).1, ((ksStep ks e st.1 q).2, st.2))
  | .inr q => ν.map fun a => (.inr (mKemStep G e st a q).1, (mKemStep G e st a q).2)

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- A query of `PQ` to the step of the real packages on `PQG` is the step on `PQ` with its
answer in the left summand. -/
theorem mStepP_inl (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) (st : PSt Sc W Sec) (q : PQ) :
    mStepP G ks e ν st (.inl q) = (mStepK G ks e ν st q).map fun x => (.inl x.1, x.2) := by
  rcases q with q | q
  · simp only [mStepOn, mStepK, PMF.pure_map]
  · simp only [mStepOn, mStepK, PMF.map_comp, Function.comp_def]

/-! ## The invariant after a registration -/

section Squares

variable {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {zero : Sec} {a0 : Hs} {u : PMF Sec}
  {O : KSName → Bool}

omit [BertieDeps] in
/-- **The invariant after a derivation into the name `n`**: the secret `v` at `n`, the current
handle `h` of `n` with the value `v`, a state of the components that differs in the key package
of `n` at `h` only, with the exponents kept and a sound log. -/
theorem hubInv_put {st : PSt Sc W Sec} {nst : NameSt W Hs} {s s' : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) (n : TLSnames) (v : Sec) (h : GH KSName (ℕ × W) Hs)
    (hn : n ≠ .KEM) (hp : bPub n = Option.none) (hname : h.name = nm n)
    (hval : valOf G ks zero (sx s).1 h = some v)
    (hsx : (sx s').1 = (sx s).1) (hlog : LogOK G (sx s').1 (sx s').2.1)
    (hoth : ∀ m, m ≠ nm n → kp s' m = kp s m)
    (hh : ∃ w, (kp s' (nm n)).tab h = some w ∧ ((kp s (nm n)).tab h = some w ∨ w.1 = v))
    (hg : ∀ g w, (kp s' (nm n)).tab g = some w → g = h ∨ (kp s (nm n)).tab g = some w) :
    HubInv (({ st.1 with σ := Function.update st.1.σ n (some v) }, st.2) : PSt Sc W Sec)
      { nst with cur := Function.update nst.cur (nm n) (some h) } s' := by
  have hne : ∀ m, m ≠ n → nm m ≠ nm n := fun m hm hc => hm (nm_injective hc)
  obtain ⟨w, hw, hw'⟩ := hh
  have hwv : w.1 = v := by
    rcases hw' with hw' | hw'
    · have h1 := hR.tabv _ _ _ hw'
      rw [hval] at h1
      exact (Option.some.inj h1).symm
    · exact hw'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlog⟩
  · intro m v' hm
    by_cases hmn : m = n
    · subst hmn
      simp only [Function.update_self, Option.some.injEq] at hm
      subst hm
      exact ⟨h, w.2, by simp, hname, by rw [hw, ← hwv]⟩
    · simp only [Function.update_of_ne hmn] at hm
      obtain ⟨g, hon, h1, h2, h3⟩ := hR.sec m v' hm
      refine ⟨g, hon, ?_, h2, ?_⟩
      · simp only [Function.update_of_ne (hne m hmn), h1]
      · rw [hoth _ (hne m hmn)]
        exact h3
  · intro m hm hb hk
    by_cases hmn : m = n
    · subst hmn
      simp at hm
    · simp only [Function.update_of_ne hmn] at hm
      simp only [Function.update_of_ne (hne m hmn)]
      exact hR.emp m hm hb hk
  · intro m hb
    have hmn : m ≠ n := by
      rintro rfl
      exact hb hp
    simp only [Function.update_of_ne (hne m hmn)]
    exact hR.pub m hb
  · have hk := hR.kem
    have hK : KSName.KEM ≠ nm n := fun hc => hn (nm_injective (a₁ := n) (a₂ := .KEM) hc.symm)
    simp only [Function.update_of_ne hK, hsx]
    exact hk
  · rw [hsx]
    exact hR.keys
  · rw [hsx]
    exact hR.cnt
  · simp only [Function.update_of_ne (Ne.symm hn)]
    exact hR.nokem
  · have hP : KSName.PSK ≠ nm n := by
      intro hc
      have h1 := nm_injective (a₁ := .PSK) (a₂ := n) hc
      subst h1
      simp [bPub] at hp
    rw [hoth _ hP]
    exact hR.psk
  · intro m g w' hw''
    rw [hsx]
    by_cases hm : m = nm n
    · subst hm
      rcases hg g w' hw'' with rfl | h3
      · rw [hw] at hw''
        obtain rfl := Option.some.inj hw''
        rw [hval, hwv]
      · exact hR.tabv _ _ _ h3
    · rw [hoth m hm] at hw''
      exact hR.tabv _ _ _ hw''

omit [BertieDeps] in
/-- **The invariant after a registration** of the value `v` at the handle `h` of the name `n`
in a state `s₁` of the components with the key packages and the exponents of `s`. -/
theorem hubInv_set {st : PSt Sc W Sec} {nst : NameSt W Hs} {s s₁ : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) (n : TLSnames) (v : Sec) (h : GH KSName (ℕ × W) Hs) (hon : Bool)
    (hn : n ≠ .KEM) (hp : bPub n = Option.none) (hname : h.name = nm n)
    (hval : valOf G ks zero (sx s).1 h = some v) (hkp : ∀ m, kp s₁ m = kp s m)
    (hsx : (sx s₁).1 = (sx s).1) (hlog : LogOK G (sx s₁).1 (sx s₁).2.1) :
    HubInv (({ st.1 with σ := Function.update st.1.σ n (some v) }, st.2) : PSt Sc W Sec)
      { nst with cur := Function.update nst.cur (nm n) (some h) }
      (putK s₁ (nm n) (setZ (kp s₁ (nm n)) h hon v)) := by
  refine hubInv_put hR n v h hn hp hname hval (by simpa [sx] using hsx)
    (by simpa [sx] using hlog) (fun m hm => by simp [hm, hkp]) ?_ ?_
  · simpa [hkp] using setZ_tab_self (kp s (nm n)) h hon v
  · simpa [hkp] using setZ_tab_of (kp s (nm n)) h hon v

omit [BertieDeps] in
/-- The oracle of `hubN` is the run of the step of the namelayer against the game. -/
theorem hubN_oracle (nst : NameSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) (q : PQ) :
    (hubN G ks e zero a0 u O).oracle () (nst, gs) q =
      (OracleAdv.run ((gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
        (((nameL e a0).step nst q).bind fun p => .ret (p.2, p.1)) gs).map fun x =>
          (x.1.1, (x.1.2, x.2)) :=
  rfl

/-- The state of the name layer with the current handle `h` of the name `n`. -/
def setCur (nst : NameSt W Hs) (n : KSName) (h : GH KSName (ℕ × W) Hs) : NameSt W Hs :=
  { nst with cur := Function.update nst.cur n (some h) }

omit [BertieDeps] in
/-- **A derivation query of `hubN`** whose step of the game answers a handle: the answer is the
handle of the name, and the layer records the graph handle. -/
theorem hubN_put (nst : NameSt W Hs) (s s' : HSt G ks zero a0 u O) (q : PQ) (n : TLSnames)
    (Q : HQb W Hs Sec) (h : GH KSName (ℕ × W) Hs)
    (hstep : (nameL e a0).step nst q =
      .query Q fun a => .ret ((putCur nst n a).1, .inl (putCur nst n a).2))
    (hQ : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ()
      ((), (), none, s) Q = PMF.pure (⟨.key (nm n), .hdl h⟩, ((), (), none, s'))) :
    (hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) q =
      PMF.pure (.inl (.ok (hdl n)), (setCur nst (nm n) h, (), (), none, s')) := by
  refine (hubN_oracle nst _ q).trans ?_
  rw [hstep]
  erw [OracleAdv.run_query, hQ, PMF.pure_bind]
  exact PMF.pure_map _ _

omit [BertieDeps] in
/-- **A query of `hubN`** that the name layer answers without a query of the game. -/
theorem hubN_ret (nst nst' : NameSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) (q : PQ) (a : PA)
    (hstep : (nameL e a0).step nst q = .ret (nst', a)) :
    (hubN G ks e zero a0 u O).oracle () (nst, gs) q = PMF.pure (a, (nst', gs)) := by
  refine (hubN_oracle nst _ q).trans ?_
  rw [hstep]
  exact PMF.pure_map _ _

omit [BertieDeps] in
/-- **The square of a query answered by the name layer alone**, at a deterministic step of the
real packages with the same answer and the invariant at the new states. -/
theorem square_ret {st' : PSt Sc W Sec} {nst nst' : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (μ : PMF (PA × PSt Sc W Sec)) (q : PQ) (a : PA) (hm : μ = PMF.pure (a, st'))
    (hstep : (nameL e a0).step nst q = .ret (nst', a)) (hI : HubInv st' nst' s) :
    Couples μ ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) q)
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  subst hm
  have h := hubN_ret (G := G) (ks := ks) (zero := zero) (u := u) (O := O) nst nst'
    ((), (), none, s) q a hstep
  rw [h]
  exact Couples_pure ⟨rfl, rfl, hI⟩

omit [BertieDeps] in
/-- A registration in the key package of a name other than the PSK answers the handle. -/
theorem keyStep_set_real (n : KSName) (hn : n ≠ .PSK)
    (σ : KPSt KSName String (ℕ × W) W Hs Hs Sec) (h : GH KSName (ℕ × W) Hs) (hon : Bool)
    (k : Sec) :
    keyStep (SQ := Unit) (SA := W) (bI G ks zero a0 u O).u ((bI G ks zero a0 u O).f n)
        ((bI G ks zero a0 u O).G.dom n) ((cfgReal (bI G ks zero a0 u O)).I n)
        ((cfgReal (bI G ks zero a0 u O)).E n) ((cfgReal (bI G ks zero a0 u O)).P n) σ
        (.set h hon k) =
      PMF.pure ((.hdl h : CA KSName (ℕ × W) W Hs Hs Sec), setZ σ h hon k) := by
  cases n <;> first | exact absurd rfl hn | exact keyStep_set _ _ _ _ _ _ _ _

/-! ## The extract squares -/

omit [BertieDeps] in
/-- The extract step of the early secret at the constant handles. -/
theorem doXtr_es : doXtr (bI G ks zero a0 u O) .ES (.const .ZeroSalt) (.const .PSK) =
    evalK (.const .PSK) .xtr fun v hon =>
      setK (.xtr .ES (.const .ZeroSalt) (.const .PSK)) hon v := by
  simp [doXtr, tlsInst, tlsGraph, tlsKind, GH.name]

omit [BertieDeps] in
/-- **The square of the early secret.** -/
theorem square_es {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (ν : PMF Sc) (hR : HubInv st nst s) :
    Couples (mStepK G ks e ν st (.inl (.xtr .ES (hdl .PSK) (hdl .ZeroSalt))))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s)
        (.inl (.xtr .ES (hdl .PSK) (hdl .ZeroSalt))))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  have hc1 : nst.cur .ZeroSalt = some (.const .ZeroSalt) := hR.pub .ZeroSalt (by simp [bPub])
  have hc2 : nst.cur .PSK = some (.const .PSK) := hR.pub .PSK (by simp [bPub])
  have hdom : (bI G ks zero a0 u O).G.dom (W := W) (Hs := Hs) .PSK .xtr = true := by
    unfold KDGraph.dom
    exact decide_eq_true ⟨.ES, rfl, rfl⟩
  have hev := keyStep_eval (SQ := Unit) (SA := W) (bI G ks zero a0 u O).u
    ((bI G ks zero a0 u O).f .PSK) ((bI G ks zero a0 u O).G.dom .PSK)
    ((cfgReal (bI G ks zero a0 u O)).I .PSK) ((cfgReal (bI G ks zero a0 u O)).P .PSK)
    (kp s .PSK) (.const .PSK) .xtr (zero, false) hR.psk hdom
  have hrun : OracleAdv.run ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
      (doXtr (bI G ks zero a0 u O) .ES (.const .ZeroSalt) (.const .PSK)) (none, s) =
      PMF.pure (((), ⟨.key .ES, .hdl (.xtr .ES (.const .ZeroSalt) (.const .PSK))⟩),
        (none, putK (putK s .PSK (kp s .PSK)) .ES
          (setZ (kp (putK s .PSK (kp s .PSK)) .ES)
            (.xtr .ES (.const .ZeroSalt) (.const .PSK)) false ks.es))) := by
    rw [doXtr_es]
    erw [run_evalK () s (.const .PSK) .PSK rfl .xtr _ _ _ _ hev]
    exact run_setK () _ _ _ KSName.ES rfl _ _ _ (keyStep_set_real .ES (by simp) _ _ _ _)
  have hstep : (nameL e a0).step nst (.inl (.xtr .ES (hdl .PSK) (hdl .ZeroSalt))) =
      .query ⟨.key (nm .ES), .xtr (.const .ZeroSalt) (.const .PSK)⟩ fun a =>
        .ret ((putCur nst .ES a).1, .inl (putCur nst .ES a).2) := by
    simp only [nameL, hdl, nm, hc1, hc2]
  rw [hubN_put nst s _ _ .ES _ _ hstep (gks_xtr_pure () _ _ _ _ _ _ hrun)]
  refine Couples_pure ⟨rfl, rfl, ?_⟩
  exact hubInv_set hR .ES ks.es _ false (by simp) rfl rfl rfl (by simp) (by simp [sx])
    (by simpa [sx] using hR.logv)

omit [BertieDeps] in
/-- The extract step of the master secret under a handshakesalt. -/
theorem doXtr_as (g₂ : GH KSName (ℕ × W) Hs) (hn : g₂.name = .HSalt) :
    doXtr (bI G ks zero a0 u O) .AS g₂ (.const .ZeroIKM) =
      evalK g₂ .xtr fun v hon => setK (.xtr .AS g₂ (.const .ZeroIKM)) hon v := by
  simp [doXtr, tlsInst, tlsGraph, tlsKind, hn]

omit [BertieDeps] in
/-- **The square of the master secret.** -/
theorem square_as {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (ν : PMF Sc) (hR : HubInv st nst s) :
    Couples (mStepK G ks e ν st (.inl (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt))))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s)
        (.inl (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt))))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  have hc1 : nst.cur .ZeroIKM = some (.const .ZeroIKM) := hR.pub .ZeroIKM (by simp [bPub])
  have hm : mStepK G ks e ν st (.inl (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt))) =
      PMF.pure (.inl (putAt st.1 .AS ((st.1.σ .HSalt).map ks.ext0)).1,
        ((putAt st.1 .AS ((st.1.σ .HSalt).map ks.ext0)).2, st.2)) := rfl
  cases hσ : st.1.σ .HSalt with
  | none =>
    have hc2 : nst.cur .HSalt = Option.none := hR.emp .HSalt hσ rfl (by simp)
    have hstep : (nameL e a0).step nst (.inl (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt))) =
        .ret (nst, .inl (.error INCORRECT_STATE)) := by
      simp only [nameL, hdl, nm, hc1, hc2]
    refine square_ret (st' := st) _ _ _ ?_ hstep hR
    rw [hm, hσ]
    rfl
  | some sv =>
    rw [hm, hσ]
    obtain ⟨g₂, hon, hc2', hname, htab⟩ := hR.sec .HSalt sv hσ
    have hc2 : nst.cur .HSalt = some g₂ := hc2'
    have hdom : (bI G ks zero a0 u O).G.dom (W := W) (Hs := Hs) .HSalt .xtr = true := by
      unfold KDGraph.dom
      exact decide_eq_true ⟨.AS, rfl, rfl⟩
    obtain ⟨s₁, hkp, hsrc, hrun⟩ := run_eval_set (I := bI G ks zero a0 u O)
      (g := cfgReal (bI G ks zero a0 u O)) () s g₂ (.xtr .AS g₂ (.const .ZeroIKM)) .HSalt .AS
      hname rfl .xtr (sv, hon) (ks.ext0 sv) rfl rfl htab hdom
      (fun σ hon v => keyStep_set_real .AS (by simp) σ _ hon v)
    rw [← doXtr_as (G := G) (ks := ks) (zero := zero) (a0 := a0) (u := u) (O := O) g₂ hname]
      at hrun
    have hstep : (nameL e a0).step nst (.inl (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt))) =
        .query ⟨.key (nm .AS), .xtr g₂ (.const .ZeroIKM)⟩ fun a =>
          .ret ((putCur nst .AS a).1, .inl (putCur nst .AS a).2) := by
      simp only [nameL, hdl, nm, hc1, hc2]
    rw [hubN_put nst s _ _ .AS _ _ hstep (gks_xtr_pure () _ _ _ _ _ _ hrun)]
    refine Couples_pure ⟨rfl, rfl, ?_⟩
    exact hubInv_set hR .AS (ks.ext0 sv) _ hon (by simp) rfl rfl
      (by simp [valOf, xtrV, hR.tabv _ _ _ htab]) hkp (by simp [sx, hsrc])
      (by simpa [sx, hsrc] using hR.logv)

/-! ## The expand square -/

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] in
/-- The derivation function of every name at an expand input is the expand function. -/
theorem tlsF_xpd (F : KSF W Hs Hs Sec) (n : KSName) (k : Sec) (l : String) (d : Hs) :
    tlsF F n k (.xpd l d) = F.xpd k l d := by
  cases n <;> rfl

omit [DecidableEq Hs] [BertieDeps] in
/-- The expand step of an expanded name with a label at a handle of its parent. -/
theorem doXpd_real (n p : KSName) (L : String) (hk : tlsKind n = .xpd p)
    (hL : bertieLab n = some L) (g : GH KSName (ℕ × W) Hs) (hg : g.name = p) (d : Hs) :
    doXpd (bI G ks zero a0 u O) n g d =
      hasK g (digK d fun d' => evalK g (.xpd L d') fun v hon => setK (.xpd n g d) hon v) := by
  simp [doXpd, tlsInst, tlsGraph, bertiePar, hk, hL, hg]

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] in
/-- **The facts of a guarded expand query**: the expand argument of the hub, the label of the
name in the graph, the value of the model, the kind of the name, and that the name is neither a
public constant nor `KEM`. -/
theorem xpd_facts (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (dE : Bytes_T) (a0 : Hs) (n a : TLSnames) (args : Bytes_T) (sv : Sec)
    (hq : (∃ l h, xpdLabel n = some l ∧ args = e.hs h) ∨
      ((n = .ESalt ∨ n = .HSalt) ∧ args = dE))
    (hp : xpdPrnt (nm n) = some (nm a)) :
    ∃ d L, xpdArg e a0 n args = some d ∧ bertieLab (nm n) = some L ∧
      xpdVal ks e n sv args = some (if L = "derived" then ks.der sv else ks.ds sv L d) ∧
      tlsKind (nm n) = .xpd (nm a) ∧ bPub n = Option.none ∧ n ≠ .KEM ∧ nm n ≠ .PSK := by
  rcases hq with ⟨l, h, hl, rfl⟩ | ⟨hn, rfl⟩
  · obtain ⟨h', hh1, -⟩ := hsDec_hs (e := e) h
    cases n <;> simp only [xpdLabel, reduceCtorEq, Option.some.injEq] at hl <;> subst hl <;>
      exact ⟨h', _, by simp [xpdArg, xpdLabel, hh1], rfl, by simp [xpdVal, xpdLabel, hh1],
        by cases a <;> first | rfl | simp [nm, xpdPrnt] at hp, rfl, by simp, by simp [nm]⟩
  · rcases hn with rfl | rfl <;>
      exact ⟨a0, "derived", by simp [xpdArg, xpdLabel], rfl, by simp [xpdVal, xpdLabel],
        by cases a <;> first | rfl | simp [nm, xpdPrnt] at hp, rfl, by simp, by simp [nm]⟩

omit [BertieDeps] in
/-- **The square of an expand query.** -/
theorem square_xpd {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (ν : PMF Sc) (hR : HubInv st nst s) (dE : Bytes_T) (n : TLSnames) (p : Handle_T)
    (args : Bytes_T) (hq : HGuard e dE (.inl (.xpd n p args))) :
    Couples (mStepK G ks e ν st (.inl (.xpd n p args)))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) (.inl (.xpd n p args)))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  obtain ⟨⟨a, rfl, hpa, haK, hq'⟩, hprnt⟩ := hq
  have hm : mStepK G ks e ν st (.inl (.xpd n (hdl a) args)) =
      PMF.pure (.inl (putAt st.1 n ((st.1.σ a).bind fun sv => xpdVal ks e n sv args)).1,
        ((putAt st.1 n ((st.1.σ a).bind fun sv => xpdVal ks e n sv args)).2, st.2)) := rfl
  cases hσ : st.1.σ a with
  | none =>
    have hc : nst.cur (nm a) = Option.none := hR.emp a hσ hpa haK
    have hstep : (nameL e a0).step nst (.inl (.xpd n (hdl a) args)) =
        .ret (nst, .inl (.error INCORRECT_STATE)) := by
      simp only [nameL, hdl, hc]
    refine square_ret (st' := st) _ _ _ ?_ hstep hR
    rw [hm, hσ]
    rfl
  | some sv =>
    rw [hm, hσ]
    obtain ⟨g, hon, hc, hname, htab⟩ := hR.sec a sv hσ
    obtain ⟨d, L, hArg, hLab, hVal, hkind, hbn, hnK, hnP⟩ :=
      xpd_facts ks e dE a0 n a args sv hq' hprnt
    have hdom : (bI G ks zero a0 u O).G.dom (W := W) (nm a) (.xpd L d) = true := by
      unfold KDGraph.dom
      exact decide_eq_true ⟨nm n, by simp [KDGraph.keyName, tlsInst, tlsGraph, hkind],
        by simp [KDGraph.inK, tlsInst, tlsGraph, bertiePar, hkind, hLab]⟩
    obtain ⟨s₁, hkp, hsrc, hrun⟩ := run_xpd_chain (I := bI G ks zero a0 u O)
      (g := cfgReal (bI G ks zero a0 u O)) () s g (.xpd (nm n) g d) (nm a) (nm n) hname rfl d L
      (sv, hon) d rfl (if L = "derived" then ks.der sv else ks.ds sv L d)
      (tlsF_xpd _ _ _ _ _) rfl rfl htab hdom
      (fun σ hon v => keyStep_set_real (nm n) hnP σ _ hon v)
    rw [← doXpd_real (G := G) (ks := ks) (zero := zero) (a0 := a0) (u := u) (O := O) (nm n)
      (nm a) L hkind hLab g hname d] at hrun
    have hstep : (nameL e a0).step nst (.inl (.xpd n (hdl a) args)) =
        .query ⟨.key (nm n), .xpd g d⟩ fun a =>
          .ret ((putCur nst n a).1, .inl (putCur nst n a).2) := by
      simp only [nameL, hdl, hc, hArg]
    rw [hubN_put nst s _ _ n _ _ hstep (gks_xpd_pure () _ _ _ _ _ _ hrun)]
    simp only [Option.bind_some, hVal]
    refine Couples_pure ⟨rfl, rfl, ?_⟩
    exact hubInv_set hR n _ _ hon hnK hbn rfl
      (by simp [valOf, hR.tabv _ _ _ htab, hLab]) hkp (by simp [sx, hsrc])
      (by simpa [sx, hsrc] using hR.logv)

/-! ## The KEM squares -/

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] in
/-- The decoding of the encoding of a share under an injective encoding. -/
theorem wDec_w_inj (hw : Function.Injective e.w) (X : W) : wDec e (e.w X) = some X := by
  obtain ⟨X', h1, h2⟩ := wDec_w (e := e) X
  rw [h1, hw h2]

omit [BertieDeps] in
/-- **The invariant after a write of the KEM value**: the value of the share `X` at the
exponent of the index `j`, with the source handle `(j, X)` as the current KEM handle. -/
theorem hubInv_kem {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) (j : ℕ) (X : W) (a : Sc) (ha : (sx s).1[j]? = some a) :
    HubInv (({ st.1 with z := some (G.exp X a) }, st.2) : PSt Sc W Sec)
      (setCur nst .KEM (.src .KEM (j, X))) s := by
  have hne : ∀ m : TLSnames, m ≠ .KEM → nm m ≠ .KEM :=
    fun m hm hc => hm (nm_injective (a₂ := .KEM) hc)
  refine ⟨?_, ?_, ?_, ⟨j, X, a, by simp [setCur], ha, rfl⟩, hR.keys, hR.cnt, hR.nokem, hR.psk,
    hR.tabv, hR.logv⟩
  · intro m v hm
    have hm' : st.1.σ m = some v := hm
    have hmK : m ≠ .KEM := by
      rintro rfl
      rw [hR.nokem] at hm'
      cases hm'
    obtain ⟨g, hon, h1, h2, h3⟩ := hR.sec m v hm'
    exact ⟨g, hon, by simp [setCur, Function.update_of_ne (hne m hmK), h1], h2, h3⟩
  · intro m hm hb hk
    simp only [setCur, Function.update_of_ne (hne m hk)]
    exact hR.emp m hm hb hk
  · intro m hb
    have hmK : m ≠ .KEM := by
      rintro rfl
      exact hb rfl
    simp only [setCur, Function.update_of_ne (hne m hmK)]
    exact hR.pub m hb

omit [BertieDeps] in
/-- **The square of a decapsulation query.** -/
theorem square_decap {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (ν : PMF Sc) (hR : HubInv st nst s) (i : ℕ) (ct : Bytes_T)
    (hq : ∃ Y, ct = e.w Y) :
    Couples (mStepK G ks e ν st (.inr (.decap i ct)))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) (.inr (.decap i ct)))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  obtain ⟨Y, rfl, hdec⟩ := exists_wDec hq
  have hk : (st.2[i]?).map some = (nst.ix[i]?).map fun j => (sx s).1[j]? := by
    simpa [List.getElem?_map] using congrArg (fun l => l[i]?) hR.keys
  cases hb : st.2[i]? with
  | none =>
    have hix : nst.ix[i]? = Option.none := by
      rw [hb] at hk
      cases h : nst.ix[i]? <;> simp_all
    have hm : mStepK G ks e ν st (.inr (.decap i (e.w Y))) =
        PMF.pure (.inr (.dec (.error INCORRECT_STATE)), st) := by
      simp only [mStepK, mKemStep, hb, hdec]
      exact PMF.map_const _ _
    have hstep : (nameL e a0).step nst (.inr (.decap i (e.w Y))) =
        .ret (nst, .inr (.dec (.error INCORRECT_STATE))) := by
      simp only [nameL, hix, hdec]
    exact square_ret _ _ _ hm hstep hR
  | some b =>
    obtain ⟨j, hj, hjb⟩ : ∃ j, nst.ix[i]? = some j ∧ (sx s).1[j]? = some b := by
      rw [hb] at hk
      cases h : nst.ix[i]? <;> simp_all
    have hm : mStepK G ks e ν st (.inr (.decap i (e.w Y))) =
        PMF.pure (.inr (.dec (.ok (hdl .KEM))),
          (({ st.1 with z := some (G.exp Y b) }, st.2) : PSt Sc W Sec)) := by
      simp only [mStepK, mKemStep, hb, hdec]
      exact PMF.map_const _ _
    have hstep : (nameL e a0).step nst (.inr (.decap i (e.w Y))) =
        .ret (setCur nst .KEM (.src .KEM (j, Y)), .inr (.dec (.ok (hdl .KEM)))) := by
      simp only [nameL, hj, hdec, setCur]
    exact square_ret _ _ _ hm hstep (hubInv_kem hR j Y b hjb)

omit [BertieDeps] in
/-- **The own query of the source at the hub**: a uniform exponent is appended and its share
answered. -/
theorem hub_srcOwn (s : HSt G ks zero a0 u O) :
    (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle () (none, s)
        ⟨.src .KEM, .srcOwn ()⟩ =
      (PMF.uniformFintype Sc).map fun x =>
        (⟨.src .KEM, .srcA (G.pub x)⟩,
          (none, putS s .KEM () ((sx s).1 ++ [x], (sx s).2))) := by
  have he : ∀ o : Option (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))
      (.src .KEM)).Key, o.elim (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))
      (.src .KEM)).keyDist PMF.pure = PMF.pure () := by
    intro o
    cases o <;> rfl
  have h2 : lazyStep (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O)) (.src .KEM))
      (s (.src .KEM)) (.srcOwn ()) =
      (PMF.uniformFintype Sc).map fun x =>
        (.srcA (G.pub x), (some (), ((), ((sx s).1 ++ [x], (sx s).2)))) := by
    unfold lazyStep
    rw [he]
    refine (PMF.pure_bind _ _).trans ?_
    change ((OracleAdv.run (sodhStep G ks.ext u false)
      ((srcAdapt.step () (.srcOwn ())).bind fun p => .ret (p.2, p.1)) (sx s)).map
        fun x => (x.1.1, (x.1.2, x.2))).map _ = _
    simp only [srcAdapt, OracleAdv.bind, OracleAdv.run_query, sodhStep, OracleAdv.run_ret,
      PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.pure_map]
    exact (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun a => PMF.pure_bind _ _))
  refine (hub_oracle () s _).trans ?_
  change (lazyStep (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O)) (.src .KEM))
    (s (.src .KEM)) (.srcOwn ())).map _ = _
  rw [h2]
  exact PMF.map_comp _ _ _

omit [BertieDeps] in
/-- **A query of `hubN`** that the name layer answers from one share generation of the source:
a uniform exponent, the answer and the state of the layer at its share. -/
theorem hubN_srcOwn (nst : NameSt W Hs) (s : HSt G ks zero a0 u O) (q : PQ)
    (K : W → NameSt W Hs × PA) (bad : PA)
    (hstep : (nameL e a0).step nst q = .query ⟨.src .KEM, .srcOwn ()⟩ fun a =>
      match a.2 with
      | .srcA X => .ret (K X)
      | _ => .ret (nst, bad)) :
    (hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) q =
      (PMF.uniformFintype Sc).map fun x =>
        ((K (G.pub x)).2, ((K (G.pub x)).1, (), (), none,
          putS s .KEM () ((sx s).1 ++ [x], (sx s).2))) := by
  refine (hubN_oracle nst _ q).trans ?_
  rw [hstep]
  erw [OracleAdv.run_query, gks_srcOwn (I := bI G ks zero a0 u O)
    (g := cfgReal (bI G ks zero a0 u O)) () (none, s) .KEM rfl (), hub_srcOwn]
  refine (congrArg (PMF.map _) ((congrArg (fun p => PMF.bind p _) (PMF.map_comp _ _ _)).trans
    (PMF.bind_map _ _ _))).trans ?_
  exact (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun a => PMF.pure_bind _ _))

omit [BertieDeps] in
/-- **The square of a query answered from one share generation**, at a step of the real
packages that maps a uniform scalar, with equal answers and the invariant at each scalar. -/
theorem square_src {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (μ : PMF (PA × PSt Sc W Sec)) (q : PQ) (F : Sc → PA × PSt Sc W Sec)
    (K : W → NameSt W Hs × PA) (bad : PA) (hm : μ = (PMF.uniformFintype Sc).map F)
    (hstep : (nameL e a0).step nst q = .query ⟨.src .KEM, .srcOwn ()⟩ fun a =>
      match a.2 with
      | .srcA X => .ret (K X)
      | _ => .ret (nst, bad))
    (hx : ∀ x, (F x).1 = (K (G.pub x)).2 ∧
      HubInv (F x).2 (K (G.pub x)).1 (putS s .KEM () ((sx s).1 ++ [x], (sx s).2))) :
    Couples μ ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) q)
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  subst hm
  have h := hubN_srcOwn (G := G) (ks := ks) (zero := zero) (u := u) (O := O) nst s q K bad
    hstep
  rw [h]
  exact couples_map_same _ _ _ _ fun x => ⟨(hx x).1, rfl, (hx x).2⟩

omit [BertieDeps] in
/-- The state of the source after its write. -/
theorem sx_putS (s : HSt G ks zero a0 u O) (σ : SodhSt Sc W Sec) :
    sx (putS s .KEM () σ) = σ :=
  srcSt_putS s .KEM () σ

omit [BertieDeps] in
/-- The key packages after a write of the source. -/
theorem kp_putS_kem (s : HSt G ks zero a0 u O) (σ : SodhSt Sc W Sec) (m : KSName) :
    kp (putS s .KEM () σ) m = kp s m :=
  kp_putS s .KEM m () σ

omit [BertieDeps] in
/-- The exponent at the end of the list after a share generation. -/
theorem sx_putS_last (s : HSt G ks zero a0 u O) (x : Sc) (l : List ((ℕ × W) × W) ×
    ((ℕ × W) × Sec → Option Sec)) :
    (sx (putS s .KEM () ((sx s).1 ++ [x], l))).1[(sx s).1.length]? = some x := by
  rw [sx_putS]
  simp

omit [BertieDeps] in
/-- **The invariant after a share generation of the source**: the layer counts one share
more. -/
theorem hubInv_append {st : PSt Sc W Sec} {nst : NameSt W Hs} {s s' : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) (x : Sc) (hkp : ∀ m, kp s' m = kp s m)
    (hsx1 : (sx s').1 = (sx s).1 ++ [x]) (hsx2 : (sx s').2.1 = (sx s).2.1) :
    HubInv st { nst with cnt := nst.cnt + 1 } s' := by
  have hap : ∀ (i : ℕ) (b : Sc), (sx s).1[i]? = some b → (sx s').1[i]? = some b := by
    intro i b h
    rw [hsx1, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h
  refine ⟨?_, hR.emp, hR.pub, ?_, ?_, ?_, hR.nokem, ?_, ?_, ?_⟩
  · intro m v hm
    obtain ⟨g, hon, h1, h2, h3⟩ := hR.sec m v hm
    exact ⟨g, hon, h1, h2, by rw [hkp]; exact h3⟩
  · have hk := hR.kem
    cases hz : st.1.z with
    | none =>
      simp only [hz] at hk ⊢
      exact hk
    | some Z =>
      simp only [hz] at hk ⊢
      obtain ⟨j, X, a, h1, h2, h3⟩ := hk
      exact ⟨j, X, a, h1, hap j a h2, h3⟩
  · rw [hR.keys]
    refine List.map_congr_left fun j hj => ?_
    have h1 : (sx s).1[j]? ∈ nst.ix.map fun j => (sx s).1[j]? := List.mem_map.mpr ⟨j, hj, rfl⟩
    rw [← hR.keys] at h1
    obtain ⟨b, -, hb⟩ := List.mem_map.mp h1
    rw [← hb, hap j b hb.symm]
  · change nst.cnt + 1 = _
    rw [hsx1, List.length_append, hR.cnt]
    rfl
  · rw [hkp]
    exact hR.psk
  · intro n g w hw
    rw [hkp] at hw
    rw [hsx1]
    exact valOf_append G ks zero _ x g _ (hR.tabv n g w hw)
  · intro y hy
    rw [hsx2] at hy
    obtain ⟨b, h1, h2⟩ := hR.logv y hy
    exact ⟨b, hap _ _ h1, h2⟩

omit [BertieDeps] in
/-- **The invariant after a key generation**: the scalar `x` at the source index `j`. -/
theorem hubInv_ix {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) (j : ℕ) (x : Sc) (hj : (sx s).1[j]? = some x) :
    HubInv ((st.1, st.2 ++ [x]) : PSt Sc W Sec) { nst with ix := nst.ix ++ [j] } s := by
  refine ⟨hR.sec, hR.emp, hR.pub, hR.kem, ?_, hR.cnt, hR.nokem, hR.psk, hR.tabv, hR.logv⟩
  change List.map some (st.2 ++ [x]) = List.map (fun j => (sx s).1[j]?) (nst.ix ++ [j])
  rw [List.map_append, List.map_append, hR.keys]
  simp [hj]

omit [BertieDeps] in
/-- **The square of a key generation.** -/
theorem square_gen {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) :
    Couples (mStepK G ks e (PMF.uniformFintype Sc) st (.inr .gen))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) (.inr .gen))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  have hlen : st.2.length = nst.ix.length := by simpa using congrArg List.length hR.keys
  refine square_src _ _
    (fun x => (.inr (.gen (.ok (st.2.length, e.w (G.pub x)))), (st.1, st.2 ++ [x])))
    (fun X => ({ nst with ix := nst.ix ++ [nst.cnt], cnt := nst.cnt + 1 },
      .inr (.gen (.ok (nst.ix.length, e.w X)))))
    (.inr (.gen (.error INCORRECT_STATE))) rfl (by simp only [nameL]) fun x => ⟨?_, ?_⟩
  · simp only [hlen]
  · refine hubInv_ix (hubInv_append hR x (kp_putS_kem s _) (congrArg (·.1) (sx_putS s _))
      (congrArg (·.2.1) (sx_putS s _))) nst.cnt x ?_
    rw [hR.cnt]
    exact sx_putS_last s x _

omit [BertieDeps] in
/-- **The square of an encapsulation query.** -/
theorem square_encap {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (hR : HubInv st nst s) (pk : Bytes_T)
    (hq : ∃ X, pk = e.w X) :
    Couples (mStepK G ks e (PMF.uniformFintype Sc) st (.inr (.encap pk)))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s) (.inr (.encap pk)))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  obtain ⟨X, rfl, hdec⟩ := exists_wDec hq
  refine square_src _ _
    (fun x => (.inr (.enc (.ok (hdl .KEM, e.w (G.pub x)))),
      (({ st.1 with z := some (G.exp X x) }, st.2) : PSt Sc W Sec)))
    (fun Y => (setCur { nst with cnt := nst.cnt + 1 } .KEM (.src .KEM (nst.cnt, X)),
      .inr (.enc (.ok (hdl .KEM, e.w Y)))))
    (.inr (.enc (.error INCORRECT_STATE))) (by simp only [mStepK, mKemStep, hdec])
    (by simp only [nameL, hdec, setCur]) fun x => ⟨rfl, ?_⟩
  refine hubInv_kem (hubInv_append hR x (kp_putS_kem s _) (congrArg (·.1) (sx_putS s _))
    (congrArg (·.2.1) (sx_putS s _))) nst.cnt X x ?_
  rw [hR.cnt]
  exact sx_putS_last s x _

/-! ## The square of the handshake secret -/

omit [Nonempty Sc] [BertieDeps] in
/-- **The extract of the real salted oracle Diffie–Hellman game** at a generated index and a
sound log: the answer is the extract of the salt and the value of the handle, at a
representative with the same value, and the log stays sound. -/
theorem sodh_xtr (xhs : Sec → W → Sec) (u : PMF Sec) (σ : SodhSt Sc W Sec) (j : ℕ) (X : W)
    (salt : Sec) (a : Sc) (ha : σ.1[j]? = some a) (hl : LogOK G σ.1 σ.2.1) :
    ∃ rep hon log', sodhStep G xhs u false σ (.inr ((j, X), salt)) =
        PMF.pure (.inr (some (rep, xhs salt (G.exp X a), hon)), (σ.1, log', σ.2.2)) ∧
      (∃ b, σ.1[rep.1]? = some b ∧ G.exp rep.2 b = G.exp X a) ∧ LogOK G σ.1 log' := by
  cases hf : σ.1.findIdx? (fun y => decide (G.pub y = X)) with
  | some j' =>
    refine ⟨sortH G (j, X) a j', true, σ.2.1, by simp [sodhStep, ha, hf], ?_, hl⟩
    unfold sortH
    split_ifs with hle
    · exact ⟨a, ha, rfl⟩
    · obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hX : G.pub σ.1[j'] = X := by simpa using hp
      refine ⟨σ.1[j'], List.getElem?_eq_getElem hlt, ?_⟩
      rw [← hX, G.exp_pub, G.exp_pub, mul_comm]
  | none =>
    cases hfd : σ.2.1.find? (fun e => decide (e.2 = G.exp X a)) with
    | some e' =>
      have hm := List.mem_of_find?_eq_some hfd
      have hv : e'.2 = G.exp X a := by simpa using List.find?_some hfd
      obtain ⟨b, hb1, hb2⟩ := hl e' hm
      exact ⟨e'.1, false, σ.2.1, by simp [sodhStep, ha, hf, dhRep, hfd],
        ⟨b, hb1, hb2.trans hv⟩, hl⟩
    | none =>
      refine ⟨(j, X), false, σ.2.1 ++ [((j, X), G.exp X a)],
        by simp [sodhStep, ha, hf, dhRep, hfd], ⟨a, ha, rfl⟩, ?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hl x hx
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨a, ha, rfl⟩

omit [BertieDeps] in
/-- **The extract query of the source at the hub** at a deterministic step of the game. -/
theorem hub_srcXtr (s : HSt G ks zero a0 u O) (sh : ℕ × W) (salt : Sec)
    (r : Option ((ℕ × W) × Sec × Bool)) (σ' : SodhSt Sc W Sec)
    (h : sodhStep G ks.ext u false (sx s) (.inr (sh, salt)) = PMF.pure (.inr r, σ')) :
    (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle () (none, s)
        ⟨.src .KEM, .srcXtr sh salt⟩ =
      PMF.pure (⟨.src .KEM, .srcX r⟩, (none, putS s .KEM () σ')) := by
  have he : ∀ o : Option (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))
      (.src .KEM)).Key, o.elim (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))
      (.src .KEM)).keyDist PMF.pure = PMF.pure () := by
    intro o
    cases o <;> rfl
  have h2 : lazyStep (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O)) (.src .KEM))
      (s (.src .KEM)) (.srcXtr sh salt) = PMF.pure (.srcX r, (some (), ((), σ'))) := by
    unfold lazyStep
    rw [he]
    refine (PMF.pure_bind _ _).trans ?_
    change ((OracleAdv.run (sodhStep G ks.ext u false)
      ((srcAdapt.step () (.srcXtr sh salt)).bind fun p => .ret (p.2, p.1)) (sx s)).map
        fun x => (x.1.1, (x.1.2, x.2))).map _ = _
    simp only [srcAdapt, OracleAdv.bind, OracleAdv.run_query, h, PMF.pure_bind,
      OracleAdv.run_ret, PMF.pure_map]
    exact PMF.pure_map _ _
  refine (hub_oracle () s _).trans ?_
  change (lazyStep (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O)) (.src .KEM))
    (s (.src .KEM)) (.srcXtr sh salt)).map _ = _
  rw [h2]
  exact PMF.pure_map _ _

omit [BertieDeps] in
/-- **The square of the handshake secret.** -/
theorem square_hs {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (ν : PMF Sc) (hR : HubInv st nst s) :
    Couples (mStepK G ks e ν st (.inl (.xtr .HS (hdl .KEM) (hdl .ESalt))))
      ((hubN G ks e zero a0 u O).oracle () (nst, (), (), none, s)
        (.inl (.xtr .HS (hdl .KEM) (hdl .ESalt))))
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  have hm : mStepK G ks e ν st (.inl (.xtr .HS (hdl .KEM) (hdl .ESalt))) =
      PMF.pure (.inl (putAt st.1 .HS
          (st.1.z.bind fun Z => (st.1.σ .ESalt).map fun sv => ks.ext sv Z)).1,
        ((putAt st.1 .HS
          (st.1.z.bind fun Z => (st.1.σ .ESalt).map fun sv => ks.ext sv Z)).2, st.2)) := rfl
  have hk := hR.kem
  cases hz : st.1.z with
  | none =>
    simp only [hz] at hk
    have hstep : (nameL e a0).step nst (.inl (.xtr .HS (hdl .KEM) (hdl .ESalt))) =
        .ret (nst, .inl (.error INCORRECT_STATE)) := by
      cases h1 : nst.cur .ESalt <;> simp only [nameL, hdl, nm, hk, h1]
    refine square_ret (st' := st) _ _ _ ?_ hstep hR
    rw [hm, hz]
    rfl
  | some Z =>
    simp only [hz] at hk
    obtain ⟨j, X, a, hcK, ha, rfl⟩ := hk
    cases hσ : st.1.σ .ESalt with
    | none =>
      have hc2 : nst.cur .ESalt = Option.none := hR.emp .ESalt hσ rfl (by simp)
      have hstep : (nameL e a0).step nst (.inl (.xtr .HS (hdl .KEM) (hdl .ESalt))) =
          .ret (nst, .inl (.error INCORRECT_STATE)) := by
        simp only [nameL, hdl, nm, hc2]
      refine square_ret (st' := st) _ _ _ ?_ hstep hR
      rw [hm, hz, hσ]
      rfl
    | some sv =>
      rw [hm, hz, hσ]
      obtain ⟨g₂, hon, hc2', hname, htab⟩ := hR.sec .ESalt sv hσ
      have hc2 : nst.cur .ESalt = some g₂ := hc2'
      obtain ⟨rep, hon', log', hsod, ⟨b, hb1, hb2⟩, hlog'⟩ :=
        sodh_xtr (G := G) ks.ext u (sx s) j X sv a ha hR.logv
      have hget := keyStep_get (SQ := Unit) (SA := W) (bI G ks zero a0 u O).u
        ((bI G ks zero a0 u O).f .ESalt) ((bI G ks zero a0 u O).G.dom .ESalt)
        ((cfgReal (bI G ks zero a0 u O)).I .ESalt) ((cfgReal (bI G ks zero a0 u O)).E .ESalt)
        ((cfgReal (bI G ks zero a0 u O)).P .ESalt) (kp s .ESalt) g₂ (sv, hon) htab
      have hsod' : sodhStep G ks.ext u false (sx (putK s .ESalt (kp s .ESalt)))
          (.inr ((j, X), sv)) =
          PMF.pure (.inr (some (rep, ks.ext sv (G.exp X a), hon')),
            ((sx s).1, log', (sx s).2.2)) := by
        rw [show sx (putK s .ESalt (kp s .ESalt)) = sx s from srcSt_putK s .ESalt .KEM _]
        exact hsod
      have hrun : OracleAdv.run
          ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
          (doXtr (bI G ks zero a0 u O) .HS g₂ (.src .KEM (j, X))) (none, s) =
          PMF.pure (((), ⟨.key .HS, .hdl (.xtr .HS g₂ (.src .KEM rep))⟩),
            (none, putK (putS (putK s .ESalt (kp s .ESalt)) .KEM ()
                ((sx s).1, log', (sx s).2.2)) (nm .HS)
              (setZ (kp (putS (putK s .ESalt (kp s .ESalt)) .KEM ()
                ((sx s).1, log', (sx s).2.2)) (nm .HS))
                (.xtr .HS g₂ (.src .KEM rep)) (hon || hon') (ks.ext sv (G.exp X a))))) := by
        simp only [doXtr, tlsInst, tlsGraph, tlsKind, show g₂.name = KSName.ESalt from hname,
          and_self, ite_true]
        erw [run_getK () s g₂ .ESalt hname _ _ _ _ hget]
        erw [OracleAdv.run_query, hub_srcXtr _ _ _ _ _ hsod', PMF.pure_bind]
        exact run_setK () _ _ _ KSName.HS rfl _ _ _ (keyStep_set_real .HS (by simp) _ _ _ _)
      have hstep : (nameL e a0).step nst (.inl (.xtr .HS (hdl .KEM) (hdl .ESalt))) =
          .query ⟨.key (nm .HS), .xtr g₂ (.src .KEM (j, X))⟩ fun a =>
            .ret ((putCur nst .HS a).1, .inl (putCur nst .HS a).2) := by
        simp only [nameL, hdl, nm, hc2, hcK]
      rw [hubN_put nst s _ _ .HS _ _ hstep (gks_xtr_pure () _ _ _ _ _ _ hrun)]
      refine Couples_pure ⟨rfl, rfl, ?_⟩
      refine hubInv_set hR .HS (ks.ext sv (G.exp X a)) _ (hon || hon') (by simp) rfl rfl ?_
        (fun m => ?_) (by rw [sx_putS]) ?_
      · simp [valOf, xtrV, hR.tabv _ _ _ htab, hb1, hb2]
      · rw [kp_putS_kem]
        simp
      · rw [sx_putS]
        exact hlog'

/-! ## The identification -/

omit [BertieDeps] in
/-- **The squares of the identification on `PQ`.** At the guard and the relation, each query has
a coupling of the step of the real packages at uniform scalars with the oracle of `hubN`, at
equal answers and related states. -/
theorem hub_square_key (dE : Bytes_T) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (st : PSt Sc W Sec)
    (t : (hubN G ks e zero a0 u O).State) (q : PQ) (hq : HGuard e dE q) (hR : HubRel st t) :
    Couples (mStepK G ks e (PMF.uniformFintype Sc) st q)
      ((hubN G ks e zero a0 u O).oracle () t q)
      (fun x y => x.1 = y.1 ∧ HubRel x.2 y.2) := by
  obtain ⟨nst, ⟨⟩, ⟨⟩, d, s⟩ := t
  obtain ⟨hd, hI⟩ := hR
  obtain rfl : d = Option.none := hd
  rcases q with (⟨n, h₁, h₂⟩ | ⟨n, p, args⟩) | (_ | pk | ⟨i, ct⟩)
  · rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact square_es _ hI
    · exact square_hs _ hI
    · exact square_as _ hI
  · exact square_xpd _ hI dE n p args hq
  · exact square_gen hI
  · exact square_encap hI pk hq
  · exact square_decap _ hI i ct hq

omit [BertieDeps] in
/-- The invariant is kept by a write of the state of a key package to itself. -/
theorem hubInv_putK_self {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (hI : HubInv st nst s) (m : KSName) : HubInv st nst (putK s m (kp s m)) := by
  have hk : ∀ n, kp (putK s m (kp s m)) n = kp s n := fun n => by simp
  have hx : sx (putK s m (kp s m)) = sx s := srcSt_putK s m .KEM (kp s m)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hI
  refine ⟨?_, h2, h3, ?_, ?_, ?_, h7, ?_, ?_, ?_⟩ <;> simp only [hk, hx] <;> assumption

omit [BertieDeps] in
/-- The oracle of `hubNB` at a query of `PQ` is the oracle of `hubN` with its answer in the left
summand. -/
theorem hubNB_inl (t : (hubN G ks e zero a0 u O).State) (q : PQ) :
    (hubNB G ks e zero a0 u O).oracle () ((), t) (.inl q) =
      ((hubN G ks e zero a0 u O).oracle () t q).map fun y => (.inl y.1, ((), y.2)) := by
  simp only [hubNB, hubNG, hubN, KeyedGame.over, OracleAdv.simOracle, OProt.impl, secL, nameLG,
    OracleAdv.bind, OracleAdv.run_ret, OracleAdv.run_bind, PMF.map_bind, PMF.pure_map]
  erw [OracleAdv.run_query, OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind,
    OracleAdv.run_bind]
  simp only [OracleAdv.run_ret, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map,
    Sum.map_inl, id]

omit [BertieDeps] in
/-- **The square of the read.** At a name of `GetGuard` with an output key, the read of the
real packages and the read of `hubNB` answer the encoding of the same key, or both `none`. -/
theorem square_get {st : PSt Sc W Sec} {nst : NameSt W Hs} {s : HSt G ks zero a0 u O}
    (hI : HubInv st nst s) (n : TLSnames) (hq : GetGuard n ∧ O (nm n) = true) :
    Couples (mStepP G ks e (PMF.uniformFintype Sc) st (.inr n))
      ((hubNB G ks e zero a0 u O).oracle () ((), nst, (), (), none, s) (.inr n))
      (fun x y => x.1 = y.1 ∧ HubRelB x.2 y.2) := by
  cases hσ : st.1.σ n with
  | none =>
    have hc : nst.cur (nm n) = Option.none := hI.emp n hσ hq.1.1 hq.1.2
    have h : (hubNB G ks e zero a0 u O).oracle () ((), nst, (), (), none, s) (.inr n) =
        PMF.pure (.inr Option.none, ((), nst, (), (), none, s)) := by
      simp only [hubNB, hubNG, KeyedGame.over, OracleAdv.simOracle, OProt.impl, secL, nameLG,
        hc, OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret]
      erw [OracleAdv.run_ret, PMF.pure_map, PMF.pure_bind, PMF.pure_map]
      rfl
    rw [h]
    exact Couples_pure ⟨by simp [mGet, hσ], rfl, hI⟩
  | some v =>
    obtain ⟨g, hon, hc, hname, htab⟩ := hI.sec n v hσ
    have hg : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ()
        ((), (), none, s) ⟨.key (nm n), .get g⟩ =
        PMF.pure (⟨.key (nm n), .key v hon⟩, ((), (), none, putK s (nm n) (kp s (nm n)))) := by
      erw [gks_get (I := bI G ks zero a0 u O) (g := cfgReal (bI G ks zero a0 u O)) () _ _ g
        hname (by exact hq.2),
        hub_key () s _ _ _ (keyStep_get _ _ _ _ _ _ _ g (v, hon) htab), PMF.pure_map]
      rfl
    have h : (hubNB G ks e zero a0 u O).oracle () ((), nst, (), (), none, s) (.inr n) =
        PMF.pure (.inr (some (e.sec v)),
          ((), nst, (), (), none, putK s (nm n) (kp s (nm n)))) := by
      simp only [hubNB, hubNG, KeyedGame.over, OracleAdv.simOracle, OProt.impl, secL, nameLG,
        hc, OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret]
      erw [OracleAdv.run_query, hg, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map, PMF.pure_bind,
        PMF.pure_map]
      rfl
    rw [h]
    exact Couples_pure ⟨by simp [mGet, hσ], rfl, hubInv_putK_self hI (nm n)⟩

omit [BertieDeps] in
/-- **The squares of the identification.** At the guard and the relation, each query of `PQG`
has a coupling of the step of the real packages at uniform scalars with the oracle of `hubNB`,
at equal answers and related states. -/
theorem hub_square (dE : Bytes_T) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (st : PSt Sc W Sec)
    (t : (hubNB G ks e zero a0 u O).State) (q : PQG) (hq : HGuardG e dE O q)
    (hR : HubRelB st t) :
    Couples (mStepP G ks e (PMF.uniformFintype Sc) st q)
      ((hubNB G ks e zero a0 u O).oracle () t q)
      (fun x y => x.1 = y.1 ∧ HubRelB x.2 y.2) := by
  obtain ⟨⟨⟩, t⟩ := t
  rcases q with q | n
  · rw [mStepP_inl]
    erw [hubNB_inl]
    exact couples_map (hub_square_key dE zero a0 u O st t q hq hR) _ _ _
      fun x y h => ⟨congrArg Sum.inl h.1, h.2⟩
  · obtain ⟨nst, ⟨⟩, ⟨⟩, d, s⟩ := t
    obtain ⟨hd, hI⟩ := hR
    obtain rfl : d = Option.none := hd
    exact square_get hI n hq

end Squares

omit [BertieDeps] in
/-- **The model half of the link to the key-schedule game.** Every adversary of the key
interface with queries in `HGuardG` outputs `true` against the step of the real packages at
uniform scalars, from the empty state, with the probability of its acceptance in `hubNB`. -/
theorem hub_link_model {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (dE : Bytes_T)
    (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQG PAB Bool)
    (hB : OracleAdv.AllQ (HGuardG e dE O) B) :
    ((OracleAdv.run (mStepP G ks e (PMF.uniformFintype Sc)) B
        ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), [])).map Prod.fst) true =
      (hubNB G ks e zero a0 u O).accept B := by
  have h2 := run_fst_eq_of_coupledOn (G := HGuardG e dE O)
    (HubRelB (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O))
    (mStepP G ks e (PMF.uniformFintype Sc)) ((hubNB G ks e zero a0 u O).oracle ())
    (fun s₁ s₂ q hq hR => hub_square dE zero a0 u O s₁ s₂ q hq hR) B hB
    (⟨fun _ => Option.none, Option.none⟩, []) (hubNB G ks e zero a0 u O).init
    (by exact hubRel_init G ks e zero a0 u O)
  rw [h2]
  exact (DFunLike.congr_fun (PMF.pure_bind () (fun k =>
    (OracleAdv.run ((hubNB G ks e zero a0 u O).oracle k) B
      (hubNB G ks e zero a0 u O).init).map Prod.fst)) true).symm

/-- **The link of the provider of the extraction to the key-schedule game.** When the scalars
of uniform coins are uniform, every adversary of the key interface with queries in `HGuardG`
outputs `true` against the provider of the extraction with the probability of its acceptance in
`hubNB`. -/
theorem hub_link [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (hν : (PMF.uniformFintype S).map f = PMF.uniformFintype Sc) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQG PAB Bool)
    (hB : OracleAdv.AllQ (HGuardG e dE O) B) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    ((OracleAdv.run (bStepP rngK) B (m₀, [])).map Prod.fst) true =
      (hubNB G ks e zero a0 u O).accept B := by
  have h1 := run_fst_eq_of_coupledOn (G := HGuardG e dE O) (PRel f e) (bStepP rngK)
    (mStepP G ks e ((PMF.uniformFintype S).map f))
    (fun s₁ s₂ q hq hR =>
      pStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q (pGuard_of_hGuard e dE O q hq) hR)
    B hB (m₀, []) (⟨fun _ => Option.none, Option.none⟩, []) ⟨hm₀, [], rfl, rfl⟩
  rw [hν] at h1
  rw [h1]
  exact hub_link_model dE zero a0 u O B hB

omit [BertieDeps] in
/-- **The bound of Theorem 4.5 at the key interface with the read query** (BDEFKK, Theorem 4.5):
the bound of `tls_ks_t45` at the reduction `(nameLG e a0).simRed B`. -/
theorem hubG_t45 [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs] (G : DHGroup Sc W)
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec)
    (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQG (PAG Sec) Bool) :
    KeyedGame.advantage (hubNG G ks e zero a0 u O) (hubIdealG G ks e zero a0 u O) B ≤
      tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
        ((nameLG e a0).simRed B) := by
  rw [hubNG, hubIdealG, KeyedGame.advantage_over]
  exact tls_ks_t45 _ _ _

omit [BertieDeps] in
/-- **The bound of Theorem 4.5 for the key interface of Bertie** (BDEFKK, Theorem 4.5). For
every adversary `B` of the key interface with the read query, the advantage between the real
and the ideal key-schedule game under the name layer and the encoding of the read is at most the
bound of `tls_ks_t45` at the reduction `(nameLG e a0).simRed ((secL e).simRed B)`. -/
theorem hub_t45 [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs] (G : DHGroup Sc W)
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec)
    (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQG PAB Bool) :
    KeyedGame.advantage (hubNB G ks e zero a0 u O) (hubIdealB G ks e zero a0 u O) B ≤
      tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
        ((nameLG e a0).simRed ((secL e).simRed B)) := by
  rw [hubNB, hubIdealB, KeyedGame.advantage_over]
  exact hubG_t45 G ks e zero a0 u O _

/-! ## Key tables and handles of the key-schedule game -/

section KeyTables

omit [BertieDeps] in
/-- An invariant kept by every call of an oracle is kept by its composite with a protocol. -/
theorem simOracle_support_inv {Q A Q' A' υ σ : Type}
    (impl : υ → Q → OracleAdv Q' A' (A × υ)) (O : σ → Q' → PMF (A' × σ)) (Inv : σ → Prop)
    (hO : ∀ s q, Inv s → ∀ x ∈ (O s q).support, Inv x.2) (x : υ × σ) (d : Q) (hx : Inv x.2) :
    ∀ z ∈ (OracleAdv.simOracle impl O x d).support, Inv z.2.2 := by
  intro z hz
  simp only [OracleAdv.simOracle, PMF.support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact OracleAdv.run_support_inv O Inv (fun s d x hs hx => hO s d hs x hx) (impl x.1 d) x.2 hx
    y hy

variable {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec} {zero : Sec} {a0 : Hs} {u : PMF Sec}
  {O : KSName → Bool}

/-- The key tables of a state of the components contain the entries of `T`. -/
def TabGe (T : KSName → GH KSName (ℕ × W) Hs → Option (Sec × Bool))
    (s : HSt G ks zero a0 u O) : Prop :=
  ∀ n g w, T n g = some w → (kp s n).tab g = some w

omit [BertieDeps] in
/-- A query of the indexed sum of the components keeps the entries of the key tables. -/
theorem isum_tab_mono (T : KSName → GH KSName (ℕ × W) Hs → Option (Sec × Bool))
    (s : HSt G ks zero a0 u O) (d : HQb W Hs Sec) (hs : TabGe T s) :
    ∀ z ∈ (CatCrypt.GameLang.isumOracle
      (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))) s d).support,
      TabGe T z.2 := by
  intro z hz
  obtain ⟨i, q⟩ := d
  simp only [CatCrypt.GameLang.isumOracle, PMF.support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  intro n g w hw
  have h0 := hs n g w hw
  by_cases hi : i = .key n
  · subst hi
    simp only [CatCrypt.GameLang.lazyStep, PMF.mem_support_bind_iff, PMF.support_map,
      Set.mem_image] at hr
    obtain ⟨k, -, y, hy, rfl⟩ := hr
    simp only [kp, Function.update_self]
    rcases keyStep_cases (bI G ks zero a0 u O).u ((bI G ks zero a0 u O).f n)
      ((bI G ks zero a0 u O).G.dom n) ((cfgReal (bI G ks zero a0 u O)).I n)
      ((cfgReal (bI G ks zero a0 u O)).E n) ((cfgReal (bI G ks zero a0 u O)).P n)
      (kp s n) q y hy with ⟨ht, -⟩ | ⟨h1, hon, k0, k', -, ht0, -, ht, -⟩
    · rw [ht]
      exact h0
    · rw [ht, Function.update_of_ne]
      · exact h0
      · rintro rfl
        rw [ht0] at h0
        cases h0
  · simp only [kp, Function.update_of_ne (Ne.symm hi)]
    exact h0

omit [BertieDeps] in
/-- **A query of the key-schedule game keeps the entries of the key tables.** -/
theorem gks_tab_mono (T : KSName → GH KSName (ℕ × W) Hs → Option (Sec × Bool))
    (r : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (Q : HQb W Hs Sec) (hr : TabGe T r.2.2.2) :
    ∀ z ∈ ((gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle () r Q).support,
      TabGe T z.2.2.2.2 := by
  have i1 := simOracle_support_inv (CatCrypt.GameLang.latchProt endA deadA).impl
    (CatCrypt.GameLang.isumOracle (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))))
    (TabGe T) (fun s q hs => isum_tab_mono T s q hs)
  have i2 := simOracle_support_inv (layer (bI G ks zero a0 u O) allN).impl _
    (fun y : Option Bool × HSt G ks zero a0 u O => TabGe T y.2) i1
  exact simOracle_support_inv (outL (bI G ks zero a0 u O)).impl _
    (fun y : Unit × Option Bool × HSt G ks zero a0 u O => TabGe T y.2.2) i2 r Q hr

omit [BertieDeps] in
/-- A query of `hubN` keeps the entries of the key tables. -/
theorem hubN_tab_mono {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool)
    (T : KSName → GH KSName (ℕ × W) Hs → Option (Sec × Bool)) (nst : NameSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) (q : PQ)
    (h : TabGe T gs.2.2.2) :
    ∀ w ∈ ((hubN G ks e zero a0 u O).oracle () (nst, gs) q).support,
      TabGe T w.2.2.2.2.2 :=
  simOracle_support_inv (nameL e a0).impl
    ((gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
    (fun r => TabGe T r.2.2.2) (fun s q hs => gks_tab_mono T s q hs) (nst, gs) q h

omit [BertieDeps] in
/-- **A handle answered by the hub** is the handle of a registration, or the answer of a
presence test or of a source. -/
theorem hub_hdl (hs : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (q : HQb W Hs Sec)
    (z : HAb W Hs Sec × (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (hz : z ∈ ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle () hs
      q).support) (g' : GH KSName (ℕ × W) Hs) (hg : z.1.2 = .hdl g') :
    (∃ m h, q = ⟨.key m, .has h⟩) ∨ (∃ m hon v, q = ⟨.key m, .set g' hon v⟩) ∨
      ∃ m c, q = ⟨.src m, c⟩ := by
  obtain ⟨d, s⟩ := hs
  cases d with
  | some b =>
    replace hz : z ∈
        (PMF.pure ((deadA b : HAb W Hs Sec), ((some b : Option Bool), s))).support := by
      rw [← CatCrypt.GameLang.simOracle_latch_some endA deadA (CatCrypt.GameLang.isumOracle
        (comp (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O)))) b s q]
      exact hz
    simp only [PMF.support_pure] at hz
    subst hz
    cases b <;> simp [deadA] at hg
  | none =>
    replace hz : z ∈ (PMF.map (fun r => ((⟨q.1, r.1⟩ : HAb W Hs Sec),
        (endA ⟨q.1, r.1⟩, Function.update s q.1 r.2)))
        (CatCrypt.GameLang.lazyStep (comp (bI G ks zero a0 u O)
          (cfgReal (bI G ks zero a0 u O)) q.1) (s q.1) q.2)).support := by
      rw [← hub_oracle (I := bI G ks zero a0 u O) (g := cfgReal (bI G ks zero a0 u O)) () s q]
      exact hz
    simp only [PMF.support_map] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨i, c⟩ := q
    simp only [CatCrypt.GameLang.lazyStep, PMF.mem_support_bind_iff, PMF.support_map,
      Set.mem_image] at hr
    obtain ⟨k, -, y, hy, rfl⟩ := hr
    change y.1 = .hdl g' at hg
    rcases i with _ | m | m
    · exfalso
      change y ∈ ((hashPkg (bI G ks zero a0 u O).th
        (cfgReal (bI G ks zero a0 u O)).c).oracle k (s .hash).2 c).support at hy
      cases c <;> simp only [hashPkg] at hy
      all_goals first
        | (simp only [PMF.support_pure] at hy; subst hy; cases hg)
        | (split at hy <;> simp only [PMF.support_pure] at hy <;> subst hy <;> cases hg)
    · change y ∈ (keyStep (bI G ks zero a0 u O).u ((bI G ks zero a0 u O).f m)
        ((bI G ks zero a0 u O).G.dom m) ((cfgReal (bI G ks zero a0 u O)).I m)
        ((cfgReal (bI G ks zero a0 u O)).E m) ((cfgReal (bI G ks zero a0 u O)).P m)
        (kp s m) c).support at hy
      cases c with
      | has h => exact Or.inl ⟨m, h, rfl⟩
      | set h hon v =>
        refine Or.inr (Or.inl ⟨m, hon, v, ?_⟩)
        simp only [keyStep] at hy
        split at hy
        · simp only [PMF.support_pure] at hy
          subst hy
          cases hg
          rfl
        · obtain ⟨k', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
          unfold regK at hg
          (repeat' split at hg) <;> first | (cases hg; rfl) | cases hg
      | _ =>
        exfalso
        simp only [keyStep] at hy
        (repeat' split at hy) <;> first
          | (simp only [PMF.support_pure] at hy; subst hy; cases hg)
          | (obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy; cases hg)
    · exact Or.inr (Or.inr ⟨m, c, rfl⟩)

omit [BertieDeps] in
/-- **A handle answered by an expand step** is the expand handle of its arguments. -/
theorem doXpd_hdl (hs : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (n : KSName) (h : GH KSName (ℕ × W) Hs) (a : Hs) :
    ∀ z ∈ (OracleAdv.run
        ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
        (doXpd (bI G ks zero a0 u O) n h a) hs).support,
      ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a := by
  have hset : ∀ (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
      (hon : Bool) (v : Sec),
      ∀ z ∈ (OracleAdv.run
        ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
        (setK (L := String) (SQ := Unit) (SA := W) (W := W) (.xpd n h a) hon v) hs').support,
      ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a := by
    intro hs' hon v z hz g' hg
    simp only [setK, fwd, OracleAdv.run_query, OracleAdv.run_ret, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rcases hub_hdl hs' _ y hy g' hg with ⟨m, h', he⟩ | ⟨m, hon', v', he⟩ | ⟨m, c, he⟩
    · cases he
    · cases he
      rfl
    · cases he
  have heval : ∀ (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
      (x : DIn String W Hs),
      ∀ z ∈ (OracleAdv.run
        ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
        (evalK (SQ := Unit) (SA := W) h x fun v hon => setK (.xpd n h a) hon v) hs').support,
      ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a := by
    intro hs' x z hz g' hg
    simp only [evalK, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases hya : y.1.2 with _ | _ | _ | _ | _ | _ | _ | _
    all_goals rw [hya] at hz
    all_goals first
      | exact hset _ _ _ z hz g' hg
      | (simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
         subst hz
         rcases hub_hdl hs' _ y hy g' hg with ⟨m, h', he⟩ | ⟨m, hon', v', he⟩ | ⟨m, c, he⟩ <;>
           cases he)
  have hret : ∀ (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State),
      ∀ z ∈ (OracleAdv.run
        ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
        (refuse (L := String) (SQ := Unit) (SA := W) (W := W)) hs').support,
      ∀ g' : GH KSName (ℕ × W) Hs, z.1.2.2 = .hdl g' → g' = .xpd n h a := by
    intro hs' z hz g' hg
    simp only [refuse, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    cases hg
  have hdig : ∀ (K : Hs → Pg KSName String (ℕ × W) Unit W W Hs Hs Sec),
      (∀ d (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State),
        ∀ z ∈ (OracleAdv.run
          ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
          (K d) hs').support, ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a) →
      ∀ (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State),
        ∀ z ∈ (OracleAdv.run
          ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
          (digK a K) hs').support, ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a := by
    intro K hK hs' z hz g' hg
    simp only [digK, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases hya : y.1.2 with _ | _ | _ | _ | _ | _ | _ | _
    all_goals rw [hya] at hz
    all_goals first
      | exact hK _ _ z hz g' hg
      | (simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
         subst hz
         rcases hub_hdl hs' _ y hy g' hg with ⟨m, h', he⟩ | ⟨m, hon', v', he⟩ | ⟨m, c, he⟩ <;>
           cases he)
  have hhas : ∀ (K : Pg KSName String (ℕ × W) Unit W W Hs Hs Sec),
      (∀ (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State),
        ∀ z ∈ (OracleAdv.run
          ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
          K hs').support, ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a) →
      ∀ (hs' : (hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State),
        ∀ z ∈ (OracleAdv.run
          ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
          (hasK h K) hs').support, ∀ g', z.1.2.2 = .hdl g' → g' = .xpd n h a := by
    intro K hK hs' z hz g' hg
    simp only [hasK, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases hya : y.1.2 with _ | _ | _ | _ | _ | _ | _ | _
    all_goals rw [hya] at hz
    all_goals first
      | exact hK _ z hz g' hg
      | (simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
         subst hz
         rw [hya] at hg
         cases hg)
  intro z hz g' hg
  unfold doXpd at hz
  split at hz
  · split_ifs at hz
    · refine hhas _ (hdig _ fun d => ?_) hs z hz g' hg
      split
      · exact fun hs' => heval hs' _
      · exact hret
    · exact hret hs z hz g' hg
  · split_ifs at hz
    · exact hhas _ (hdig _ fun d hs' => heval hs' _) hs z hz g' hg
    · exact hret hs z hz g' hg
  · exact hret hs z hz g' hg

omit [BertieDeps] in
/-- A handle answered by an expand query of the key-schedule game is the expand handle of its
arguments. -/
theorem gks_xpd_hdl (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (n : KSName) (h : GH KSName (ℕ × W) Hs) (d : Hs) :
    ∀ x ∈ ((gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle () gs
      ⟨.key n, .xpd h d⟩).support, ∀ g', x.1.2 = .hdl g' → g' = .xpd n h d := by
  obtain ⟨⟨⟩, ⟨⟩, hs⟩ := gs
  intro x hx g' hg
  replace hx : x ∈ ((OracleAdv.run
      ((hub (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ())
      (doXpd (bI G ks zero a0 u O) n h d) hs).map fun x => (x.1.2, ((), (), x.2))).support :=
    (Set.ext_iff.1 (congrArg PMF.support (gks_xpd (I := bI G ks zero a0 u O)
      (g := cfgReal (bI G ks zero a0 u O)) () hs n h d)) x).1 hx
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact doXpd_hdl hs n h d z hz g' hg

omit [BertieDeps] in
/-- The read of a registered output key of the key-schedule game answers the key. -/
theorem gks_get_tab (s : HSt G ks zero a0 u O) (n : KSName) (g : GH KSName (ℕ × W) Hs)
    (hname : g.name = n) (hO : O n = true) (v : Sec) (hon : Bool)
    (htab : (kp s n).tab g = some (v, hon)) :
    (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ()
        ((), (), none, s) ⟨.key n, .get g⟩ =
      PMF.pure (⟨.key n, .key v hon⟩, ((), (), none, putK s n (kp s n))) := by
  erw [gks_get (I := bI G ks zero a0 u O) (g := cfgReal (bI G ks zero a0 u O)) () _ _ g
    hname (by exact hO),
    hub_key () s _ _ _ (keyStep_get _ _ _ _ _ _ _ g (v, hon) htab), PMF.pure_map]
  rfl

end KeyTables

end CatCrypt.Crypto.TLS.Bertie.HandleHub

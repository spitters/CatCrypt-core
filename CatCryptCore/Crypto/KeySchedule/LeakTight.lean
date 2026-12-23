/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Leak
public import CatCryptCore.Crypto.OracleAdvWP

/-!
# Tightness of the compromise closure

The adversary `leakAdv I S h` registers the handle `h` by the steps of the key-schedule game,
computes the key at `h` from the keys of the revealed names `S`, reads the key at `h` and
accepts when the two agree. In the real game it accepts with probability one; in the game in
which the honest keys of the name of `h` are sampled it accepts with probability at most
`1 / |Sec|`. Revealing `S` and sampling a name computed from `S` is therefore told apart with
advantage at least `1 - 1 / |Sec|` (ePrint 2026/3014 §4, the knowledge set `K(S)`).

## Main definitions

* `getV`, `mkH`, `recompQ`, `leakAdv` — the adversary that computes a key of a name of the
  closure.
* `wfHS`, `recompQR`, `leakAdvR` — the well-formed handles with source steps, the computation
  of a key with a reader of the sources, and the adversary with a setup of the sources.
* `Tight.chainOK` — the keys of a handle and its keying ancestors as the real game derives
  them.

The proofs compute single queries of the game (`Tight.fullO_get`, `Tight.fullO_setBase`,
`Tight.fullO_xtrSalt`, `Tight.fullO_xtrIkm`, `Tight.fullO_xpd`, `Tight.fullO_mac`), then the
registration of a handle (`Tight.mkH_sp`) and the computation from the revealed keys
(`Tight.recompQ_sp`).

## Main results

* `leak_tight_real` — `leakAdv` accepts with probability one in the real game.
* `leak_tight_ideal` — `leakAdv` accepts with probability at most `1 / |Sec|` when the name of
  `h` is sampled.
* `leak_tight` — the advantage of `leakAdv` is at least `1 - 1 / |Sec|`.
-/

@[expose] public section

set_option autoImplicit false
set_option experimental.vcgen true

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource stopAt)
open scoped ENNReal

open CatCrypt.Crypto.OracleAdv (RunSP RunSP.ret RunSP.query RunSP.bind RunSP.mono)
open Std.WP Lean.Order
open CatCrypt.Crypto.OAt (of)

variable {N L SH SQ SA W A Hs Sec : Type}

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

/-! ## The adversary -/

/-- Read the key at `h`. -/
def getV (h : GH N SH A) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec) :=
  .query ⟨.key h.name, .get h⟩ fun a =>
    .ret (match a.2 with
      | .key k _ => some k
      | _ => none)

/-- **Register the handle `h`** by the steps of the game: an honest key at each base handle,
then the extract and expand steps. -/
def mkH (I : KDInst N L SH SQ SA W A Hs Sec) :
    GH N SH A → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Unit
  | .const _ => .ret ()
  | .base n i => .query ⟨.key n, .set (.base n i) true I.zero⟩ fun _ => .ret ()
  | .src _ _ => .ret ()
  | .xtr n h₁ h₂ => (mkH I h₁).bind fun _ => (mkH I h₂).bind fun _ =>
      .query ⟨.key n, .xtr h₁ h₂⟩ fun _ => .ret ()
  | .xpd n h a => (mkH I h).bind fun _ => .query ⟨.key n, .xpd h a⟩ fun _ => .ret ()

/-- **A well-formed handle, with source steps**: `KDInst.wfH` with the extract of a source
from a well-formed salt handle at a source handle of the source name. A source handle is well
formed only in that position. -/
def wfHS (I : KDInst N L SH SQ SA W A Hs Sec) : GH N SH A → Bool
  | .const n => I.G.zeroH n
  | .base n _ => decide (I.G.kind n = .base)
  | .src _ _ => false
  | .xtr n h₁ h₂ =>
    match I.G.kind n with
    | .xtr s i .salt => decide (h₁.name = s) && decide (h₂ = .const i) && wfHS I h₁
    | .xtr s i .ikm => decide (h₁ = .const s) && decide (h₂.name = i) && wfHS I h₂
    | .xtr s i .src =>
      decide (h₁.name = s) && wfHS I h₁ &&
        match h₂ with
        | .src m _ => decide (m = i)
        | _ => false
    | _ => false
  | .xpd n h a =>
    match I.G.kind n with
    | .xpd p => decide (h.name = p) && I.chk n h a && (I.G.lab n).isSome && wfHS I h
    | .mac p => decide (h.name = p) && I.chk n h a && wfHS I h
    | _ => false

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A handle without a source step that is well formed is well formed with source steps. -/
theorem wfHS_of_wfH (I : KDInst N L SH SQ SA W A Hs Sec) (h : GH N SH A)
    (hw : I.wfH h = true) : wfHS I h = true := by
  induction h with
  | const n => simpa [wfHS, KDInst.wfH] using hw
  | base n i => simpa [wfHS, KDInst.wfH] using hw
  | src n s => simp [KDInst.wfH] at hw
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [KDInst.wfH, wfHS] at hw ⊢
    split at hw <;> simp_all
  | xpd n h a ih =>
    simp only [KDInst.wfH, wfHS] at hw ⊢
    split at hw <;> simp_all

/-- **Compute the key at `h` from the revealed keys, with a reader of the sources**: read the
key at a revealed name, take the zero key at a constant handle, apply the derivation function
of the keying parent at an extract or expand step, and run the reader `rd` at the computed
salt for the extract of a source. -/
def recompQR (I : KDInst N L SH SQ SA W A Hs Sec)
    (rd : N → SH → Sec → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (S : N → Bool) :
    GH N SH A → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)
  | .const n => .ret (if I.G.zeroH n then some I.zero else none)
  | .base n i => if S n then getV (.base n i) else .ret none
  | .src _ _ => .ret none
  | .xtr n h₁ h₂ =>
    if S n then getV (.xtr n h₁ h₂) else
      match I.G.kind n with
      | .xtr s _ .salt => (recompQR I rd S h₁).bind fun v => .ret (v.map fun k => I.f s k .xtr)
      | .xtr _ i .ikm => (recompQR I rd S h₂).bind fun v => .ret (v.map fun k => I.f i k .xtr)
      | .xtr _ i .src =>
        match h₂ with
        | .src _ sh => (recompQR I rd S h₁).bind fun v =>
            match v with
            | some k => rd i sh k
            | none => .ret none
        | _ => .ret none
      | _ => .ret none
  | .xpd n h a =>
    if S n then getV (.xpd n h a) else
      match I.G.kind n, I.G.lab n with
      | .xpd p, some l =>
        (recompQR I rd S h).bind fun v => .ret (v.map fun k => I.f p k (.xpd l (I.th a)))
      | .mac p, _ =>
        (recompQR I rd S h).bind fun v => .ret (v.map fun k => I.f p k (.mac (I.th a)))
      | _, _ => .ret none

/-- **Compute the key at `h` from the revealed keys**: `recompQR` with the reader that reads
nothing. -/
def recompQ (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) :
    GH N SH A → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec) :=
  recompQR I (fun _ _ _ => .ret none) S

/-- **The adversary of tightness with a setup of the sources**: `prep` asks the own queries of
the sources and returns the handle `h`; the adversary registers `h`, computes its key with the
reader `rd`, reads the key at `h` and accepts when the two are equal. -/
def leakAdvR (I : KDInst N L SH SQ SA W A Hs Sec)
    (rd : N → SH → Sec → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (S : N → Bool)
    (prep : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (GH N SH A)) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool :=
  prep.bind fun h => (mkH I h).bind fun _ => (recompQR I rd S h).bind fun v =>
    (getV h).bind fun w => .ret (v.isSome && decide (v = w))

/-- **The adversary of tightness at the handle `h`**: `leakAdvR` with the setup that returns
`h` and the reader that reads nothing. -/
def leakAdv (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) (h : GH N SH A) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool :=
  leakAdvR I (fun _ _ _ => .ret none) S (.ret h)

variable [Fintype N]

namespace Tight

/-! ## One query of the hub -/

/-- The key table of the name `n` in a state of the components. -/
def tabs {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (σ : isumState (comp J g)) (n : N) :
    GH N SH A → Option (Sec × Bool) :=
  (σ (.key n)).2.tab

/-- A query of a key package through the hub that has not ended. -/
theorem hubO_key (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (n : N) (q : CQ N L SH SQ W A Hs Sec) :
    hubO J g P (none, σ) ⟨.key n, q⟩ =
      (keyStep (SA := SA) J.u (J.f n) (J.G.dom n) (g.I n) (g.E n) (P n) (σ (.key n)).2 q).map
        fun r => (⟨.key n, r.1⟩, (endA ⟨.key n, r.1⟩,
          Function.update σ (.key n) ((some (), r.2) : Option Unit × KPSt N L SH W A Hs Sec))) := by
  rw [hubO, simOracle_latch_none]
  simp only [isumP, stepP_key, PMF.map_comp]
  generalize σ (Ix.key n) = x
  rcases x with ⟨_ | k, kp⟩
  · simp only [comp, keyPkg, Option.elim, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rfl
  · simp only [Option.elim, PMF.pure_bind, PMF.map_comp, Function.comp_def]
    rfl

/-- A query of the hash through the hub that has not ended. -/
theorem hubO_hash (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (a : A) (hc : g.c = false) :
    hubO J g P (none, σ) ⟨.hash, .hash a⟩ =
      PMF.pure (⟨.hash, .dig (J.th a)⟩, (none,
        Function.update σ .hash ((some (), a :: (σ .hash).2) : Option Unit × List A))) := by
  rw [hubO, simOracle_latch_none]
  simp only [isumP, stepP_hash, lazyStep, PMF.map_comp]
  generalize σ .hash = x
  rcases x with ⟨_ | k, l⟩
  · simp [comp, hashPkg, hc, PMF.pure_map, endA]
    rfl
  · simp only [Option.elim, PMF.pure_bind]
    simp [comp, hashPkg, hc, PMF.pure_map, endA]
    rfl

/-- The key table of `h` at its own name. -/
def look {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (σ : isumState (comp J g))
    (h : GH N SH A) : Option (Sec × Bool) :=
  tabs σ h.name h

/-- The state of the key package of `n` replaced by `kp`. -/
def updK {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (σ : isumState (comp J g)) (n : N)
    (kp : KPSt N L SH W A Hs Sec) : isumState (comp J g) :=
  Function.update σ (.key n) ((some (), kp) : Option Unit × KPSt N L SH W A Hs Sec)

/-- The key `v` with honesty `b` stored and logged at `h`. -/
def kpPut (kp : KPSt N L SH W A Hs Sec) (h : GH N SH A) (v : Sec) (b : Bool) :
    KPSt N L SH W A Hs Sec :=
  { kp with tab := Function.update kp.tab h (some (v, b)), log := kp.log ++ [(h, v, b)] }

/-- The key tables after replacing the state of the key package of `n`. -/
theorem look_updK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (σ : isumState (comp J g))
    (n : N) (kp : KPSt N L SH W A Hs Sec) (h : GH N SH A) :
    look (updK σ n kp) h = if h.name = n then kp.tab h else look σ h := by
  by_cases hn : h.name = n
  · subst hn
    simp only [look, tabs, updK, ite_true]
    grind
  · have hne : (Ix.key h.name : Ix N) ≠ .key n := fun e => hn (Ix.key.inj e)
    simp only [look, tabs, updK, hn, ite_false]
    grind

/-- The key tables after a step of the hash. -/
theorem look_update_hash (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (σ : isumState (comp J g)) (v : Option Unit × List A) (h : GH N SH A) :
    look (Function.update σ .hash v) h = look σ h := by
  have hne : (Ix.key h.name : Ix N) ≠ .hash := fun e => by cases e
  simp only [look, tabs]
  grind

/-- Replacing the state of a key package by itself keeps every key table. -/
theorem look_updK_self (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (σ : isumState (comp J g)) (n : N) (h : GH N SH A) :
    look (updK σ n (σ (.key n)).2) h = look σ h := by
  by_cases hn : h.name = n
  · subst hn
    simp only [look, tabs, updK]
    grind
  · have hne : (Ix.key h.name : Ix N) ≠ .key n := fun e => hn (Ix.key.inj e)
    simp only [look, tabs, updK]
    grind

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- A registration at a pattern that does not act stores and logs the key. -/
theorem regK_put (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec)
    (hp : ∀ hon', patAct p hon hon' = none) :
    regK (SA := SA) p σ h hon k = (.hdl h, kpPut σ h k hon) := by
  unfold regK
  split
  · rfl
  · rename_i hon' _
    simp only [hp hon']
    rfl

/-- A `GET` through the hub that has not ended. -/
theorem hubO_get (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (n : N) (h : GH N SH A) (k : Sec) (b : Bool)
    (hk : tabs σ n h = some (k, b)) :
    hubO J g P (none, σ) ⟨.key n, .get h⟩ =
      PMF.pure (⟨.key n, .key k b⟩, (none, updK σ n (σ (.key n)).2)) := by
  rw [hubO_key]
  simp only [tabs] at hk
  simp [keyStep, hk, PMF.pure_map, endA, updK]

/-- A presence test through the hub that has not ended. -/
theorem hubO_has (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (n : N) (h : GH N SH A) (k : Sec) (b : Bool)
    (hk : tabs σ n h = some (k, b)) :
    hubO J g P (none, σ) ⟨.key n, .has h⟩ =
      PMF.pure (⟨.key n, .hdl h⟩, (none, updK σ n (σ (.key n)).2)) := by
  rw [hubO_key]
  simp only [tabs] at hk
  simp [keyStep, hk, PMF.pure_map, endA, updK]

/-- An evaluation through the hub that has not ended, with real evaluations. -/
theorem hubO_eval (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (n : N) (h : GH N SH A) (x : DIn L W Hs) (k : Sec) (b : Bool)
    (hk : tabs σ n h = some (k, b)) (hd : J.G.dom n x = true) (hE : g.E n = false) :
    hubO J g P (none, σ) ⟨.key n, .eval h x⟩ =
      PMF.pure (⟨.key n, .key (J.f n k x) b⟩, (none, updK σ n (σ (.key n)).2)) := by
  rw [hubO_key]
  simp only [tabs] at hk
  simp [keyStep, hk, hd, hE, PMF.pure_map, endA, updK]

/-- A `SET` at a free handle through the hub that has not ended, at a pattern that does not
act. -/
theorem hubO_set (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (n : N) (h : GH N SH A) (hon : Bool) (v : Sec)
    (hk : tabs σ n h = none) (hp : ∀ hon', patAct (P n) hon hon' = none) :
    hubO J g P (none, σ) ⟨.key n, .set h hon v⟩ =
      (if g.I n && hon then J.u else PMF.pure v).map fun v' =>
        (⟨.key n, .hdl h⟩, (none, updK σ n (kpPut (σ (.key n)).2 h v' hon))) := by
  rw [hubO_key]
  simp only [tabs] at hk
  simp only [keyStep, hk, PMF.map_comp]
  congr 1
  funext v'
  have hr := regK_put (SA := SA) (P n) (σ (.key n)).2 h hon v' hp
  simp only [Function.comp_apply, hr]
  rfl

/-- The key tables after replacing the state of the key package of `n`. -/
theorem tabs_updK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (σ : isumState (comp J g))
    (n m : N) (kp : KPSt N L SH W A Hs Sec) (h : GH N SH A) :
    tabs (updK σ n kp) m h = if m = n then kp.tab h else tabs σ m h := by
  by_cases hn : m = n
  · subst hn
    simp only [tabs, updK, ite_true]
    grind
  · have hne : (Ix.key m : Ix N) ≠ .key n := fun e => hn (Ix.key.inj e)
    simp only [tabs, updK, hn, ite_false]
    grind

/-! ## The programs of the layer against the hub -/

/-- An evaluation of the layer against the hub that has not ended. -/
theorem run_evalK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (v : Sec) (b : Bool)
    (hk : look σ h = some (v, b)) (hd : J.G.dom h.name x = true) (hE : g.E h.name = false) :
    OracleAdv.run (hubO J g P) (evalK h x k) (none, σ) =
      OracleAdv.run (hubO J g P) (k (J.f h.name v x) b)
        (none, updK σ h.name (σ (.key h.name)).2) := by
  simp only [evalK, OracleAdv.run_query]
  rw [hubO_eval J g P σ h.name h x v b hk hd hE, PMF.pure_bind]

/-- A presence test of the layer against the hub that has not ended. -/
theorem run_hasK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) (v : Sec)
    (b : Bool) (hk : look σ h = some (v, b)) :
    OracleAdv.run (hubO J g P) (hasK h k) (none, σ) =
      OracleAdv.run (hubO J g P) k (none, updK σ h.name (σ (.key h.name)).2) := by
  simp only [hasK, OracleAdv.run_query]
  rw [hubO_has J g P σ h.name h v b hk, PMF.pure_bind]

/-- A hash of the layer against the hub that has not ended. -/
theorem run_digK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec)
    (hc : g.c = false) :
    OracleAdv.run (hubO J g P) (digK a k) (none, σ) =
      OracleAdv.run (hubO J g P) (k (J.th a))
        (none, Function.update σ .hash ((some (), a :: (σ .hash).2) : Option Unit × List A)) := by
  simp only [digK, OracleAdv.run_query]
  rw [hubO_hash J g P σ a hc, PMF.pure_bind]

/-- A `SET` of the layer at a free handle against the hub that has not ended. -/
theorem run_setK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (h : GH N SH A) (hon : Bool) (v : Sec)
    (hk : look σ h = none) (hp : ∀ hon', patAct (P h.name) hon hon' = none) :
    OracleAdv.run (hubO J g P) (setK h hon v) (none, σ) =
      (if g.I h.name && hon then J.u else PMF.pure v).map fun v' =>
        (((), (⟨.key h.name, .hdl h⟩ : HA N SH SA A Hs Sec)),
          (none, updK σ h.name (kpPut (σ (.key h.name)).2 h v' hon))) := by
  simp only [setK, fwd, OracleAdv.run_query, OracleAdv.run_ret]
  rw [hubO_set J g P σ h.name h hon v hk hp, PMF.bind_map]
  rfl

/-! ## One query of the game -/

/-- A query that the adversary's interface forwards, answered by the program `Pg` of the
layer. -/
theorem fullO_lay (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : Option Bool × isumState (comp J g)) (d : HQ N L SH SQ W A Hs Sec)
    (Pg : Pg N L SH SQ SA W A Hs Sec) (hout : (outL J).step () d = fwd d)
    (hlay : (layer J allN).step () d = Pg) :
    fullO J g P ((), ((), t)) d =
      (OracleAdv.run (hubO J g P) Pg t).map fun x => (x.1.2, ((), ((), x.2))) := by
  simp only [fullO, OracleAdv.simOracle, OProt.impl, hout, hlay, fwd, OracleAdv.bind,
    OracleAdv.run_query, OracleAdv.run_ret, OracleAdv.run_bind, PMF.map_bind]
  simp only [PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

/-- A key stored at the free handle `hx` of the key package of its name. -/
theorem look_put (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (σ : isumState (comp J g))
    (hx : GH N SH A) (v : Sec) (b : Bool) (h : GH N SH A) :
    look (updK σ hx.name (kpPut (σ (.key hx.name)).2 hx v b)) h =
      if h = hx then some (v, b) else look σ h := by
  rw [look_updK]
  by_cases hh : h = hx
  · subst hh
    simp [kpPut]
  · by_cases hn : h.name = hx.name
    · simp only [hn, ite_true, hh, ite_false, kpPut, look, tabs]
      rw [Function.update_of_ne hh, hn]
    · simp [hn, hh]

omit [DecidableEq W] [DecidableEq Hs] in
/-- An input of a derivation keyed by `p` is in the domain of `p`. -/
theorem dom_of (G : KDGraph N L) (n p : N) (x : DIn L W Hs) (hk : G.keyName n = some p)
    (hx : G.inK n x = true) : G.dom p x = true := by
  simp only [KDGraph.dom, decide_eq_true_eq]
  exact ⟨n, hk, hx⟩

/-- A `GET` of a readable name through the game. -/
theorem fullO_get (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (h : GH N SH A) (k : Sec) (b : Bool)
    (hout : J.G.out h.name = true) (hk : look t h = some (k, b)) :
    fullO J g P ((), ((), (none, t))) ⟨.key h.name, .get h⟩ =
      PMF.pure (⟨.key h.name, .key k b⟩,
        ((), ((), (none, updK t h.name (t (.key h.name)).2)))) := by
  rw [fullO_lay J g P (none, t) _ (fwd _) (by simp [outL, hout]) rfl]
  simp only [fwd, OracleAdv.run_query, OracleAdv.run_ret]
  rw [hubO_get J g P t h.name h k b hk, PMF.pure_bind, PMF.pure_map]

/-- A `SET` of an honest key at a free base handle through the game. -/
theorem fullO_setBase (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (n : N) (i : ℕ) (z : Sec) (hb : J.G.kind n = .base)
    (hk : look t (.base n i) = none) (hp : ∀ hon', patAct (P n) true hon' = none) :
    fullO J g P ((), ((), (none, t))) ⟨.key n, .set (.base n i) true z⟩ =
      (if g.I n then J.u else PMF.pure z).map fun v =>
        (⟨.key n, .hdl (.base n i)⟩,
          ((), ((), (none, updK t (GH.base n i : GH N SH A).name
            (kpPut (t (.key (GH.base n i : GH N SH A).name)).2 (.base n i) v true))))) := by
  rw [fullO_lay J g P (none, t) _ (setK (.base n i) true z) (by simp [outL, hb])
    (by simp only [layer, allN, KDGraph.derived, hb]; rfl)]
  rw [run_setK J g P t (.base n i) true z hk hp, PMF.map_comp, Bool.and_true]
  rfl

/-- The extract step of a name keyed by its salt through the game. -/
theorem fullO_xtrSalt (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (n s i : N) (h₁ : GH N SH A)
    (hkind : J.G.kind n = .xtr s i .salt) (h1n : h₁.name = s) (k₁ : Sec) (b₁ : Bool)
    (hk : look t h₁ = some (k₁, b₁)) (hfr : look t (.xtr n h₁ (.const i)) = none)
    (hE : g.E s = false) (hp : ∀ hon', patAct (P n) b₁ hon' = none) :
    ∃ Φ : Sec → isumState (comp J g),
      fullO J g P ((), ((), (none, t))) ⟨.key n, .xtr h₁ (.const i)⟩ =
        (if g.I n && b₁ then J.u else PMF.pure (J.f s k₁ .xtr)).map
          (fun v => (⟨.key n, .hdl (.xtr n h₁ (.const i))⟩, ((), ((), (none, Φ v))))) ∧
      (∀ v, ∀ h, look (Φ v) h = if h = .xtr n h₁ (.const i) then some (v, b₁) else look t h) ∧
      ∀ v j, Φ v (.src j) = t (.src j) := by
  subst h1n
  have hd : J.G.dom h₁.name (.xtr : DIn L W Hs) = true :=
    dom_of J.G n h₁.name .xtr (by simp [KDGraph.keyName, hkind]) (by simp [KDGraph.inK, hkind])
  have hfr' : look (updK t h₁.name (t (.key h₁.name)).2) (.xtr n h₁ (.const i)) = none := by
    rw [look_updK_self]
    exact hfr
  rw [fullO_lay J g P (none, t) _ (doXtr J n h₁ (.const i)) rfl (by simp [layer, allN])]
  simp only [doXtr, hkind, and_self, ite_true]
  rw [run_evalK J g P t h₁ .xtr _ k₁ b₁ hk hd hE, run_setK J g P _ _ b₁ _ hfr' hp]
  refine ⟨fun v => updK (updK t h₁.name (t (.key h₁.name)).2) (GH.xtr n h₁ (.const i)).name
    (kpPut ((updK t h₁.name (t (.key h₁.name)).2) (.key (GH.xtr n h₁ (.const i)).name)).2
      (.xtr n h₁ (.const i)) v b₁), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h
    rw [look_put, look_updK_self]
  · intro v j
    simp [updK]
    grind

/-- The extract step of a name keyed by its input key material through the game. -/
theorem fullO_xtrIkm (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (n s i : N) (h₂ : GH N SH A)
    (hkind : J.G.kind n = .xtr s i .ikm) (h2n : h₂.name = i) (k₂ : Sec) (b₂ : Bool)
    (hk : look t h₂ = some (k₂, b₂)) (hfr : look t (.xtr n (.const s) h₂) = none)
    (hE : g.E i = false) (hp : ∀ hon', patAct (P n) b₂ hon' = none) :
    ∃ Φ : Sec → isumState (comp J g),
      fullO J g P ((), ((), (none, t))) ⟨.key n, .xtr (.const s) h₂⟩ =
        (if g.I n && b₂ then J.u else PMF.pure (J.f i k₂ .xtr)).map
          (fun v => (⟨.key n, .hdl (.xtr n (.const s) h₂)⟩, ((), ((), (none, Φ v))))) ∧
      (∀ v, ∀ h, look (Φ v) h = if h = .xtr n (.const s) h₂ then some (v, b₂) else look t h) ∧
      ∀ v j, Φ v (.src j) = t (.src j) := by
  subst h2n
  have hd : J.G.dom h₂.name (.xtr : DIn L W Hs) = true :=
    dom_of J.G n h₂.name .xtr (by simp [KDGraph.keyName, hkind]) (by simp [KDGraph.inK, hkind])
  have hfr' : look (updK t h₂.name (t (.key h₂.name)).2) (.xtr n (.const s) h₂) = none := by
    rw [look_updK_self]
    exact hfr
  rw [fullO_lay J g P (none, t) _ (doXtr J n (.const s) h₂) rfl (by simp [layer, allN])]
  simp only [doXtr, hkind, and_self, ite_true]
  rw [run_evalK J g P t h₂ .xtr _ k₂ b₂ hk hd hE, run_setK J g P _ _ b₂ _ hfr' hp]
  refine ⟨fun v => updK (updK t h₂.name (t (.key h₂.name)).2) (GH.xtr n (.const s) h₂).name
    (kpPut ((updK t h₂.name (t (.key h₂.name)).2) (.key (GH.xtr n (.const s) h₂).name)).2
      (.xtr n (.const s) h₂) v b₂), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h
    rw [look_put, look_updK_self]
  · intro v j
    simp [updK]
    grind

/-- The state of the game after the presence test, the hash and the evaluation of an expand
step. -/
def xpdSt {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (t : isumState (comp J g))
    (h : GH N SH A) (a : A) : isumState (comp J g) :=
  let σ₁ := updK t h.name (t (.key h.name)).2
  let σ₂ := Function.update σ₁ .hash ((some (), a :: (σ₁ .hash).2) : Option Unit × List A)
  updK σ₂ h.name (σ₂ (.key h.name)).2

/-- The intermediate state of an expand step keeps every key table. -/
theorem look_xpdSt (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (t : isumState (comp J g))
    (h : GH N SH A) (a : A) (h' : GH N SH A) : look (xpdSt t h a) h' = look t h' := by
  simp only [xpdSt]
  rw [look_updK_self, look_update_hash, look_updK_self]

/-- The expand step of a name with a label through the game. -/
theorem fullO_xpd (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (n p : N) (l : L) (h : GH N SH A) (a : A)
    (hkind : J.G.kind n = .xpd p) (hlab : J.G.lab n = some l) (hn : h.name = p)
    (hchk : J.chk n h a = true) (k : Sec) (b : Bool)
    (hk : look t h = some (k, b)) (hfr : look t (.xpd n h a) = none)
    (hE : g.E p = false) (hc : g.c = false) (hp : ∀ hon', patAct (P n) b hon' = none) :
    ∃ Φ : Sec → isumState (comp J g),
      fullO J g P ((), ((), (none, t))) ⟨.key n, .xpd h a⟩ =
        (if g.I n && b then J.u else PMF.pure (J.f p k (.xpd l (J.th a)))).map
          (fun v => (⟨.key n, .hdl (.xpd n h a)⟩, ((), ((), (none, Φ v))))) ∧
      (∀ v, ∀ h', look (Φ v) h' = if h' = .xpd n h a then some (v, b) else look t h') ∧
      ∀ v j, Φ v (.src j) = t (.src j) := by
  subst hn
  have hd : J.G.dom h.name (.xpd l (J.th a) : DIn L W Hs) = true :=
    dom_of J.G n h.name _ (by simp [KDGraph.keyName, hkind]) (by simp [KDGraph.inK, hkind, hlab])
  have hk' : look (xpdSt t h a) h = some (k, b) := by rw [look_xpdSt]; exact hk
  have hfr' : look (xpdSt t h a) (.xpd n h a) = none := by rw [look_xpdSt]; exact hfr
  rw [fullO_lay J g P (none, t) _ (doXpd J n h a) rfl (by simp [layer, allN])]
  simp only [doXpd, hkind, hchk, and_self, ite_true]
  rw [run_hasK J g P t h _ k b hk, run_digK J g P _ a _ hc]
  simp only [hlab]
  rw [run_evalK J g P _ h _ _ k b (by rw [look_update_hash, look_updK_self]; exact hk) hd hE]
  erw [run_setK J g P (xpdSt t h a) _ b _ hfr' hp]
  refine ⟨fun v => updK (xpdSt t h a) (GH.xpd n h a).name
    (kpPut ((xpdSt t h a) (.key (GH.xpd n h a).name)).2 (.xpd n h a) v b), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h'
    rw [look_put, look_xpdSt]
  · intro v j
    simp [updK, xpdSt]
    grind

/-- The message authentication code step through the game. -/
theorem fullO_mac (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (n p : N) (h : GH N SH A) (a : A)
    (hkind : J.G.kind n = .mac p) (hn : h.name = p)
    (hchk : J.chk n h a = true) (k : Sec) (b : Bool)
    (hk : look t h = some (k, b)) (hfr : look t (.xpd n h a) = none)
    (hE : g.E p = false) (hc : g.c = false) (hp : ∀ hon', patAct (P n) b hon' = none) :
    ∃ Φ : Sec → isumState (comp J g),
      fullO J g P ((), ((), (none, t))) ⟨.key n, .xpd h a⟩ =
        (if g.I n && b then J.u else PMF.pure (J.f p k (.mac (J.th a)))).map
          (fun v => (⟨.key n, .hdl (.xpd n h a)⟩, ((), ((), (none, Φ v))))) ∧
      (∀ v, ∀ h', look (Φ v) h' = if h' = .xpd n h a then some (v, b) else look t h') ∧
      ∀ v j, Φ v (.src j) = t (.src j) := by
  subst hn
  have hd : J.G.dom h.name (.mac (J.th a) : DIn L W Hs) = true :=
    dom_of J.G n h.name _ (by simp [KDGraph.keyName, hkind]) (by simp [KDGraph.inK, hkind])
  have hfr' : look (xpdSt t h a) (.xpd n h a) = none := by rw [look_xpdSt]; exact hfr
  rw [fullO_lay J g P (none, t) _ (doXpd J n h a) rfl (by simp [layer, allN])]
  simp only [doXpd, hkind, hchk, and_self, ite_true]
  rw [run_hasK J g P t h _ k b hk, run_digK J g P _ a _ hc]
  rw [run_evalK J g P _ h _ _ k b (by rw [look_update_hash, look_updK_self]; exact hk) hd hE]
  erw [run_setK J g P (xpdSt t h a) _ b _ hfr' hp]
  refine ⟨fun v => updK (xpdSt t h a) (GH.xpd n h a).name
    (kpPut ((xpdSt t h a) (.key (GH.xpd n h a).name)).2 (.xpd n h a) v b), ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h'
    rw [look_put, look_xpdSt]
  · intro v j
    simp [updK, xpdSt]
    grind

/-- A key read of the layer against the hub that has not ended. -/
theorem run_getK (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (σ : isumState (comp J g)) (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (v : Sec) (b : Bool) (hk : look σ h = some (v, b)) :
    OracleAdv.run (hubO J g P) (getK h k) (none, σ) =
      OracleAdv.run (hubO J g P) (k v b) (none, updK σ h.name (σ (.key h.name)).2) := by
  simp only [getK, OracleAdv.run_query]
  rw [hubO_get J g P σ h.name h v b hk, PMF.pure_bind]

/-- **The source specification**: a readiness predicate for the source handles of the
configuration `g`. `Rdy t i sh F`: in the state `t` the extract of the source `i` at the handle
`sh` answers `sh` as representative and `F salt` as secret, at every salt. The reader `rd`
computes `F`. Steps that leave the source tables unchanged keep `Rdy`. -/
structure SrcSpec (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)) where
  /-- The handle `sh` of the source `i` is ready with the extract function `F`. -/
  Rdy : isumState (comp J g) → N → SH → (Sec → Sec) → Prop
  /-- A state with the same source tables keeps readiness. -/
  keep : ∀ t t' i sh F, Rdy t i sh F → (∀ j, t' (.src j) = t (.src j)) → Rdy t' i sh F
  /-- The extract at a ready handle. -/
  xtr : ∀ (P : N → Pat) t i sh F salt, Rdy t i sh F →
    ∃ (t' : isumState (comp J g)) (b : Bool),
      hubO J g P (none, t) ⟨.src i, .srcXtr sh salt⟩ =
        PMF.pure (⟨.src i, .srcX (some (sh, F salt, b))⟩, (none, t')) ∧
      (∀ h, look t' h = look t h) ∧ ∀ j sh' F', Rdy t j sh' F' → Rdy t' j sh' F'
  /-- The reader computes the extract function. -/
  rd_sp : ∀ (P : N → Pat) t i sh F salt, Rdy t i sh F →
    RunSP (fullO J g P) (rd i sh salt) ((), ((), (none, t))) fun v x =>
      v = some (F salt) ∧ x.2.2.1 = none ∧ (∀ h, look x.2.2.2 h = look t h) ∧
        ∀ j sh' F', Rdy t j sh' F' → Rdy x.2.2.2 j sh' F'

/-- The specification without ready handles. -/
def SrcSpec.none (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)) :
    SrcSpec J g rd where
  Rdy := fun _ _ _ _ => False
  keep := fun _ _ _ _ _ h _ => h.elim
  xtr := fun _ _ _ _ _ _ h => h.elim
  rd_sp := fun _ _ _ _ _ _ h => h.elim

/-- Every source handle below `h` is ready, in the sense of the state-independent predicate
`R`. -/
def srcOK (R : N → SH → (Sec → Sec) → Prop) : GH N SH A → Prop
  | .src i sh => ∃ F, R i sh F
  | .xtr _ h₁ h₂ => srcOK R h₁ ∧ srcOK R h₂
  | .xpd _ h _ => srcOK R h
  | _ => True

/-- **The extract step of a name extracted by a source through the game**, at a ready handle
(the case of `doXtr` that `Tight.fullO_xtrSalt` does not cover). -/
theorem fullO_xtrSrc (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    {rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)}
    (Sp : SrcSpec J g rd) (t : isumState (comp J g)) (n s i : N) (h₁ : GH N SH A) (sh : SH)
    (F : Sec → Sec) (hkind : J.G.kind n = .xtr s i .src) (h1n : h₁.name = s) (k₁ : Sec)
    (b₁ : Bool) (hk : look t h₁ = some (k₁, b₁)) (hR : Sp.Rdy t i sh F)
    (hfr : look t (.xtr n h₁ (.src i sh)) = none) (hp : ∀ b hon', patAct (P n) b hon' = none) :
    ∃ (b : Bool) (Φ : Sec → isumState (comp J g)),
      fullO J g P ((), ((), (none, t))) ⟨.key n, .xtr h₁ (.src i sh)⟩ =
        (if g.I n && (b₁ || b) then J.u else PMF.pure (F k₁)).map
          (fun v => (⟨.key n, .hdl (.xtr n h₁ (.src i sh))⟩, ((), ((), (none, Φ v))))) ∧
      (∀ v h, look (Φ v) h =
        if h = .xtr n h₁ (.src i sh) then some (v, b₁ || b) else look t h) ∧
      ∀ v j sh' F', Sp.Rdy t j sh' F' → Sp.Rdy (Φ v) j sh' F' := by
  subst h1n
  have hsrc : ∀ j, (updK t h₁.name (t (.key h₁.name)).2) (.src j) = t (.src j) := by
    intro j
    simp [updK]
    grind
  have hR' : Sp.Rdy (updK t h₁.name (t (.key h₁.name)).2) i sh F :=
    Sp.keep t _ i sh F hR (hsrc ·)
  obtain ⟨t', b, hO, hl, hr⟩ := Sp.xtr P _ i sh F k₁ hR'
  have hfr' : look t' (.xtr n h₁ (.src i sh)) = none := by
    rw [hl, look_updK_self]
    exact hfr
  rw [fullO_lay J g P (none, t) _ (doXtr J n h₁ (.src i sh)) rfl (by simp [layer, allN])]
  simp only [doXtr, hkind, and_self, ite_true]
  rw [run_getK J g P t h₁ _ k₁ b₁ hk]
  simp only [OracleAdv.run_query]
  rw [hO, PMF.pure_bind]
  simp only []
  rw [run_setK J g P t' _ (b₁ || b) _ hfr' (hp _)]
  refine ⟨b, fun v => updK t' (GH.xtr n h₁ (.src i sh)).name
    (kpPut (t' (.key (GH.xtr n h₁ (.src i sh)).name)).2 (.xtr n h₁ (.src i sh)) v (b₁ || b)),
    ?_, ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h
    rw [look_put, hl, look_updK_self]
  · intro v j sh' F' hj
    have hs : ∀ j, (updK t' (GH.xtr n h₁ (.src i sh)).name
        (kpPut (t' (.key (GH.xtr n h₁ (.src i sh)).name)).2 (.xtr n h₁ (.src i sh)) v
          (b₁ || b))) (.src j) = t' (.src j) := by
      intro j
      simp [updK]
      grind
    exact Sp.keep t' _ j sh' F' (hr j sh' F' (Sp.keep _ _ j sh' F' hj hsrc)) hs

/-! ## Registered handles -/

/-- `g'` is a sub-handle of `h`. -/
def subH (g' : GH N SH A) : GH N SH A → Prop
  | .xtr n h₁ h₂ => g' = .xtr n h₁ h₂ ∨ subH g' h₁ ∨ subH g' h₂
  | .xpd n h a => g' = .xpd n h a ∨ subH g' h
  | .const n => g' = .const n
  | .base n i => g' = .base n i
  | .src n s => g' = .src n s

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A handle is a sub-handle of itself. -/
theorem subH_refl (h : GH N SH A) : subH h h := by
  cases h <;> simp [subH]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A sub-handle is no larger than the handle. -/
theorem subH_size (g' h : GH N SH A) (hs : subH g' h) : sizeOf g' ≤ sizeOf h := by
  induction h with
  | xtr n h₁ h₂ ih₁ ih₂ =>
    rcases hs with rfl | hs | hs
    · exact le_rfl
    · have := ih₁ hs
      simp only [GH.xtr.sizeOf_spec]
      omega
    · have := ih₂ hs
      simp only [GH.xtr.sizeOf_spec]
      omega
  | xpd n h a ih =>
    rcases hs with rfl | hs
    · exact le_rfl
    · have := ih hs
      simp only [GH.xpd.sizeOf_spec]
      omega
  | const n => simp only [subH] at hs; subst hs; exact le_rfl
  | base n i => simp only [subH] at hs; subst hs; exact le_rfl
  | src n s => simp only [subH] at hs; subst hs; exact le_rfl

/-- **The keys of `h` and its keying ancestors as the real game derives them**: a constant
handle holds the zero key, a base handle an honest key, and an extract or expand handle the
derivation function of its keying parent at the parent's key, with the parent's honesty. The
extract of a source `i` at a source handle `sh` holds `F` at the salt key, for an extract
function `F` with `R i sh F`, with the salt's honesty or a dishonest flag. -/
def chainOK (I : KDInst N L SH SQ SA W A Hs Sec) (R : N → SH → (Sec → Sec) → Prop)
    {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (t : isumState (comp J g)) :
    GH N SH A → Prop
  | .const n => I.G.zeroH n = true ∧ look t (.const n) = some (I.zero, false)
  | .base n i => ∃ k, look t (.base n i) = some (k, true)
  | .src _ _ => False
  | .xtr n h₁ h₂ =>
    match I.G.kind n with
    | .xtr s _ .salt => chainOK I R t h₁ ∧
        ∃ k b, look t h₁ = some (k, b) ∧ look t (.xtr n h₁ h₂) = some (I.f s k .xtr, b)
    | .xtr _ i .ikm => chainOK I R t h₂ ∧
        ∃ k b, look t h₂ = some (k, b) ∧ look t (.xtr n h₁ h₂) = some (I.f i k .xtr, b)
    | .xtr _ i .src => chainOK I R t h₁ ∧
        ∃ (sh : SH) (F : Sec → Sec) (k : Sec) (b b' : Bool), h₂ = .src i sh ∧ R i sh F ∧
          look t h₁ = some (k, b) ∧ look t (.xtr n h₁ h₂) = some (F k, b || b')
    | _ => False
  | .xpd n h a =>
    match I.G.kind n, I.G.lab n with
    | .xpd p, some l => chainOK I R t h ∧
        ∃ k b, look t h = some (k, b) ∧ look t (.xpd n h a) = some (I.f p k (.xpd l (I.th a)), b)
    | .mac p, _ => chainOK I R t h ∧
        ∃ k b, look t h = some (k, b) ∧ look t (.xpd n h a) = some (I.f p k (.mac (I.th a)), b)
    | _, _ => False

/-- Every stored key is kept. -/
def Grows {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (t t' : isumState (comp J g)) :
    Prop :=
  ∀ h y, look t h = some y → look t' h = some y

/-- `chainOK` is kept when every stored key is kept. -/
theorem chainOK_mono (I J : KDInst N L SH SQ SA W A Hs Sec) {R : N → SH → (Sec → Sec) → Prop}
    (g : Cfg N) (t t' : isumState (comp J g)) (hg : Grows t t') (h : GH N SH A)
    (hc : chainOK I R t h) : chainOK I R t' h := by
  induction h with
  | const n => exact ⟨hc.1, hg _ _ hc.2⟩
  | base n i => obtain ⟨k, hk⟩ := hc; exact ⟨k, hg _ _ hk⟩
  | src n s => exact hc
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [chainOK] at hc ⊢
    split at hc
    · obtain ⟨h1, k, b, hk, hx⟩ := hc
      exact ⟨ih₁ h1, k, b, hg _ _ hk, hg _ _ hx⟩
    · obtain ⟨h2, k, b, hk, hx⟩ := hc
      exact ⟨ih₂ h2, k, b, hg _ _ hk, hg _ _ hx⟩
    · obtain ⟨h1, sh, F, k, b, b', he, hR, hk, hx⟩ := hc
      exact ⟨ih₁ h1, sh, F, k, b, b', he, hR, hg _ _ hk, hg _ _ hx⟩
    · exact hc
  | xpd n h a ih =>
    simp only [chainOK] at hc ⊢
    split at hc
    · obtain ⟨h1, k, b, hk, hx⟩ := hc
      exact ⟨ih h1, k, b, hg _ _ hk, hg _ _ hx⟩
    · obtain ⟨h1, k, b, hk, hx⟩ := hc
      exact ⟨ih h1, k, b, hg _ _ hk, hg _ _ hx⟩
    · exact hc

/-- A handle with `chainOK` is registered. -/
theorem chainOK_reg (I J : KDInst N L SH SQ SA W A Hs Sec) {R : N → SH → (Sec → Sec) → Prop}
    (g : Cfg N) (t : isumState (comp J g)) (h : GH N SH A) (hc : chainOK I R t h) :
    ∃ k b, look t h = some (k, b) := by
  cases h with
  | const n => exact ⟨_, _, hc.2⟩
  | base n i => obtain ⟨k, hk⟩ := hc; exact ⟨k, true, hk⟩
  | src n s => exact hc.elim
  | xtr n h₁ h₂ =>
    simp only [chainOK] at hc
    split at hc
    · obtain ⟨-, k, b, -, hx⟩ := hc; exact ⟨_, _, hx⟩
    · obtain ⟨-, k, b, -, hx⟩ := hc; exact ⟨_, _, hx⟩
    · obtain ⟨-, sh, F, k, b, b', -, -, -, hx⟩ := hc; exact ⟨_, _, hx⟩
    · exact hc.elim
  | xpd n h a =>
    simp only [chainOK] at hc
    split at hc
    · obtain ⟨-, k, b, -, hx⟩ := hc; exact ⟨_, _, hx⟩
    · obtain ⟨-, k, b, -, hx⟩ := hc; exact ⟨_, _, hx⟩
    · exact hc.elim

/-- A key stored at a free handle keeps every stored key. -/
theorem grows_of_put {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N}
    (t t' : isumState (comp J g)) (hx : GH N SH A) (y : Sec × Bool)
    (hl : ∀ h, look t' h = if h = hx then some y else look t h) (hfr : look t hx = none) :
    Grows t t' := by
  intro h z hz
  rw [hl]
  split_ifs with he
  · subst he
    rw [hfr] at hz
    cases hz
  · exact hz

/-- Keeping every stored key is transitive. -/
theorem Grows.trans {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N}
    {t₁ t₂ t₃ : isumState (comp J g)} (h₁ : Grows t₁ t₂) (h₂ : Grows t₂ t₃) : Grows t₁ t₃ :=
  fun h y hy => h₂ h y (h₁ h y hy)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- An extract handle is not a sub-handle of its salt handle. -/
theorem not_subH_xtr_left (n : N) (h₁ h₂ : GH N SH A) : ¬subH (.xtr n h₁ h₂) h₁ := by
  intro hs
  have := subH_size _ _ hs
  simp only [GH.xtr.sizeOf_spec] at this
  omega

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- An extract handle is not a sub-handle of its input key material handle. -/
theorem not_subH_xtr_right (n : N) (h₁ h₂ : GH N SH A) : ¬subH (.xtr n h₁ h₂) h₂ := by
  intro hs
  have := subH_size _ _ hs
  simp only [GH.xtr.sizeOf_spec] at this
  omega

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- An expand handle is not a sub-handle of its parent handle. -/
theorem not_subH_xpd (n : N) (h : GH N SH A) (a : A) : ¬subH (.xpd n h a) h := by
  intro hs
  have := subH_size _ _ hs
  simp only [GH.xpd.sizeOf_spec] at this
  omega

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A handle without a source step that is well formed has every source handle ready. -/
theorem srcOK_of_wfH (I : KDInst N L SH SQ SA W A Hs Sec) (R : N → SH → (Sec → Sec) → Prop)
    (h : GH N SH A) (hw : I.wfH h = true) : srcOK R h := by
  induction h with
  | const n => trivial
  | base n i => trivial
  | src n s => simp [KDInst.wfH] at hw
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [KDInst.wfH] at hw
    split at hw <;> simp_all [srcOK]
  | xpd n h a ih =>
    simp only [KDInst.wfH] at hw
    split at hw <;> simp_all [srcOK]

/-- **Registration of a well-formed handle.** From a state in which the handles of `h` are
free and the source handles of `h` with an extract function of `R` are ready, `mkH` registers
`h` with the keys of `chainOK`, keeps every stored key and every ready source handle, and
writes only at the handles of `h`, when the names of the derived handles of `h` are not
idealised. -/
theorem mkH_sp (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (hE : ∀ m, g.E m = false) (hc : g.c = false)
    (hPb : ∀ m, I.G.kind m = .base → g.P m = .D)
    (hPd : ∀ m, I.G.derived m = true → g.P m = .Z)
    {rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)}
    (Sp : SrcSpec (I.rev T) g rd) (R : N → SH → (Sec → Sec) → Prop)
    (h : GH N SH A) (hw : wfHS I h = true) (hso : srcOK R h)
    (hI : ∀ g', subH g' h → I.G.derived g'.name = true → g.I g'.name = false)
    (t : isumState (comp (I.rev T) g))
    (hR : ∀ i sh F, R i sh F → Sp.Rdy t i sh F)
    (hfr : ∀ g', subH g' h → (∀ m, g' ≠ .const m) → look t g' = none)
    (hz : ∀ m, I.G.zeroH m = true → look t (.const m) = some (I.zero, false)) :
    RunSP (fullO (I.rev T) g g.P) (mkH I h) ((), ((), (none, t))) fun _ x =>
      x.2.2.1 = none ∧ chainOK I R x.2.2.2 h ∧ Grows t x.2.2.2 ∧
        (∀ g', ¬subH g' h → look x.2.2.2 g' = look t g') ∧
        ∀ i sh F, Sp.Rdy t i sh F → Sp.Rdy x.2.2.2 i sh F := by
  induction h generalizing t with
  | const n =>
    exact RunSP.ret _ _ _ _ ⟨rfl, ⟨hw, hz n hw⟩, fun _ _ h => h, fun _ _ => rfl,
      fun _ _ _ hr => hr⟩
  | base n i =>
    have hb : I.G.kind n = .base := by simpa [wfHS] using hw
    refine RunSP.query _ _ _ _ _ fun y hy => ?_
    rw [fullO_setBase (I.rev T) g g.P t n i I.zero hb (hfr _ (subH_refl _) (by simp))
      (by intro; simp [hPb n hb, patAct]), PMF.mem_support_map_iff] at hy
    obtain ⟨v, -, rfl⟩ := hy
    have hl := look_put (I.rev T) g t (.base n i) v true
    refine RunSP.ret _ _ _ _ ⟨rfl, ⟨v, by rw [hl]; simp⟩,
      grows_of_put _ _ _ _ hl (hfr _ (subH_refl _) (by simp)), fun g' hn => ?_,
      fun _ _ _ hr => Sp.keep _ _ _ _ _ hr fun j => ?_⟩
    · rw [hl]
      split_ifs with he
      · subst he
        exact (hn (subH_refl _)).elim
      · rfl
    · simp only [updK]
      grind
  | src n s => simp [wfHS] at hw
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [wfHS] at hw
    have hdn : I.G.derived n = true := by
      unfold KDGraph.derived
      split <;> simp_all
    have hIn : g.I n = false := hI _ (subH_refl _) hdn
    have hpZ : ∀ b hon', patAct (g.P n) b hon' = none := by simp [hPd n hdn, patAct]
    have hx0 : look t (.xtr n h₁ h₂) = none := hfr _ (subH_refl _) (by simp)
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    swap
    · -- keyed by the input key material
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨rfl, h2n⟩, hw2⟩ := hw
      have hsub : ∀ g', subH g' h₂ → subH g' (.xtr n (.const s) h₂) :=
        fun g' hs => Or.inr (Or.inr hs)
      simp only [mkH, OracleAdv.bind_ret]
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₂ hw2 hso.2
        (fun g' hs => hI g' (hsub g' hs)) t hR (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm, hrd⟩
      simp only at hl hch hg hfrm hrd
      subst hl
      obtain ⟨k₂, b₂, hk₂⟩ := chainOK_reg I _ g t₁ h₂ hch
      have hx : look t₁ (.xtr n (.const s) h₂) = none := by
        rw [hfrm _ (not_subH_xtr_right n _ h₂)]
        exact hx0
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_xtrIkm (I.rev T) g g.P t₁ n s i h₂ hkn h2n k₂ b₂ hk₂ hx
        (hE i) (hpZ b₂)
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn => ?_,
        fun _ _ _ hr => Sp.keep _ _ _ _ _ (hrd _ _ _ hr) (hΦs _)⟩
      · simp only [chainOK, hkn]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h₂ hch, k₂, b₂, hg₁ _ _ hk₂, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn (hsub g' hs))
    · -- keyed by the salt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨h1n, rfl⟩, hw1⟩ := hw
      have hsub : ∀ g', subH g' h₁ → subH g' (.xtr n h₁ (.const i)) :=
        fun g' hs => Or.inr (Or.inl hs)
      simp only [mkH, OracleAdv.bind_ret]
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₁ hw1 hso.1
        (fun g' hs => hI g' (hsub g' hs)) t hR (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm, hrd⟩
      simp only at hl hch hg hfrm hrd
      subst hl
      obtain ⟨k₁, b₁, hk₁⟩ := chainOK_reg I _ g t₁ h₁ hch
      have hx : look t₁ (.xtr n h₁ (.const i)) = none := by
        rw [hfrm _ (not_subH_xtr_left n h₁ _)]
        exact hx0
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_xtrSalt (I.rev T) g g.P t₁ n s i h₁ hkn h1n k₁ b₁ hk₁ hx
        (hE s) (hpZ b₁)
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn => ?_,
        fun _ _ _ hr => Sp.keep _ _ _ _ _ (hrd _ _ _ hr) (hΦs _)⟩
      · simp only [chainOK, hkn]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h₁ hch, k₁, b₁, hg₁ _ _ hk₁, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn (hsub g' hs))
    · -- keyed by a source
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨h1n, hw1⟩, hw2⟩ := hw
      obtain ⟨sh, rfl⟩ : ∃ (sh : SH), h₂ = .src i sh := by
        cases h₂ with
        | src m sh => exact ⟨sh, by simpa using hw2⟩
        | _ => simp at hw2
      obtain ⟨F, hRF⟩ := hso.2
      have hsub : ∀ g', subH g' h₁ → subH g' (.xtr n h₁ (.src i sh)) :=
        fun g' hs => Or.inr (Or.inl hs)
      simp only [mkH, OracleAdv.bind_ret]
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₁ hw1 hso.1
        (fun g' hs => hI g' (hsub g' hs)) t hR (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm, hrd⟩
      simp only at hl hch hg hfrm hrd
      subst hl
      obtain ⟨k₁, b₁, hk₁⟩ := chainOK_reg I _ g t₁ h₁ hch
      have hx : look t₁ (.xtr n h₁ (.src i sh)) = none := by
        rw [hfrm _ (not_subH_xtr_left n h₁ _)]
        exact hx0
      obtain ⟨b, Φ, hΦ, hΦl, hΦr⟩ := fullO_xtrSrc (I.rev T) g g.P Sp t₁ n s i h₁ sh F hkn h1n
        k₁ b₁ hk₁ (hrd _ _ _ (hR _ _ _ hRF)) hx hpZ
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn => ?_,
        fun _ _ _ hr => hΦr _ _ _ _ (hrd _ _ _ hr)⟩
      · simp only [chainOK, hkn]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h₁ hch, sh, F, k₁, b₁, b, rfl, hRF, hg₁ _ _ hk₁,
          by rw [hΦl]; simp⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn (hsub g' hs))
  | xpd n h a ih =>
    simp only [wfHS] at hw
    have hdn : I.G.derived n = true := by
      unfold KDGraph.derived
      split <;> rename_i heq <;> simp [heq] at hw ⊢
    have hIn : g.I n = false := hI _ (subH_refl _) hdn
    have hpZ : ∀ b hon', patAct (g.P n) b hon' = none := by simp [hPd n hdn, patAct]
    have hx0 : look t (.xpd n h a) = none := hfr _ (subH_refl _) (by simp)
    have hsub : ∀ g', subH g' h → subH g' (.xpd n h a) := fun g' hs => Or.inr hs
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, k⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [mkH]
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih hw.2 hso
        (fun g' hs => hI g' (hsub g' hs)) t hR (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm, hrd⟩
      simp only at hl hch hg hfrm hrd
      subst hl
      obtain ⟨k₁, b₁, hk₁⟩ := chainOK_reg I _ g t₁ h hch
      have hx : look t₁ (.xpd n h a) = none := by
        rw [hfrm _ (not_subH_xpd n h a)]
        exact hx0
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
    · -- expand at a label
      obtain ⟨⟨⟨hn, hchk⟩, hls⟩, -⟩ := hw
      obtain ⟨l, hlab⟩ := Option.isSome_iff_exists.1 hls
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_xpd (I.rev T) g g.P t₁ n p l h a hkn hlab hn hchk k₁ b₁ hk₁
        hx (hE p) hc (hpZ b₁)
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn' => ?_,
        fun _ _ _ hr => Sp.keep _ _ _ _ _ (hrd _ _ _ hr) (hΦs _)⟩
      · simp only [chainOK, hkn, hlab]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h hch, k₁, b₁, hg₁ _ _ hk₁, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn' (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn' (hsub g' hs))
    · -- message authentication code
      obtain ⟨⟨hn, hchk⟩, -⟩ := hw
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_mac (I.rev T) g g.P t₁ n p h a hkn hn hchk k₁ b₁ hk₁
        hx (hE p) hc (hpZ b₁)
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn' => ?_,
        fun _ _ _ hr => Sp.keep _ _ _ _ _ (hrd _ _ _ hr) (hΦs _)⟩
      · simp only [chainOK, hkn]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h hch, k₁, b₁, hg₁ _ _ hk₁, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn' (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn' (hsub g' hs))

/-! ## Computing a key from the revealed keys -/

/-- `getV` reads the key stored at a readable handle and keeps every key table and every source
table. -/
theorem getV_sp (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (h : GH N SH A) (k : Sec) (b : Bool)
    (hout : J.G.out h.name = true) (hk : look t h = some (k, b)) :
    RunSP (fullO J g P) (getV h) ((), ((), (none, t))) fun w x =>
      w = some k ∧ x.2.2.1 = none ∧ (∀ h', look x.2.2.2 h' = look t h') ∧
        ∀ j, x.2.2.2 (.src j) = t (.src j) := by
  refine RunSP.query _ _ _ _ _ fun y hy => ?_
  rw [fullO_get J g P t h k b hout hk, PMF.mem_support_pure_iff] at hy
  subst hy
  refine RunSP.ret _ _ _ _ ⟨rfl, rfl, look_updK_self J g t h.name, fun j => ?_⟩
  simp only [updK]
  grind

/-- **`recompQR` computes the key of a handle with `chainOK`** from the keys of the revealed
names and the reader of the sources, when the source handles with an extract function of `R`
are ready, and keeps every key table and every ready source handle. -/
theorem recompQ_sp (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (P : N → Pat) (S : N → Bool) (hout : ∀ m, S m = true → (I.rev T).G.out m = true)
    {rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)}
    (Sp : SrcSpec (I.rev T) g rd) {R : N → SH → (Sec → Sec) → Prop}
    (h : GH N SH A) (hk : I.G.hKnown S h = true) (t : isumState (comp (I.rev T) g))
    (hR : ∀ i sh F, R i sh F → Sp.Rdy t i sh F) (hc : chainOK I R t h) :
    RunSP (fullO (I.rev T) g P) (recompQR I rd S h) ((), ((), (none, t))) fun v x =>
      v = (look t h).map Prod.fst ∧ x.2.2.1 = none ∧ (∀ h', look x.2.2.2 h' = look t h') ∧
        ∀ i sh F, Sp.Rdy t i sh F → Sp.Rdy x.2.2.2 i sh F := by
  induction h generalizing t with
  | const n =>
    obtain ⟨hz, hl⟩ := hc
    exact RunSP.ret _ _ _ _ ⟨by simp [hz, hl], rfl, fun _ => rfl, fun _ _ _ hr => hr⟩
  | base n i =>
    obtain ⟨k, hl⟩ := hc
    simp only [KDGraph.hKnown] at hk
    simp only [recompQR, hk, ite_true]
    refine RunSP.mono _ _ _ _ _ (getV_sp _ g P t _ k true (hout n hk) hl) ?_
    rintro w x ⟨rfl, h2, h3, h4⟩
    exact ⟨by simp [hl], h2, h3, fun _ _ _ hr => Sp.keep _ _ _ _ _ hr h4⟩
  | src n s => exact hc.elim
  | xtr n h₁ h₂ ih₁ ih₂ =>
    obtain ⟨k, b, hl⟩ := chainOK_reg I _ g t _ hc
    by_cases hS : S n = true
    · simp only [recompQR, hS, ite_true]
      refine RunSP.mono _ _ _ _ _ (getV_sp _ g P t _ k b (hout n hS) hl) ?_
      rintro w x ⟨rfl, h2, h3, h4⟩
      exact ⟨by simp [hl], h2, h3, fun _ _ _ hr => Sp.keep _ _ _ _ _ hr h4⟩
    · simp only [Bool.not_eq_true] at hS
      simp only [KDGraph.hKnown, hS, Bool.false_or] at hk
      simp only [recompQR, hS, Bool.false_eq_true, ite_false]
      simp only [chainOK] at hc
      rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
        simp only [hkn] at hk hc ⊢
      · obtain ⟨hc1, k₁, b₁, hk₁, hx⟩ := hc
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₁ hk t hR hc1) ?_)
        rintro v x ⟨rfl, h2, h3, h4⟩
        exact RunSP.ret _ _ _ _ ⟨by simp [hk₁, hx], h2, h3, h4⟩
      · obtain ⟨hc2, k₂, b₂, hk₂, hx⟩ := hc
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₂ hk t hR hc2) ?_)
        rintro v x ⟨rfl, h2, h3, h4⟩
        exact RunSP.ret _ _ _ _ ⟨by simp [hk₂, hx], h2, h3, h4⟩
      · obtain ⟨hc1, sh, F, k₁, b₁, b', rfl, hRF, hk₁, hx⟩ := hc
        simp only [Bool.and_eq_true] at hk
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₁ hk.1 t hR hc1) ?_)
        rintro v ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨rfl, h2, h3, h4⟩
        simp only at h2 h3 h4
        subst h2
        simp only [hk₁, Option.map_some]
        refine RunSP.mono _ _ _ _ _ (Sp.rd_sp P t₁ i sh F k₁ (h4 _ _ _ (hR _ _ _ hRF))) ?_
        rintro w y ⟨rfl, h5, h6, h7⟩
        exact ⟨by simp [hx], h5, fun h' => (h6 h').trans (h3 h'),
          fun _ _ _ hr => h7 _ _ _ (h4 _ _ _ hr)⟩
  | xpd n h a ih =>
    obtain ⟨k, b, hl⟩ := chainOK_reg I _ g t _ hc
    by_cases hS : S n = true
    · simp only [recompQR, hS, ite_true]
      refine RunSP.mono _ _ _ _ _ (getV_sp _ g P t _ k b (hout n hS) hl) ?_
      rintro w x ⟨rfl, h2, h3, h4⟩
      exact ⟨by simp [hl], h2, h3, fun _ _ _ hr => Sp.keep _ _ _ _ _ hr h4⟩
    · simp only [Bool.not_eq_true] at hS
      simp only [KDGraph.hKnown, hS, Bool.false_or] at hk
      simp only [recompQR, hS, Bool.false_eq_true, ite_false]
      simp only [chainOK] at hc
      rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | p | p <;>
        rcases hlb : I.G.lab n with _ | l <;>
        simp only [hkn, hlb] at hc ⊢
      all_goals
        obtain ⟨hc1, k₁, b₁, hk₁, hx⟩ := hc
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih hk t hR hc1) ?_)
        rintro v y ⟨rfl, h2, h3, h4⟩
        exact RunSP.ret _ _ _ _ ⟨by simp [hk₁, hx], h2, h3, h4⟩

/-! ## The real game -/

/-- A run whose every outcome is `true` outputs `true` with probability one. -/
theorem map_fst_true_eq_one {D R S : Type} (O : S → D → PMF (R × S)) (P : OracleAdv D R Bool)
    (s : S) (h : RunSP O P s fun a _ => a = true) :
    ((OracleAdv.run O P s).map Prod.fst) true = 1 := by
  rw [PMF.apply_eq_one_iff]
  ext a
  simp only [PMF.support_map, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h x hx
  · rintro rfl
    obtain ⟨x, hx⟩ := (OracleAdv.run O P s).support_nonempty
    exact ⟨x, hx, h x hx⟩

/-- The initial key tables hold no key at a handle other than a constant handle. -/
theorem look_init_none (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (h : GH N SH A)
    (hh : ∀ m, h ≠ .const m) :
    look (J := J) (g := g) (fun i => (none, (comp J g i).init)) h = none := by
  simp only [look, tabs, comp, keyPkg, kpInit, KDInst.zeroOf]
  split_ifs
  · simp only [Option.bind_some, ite_eq_right_iff]
    intro he
    exact absurd he (hh _)
  · rfl

/-- The initial key tables hold the zero key at the constant handle of a name with one. -/
theorem look_init_const (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (m : N)
    (hz : J.G.zeroH m = true) :
    look (J := J) (g := g) (fun i => (none, (comp J g i).init)) (.const m) =
      some (J.zero, false) := by
  simp [look, tabs, comp, keyPkg, kpInit, KDInst.zeroOf, hz, GH.name]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The real configuration idealises no derived name, evaluates nothing ideally, has a real
hash, pattern `D` at the base names and pattern `Z` at the derived names. -/
theorem cfgReal_facts (I : KDInst N L SH SQ SA W A Hs Sec) :
    (∀ m, (cfgReal I).E m = false) ∧ (cfgReal I).c = false ∧
      (∀ m, I.G.kind m = .base → (cfgReal I).P m = .D) ∧
      (∀ m, I.G.derived m = true → (cfgReal I).P m = .Z) ∧
      (∀ m, I.G.derived m = true → (cfgReal I).I m = false) := by
  refine ⟨fun _ => rfl, rfl, fun m hm => by simp [cfgReal, hm], fun m hm => ?_, fun m hm => ?_⟩
  all_goals
    simp only [KDGraph.derived] at hm
    simp only [cfgReal]
    split <;> simp_all

/-- **The setup returns a handle of the name `m`**: every run of `prep` in the game ends in a
state with the key tables of the initial state, and returns a handle of the name `m` that is
well formed with source steps, computed from the revealed keys `S`, and there is a relation `R`
on source handles, chosen per outcome, that the source handles of the returned handle satisfy
and whose every source handle is ready for `Sp` in the final state. -/
def _root_.CatCrypt.Crypto.KeySchedule.PrepOK {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N}
    (I : KDInst N L SH SQ SA W A Hs Sec)
    {rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)}
    (Sp : SrcSpec J g rd) (S : N → Bool) (m : N)
    (prep : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (GH N SH A)) : Prop :=
  RunSP (fullO J g g.P) prep (initS J g) fun h x =>
    x.2.2.1 = none ∧ h.name = m ∧ wfHS I h = true ∧ I.G.hKnown S h = true ∧
      (∀ h', look x.2.2.2 h' = look (J := J) (g := g) (fun i => (none, (comp J g i).init)) h') ∧
      ∃ (R : N → SH → (Sec → Sec) → Prop),
        srcOK R h ∧ ∀ i sh F, R i sh F → Sp.Rdy x.2.2.2 i sh F

/-- **A key of the closure through source steps is computed with probability one.** In the real
game in which the names of `S` and the name `m` are readable, `leakAdvR` accepts with
probability one, for a setup `prep` that returns a handle of the name `m`. -/
theorem _root_.CatCrypt.Crypto.KeySchedule.leak_tight_real_src
    (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) (m : N)
    (rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (prep : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (GH N SH A))
    (Sp : SrcSpec (I.rev fun x => S x || decide (x = m)) (cfgReal I) rd)
    (hprep : PrepOK I Sp S m prep) :
    (gks (I.rev fun x => S x || decide (x = m)) (cfgReal I)).accept (leakAdvR I rd S prep) =
      1 := by
  obtain ⟨hE, hc, hPb, hPd, hI⟩ := cfgReal_facts I
  have hout : ∀ x, S x = true → (I.rev fun x => S x || decide (x = m)).G.out x = true :=
    fun x hx => by simp [KDInst.rev, hx]
  have hout' : (I.rev fun x => S x || decide (x = m)).G.out m = true := by simp [KDInst.rev]
  rw [gks_eq_gksP, gksP_accept]
  apply map_fst_true_eq_one
  simp only [leakAdvR]
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ hprep ?_)
  rintro h ⟨⟨⟩, ⟨⟩, l, t₀⟩ ⟨hl, hm, hw, hk, hlk, R, hso, hR0⟩
  simp only at hl hlk hR0
  subst hl hm
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I _ (cfgReal I) hE hc hPb hPd
    Sp R h hw hso (fun g' _ hd => hI _ hd) t₀ hR0
    (fun g' _ hg' => by rw [hlk]; exact look_init_none _ _ g' hg')
    (fun x hx => by rw [hlk]; exact look_init_const _ _ x hx)) ?_)
  rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, -, -, hRd⟩
  simp only at hl hch hRd
  subst hl
  obtain ⟨k, b, hkb⟩ := chainOK_reg I _ _ t₁ h hch
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (recompQ_sp I _ (cfgReal I) _ S hout Sp h hk
    t₁ (fun i sh F hr => hRd i sh F (hR0 i sh F hr)) hch) ?_)
  rintro v ⟨⟨⟩, ⟨⟩, l, t₂⟩ ⟨rfl, hl, h3, -⟩
  simp only at hl h3
  subst hl
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _
    (getV_sp _ _ _ t₂ h k b hout' (by rw [h3]; exact hkb)) ?_)
  rintro w x ⟨rfl, -, -, -⟩
  exact RunSP.ret _ _ _ _ (by simp [hkb])

/-- **A key of the closure is computed with probability one.** In the real game in which the
names of `S` and the name of `h` are readable, `leakAdv` accepts with probability one, for a
well-formed handle `h` computed from revealed keys. -/
theorem _root_.CatCrypt.Crypto.KeySchedule.leak_tight_real (I : KDInst N L SH SQ SA W A Hs Sec)
    (S : N → Bool) (h : GH N SH A)
    (hw : I.wfH h = true) (hk : I.G.hKnown S h = true) :
    (gks (I.rev fun m => S m || decide (m = h.name)) (cfgReal I)).accept (leakAdv I S h) = 1 := by
  have hp : PrepOK (J := I.rev fun m => S m || decide (m = h.name)) (g := cfgReal I) I
      (SrcSpec.none _ _ fun _ _ _ => .ret none) S h.name (.ret h) := by
    refine RunSP.ret _ _ _ _ ?_
    simp only [initS]
    exact ⟨trivial, trivial, wfHS_of_wfH I h hw, hk, fun _ => trivial, fun _ _ _ => False,
      srcOK_of_wfH I _ h hw, fun _ _ _ hf => hf.elim⟩
  exact leak_tight_real_src I S h.name (fun _ _ _ => .ret none) (.ret h) (SrcSpec.none _ _ _) hp

/-! ## The game that samples the name of `h` -/

/-- A run whose every outcome is `c` outputs `true` with probability at most `[c]`. -/
theorem map_fst_true_le {D R S : Type} (O : S → D → PMF (R × S)) (P : OracleAdv D R Bool)
    (s : S) (c : Bool) (h : RunSP O P s fun a _ => a = c) :
    ((OracleAdv.run O P s).map Prod.fst) true ≤ if c = true then 1 else 0 := by
  cases c
  · refine le_of_eq ((PMF.apply_eq_zero_iff _ _).2 ?_)
    simp only [PMF.support_map, Set.mem_image, not_exists, not_and]
    intro x hx hx1
    have := h x hx
    simp_all
  · simp only [ite_true]
    exact PMF.coe_le_one _ _

/-- A bound on the output of every continuation bounds the output of the bind. -/
theorem map_fst_true_le_of_bind {D R S α : Type} (O : S → D → PMF (R × S))
    (P : OracleAdv D R α) (f : α → OracleAdv D R Bool) (s : S) (c : ℝ≥0∞)
    (h : RunSP O P s fun a t => ((OracleAdv.run O (f a) t).map Prod.fst) true ≤ c) :
    ((OracleAdv.run O (P.bind f) s).map Prod.fst) true ≤ c := by
  rw [OracleAdv.run_bind, PMF.map_bind, PMF.bind_apply]
  calc ∑' x, (OracleAdv.run O P s) x * ((OracleAdv.run O (f x.1) x.2).map Prod.fst) true
      ≤ ∑' x, (OracleAdv.run O P s) x * c := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ (OracleAdv.run O P s).support
        · gcongr
          exact h x hx
        · simp [(PMF.apply_eq_zero_iff _ _).2 hx]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **A query that samples the value of the continuation's test.** When the query answers by
sampling `v` from `u`, and the continuation then outputs whether `v` is `r`, the output is
`true` with probability at most `u r`. -/
theorem map_fst_true_le_sample {D R S : Type} (O : S → D → PMF (R × S)) (s : S) (d : D)
    (k : R → OracleAdv D R Bool) (u : PMF Sec) (F : Sec → R × S) (hO : O s d = u.map F)
    (r : Sec) (hk : ∀ v, RunSP O (k (F v).1) (F v).2 fun a _ => a = decide (v = r)) :
    ((OracleAdv.run O (.query d k) s).map Prod.fst) true ≤ u r := by
  rw [OracleAdv.run_query, hO, PMF.bind_map, PMF.map_bind, PMF.bind_apply]
  calc ∑' v, u v * ((OracleAdv.run O (k (F v).1) (F v).2).map Prod.fst) true
      ≤ ∑' v, u v * (if decide (v = r) = true then 1 else 0) :=
        tsum_le_tsum fun v => by
          gcongr
          exact map_fst_true_le O _ _ _ (hk v)
    _ = u r := by
        rw [tsum_eq_single r (fun v hv => by simp [hv])]
        simp

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The names of the handles of a handle well formed with source steps are ranked at most as its
name, when the parents of a name are ranked below it. -/
theorem rk_subHS (I : KDInst N L SH SQ SA W A Hs Sec) (rk : N → ℕ)
    (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) (h : GH N SH A) (hw : wfHS I h = true)
    (g' : GH N SH A) (hs : subH g' h) : rk g'.name ≤ rk h.name := by
  induction h with
  | const n => simp only [subH] at hs; subst hs; exact le_rfl
  | base n i => simp only [subH] at hs; subst hs; exact le_rfl
  | src n s => simp only [subH] at hs; subst hs; exact le_rfl
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [wfHS] at hw
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hs' : rk s < rk n := hrk n s (by simp [KDGraph.prnt, hkn])
      have hi' : rk i < rk n := hrk n i (by simp [KDGraph.prnt, hkn])
    · obtain ⟨⟨h1n, rfl⟩, hw1⟩ := hw
      rcases hs with rfl | hs | hs
      · exact le_rfl
      · have := ih₁ hw1 hs
        rw [h1n] at this
        change rk g'.name ≤ rk n
        omega
      · simp only [subH] at hs
        subst hs
        simp only [GH.name]
        omega
    · obtain ⟨⟨rfl, h2n⟩, hw2⟩ := hw
      rcases hs with rfl | hs | hs
      · exact le_rfl
      · simp only [subH] at hs
        subst hs
        simp only [GH.name]
        omega
      · have := ih₂ hw2 hs
        rw [h2n] at this
        change rk g'.name ≤ rk n
        omega
    · obtain ⟨⟨h1n, hw1⟩, hw2⟩ := hw
      rcases hs with rfl | hs | hs
      · exact le_rfl
      · have := ih₁ hw1 hs
        rw [h1n] at this
        change rk g'.name ≤ rk n
        omega
      · cases h₂ with
        | src j sh =>
          simp only [decide_eq_true_eq] at hw2
          simp only [subH] at hs
          subst hs hw2
          change rk j ≤ rk n
          omega
        | _ => simp at hw2
  | xpd n h a ih =>
    simp only [wfHS] at hw
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hp' : rk p < rk n := hrk n p (by simp [KDGraph.prnt, hkn])
    · obtain ⟨⟨⟨hn, -⟩, -⟩, hw1⟩ := hw
      rcases hs with rfl | hs
      · exact le_rfl
      · have := ih hw1 hs
        rw [hn] at this
        change rk g'.name ≤ rk n
        omega
    · obtain ⟨⟨hn, -⟩, hw1⟩ := hw
      rcases hs with rfl | hs
      · exact le_rfl
      · have := ih hw1 hs
        rw [hn] at this
        change rk g'.name ≤ rk n
        omega

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The names of the handles of a well-formed handle are ranked at most as its name, when the
parents of a name are ranked below it. -/
theorem rk_subH (I : KDInst N L SH SQ SA W A Hs Sec) (rk : N → ℕ)
    (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) (h : GH N SH A) (hw : I.wfH h = true)
    (g' : GH N SH A) (hs : subH g' h) : rk g'.name ≤ rk h.name :=
  rk_subHS I rk hrk h (wfHS_of_wfH I h hw) g' hs

/-- A handle with `chainOK` holds an honest key when no name has a constant handle. -/
theorem chainOK_hon (I J : KDInst N L SH SQ SA W A Hs Sec) {R : N → SH → (Sec → Sec) → Prop}
    (g : Cfg N) (t : isumState (comp J g)) (hz : ∀ n, I.G.zeroH n = false) (h : GH N SH A)
    (hc : chainOK I R t h) : ∃ k, look t h = some (k, true) := by
  induction h with
  | const n => exact absurd hc.1 (by simp [hz])
  | base n i => exact hc
  | src n s => exact hc.elim
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [chainOK] at hc
    split at hc
    · obtain ⟨hc1, k, b, hk, hx⟩ := hc
      obtain ⟨k', hk'⟩ := ih₁ hc1
      rw [hk'] at hk
      cases hk
      exact ⟨_, hx⟩
    · obtain ⟨hc2, k, b, hk, hx⟩ := hc
      obtain ⟨k', hk'⟩ := ih₂ hc2
      rw [hk'] at hk
      cases hk
      exact ⟨_, hx⟩
    · obtain ⟨hc1, sh, F, k, b, b', -, -, hk, hx⟩ := hc
      obtain ⟨k', hk'⟩ := ih₁ hc1
      rw [hk'] at hk
      cases hk
      exact ⟨_, by rw [hx, Bool.true_or]⟩
    · exact hc.elim
  | xpd n h a ih =>
    simp only [chainOK] at hc
    split at hc
    · obtain ⟨hc1, k, b, hk, hx⟩ := hc
      obtain ⟨k', hk'⟩ := ih hc1
      rw [hk'] at hk
      cases hk
      exact ⟨_, hx⟩
    · obtain ⟨hc1, k, b, hk, hx⟩ := hc
      obtain ⟨k', hk'⟩ := ih hc1
      rw [hk'] at hk
      cases hk
      exact ⟨_, hx⟩
    · exact hc.elim

/-- **The last step of `leakAdvR` in a game that samples the key at `h`**, with source steps.
The query `d` registers `h` with a key sampled from `I.u`; `recompQR` computes the key at the
keying parent `hp` and continues with `G`, which yields `F` of that key, and the adversary
accepts only when the sampled key is that value. -/
theorem leakAdv_tail_leR (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (S : N → Bool)
    {rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)}
    (Sp : SrcSpec (I.rev T) g rd) {R : N → SH → (Sec → Sec) → Prop}
    (h hp : GH N SH A) (hout : ∀ m, S m = true → (I.rev T).G.out m = true)
    (hout' : (I.rev T).G.out h.name = true) (F : Sec → Sec)
    (G : Option Sec → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (hrec : recompQR I rd S h = (recompQR I rd S hp).bind G)
    (hG : ∀ k (t : isumState (comp (I.rev T) g)), (∀ i sh F', R i sh F' → Sp.Rdy t i sh F') →
      RunSP (fullO (I.rev T) g g.P) (G (some k)) ((), ((), (none, t))) fun v x =>
        v = some (F k) ∧ x.2.2.1 = none ∧ ∀ h', look x.2.2.2 h' = look t h')
    (hk : I.G.hKnown S hp = true) (t₁ : isumState (comp (I.rev T) g))
    (hR₁ : ∀ i sh F', R i sh F' → Sp.Rdy t₁ i sh F') (hch : chainOK I R t₁ hp)
    (k₁ : Sec) (b₁ : Bool) (hk₁ : look t₁ hp = some (k₁, b₁)) (hne : hp ≠ h)
    (d : HQ N L SH SQ W A Hs Sec) (a : HA N SH SA A Hs Sec)
    (Φ : Sec → isumState (comp (I.rev T) g))
    (hO : fullO (I.rev T) g g.P ((), ((), (none, t₁))) d =
      I.u.map fun v => (a, ((), ((), (none, Φ v)))))
    (hΦl : ∀ v h', look (Φ v) h' = if h' = h then some (v, true) else look t₁ h')
    (hΦR : ∀ v i sh F', Sp.Rdy t₁ i sh F' → Sp.Rdy (Φ v) i sh F')
    (hfr : look t₁ h = none) :
    ((OracleAdv.run (fullO (I.rev T) g g.P) (.query d fun _ => (recompQR I rd S h).bind fun v =>
        (getV h).bind fun w => .ret (v.isSome && decide (v = w))) ((), ((), (none, t₁)))).map
          Prod.fst) true ≤ I.u (F k₁) := by
  refine map_fst_true_le_sample _ _ d _ I.u _ hO (F k₁) fun v => ?_
  rw [hrec, OracleAdv.bind_assoc]
  have hg : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hfr
  have hRv : ∀ i sh F', R i sh F' → Sp.Rdy (Φ v) i sh F' := fun i sh F' hr =>
    hΦR v i sh F' (hR₁ i sh F' hr)
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (recompQ_sp I T g g.P S hout Sp hp hk (Φ v)
    hRv (chainOK_mono I _ g _ _ hg hp hch)) ?_)
  rintro v' ⟨⟨⟩, ⟨⟩, l, t₂⟩ ⟨rfl, hl, h3, h4⟩
  simp only at hl h3 h4
  subst hl
  have hv' : (look (Φ v) hp).map Prod.fst = some k₁ := by simp [hΦl, hne, hk₁]
  rw [hv']
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _
    (hG k₁ t₂ fun i sh F' hr => h4 i sh F' (hRv i sh F' hr)) ?_)
  rintro v'' ⟨⟨⟩, ⟨⟩, l, t₃⟩ ⟨rfl, hl, h5⟩
  simp only at hl h5
  subst hl
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (getV_sp _ g g.P t₃ h v true hout'
    (by rw [h5, h3, hΦl]; simp)) ?_)
  rintro w x ⟨rfl, -, -, -⟩
  refine RunSP.ret _ _ _ _ ?_
  simp only [Option.isSome_some, Bool.true_and, Option.some.injEq]
  grind

/-- **The last step of `leakAdv` in a game that samples the key at `h`.** The query `d`
registers `h` with a key sampled from `I.u`; `recompQ` computes `F` of the key at the keying
parent `hp`, and `leakAdv` accepts only when the sampled key is that value. -/
theorem leakAdv_tail_le (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (S : N → Bool)
    (h hp : GH N SH A) (hout : ∀ m, S m = true → (I.rev T).G.out m = true)
    (hout' : (I.rev T).G.out h.name = true) (F : Sec → Sec)
    (hrec : recompQ I S h = (recompQ I S hp).bind fun v => .ret (v.map F))
    (hk : I.G.hKnown S hp = true) (t₁ : isumState (comp (I.rev T) g))
    (hch : chainOK I (fun _ _ _ => False) t₁ hp)
    (k₁ : Sec) (b₁ : Bool) (hk₁ : look t₁ hp = some (k₁, b₁)) (hne : hp ≠ h)
    (d : HQ N L SH SQ W A Hs Sec) (a : HA N SH SA A Hs Sec)
    (Φ : Sec → isumState (comp (I.rev T) g))
    (hO : fullO (I.rev T) g g.P ((), ((), (none, t₁))) d =
      I.u.map fun v => (a, ((), ((), (none, Φ v)))))
    (hΦl : ∀ v h', look (Φ v) h' = if h' = h then some (v, true) else look t₁ h')
    (hfr : look t₁ h = none) :
    ((OracleAdv.run (fullO (I.rev T) g g.P) (.query d fun _ => (recompQ I S h).bind fun v =>
        (getV h).bind fun w => .ret (v.isSome && decide (v = w))) ((), ((), (none, t₁)))).map
          Prod.fst) true ≤ I.u (F k₁) := by
  exact leakAdv_tail_leR I T g S (SrcSpec.none _ _ fun _ _ _ => .ret none) h hp hout hout' F
    (fun v => .ret (v.map F)) hrec (fun k t _ => RunSP.ret _ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩) hk t₁
    (fun _ _ _ hf => hf.elim) hch k₁ b₁ hk₁ hne d a Φ hO hΦl (fun _ _ _ _ hf => hf.elim) hfr

/-- **The game step that samples the key at `h`, after the registration of its keying parent
`hp`.** Registering `hp`, issuing the query `d` that samples the key at `h`, and comparing the
key that `recompQR` computes with the key at `h` accepts with probability at most `c`, when
every value of `I.u` has probability at most `c`. -/
theorem leakAdvR_step_le (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (hE : ∀ m, g.E m = false) (hc : g.c = false) (hPb : ∀ m, I.G.kind m = .base → g.P m = .D)
    (hPd : ∀ m, I.G.derived m = true → g.P m = .Z)
    {rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)}
    (Sp : SrcSpec (I.rev T) g rd) (R : N → SH → (Sec → Sec) → Prop) (S : N → Bool)
    (h hp : GH N SH A) (hout : ∀ m, S m = true → (I.rev T).G.out m = true)
    (hout' : (I.rev T).G.out h.name = true) (hw : wfHS I hp = true) (hso : srcOK R hp)
    (hI : ∀ g', subH g' hp → I.G.derived g'.name = true → g.I g'.name = false)
    (hz : ∀ n, I.G.zeroH n = false) (t₀ : isumState (comp (I.rev T) g))
    (hR0 : ∀ i sh F, R i sh F → Sp.Rdy t₀ i sh F)
    (hfr0 : ∀ g', subH g' hp → (∀ m, g' ≠ .const m) → look t₀ g' = none)
    (hfrh : look t₀ h = none) (hsub : ¬subH h hp) (hk : I.G.hKnown S hp = true)
    (F : Sec → Sec)
    (G : Option Sec → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (hrec : recompQR I rd S h = (recompQR I rd S hp).bind G)
    {d : HQ N L SH SQ W A Hs Sec}
    (hmk : mkH I h = (mkH I hp).bind fun _ => .query d fun _ => .ret ())
    (hG : ∀ k (t : isumState (comp (I.rev T) g)), (∀ i sh F', R i sh F' → Sp.Rdy t i sh F') →
      RunSP (fullO (I.rev T) g g.P) (G (some k)) ((), ((), (none, t))) fun v x =>
        v = some (F k) ∧ x.2.2.1 = none ∧ ∀ h', look x.2.2.2 h' = look t h')
    (a : HA N SH SA A Hs Sec) (c : ℝ≥0∞) (hur : ∀ r, I.u r ≤ c)
    (hstep : ∀ (t₁ : isumState (comp (I.rev T) g)) (k₁ : Sec), look t₁ hp = some (k₁, true) →
      look t₁ h = none → (∀ i sh F', R i sh F' → Sp.Rdy t₁ i sh F') →
      ∃ Φ : Sec → isumState (comp (I.rev T) g),
        fullO (I.rev T) g g.P ((), ((), (none, t₁))) d =
          I.u.map (fun v => (a, ((), ((), (none, Φ v))))) ∧
        (∀ v h', look (Φ v) h' = if h' = h then some (v, true) else look t₁ h') ∧
        ∀ v i sh F', Sp.Rdy t₁ i sh F' → Sp.Rdy (Φ v) i sh F') :
    ((OracleAdv.run (fullO (I.rev T) g g.P) ((mkH I h).bind fun _ =>
        (recompQR I rd S h).bind fun v => (getV h).bind fun w => .ret (v.isSome && decide (v = w)))
          ((), ((), (none, t₀)))).map Prod.fst) true ≤ c := by
  have hne : hp ≠ h := fun he => hsub (he ▸ subH_refl hp)
  rw [hmk, OracleAdv.bind_assoc]
  refine map_fst_true_le_of_bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I T g hE hc hPb hPd Sp R
    hp hw hso hI t₀ hR0 hfr0 (fun m hm => by simp [hz] at hm)) ?_)
  rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, -, hfrm, hRd⟩
  simp only at hl hch hfrm hRd
  subst hl
  obtain ⟨k₁, hk₁⟩ := chainOK_hon I _ _ t₁ hz hp hch
  have hx : look t₁ h = none := by rw [hfrm _ hsub]; exact hfrh
  have hR₁ : ∀ i sh F', R i sh F' → Sp.Rdy t₁ i sh F' := fun i sh F' hr =>
    hRd i sh F' (hR0 i sh F' hr)
  obtain ⟨Φ, hΦ, hΦl, hΦR⟩ := hstep t₁ k₁ hk₁ hx hR₁
  exact (leakAdv_tail_leR I T g S Sp h hp hout hout' F G hrec hG hk t₁ hR₁ hch k₁ true hk₁ hne
    d a Φ hΦ hΦl hΦR hx).trans (hur _)

/-- **A game that samples a name of the closure through source steps is told apart.** When the
honest keys of the name `m` of the handle that `prep` returns are sampled, `leakAdvR` accepts
with probability at most `1 / |Sec|`. -/
theorem _root_.CatCrypt.Crypto.KeySchedule.leak_tight_ideal_src [Fintype Sec] [Nonempty Sec]
    (I : KDInst N L SH SQ SA W A Hs Sec)
    (hu : I.u = PMF.uniformFintype Sec) (S : N → Bool) (m : N)
    (rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (prep : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (GH N SH A))
    (Sp : SrcSpec (I.rev fun x => S x || decide (x = m)) ((cfgReal I).idl (isN m)) rd)
    (hprep : PrepOK I Sp S m prep) (hS : S m = false) (hd : I.G.derived m = true)
    (hz : ∀ n, I.G.zeroH n = false) (rk : N → ℕ) (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) :
    (gks (I.rev fun x => S x || decide (x = m)) ((cfgReal I).idl (isN m))).accept
      (leakAdvR I rd S prep) ≤ (Fintype.card Sec : ℝ≥0∞)⁻¹ := by
  obtain ⟨hE, hc, hPb, hPd, hI⟩ := cfgReal_facts I
  have hur : ∀ r, I.u r ≤ (Fintype.card Sec : ℝ≥0∞)⁻¹ := fun r => by
    rw [hu, PMF.uniformFintype_apply]
  have hout : ∀ x, S x = true → (I.rev fun x => S x || decide (x = m)).G.out x = true :=
    fun x hx => by simp [KDInst.rev, hx]
  have hout' : (I.rev fun x => S x || decide (x = m)).G.out m = true := by simp [KDInst.rev]
  have hIr : ∀ hp : GH N SH A, wfHS I hp = true → rk hp.name < rk m → ∀ g', subH g' hp →
      I.G.derived g'.name = true → ((cfgReal I).idl (isN m)).I g'.name = false := by
    intro hp hw hlt g' hs hdg
    have := rk_subHS I rk hrk hp hw g' hs
    rw [show ((cfgReal I).idl (isN m)).I g'.name = ((cfgReal I).I g'.name || decide (g'.name = m))
      from rfl, hI _ hdg, Bool.false_or, decide_eq_false_iff_not]
    intro he
    rw [he] at this
    omega
  rw [gks_eq_gksP, gksP_accept]
  simp only [leakAdvR]
  refine map_fst_true_le_of_bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ hprep ?_)
  rintro h ⟨⟨⟩, ⟨⟩, l, t₀⟩ ⟨hl, hm, hw, hk, hlk, R, hso, hR0⟩
  simp only at hl hlk hR0
  subst hl
  have hfr0 : ∀ g' : GH N SH A, (∀ n, g' ≠ .const n) → look t₀ g' = none := fun g' hg => by
    rw [hlk]; exact look_init_none _ _ g' hg
  cases h with
  | const n => simp [wfHS, hz] at hw
  | base n i =>
    simp only [GH.name] at hm
    subst hm
    simp only [wfHS, decide_eq_true_eq] at hw
    simp [KDGraph.derived, hw] at hd
  | src n s => simp [wfHS] at hw
  | xtr n h₁ h₂ =>
    simp only [GH.name] at hm
    subst hm
    simp only [KDGraph.hKnown, hS, Bool.false_or] at hk
    simp only [wfHS] at hw
    have hgn : ((cfgReal I).idl (isN n)).I n = true := by simp [Cfg.idl, isN]
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw hk
    · -- keyed by the salt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨h1n, rfl⟩, hw1⟩ := hw
      refine leakAdvR_step_le I _ ((cfgReal I).idl (isN n)) hE hc hPb hPd Sp R S
        (.xtr n h₁ (.const i)) h₁ hout hout' hw1 hso.1
        (hIr h₁ hw1 (by rw [h1n]; exact hrk n s (by simp [KDGraph.prnt, hkn]))) hz t₀ hR0
        (fun g' _ hg => hfr0 g' hg) (hfr0 _ (by simp)) (not_subH_xtr_left n h₁ _) hk
        (fun k => I.f s k .xtr) (fun v => .ret (v.map fun k => I.f s k .xtr))
        (by simp [recompQR, hS, hkn]) rfl
        (fun k t _ => RunSP.ret _ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩)
        ⟨.key n, .hdl (.xtr n h₁ (.const i))⟩ _ hur ?_
      intro t₁ k₁ hk₁ hx _
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_xtrSalt _ _ ((cfgReal I).idl (isN n)).P t₁ n s i h₁ hkn
        h1n k₁ true hk₁ hx (hE s) (by intro; simp [Cfg.idl, hPd n hd, patAct])
      simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
      exact ⟨Φ, hΦ, hΦl, fun v _ _ _ hr => Sp.keep _ _ _ _ _ hr (hΦs v)⟩
    · -- keyed by the input key material
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨rfl, h2n⟩, hw2⟩ := hw
      refine leakAdvR_step_le I _ ((cfgReal I).idl (isN n)) hE hc hPb hPd Sp R S
        (.xtr n (.const s) h₂) h₂ hout hout' hw2 hso.2
        (hIr h₂ hw2 (by rw [h2n]; exact hrk n i (by simp [KDGraph.prnt, hkn]))) hz t₀ hR0
        (fun g' _ hg => hfr0 g' hg) (hfr0 _ (by simp)) (not_subH_xtr_right n _ h₂) hk
        (fun k => I.f i k .xtr) (fun v => .ret (v.map fun k => I.f i k .xtr))
        (by simp [recompQR, hS, hkn]) rfl
        (fun k t _ => RunSP.ret _ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩)
        ⟨.key n, .hdl (.xtr n (.const s) h₂)⟩ _ hur ?_
      intro t₁ k₂ hk₂ hx _
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_xtrIkm _ _ ((cfgReal I).idl (isN n)).P t₁ n s i h₂ hkn
        h2n k₂ true hk₂ hx (hE i) (by intro; simp [Cfg.idl, hPd n hd, patAct])
      simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
      exact ⟨Φ, hΦ, hΦl, fun v _ _ _ hr => Sp.keep _ _ _ _ _ hr (hΦs v)⟩
    · -- keyed by the salt, with a source as input key material
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw hk
      obtain ⟨⟨h1n, hw1⟩, hw2⟩ := hw
      cases h₂ with
      | src i' sh =>
        simp only [decide_eq_true_eq] at hw2
        subst hw2
        obtain ⟨F, hF⟩ := hso.2
        refine leakAdvR_step_le I _ ((cfgReal I).idl (isN n)) hE hc hPb hPd Sp R S
          (.xtr n h₁ (.src i' sh)) h₁ hout hout' hw1 hso.1
          (hIr h₁ hw1 (by rw [h1n]; exact hrk n s (by simp [KDGraph.prnt, hkn]))) hz t₀ hR0
          (fun g' _ hg => hfr0 g' hg) (hfr0 _ (by simp)) (not_subH_xtr_left n h₁ _) hk.1 F
          (fun v => match v with
            | some k => rd i' sh k
            | none => .ret none)
          (by simp [recompQR, hS, hkn]) rfl
          (fun k t hRt => RunSP.mono _ _ _ _ _ (Sp.rd_sp _ t i' sh F k (hRt i' sh F hF))
            fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1⟩)
          ⟨.key n, .hdl (.xtr n h₁ (.src i' sh))⟩ _ hur ?_
        intro t₁ k₁ hk₁ hx hRt
        obtain ⟨b, Φ, hΦ, hΦl, hΦR⟩ := fullO_xtrSrc _ _ ((cfgReal I).idl (isN n)).P Sp t₁ n s i'
          h₁ sh F hkn h1n k₁ true hk₁ (hRt i' sh F hF) hx
          (by intro _ _; simp [Cfg.idl, hPd n hd, patAct])
        simp only [hgn, Bool.true_or, Bool.and_self, ↓reduceIte] at hΦ hΦl
        exact ⟨Φ, hΦ, hΦl, hΦR⟩
      | _ => simp at hw2
  | xpd n hp a =>
    simp only [GH.name] at hm
    subst hm
    simp only [KDGraph.hKnown, hS, Bool.false_or] at hk
    simp only [wfHS] at hw
    have hgn : ((cfgReal I).idl (isN n)).I n = true := by simp [Cfg.idl, isN]
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hpn : rk p < rk n := hrk n p (by simp [KDGraph.prnt, hkn])
    · -- expand at a label
      obtain ⟨⟨⟨hn, hchk⟩, hls⟩, hw1⟩ := hw
      obtain ⟨l, hlab⟩ := Option.isSome_iff_exists.1 hls
      refine leakAdvR_step_le I _ ((cfgReal I).idl (isN n)) hE hc hPb hPd Sp R S
        (.xpd n hp a) hp hout hout' hw1 hso
        (hIr hp hw1 (by rw [hn]; exact hpn)) hz t₀ hR0
        (fun g' _ hg => hfr0 g' hg) (hfr0 _ (by simp)) (not_subH_xpd n hp a) hk
        (fun k => I.f p k (.xpd l (I.th a)))
        (fun v => .ret (v.map fun k => I.f p k (.xpd l (I.th a))))
        (by simp [recompQR, hS, hkn, hlab]) rfl
        (fun k t _ => RunSP.ret _ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩)
        ⟨.key n, .hdl (.xpd n hp a)⟩ _ hur ?_
      intro t₁ k₁ hk₁ hx _
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_xpd _ _ ((cfgReal I).idl (isN n)).P t₁ n p l hp a hkn
        hlab hn hchk k₁ true hk₁ hx (hE p) hc (by intro; simp [Cfg.idl, hPd n hd, patAct])
      simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
      exact ⟨Φ, hΦ, hΦl, fun v _ _ _ hr => Sp.keep _ _ _ _ _ hr (hΦs v)⟩
    · -- message authentication code
      obtain ⟨⟨hn, hchk⟩, hw1⟩ := hw
      refine leakAdvR_step_le I _ ((cfgReal I).idl (isN n)) hE hc hPb hPd Sp R S
        (.xpd n hp a) hp hout hout' hw1 hso
        (hIr hp hw1 (by rw [hn]; exact hpn)) hz t₀ hR0
        (fun g' _ hg => hfr0 g' hg) (hfr0 _ (by simp)) (not_subH_xpd n hp a) hk
        (fun k => I.f p k (.mac (I.th a)))
        (fun v => .ret (v.map fun k => I.f p k (.mac (I.th a))))
        (by simp [recompQR, hS, hkn]) rfl
        (fun k t _ => RunSP.ret _ _ _ _ ⟨rfl, rfl, fun _ => rfl⟩)
        ⟨.key n, .hdl (.xpd n hp a)⟩ _ hur ?_
      intro t₁ k₁ hk₁ hx _
      obtain ⟨Φ, hΦ, hΦl, hΦs⟩ := fullO_mac _ _ ((cfgReal I).idl (isN n)).P t₁ n p hp a hkn
        hn hchk k₁ true hk₁ hx (hE p) hc (by intro; simp [Cfg.idl, hPd n hd, patAct])
      simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
      exact ⟨Φ, hΦ, hΦl, fun v _ _ _ hr => Sp.keep _ _ _ _ _ hr (hΦs v)⟩

/-- **A game that samples a name of the closure is told apart.** When the honest keys of the
name of `h` are sampled, the key at `h` is uniform and independent of the revealed keys, so
`leakAdv` accepts with probability at most `1 / |Sec|`. The names are ranked by `rk` (the graph
is acyclic), the name of `h` is derived and not revealed, and no name has a constant handle, so
the keying root of `h` is a base handle with an honest key. -/
theorem _root_.CatCrypt.Crypto.KeySchedule.leak_tight_ideal [Fintype Sec] [Nonempty Sec]
    (I : KDInst N L SH SQ SA W A Hs Sec)
    (hu : I.u = PMF.uniformFintype Sec) (S : N → Bool) (h : GH N SH A)
    (hw : I.wfH h = true) (hk : I.G.hKnown S h = true) (hS : S h.name = false)
    (hd : I.G.derived h.name = true) (hz : ∀ n, I.G.zeroH n = false)
    (rk : N → ℕ) (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) :
    (gks (I.rev fun m => S m || decide (m = h.name))
      ((cfgReal I).idl (isN h.name))).accept (leakAdv I S h) ≤ (Fintype.card Sec : ℝ≥0∞)⁻¹ := by
  have hp : PrepOK (J := I.rev fun m => S m || decide (m = h.name))
      (g := (cfgReal I).idl (isN h.name)) I
      (SrcSpec.none _ _ fun _ _ _ => .ret none) S h.name (.ret h) := by
    refine RunSP.ret _ _ _ _ ?_
    simp only [initS]
    exact ⟨trivial, trivial, wfHS_of_wfH I h hw, hk, fun _ => trivial, fun _ _ _ => False,
      srcOK_of_wfH I _ h hw, fun _ _ _ hf => hf.elim⟩
  exact leak_tight_ideal_src I hu S h.name (fun _ _ _ => .ret none) (.ret h)
    (SrcSpec.none _ _ _) hp hS hd hz rk hrk

end Tight

/-- **Tightness of the closure**: revealing `S` and sampling a name computed from `S` is told
apart from the real game with advantage at least `1 - 1 / |Sec|`, by the adversary `leakAdv`. -/
theorem leak_tight [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (hu : I.u = PMF.uniformFintype Sec) (S : N → Bool) (h : GH N SH A)
    (hw : I.wfH h = true) (hk : I.G.hKnown S h = true) (hS : S h.name = false)
    (hd : I.G.derived h.name = true) (hz : ∀ n, I.G.zeroH n = false)
    (rk : N → ℕ) (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) :
    1 - (Fintype.card Sec : ℝ≥0∞)⁻¹ ≤
      KeyedGame.advantage (gks (I.rev fun m => S m || decide (m = h.name)) (cfgReal I))
        (gks (I.rev fun m => S m || decide (m = h.name)) ((cfgReal I).idl (isN h.name)))
        (leakAdv I S h) := by
  have h1 := leak_tight_real I S h hw hk
  have h2 := leak_tight_ideal I hu S h hw hk hS hd hz rk hrk
  unfold KeyedGame.advantage
  rw [h1]
  exact (tsub_le_tsub_left h2 1).trans le_sup_left

/-- **Tightness of the closure through source steps**: revealing `S` and sampling the name `m`
of the handle that the setup `prep` returns is told apart from the real game with advantage at
least `1 - 1 / |Sec|`, by the adversary `leakAdvR` with the reader `rd` of the sources. -/
theorem leak_tight_src [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (hu : I.u = PMF.uniformFintype Sec) (S : N → Bool) (m : N)
    (rd : N → SH → Sec →
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec))
    (prep : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (GH N SH A))
    (Sp : Tight.SrcSpec (I.rev fun x => S x || decide (x = m)) (cfgReal I) rd)
    (Sp' : Tight.SrcSpec (I.rev fun x => S x || decide (x = m)) ((cfgReal I).idl (isN m)) rd)
    (hprep : PrepOK I Sp S m prep) (hprep' : PrepOK I Sp' S m prep)
    (hS : S m = false) (hd : I.G.derived m = true) (hz : ∀ n, I.G.zeroH n = false)
    (rk : N → ℕ) (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) :
    1 - (Fintype.card Sec : ℝ≥0∞)⁻¹ ≤
      KeyedGame.advantage (gks (I.rev fun x => S x || decide (x = m)) (cfgReal I))
        (gks (I.rev fun x => S x || decide (x = m)) ((cfgReal I).idl (isN m)))
        (leakAdvR I rd S prep) := by
  have h1 := leak_tight_real_src I S m rd prep Sp hprep
  have h2 := leak_tight_ideal_src I hu S m rd prep Sp' hprep' hS hd hz rk hrk
  unfold KeyedGame.advantage
  rw [h1]
  exact (tsub_le_tsub_left h2 1).trans le_sup_left

end CatCrypt.Crypto.KeySchedule

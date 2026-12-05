/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Leak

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
* `Tight.RunSP` — a postcondition on the support of a run.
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

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource stopAt)
open scoped ENNReal

/-! ## Postconditions on the support of a run -/

namespace Tight

section RunSP

variable {D R α β S : Type}

/-- Every outcome in the support of the run of `P` against `O` from `s` satisfies `Q`. -/
def RunSP (O : S → D → PMF (R × S)) (P : OracleAdv D R α) (s : S) (Q : α → S → Prop) : Prop :=
  ∀ x ∈ (OracleAdv.run O P s).support, Q x.1 x.2

/-- A returned value satisfies a postcondition that holds of it. -/
theorem RunSP.ret (O : S → D → PMF (R × S)) (a : α) (s : S) (Q : α → S → Prop) (h : Q a s) :
    RunSP O (.ret a) s Q := by
  intro x hx
  rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
  subst hx
  exact h

/-- A query satisfies a postcondition that its continuation satisfies at every answer in the
support of the oracle. -/
theorem RunSP.query (O : S → D → PMF (R × S)) (d : D) (k : R → OracleAdv D R α) (s : S)
    (Q : α → S → Prop) (h : ∀ y ∈ (O s d).support, RunSP O (k y.1) y.2 Q) :
    RunSP O (.query d k) s Q := by
  intro x hx
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  exact h y hy x hx

/-- Sequential composition of postconditions. -/
theorem RunSP.bind (O : S → D → PMF (R × S)) (P : OracleAdv D R α) (f : α → OracleAdv D R β)
    (s : S) (Q : β → S → Prop) (h : RunSP O P s fun a t => RunSP O (f a) t Q) :
    RunSP O (P.bind f) s Q := by
  intro x hx
  rw [OracleAdv.run_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  exact h y hy x hx

/-- Weakening of a postcondition. -/
theorem RunSP.mono (O : S → D → PMF (R × S)) (P : OracleAdv D R α) (s : S)
    (Q Q' : α → S → Prop) (h : RunSP O P s Q) (hQ : ∀ a t, Q a t → Q' a t) :
    RunSP O P s Q' :=
  fun x hx => hQ _ _ (h x hx)

end RunSP

end Tight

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

/-- **Compute the key at `h` from the revealed keys**: read the key at a revealed name, take
the zero key at a constant handle, and apply the derivation function of the keying parent
otherwise. -/
def recompQ (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) :
    GH N SH A → OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Option Sec)
  | .const n => .ret (if I.G.zeroH n then some I.zero else none)
  | .base n i => if S n then getV (.base n i) else .ret none
  | .src _ _ => .ret none
  | .xtr n h₁ h₂ =>
    if S n then getV (.xtr n h₁ h₂) else
      match I.G.kind n with
      | .xtr s _ .salt => (recompQ I S h₁).bind fun v => .ret (v.map fun k => I.f s k .xtr)
      | .xtr _ i .ikm => (recompQ I S h₂).bind fun v => .ret (v.map fun k => I.f i k .xtr)
      | _ => .ret none
  | .xpd n h a =>
    if S n then getV (.xpd n h a) else
      match I.G.kind n, I.G.lab n with
      | .xpd p, some l =>
        (recompQ I S h).bind fun v => .ret (v.map fun k => I.f p k (.xpd l (I.th a)))
      | .mac p, _ => (recompQ I S h).bind fun v => .ret (v.map fun k => I.f p k (.mac (I.th a)))
      | _, _ => .ret none

/-- **The adversary of tightness at the handle `h`**: it registers `h`, computes its key from
the revealed keys, reads the key at `h` and accepts when the two are equal. -/
def leakAdv (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) (h : GH N SH A) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool :=
  (mkH I h).bind fun _ => (recompQ I S h).bind fun v => (getV h).bind fun w =>
    .ret (v.isSome && decide (v = w))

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
      ∀ v, ∀ h, look (Φ v) h = if h = .xtr n h₁ (.const i) then some (v, b₁) else look t h := by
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
      (.xtr n h₁ (.const i)) v b₁), ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h
    rw [look_put, look_updK_self]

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
      ∀ v, ∀ h, look (Φ v) h = if h = .xtr n (.const s) h₂ then some (v, b₂) else look t h := by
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
      (.xtr n (.const s) h₂) v b₂), ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h
    rw [look_put, look_updK_self]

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
      ∀ v, ∀ h', look (Φ v) h' = if h' = .xpd n h a then some (v, b) else look t h' := by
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
    (kpPut ((xpdSt t h a) (.key (GH.xpd n h a).name)).2 (.xpd n h a) v b), ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h'
    rw [look_put, look_xpdSt]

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
      ∀ v, ∀ h', look (Φ v) h' = if h' = .xpd n h a then some (v, b) else look t h' := by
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
    (kpPut ((xpdSt t h a) (.key (GH.xpd n h a).name)).2 (.xpd n h a) v b), ?_, ?_⟩
  · rw [PMF.map_comp]
    rfl
  · intro v h'
    rw [look_put, look_xpdSt]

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
derivation function of its keying parent at the parent's key, with the parent's honesty. -/
def chainOK (I : KDInst N L SH SQ SA W A Hs Sec) {J : KDInst N L SH SQ SA W A Hs Sec}
    {g : Cfg N} (t : isumState (comp J g)) : GH N SH A → Prop
  | .const n => I.G.zeroH n = true ∧ look t (.const n) = some (I.zero, false)
  | .base n i => ∃ k, look t (.base n i) = some (k, true)
  | .src _ _ => False
  | .xtr n h₁ h₂ =>
    match I.G.kind n with
    | .xtr s _ .salt => chainOK I t h₁ ∧
        ∃ k b, look t h₁ = some (k, b) ∧ look t (.xtr n h₁ h₂) = some (I.f s k .xtr, b)
    | .xtr _ i .ikm => chainOK I t h₂ ∧
        ∃ k b, look t h₂ = some (k, b) ∧ look t (.xtr n h₁ h₂) = some (I.f i k .xtr, b)
    | _ => False
  | .xpd n h a =>
    match I.G.kind n, I.G.lab n with
    | .xpd p, some l => chainOK I t h ∧
        ∃ k b, look t h = some (k, b) ∧ look t (.xpd n h a) = some (I.f p k (.xpd l (I.th a)), b)
    | .mac p, _ => chainOK I t h ∧
        ∃ k b, look t h = some (k, b) ∧ look t (.xpd n h a) = some (I.f p k (.mac (I.th a)), b)
    | _, _ => False

/-- Every stored key is kept. -/
def Grows {J : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} (t t' : isumState (comp J g)) :
    Prop :=
  ∀ h y, look t h = some y → look t' h = some y

/-- `chainOK` is kept when every stored key is kept. -/
theorem chainOK_mono (I J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (t t' : isumState (comp J g)) (hg : Grows t t') (h : GH N SH A) (hc : chainOK I t h) :
    chainOK I t' h := by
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
theorem chainOK_reg (I J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (t : isumState (comp J g)) (h : GH N SH A) (hc : chainOK I t h) :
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

/-- **Registration of a well-formed handle.** From a state in which the handles of `h` are
free, `mkH` registers `h` with the keys of `chainOK`, keeps every stored key and writes only
at the handles of `h`, when the names of the derived handles of `h` are not idealised. -/
theorem mkH_sp (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (hE : ∀ m, g.E m = false) (hc : g.c = false)
    (hPb : ∀ m, I.G.kind m = .base → g.P m = .D)
    (hPd : ∀ m, I.G.derived m = true → g.P m = .Z) (h : GH N SH A) (hw : I.wfH h = true)
    (hI : ∀ g', subH g' h → I.G.derived g'.name = true → g.I g'.name = false)
    (t : isumState (comp (I.rev T) g))
    (hfr : ∀ g', subH g' h → (∀ m, g' ≠ .const m) → look t g' = none)
    (hz : ∀ m, I.G.zeroH m = true → look t (.const m) = some (I.zero, false)) :
    RunSP (fullO (I.rev T) g g.P) (mkH I h) ((), ((), (none, t))) fun _ x =>
      x.2.2.1 = none ∧ chainOK I x.2.2.2 h ∧ Grows t x.2.2.2 ∧
        ∀ g', ¬subH g' h → look x.2.2.2 g' = look t g' := by
  induction h generalizing t with
  | const n =>
    exact RunSP.ret _ _ _ _ ⟨rfl, ⟨hw, hz n hw⟩, fun _ _ h => h, fun _ _ => rfl⟩
  | base n i =>
    have hb : I.G.kind n = .base := by simpa [KDInst.wfH] using hw
    refine RunSP.query _ _ _ _ _ fun y hy => ?_
    rw [fullO_setBase (I.rev T) g g.P t n i I.zero hb (hfr _ (subH_refl _) (by simp))
      (by intro; simp [hPb n hb, patAct]), PMF.mem_support_map_iff] at hy
    obtain ⟨v, -, rfl⟩ := hy
    have hl := look_put (I.rev T) g t (.base n i) v true
    refine RunSP.ret _ _ _ _ ⟨rfl, ⟨v, by rw [hl]; simp⟩,
      grows_of_put _ _ _ _ hl (hfr _ (subH_refl _) (by simp)), fun g' hn => ?_⟩
    rw [hl]
    split_ifs with he
    · subst he
      exact (hn (subH_refl _)).elim
    · rfl
  | src n s => simp [KDInst.wfH] at hw
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [KDInst.wfH] at hw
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
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₂ hw2
        (fun g' hs => hI g' (hsub g' hs)) t (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm⟩
      simp only at hl hch hg hfrm
      subst hl
      obtain ⟨k₂, b₂, hk₂⟩ := chainOK_reg I _ g t₁ h₂ hch
      have hx : look t₁ (.xtr n (.const s) h₂) = none := by
        rw [hfrm _ (not_subH_xtr_right n _ h₂)]
        exact hx0
      obtain ⟨Φ, hΦ, hΦl⟩ := fullO_xtrIkm (I.rev T) g g.P t₁ n s i h₂ hkn h2n k₂ b₂ hk₂ hx
        (hE i) (hpZ b₂)
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn => ?_⟩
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
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₁ hw1
        (fun g' hs => hI g' (hsub g' hs)) t (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm⟩
      simp only at hl hch hg hfrm
      subst hl
      obtain ⟨k₁, b₁, hk₁⟩ := chainOK_reg I _ g t₁ h₁ hch
      have hx : look t₁ (.xtr n h₁ (.const i)) = none := by
        rw [hfrm _ (not_subH_xtr_left n h₁ _)]
        exact hx0
      obtain ⟨Φ, hΦ, hΦl⟩ := fullO_xtrSalt (I.rev T) g g.P t₁ n s i h₁ hkn h1n k₁ b₁ hk₁ hx
        (hE s) (hpZ b₁)
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn => ?_⟩
      · simp only [chainOK, hkn]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h₁ hch, k₁, b₁, hg₁ _ _ hk₁, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn (hsub g' hs))
  | xpd n h a ih =>
    simp only [KDInst.wfH] at hw
    have hdn : I.G.derived n = true := by
      unfold KDGraph.derived
      split <;> simp_all
    have hIn : g.I n = false := hI _ (subH_refl _) hdn
    have hpZ : ∀ b hon', patAct (g.P n) b hon' = none := by simp [hPd n hdn, patAct]
    have hx0 : look t (.xpd n h a) = none := hfr _ (subH_refl _) (by simp)
    have hsub : ∀ g', subH g' h → subH g' (.xpd n h a) := fun g' hs => Or.inr hs
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, k⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [mkH]
      refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih hw.2
        (fun g' hs => hI g' (hsub g' hs)) t (fun g' hs => hfr g' (hsub g' hs)) hz) ?_)
      rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, hg, hfrm⟩
      simp only at hl hch hg hfrm
      subst hl
      obtain ⟨k₁, b₁, hk₁⟩ := chainOK_reg I _ g t₁ h hch
      have hx : look t₁ (.xpd n h a) = none := by
        rw [hfrm _ (not_subH_xpd n h a)]
        exact hx0
      refine RunSP.query _ _ _ _ _ fun y hy => ?_
    · -- expand at a label
      obtain ⟨⟨⟨hn, hchk⟩, hls⟩, -⟩ := hw
      obtain ⟨l, hlab⟩ := Option.isSome_iff_exists.1 hls
      obtain ⟨Φ, hΦ, hΦl⟩ := fullO_xpd (I.rev T) g g.P t₁ n p l h a hkn hlab hn hchk k₁ b₁ hk₁
        hx (hE p) hc (hpZ b₁)
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn' => ?_⟩
      · simp only [chainOK, hkn, hlab]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h hch, k₁, b₁, hg₁ _ _ hk₁, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn' (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn' (hsub g' hs))
    · -- message authentication code
      obtain ⟨⟨hn, hchk⟩, -⟩ := hw
      obtain ⟨Φ, hΦ, hΦl⟩ := fullO_mac (I.rev T) g g.P t₁ n p h a hkn hn hchk k₁ b₁ hk₁
        hx (hE p) hc (hpZ b₁)
      rw [hΦ, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      simp only [hIn, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
        Set.mem_singleton_iff] at hv
      have hg₁ : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hx
      subst hv
      refine RunSP.ret _ _ _ _ ⟨rfl, ?_, hg.trans hg₁, fun g' hn' => ?_⟩
      · simp only [chainOK, hkn]
        exact ⟨chainOK_mono I _ g _ _ hg₁ h hch, k₁, b₁, hg₁ _ _ hk₁, by rw [hΦl]; simp; rfl⟩
      · rw [hΦl]
        split_ifs with he
        · subst he
          exact (hn' (subH_refl _)).elim
        · exact hfrm g' (fun hs => hn' (hsub g' hs))

/-! ## Computing a key from the revealed keys -/

/-- `getV` reads the key stored at a readable handle and keeps every key table. -/
theorem getV_sp (J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (P : N → Pat)
    (t : isumState (comp J g)) (h : GH N SH A) (k : Sec) (b : Bool)
    (hout : J.G.out h.name = true) (hk : look t h = some (k, b)) :
    RunSP (fullO J g P) (getV h) ((), ((), (none, t))) fun w x =>
      w = some k ∧ x.2.2.1 = none ∧ ∀ h', look x.2.2.2 h' = look t h' := by
  refine RunSP.query _ _ _ _ _ fun y hy => ?_
  rw [fullO_get J g P t h k b hout hk, PMF.mem_support_pure_iff] at hy
  subst hy
  exact RunSP.ret _ _ _ _ ⟨rfl, rfl, look_updK_self J g t h.name⟩

/-- **`recompQ` computes the key of a handle with `chainOK`** from the keys of the revealed
names, and keeps every key table. -/
theorem recompQ_sp (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (P : N → Pat) (S : N → Bool) (hout : ∀ m, S m = true → (I.rev T).G.out m = true)
    (h : GH N SH A) (hk : I.G.hKnown S h = true) (t : isumState (comp (I.rev T) g))
    (hc : chainOK I t h) :
    RunSP (fullO (I.rev T) g P) (recompQ I S h) ((), ((), (none, t))) fun v x =>
      v = (look t h).map Prod.fst ∧ x.2.2.1 = none ∧ ∀ h', look x.2.2.2 h' = look t h' := by
  induction h generalizing t with
  | const n =>
    obtain ⟨hz, hl⟩ := hc
    exact RunSP.ret _ _ _ _ ⟨by simp [hz, hl], rfl, fun _ => rfl⟩
  | base n i =>
    obtain ⟨k, hl⟩ := hc
    simp only [KDGraph.hKnown] at hk
    simp only [recompQ, hk, ite_true]
    refine RunSP.mono _ _ _ _ _ (getV_sp _ g P t _ k true (hout n hk) hl) ?_
    rintro w x ⟨rfl, h2, h3⟩
    exact ⟨by simp [hl], h2, h3⟩
  | src n s => exact hc.elim
  | xtr n h₁ h₂ ih₁ ih₂ =>
    obtain ⟨k, b, hl⟩ := chainOK_reg I _ g t _ hc
    by_cases hS : S n = true
    · simp only [recompQ, hS, ite_true]
      refine RunSP.mono _ _ _ _ _ (getV_sp _ g P t _ k b (hout n hS) hl) ?_
      rintro w x ⟨rfl, h2, h3⟩
      exact ⟨by simp [hl], h2, h3⟩
    · simp only [Bool.not_eq_true] at hS
      simp only [KDGraph.hKnown, hS, Bool.false_or] at hk
      simp only [recompQ, hS, Bool.false_eq_true, ite_false]
      simp only [chainOK] at hc
      rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
        simp only [hkn] at hk hc ⊢
      · obtain ⟨hc1, k₁, b₁, hk₁, hx⟩ := hc
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₁ hk t hc1) ?_)
        rintro v x ⟨rfl, h2, h3⟩
        exact RunSP.ret _ _ _ _ ⟨by simp [hk₁, hx], h2, h3⟩
      · obtain ⟨hc2, k₂, b₂, hk₂, hx⟩ := hc
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih₂ hk t hc2) ?_)
        rintro v x ⟨rfl, h2, h3⟩
        exact RunSP.ret _ _ _ _ ⟨by simp [hk₂, hx], h2, h3⟩
  | xpd n h a ih =>
    obtain ⟨k, b, hl⟩ := chainOK_reg I _ g t _ hc
    by_cases hS : S n = true
    · simp only [recompQ, hS, ite_true]
      refine RunSP.mono _ _ _ _ _ (getV_sp _ g P t _ k b (hout n hS) hl) ?_
      rintro w x ⟨rfl, h2, h3⟩
      exact ⟨by simp [hl], h2, h3⟩
    · simp only [Bool.not_eq_true] at hS
      simp only [KDGraph.hKnown, hS, Bool.false_or] at hk
      simp only [recompQ, hS, Bool.false_eq_true, ite_false]
      simp only [chainOK] at hc
      rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | p | p <;>
        rcases hlb : I.G.lab n with _ | l <;>
        simp only [hkn, hlb] at hc ⊢
      all_goals
        obtain ⟨hc1, k₁, b₁, hk₁, hx⟩ := hc
        refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (ih hk t hc1) ?_)
        rintro v y ⟨rfl, h2, h3⟩
        exact RunSP.ret _ _ _ _ ⟨by simp [hk₁, hx], h2, h3⟩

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

/-- **A key of the closure is computed with probability one.** In the real game in which the
names of `S` and the name of `h` are readable, `leakAdv` accepts with probability one, for a
well-formed handle `h` computed from revealed keys. -/
theorem _root_.CatCrypt.Crypto.KeySchedule.leak_tight_real (I : KDInst N L SH SQ SA W A Hs Sec)
    (S : N → Bool) (h : GH N SH A)
    (hw : I.wfH h = true) (hk : I.G.hKnown S h = true) :
    (gks (I.rev fun m => S m || decide (m = h.name)) (cfgReal I)).accept (leakAdv I S h) = 1 := by
  set T : N → Bool := fun m => S m || decide (m = h.name) with hT
  obtain ⟨hE, hc, hPb, hPd, hI⟩ := cfgReal_facts I
  have hout : ∀ m, S m = true → (I.rev T).G.out m = true := fun m hm => by
    simp [KDInst.rev, hT, hm]
  have hout' : (I.rev T).G.out h.name = true := by simp [KDInst.rev, hT]
  rw [gks_eq_gksP, gksP_accept]
  apply map_fst_true_eq_one
  unfold leakAdv initS
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I T (cfgReal I) hE hc hPb hPd h hw
    (fun g' _ hd => hI _ hd) _ (fun g' _ hg' => look_init_none _ _ g' hg')
    (fun m hm => look_init_const _ _ m hm)) ?_)
  rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, -, -⟩
  simp only at hl hch
  subst hl
  obtain ⟨k, b, hkb⟩ := chainOK_reg I _ _ t₁ h hch
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _
    (recompQ_sp I T (cfgReal I) _ S hout h hk t₁ hch) ?_)
  rintro v ⟨⟨⟩, ⟨⟩, l, t₂⟩ ⟨rfl, hl, h3⟩
  simp only at hl h3
  subst hl
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _
    (getV_sp _ _ _ t₂ h k b hout' (by rw [h3]; exact hkb)) ?_)
  rintro w x ⟨rfl, -, -⟩
  exact RunSP.ret _ _ _ _ (by simp [hkb])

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
/-- The names of the handles of a well-formed handle are ranked at most as its name, when the
parents of a name are ranked below it. -/
theorem rk_subH (I : KDInst N L SH SQ SA W A Hs Sec) (rk : N → ℕ)
    (hrk : ∀ n p, I.G.prnt n p → rk p < rk n) (h : GH N SH A) (hw : I.wfH h = true)
    (g' : GH N SH A) (hs : subH g' h) : rk g'.name ≤ rk h.name := by
  induction h with
  | const n => simp only [subH] at hs; subst hs; exact le_rfl
  | base n i => simp only [subH] at hs; subst hs; exact le_rfl
  | src n s => simp only [subH] at hs; subst hs; exact le_rfl
  | xtr n h₁ h₂ ih₁ ih₂ =>
    simp only [KDInst.wfH] at hw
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
  | xpd n h a ih =>
    simp only [KDInst.wfH] at hw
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

/-- A handle with `chainOK` holds an honest key when no name has a constant handle. -/
theorem chainOK_hon (I J : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (t : isumState (comp J g)) (hz : ∀ n, I.G.zeroH n = false) (h : GH N SH A)
    (hc : chainOK I t h) : ∃ k, look t h = some (k, true) := by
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

/-- **The last step of `leakAdv` in a game that samples the key at `h`.** The query `d`
registers `h` with a key sampled from `I.u`; `recompQ` computes `F` of the key at the keying
parent `hp`, and `leakAdv` accepts only when the sampled key is that value. -/
theorem leakAdv_tail_le (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (g : Cfg N)
    (S : N → Bool)
    (h hp : GH N SH A) (hout : ∀ m, S m = true → (I.rev T).G.out m = true)
    (hout' : (I.rev T).G.out h.name = true) (F : Sec → Sec)
    (hrec : recompQ I S h = (recompQ I S hp).bind fun v => .ret (v.map F))
    (hk : I.G.hKnown S hp = true) (t₁ : isumState (comp (I.rev T) g)) (hch : chainOK I t₁ hp)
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
  refine map_fst_true_le_sample _ _ d _ I.u _ hO (F k₁) fun v => ?_
  rw [hrec, OracleAdv.bind_assoc]
  have hg : Grows t₁ (Φ v) := grows_of_put _ _ _ _ (hΦl v) hfr
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (recompQ_sp I T g g.P S hout hp hk (Φ v)
    (chainOK_mono I _ g _ _ hg hp hch)) ?_)
  rintro v' ⟨⟨⟩, ⟨⟩, l, t₂⟩ ⟨rfl, hl, h3⟩
  simp only at hl h3
  subst hl
  simp only [OracleAdv.bind_ret]
  refine RunSP.bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (getV_sp _ g g.P t₂ h v true hout'
    (by rw [h3, hΦl]; simp)) ?_)
  rintro w x ⟨rfl, -, -⟩
  refine RunSP.ret _ _ _ _ ?_
  simp only [hΦl, hne, ↓reduceIte, hk₁, Option.map_some, Option.isSome_some, Bool.true_and,
    Option.some.injEq]
  grind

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
  obtain ⟨hE, hc, hPb, hPd, hI⟩ := cfgReal_facts I
  have hur : ∀ r, I.u r = (Fintype.card Sec : ℝ≥0∞)⁻¹ := fun r => by
    rw [hu, PMF.uniformFintype_apply]
  have hout : ∀ m, S m = true → (I.rev fun m => S m || decide (m = h.name)).G.out m = true :=
    fun m hm => by simp [KDInst.rev, hm]
  have hout' : (I.rev fun m => S m || decide (m = h.name)).G.out h.name = true := by
    simp [KDInst.rev]
  have hgI : ∀ m, ((cfgReal I).idl (isN h.name)).I m = ((cfgReal I).I m || decide (m = h.name)) :=
    fun _ => rfl
  have hz0 : ∀ m, I.G.zeroH m = true →
      look (J := I.rev fun m => S m || decide (m = h.name)) (g := (cfgReal I).idl (isN h.name))
        (fun i => (none, (comp _ _ i).init)) (.const m) = some (I.zero, false) :=
    fun m hm => by simp [hz] at hm
  rw [gks_eq_gksP, gksP_accept]
  unfold initS
  cases h with
  | const n => simp [KDInst.wfH, hz] at hw
  | base n i =>
    simp only [KDInst.wfH, decide_eq_true_eq] at hw
    simp [KDGraph.derived, GH.name, hw] at hd
  | src n s => simp [KDInst.wfH] at hw
  | xtr n h₁ h₂ =>
    have hdn : I.G.derived n = true := hd
    have hS' : S n = false := hS
    simp only [KDGraph.hKnown, hS', Bool.false_or] at hk
    simp only [KDInst.wfH] at hw
    have hgn : ((cfgReal I).idl (isN (GH.xtr n h₁ h₂).name)).I n = true := by
      simp [Cfg.idl, isN, GH.name]
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw hk
    · -- keyed by the salt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨h1n, rfl⟩, hw1⟩ := hw
      have hsn : rk s < rk n := hrk n s (by simp [KDGraph.prnt, hkn])
      have hlk : leakAdv I S (.xtr n h₁ (.const i)) = (mkH I h₁).bind fun _ =>
          .query ⟨.key n, .xtr h₁ (.const i)⟩ fun _ =>
            (recompQ I S (.xtr n h₁ (.const i))).bind fun v =>
              (getV (.xtr n h₁ (.const i))).bind fun w => .ret (v.isSome && decide (v = w)) := by
        simp only [leakAdv, mkH, OracleAdv.bind_assoc, OracleAdv.bind_ret]
        rfl
      rw [hlk]
      refine map_fst_true_le_of_bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I _
        ((cfgReal I).idl (isN (GH.xtr n h₁ (.const i)).name)) hE hc hPb hPd h₁ hw1 ?_ _
        (fun g' _ hg' => look_init_none _ _ g' hg') hz0) ?_)
      · intro g' hs hdg
        rw [hgI, hI _ hdg, Bool.false_or, decide_eq_false_iff_not]
        have := rk_subH I rk hrk h₁ hw1 g' hs
        rw [h1n] at this
        intro he
        rw [he] at this
        change rk n ≤ rk s at this
        omega
      · rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, -, hfrm⟩
        simp only at hl hch hfrm
        subst hl
        obtain ⟨k₁, hk₁⟩ := chainOK_hon I _ _ t₁ hz h₁ hch
        have hx : look t₁ (.xtr n h₁ (.const i)) = none := by
          rw [hfrm _ (not_subH_xtr_left n h₁ _)]
          exact look_init_none _ _ _ (by simp)
        obtain ⟨Φ, hΦ, hΦl⟩ := fullO_xtrSalt _ _
          ((cfgReal I).idl (isN (GH.xtr n h₁ (.const i)).name)).P t₁ n s i h₁ hkn h1n k₁ true hk₁
          hx (hE s) (by intro; simp [Cfg.idl, hPd n hdn, patAct])
        simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
        refine (leakAdv_tail_le I _ _ S _ h₁ hout hout' (fun k => I.f s k .xtr)
          (by simp [recompQ, hS', hkn]) hk t₁ hch k₁ true hk₁ ?_ _ _ Φ hΦ hΦl hx).trans
          (le_of_eq (hur _))
        intro he
        exact not_subH_xtr_left n h₁ _ (by rw [← he]; exact subH_refl h₁)
    · -- keyed by the input key material
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      obtain ⟨⟨rfl, h2n⟩, hw2⟩ := hw
      have hin : rk i < rk n := hrk n i (by simp [KDGraph.prnt, hkn])
      have hlk : leakAdv I S (.xtr n (.const s) h₂) = (mkH I h₂).bind fun _ =>
          .query ⟨.key n, .xtr (.const s) h₂⟩ fun _ =>
            (recompQ I S (.xtr n (.const s) h₂)).bind fun v =>
              (getV (.xtr n (.const s) h₂)).bind fun w => .ret (v.isSome && decide (v = w)) := by
        simp only [leakAdv, mkH, OracleAdv.bind_assoc, OracleAdv.bind_ret]
        rfl
      rw [hlk]
      refine map_fst_true_le_of_bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I _
        ((cfgReal I).idl (isN (GH.xtr n (.const s) h₂).name)) hE hc hPb hPd h₂ hw2 ?_ _
        (fun g' _ hg' => look_init_none _ _ g' hg') hz0) ?_)
      · intro g' hs hdg
        rw [hgI, hI _ hdg, Bool.false_or, decide_eq_false_iff_not]
        have := rk_subH I rk hrk h₂ hw2 g' hs
        rw [h2n] at this
        intro he
        rw [he] at this
        change rk n ≤ rk i at this
        omega
      · rintro - ⟨⟨⟩, ⟨⟩, l, t₁⟩ ⟨hl, hch, -, hfrm⟩
        simp only at hl hch hfrm
        subst hl
        obtain ⟨k₂, hk₂⟩ := chainOK_hon I _ _ t₁ hz h₂ hch
        have hx : look t₁ (.xtr n (.const s) h₂) = none := by
          rw [hfrm _ (not_subH_xtr_right n _ h₂)]
          exact look_init_none _ _ _ (by simp)
        obtain ⟨Φ, hΦ, hΦl⟩ := fullO_xtrIkm _ _
          ((cfgReal I).idl (isN (GH.xtr n (.const s) h₂).name)).P t₁ n s i h₂ hkn h2n k₂ true hk₂
          hx (hE i) (by intro; simp [Cfg.idl, hPd n hdn, patAct])
        simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
        refine (leakAdv_tail_le I _ _ S _ h₂ hout hout' (fun k => I.f i k .xtr)
          (by simp [recompQ, hS', hkn]) hk t₁ hch k₂ true hk₂ ?_ _ _ Φ hΦ hΦl hx).trans
          (le_of_eq (hur _))
        intro he
        exact not_subH_xtr_right n _ h₂ (by rw [← he]; exact subH_refl h₂)
  | xpd n hp a =>
    have hdn : I.G.derived n = true := hd
    have hS' : S n = false := hS
    simp only [KDGraph.hKnown, hS', Bool.false_or] at hk
    simp only [KDInst.wfH] at hw
    have hgn : ((cfgReal I).idl (isN (GH.xpd n hp a).name)).I n = true := by
      simp [Cfg.idl, isN, GH.name]
    have hlk : leakAdv I S (.xpd n hp a) = (mkH I hp).bind fun _ =>
        .query ⟨.key n, .xpd hp a⟩ fun _ =>
          (recompQ I S (.xpd n hp a)).bind fun v =>
            (getV (.xpd n hp a)).bind fun w => .ret (v.isSome && decide (v = w)) := by
      simp only [leakAdv, mkH, OracleAdv.bind_assoc]
      rfl
    have hne : hp ≠ .xpd n hp a := fun he =>
      not_subH_xpd n hp a (by rw [← he]; exact subH_refl hp)
    rw [hlk]
    rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | p | p <;>
      simp only [hkn, Bool.false_eq_true] at hw
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
      have hpn : rk p < rk n := hrk n p (by simp [KDGraph.prnt, hkn])
    · -- expand at a label
      obtain ⟨⟨⟨hn, hchk⟩, hls⟩, hw1⟩ := hw
      obtain ⟨l, hlab⟩ := Option.isSome_iff_exists.1 hls
      refine map_fst_true_le_of_bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I _
        ((cfgReal I).idl (isN (GH.xpd n hp a).name)) hE hc hPb hPd hp hw1 ?_ _
        (fun g' _ hg' => look_init_none _ _ g' hg') hz0) ?_)
      · intro g' hs hdg
        rw [hgI, hI _ hdg, Bool.false_or, decide_eq_false_iff_not]
        have := rk_subH I rk hrk hp hw1 g' hs
        rw [hn] at this
        intro he
        rw [he] at this
        change rk n ≤ rk p at this
        omega
      · rintro - ⟨⟨⟩, ⟨⟩, l', t₁⟩ ⟨hl, hch, -, hfrm⟩
        simp only at hl hch hfrm
        subst hl
        obtain ⟨k₁, hk₁⟩ := chainOK_hon I _ _ t₁ hz hp hch
        have hx : look t₁ (.xpd n hp a) = none := by
          rw [hfrm _ (not_subH_xpd n hp a)]
          exact look_init_none _ _ _ (by simp)
        obtain ⟨Φ, hΦ, hΦl⟩ := fullO_xpd _ _ ((cfgReal I).idl (isN (GH.xpd n hp a).name)).P t₁ n
          p l hp a hkn hlab hn hchk k₁ true hk₁ hx (hE p) hc
          (by intro; simp [Cfg.idl, hPd n hdn, patAct])
        simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
        exact (leakAdv_tail_le I _ _ S _ hp hout hout' (fun k => I.f p k (.xpd l (I.th a)))
          (by simp [recompQ, hS', hkn, hlab]) hk t₁ hch k₁ true hk₁ hne _ _ Φ hΦ hΦl hx).trans
          (le_of_eq (hur _))
    · -- message authentication code
      obtain ⟨⟨hn, hchk⟩, hw1⟩ := hw
      refine map_fst_true_le_of_bind _ _ _ _ _ (RunSP.mono _ _ _ _ _ (mkH_sp I _
        ((cfgReal I).idl (isN (GH.xpd n hp a).name)) hE hc hPb hPd hp hw1 ?_ _
        (fun g' _ hg' => look_init_none _ _ g' hg') hz0) ?_)
      · intro g' hs hdg
        rw [hgI, hI _ hdg, Bool.false_or, decide_eq_false_iff_not]
        have := rk_subH I rk hrk hp hw1 g' hs
        rw [hn] at this
        intro he
        rw [he] at this
        change rk n ≤ rk p at this
        omega
      · rintro - ⟨⟨⟩, ⟨⟩, l', t₁⟩ ⟨hl, hch, -, hfrm⟩
        simp only at hl hch hfrm
        subst hl
        obtain ⟨k₁, hk₁⟩ := chainOK_hon I _ _ t₁ hz hp hch
        have hx : look t₁ (.xpd n hp a) = none := by
          rw [hfrm _ (not_subH_xpd n hp a)]
          exact look_init_none _ _ _ (by simp)
        obtain ⟨Φ, hΦ, hΦl⟩ := fullO_mac _ _ ((cfgReal I).idl (isN (GH.xpd n hp a).name)).P t₁ n
          p hp a hkn hn hchk k₁ true hk₁ hx (hE p) hc
          (by intro; simp [Cfg.idl, hPd n hdn, patAct])
        simp only [hgn, Bool.and_self, ↓reduceIte] at hΦ
        exact (leakAdv_tail_le I _ _ S _ hp hout hout' (fun k => I.f p k (.mac (I.th a)))
          (by simp [recompQ, hS', hkn]) hk t₁ hch k₁ true hk₁ hne _ _ Φ hΦ hΦl hx).trans
          (le_of_eq (hur _))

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

end CatCrypt.Crypto.KeySchedule

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.TLS

/-!
# The pseudorandomness node of the key schedule

The idealisation of the evaluations of a parent (`evl_idl_accept_eq`, with the state map, the
invariant and the step lemmas it uses) and the pseudorandomness node that uses it (`prf_node_le`,
and its TLS instance `tls_prf_hop_le`): the hop that samples the children of a well-formed parent
is bounded by the multi-key pseudorandomness advantage of the derivation function under that
parent. The node of a name extracted by a source and the statistical win of the pre-image node
are stated in `CatCrypt.Crypto.KeySchedule.NodeDualPRF`.

## Main results

* `evl_idl_accept_eq` — the modular game whose parent evaluates a random function accepts as
  the modular game whose children are sampled at registration.
* `prf_node_le` — the pseudorandomness node (BDEFKK Lemmas E.5 and E.6), from
  `evl_idl_accept_eq`.
* `tls_prf_hop_le` — a pseudorandomness hop of the generated second chain of TLS 1.3.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource findColl hasColl findColl_spec
  absDiff_run_le_bad absDiff_le_bad map_le_map_fun map_le_map_of)
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Adversary CR_Search_Advantage)
open CatCrypt.Crypto.PRPPRF (rfOracle keyedOracle)
open scoped ENNReal

section Node

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-! ### Generic run lemmas -/

section RunMap

variable {S S' D R α : Type}

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A state map commuting with the calls at the queries of `P` from the states of an invariant
commutes with the runs of a program whose queries meet `P`. -/
theorem run_map_state_allQ (O : S → D → PMF (R × S)) (O' : S' → D → PMF (R × S'))
    (f : S → S') (Inv : S → Prop)
    (P : D → Prop) (hInv : ∀ s d, Inv s → P d → ∀ x ∈ (O s d).support, Inv x.2)
    (hO : ∀ s d, Inv s → P d → (O s d).map (Prod.map id f) = O' (f s) d)
    (X : OracleAdv D R α) (hX : AllQ P X) (s : S) (hs : Inv s) :
    (OracleAdv.run O X s).map (Prod.map id f) = OracleAdv.run O' X (f s) := by
  induction X generalizing s with
  | ret a => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hX b) s hs)
  | query d k ih =>
    simp only [OracleAdv.run_query, PMF.map_bind]
    rw [← hO s d hs hX.1, PMF.bind_map]
    exact PMF.bind_congr_support _ _ _ fun x hx =>
      ih x.1 (hX.2 x.1) x.2 (hInv s d hs hX.1 x hx)

end RunMap

/-! ### The components with idealised evaluations and with idealised children -/

/-- The oracles of the components with the evaluations of `p` idealised. -/
noncomputable def evlOr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    (i : Ix N) → (comp I g i).Key → (comp I g i).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g i).State)
  | .hash => (comp I g .hash).oracle
  | .key n => (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n) (g.I n)
      (g.E n || decide (n = p)) (g.P n)).oracle
  | .src n => (comp I g (.src n)).oracle

/-- The oracles of the components with the names of `S` idealised. -/
noncomputable def idlOr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool) :
    (i : Ix N) → (comp I g i).Key → (comp I g i).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g i).State)
  | .hash => (comp I g .hash).oracle
  | .key n => (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n) (g.I n || S n)
      (g.E n) (g.P n)).oracle
  | .src n => (comp I g (.src n)).oracle

/-- The components of the game with the evaluations of `p` idealised, as the components with the
oracles `evlOr`. -/
theorem comp_evl_re (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    comp I (g.evl p) = fun i => reOracle (comp I g i) (evlOr I g p i) := by
  funext i
  cases i <;> rfl

/-- The components of the game with the names of `S` idealised, as the components with the
oracles `idlOr`. -/
theorem comp_idl_re (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool) :
    comp I (g.idl S) = fun i => reOracle (comp I g i) (idlOr I g S i) := by
  funext i
  cases i <;> rfl

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The hub before the end: the step of the component asked. -/
theorem hub_none (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (st : isumState K) (j : Ix N) (q : CQ N L SH SQ W A Hs Sec) :
    (latch (KeyedGame.isum K) endA deadA).oracle () (none, st) ⟨j, q⟩ =
      (lazyStep (K j) (st j) q).map fun r =>
        ((⟨j, r.1⟩ : HA N SH SA A Hs Sec),
          (endA (⟨j, r.1⟩ : HA N SH SA A Hs Sec), Function.update st j r.2)) := by
  change (OracleAdv.simOracle (latchProt endA deadA).impl (isumOracle K) (none, st) ⟨j, q⟩) = _
  rw [simOracle_latch_none]
  simp only [isumOracle, PMF.map_comp]
  rfl

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The hub after the end answers the end and keeps its state. -/
theorem hub_some (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (b : Bool) (st : isumState K) (d : HQ N L SH SQ W A Hs Sec) :
    (latch (KeyedGame.isum K) endA deadA).oracle () (some b, st) d =
      PMF.pure (deadA b, (some b, st)) := by
  change (OracleAdv.simOracle (latchProt endA deadA).impl (isumOracle K) (some b, st) d) = _
  rw [simOracle_latch_some]

/-- The lazily keyed step of a key package with a replaced oracle. -/
theorem lazyStep_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N)
    (O : (comp I g (.key n)).Key → (comp I g (.key n)).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g (.key n)).State))
    (s : Option (comp I g (.key n)).Key × (comp I g (.key n)).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    lazyStep (reOracle (comp I g (.key n)) O) s q =
      (O () s.2 q).map fun r => (r.1, (some (), r.2)) := by
  obtain ⟨_ | v, σ⟩ := s
  · simp [lazyStep, comp, keyPkg, PMF.pure_bind]
  · simp only [lazyStep, Option.elim, PMF.pure_bind]
    rfl

/-! ### The state map -/

/-- The key package with no sampled evaluation. -/
def clrK (σ : KPSt N L SH W A Hs Sec) : KPSt N L SH W A Hs Sec := { σ with rf := fun _ => none }

/-- The state of the components with the table of evaluations of `p` cleared. -/
def clr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) (st : isumState (comp I g)) :
    isumState (comp I g) :=
  Function.update st (.key p) ((st (.key p)).1, clrK (st (.key p)).2)

/-- Clearing commutes with an update of another component. -/
theorem clr_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (j : Ix N) (hj : j ≠ .key p)
    (r : Option (comp I g j).Key × (comp I g j).State) :
    clr I g p (Function.update st j r) = Function.update (clr I g p st) j r := by
  unfold clr
  rw [Function.update_of_ne (Ne.symm hj), Function.update_comm (Ne.symm hj)]

/-- Clearing after an update of the component of `p`. -/
theorem clr_update_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (r : Option Unit × KPSt N L SH W A Hs Sec) :
    clr I g p (Function.update st (.key p) r) =
      Function.update (clr I g p st) (.key p) (r.1, clrK r.2) := by
  unfold clr
  grind

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- Unfolding lemma of `clrK`: the table. -/
@[simp] theorem clrK_tab (σ : KPSt N L SH W A Hs Sec) : (clrK σ).tab = σ.tab := rfl

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- Unfolding lemma of `clrK`: the log. -/
@[simp] theorem clrK_log (σ : KPSt N L SH W A Hs Sec) : (clrK σ).log = σ.log := rfl

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- Clearing is idempotent. -/
@[simp] theorem clrK_clrK (σ : KPSt N L SH W A Hs Sec) : clrK (clrK σ) = clrK σ := rfl

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [Fintype N] in
/-- Registration commutes with clearing the evaluations. -/
theorem regK_clrK (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) [DecidableEq N] [DecidableEq SH] [DecidableEq A] :
    regK (SA := SA) pat (clrK σ) h hon k =
      ((regK (SA := SA) pat σ h hon k).1, clrK (regK (SA := SA) pat σ h hon k).2) := by
  rcases h1 : logHonP σ.log k with _ | b
  · simp only [regK, clrK_log, h1]
    rfl
  · rcases h2 : patAct pat hon b with _ | w
    · simp only [regK, clrK_log, h1, h2]
      rfl
    · simp only [regK, clrK_log, h1, h2]

omit [Fintype N] in
/-- A step of a key package that is not an evaluation does not depend on the idealisation of
the evaluations, and keeps the table of evaluations. -/
theorem keyStep_noEval (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hq : ∀ h x, q ≠ .eval h x) :
    (keyStep (SA := SA) u f dom ideal true pat σ q).map (Prod.map id clrK) =
      keyStep u f dom ideal false pat (clrK σ) q := by
  cases q with
  | set h hon k =>
    simp only [keyStep, clrK_tab]
    split
    · simp [PMF.pure_map]
    · rw [PMF.map_comp]
      congr 1
      funext k'
      rw [regK_clrK]
      rfl
  | get h =>
    simp only [keyStep, clrK_tab]
    split <;> simp [PMF.pure_map]
  | has h =>
    simp only [keyStep, clrK_tab]
    split <;> simp [PMF.pure_map]
  | eval h x => exact (hq h x rfl).elim
  | _ => simp [keyStep, PMF.pure_map]

omit [Fintype N] in
/-- A step of a key package that is no honest registration does not depend on the idealisation
of the keys. -/
theorem keyStep_noHonSet (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hq : ∀ h k, q ≠ .set h true k) :
    keyStep (SA := SA) u f dom true evl pat σ q = keyStep u f dom false evl pat σ q := by
  cases q with
  | set h hon k =>
    cases hon
    · rfl
    · exact (hq h k rfl).elim
  | _ => rfl

omit [Fintype N] in
/-- A non-evaluating step of the key package of `p` against its step with the evaluations
cleared, through two maps that agree up to clearing. -/
theorem keyStep_noEval_map {X : Type} (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (ideal : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (hq : ∀ h x, q ≠ .eval h x)
    (G₁ G₂ : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec → X)
    (hG : ∀ r, G₁ r = G₂ (r.1, clrK r.2)) :
    (keyStep (SA := SA) u f dom ideal true pat σ q).map G₁ =
      (keyStep u f dom ideal false pat (clrK σ) q).map G₂ := by
  rw [← keyStep_noEval u f dom ideal pat σ q hq, PMF.map_comp]
  congr 1
  funext r
  exact hG r

/-! ### The two hubs -/

/-- The hub with the evaluations of `p` idealised. -/
noncomputable abbrev hubE (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  latch (KeyedGame.isum fun i => reOracle (comp I g i) (evlOr I g p i)) endA deadA

/-- The hub with the children of `p` idealised. -/
noncomputable abbrev hubI (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  latch (KeyedGame.isum fun i => reOracle (comp I g i) (idlOr I g (I.G.chld p) i)) endA deadA

/-- The state map of the hubs. -/
def gm (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (s : Option Bool × isumState (comp I g)) : Option Bool × isumState (comp I g) :=
  (s.1, clr I g p s.2)

/-- A query of the hub that neither evaluates under `p` nor registers an honest key at a child
of `p`. -/
def Neut (I : KDInst N L SH SQ SA W A Hs Sec) (p : N) (q : HQ N L SH SQ W A Hs Sec) : Prop :=
  (∀ h x, q ≠ ⟨.key p, .eval h x⟩) ∧ (∀ n h k, I.G.chld p n = true → q ≠ ⟨.key n, .set h true k⟩)

/-- **The hubs agree at a neutral query** up to the state map. -/
theorem hub_neut (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hE : g.E p = false) (st : isumState (comp I g))
    (q : HQ N L SH SQ W A Hs Sec) (hq : Neut I p q) :
    ((hubE I g p).oracle () (none, st) q).map (Prod.map id (gm I g p)) =
      (hubI I g p).oracle () (gm I g p (none, st)) q := by
  obtain ⟨j, c⟩ := q
  unfold gm
  dsimp only
  rw [hub_none, hub_none, PMF.map_comp]
  rcases j with _ | m | m
  · rw [show clr I g p st .hash = st .hash from Function.update_of_ne (by simp) _ _]
    congr 1
    funext r
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [clr_update_ne I g p st .hash (by simp)]
  · by_cases hm : m = p
    · subst hm
      have hc : ∀ h x, c ≠ .eval h x := fun h x e => hq.1 h x (by rw [e])
      rw [lazyStep_key, lazyStep_key, show clr I g m st (.key m) =
        ((st (.key m)).1, clrK (st (.key m)).2) from Function.update_self _ _ _]
      simp only [evlOr, idlOr, keyPkg, hp, hE, decide_true, Bool.or_true, Bool.or_false]
      refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
      refine keyStep_noEval_map _ _ _ _ _ _ _ hc _ _ fun r => ?_
      exact congrArg (fun z => ((⟨.key m, r.1⟩ : HA N SH SA A Hs Sec),
        (endA (⟨.key m, r.1⟩ : HA N SH SA A Hs Sec), z))) (clr_update_self I g m st (some (), r.2))
    · have hne : (Ix.key m : Ix N) ≠ .key p := fun e => hm (by cases e; rfl)
      rw [show clr I g p st (.key m) = st (.key m) from Function.update_of_ne hne _ _,
        lazyStep_key, lazyStep_key]
      have hk : keyStep (SA := SA) I.u (I.f m) (I.G.dom m) (g.I m) (g.E m || decide (m = p))
          (g.P m) (st (.key m)).2 c =
          keyStep I.u (I.f m) (I.G.dom m) (g.I m || I.G.chld p m) (g.E m) (g.P m)
            (st (.key m)).2 c := by
        simp only [hm, decide_false, Bool.or_false]
        cases hc : I.G.chld p m
        · simp
        · cases hI : g.I m
          · exact (keyStep_noHonSet _ _ _ _ _ _ _ fun h k e => hq.2 m h k hc (by rw [e])).symm
          · rfl
      simp only [evlOr, idlOr, keyPkg]
      rw [hk]
      refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
      congr 1
      funext r
      exact congrArg (fun z => ((⟨.key m, r.1⟩ : HA N SH SA A Hs Sec),
        (endA (⟨.key m, r.1⟩ : HA N SH SA A Hs Sec), z)))
        (clr_update_ne I g p st (.key m) hne (some (), r.2))
  · rw [show clr I g p st (.src m) = st (.src m) from Function.update_of_ne (by simp) _ _]
    congr 1
    funext r
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    rw [clr_update_ne I g p st (.src m) (by simp)]

/-! ### The invariant -/

/-- The hashed arguments. -/
def hl (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) : List A :=
  (st .hash).2

/-- The key table of the name `n`. -/
def tb (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) (n : N) :
    GH N SH A → Option (Sec × Bool) :=
  KPSt.tab (st (.key n)).2

/-- The table of evaluations of `p`. -/
def rfp (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) (st : isumState (comp I g)) :
    GH N SH A × DIn L W Hs → Option Sec :=
  KPSt.rf (st (.key p)).2

/-- `h'` is the handle of a child of `p` derived under the handle `h` at the input `x`. -/
def ChildPt (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) (st : isumState (comp I g))
    (h' h : GH N SH A) (x : DIn L W Hs) : Prop :=
  (∃ n a l, I.G.kind n = .xpd p ∧ I.G.lab n = some l ∧ h' = .xpd n h a ∧
      x = .xpd l (I.th a) ∧ a ∈ hl I g st) ∨
    (∃ n a, I.G.kind n = .mac p ∧ h' = .xpd n h a ∧ x = .mac (I.th a) ∧ a ∈ hl I g st) ∨
    (∃ n s, I.G.kind n = .xtr s p .ikm ∧ h' = .xtr n (.const s) h ∧ x = .xtr) ∨
    (∃ n i, I.G.kind n = .xtr p i .salt ∧ h' = .xtr n h (.const i) ∧ x = .xtr)

/-- Every sampled evaluation of `p` is at the point of a registered child. -/
def RfInv (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) : Prop :=
  ∀ h x v, rfp I g p st (h, x) = some v →
    ∃ h', ChildPt I g p st h' h x ∧ tb I g st h'.name h' ≠ none

/-- The invariant of the hub with idealised evaluations: before the end, `RfInv`. -/
def InvE (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (s : Option Bool × isumState (comp I g)) : Prop :=
  s.1 = none → RfInv I g p s.2

/-- `RfInv` is kept by a state that keeps the table of evaluations, the registered handles and
the hashed arguments. -/
theorem rfInv_mono (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st st' : isumState (comp I g)) (hrf : rfp I g p st' = rfp I g p st)
    (htb : ∀ n h, tb I g st n h ≠ none → tb I g st' n h ≠ none)
    (hhl : ∀ a ∈ hl I g st, a ∈ hl I g st') (h : RfInv I g p st) : RfInv I g p st' := by
  intro h₀ x v hv
  rw [hrf] at hv
  obtain ⟨h', hc, ht⟩ := h h₀ x v hv
  refine ⟨h', ?_, htb _ _ ht⟩
  rcases hc with ⟨n, a, l, h1, h2, h3, h4, h5⟩ | ⟨n, a, h1, h3, h4, h5⟩ | hc | hc
  · exact Or.inl ⟨n, a, l, h1, h2, h3, h4, hhl a h5⟩
  · exact Or.inr (Or.inl ⟨n, a, h1, h3, h4, hhl a h5⟩)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hc))

omit [Fintype N] in
/-- A step of a key package that is not an evaluation keeps the table of evaluations. -/
theorem keyStep_rf (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hq : ∀ h x, q ≠ .eval h x) (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep u f dom ideal evl pat σ q).support) : z.2.rf = σ.rf := by
  cases q with
  | set h hon k =>
    simp only [keyStep] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
    · obtain ⟨k', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      unfold regK
      split
      · rfl
      · split <;> rfl
  | eval h x => exact (hq h x rfl).elim
  | get h =>
    simp only [keyStep] at hz
    split at hz <;> · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz; rw [hz]
  | has h =>
    simp only [keyStep] at hz
    split at hz <;> · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz; rw [hz]
  | _ =>
    simp only [keyStep, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]

/-- **A step of the hash**: the hashed arguments grow, and a digest of `a` is its hash, with `a`
hashed first and, when the hash is collision-free, no other hashed argument with that hash. -/
theorem hash_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (k0 : Option (comp I g .hash).Key) (l : List A) (c : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec × (Option (comp I g .hash).Key × List A))
    (hr : r ∈ (lazyStep (reOracle (comp I g .hash) (evlOr I g p .hash)) (k0, l) c).support) :
    (∀ a ∈ l, a ∈ r.2.2) ∧
      (∀ a d, c = .hash a → r.1 = .dig d → d = I.th a ∧ r.2.2 = a :: l ∧
        (g.c = true → ∀ a' ∈ l, I.th a' = I.th a → a' = a)) := by
  have e : lazyStep (reOracle (comp I g .hash) (evlOr I g p .hash)) (k0, l) c =
      ((hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W)
        (Sec := Sec) I.th g.c).oracle () l c).map fun r => (r.1, (some (), r.2)) := by
    rcases k0 with _ | v
    · simp [lazyStep, comp, evlOr, hashPkg, PMF.pure_bind]
    · simp only [lazyStep, Option.elim]
      exact PMF.pure_bind _ _
  rw [e] at hr
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases c with
  | hash a =>
    simp only [hashPkg] at hz
    split at hz
    · rename_i hcol
      simp only [PMF.support_pure] at hz
      subst hz
      refine ⟨fun a h => h, fun a' d e hd => ?_⟩
      cases hd
    · rename_i hcol
      simp only [PMF.support_pure] at hz
      subst hz
      refine ⟨fun a' h => List.mem_cons_of_mem _ h, fun a' d e hd => ?_⟩
      cases e
      simp only [CA.dig.injEq] at hd
      refine ⟨hd.symm, rfl, fun hc a'' ha'' he => ?_⟩
      by_contra hne
      exact hcol (by simp only [hc, Bool.true_and, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq]; exact ⟨a'', ha'', hne, he⟩)
  | _ =>
    simp only [hashPkg, PMF.support_pure] at hz
    subst hz
    exact ⟨fun a h => h, fun a d e => by cases e⟩

/-- The table of evaluations of `p` after an update of another component. -/
theorem rfp_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (j : Ix N) (hj : j ≠ .key p)
    (v : Option (comp I g j).Key × (comp I g j).State) :
    rfp I g p (Function.update st j v) = rfp I g p st := by
  unfold rfp
  rw [Function.update_of_ne (Ne.symm hj)]

/-- The table of evaluations of `p` after an update of its component. -/
theorem rfp_update_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (v : Option Unit × KPSt N L SH W A Hs Sec) :
    rfp I g p (Function.update st (.key p) v) = v.2.rf := by
  unfold rfp
  grind

/-- The key table of `n` after an update of another component. -/
theorem tb_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N)
    (st : isumState (comp I g)) (j : Ix N) (hj : j ≠ .key n)
    (v : Option (comp I g j).Key × (comp I g j).State) :
    tb I g (Function.update st j v) n = tb I g st n := by
  unfold tb
  rw [Function.update_of_ne (Ne.symm hj)]

/-- The key table of `n` after an update of its component. -/
theorem tb_update_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N)
    (st : isumState (comp I g)) (v : Option Unit × KPSt N L SH W A Hs Sec) :
    tb I g (Function.update st (.key n) v) n = v.2.tab := by
  unfold tb
  grind

/-- The hashed arguments after an update of another component. -/
theorem hl_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) (j : Ix N) (hj : j ≠ .hash)
    (v : Option (comp I g j).Key × (comp I g j).State) :
    hl I g (Function.update st j v) = hl I g st := by
  unfold hl
  rw [Function.update_of_ne (Ne.symm hj)]

/-- The hashed arguments after an update of the hash. -/
theorem hl_update_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) (v : Option Unit × List A) :
    hl I g (Function.update st .hash v) = v.2 := by
  unfold hl
  grind

/-- **A neutral step keeps the invariant.** -/
theorem neut_inv (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (q : HQ N L SH SQ W A Hs Sec) (hq : Neut I p q)
    (hs : RfInv I g p st) :
    ∀ y ∈ ((hubE I g p).oracle () (none, st) q).support, InvE I g p y.2 := by
  intro y hy _
  obtain ⟨j, c⟩ := q
  rw [hub_none] at hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  rcases j with _ | m | m
  · obtain ⟨hmono, -⟩ := hash_step I g p (st .hash).1 (st .hash).2 c r hr
    refine rfInv_mono I g p st _ (rfp_update_ne I g p st _ (by simp) _)
      (fun n h ht => ?_) (fun a ha => ?_) hs
    · rw [tb_update_ne I g n st _ (by simp)]
      exact ht
    · rw [hl_update_self I g st r.2]
      exact hmono a ha
  · rw [lazyStep_key] at hr
    obtain ⟨r0, hr0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    simp only [evlOr, keyPkg] at hr0
    refine rfInv_mono I g p st _ ?_ (fun n h ht => ?_) (fun a ha => ?_) hs
    · by_cases hm : m = p
      · subst hm
        exact (rfp_update_self I g m st (some (), r0.2)).trans
          (keyStep_rf _ _ _ _ _ _ _ c (fun h x e => hq.1 h x (by rw [e])) r0 hr0)
      · exact rfp_update_ne I g p st _ (fun e => hm (by cases e; rfl)) _
    · by_cases hm : m = n
      · subst hm
        intro e
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp ht
        exact Option.some_ne_none y ((keyStep_tab_mono _ _ _ _ _ _ _ c r0 hr0 h y hy).symm.trans
          ((congrFun (tb_update_self I g m st (some (), r0.2)) h).symm.trans e))
      · rw [tb_update_ne I g n st _ (fun e => hm (by cases e; rfl))]
        exact ht
    · rw [hl_update_ne I g st _ (by simp)]
      exact ha
  · refine rfInv_mono I g p st _ (rfp_update_ne I g p st _ (by simp) _)
      (fun n h ht => ?_) (fun a ha => ?_) hs
    · rw [tb_update_ne I g n st _ (by simp)]
      exact ht
    · rw [hl_update_ne I g st _ (by simp)]
      exact ha

/-! ### Programs of the layer that the two hubs answer alike -/

/-- The state of the hubs. -/
abbrev HSt (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) : Type :=
  Option Bool × isumState (comp I g)

/-- The oracle of the hub with idealised evaluations, on `HSt`. -/
noncomputable def OE (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    HSt I g → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × HSt I g) :=
  (hubE I g p).oracle ()

/-- The oracle of the hub with idealised children, on `HSt`. -/
noncomputable def OI (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    HSt I g → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × HSt I g) :=
  (hubI I g p).oracle ()

/-- After the end, the hub with idealised evaluations answers the end. -/
theorem OE_some (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) (b : Bool)
    (st : isumState (comp I g)) (d : HQ N L SH SQ W A Hs Sec) :
    OE I g p (some b, st) d = PMF.pure (deadA b, (some b, st)) :=
  hub_some _ b st d

/-- After the end, the hub with idealised children answers the end. -/
theorem OI_some (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) (b : Bool)
    (st : isumState (comp I g)) (d : HQ N L SH SQ W A Hs Sec) :
    OI I g p (some b, st) d = PMF.pure (deadA b, (some b, st)) :=
  hub_some _ b st d

/-- At a neutral query the two hub oracles agree up to the state map. -/
theorem OE_neut (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hE : g.E p = false) (st : isumState (comp I g))
    (q : HQ N L SH SQ W A Hs Sec) (hq : Neut I p q) :
    (OE I g p (none, st) q).map (Prod.map id (gm I g p)) = OI I g p (gm I g p (none, st)) q :=
  hub_neut I g p hp hE st q hq

/-- A neutral query keeps the invariant. -/
theorem OE_neut_inv (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (q : HQ N L SH SQ W A Hs Sec) (hq : Neut I p q)
    (hs : RfInv I g p st) : ∀ y ∈ (OE I g p (none, st) q).support, InvE I g p y.2 :=
  neut_inv I g p st q hq hs

/-- The hub with idealised evaluations at a key package. -/
theorem OE_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (m : N) (c : CQ N L SH SQ W A Hs Sec) :
    OE I g p (none, st) ⟨.key m, c⟩ =
      (keyStep (SA := SA) I.u (I.f m) (I.G.dom m) (g.I m) (g.E m || decide (m = p)) (g.P m)
        (st (.key m)).2 c).map fun r =>
        ((⟨.key m, r.1⟩ : HA N SH SA A Hs Sec),
          (endA (⟨.key m, r.1⟩ : HA N SH SA A Hs Sec),
            Function.update st (.key m) (some (), r.2))) := by
  unfold OE
  rw [hub_none, lazyStep_key]
  simp only [evlOr, keyPkg]
  exact PMF.map_comp _ _ _

/-- The hub with idealised children at a key package. -/
theorem OI_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (m : N) (c : CQ N L SH SQ W A Hs Sec) :
    OI I g p (none, st) ⟨.key m, c⟩ =
      (keyStep (SA := SA) I.u (I.f m) (I.G.dom m) (g.I m || I.G.chld p m) (g.E m) (g.P m)
        (st (.key m)).2 c).map fun r =>
        ((⟨.key m, r.1⟩ : HA N SH SA A Hs Sec),
          (endA (⟨.key m, r.1⟩ : HA N SH SA A Hs Sec),
            Function.update st (.key m) (some (), r.2))) := by
  unfold OI
  rw [hub_none, lazyStep_key]
  simp only [idlOr, keyPkg]
  exact PMF.map_comp _ _ _

/-- The program `P` runs alike against the two hubs up to the state map, and keeps the
invariant. -/
def EGood (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) {α : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) (s : HSt I g) : Prop :=
  (OracleAdv.run (OE I g p) P s).map (Prod.map id (gm I g p)) =
      OracleAdv.run (OI I g p) P (gm I g p s) ∧
    ∀ y ∈ (OracleAdv.run (OE I g p) P s).support, InvE I g p y.2

/-- A returned value runs alike. -/
theorem egood_ret (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (a : Unit × HA N SH SA A Hs Sec) (s : HSt I g)
    (hs : InvE I g p s) : EGood I g p (.ret a) s := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp [PMF.pure_map]
  · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hs

/-- A query whose answers run alike. -/
theorem egood_query (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (q : HQ N L SH SQ W A Hs Sec) (k : HA N SH SA A Hs Sec → Pg N L SH SQ SA W A Hs Sec)
    (s : HSt I g)
    (hq : (OE I g p s q).map (Prod.map id (gm I g p)) = OI I g p (gm I g p s) q)
    (hk : ∀ y ∈ (OE I g p s q).support, EGood I g p (k y.1) y.2) :
    EGood I g p (.query q k) s := by
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [OracleAdv.run_query, PMF.map_bind]
    rw [← hq, PMF.bind_map]
    exact PMF.bind_congr_support _ _ _ fun x hx => (hk x hx).1
  · simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    exact (hk z hz).2 y hy

/-- A neutral query followed by programs that run alike. -/
theorem egood_neut (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hE : g.E p = false)
    (q : HQ N L SH SQ W A Hs Sec) (k : HA N SH SA A Hs Sec → Pg N L SH SQ SA W A Hs Sec)
    (st : isumState (comp I g)) (hn : Neut I p q) (hs : RfInv I g p st)
    (hk : ∀ y ∈ (OE I g p (none, st) q).support, InvE I g p y.2 →
      EGood I g p (k y.1) y.2) :
    EGood I g p (.query q k) (none, st) :=
  egood_query I g p q k _ (OE_neut I g p hp hE st q hn)
    fun y hy => hk y hy (OE_neut_inv I g p st q hn hs y hy)

/-- After the end every program runs alike. -/
theorem egood_some (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) {α : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) (b : Bool)
    (st : isumState (comp I g)) :
    EGood I g p P (some b, st) := by
  have hO : ∀ (s : HSt I g) d, s.1 = some b → ∀ x ∈ (OE I g p s d).support, x.2.1 = some b := by
    rintro ⟨lt, st'⟩ d hs x hx
    simp only at hs
    subst hs
    rw [OE_some, PMF.mem_support_pure_iff] at hx
    rw [hx]
  refine ⟨?_, fun y hy e => ?_⟩
  · refine OracleAdv.run_map_state_of_inv _ _ (gm I g p) (fun s => s.1 = some b) hO ?_ P _ rfl
    rintro ⟨lt, st'⟩ d hs
    simp only at hs
    subst hs
    simp only [gm]
    rw [OE_some, OI_some, PMF.pure_map]
    rfl
  · have := AllQ.run_inv (OE I g p) (fun s => s.1 = some b) (fun _ => True)
      (fun s d hs _ => hO s d hs) P (AllQ.true_pred P) _ rfl y hy
    rw [this] at e
    cases e

/-- A forwarded neutral query. -/
theorem egood_fwd (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hE : g.E p = false) (q : HQ N L SH SQ W A Hs Sec)
    (st : isumState (comp I g)) (hn : Neut I p q) (hs : RfInv I g p st) :
    EGood I g p (fwd q) (none, st) :=
  egood_neut I g p hp hE q _ st hn hs fun _ _ hy => egood_ret I g p _ _ hy

/-- A program followed by a function of its output. -/
theorem egood_bind_ret (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) {α β : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) (f : α → β)
    (s : HSt I g) (h : EGood I g p P s) :
    EGood I g p (P.bind fun x => .ret (f x)) s := by
  have e : ∀ (O : HSt I g → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × HSt I g))
      (t : HSt I g), OracleAdv.run O (P.bind fun x => .ret (f x)) t =
        (OracleAdv.run O P t).map fun y => (f y.1, y.2) := by
    intro O t
    rw [OracleAdv.run_bind]
    simp only [OracleAdv.run_ret]
    rfl
  refine ⟨?_, fun y hy => ?_⟩
  · rw [e, e, ← h.1, PMF.map_comp, PMF.map_comp]
    rfl
  · rw [e] at hy
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact h.2 z hz

/-- The invariant holds initially. -/
theorem rfInv_init (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    RfInv I g p (fun i => (none, (comp I g i).init)) := by
  intro h x v hv
  change (kpInit (I.zeroOf p) : KPSt N L SH W A Hs Sec).rf (h, x) = some v at hv
  simp [kpInit] at hv

/-- The state map fixes the initial state. -/
theorem gm_init (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    gm I g p (none, fun i => (none, (comp I g i).init)) =
      (none, fun i => (none, (comp I g i).init)) := by
  change ((none : Option Bool), clr I g p fun i => (none, (comp I g i).init)) =
    (none, fun i => (none, (comp I g i).init))
  congr 1
  unfold clr
  funext i
  by_cases hi : i = .key p
  · subst hi
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hi]

/-- A program that runs alike from every state of the invariant that has not ended runs alike
from every state of the invariant. -/
theorem egood_of_none (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) {α : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α)
    (H : ∀ st, RfInv I g p st → EGood I g p P (none, st)) (s : HSt I g) (hs : InvE I g p s) :
    EGood I g p P s := by
  obtain ⟨_ | b, st⟩ := s
  · exact H st (hs rfl)
  · exact egood_some I g p P b st

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A query that is no evaluation and no honest registration is neutral. -/
theorem neut_of_clean (I : KDInst N L SH SQ SA W A Hs Sec) (p : N)
    (q : HQ N L SH SQ W A Hs Sec) (hq : cleanAt p q)
    (hs : ∀ n h k, I.G.chld p n = true → q ≠ ⟨.key n, .set h true k⟩) : Neut I p q := by
  refine ⟨fun h x e => ?_, hs⟩
  subst e
  exact hq rfl

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A query that is no evaluation and no registration is neutral. -/
theorem neut_of_ne (I : KDInst N L SH SQ SA W A Hs Sec) (p : N)
    (q : HQ N L SH SQ W A Hs Sec) (h1 : ∀ h x, q.2 ≠ .eval h x) (h2 : ∀ h k, q.2 ≠ .set h true k) :
    Neut I p q :=
  ⟨fun h x e => h1 h x (by rw [e]), fun n h k _ e => h2 h k (by rw [e])⟩

/-- A step of the hub with idealised evaluations that hashes: the hashed arguments become `a`
followed by the old ones, the digest of `a` is its hash, and, when the hash is collision-free,
no other hashed argument has that digest. -/
theorem OE_hash_support (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (a : A) (y : HA N SH SA A Hs Sec × HSt I g)
    (hy : y ∈ (OE I g p (none, st) ⟨.hash, .hash a⟩).support) (d : Hs)
    (hd : y.1.2 = .dig d) :
    y.1.1 = .hash ∧ d = I.th a ∧ hl I g y.2.2 = a :: hl I g st ∧
      (g.c = true → ∀ a' ∈ hl I g st, I.th a' = I.th a → a' = a) := by
  unfold OE at hy
  rw [hub_none] at hy
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨-, h2⟩ := hash_step I g p (st .hash).1 (st .hash).2 _ r hr
  simp only at hd
  obtain ⟨h3, h4, h5⟩ := h2 a d rfl hd
  refine ⟨rfl, h3, ?_, h5⟩
  simp only
  rw [hl_update_self I g st r.2]
  exact h4

/-- A presence test of the layer, then a program that runs alike. -/
theorem egood_hasK (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hE : g.E p = false) (h : GH N SH A)
    (k : Pg N L SH SQ SA W A Hs Sec) (hk : ∀ s, InvE I g p s → EGood I g p k s)
    (st : isumState (comp I g)) (hs : RfInv I g p st) :
    EGood I g p (hasK h k) (none, st) := by
  unfold hasK
  refine egood_neut I g p hp hE _ _ st (neut_of_ne I p _ (fun _ _ => nofun) (fun _ _ => nofun))
    hs fun y _ hy => ?_
  obtain ⟨⟨j, ans⟩, s'⟩ := y
  cases ans <;> first | exact hk _ hy | exact egood_ret I g p _ _ hy

/-- A hash of the layer, then programs that run alike at the digest. -/
theorem egood_digK (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hE : g.E p = false) (hc : g.c = true) (a : A)
    (k : Hs → Pg N L SH SQ SA W A Hs Sec) (st : isumState (comp I g)) (hs : RfInv I g p st)
    (hk : ∀ (st2 : isumState (comp I g)) (d : Hs), RfInv I g p st2 → d = I.th a →
      hl I g st2 = a :: hl I g st → (∀ a' ∈ hl I g st, I.th a' = I.th a → a' = a) →
      EGood I g p (k d) (none, st2)) :
    EGood I g p (digK a k) (none, st) := by
  unfold digK
  refine egood_neut I g p hp hE _ _ st (neut_of_ne I p _ (fun _ _ => nofun) (fun _ _ => nofun))
    hs fun y hy hi => ?_
  obtain ⟨⟨j, ans⟩, l, st2⟩ := y
  cases l with
  | some b => exact egood_some I g p _ b st2
  | none =>
    cases ans with
    | dig d =>
      obtain ⟨-, hd, hh, hu⟩ := OE_hash_support I g p st a _ hy d rfl
      exact hk st2 d (hi rfl) hd hh (hu hc)
    | _ => exact egood_ret I g p _ _ hi

/-- The run of an evaluation under `p` against the hub with idealised evaluations. -/
theorem run_evalK_E (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hI : g.I p = true) (hE : g.E p = false) (st : isumState (comp I g)) (h : GH N SH A)
    (hnp : h.name = p) (x : DIn L W Hs) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) :
    OracleAdv.run (OE I g p) (evalK h x k) (none, st) =
      (keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) true true (g.P p) (st (.key p)).2
        (.eval h x)).bind fun r =>
        OracleAdv.run (OE I g p)
          (match r.1 with
            | .key s hon => k s hon
            | a => .ret ((), (⟨.key p, a⟩ : HA N SH SA A Hs Sec)))
          (endA (⟨.key p, r.1⟩ : HA N SH SA A Hs Sec),
            Function.update st (.key p) (some (), r.2)) := by
  unfold evalK
  rw [OracleAdv.run_query, hnp, OE_key, PMF.bind_map]
  simp only [hI, hE, decide_true, Bool.or_true]
  congr 1
  funext ⟨a, σ'⟩
  cases a <;> rfl

/-- The run of an evaluation under `p` against the hub with idealised children. -/
theorem run_evalK_I (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false) (hI : g.I p = true) (st : isumState (comp I g))
    (h : GH N SH A) (hnp : h.name = p) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) :
    OracleAdv.run (OI I g p) (evalK h x k) (none, st) =
      (keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) true (g.E p) (g.P p)
        (st (.key p)).2 (.eval h x)).bind fun r =>
        OracleAdv.run (OI I g p)
          (match r.1 with
            | .key s hon => k s hon
            | a => .ret ((), (⟨.key p, a⟩ : HA N SH SA A Hs Sec)))
          (endA (⟨.key p, r.1⟩ : HA N SH SA A Hs Sec),
            Function.update st (.key p) (some (), r.2)) := by
  unfold evalK
  rw [OracleAdv.run_query, hnp, OI_key, PMF.bind_map]
  simp only [hI, hp, Bool.or_false]
  congr 1
  funext ⟨a, σ'⟩
  cases a <;> rfl

/-- The programs `PE` against the hub with idealised evaluations and `PI` against the hub with
idealised children run alike from the states `sE` and `sI` up to the state map, and the first
keeps the invariant. -/
def EGoodP (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) {α : Type}
    (PE PI : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) (sE sI : HSt I g) :
    Prop :=
  (OracleAdv.run (OE I g p) PE sE).map (Prod.map id (gm I g p)) =
      OracleAdv.run (OI I g p) PI sI ∧
    ∀ y ∈ (OracleAdv.run (OE I g p) PE sE).support, InvE I g p y.2

/-- The component of `p` of the cleared state. -/
theorem clr_key_p (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) :
    clr I g p st (.key p) = ((st (.key p)).1, clrK (st (.key p)).2) := by
  unfold clr
  exact Function.update_self _ _ _

/-- A child handle of `p` of the derivations of `p` meets the registered child of another state
with more hashed arguments. -/
theorem childPt_mono (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st st' : isumState (comp I g)) (hhl : ∀ a ∈ hl I g st, a ∈ hl I g st')
    (h' h : GH N SH A) (x : DIn L W Hs) (hc : ChildPt I g p st h' h x) :
    ChildPt I g p st' h' h x := by
  rcases hc with ⟨n, a, l, h1, h2, h3, h4, h5⟩ | ⟨n, a, h1, h3, h4, h5⟩ | hc | hc
  · exact Or.inl ⟨n, a, l, h1, h2, h3, h4, hhl a h5⟩
  · exact Or.inr (Or.inl ⟨n, a, h1, h3, h4, hhl a h5⟩)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr hc))

/-- The invariant for a state whose table of evaluations has one more entry, at the point of a
registered child. -/
theorem rfInv_ext (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st st' : isumState (comp I g)) (h : GH N SH A) (x : DIn L W Hs) (h' : GH N SH A)
    (hs : RfInv I g p st)
    (hrf : ∀ h0 x0 v0, rfp I g p st' (h0, x0) = some v0 →
      rfp I g p st (h0, x0) = some v0 ∨ (h0 = h ∧ x0 = x))
    (hnew : ChildPt I g p st' h' h x ∧ tb I g st' h'.name h' ≠ none)
    (htb : ∀ n h0, tb I g st n h0 ≠ none → tb I g st' n h0 ≠ none)
    (hhl : ∀ a ∈ hl I g st, a ∈ hl I g st') : RfInv I g p st' := by
  intro h0 x0 v0 hv
  rcases hrf h0 x0 v0 hv with hold | ⟨rfl, rfl⟩
  · obtain ⟨h'', hc, ht⟩ := hs h0 x0 v0 hold
    exact ⟨h'', childPt_mono I g p st st' hhl _ _ _ hc, htb _ _ ht⟩
  · exact ⟨h', hnew.1, hnew.2⟩

/-- The invariant after a step of a key package that keeps the table of evaluations of `p`. -/
theorem rfInv_updK (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (m : N) (b : Option Unit) (σ' : KPSt N L SH W A Hs Sec)
    (hrf : m = p → σ'.rf = rfp I g p st)
    (htab : ∀ h0, tb I g st m h0 ≠ none → σ'.tab h0 ≠ none) (hs : RfInv I g p st) :
    RfInv I g p (Function.update st (.key m) (b, σ')) := by
  refine rfInv_mono I g p st _ ?_ (fun n h0 ht => ?_) (fun a ha => ?_) hs
  · by_cases hm : m = p
    · subst hm
      exact (rfp_update_self I g m st (b, σ')).trans (hrf rfl)
    · exact rfp_update_ne I g p st _ (fun e => hm (by cases e; rfl)) _
  · by_cases hm : m = n
    · subst hm
      intro e
      exact htab h0 ht ((congrFun (tb_update_self I g m st (b, σ')) h0).symm.trans e)
    · rw [tb_update_ne I g n st _ (fun e => hm (by cases e; rfl))]
      exact ht
  · rw [hl_update_ne I g st _ (by simp)]
    exact ha

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A forwarded query runs as the map of the oracle. -/
theorem run_fwd {S : Type} (O : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S))
    (q : HQ N L SH SQ W A Hs Sec) (s : S) :
    OracleAdv.run O (fwd q : Pg N L SH SQ SA W A Hs Sec) s =
      (O s q).map fun y => (((), y.1), y.2) := by
  unfold fwd
  simp only [OracleAdv.run_query, OracleAdv.run_ret]
  exact PMF.bind_pure_comp _ _

/-- The result of a step of the key package of `n`, as a result of the hub. -/
def OutK (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) (n : N)
    (r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) :
    (Unit × HA N SH SA A Hs Sec) × HSt I g :=
  (((), (⟨.key n, r.1⟩ : HA N SH SA A Hs Sec)),
    (endA (⟨.key n, r.1⟩ : HA N SH SA A Hs Sec), Function.update st (.key n) (some (), r.2)))

/-- A forwarded query at the key package of `n` against the hub with idealised evaluations. -/
theorem runE_fwd_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (n : N) (c : CQ N L SH SQ W A Hs Sec) :
    OracleAdv.run (OE I g p) (fwd ⟨.key n, c⟩) (none, st) =
      (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n || decide (n = p))
        (g.P n) (st (.key n)).2 c).map (OutK I g st n) := by
  rw [run_fwd, OE_key, PMF.map_comp]
  rfl

/-- A forwarded query at the key package of `n` against the hub with idealised children. -/
theorem runI_fwd_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (n : N) (c : CQ N L SH SQ W A Hs Sec) :
    OracleAdv.run (OI I g p) (fwd ⟨.key n, c⟩) (none, st) =
      (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n || I.G.chld p n) (g.E n)
        (g.P n) (st (.key n)).2 c).map (OutK I g st n) := by
  rw [run_fwd, OI_key, PMF.map_comp]
  rfl

/-- The registration at a registered handle is the same in the two hubs, whatever the key. -/
theorem setK_registered_E (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (h' : GH N SH A) (hon : Bool) (v : Sec)
    (hreg : tb I g st h'.name h' ≠ none) :
    OracleAdv.run (OE I g p) (setK h' hon v) (none, st) =
      PMF.pure (OutK I g st h'.name (.hdl h', (st (.key h'.name)).2)) := by
  unfold setK
  rw [runE_fwd_key]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hreg
  have : (st (.key h'.name)).2.tab h' = some y := hy
  simp only [keyStep, this, PMF.pure_map]

/-- The registration at a registered handle against the hub with idealised children. -/
theorem setK_registered_I (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (h' : GH N SH A) (hon : Bool) (v : Sec)
    (hreg : tb I g st h'.name h' ≠ none) :
    OracleAdv.run (OI I g p) (setK h' hon v) (none, st) =
      PMF.pure (OutK I g st h'.name (.hdl h', (st (.key h'.name)).2)) := by
  unfold setK
  rw [runI_fwd_key]
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hreg
  have : (st (.key h'.name)).2.tab h' = some y := hy
  simp only [keyStep, this, PMF.pure_map]

/-- The registration of an honest key at an unregistered, non-idealised handle. -/
theorem setK_fresh_E (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (h' : GH N SH A) (v : Sec) (hIn : g.I h'.name = false)
    (hfresh : tb I g st h'.name h' = none) :
    OracleAdv.run (OE I g p) (setK h' true v) (none, st) =
      PMF.pure (OutK I g st h'.name
        (regK (SA := SA) (g.P h'.name) (st (.key h'.name)).2 h' true v)) := by
  unfold setK
  rw [runE_fwd_key]
  have : (st (.key h'.name)).2.tab h' = none := hfresh
  simp [keyStep, this, hIn, PMF.pure_map]

/-- The registration of an honest key at an unregistered, idealised handle samples the key. -/
theorem setK_fresh_I (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (h' : GH N SH A) (w : Sec)
    (hIn : (g.I h'.name || I.G.chld p h'.name) = true)
    (hfresh : tb I g st h'.name h' = none) :
    OracleAdv.run (OI I g p) (setK h' true w) (none, st) =
      I.u.map fun k => OutK I g st h'.name
        (regK (SA := SA) (g.P h'.name) (st (.key h'.name)).2 h' true k) := by
  unfold setK
  rw [runI_fwd_key]
  have : (st (.key h'.name)).2.tab h' = none := hfresh
  simp [keyStep, this, hIn, PMF.map_comp]
  rfl

/-- The map of the state map sends the result of a step at `n` to the result at the cleared
state. -/
theorem gm_OutK (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (n : N) (hn : n ≠ p)
    (r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) :
    Prod.map id (gm I g p) (OutK I g st n r) = OutK I g (clr I g p st) n r := by
  unfold gm OutK
  simp only [Prod.map_apply, id_eq]
  rw [clr_update_ne I g p st (.key n) (fun e => hn (by cases e; rfl))]

/-- A registration of a child handle runs alike against the two hubs. -/
theorem setK_alike (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (hst : RfInv I g p st)
    (h' : GH N SH A) (hn : h'.name ≠ p) (hon : Bool) (v w : Sec)
    (hhyp : (hon = false ∧ v = w) ∨ (hon = true ∧ tb I g st h'.name h' ≠ none)) :
    EGoodP I g p (setK h' hon v) (setK h' hon w) (none, st) (none, clr I g p st) := by
  rcases hhyp with ⟨rfl, rfl⟩ | ⟨rfl, hreg⟩
  · exact egood_fwd I g p hv.acyc hv.parentE _ st
      (neut_of_ne I p _ (fun _ _ => nofun) (fun _ _ e => by cases e)) hst
  · have hσ : clr I g p st (.key h'.name) = st (.key h'.name) :=
      Function.update_of_ne (fun e => hn (by cases e; rfl)) _ _
    have hreg' : tb I g (clr I g p st) h'.name h' ≠ none := by
      unfold tb at hreg ⊢
      rw [hσ]
      exact hreg
    refine ⟨?_, fun y hy => ?_⟩
    · rw [setK_registered_E I g p st h' true v hreg, setK_registered_I I g p _ h' true w hreg',
        PMF.pure_map, gm_OutK I g p st _ hn, hσ]
    · rw [setK_registered_E I g p st h' true v hreg, PMF.support_pure,
        Set.mem_singleton_iff] at hy
      subst hy
      intro _
      exact rfInv_updK I g p st h'.name _ _ (fun e => absurd e hn) (fun h0 ht => ht) hst

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The key package with the value `v` sampled at the point `(h, x)` of the table of
evaluations. -/
def evSt (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (x : DIn L W Hs) (v : Sec) :
    KPSt N L SH W A Hs Sec :=
  { σ with rf := Function.update σ.rf (h, x) (some v) }

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- A registration is refused with an abort or a win, or stores the key at the handle and keeps
the registered handles. -/
theorem regK_alt (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) :
    ((regK (SA := SA) pat σ h hon k).1 = .hdl h ∧
        (regK (SA := SA) pat σ h hon k).2.tab h ≠ none ∧
        (regK (SA := SA) pat σ h hon k).2.rf = σ.rf ∧
        ∀ h0, σ.tab h0 ≠ none → (regK (SA := SA) pat σ h hon k).2.tab h0 ≠ none) ∨
      (regK (SA := SA) pat σ h hon k).1 = .abort ∨ (regK (SA := SA) pat σ h hon k).1 = .win := by
  have key : ∀ h0, σ.tab h0 ≠ none →
      Function.update σ.tab h (some (k, hon)) h0 ≠ none := by
    intro h0 ht
    by_cases e : h0 = h
    · subst e
      simp
    · rw [Function.update_of_ne e]
      exact ht
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · simp only
    grind
  · rcases hp : patAct pat hon hon' with _ | w
    · simp only [hp]
      grind
    · simp only [hp]
      right
      cases w <;> simp

/-- The invariant after the evaluation under `p` that samples a value at the point of a child,
and the registration of the child. -/
theorem rfInv_evalSet (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (hs : RfInv I g p st) (h : GH N SH A) (x : DIn L W Hs)
    (h' : GH N SH A) (hn : h'.name ≠ p) (hcp : ChildPt I g p st h' h x) (v : Sec)
    (b b' : Option Unit) (σ2 : KPSt N L SH W A Hs Sec)
    (hσ2 : σ2.tab h' ≠ none ∧ ∀ h0, (st (.key h'.name)).2.tab h0 ≠ none → σ2.tab h0 ≠ none) :
    RfInv I g p
      (Function.update
        (Function.update st (.key p) (b, evSt (st (.key p)).2 h x v))
        (.key h'.name) (b', σ2)) := by
  have hne : (Ix.key h'.name : Ix N) ≠ .key p := fun e => hn (Ix.key.inj e)
  refine rfInv_ext I g p st _ h x h' hs ?_ ⟨?_, ?_⟩ (fun n0 h0 ht => ?_) (fun a ha => ?_)
  · intro h0 x0 v0 hv0
    have hv1 := ((congrFun ((rfp_update_ne I g p _ (.key h'.name) hne (b', σ2)).trans
      (rfp_update_self I g p st (b, evSt (st (.key p)).2 h x v))) (h0, x0)).symm.trans hv0)
    have hv2 : Function.update (st (.key p)).2.rf (h, x) (some v) (h0, x0) = some v0 := hv1
    by_cases e : (h0, x0) = (h, x)
    · exact Or.inr (Prod.mk.inj e)
    · left
      rw [Function.update_of_ne e] at hv2
      exact hv2
  · refine childPt_mono I g p st _ (fun a ha => ?_) _ _ _ hcp
    rw [hl_update_ne I g _ _ (by simp), hl_update_ne I g _ _ (by simp)]
    exact ha
  · intro e
    exact hσ2.1 ((congrFun (tb_update_self I g h'.name _ (b', σ2)) h').symm.trans e)
  · by_cases e : n0 = h'.name
    · subst e
      intro e'
      exact hσ2.2 h0 ht ((congrFun (tb_update_self I g h'.name _ (b', σ2)) h0).symm.trans e')
    · by_cases e2 : n0 = p
      · rw [e2] at ht ⊢
        intro e'
        exact ht ((congrFun ((tb_update_ne I g p _ (.key h'.name) hne (b', σ2)).trans
          (tb_update_self I g p st (b, evSt (st (.key p)).2 h x v))) h0).symm.trans e')
      · intro e'
        exact ht ((congrFun ((tb_update_ne I g n0 _ (.key h'.name)
          (fun e'' => e (Ix.key.inj e'').symm) (b', σ2)).trans
          (tb_update_ne I g n0 st (.key p) (fun e'' => e2 (Ix.key.inj e'').symm)
          (b, evSt (st (.key p)).2 h x v))) h0).symm.trans e')
  · rw [hl_update_ne I g _ _ (by simp), hl_update_ne I g _ _ (by simp)]
    exact ha

/-- The evaluation of `p` that the two hubs answer alike, followed by the registration of the
child. -/
theorem evalSet_det (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (hs : RfInv I g p st)
    (h : GH N SH A) (x : DIn L W Hs) (h' : GH N SH A) (hnp : h.name = p)
    (hch : I.G.chld p h'.name = true) (rE rI : CA N SH SA A Hs Sec)
    (hE1 : keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) true true (g.P p)
      (st (.key p)).2 (.eval h x) = PMF.pure (rE, (st (.key p)).2))
    (hI1 : keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) true false (g.P p)
      (clrK (st (.key p)).2) (.eval h x) = PMF.pure (rI, clrK (st (.key p)).2))
    (hr : (rE = .refuse ∧ rI = .refuse) ∨ (∃ w, rE = .key w false ∧ rI = .key w false) ∨
      (∃ v w, rE = .key v true ∧ rI = .key w true ∧ tb I g st h'.name h' ≠ none)) :
    EGood I g p (evalK h x fun v hon => setK h' hon v) (none, st) := by
  have hp := hv.acyc
  have hE := hv.parentE
  have hI := hv.parentI
  have hn : h'.name ≠ p := fun e => by
    rw [e, hp] at hch
    exact absurd hch (by simp)
  unfold EGood
  rw [run_evalK_E I g p hI hE st h hnp x, show gm I g p (none, st) = (none, clr I g p st) from rfl,
    run_evalK_I I g p hp hI _ h hnp x, hE, clr_key_p, hE1, hI1]
  erw [PMF.pure_bind, PMF.pure_bind]
  have hσ : clr I g p (Function.update st (.key p) (some (), (st (.key p)).2)) =
      Function.update (clr I g p st) (.key p) (some (), clrK (st (.key p)).2) :=
    clr_update_self I g p st (some (), (st (.key p)).2)
  have hst1 : RfInv I g p (Function.update st (.key p) (some (), (st (.key p)).2)) :=
    rfInv_updK I g p st p _ _ (fun _ => rfl) (fun _ ht => ht) hs
  have conv : ∀ {α : Type} (PE PI : OracleAdv (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec) α),
      EGoodP I g p PE PI (none, Function.update st (.key p) (some (), (st (.key p)).2))
        (none, clr I g p (Function.update st (.key p) (some (), (st (.key p)).2))) →
      EGoodP I g p PE PI (none, Function.update st (.key p) (some (), (st (.key p)).2))
        (none, Function.update (clr I g p st) (.key p) (some (), clrK (st (.key p)).2)) :=
    fun PE PI k => by
      rw [hσ] at k
      exact k
  rcases hr with ⟨rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨v, w, rfl, rfl, hreg⟩
  · exact conv _ _ (egood_ret I g p ((), (⟨.key p, .refuse⟩ : HA N SH SA A Hs Sec)) _
      (fun _ => hst1))
  · exact conv _ _ (setK_alike I g p hv _ hst1 h' hn false w w (Or.inl ⟨rfl, rfl⟩))
  · have hreg' : tb I g (Function.update st (.key p) (some (), (st (.key p)).2)) h'.name h' ≠
        none := by
      rw [tb_update_ne I g _ st _ (fun e => hn (by cases e; rfl))]
      exact hreg
    exact conv _ _ (setK_alike I g p hv _ hst1 h' hn true v w (Or.inr ⟨rfl, hreg'⟩))

/-- The invariant after a sampled evaluation at the point of a registered child. -/
theorem rfInv_sample_reg (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (st : isumState (comp I g)) (hs : RfInv I g p st) (h : GH N SH A) (x : DIn L W Hs)
    (h' : GH N SH A) (hcp : ChildPt I g p st h' h x) (hn : h'.name ≠ p)
    (hreg : tb I g st h'.name h' ≠ none) (v : Sec) (b : Option Unit) :
    RfInv I g p (Function.update st (.key p) (b, evSt (st (.key p)).2 h x v)) := by
  refine rfInv_ext I g p st _ h x h' hs ?_ ⟨?_, ?_⟩ (fun n0 h0 ht => ?_) (fun a ha => ?_)
  · intro h0 x0 v0 hv0
    have hv1 := (congrFun (rfp_update_self I g p st (b, evSt (st (.key p)).2 h x v))
      (h0, x0)).symm.trans hv0
    have hv2 : Function.update (st (.key p)).2.rf (h, x) (some v) (h0, x0) = some v0 := hv1
    by_cases e : (h0, x0) = (h, x)
    · exact Or.inr (Prod.mk.inj e)
    · left
      rw [Function.update_of_ne e] at hv2
      exact hv2
  · exact childPt_mono I g p st _ (fun a ha => by
      rw [hl_update_ne I g _ _ (by simp)]
      exact ha) _ _ _ hcp
  · intro e
    exact hreg ((congrFun (tb_update_ne I g h'.name st (.key p)
      (fun e' => hn (Ix.key.inj e').symm) (b, evSt (st (.key p)).2 h x v)) h').symm.trans e)
  · by_cases e2 : n0 = p
    · rw [e2] at ht ⊢
      intro e
      exact ht ((congrFun (tb_update_self I g p st (b, evSt (st (.key p)).2 h x v)) h0).symm.trans
        e)
    · intro e
      exact ht ((congrFun (tb_update_ne I g n0 st (.key p) (fun e' => e2 (Ix.key.inj e').symm)
        (b, evSt (st (.key p)).2 h x v)) h0).symm.trans e)
  · rw [hl_update_ne I g _ _ (by simp)]
    exact ha

/-- The evaluation of `p` at an unsampled point of an honest key, followed by the registration
of the child. -/
theorem evalSet_samp (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (hs : RfInv I g p st)
    (h : GH N SH A) (x : DIn L W Hs) (h' : GH N SH A) (hnp : h.name = p)
    (hcp : ChildPt I g p st h' h x) (hch : I.G.chld p h'.name = true) (y : Sec × Bool)
    (htab : (st (.key p)).2.tab h = some y) (hy : y.2 = true) (hdom : I.G.dom p x = true)
    (hrf : (st (.key p)).2.rf (h, x) = none) :
    EGood I g p (evalK h x fun v hon => setK h' hon v) (none, st) := by
  have hp := hv.acyc
  have hE := hv.parentE
  have hI := hv.parentI
  have hn : h'.name ≠ p := fun e => by
    rw [e, hp] at hch
    exact absurd hch (by simp)
  have hIn : g.I h'.name = false := hv.childI _ hch
  have hIn' : (g.I h'.name || I.G.chld p h'.name) = true := by simp [hch]
  have hne : (Ix.key h'.name : Ix N) ≠ .key p := fun e => hn (Ix.key.inj e)
  have hE1 : keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) true true (g.P p)
      (st (.key p)).2 (.eval h x) =
      I.u.map fun v => (CA.key v true, evSt (st (.key p)).2 h x v) := by
    simp [keyStep, htab, hdom, hy, hrf, evSt]
  have hI1 : keyStep (SQ := SQ) (SA := SA) I.u (I.f p) (I.G.dom p) true false (g.P p)
      (clrK (st (.key p)).2) (.eval h x) =
      PMF.pure (CA.key (I.f p y.1 x) true, clrK (st (.key p)).2) := by
    have htab' : (clrK (st (.key p)).2).tab h = some y := htab
    simp [keyStep, htab', hdom, hy]
  unfold EGood
  rw [run_evalK_E I g p hI hE st h hnp x, show gm I g p (none, st) = (none, clr I g p st) from rfl,
    run_evalK_I I g p hp hI _ h hnp x, hE, clr_key_p, hE1, hI1]
  erw [PMF.pure_bind, PMF.bind_map]
  have hcl : ∀ v, clr I g p (Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v)) =
      Function.update (clr I g p st) (.key p) (some (), clrK (st (.key p)).2) :=
    fun v => clr_update_self I g p st _
  have hclS : clr I g p st (.key h'.name) = st (.key h'.name) :=
    Function.update_of_ne hne _ _
  have hstn : ∀ v, Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v)
      (.key h'.name) = st (.key h'.name) := fun v => Function.update_of_ne hne _ _
  have htbv : ∀ v, tb I g (Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v))
      h'.name = tb I g st h'.name := fun v =>
    tb_update_ne I g h'.name st (.key p) (fun e' => hn (Ix.key.inj e').symm) _
  by_cases hreg : tb I g st h'.name h' = none
  · have hSn : Function.update (clr I g p st) (.key p) (some (), clrK (st (.key p)).2)
        (.key h'.name) = st (.key h'.name) := (Function.update_of_ne hne _ _).trans hclS
    have hfrS : tb I g (Function.update (clr I g p st) (.key p)
        (some (), clrK (st (.key p)).2)) h'.name h' = none := by
      have := congrFun (tb_update_ne I g h'.name (clr I g p st) (.key p)
        (fun e' => hn (Ix.key.inj e').symm) (some (), clrK (st (.key p)).2)) h'
      refine this.trans ?_
      change (clr I g p st (.key h'.name)).2.tab h' = none
      rw [hclS]
      exact hreg
    have e1 : ∀ v, PMF.map (Prod.map id (gm I g p)) (OracleAdv.run (OE I g p) (setK h' true v)
        (none, Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v))) =
        PMF.pure (OutK I g (Function.update (clr I g p st) (.key p)
          (some (), clrK (st (.key p)).2)) h'.name
          (regK (SA := SA) (g.P h'.name) (st (.key h'.name)).2 h' true v)) := by
      intro v
      rw [setK_fresh_E I g p _ h' v hIn (by rw [htbv v]; exact hreg), PMF.pure_map,
        gm_OutK I g p _ _ hn, hcl v, hstn v]
    refine ⟨?_, fun y' hy' => ?_⟩
    · rw [PMF.map_bind]
      refine (congrArg (fun f => I.u.bind f) (funext e1)).trans
        ((PMF.bind_pure_comp _ _).trans ?_)
      change _ = OracleAdv.run (OI I g p) (setK h' true (I.f p y.1 x))
        (none, Function.update (clr I g p st) (.key p) (some (), clrK (st (.key p)).2))
      rw [setK_fresh_I I g p _ h' _ hIn' hfrS, hSn]
    · obtain ⟨v, -, hy''⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy'
      have hy3 : y' ∈ (OracleAdv.run (OE I g p) (setK h' true v)
          (none, Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v))).support :=
        hy''
      rw [setK_fresh_E I g p _ h' v hIn (by rw [htbv v]; exact hreg), PMF.support_pure,
        Set.mem_singleton_iff] at hy3
      subst hy3
      intro hnone
      rcases regK_alt (SA := SA) (g.P h'.name) _ h' true v with ⟨-, htab', -, hmono⟩ | hab | hwin
      · exact rfInv_evalSet I g p st hs h x h' hn hcp v (some ()) (some ()) _
          ⟨htab', fun h0 ht => hmono h0 (by rw [hstn v]; exact ht)⟩
      · exfalso
        simp [OutK, endA, hab] at hnone
      · exfalso
        simp [OutK, endA, hwin] at hnone
  · have hreg' : tb I g st h'.name h' ≠ none := hreg
    have hk : ∀ v, EGoodP I g p (setK h' true v) (setK h' true (I.f p y.1 x))
        (none, Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v))
        (none, Function.update (clr I g p st) (.key p) (some (), clrK (st (.key p)).2)) := by
      intro v
      have := setK_alike I g p hv _ (rfInv_sample_reg I g p st hs h x h' hcp hn hreg' v (some ()))
        h' hn true v (I.f p y.1 x)
        (Or.inr ⟨rfl, fun e => hreg' ((congrFun (htbv v) h').symm.trans e)⟩)
      exact Eq.mp (congrArg (fun s => EGoodP I g p (setK h' true v) (setK h' true (I.f p y.1 x))
        (none, Function.update st (.key p) (some (), evSt (st (.key p)).2 h x v)) (none, s))
        (hcl v)) this
    refine ⟨?_, fun y' hy' => ?_⟩
    · rw [PMF.map_bind]
      exact Eq.trans (congrArg (fun f => I.u.bind f) (funext fun v => (hk v).1))
        (PMF.bind_const _ _)
    · obtain ⟨v, -, hy''⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy'
      exact (hk v).2 y' hy''

/-- The evaluation of `p` followed by the registration of the child it derives runs alike
against the two hubs and keeps the invariant (the core of `layer_good`): a sampled value at an
unregistered child is a sample at registration; a sampled value at a registered child is
dropped by the state map; a real value under a dishonest parent is registered alike. -/
theorem evalSet_good (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (hs : RfInv I g p st)
    (h : GH N SH A) (x : DIn L W Hs) (h' : GH N SH A) (hnp : h.name = p)
    (hcp : ChildPt I g p st h' h x) (hone : ∀ h'', ChildPt I g p st h'' h x → h'' = h')
    (hch : I.G.chld p h'.name = true) :
    EGood I g p (evalK h x fun v hon => setK h' hon v) (none, st) := by
  rcases htab : (st (.key p)).2.tab h with _ | ⟨k0, hon0⟩
  · have htab' : (clrK (st (.key p)).2).tab h = none := htab
    exact evalSet_det I g p hv st hs h x h' hnp hch .refuse .refuse
      (by simp [keyStep, htab]; rfl) (by simp [keyStep, htab']) (Or.inl ⟨rfl, rfl⟩)
  · have htab' : (clrK (st (.key p)).2).tab h = some (k0, hon0) := htab
    by_cases hdom : I.G.dom p x = true
    · cases hon0
      · exact evalSet_det I g p hv st hs h x h' hnp hch (.key (I.f p k0 x) false)
          (.key (I.f p k0 x) false) (by simp [keyStep, htab, hdom]; rfl)
          (by simp [keyStep, htab', hdom]) (Or.inr (Or.inl ⟨_, rfl, rfl⟩))
      · by_cases hrf : (st (.key p)).2.rf (h, x) = none
        · exact evalSet_samp I g p hv st hs h x h' hnp hcp hch (k0, true) htab rfl hdom hrf
        · obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.1 hrf
          obtain ⟨h'', hc'', hreg⟩ := hs h x v hv'
          have hh : h'' = h' := hone h'' hc''
          rw [hh] at hreg
          exact evalSet_det I g p hv st hs h x h' hnp hch (.key v true)
            (.key (I.f p k0 x) true) (by simp [keyStep, htab, hdom, hv']; rfl)
            (by simp [keyStep, htab', hdom]) (Or.inr (Or.inr ⟨v, _, rfl, rfl, hreg⟩))
    · exact evalSet_det I g p hv st hs h x h' hnp hch .refuse .refuse
        (by simp [keyStep, htab, hdom]; rfl) (by simp [keyStep, htab', hdom])
        (Or.inl ⟨rfl, rfl⟩)

/-- A presence test, a hash and an evaluation at the digest, then the registration of the
child. -/
theorem egood_hasDig (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (hc : g.c = true) (st : isumState (comp I g))
    (hs : RfInv I g p st) (h : GH N SH A) (a : A) (h' : GH N SH A) (xf : Hs → DIn L W Hs)
    (hnp : h.name = p) (hch : I.G.chld p h'.name = true)
    (hcp : ∀ st2, a ∈ hl I g st2 → ChildPt I g p st2 h' h (xf (I.th a)))
    (hone : ∀ st2, (∀ a' ∈ hl I g st2, I.th a' = I.th a → a' = a) →
      ∀ h'', ChildPt I g p st2 h'' h (xf (I.th a)) → h'' = h') :
    EGood I g p (hasK h (digK a fun d => evalK h (xf d) fun v hon => setK h' hon v))
      (none, st) := by
  refine egood_hasK I g p hv.acyc hv.parentE h _ (fun s hs' => egood_of_none I g p _
    (fun st' hst' => ?_) s hs') st hs
  refine egood_digK I g p hv.acyc hv.parentE hc a _ st' hst' fun st2 d hst2 hd hh hu => ?_
  subst hd
  refine evalSet_good I g p hv st2 hst2 h _ h' hnp (hcp st2 (by rw [hh]; exact List.mem_cons_self))
    (hone st2 fun a'' ha'' he => ?_) hch
  rw [hh] at ha''
  rcases List.mem_cons.1 ha'' with e | e
  · exact e
  · exact hu a'' e he

/-- **The registered child at a point is the child that the layer registers**: the expanded
child `n` of `p` at the arguments `a`, after `a` was hashed with no other hashed argument of its
digest. -/
theorem childPt_xpd_unique (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (h : GH N SH A) (n : N) (a : A)
    (l : L) (hn : I.G.kind n = .xpd p) (hlab : I.G.lab n = some l)
    (huniq : ∀ a' ∈ hl I g st, I.th a' = I.th a → a' = a)
    (h'' : GH N SH A) (hc : ChildPt I g p st h'' h (.xpd l (I.th a))) :
    h'' = .xpd n h a := by
  unfold ChildPt at hc
  grind [PrfNodeValid]

/-- The same for the message authentication code child. -/
theorem childPt_mac_unique (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (h : GH N SH A) (n : N) (a : A)
    (hn : I.G.kind n = .mac p)
    (huniq : ∀ a' ∈ hl I g st, I.th a' = I.th a → a' = a)
    (h'' : GH N SH A) (hc : ChildPt I g p st h'' h (.mac (I.th a))) :
    h'' = .xpd n h a := by
  unfold ChildPt at hc
  grind [PrfNodeValid]

/-- The same for the extracted child (one per parent, by `xtrUniq`). -/
theorem childPt_xtr_unique (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (st : isumState (comp I g)) (h h' : GH N SH A)
    (hc' : ChildPt I g p st h' h .xtr) (h'' : GH N SH A) (hc : ChildPt I g p st h'' h .xtr) :
    h'' = h' := by
  unfold ChildPt at hc hc'
  have := hv.xtrUniq
  simp only [KDGraph.chld, KDGraph.keyParent, KDGraph.isXtr] at this
  grind

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A child is a derived name. -/
theorem chld_derived (G : KDGraph N L) (p n : N) (h : G.chld p n = true) : G.derived n = true := by
  unfold KDGraph.chld KDGraph.keyParent at h
  unfold KDGraph.derived
  split at h <;> simp_all

/-- The expand step of a child of `p` runs alike against the two hubs. -/
theorem doXpd_good (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (n : N) (hn : I.G.chld p n = true) (st : isumState (comp I g))
    (hs : RfInv I g p st) (h : GH N SH A) (a : A) :
    EGood I g p (doXpd I n h a) (none, st) := by
  unfold doXpd
  rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | q | q
  all_goals try (dsimp only; exact egood_ret I g p _ _ (fun _ => hs))
  · have hq : p = q := Eq.symm (by simpa [KDGraph.chld, KDGraph.keyParent, hkind] using hn)
    subst hq
    dsimp only
    split_ifs with hc
    · obtain ⟨hnp, -⟩ := hc
      have hgc : g.c = true := hv.hash n hn (by simp [KDGraph.isXpd, hkind])
      rcases hlab : I.G.lab n with _ | l
      · dsimp only
        refine egood_hasK I g p hv.acyc hv.parentE h _ (fun s hs' => egood_of_none I g p _
          (fun st' hst' => ?_) s hs') st hs
        exact egood_digK I g p hv.acyc hv.parentE hgc a _ st' hst' fun _ _ hst2 _ _ _ =>
          egood_ret I g p _ _ (fun _ => hst2)
      · dsimp only
        exact egood_hasDig I g p hv hgc st hs h a (.xpd n h a) (fun d => .xpd l d) hnp hn
          (fun st2 ha => Or.inl ⟨n, a, l, hkind, hlab, rfl, rfl, ha⟩)
          (fun st2 hu h'' hc => childPt_xpd_unique I g p hv st2 h n a l hkind hlab hu h'' hc)
    · exact egood_ret I g p _ _ (fun _ => hs)
  · have hq : p = q := Eq.symm (by simpa [KDGraph.chld, KDGraph.keyParent, hkind] using hn)
    subst hq
    dsimp only
    split_ifs with hc
    · obtain ⟨hnp, -⟩ := hc
      have hgc : g.c = true := hv.hash n hn (by simp [KDGraph.isXpd, hkind])
      exact egood_hasDig I g p hv hgc st hs h a (.xpd n h a) (fun d => .mac d) hnp hn
        (fun st2 ha => Or.inr (Or.inl ⟨n, a, hkind, rfl, rfl, ha⟩))
        (fun st2 hu h'' hc => childPt_mac_unique I g p hv st2 h n a hkind hu h'' hc)
    · exact egood_ret I g p _ _ (fun _ => hs)

/-- The extract step of a child of `p` runs alike against the two hubs. -/
theorem doXtr_good (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (n : N) (hn : I.G.chld p n = true) (st : isumState (comp I g))
    (hs : RfInv I g p st) (h₁ h₂ : GH N SH A) :
    EGood I g p (doXtr I n h₁ h₂) (none, st) := by
  unfold doXtr
  rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, x⟩ | q | q
  all_goals try (dsimp only; exact egood_ret I g p _ _ (fun _ => hs))
  cases x
  · have hq : p = s := Eq.symm (by simpa [KDGraph.chld, KDGraph.keyParent, hkind] using hn)
    subst hq
    dsimp only
    split_ifs with hc
    · obtain ⟨hnp, rfl⟩ := hc
      have hcp : ChildPt I g p st (.xtr n h₁ (.const i)) h₁ .xtr :=
        Or.inr (Or.inr (Or.inr ⟨n, i, hkind, rfl, rfl⟩))
      exact evalSet_good I g p hv st hs h₁ .xtr _ hnp hcp
        (fun h'' hc'' => childPt_xtr_unique I g p hv st h₁ _ hcp h'' hc'') hn
    · exact egood_ret I g p _ _ (fun _ => hs)
  · have hq : p = i := Eq.symm (by simpa [KDGraph.chld, KDGraph.keyParent, hkind] using hn)
    subst hq
    dsimp only
    split_ifs with hc
    · obtain ⟨rfl, hnp⟩ := hc
      have hcp : ChildPt I g p st (.xtr n (.const s) h₂) h₂ .xtr :=
        Or.inr (Or.inr (Or.inl ⟨n, s, hkind, rfl, rfl⟩))
      exact evalSet_good I g p hv st hs h₂ .xtr _ hnp hcp
        (fun h'' hc'' => childPt_xtr_unique I g p hv st h₂ _ hcp h'' hc'') hn
    · exact egood_ret I g p _ _ (fun _ => hs)
  · simp [KDGraph.chld, KDGraph.keyParent, hkind] at hn

/-- A step of the layer of the children at a clean query runs alike against the two hubs and
keeps the invariant. -/
theorem layer_good (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (d : HQ N L SH SQ W A Hs Sec) (hd : cleanAt p d)
    (s : HSt I g) (hs : InvE I g p s) :
    EGood I g p ((layer I (I.G.chld p)).step () d) s := by
  refine egood_of_none I g p _ (fun st hst => ?_) s hs
  have fw : ∀ q : HQ N L SH SQ W A Hs Sec, cleanAt p q →
      (∀ n h k, I.G.chld p n = true → q ≠ ⟨.key n, .set h true k⟩) →
      EGood I g p (fwd q) (none, st) := fun q hq hs' =>
    egood_fwd I g p hv.acyc hv.parentE q st (neut_of_clean I p q hq hs') hst
  obtain ⟨j, c⟩ := d
  rcases j with _ | n | n
  · exact fw _ hd (fun _ _ _ _ e => by cases e)
  · rcases c with ⟨h, hon, k⟩ | h | h | ⟨h, x⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | q | ⟨s', salt⟩
    · by_cases hcn : I.G.chld p n = true
      · have e : (layer I (I.G.chld p)).step () ⟨.key n, .set h hon k⟩ = refuse := by
          simp [layer, hcn, chld_derived I.G p n hcn]
        rw [e]
        exact egood_ret I g p _ _ (fun _ => hst)
      · have e : (layer I (I.G.chld p)).step () ⟨.key n, .set h hon k⟩ =
            fwd ⟨.key n, .set h hon k⟩ := by simp [layer, hcn]
        rw [e]
        exact fw _ hd fun n' h' k' hn' e => hcn (by cases e; exact hn')
    · exact fw _ hd (fun _ _ _ _ e => by cases e)
    · exact fw _ hd (fun _ _ _ _ e => by cases e)
    · exact fw _ hd (fun _ _ _ _ e => by cases e)
    · by_cases hcn : I.G.chld p n = true
      · have e : (layer I (I.G.chld p)).step () ⟨.key n, .xtr h₁ h₂⟩ = doXtr I n h₁ h₂ := by
          simp [layer, hcn]
        rw [e]
        exact doXtr_good I g p hv n hcn st hst h₁ h₂
      · have e : (layer I (I.G.chld p)).step () ⟨.key n, .xtr h₁ h₂⟩ =
            fwd ⟨.key n, .xtr h₁ h₂⟩ := by simp [layer, hcn]
        rw [e]
        exact fw _ hd (fun _ _ _ _ e => by cases e)
    · by_cases hcn : I.G.chld p n = true
      · have e : (layer I (I.G.chld p)).step () ⟨.key n, .xpd h a⟩ = doXpd I n h a := by
          simp [layer, hcn]
        rw [e]
        exact doXpd_good I g p hv n hcn st hst h a
      · have e : (layer I (I.G.chld p)).step () ⟨.key n, .xpd h a⟩ =
            fwd ⟨.key n, .xpd h a⟩ := by simp [layer, hcn]
        rw [e]
        exact fw _ hd (fun _ _ _ _ e => by cases e)
    · exact fw _ hd (fun _ _ _ _ e => by cases e)
    · exact fw _ hd (fun _ _ _ _ e => by cases e)
    · exact fw _ hd (fun _ _ _ _ e => by cases e)
  · exact fw _ hd (fun _ _ _ _ e => by cases e)

/-- The `over` oracles of the hubs at a step of the layer: the map equation and the invariant
on the support. -/
theorem over_step_good (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p) (s : HSt I g) (d : HQ N L SH SQ W A Hs Sec) (hd : cleanAt p d)
    (hs : InvE I g p s) :
    ((((hubE I g p).over (layer I (I.G.chld p))).oracle () ((), s) d).map
        (Prod.map id fun t => (t.1, gm I g p t.2)) =
      (((hubI I g p).over (layer I (I.G.chld p))).oracle () ((), gm I g p s) d)) ∧
    ∀ x ∈ ((((hubE I g p).over (layer I (I.G.chld p))).oracle () ((), s) d)).support,
      InvE I g p x.2.2 := by
  have hb : EGood I g p ((layer I (I.G.chld p)).impl () d) s :=
    egood_bind_ret I g p _ (fun p' : Unit × HA N SH SA A Hs Sec => (p'.2, p'.1)) s
      (layer_good I g p hv d hd s hs)
  have eE : ((hubE I g p).over (layer I (I.G.chld p))).oracle () ((), s) d =
      (OracleAdv.run (OE I g p) ((layer I (I.G.chld p)).impl () d) s).map
        fun x => (x.1.1, (x.1.2, x.2)) := rfl
  have eI : ((hubI I g p).over (layer I (I.G.chld p))).oracle () ((), gm I g p s) d =
      (OracleAdv.run (OI I g p) ((layer I (I.G.chld p)).impl () d) (gm I g p s)).map
        fun x => (x.1.1, (x.1.2, x.2)) := rfl
  rw [eE, eI]
  refine ⟨?_, fun x hx => ?_⟩
  · change PMF.map (Prod.map id fun t : Unit × HSt I g => (t.1, gm I g p t.2)) _ = _
    rw [← hb.1, PMF.map_comp, PMF.map_comp]
    rfl
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    exact hb.2 y hy

/-- **Idealised evaluations of the parent are sampled children.** The modular game whose parent
evaluates a random function accepts as the modular game whose children are sampled at
registration. The state map that clears the table of the random function of `p` commutes with
the linked oracles at the clean queries (`run_map_state_allQ`), under the invariant that, while
the latch has not ended, an evaluated point of the table is the input of a registered child. -/
theorem evl_idl_accept_eq (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hX : AllQ (cleanAt p) X) :
    (modG I (g.evl p) (I.G.chld p)).accept X =
      (modG I (g.idl (I.G.chld p)) (I.G.chld p)).accept X := by
  have h1 : modG I (g.evl p) (I.G.chld p) = (hubE I g p).over (layer I (I.G.chld p)) := by
    unfold modG hub
    rw [comp_evl_re]
  have h2 : modG I (g.idl (I.G.chld p)) (I.G.chld p) =
      (hubI I g p).over (layer I (I.G.chld p)) := by
    unfold modG hub
    rw [comp_idl_re]
  rw [h1, h2]
  have key := run_map_state_allQ (((hubE I g p).over (layer I (I.G.chld p))).oracle ())
    (((hubI I g p).over (layer I (I.G.chld p))).oracle ()) (fun s => (s.1, gm I g p s.2))
    (fun s => InvE I g p s.2) (cleanAt p) ?_ ?_ X hX
    ((hubE I g p).over (layer I (I.G.chld p))).init (fun _ => rfInv_init I g p)
  · unfold KeyedGame.accept
    change (((PMF.pure ()).bind fun k => _) true) = ((PMF.pure ()).bind fun k => _) true
    rw [PMF.pure_bind, PMF.pure_bind]
    have e : (((hubE I g p).over (layer I (I.G.chld p))).init.1,
        gm I g p ((hubE I g p).over (layer I (I.G.chld p))).init.2) =
        ((hubI I g p).over (layer I (I.G.chld p))).init :=
      congrArg (Prod.mk ()) (gm_init I g p)
    have k2 := congrArg (fun m => (PMF.map Prod.fst m) true) key
    simp only [PMF.map_comp] at k2
    rw [← e]
    exact k2
  · intro s d hs hd x hx
    exact (over_step_good I g p hv s.2 d hd hs).2 x hx
  · intro s d hs hd
    obtain ⟨⟨⟩, s⟩ := s
    exact (over_step_good I g p hv s d hd hs).1

/-- **The pseudorandomness node** (BDEFKK Lemmas E.5 and E.6): the hop that idealises the
children of a well-formed parent `p` is bounded by the multi-key pseudorandomness advantage of
the derivation function under `p` at the inputs used under `p`, at the reduction `evalRed` of
`prfRed`. -/
theorem prf_node_le [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (hu : I.u = PMF.uniformFintype Sec) (g : Cfg N) (p : N) (hv : PrfNodeValid I g p)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hX : AllQ (cleanAt p) X) (q : ℕ) (hq : X.IsQueryBound q) :
    KeyedGame.advantage (modG I g (I.G.chld p)) (modG I (g.idl (I.G.chld p)) (I.G.chld p)) X ≤
      KeyedGame.advantage (mkPRF2L (restr (I.f p) (I.G.dom p)) (2 * q))
        (mkPRF2R (DomIn (I.G.dom (W := W) (Hs := Hs) p)) Sec (2 * q))
        (evalRed (I.f p) (I.G.dom p) (I.zeroOf p) I.zero (g.P p) (2 * q) (prfRed I g p X)) := by
  have h1 := prf_step_eq I g p X
  have h2 := evl_idl_accept_eq I g p hv X hX
  have h3 := prfRed_queries I g p hv.acyc X hX q hq
  have h4 := keyPkg_evl_le (SQ := SQ) (SA := SA) I.u hu (I.f p) (I.G.dom p) (I.zeroOf p) I.zero
    (g.P p) hv.parentPat (2 * q) (prfRed I g p X) h3.1 h3.2
  have e : comp I g (.key p) =
      keyPkg I.u (I.f p) (I.G.dom p) (I.zeroOf p) true false (g.P p) := by
    simp [comp, hv.parentI, hv.parentE]
  rw [e, hv.parentI] at h1
  unfold KeyedGame.advantage at h1 ⊢
  rw [← h2, h1]
  exact h4

end Node

section TLS

open CatCrypt.Crypto.TLS.KeySchedule (KSName KH KSF Par Lab LabOK rfcLab bertieLab labOK_rfc
  labOK_bertie SrcReps thScheme xtrScheme xpdScheme)

variable {SH SQ SA W A Hs Sec : Type}
variable [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
variable [Fintype Sec] [Nonempty Sec]
variable [Fintype Hs] [Nonempty Hs]

omit [Fintype Hs] [Nonempty Hs] in
/-- **A pseudorandomness hop of TLS 1.3 at a label table that meets `LabOK`**: the hop `i` of
the generated second chain at a parent `p` is bounded by the multi-key pseudorandomness
advantage of the derivation function under `p` at the inputs used under `p`. -/
theorem tls_prf_hop_le (π : Par SH SQ SA W A Hs Sec)
    (hu : π.u = PMF.uniformFintype Sec) (hlab : LabOK π.lab)
    (hO : ∀ p ∈ (tlsInst π).order, π.O p = false) (i : ℕ) (p : KSName)
    (hi : (secondHops (tlsInst π))[i]? = some (.prf p)) (q : ℕ)
    (B : OracleAdv (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec) Bool)
    (hq : (hopRed (tlsInst π) ((tlsInst π).G.chld p) B).IsQueryBound q) :
    hopTerm (tlsInst π) (tlsSeq2 π) (namesOf (tlsInst π).G (secondHops (tlsInst π))) i B ≤
      KeyedGame.advantage
        (mkPRF2L (restr (tlsF π.F p) ((tlsInst π).G.dom p)) (2 * q))
        (mkPRF2R (DomIn ((tlsInst π).G.dom (W := W) (Hs := Hs) p)) Sec (2 * q))
        (evalRed (tlsF π.F p) ((tlsInst π).G.dom p) ((tlsInst π).zeroOf p) π.F.zero
          ((tlsSeq2 π i).P p) (2 * q)
          (prfRed (tlsInst π) (tlsSeq2 π i) p
            (hopRed (tlsInst π) ((tlsInst π).G.chld p) B))) := by
  have hv := tls_prf_valid π hlab hO i p hi
  have hc := hopRed_clean (tlsInst π) _ p hv B
  have h := prf_node_le (tlsInst π) hu _ p hv _ hc q hq
  unfold hopTerm
  simp only [namesOf, seqOf, hi, Option.elim, Hop.names, Hop.apply]
  exact h

end TLS

end CatCrypt.Crypto.KeySchedule

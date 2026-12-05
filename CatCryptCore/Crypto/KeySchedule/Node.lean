/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Layer
public import CatCryptCore.Crypto.Assumptions.PreimageResistance
public import CatCryptCore.Crypto.OracleAllQ
public import CatCryptCore.GameLang.EagerTable

/-!
# The nodes of a key-derivation graph

The leaf statements of the hops of a key schedule over a key-derivation graph, after Brzuska,
Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss, IACR ePrint 2021/467 ("BDEFKK"). A
pseudorandomness node at a parent `p` is the replacement of the component `p` of the hub
(`advantage_latch_isum_update`): the parent evaluates a random function, and the game with that
parent is the game whose children are sampled. The reduction is the composition of the layer, the
latch and `isumRed`; no state of the game is mapped to a state of the reduction.

Every pseudorandomness term is the multi-key game of the derivation function restricted to the
inputs that the graph uses under the parent (`restr`, `KDGraph.dom`), and every collision term is
the collision search game of the derivation functions of a set of names at the inputs of those
names (`collScheme`). A derivation function is not constrained outside the used inputs.

The predicate "every query satisfies a class" is `OracleAdv.AllQ` of
`CatCryptCore.Crypto.OracleAllQ`.

The open leaves are in `NodeOpen.lean`, and the hash node `hash_node_le` (BDEFKK Lemma D.2) is in
`NodeHash.lean`.

## Main definitions

* `prfRed`, `evalProt`, `evalRed`, `srcRed` — the reductions of a pseudorandomness node and of a
  source node.
* `hashScheme`, `hashAdv`, `collScheme`, `collAdv` — the collision search games of the hash and
  of the derivation functions, and their collision finders.
* `winPr` — the probability of a win.

## Main results

* `prf_step_eq` — the pseudorandomness step (BDEFKK Lemma E.5).
* `keyPkg_evl_le` — a key package with idealised evaluations against the multi-key
  pseudorandomness game (`keyPkg_real_accept`, `keyPkg_ideal_accept`).
* `hopRed_clean`, `prfRed_queries` — the queries of the hop reduction and of `prfRed`.
* `src_node_eq` — the source node (BDEFKK Lemma D.5).
* `pi_node_le` — the pre-image node (BDEFKK Lemma D.7).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource SrcReps findColl hasColl findColl_spec
  absDiff_run_le_bad absDiff_le_bad map_le_map_fun map_le_map_of)
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Adversary CR_Search_Advantage)
open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.PRPPRF (rfOracle keyedOracle)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-! ## Keyed games with a replaced oracle (GameLang candidates) -/

/-- **The keyed game `K` with the oracle `O`**: the keys, states, key distribution and initial
state of `K`. A family of such games has the state type of the family of the games `K`. -/
abbrev reOracle {Q R : Type} (K : KeyedGame Q R)
    (O : K.Key → K.State → Q → PMF (R × K.State)) : KeyedGame Q R :=
  { K with oracle := O }

section ReOracle

variable {ι : Type} [DecidableEq ι] {Qi Ai : ι → Type} {Q R υ : Type}

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **Replaced oracles that agree off a bad set, under a latch and a protocol**: when the
oracles of the components `K` keep the bad states, and from a state that is not bad give at most
the mass of the replaced oracles `O` to every outcome that is not bad, the advantage between the
two games is at most the probability of a bad final state of the first. -/
theorem advantage_over_latch_isum_reOracle_le (K : (i : ι) → KeyedGame (Qi i) (Ai i))
    (O : (i : ι) → (K i).Key → (K i).State → Qi i → PMF (Ai i × (K i).State))
    (w : (Σ i, Ai i) → Option Bool) (dead : Bool → Σ i, Ai i)
    (P : OProt υ Q R (Σ i, Qi i) (Σ i, Ai i)) (B : OracleAdv Q R Bool)
    (bad : ((latch (KeyedGame.isum K) w dead).over P).State → Bool)
    (hmono : ∀ k s d, bad s = true →
      ∀ z ∈ (((latch (KeyedGame.isum K) w dead).over P).oracle k s d).support, bad z.2 = true)
    (hle : ∀ k s d z, bad s = false → bad z.2 = false →
      ((latch (KeyedGame.isum K) w dead).over P).oracle k s d z ≤
        ((latch (KeyedGame.isum fun i => reOracle (K i) (O i)) w dead).over P).oracle k s d z) :
    KeyedGame.advantage ((latch (KeyedGame.isum K) w dead).over P)
        ((latch (KeyedGame.isum fun i => reOracle (K i) (O i)) w dead).over P) B ≤
      ((((latch (KeyedGame.isum K) w dead).over P).keyDist.bind fun k =>
        OracleAdv.run (((latch (KeyedGame.isum K) w dead).over P).oracle k) B
          ((latch (KeyedGame.isum K) w dead).over P).init).map fun y => bad y.2) true := by
  unfold KeyedGame.advantage KeyedGame.accept
  rw [← PMF.map_bind, ← PMF.map_bind]
  refine absDiff_le_bad _ _ bad fun y hy => ?_
  refine (PMF.bind_apply _ _ _).trans_le (le_of_le_of_eq ?_ (PMF.bind_apply _ _ _).symm)
  exact tsum_le_tsum fun k => mul_le_mul' le_rfl
    (CatCrypt.Crypto.TLS.KeySchedule.OracleAdv.run_le_off_bad _ _ bad (hmono k)
      (fun s d z hs hz => hle k s d z hs hz) B _ y hy)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **Replaced oracles identical until a trigger, under a latch and a protocol**: when the
oracles of the components `K` keep the bad states, agree with the replaced oracles `O` and keep
the states good at the calls without the trigger from a good state, and go to bad states at the
calls with the trigger, the advantage between the two games is at most the probability of a bad
final state of the first. -/
theorem advantage_over_latch_isum_reOracle_trig (K : (i : ι) → KeyedGame (Qi i) (Ai i))
    (O : (i : ι) → (K i).Key → (K i).State → Qi i → PMF (Ai i × (K i).State))
    (w : (Σ i, Ai i) → Option Bool) (dead : Bool → Σ i, Ai i)
    (P : OProt υ Q R (Σ i, Qi i) (Σ i, Ai i)) (B : OracleAdv Q R Bool)
    (bad : ((latch (KeyedGame.isum K) w dead).over P).State → Bool)
    (trig : ((latch (KeyedGame.isum K) w dead).over P).State → Q → Bool)
    (hs₀ : bad ((latch (KeyedGame.isum K) w dead).over P).init = false)
    (hmono : ∀ k s d, bad s = true →
      ∀ z ∈ (((latch (KeyedGame.isum K) w dead).over P).oracle k s d).support, bad z.2 = true)
    (hoff : ∀ k s d, bad s = false → trig s d = false →
      ((latch (KeyedGame.isum fun i => reOracle (K i) (O i)) w dead).over P).oracle k s d =
        ((latch (KeyedGame.isum K) w dead).over P).oracle k s d ∧
      ∀ z ∈ (((latch (KeyedGame.isum K) w dead).over P).oracle k s d).support, bad z.2 = false)
    (hon : ∀ k s d, bad s = false → trig s d = true →
      ∀ z ∈ (((latch (KeyedGame.isum K) w dead).over P).oracle k s d).support, bad z.2 = true) :
    KeyedGame.advantage ((latch (KeyedGame.isum K) w dead).over P)
        ((latch (KeyedGame.isum fun i => reOracle (K i) (O i)) w dead).over P) B ≤
      ((((latch (KeyedGame.isum K) w dead).over P).keyDist.bind fun k =>
        OracleAdv.run (((latch (KeyedGame.isum K) w dead).over P).oracle k) B
          ((latch (KeyedGame.isum K) w dead).over P).init).map fun y => bad y.2) true := by
  refine (absDiff_run_le_bad _ (fun k => ((latch (KeyedGame.isum K) w dead).over P).oracle k)
    (fun k => ((latch (KeyedGame.isum fun i => reOracle (K i) (O i)) w dead).over P).oracle k)
    bad trig _ hs₀ hmono hoff hon B).trans (le_of_eq ?_)
  rw [PMF.map_bind]

end ReOracle

/-! ## The pseudorandomness node -/

section AllQ

variable {Q R Q' R' β σ : Type}

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **A reduction through `Rp` of a program whose queries meet `P`** keeps an invariant kept by
the programs of `Rp` at the queries of `P`. -/
theorem AllQ.run_simRed_inv {υ U : Type} (Rp : OProt υ Q R Q' R') (O : U → Q' → PMF (R' × U))
    (Inv : U → Prop) (P : Q → Prop)
    (hstep : ∀ t q u, P q → Inv u → ∀ x ∈ (OracleAdv.run O (Rp.impl t q) u).support, Inv x.2)
    (Y : OracleAdv Q R Bool) (hY : AllQ P Y) (u : U) (hu : Inv u) :
    ∀ x ∈ (OracleAdv.run O (Rp.simRed Y) u).support, Inv x.2 := by
  intro x hx
  unfold OProt.simRed at hx
  rw [OracleAdv.run_bind, OracleAdv.run_simulate] at hx
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, ⟨z, hz, rfl⟩, hx⟩ := hx
  simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  refine AllQ.run_inv (OracleAdv.simOracle Rp.impl O) (fun p => Inv p.2) P ?_ Y hY _ hu z hz
  intro p d hp hd w hw
  simp only [OracleAdv.simOracle, PMF.support_map, Set.mem_image] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact hstep p.1 d p.2 hd hp w' hw'

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **State maps on counted queries.** A map `f` of oracle states that commutes with the oracle
calls at the queries of `P` asked at a counter below `M`, from the states of the counted
invariant `Inv`, commutes with the runs of a program with at most `n` queries of `P` started at
a counter `c` with `c + n ≤ M`. -/
theorem run_map_state_of_bound {S S' α : Type} (O : S → Q → PMF (R × S))
    (O' : S' → Q → PMF (R × S')) (f : S → S') (Inv : ℕ → S → Prop) (P : Q → Prop) (M : ℕ)
    (hInv : ∀ c s d, c < M → P d → Inv c s → ∀ x ∈ (O s d).support, Inv (c + 1) x.2)
    (hO : ∀ c s d, c < M → P d → Inv c s → (O s d).map (Prod.map id f) = O' (f s) d)
    (X : OracleAdv Q R α) (n : ℕ) (hX : X.IsQueryBound n) (hP : AllQ P X) (c : ℕ)
    (hc : c + n ≤ M) (s : S) (hs : Inv c s) :
    (OracleAdv.run O X s).map (Prod.map id f) = OracleAdv.run O' X (f s) := by
  induction X generalizing n c s with
  | ret a => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b n (hX b) (hP b) c hc s hs)
  | query d k ih =>
    cases n with
    | zero => exact hX.elim
    | succ n =>
      simp only [OracleAdv.run_query, PMF.map_bind]
      rw [← hO c s d (by omega) hP.1 hs, PMF.bind_map]
      exact PMF.bind_congr_support _ _ _ fun x hx =>
        ih x.1 n (hX x.1) (hP.2 x.1) (c + 1) (by omega) x.2 (hInv c s d (by omega) hP.1 hs x hx)

end AllQ

/-- A derivation function restricted to the inputs of `dom`. -/
def restr (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool) (k : Sec) (x : DomIn dom) :
    Sec :=
  f k x.1

/-- **The reduction of the pseudorandomness node of `p` to the key package of `p`**: the
adversary of the modular game through the layer of the children, the latch, and the indexed
sum of the other components. -/
noncomputable def prfRed (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool :=
  isumRed (.key p) (fun j : {j : Ix N // j ≠ .key p} => comp I g j.1)
    ((latchProt endA deadA).simRed ((layer I (I.G.chld p)).simRed X))

/-- **The evaluation step of a node is the replacement of the component `p`.** The advantage
between the modular games with real and with idealised evaluations of `p` is the advantage of
`prfRed` between the two key packages of `p`. -/
theorem prf_step_eq (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g (I.G.chld p)) (modG I (g.evl p) (I.G.chld p)) X =
      KeyedGame.advantage (comp I g (.key p))
        (keyPkg I.u (I.f p) (I.G.dom p) (I.zeroOf p) (g.I p) true (g.P p)) (prfRed I g p X) := by
  unfold modG hub prfRed
  rw [KeyedGame.advantage_over, comp_evl I g p, advantage_latch_isum_update]

/-- The state of the reduction of a key package to the multi-key game: the key package with the
zero key in place of the honest keys, the key index of each honest handle, and the number of
indices given. -/
structure EvSt (N L SH W A Hs Sec : Type) (Nk : ℕ) where
  /-- The key package. -/
  σ : KPSt N L SH W A Hs Sec
  /-- The key index of an honest handle. -/
  ind : GH N SH A → Option (Fin Nk)
  /-- The number of indices given. -/
  cnt : ℕ

/-- **The key package over the multi-key game.** An honest `SET` of a new handle registers the
zero key and gives the handle the next key index; an evaluation at an honest handle and an input
of `dom` asks the multi-key game at its index; a `GET` of an honest handle is refused; dishonest
keys are handled as by the key package. -/
noncomputable def evalProt (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (zero : Sec) (pat : Pat) (Nk : ℕ) :
    OProt (EvSt N L SH W A Hs Sec Nk) (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)
      (Fin Nk × DomIn dom) Sec where
  init := ⟨kpInit z, fun _ => none, 0⟩
  step t q :=
    match q with
    | .set h hon k =>
      match t.σ.tab h with
      | some _ => .ret (t, .hdl h)
      | none =>
        if hon then
          if hc : t.cnt < Nk then
            let r := regK (SA := SA) pat t.σ h true zero
            .ret (⟨r.2, Function.update t.ind h (some ⟨t.cnt, hc⟩), t.cnt + 1⟩, r.1)
          else .ret (t, .refuse)
        else
          let r := regK (SA := SA) pat t.σ h false k
          .ret ({ t with σ := r.2 }, r.1)
    | .get h =>
      match t.ind h, t.σ.tab h with
      | none, some x => .ret (t, .key x.1 x.2)
      | _, _ => .ret (t, .refuse)
    | .has h =>
      match t.σ.tab h with
      | some _ => .ret (t, .hdl h)
      | none => .ret (t, .refuse)
    | .eval h x =>
      match t.σ.tab h with
      | none => .ret (t, .refuse)
      | some y =>
        if hx : dom x = true then
          match t.ind h with
          | some j => .query (j, ⟨x, hx⟩) fun v => .ret (t, .key v true)
          | none => .ret (t, .key (f y.1 x) y.2)
        else .ret (t, .refuse)
    | _ => .ret (t, .refuse)

/-- **The reduction of a key package to the multi-key pseudorandomness game** (BDEFKK
Lemma E.6, `R^alg`). -/
noncomputable def evalRed (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (zero : Sec) (pat : Pat) (Nk : ℕ)
    (D : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) :
    OracleAdv (Fin Nk × DomIn dom) Sec Bool :=
  (evalProt f dom z zero pat Nk).simRed D

/-- A query of a component that is not a `GET`. -/
def notGet : CQ N L SH SQ W A Hs Sec → Prop
  | .get _ => False
  | _ => True

/-- The state of a key package with every honest key replaced by `zero`. -/
def zeroHon (zero : Sec) (σ : KPSt N L SH W A Hs Sec) : KPSt N L SH W A Hs Sec where
  tab h := (σ.tab h).map fun y => if y.2 then (zero, true) else y
  log := σ.log.map fun e => if e.2.2 then (e.1, zero, true) else e
  rf := σ.rf

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [Fintype N] in
/-- Replacing honest keys keeps the test for a dishonest key of a value. -/
theorem any_zeroHon (zero k : Sec) (σ : KPSt N L SH W A Hs Sec) :
    (zeroHon zero σ).log.any (fun e => decide (e.2.1 = k) && !e.2.2) =
      σ.log.any (fun e => decide (e.2.1 = k) && !e.2.2) := by
  simp only [zeroHon, List.any_map]
  congr 1
  funext e
  by_cases h : e.2.2 <;> simp [h]

/-- The state of a key package with the key `k` of honesty `hon` stored and logged at `h`. -/
def putK (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    KPSt N L SH W A Hs Sec :=
  { σ with tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] }

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- Unfolding lemma of `regK`, with the stored state written by `putK`. -/
theorem regK_eq (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) :
    regK (SA := SA) pat σ h hon k =
      match logHonP σ.log k with
      | none => (.hdl h, putK σ h hon k)
      | some hon' =>
        match patAct pat hon hon' with
        | none => (.hdl h, putK σ h hon k)
        | some w => (if w then .win else .abort, σ) := rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- Storing a key commutes with replacing the honest keys. -/
theorem zeroHon_putK (zero : Sec) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) :
    zeroHon zero (putK σ h hon k) = putK (zeroHon zero σ) h hon (if hon then zero else k) := by
  cases hon
  · simp only [zeroHon, putK, List.map_append, List.map_cons, List.map_nil,
      Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext h'
    by_cases e : h' = h
    · subst e; simp
    · simp [e]
  · simp only [zeroHon, putK, List.map_append, List.map_cons, List.map_nil, ↓reduceIte]
    congr 1
    funext h'
    by_cases e : h' = h
    · subst e; simp
    · simp [e]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- **Registration at a pattern that does not act on an honest key commutes with replacing the
honest keys.** -/
theorem regK_zeroHon (zero : Sec) (pat : Pat) (hpat : pat = .Z ∨ pat = .D)
    (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    ((regK (SA := SA) pat σ h hon k).1, zeroHon zero (regK (SA := SA) pat σ h hon k).2) =
      regK (SA := SA) pat (zeroHon zero σ) h hon (if hon then zero else k) := by
  have hput : zeroHon zero (putK σ h hon k) =
      putK (zeroHon zero σ) h hon (if hon then zero else k) := zeroHon_putK zero σ h hon k
  have hany := any_zeroHon zero k σ
  rcases hpat with rfl | rfl
  · cases hon
    · simp only [regK_eq, patAct, Bool.false_eq_true, ↓reduceIte]
      split <;> split <;> simp_all
    · simp only [regK_eq, patAct, ↓reduceIte]
      split <;> split <;> simp_all
  · cases hon
    · by_cases ha : σ.log.any (fun e => decide (e.2.1 = k) && !e.2.2) = true
      · have h1 : logHonP σ.log k = some false := by simp [logHonP, ha]
        have h2 : logHonP (zeroHon zero σ).log k = some false := by simp [logHonP, hany, ha]
        simp only [regK_eq, h1, h2, patAct, Bool.not_false, Bool.and_self, ↓reduceIte,
          Bool.false_eq_true]
      · have hne : ∀ l : List (GH N SH A × Sec × Bool),
            l.any (fun e => decide (e.2.1 = k) && !e.2.2) ≠ true →
            logHonP l k = none ∨ logHonP l k = some true := by
          intro l hl
          unfold logHonP
          simp only [hl, Bool.false_eq_true, ↓reduceIte]
          split <;> simp
        rcases hne _ ha with h1 | h1 <;> rcases hne _ (hany ▸ ha) with h2 | h2 <;>
          simp [regK_eq, h1, h2, patAct, hput]
    · simp only [regK_eq, patAct, ↓reduceIte]
      split <;> split <;> simp_all
      split <;> rfl

section Gen

variable {τ Q R Q' R' U : Type}

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The simulated oracle at a step without queries. -/
theorem simOracle_of_ret (P : OProt τ Q R Q' R') (O : U → Q' → PMF (R' × U)) (t : τ) (u : U)
    (q : Q) (t' : τ) (a : R) (h : P.step t q = .ret (t', a)) :
    OracleAdv.simOracle P.impl O (t, u) q = PMF.pure (a, (t', u)) := by
  simp [OracleAdv.simOracle, OProt.impl, h, PMF.pure_map]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The simulated oracle at a step with one query. -/
theorem simOracle_of_query (P : OProt τ Q R Q' R') (O : U → Q' → PMF (R' × U)) (t : τ)
    (u : U) (q : Q) (t' : τ) (d : Q') (g : R' → R)
    (h : P.step t q = .query d fun v => .ret (t', g v)) :
    OracleAdv.simOracle P.impl O (t, u) q = (O u d).map fun r => (g r.1, (t', r.2)) := by
  simp only [OracleAdv.simOracle, OProt.impl, h, OracleAdv.bind, OracleAdv.run_query,
    OracleAdv.run_ret, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext r
  simp [PMF.pure_map]

end Gen

/-- The query with the key of an honest `SET` replaced by `zero`. -/
def zq (zero : Sec) : CQ N L SH SQ W A Hs Sec → CQ N L SH SQ W A Hs Sec
  | .set h hon k => .set h hon (if hon then zero else k)
  | q => q

omit [Fintype N] in
/-- **A key package with idealised evaluations, with its honest keys replaced by `zero`**, is
the key package that registers `zero` for an honest key, at a query that is not a `GET`. -/
theorem keyStep_zeroHon (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (zero : Sec) (pat : Pat) (hpat : pat = .Z ∨ pat = .D) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (hq : notGet q) :
    (keyStep (SA := SA) u f dom true true pat σ q).map (Prod.map id (zeroHon zero)) =
      keyStep (SA := SA) u f dom false true pat (zeroHon zero σ) (zq zero q) := by
  cases q with
  | set h hon k =>
    have ht : (zeroHon zero σ).tab h = (σ.tab h).map fun y => if y.2 then (zero, true) else y :=
      rfl
    simp only [keyStep, zq, ht]
    cases e : σ.tab h with
    | some y => simp [PMF.pure_map]
    | none =>
      simp only [Option.map_none, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, PMF.map_comp]
      have hr := fun k' => regK_zeroHon (SA := SA) zero pat hpat σ h hon k'
      cases hon
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map] at hr ⊢
        simp only [Function.comp_apply, Prod.map, id]
        rw [hr]
      · simp only [↓reduceIte] at hr ⊢
        simp only [Function.comp_def, Prod.map, id, hr]
        rw [PMF.pure_map]
        exact PMF.map_const _ _
  | get h => exact hq.elim
  | has h =>
    simp only [keyStep, zq]
    cases e : σ.tab h <;> simp [zeroHon, e, PMF.pure_map]
  | eval h x =>
    simp only [keyStep, zq]
    cases e : σ.tab h with
    | none => simp [zeroHon, e, PMF.pure_map]
    | some y =>
      obtain ⟨k, b⟩ := y
      cases b <;> cases hd : dom x
      · simp [zeroHon, e, PMF.pure_map]
      · simp [zeroHon, e, PMF.pure_map]
      · simp [zeroHon, e, PMF.pure_map]
      · cases hr : σ.rf (h, x) <;>
          simp [zeroHon, e, hr, PMF.pure_map, PMF.map_comp, Function.comp_def]
  | _ => simp [keyStep, zq, PMF.pure_map]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- Registration reads and writes only the key table and the log. -/
theorem regK_rf (pat : Pat) (σ : KPSt N L SH W A Hs Sec)
    (ρ : GH N SH A × DIn L W Hs → Option Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    regK (SA := SA) pat { σ with rf := ρ } h hon k =
      ((regK (SA := SA) pat σ h hon k).1,
        { (regK (SA := SA) pat σ h hon k).2 with rf := ρ }) := by
  simp only [regK_eq]
  split <;> (try split) <;> rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- Registration of an honest key at a pattern that does not act on an honest key stores it. -/
theorem regK_hon (pat : Pat) (hpat : pat = .Z ∨ pat = .D) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (k : Sec) :
    regK (SA := SA) pat σ h true k = (.hdl h, putK σ h true k) := by
  simp only [regK_eq]
  split
  · rfl
  · rcases hpat with rfl | rfl <;> simp [patAct]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- Registration of a dishonest key at a pattern that does not act on an honest key stores it or
aborts. -/
theorem regK_dis (pat : Pat) (hpat : pat = .Z ∨ pat = .D) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (k : Sec) :
    regK (SA := SA) pat σ h false k = (.hdl h, putK σ h false k) ∨
      regK (SA := SA) pat σ h false k = (.abort, σ) := by
  simp only [regK_eq]
  split
  · exact Or.inl rfl
  · rcases hpat with rfl | rfl
    · exact Or.inl rfl
    · simp only [patAct, Bool.not_false, Bool.true_and]
      split <;> simp_all

/-- The entry of a table of a random function at `a`, with the equality test of a decidable
equality (as in `rfOracle`). -/
def rfLookup {D Y : Type} [DecidableEq D] (l : List (D × Y)) (a : D) : Option Y :=
  l.lookup a

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The entry of an extended table. -/
theorem rfLookup_cons {D Y : Type} [DecidableEq D] (a b : D) (v : Y) (l : List (D × Y)) :
    rfLookup ((a, v) :: l) b = if b = a then some v else rfLookup l b := by
  unfold rfLookup
  by_cases e : b = a
  · subst e; simp [List.lookup]
  · have : (b == a) = false := by simpa using e
    simp only [List.lookup, this, e, ↓reduceIte]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A key outside a table has no entry. -/
theorem rfLookup_none {D Y : Type} [DecidableEq D] (a : D) (l : List (D × Y))
    (h : ∀ e ∈ l, e.1 ≠ a) : rfLookup l a = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, b⟩ := e
    have hk : ¬ a = k := fun e => h _ List.mem_cons_self e.symm
    rw [rfLookup_cons]
    simp only [hk, ↓reduceIte]
    exact ih fun e he => h e (List.mem_cons_of_mem _ he)

/-- The key package seen through the multi-key random function: the key package of the
reduction state, with the table of its evaluations read from the table of the random function
at the key index of the handle. -/
def rfView {dom : DIn L W Hs → Bool} {Nk : ℕ}
    (s : EvSt N L SH W A Hs Sec Nk × List ((Fin Nk × DomIn dom) × Sec)) :
    KPSt N L SH W A Hs Sec :=
  { s.1.σ with
    rf := fun hx => if hd : dom hx.2 = true then
      (s.1.ind hx.1).bind fun j => rfLookup s.2 (j, ⟨hx.2, hd⟩) else none }

/-- The invariant of the reduction state against the random function, at the counter `c`. -/
def InvZ {dom : DIn L W Hs → Bool} {Nk : ℕ} (zero : Sec) (c : ℕ)
    (s : EvSt N L SH W A Hs Sec Nk × List ((Fin Nk × DomIn dom) × Sec)) : Prop :=
  s.1.cnt ≤ c ∧
  (∀ h j, s.1.ind h = some j → j.val < s.1.cnt ∧ s.1.σ.tab h = some (zero, true)) ∧
  (∀ h y, s.1.σ.tab h = some y → s.1.ind h = none → y.2 = false) ∧
  (∀ h h' j, s.1.ind h = some j → s.1.ind h' = some j → h = h') ∧
  (∀ e ∈ s.2, e.1.1.val < s.1.cnt) ∧
  s.1.σ.rf = fun _ => none

section Sim

variable [Fintype Sec] [Nonempty Sec] (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
  (z : Option (GH N SH A × Sec)) (zero : Sec) (pat : Pat) (Nk : ℕ)

omit [Fintype N] in
/-- A `SET` against the reduction state and the random function. -/
theorem evalSim_set (u : PMF Sec) (hpat : pat = .Z ∨ pat = .D) (c : ℕ) (hc : c < Nk)
    (t : EvSt N L SH W A Hs Sec Nk) (l : List ((Fin Nk × DomIn dom) × Sec))
    (hs : InvZ zero c (t, l)) (h : GH N SH A) (hon : Bool) (k : Sec) :
    (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) (.set h hon k)).map
        (Prod.map id rfView) =
      keyStep (SQ := SQ) (SA := SA) u f dom false true pat (rfView (t, l))
        (zq zero (.set h hon k)) ∧
    ∀ x ∈ (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) (.set h hon k)).support,
      InvZ zero (c + 1) x.2 := by
  obtain ⟨hcnt, hind, hdis, hinj, hl, hrf⟩ := hs
  change t.cnt ≤ c at hcnt
  simp only at hind hdis hinj hl hrf
  have htab : (rfView (t, l)).tab = t.σ.tab := rfl
  cases e : t.σ.tab h with
  | some y =>
    have hstep : (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t (.set h hon k) =
        .ret (t, .hdl h) := by simp [evalProt, e]
    rw [simOracle_of_ret _ _ _ _ _ _ _ hstep]
    refine ⟨?_, ?_⟩
    · simp [keyStep, zq, htab, e, PMF.pure_map]
    · intro x hx
      rw [PMF.mem_support_pure_iff] at hx
      subst hx
      exact ⟨by grind, hind, hdis, hinj, hl, hrf⟩
  | none =>
    have hin : t.ind h = none := by
      cases hi : t.ind h with
      | none => rfl
      | some j => grind
    cases hon with
    | true =>
      have hlt : t.cnt < Nk := by omega
      have hstep : (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t
          (.set h true k) = .ret (⟨putK t.σ h true zero,
            Function.update t.ind h (some ⟨t.cnt, hlt⟩), t.cnt + 1⟩, .hdl h) := by
        simp [evalProt, e, hlt, regK_hon pat hpat]
      rw [simOracle_of_ret _ _ _ _ _ _ _ hstep]
      refine ⟨?_, ?_⟩
      · simp only [keyStep, zq, e, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
          PMF.pure_map, rfView]
        rw [regK_rf, regK_hon pat hpat]
        simp only [Prod.map, id]
        congr 3
        simp only [rfView]
        congr 1
        funext hx
        obtain ⟨h', x'⟩ := hx
        by_cases hd : dom x' = true
        · simp only [hd, ↓reduceDIte]
          by_cases e' : h' = h
          · subst e'
            rw [Function.update_self, hin]
            exact rfLookup_none _ _ fun x hx' e2 => by
              have := hl x hx'
              rw [e2] at this
              simp at this
          · rw [Function.update_of_ne e']
        · simp [hd]
      · intro x hx
        rw [PMF.mem_support_pure_iff] at hx
        subst hx
        refine ⟨by simp only; omega, fun h' j hj => ?_, fun h' y hy hn => ?_,
          fun h₁ h₂ j h₁j h₂j => ?_, fun e he => ?_, hrf⟩ <;> simp only [putK] at * <;> grind
    | false =>
      have hstep : (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t
          (.set h false k) = .ret ({ t with σ := (regK (SA := SA) pat t.σ h false k).2 },
            (regK (SA := SA) pat t.σ h false k).1) := by
        simp [evalProt, e]
      rw [simOracle_of_ret _ _ _ _ _ _ _ hstep]
      refine ⟨?_, ?_⟩
      · simp only [keyStep, zq, e, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
          PMF.pure_map, rfView]
        conv_rhs => rw [regK_rf]
        rfl
      · intro x hx
        rw [PMF.mem_support_pure_iff] at hx
        subst hx
        rcases regK_dis (SA := SA) pat hpat t.σ h k with hr | hr <;> rw [hr] <;>
          refine ⟨by simp only; omega, fun h' j hj => ?_, fun h' y hy hn => ?_,
            fun h₁ h₂ j h₁j h₂j => ?_, fun e he => ?_, ?_⟩ <;> simp only [putK] at * <;> grind

omit [Fintype N] in
/-- An evaluation against the reduction state and the random function. -/
theorem evalSim_eval (u : PMF Sec) (hu : u = PMF.uniformFintype Sec) (c : ℕ)
    (t : EvSt N L SH W A Hs Sec Nk) (l : List ((Fin Nk × DomIn dom) × Sec))
    (hs : InvZ zero c (t, l)) (h : GH N SH A) (x : DIn L W Hs) :
    (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) (.eval h x)).map
        (Prod.map id rfView) =
      keyStep (SQ := SQ) (SA := SA) u f dom false true pat (rfView (t, l))
        (zq zero (.eval h x)) ∧
    ∀ y ∈ (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) (.eval h x)).support,
      InvZ zero (c + 1) y.2 := by
  obtain ⟨hcnt, hind, hdis, hinj, hl, hrf⟩ := hs
  change t.cnt ≤ c at hcnt
  simp only at hind hdis hinj hl hrf
  have hinv : InvZ zero (c + 1) (t, l) := ⟨by simp only; omega, hind, hdis, hinj, hl, hrf⟩
  have htab : (rfView (t, l)).tab = t.σ.tab := rfl
  have hret : ∀ a, (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t (.eval h x) =
      .ret (t, a) →
      (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) (.eval h x)) =
        PMF.pure (a, (t, l)) := fun a ha => simOracle_of_ret _ _ _ _ _ _ _ ha
  cases e : t.σ.tab h with
  | none =>
    rw [hret .refuse (by simp [evalProt, e])]
    refine ⟨by simp [keyStep, zq, htab, e, PMF.pure_map], fun y hy => ?_⟩
    rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact hinv
  | some y =>
    by_cases hd : dom x = true
    · cases hi : t.ind h with
      | none =>
        have hy2 := hdis h y e hi
        rw [hret (.key (f y.1 x) y.2) (by simp [evalProt, e, hd, hi])]
        refine ⟨by simp [keyStep, zq, htab, e, hd, hy2, PMF.pure_map], fun y hy => ?_⟩
        rw [PMF.mem_support_pure_iff] at hy
        subst hy
        exact hinv
      | some j =>
        have hy : y = (zero, true) := by
          have := (hind h j hi).2
          rw [e] at this
          exact Option.some_injective _ this
        subst hy
        have hstep : (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t (.eval h x) =
            .query (j, ⟨x, hd⟩) fun v => .ret (t, .key v true) := by
          simp [evalProt, e, hd, hi]
        rw [simOracle_of_query _ _ _ _ _ _ _ _ hstep]
        have hrv : (rfView (t, l)).rf (h, x) = rfLookup l (j, ⟨x, hd⟩) := by
          simp [rfView, hd, hi]
        have hro : ∀ r : List ((Fin Nk × DomIn dom) × Sec),
            rfOracle r (j, ⟨x, hd⟩) = match rfLookup r (j, ⟨x, hd⟩) with
              | some v => PMF.pure (v, r)
              | none => (PMF.uniformFintype Sec).map fun v => (v, ((j, ⟨x, hd⟩), v) :: r) :=
          fun _ => rfl
        rw [hro]
        cases hlk : rfLookup l (j, ⟨x, hd⟩) with
        | some v =>
          refine ⟨?_, ?_⟩
          · simp [keyStep, zq, htab, e, hd, hrv, hlk, PMF.pure_map]
          · intro y hy
            simp only [PMF.pure_map, PMF.mem_support_pure_iff] at hy
            subst hy
            exact hinv
        | none =>
          refine ⟨?_, ?_⟩
          · simp only [keyStep, zq, htab, e, hd, hrv, hlk, ↓reduceIte, Bool.and_self,
              PMF.map_comp, hu]
            congr 1
            funext v
            simp only [Function.comp_apply, Prod.map, id]
            congr 2
            simp only [rfView]
            congr 1
            funext hx
            obtain ⟨h', x'⟩ := hx
            by_cases e' : (h', x') = (h, x)
            · simp only [Prod.mk.injEq] at e'
              obtain ⟨rfl, rfl⟩ := e'
              simp [hd, hi, rfLookup_cons]
            · rw [Function.update_of_ne e']
              by_cases hd' : dom x' = true
              · simp only [hd', ↓reduceDIte]
                cases hi' : t.ind h' with
                | none => rfl
                | some j' =>
                  simp only [Option.bind_some, rfLookup_cons]
                  split_ifs with e2
                  · simp only [Prod.mk.injEq, Subtype.mk.injEq] at e2
                    obtain ⟨rfl, rfl⟩ := e2
                    exact (e' (by rw [hinj h' h j' hi' hi])).elim
                  · rfl
              · simp [hd']
          · intro y hy
            simp only [PMF.map_comp, PMF.support_map, Set.mem_image] at hy
            obtain ⟨v, -, rfl⟩ := hy
            refine ⟨by grind, hind, hdis, hinj, fun e he => ?_, hrf⟩
            simp only [Function.comp_apply, List.mem_cons] at he
            rcases he with he | he
            · rw [he]
              exact (hind h j hi).1
            · exact hl e he
    · have hd' : dom x = false := by simpa using hd
      rw [hret .refuse (by simp [evalProt, e, hd'])]
      refine ⟨by simp [keyStep, zq, htab, e, hd', PMF.pure_map], fun y hy => ?_⟩
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact hinv

omit [Fintype N] in
/-- A query that is not a `GET` against the reduction state and the random function. -/
theorem evalSim_step (u : PMF Sec) (hu : u = PMF.uniformFintype Sec)
    (hpat : pat = .Z ∨ pat = .D) (c : ℕ) (hc : c < Nk)
    (s : EvSt N L SH W A Hs Sec Nk × List ((Fin Nk × DomIn dom) × Sec))
    (hs : InvZ zero c s) (q : CQ N L SH SQ W A Hs Sec) (hq : notGet q) :
    (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) s q).map (Prod.map id rfView) =
      keyStep (SQ := SQ) (SA := SA) u f dom false true pat (rfView s) (zq zero q) ∧
    ∀ y ∈ (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) s q).support,
      InvZ zero (c + 1) y.2 := by
  obtain ⟨t, l⟩ := s
  have hinv : InvZ zero (c + 1) (t, l) := by
    obtain ⟨hcnt, hrest⟩ := hs
    exact ⟨by grind, hrest⟩
  have hret : ∀ a, (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t q =
      .ret (t, a) →
      (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) q) =
        PMF.pure (a, (t, l)) := fun a ha => simOracle_of_ret _ _ _ _ _ _ _ ha
  have hpure : ∀ a, (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step t q =
      .ret (t, a) →
      keyStep (SQ := SQ) (SA := SA) u f dom false true pat (rfView (t, l)) (zq zero q) =
        PMF.pure (a, rfView (t, l)) →
      (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) q).map (Prod.map id rfView) =
        keyStep (SQ := SQ) (SA := SA) u f dom false true pat (rfView (t, l)) (zq zero q) ∧
      ∀ y ∈ (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)) (t, l) q).support,
        InvZ zero (c + 1) y.2 := by
    intro a h1 h2
    rw [hret a h1, h2, PMF.pure_map]
    refine ⟨rfl, fun y hy => ?_⟩
    rw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact hinv
  have htab : (rfView (t, l)).tab = t.σ.tab := rfl
  cases q with
  | set h hon k => exact evalSim_set f dom z zero pat Nk u hpat c hc t l hs h hon k
  | get h => exact hq.elim
  | eval h x => exact evalSim_eval f dom z zero pat Nk u hu c t l hs h x
  | has h =>
    cases e : t.σ.tab h with
    | none => exact hpure .refuse (by simp [evalProt, e]) (by simp [keyStep, zq, htab, e])
    | some y => exact hpure (.hdl h) (by simp [evalProt, e]) (by simp [keyStep, zq, htab, e])
  | xtr h₁ h₂ => exact hpure .refuse rfl rfl
  | xpd h a => exact hpure .refuse rfl rfl
  | hash a => exact hpure .refuse rfl rfl
  | srcOwn q => exact hpure .refuse rfl rfl
  | srcXtr s v => exact hpure .refuse rfl rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [Fintype Sec] [Nonempty Sec] in
/-- The initial state of a key package has no honest key. -/
theorem zeroHon_kpInit :
    zeroHon zero (kpInit (L := L) (W := W) (Hs := Hs) z) = kpInit z := by
  cases z with
  | none => rfl
  | some x =>
    simp only [zeroHon, kpInit]
    congr 1
    funext h
    by_cases e : h = x.1 <;> simp [e]

omit [Fintype N] [Fintype Sec] [Nonempty Sec] in
/-- The initial reduction state, seen through the random function, is the initial key
package. -/
theorem rfView_init :
    rfView ((evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).init,
      ([] : List ((Fin Nk × DomIn dom) × Sec))) = kpInit z := by
  simp only [rfView, evalProt, kpInit]
  congr 1
  funext hx
  split <;> rfl

omit [Fintype N] in
/-- **The key package with idealised evaluations is the random-function side at the
reduction**, for an adversary with at most `Nk` queries and no `GET`. -/
theorem keyPkg_ideal_accept (u : PMF Sec) (hu : u = PMF.uniformFintype Sec)
    (hpat : pat = .Z ∨ pat = .D)
    (D : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool)
    (hD : D.IsQueryBound Nk) (hget : AllQ notGet D) :
    (keyPkg u f dom z true true pat).accept D =
      (mkPRF2R (DomIn dom) Sec Nk).accept (evalRed f dom z zero pat Nk D) := by
  unfold evalRed
  rw [← KeyedGame.accept_over]
  unfold KeyedGame.accept
  simp only [KeyedGame.over, keyPkg, PMF.pure_bind]
  have h1 := run_map_state_of_bound (fun σ q => keyStep (SQ := SQ) (SA := SA) u f dom true true
      pat σ q) (fun σ q => keyStep (SQ := SQ) (SA := SA) u f dom false true pat σ (zq zero q))
    (zeroHon zero) (fun _ _ => True) notGet Nk (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ s d _ hd _ => keyStep_zeroHon u f dom zero pat hpat s d hd) D Nk hD hget 0
    (by omega) (kpInit z) trivial
  have h2 := run_map_state_of_bound
    (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
      (rfOracle (D := Fin Nk × DomIn dom) (R := Sec)))
    (fun σ q => keyStep (SQ := SQ) (SA := SA) u f dom false true pat σ (zq zero q))
    rfView (InvZ zero) notGet Nk
    (fun c s d hc hd hs => (evalSim_step f dom z zero pat Nk u hu hpat c hc s hs d hd).2)
    (fun c s d hc hd hs => (evalSim_step f dom z zero pat Nk u hu hpat c hc s hs d hd).1)
    D Nk hD hget 0 (by omega) ((evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).init,
      ([] : List ((Fin Nk × DomIn dom) × Sec))) (by
      refine ⟨le_rfl, fun h j hj => ?_, fun h y hy _ => ?_, fun h h' j hj => ?_,
        fun e he => ?_, rfl⟩
      · simp [evalProt] at hj
      · simp only [evalProt, kpInit] at hy
        cases z <;> simp_all
        grind
      · simp [evalProt] at hj
      · simp at he)
  rw [rfView_init, zeroHon_kpInit] at *
  have e1 := congrArg (fun μ => μ.map Prod.fst) h1
  have e2 := congrArg (fun μ => μ.map Prod.fst) h2
  simp only [PMF.map_comp] at e1 e2
  rw [show (Prod.fst ∘ Prod.map id (zeroHon zero)) = (Prod.fst : Bool × _ → Bool) from rfl]
    at e1
  rw [show (Prod.fst ∘ Prod.map id rfView) = (Prod.fst : Bool × _ → Bool) from rfl] at e2
  rw [e1, e2]

/-- **The key package with real evaluations and a table of the honest keys**: the key package
with the key index of each honest handle, whose `j`-th honest key is the entry `j` of the table,
drawn from `u` at its registration when the entry is unset. -/
noncomputable def regO (u : PMF Sec)
    (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) (q : CQ N L SH SQ W A Hs Sec) :
    PMF (CA N SH SA A Hs Sec × (EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec))) :=
  match q with
  | .set h hon k =>
    match s.1.σ.tab h with
    | some _ => PMF.pure (.hdl h, s)
    | none =>
      if hon then
        if hc : s.1.cnt < Nk then
          ((s.2 ⟨s.1.cnt, hc⟩).elim u PMF.pure).map fun v =>
            ((regK (SA := SA) pat s.1.σ h true v).1,
              (⟨(regK (SA := SA) pat s.1.σ h true v).2,
                Function.update s.1.ind h (some ⟨s.1.cnt, hc⟩), s.1.cnt + 1⟩,
                Function.update s.2 ⟨s.1.cnt, hc⟩ (some v)))
        else PMF.pure (.refuse, s)
      else PMF.pure ((regK (SA := SA) pat s.1.σ h false k).1,
        ({ s.1 with σ := (regK (SA := SA) pat s.1.σ h false k).2 }, s.2))
  | q => (keyStep (SQ := SQ) (SA := SA) u f dom true false pat s.1.σ q).map fun r =>
      (r.1, ({ s.1 with σ := r.2 }, s.2))

/-- The invariant of `regO` against the key package: the counter of honest keys is at most `c`
and the entries of the table from it on are unset. -/
def InvR (c : ℕ) (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) : Prop :=
  s.1.cnt ≤ c ∧ ∀ j : Fin Nk, s.1.cnt ≤ j.val → s.2 j = none

omit [Fintype N] [Fintype Sec] [Nonempty Sec] in
/-- **`regO` with the entries from the counter on unset is the key package** with real
evaluations, below `Nk` queries. -/
theorem regO_keyPkg (u : PMF Sec) (c : ℕ) (hc : c < Nk)
    (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) (hs : InvR Nk c s)
    (q : CQ N L SH SQ W A Hs Sec) :
    (regO (SA := SA) f dom pat Nk u s q).map (Prod.map id fun s => s.1.σ) =
      keyStep (SQ := SQ) (SA := SA) u f dom true false pat s.1.σ q ∧
    ∀ y ∈ (regO (SA := SA) f dom pat Nk u s q).support, InvR Nk (c + 1) y.2 := by
  obtain ⟨hcnt, hnone⟩ := hs
  have hgen : ∀ q' : CQ N L SH SQ W A Hs Sec,
      (∀ h hon k, q' ≠ .set h hon k) →
      regO (SA := SA) f dom pat Nk u s q' = (keyStep (SQ := SQ) (SA := SA) u f dom true false
        pat s.1.σ q').map fun r => (r.1, ({ s.1 with σ := r.2 }, s.2)) := by
    intro q' hq'
    cases q' with
    | set h hon k => exact (hq' h hon k rfl).elim
    | _ => rfl
  have hother : ∀ q' : CQ N L SH SQ W A Hs Sec, (∀ h hon k, q' ≠ .set h hon k) →
      (regO (SA := SA) f dom pat Nk u s q').map (Prod.map id fun s => s.1.σ) =
        keyStep (SQ := SQ) (SA := SA) u f dom true false pat s.1.σ q' ∧
      ∀ y ∈ (regO (SA := SA) f dom pat Nk u s q').support, InvR Nk (c + 1) y.2 := by
    intro q' hq'
    rw [hgen q' hq', PMF.map_comp]
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [Function.comp_def, Prod.map, id]
      exact PMF.map_id _
    · simp only [PMF.support_map, Set.mem_image] at hy
      obtain ⟨r, -, rfl⟩ := hy
      exact ⟨by simp only; omega, hnone⟩
  cases q with
  | set h hon k =>
    cases e : s.1.σ.tab h with
    | some y =>
      simp only [regO, keyStep, e, PMF.pure_map]
      refine ⟨rfl, fun y hy => ?_⟩
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact ⟨by grind, hnone⟩
    | none =>
      cases hon with
      | true =>
        have hlt : s.1.cnt < Nk := by omega
        have hj := hnone ⟨s.1.cnt, hlt⟩ le_rfl
        simp only [regO, keyStep, e, hlt, ↓reduceIte, ↓reduceDIte, hj, Option.elim_none,
          Bool.and_self, PMF.map_comp]
        refine ⟨rfl, fun y hy => ?_⟩
        simp only [PMF.support_map, Set.mem_image] at hy
        obtain ⟨v, -, rfl⟩ := hy
        refine ⟨by simp only; omega, fun j hj' => ?_⟩
        simp only at hj' ⊢
        rw [Function.update_of_ne (fun e => by rw [e] at hj'; simp at hj')]
        exact hnone j (by omega)
      | false =>
        simp only [regO, keyStep, e, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
          PMF.pure_map]
        refine ⟨rfl, fun y hy => ?_⟩
        rw [PMF.mem_support_pure_iff] at hy
        subst hy
        exact ⟨by simp only; omega, hnone⟩
  | get h => exact hother _ fun _ _ _ e => by cases e
  | has h => exact hother _ fun _ _ _ e => by cases e
  | eval h x => exact hother _ fun _ _ _ e => by cases e
  | xtr h₁ h₂ => exact hother _ fun _ _ _ e => by cases e
  | xpd h a => exact hother _ fun _ _ _ e => by cases e
  | hash a => exact hother _ fun _ _ _ e => by cases e
  | srcOwn q => exact hother _ fun _ _ _ e => by cases e
  | srcXtr s v => exact hother _ fun _ _ _ e => by cases e

/-- The reduction state of a state of `regO`: its honest keys replaced by `zero`. -/
def evOf (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) :
    EvSt N L SH W A Hs Sec Nk × Unit :=
  (⟨zeroHon zero s.1.σ, s.1.ind, s.1.cnt⟩, ())

/-- The invariant of `regO` with the table `φ` against the reduction. -/
def InvF (φ : Fin Nk → Sec) (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) : Prop :=
  s.2 = (fun j => some (φ j)) ∧
  (∀ h j, s.1.ind h = some j → s.1.σ.tab h = some (φ j, true)) ∧
  (∀ h y, s.1.σ.tab h = some y → s.1.ind h = none → y.2 = false) ∧
  (∀ h, s.1.σ.tab h = none → s.1.ind h = none)

omit [Fintype N] [Fintype Sec] [Nonempty Sec] in
/-- **`regO` with the full table `φ` is the reduction against the keyed function** at `φ`, at a
query that is not a `GET`. -/
theorem regO_eval (u : PMF Sec) (hpat : pat = .Z ∨ pat = .D) (φ : Fin Nk → Sec)
    (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) (hs : InvF Nk φ s)
    (q : CQ N L SH SQ W A Hs Sec) (hq : notGet q) :
    (regO (SA := SA) f dom pat Nk u s q).map (Prod.map id (evOf zero Nk)) =
      OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (keyedOracle (CatCrypt.Crypto.MultiKeyPRF.mkPRF (restr f dom)) φ) (evOf zero Nk s) q ∧
    ∀ y ∈ (regO (SA := SA) f dom pat Nk u s q).support, InvF Nk φ y.2 := by
  obtain ⟨⟨σ, ind, cnt⟩, kt⟩ := s
  obtain ⟨hkt, hind, hdis, hnone⟩ := hs
  simp only at hkt hind hdis hnone
  subst hkt
  have hz : (zeroHon zero σ).tab = fun h => (σ.tab h).map fun y =>
      if y.2 then (zero, true) else y := rfl
  have hret : ∀ (t' : EvSt N L SH W A Hs Sec Nk) (a : CA N SH SA A Hs Sec),
      (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step ⟨zeroHon zero σ, ind, cnt⟩ q =
        .ret (t', a) →
      OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (keyedOracle (CatCrypt.Crypto.MultiKeyPRF.mkPRF (restr f dom)) φ)
        (evOf zero Nk (⟨σ, ind, cnt⟩, fun j => some (φ j))) q = PMF.pure (a, (t', ())) :=
    fun t' a h => simOracle_of_ret _ _ _ _ _ _ _ h
  have hinv : InvF Nk φ (⟨σ, ind, cnt⟩, fun j => some (φ j)) := ⟨rfl, hind, hdis, hnone⟩
  have hpure : ∀ y, y ∈ (PMF.pure (α := CA N SH SA A Hs Sec × (EvSt N L SH W A Hs Sec Nk ×
      (Fin Nk → Option Sec))) (y.1, (⟨σ, ind, cnt⟩, fun j => some (φ j)))).support →
      InvF Nk φ y.2 := fun y hy => by
    rw [PMF.mem_support_pure_iff] at hy
    rw [hy]
    exact hinv
  cases q with
  | set h hon k =>
    cases e : σ.tab h with
    | some y =>
      rw [hret ⟨zeroHon zero σ, ind, cnt⟩ (.hdl h) (by simp [evalProt, hz, e])]
      simp only [regO, e, PMF.pure_map]
      refine ⟨rfl, fun y hy => ?_⟩
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact hinv
    | none =>
      cases hon with
      | true =>
        by_cases hlt : cnt < Nk
        · rw [hret ⟨putK (zeroHon zero σ) h true zero, Function.update ind h
              (some ⟨cnt, hlt⟩), cnt + 1⟩ (.hdl h)
            (by simp [evalProt, hz, e, hlt, regK_hon pat hpat])]
          simp only [regO, e, ↓reduceIte, hlt, ↓reduceDIte, Option.elim_some, PMF.pure_map,
            regK_hon pat hpat]
          refine ⟨?_, fun y hy => ?_⟩
          · simp only [Prod.map, id, evOf, zeroHon_putK, ↓reduceIte]
          · rw [PMF.mem_support_pure_iff] at hy
            subst hy
            refine ⟨by simp, fun h' j hj => ?_, fun h' y hy hn => ?_, fun h' hn => ?_⟩ <;>
              simp only [putK] at * <;> grind
        · rw [hret ⟨zeroHon zero σ, ind, cnt⟩ .refuse (by simp [evalProt, hz, e, hlt])]
          simp only [regO, e, ↓reduceIte, hlt, ↓reduceDIte, PMF.pure_map]
          refine ⟨rfl, fun y hy => ?_⟩
          rw [PMF.mem_support_pure_iff] at hy
          subst hy
          exact hinv
      | false =>
        have hr := regK_zeroHon (SA := SA) zero pat hpat σ h false k
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rw [hret ⟨(regK (SA := SA) pat (zeroHon zero σ) h false k).2, ind, cnt⟩
          (regK (SA := SA) pat (zeroHon zero σ) h false k).1
          (by simp [evalProt, hz, e])]
        simp only [regO, e, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        refine ⟨?_, fun y hy => ?_⟩
        · simp only [Prod.map, id, evOf]
          rw [← hr]
        · rw [PMF.mem_support_pure_iff] at hy
          subst hy
          rcases regK_dis (SA := SA) pat hpat σ h k with hr' | hr' <;> rw [hr'] <;>
            refine ⟨rfl, fun h' j hj => ?_, fun h' y hy hn => ?_, fun h' hn => ?_⟩ <;>
              simp only [putK] at * <;> grind
  | get h => exact hq.elim
  | has h =>
    cases e : σ.tab h with
    | none =>
      rw [hret ⟨zeroHon zero σ, ind, cnt⟩ .refuse (by simp [evalProt, hz, e])]
      simp only [regO, keyStep, e, PMF.pure_map]
      exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
    | some y =>
      rw [hret ⟨zeroHon zero σ, ind, cnt⟩ (.hdl h) (by simp [evalProt, hz, e])]
      simp only [regO, keyStep, e, PMF.pure_map]
      exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
  | eval h x =>
    have hfin : ∀ (a : CA N SH SA A Hs Sec),
        (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step ⟨zeroHon zero σ, ind, cnt⟩
          (.eval h x) = .ret (⟨zeroHon zero σ, ind, cnt⟩, a) →
        regO (SQ := SQ) (SA := SA) f dom pat Nk u (⟨σ, ind, cnt⟩, fun j => some (φ j))
          (.eval h x) = PMF.pure (a, (⟨σ, ind, cnt⟩, fun j => some (φ j))) →
        (regO (SQ := SQ) (SA := SA) f dom pat Nk u (⟨σ, ind, cnt⟩, fun j => some (φ j))
          (.eval h x)).map (Prod.map id (evOf zero Nk)) =
          OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
            (keyedOracle (CatCrypt.Crypto.MultiKeyPRF.mkPRF (restr f dom)) φ)
            (evOf zero Nk (⟨σ, ind, cnt⟩, fun j => some (φ j))) (.eval h x) ∧
        ∀ y ∈ (regO (SQ := SQ) (SA := SA) f dom pat Nk u (⟨σ, ind, cnt⟩, fun j => some (φ j))
          (.eval h x)).support, InvF Nk φ y.2 := by
      intro a h1 h2
      rw [hret _ a h1, h2, PMF.pure_map]
      exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
    cases e : σ.tab h with
    | none =>
      exact hfin .refuse (by simp [evalProt, hz, e]) (by simp [regO, keyStep, e, PMF.pure_map])
    | some y =>
      by_cases hd : dom x = true
      · cases hi : ind h with
        | none =>
          have hy2 := hdis h y e hi
          obtain ⟨k, b⟩ := y
          simp only at hy2
          subst hy2
          exact hfin (.key (f k x) false) (by simp [evalProt, hz, e, hd, hi])
            (by simp [regO, keyStep, e, hd, PMF.pure_map])
        | some j =>
          have hy : y = (φ j, true) := by
            have := hind h j hi
            rw [e] at this
            exact Option.some_injective _ this
          subst hy
          have hstep : (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).step
              ⟨zeroHon zero σ, ind, cnt⟩ (.eval h x) =
              .query (j, ⟨x, hd⟩) fun v => .ret (⟨zeroHon zero σ, ind, cnt⟩, .key v true) := by
            simp [evalProt, hz, e, hd, hi]
          rw [show evOf zero Nk (⟨σ, ind, cnt⟩, fun j => some (φ j)) =
              (⟨zeroHon zero σ, ind, cnt⟩, ()) from rfl,
            simOracle_of_query _ _ _ _ _ _ _ _ hstep]
          simp only [regO, keyStep, e, hd, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
            PMF.pure_map, keyedOracle, CatCrypt.Crypto.MultiKeyPRF.mkPRF, restr]
          exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
      · have hd' : dom x = false := by simpa using hd
        exact hfin .refuse (by simp [evalProt, hz, e, hd'])
          (by simp [regO, keyStep, e, hd', PMF.pure_map])
  | xtr h₁ h₂ =>
    rw [hret _ .refuse rfl]
    simp only [regO, keyStep, PMF.pure_map]
    exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
  | xpd h a =>
    rw [hret _ .refuse rfl]
    simp only [regO, keyStep, PMF.pure_map]
    exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
  | hash a =>
    rw [hret _ .refuse rfl]
    simp only [regO, keyStep, PMF.pure_map]
    exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
  | srcOwn q =>
    rw [hret _ .refuse rfl]
    simp only [regO, keyStep, PMF.pure_map]
    exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩
  | srcXtr s v =>
    rw [hret _ .refuse rfl]
    simp only [regO, keyStep, PMF.pure_map]
    exact ⟨rfl, fun y hy => by rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hinv⟩

/-- The state of `regO` with the entry `j` of its table set to `x`. -/
def setKt (j : Fin Nk) (x : Sec) (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) :
    EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec) :=
  (s.1, Function.update s.2 j (some x))

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] [Fintype Sec] [Nonempty Sec] in
/-- Setting the entries of a list of indices. -/
theorem setTab_setKt (js : List (Fin Nk)) (t : Fin Nk → Sec)
    (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) :
    OracleAdv.setTab (setKt Nk) js t s =
      (s.1, fun j => if j ∈ js then some (t j) else s.2 j) := by
  induction js with
  | nil => simp [OracleAdv.setTab]
  | cons j js ih =>
    change setKt Nk j (t j) (OracleAdv.setTab (setKt Nk) js t s) = _
    rw [ih]
    simp only [setKt, List.mem_cons, Prod.mk.injEq, true_and]
    funext j'
    by_cases e : j' = j
    · subst e; simp
    · simp [e]

/-- The calls of `regO` that draw the entry `j`: an honest `SET` of a new handle at the counter
`j`. -/
def trigKt (j : Fin Nk) (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec))
    (d : CQ N L SH SQ W A Hs Sec) : Prop :=
  ∃ h k, d = .set h true k ∧ s.1.σ.tab h = none ∧ s.1.cnt = j.val

omit [Fintype N] in
/-- A call of `regO` that draws the entry `j` is the call from the state with `j` set to a
uniform value. -/
theorem regO_trig (u : PMF Sec) (hu : u = PMF.uniformFintype Sec) (j : Fin Nk)
    (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) (d : CQ N L SH SQ W A Hs Sec)
    (hj : s.2 j = none) (hd : trigKt Nk j s d) :
    regO (SA := SA) f dom pat Nk u s d =
      (PMF.uniformFintype Sec).bind fun x =>
        regO (SA := SA) f dom pat Nk u (setKt Nk j x s) d := by
  obtain ⟨h, k, rfl, e, hc⟩ := hd
  have hlt : s.1.cnt < Nk := hc ▸ j.isLt
  have hj' : (⟨s.1.cnt, hlt⟩ : Fin Nk) = j := Fin.ext hc
  simp only [regO, e, setKt, ↓reduceIte, hlt, ↓reduceDIte, hj', hj, Option.elim_none,
    Function.update_self, Option.elim_some, PMF.pure_map, Function.update_idem, hu]
  rw [← PMF.bind_pure_comp]
  rfl

omit [Fintype N] [Fintype Sec] [Nonempty Sec] in
/-- A call of `regO` that does not draw the entry `j` commutes with setting it, and leaves it
unset. -/
theorem regO_notrig (u : PMF Sec) (j : Fin Nk) (x : Sec)
    (s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec)) (d : CQ N L SH SQ W A Hs Sec)
    (hj : s.2 j = none) (hd : ¬ trigKt Nk j s d) :
    regO (SA := SA) f dom pat Nk u (setKt Nk j x s) d =
      (regO (SA := SA) f dom pat Nk u s d).map (Prod.map id (setKt Nk j x)) ∧
    ∀ y ∈ (regO (SA := SA) f dom pat Nk u s d).support, y.2.2 j = none := by
  have hother : ∀ d' : CQ N L SH SQ W A Hs Sec, (∀ h hon k, d' ≠ .set h hon k) →
      regO (SA := SA) f dom pat Nk u (setKt Nk j x s) d' =
        (regO (SA := SA) f dom pat Nk u s d').map (Prod.map id (setKt Nk j x)) ∧
      ∀ y ∈ (regO (SA := SA) f dom pat Nk u s d').support, y.2.2 j = none := by
    intro d' hd'
    have hg : ∀ t : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec),
        regO (SA := SA) f dom pat Nk u t d' = (keyStep (SQ := SQ) (SA := SA) u f dom true false
          pat t.1.σ d').map fun r => (r.1, ({ t.1 with σ := r.2 }, t.2)) := by
      intro t
      cases d' with
      | set h hon k => exact (hd' h hon k rfl).elim
      | _ => rfl
    rw [hg, hg, PMF.map_comp]
    refine ⟨rfl, fun y hy => ?_⟩
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨r, -, rfl⟩ := hy
    exact hj
  cases d with
  | set h hon k =>
    have he : (setKt Nk j x s).1.σ.tab h = s.1.σ.tab h := rfl
    cases e : s.1.σ.tab h with
    | some y =>
      simp only [regO, he, e, PMF.pure_map]
      refine ⟨rfl, fun y hy => ?_⟩
      rw [PMF.mem_support_pure_iff] at hy
      subst hy
      exact hj
    | none =>
      cases hon with
      | true =>
        by_cases hlt : s.1.cnt < Nk
        · have hne : (⟨s.1.cnt, hlt⟩ : Fin Nk) ≠ j := fun e2 =>
            hd ⟨h, k, rfl, e, by rw [← e2]⟩
          simp only [regO, he, e, ↓reduceIte, hlt, ↓reduceDIte, PMF.map_comp]
          refine ⟨?_, fun y hy => ?_⟩
          · simp only [setKt, hlt, ↓reduceDIte, Function.update_of_ne hne]
            congr 1
            funext v
            simp only [Function.comp_apply, Prod.map, id, setKt]
            exact congrArg _ (congrArg _ (Function.update_comm (Ne.symm hne) _ _ _))
          · simp only [PMF.support_map, Set.mem_image] at hy
            obtain ⟨v, -, rfl⟩ := hy
            simp only
            rw [Function.update_of_ne (Ne.symm hne)]
            exact hj
        · simp only [regO, he, e, ↓reduceIte, hlt, ↓reduceDIte, PMF.pure_map]
          refine ⟨by simp [setKt, hlt], fun y hy => ?_⟩
          rw [PMF.mem_support_pure_iff] at hy
          subst hy
          exact hj
      | false =>
        simp only [regO, he, e, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        refine ⟨rfl, fun y hy => ?_⟩
        rw [PMF.mem_support_pure_iff] at hy
        subst hy
        exact hj
  | get h => exact hother _ fun _ _ _ e => by cases e
  | has h => exact hother _ fun _ _ _ e => by cases e
  | eval h y => exact hother _ fun _ _ _ e => by cases e
  | xtr h₁ h₂ => exact hother _ fun _ _ _ e => by cases e
  | xpd h a => exact hother _ fun _ _ _ e => by cases e
  | hash a => exact hother _ fun _ _ _ e => by cases e
  | srcOwn q => exact hother _ fun _ _ _ e => by cases e
  | srcXtr s' v => exact hother _ fun _ _ _ e => by cases e

omit [Fintype N] in
/-- **The key package with real evaluations is the keyed-function side at the reduction**, for
an adversary with at most `Nk` queries and no `GET`. -/
theorem keyPkg_real_accept (u : PMF Sec) (hu : u = PMF.uniformFintype Sec)
    (hpat : pat = .Z ∨ pat = .D)
    (D : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool)
    (hD : D.IsQueryBound Nk) (hget : AllQ notGet D) :
    (keyPkg u f dom z true false pat).accept D =
      (mkPRF2L (restr f dom) Nk).accept (evalRed f dom z zero pat Nk D) := by
  unfold evalRed
  rw [← KeyedGame.accept_over]
  unfold KeyedGame.accept
  simp only [KeyedGame.over, keyPkg, PMF.pure_bind]
  let s₀ : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec) :=
    (⟨kpInit z, fun _ => none, 0⟩, fun _ => none)
  have h1 := run_map_state_of_bound (regO (SQ := SQ) (SA := SA) f dom pat Nk u)
    (fun σ q => keyStep (SQ := SQ) (SA := SA) u f dom true false pat σ q)
    (fun s => s.1.σ) (InvR Nk) (fun _ => True) Nk
    (fun c s d hc _ hs => (regO_keyPkg f dom pat Nk u c hc s hs d).2)
    (fun c s d hc _ hs => (regO_keyPkg f dom pat Nk u c hc s hs d).1)
    D Nk hD (AllQ.true_pred D) 0 (by omega) s₀ ⟨le_rfl, fun _ _ => rfl⟩
  have h2 := OracleAdv.run_map_fst_eq_bind_run_setTab_univ
    (regO (SQ := SQ) (SA := SA) f dom pat Nk u) (fun s j => s.2 j) (setKt Nk)
    (trigKt Nk)
    (fun j j' x s hj => Function.update_of_ne hj _ _)
    (fun j j' x x' s hj => by
      simp only [setKt]
      rw [Function.update_comm hj])
    (fun j s d hj hd => regO_trig f dom pat Nk u hu j s d hj hd)
    (fun j x s d hj hd => (regO_notrig f dom pat Nk u j x s d hj hd).1)
    (fun j s d hj hd => (regO_notrig f dom pat Nk u j (Classical.arbitrary Sec) s d hj hd).2)
    D s₀ fun _ => rfl
  have h3 : ∀ φ : Fin Nk → Sec,
      (OracleAdv.run (regO (SQ := SQ) (SA := SA) f dom pat Nk u) D
        (OracleAdv.setTab (setKt Nk) (Finset.univ : Finset (Fin Nk)).toList φ s₀)).map
        Prod.fst =
      (OracleAdv.run (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat
        Nk).impl (keyedOracle (CatCrypt.Crypto.MultiKeyPRF.mkPRF (restr f dom)) φ)) D
        ((evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).init, ())).map Prod.fst := by
    intro φ
    have hs : OracleAdv.setTab (setKt Nk) (Finset.univ : Finset (Fin Nk)).toList φ s₀ =
        (s₀.1, fun j => some (φ j)) := by
      rw [setTab_setKt]
      simp
    have h := run_map_state_of_bound (regO (SQ := SQ) (SA := SA) f dom pat Nk u)
      (OracleAdv.simOracle (evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).impl
        (keyedOracle (CatCrypt.Crypto.MultiKeyPRF.mkPRF (restr f dom)) φ))
      (evOf zero Nk) (fun _ => InvF Nk φ) notGet Nk
      (fun _ s d _ hd hs => (regO_eval f dom z zero pat Nk u hpat φ s hs d hd).2)
      (fun _ s d _ hd hs => (regO_eval f dom z zero pat Nk u hpat φ s hs d hd).1)
      D Nk hD hget 0 (by omega) (s₀.1, fun j => some (φ j))
      ⟨rfl, fun h j hj => by simp [s₀] at hj, fun h y _ _ => by
        simp only [s₀, kpInit] at *
        cases z <;> simp_all
        grind, fun h _ => rfl⟩
    have he : evOf zero Nk (s₀.1, fun j => some (φ j)) =
        ((evalProt (SQ := SQ) (SA := SA) f dom z zero pat Nk).init, ()) := by
      simp only [evOf, s₀, zeroHon_kpInit]
      rfl
    rw [hs, ← he, ← h, PMF.map_comp]
    rfl
  have e1 := congrArg (fun μ => μ.map Prod.fst) h1
  simp only [PMF.map_comp] at e1
  rw [show (Prod.fst ∘ Prod.map id fun s : EvSt N L SH W A Hs Sec Nk × (Fin Nk → Option Sec) =>
    s.1.σ) = (Prod.fst : Bool × _ → Bool) from rfl] at e1
  rw [show kpInit z = s₀.1.σ from rfl, ← e1, h2]
  simp only [h3]

end Sim

omit [Fintype N] in
/-- **A key package with idealised evaluations** is at most the multi-key pseudorandomness
advantage of `f` at the inputs of `dom` away from the key package, for an adversary of the one
package that asks no `GET` and at most `Nk` queries, at a pattern that does not act on an honest
key. Both sides are equalities of acceptance probabilities: `keyPkg_real_accept` (the honest
keys drawn at registration against the table drawn before the run,
`OracleAdv.run_map_fst_eq_bind_run_setTab_univ`) and `keyPkg_ideal_accept`. -/
theorem keyPkg_evl_le [Fintype Sec] [Nonempty Sec] (u : PMF Sec)
    (hu : u = PMF.uniformFintype Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (zero : Sec) (pat : Pat) (hpat : pat = .Z ∨ pat = .D)
    (Nk : ℕ) (D : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool)
    (hD : D.IsQueryBound Nk) (hget : AllQ notGet D) :
    KeyedGame.advantage (keyPkg u f dom z true false pat) (keyPkg u f dom z true true pat) D ≤
      KeyedGame.advantage (mkPRF2L (restr f dom) Nk) (mkPRF2R (DomIn dom) Sec Nk)
        (evalRed f dom z zero pat Nk D) := by
  unfold KeyedGame.advantage
  rw [keyPkg_real_accept f dom z zero pat Nk u hu hpat D hD hget,
    keyPkg_ideal_accept f dom z zero pat Nk u hu hpat D hD hget]

/-- **A pseudorandomness node is well formed** at the configuration `g`: the parent `p` is not
an output and not the salt of a source, its honest keys are sampled, its pattern does not act on
an honest key and its evaluations are real; no child is idealised; `p` is not its own child; at
most one child is extracted; expanded children have different labels; and the hash is
collision-free when a child is expanded. The input of a child handle is computed by the layer
from the kind of the child, so that the child handle determines the parent handle and the
input. -/
structure PrfNodeValid (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) : Prop where
  /-- The parent is not an output. -/
  notOut : I.G.out p = false
  /-- The layer reads no key of the parent for a source. -/
  notSalt : ∀ n s i, I.G.kind n = .xtr s i .src → s ≠ p
  /-- The honest keys of the parent are sampled. -/
  parentI : g.I p = true
  /-- The pattern of the parent does not act on an honest key. -/
  parentPat : g.P p = .Z ∨ g.P p = .D
  /-- The evaluations of the parent are real. -/
  parentE : g.E p = false
  /-- No child is idealised. -/
  childI : ∀ n, I.G.chld p n = true → g.I n = false
  /-- The parent is not its own child. -/
  acyc : I.G.chld p p = false
  /-- At most one child is extracted. -/
  xtrUniq : ∀ n m, I.G.chld p n = true → I.G.chld p m = true → I.G.isXtr n = true →
    I.G.isXtr m = true → n = m
  /-- At most one child is a message authentication code. -/
  macUniq : ∀ n m, I.G.kind n = .mac p → I.G.kind m = .mac p → n = m
  /-- Expanded children have labels, and different children have different labels. -/
  labInj : ∀ n m, I.G.kind n = .xpd p → I.G.kind m = .xpd p → I.G.lab n = I.G.lab m → n = m
  /-- The hash is collision-free when a child is expanded. -/
  hash : ∀ n, I.G.chld p n = true → I.G.isXpd n = true → g.c = true

/-- A query that neither reads nor evaluates a key of `p`. -/
def cleanAt (p : N) (q : HQ N L SH SQ W A Hs Sec) : Prop :=
  q.1 = .key p →
    match q.2 with
    | .get _ => False
    | .eval _ _ => False
    | _ => True

/-- The queries that the adversary's interface forwards, with a `GET` at a name other than
`p`. -/
def OutAt (p : N) : HQ N L SH SQ W A Hs Sec → Prop
  | ⟨.key _, .set _ _ _⟩ => True
  | ⟨.key n, .get _⟩ => n ≠ p
  | ⟨.key _, .xtr _ _⟩ => True
  | ⟨.key _, .xpd _ _⟩ => True
  | ⟨.src _, .srcOwn _⟩ => True
  | _ => False

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The reduction through the adversary's interface asks a `GET` at an output name only. -/
theorem allQ_outL_at (I : KDInst N L SH SQ SA W A Hs Sec) (p : N) (hp : I.G.out p = false)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    AllQ (OutAt p) ((outL I).simRed B) := by
  unfold OProt.simRed
  refine AllQ.bind (AllQ.simulate (P := fun _ => True) (fun s d _ => ?_) (AllQ.true_pred B) _)
    fun _ => trivial
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with ⟨_ | n | n, c⟩
  · cases c <;> exact trivial
  · cases c with
    | set h hon v =>
      cases h with
      | base m i =>
        simp only [outL]
        split_ifs
        · exact ⟨trivial, fun _ => trivial⟩
        · trivial
      | _ => exact trivial
    | get h =>
      simp only [outL]
      split_ifs with hc
      · exact ⟨fun e => by simp_all, fun _ => trivial⟩
      · trivial
    | xtr _ _ => exact ⟨trivial, fun _ => trivial⟩
    | xpd _ _ => exact ⟨trivial, fun _ => trivial⟩
    | _ => exact trivial
  · cases c with
    | srcOwn q =>
      simp only [outL]
      split_ifs
      · exact ⟨trivial, fun _ => trivial⟩
      · trivial
    | _ => exact trivial

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A query at another component is clean. -/
theorem cleanAt_of_ne (p : N) (q : HQ N L SH SQ W A Hs Sec) (h : q.1 ≠ .key p) :
    cleanAt p q := fun e => (h e).elim

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The registration of a key is clean. -/
theorem allQ_setK (p : N) (h : GH N SH A) (hon : Bool) (v : Sec) :
    AllQ (cleanAt p) (setK (L := L) (SQ := SQ) (SA := SA) (W := W) (Hs := Hs) h hon v) :=
  ⟨fun _ => trivial, fun _ => trivial⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- An evaluation under a key of a name other than `p` is clean when its continuation is. -/
theorem allQ_evalK (p : N) (h : GH N SH A) (x : DIn L W Hs) (hp : h.name ≠ p)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ s hon, AllQ (cleanAt p) (k s hon)) :
    AllQ (cleanAt p) (evalK h x k) := by
  refine ⟨cleanAt_of_ne p _ fun e => hp (by cases e; rfl), fun a => ?_⟩
  dsimp only
  split
  · exact hk _ _
  · trivial

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The extract step of a name that is not a child of `p` is clean, when `p` is the salt of no
name extracted by a source. -/
theorem allQ_doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (p n : N)
    (hns : ∀ s i, I.G.kind n = .xtr s i .src → s ≠ p) (hn : I.G.chld p n = false)
    (h₁ h₂ : GH N SH A) : AllQ (cleanAt p) (doXtr I n h₁ h₂) := by
  unfold doXtr
  split
  · rename_i s i hk
    split
    · rename_i hc
      refine allQ_evalK p _ _ (fun e => ?_) _ fun _ _ => allQ_setK p _ _ _
      have hi : i ≠ p := by simpa [KDGraph.chld, KDGraph.keyParent, hk] using hn
      exact hi (hc.2 ▸ e)
    · trivial
  · rename_i s i hk
    split
    · rename_i hc
      refine allQ_evalK p _ _ (fun e => ?_) _ fun _ _ => allQ_setK p _ _ _
      have hs : s ≠ p := by simpa [KDGraph.chld, KDGraph.keyParent, hk] using hn
      exact hs (hc.1 ▸ e)
    · trivial
  · rename_i s i hk
    split
    · split
      · rename_i hc
        refine ⟨cleanAt_of_ne p _ fun e => hns s i hk ?_, fun a => ?_⟩
        · cases e
          exact hc.1.symm
        · dsimp only
          split
          · refine ⟨cleanAt_of_ne p _ (fun e => by cases e), fun b => ?_⟩
            dsimp only
            split
            · exact allQ_setK p _ _ _
            · trivial
          · trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The expand step of a name that is not a child of `p` is clean. -/
theorem allQ_doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (p n : N) (hn : I.G.chld p n = false)
    (h : GH N SH A) (a : A) : AllQ (cleanAt p) (doXpd I n h a) := by
  unfold doXpd
  split
  · rename_i q hk
    split
    · rename_i hc
      have hq : h.name ≠ p := fun e => by
        simp [KDGraph.chld, KDGraph.keyParent, hk, ← hc.1, e] at hn
      refine ⟨fun _ => trivial, fun x => ?_⟩
      dsimp only
      split
      · refine ⟨cleanAt_of_ne p _ (fun e => by cases e), fun y => ?_⟩
        dsimp only
        split
        · split
          · exact allQ_evalK p _ _ hq _ fun _ _ => allQ_setK p _ _ _
          · trivial
        · trivial
      · trivial
    · trivial
  · rename_i q hk
    split
    · rename_i hc
      have hq : h.name ≠ p := fun e => by
        simp [KDGraph.chld, KDGraph.keyParent, hk, ← hc.1, e] at hn
      refine ⟨fun _ => trivial, fun x => ?_⟩
      dsimp only
      split
      · refine ⟨cleanAt_of_ne p _ (fun e => by cases e), fun y => ?_⟩
        dsimp only
        split
        · exact allQ_evalK p _ _ hq _ fun _ _ => allQ_setK p _ _ _
        · trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **The hop reduction neither reads nor evaluates a key of the parent**: the adversary's
interface forwards a `GET` at an output name only, and the layers of the other names evaluate at
their own keying parents and read the salts of sources. -/
theorem hopRed_clean (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hv : PrfNodeValid I g p)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    AllQ (cleanAt p) (hopRed I (I.G.chld p) B) := by
  unfold hopRed OProt.simRed
  refine AllQ.bind (AllQ.simulate (fun s d hd => ?_) (allQ_outL_at I p hv.notOut B) _)
    fun _ => trivial
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  have hf : ∀ q : HQ N L SH SQ W A Hs Sec, cleanAt p q →
      AllQ (cleanAt p) (fwd q : Pg N L SH SQ SA W A Hs Sec) := fun q hq => ⟨hq, fun _ => trivial⟩
  rcases d with ⟨_ | n | n, c⟩ <;> cases c <;> simp only [OutAt] at hd
  · simp only [layer]
    split
    · trivial
    · exact hf _ fun _ => trivial
  · exact hf _ fun e => hd (by cases e; rfl)
  · simp only [layer]
    split
    · rename_i hc
      exact allQ_doXtr I p n (fun s i hk => hv.notSalt n s i hk) (by simpa using hc) _ _
    · exact hf _ fun _ => trivial
  · simp only [layer]
    split
    · rename_i hc
      exact allQ_doXpd I p n (by simpa using hc) _ _
    · exact hf _ fun _ => trivial
  · exact hf _ (cleanAt_of_ne p _ fun e => by cases e)

/-- The cost of a query of the hub: one at the key package of `p`. -/
def costP (p : N) (d : HQ N L SH SQ W A Hs Sec) : ℕ := if d.1 = .key p then 1 else 0

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A query costs at most one. -/
theorem costP_le (p : N) (d : HQ N L SH SQ W A Hs Sec) : costP p d ≤ 1 := by
  unfold costP; split <;> omega

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A query at another component costs nothing. -/
theorem costP_ne (p : N) (d : HQ N L SH SQ W A Hs Sec) (h : d.1 ≠ .key p) : costP p d = 0 := by
  simp [costP, h]

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A forwarded query costs at most one. -/
theorem qb_fwd (p : N) (q : HQ N L SH SQ W A Hs Sec) :
    (fwd q : Pg N L SH SQ SA W A Hs Sec).IsQueryBoundBy (costP p) 1 :=
  ⟨costP_le p q, fun _ => trivial⟩

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A registration at a name other than `p` costs nothing. -/
theorem qb_setK (p : N) (h : GH N SH A) (hon : Bool) (v : Sec) (hp : h.name ≠ p) :
    (setK h hon v : Pg N L SH SQ SA W A Hs Sec).IsQueryBoundBy (costP p) 0 :=
  ⟨by rw [costP_ne p _ fun e => hp (by cases e; rfl)], fun _ => trivial⟩

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A key query costs at most one more than its continuation. -/
theorem qb_keyQ (p : N) (q : HQ N L SH SQ W A Hs Sec) (m : ℕ)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ s hon, (k s hon).IsQueryBoundBy (costP p) m) :
    (OracleAdv.query q fun a =>
      match a.2 with
      | .key s hon => k s hon
      | _ => .ret ((), a) : Pg N L SH SQ SA W A Hs Sec).IsQueryBoundBy (costP p) (m + 1) := by
  refine ⟨by have := costP_le p q; omega, fun a => ?_⟩
  dsimp only
  split
  · exact (hk _ _).mono (by have := costP_le p q; omega)
  · trivial

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The extract step of a name other than `p` costs at most two. -/
theorem qb_doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (p n : N) (hn : n ≠ p)
    (h₁ h₂ : GH N SH A) : (doXtr I n h₁ h₂).IsQueryBoundBy (costP p) 2 := by
  unfold doXtr
  split
  · split
    · exact (qb_keyQ p _ 0 _ fun _ _ => qb_setK p (.xtr n h₁ h₂) _ _ hn).mono (by omega)
    · trivial
  · split
    · exact (qb_keyQ p _ 0 _ fun _ _ => qb_setK p (.xtr n h₁ h₂) _ _ hn).mono (by omega)
    · trivial
  · split
    · split
      · refine ⟨(costP_le p _).trans (by omega), fun a => ?_⟩
        dsimp only
        split
        · refine ⟨(by rw [costP_ne p _ (fun e => by cases e)]; omega), fun b => ?_⟩
          dsimp only
          split
          · exact (qb_setK p (.xtr n _ _) _ _ hn).mono (Nat.zero_le _)
          · trivial
        · trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The expand step of a name other than `p` costs at most two. -/
theorem qb_doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (p n : N) (hn : n ≠ p)
    (h : GH N SH A) (a : A) : (doXpd I n h a).IsQueryBoundBy (costP p) 2 := by
  have h0 := costP_le p (⟨.key h.name, .has h⟩ : HQ N L SH SQ W A Hs Sec)
  have h1 := costP_ne p (⟨.hash, .hash a⟩ : HQ N L SH SQ W A Hs Sec) (by simp)
  unfold doXpd
  split
  · split
    · refine ⟨(costP_le p _).trans (by omega), fun x => ?_⟩
      dsimp only
      split
      · refine ⟨(by rw [costP_ne p _ (fun e => by cases e)]; omega), fun y => ?_⟩
        dsimp only
        split
        · split
          · exact (qb_keyQ p _ 0 _ fun _ _ => qb_setK p (.xpd n h a) _ _ hn).mono (by omega)
          · trivial
        · trivial
      · trivial
    · trivial
  · split
    · refine ⟨(costP_le p _).trans (by omega), fun x => ?_⟩
      dsimp only
      split
      · refine ⟨(by rw [costP_ne p _ (fun e => by cases e)]; omega), fun y => ?_⟩
        dsimp only
        split
        · exact (qb_keyQ p _ 0 _ fun _ _ => qb_setK p (.xpd n h a) _ _ hn).mono (by omega)
        · trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A step of the layer of the children of `p` asks at most two queries of `p`, when `p` is not
its own child. -/
theorem qb_layer_chld (I : KDInst N L SH SQ SA W A Hs Sec) (p : N) (hp : I.G.chld p p = false)
    (d : HQ N L SH SQ W A Hs Sec) :
    ((layer I (I.G.chld p)).impl () d).IsQueryBoundBy (costP p) 2 := by
  have hne : ∀ n, I.G.chld p n = true → n ≠ p := fun n hn e => by simp_all
  unfold OProt.impl
  refine (OracleAdv.isQueryBoundBy_bind (b := 0) ?_ fun _ => trivial)
  rcases d with ⟨_ | n | n, c⟩ <;> cases c <;>
    first
    | exact (qb_fwd p _).mono (by omega)
    | simp only [layer]
      split
      · first
        | exact qb_doXtr I p n (hne n (by assumption)) _ _
        | exact qb_doXpd I p n (hne n (by assumption)) _ _
        | trivial
      · exact (qb_fwd p _).mono (by omega)

section Latch

variable {Q R : Type}

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A step of the latch asks at most its query. -/
theorem qb_latch (w : R → Option Bool) (dead : Bool → R) (c : Q → ℕ) (s : Option Bool) (d : Q) :
    ((latchProt w dead).impl s d).IsQueryBoundBy c (c d) := by
  cases s with
  | some b => trivial
  | none => exact ⟨le_rfl, fun _ => trivial⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A step of the latch asks at most its query. -/
theorem allQ_latch (w : R → Option Bool) (dead : Bool → R) (P : Q → Prop) (s : Option Bool)
    (d : Q) (hd : P d) : AllQ P ((latchProt w dead).impl s d) := by
  cases s with
  | some b => trivial
  | none => exact ⟨hd, fun _ => trivial⟩

end Latch

section Sum

variable {ι : Type} [DecidableEq ι] {Q R : Type}

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The simulation of the names other than `i` asks the queries of `B` at `i`. -/
theorem isumSim_isQueryBound {α : Type} (i : ι) (L : (j : {j // j ≠ i}) → KeyedGame Q R)
    (B : OracleAdv (Σ _ : ι, Q) (Σ _ : ι, R) α) (n : ℕ)
    (hB : B.IsQueryBoundBy (fun d => if d.1 = i then 1 else 0) n) (r : isumState L) :
    (isumSim i L B r).IsQueryBound n := by
  induction B generalizing n r with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x n (hB x) r
  | query d f ih =>
    obtain ⟨j, q⟩ := d
    obtain ⟨hle, hk⟩ := hB
    by_cases h : j = i
    · subst h
      simp only [↓reduceIte] at hle hk
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [isumSim, dite_true]
      exact fun a => ih _ n (by simpa using hk ⟨j, a⟩) r
    · simp only [h, ↓reduceIte, Nat.sub_zero] at hk
      simp only [isumSim, h, dite_false]
      exact fun x => ih _ n (hk _) _

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The simulation of the names other than `i` asks the queries of `B` at `i`. -/
theorem isumSim_allQ {α : Type} (i : ι) (L : (j : {j // j ≠ i}) → KeyedGame Q R)
    (P : Q → Prop) (B : OracleAdv (Σ _ : ι, Q) (Σ _ : ι, R) α)
    (hB : AllQ (fun d => d.1 = i → P d.2) B) (r : isumState L) :
    AllQ P (isumSim i L B r) := by
  induction B generalizing r with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x (hB x) r
  | query d f ih =>
    obtain ⟨j, q⟩ := d
    by_cases h : j = i
    · subst h
      simp only [isumSim, dite_true]
      exact ⟨hB.1 rfl, fun a => ih _ (hB.2 _) r⟩
    · simp only [isumSim, h, dite_false]
      exact fun x => ih _ (hB.2 _) _

end Sum

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A step of the layer of the children of `p` at a clean query asks no `GET` of `p`. -/
theorem allQ_layer_chld (I : KDInst N L SH SQ SA W A Hs Sec) (p : N)
    (d : HQ N L SH SQ W A Hs Sec) (hd : cleanAt p d) :
    AllQ (fun d : HQ N L SH SQ W A Hs Sec => d.1 = .key p → notGet d.2)
      ((layer I (I.G.chld p)).impl () d) := by
  have hf : ∀ q : HQ N L SH SQ W A Hs Sec, (q.1 = .key p → notGet q.2) →
      AllQ (fun d : HQ N L SH SQ W A Hs Sec => d.1 = .key p → notGet d.2)
        (fwd q : Pg N L SH SQ SA W A Hs Sec) := fun q hq => ⟨hq, fun _ => trivial⟩
  have hk : ∀ (q : HQ N L SH SQ W A Hs Sec) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec),
      (q.1 = .key p → notGet q.2) →
      (∀ s hon, AllQ (fun d : HQ N L SH SQ W A Hs Sec => d.1 = .key p → notGet d.2) (k s hon)) →
      AllQ (fun d : HQ N L SH SQ W A Hs Sec => d.1 = .key p → notGet d.2)
        (OracleAdv.query q fun a =>
          match a.2 with
          | .key s hon => k s hon
          | _ => .ret ((), a) : Pg N L SH SQ SA W A Hs Sec) := by
    intro q k hq hk
    refine ⟨hq, fun a => ?_⟩
    dsimp only
    split
    · exact hk _ _
    · trivial
  have hs : ∀ (h : GH N SH A) hon v,
      AllQ (fun d : HQ N L SH SQ W A Hs Sec => d.1 = .key p → notGet d.2)
        (setK h hon v : Pg N L SH SQ SA W A Hs Sec) := fun _ _ _ => hf _ fun _ => trivial
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with ⟨_ | n | n, c⟩
  · exact hf _ fun e => by cases e
  swap
  · exact hf _ fun e => by cases e
  cases c with
  | set h hon k =>
    simp only [layer]
    split
    · trivial
    · exact hf _ fun _ => trivial
  | get h => exact hf _ fun e => (hd e).elim
  | has h => exact hf _ fun _ => trivial
  | eval h x => exact hf _ fun e => (hd e).elim
  | hash a => exact hf _ fun _ => trivial
  | srcOwn q => exact hf _ fun _ => trivial
  | srcXtr s v => exact hf _ fun _ => trivial
  | xtr h₁ h₂ =>
    simp only [layer]
    split
    · rename_i hc
      unfold doXtr
      split
      · split
        · exact hk _ _ (fun _ => trivial) fun _ _ => hs _ _ _
        · trivial
      · split
        · exact hk _ _ (fun _ => trivial) fun _ _ => hs _ _ _
        · trivial
      · rename_i s i hkd
        simp [KDGraph.chld, KDGraph.keyParent, hkd] at hc
      · trivial
    · exact hf _ fun _ => trivial
  | xpd h a =>
    simp only [layer]
    split
    · unfold doXpd
      split
      · split
        · refine ⟨fun _ => trivial, fun x => ?_⟩
          dsimp only
          split
          · refine ⟨(fun e => by cases e), fun y => ?_⟩
            dsimp only
            split
            · split
              · exact hk _ _ (fun _ => trivial) fun _ _ => hs _ _ _
              · trivial
            · trivial
          · trivial
        · trivial
      · split
        · refine ⟨fun _ => trivial, fun x => ?_⟩
          dsimp only
          split
          · refine ⟨(fun e => by cases e), fun y => ?_⟩
            dsimp only
            split
            · exact hk _ _ (fun _ => trivial) fun _ _ => hs _ _ _
            · trivial
          · trivial
        · trivial
      · trivial
    · exact hf _ fun _ => trivial

/-- **The reduction to the key package asks no `GET`** and at most two queries for each query
of the adversary of the modular game, when `p` is not its own child. -/
theorem prfRed_queries (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N)
    (hp : I.G.chld p p = false)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hX : AllQ (cleanAt p) X) (q : ℕ) (hq : X.IsQueryBound q) :
    (prfRed I g p X).IsQueryBound (2 * q) ∧ AllQ notGet (prfRed I g p X) := by
  unfold prfRed OProt.simRed
  refine ⟨isumSim_isQueryBound _ _ _ _ ?_ _, isumSim_allQ _ _ _ _ ?_ _⟩
  · have h1 := OracleAdv.isQueryBoundBy_simulate _ (fun _ => 2) (costP p)
      (fun _ d => qb_layer_chld I p hp d) ((hq.isQueryBoundBy_one).mul_left 2) ()
    have h2 := OracleAdv.isQueryBoundBy_bind (b := 0) h1 (f := fun x => .ret x.1)
      fun _ => trivial
    have h3 := OracleAdv.isQueryBoundBy_simulate _ (costP p) (costP p)
      (fun s d => qb_latch endA deadA (costP p) s d) h2 none
    have h4 := OracleAdv.isQueryBoundBy_bind (b := 0) h3 (f := fun x => .ret x.1)
      fun _ => trivial
    simp only [Nat.add_zero] at h4
    exact h4
  · have h1 := AllQ.simulate (fun _ d hd => allQ_layer_chld I p d hd) hX ()
    have h2 := AllQ.bind (f := fun x => (.ret x.1 : OracleAdv (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec) Bool)) h1 fun _ => trivial
    have h3 := AllQ.simulate (fun s d hd => allQ_latch endA deadA _ s d hd) h2 none
    exact AllQ.bind h3 fun _ => trivial

/-! ## The source node and the node of a name extracted by a source -/

/-- **The reduction of the hop of a source** (BDEFKK Lemma D.5): the adversary of the modular
game through the layer of no name, the latch, the indexed sum of the other components and the
adapter of the source. -/
noncomputable def srcRed (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool)) Bool :=
  (srcAdapt (N := N) (L := L) (W := W) (A := A) (Hs := Hs)).simRed
    (isumRed (.src n) (fun j : {j : Ix N // j ≠ .src n} => comp I g j.1)
      ((latchProt endA deadA).simRed ((layer I noN).simRed X)))

/-- **The source node is the replacement of the component of the source**: the hop that makes
the source `n` ideal is the advantage of `srcRed` between its real and its ideal game. -/
theorem src_node_eq (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N)
    (hg : g.s n = false)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g noN) (modG I (g.srcI n) noN) X =
      KeyedGame.advantage ((I.src n).game false) ((I.src n).game true) (srcRed I g n X) := by
  unfold modG hub srcRed
  rw [KeyedGame.advantage_over, comp_srcI I g n, advantage_latch_isum_update]
  have e : comp I g (.src n) = srcComp ((I.src n).game false) := by
    simp [comp, hg]
  rw [e]
  exact KeyedGame.advantage_over _ _ _ _

/-! ## The modular game of no name -/

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The layer of no name forwards every query. -/
theorem layer_noN_step (I : KDInst N L SH SQ SA W A Hs Sec) (q : HQ N L SH SQ W A Hs Sec) :
    (layer I noN).step () q = fwd q := by
  rcases q with ⟨_ | _ | _, _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp [layer, noN]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A keyed game under the layer of no name answers as the game. -/
theorem over_layer_noN_oracle (I : KDInst N L SH SQ SA W A Hs Sec)
    (H : KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) (k : H.Key)
    (s : Unit × H.State) (q : HQ N L SH SQ W A Hs Sec) :
    (H.over (layer I noN)).oracle k s q = (H.oracle k s.2 q).map fun x => (x.1, ((), x.2)) := by
  obtain ⟨⟨⟩, s⟩ := s
  simp only [KeyedGame.over, OracleAdv.simOracle, OProt.impl, layer_noN_step, fwd,
    OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  simp only [PMF.pure_map]
  rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **A step of the modular game of no name over the components `K` before the end**: the
step of the component asked, with the end of its answer. -/
theorem modK_oracle_none (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (k : (latch (KeyedGame.isum K) endA deadA).Key) (st : isumState K) (j : Ix N)
    (q : CQ N L SH SQ W A Hs Sec) :
    ((latch (KeyedGame.isum K) endA deadA).over (layer I noN)).oracle k ((), (none, st))
        ⟨j, q⟩ =
      (lazyStep (K j) (st j) q).map fun r =>
        ((⟨j, r.1⟩ : HA N SH SA A Hs Sec),
          ((), (endA (⟨j, r.1⟩ : HA N SH SA A Hs Sec), Function.update st j r.2))) := by
  rw [over_layer_noN_oracle]
  change (OracleAdv.simOracle (latchProt endA deadA).impl (isumOracle K) (none, st) ⟨j, q⟩).map
    _ = _
  rw [simOracle_latch_none]
  simp only [isumOracle, PMF.map_comp]
  exact (PMF.map_comp _ _ _).trans rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **A step of the modular game of no name after the end** answers the end and keeps the
state. -/
theorem modK_oracle_some (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (k : (latch (KeyedGame.isum K) endA deadA).Key) (b : Bool) (st : isumState K)
    (d : HQ N L SH SQ W A Hs Sec) :
    ((latch (KeyedGame.isum K) endA deadA).over (layer I noN)).oracle k ((), (some b, st)) d =
      PMF.pure (deadA b, ((), (some b, st))) := by
  rw [over_layer_noN_oracle]
  change (OracleAdv.simOracle (latchProt endA deadA).impl (isumOracle K) (some b, st) d).map
    _ = _
  rw [simOracle_latch_some]
  exact PMF.pure_map _ _

/-! ## The hash node -/

/-- The oracles of the components with the collision-free hash. -/
noncomputable def hashOr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    (i : Ix N) → (comp I g i).Key → (comp I g i).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g i).State)
  | .hash => (hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) I.th true).oracle
  | .key n => (comp I g (.key n)).oracle
  | .src n => (comp I g (.src n)).oracle

/-- **The components with the collision-free hash** are those of `g` with the oracles
`hashOr`. -/
theorem comp_hash (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    comp I (Hop.apply I.G .hash g) = fun i => reOracle (comp I g i) (hashOr I g i) := by
  funext i
  cases i <;> rfl

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq Sec]
  [Fintype N] in
/-- The hashed arguments after a step of the hash: unchanged, or the argument of a hash query
that does not abort put in front. -/
theorem hashPkg_support (th : A → Hs) (c : Bool) (l : List A) (q : CQ N L SH SQ W A Hs Sec)
    (x : CA N SH SA A Hs Sec × List A)
    (hx : x ∈ ((hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) th c).oracle
      () l q).support) :
    x.2 = l ∨ ∃ a, q = .hash a ∧
      (c && l.any (fun a' => decide (a' ≠ a) && decide (th a' = th a))) = false ∧
      x.2 = a :: l := by
  cases q with
  | hash a =>
    simp only [hashPkg] at hx
    split_ifs at hx with hc <;> simp only [PMF.support_pure] at hx <;> subst hx
    · exact Or.inl rfl
    · exact Or.inr ⟨a, rfl, by simpa using hc, rfl⟩
  | _ =>
    simp only [hashPkg, PMF.support_pure] at hx
    subst hx
    exact Or.inl rfl

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq Sec]
  [Fintype N] in
/-- The hash without a collision of the argument with a hashed one answers as the
collision-free hash. -/
theorem hashPkg_oracle_noColl (th : A → Hs) (c c' : Bool) (l : List A) (a : A)
    (hc : l.any (fun a' => decide (a' ≠ a) && decide (th a' = th a)) = false) :
    (hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (Sec := Sec) th
        c).oracle () l (.hash a) =
      (hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (Sec := Sec) th
        c').oracle () l (.hash a) := by
  simp only [hashPkg, hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq Sec]
  [Fintype N] in
/-- The hash that does not abort puts every hashed argument in front. -/
theorem hashPkg_false_support (th : A → Hs) (c : Bool) (hc : c = false) (l : List A) (a : A)
    (x : CA N SH SA A Hs Sec × List A)
    (hx : x ∈ ((hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) th c).oracle
      () l (.hash a)).support) :
    x.2 = a :: l := by
  subst hc
  simp only [hashPkg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.support_pure] at hx
  rw [hx]

/-- **The hashed arguments after a step of the modular game of no name**: unchanged, or the
argument of a hash query before the end that does not abort put in front. -/
theorem modG_noN_hlist (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hx : x ∈ ((modG I g noN).oracle k s d).support) :
    ((x.2.2.2 .hash).2 : List A) = (s.2.2 .hash).2 ∨ ∃ a, d = ⟨.hash, .hash a⟩ ∧
      s.2.1 = none ∧
      (g.c && List.any (s.2.2 .hash).2
        (fun a' => decide (a' ≠ a) && decide (I.th a' = I.th a))) = false ∧
      ((x.2.2.2 .hash).2 : List A) = a :: (s.2.2 .hash).2 := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e := modK_oracle_some I (comp I g) k b st d
    unfold modG hub at hx
    rw [e] at hx
    have hx' := (PMF.mem_support_pure_iff _ _).1 hx
    subst hx'
    exact Or.inl rfl
  | none =>
    obtain ⟨j, q⟩ := d
    have e := modK_oracle_none I (comp I g) k st j q
    unfold modG hub at hx
    rw [e] at hx
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    cases j with
    | hash =>
      simp only [lazyStep, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image] at hr
      obtain ⟨_, _, y, hy, rfl⟩ := hr
      rcases hashPkg_support I.th g.c _ q y hy with h | ⟨a, rfl, hc, h⟩
      · left
        grind
      · right
        exact ⟨a, rfl, rfl, hc, by grind⟩
    | key n =>
      left
      simp
    | src n =>
      left
      simp


/-- The hash of the expand arguments as an unkeyed hash scheme. -/
abbrev hashScheme [Fintype Hs] [Nonempty Hs] (I : KDInst N L SH SQ SA W A Hs Sec) :
    HashScheme where
  Key := Unit
  Input := A
  Output := Hs
  hash _ := I.th

/-- **The collision finder of the hash step** (BDEFKK Lemma D.2): it runs an adversary against
the modular game of no name at `g` and outputs a colliding pair of the hashed arguments. -/
noncomputable def hashAdv [Fintype Hs] [Nonempty Hs] (I : KDInst N L SH SQ SA W A Hs Sec)
    (g : Cfg N) (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    CR_Search_Adversary (hashScheme I) := fun _ =>
  liftPMF (((modG I g noN).keyDist.bind fun k =>
    OracleAdv.run ((modG I g noN).oracle k) X (modG I g noN).init).map
      fun x => findColl I.th I.a0 (x.2.2.2 .hash).2)

/-- The probability of a collision of the hashed arguments at the end of a run against the
modular game of no name is at most the collision search advantage of `hashAdv`. -/
theorem hashColl_le_cr [Fintype Hs] [Nonempty Hs] (I : KDInst N L SH SQ SA W A Hs Sec)
    (g : Cfg N) (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    ((modG I g noN).keyDist.bind fun k =>
      (OracleAdv.run ((modG I g noN).oracle k) X (modG I g noN).init).map
        fun x => hasColl I.th ((x.2.2.2 .hash).2 : List A)) true ≤
      CR_Search_Advantage (hashScheme I) (hashAdv I g X) := by
  rw [← PMF.map_bind, ← prTrue_liftPMF _ Heap.empty, ← liftPMF_bind_pure]
  have hh : hashAdv I g X = fun _ => SPComp.bind
      (liftPMF ((modG I g noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I g noN).oracle k) X (modG I g noN).init))
      fun x => SPComp.pure (findColl I.th I.a0 ((x.2.2.2 .hash).2 : List A)) := by
    funext _
    rw [liftPMF_bind_pure]
    rfl
  rw [hh]
  exact CatCrypt.Crypto.Assumptions.prTrue_le_cr_search_of_collision (hashScheme I) _ _ _
    fun _ x hw => findColl_spec I.th I.a0 _ hw

/-! ## The collision node -/

/-- The inputs of the derivations of the names of `T`: a name, a key and an input of that
name. -/
abbrev CollIn (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) : Type :=
  {x : N × Sec × DIn L W Hs // T x.1 = true ∧ I.G.inK x.1 x.2.2 = true}

/-- **The derivation functions of the names of `T` as one unkeyed hash scheme** on the name,
the key and an input of that name (BDEFKK Lemma A.1 with repair R4). -/
abbrev collScheme [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (T : N → Bool) : HashScheme where
  Key := Unit
  Input := CollIn I T
  Output := Sec
  hash _ x := I.fC x.1.1 x.1.2.1 x.1.2.2

/-- The key package of `n` in a state of the hub. -/
def kpOf (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) (n : N) :
    KPSt N L SH W A Hs Sec :=
  (st (.key n)).2

/-- The state of the real game of the source `i` in a state of the hub with real sources. -/
def srcOf (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g.srcR))
    (i : N) : ((I.src i).game false).State :=
  (st (.src i)).2.2

/-- **The key and the input of the derivation of a handle**, read from the key tables and, for
a name extracted by a source, from the values `rv` of the representatives of the source. -/
def inpOf (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) : GH N SH A → Option (Sec × DIn L W Hs)
  | .xtr n h₁ h₂ =>
    match I.G.kind n with
    | .xtr _ _ .salt => ((kpOf I g.srcR st h₁.name).tab h₁).map fun y => (y.1, .xtr)
    | .xtr _ _ .ikm => ((kpOf I g.srcR st h₂.name).tab h₂).map fun y => (y.1, .xtr)
    | .xtr _ i .src =>
      match h₂ with
      | .src _ r =>
        match (kpOf I g.srcR st h₁.name).tab h₁, rv i (srcOf I g st i) r with
        | some y, some w => some (y.1, .dh w)
        | _, _ => none
      | _ => none
    | _ => none
  | .xpd n h a =>
    match I.G.kind n, I.G.lab n with
    | .xpd _, some l => ((kpOf I g.srcR st h.name).tab h).map fun y => (y.1, .xpd l (I.th a))
    | .mac _, _ => ((kpOf I g.srcR st h.name).tab h).map fun y => (y.1, .mac (I.th a))
    | _, _ => none
  | _ => none

/-- The inputs of the logged dishonest keys of the names of `T` in a state of the hub. -/
noncomputable def collIns (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) : List (CollIn I T) :=
  (Finset.univ : Finset N).toList.flatMap fun n =>
    (kpOf I g.srcR st n).log.filterMap fun e =>
      if e.2.2 then none
      else (inpOf I g rv st e.1).bind fun y =>
        if h : T n = true ∧ I.G.inK n y.2 = true then some ⟨(n, y.1, y.2), h⟩ else none

/-- The first pair of different inputs of one name in a list that have one value under the
derivation function of the name, or `(d0, d0)`. -/
def findPair (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (d0 : CollIn I T)
    (l : List (CollIn I T)) : CollIn I T × CollIn I T :=
  match (l.flatMap fun a => l.map fun b => (a, b)).find? (fun p =>
      decide (p.1.1.1 = p.2.1.1) && decide (p.1 ≠ p.2) &&
        decide (I.fC p.1.1.1 p.1.1.2.1 p.1.1.2.2 = I.fC p.2.1.1 p.2.1.2.1 p.2.1.2.2)) with
  | some p => p
  | none => (d0, d0)

/-- **The collision finder of the step to pattern `D`** (BDEFKK Lemma D.3): it runs the hop
reduction against the modular game of no name at `g` with real sources, and outputs the inputs
of two logged dishonest keys of one name of `T` that differ and have one value, or `(d0, d0)`.
The two inputs have the same name. -/
noncomputable def collAdv [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (g : Cfg N) (T : N → Bool) (d0 : CollIn I T)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    CR_Search_Adversary (collScheme I T) := fun _ =>
  liftPMF (((modG I g.srcR noN).keyDist.bind fun k =>
    OracleAdv.run ((modG I g.srcR noN).oracle k) (hopRed I noN B) (modG I g.srcR noN).init).map
      fun x => findPair I T d0 (collIns I g T rv x.2.2.2))

/-- The oracles of the components with the pattern `p` at the names of `S`. -/
noncomputable def patOr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool)
    (p : Pat) :
    (i : Ix N) → (comp I g i).Key → (comp I g i).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g i).State)
  | .hash => (comp I g .hash).oracle
  | .key n => (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n) (g.I n) (g.E n)
      (if S n then p else g.P n)).oracle
  | .src n => (comp I g (.src n)).oracle

/-- **The components with the pattern `p` at the names of `S`** are those of `g` with the
oracles `patOr`. -/
theorem comp_pat (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool) (p : Pat) :
    comp I (g.pat S p) = fun i => reOracle (comp I g i) (patOr I g S p i) := by
  funext i
  cases i <;> rfl

/-- A log holds two dishonest entries with one value. -/
def dupD : List (GH N SH A × Sec × Bool) → Bool
  | [] => false
  | e :: l => (!e.2.2 && l.any fun e' => !e'.2.2 && decide (e'.2.1 = e.2.1)) || dupD l

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [Fintype N] in
/-- An entry appended to a log adds a pair of dishonest entries with one value exactly when it
is dishonest and the log holds a dishonest entry with its value. -/
theorem dupD_append (l : List (GH N SH A × Sec × Bool)) (e : GH N SH A × Sec × Bool) :
    dupD (l ++ [e]) =
      (dupD l || (!e.2.2 && l.any fun e' => !e'.2.2 && decide (e'.2.1 = e.2.1))) := by
  induction l with
  | nil => simp [dupD]
  | cons a l ih =>
    simp only [List.cons_append, dupD, ih, List.any_append, List.any_cons, List.any_nil]
    grind

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [Fintype N] in
/-- The honesty of a logged key is `some false` exactly when a dishonest entry has its
value. -/
theorem logHonP_eq_some_false (l : List (GH N SH A × Sec × Bool)) (k : Sec) :
    logHonP l k = some false ↔ (l.any fun e => !e.2.2 && decide (e.2.1 = k)) = true := by
  unfold logHonP
  grind

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- The log after a registration: unchanged, or the registered key appended. -/
theorem regK_log (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    (regK (SA := SA) p σ h hon k).2.log = σ.log ∨
      (regK (SA := SA) p σ h hon k).2.log = σ.log ++ [(h, k, hon)] := by
  unfold regK
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

omit [Fintype N] in
/-- **The log after a step of a key package**: unchanged, or a registration at a new handle
appended, whose key is the given one unless it is sampled. -/
theorem keyStep_log (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep u f dom ideal evl p σ q).support) :
    z.2.log = σ.log ∨ ∃ h hon k k', q = .set h hon k ∧ σ.tab h = none ∧
      ((ideal && hon) = false → k' = k) ∧ z.2.log = σ.log ++ [(h, k', hon)] := by
  cases q with
  | set h hon k =>
    simp only [keyStep] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
    · rename_i ht
      obtain ⟨k', hk', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      have hk : (ideal && hon) = false → k' = k := by
        intro hb
        rw [hb] at hk'
        simpa using hk'
      rcases regK_log (SA := SA) p σ h hon k' with e | e
      · exact Or.inl e
      · exact Or.inr ⟨h, hon, k, k', rfl, ht, hk, e⟩
  | eval h x =>
    left
    simp only [keyStep] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
    · split_ifs at hz
      · split at hz
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
          subst hz
          rfl
        · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
          rfl
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rfl
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        rfl
  | get h =>
    left
    simp only [keyStep] at hz
    split at hz <;>
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  | has h =>
    left
    simp only [keyStep] at hz
    split at hz <;>
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  | _ =>
    left
    simp only [keyStep, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl

omit [Fintype N] in
/-- **Patterns `Z` and `D` agree** off a dishonest registration at a new handle of a key whose
value is logged as dishonest. -/
theorem keyStep_D_eq_Z (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hq : ∀ h k, q = .set h false k → σ.tab h = none → logHonP σ.log k ≠ some false) :
    keyStep (SA := SA) u f dom ideal evl .D σ q = keyStep u f dom ideal evl .Z σ q := by
  cases q with
  | set h hon k =>
    simp only [keyStep]
    split
    · rfl
    · rename_i ht
      cases hon with
      | true => congr 1
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
        have hk := hq h k rfl ht
        congr 1
        unfold regK
        split
        · rfl
        · rename_i e he
          cases e
          · exact absurd he hk
          · simp [patAct]
  | _ => rfl

omit [Fintype N] in
/-- **A dishonest registration at pattern `Z`** of a key whose value is logged as dishonest
logs two dishonest keys with one value. -/
theorem keyStep_Z_dupD (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (k : Sec)
    (ht : σ.tab h = none) (hl : logHonP σ.log k = some false)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep (SQ := SQ) u f dom ideal evl .Z σ (.set h false k)).support) :
    dupD z.2.log = true := by
  simp only [keyStep, ht, Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
    PMF.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  unfold regK
  rw [hl]
  simp only [patAct, dupD_append, Bool.not_false, Bool.true_and, Bool.or_eq_true]
  exact Or.inr ((logHonP_eq_some_false _ _).1 hl)

/-- **A step of the modular game of no name before the end at the key package of `n`**: the
package is unchanged, or the query is at `n` and the package takes a state of its step. -/
theorem modG_noN_kpOf (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (k : (modG I g noN).Key)
    (st : isumState (comp I g)) (j : Ix N) (q : CQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hx : x ∈ ((modG I g noN).oracle k ((), (none, st)) ⟨j, q⟩).support) (n : N) :
    j ≠ .key n ∧ kpOf I g x.2.2.2 n = kpOf I g st n ∨ j = .key n ∧
      ∃ y ∈ (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n)
        (kpOf I g st n) q).support, kpOf I g x.2.2.2 n = y.2 := by
  have e := modK_oracle_none I (comp I g) k st j q
  unfold modG hub at hx
  rw [e] at hx
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  by_cases hj : j = .key n
  · subst hj
    right
    refine ⟨rfl, ?_⟩
    simp only [lazyStep, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
      Set.mem_image] at hr
    obtain ⟨_, _, y, hy, rfl⟩ := hr
    exact ⟨y, hy, by simp only [kpOf, Function.update_self]; rfl⟩
  · left
    refine ⟨hj, ?_⟩
    simp only [kpOf, Function.update_of_ne (Ne.symm hj)]
    rfl

omit [Fintype N] in
/-- The lazily keyed step of a key package depends on its pattern through the step at the
state of the package. -/
theorem lazyStep_keyPkg_congr (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (z : Option (GH N SH A × Sec)) (ideal evl : Bool) (p₁ p₂ : Pat)
    (s : Option Unit × KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (h : keyStep (SA := SA) u f dom ideal evl p₁ s.2 q = keyStep u f dom ideal evl p₂ s.2 q) :
    lazyStep (keyPkg (SQ := SQ) (SA := SA) u f dom z ideal evl p₁) s q =
      lazyStep (keyPkg (SQ := SQ) (SA := SA) u f dom z ideal evl p₂) s q := by
  simp only [lazyStep]
  congr 1
  funext w
  exact congrArg _ h

/-- Two dishonest keys with one value are logged at a name of `S`. -/
noncomputable def collBad (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool)
    (st : isumState (comp I g.srcR)) : Bool :=
  decide (∃ n, S n = true ∧ dupD (kpOf I g.srcR st n).log = true)

/-- **The step to pattern `D` at the names `S`** is at most the probability that two dishonest
keys with one value are logged at a name of `S` in the game at pattern `Z` (identical until
the abort of pattern `D`). -/
theorem coll_step_le_bad (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool)
    (hS : ∀ n, S n = true → g.P n = .Z) (hs : ∀ n, g.s n = false)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g noN) (modG I (g.pat S .D) noN) X ≤
      (((modG I g.srcR noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I g.srcR noN).oracle k) X (modG I g.srcR noN).init).map
          fun y => collBad I g S y.2.2.2) true := by
  have hg : g.srcR = g := by
    cases g
    simp only [Cfg.srcR, Cfg.mk.injEq, true_and]
    funext n
    exact (hs n).symm
  have e₁ : modG I g noN = modG I g.srcR noN := by rw [hg]
  have e₂ : modG I (g.pat S .D) noN = (latch (KeyedGame.isum fun i =>
      reOracle (comp I g.srcR i) (patOr I g.srcR S .D i)) endA deadA).over (layer I noN) := by
    unfold modG hub
    rw [← comp_pat, hg]
  rw [e₁, e₂]
  have hS' : ∀ n, S n = true → g.srcR.P n = .Z := hS
  let trig : (modG I g.srcR noN).State → HQ N L SH SQ W A Hs Sec → Bool := fun s d =>
    s.2.1.isNone &&
      match d with
      | ⟨.key n, .set h hon k⟩ => S n && !hon && ((kpOf I g.srcR s.2.2 n).tab h).isNone &&
          decide (logHonP (kpOf I g.srcR s.2.2 n).log k = some false)
      | _ => false
  have hdead : ∀ (k : (modG I g.srcR noN).Key) b st d z,
      z ∈ ((modG I g.srcR noN).oracle k ((), (some b, st)) d).support →
        z.2 = ((), (some b, st)) := by
    intro k b st d z hz
    have e := modK_oracle_some I (comp I g.srcR) k b st d
    have hz' : z ∈ (((latch (KeyedGame.isum (comp I g.srcR)) endA deadA).over
        (layer I noN)).oracle k ((), (some b, st)) d).support := hz
    rw [e] at hz'
    have hz'' := (PMF.mem_support_pure_iff _ _).1 hz'
    subst hz''
    rfl
  refine advantage_over_latch_isum_reOracle_trig (comp I g.srcR) (patOr I g.srcR S .D) endA
    deadA (layer I noN) X (fun s => collBad I g S s.2.2) trig ?_ ?_ ?_ ?_
  · simp only [collBad, decide_eq_false_iff_not, not_exists, not_and]
    intro n _
    change dupD (kpInit (I.zeroOf n)).log ≠ true
    cases I.zeroOf n <;> simp [kpInit, dupD]
  · intro k s d hs z hz
    obtain ⟨⟨⟩, lt, st⟩ := s
    cases lt with
    | some b =>
      rw [hdead k b st d z hz]
      exact hs
    | none =>
      obtain ⟨j, q⟩ := d
      simp only [collBad, decide_eq_true_eq] at hs ⊢
      obtain ⟨n, hn, hd⟩ := hs
      refine ⟨n, hn, ?_⟩
      rcases modG_noN_kpOf I g.srcR k st j q z hz n with ⟨-, h⟩ | ⟨-, y, hy, h⟩
      · rw [h]
        exact hd
      · rw [h]
        rcases keyStep_log _ _ _ _ _ _ _ q y hy with h' | ⟨h0, hon, k0, k', -, -, -, h'⟩
        · rw [h']
          exact hd
        · rw [h', dupD_append, hd, Bool.true_or]
  · intro k s d hs ht
    obtain ⟨⟨⟩, lt, st⟩ := s
    cases lt with
    | some b =>
      refine ⟨(modK_oracle_some I (fun i => reOracle (comp I g.srcR i)
        (patOr I g.srcR S .D i)) k b st d).trans
        (modK_oracle_some I (comp I g.srcR) k b st d).symm, fun z hz => ?_⟩
      rw [hdead k b st d z hz]
      exact hs
    | none =>
      obtain ⟨j, q⟩ := d
      have hq : ∀ n, j = .key n → S n = true → ∀ h k0, q = .set h false k0 →
          (kpOf I g.srcR st n).tab h = none →
            logHonP (kpOf I g.srcR st n).log k0 ≠ some false := by
        rintro n rfl hn h k0 rfl ht' hl
        simp [trig, hn, ht', hl] at ht
      refine ⟨?_, fun z hz => ?_⟩
      · refine (modK_oracle_none I (fun i => reOracle (comp I g.srcR i)
          (patOr I g.srcR S .D i)) k st j q).trans
          (Eq.trans ?_ (modK_oracle_none I (comp I g.srcR) k st j q).symm)
        cases j with
        | hash => rfl
        | src n => rfl
        | key n =>
          congr 1
          change lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
              (g.srcR.I n) (g.srcR.E n) (if S n then .D else g.srcR.P n)) (st (.key n)) q =
            lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
              (g.srcR.I n) (g.srcR.E n) (g.srcR.P n)) (st (.key n)) q
          refine lazyStep_keyPkg_congr _ _ _ _ _ _ _ _ _ q ?_
          by_cases hn : S n = true
          · simp only [hn, ↓reduceIte, hS' n hn]
            exact keyStep_D_eq_Z _ _ _ _ _ _ q (hq n rfl hn)
          · rw [Bool.not_eq_true] at hn
            simp only [hn, Bool.false_eq_true, ↓reduceIte]
      · simp only [collBad, decide_eq_false_iff_not, not_exists, not_and] at hs ⊢
        intro n hn
        rcases modG_noN_kpOf I g.srcR k st j q z hz n with ⟨-, h⟩ | ⟨rfl, y, hy, h⟩
        · rw [h]
          exact hs n hn
        · rw [h]
          rcases keyStep_log _ _ _ _ _ _ _ q y hy with h' | ⟨h0, hon, k0, k', rfl, ht', hk, h'⟩
          · rw [h']
            exact hs n hn
          · rw [h', dupD_append]
            have hd := hs n hn
            cases hon with
            | true => simpa using hd
            | false =>
              have hk' : k' = k0 := hk (by simp)
              subst hk'
              have hl := hq n rfl hn h0 k' rfl ht'
              rw [Ne, logHonP_eq_some_false] at hl
              simp_all
  · intro k s d hs ht z hz
    obtain ⟨⟨⟩, lt, st⟩ := s
    cases lt with
    | some b => simp [trig] at ht
    | none =>
      obtain ⟨j, q⟩ := d
      cases j with
      | key n =>
        cases q with
        | set h hon k0 =>
          simp only [trig, Option.isNone_none, Bool.true_and, Bool.and_eq_true,
            Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq,
            Option.isNone_iff_eq_none] at ht
          obtain ⟨⟨⟨hn, rfl⟩, ht'⟩, hl⟩ := ht
          simp only [collBad, decide_eq_true_eq]
          refine ⟨n, hn, ?_⟩
          rcases modG_noN_kpOf I g.srcR k st (.key n) (.set h false k0) z hz n with
            ⟨hne, -⟩ | ⟨-, y, hy, h'⟩
          · exact absurd rfl hne
          · rw [h']
            rw [hS' n hn] at hy
            exact keyStep_Z_dupD _ _ _ _ _ _ h k0 ht' hl y hy
        | _ => simp [trig] at ht
      | hash => simp [trig] at ht
      | src n => simp [trig] at ht

/-! ### Steps of a key package and of a source -/

omit [Fintype N] in
/-- **The table and log after a step of a key package**: unchanged, or a registration at a new
handle stored and appended, whose key is the given one unless it is sampled, and which at pattern
`D` is no dishonest key with a dishonest logged value. -/
theorem keyStep_cases (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep u f dom ideal evl p σ q).support) :
    (z.2.tab = σ.tab ∧ z.2.log = σ.log) ∨ ∃ h hon k k', q = .set h hon k ∧ σ.tab h = none ∧
      ((ideal && hon) = false → k' = k) ∧
      z.2.tab = Function.update σ.tab h (some (k', hon)) ∧ z.2.log = σ.log ++ [(h, k', hon)] ∧
      (p = .D → hon = false → logHonP σ.log k' ≠ some false) := by
  cases q with
  | set h hon k =>
    simp only [keyStep] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl ⟨rfl, rfl⟩
    · rename_i ht
      obtain ⟨k', hk', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      have hk : (ideal && hon) = false → k' = k := by
        intro hb
        rw [hb] at hk'
        simpa using hk'
      unfold regK
      split
      · rename_i hl
        exact Or.inr ⟨h, hon, k, k', rfl, ht, hk, rfl, rfl, fun _ _ e => by simp [hl] at e⟩
      · rename_i hon' hl
        split
        · rename_i hp
          refine Or.inr ⟨h, hon, k, k', rfl, ht, hk, rfl, rfl, fun e he => ?_⟩
          subst e he
          rw [hl]
          cases hon' <;> simp_all [patAct]
        · exact Or.inl ⟨rfl, rfl⟩
  | eval h x =>
    left
    simp only [keyStep] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
    · split_ifs at hz
      · split at hz
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, rfl⟩
        · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
          exact ⟨rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact ⟨rfl, rfl⟩
  | get h =>
    left
    simp only [keyStep] at hz
    split at hz <;>
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
  | has h =>
    left
    simp only [keyStep] at hz
    split at hz <;>
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨rfl, rfl⟩
  | _ =>
    left
    simp only [keyStep, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, rfl⟩

omit [Fintype N] in
/-- The table of a key package grows in a step: a registered handle keeps its entry. -/
theorem keyStep_tab_mono (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep u f dom ideal evl p σ q).support) (h : GH N SH A) (y : Sec × Bool)
    (hy : σ.tab h = some y) : z.2.tab h = some y := by
  rcases keyStep_cases u f dom ideal evl p σ q z hz with
    ⟨ht, -⟩ | ⟨h0, hon, k, k', -, ht0, -, ht, -, -⟩
  · rw [ht]
    exact hy
  · have hne : h ≠ h0 := by
      rintro rfl
      rw [ht0] at hy
      exact absurd hy (by simp)
    rw [ht, Function.update_of_ne hne]
    exact hy

omit [Fintype N] in
/-- The answer of an evaluation that is a key:the key at the handle and the derivation function
at it, when the evaluations are not idealised. -/
theorem keyStep_eval_key (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (x : DIn L W Hs)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep (SQ := SQ) u f dom ideal false p σ (.eval h x)).support) (v : Sec)
    (hon : Bool) (hv : z.1 = .key v hon) : ∃ k0, σ.tab h = some (k0, hon) ∧ v = f k0 x := by
  simp only [keyStep] at hz
  split at hz
  · simp_all
  · rename_i y hy
    split_ifs at hz with h1 h2
    · simp at h2
    · rw [PMF.support_pure] at hz
      subst hz
      simp only [CA.key.injEq] at hv
      exact ⟨y.1, by rw [hy, ← hv.2], hv.1.symm⟩
    · rw [PMF.support_pure] at hz
      subst hz
      simp at hv

omit [Fintype N] in
/-- The answer of a `GET` that is a key is the key at the handle. -/
theorem keyStep_get_key (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep (SQ := SQ) u f dom ideal evl p σ (.get h)).support) (v : Sec)
    (hon : Bool) (hv : z.1 = .key v hon) : σ.tab h = some (v, hon) := by
  simp only [keyStep] at hz
  split at hz
  · rename_i y hy
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [CA.key.injEq] at hv
    rw [hy, ← hv.1, ← hv.2]
  · simp_all

omit [Fintype N] in
/-- **The invariant of the table and log of a key package through a step**: the table grows, its
handles stay distinct in the log, table and log agree, a new entry is a registration of the
query, and pattern `D` logs no two dishonest keys with one value. -/
theorem keyStep_pkg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep u f dom ideal evl p σ q).support)
    (hnd : (σ.log.map Prod.fst).Nodup)
    (hsy : ∀ h k hon, σ.tab h = some (k, hon) ↔ (h, k, hon) ∈ σ.log) :
    (∀ h e, σ.tab h = some e → z.2.tab h = some e) ∧ (z.2.log.map Prod.fst).Nodup ∧
      (∀ h k hon, z.2.tab h = some (k, hon) ↔ (h, k, hon) ∈ z.2.log) ∧
      (∀ h e, z.2.tab h = some e → σ.tab h = some e ∨
        ∃ hon k k', q = .set h hon k ∧ e = (k', hon) ∧ ((ideal && hon) = false → k' = k)) ∧
      (p = .D → dupD σ.log = false → dupD z.2.log = false) := by
  rcases keyStep_cases u f dom ideal evl p σ q z hz with ⟨ht, hl⟩ |
    ⟨h0, hon, k, k', rfl, ht0, hk, ht, hl, hD⟩
  · rw [ht, hl]
    exact ⟨fun _ _ e => e, hnd, hsy, fun _ _ e => Or.inl e, fun _ e => e⟩
  · have hn0 : h0 ∉ σ.log.map Prod.fst := by
      intro hm
      obtain ⟨⟨h1, k1, hon1⟩, hm1, rfl⟩ := List.mem_map.1 hm
      rw [← hsy] at hm1
      simp [ht0] at hm1
    rw [ht, hl]
    refine ⟨fun h e he => ?_, ?_, fun h k1 hon1 => ?_, fun h e he => ?_, fun hp hd => ?_⟩
    · have : h ≠ h0 := by rintro rfl; simp [ht0] at he
      rw [Function.update_of_ne this]
      exact he
    · grind
    · by_cases hh : h = h0
      · subst hh
        have : (h, k1, hon1) ∉ σ.log := fun hm => by
          rw [← hsy] at hm
          simp [ht0] at hm
        simp [this]
        grind
      · simp [hsy, hh]
    · by_cases hh : h = h0
      · subst hh
        simp only [Function.update_self, Option.some.injEq] at he
        exact Or.inr ⟨hon, k, k', rfl, he.symm, hk⟩
      · rw [Function.update_of_ne hh] at he
        exact Or.inl he
    · rw [dupD_append, hd, Bool.false_or]
      cases hon with
      | true => rfl
      | false =>
        have := hD hp rfl
        rw [Ne, logHonP_eq_some_false] at this
        grind

section Src

variable {SQ' SA' : Type}

/-- The states of a keyed game reachable from its initial state under the key `k`. -/
def SrcReach (G : KeyedGame SQ' SA') (k : G.Key) (σ : G.State) : Prop :=
  Relation.ReflTransGen (fun σ σ' => ∃ q, ∃ x ∈ (G.oracle k σ q).support, x.2 = σ') G.init σ

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The invariant of a representative map holds at every reachable state. -/
theorem SrcReach.inv {G : KeyedGame SQ' SA'} {k : G.Key} {H V : Type}
    {val : G.State → H → Option V} {sound : SQ' → SA' → G.State → Prop}
    (hR : TLS.KeySchedule.RepInv G.init (G.oracle k) val sound) :
    ∃ Inv : G.State → Prop, (∀ σ, SrcReach G k σ → Inv σ) ∧
      (∀ σ, Inv σ → ∀ r r' Z, val σ r = some Z → val σ r' = some Z → r = r') ∧
      ∀ σ q, Inv σ → ∀ x ∈ (G.oracle k σ q).support,
        Inv x.2 ∧ (∀ r Z, val σ r = some Z → val x.2 r = some Z) ∧ sound q x.1 x.2 := by
  obtain ⟨Inv, h0, hinj, hstep⟩ := hR
  refine ⟨Inv, fun σ hσ => ?_, hinj, hstep⟩
  induction hσ with
  | refl => exact h0
  | tail _ hst ih =>
    obtain ⟨q, x, hx, rfl⟩ := hst
    exact (hstep _ q ih x hx).1

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **A step of a source as a component**: the state of its game is unchanged, or one step of its
game, which at an extract of the source is the extract at the same handle and salt with the same
answer. -/
theorem srcComp_step (G : KeyedGame (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool))) (k : G.Key)
    (c : Unit × G.State) (q : CQ N L SH SQ W A Hs Sec)
    (y : CA N SH SA A Hs Sec × (Unit × G.State))
    (hy : y ∈ ((srcComp (N := N) (L := L) (W := W) (A := A) (Hs := Hs) G).oracle k c q).support) :
    (y.2.2 = c.2 ∧ ∀ sh salt, q ≠ .srcXtr sh salt) ∨
      ∃ gq, ∃ z ∈ (G.oracle k c.2 gq).support, y.2.2 = z.2 ∧
      ∀ sh salt, q = .srcXtr sh salt → gq = .inr (sh, salt) ∧
        ∀ rr, y.1 = .srcX (some rr) → z.1 = .inr (some rr) := by
  obtain ⟨⟨⟩, s⟩ := c
  cases q with
  | srcOwn sq =>
    simp only [srcComp, KeyedGame.over, OracleAdv.simOracle, OProt.impl, srcAdapt,
      OracleAdv.bind, OracleAdv.run_query] at hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨z, hz, hx⟩ := hx
    right
    refine ⟨.inl sq, z, hz, ?_, fun _ _ e => (by cases e)⟩
    rcases z with ⟨(a|a), t⟩ <;>
      simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hx <;> subst hx <;> rfl
  | srcXtr sh salt =>
    simp only [srcComp, KeyedGame.over, OracleAdv.simOracle, OProt.impl, srcAdapt,
      OracleAdv.bind, OracleAdv.run_query] at hy
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨z, hz, hx⟩ := hx
    right
    refine ⟨.inr (sh, salt), z, hz, ?_, fun _ _ e => ?_⟩
    · rcases z with ⟨(a|a), t⟩ <;>
        simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure,
          Set.mem_singleton_iff] at hx <;> subst hx <;> rfl
    · cases e
      refine ⟨rfl, fun rr hr => ?_⟩
      rcases z with ⟨(a|a), t⟩ <;>
        simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure,
          Set.mem_singleton_iff] at hx <;> subst hx
      · cases hr
      · simpa using hr
  | _ =>
    left
    simp only [srcComp, KeyedGame.over, OracleAdv.simOracle, OProt.impl, srcAdapt,
      OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure] at hy
    subst hy
    exact ⟨rfl, fun _ _ e => (by cases e)⟩

end Src

/-! ### The invariant of the runs of the collision node -/

/-- The hashed arguments in a state of the hub. -/
def hlOf (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g.srcR)) :
    List A :=
  (st .hash).2

/-- **The derivation of a key at a handle of the name `n`**, by the kind of `n`: the handle is
built from a parent handle whose key has the same honesty, and the value is the derivation
function of the keying name at the parent key and the input of the handle. An expanded handle
carries hashed arguments, and a dishonest key extracted by a source has the value of a
representative. -/
def CWit (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) (n : N) (h : GH N SH A) (v : Sec) (hon : Bool) : Prop :=
  match I.G.kind n with
  | .xtr s i .ikm => ∃ h₂ k0, h = .xtr n (.const s) h₂ ∧ h₂.name = i ∧
      (kpOf I g.srcR st i).tab h₂ = some (k0, hon) ∧ v = I.f i k0 .xtr
  | .xtr s i .salt => ∃ h₁ k0, h = .xtr n h₁ (.const i) ∧ h₁.name = s ∧
      (kpOf I g.srcR st s).tab h₁ = some (k0, hon) ∧ v = I.f s k0 .xtr
  | .xtr s i .src => ∃ h₁ r k0 hon₁, h = .xtr n h₁ (.src i r) ∧ h₁.name = s ∧
      (kpOf I g.srcR st s).tab h₁ = some (k0, hon₁) ∧
      (hon = false → hon₁ = false ∧ ∃ w, rv i (srcOf I g st i) r = some w ∧ v = I.f s k0 (.dh w))
  | .xpd p => ∃ hp a k0 l, h = .xpd n hp a ∧ hp.name = p ∧ I.G.lab n = some l ∧
      (kpOf I g.srcR st p).tab hp = some (k0, hon) ∧ v = I.f p k0 (.xpd l (I.th a)) ∧
      a ∈ hlOf I g st
  | .mac p => ∃ hp a k0, h = .xpd n hp a ∧ hp.name = p ∧
      (kpOf I g.srcR st p).tab hp = some (k0, hon) ∧ v = I.f p k0 (.mac (I.th a)) ∧
      a ∈ hlOf I g st
  | _ => False

/-- The state of the source `i` in a state of the hub is reachable under its drawn key, and is
the initial state before a key is drawn. -/
def SrcOK (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g.srcR))
    (i : N) : Prop :=
  ((st (.src i)).1 = none → srcOf I g st i = ((I.src i).game false).init) ∧
    ∀ k : ((I.src i).game false).Key, (st (.src i)).1 = some k →
      SrcReach ((I.src i).game false) k (srcOf I g st i)

/-- **The invariant of the runs of the collision node.** -/
structure CInv (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) : Prop where
  /-- The logged handles are distinct. -/
  nodup : ∀ m, ((kpOf I g.srcR st m).log.map Prod.fst).Nodup
  /-- The table and the log hold the same entries. -/
  sync : ∀ m h k hon,
    (kpOf I g.srcR st m).tab h = some (k, hon) ↔ (h, k, hon) ∈ (kpOf I g.srcR st m).log
  /-- A handle in the table of `m` is a handle of `m`. -/
  name : ∀ m h e, (kpOf I g.srcR st m).tab h = some e → h.name = m
  /-- A constant or a source has keys only at its constant handle. -/
  cst : ∀ m, (I.G.kind m = .const ∨ I.G.kind m = .source) →
    ∀ h e, (kpOf I g.srcR st m).tab h = some e → h = .const m
  /-- A name of pattern `D` logs no two dishonest keys with one value. -/
  dD : ∀ m, g.P m = .D → dupD (kpOf I g.srcR st m).log = false
  /-- Every key of a name of `T` carries its derivation. -/
  wit : ∀ n, T n = true → ∀ h k hon, (kpOf I g.srcR st n).tab h = some (k, hon) →
    CWit I g rv st n h k hon
  /-- Hashed arguments with one digest are equal. -/
  hash : ∀ a ∈ hlOf I g st, ∀ a' ∈ hlOf I g st, I.th a = I.th a' → a = a'
  /-- Every source is in a reachable state. -/
  src : ∀ i, SrcOK I g st i

/-- **The growth of a state of the hub**: the tables and the hashed arguments grow, and the
values of the representatives of the sources of the names of `T` are kept. -/
structure CExt (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st st' : isumState (comp I g.srcR)) : Prop where
  /-- The tables grow. -/
  tab : ∀ m h e, (kpOf I g.srcR st m).tab h = some e → (kpOf I g.srcR st' m).tab h = some e
  /-- The hashed arguments grow. -/
  hash : ∀ a ∈ hlOf I g st, a ∈ hlOf I g st'
  /-- The values of the representatives are kept. -/
  rv : ∀ n s i, T n = true → I.G.kind n = .xtr s i .src → ∀ r w,
    rv i (srcOf I g st i) r = some w → rv i (srcOf I g st' i) r = some w

/-- A state is a growth of itself. -/
theorem CExt.refl (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) : CExt I g T rv st st :=
  ⟨fun _ _ _ e => e, fun _ e => e, fun _ _ _ _ _ _ _ e => e⟩

/-- Growth is transitive. -/
theorem CExt.trans {I : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} {T : N → Bool}
    {rv : (i : N) → ((I.src i).game false).State → SH → Option W}
    {st st' st'' : isumState (comp I g.srcR)} (h₁ : CExt I g T rv st st')
    (h₂ : CExt I g T rv st' st'') : CExt I g T rv st st'' :=
  ⟨fun m h e x => h₂.tab m h e (h₁.tab m h e x), fun a x => h₂.hash a (h₁.hash a x),
    fun n s i hn hk r w x => h₂.rv n s i hn hk r w (h₁.rv n s i hn hk r w x)⟩

/-- The derivation of a key is kept by the growth of the state. -/
theorem CWit.mono {I : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N} {T : N → Bool}
    {rv : (i : N) → ((I.src i).game false).State → SH → Option W}
    {st st' : isumState (comp I g.srcR)} (hx : CExt I g T rv st st') {n : N} (hn : T n = true)
    {h : GH N SH A} {v : Sec} {hon : Bool} (hw : CWit I g rv st n h v hon) :
    CWit I g rv st' n h v hon := by
  unfold CWit at hw ⊢
  split at hw
  · rename_i s i hk
    obtain ⟨h₂, k0, e1, e2, e3, e4⟩ := hw
    exact ⟨h₂, k0, e1, e2, hx.tab _ _ _ e3, e4⟩
  · rename_i s i hk
    obtain ⟨h₁, k0, e1, e2, e3, e4⟩ := hw
    exact ⟨h₁, k0, e1, e2, hx.tab _ _ _ e3, e4⟩
  · rename_i s i hk
    obtain ⟨h₁, r, k0, hon₁, e1, e2, e3, e4⟩ := hw
    refine ⟨h₁, r, k0, hon₁, e1, e2, hx.tab _ _ _ e3, fun hh => ?_⟩
    obtain ⟨e5, w, e6, e7⟩ := e4 hh
    exact ⟨e5, w, hx.rv n s i hn hk r w e6, e7⟩
  · obtain ⟨hp, a, k0, l, e1, e2, e3, e4, e5, e6⟩ := hw
    exact ⟨hp, a, k0, l, e1, e2, e3, hx.tab _ _ _ e4, e5, hx.hash a e6⟩
  · obtain ⟨hp, a, k0, e1, e2, e3, e4, e5⟩ := hw
    exact ⟨hp, a, k0, e1, e2, hx.tab _ _ _ e3, e4, hx.hash a e5⟩
  · exact hw.elim

/-- The hypotheses of the collision node on the configuration and the names `T`. -/
structure CHyp (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) : Prop where
  /-- A name of `T` is derived, has pattern `Z` and is not idealised. -/
  hT : ∀ n, T n = true → I.G.derived n = true ∧ g.P n = .Z ∧ g.I n = false
  /-- No name of `T` has a constant handle. -/
  hz : ∀ n, T n = true → I.G.zeroH n = false
  /-- The hash is collision-free. -/
  hc : g.c = true
  /-- No evaluation is idealised. -/
  hE : ∀ n, g.E n = false
  /-- The sources of the names of `T` have the representatives `rv`. -/
  hsrc : ∀ n s i, T n = true → I.G.kind n = .xtr s i .src →
    ∃ rp : SrcReps (I.src i) fun k w => I.f s k (.dh w), rp.rval = rv i

/-- The key package of `m` after an update of its component. -/
theorem kpOf_update_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g.srcR)) (m : N) (c : Option (comp I g.srcR (.key m)).Key ×
      (comp I g.srcR (.key m)).State) :
    kpOf I g.srcR (Function.update st (.key m) c) m = c.2 := by
  simp only [kpOf, Function.update_self]
  rfl

/-- The key package of `m` after an update of another component. -/
theorem kpOf_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g.srcR)) (j : Ix N) (m : N) (hj : j ≠ .key m)
    (c : Option (comp I g.srcR j).Key × (comp I g.srcR j).State) :
    kpOf I g.srcR (Function.update st j c) m = kpOf I g.srcR st m := by
  simp only [kpOf, Function.update_of_ne (Ne.symm hj)]
  rfl

/-- The hashed arguments after an update of another component. -/
theorem hlOf_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g.srcR)) (j : Ix N) (hj : j ≠ .hash)
    (c : Option (comp I g.srcR j).Key × (comp I g.srcR j).State) :
    hlOf I g (Function.update st j c) = hlOf I g st := by
  simp only [hlOf, Function.update_of_ne (Ne.symm hj)]
  rfl

/-- The state of the source `i` after an update of another component. -/
theorem srcOf_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g.srcR)) (j : Ix N) (i : N) (hj : j ≠ .src i)
    (c : Option (comp I g.srcR j).Key × (comp I g.srcR j).State) :
    srcOf I g (Function.update st j c) i = srcOf I g st i := by
  simp only [srcOf, Function.update_of_ne (Ne.symm hj)]
  rfl

/-- `SrcOK` at `i` is unchanged by an update of another component. -/
theorem srcOK_update_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g.srcR)) (j : Ix N) (i : N) (hj : j ≠ .src i)
    (c : Option (comp I g.srcR j).Key × (comp I g.srcR j).State) :
    SrcOK I g (Function.update st j c) i ↔ SrcOK I g st i := by
  simp only [SrcOK, srcOf, Function.update_of_ne (Ne.symm hj)]

/-- **A step of the key package of `m`** keeps the invariant and grows the state, when a `SET`
is at a handle of `m`, not at a constant or a source, and with the derivation of its key at a
name of `T`. An evaluation answered by a key is the derivation function at a key of the table,
and a `GET` answered by a key reads the table. -/
theorem cinv_key_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (m : N)
    (q : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec ×
      (Option (comp I g.srcR (.key m)).Key × (comp I g.srcR (.key m)).State))
    (hr : r ∈ (lazyStep (comp I g.srcR (.key m)) (st (.key m)) q).support)
    (hq : ∀ h hon v, q = .set h hon v → h.name = m ∧ I.G.kind m ≠ .const ∧
      I.G.kind m ≠ .source ∧ (T m = true → CWit I g rv st m h v hon)) :
    CInv I g T rv (Function.update st (.key m) r.2) ∧
      CExt I g T rv st (Function.update st (.key m) r.2) ∧
      (∀ h x v hon, q = .eval h x → r.1 = .key v hon → ∃ k0,
        (kpOf I g.srcR (Function.update st (.key m) r.2) m).tab h = some (k0, hon) ∧
          v = I.f m k0 x) ∧
      (∀ h v hon, q = .get h → r.1 = .key v hon →
        (kpOf I g.srcR (Function.update st (.key m) r.2) m).tab h = some (v, hon)) := by
  simp only [lazyStep, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image] at hr
  obtain ⟨kk, -, y, hy, rfl⟩ := hr
  dsimp only
  have hy' : y ∈ (keyStep (SQ := SQ) (SA := SA) I.u (I.f m) (I.G.dom m) (g.I m) (g.E m) (g.P m)
      (kpOf I g.srcR st m) q).support := hy
  obtain ⟨hgrow, hnd, hsy, hnew, hdD⟩ :=
    keyStep_pkg _ _ _ _ _ _ _ q y hy' (hI.nodup m) (hI.sync m)
  have hself : kpOf I g.srcR (Function.update st (.key m) (some kk, y.2)) m = y.2 :=
    kpOf_update_self I g st m _
  have hne : ∀ m', m' ≠ m →
      kpOf I g.srcR (Function.update st (.key m) (some kk, y.2)) m' = kpOf I g.srcR st m' :=
    fun m' hm => kpOf_update_ne I g st (.key m) m' (fun e => hm (Ix.key.inj e).symm) _
  have hX : CExt I g T rv st (Function.update st (.key m) (some kk, y.2)) := by
    refine ⟨fun m' h e he => ?_, fun a ha => ?_, fun n s i _ _ r w hw => ?_⟩
    · by_cases hm : m' = m
      · subst hm
        rw [hself]
        exact hgrow h e he
      · rw [hne m' hm]
        exact he
    · rwa [hlOf_update_ne I g st (.key m) (by simp)]
    · rwa [srcOf_update_ne I g st (.key m) i (by simp)]
  refine ⟨⟨fun m' => ?_, fun m' h k hon => ?_, fun m' h e he => ?_, fun m' hk h e he => ?_,
    fun m' hP => ?_, fun n hn h k hon he => ?_, ?_, fun i => ?_⟩, hX, ?_, ?_⟩
  · by_cases hm : m' = m
    · subst hm; rw [hself]; exact hnd
    · rw [hne m' hm]; exact hI.nodup m'
  · by_cases hm : m' = m
    · subst hm; rw [hself]; exact hsy h k hon
    · rw [hne m' hm]; exact hI.sync m' h k hon
  · by_cases hm : m' = m
    · subst hm
      rw [hself] at he
      rcases hnew h e he with he' | ⟨hon, k, k', rfl, -, -⟩
      · exact hI.name _ h e he'
      · exact (hq h hon k rfl).1
    · rw [hne m' hm] at he
      exact hI.name m' h e he
  · by_cases hm : m' = m
    · subst hm
      rw [hself] at he
      rcases hnew h e he with he' | ⟨hon, k, k', rfl, -, -⟩
      · exact hI.cst _ hk h e he'
      · obtain ⟨-, h1, h2, -⟩ := hq h hon k rfl
        rcases hk with hk | hk
        · exact absurd hk h1
        · exact absurd hk h2
    · rw [hne m' hm] at he
      exact hI.cst m' hk h e he
  · by_cases hm : m' = m
    · subst hm; rw [hself]; exact hdD hP (hI.dD _ hP)
    · rw [hne m' hm]; exact hI.dD m' hP
  · refine CWit.mono hX hn ?_
    by_cases hm : n = m
    · subst hm
      rw [hself] at he
      rcases hnew h _ he with he' | ⟨hon', k1, k', rfl, he', hk⟩
      · exact hI.wit _ hn h k hon he'
      · simp only [Prod.mk.injEq] at he'
        obtain ⟨rfl, rfl⟩ := he'
        have hI0 : g.I n = false := (hH.hT n hn).2.2
        rw [hI0, Bool.false_and] at hk
        rw [hk rfl]
        exact (hq h hon k1 rfl).2.2.2 hn
    · rw [hne n hm] at he
      exact hI.wit n hn h k hon he
  · rw [hlOf_update_ne I g st (.key m) (by simp)]
    exact hI.hash
  · rw [srcOK_update_ne I g st (.key m) i (by simp)]
    exact hI.src i
  · rintro h x v hon rfl hv
    rw [hH.hE m] at hy'
    obtain ⟨k0, hk0, hv'⟩ := keyStep_eval_key _ _ _ _ _ _ h x y hy' v hon hv
    exact ⟨k0, hX.tab m h _ hk0, hv'⟩
  · rintro h v hon rfl hv
    exact hX.tab m h _ (keyStep_get_key _ _ _ _ _ _ _ h y hy' v hon hv)

/-- **A step of the hash** keeps the invariant and grows the state; a digest answered to a hash
query is the hash of its argument, which is then a hashed argument. -/
theorem cinv_hash_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (q : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec ×
      (Option (comp I g.srcR .hash).Key × (comp I g.srcR .hash).State))
    (hr : r ∈ (lazyStep (comp I g.srcR .hash) (st .hash) q).support) :
    CInv I g T rv (Function.update st .hash r.2) ∧
      CExt I g T rv st (Function.update st .hash r.2) ∧
      (∀ a d, q = .hash a → r.1 = .dig d →
        d = I.th a ∧ a ∈ hlOf I g (Function.update st .hash r.2)) := by
  simp only [lazyStep, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image] at hr
  obtain ⟨kk, -, y, hy, rfl⟩ := hr
  dsimp only
  have hy' : y ∈ ((hashPkg (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W)
      (Sec := Sec) I.th g.c).oracle () (st .hash).2 q).support := hy
  have hself : hlOf I g (Function.update st .hash (some kk, y.2)) = y.2 := by
    simp only [hlOf, Function.update_self]
    rfl
  have hne : ∀ m, kpOf I g.srcR (Function.update st .hash (some kk, y.2)) m =
      kpOf I g.srcR st m := fun m => kpOf_update_ne I g st .hash m (by simp) _
  have hsrc : ∀ i, srcOf I g (Function.update st .hash (some kk, y.2)) i = srcOf I g st i :=
    fun i => srcOf_update_ne I g st .hash i (by simp) _
  have hl := hashPkg_support I.th g.c (st .hash).2 q y hy'
  have hX : CExt I g T rv st (Function.update st .hash (some kk, y.2)) := by
    refine ⟨fun m h e he => ?_, fun a ha => ?_, fun n s i _ _ r w hw => ?_⟩
    · rw [hne m]; exact he
    · rw [hself]
      rcases hl with e | ⟨b, -, -, e⟩ <;> rw [e]
      · exact ha
      · exact List.mem_cons_of_mem _ ha
    · rw [hsrc i]; exact hw
  refine ⟨⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_,
    fun n hn h k hon he => ?_, ?_, fun i => ?_⟩, hX, ?_⟩
  · rw [hne m]; exact hI.nodup m
  · rw [hne m]; exact hI.sync m
  · rw [hne m]; exact hI.name m
  · rw [hne m]; exact hI.cst m
  · rw [hne m]; exact hI.dD m
  · rw [hne n] at he
    exact CWit.mono hX hn (hI.wit n hn h k hon he)
  · rw [hself]
    have h0 := hI.hash
    unfold hlOf at h0
    rcases hl with e | ⟨b, -, hb, e⟩ <;> rw [e]
    · exact h0
    · rw [hH.hc, Bool.true_and] at hb
      intro a ha a' ha' hth
      grind
  · rw [srcOK_update_ne I g st .hash i (by simp)]
    exact hI.src i
  · rintro a d rfl hd
    rw [hself]
    simp only [hashPkg] at hy'
    split_ifs at hy'
    · rw [PMF.support_pure] at hy'
      subst hy'
      simp at hd
    · rw [PMF.support_pure] at hy'
      subst hy'
      simp only [CA.dig.injEq] at hd
      exact ⟨hd.symm, List.mem_cons.2 (Or.inl rfl)⟩

/-- **A step of the source `i`** keeps the invariant and grows the state; a dishonest extract
of the source at a salt is the derivation function of the salt name of a name of `T` extracted
by the source at the salt and the value of the representative. -/
theorem cinv_src_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (i : N)
    (q : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec ×
      (Option (comp I g.srcR (.src i)).Key × (comp I g.srcR (.src i)).State))
    (hr : r ∈ (lazyStep (comp I g.srcR (.src i)) (st (.src i)) q).support) :
    CInv I g T rv (Function.update st (.src i) r.2) ∧
      CExt I g T rv st (Function.update st (.src i) r.2) ∧
      (∀ sh salt rr v, q = .srcXtr sh salt → r.1 = .srcX (some (rr, v, false)) →
        ∀ n s, T n = true → I.G.kind n = .xtr s i .src → ∃ w,
          rv i (srcOf I g (Function.update st (.src i) r.2) i) rr = some w ∧
            v = I.f s salt (.dh w)) := by
  simp only [lazyStep, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
    Set.mem_image] at hr
  obtain ⟨k, hk, y, hy, rfl⟩ := hr
  dsimp only
  have hreach : SrcReach ((I.src i).game false) k (srcOf I g st i) := by
    cases hc : (st (.src i)).1 with
    | none =>
      rw [(hI.src i).1 hc]
      exact Relation.ReflTransGen.refl
    | some k0 =>
      rw [hc] at hk
      simp only [Option.elim, PMF.support_pure, Set.mem_singleton_iff] at hk
      subst hk
      exact (hI.src i).2 _ hc
  have hy' : y ∈ ((srcComp (N := N) (L := L) (W := W) (A := A) (Hs := Hs)
      ((I.src i).game false)).oracle k (st (.src i)).2 q).support := hy
  have hstep := srcComp_step _ k _ q y hy'
  have hself : srcOf I g (Function.update st (.src i) (some k, y.2)) i = y.2.2 := by
    simp only [srcOf, Function.update_self]
    rfl
  have hne : ∀ m, kpOf I g.srcR (Function.update st (.src i) (some k, y.2)) m =
      kpOf I g.srcR st m := fun m => kpOf_update_ne I g st (.src i) m (by simp) _
  have hhl : hlOf I g (Function.update st (.src i) (some k, y.2)) = hlOf I g st :=
    hlOf_update_ne I g st (.src i) (by simp) _
  have hX : CExt I g T rv st (Function.update st (.src i) (some k, y.2)) := by
    refine ⟨fun m h e he => ?_, fun a ha => ?_, fun n s i' hn hkd r w hw => ?_⟩
    · rw [hne m]; exact he
    · rw [hhl]; exact ha
    · by_cases hi : i' = i
      · subst hi
        obtain ⟨rp, hrp⟩ := hH.hsrc n s i' hn hkd
        obtain ⟨Inv, hRI, -, hst⟩ := SrcReach.inv (rp.rinv k)
        rw [← hrp] at hw ⊢
        rw [hself]
        rcases hstep with ⟨e, -⟩ | ⟨gq, z, hz, e, -⟩
        · rw [e]; exact hw
        · rw [e]; exact (hst _ gq (hRI _ hreach) z hz).2.1 r w hw
      · rw [srcOf_update_ne I g st (.src i) i' (fun e => hi (Ix.src.inj e).symm)]
        exact hw
  refine ⟨⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_,
    fun n hn h k hon he => ?_, ?_, fun i' => ?_⟩, hX, ?_⟩
  · rw [hne m]; exact hI.nodup m
  · rw [hne m]; exact hI.sync m
  · rw [hne m]; exact hI.name m
  · rw [hne m]; exact hI.cst m
  · rw [hne m]; exact hI.dD m
  · rw [hne n] at he
    exact CWit.mono hX hn (hI.wit n hn h k hon he)
  · rw [hhl]; exact hI.hash
  · by_cases hi : i' = i
    · subst hi
      refine ⟨fun e => by simp at e, fun k' e => ?_⟩
      simp only [Function.update_self] at e
      cases e
      rw [hself]
      rcases hstep with ⟨e, -⟩ | ⟨gq, z, hz, e, -⟩
      · rw [e]; exact hreach
      · exact Relation.ReflTransGen.tail hreach ⟨gq, z, hz, e.symm⟩
    · rw [srcOK_update_ne I g st (.src i) i' (fun e => hi (Ix.src.inj e).symm)]
      exact hI.src i'
  · rintro sh salt rr v rfl hv n s hn hkd
    obtain ⟨rp, hrp⟩ := hH.hsrc n s i hn hkd
    obtain ⟨Inv, hRI, -, hst⟩ := SrcReach.inv (rp.rinv k)
    rcases hstep with ⟨-, hne'⟩ | ⟨gq, z, hz, e, hz2⟩
    · exact absurd rfl (hne' sh salt)
    · obtain ⟨rfl, hz1⟩ := hz2 sh salt rfl
      have hsd := (hst _ _ (hRI _ hreach) z hz).2.2 sh salt rr v rfl (hz1 _ hv)
      obtain ⟨Z, hZ, hvZ⟩ := hsd
      refine ⟨Z, ?_, hvZ⟩
      rw [hself, e, ← hrp]
      exact hZ

/-- A query of the hub whose `SET` is at a handle of its name, not at a constant or a source,
and carries the derivation of its key at a name of `T`. -/
def SafeSet (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) (d : HQ N L SH SQ W A Hs Sec) : Prop :=
  ∀ n h hon v, d = ⟨.key n, .set h hon v⟩ → h.name = n ∧ I.G.kind n ≠ .const ∧
    I.G.kind n ≠ .source ∧ (T n = true → CWit I g rv st n h v hon)

/-- The facts that an answer of the modular game gives about the state after it. -/
def AnsFacts (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (d : HQ N L SH SQ W A Hs Sec) (a : HA N SH SA A Hs Sec)
    (st : isumState (comp I g.srcR)) : Prop :=
  (∀ m h x v hon, d = ⟨.key m, .eval h x⟩ → a.2 = .key v hon →
    ∃ k0, (kpOf I g.srcR st m).tab h = some (k0, hon) ∧ v = I.f m k0 x) ∧
  (∀ m h v hon, d = ⟨.key m, .get h⟩ → a.2 = .key v hon →
    (kpOf I g.srcR st m).tab h = some (v, hon)) ∧
  (∀ b dd, d = ⟨.hash, .hash b⟩ → a.2 = .dig dd → dd = I.th b ∧ b ∈ hlOf I g st) ∧
  (∀ i sh salt rr v, d = ⟨.src i, .srcXtr sh salt⟩ → a.2 = .srcX (some (rr, v, false)) →
    ∀ n s, T n = true → I.G.kind n = .xtr s i .src →
      ∃ w, rv i (srcOf I g st i) rr = some w ∧ v = I.f s salt (.dh w))

/-- **A step of the modular game of no name** keeps the invariant at a safe query, grows the
state, and its answer gives `AnsFacts`. -/
theorem cinv_modG_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (k : (modG I g.srcR noN).Key) (s : (modG I g.srcR noN).State) (hI : CInv I g T rv s.2.2)
    (d : HQ N L SH SQ W A Hs Sec) (hd : SafeSet I g T rv s.2.2 d)
    (x : HA N SH SA A Hs Sec × (modG I g.srcR noN).State)
    (hx : x ∈ ((modG I g.srcR noN).oracle k s d).support) :
    CInv I g T rv x.2.2.2 ∧ CExt I g T rv s.2.2 x.2.2.2 ∧ AnsFacts I g T rv d x.1 x.2.2.2 := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e := modK_oracle_some I (comp I g.srcR) k b st d
    unfold modG hub at hx
    rw [e] at hx
    have hx' := (PMF.mem_support_pure_iff _ _).1 hx
    subst hx'
    refine ⟨hI, CExt.refl I g T rv st, ?_, ?_, ?_, ?_⟩ <;>
      · intros
        cases b <;> simp_all [deadA]
  | none =>
    obtain ⟨j, q⟩ := d
    have e := modK_oracle_none I (comp I g.srcR) k st j q
    unfold modG hub at hx
    rw [e] at hx
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    dsimp only
    cases j with
    | key m =>
      obtain ⟨h1, h2, h3, h4⟩ := cinv_key_step I g T rv hH st hI m q r hr
        (fun h hon v e => hd m h hon v (by rw [e]))
      refine ⟨h1, h2, ?_⟩
      unfold AnsFacts
      refine ⟨fun m' h x v hon e hv => ?_, fun m' h v hon e hv => ?_,
        fun _ _ e => (by cases e), fun _ _ _ _ _ e => (by cases e)⟩
      · cases e
        exact h3 h x v hon rfl hv
      · cases e
        exact h4 h v hon rfl hv
    | hash =>
      obtain ⟨h1, h2, h3⟩ := cinv_hash_step I g T rv hH st hI q r hr
      refine ⟨h1, h2, ?_⟩
      unfold AnsFacts
      refine ⟨fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e),
        fun b dd e hv => ?_, fun _ _ _ _ _ e => (by cases e)⟩
      cases e
      exact h3 b dd rfl hv
    | src i =>
      obtain ⟨h1, h2, h3⟩ := cinv_src_step I g T rv hH st hI i q r hr
      refine ⟨h1, h2, ?_⟩
      unfold AnsFacts
      refine ⟨fun _ _ _ _ _ e => (by cases e), fun _ _ _ _ e => (by cases e),
        fun _ _ e => (by cases e), fun i' sh salt rr v e hv => ?_⟩
      cases e
      exact h3 sh salt rr v rfl hv

/-- A program of the layer keeps the invariant and grows the state in its runs against the
modular game of no name. -/
def CGood (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (k : (modG I g.srcR noN).Key) (s : (modG I g.srcR noN).State)
    (P : Pg N L SH SQ SA W A Hs Sec) : Prop :=
  CInv I g T rv s.2.2 → ∀ x ∈ (OracleAdv.run ((modG I g.srcR noN).oracle k) P s).support,
    CInv I g T rv x.2.2.2 ∧ CExt I g T rv s.2.2 x.2.2.2

section CGood

variable (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
  (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
  (k : (modG I g.srcR noN).Key)

/-- A program without queries keeps the invariant. -/
theorem good_ret (s : (modG I g.srcR noN).State) (a : Unit × HA N SH SA A Hs Sec) :
    CGood I g T rv k s (.ret a) := by
  intro hI x hx
  simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨hI, CExt.refl I g T rv _⟩

/-- A safe query followed by continuations that keep the invariant keeps it. -/
theorem good_query (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State)
    (d : HQ N L SH SQ W A Hs Sec) (kont : HA N SH SA A Hs Sec → Pg N L SH SQ SA W A Hs Sec)
    (hd : SafeSet I g T rv s.2.2 d)
    (hk : ∀ y ∈ ((modG I g.srcR noN).oracle k s d).support, CExt I g T rv s.2.2 y.2.2.2 →
      AnsFacts I g T rv d y.1 y.2.2.2 → CGood I g T rv k y.2 (kont y.1)) :
    CGood I g T rv k s (.query d kont) := by
  intro hI x hx
  simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨h1, h2, h3⟩ := cinv_modG_step I g T rv hH k s hI d hd y hy
  obtain ⟨h4, h5⟩ := hk y hy h2 h3 h1 x hx
  exact ⟨h4, h2.trans h5⟩

/-- A `SET` at a handle of a name that is no constant or source, with the derivation of its
key at a name of `T`, keeps the invariant. -/
theorem good_setK (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (h : GH N SH A)
    (hon : Bool) (v : Sec) (hk : I.G.kind h.name ≠ .const ∧ I.G.kind h.name ≠ .source)
    (hw : T h.name = true → CWit I g rv s.2.2 h.name h v hon) :
    CGood I g T rv k s (setK h hon v) := by
  refine good_query I g T rv k hH s _ _ ?_ fun _ _ _ _ => good_ret I g T rv k _ _
  intro n h' hon' v' e
  cases e
  exact ⟨rfl, hk.1, hk.2, hw⟩

/-- A forwarded safe query keeps the invariant. -/
theorem good_fwd (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State)
    (q : HQ N L SH SQ W A Hs Sec) (hq : SafeSet I g T rv s.2.2 q) :
    CGood I g T rv k s (fwd q) :=
  good_query I g T rv k hH s _ _ hq fun _ _ _ _ => good_ret I g T rv k _ _

/-- An evaluation keeps the invariant when its continuation does at a key of the table and the
derivation function at it. -/
theorem good_evalK (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (h : GH N SH A)
    (x : DIn L W Hs) (kont : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ (y : (modG I g.srcR noN).State) v hon k0, CExt I g T rv s.2.2 y.2.2 →
      (kpOf I g.srcR y.2.2 h.name).tab h = some (k0, hon) → v = I.f h.name k0 x →
        CGood I g T rv k y (kont v hon)) :
    CGood I g T rv k s (evalK h x kont) := by
  refine good_query I g T rv k hH s _ _ (fun _ _ _ _ e => (by cases e)) fun y _ hX hF => ?_
  split
  · rename_i v hon hv
    obtain ⟨k0, h1, h2⟩ := hF.1 _ h x v hon rfl hv
    exact hk y.2 v hon k0 hX h1 h2
  · exact good_ret I g T rv k _ _

/-- A `GET` keeps the invariant when its continuation does at a key of the table. -/
theorem good_getK (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (h : GH N SH A)
    (kont : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ (y : (modG I g.srcR noN).State) v hon, CExt I g T rv s.2.2 y.2.2 →
      (kpOf I g.srcR y.2.2 h.name).tab h = some (v, hon) → CGood I g T rv k y (kont v hon)) :
    CGood I g T rv k s (getK h kont) := by
  refine good_query I g T rv k hH s _ _ (fun _ _ _ _ e => (by cases e)) fun y _ hX hF => ?_
  split
  · rename_i v hon hv
    exact hk y.2 v hon hX (hF.2.1 _ h v hon rfl hv)
  · exact good_ret I g T rv k _ _

/-- A presence test keeps the invariant when its continuation does. -/
theorem good_hasK (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (h : GH N SH A)
    (kont : Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ (y : (modG I g.srcR noN).State), CExt I g T rv s.2.2 y.2.2 →
      CGood I g T rv k y kont) :
    CGood I g T rv k s (hasK h kont) := by
  refine good_query I g T rv k hH s _ _ (fun _ _ _ _ e => (by cases e)) fun y _ hX _ => ?_
  split
  · exact hk y.2 hX
  · exact good_ret I g T rv k _ _

/-- A hash keeps the invariant when its continuation does at the digest of a hashed
argument. -/
theorem good_digK (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (a : A)
    (kont : Hs → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ (y : (modG I g.srcR noN).State), CExt I g T rv s.2.2 y.2.2 →
      a ∈ hlOf I g y.2.2 → CGood I g T rv k y (kont (I.th a))) :
    CGood I g T rv k s (digK a kont) := by
  refine good_query I g T rv k hH s _ _ (fun _ _ _ _ e => (by cases e)) fun y _ hX hF => ?_
  split
  · rename_i dd hv
    obtain ⟨rfl, h2⟩ := hF.2.2.1 a dd rfl hv
    exact hk y.2 hX h2
  · exact good_ret I g T rv k _ _

/-- **The extract step of a name keeps the invariant**: its key is the derivation function at
the key of the keying parent, or the extract of the source at the salt. -/
theorem good_doXtr (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (n : N)
    (h₁ h₂ : GH N SH A) : CGood I g T rv k s (doXtr I n h₁ h₂) := by
  unfold doXtr
  split
  · rename_i s' i hkind
    split_ifs with hc
    · refine good_evalK I g T rv k hH s h₂ .xtr _ fun y v hon k0 hX htab hv => ?_
      refine good_setK I g T rv k hH y _ hon v ⟨by simp [GH.name, hkind],
        by simp [GH.name, hkind]⟩ fun hn => ?_
      change CWit I g rv y.2.2 n _ v hon
      simp only [CWit, hkind]
      obtain ⟨rfl, hname⟩ := hc
      exact ⟨h₂, k0, rfl, hname, by rw [← hname]; exact htab, by rw [hv, hname]⟩
    · exact good_ret I g T rv k _ _
  · rename_i s' i hkind
    split_ifs with hc
    · refine good_evalK I g T rv k hH s h₁ .xtr _ fun y v hon k0 hX htab hv => ?_
      refine good_setK I g T rv k hH y _ hon v ⟨by simp [GH.name, hkind],
        by simp [GH.name, hkind]⟩ fun hn => ?_
      change CWit I g rv y.2.2 n _ v hon
      simp only [CWit, hkind]
      obtain ⟨hname, rfl⟩ := hc
      exact ⟨h₁, k0, rfl, hname, by rw [← hname]; exact htab, by rw [hv, hname]⟩
    · exact good_ret I g T rv k _ _
  · rename_i s' i hkind
    split
    · rename_i m sh
      split_ifs with hc
      · obtain ⟨hname, hmi⟩ := hc
        subst hmi
        refine good_getK I g T rv k hH s h₁ _ fun y salt hon₁ hX1 htab => ?_
        refine good_query I g T rv k hH y _ _ (fun _ _ _ _ e => (by cases e))
          fun y2 _ hX2 hF => ?_
        split
        · rename_i v hv
          obtain ⟨rr, val, honr⟩ := v
          refine good_setK I g T rv k hH y2.2 _ _ _ ⟨by simp [GH.name, hkind],
            by simp [GH.name, hkind]⟩ fun hn => ?_
          change CWit I g rv y2.2.2.2 n _ val (hon₁ || honr)
          simp only [CWit, hkind]
          refine ⟨h₁, rr, salt, hon₁, rfl, hname, by rw [← hname]; exact hX2.tab _ _ _ htab,
            fun hh => ?_⟩
          simp only [Bool.or_eq_false_iff] at hh
          obtain ⟨rfl, rfl⟩ := hh
          exact ⟨rfl, hF.2.2.2 _ sh salt rr val rfl hv n s' hn hkind⟩
        · exact good_ret I g T rv k _ _
      · exact good_ret I g T rv k _ _
    · exact good_ret I g T rv k _ _
  · exact good_ret I g T rv k _ _

/-- **The expand step of a name keeps the invariant**: its key is the derivation function at
the key of the parent and the digest of hashed arguments. -/
theorem good_doXpd (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State) (n : N)
    (h : GH N SH A) (a : A) : CGood I g T rv k s (doXpd I n h a) := by
  unfold doXpd
  split
  · rename_i p hkind
    split_ifs with hc
    · refine good_hasK I g T rv k hH s h _ fun y1 _ => ?_
      refine good_digK I g T rv k hH y1 a _ fun y2 _ ha => ?_
      split
      · rename_i l hl
        refine good_evalK I g T rv k hH y2 h _ _ fun y3 v hon k0 hX3 htab hv => ?_
        refine good_setK I g T rv k hH y3 _ hon v ⟨by simp [GH.name, hkind],
          by simp [GH.name, hkind]⟩ fun hn => ?_
        change CWit I g rv y3.2.2 n _ v hon
        simp only [CWit, hkind]
        exact ⟨h, a, k0, l, rfl, hc.1, hl, by rw [← hc.1]; exact htab, by rw [hv, hc.1],
          hX3.hash a ha⟩
      · exact good_ret I g T rv k _ _
    · exact good_ret I g T rv k _ _
  · rename_i p hkind
    split_ifs with hc
    · refine good_hasK I g T rv k hH s h _ fun y1 _ => ?_
      refine good_digK I g T rv k hH y1 a _ fun y2 _ ha => ?_
      refine good_evalK I g T rv k hH y2 h _ _ fun y3 v hon k0 hX3 htab hv => ?_
      refine good_setK I g T rv k hH y3 _ hon v ⟨by simp [GH.name, hkind],
        by simp [GH.name, hkind]⟩ fun hn => ?_
      change CWit I g rv y3.2.2 n _ v hon
      simp only [CWit, hkind]
      exact ⟨h, a, k0, rfl, hc.1, by rw [← hc.1]; exact htab, by rw [hv, hc.1], hX3.hash a ha⟩
    · exact good_ret I g T rv k _ _
  · exact good_ret I g T rv k _ _

/-- The queries that the adversary's interface forwards: a `SET` of a registered key of a base
name, a `GET`, the extract and expand steps, and the own queries of a source. -/
def OutQ : HQ N L SH SQ W A Hs Sec → Prop
  | ⟨.key n, .set h _ _⟩ => (∃ i, h = .base n i) ∧ I.G.kind n = .base
  | ⟨.key _, .get _⟩ => True
  | ⟨.key _, .xtr _ _⟩ => True
  | ⟨.key _, .xpd _ _⟩ => True
  | ⟨.src _, .srcOwn _⟩ => True
  | _ => False

/-- **A step of the layer of every name at a forwarded query keeps the invariant.** -/
theorem good_layer (hH : CHyp I g T rv) (s : (modG I g.srcR noN).State)
    (q : HQ N L SH SQ W A Hs Sec) (hq : OutQ I q) :
    CGood I g T rv k s ((layer I fun n => !noN n).step () q) := by
  have hv : ∀ q, SafeSet I g T rv s.2.2 q → CGood I g T rv k s (fwd q) :=
    good_fwd I g T rv k hH s
  rcases q with ⟨_ | n | n, c⟩ <;> cases c <;> simp only [OutQ] at hq
  · obtain ⟨⟨i, rfl⟩, hb⟩ := hq
    have hd : I.G.derived n = false := by simp [KDGraph.derived, hb]
    simp only [layer, noN, Bool.not_false, hd, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]
    refine hv _ fun n' h' hon' v' e => ?_
    cases e
    refine ⟨rfl, by simp [hb], by simp [hb], fun hn => ?_⟩
    have := (hH.hT n hn).1
    simp [hd] at this
  · exact hv _ fun _ _ _ _ e => (by cases e)
  · simp only [layer, noN, Bool.not_false, ↓reduceIte]
    exact good_doXtr I g T rv k hH s n _ _
  · simp only [layer, noN, Bool.not_false, ↓reduceIte]
    exact good_doXpd I g T rv k hH s n _ _
  · exact hv _ fun _ _ _ _ e => (by cases e)

end CGood

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The reduction through the adversary's interface asks only forwarded queries. -/
theorem allQ_outL (I : KDInst N L SH SQ SA W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    AllQ (OutQ I) ((outL I).simRed B) := by
  unfold OProt.simRed
  refine AllQ.bind (AllQ.simulate (P := fun _ => True) (fun s d _ => ?_) (AllQ.true_pred B) _)
    fun _ => trivial
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with ⟨_ | n | n, c⟩
  · cases c <;> exact trivial
  · cases c with
    | set h hon v =>
      cases h with
      | base m i =>
        simp only [outL]
        split_ifs with hc
        · exact ⟨⟨⟨i, by rw [hc.1]⟩, hc.2⟩, fun _ => trivial⟩
        · trivial
      | _ => exact trivial
    | get h =>
      simp only [outL]
      split_ifs
      · exact ⟨trivial, fun _ => trivial⟩
      · trivial
    | xtr _ _ => exact ⟨trivial, fun _ => trivial⟩
    | xpd _ _ => exact ⟨trivial, fun _ => trivial⟩
    | _ => exact trivial
  · cases c with
    | srcOwn q =>
      simp only [outL]
      split_ifs
      · exact ⟨trivial, fun _ => trivial⟩
      · trivial
    | _ => exact trivial

/-- The invariant holds initially. -/
theorem cinv_init (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv) :
    CInv I g T rv (modG I g.srcR noN).init.2.2 := by
  have hk : ∀ n, kpOf I g.srcR (modG I g.srcR noN).init.2.2 n = kpInit (I.zeroOf n) :=
    fun n => rfl
  refine ⟨fun m => ?_, fun m h k hon => ?_, fun m h e he => ?_, fun m hm h e he => ?_,
    fun m _ => ?_, fun n hn h k hon he => ?_, ?_, fun i => ?_⟩ <;> try rw [hk] at *
  · unfold KDInst.zeroOf; split_ifs <;> simp [kpInit]
  · unfold KDInst.zeroOf; split_ifs <;> grind [kpInit]
  · revert he; unfold KDInst.zeroOf; split_ifs <;> grind [kpInit, GH.name]
  · revert he; unfold KDInst.zeroOf; split_ifs <;> grind [kpInit]
  · unfold KDInst.zeroOf; split_ifs <;> simp [kpInit, dupD]
  · revert he; unfold KDInst.zeroOf; simp [hH.hz n hn, kpInit]
  · simp [hlOf, modG, KeyedGame.over, hub, comp, hashPkg]
    grind [hlOf, modG, KeyedGame.over, hub, comp, hashPkg]
  · exact ⟨fun _ => rfl, fun k e => by cases e⟩

/-- **The invariant holds at the end of every run** of the hop reduction of no name against the
modular game of no name with real sources. -/
theorem cinv_run (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (k : (modG I g.srcR noN).Key) :
    ∀ x ∈ (OracleAdv.run ((modG I g.srcR noN).oracle k) (hopRed I noN B)
      (modG I g.srcR noN).init).support, CInv I g T rv x.2.2.2 := by
  unfold hopRed
  refine AllQ.run_simRed_inv (layer I fun n => !noN n) ((modG I g.srcR noN).oracle k)
    (fun s => CInv I g T rv s.2.2) (OutQ I) ?_ _ (allQ_outL I B) _ (cinv_init I g T rv hH)
  intro t q u hq hu x hx
  obtain ⟨⟩ := t
  unfold OProt.impl at hx
  rw [OracleAdv.run_bind] at hx
  simp only [PMF.mem_support_bind_iff, OracleAdv.run_ret, PMF.support_pure,
    Set.mem_singleton_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (good_layer I g T rv k hH u q hq hu y hy).1

/-! ### Two dishonest keys with one value are a collision -/

/-- A list of inputs holds two different inputs of one name with one value. -/
def HasColl (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (l : List (CollIn I T)) :
    Prop :=
  ∃ a ∈ l, ∃ b ∈ l, a.1.1 = b.1.1 ∧ a ≠ b ∧
    I.fC a.1.1 a.1.2.1 a.1.2.2 = I.fC b.1.1 b.1.2.1 b.1.2.2

omit [DecidableEq SH] [DecidableEq A] [Fintype N] in
/-- **`findPair` finds a collision** in a list that holds one. -/
theorem findPair_spec (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) (d0 : CollIn I T)
    (l : List (CollIn I T)) (hl : HasColl I T l) :
    I.fC (findPair I T d0 l).1.1.1 (findPair I T d0 l).1.1.2.1 (findPair I T d0 l).1.1.2.2 =
        I.fC (findPair I T d0 l).2.1.1 (findPair I T d0 l).2.1.2.1
          (findPair I T d0 l).2.1.2.2 ∧
      (findPair I T d0 l).1 ≠ (findPair I T d0 l).2 := by
  unfold findPair
  split
  · rename_i p hp
    have := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2, this.1.2⟩
  · rename_i hp
    obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hl
    rw [List.find?_eq_none] at hp
    have := hp (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩)
    simp [h1, h2] at this
    grind

/-- An input of a logged dishonest key of a name of `T` is an element of `collIns`. -/
theorem mem_collIns (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (n : N) (h : GH N SH A) (k k0 : Sec)
    (x : DIn L W Hs) (hn : T n = true) (hk : I.G.inK n x = true)
    (ht : (kpOf I g.srcR st n).tab h = some (k, false)) (hi : inpOf I g rv st h = some (k0, x)) :
    (⟨(n, k0, x), hn, hk⟩ : CollIn I T) ∈ collIns I g T rv st := by
  unfold collIns
  refine List.mem_flatMap.2 ⟨n, Finset.mem_toList.2 (Finset.mem_univ n), ?_⟩
  refine List.mem_filterMap.2 ⟨(h, k, false), (hI.sync n h k false).1 ht, ?_⟩
  simp [hi, hn, hk]

/-- **Two logged dishonest keys of a name of `T` with one value and different inputs** are a
collision of `collIns`. -/
theorem coll_of_inputs (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (n : N) (hn : T n = true)
    (h h' : GH N SH A) (k k0 k0' : Sec) (x x' : DIn L W Hs)
    (ht : (kpOf I g.srcR st n).tab h = some (k, false))
    (ht' : (kpOf I g.srcR st n).tab h' = some (k, false))
    (hi : inpOf I g rv st h = some (k0, x)) (hi' : inpOf I g rv st h' = some (k0', x'))
    (hk : I.G.inK n x = true) (hk' : I.G.inK n x' = true)
    (hf : I.fC n k0 x = k) (hf' : I.fC n k0' x' = k) (hne : (k0, x) ≠ (k0', x')) :
    HasColl I T (collIns I g T rv st) := by
  refine ⟨_, mem_collIns I g T rv st hI n h k k0 x hn hk ht hi, _,
    mem_collIns I g T rv st hI n h' k k0' x' hn hk' ht' hi', rfl, fun e => hne ?_, ?_⟩
  · simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and] at e
    rw [e.1, e.2]
  · simp only [hf, hf']

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [Fintype N] in
/-- Two different dishonest entries with one value make `dupD` true. -/
theorem dupD_of_mem (l : List (GH N SH A × Sec × Bool)) (e₁ e₂ : GH N SH A × Sec × Bool)
    (h₁ : e₁ ∈ l) (h₂ : e₂ ∈ l) (hne : e₁ ≠ e₂) (hd₁ : e₁.2.2 = false) (hd₂ : e₂.2.2 = false)
    (hv : e₁.2.1 = e₂.2.1) : dupD l = true := by
  induction l with
  | nil => simp at h₁
  | cons e l ih =>
    simp only [dupD, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_true, decide_eq_true_eq]
    rcases List.mem_cons.1 h₁ with rfl | h₁ <;> rcases List.mem_cons.1 h₂ with rfl | h₂
    · exact absurd rfl hne
    · exact Or.inl ⟨hd₁, e₂, h₂, by simp [hd₂], hv.symm⟩
    · grind
    · exact Or.inr (ih h₁ h₂)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [Fintype N] in
/-- A log with distinct handles and two dishonest entries with one value holds them at two
different handles. -/
theorem dupD_spec (l : List (GH N SH A × Sec × Bool)) (hl : (l.map Prod.fst).Nodup)
    (hd : dupD l = true) : ∃ e₁ ∈ l, ∃ e₂ ∈ l, e₁.1 ≠ e₂.1 ∧ e₁.2.2 = false ∧
      e₂.2.2 = false ∧ e₁.2.1 = e₂.2.1 := by
  induction l with
  | nil => simp [dupD] at hd
  | cons e l ih =>
    simp only [List.map_cons, List.nodup_cons] at hl
    simp only [dupD, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      List.any_eq_true, decide_eq_true_eq] at hd
    rcases hd with ⟨he, e', he', hd', hv⟩ | hd
    · refine ⟨e, List.mem_cons_self .., e', List.mem_cons_of_mem _ he', fun h => ?_, he, ?_,
        hv.symm⟩
      · exact hl.1 (h ▸ List.mem_map_of_mem he')
      · simpa using hd'
    · obtain ⟨e₁, h₁, e₂, h₂, h⟩ := ih hl.2 hd
      exact ⟨e₁, List.mem_cons_of_mem _ h₁, e₂, List.mem_cons_of_mem _ h₂, h⟩

/-- A name of pattern `D`, a constant or a source holds no two dishonest keys with one value at
different handles. -/
theorem noDup_par (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (p : N)
    (hp : g.P p = .D ∨ I.G.kind p = .const ∨ I.G.kind p = .source) (h h' : GH N SH A) (k : Sec)
    (ht : (kpOf I g.srcR st p).tab h = some (k, false))
    (ht' : (kpOf I g.srcR st p).tab h' = some (k, false)) : h = h' := by
  rcases hp with hp | hp
  · by_contra hne
    have := dupD_of_mem _ _ _ ((hI.sync p h k false).1 ht) ((hI.sync p h' k false).1 ht')
      (fun e => hne (by simpa using e)) rfl rfl rfl
    rw [hI.dD p hp] at this
    exact Bool.false_ne_true this
  · rw [hI.cst p hp h _ ht, hI.cst p hp h' _ ht']

/-- At a parent of a name of `T` with two dishonest keys with one value at different handles,
the parent is a name of `T`. -/
theorem par_T (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st)
    (hclos : ∀ n p, T n = true → I.G.prnt n p →
      T p = true ∨ g.P p = .D ∨ I.G.kind p = .const ∨ I.G.kind p = .source)
    (n p : N) (hn : T n = true) (hpr : I.G.prnt n p) (h h' : GH N SH A) (k : Sec)
    (ht : (kpOf I g.srcR st p).tab h = some (k, false))
    (ht' : (kpOf I g.srcR st p).tab h' = some (k, false)) (hne : h ≠ h') : T p = true := by
  rcases hclos n p hn hpr with h1 | h1
  · exact h1
  · exact absurd (noDup_par I g T rv st hI p h1 h h' k ht ht') hne

/-- The values of the representatives of a source of a name of `T` are injective. -/
theorem rv_inj (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) (n s i : N) (hn : T n = true)
    (hk : I.G.kind n = .xtr s i .src) (r r' : SH) (w : W)
    (h1 : rv i (srcOf I g st i) r = some w) (h2 : rv i (srcOf I g st i) r' = some w) :
    r = r' := by
  obtain ⟨rp, hrp⟩ := hH.hsrc n s i hn hk
  have hreach : ∃ k, SrcReach ((I.src i).game false) k (srcOf I g st i) := by
    cases hc : (st (.src i)).1 with
    | none =>
      refine ⟨(PMF.support_nonempty ((I.src i).game false).keyDist).some, ?_⟩
      rw [(hI.src i).1 hc]
      exact Relation.ReflTransGen.refl
    | some k => exact ⟨k, (hI.src i).2 k hc⟩
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨Inv, hRI, hinj, -⟩ := SrcReach.inv (rp.rinv k)
  rw [← hrp] at h1 h2
  exact hinj _ (hRI _ hk) r r' w h1 h2

/-- **Two dishonest keys with one value at different handles of a name of `T` are a collision
of `collIns`**, by induction on the handle: different inputs are a collision; equal inputs come
from two dishonest keys with one value at different handles of a parent of `T`, from two
representatives with one value, or from two hashed arguments with one digest. -/
theorem coll_of_dup (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W) (hH : CHyp I g T rv)
    (hclos : ∀ n p, T n = true → I.G.prnt n p →
      T p = true ∨ g.P p = .D ∨ I.G.kind p = .const ∨ I.G.kind p = .source)
    (st : isumState (comp I g.srcR)) (hI : CInv I g T rv st) :
    ∀ (h h' : GH N SH A) (k : Sec), T h.name = true → h ≠ h' →
      (kpOf I g.srcR st h.name).tab h = some (k, false) →
      (kpOf I g.srcR st h.name).tab h' = some (k, false) →
      HasColl I T (collIns I g T rv st) := by
  intro h
  induction h with
  | const n =>
    intro h' k hn _ ht _
    have hw := hI.wit _ hn _ _ _ ht
    rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp [CWit, GH.name, hkind] at hw
  | base n j =>
    intro h' k hn _ ht _
    have hw := hI.wit _ hn _ _ _ ht
    rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp [CWit, GH.name, hkind] at hw
  | src n r =>
    intro h' k hn _ ht _
    have hw := hI.wit _ hn _ _ _ ht
    rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp [CWit, GH.name, hkind] at hw
  | xtr n h₁ h₂ ih₁ ih₂ =>
    intro h' k hn hne ht ht'
    simp only [GH.name] at hn ht ht'
    have hw := hI.wit n hn _ _ _ ht
    have hw' := hI.wit n hn h' k false ht'
    rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp only [CWit, hkind, reduceCtorEq, false_and, exists_false] at hw hw'
    · -- keyed by the salt
      obtain ⟨g₁, k0, e, hname, htab, hv⟩ := hw
      simp only [GH.xtr.injEq, true_and] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      obtain ⟨g₁', k0', rfl, hname', htab', hv'⟩ := hw'
      have hK : I.G.inK (W := W) (Hs := Hs) n .xtr = true := by simp [KDGraph.inK, hkind]
      have hi : inpOf I g rv st (.xtr n h₁ (.const i)) = some (k0, .xtr) := by
        simp [inpOf, hkind, hname, htab]
      have hi' : inpOf I g rv st (.xtr n g₁' (.const i)) = some (k0', .xtr) := by
        simp [inpOf, hkind, hname', htab']
      have hf : ∀ k1, I.fC n k1 (.xtr : DIn L W Hs) = I.f s k1 .xtr := fun k1 => by
        simp [KDInst.fC, KDGraph.keyName, hkind]
      by_cases hk0 : k0 = k0'
      · subst hk0
        have hne' : h₁ ≠ g₁' := fun e => hne (by rw [e])
        have hTs : T s = true := par_T I g T rv st hI hclos n s hn
          (by simp [KDGraph.prnt, hkind]) h₁ g₁' k0 htab htab' hne'
        exact ih₁ g₁' k0 (by rw [hname]; exact hTs) hne' (by rw [hname]; exact htab)
          (by rw [hname]; exact htab')
      · exact coll_of_inputs I g T rv st hI n hn _ _ k k0 k0' .xtr .xtr ht ht' hi hi' hK hK
          (by rw [hf, hv]) (by rw [hf, hv']) (by simp [hk0])
    · -- keyed by the input key material
      obtain ⟨g₂, k0, e, hname, htab, hv⟩ := hw
      simp only [GH.xtr.injEq, true_and] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      obtain ⟨g₂', k0', rfl, hname', htab', hv'⟩ := hw'
      have hK : I.G.inK (W := W) (Hs := Hs) n .xtr = true := by simp [KDGraph.inK, hkind]
      have hi : inpOf I g rv st (.xtr n (.const s) h₂) = some (k0, .xtr) := by
        simp [inpOf, hkind, hname, htab]
      have hi' : inpOf I g rv st (.xtr n (.const s) g₂') = some (k0', .xtr) := by
        simp [inpOf, hkind, hname', htab']
      have hf : ∀ k1, I.fC n k1 (.xtr : DIn L W Hs) = I.f i k1 .xtr := fun k1 => by
        simp [KDInst.fC, KDGraph.keyName, hkind]
      by_cases hk0 : k0 = k0'
      · subst hk0
        have hne' : h₂ ≠ g₂' := fun e => hne (by rw [e])
        have hTi : T i = true := par_T I g T rv st hI hclos n i hn
          (by simp [KDGraph.prnt, hkind]) h₂ g₂' k0 htab htab' hne'
        exact ih₂ g₂' k0 (by rw [hname]; exact hTi) hne' (by rw [hname]; exact htab)
          (by rw [hname]; exact htab')
      · exact coll_of_inputs I g T rv st hI n hn _ _ k k0 k0' .xtr .xtr ht ht' hi hi' hK hK
          (by rw [hf, hv]) (by rw [hf, hv']) (by simp [hk0])
    · -- extracted by a source
      obtain ⟨g₁, r, k0, hon₁, e, hname, htab, hx⟩ := hw
      obtain ⟨rfl, w, hrv, hv⟩ := hx trivial
      simp only [GH.xtr.injEq, true_and] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      obtain ⟨g₁', r', k0', hon₁', rfl, hname', htab', hx'⟩ := hw'
      obtain ⟨rfl, w', hrv', hv'⟩ := hx' trivial
      have hK : ∀ w0 : W, I.G.inK (L := L) (Hs := Hs) n (.dh w0) = true := fun w0 => by
        simp [KDGraph.inK, hkind]
      have hi : inpOf I g rv st (.xtr n h₁ (.src i r)) = some (k0, .dh w) := by
        simp [inpOf, hkind, hname, htab, hrv]
      have hi' : inpOf I g rv st (.xtr n g₁' (.src i r')) = some (k0', .dh w') := by
        simp [inpOf, hkind, hname', htab', hrv']
      have hf : ∀ k1 w0, I.fC n k1 (.dh w0 : DIn L W Hs) = I.f s k1 (.dh w0) :=
        fun k1 w0 => by simp [KDInst.fC, KDGraph.keyName, hkind]
      by_cases heq : (k0, (DIn.dh w : DIn L W Hs)) = (k0', .dh w')
      · simp only [Prod.mk.injEq, DIn.dh.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        by_cases h1e : h₁ = g₁'
        · subst h1e
          have := rv_inj I g T rv hH st hI n s i hn hkind r r' w hrv hrv'
          subst this
          exact absurd rfl hne
        · have hTs : T s = true := par_T I g T rv st hI hclos n s hn
            (by simp [KDGraph.prnt, hkind]) h₁ g₁' k0 htab htab' h1e
          exact ih₁ g₁' k0 (by rw [hname]; exact hTs) h1e (by rw [hname]; exact htab)
            (by rw [hname]; exact htab')
      · exact coll_of_inputs I g T rv st hI n hn _ _ k k0 k0' _ _ ht ht' hi hi' (hK w) (hK w')
          (by rw [hf, hv]) (by rw [hf, hv']) heq
  | xpd n hp a ih =>
    intro h' k hn hne ht ht'
    simp only [GH.name] at hn ht ht'
    have hw := hI.wit n hn _ _ _ ht
    have hw' := hI.wit n hn h' k false ht'
    rcases hkind : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
      simp only [CWit, hkind, reduceCtorEq, false_and, exists_false] at hw hw'
    · -- expanded at a label
      obtain ⟨g', a', k0, l, e, hname, hl, htab, hv, ha⟩ := hw
      simp only [GH.xpd.injEq, true_and] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      obtain ⟨g'', a'', k0', l', rfl, hname', hl', htab', hv', ha'⟩ := hw'
      obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
      have hK : ∀ d : Hs, I.G.inK (W := W) n (.xpd l d) = true := fun d => by
        simp [KDGraph.inK, hkind, hl]
      have hi : inpOf I g rv st (.xpd n hp a) = some (k0, .xpd l (I.th a)) := by
        simp [inpOf, hkind, hl, hname, htab]
      have hi' : inpOf I g rv st (.xpd n g'' a'') = some (k0', .xpd l (I.th a'')) := by
        simp [inpOf, hkind, hl, hname', htab']
      have hf : ∀ k1 d, I.fC n k1 (.xpd l d : DIn L W Hs) = I.f p k1 (.xpd l d) :=
        fun k1 d => by simp [KDInst.fC, KDGraph.keyName, hkind]
      by_cases heq : (k0, (DIn.xpd l (I.th a) : DIn L W Hs)) = (k0', .xpd l (I.th a''))
      · simp only [Prod.mk.injEq, DIn.xpd.injEq, true_and] at heq
        obtain ⟨rfl, hth⟩ := heq
        by_cases hpe : hp = g''
        · subst hpe
          have := hI.hash a ha a'' ha' hth
          subst this
          exact absurd rfl hne
        · have hTp : T p = true := par_T I g T rv st hI hclos n p hn
            (by simp [KDGraph.prnt, hkind]) hp g'' k0 htab htab' hpe
          exact ih g'' k0 (by rw [hname]; exact hTp) hpe (by rw [hname]; exact htab)
            (by rw [hname]; exact htab')
      · exact coll_of_inputs I g T rv st hI n hn _ _ k k0 k0' _ _ ht ht' hi hi' (hK _) (hK _)
          (by rw [hf, hv]) (by rw [hf, hv']) heq
    · -- a message authentication code
      obtain ⟨g', a', k0, e, hname, htab, hv, ha⟩ := hw
      simp only [GH.xpd.injEq, true_and] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      obtain ⟨g'', a'', k0', rfl, hname', htab', hv', ha'⟩ := hw'
      have hK : ∀ d : Hs, I.G.inK (L := L) (W := W) n (.mac d) = true := fun d => by
        simp [KDGraph.inK, hkind]
      have hi : inpOf I g rv st (.xpd n hp a) = some (k0, .mac (I.th a)) := by
        simp [inpOf, hkind, hname, htab]
      have hi' : inpOf I g rv st (.xpd n g'' a'') = some (k0', .mac (I.th a'')) := by
        simp [inpOf, hkind, hname', htab']
      have hf : ∀ k1 d, I.fC n k1 (.mac d : DIn L W Hs) = I.f p k1 (.mac d) :=
        fun k1 d => by simp [KDInst.fC, KDGraph.keyName, hkind]
      by_cases heq : (k0, (DIn.mac (I.th a) : DIn L W Hs)) = (k0', .mac (I.th a''))
      · simp only [Prod.mk.injEq, DIn.mac.injEq] at heq
        obtain ⟨rfl, hth⟩ := heq
        by_cases hpe : hp = g''
        · subst hpe
          have := hI.hash a ha a'' ha' hth
          subst this
          exact absurd rfl hne
        · have hTp : T p = true := par_T I g T rv st hI hclos n p hn
            (by simp [KDGraph.prnt, hkind]) hp g'' k0 htab htab' hpe
          exact ih g'' k0 (by rw [hname]; exact hTp) hpe (by rw [hname]; exact htab)
            (by rw [hname]; exact htab')
      · exact coll_of_inputs I g T rv st hI n hn _ _ k k0 k0' _ _ ht ht' hi hi' (hK _) (hK _)
          (by rw [hf, hv]) (by rw [hf, hv']) heq

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The probability of `true` under a map grows when the map grows on the support. -/
theorem map_true_le_of_support {X : Type} (μ : PMF X) (f₁ f₂ : X → Bool)
    (h : ∀ x ∈ μ.support, f₁ x = true → f₂ x = true) : μ.map f₁ true ≤ μ.map f₂ true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun x => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · by_cases hx : x ∈ μ.support
    · exact absurd (h x hx h1.symm).symm h2
    · rw [(PMF.apply_eq_zero_iff μ x).2 hx]
  · exact zero_le
  · exact le_rfl

/-- **Two dishonest keys with one value at a name of `S` are a collision** of the derivation
functions of the names of `T`, found by `collAdv`. Every run of the hop reduction keeps the
invariant `CInv` (`cinv_run`); under it two such keys are a collision of `collIns`
(`coll_of_dup`), which `findPair` finds (`findPair_spec`). -/
theorem collBad_le_cr [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (g : Cfg N) (S T : N → Bool) (d0 : CollIn I T)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (hST : ∀ n, S n = true → T n = true)
    (hT : ∀ n, T n = true → I.G.derived n = true ∧ g.P n = .Z ∧ g.I n = false)
    (hz : ∀ n, T n = true → I.G.zeroH n = false)
    (hclos : ∀ n p, T n = true → I.G.prnt n p →
      T p = true ∨ g.P p = .D ∨ I.G.kind p = .const ∨ I.G.kind p = .source)
    (hc : g.c = true) (hE : ∀ n, g.E n = false)
    (hsrc : ∀ n s i, T n = true → I.G.kind n = .xtr s i .src →
      ∃ rp : SrcReps (I.src i) fun k w => I.f s k (.dh w), rp.rval = rv i)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (((modG I g.srcR noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I g.srcR noN).oracle k) (hopRed I noN B)
          (modG I g.srcR noN).init).map fun y => collBad I g S y.2.2.2) true ≤
      CR_Search_Advantage (collScheme I T) (collAdv I g T d0 rv B) := by
  classical
  have hH : CHyp I g T rv := ⟨hT, hz, hc, hE, hsrc⟩
  refine (map_true_le_of_support _ _
    (fun y => collBad I g S y.2.2.2 && decide (CInv I g T rv y.2.2.2)) ?_).trans ?_
  · intro x hx hb
    simp only [PMF.mem_support_bind_iff] at hx
    obtain ⟨k, -, hx⟩ := hx
    simp [hb, cinv_run I g T rv hH B k x hx]
  · rw [← prTrue_liftPMF _ Heap.empty, ← liftPMF_bind_pure]
    have hh : collAdv I g T d0 rv B = fun _ => SPComp.bind
        (liftPMF ((modG I g.srcR noN).keyDist.bind fun k =>
          OracleAdv.run ((modG I g.srcR noN).oracle k) (hopRed I noN B)
            (modG I g.srcR noN).init))
        fun x => SPComp.pure (findPair I T d0 (collIns I g T rv x.2.2.2)) := by
      funext _
      rw [liftPMF_bind_pure]
      rfl
    rw [hh]
    refine CatCrypt.Crypto.Assumptions.prTrue_le_cr_search_of_collision (collScheme I T) _ _ _
      fun _ x hw => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, collBad] at hw
    obtain ⟨⟨n, hn, hd⟩, hI⟩ := hw
    obtain ⟨e₁, h₁, e₂, h₂, hne, hd₁, hd₂, hv⟩ := dupD_spec _ (hI.nodup n) hd
    have ht₁ : (kpOf I g.srcR x.2.2.2 n).tab e₁.1 = some (e₁.2.1, false) :=
      (hI.sync n _ _ _).2 (by rw [← hd₁]; exact h₁)
    have ht₂ : (kpOf I g.srcR x.2.2.2 n).tab e₂.1 = some (e₁.2.1, false) :=
      (hI.sync n _ _ _).2 (by rw [hv, ← hd₂]; exact h₂)
    have hname := hI.name n e₁.1 _ ht₁
    have hc := coll_of_dup I g T rv hH hclos _ hI e₁.1 e₂.1 e₁.2.1 (by rw [hname]; exact hST n hn)
      hne (by rw [hname]; exact ht₁) (by rw [hname]; exact ht₂)
    exact findPair_spec I T d0 _ hc

/-- **The collision node** (BDEFKK Lemma D.3 with Lemma A.1): the step from
pattern `Z` to pattern `D` at the names `S` is bounded by the collision search advantage of the
derivation functions of the names of `T`, at the inputs of those names. `T` contains `S` and is
closed under parents up to names where two dishonest keys with one value cannot arise: a parent
of a name of `T` is in `T`, has pattern `D`, is a constant, or is a source with one dishonest
representative per value. No name of `T` has a constant handle, the hash is collision-free, no
source is ideal, and no evaluation is idealised. The step is at most the probability of two
dishonest keys with one value at a name of `S` (`coll_step_le_bad`), and such keys are a
collision found by `collAdv` (`collBad_le_cr`). -/
theorem coll_node_le [Fintype Sec] [Nonempty Sec] (I : KDInst N L SH SQ SA W A Hs Sec)
    (g : Cfg N) (S T : N → Bool) (d0 : CollIn I T)
    (rv : (i : N) → ((I.src i).game false).State → SH → Option W)
    (hST : ∀ n, S n = true → T n = true)
    (hT : ∀ n, T n = true → I.G.derived n = true ∧ g.P n = .Z ∧ g.I n = false)
    (hz : ∀ n, T n = true → I.G.zeroH n = false)
    (hclos : ∀ n p, T n = true → I.G.prnt n p →
      T p = true ∨ g.P p = .D ∨ I.G.kind p = .const ∨ I.G.kind p = .source)
    (hc : g.c = true) (hE : ∀ n, g.E n = false) (hs : ∀ n, g.s n = false)
    (hsrc : ∀ n s i, T n = true → I.G.kind n = .xtr s i .src →
      ∃ rp : SrcReps (I.src i) fun k w => I.f s k (.dh w), rp.rval = rv i)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g noN) (modG I (g.pat S .D) noN) (hopRed I noN B) ≤
      CR_Search_Advantage (collScheme I T) (collAdv I g T d0 rv B) :=
  (coll_step_le_bad I g S (fun n hn => (hT n (hST n hn)).2.1) hs (hopRed I noN B)).trans
    (collBad_le_cr I g S T d0 rv hST hT hz hclos hc hE hsrc B)

/-! ## The pre-image node -/

/-- The probability that the run of an adversary against the modular game of `C` at `g` ends
with a win. -/
noncomputable def winPr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (C : N → Bool)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  (((modG I g C).keyDist.bind fun k =>
    OracleAdv.run ((modG I g C).oracle k) X (modG I g C).init).map
      fun x => decide (x.2.2.1 = some true)) true

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [Fintype N] in
/-- When the actions of the pattern `p₂` agree with those of `p₁` off the wins of `p₁`, the
registration at `p₂` is that at `p₁`, or the registration at `p₁` answers a win. -/
theorem regK_of_pat (p₁ p₂ : Pat)
    (hP : ∀ a b, patAct p₁ a b ≠ some true → patAct p₂ a b = patAct p₁ a b)
    (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    regK (SA := SA) p₂ σ h hon k = regK p₁ σ h hon k ∨
      (regK (SA := SA) p₁ σ h hon k).1 = .win := by
  unfold regK
  split
  · exact Or.inl rfl
  · rename_i e _
    by_cases hw : patAct p₁ hon e = some true
    · right
      simp [hw]
    · left
      rw [hP _ _ hw]

omit [Fintype N] in
/-- **A key package at a pattern that wins where a second one continues** gives at most the
mass of the key package at the second pattern to every outcome that is not a win. -/
theorem keyStep_le_of_pat (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p₁ p₂ : Pat)
    (hP : ∀ a b, patAct p₁ a b ≠ some true → patAct p₂ a b = patAct p₁ a b)
    (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) (hr : r.1 ≠ .win) :
    keyStep u f dom ideal evl p₁ σ q r ≤ keyStep u f dom ideal evl p₂ σ q r := by
  cases q with
  | set h hon k =>
    simp only [keyStep]
    split
    · exact le_rfl
    · exact map_le_map_fun _ _ _ (fun r => r.1 ≠ .win)
        (fun x hx => (regK_of_pat p₁ p₂ hP σ h hon x).resolve_right hx) r hr
  | _ => exact le_rfl

/-- **The modular game of no name at pattern `R` against pattern `D` at the names `S`**: off a
win, the first gives at most the mass of the second to every outcome. -/
theorem modG_patD_oracle_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool)
    (hS : ∀ n, S n = true → g.P n = .R) (k : (modG I g noN).Key) (s : (modG I g noN).State)
    (d : HQ N L SH SQ W A Hs Sec) (z : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hz : z.2.2.1 ≠ some true) :
    (modG I g noN).oracle k s d z ≤
      ((latch (KeyedGame.isum fun i => reOracle (comp I g i) (patOr I g S .D i)) endA
        deadA).over (layer I noN)).oracle k s d z := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e₁ := modK_oracle_some I (comp I g) k b st d
    have e₂ := modK_oracle_some I (fun i => reOracle (comp I g i) (patOr I g S .D i)) k b st d
    unfold modG hub
    exact le_of_eq ((congrArg (fun p => p z) e₁).trans (congrArg (fun p => p z) e₂).symm)
  | none =>
    obtain ⟨j, q⟩ := d
    have e₁ := modK_oracle_none I (comp I g) k st j q
    have e₂ := modK_oracle_none I (fun i => reOracle (comp I g i) (patOr I g S .D i)) k st j q
    unfold modG hub
    refine (le_of_eq (congrArg (fun p => p z) e₁)).trans
      (le_of_le_of_eq ?_ (congrArg (fun p => p z) e₂).symm)
    cases j with
    | hash => exact le_rfl
    | src n => exact le_rfl
    | key n =>
      refine map_le_map_of _ _ _ (fun z => z.2.2.1 ≠ some true) (fun r hr => ?_) z hz
      have hr' : r.1 ≠ .win := by
        intro e
        simp [endA, e] at hr
      have hP : ∀ a b, patAct (g.P n) a b ≠ some true →
          patAct (if S n then .D else g.P n) a b = patAct (g.P n) a b := by
        intro a b h
        by_cases hn : S n = true
        · rw [hS n hn] at h ⊢
          cases a <;> cases b <;> simp_all [patAct]
        · simp [hn]
      obtain ⟨_ | ⟨⟩, σ⟩ := st (.key n) <;>
      · simp only [lazyStep]
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun w => mul_le_mul' le_rfl ?_
        refine map_le_map_of _ _ _ (fun y => y.1 ≠ .win) (fun x hx => ?_) r hr'
        exact keyStep_le_of_pat I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) _ _ hP σ q x hx

/-- **The pre-image node** (BDEFKK Lemma D.7): the step from pattern `R` to pattern `D` at the
names `S` is bounded by the probability of a win at pattern `R`. The two games agree off a win
(`OracleAdv.run_le_off_bad`, `absDiff_le_bad`); the win is the `some true` state of the
latch. -/
theorem pi_node_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (S : N → Bool)
    (hS : ∀ n, S n = true → g.P n = .R)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g noN) (modG I (g.pat S .D) noN) X ≤ winPr I g noN X := by
  have hG : modG I (g.pat S .D) noN = (latch (KeyedGame.isum fun i =>
      reOracle (comp I g i) (patOr I g S .D i)) endA deadA).over (layer I noN) := by
    unfold modG hub
    rw [comp_pat]
  rw [hG]
  have hmono : ∀ (k : (modG I g noN).Key) (s : (modG I g noN).State) d,
      decide (s.2.1 = some true) = true →
      ∀ z ∈ ((modG I g noN).oracle k s d).support, decide (z.2.2.1 = some true) = true := by
    intro k s d hs z hz
    obtain ⟨⟨⟩, lt, st⟩ := s
    simp only [decide_eq_true_eq] at hs
    subst hs
    have e := modK_oracle_some I (comp I g) k true st d
    have hz' : z ∈ (((latch (KeyedGame.isum (comp I g)) endA deadA).over
        (layer I noN)).oracle k ((), (some true, st)) d).support := hz
    rw [e] at hz'
    have hz'' := (PMF.mem_support_pure_iff _ _).1 hz'
    subst hz''
    simp
  exact advantage_over_latch_isum_reOracle_le (comp I g) (patOr I g S .D) endA deadA
    (layer I noN) X (fun s => decide (s.2.1 = some true)) hmono
    fun k s d z _ hz => modG_patD_oracle_le I g S hS k s d z (by simpa using hz)

end CatCrypt.Crypto.KeySchedule

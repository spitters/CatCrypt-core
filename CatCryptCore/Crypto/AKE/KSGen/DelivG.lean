/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.CoupleX

/-!
# Generic key-schedule square: the completing events

The obligation `CoupleAtG` at an adversary event that may complete a session (`deliverAt a =
some x`), for the relation `KRelX` with the game states related by `TRT` (equal up to the honest
table values of the session-key packages), reduced to two pointwise facts on the supports of the
runs of the activation program against the patched copies (`splitGapKS_le_of_deliv` of TLS, at
every protocol).

* `GProg.RelA`, `GProg.run_couples_relA`: **two programs of the same shape up to related
  answers**: at a query, the continuations are related for every pair of related answers; their
  runs against two oracles coupled for related answers are coupled.
* `relA_askHdlG`, `relA_askKeyG`, `relA_xpdAll`, `relA_stageProg`: the programs of the key schedule
  for the answers `AnsEqG ns` (equal, or a read of a session-key name answered with two values).
* `delivNextG`, `delivNextG_fst`: the outcome of the simulated world after the run of the copy at a
  completing event: the adversary output of the copy, the copy's state after the run, no stored
  output.
* `simCoreG_deliv`, `simCoreGW_deliv`: the start of the simulator at a completing event as a run of
  the activation against a patched copy.
* `couple_deliver_coreG`: the runs against two patched oracles give equal outputs and the clauses
  of `KRelX` other than the keys and `Inv`.
* `coupleAtG_delivX`: **the obligation at a completing event from the two pointwise facts**: for
  a session exposed in the copy (the two runs with the same table values `pOf w`, any key of the
  functionality) and otherwise (the left table values and the key of the functionality equal to
  `w`), the flag is set or the keys agree and `Inv` holds after the step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## Programs of the same shape up to related answers -/

namespace GProg

variable {Q R H T VK SK Sig Sec α β : Type}

/-- **Two programs of the same shape up to related answers**: the same queries, and at a query
the continuations are related at every pair of answers related by `Rq`; the same signing and code
inputs; returned values related by `Rr`. -/
def RelA (Rq : Q → R → R → Prop) (Rr : α → β → Prop) :
    GProg Q R H T VK SK Sig Sec α → GProg Q R H T VK SK Sig Sec β → Prop
  | .ret a, .ret b => Rr a b
  | .ret _, .ask _ _ => False
  | .ret _, .keygen _ _ => False
  | .ret _, .sign _ _ _ _ => False
  | .ret _, .mac _ _ _ _ _ => False
  | .ask _ _, .ret _ => False
  | .ask q k, .ask q' k' => q = q' ∧ ∀ r r', Rq q r r' → RelA Rq Rr (k r) (k' r')
  | .ask _ _, .keygen _ _ => False
  | .ask _ _, .sign _ _ _ _ => False
  | .ask _ _, .mac _ _ _ _ _ => False
  | .keygen _ _, .ret _ => False
  | .keygen _ _, .ask _ _ => False
  | .keygen p k, .keygen p' k' => p = p' ∧ ∀ l, RelA Rq Rr (k l) (k' l)
  | .keygen _ _, .sign _ _ _ _ => False
  | .keygen _ _, .mac _ _ _ _ _ => False
  | .sign _ _ _ _, .ret _ => False
  | .sign _ _ _ _, .ask _ _ => False
  | .sign _ _ _ _, .keygen _ _ => False
  | .sign p sk t k, .sign p' sk' t' k' =>
      p = p' ∧ sk = sk' ∧ t = t' ∧ ∀ s, RelA Rq Rr (k s) (k' s)
  | .sign _ _ _ _, .mac _ _ _ _ _ => False
  | .mac _ _ _ _ _, .ret _ => False
  | .mac _ _ _ _ _, .ask _ _ => False
  | .mac _ _ _ _ _, .keygen _ _ => False
  | .mac _ _ _ _ _, .sign _ _ _ _ => False
  | .mac _ key _ t k, .mac _ key' _ t' k' => key = key' ∧ t = t' ∧ ∀ v, RelA Rq Rr (k v) (k' v)

/-- **The runs of two programs of the same shape up to related answers** against two oracles
whose steps from `GR`-related states are coupled for related answers and `GR`-related states are
coupled for related returned values and `GR`-related states. -/
theorem run_couples_relA {S S' : Type} (Al : GAlg T VK SK Sig Sec) (O : S → Q → PMF (R × S))
    (O' : S' → Q → PMF (R × S')) (Rq : Q → R → R → Prop) (GR : S → S' → Prop)
    (hO : ∀ g g' q, GR g g' → Couples (O g q) (O' g' q) (fun x y => Rq q x.1 y.1 ∧ GR x.2 y.2))
    (Rr : α → β → Prop) (p : GProg Q R H T VK SK Sig Sec α) :
    ∀ (q : GProg Q R H T VK SK Sig Sec β), RelA Rq Rr p q → ∀ g g', GR g g' →
      Couples (OracleAdv.run O (p.toAdv Al) g) (OracleAdv.run O' (q.toAdv Al) g')
        (fun x y => Rr x.1 y.1 ∧ GR x.2 y.2) := by
  induction p with
  | ret a =>
    intro q h g g' hg
    cases q <;> simp only [RelA] at h
    simp only [toAdv, OracleAdv.run_ret]
    exact Couples_pure ⟨h, hg⟩
  | ask d k ih =>
    intro q h g g' hg
    cases q <;> simp only [RelA] at h
    obtain ⟨rfl, hk⟩ := h
    simp only [toAdv, OracleAdv.run_query]
    exact Couples_bind (hO g g' d hg) fun y y' hy => ih y.1 _ (hk _ _ hy.1) y.2 y'.2 hy.2
  | keygen pid k ih =>
    intro q h g g' hg
    cases q <;> simp only [RelA] at h
    obtain ⟨-, hk⟩ := h
    simp only [toAdv, OracleAdv.run_rand]
    refine Couples_bind (Couples_same _) fun l l' hl => ?_
    subst hl
    exact ih l _ (hk l) g g' hg
  | sign pid sk t k ih =>
    intro q h g g' hg
    cases q <;> simp only [RelA] at h
    obtain ⟨-, rfl, rfl, hk⟩ := h
    simp only [toAdv, OracleAdv.run_rand]
    refine Couples_bind (Couples_same _) fun l l' hl => ?_
    subst hl
    exact ih l _ (hk l) g g' hg
  | mac hd key hon t k ih =>
    intro q h g g' hg
    cases q <;> simp only [RelA] at h
    obtain ⟨rfl, rfl, hk⟩ := h
    exact ih _ _ (hk _) g g' hg

theorem relA_ret {Rq : Q → R → R → Prop} {Rr : α → β → Prop} {a : α} {b : β} (h : Rr a b) :
    RelA Rq Rr (.ret a : GProg Q R H T VK SK Sig Sec α) (.ret b) := h

/-- The relation of two binds. -/
theorem relA_bind {α' β' : Type} {Rq : Q → R → R → Prop} {Rr : α → β → Prop}
    {Rr' : α' → β' → Prop} (p : GProg Q R H T VK SK Sig Sec α) :
    ∀ (q : GProg Q R H T VK SK Sig Sec β) (f : α → GProg Q R H T VK SK Sig Sec α')
      (f' : β → GProg Q R H T VK SK Sig Sec β'), RelA Rq Rr p q →
      (∀ a b, Rr a b → RelA Rq Rr' (f a) (f' b)) → RelA Rq Rr' (p.bind f) (q.bind f') := by
  induction p with
  | ret a =>
    intro q f f' h hf
    cases q <;> simp only [RelA] at h
    exact hf _ _ h
  | ask d k ih =>
    intro q f f' h hf
    cases q <;> simp only [RelA] at h
    exact ⟨h.1, fun r r' hr => ih r _ f f' (h.2 r r' hr) hf⟩
  | keygen pid k ih =>
    intro q f f' h hf
    cases q <;> simp only [RelA] at h
    exact ⟨h.1, fun l => ih l _ f f' (h.2 l) hf⟩
  | sign pid sk t k ih =>
    intro q f f' h hf
    cases q <;> simp only [RelA] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun s => ih s _ f f' (h.2.2.2 s) hf⟩
  | mac hd key hon t k ih =>
    intro q f f' h hf
    cases q <;> simp only [RelA] at h
    exact ⟨h.1, h.2.1, fun v => ih v _ f f' (h.2.2 v) hf⟩

end GProg

/-! ## The programs of the key schedule up to the values of session keys -/

section RelAGen

variable {N L SH SQ SA W A Hs Sec T VK SK Sig α β : Type} (ns : List N) {Rr : α → β → Prop}

/-- A query answered with a handle, at a query that reads no session-key name. -/
theorem relA_askHdlG (q : HQ N L SH SQ W A Hs Sec) (hq : ¬ isNsGet ns q)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    {k : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k' : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.RelA (AnsEqG ns) Rr fail fail') (hk : ∀ h, GProg.RelA (AnsEqG ns) Rr (k h) (k' h)) :
    GProg.RelA (AnsEqG ns) Rr (askHdlG q fail k) (askHdlG q fail' k') := by
  refine ⟨rfl, fun r r' hr => ?_⟩
  obtain rfl := ansEqG_eq ns hq hr
  rcases r with ⟨_, c⟩
  cases c <;> first | exact hf | exact hk _

/-- **A query answered with a key**: the continuations are related at equal honesty and at values
that are equal unless the query reads a session-key name. -/
theorem relA_askKeyG (q : HQ N L SH SQ W A Hs Sec)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    {k : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k' : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.RelA (AnsEqG ns) Rr fail fail')
    (hk : ∀ v v' b, (¬ isNsGet ns q → v = v') → GProg.RelA (AnsEqG ns) Rr (k v b) (k' v' b)) :
    GProg.RelA (AnsEqG ns) Rr (askKeyG q fail k) (askKeyG q fail' k') := by
  refine ⟨rfl, fun r r' hr => ?_⟩
  rcases hr with rfl | ⟨hq, n, v, v', hon, rfl, rfl⟩
  · rcases r with ⟨_, c⟩
    cases c <;> first | exact hf | exact hk _ _ _ fun _ => rfl
  · exact hk v v' hon fun h => absurd hq h

theorem relA_xpdAll (hp : GH N SH A) (arg : N → A)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.RelA (AnsEqG ns) Rr fail fail') :
    ∀ (ms : List N) {k : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
      {k' : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β},
      (∀ hs, GProg.RelA (AnsEqG ns) Rr (k hs) (k' hs)) →
        GProg.RelA (AnsEqG ns) Rr (xpdAll hp arg fail ms k) (xpdAll hp arg fail' ms k')
  | [], _, _, hk => hk []
  | _ :: ms, _, _, hk =>
    relA_askHdlG ns _ (by simp [isNsGet]) hf fun _ => relA_xpdAll hp arg hf ms fun _ => hk _

theorem relA_stageProg (st : Stage N L) (hs hi : GH N SH A) (arg : N → A)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    {k : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k' : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.RelA (AnsEqG ns) Rr fail fail')
    (hk : ∀ hp hs', GProg.RelA (AnsEqG ns) Rr (k hp hs') (k' hp hs')) :
    GProg.RelA (AnsEqG ns) Rr (stageProg st hs hi arg fail k) (stageProg st hs hi arg fail' k') :=
  relA_askHdlG ns _ (by simp [isNsGet]) hf fun _ => relA_xpdAll ns _ _ hf _ fun _ => hk _ _

end RelAGen

/-! ## The completing events -/

section Deliv

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ Ea Oa K D : Type} [DecidableEq N] [DecidableEq L]
  [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [DecidableEq D]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ (HEv ⊕ Ea) (HOut K ⊕ Oa))
  (Al : GAlg T VK SK Sig Sec) (Hk : SimHooks σ Ea Oa K D) [Fintype K] [Nonempty K]
  (imp : Rec K → Bool)

/-- **The outcome of the simulated world after the run `q` of the copy** at an event that may
complete the session `x`, with the key `kf` of the functionality (`delivNext` of TLS), answer
first. -/
noncomputable def delivNextG (kf : K) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (x : Inst)
    (q : (σ × (HOut K ⊕ Oa)) × (gksSplit I ns).State) :
    (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) :=
  Prod.swap (simNextG I ns Hk imp kf y
    ((((deliverG Hk.st Hk.done y.1.1 q.1.1 x (advOut Hk.ack q.1.2)).1.1,
      ((some () : Option (gksSplit I ns).Key), q.2),
      (deliverG Hk.st Hk.done y.1.1 q.1.1 x (advOut Hk.ack q.1.2)).1.2) :
        SimSt I ns (σ := σ) (Oa := Oa)),
      (deliverG Hk.st Hk.done y.1.1 q.1.1 x (advOut Hk.ack q.1.2)).2))

omit [Fintype K] [Nonempty K] in
/-- **The outcome after a completing event**: the adversary output of the copy, the copy's state
after the run, its game state with the key, and no stored output. -/
theorem delivNextG_fst (kf : K) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (x : Inst)
    (q : (σ × (HOut K ⊕ Oa)) × (gksSplit I ns).State) :
    (delivNextG I ns Hk imp kf y x q).1 = .inr (advOut Hk.ack q.1.2) ∧
      (delivNextG I ns Hk imp kf y x q).2.1 =
        (q.1.1, ((some () : Option (gksSplit I ns).Key), q.2), none) := by
  unfold delivNextG deliverG
  split
  · split_ifs <;> simp [simNextG, fwdOutG]
  · simp [simNextG]

omit [Fintype K] [Nonempty K] in
/-- **The start of the simulator at a completing event, followed by the functionality at `kf`**,
as a run of the activation on the copy against the unpatched oracle. -/
theorem simCoreG_deliv (kf : K) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (a : Ea) (x : Inst)
    (hdel : Hk.deliverAt a = some x) (hy : y.1.2.1.1 = some ()) :
    ((simCoreG I ns P Al Hk y.1 (.inr a)).map (simNextG I ns Hk imp kf y)).map Prod.swap =
      (OracleAdv.run (ovTop I ns (fun _ => none)) ((P.step true y.1.1 (.inr a)).toAdv Al)
        y.1.2.1.2).map (delivNextG I ns Hk imp kf y x) := by
  obtain ⟨⟨s, ⟨ko, g⟩, oo⟩, t⟩ := y
  simp only at hy
  subst hy
  simp only [simCoreG, runCopy, hdel, ovTop_none, PMF.map_comp]
  rfl

omit [Fintype K] [Nonempty K] in
/-- **The start of the simulator with the table values of its copy fixed to `pOf w`** at a
completing event, followed by the functionality at `kf`. -/
theorem simCoreGW_deliv (pOf : K → N → Option Sec) (w kf : K)
    (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (a : Ea) (x : Inst)
    (hdel : Hk.deliverAt a = some x) :
    ((simCoreGW I ns P Al Hk pOf w y.1 (.inr a)).map (simNextG I ns Hk imp kf y)).map Prod.swap =
      (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true y.1.1 (.inr a)).toAdv Al)
        y.1.2.1.2).map (delivNextG I ns Hk imp kf y x) := by
  simp only [simCoreGW, coreK, hdel, PMF.map_comp]
  rfl

omit [Fintype K] [Nonempty K] in
/-- **A completing event against two patched oracles, up to the keys** (`couple_deliver_core` of
TLS): from a coupling of the two runs for equal outputs, `SEq` and `TRT`, with adversary outputs
on the left, the left step and the step of the simulated world couple for equal outputs, the
clauses of `KRelX` other than the keys and the invariant, and a residual `Q` established at every
pair of related outcomes of the two runs. -/
theorem couple_deliver_coreG (p p' : N → Option Sec) (kf : K) (st : σ × (gksSplit I ns).State)
    (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (a : Ea) (x : Inst) (SEq : σ → σ → Prop)
    (hrun : Couples (OracleAdv.run (ovTop I ns p) ((P.step true st.1 (.inr a)).toAdv Al) st.2)
      (OracleAdv.run (ovTop I ns p') ((P.step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2)
      (fun r q => r.1.2 = q.1.2 ∧ SEq r.1.1 q.1.1 ∧ TRT I ns r.2 q.2))
    (hadv : ∀ r ∈ (OracleAdv.run (ovTop I ns p) ((P.step true st.1 (.inr a)).toAdv Al)
      st.2).support, ∃ o, r.1.2 = .inr o)
    (Q : (HOut K ⊕ Oa) × (σ × (gksSplit I ns).State) →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    (hQ : ∀ r q,
      r ∈ (OracleAdv.run (ovTop I ns p) ((P.step true st.1 (.inr a)).toAdv Al) st.2).support →
      q ∈ (OracleAdv.run (ovTop I ns p') ((P.step true y.1.1 (.inr a)).toAdv Al)
        y.1.2.1.2).support →
      SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
      Q (r.1.2, (r.1.1, r.2)) (delivNextG I ns Hk imp kf y x q)) :
    Couples ((OracleAdv.run (ovTop I ns p) ((P.step true st.1 (.inr a)).toAdv Al) st.2).map
        fun x => (x.1.2, (x.1.1, x.2)))
      ((OracleAdv.run (ovTop I ns p') ((P.step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).map
        (delivNextG I ns Hk imp kf y x))
      (fun u v => (u.1 = v.1 ∧ v.2.1.2.2 = none ∧
        v.2.1.2.1.1 = (some () : Option (gksSplit I ns).Key) ∧ SEq u.2.1 v.2.1.1 ∧
        TRT I ns u.2.2 v.2.1.2.1.2) ∧ Q u v) := by
  refine couples_map₂ (couples_support hrun) _ _ _ fun r q hrq => ?_
  obtain ⟨⟨h1, h2, h3⟩, hr, hq⟩ := hrq
  refine ⟨?_, hQ r q hr hq h2 h1 h3⟩
  obtain ⟨e1, e2⟩ := delivNextG_fst I ns Hk imp kf y x q
  obtain ⟨o, ho⟩ := hadv r hr
  simp only [e1, e2]
  refine ⟨?_, by simp, by simp, h2, h3⟩
  rw [← h1, ho]
  rfl

/-- **The obligation at a completing event from two pointwise facts** (`splitGapKS_le_of_deliv`
of TLS, at every protocol). For an adversary event `a` that may complete the session `x`, with
the premises of the pairing lemmas (`hnd`, `hder`, `hK`, use-once `hP`), a coupling `hrun` of the
runs of the activation against two patched oracles from `SEq`- and `TRT`-related states, and
adversary outputs (`hadv`), the obligation `CoupleAtG` for `KRelX` with `GRel := TRT` holds when,
at every pair of related outcomes of the two runs, the flag is set or the keys of the left state
are those of the functionality and `Inv` holds after the step: for a session exposed in the copy
before the step with the table values of both runs fixed to the same `w` and any key `kf` of the
functionality (`hExp`), and otherwise with the left table values and the key of the functionality
equal to `w` and the copy unpatched (`hFresh`). -/
theorem coupleAtG_delivX (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns)
    (hpOf : ∀ w m, m ∉ ns → pOf w m = none) (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)] (a : Ea) (x : Inst) (hdel : Hk.deliverAt a = some x)
    (hP : ∀ s, ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true s (.inr a)).toAdv Al))
    (hrun : ∀ p p' : N → Option Sec, (∀ m, m ∉ ns → p m = none) → (∀ m, m ∉ ns → p' m = none) →
      ∀ s s' g g', SEq s s' → TRT I ns g g' →
        Couples (OracleAdv.run (ovTop I ns p) ((P.step true s (.inr a)).toAdv Al) g)
          (OracleAdv.run (ovTop I ns p') ((P.step true s' (.inr a)).toAdv Al) g')
          (fun r q => r.1.2 = q.1.2 ∧ SEq r.1.1 q.1.1 ∧ TRT I ns r.2 q.2))
    (hadv : ∀ (p : N → Option Sec) s g,
      ∀ r ∈ (OracleAdv.run (ovTop I ns p) ((P.step true s (.inr a)).toAdv Al) g).support,
        ∃ o, r.1.2 = .inr o)
    (hExp : ∀ st y, KRelX I ns Hk k SEq (TRT I ns) Inv st y →
      (∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al)
          st.2).support →
        q ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true y.1.1 (.inr a)).toAdv Al)
          y.1.2.1.2).support →
        SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
        bad y (.inr a) (delivNextG I ns Hk imp kf y x q) ∨
          (KeyEq Hk r.1.1 (delivNextG I ns Hk imp kf y x q).2.2 ∧
            Inv q.1.1 (delivNextG I ns Hk imp kf y x q).2.2))
    (hFresh : ∀ st y, KRelX I ns Hk k SEq (TRT I ns) Inv st y →
      ¬ (∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al)
          st.2).support →
        q ∈ (OracleAdv.run (ovTop I ns (fun _ => none)) ((P.step true y.1.1 (.inr a)).toAdv Al)
          y.1.2.1.2).support →
        SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
        bad y (.inr a) (delivNextG I ns Hk imp w y x q) ∨
          (KeyEq Hk r.1.1 (delivNextG I ns Hk imp w y x q).2.2 ∧
            Inv q.1.1 (delivNextG I ns Hk imp w y x q).2.2)) :
    CoupleAtG (KRelX I ns Hk k SEq (TRT I ns) Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad (.inr a) := by
  obtain rfl : k = () := rfl
  refine coupleAtG_of _ _ _ bad _ fun st y hR => ?_
  have hy : y.1.2.1.1 = some () := hR.base.key
  let Q : (HOut K ⊕ Oa) × (σ × (gksSplit I ns).State) →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop :=
    fun u v => bad y (.inr a) v ∨ (KeyEq Hk u.2.1 v.2.2 ∧ Inv v.2.1.1 v.2.2)
  have fin : ∀ u v, (u.1 = v.1 ∧ v.2.1.2.2 = none ∧
      v.2.1.2.1.1 = (some () : Option (gksSplit I ns).Key) ∧ SEq u.2.1 v.2.1.1 ∧
      TRT I ns u.2.2 v.2.1.2.1.2) ∧ Q u v →
      bad y (.inr a) v ∨ (u.1 = v.1 ∧ KRelX I ns Hk () SEq (TRT I ns) Inv u.2 v.2) := by
    rintro u v ⟨⟨d1, d2, d3, d4, d5⟩, hq | ⟨hk, hi⟩⟩
    · exact Or.inl hq
    · exact Or.inr ⟨d1, ⟨⟨d3, d2, d4, d5, hi⟩, hk⟩⟩
  have hQv : ∀ kf q, Inv q.1.1 (delivNextG I ns Hk imp kf y x q).2.2 →
      Inv (delivNextG I ns Hk imp kf y x q).2.1.1 (delivNextG I ns Hk imp kf y x q).2.2 :=
    fun kf q h => by rw [(delivNextG_fst I ns Hk imp kf y x q).2]; exact h
  by_cases hx : ∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr
  · refine Couples_mono_rel fin (couples_step_of_copyG I ns P Al Hk imp hnd hder pOf hK st y
      (.inr a) hy (hP st.1) (hP y.1.1) _ fun w => ?_)
    rw [PMF.map_bind]
    simp only [simCoreGW_deliv I ns P Al Hk imp pOf w _ y a x hdel]
    rw [← PMF.bind_const (PMF.uniformFintype K)
      ((OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al) st.2).map
        fun x => (x.1.2, (x.1.1, x.2)))]
    refine Couples_bind (Couples_same _) fun kf kf' hk => ?_
    obtain rfl : kf = kf' := hk
    exact couple_deliver_coreG I ns P Al Hk imp (pOf w) (pOf w) kf st y a x SEq
      (hrun _ _ (hpOf w) (hpOf w) _ _ _ _ hR.base.seq hR.base.game) (hadv _ _ _) Q
      fun r q hr hq h1 h2 h3 => by
        rcases hExp st y hR hx w kf r q hr hq h1 h2 h3 with hb | ⟨hk, hi⟩
        · exact Or.inl hb
        · exact Or.inr ⟨hk, hQv kf q hi⟩
  · refine Couples_mono_rel fin (couples_step_of_kfG I ns P Al Hk imp hnd hder pOf hK st y
      (.inr a) (hP st.1) _ fun w => ?_)
    rw [simCoreG_deliv I ns P Al Hk imp w y a x hdel hy]
    exact couple_deliver_coreG I ns P Al Hk imp (pOf w) (fun _ => none) w st y a x SEq
      (hrun _ _ (hpOf w) (fun _ _ => rfl) _ _ _ _ hR.base.seq hR.base.game) (hadv _ _ _) Q
      fun r q hr hq h1 h2 h3 => by
        rcases hFresh st y hR hx w r q hr hq h1 h2 h3 with hb | ⟨hk, hi⟩
        · exact Or.inl hb
        · exact Or.inr ⟨hk, hQv w q hi⟩

end Deliv

end CatCrypt.Crypto.AKE.KSGen

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Flag

/-!
# Generic key-schedule square: the table values of the key names drawn first

The early sampling of the vertical edge of the key-schedule square, at an arbitrary key-schedule
instance `I : KDInst N L SH SQ SA W A Hs Sec` and an arbitrary list `ns` of key names. The TLS
proof (`TLSSquareKSCouple`, sections Early to TopPatch) states the instance-level part at
`tlsInst π` and `appKeyNames`; here it is stated and proved for every instance, with the facts
that the TLS file proves by computation on `KSName` taken as premises (a key name is derived).

* `UsesOnce`, `run_usesOnce_true`, `run_early`: **early sampling of one coordinate.** A program
  that asks at most one query using a coordinate has, against an oracle, the distribution of the
  average of its runs against the oracle with the coordinate fixed.
* `simOracle_early_off`, `simOracle_early_on`: both hypotheses lift through a protocol whose
  programs use the coordinate once.
* `splitStep_set_patch`, `isumOracle_patch`: a registration of the split key package followed by
  a fresh table draw has the distribution of the registration; the same in an indexed sum.
* `KCmpG`, `nuI`, `ovI`, `ovI_none`, `ovI_off`, `ovI_on`: the indexed sum of the split copy
  `gksSplit I ns` with the table values of some key names fixed.
* `usesOnce_doXpd`, `usesOnce_doXtr`, `usesOnce_layer`, `usesOnce_outL`, `usesOnce_latch`: the
  layer registers a key of a derived name `m` only at the extract and expand steps of `m`.
* `ovTop`, `ovTop_none`, `ovTop_off`, `ovTop_on`: **the oracle of `gksSplit I ns` with fixed table
  values.** With no fixed value it is the oracle of the split game; fixing the value of a derived
  name `m` changes only the extract and expand steps of `m`; at those steps, the `I.u`-average over
  the fixed value of a key name `m ∈ ns` is the oracle with `m` free.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Pat)
open CatCrypt.GameLang
open scoped ENNReal

/-! ## Early sampling of one coordinate -/

section Early

variable {Q R β S V : Type}

/-- **A program uses a coordinate at most once**: along every path, at most one query `q` with
`ν q` is asked; the flag records whether one has been asked. -/
def UsesOnce (ν : Q → Bool) : Bool → OracleAdv Q R β → Prop
  | _, .ret _ => True
  | b, .rand _ k => ∀ x, UsesOnce ν b (k x)
  | b, .query q k => (ν q = true → b = false) ∧ ∀ a, UsesOnce ν (b || ν q) (k a)

/-- After the use of the coordinate, the run against a patched oracle is the run against the
oracle: the patched oracle differs only at the queries that use the coordinate. -/
theorem run_usesOnce_true (O : S → Q → PMF (R × S)) (Ov : V → S → Q → PMF (R × S))
    (ν : Q → Bool) (hoff : ∀ v s q, ν q = false → Ov v s q = O s q)
    (P : OracleAdv Q R β) (hP : UsesOnce ν true P) (v : V) (s : S) :
    OracleAdv.run (Ov v) P s = OracleAdv.run O P s := by
  induction P generalizing s with
  | ret a => rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    exact congrArg _ (funext fun x => ih x (hP x) s)
  | query q k ih =>
    have hν : ν q = false := by
      cases h : ν q
      · rfl
      · exact absurd (hP.1 h) (by simp)
    simp only [OracleAdv.run_query, hoff v s q hν]
    refine congrArg _ (funext fun x => ih x.1 ?_ x.2)
    simpa [hν] using hP.2 x.1

/-- **Early sampling of a coordinate.** Let `Ov v` be the oracle `O` with the coordinate
fixed to `v`: equal to `O` at the queries that do not use it, and averaging to `O` under
`u` at those that do. The run of a program that uses the coordinate at most once is the
`u`-average of its runs against `Ov v`. -/
theorem run_early (u : PMF V) (O : S → Q → PMF (R × S)) (Ov : V → S → Q → PMF (R × S))
    (ν : Q → Bool) (hoff : ∀ v s q, ν q = false → Ov v s q = O s q)
    (hon : ∀ s q, ν q = true → u.bind (fun v => Ov v s q) = O s q)
    (P : OracleAdv Q R β) (hP : UsesOnce ν false P) (s : S) :
    OracleAdv.run O P s = u.bind fun v => OracleAdv.run (Ov v) P s := by
  induction P generalizing s with
  | ret a => simp only [OracleAdv.run_ret, PMF.bind_const]
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    rw [PMF.bind_comm u p]
    exact congrArg _ (funext fun x => ih x (hP x) s)
  | query q k ih =>
    simp only [OracleAdv.run_query]
    cases hν : ν q
    · simp only [hoff _ s q hν]
      rw [PMF.bind_comm u (O s q)]
      refine congrArg _ (funext fun x => ih x.1 ?_ x.2)
      simpa [hν] using hP.2 x.1
    · have e : ∀ v, ((Ov v s q).bind fun x => OracleAdv.run (Ov v) (k x.1) x.2) =
          (Ov v s q).bind fun x => OracleAdv.run O (k x.1) x.2 := fun v =>
        congrArg _ (funext fun x =>
          run_usesOnce_true O Ov ν hoff (k x.1) (by simpa [hν] using hP.2 x.1) v x.2)
      simp only [e]
      rw [← PMF.bind_bind, hon s q hν]

end Early

section EarlyLift

variable {Q R β V : Type}

/-- A program followed by a return keeps the use of the coordinate. -/
theorem usesOnce_bind_ret {α : Type} (ν : Q → Bool) (P : OracleAdv Q R α) (f : α → β)
    (b : Bool) (h : UsesOnce ν b P) : UsesOnce ν b (P.bind fun x => .ret (f x)) := by
  induction P generalizing b with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x b (h x)
  | query q k ih => exact ⟨h.1, fun a => ih a _ (h.2 a)⟩

variable {Q' R' Su U : Type}

/-- The patched oracle under a protocol agrees with the oracle at the queries whose programs do
not use the coordinate. -/
theorem simOracle_early_off (impl : Su → Q → OracleAdv Q' R' (R × Su))
    (O : U → Q' → PMF (R' × U)) (Ov : V → U → Q' → PMF (R' × U)) (ν : Q' → Bool)
    (hoff : ∀ v s q, ν q = false → Ov v s q = O s q) (ν' : Q → Bool)
    (himpl : ∀ s q, UsesOnce ν (!ν' q) (impl s q)) :
    ∀ v s q, ν' q = false →
      OracleAdv.simOracle impl (Ov v) s q = OracleAdv.simOracle impl O s q := by
  intro v s q hq
  unfold OracleAdv.simOracle
  rw [run_usesOnce_true O Ov ν hoff (impl s.1 q) (by simpa [hq] using himpl s.1 q) v s.2]

/-- The patched oracle under a protocol averages to the oracle at the queries whose programs use
the coordinate once. -/
theorem simOracle_early_on (u : PMF V) (impl : Su → Q → OracleAdv Q' R' (R × Su))
    (O : U → Q' → PMF (R' × U)) (Ov : V → U → Q' → PMF (R' × U)) (ν : Q' → Bool)
    (hoff : ∀ v s q, ν q = false → Ov v s q = O s q)
    (hon : ∀ s q, ν q = true → u.bind (fun v => Ov v s q) = O s q) (ν' : Q → Bool)
    (himpl : ∀ s q, UsesOnce ν (!ν' q) (impl s q)) :
    ∀ s q, ν' q = true →
      u.bind (fun v => OracleAdv.simOracle impl (Ov v) s q) = OracleAdv.simOracle impl O s q := by
  intro s q hq
  unfold OracleAdv.simOracle
  rw [run_early u O Ov ν hoff hon (impl s.1 q) (by simpa [hq] using himpl s.1 q) s.2,
    PMF.map_bind]

/-- A query off the coordinate keeps the flag. -/
theorem usesOnce_query_off (ν : Q → Bool) (b : Bool) (q : Q) (k : R → OracleAdv Q R β)
    (hq : ν q = false) (hk : ∀ a, UsesOnce ν b (k a)) : UsesOnce ν b (.query q k) :=
  ⟨fun h => absurd (hq.symm.trans h) (by simp), fun a => by simpa [hq] using hk a⟩

/-- A query on the coordinate, from the unset flag, sets it. -/
theorem usesOnce_query_on (ν : Q → Bool) (q : Q) (k : R → OracleAdv Q R β) (hq : ν q = true)
    (hk : ∀ a, UsesOnce ν true (k a)) : UsesOnce ν false (.query q k) :=
  ⟨fun _ => rfl, fun a => by simpa [hq] using hk a⟩

/-- A program that uses the coordinate at most once from the set flag does from the unset one. -/
theorem UsesOnce.of_true {ν : Q → Bool} {P : OracleAdv Q R β} (h : UsesOnce ν true P) :
    UsesOnce ν false P := by
  induction P with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x (h x)
  | query q k ih =>
    refine ⟨fun _ => rfl, fun a => ?_⟩
    have hq : ν q = false := by
      cases e : ν q
      · rfl
      · exact absurd (h.1 e) (by simp)
    simpa [hq] using ih a (by simpa [hq] using h.2 a)

/-- **The latch forwards a query or answers without one.** -/
theorem usesOnce_latch {w : R → Option Bool} {dead : Bool → R} (ν : Q → Bool)
    (u : Option Bool) (q : Q) :
    UsesOnce ν (!ν q) ((latchProt w dead).impl u q) := by
  rcases u with _ | b
  · refine ⟨fun h => by simp [h], fun a => trivial⟩
  · trivial

end EarlyLift

/-! ## A fresh table draw after a registration -/

section Patch

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A second replacement of the honest key at a handle overrides the first. -/
theorem reTab_reTab (h : GH N SH A) (v v' : Sec) (σ : KPSt N L SH W A Hs Sec) :
    reTab h v (reTab h v' σ) = reTab h v σ := by
  unfold reTab
  congr 1
  funext g
  by_cases hg : g = h
  · subst hg
    simp only [Function.update_self, Option.map_map]
    congr 1
    funext x
    rcases x with ⟨y, _ | _⟩ <;> simp
  · simp [Function.update_of_ne hg]

/-- **The table draw of a registration in the split key package, drawn again afterwards**: a
registration followed by a fresh draw from `u₂` written at the handle, when it was new, has
the distribution of the registration. -/
theorem splitStep_set_patch (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (hon : Bool) (k : Sec) :
    splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl pat σ (.set h hon k) =
      (splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl pat σ (.set h hon k)).bind fun x =>
        u₂.map fun v => (x.1, if (σ.tab h).isNone then reTab h v x.2 else x.2) := by
  have hP : ∀ (v v' : Sec) (t : KPSt N L SH W A Hs Sec),
      (if (σ.tab h).isNone then reTab h v (if (σ.tab h).isNone then reTab h v' t else t) else
        (if (σ.tab h).isNone then reTab h v' t else t)) =
      (if (σ.tab h).isNone then reTab h v t else t) := by
    intro v v' t
    split_ifs <;> simp [reTab_reTab]
  simp only [splitStep, PMF.bind_bind, PMF.bind_map, Function.comp_def, hP]
  rw [PMF.bind_const]
  exact bind_map_comm _ _ _

end Patch

section IsumPatch

variable {V : Type}

/-- **A draw after the step of one component of an indexed sum**: when the step of the
component `i` at `q` is unchanged by a fresh draw from `u` written into its state by `P`,
the step of the indexed sum at `⟨i, q⟩` is unchanged by the same draw written into the state of
`i`. -/
theorem isumOracle_patch {ι : Type} [DecidableEq ι] {Q A : ι → Type}
    (K : (i : ι) → KeyedGame (Q i) (A i)) (s : isumState K) (i : ι) (q : Q i) (u : PMF V)
    (P : V → (K i).State → (K i).State)
    (hK : ∀ k, (K i).oracle k (s i).2 q =
      ((K i).oracle k (s i).2 q).bind fun x => u.map fun v => (x.1, P v x.2)) :
    isumOracle K s ⟨i, q⟩ = (isumOracle K s ⟨i, q⟩).bind fun x =>
      u.map fun v => (x.1, Function.update x.2 i ((x.2 i).1, P v (x.2 i).2)) := by
  unfold isumOracle lazyStep
  simp only [PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun k => ?_)
  conv_lhs => rw [hK k]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    Function.update_self, Function.update_idem]

end IsumPatch

/-! ## The split copy of an instance with fixed table values -/

section GenPatch

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- The components of the split copy `gksSplit I ns`. -/
noncomputable abbrev KCmpG : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) :=
  compF I (cfgIdeal I) (inList ns)

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- The queries of the indexed sum that register a key of the name `m`. -/
def nuI (m : N) : HQ N L SH SQ W A Hs Sec → Bool
  | ⟨.key m', .set _ _ _⟩ => decide (m' = m)
  | _ => false

/-- **The indexed sum of `gksSplit I ns` with fixed table values**: at a name `m` with
`p m = some v`, a registration writes `v` as the table value of a new honest handle in place of
its draw; the other queries are those of the indexed sum. -/
noncomputable def ovI (p : N → Option Sec) (s : isumState (KCmpG I ns)) :
    HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × isumState (KCmpG I ns))
  | ⟨.key m, .set h hon k⟩ =>
    match p m with
    | some v => (isumOracle (KCmpG I ns) s ⟨.key m, .set h hon k⟩).map fun x =>
        (x.1, Function.update x.2 (.key m) ((x.2 (.key m)).1,
          if ((s (.key m)).2.tab h).isNone then reTab h v (x.2 (.key m)).2 else (x.2 (.key m)).2))
    | none => isumOracle (KCmpG I ns) s ⟨.key m, .set h hon k⟩
  | d => isumOracle (KCmpG I ns) s d

/-- With no fixed value the oracle is that of the indexed sum. -/
theorem ovI_none : ovI I ns (fun _ => none) = isumOracle (KCmpG I ns) := by
  funext s d
  rcases d with ⟨i, q⟩
  rcases i with _ | n | n <;> cases q <;> rfl

/-- Fixing the value of `m` changes no query that does not register a key of `m`. -/
theorem ovI_off (p : N → Option Sec) (m : N) (v : Sec) (s : isumState (KCmpG I ns))
    (d : HQ N L SH SQ W A Hs Sec) (hd : nuI m d = false) :
    ovI I ns (Function.update p m (some v)) s d = ovI I ns p s d := by
  rcases d with ⟨i, q⟩
  rcases i with _ | n | n <;> cases q <;> try rfl
  have hn : n ≠ m := by simpa [nuI] using hd
  simp only [ovI, Function.update_of_ne hn]

/-- **The value of `m` drawn first**: at a registration of a key of a key name `m`, the oracle
with the value of `m` fixed to a draw from `I.u` is the oracle with `m` free. -/
theorem ovI_on (p : N → Option Sec) (m : N) (hp : p m = none) (hm : m ∈ ns)
    (s : isumState (KCmpG I ns)) (d : HQ N L SH SQ W A Hs Sec) (hd : nuI m d = true) :
    I.u.bind (fun v => ovI I ns (Function.update p m (some v)) s d) = ovI I ns p s d := by
  rcases d with ⟨i, q⟩
  rcases i with _ | n | n <;> cases q <;>
    simp only [nuI, decide_eq_true_eq, Bool.false_eq_true] at hd
  subst hd
  rename_i h hon k
  simp only [ovI, Function.update_self, hp]
  rw [bind_map_comm]
  have hsp : inList ns n = true := by simpa [inList] using hm
  refine (isumOracle_patch (KCmpG I ns) s (.key n) (.set h hon k) I.u
    (fun v σ => if ((s (.key n)).2.tab h).isNone then reTab h v σ else σ) fun _ => ?_).symm
  simp only [KCmpG, compF, kpF, hsp, ite_true]
  exact splitStep_set_patch _ _ _ _ _ _ _ _ _ _

end GenPatch

/-! ## The layer registers a key of a name only at its own steps -/

section GenLayer

variable {N L SH SQ SA W A Hs Sec : Type}

/-- The queries of the key-schedule game whose layer program may register a key of `m`: the
extract and expand steps of `m`. -/
def nuL [DecidableEq N] (m : N) : HQ N L SH SQ W A Hs Sec → Bool
  | ⟨.key n, .xtr _ _⟩ => decide (n = m)
  | ⟨.key n, .xpd _ _⟩ => decide (n = m)
  | _ => false

variable [DecidableEq N]

/-- A registration of a key of `n`, answered and returned. -/
theorem usesOnce_set (m n : N) (h : GH N SH A) (hon : Bool) (v : Sec) :
    UsesOnce (nuI (L := L) (SQ := SQ) (W := W) (Hs := Hs) m) (!decide (n = m))
      (.query (⟨Ix.key n, CQ.set h hon v⟩ : HQ N L SH SQ W A Hs Sec) fun a =>
        (.ret ((), a) : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)
          (Unit × HA N SH SA A Hs Sec))) := by
  refine ⟨fun hq => ?_, fun _ => trivial⟩
  have hnm : n = m := of_decide_eq_true hq
  simp [hnm]

variable [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec]

/-- **The expand step of `n` registers a key of `n` only.** -/
theorem usesOnce_doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (m n : N)
    (h : GH N SH A) (a : A) : UsesOnce (nuI m) (!decide (n = m)) (doXpd I n h a) := by
  simp only [doXpd, hasK, digK, evalK, setK, fwd, refuse]
  repeat' (first
    | trivial
    | exact usesOnce_set m n _ _ _
    | (refine usesOnce_query_off _ _ _ _ rfl fun _ => ?_)
    | split)

/-- **The extract step of `n` registers a key of `n` only.** -/
theorem usesOnce_doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (m n : N)
    (h₁ h₂ : GH N SH A) : UsesOnce (nuI m) (!decide (n = m)) (doXtr I n h₁ h₂) := by
  simp only [doXtr, getK, evalK, setK, fwd, refuse]
  repeat' (first
    | trivial
    | exact usesOnce_set m n _ _ _
    | (refine usesOnce_query_off _ _ _ _ rfl fun _ => ?_)
    | split)

/-- **The layer registers a key of `m` only at the extract and expand steps of `m`**, when
`m` is derived (a direct registration of `m` is refused). -/
theorem usesOnce_layer (I : KDInst N L SH SQ SA W A Hs Sec) (m : N)
    (hder : I.G.derived m = true) (u : Unit) (q : HQ N L SH SQ W A Hs Sec) :
    UsesOnce (nuI m) (!nuL m q) ((layer I allN).impl u q) := by
  refine usesOnce_bind_ret _ _ _ _ ?_
  rcases q with ⟨i, cq⟩
  rcases i with _ | n | n <;> cases cq <;>
    simp only [layer, allN, Bool.true_and, ite_true, nuL, fwd, refuse] <;>
    try first
    | exact usesOnce_doXtr I m n _ _
    | exact usesOnce_doXpd I m n _ _
    | exact usesOnce_query_off _ _ _ _ rfl fun _ => trivial
  by_cases hn : n = m
  · subst hn
    simp only [hder, ite_true]
    trivial
  · split_ifs
    · trivial
    · exact usesOnce_query_off _ _ _ _ (by simp [nuI, hn]) fun _ => trivial

/-- **The adversary's interface forwards a query or refuses it.** -/
theorem usesOnce_outL (I : KDInst N L SH SQ SA W A Hs Sec) (m : N) (u : Unit)
    (q : HQ N L SH SQ W A Hs Sec) : UsesOnce (nuL m) (!nuL m q) ((outL I).impl u q) := by
  refine usesOnce_bind_ret _ _ _ _ ?_
  simp only [outL, fwd, refuse]
  split <;> (try split_ifs) <;> first | trivial | exact ⟨fun h => by simp [h], fun _ => trivial⟩

end GenLayer

/-! ## The oracle of the split copy with fixed table values -/

section GenTop

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- **The oracle of `gksSplit I ns` with fixed table values** at the names `m` with
`p m = some v`: the patched indexed sum under the latch, the layer and the adversary's
interface. -/
noncomputable def ovTop (p : N → Option Sec) :
    (gksSplit I ns).State → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × (gksSplit I ns).State) :=
  OracleAdv.simOracle (outL I).impl (OracleAdv.simOracle (layer I allN).impl
    (OracleAdv.simOracle (latchProt endA deadA).impl (ovI I ns p)))

/-- With no fixed value it is the oracle of `gksSplit I ns`. -/
theorem ovTop_none : ovTop I ns (fun _ => none) = (gksSplit I ns).oracle () := by
  rw [ovTop, ovI_none]
  rfl

variable (p : N → Option Sec) (m : N)

/-- Fixing the value of a derived name `m` changes no query other than the extract and expand
steps of `m`. -/
theorem ovTop_off (hder : I.G.derived m = true) (v : Sec) (s : (gksSplit I ns).State)
    (q : HQ N L SH SQ W A Hs Sec) (hq : nuL m q = false) :
    ovTop I ns (Function.update p m (some v)) s q = ovTop I ns p s q := by
  have h0 := fun v s d hd => ovI_off I ns p m v s d hd
  have h1 := simOracle_early_off (latchProt endA deadA).impl (ovI I ns p)
    (fun v => ovI I ns (Function.update p m (some v))) (nuI m) h0 (nuI m)
    (fun u q => usesOnce_latch (nuI m) u q)
  have h2 := simOracle_early_off (layer I allN).impl _ _ (nuI m) h1 (nuL m)
    (fun u q => usesOnce_layer I m hder u q)
  exact simOracle_early_off (outL I).impl _ _ (nuL m) h2 (nuL m)
    (fun u q => usesOnce_outL I m u q) v s q hq

/-- **The table value of a key name `m` drawn at the start**: at the extract and expand steps of
`m`, the `I.u`-average of the oracle with the value of `m` fixed is the oracle with `m` free. -/
theorem ovTop_on (hp : p m = none) (hm : m ∈ ns) (hder : I.G.derived m = true)
    (s : (gksSplit I ns).State) (q : HQ N L SH SQ W A Hs Sec) (hq : nuL m q = true) :
    I.u.bind (fun v => ovTop I ns (Function.update p m (some v)) s q) = ovTop I ns p s q := by
  have h0 := fun v s d hd => ovI_off I ns p m v s d hd
  have h0' := fun s d hd => ovI_on I ns p m hp hm s d hd
  have h1 := simOracle_early_off (latchProt endA deadA).impl (ovI I ns p)
    (fun v => ovI I ns (Function.update p m (some v))) (nuI m) h0 (nuI m)
    (fun u q => usesOnce_latch (nuI m) u q)
  have h1' := simOracle_early_on I.u (latchProt endA deadA).impl (ovI I ns p)
    (fun v => ovI I ns (Function.update p m (some v))) (nuI m) h0 h0' (nuI m)
    (fun u q => usesOnce_latch (nuI m) u q)
  have h2 := simOracle_early_off (layer I allN).impl _ _ (nuI m) h1 (nuL m)
    (fun u q => usesOnce_layer I m hder u q)
  have h2' := simOracle_early_on I.u (layer I allN).impl _ _ (nuI m) h1 h1' (nuL m)
    (fun u q => usesOnce_layer I m hder u q)
  exact simOracle_early_on I.u (outL I).impl _ _ (nuL m) h2 h2' (nuL m)
    (fun u q => usesOnce_outL I m u q) s q hq

end GenTop

/-! ## Every key name drawn first -/

section GenAll

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- **The fixed table values of the names `ms` drawn from `u`**, one after the other, on top of
the fixed values `p`. -/
noncomputable def patchDist (u : PMF Sec) (p : N → Option Sec) : List N → PMF (N → Option Sec)
  | [] => PMF.pure p
  | m :: ms => u.bind fun v => patchDist u (Function.update p m (some v)) ms

/-- **The table values of a list of key names drawn first.** For distinct derived key names
`ms` without a fixed value, the run of a program that asks the extract and expand steps of each
of them at most once, against the copy with the fixed values `p`, is the average over the values
of `ms` drawn from `I.u` of its runs with these values fixed as well. The TLS instance is
`run_ksCopy_early` at the four application names. -/
theorem run_ovTop_early_list {β : Type} (P : OracleAdv (HQ N L SH SQ W A Hs Sec)
    (HA N SH SA A Hs Sec) β) (s : (gksSplit I ns).State) :
    ∀ (ms : List N) (p : N → Option Sec), ms.Nodup → (∀ m ∈ ms, m ∈ ns) →
      (∀ m ∈ ms, I.G.derived m = true) → (∀ m ∈ ms, p m = none) →
      (∀ m ∈ ms, UsesOnce (nuL m) false P) →
      OracleAdv.run (ovTop I ns p) P s =
        (patchDist I.u p ms).bind fun p' => OracleAdv.run (ovTop I ns p') P s
  | [], p, _, _, _, _, _ => by simp only [patchDist, PMF.pure_bind]
  | m :: ms, p, hnd, hin, hder, hp, hP => by
    have hm := List.mem_cons_self (a := m) (l := ms)
    rw [run_early I.u (ovTop I ns p) (fun v => ovTop I ns (Function.update p m (some v)))
      (nuL m) (fun v s q hq => ovTop_off I ns p m (hder m hm) v s q hq)
      (fun s q hq => ovTop_on I ns p m (hp m hm) (hin m hm) (hder m hm) s q hq) P (hP m hm) s]
    simp only [patchDist, PMF.bind_bind]
    refine congrArg _ (funext fun v => ?_)
    obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
    refine run_ovTop_early_list P s ms _ hnd' (fun m' h => hin m' (List.mem_cons_of_mem _ h))
      (fun m' h => hder m' (List.mem_cons_of_mem _ h)) (fun m' h => ?_)
      (fun m' h => hP m' (List.mem_cons_of_mem _ h))
    have hne : m' ≠ m := fun e => hnm (e ▸ h)
    rw [Function.update_of_ne hne]
    exact hp m' (List.mem_cons_of_mem _ h)

/-- **Every key name of the split copy drawn first**: the run of a program that asks the extract
and expand steps of each key name at most once, against `gksSplit I ns`, is the average over the
table values of the key names, drawn from `I.u` in the order of `ns`, of its runs against the
copy with these values fixed. -/
theorem run_split_early {β : Type} (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) β)
    (hP : ∀ m ∈ ns, UsesOnce (nuL m) false P) (s : (gksSplit I ns).State) :
    OracleAdv.run ((gksSplit I ns).oracle ()) P s =
      (patchDist I.u (fun _ => none) ns).bind fun p' => OracleAdv.run (ovTop I ns p') P s := by
  rw [← ovTop_none]
  exact run_ovTop_early_list I ns P s ns _ hnd (fun _ h => h) hder (fun _ _ => rfl) hP

end GenAll

end CatCrypt.Crypto.AKE.KSGen

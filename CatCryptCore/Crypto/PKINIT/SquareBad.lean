/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareSlot
public import CatCryptCore.Crypto.OracleAdversaryStateMap

/-!
# PKINIT against the key-exchange functionality: the bad events of the slot worlds

The bad event `SlotBadT` of the slot world `pkinitSlotGame` and of the simulated slot world
`pkinitSlotSimGame` of `SquareSlot.lean`, for PKINIT over a group `G` (`pkinitDHAlg G A₀`) with
the key derivation of RFC 8636, is bounded by the gap Diffie–Hellman advantage of an explicit
reduction plus `n (n + 1) / |S|` for an adversary with at most `n` queries.

**The world of the reduction.** On the challenge `(X, Y) = (g^a, g^b)` with the decision oracle
`O`, the reduction runs the protocol with every client share `X · g^u` for a drawn offset `u`
(recorded in `offs`) and every KDC share `Y · g^y` for an offset `y` drawn before the step and
recorded in `koffs`. A key derivation of a session is the symbolic input `(inr (U, V), oi)` of
the client share `U` named in its AS-REQ bytes and the KDC share `V`, standing for the DH value
`V^{dlog U}`; a query of the adversary is a known input `(inl Z, oi)`. Equality of symbolic inputs
is decided with `O` (`sEq`): a known value `Z` against a pair is the triple `(U, V, Z)`, two pairs
with the same first share are the triple `(U, V · V'^{-1}, g^0)`. The comparison is exact when the
OtherInfo of each pair names an AS-REQ whose AuthPack carries its first share (`EntOK`), since
equal OtherInfo then gives equal first shares under `ReqInj` and `ShareInj` (`compat_of_entOK`).
Under the map `redPhi`, which adds `a` to the client offsets and interprets the symbolic inputs
(`interpT`), a step of the world of the reduction is the step of the slot world (`redO_map`), on
the states of the invariant `RInv`.

**The bad event.** A transition `SlotBadT` is a query at a slot (`KHit`), a collision of a KDC
slot (`KColl`) or a collision of a client slot (`CHit`) (`slotBad_split`). A slot is at a pair of
a client share `g^a · g^u` and a KDC share `g^b · g^y` with recorded offsets, so a known value
equal to its DH value gives `g^{ab}` (`rGood_of_known`): a query at a slot puts such a value into
the table (`khit_good`), and a client slot drawn at an input that the table holds meets such a
value, since the pairs of the table are derived by exposed sessions (`chit_good`). A collision of
a KDC slot needs the KDC secret drawn at the step to hit one of the entries, or a zero client
offset; at the zero challenge exponents each step makes it with probability at most the number of
entries over `|S|` (`kdc_coll_le`, `step_coll_le`).

## Main definitions

* `SInp`, `pdh`, `sval`, `sEq`, `slook`: symbolic inputs of the key derivation and their equality
  by the decision oracle.
* `RKdf`, `rKDF`, `redAdv`, `redO`: the world of the reduction.
* `PRStT.remap`, `redPhi`: the map of a state of the reduction to a slotted state.
* `RInv`: the invariant of the world of the reduction.
* `pkinitGdhRed`, `pkinitGdhRedSim`: the gap Diffie–Hellman reductions against the slot world and
  the simulated slot world.
* `redSimCore`, `redSimO`: the simulated world of the reduction.

## Main results

* `redO_map`, `redSimO_map`: the worlds of the reduction stand for the slot worlds.
* `xhit_le_gapDH`, `xhitS_le_gapDH`: the queries at a slot and the collisions of a client slot
  under gap Diffie–Hellman.
* `kColl_le`, `kCollS_le`: the collisions of a KDC slot.
* `slotBadProb_le_gapDH`, `slotSimBadProb_le_gapDH`: the bad events of the two slot worlds.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.X3DHSquareGDH (gapDHDef ddhOracle_pub cdh_pub)
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open scoped ENNReal

/-! ## Symbolic inputs -/

section Sym

variable {S W M Sec : Type} [Field S] (G : DHGroup S W)

/-- A symbolic input of the key derivation: `(inl Z, oi)` stands for the input with the known DH
value `Z` and the OtherInfo `oi`, and `(inr (U, V), oi)` for the input with the DH value
`V^{dlog U}` of the shares `U` and `V`. -/
abbrev SInp (W M : Type) := (W ⊕ (W × W)) × Option M

/-- The DH value of the shares `U` and `V`: `V^{dlog U}`. -/
def pdh (U V : W) : W := G.exp V (G.dlog U)

/-- The input a symbolic input stands for. -/
def sval (j : SInp W M) : KInp W M := ⟨j.1.elim id fun p => pdh G p.1 p.2, j.2⟩

/-- A symbolic table entry with its value. -/
def svalE (p : SInp W M × Sec) : KInp W M × Sec := (sval G p.1, p.2)

/-- A known input as a symbolic input. -/
def sconst (i : KInp W M) : SInp W M := (.inl i.z, i.oi)

/-- The value of a known input (an unfolding lemma of `sval`). -/
theorem sval_sconst (i : KInp W M) : sval G (sconst i) = i := rfl

/-- The DH value of a public value and a share. -/
theorem pdh_pub (s : S) (V : W) : pdh G (G.pub s) V = G.exp V s := by
  simp only [pdh, DHGroup.dlog_pub]

variable [DecidableEq W] [DecidableEq M] (O : W → W → W → Bool)

/-- **The equality of two symbolic inputs**, decided with the decision oracle `O`: equal
OtherInfo, and for two known values their equality, for a known value `Z` and a pair `(U, V)` the
triple `(U, V, Z)`, for two pairs with the same first share `U` the triple
`(U, V · V'^{-1}, g^0)`; two pairs with different first shares are unequal. -/
def sEq (j j' : SInp W M) : Bool :=
  decide (j.2 = j'.2) &&
    match j.1, j'.1 with
    | .inl Z, .inl Z' => decide (Z = Z')
    | .inl Z, .inr p => O p.1 p.2 Z
    | .inr p, .inl Z => O p.1 p.2 Z
    | .inr p, .inr p' => decide (p.1 = p'.1) && O p.1 (G.mul p.2 (G.exp p'.2 (-1))) (G.pub 0)

/-- The lookup of a symbolic input in a symbolic table. -/
def slook {K : Type} (j : SInp W M) : List (SInp W M × K) → Option K
  | [] => none
  | p :: tb => if sEq G O j p.1 then some p.2 else slook j tb

/-- Two symbolic inputs are **comparable**: when they have the same OtherInfo and are both pairs,
their first shares agree. -/
def Compat (j j' : SInp W M) : Prop :=
  j.2 = j'.2 → ∀ p p', j.1 = .inr p → j'.1 = .inr p' → p.1 = p'.1

omit [DecidableEq W] [DecidableEq M] in
/-- A known input is comparable with every symbolic input. -/
theorem compat_sconst (i : KInp W M) (j : SInp W M) : Compat (sconst i) j := by
  intro _ p _ hp
  cases hp

/-- **Correctness of the symbolic equality** of comparable inputs with the decision oracle of the
group. -/
theorem sEq_ddh [Fintype S] [SampleableType W] (j j' : SInp W M) (h : Compat j j') :
    sEq G (ddhOracle (gapDHDef G)) j j' = decide (sval G j = sval G j') := by
  obtain ⟨e, o⟩ := j
  obtain ⟨e', o'⟩ := j'
  by_cases ho : o = o'
  · subst ho
    rcases e with Z | ⟨U, V⟩ <;> rcases e' with Z' | ⟨U', V'⟩
    · simp [sEq, sval]
    · simp only [sEq, sval, ddhOracle, gapDHDef, pdh, decide_true, Bool.true_and,
        Sum.elim_inl, Sum.elim_inr, id, KInp.mk.injEq, and_true]
      exact decide_eq_decide.mpr Iff.rfl
    · simp only [sEq, sval, ddhOracle, gapDHDef, pdh, decide_true, Bool.true_and,
        Sum.elim_inl, Sum.elim_inr, id, KInp.mk.injEq, and_true]
      exact decide_eq_decide.mpr eq_comm
    · obtain rfl : U = U' := h rfl _ _ rfl rfl
      simp only [sEq, sval, ddhOracle, gapDHDef, pdh, decide_true, Bool.true_and,
        Sum.elim_inr, KInp.mk.injEq, and_true]
      refine decide_eq_decide.mpr ?_
      simp only [G.exp_eq, G.mul_eq, DHGroup.dlog_pub, G.pub.injective.eq_iff]
      constructor <;> intro h' <;> linear_combination -h'
  · simp [sEq, sval, ho]

/-- **Correctness of the symbolic lookup** of an input comparable with every entry. -/
theorem slook_ddh [Fintype S] [SampleableType W] {K : Type} (j : SInp W M)
    (tb : List (SInp W M × K)) (h : ∀ p ∈ tb, Compat j p.1) :
    slook G (ddhOracle (gapDHDef G)) j tb =
      (tb.map fun p => (sval G p.1, p.2)).lookup (sval G j) := by
  induction tb with
  | nil => rfl
  | cons p tb ih =>
    rw [slook, sEq_ddh G _ _ (h p List.mem_cons_self),
      ih fun q hq => h q (List.mem_cons_of_mem _ hq), List.map_cons, List.lookup]
    by_cases h' : sval G j = sval G p.1
    · simp [h']
    · simp [h', beq_false_of_ne h']

variable [Fintype Sec] [Nonempty Sec]

/-- The lazily sampled key derivation on a symbolic table. -/
noncomputable def sroAt (tb : List (SInp W M × Sec)) (j : SInp W M) :
    PMF (Sec × List (SInp W M × Sec)) :=
  match slook G O j tb with
  | some k => PMF.pure (k, tb)
  | none => (PMF.uniformFintype Sec).map fun k => (k, (j, k) :: tb)

/-- **Correctness of the symbolic key derivation** at an input comparable with every entry: its
image is the key derivation at the values. -/
theorem sroAt_ddh [Fintype S] [SampleableType W] (tb : List (SInp W M × Sec)) (j : SInp W M)
    (h : ∀ p ∈ tb, Compat j p.1) :
    (sroAt G (ddhOracle (gapDHDef G)) tb j).map (fun p => (p.1, p.2.map (svalE G))) =
      roAt (tb.map (svalE G)) (sval G j) := by
  unfold sroAt roAt
  rw [slook_ddh G j tb h]
  change PMF.map _ (match (tb.map (svalE G)).lookup (sval G j) with
    | some k => PMF.pure (k, tb)
    | none => (PMF.uniformFintype Sec).map fun k => (k, (j, k) :: tb)) = _
  rcases (tb.map (svalE G)).lookup (sval G j) with _ | k
  · simp only [PMF.map_comp]
    rfl
  · simp only [PMF.pure_map]

end Sym

/-! ## The key derivation of the world of the reduction -/

section RKdf

variable {S W M Sec : Type} [Field S] (G : DHGroup S W)

/-- The key-derivation state of the world of the reduction: the symbolic table, the symbolic
slots with their keys, and the offsets `y` of the KDC shares `Y · g^y`. -/
structure RKdf (S W M Sec : Type) where
  /-- The symbolic table. -/
  tab : List (SInp W M × Sec)
  /-- The symbolic slots. -/
  slots : List (SInp W M × Sec)
  /-- The offsets of the KDC shares. -/
  koffs : List S

/-- **The slotted state a state of the reduction stands for.** -/
def interpT (t : RKdf S W M Sec) : SlotT W M Sec :=
  (t.tab.map (svalE G), t.slots.map (svalE G))

/-- The kind of a key derivation in the world of the reduction, with the mode of the slot world:
a known input; a client session at the shares `(U, V)` with its own share `U`, which the step
passes as the DH value, and the received share `V`; a KDC session at the shares `(U, V)` with the
received share `U` and its own share `V`. -/
inductive RMode (W : Type) where
  /-- A known input. -/
  | plain
  /-- A client session that received `V`. -/
  | cli (m : SlotMode) (V : W)
  /-- A KDC session that received `U`, with the share `V`. -/
  | kdc (m : SlotMode) (U V : W)

/-- The symbolic input of a key derivation of the kind `m` at the input `i`. -/
def RMode.ent : RMode W → KInp W M → SInp W M
  | .plain, i => sconst i
  | .cli _ V, i => (.inr (i.z, V), i.oi)
  | .kdc _ U V, i => (.inr (U, V), i.oi)

/-- The mode of the slot world of a key derivation of the kind `m`. -/
def RMode.mode : RMode W → SlotMode
  | .plain => .read
  | .cli m _ => m
  | .kdc m _ _ => m

variable [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] (O : W → W → W → Bool)

/-- The key at a symbolic input: the slot at it, or the symbolic table. -/
noncomputable def sDerive (t : RKdf S W M Sec) (j : SInp W M) : PMF (Sec × RKdf S W M Sec) :=
  match slook G O j t.slots with
  | some k => PMF.pure (k, t)
  | none => (sroAt G O t.tab j).map fun (p : Sec × List (SInp W M × Sec)) =>
      (p.1, { t with tab := p.2 })

/-- A new symbolic slot at `j`. -/
noncomputable def sDraw (t : RKdf S W M Sec) (j : SInp W M) : PMF (Sec × RKdf S W M Sec) :=
  (PMF.uniformFintype Sec).map fun k => (k, { t with slots := (j, k) :: t.slots })

/-- The symbolic slot at `j`, or a new one. -/
noncomputable def sFind (t : RKdf S W M Sec) (j : SInp W M) : PMF (Sec × RKdf S W M Sec) :=
  match slook G O j t.slots with
  | some k => PMF.pure (k, t)
  | none => sDraw t j

/-- The key derivation of the mode `m` at a symbolic input. -/
noncomputable def rDerive (m : SlotMode) (t : RKdf S W M Sec) (j : SInp W M) :
    PMF (Sec × RKdf S W M Sec) :=
  match m with
  | .read => sDerive G O t j
  | .draw => sDraw t j
  | .find => sFind G O t j

/-- **The key derivation of the world of the reduction** of the kind `m`. -/
noncomputable def rKDF (m : RMode W) : KDFOp (RKdf S W M Sec) (KInp W M) Sec where
  init := ⟨[], [], []⟩
  start t _ := PMF.pure t
  derive t _ i := rDerive G O m.mode t (m.ent i)
  query t i := (sroAt G O t.tab (sconst i)).map fun p => (p.1, { t with tab := p.2 })

/-- **The symbolic key derivation of a session** keeps the KDC offsets, the entries and the
slots, adds to the table only its input and only in the mode `read`, and adds a slot only at its
input and only in another mode. -/
theorem rDerive_support (m : SlotMode) (u : RKdf S W M Sec) (j : SInp W M) :
    ∀ q ∈ (rDerive G O m u j).support, q.2.koffs = u.koffs ∧
      (∀ p ∈ u.tab, p ∈ q.2.tab) ∧ (∀ p ∈ u.slots, p ∈ q.2.slots) ∧
      (∀ p ∈ q.2.tab, p ∈ u.tab ∨ (m = .read ∧ p.1 = j)) ∧
      (∀ p ∈ q.2.slots, p ∈ u.slots ∨ (m ≠ .read ∧ p.1 = j)) := by
  have hdraw : ∀ q ∈ (sDraw u j).support, q.2.koffs = u.koffs ∧ q.2.tab = u.tab ∧
      (∀ p ∈ u.slots, p ∈ q.2.slots) ∧ ∀ p ∈ q.2.slots, p ∈ u.slots ∨ p.1 = j := by
    intro q hq
    rw [sDraw, PMF.support_map] at hq
    obtain ⟨k, -, rfl⟩ := hq
    refine ⟨rfl, rfl, fun p hp => List.mem_cons_of_mem _ hp, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Or.inr rfl
    · exact Or.inl hp
  intro q hq
  cases m
  · change q ∈ (sDerive G O u j).support at hq
    unfold sDerive at hq
    split at hq
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨rfl, fun p h => h, fun p h => h, fun p h => Or.inl h, fun p h => Or.inl h⟩
    · rw [PMF.support_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      unfold sroAt at hp
      split at hp
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨rfl, fun p h => h, fun p h => h, fun p h => Or.inl h, fun p h => Or.inl h⟩
      · rw [PMF.support_map] at hp
        obtain ⟨k, -, rfl⟩ := hp
        refine ⟨rfl, fun p h => List.mem_cons_of_mem _ h, fun p h => h, fun e he => ?_,
          fun p h => Or.inl h⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl he
  · obtain ⟨h1, h2, h3, h4⟩ := hdraw q hq
    exact ⟨h1, fun p h => by rw [h2]; exact h, h3, fun p h => Or.inl (by rw [← h2]; exact h),
      fun p h => (h4 p h).imp id fun h => ⟨by decide, h⟩⟩
  · change q ∈ (sFind G O u j).support at hq
    unfold sFind at hq
    split at hq
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨rfl, fun p h => h, fun p h => h, fun p h => Or.inl h, fun p h => Or.inl h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hdraw q hq
      exact ⟨h1, fun p h => by rw [h2]; exact h, h3, fun p h => Or.inl (by rw [← h2]; exact h),
        fun p h => (h4 p h).imp id fun h => ⟨by decide, h⟩⟩

/-- **A query of the world of the reduction** keeps the KDC offsets and the slots, and adds to
the table at most the known input. -/
theorem rKDF_query_support (m : RMode W) (u : RKdf S W M Sec) (i : KInp W M) :
    ∀ q ∈ ((rKDF G O m).query u i).support, q.2.koffs = u.koffs ∧ q.2.slots = u.slots ∧
      (∀ p ∈ u.tab, p ∈ q.2.tab) ∧ ∀ p ∈ q.2.tab, p ∈ u.tab ∨ p.1 = sconst i := by
  intro q hq
  change q ∈ ((sroAt G O u.tab (sconst i)).map _).support at hq
  rw [PMF.support_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  unfold sroAt at hp
  split at hp
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, rfl, fun p h => h, fun p h => Or.inl h⟩
  · rw [PMF.support_map] at hp
    obtain ⟨k, -, rfl⟩ := hp
    refine ⟨rfl, rfl, fun p h => List.mem_cons_of_mem _ h, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · exact Or.inl he

variable [Fintype S] [SampleableType W]

/-- **Correctness of the symbolic key derivation of a session** at an input comparable with every
entry and every slot. -/
theorem rDerive_ddh (m : SlotMode) (t : RKdf S W M Sec) (x : Inst) (j : SInp W M)
    (h : ∀ p ∈ t.tab ++ t.slots, Compat j p.1) :
    (rDerive G (ddhOracle (gapDHDef G)) m t j).map (Prod.map id (interpT G)) =
      (slotKDF m).derive (interpT G t) x (sval G j) := by
  have hs : ∀ p ∈ t.slots, Compat j p.1 := fun p hp => h p (List.mem_append_right _ hp)
  have ht : ∀ p ∈ t.tab, Compat j p.1 := fun p hp => h p (List.mem_append_left _ hp)
  have hl : slook G (ddhOracle (gapDHDef G)) j t.slots =
      (t.slots.map (svalE G)).lookup (sval G j) :=
    slook_ddh G j t.slots hs
  cases m
  · change PMF.map _ (sDerive G _ t j) = slotDerive (interpT G t) (sval G j)
    unfold sDerive slotDerive
    rw [hl]
    change PMF.map _ (match (t.slots.map (svalE G)).lookup (sval G j) with
      | some k => PMF.pure (k, t)
      | none => (sroAt G (ddhOracle (gapDHDef G)) t.tab j).map
          fun (p : Sec × List (SInp W M × Sec)) => (p.1, { t with tab := p.2 })) =
      match (t.slots.map (svalE G)).lookup (sval G j) with
      | some k => PMF.pure (k, interpT G t)
      | none => (roAt (t.tab.map (svalE G)) (sval G j)).map
          fun (p : Sec × List (KInp W M × Sec)) => (p.1, p.2, t.slots.map (svalE G))
    rcases (t.slots.map (svalE G)).lookup (sval G j) with _ | k
    · rw [← sroAt_ddh G t.tab j ht, PMF.map_comp, PMF.map_comp]
      rfl
    · rw [PMF.pure_map]
      rfl
  · change PMF.map _ (sDraw t j) = slotDraw (interpT G t) (sval G j)
    unfold sDraw slotDraw
    rw [PMF.map_comp]
    rfl
  · change PMF.map _ (sFind G _ t j) = slotFind (interpT G t) (sval G j)
    unfold sFind slotFind
    rw [hl]
    change PMF.map _ (match (t.slots.map (svalE G)).lookup (sval G j) with
      | some k => PMF.pure (k, t)
      | none => sDraw t j) =
      match (t.slots.map (svalE G)).lookup (sval G j) with
      | some k => PMF.pure (k, interpT G t)
      | none => slotDraw (interpT G t) (sval G j)
    rcases (t.slots.map (svalE G)).lookup (sval G j) with _ | k
    · unfold sDraw slotDraw
      rw [PMF.map_comp]
      rfl
    · rw [PMF.pure_map]
      rfl

/-- **Correctness of the queries** of the world of the reduction. -/
theorem rKDF_query_ddh (m : RMode W) (m' : SlotMode) (t : RKdf S W M Sec) (i : KInp W M) :
    ((rKDF G (ddhOracle (gapDHDef G)) m).query t i).map (Prod.map id (interpT G)) =
      (slotKDF m').query (interpT G t) i := by
  change _ = (roAt (t.tab.map (svalE G)) i).map fun p => (p.1, p.2, t.slots.map (svalE G))
  have h := sroAt_ddh G t.tab (sconst i) fun p _ => compat_sconst i p.1
  rw [sval_sconst] at h
  rw [← h, PMF.map_comp]
  change PMF.map _ (PMF.map _ _) = _
  rw [PMF.map_comp]
  rfl

end RKdf

/-! ## Steps of the protocol at a map of the client secrets and of the key derivation -/

section Remap

variable {S W N Tm M VK SK Sig Sec Ct T₁ T₂ : Type}

/-- The state with the client secrets mapped by `f` and the key-derivation state by `g`. -/
def PRStT.remap (f : S → S) (g : T₂ → T₁) (s : PRStT S W N Tm M VK SK Sec T₂) :
    PRStT S W N Tm M VK SK Sec T₁ :=
  { st := s.st, ltC := s.ltC, ltK := s.ltK, cli := fun x => (s.cli x).map fun c => (f c.1, c.2),
    ak := s.ak, logC := s.logC, logK := s.logK, cache := s.cache, ro := g s.ro }

/-- A uniform scalar and its translate by `c` give the same bind. -/
theorem uniform_bind_shift [Field S] [Fintype S] {β : Type} (c : S) (F : S → PMF β) :
    (PMF.uniformFintype S).bind F = (PMF.uniformFintype S).bind fun y => F (c + y) := by
  conv_lhs => rw [← PMF.uniformFintype_map_equiv (Equiv.addLeft c)]
  rw [PMF.bind_map]
  rfl

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct) (f : S → S) (g : T₂ → T₁)

/-- `ltCAt` at a remapped state. -/
theorem ltCAt_remap (s : PRStT S W N Tm M VK SK Sec T₂) (p : PartyId) :
    ltCAt A (s.remap f g) p = (ltCAt A s p).map fun q => (q.1, q.2.remap f g) := by
  unfold ltCAt
  rcases h : s.ltC p with _ | l
  · have h' : (s.remap f g).ltC p = none := h
    simp only [h', PMF.map_comp]
    rfl
  · have h' : (s.remap f g).ltC p = some l := h
    simp only [h', PMF.pure_map]

/-- `ltKAt` at a remapped state. -/
theorem ltKAt_remap (s : PRStT S W N Tm M VK SK Sec T₂) (p : PartyId) :
    ltKAt A (s.remap f g) p = (ltKAt A s p).map fun q => (q.1, q.2.remap f g) := by
  unfold ltKAt
  rcases h : s.ltK p with _ | l
  · have h' : (s.remap f g).ltK p = none := h
    simp only [h', PMF.map_comp]
    rfl
  · have h' : (s.remap f g).ltK p = some l := h
    simp only [h', PMF.pure_map]

/-- `kdcCheck` at a remapped state. -/
theorem kdcCheck_remap [DecidableEq Tm] [DecidableEq M] (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T₂) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W)
    (σ : Sig) :
    kdcCheck A filt (s.remap f g) x r t n1 n2 X σ =
      (kdcCheck A filt s x r t n1 n2 X σ).map fun q => (q.1, q.2.remap f g) := by
  simp only [kdcCheck, ltCAt_remap, PMF.map_comp]
  rfl

/-- `corruptK` at a remapped state. -/
theorem corruptK_remap (s : PRStT S W N Tm M VK SK Sec T₂) (pid : PartyId) :
    corruptK (Ct := Ct) A (s.remap f g) pid =
      (corruptK A s pid).map fun q => (q.1, q.2.remap f g) := by
  unfold corruptK
  have hP : Pending (s.remap f g) pid = Pending s pid := rfl
  rw [hP]
  split_ifs
  · rw [PMF.pure_map]
  · simp only [ltCAt_remap, PMF.map_bind, PMF.bind_map, Function.comp_def, ltKAt_remap,
      PMF.map_comp]
    rfl

/-- `realHonK` at a remapped state, for key derivations whose starts commute with `g`. -/
theorem realHonK_remap (κ₁ : KDFOp T₁ (KInp W M) Sec) (κ₂ : KDFOp T₂ (KInp W M) Sec)
    (hs : ∀ u x, κ₁.start (g u) x = (κ₂.start u x).map g)
    (s : PRStT S W N Tm M VK SK Sec T₂) (e : HEv) :
    realHonK κ₁ (s.remap f g) e = (realHonK κ₂ s e).map fun q => (q.1, q.2.remap f g) := by
  rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · change (if (s.st.recs (sid, pid)).isNone then _ else _) =
      PMF.map _ (if (s.st.recs (sid, pid)).isNone then _ else _)
    split_ifs
    · rw [show (s.remap f g).ro = g s.ro from rfl, hs, PMF.map_comp, PMF.map_comp]
      rfl
    · rw [PMF.pure_map]
  · rw [realHonK, realHonK, PMF.pure_map]
    rfl

/-- A point of the support of an image of skeletons at the key-derivation state `r` has `r`. -/
theorem ro_of_withRo {α T : Type} (p : PMF (α × PRStT S W N Tm M VK SK Sec Unit)) (r : T) :
    ∀ q ∈ (p.map fun z => (z.1, z.2.withRo r)).support, q.2.ro = r := by
  intro q hq
  rw [PMF.support_map] at hq
  obtain ⟨z, -, rfl⟩ := hq
  rfl

/-- **`kdcAnswer` at a remapped state, with the KDC secret drawn before the step**: the answer at
the remapped state is the image of a run that draws `y`, then answers with the share `p₂ y` and
the DH value `d₂ y`, when the key derivations at the DH value of the secret `c + y` commute with
`g` at the key-derivation state of the state. -/
theorem kdcAnswer_remap_draw [Field S] [Fintype S] [Fintype Sec] [Nonempty Sec]
    (κ₁ : KDFOp T₁ (KInp W M) Sec) (κ₂ : S → KDFOp T₂ (KInp W M) Sec) (c : S) (p₂ : S → W)
    (d₂ : S → W → W) (hp : ∀ y, p₂ y = A.pub (c + y)) (s : PRStT S W N Tm M VK SK Sec T₂)
    (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (hd : ∀ (y : S) (rp : M),
      κ₁.derive (g s.ro) x (kdfIn A r.peer x.2 (A.asReq (A.body x.1 r.peer x.2 n1)
        (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ) rp (A.dh (c + y) X)) =
      ((κ₂ y).derive s.ro x (kdfIn A r.peer x.2 (A.asReq (A.body x.1 r.peer x.2 n1)
        (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ) rp (d₂ y X))).map
          (Prod.map id g)) :
    kdcAnswer κ₁ A (s.remap f g) x r t n1 n2 X σ =
      ((PMF.uniformFintype S).bind fun y =>
        kdcAnswer (κ₂ y) { A with pub := fun _ => p₂ y, dh := fun _ => d₂ y } s x r t n1 n2 X
          σ).map fun q => (q.1, q.2.remap f g) := by
  have hk : ∀ y, ltKAt (T := T₂) { A with pub := fun _ => p₂ y, dh := fun _ => d₂ y } =
      ltKAt A := fun _ => rfl
  unfold kdcAnswer
  simp only [hk, PMF.bind_const]
  erw [ltKAt_remap A f g ({ s with cache := Function.update s.cache x.2 ((r.peer, t) ::
    s.cache x.2) }) x.2]
  conv_rhs => rw [PMF.bind_comm]
  rw [PMF.bind_map, PMF.map_bind]
  refine PMF.bind_congr_support _ _ _ fun l hl => ?_
  have hro : l.2.ro = s.ro := by
    rw [ltKAt_nat] at hl
    exact ro_of_withRo _ _ l hl
  simp only [Function.comp_apply]
  conv_lhs => rw [uniform_bind_shift c]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [PMF.map_bind]
  rw [hp]
  refine congrArg _ (funext fun σk => ?_)
  rw [show (l.2.remap f g).ro = g l.2.ro from rfl, hro, hd, PMF.bind_map, ← hro]
  refine congrArg _ (funext fun rk => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- **`kdcRecvK` at a remapped state, with the KDC secret drawn before the step**: as
`kdcAnswer_remap_draw`, where the key derivations need to commute with `g` only when the check of
the KDC can accept. -/
theorem kdcRecvK_remap_draw [Field S] [Fintype S] [Fintype Sec] [Nonempty Sec] [DecidableEq Tm]
    [DecidableEq M] (κ₁ : KDFOp T₁ (KInp W M) Sec) (κ₂ : S → KDFOp T₂ (KInp W M) Sec) (c : S)
    (p₂ : S → W) (d₂ : S → W → W) (hp : ∀ y, p₂ y = A.pub (c + y)) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T₂) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (hd : ∀ r, s.st.recs x = some r →
      (∀ q ∈ (kdcCheck A filt s x r t n1 n2 X σ).support, q.1 = false) ∨
      ∀ (y : S) (rp : M),
        κ₁.derive (g s.ro) x (kdfIn A r.peer x.2 (A.asReq (A.body x.1 r.peer x.2 n1)
          (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ) rp (A.dh (c + y) X)) =
        ((κ₂ y).derive s.ro x (kdfIn A r.peer x.2 (A.asReq (A.body x.1 r.peer x.2 n1)
          (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ) rp (d₂ y X))).map
            (Prod.map id g)) :
    kdcRecvK κ₁ A filt (s.remap f g) x t n1 n2 X σ =
      ((PMF.uniformFintype S).bind fun y =>
        kdcRecvK (κ₂ y) { A with pub := fun _ => p₂ y, dh := fun _ => d₂ y } filt s x t n1 n2 X
          σ).map fun q => (q.1, q.2.remap f g) := by
  have hc : ∀ y, kdcCheck (T := T₂) { A with pub := fun _ => p₂ y, dh := fun _ => d₂ y } filt =
      kdcCheck A filt := fun _ => rfl
  have hk : ∀ y, ltKAt (T := T₂) { A with pub := fun _ => p₂ y, dh := fun _ => d₂ y } =
      ltKAt A := fun _ => rfl
  unfold kdcRecvK
  simp only [hc, hk]
  have hak : (s.remap f g).ak = s.ak := rfl
  have hst : (s.remap f g).st = s.st := rfl
  rw [hak, hst]
  rcases hr : s.st.recs x with _ | r
  · rw [PMF.bind_const, PMF.pure_map]
  · dsimp only
    by_cases hif : r.role = .responder ∧ r.key.isNone ∧ (s.ak x).isNone
    · simp only [hif, and_self, ↓reduceIte]
      rw [kdcCheck_remap, PMF.bind_map, PMF.bind_comm, PMF.map_bind]
      refine PMF.bind_congr_support _ _ _ fun q hq => ?_
      have hqro : q.2.ro = s.ro := by
        rw [kdcCheck_nat] at hq
        exact ro_of_withRo _ _ q hq
      simp only [Function.comp_apply, ltKAt_remap, PMF.bind_map]
      rw [PMF.bind_comm, PMF.map_bind]
      refine PMF.bind_congr_support _ _ _ fun lk hlk => ?_
      have hro : lk.2.ro = s.ro := by
        rw [ltKAt_nat] at hlk
        exact (ro_of_withRo _ _ lk hlk).trans hqro
      simp only [Function.comp_apply]
      by_cases hq1 : q.1 = true
      · simp only [hq1, ↓reduceIte]
        rcases hd r hr with hf | hder
        · exact absurd (hf q hq) (by simp [hq1])
        · exact kdcAnswer_remap_draw A f g κ₁ κ₂ c p₂ d₂ hp lk.2 x r t n1 n2 X σ
            (by rw [hro]; exact hder)
      · simp only [hq1, Bool.false_eq_true, ↓reduceIte]
        rw [PMF.bind_const, PMF.pure_map]
    · simp only [hif, ↓reduceIte]
      rw [PMF.bind_const, PMF.pure_map]

/-- **`cliRecvK` at a remapped state**, with the DH value `d₂` in the unmapped run: the key
derivations at the DH value of the mapped secret and at `d₂` of the recorded secret commute with
`g` at the key-derivation state of the state. -/
theorem cliRecvK_remap [DecidableEq N] [DecidableEq M] (κ₁ : KDFOp T₁ (KInp W M) Sec)
    (κ₂ : KDFOp T₂ (KInp W M) Sec) (d₂ : S → W → W) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T₂) (x : Inst) (Y : W) (σ : Sig) (ct : Ct)
    (hd : ∀ (xs : S) (n1 n2 : N) (rq : M), s.cli x = some (xs, n1, n2, rq) →
      ∀ (peer : PartyId) (rp : M),
        κ₁.derive (g s.ro) x (kdfIn A x.2 peer rq rp (A.dh (f xs) Y)) =
          (κ₂.derive s.ro x (kdfIn A x.2 peer rq rp (d₂ xs Y))).map (Prod.map id g)) :
    cliRecvK κ₁ A filt (s.remap f g) x Y σ ct =
      (cliRecvK κ₂ { A with dh := d₂ } filt s x Y σ ct).map fun q => (q.1, q.2.remap f g) := by
  have hk : ltKAt (T := T₂) { A with dh := d₂ } = ltKAt A := rfl
  unfold cliRecvK
  rw [hk]
  have hst : (s.remap f g).st = s.st := rfl
  rw [hst]
  rcases hr : s.st.recs x with _ | r <;> rcases hc : s.cli x with _ | ⟨xs, n1, n2, rq⟩
  · simp only [PMF.pure_map]
  · simp only [PMF.pure_map]
  · have hc' : (s.remap f g).cli x = none := by simp [PRStT.remap, hc]
    simp only [hc', PMF.pure_map]
  · have hc' : (s.remap f g).cli x = some (f xs, n1, n2, rq) := by simp [PRStT.remap, hc]
    simp only [hc']
    split_ifs
    · rw [ltKAt_remap, PMF.bind_map, PMF.map_bind]
      refine PMF.bind_congr_support _ _ _ fun l hl => ?_
      have hro : l.2.ro = s.ro := by
        rw [ltKAt_nat] at hl
        exact ro_of_withRo _ _ l hl
      simp only [Function.comp_apply]
      rw [show (l.2.remap f g).st = l.2.st from rfl, show (l.2.remap f g).logK = l.2.logK from rfl]
      split_ifs
      · rw [show (l.2.remap f g).ro = g l.2.ro from rfl, hro, hd xs n1 n2 rq hc, ← hro,
          PMF.map_comp, PMF.map_comp]
        congr 1
        funext rk
        simp only [Function.comp_apply, Prod.map, id]
        split <;> (try split_ifs) <;> rfl
      · rw [PMF.pure_map]
    · rw [PMF.pure_map]

/-- **`asReqStep` at a remapped state** whose client secrets are translated by `c`, with the
client share `p₂`. -/
theorem asReqStep_remap [Field S] [Fintype S] [Fintype N] [Nonempty N] (c : S) (p₂ : S → W)
    (hp : ∀ u, p₂ u = A.pub (c + u)) (s : PRStT S W N Tm M VK SK Sec T₂) (x : Inst) (t : Tm) :
    asReqStep A (s.remap (c + ·) g) x t =
      (asReqStep { A with pub := p₂ } s x t).map fun q => (q.1, q.2.remap (c + ·) g) := by
  have hl : ltCAt (T := T₂) { A with pub := p₂ } = ltCAt A := rfl
  unfold asReqStep
  rw [hl]
  have hst : (s.remap (c + ·) g).st = s.st := rfl
  rw [hst]
  rcases hr : s.st.recs x with _ | r
  · rw [PMF.pure_map]
  · dsimp only
    have hcl : ((s.remap (c + ·) g).cli x).isNone = (s.cli x).isNone := by
      simp [PRStT.remap]
    rw [hcl]
    split_ifs
    · rw [ltCAt_remap, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun l => ?_)
      simp only [Function.comp_apply]
      conv_lhs => rw [uniform_bind_shift c]
      rw [PMF.map_bind]
      refine congrArg _ (funext fun u => ?_)
      simp only [hp, PMF.map_bind, PMF.map_comp]
      refine congrArg _ (funext fun n1 => congrArg _ (funext fun n2 => ?_))
      congr 1
      funext σ'
      simp only [Function.comp_apply, PRStT.remap, Prod.mk.injEq, true_and]
      congr 1
      funext y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [Function.update_of_ne hy]
    · rw [PMF.pure_map]

/-- The input of the key derivation with another DH value. -/
theorem kdfIn_z (c k : PartyId) (rq rp : M) (Z Z' : W) :
    kdfIn A c k rq rp Z = ⟨Z, (kdfIn A c k rq rp Z').oi⟩ := by
  unfold kdfIn
  cases A.mode <;> rfl

/-- The supports of `ltCAt` keep the records and the signed AuthPacks. -/
theorem ltCAt_support_st {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ∀ q ∈ (ltCAt A s p).support, q.2.st = s.st ∧ q.2.logC = s.logC := by
  intro q hq
  unfold ltCAt at hq
  split at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨rfl, rfl⟩
  · rw [PMF.support_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    exact ⟨rfl, rfl⟩

/-- **The AuthPacks signed by `asReqStep`**: a new AuthPack carries the share of the secret that
the client session `x` records. -/
theorem asReqStep_support_logC [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] {T : Type}
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) :
    ∀ q ∈ (asReqStep (Ct := Ct) A s x t).support, ∀ p m, m ∈ q.2.logC p →
      m ∈ s.logC p ∨ ∃ u c tm n2 ck, s.cli x = none ∧ q.2.cli x = some (u, c) ∧
        m = A.authPack tm n2 ck (A.pub u) := by
  intro q hq p m hm
  unfold asReqStep at hq
  split at hq
  · split_ifs at hq with hif
    · have hn : s.cli x = none := Option.isNone_iff_eq_none.mp hif.2.2
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
      obtain ⟨l, hl, xs, -, n1, -, n2, -, σ, -, rfl⟩ := hq
      have hlog := (ltCAt_support_st A s _ l hl).2
      by_cases hp : p = x.2
      · subst hp
        simp only [Function.update_self, List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact Or.inr ⟨xs, _, t, n2, _, hn, Function.update_self _ _ _, rfl⟩
        · exact Or.inl (hlog ▸ hm)
      · simp only [Function.update_of_ne hp] at hm
        exact Or.inl (hlog ▸ hm)
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact Or.inl hm
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact Or.inl hm

/-- The supports of `ltKAt` keep the signed AuthPacks. -/
theorem ltKAt_support_logC {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ∀ q ∈ (ltKAt A s p).support, q.2.logC = s.logC := by
  intro q hq
  unfold ltKAt at hq
  split at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl
  · rw [PMF.support_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    rfl

/-- The supports of `corruptK` keep the signed AuthPacks. -/
theorem corruptK_support_logC {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    ∀ q ∈ (corruptK (Ct := Ct) A s pid).support, q.2.logC = s.logC := by
  intro q hq
  unfold corruptK at hq
  split_ifs at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl
  · simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
    obtain ⟨c, hc, k, hk, rfl⟩ := hq
    exact (ltKAt_support_logC A _ _ k hk).trans (ltCAt_support_st A s pid c hc).2

/-- The supports of `kdcAnswer` keep the signed AuthPacks. -/
theorem kdcAnswer_support_logC [Fintype S] [Nonempty S] [Fintype Sec] [Nonempty Sec] {T : Type}
    (κ : KDFOp T (KInp W M) Sec) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec)
    (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    ∀ q ∈ (kdcAnswer κ A s x r t n1 n2 X σ).support, q.2.logC = s.logC := by
  intro q hq
  simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
  obtain ⟨l, hl, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hq
  exact ltKAt_support_logC A
    { s with cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) } x.2 l hl

/-- The supports of `kdcRecvK` keep the signed AuthPacks. -/
theorem kdcRecvK_support_logC [Fintype S] [Nonempty S] [Fintype Sec] [Nonempty Sec]
    [DecidableEq Tm] [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    ∀ q ∈ (kdcRecvK κ A filt s x t n1 n2 X σ).support, q.2.logC = s.logC := by
  intro q hq
  unfold kdcRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨c, hc, l, hl, hq⟩ := hq
      have hc2 : c.2.logC = s.logC := by
        simp only [kdcCheck, PMF.support_map, Set.mem_image] at hc
        obtain ⟨l', hl', rfl⟩ := hc
        exact (ltCAt_support_st A s _ l' hl').2
      have h2 := ltKAt_support_logC A _ _ l hl
      split_ifs at hq
      · rw [kdcAnswer_support_logC A κ _ x _ t n1 n2 X σ q hq, h2, hc2]
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        rw [h2, hc2]
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl

/-- The supports of `cliRecvK` keep the signed AuthPacks. -/
theorem cliRecvK_support_logC [DecidableEq N] [DecidableEq M] {T : Type}
    (κ : KDFOp T (KInp W M) Sec) (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (Y : W) (σ : Sig) (ct : Ct) :
    ∀ q ∈ (cliRecvK κ A filt s x Y σ ct).support, q.2.logC = s.logC := by
  intro q hq
  unfold cliRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨l, hl, hq⟩ := hq
      have h2 := ltKAt_support_logC A _ _ l hl
      split_ifs at hq
      · simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨rk, -, rfl⟩ := hq
        split
        · split_ifs
          · exact h2
          · exact h2
        · exact h2
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact h2
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl

/-- **The key-derivation state along `kdcRecvK`**: a relation `P` that holds reflexively and
along every key derivation of `κ` holds from the state before to the state after. -/
theorem kdcRecvK_ro [Fintype S] [Nonempty S] [Fintype Sec] [Nonempty Sec] [DecidableEq Tm]
    [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec) (P : T → T → Prop)
    (hP : ∀ u, P u u) (hd : ∀ u x i, ∀ q ∈ (κ.derive u x i).support, P u q.2) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    ∀ q ∈ (kdcRecvK κ A filt s x t n1 n2 X σ).support, P s.ro q.2.ro := by
  intro q hq
  unfold kdcRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨c, hc, l, hl, hq⟩ := hq
      rw [kdcCheck_nat] at hc
      have hc2 := ro_of_withRo _ _ c hc
      rw [ltKAt_nat] at hl
      have hl2 := ro_of_withRo _ _ l hl
      split_ifs at hq
      · simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
        obtain ⟨l', hl', _, -, _, -, rk, hrk, _, -, _, -, rfl⟩ := hq
        rw [ltKAt_nat] at hl'
        have hl'2 := ro_of_withRo _ _ l' hl'
        have := hd _ _ _ rk hrk
        rw [hl'2] at this
        change P s.ro rk.2
        rwa [hl2, hc2] at this
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        change P s.ro l.2.ro
        rw [hl2, hc2]
        exact hP _
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact hP _
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hP _

/-- **The key-derivation state along `cliRecvK`**, as `kdcRecvK_ro`. -/
theorem cliRecvK_ro [DecidableEq N] [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec)
    (P : T → T → Prop) (hP : ∀ u, P u u)
    (hd : ∀ u x i, ∀ q ∈ (κ.derive u x i).support, P u q.2) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (Y : W) (σ : Sig) (ct : Ct) :
    ∀ q ∈ (cliRecvK κ A filt s x Y σ ct).support, P s.ro q.2.ro := by
  intro q hq
  unfold cliRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨l, hl, hq⟩ := hq
      rw [ltKAt_nat] at hl
      have hl2 := ro_of_withRo _ _ l hl
      split_ifs at hq
      · simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨rk, hrk, rfl⟩ := hq
        have := hd _ _ _ rk hrk
        rw [hl2] at this
        split
        · split_ifs
          · exact this
          · exact this
        · exact this
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        change P s.ro l.2.ro
        rw [hl2]
        exact hP _
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact hP _
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hP _

/-- **The key-derivation state along a step of the adversary port** other than a query of the
key derivation, as `kdcRecvK_ro`. -/
theorem realAdvK_ro [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype Sec] [Nonempty Sec] [DecidableEq Tm] [DecidableEq M] {T : Type}
    (κ : KDFOp T (KInp W M) Sec) (P : T → T → Prop) (hP : ∀ u, P u u)
    (hd : ∀ u x i, ∀ q ∈ (κ.derive u x i).support, P u q.2) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (e : PEv W N Tm M Sig Ct) :
    ∀ q ∈ (realAdvK κ A filt s e).support, (∃ i, e = .kdf i) ∨ P s.ro q.2.ro := by
  intro q hq
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  · simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact Or.inr (hP _)
  · simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact Or.inr (hP _)
  · simp only [realAdvK, ltCAt_nat A s, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨z, -, rfl⟩ := hq
    exact Or.inr (hP _)
  · simp only [realAdvK, ltKAt_nat A s, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨z, -, rfl⟩ := hq
    exact Or.inr (hP _)
  · simp only [realAdvK] at hq
    rw [corruptK_nat] at hq
    exact Or.inr (by rw [ro_of_withRo _ _ q hq]; exact hP _)
  · change q ∈ (asReqStep A s (sid, pid) tm).support at hq
    rw [asReqStep_nat] at hq
    exact Or.inr (by rw [ro_of_withRo _ _ q hq]; exact hP _)
  · exact Or.inr (kdcRecvK_ro A κ P hP hd filt s _ tm n1 n2 X' σ q hq)
  · exact Or.inr (cliRecvK_ro A κ P hP hd filt s _ Y' σ ct q hq)
  · exact Or.inl ⟨i, rfl⟩

/-- **The key-derivation state along a step of the honest port**, for a relation that holds
along every start of `κ`. -/
theorem realHonK_ro {T : Type} (κ : KDFOp T (KInp W M) Sec) (P : T → T → Prop)
    (hP : ∀ u, P u u) (hs : ∀ u x, ∀ v ∈ (κ.start u x).support, P u v)
    (s : PRStT S W N Tm M VK SK Sec T) (e : HEv) :
    ∀ q ∈ (realHonK κ s e).support, P s.ro q.2.ro := by
  intro q hq
  rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · simp only [realHonK] at hq
    split_ifs at hq
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨v, hv, rfl⟩ := hq
      exact hs _ _ v hv
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact hP _
  · simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hP _

/-- The state `s'` keeps the corrupt parties, the peers of the session records and the records of
the client sessions of `s`. -/
def Grow {T T' : Type} (s : PRStT S W N Tm M VK SK Sec T) (s' : PRStT S W N Tm M VK SK Sec T') :
    Prop :=
  (∀ p, s.st.corrupt p = true → s'.st.corrupt p = true) ∧
    (∀ x r, s.st.recs x = some r → ∃ r', s'.st.recs x = some r' ∧ r'.peer = r.peer) ∧
    ∀ x c, s.cli x = some c → s'.cli x = some c

/-- A state with the records and the client sessions of `s` grows from `s`. -/
theorem Grow.of_eq {T T' : Type} {s : PRStT S W N Tm M VK SK Sec T}
    {s' : PRStT S W N Tm M VK SK Sec T'} (h1 : s'.st = s.st) (h2 : s'.cli = s.cli) :
    Grow s s' :=
  ⟨fun p hp => by rw [h1]; exact hp, fun x r hr => ⟨r, by rw [h1]; exact hr, rfl⟩,
    fun x c hc => by rw [h2]; exact hc⟩

/-- `Grow` is transitive. -/
theorem Grow.trans {T T' T'' : Type} {s : PRStT S W N Tm M VK SK Sec T}
    {s' : PRStT S W N Tm M VK SK Sec T'} {s'' : PRStT S W N Tm M VK SK Sec T''}
    (h : Grow s s') (h' : Grow s' s'') : Grow s s'' := by
  refine ⟨fun p hp => h'.1 p (h.1 p hp), fun x r hr => ?_, fun x c hc => h'.2.2 x c (h.2.2 x c hc)⟩
  obtain ⟨r', h1, h2⟩ := h.2.1 x r hr
  obtain ⟨r'', h3, h4⟩ := h'.2.1 x r' h1
  exact ⟨r'', h3, h4.trans h2⟩

/-- `setKeyAK` keeps the corrupt parties, the peers and the client sessions. -/
theorem grow_setKeyAK {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (a : Sec)
    (ro : T) : Grow s (setKeyAK s x a ro) := by
  rcases h : s.st.recs x with _ | r₀
  · exact Grow.of_eq (by simp [setKeyAK, h]) rfl
  · refine ⟨fun p hp => by simpa [setKeyAK, h, setRec] using hp, fun y r hr => ?_,
      fun y c hc => hc⟩
    by_cases hy : y = x
    · subst hy
      rw [h] at hr
      cases hr
      exact ⟨{ r₀ with key := some a }, by simp [setKeyAK, h, setRec], rfl⟩
    · exact ⟨r, by simp [setKeyAK, h, setRec, Function.update_of_ne hy, hr], rfl⟩

/-- The frame of the steps that draw signing keys: the records, the client sessions, the signed
messages and the key-derivation state are kept. -/
def Frame {T : Type} (s s' : PRStT S W N Tm M VK SK Sec T) : Prop :=
  s'.st = s.st ∧ s'.cli = s.cli ∧ s'.logC = s.logC ∧ s'.logK = s.logK ∧ s'.ro = s.ro

/-- `ltCAt` keeps the frame. -/
theorem ltCAt_frame {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ∀ q ∈ (ltCAt A s p).support, Frame s q.2 := by
  intro q hq
  unfold ltCAt at hq
  split at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [PMF.support_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `ltKAt` keeps the frame. -/
theorem ltKAt_frame {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ∀ q ∈ (ltKAt A s p).support, Frame s q.2 := by
  intro q hq
  unfold ltKAt at hq
  split at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [PMF.support_map] at hq
    obtain ⟨l, -, rfl⟩ := hq
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `kdcCheck` keeps the frame. -/
theorem kdcCheck_frame [DecidableEq Tm] [DecidableEq M] {T : Type} (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W)
    (σ : Sig) : ∀ q ∈ (kdcCheck A filt s x r t n1 n2 X σ).support, Frame s q.2 := by
  intro q hq
  rw [kdcCheck, PMF.support_map] at hq
  obtain ⟨l, hl, rfl⟩ := hq
  exact ltCAt_frame A s _ l hl

/-- **The steps of `kdcRecvK` grow the state**, and every KDCDHKeyInfo they sign carries a share
`pub y`. -/
theorem kdcRecvK_grow [Fintype S] [Nonempty S] [Fintype Sec] [Nonempty Sec] [DecidableEq Tm]
    [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    ∀ q ∈ (kdcRecvK κ A filt s x t n1 n2 X σ).support, Grow s q.2 ∧ q.2.cli = s.cli ∧
      ∀ p m, m ∈ q.2.logK p → m ∈ s.logK p ∨ ∃ y, m = A.dhKeyInfo (A.pub y) n2 := by
  intro q hq
  unfold kdcRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨c, hc, l, hl, hq⟩ := hq
      have hfc := kdcCheck_frame A filt s x _ t n1 n2 X σ c hc
      have hfl := ltKAt_frame A c.2 x.2 l hl
      split_ifs at hq
      · simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
        obtain ⟨l', hl', y, -, σk, -, rk, -, a, -, ct, -, rfl⟩ := hq
        have hfl' := ltKAt_frame A _ x.2 l' hl'
        refine ⟨Grow.trans (Grow.of_eq (hfl'.1.trans (hfl.1.trans hfc.1))
          (hfl'.2.1.trans (hfl.2.1.trans hfc.2.1))) (grow_setKeyAK _ x a rk.2),
          hfl'.2.1.trans (hfl.2.1.trans hfc.2.1), fun p m hm => ?_⟩
        change m ∈ Function.update l'.2.logK x.2 (A.dhKeyInfo (A.pub y) n2 :: l'.2.logK x.2) p at hm
        rw [hfl'.2.2.2.1] at hm
        change m ∈ Function.update l.2.logK x.2 (A.dhKeyInfo (A.pub y) n2 :: l.2.logK x.2) p at hm
        rw [hfl.2.2.2.1, hfc.2.2.2.1] at hm
        by_cases hp : p = x.2
        · subst hp
          simp only [Function.update_self, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact Or.inr ⟨y, rfl⟩
          · exact Or.inl hm
        · rw [Function.update_of_ne hp] at hm
          exact Or.inl hm
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        refine ⟨Grow.of_eq (hfl.1.trans hfc.1) (hfl.2.1.trans hfc.2.1),
          hfl.2.1.trans hfc.2.1, fun p m hm => ?_⟩
        rw [hfl.2.2.2.1, hfc.2.2.2.1] at hm
        exact Or.inl hm
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨Grow.of_eq rfl rfl, rfl, fun p m hm => Or.inl hm⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨Grow.of_eq rfl rfl, rfl, fun p m hm => Or.inl hm⟩

/-- **The key derivation of `kdcRecvK`**: a step keeps the key-derivation state, or the check of
the KDC accepted and the state is the one of a key derivation at the input of the KDC with a
share `pub y`. -/
theorem kdcRecvK_site [Fintype S] [Nonempty S] [Fintype Sec] [Nonempty Sec] [DecidableEq Tm]
    [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    ∀ q ∈ (kdcRecvK κ A filt s x t n1 n2 X σ).support, q.2.ro = s.ro ∨
      ∃ r c y σk rk, s.st.recs x = some r ∧ c ∈ (kdcCheck A filt s x r t n1 n2 X σ).support ∧
        c.1 = true ∧
        rk ∈ (κ.derive s.ro x (kdfIn A r.peer x.2 (A.asReq (A.body x.1 r.peer x.2 n1)
          (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ)
          (A.asRep (A.dhKeyInfo (A.pub y) n2) σk) (A.dh y X))).support ∧ q.2.ro = rk.2 := by
  intro q hq
  unfold kdcRecvK at hq
  split at hq
  · rename_i r hr
    split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨c, hc, l, hl, hq⟩ := hq
      have hfc := kdcCheck_frame A filt s x _ t n1 n2 X σ c hc
      have hfl := ltKAt_frame A c.2 x.2 l hl
      split_ifs at hq with hc1
      · simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
        obtain ⟨l', hl', y, -, σk, -, rk, hrk, a, -, ct, -, rfl⟩ := hq
        have hfl' := ltKAt_frame A _ x.2 l' hl'
        have hro : l'.2.ro = s.ro := hfl'.2.2.2.2.trans (hfl.2.2.2.2.trans hfc.2.2.2.2)
        rw [hro] at hrk
        exact Or.inr ⟨r, c, y, σk, rk, hr, hc, hc1, hrk, rfl⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact Or.inl (hfl.2.2.2.2.trans hfc.2.2.2.2)
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact Or.inl rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact Or.inl rfl

/-- **The steps of `cliRecvK` grow the state** and keep the signed messages. -/
theorem cliRecvK_grow [DecidableEq N] [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec)
    (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (Y : W) (σ : Sig) (ct : Ct) :
    ∀ q ∈ (cliRecvK κ A filt s x Y σ ct).support, Grow s q.2 ∧ q.2.cli = s.cli ∧
      q.2.logK = s.logK := by
  intro q hq
  unfold cliRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨l, hl, hq⟩ := hq
      have hfl := ltKAt_frame A s _ l hl
      split_ifs at hq
      · simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨rk, -, rfl⟩ := hq
        split
        · split_ifs
          · exact ⟨(Grow.of_eq hfl.1 hfl.2.1).trans (grow_setKeyAK _ x _ rk.2), hfl.2.1,
              hfl.2.2.2.1⟩
          · exact ⟨Grow.of_eq hfl.1 hfl.2.1, hfl.2.1, hfl.2.2.2.1⟩
        · exact ⟨Grow.of_eq hfl.1 hfl.2.1, hfl.2.1, hfl.2.2.2.1⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact ⟨Grow.of_eq hfl.1 hfl.2.1, hfl.2.1, hfl.2.2.2.1⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨Grow.of_eq rfl rfl, rfl, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨Grow.of_eq rfl rfl, rfl, rfl⟩

/-- **The steps of `asReqStep`** keep the records, the signed KDCDHKeyInfos and the
key-derivation state, keep the client sessions, and record at most the client session `x`, with
a share `pub xs` in its AS-REQ bytes, when it had none. -/
theorem asReqStep_frame [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] {T : Type}
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) :
    ∀ q ∈ (asReqStep (Ct := Ct) A s x t).support, q.2.st = s.st ∧ q.2.ro = s.ro ∧
      q.2.logK = s.logK ∧ (∀ y c, s.cli y = some c → q.2.cli y = some c) ∧
      ∀ y c, q.2.cli y = some c → s.cli y = some c ∨ (y = x ∧ s.cli x = none ∧
        ∃ xs n1 n2 k tm ck σ, c = (xs, n1, n2, A.asReq (A.body x.1 x.2 k n1)
          (A.authPack tm n2 ck (A.pub xs)) σ)) := by
  intro q hq
  unfold asReqStep at hq
  split at hq
  · split_ifs at hq with hif
    · have hn : s.cli x = none := Option.isNone_iff_eq_none.mp hif.2.2
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
      obtain ⟨l, hl, xs, -, n1, -, n2, -, σ, -, rfl⟩ := hq
      have hfl := ltCAt_frame A s _ l hl
      refine ⟨hfl.1, hfl.2.2.2.2, hfl.2.2.2.1, fun y c hc => ?_, fun y c hc => ?_⟩
      · by_cases hy : y = x
        · subst hy
          rw [hn] at hc
          cases hc
        · change Function.update l.2.cli x _ y = _
          rw [Function.update_of_ne hy, hfl.2.1]
          exact hc
      · change Function.update l.2.cli x _ y = _ at hc
        by_cases hy : y = x
        · subst hy
          rw [Function.update_self] at hc
          exact Or.inr ⟨rfl, hn, xs, n1, n2, _, t, _, σ, (Option.some.inj hc).symm⟩
        · rw [Function.update_of_ne hy, hfl.2.1] at hc
          exact Or.inl hc
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨rfl, rfl, rfl, fun y c hc => hc, fun y c hc => Or.inl hc⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨rfl, rfl, rfl, fun y c hc => hc, fun y c hc => Or.inl hc⟩

/-- **The steps of `corruptK`** grow the state and keep the client sessions, the signed messages
and the key-derivation state. -/
theorem corruptK_frame {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    ∀ q ∈ (corruptK (Ct := Ct) A s pid).support, Grow s q.2 ∧ q.2.cli = s.cli ∧
      q.2.logC = s.logC ∧ q.2.logK = s.logK ∧ q.2.ro = s.ro := by
  intro q hq
  unfold corruptK at hq
  split_ifs at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨Grow.of_eq rfl rfl, rfl, rfl, rfl, rfl⟩
  · simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
    obtain ⟨c, hc, k, hk, rfl⟩ := hq
    have h1 := ltCAt_frame A s pid c hc
    have h2 := ltKAt_frame A c.2 pid k hk
    refine ⟨⟨fun p hp => ?_, fun y r hr => ⟨r, ?_, rfl⟩, fun y c' hc' => ?_⟩,
      h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
      h2.2.2.2.2.trans h1.2.2.2.2⟩
    · change Function.update k.2.st.corrupt pid true p = true
      by_cases hp' : p = pid
      · subst hp'
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hp', h2.1, h1.1]
        exact hp
    · change k.2.st.recs y = some r
      rw [h2.1, h1.1]
      exact hr
    · change k.2.cli y = some c'
      rw [h2.2.1, h1.2.1]
      exact hc'

/-- **The steps of the honest port** grow the state and keep the client sessions and the signed
messages. -/
theorem realHonK_frame {T : Type} (κ : KDFOp T (KInp W M) Sec)
    (s : PRStT S W N Tm M VK SK Sec T) (e : HEv) :
    ∀ q ∈ (realHonK κ s e).support, Grow s q.2 ∧ q.2.cli = s.cli ∧ q.2.logC = s.logC ∧
      q.2.logK = s.logK := by
  intro q hq
  rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · simp only [realHonK] at hq
    split_ifs at hq with hn
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨v, -, rfl⟩ := hq
      refine ⟨⟨fun p hp => ?_, fun y r hr => ⟨r, ?_, rfl⟩, fun y c hc => hc⟩, rfl, rfl, rfl⟩
      · grind [addSession]
      · change (addSession s.st (sid, pid) peer role).recs y = some r
        have hn' : (s.st.recs (sid, pid)).isSome = false := by simpa using hn
        by_cases hy : y = (sid, pid)
        · subst hy
          simp [Option.isNone_iff_eq_none.mp hn] at hr
        · simp [addSession, hn', Function.update_of_ne hy, hr]
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact ⟨Grow.of_eq rfl rfl, rfl, rfl, rfl⟩
  · simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨Grow.of_eq rfl rfl, rfl, rfl, rfl⟩

/-- **The key derivation of `cliRecvK`**: a step keeps the key-derivation state, or the state is
the one of a key derivation at the input of the client session with its recorded secret and
AS-REQ bytes, after the filter on the KDCDHKeyInfo. -/
theorem cliRecvK_site [DecidableEq N] [DecidableEq M] {T : Type} (κ : KDFOp T (KInp W M) Sec)
    (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (Y : W) (σ : Sig) (ct : Ct) :
    ∀ q ∈ (cliRecvK κ A filt s x Y σ ct).support, q.2.ro = s.ro ∨
      ∃ r xs n1 n2 rq rk, s.st.recs x = some r ∧ s.cli x = some (xs, n1, n2, rq) ∧
        (filt = true → s.st.corrupt r.peer = false → A.dhKeyInfo Y n2 ∈ s.logK r.peer) ∧
        rk ∈ (κ.derive s.ro x (kdfIn A x.2 r.peer rq (A.asRep (A.dhKeyInfo Y n2) σ)
          (A.dh xs Y))).support ∧ q.2.ro = rk.2 := by
  intro q hq
  unfold cliRecvK at hq
  split at hq
  · rename_i r xs n1 n2 rq hr hc
    split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨l, hl, hq⟩ := hq
      have hfl := ltKAt_frame A s _ l hl
      split_ifs at hq with hv
      · simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨rk, hrk, rfl⟩ := hq
        rw [hfl.2.2.2.2] at hrk
        refine Or.inr ⟨r, xs, n1, n2, rq, rk, hr, hc, fun hf hp => ?_, hrk, ?_⟩
        · have h := hv.2
          rw [hfl.1, hfl.2.2.2.1, hf, hp] at h
          simpa using h
        · split
          · split_ifs <;> rfl
          · rfl
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact Or.inl hfl.2.2.2.2
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact Or.inl rfl
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact Or.inl rfl

end Remap

/-! ## The world of the reduction -/

section World

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The state of the world of the reduction: the copy of the protocol state with the offsets of
the client secrets and the symbolic key derivation, and the offsets of the client shares. -/
abbrev RSt (S W N Tm M VK SK Sec : Type) :=
  PRStT S W N Tm M VK SK Sec (RKdf S W M Sec) × List S

/-- The offsets with the offset of the client session `x` when it sent in the step from `s` to
`s'`. -/
def offsAfter {T : Type} (s s' : PRStT S W N Tm M VK SK Sec T) (x : Inst) (offs : List S) :
    List S :=
  match s.cli x, s'.cli x with
  | none, some c => c.1 :: offs
  | _, _ => offs

/-- The state with the offset `y` of a KDC share recorded. -/
def PRStT.addK (y : S) (s : PRStT S W N Tm M VK SK Sec (RKdf S W M Sec)) :
    PRStT S W N Tm M VK SK Sec (RKdf S W M Sec) :=
  { s with ro := { s.ro with koffs := y :: s.ro.koffs } }

variable (O : W → W → W → Bool) (X Y : W)

/-- **A step of the adversary port in the world of the reduction**: a client share is `X · g^u`
for a drawn offset `u`, and a client session derives at the pair of its share and the received
share; a KDC session draws `y` first, has the share `Y · g^y`, records `y`, and derives at the
pair of the received share and its share; the modes are those of the slot world; every other step
is the step of the filtered protocol at the symbolic key derivation. -/
noncomputable def redAdv (s : PRStT S W N Tm M VK SK Sec (RKdf S W M Sec)) (offs : List S) :
    PEv W N Tm M Sig Ct → PMF (POut W N VK SK Sig Sec Ct × RSt S W N Tm M VK SK Sec)
  | .asReq sid pid t =>
    (asReqStep { pkinitDHAlg G A₀ with pub := fun u => G.mul X (G.pub u) } s (sid, pid) t).map
      fun p => (p.1, p.2, offsAfter s p.2 (sid, pid) offs)
  | .kdcRecv sid pid t n1 n2 X' σ =>
    (PMF.uniformFintype S).bind fun y =>
      (kdcRecvK (rKDF G O (.kdc (slotMode s (.kdcRecv sid pid t n1 n2 X' σ : PEv W N Tm M Sig Ct))
          X' (G.mul Y (G.pub y))))
        { pkinitDHAlg G A₀ with pub := fun _ => G.mul Y (G.pub y), dh := fun _ _ => G.pub 0 } true
        s (sid, pid) t n1 n2 X' σ).map fun p => (p.1, p.2.addK y, offs)
  | .cliRecv sid pid Y' σ ct =>
    (cliRecvK (rKDF G O (.cli (slotMode s (.cliRecv sid pid Y' σ ct : PEv W N Tm M Sig Ct)) Y'))
      { pkinitDHAlg G A₀ with dh := fun u _ => G.mul X (G.pub u) } true s (sid, pid) Y' σ ct).map
      fun p => (p.1, p.2, offs)
  | e => (realAdvK (rKDF G O .plain) (pkinitDHAlg G A₀) true s e).map fun p => (p.1, p.2, offs)

/-- **The oracle of the world of the reduction.** -/
noncomputable def redO (t : RSt S W N Tm M VK SK Sec) :
    POEv W N Tm M Sig Ct → PMF (POOut W N VK SK Sig Sec Ct × RSt S W N Tm M VK SK Sec)
  | .inl h => (realHonK (rKDF G O .plain) t.1 h).map fun p => (.inl p.1, p.2, t.2)
  | .inr e => (redAdv G A₀ O X Y t.1 t.2 e).map fun p => (.inr p.1, p.2)

/-- The initial state of the world of the reduction. -/
noncomputable def redInit : RSt S W N Tm M VK SK Sec := (pInitK (rKDF G O .plain), [])

/-- The slotted state a state of the world of the reduction stands for at the exponent `a`. -/
def redPhi (a : S) (t : RSt S W N Tm M VK SK Sec) :
    PRStT S W N Tm M VK SK Sec (SlotT W M Sec) :=
  t.1.remap (a + ·) (interpT G)

/-- **Every AuthPack signed in the world of the reduction carries a recorded client share.** -/
def GoodLog (t : RSt S W N Tm M VK SK Sec) : Prop :=
  ∀ p m, m ∈ t.1.logC p → ∃ tm n2 ck u, u ∈ t.2 ∧ m = A₀.authPack tm n2 ck (G.mul X (G.pub u))

/-- The OtherInfo `oi` names an AS-REQ whose AuthPack carries the share `U`. -/
def OIOf (U : W) (oi : Option M) : Prop :=
  ∃ c k bd tm n2 ck σ rp,
    oi = some (A₀.otherInfo c k (A₀.asReq bd (A₀.authPack tm n2 ck U) σ) rp)

/-- **A symbolic input whose pair names its first share**: the OtherInfo of a pair `(U, V)` names
an AS-REQ whose AuthPack carries `U`. -/
def EntOK (j : SInp W M) : Prop := ∀ p, j.1 = .inr p → OIOf A₀ p.1 j.2

omit [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- **Two symbolic inputs whose pairs name their first shares are comparable**, for injective
request encodings and AuthPacks. -/
theorem compat_of_entOK (hR : ReqInj (pkinitDHAlg G A₀)) (hS : ShareInj (pkinitDHAlg G A₀))
    {j j' : SInp W M} (h : EntOK A₀ j) (h' : EntOK A₀ j') : Compat j j' := by
  intro ho p p' hp hp'
  obtain ⟨c, k, bd, tm, n2, ck, σ, rp, h1⟩ := h p hp
  obtain ⟨c', k', bd', tm', n2', ck', σ', rp', h2⟩ := h' p' hp'
  rw [ho, h2] at h1
  obtain ⟨-, hrq⟩ := hR.otherInfo_inj _ _ _ _ _ _ _ _ (Option.some.inj h1).symm
  obtain ⟨-, ha, -⟩ := hR.asReq_inj _ _ _ _ _ _ hrq
  exact (hS.authPack_inj _ _ _ _ _ _ _ _ ha).2.2.2

/-- **A slot at shares with recorded offsets**: the slot is at the pair of a client share
`X · g^u` and a KDC share `Y · g^y` with `u` and `y` recorded. -/
def SlotInvE (t : RSt S W N Tm M VK SK Sec) (p : SInp W M × Sec) : Prop :=
  ∃ U V, p.1.1 = .inr (U, V) ∧ (∃ u ∈ t.2, U = G.mul X (G.pub u)) ∧
    ∃ y ∈ t.1.ro.koffs, V = G.mul Y (G.pub y)

/-- **A table entry of an exposed session**: the OtherInfo of a pair names a corrupt client, or
the AS-REQ bytes of a client session of that client with a corrupt peer. -/
def TabExpE {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : SInp W M × Sec) : Prop :=
  ∀ q oi, p.1 = (.inr q, some oi) → ∃ c k rq rp, oi = A₀.otherInfo c k rq rp ∧
    (s.st.corrupt c = true ∨ ∃ sid r xs n1 n2, s.st.recs (sid, c) = some r ∧
      s.st.corrupt r.peer = true ∧ s.cli (sid, c) = some (xs, n1, n2, rq))

omit [Field S] [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- A table entry of an exposed session stays one in a grown state. -/
theorem TabExpE.mono {T T' : Type} {s : PRStT S W N Tm M VK SK Sec T}
    {s' : PRStT S W N Tm M VK SK Sec T'} (hg : Grow s s') {p : SInp W M × Sec}
    (h : TabExpE A₀ s p) : TabExpE A₀ s' p := by
  intro q oi hp
  obtain ⟨c, k, rq, rp, hoi, hc | ⟨sid, r, xs, n1, n2, hr, hcr, hcl⟩⟩ := h q oi hp
  · exact ⟨c, k, rq, rp, hoi, Or.inl (hg.1 c hc)⟩
  · obtain ⟨r', hr', hpe⟩ := hg.2.1 _ r hr
    exact ⟨c, k, rq, rp, hoi, Or.inr ⟨sid, r', xs, n1, n2, hr', hpe ▸ hg.1 _ hcr,
      hg.2.2 _ _ hcl⟩⟩

/-- **The invariant of the world of the reduction** at the public values `X` and `Y`: every
signed AuthPack carries a recorded client share; every signed KDCDHKeyInfo carries a KDC share
`Y · g^y` with a recorded `y`; the client sessions have recorded offsets and AS-REQ bytes with
their shares; the pairs of the entries and slots name their first shares; the slots are at pairs
of a client share `X · g^u` and a KDC share `Y · g^y` with recorded offsets; and every pair in the
table was derived by a session that is exposed: its client is corrupt, or it is the client
session at its AS-REQ bytes with a corrupt peer. -/
structure RInv (t : RSt S W N Tm M VK SK Sec) : Prop where
  /-- The signed AuthPacks. -/
  goodLog : GoodLog G A₀ X t
  /-- The signed KDCDHKeyInfos. -/
  logK : ∀ p m, m ∈ t.1.logK p →
    ∃ y ∈ t.1.ro.koffs, ∃ n2, m = A₀.dhKeyInfo (G.mul Y (G.pub y)) n2
  /-- The offsets of the client sessions. -/
  cliOffs : ∀ x c, t.1.cli x = some c → c.1 ∈ t.2
  /-- The AS-REQ bytes of the client sessions. -/
  cliRq : ∀ x xs n1 n2 rq, t.1.cli x = some (xs, n1, n2, rq) → ∃ k tm ck σ,
    rq = A₀.asReq (A₀.body x.1 x.2 k n1) (A₀.authPack tm n2 ck (G.mul X (G.pub xs))) σ
  /-- The pairs of the entries and the slots. -/
  entOK : ∀ p ∈ t.1.ro.tab ++ t.1.ro.slots, EntOK A₀ p.1
  /-- The shares of the slots. -/
  slotInv : ∀ p ∈ t.1.ro.slots, SlotInvE G X Y t p
  /-- The pairs of the table are derived by exposed sessions. -/
  tabExp : ∀ p ∈ t.1.ro.tab, TabExpE A₀ t.1 p

/-- The input of the key derivation under RFC 8636. -/
theorem kdfIn_rfc {S' W' N' Tm' M' VK' SK' Sig' Sec' Ct' : Type}
    (A : PkinitAlg S' W' N' Tm' M' VK' SK' Sig' Sec' Ct') (hM : A.mode = .rfc8636)
    (c k : PartyId) (rq rp : M') (Z : W') :
    kdfIn A c k rq rp Z = ⟨Z, some (A.otherInfo c k rq rp)⟩ := by
  unfold kdfIn
  rw [hM]

/-- **A step of the adversary port of the world of the reduction stands for the step of the slot
world**: on the challenge `(g^a, g^b)` with the decision oracle of the group, under RFC 8636 with
injective encodings, the image of a step from an invariant state under `redPhi` is the step of the
slot world from the image of the state. -/
theorem redAdv_map (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S) (t : RSt S W N Tm M VK SK Sec)
    (ht : RInv G A₀ (G.pub a) (G.pub b) t) (e : PEv W N Tm M Sig Ct) :
    (redAdv G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t.1 t.2 e).map
        (fun p => (p.1, redPhi G a p.2)) =
      realAdvK (slotKDF (slotMode (redPhi G a t) e)) (pkinitDHAlg G A₀) true
        (redPhi G a t) e := by
  obtain ⟨s, offs⟩ := t
  have hmap : ∀ {α : Type} (p : PMF (α × PRStT S W N Tm M VK SK Sec (RKdf S W M Sec)))
      (o : PRStT S W N Tm M VK SK Sec (RKdf S W M Sec) → List S),
      (p.map fun q => (q.1, q.2, o q.2)).map (fun p => (p.1, redPhi G a p.2)) =
        p.map fun q => (q.1, q.2.remap (a + ·) (interpT G)) := by
    intro α p o
    rw [PMF.map_comp]
    rfl
  have hcompat : ∀ j : SInp W M, EntOK A₀ j → ∀ p ∈ s.ro.tab ++ s.ro.slots, Compat j p.1 :=
    fun j hj p hp => compat_of_entOK G A₀ hR hS hj (ht.entOK p hp)
  have hM' : (pkinitDHAlg G A₀).mode = .rfc8636 := hM
  change _ = realAdvK _ _ true (s.remap (a + ·) (interpT G)) e
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs, PMF.pure_map]
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs, PMF.pure_map]
    rfl
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs, ltCAt_remap, PMF.map_comp, PMF.map_comp]
    rfl
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs, ltKAt_remap, PMF.map_comp, PMF.map_comp]
    rfl
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs, corruptK_remap]
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun q => offsAfter s q (sid, pid) offs,
      asReqStep_remap _ _ a (fun u => G.mul (G.pub a) (G.pub u)) (fun u => G.mul_pub a u)]
  · simp only [redAdv, realAdvK]
    rw [PMF.map_bind]
    have h := kdcRecvK_remap_draw (pkinitDHAlg G A₀) (a + ·) (interpT G)
      (slotKDF (slotMode s (.kdcRecv sid pid tm n1 n2 X' σ : PEv W N Tm M Sig Ct)))
      (fun y => rKDF G (ddhOracle (gapDHDef G)) (.kdc (slotMode s
        (.kdcRecv sid pid tm n1 n2 X' σ : PEv W N Tm M Sig Ct)) X' (G.mul (G.pub b) (G.pub y))))
      b (fun y => G.mul (G.pub b) (G.pub y)) (fun _ _ => G.pub 0) (fun y => G.mul_pub b y) true s
      (sid, pid) tm n1 n2 X' σ fun r _ => Or.inr fun y rp => by
        change _ = PMF.map _ (rDerive G (ddhOracle (gapDHDef G)) _ s.ro _)
        rw [rDerive_ddh G _ s.ro (sid, pid) _ (hcompat _ ?_)]
        · congr 1
          rw [kdfIn_rfc _ hM', kdfIn_rfc _ hM']
          simp only [sval, RMode.ent, Sum.elim_inr, pdh, KInp.mk.injEq, and_true, G.exp_eq,
            G.mul_eq, DHGroup.dlog_pub]
          ring_nf
        · rintro p hp
          rw [kdfIn_rfc _ hM'] at hp ⊢
          cases hp
          exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    change _ = kdcRecvK (slotKDF (slotMode s (.kdcRecv sid pid tm n1 n2 X' σ :
      PEv W N Tm M Sig Ct))) (pkinitDHAlg G A₀) true (s.remap (a + ·) (interpT G)) (sid, pid) tm
      n1 n2 X' σ
    rw [h, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [PMF.map_comp]
    rfl
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs]
    have h := cliRecvK_remap (pkinitDHAlg G A₀) (a + ·) (interpT G)
      (slotKDF (slotMode s (.cliRecv sid pid Y' σ ct : PEv W N Tm M Sig Ct)))
      (rKDF G (ddhOracle (gapDHDef G))
        (.cli (slotMode s (.cliRecv sid pid Y' σ ct : PEv W N Tm M Sig Ct)) Y'))
      (fun u _ => G.mul (G.pub a) (G.pub u)) true s (sid, pid) Y' σ ct
      fun xs n1 n2 rq hc peer rp => by
        change _ = PMF.map _ (rDerive G (ddhOracle (gapDHDef G)) _ s.ro _)
        rw [rDerive_ddh G _ s.ro (sid, pid) _ (hcompat _ ?_)]
        · congr 1
          rw [kdfIn_rfc _ hM', kdfIn_rfc _ hM']
          simp only [sval, RMode.ent, Sum.elim_inr, pdh, G.mul_eq, DHGroup.dlog_pub]
        · rintro p hp
          rw [kdfIn_rfc _ hM'] at hp ⊢
          cases hp
          obtain ⟨k, tm, ck, σ', hrq⟩ := ht.cliRq _ xs n1 n2 rq hc
          exact ⟨_, _, _, _, _, _, _, _, by rw [hrq]; rfl⟩
    change _ = cliRecvK (slotKDF (slotMode s (.cliRecv sid pid Y' σ ct :
      PEv W N Tm M Sig Ct))) (pkinitDHAlg G A₀) true (s.remap (a + ·) (interpT G)) (sid, pid) Y'
      σ ct
    rw [h]
  · simp only [redAdv, realAdvK]
    rw [hmap _ fun _ => offs, show (s.remap (a + ·) (interpT G)).ro = interpT G s.ro from rfl,
      ← rKDF_query_ddh G .plain _ s.ro i, PMF.map_comp, PMF.map_comp]
    rfl

/-- **A step of the world of the reduction stands for the step of the slot world.** -/
theorem redO_map (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S) (t : RSt S W N Tm M VK SK Sec)
    (ht : RInv G A₀ (G.pub a) (G.pub b) t) (e : POEv W N Tm M Sig Ct) :
    (redO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t e).map
        (Prod.map id (redPhi G a)) =
      (pkinitSlotGame (pkinitDHAlg G A₀)).oracle () (redPhi G a t) e := by
  rcases e with h | e
  · change _ = (realHonK (slotKDF .read) (t.1.remap (a + ·) (interpT G)) h).map
      fun p => (Sum.inl p.1, p.2)
    rw [realHonK_remap (a + ·) (interpT G) (slotKDF .read)
      (rKDF G (ddhOracle (gapDHDef G)) .plain) (fun u x => (PMF.pure_map _ _).symm), PMF.map_comp]
    simp only [redO, PMF.map_comp]
    rfl
  · change _ = (realAdvK (slotKDF (slotMode (redPhi G a t) e)) (pkinitDHAlg G A₀) true
      (redPhi G a t) e).map fun p => (Sum.inr p.1, p.2)
    rw [← redAdv_map G A₀ hR hM hS a b t ht e]
    simp only [redO, PMF.map_comp]
    rfl

omit [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- **The invariant along a step** that grows the state, keeps the client sessions, the signed
AuthPacks and the offsets, records every new KDC offset, signs KDCDHKeyInfos at recorded shares,
and adds entries and slots that satisfy the invariant. -/
theorem RInv.step {X Y : W} {t z : RSt S W N Tm M VK SK Sec} (ht : RInv G A₀ X Y t)
    (hg : Grow t.1 z.1) (hcli : z.1.cli = t.1.cli) (hlogC : z.1.logC = t.1.logC)
    (hoffs : z.2 = t.2) (hkoffs : ∀ y ∈ t.1.ro.koffs, y ∈ z.1.ro.koffs)
    (hlogK : ∀ p m, m ∈ z.1.logK p → m ∈ t.1.logK p ∨
      ∃ y ∈ z.1.ro.koffs, ∃ n2, m = A₀.dhKeyInfo (G.mul Y (G.pub y)) n2)
    (htab : ∀ p ∈ z.1.ro.tab, p ∈ t.1.ro.tab ∨ (EntOK A₀ p.1 ∧ TabExpE A₀ z.1 p))
    (hslots : ∀ p ∈ z.1.ro.slots, p ∈ t.1.ro.slots ∨ (EntOK A₀ p.1 ∧ SlotInvE G X Y z p)) :
    RInv G A₀ X Y z := by
  refine ⟨fun p m hm => ?_, fun p m hm => ?_, fun x c hc => ?_, fun x xs n1 n2 rq hc => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hlogC] at hm
    rw [hoffs]
    exact ht.goodLog p m hm
  · rcases hlogK p m hm with hm | h
    · obtain ⟨y, hy, n2, rfl⟩ := ht.logK p m hm
      exact ⟨y, hkoffs y hy, n2, rfl⟩
    · exact h
  · rw [hcli] at hc
    rw [hoffs]
    exact ht.cliOffs x c hc
  · rw [hcli] at hc
    exact ht.cliRq x xs n1 n2 rq hc
  · rcases List.mem_append.mp hp with hp | hp
    · rcases htab p hp with hp | hp
      · exact ht.entOK p (List.mem_append_left _ hp)
      · exact hp.1
    · rcases hslots p hp with hp | hp
      · exact ht.entOK p (List.mem_append_right _ hp)
      · exact hp.1
  · rcases hslots p hp with hp | hp
    · obtain ⟨U, V, h1, ⟨u, hu, hU⟩, y, hy, hV⟩ := ht.slotInv p hp
      exact ⟨U, V, h1, ⟨u, hoffs ▸ hu, hU⟩, y, hkoffs y hy, hV⟩
    · exact hp.2
  · rcases htab p hp with hp | hp
    · exact (ht.tabExp p hp).mono A₀ hg
    · exact hp.2

omit [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- **The share received by an accepting KDC session with an uncorrupted peer** is a recorded
client share `X · g^u`, on a state whose signed AuthPacks carry recorded client shares. -/
theorem check_good (hS : ShareInj (pkinitDHAlg G A₀)) {X : W} (t : RSt S W N Tm M VK SK Sec)
    (ht : GoodLog G A₀ X t) (x : Inst) (r : Rec Sec) (tm : Tm) (n1 n2 : N) (X' : W) (σ : Sig)
    (hcor : t.1.st.corrupt r.peer = false)
    (c : Bool × PRStT S W N Tm M VK SK Sec (RKdf S W M Sec))
    (hc : c ∈ (kdcCheck (pkinitDHAlg G A₀) true t.1 x r tm n1 n2 X' σ).support)
    (hc1 : c.1 = true) : ∃ u ∈ t.2, X' = G.mul X (G.pub u) := by
  rw [kdcCheck, PMF.support_map] at hc
  obtain ⟨l, hl, rfl⟩ := hc
  have hfl := ltCAt_frame _ t.1 _ l hl
  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, hfl.1, hfl.2.2.1, hcor,
    decide_eq_true_eq] at hc1
  obtain ⟨tm', n2', ck', u, hu, heq⟩ := ht _ _ hc1.2
  exact ⟨u, hu, (hS.authPack_inj _ _ _ _ _ _ _ _ heq).2.2.2⟩

omit [Field S] [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The offsets after a step contain the offsets before. -/
theorem mem_offsAfter {T : Type} (s s' : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (offs : List S) {u : S} (hu : u ∈ offs) : u ∈ offsAfter s s' x offs := by
  unfold offsAfter
  split
  · exact List.mem_cons_of_mem _ hu
  · exact hu

omit [SampleableType W] in
/-- **The steps of the world of the reduction keep its invariant**, under RFC 8636 with injective
AuthPack and KDCDHKeyInfo encodings. -/
theorem redO_rInv (hM : A₀.mode = .rfc8636) (hS : ShareInj (pkinitDHAlg G A₀))
    (t : RSt S W N Tm M VK SK Sec) (ht : RInv G A₀ X Y t) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redO G A₀ O X Y t e).support, RInv G A₀ X Y z.2 := by
  have hM' : (pkinitDHAlg G A₀).mode = .rfc8636 := hM
  intro z hz
  obtain ⟨s, offs⟩ := t
  have hsame : ∀ (s' : PRStT S W N Tm M VK SK Sec (RKdf S W M Sec)), Grow s s' →
      s'.cli = s.cli → s'.logC = s.logC → s'.logK = s.logK → s'.ro = s.ro →
        RInv G A₀ X Y (s', offs) := fun s' hg hcli hlogC hlogK hro =>
    ht.step G A₀ hg hcli hlogC rfl (fun y hy => by rw [hro]; exact hy)
      (fun p m hm => Or.inl (by rw [← hlogK]; exact hm))
      (fun p hp => Or.inl (by rw [← hro]; exact hp)) (fun p hp => Or.inl (by rw [← hro]; exact hp))
  rcases e with h | e
  · simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    obtain ⟨hg, hcli, hlogC, hlogK⟩ := realHonK_frame _ s h q hq
    exact hsame q.2 hg hcli hlogC hlogK (realHonK_ro _ (fun u v => v = u) (fun _ => rfl)
      (fun u x v hv => by
        simp only [rKDF, PMF.support_pure, Set.mem_singleton_iff] at hv
        exact hv) s h q hq)
  simp only [redO, PMF.support_map, Set.mem_image] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  · simp only [redAdv, realAdvK, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact ht
  · simp only [redAdv, realAdvK, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    have hps : (pollStep s.st).1.recs = s.st.recs ∧ (pollStep s.st).1.corrupt = s.st.corrupt := by
      unfold pollStep
      split <;> exact ⟨rfl, rfl⟩
    exact hsame _ ⟨fun p hp => by change (pollStep s.st).1.corrupt p = true; rw [hps.2]; exact hp,
      fun x r hr => ⟨r, by change (pollStep s.st).1.recs x = some r; rw [hps.1]; exact hr, rfl⟩,
      fun x c hc => hc⟩ rfl rfl rfl rfl
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    have hf := ltCAt_frame _ s pid l hl
    exact hsame _ (Grow.of_eq hf.1 hf.2.1) hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    have hf := ltKAt_frame _ s pid l hl
    exact hsame _ (Grow.of_eq hf.1 hf.2.1) hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  · simp only [redAdv, realAdvK, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    obtain ⟨hg, hcli, hlogC, hlogK, hro⟩ := corruptK_frame _ s pid l hl
    exact hsame _ hg hcli hlogC hlogK hro
  · simp only [redAdv, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    obtain ⟨hst, hro, hlogK, hold, hnew⟩ := asReqStep_frame _ s (sid, pid) tm l hl
    have hg : Grow s l.2 :=
      ⟨fun p hp => by rw [hst]; exact hp, fun x r hr => ⟨r, by rw [hst]; exact hr, rfl⟩, hold⟩
    refine ⟨fun p m hm => ?_, fun p m hm => ?_, fun x c hc => ?_, fun x xs n1 n2 rq hc => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
    · rcases asReqStep_support_logC _ s (sid, pid) tm l hl p m hm with
        hm | ⟨u, c, tm', n2, ck, hn, hc, rfl⟩
      · obtain ⟨tm', n2, ck, u, hu, rfl⟩ := ht.goodLog p m hm
        exact ⟨tm', n2, ck, u, mem_offsAfter _ _ _ _ hu, rfl⟩
      · refine ⟨tm', n2, ck, u, ?_, rfl⟩
        simp [offsAfter, hc, hn]
    · rw [hlogK] at hm
      obtain ⟨y, hy, n2, rfl⟩ := ht.logK p m hm
      exact ⟨y, by rw [hro]; exact hy, n2, rfl⟩
    · rcases hnew x c hc with hc' | ⟨rfl, hn, xs, n1, n2, k, tm', ck, σ, rfl⟩
      · exact mem_offsAfter _ _ _ _ (ht.cliOffs x c hc')
      · unfold offsAfter
        rw [hn, hc]
        exact List.mem_cons_self
    · rcases hnew x _ hc with hc' | ⟨rfl, hn, xs', n1', n2', k, tm', ck, σ, he⟩
      · exact ht.cliRq x xs n1 n2 rq hc'
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact ⟨k, tm', ck, σ, rfl⟩
    · exact ht.entOK p (by rw [hro] at hp; exact hp)
    · obtain ⟨U, V, h1, ⟨u, hu, hU⟩, y, hy, hV⟩ := ht.slotInv p (by rw [hro] at hp; exact hp)
      exact ⟨U, V, h1, ⟨u, mem_offsAfter _ _ _ _ hu, hU⟩, y, by rw [hro]; exact hy, hV⟩
    · exact (ht.tabExp p (by rw [hro] at hp; exact hp)).mono A₀ hg
  · simp only [redAdv, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
    obtain ⟨y, -, p, hp, rfl⟩ := hq
    obtain ⟨hg, hcli, hlogK⟩ := kdcRecvK_grow _ _ true s (sid, pid) tm n1 n2 X' σ p hp
    have hlogC := kdcRecvK_support_logC _ _ true s (sid, pid) tm n1 n2 X' σ p hp
    have hlogK' : ∀ q m, m ∈ (p.2.addK y).logK q → m ∈ s.logK q ∨
        ∃ y' ∈ (p.2.addK y).ro.koffs, ∃ n2', m = A₀.dhKeyInfo (G.mul Y (G.pub y')) n2' :=
      fun q m hm => (hlogK q m hm).imp id fun ⟨_, h⟩ => ⟨y, List.mem_cons_self, n2, h⟩
    rcases kdcRecvK_site _ _ true s (sid, pid) tm n1 n2 X' σ p hp with hro |
      ⟨r, c, y₀, σk, rk, hr, hc, hc1, hrk, hro⟩
    · refine ht.step G A₀ hg hcli hlogC rfl (fun y' hy' => ?_) hlogK' (fun q hq => Or.inl ?_)
        (fun q hq => Or.inl ?_)
      · change y' ∈ y :: p.2.ro.koffs
        rw [hro]
        exact List.mem_cons_of_mem _ hy'
      · change q ∈ p.2.ro.tab at hq
        rw [hro] at hq
        exact hq
      · change q ∈ p.2.ro.slots at hq
        rw [hro] at hq
        exact hq
    · obtain ⟨hk, -, -, htab, hslots⟩ := rDerive_support G O _ s.ro _ rk hrk
      have hmode : slotMode s (.kdcRecv sid pid tm n1 n2 X' σ : PEv W N Tm M Sig Ct) =
          if s.st.corrupt r.peer then .read else .draw := by
        simp only [slotMode, hr]
      have hok : EntOK A₀ ((RMode.kdc (slotMode s (.kdcRecv sid pid tm n1 n2 X' σ :
          PEv W N Tm M Sig Ct)) X' (G.mul Y (G.pub y))).ent (kdfIn (pkinitDHAlg G A₀) r.peer pid
          ((pkinitDHAlg G A₀).asReq ((pkinitDHAlg G A₀).body sid r.peer pid n1)
            ((pkinitDHAlg G A₀).authPack tm n2 ((pkinitDHAlg G A₀).cksum
              ((pkinitDHAlg G A₀).body sid r.peer pid n1)) X') σ)
          ((pkinitDHAlg G A₀).asRep ((pkinitDHAlg G A₀).dhKeyInfo (G.mul Y (G.pub y)) n2) σk)
          (G.pub 0))) := by
        rintro p' hp'
        rw [kdfIn_rfc _ hM'] at hp' ⊢
        cases hp'
        exact ⟨_, _, _, _, _, _, _, _, rfl⟩
      refine ht.step G A₀ hg hcli hlogC rfl (fun y' hy' => ?_) hlogK' (fun q hq => ?_)
        (fun q hq => ?_)
      · change y' ∈ y :: p.2.ro.koffs
        rw [hro, hk]
        exact List.mem_cons_of_mem _ hy'
      · change q ∈ p.2.ro.tab at hq
        rw [hro] at hq
        rcases htab q hq with hq | ⟨hm, hj⟩
        · exact Or.inl hq
        · rw [hmode] at hm
          cases hcp : s.st.corrupt r.peer
          · rw [hcp] at hm
            cases hm
          · refine Or.inr ⟨by rw [hj]; exact hok, fun q' oi hq' => ?_⟩
            rw [hj] at hq'
            simp only [RMode.ent, kdfIn, hM, Prod.mk.injEq, Option.some.injEq] at hq'
            exact ⟨r.peer, pid, _, _, hq'.2.symm, Or.inl (hg.1 _ hcp)⟩
      · change q ∈ p.2.ro.slots at hq
        rw [hro] at hq
        rcases hslots q hq with hq | ⟨hm, hj⟩
        · exact Or.inl hq
        · rw [hmode] at hm
          cases hcp : s.st.corrupt r.peer
          · obtain ⟨u, hu, hX'⟩ := check_good G A₀ hS (s, offs) ht.goodLog (sid, pid) r tm n1 n2 X'
              σ hcp c hc hc1
            refine Or.inr ⟨by rw [hj]; exact hok, X', G.mul Y (G.pub y), ?_, ⟨u, hu, hX'⟩, y,
              List.mem_cons_self, rfl⟩
            rw [hj]
            rfl
          · rw [hcp] at hm
            exact absurd rfl hm
  · simp only [redAdv, PMF.support_map, Set.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨hg, hcli, hlogK⟩ := cliRecvK_grow _ _ true s (sid, pid) Y' σ ct p hp
    have hlogC := cliRecvK_support_logC _ _ true s (sid, pid) Y' σ ct p hp
    rcases cliRecvK_site _ _ true s (sid, pid) Y' σ ct p hp with hro |
      ⟨r, xs, n1, n2, rq, rk, hr, hc, hfilt, hrk, hro⟩
    · exact hsame p.2 hg hcli hlogC hlogK hro
    · obtain ⟨hk, -, -, htab, hslots⟩ := rDerive_support G O _ s.ro _ rk hrk
      have hmode : slotMode s (.cliRecv sid pid Y' σ ct : PEv W N Tm M Sig Ct) =
          if s.st.corrupt pid || s.st.corrupt r.peer then .read else .find := by
        simp only [slotMode, hr]
      have hok : EntOK A₀ ((RMode.cli (slotMode s (.cliRecv sid pid Y' σ ct :
          PEv W N Tm M Sig Ct)) Y').ent (kdfIn (pkinitDHAlg G A₀) pid r.peer rq
          ((pkinitDHAlg G A₀).asRep ((pkinitDHAlg G A₀).dhKeyInfo Y' n2) σ)
          (G.mul X (G.pub xs)))) := by
        rintro p' hp'
        rw [kdfIn_rfc _ hM'] at hp' ⊢
        cases hp'
        obtain ⟨k, tm', ck, σ', hrq⟩ := ht.cliRq _ xs n1 n2 rq hc
        exact ⟨_, _, _, _, _, _, _, _, by rw [hrq]; rfl⟩
      refine ht.step G A₀ hg hcli hlogC rfl (fun y' hy' => ?_)
        (fun q m hm => Or.inl (by rw [← hlogK]; exact hm)) (fun q hq => ?_) (fun q hq => ?_)
      · change y' ∈ p.2.ro.koffs
        rw [hro, hk]
        exact hy'
      · change q ∈ p.2.ro.tab at hq
        rw [hro] at hq
        rcases htab q hq with hq | ⟨hm, hj⟩
        · exact Or.inl hq
        · refine Or.inr ⟨by rw [hj]; exact hok, fun q' oi hq' => ?_⟩
          rw [hj] at hq'
          simp only [RMode.ent, kdfIn, hM, Prod.mk.injEq, Option.some.injEq] at hq'
          refine ⟨pid, r.peer, rq, _, hq'.2.symm, ?_⟩
          rw [hmode] at hm
          cases hcp : s.st.corrupt pid
          · cases hcq : s.st.corrupt r.peer
            · rw [hcp, hcq] at hm
              cases hm
            · obtain ⟨r', hr', hpe⟩ := hg.2.1 _ r hr
              exact Or.inr ⟨sid, r', xs, n1, n2, hr', by rw [hpe]; exact hg.1 _ hcq,
                hg.2.2 _ _ hc⟩
          · exact Or.inl (hg.1 _ hcp)
      · change q ∈ p.2.ro.slots at hq
        rw [hro] at hq
        rcases hslots q hq with hq | ⟨hm, hj⟩
        · exact Or.inl hq
        · rw [hmode] at hm
          cases hcp : s.st.corrupt pid
          · cases hcq : s.st.corrupt r.peer
            · obtain ⟨y, hy, n2', heq⟩ := ht.logK _ _ (hfilt rfl hcq)
              obtain ⟨hY, -⟩ := hS.dhKeyInfo_inj _ _ _ _ heq
              refine Or.inr ⟨by rw [hj]; exact hok, G.mul X (G.pub xs), Y', ?_,
                ⟨xs, ht.cliOffs _ _ hc, rfl⟩, y, ?_, hY⟩
              · rw [hj]
                simp only [RMode.ent, kdfIn, hM]
              · change y ∈ p.2.ro.koffs
                rw [hro, hk]
                exact hy
            · rw [hcp, hcq] at hm
              exact absurd rfl hm
          · rw [hcp] at hm
            exact absurd rfl hm
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    obtain ⟨hk, hsl, -, htab⟩ := rKDF_query_support G O .plain s.ro i l hl
    refine ht.step G A₀ (Grow.of_eq rfl rfl) rfl rfl rfl (fun y hy => by
      change y ∈ l.2.koffs
      rw [hk]
      exact hy) (fun p m hm => Or.inl hm) (fun p hp => ?_)
      (fun p hp => Or.inl (by change p ∈ l.2.slots at hp; rw [hsl] at hp; exact hp))
    rcases htab p hp with hp | hp
    · exact Or.inl hp
    · refine Or.inr ⟨fun q hq => ?_, fun q oi hq => ?_⟩
      · rw [hp] at hq
        cases hq
      · rw [hp] at hq
        cases hq

end World

/-! ## The query at a slot -/

section Hit

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N] [Nonempty N]
  [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec]

/-- The table of a slotted state receives the input of a slot (the left part of `SlotBadT`). -/
def TabHit (u u' : SlotT W M Sec) : Prop :=
  ∃ i k, u'.1 = (i, k) :: u.1 ∧ (u.2.lookup i).isSome

/-- **The query at a slot**: a query of the adversary at which the table receives the input of a
slot. -/
def KHit (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) : Prop :=
  (∃ i, e = .inr (.kdf i)) ∧ TabHit s.ro z.2.ro

omit [Fintype Sec] [Nonempty Sec] in
/-- No state makes a transition `TabHit` to itself. -/
theorem not_tabHit_self (u : SlotT W M Sec) : ¬ TabHit u u := by
  rintro ⟨i, k, h, -⟩
  exact List.cons_ne_self _ _ h.symm

/-- **A collision of a client slot**: a step `cliRecv` at which a slot is recorded at an input
that the slots or the table hold. -/
def CHit (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) : Prop :=
  (∃ sid pid Y σ ct, e = .inr (.cliRecv sid pid Y σ ct)) ∧ SlotColl s.ro z.2.ro

/-- **A collision of a KDC slot**: a step `kdcRecv` at which a slot is recorded at an input that
the slots or the table hold. -/
def KColl (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) : Prop :=
  (∃ sid pid t n1 n2 X σ, e = .inr (.kdcRecv sid pid t n1 n2 X σ)) ∧ SlotColl s.ro z.2.ro

omit [Fintype Sec] [Nonempty Sec] in
/-- No transition `SlotColl` keeps the slots. -/
theorem not_slotColl_self' (u u' : SlotT W M Sec) (h : u'.2 = u.2) : ¬ SlotColl u u' := by
  rintro ⟨i, k, h', -⟩
  rw [h] at h'
  exact List.cons_ne_self _ _ h'.symm

omit [Fintype Sec] [Nonempty Sec] in
/-- No state makes a transition `SlotColl` to itself. -/
theorem not_slotColl_self (u : SlotT W M Sec) : ¬ SlotColl u u :=
  not_slotColl_self' u u rfl

/-- Reading the slots and the table keeps the slots. -/
theorem slotDerive_slots (u : SlotT W M Sec) (i : KInp W M) :
    ∀ q ∈ (slotDerive u i).support, q.2.2 = u.2 := by
  intro q hq
  unfold slotDerive at hq
  split at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl
  · rw [PMF.support_map] at hq
    obtain ⟨p, -, rfl⟩ := hq
    rfl

/-- The key derivations of the sessions in a slot world never put a slot input into the
table. -/
theorem slotKDF_derive_not_tabHit (m : SlotMode) (u : SlotT W M Sec) (x : Inst) (i : KInp W M) :
    ∀ q ∈ ((slotKDF m).derive u x i).support, ¬ TabHit u q.2 := by
  have hdraw : ∀ q ∈ (slotDraw u i).support, ¬ TabHit u q.2 := by
    intro q hq
    simp only [slotDraw, PMF.support_map] at hq
    obtain ⟨k, -, rfl⟩ := hq
    rintro ⟨i', k', h, -⟩
    exact List.cons_ne_self _ _ h.symm
  intro q hq
  change q ∈ (match m with
    | .read => slotDerive u i
    | .draw => slotDraw u i
    | .find => slotFind u i).support at hq
  cases m
  · simp only [slotDerive] at hq
    split at hq
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact not_tabHit_self _
    · rename_i hs
      simp only [roAt] at hq
      split at hq
      · rw [PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        exact not_tabHit_self _
      · rw [PMF.support_map] at hq
        obtain ⟨v, hv, rfl⟩ := hq
        rw [PMF.support_map] at hv
        obtain ⟨k, -, rfl⟩ := hv
        rintro ⟨i', k', h, hi⟩
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rw [← h.1.1, hs] at hi
        exact absurd hi (by simp)
  · exact hdraw q hq
  · simp only [slotFind] at hq
    split at hq
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact not_tabHit_self _
    · exact hdraw q hq

/-- **The bad transition of the slot world is a query at a slot, a collision of a KDC slot or a
collision of a client slot.** -/
theorem slotBad_split (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
    (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ ((pkinitSlotGame A).oracle () s e).support, SlotBadT s.ro z.2.ro →
      KHit s e z ∨ KColl s e z ∨ CHit s e z := by
  intro z hz hb
  rcases hb with ht | hc
  · left
    refine ⟨?_, ht⟩
    rcases e with h | e
    · simp only [pkinitSlotGame, PMF.support_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      exact absurd ht (realHonK_ro (slotKDF .read) (fun u u' => ¬ TabHit u u') not_tabHit_self
        (fun u x v hv => by
          simp only [slotKDF, PMF.support_pure, Set.mem_singleton_iff] at hv
          subst hv
          exact not_tabHit_self _) s h q hq)
    · simp only [pkinitSlotGame, PMF.support_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      rcases realAdvK_ro A _ (fun u u' => ¬ TabHit u u') not_tabHit_self
        (slotKDF_derive_not_tabHit _) true s e q hq with ⟨i, rfl⟩ | hn
      · exact ⟨i, rfl⟩
      · exact absurd ht hn
  · right
    rcases e with h | e
    · simp only [pkinitSlotGame, PMF.support_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      exact absurd hc (realHonK_ro (slotKDF .read) (fun u u' => ¬ SlotColl u u') not_slotColl_self
        (fun u x v hv => by
          simp only [slotKDF, PMF.support_pure, Set.mem_singleton_iff] at hv
          subst hv
          exact not_slotColl_self _) s h q hq)
    rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
      ⟨sid, pid, Y', σ, ct⟩ | i
    rotate_left 6
    · exact Or.inl ⟨⟨sid, pid, tm, n1, n2, X', σ, rfl⟩, hc⟩
    · exact Or.inr ⟨⟨sid, pid, Y', σ, ct, rfl⟩, hc⟩
    · simp only [pkinitSlotGame, PMF.support_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      simp only [realAdvK, PMF.support_map, Set.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      change p ∈ ((roAt s.ro.1 i).map _).support at hp
      rw [PMF.support_map] at hp
      obtain ⟨p', -, rfl⟩ := hp
      exact absurd hc (not_slotColl_self' _ _ rfl)
    all_goals
      simp only [pkinitSlotGame, PMF.support_map] at hz
      obtain ⟨q, hq, rfl⟩ := hz
      rcases realAdvK_ro A _ (fun u u' => u'.2 = u.2) (fun _ => rfl)
        (fun u x i' q' hq' => slotDerive_slots u i' q' hq') true s _ q hq with ⟨i', hi'⟩ | hn
      · cases hi'
      · exact absurd hc (not_slotColl_self' _ _ hn)

end Hit

/-! ## The extraction of the reduction -/

section Extract

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
  (O : W → W → W → Bool) (X Y : W)

/-- The table, the client offsets and the KDC offsets of `t` are kept in `t'`. -/
def RMono (t t' : RSt S W N Tm M VK SK Sec) : Prop :=
  (∀ p ∈ t.1.ro.tab, p ∈ t'.1.ro.tab) ∧ (∀ u ∈ t.2, u ∈ t'.2) ∧
    ∀ y ∈ t.1.ro.koffs, y ∈ t'.1.ro.koffs

omit [SampleableType W] in
/-- **The steps of the world of the reduction keep the table and the offsets.** -/
theorem redO_mono (t : RSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redO G A₀ O X Y t e).support, RMono t z.2 := by
  intro z hz
  obtain ⟨s, offs⟩ := t
  have hsame : ∀ s' : PRStT S W N Tm M VK SK Sec (RKdf S W M Sec), s'.ro = s.ro →
      RMono (s, offs) (s', offs) := fun s' h =>
    ⟨fun p hp => by change p ∈ s'.ro.tab; rw [h]; exact hp, fun u hu => hu,
      fun y hy => by change y ∈ s'.ro.koffs; rw [h]; exact hy⟩
  rcases e with h | e
  · simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    exact hsame _ (realHonK_ro _ (fun u v => v = u) (fun _ => rfl) (fun u x v hv => by
      simp only [rKDF, PMF.support_pure, Set.mem_singleton_iff] at hv
      exact hv) s h q hq)
  simp only [redO, PMF.support_map, Set.mem_image] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  · simp only [redAdv, realAdvK, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hsame s rfl
  · simp only [redAdv, realAdvK, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact hsame _ rfl
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    exact hsame _ (ltCAt_frame _ s pid l hl).2.2.2.2
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    exact hsame _ (ltKAt_frame _ s pid l hl).2.2.2.2
  · simp only [redAdv, realAdvK, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    exact hsame _ (corruptK_frame _ s pid l hl).2.2.2.2
  · simp only [redAdv, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    have hro := (asReqStep_frame _ s (sid, pid) tm l hl).2.1
    exact ⟨fun p hp => by change p ∈ l.2.ro.tab; rw [hro]; exact hp,
      fun u hu => mem_offsAfter _ _ _ _ hu,
      fun y hy => by change y ∈ l.2.ro.koffs; rw [hro]; exact hy⟩
  · simp only [redAdv, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq
    obtain ⟨y, -, p, hp, rfl⟩ := hq
    rcases kdcRecvK_site _ _ true s (sid, pid) tm n1 n2 X' σ p hp with hro |
      ⟨r, c, y₀, σk, rk, -, -, -, hrk, hro⟩
    · exact ⟨fun q hq => by change q ∈ p.2.ro.tab; rw [hro]; exact hq, fun u hu => hu,
        fun y' hy' => by
          change y' ∈ y :: p.2.ro.koffs
          rw [hro]
          exact List.mem_cons_of_mem _ hy'⟩
    · obtain ⟨hk, htab, -⟩ := rDerive_support G O _ s.ro _ rk hrk
      exact ⟨fun q hq => by change q ∈ p.2.ro.tab; rw [hro]; exact htab q hq, fun u hu => hu,
        fun y' hy' => by
          change y' ∈ y :: p.2.ro.koffs
          rw [hro, hk]
          exact List.mem_cons_of_mem _ hy'⟩
  · simp only [redAdv, PMF.support_map, Set.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rcases cliRecvK_site _ _ true s (sid, pid) Y' σ ct p hp with hro |
      ⟨r, xs, n1, n2, rq, rk, -, -, -, hrk, hro⟩
    · exact hsame _ hro
    · obtain ⟨hk, htab, -⟩ := rDerive_support G O _ s.ro _ rk hrk
      exact ⟨fun q hq => by change q ∈ p.2.ro.tab; rw [hro]; exact htab q hq, fun u hu => hu,
        fun y' hy' => by change y' ∈ p.2.ro.koffs; rw [hro, hk]; exact hy'⟩
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, hl, rfl⟩ := hq
    obtain ⟨hk, -, htab, -⟩ := rKDF_query_support G O .plain s.ro i l hl
    exact ⟨fun q hq => htab q hq, fun u hu => hu,
      fun y' hy' => by change y' ∈ l.2.koffs; rw [hk]; exact hy'⟩

/-- The known DH value of a table entry, if it has one. -/
def knownZ (p : SInp W M × Sec) : List W := p.1.1.elim (fun Z => [Z]) fun _ => []

/-- The candidates of the extraction: `Z · (X^y · Y^u · g^{u y})^{-1}` for a known DH value `Z`
of the table, a client offset `u` and a KDC offset `y`. -/
def cands (t : RSt S W N Tm M VK SK Sec) : List W :=
  t.1.ro.tab.flatMap fun p => (knownZ p).flatMap fun Z => t.2.flatMap fun u =>
    t.1.ro.koffs.map fun y =>
      G.mul Z (G.exp (G.mul (G.mul (G.exp X y) (G.exp Y u)) (G.pub (u * y))) (-1))

/-- **The extraction event**: a candidate that the decision oracle accepts at `(X, Y)`. -/
def RGood (t : RSt S W N Tm M VK SK Sec) : Prop := ∃ c ∈ cands G X Y t, O X Y c = true

/-- **The extraction of the reduction**: the first candidate that the decision oracle accepts at
`(X, Y)`; `X` when there is none. -/
def extractR (t : RSt S W N Tm M VK SK Sec) : W :=
  ((cands G X Y t).find? fun c => O X Y c).getD X

omit [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The extraction event persists along the steps of the world of the reduction. -/
theorem rGood_mono {t t' : RSt S W N Tm M VK SK Sec} (h : RMono t t')
    (hg : RGood G O X Y t) : RGood G O X Y t' := by
  obtain ⟨c, hc, ho⟩ := hg
  refine ⟨c, ?_, ho⟩
  simp only [cands, List.mem_flatMap, List.mem_map] at hc ⊢
  obtain ⟨p, hp, Z, hZ, u, hu, y, hy, rfl⟩ := hc
  exact ⟨p, h.1 p hp, Z, hZ, u, h.2.1 u hu, y, h.2.2 y hy, rfl⟩

omit [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- On the extraction event the extraction outputs an accepted candidate. -/
theorem extractR_of_good {t : RSt S W N Tm M VK SK Sec} (h : RGood G O X Y t) :
    O X Y (extractR G O X Y t) = true := by
  obtain ⟨c, hc, ho⟩ := h
  have hs : ((cands G X Y t).find? fun c => O X Y c).isSome :=
    List.find?_isSome.mpr ⟨c, hc, ho⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  simp only [extractR, hv, Option.getD_some]
  exact List.find?_some hv

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- **A known DH value of two shares with recorded offsets gives the extraction event**: on the
challenge `(g^a, g^b)`, a known value `Z` of the table equal to the DH value of `g^a · g^u` and
`g^b · g^y` with `u` and `y` recorded. -/
theorem rGood_of_known (a b : S) (t : RSt S W N Tm M VK SK Sec) (Z : W) (oi : Option M) (k : Sec)
    (hZ : ((.inl Z, oi), k) ∈ t.1.ro.tab) (u : S) (hu : u ∈ t.2) (y : S) (hy : y ∈ t.1.ro.koffs)
    (hval : Z = pdh G (G.mul (G.pub a) (G.pub u)) (G.mul (G.pub b) (G.pub y))) :
    RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t := by
  refine ⟨_, List.mem_flatMap.mpr ⟨_, hZ, List.mem_flatMap.mpr ⟨Z, List.mem_singleton_self _,
    List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨y, hy, rfl⟩⟩⟩⟩, ?_⟩
  rw [ddhOracle_pub, decide_eq_true_eq, hval]
  simp only [pdh, G.exp_eq, G.mul_eq, DHGroup.dlog_pub]
  congr 1
  ring

/-- **A query at a slot gives the extraction event**: on the challenge `(g^a, g^b)` with the
decision oracle of the group, a step of the world of the reduction from an invariant state whose
image is a query at a slot reaches the extraction event. -/
theorem khit_good (a b : S) (t : RSt S W N Tm M VK SK Sec)
    (ht : RInv G A₀ (G.pub a) (G.pub b) t) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t e).support,
      KHit (redPhi G a t) e (z.1, redPhi G a z.2) →
        RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) z.2 := by
  intro z hz ⟨⟨i, hi⟩, i', k', hcons, hlk⟩
  subst hi
  obtain ⟨s, offs⟩ := t
  simp only [redO, redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hz
  obtain ⟨q, hq, rfl⟩ := hz
  change q ∈ ((sroAt G _ s.ro.tab (sconst i)).map _).support at hq
  rw [PMF.support_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  unfold sroAt at hp
  split at hp
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact absurd hcons.symm (List.cons_ne_self _ _)
  · rw [PMF.support_map] at hp
    obtain ⟨k, -, rfl⟩ := hp
    change ((sconst i, k) :: s.ro.tab).map (svalE G) = (i', k') :: s.ro.tab.map (svalE G)
      at hcons
    simp only [List.map_cons, svalE, sval_sconst, List.cons.injEq, Prod.mk.injEq] at hcons
    obtain ⟨⟨rfl, -⟩, -⟩ := hcons
    change (s.ro.slots.map (svalE G)).lookup i |>.isSome at hlk
    rw [List.lookup_isSome_iff] at hlk
    obtain ⟨e, he, hie⟩ := hlk
    simp only [List.mem_map] at he
    obtain ⟨w, hw, rfl⟩ := he
    rw [beq_iff_eq] at hie
    obtain ⟨U, V, h1, ⟨u, hu, rfl⟩, y, hy, rfl⟩ := ht.slotInv w hw
    refine rGood_of_known G a b _ i.z i.oi k List.mem_cons_self u hu y hy ?_
    have hz : (sval G w.1).z = i.z := (congrArg KInp.z hie).symm
    rw [← hz]
    simp only [sval, h1, Sum.elim_inr]

omit [Fintype S] [SampleableType W] in
/-- A read of the slots and the table keeps the slots. -/
theorem sDerive_slots (u : RKdf S W M Sec) (j : SInp W M) :
    ∀ q ∈ (sDerive G O u j).support, q.2.slots = u.slots := by
  intro q hq
  unfold sDerive at hq
  split at hq
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl
  · rw [PMF.support_map] at hq
    obtain ⟨p, -, rfl⟩ := hq
    rfl

/-- **A collision of a client slot gives the extraction event**: on the challenge `(g^a, g^b)`
with the decision oracle of the group, under RFC 8636 with injective encodings, a step of the
world of the reduction from an invariant state whose image is a collision of a client slot reaches
the extraction event. The input of the client is a pair of its share `g^a · g^u` and a KDC share
`g^b · g^y`; the table entry at that input is a known value, since an entry of a session at the
AS-REQ bytes of the client is derived by an exposed session. -/
theorem chit_good (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S) (t : RSt S W N Tm M VK SK Sec)
    (ht : RInv G A₀ (G.pub a) (G.pub b) t) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t e).support,
      CHit (redPhi G a t) e (z.1, redPhi G a z.2) →
        RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) z.2 := by
  intro z hz ⟨⟨sid, pid, Y', σ, ct, he⟩, i', k', hcons, hlk⟩
  subst he
  obtain ⟨s, offs⟩ := t
  simp only [redO, redAdv, PMF.map_comp, PMF.support_map, Set.mem_image] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have hslot : ∀ u : RKdf S W M Sec, u.slots = s.ro.slots → p.2.ro = u → False := by
    intro u hu hpu
    change (interpT G p.2.ro).2 = _ at hcons
    rw [hpu] at hcons
    simp only [interpT, hu] at hcons
    exact List.cons_ne_self _ _ hcons.symm
  rcases cliRecvK_site _ _ true s (sid, pid) Y' σ ct p hp with hro |
    ⟨r, xs, n1, n2, rq, rk, hr, hc, hfilt, hrk, hro⟩
  · exact (hslot s.ro rfl hro).elim
  have hmode : slotMode s (.cliRecv sid pid Y' σ ct : PEv W N Tm M Sig Ct) =
      if s.st.corrupt pid || s.st.corrupt r.peer then .read else .find := by
    simp only [slotMode, hr]
  change rk ∈ (rDerive G _ (slotMode s (.cliRecv sid pid Y' σ ct : PEv W N Tm M Sig Ct)) s.ro
    _).support at hrk
  rw [hmode] at hrk
  cases hcp : s.st.corrupt pid <;> cases hcq : s.st.corrupt r.peer <;>
    simp only [hcp, hcq, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true,
      ↓reduceIte] at hrk
  rotate_left
  · exact (hslot rk.2 (sDerive_slots G _ s.ro _ rk hrk) hro).elim
  · exact (hslot rk.2 (sDerive_slots G _ s.ro _ rk hrk) hro).elim
  · exact (hslot rk.2 (sDerive_slots G _ s.ro _ rk hrk) hro).elim
  have hfind : ∀ j : SInp W M, rk ∈ (rDerive G (ddhOracle (gapDHDef G)) .find s.ro j).support →
      j = (.inr (G.mul (G.pub a) (G.pub xs), Y'),
        some (A₀.otherInfo pid r.peer rq (A₀.asRep (A₀.dhKeyInfo Y' n2) σ))) →
      RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) (p.2, offs) := by
    intro j hrk' hj
    have hokj : EntOK A₀ j := by
      rintro q hq
      rw [hj] at hq ⊢
      cases hq
      obtain ⟨k, tm', ck, σ', hrq⟩ := ht.cliRq _ xs n1 n2 rq hc
      exact ⟨_, _, _, _, _, _, _, _, by rw [hrq]⟩
    have hcomp : ∀ q ∈ s.ro.slots, Compat j q.1 := fun q hq =>
      compat_of_entOK G A₀ hR hS hokj (ht.entOK q (List.mem_append_right _ hq))
    change rk ∈ (sFind G _ s.ro j).support at hrk'
    unfold sFind at hrk'
    rcases hsl : slook G (ddhOracle (gapDHDef G)) j s.ro.slots with _ | k₀
    · rw [hsl] at hrk'
      change rk ∈ ((PMF.uniformFintype Sec).map _).support at hrk'
      rw [PMF.support_map] at hrk'
      obtain ⟨k, -, rfl⟩ := hrk'
      have hnone : (s.ro.slots.map (svalE G)).lookup (sval G j) = none := by
        have h := slook_ddh G j s.ro.slots hcomp
        rw [hsl] at h
        exact h.symm
      change (interpT G p.2.ro).2 = _ at hcons
      rw [hro] at hcons
      simp only [interpT, List.map_cons, List.cons.injEq] at hcons
      obtain ⟨hi, -⟩ := hcons
      change (List.lookup i' ((interpT G s.ro).2 ++ (interpT G s.ro).1)).isSome = true at hlk
      simp only [interpT, ← (Prod.mk.inj hi).1, List.lookup_append, hnone, Option.none_or] at hlk
      rw [List.lookup_isSome_iff] at hlk
      obtain ⟨e, he, hie⟩ := hlk
      simp only [List.mem_map] at he
      obtain ⟨⟨⟨wv, woi⟩, wk⟩, hw, rfl⟩ := he
      rw [beq_iff_eq] at hie
      rw [hj] at hie
      rcases wv with Z | q
      · simp only [svalE, sval, Sum.elim_inl, id, Sum.elim_inr, KInp.mk.injEq] at hie
        obtain ⟨y, hy, n2', heq⟩ := ht.logK _ _ (hfilt rfl hcq)
        obtain ⟨hY, -⟩ := hS.dhKeyInfo_inj _ _ _ _ heq
        refine rGood_of_known G a b _ Z woi wk (by rw [hro]; exact hw) xs
          (ht.cliOffs _ _ hc) y (by rw [hro]; exact hy) ?_
        rw [← hie.1, hY]
      · simp only [svalE, sval, Sum.elim_inr, KInp.mk.injEq] at hie
        obtain ⟨c, k₁, rq', rp', hoi, hcase⟩ := ht.tabExp _ hw q _ (by rw [← hie.2])
        obtain ⟨hpc, hrqe⟩ := hR.otherInfo_inj _ _ _ _ _ _ _ _ hoi
        subst hpc hrqe
        rcases hcase with hcc | ⟨sid', r', xs', n1', n2', hr', hcr', hcl'⟩
        · rw [hcc] at hcp
          cases hcp
        · obtain ⟨k₂, tm₂, ck₂, σ₂, hrq₂⟩ := ht.cliRq (sid', pid) xs' n1' n2' rq hcl'
          obtain ⟨k₃, tm₃, ck₃, σ₃, hrq₃⟩ := ht.cliRq (sid, pid) xs n1 n2 rq hc
          obtain ⟨hbd, -, -⟩ := hR.asReq_inj _ _ _ _ _ _ (hrq₂.symm.trans hrq₃)
          have hsid : sid' = sid := hR.body_sid _ _ _ _ _ _ _ _ hbd
          subst hsid
          rw [hr] at hr'
          cases hr'
          rw [hcr'] at hcq
          cases hcq
    · rw [hsl] at hrk'
      rw [PMF.support_pure, Set.mem_singleton_iff] at hrk'
      subst hrk'
      exact (hslot s.ro rfl hro).elim
  exact hfind _ hrk (by simp only [RMode.ent, kdfIn, hM])

end Extract

/-! ## The gap Diffie–Hellman reduction -/

section Red

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The output distribution of the reduction**: the extraction from the final state of a run of
`B` against the world of the reduction on the challenge `(X, Y)` with the decision oracle `O`. -/
noncomputable def pkinitGdhOut (O : W → W → W → Bool) (X Y : W)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) : PMF W :=
  (OracleAdv.run (redO G A₀ O X Y) B (redInit G O)).map fun p => extractR G O X Y p.2

/-- **The gap Diffie–Hellman reduction** of the oracle adversary `B` against the slot world: on
the challenge `(X, Y)` with the decision oracle `O`, it runs `B` against the world of the
reduction (`redO`), where every client share is `X · g^u`, every KDC session with an uncorrupted
peer has the share `Y · g^y`, and the inputs of the key derivation that need the secret of `X`
are symbolic and compared with `O`; it outputs the first `w · w'^{-1}` that `O` accepts at
`(X, Y)` for a table entry with the value `w` and a slot with the factor `w'` (`extractR`). -/
noncomputable def pkinitGdhRed
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    GapDH_Adversary W :=
  fun O X Y => liftPMF (pkinitGdhOut G A₀ O X Y B)

/-- **The advantage of the reduction** as a probability over the challenge exponents. -/
theorem gapDH_advantage_pkinitGdhRed
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    GapDH_Advantage (gapDHDef G) (pkinitGdhRed G A₀ B) =
      ((PMF.uniformFintype S).bind fun x => (PMF.uniformFintype S).bind fun y =>
        (pkinitGdhOut G A₀ (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
          fun c => decide (c = G.pub (x * y))) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  have hk : (gapDHDef G).keygen =
      liftPMF ((PMF.uniformFintype S).map fun s => (G.pub s, G.pub s)) := rfl
  simp only [SPComp.monad_bind_eq, pkinitGdhRed, hk]
  rw [liftPMF_bind_apply, PMF.bind_map]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.map_comp, cdh_pub, ← PMF.bind_pure_comp]
  congr 1
  funext c
  simp only [Function.comp_apply]
  exact (congrArg (fun b => PMF.pure (some (b, h))) (decide_eq_decide.mpr Iff.rfl) :)

omit [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] in
/-- The initial state of the world of the reduction satisfies its invariant. -/
theorem rInv_init (O : W → W → W → Bool) (X Y : W) :
    RInv G A₀ X Y (redInit G O : RSt S W N Tm M VK SK Sec) := by
  refine ⟨fun p m hm => ?_, fun p m hm => ?_, fun x c hc => ?_, fun x xs n1 n2 rq hc => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;>
    first
      | simp [redInit, pInitK, rKDF] at hm
      | simp [redInit, pInitK, rKDF] at hc
      | simp [redInit, pInitK, rKDF] at hp

/-- The event of the slot world that the reduction extracts from: a query at a slot or a
collision of a client slot. -/
def XHit (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) : Prop :=
  KHit s e z ∨ CHit s e z

open Classical in
/-- **The extracted events at fixed challenge exponents**: the flag of a query at a slot or a
collision of a client slot in the slot world is set at most with the probability that the
reduction on `(g^a, g^b)` outputs `g^{ab}`. -/
theorem xhit_le_red (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen XHit ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      ((pkinitGdhOut G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) B).map
        fun c => decide (c = G.pub (a * b))) true := by
  set O₂ := redO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) (Sig := Sig) (Ct := Ct)
  set Φ := redPhi G a (N := N) (Tm := Tm) (VK := VK) (SK := SK) (W := W) (M := M) (Sec := Sec)
  have hinit : (pkinitSlotGame (pkinitDHAlg G A₀)).init =
      Φ (redInit G (ddhOracle (gapDHDef G))) := rfl
  have hmap := OracleAdv.run_map_state_of_inv
    (OracleAdv.flagWhen (fun s e z => XHit (Φ s) e (z.1, Φ z.2)) O₂)
    (OracleAdv.flagWhen XHit ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ()))
    (Prod.map Φ id) (fun st => RInv G A₀ (G.pub a) (G.pub b) st.1)
    (fun st e hst x hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact redO_rInv G A₀ _ _ _ hM hS st.1 hst e z hz)
    (fun st e hst => by
      simp only [OracleAdv.flagWhen, Prod.map_fst]
      rw [← redO_map G A₀ hR hM hS a b st.1 hst e, PMF.map_comp, PMF.map_comp]
      rfl)
    B (redInit G (ddhOracle (gapDHDef G)), false) (rInv_init G A₀ _ _ _)
  rw [hinit]
  change _ ≤ _
  rw [show ((Φ (redInit G (ddhOracle (gapDHDef G))), false) :
      PRStT S W N Tm M VK SK Sec (SlotT W M Sec) × Bool) =
    Prod.map Φ id (redInit G (ddhOracle (gapDHDef G)), false) from rfl,
    ← hmap, PMF.toOuterMeasure_map_apply]
  refine (OracleAdv.run_flagWhen_le_of_inv O₂ _
    (fun _ _ z => RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) z.2)
    (RInv G A₀ (G.pub a) (G.pub b)) (fun s e hs z hz => ?_) B _ (rInv_init G A₀ _ _ _)).trans ?_
  · by_cases hk : XHit (Φ s) e (z.1, Φ z.2)
    · rcases hk with hk | hk
      · exact Or.inl (khit_good G A₀ a b s hs e z hz hk)
      · exact Or.inl (chit_good G A₀ hR hM hS a b s hs e z hz hk)
    · exact Or.inr ⟨hk, redO_rInv G A₀ _ _ _ hM hS s hs e z hz⟩
  · refine (AKE.X3DHSquareGDH.run_flag_le_final O₂ _ (fun s e hs z hz =>
      rGood_mono G _ _ _ (redO_mono G A₀ _ _ _ s e z hz) hs) B _).trans ?_
    rw [pkinitGdhOut, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun p hp => ?_
    have h := extractR_of_good G _ _ _ hp.1
    simp only [ddhOracle, decide_eq_true_eq, cdh_pub] at h
    simp [h]

open Classical in
/-- **The extracted events under gap Diffie–Hellman**: the flag of a query at a slot or a
collision of a client slot in the slot world is set at most with the advantage of the reduction
`pkinitGdhRed`. -/
theorem xhit_le_gapDH (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀))
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen XHit ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      GapDH_Advantage (gapDHDef G) (pkinitGdhRed G A₀ B) := by
  rw [gapDH_advantage_pkinitGdhRed, PMF.bind_apply]
  set F := (OracleAdv.run (OracleAdv.flagWhen XHit ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ()))
    B ((pkinitSlotGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true}
  calc F = ∑' a : S, PMF.uniformFintype S a * F := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun a => by
        gcongr
        rw [PMF.bind_apply]
        calc F = ∑' b : S, PMF.uniformFintype S b * F := by
              simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := tsum_le_tsum fun b => by
              gcongr
              exact xhit_le_red G A₀ hR hM hS a b B

open Classical in
/-- **A flag of the slot world is the flag of its image in the world of the reduction.** -/
theorem flag_transfer (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S)
    (bad : PRStT S W N Tm M VK SK Sec (SlotT W M Sec) → POEv W N Tm M Sig Ct →
      POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec) → Prop)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen bad ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} =
      (OracleAdv.run (OracleAdv.flagWhen
        (fun s e z => bad (redPhi G a s) e (z.1, redPhi G a z.2))
        (redO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b))) B
        (redInit G (ddhOracle (gapDHDef G)), false)).toOuterMeasure
          {y | y.2.2 = true} := by
  set Φ := redPhi G a (N := N) (Tm := Tm) (VK := VK) (SK := SK) (W := W) (M := M) (Sec := Sec)
  have hmap := OracleAdv.run_map_state_of_inv
    (OracleAdv.flagWhen (fun s e z => bad (Φ s) e (z.1, Φ z.2))
      (redO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) (Sig := Sig) (Ct := Ct)))
    (OracleAdv.flagWhen bad ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ()))
    (Prod.map Φ id) (fun st => RInv G A₀ (G.pub a) (G.pub b) st.1)
    (fun st e hst x hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact redO_rInv G A₀ _ _ _ hM hS st.1 hst e z hz)
    (fun st e hst => by
      simp only [OracleAdv.flagWhen, Prod.map_fst]
      rw [← redO_map G A₀ hR hM hS a b st.1 hst e, PMF.map_comp, PMF.map_comp]
      rfl)
    B (redInit G (ddhOracle (gapDHDef G)), false) (rInv_init G A₀ _ _ _)
  have hinit : (pkinitSlotGame (pkinitDHAlg G A₀)).init =
      Φ (redInit G (ddhOracle (gapDHDef G))) := rfl
  rw [hinit]
  change _ = _
  rw [show ((Φ (redInit G (ddhOracle (gapDHDef G))), false) :
      PRStT S W N Tm M VK SK Sec (SlotT W M Sec) × Bool) =
    Prod.map Φ id (redInit G (ddhOracle (gapDHDef G)), false) from rfl,
    ← hmap, PMF.toOuterMeasure_map_apply]
  rfl

end Red

/-! ## The collision of a slot -/

section Coll

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

omit [Field S] [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- An event of a bind is at most `c` when it is at most `c` after every point of the prefix. -/
theorem toOuterMeasure_bind_le {α β : Type} (p : PMF α) (f : α → PMF β) (E : Set β)
    (c : ℝ≥0∞) (h : ∀ a ∈ p.support, (f a).toOuterMeasure E ≤ c) :
    (p.bind f).toOuterMeasure E ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' a, p a * (f a).toOuterMeasure E ≤ ∑' a, p a * c := tsum_le_tsum fun a => by
        by_cases ha : a ∈ p.support
        · exact mul_le_mul_right (h a ha) _
        · simp [(PMF.apply_eq_zero_iff _ _).2 ha]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Field S] [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- An event no point of the support meets has probability zero. -/
theorem toOuterMeasure_eq_zero_of {α : Type} (p : PMF α) (E : Set α)
    (h : ∀ a ∈ p.support, a ∉ E) : p.toOuterMeasure E = 0 :=
  (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_left.mpr fun a ha he => h a ha he)

omit [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- An event of a bind after a uniform scalar that only the points of `T` can meet has at most the
probability of `T`. -/
theorem uniform_bind_le {β : Type} (F : S → PMF β) (E : Set β) (T : Set S)
    (h : ∀ y, y ∉ T → (F y).toOuterMeasure E = 0) :
    ((PMF.uniformFintype S).bind F).toOuterMeasure E ≤ (PMF.uniformFintype S).toOuterMeasure T := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun y => ?_
  by_cases hy : y ∈ T
  · rw [Set.indicator_of_mem hy]
    exact (mul_le_mul_right (AKE.X3DHSquareGDH.toOuterMeasure_le_one _ _) _).trans
      (by rw [mul_one])
  · rw [h y hy, mul_zero]
    exact zero_le

/-- **A new KDC slot collides with probability at most the number of entries over `|S|`**: in the
world of the reduction at the zero exponents, without a zero client offset, the step `kdcRecv`,
which draws the KDC secret `y` first, records a slot at an input that the slots or the table hold
with probability at most `(|tab| + |slots|) / |S|`. -/
theorem kdc_coll_le (hS : ShareInj (pkinitDHAlg G A₀)) (t : RSt S W N Tm M VK SK Sec)
    (ht : GoodLog G A₀ (G.pub 0) t) (hz : (0 : S) ∉ t.2) (sid : SessionId) (pid : PartyId)
    (tm : Tm) (n1 n2 : N) (X' : W) (σ : Sig) :
    (redAdv G A₀ (ddhOracle (gapDHDef G)) (G.pub 0) (G.pub 0) t.1 t.2
        (.kdcRecv sid pid tm n1 n2 X' σ : PEv W N Tm M Sig Ct)).toOuterMeasure
      {q | SlotColl (interpT G t.1.ro) (interpT G q.2.1.ro)} ≤
      ((t.1.ro.tab.length + t.1.ro.slots.length : ℕ) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  simp only [redAdv]
  set Zs := ((interpT G t.1.ro).2 ++ (interpT G t.1.ro).1).map fun e => e.1.z with hZs
  -- a step that makes a collision drew a slot at the pair `(X', g^0 · g^y)` after an accepting
  -- check with an uncorrupted peer, so that `X'` is a recorded client share
  let A' : S → PkinitAlg S W N Tm M VK SK Sig Sec Ct := fun y =>
    { pkinitDHAlg G A₀ with pub := fun _ => G.mul (G.pub 0) (G.pub y), dh := fun _ _ => G.pub 0 }
  have hstep : ∀ (y : S) (q : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec
        (RKdf S W M Sec)), q ∈ PMF.support (kdcRecvK (rKDF G (ddhOracle (gapDHDef G))
          (.kdc (slotMode t.1 (.kdcRecv sid pid tm n1 n2 X' σ : PEv W N Tm M Sig Ct)) X'
            (G.mul (G.pub 0) (G.pub y)))) (A' y) true t.1 (sid, pid) tm n1 n2 X' σ) →
      SlotColl (interpT G t.1.ro) (interpT G q.2.ro) →
        (∃ u ∈ t.2, X' = G.mul (G.pub 0) (G.pub u)) ∧ G.exp X' y ∈ Zs := by
    intro y q hq hc
    rcases kdcRecvK_site _ _ true t.1 (sid, pid) tm n1 n2 X' σ q hq with hro |
      ⟨r, c, y₀, σk, rk, hr, hcc, hc1, hrk, hro⟩
    · exact absurd hc (not_slotColl_self' _ _ (by rw [hro]))
    have hmode : slotMode t.1 (.kdcRecv sid pid tm n1 n2 X' σ : PEv W N Tm M Sig Ct) =
        if t.1.st.corrupt r.peer then .read else .draw := by
      simp only [slotMode, hr]
    change rk ∈ (rDerive G _ (slotMode t.1 (.kdcRecv sid pid tm n1 n2 X' σ :
      PEv W N Tm M Sig Ct)) t.1.ro _).support at hrk
    rw [hmode] at hrk
    cases hcp : t.1.st.corrupt r.peer <;> simp only [hcp, Bool.false_eq_true, ↓reduceIte] at hrk
    · refine ⟨check_good G A₀ hS t ht (sid, pid) r tm n1 n2 X' σ hcp c hcc hc1, ?_⟩
      change rk ∈ ((PMF.uniformFintype Sec).map _).support at hrk
      rw [PMF.support_map] at hrk
      obtain ⟨k, -, rfl⟩ := hrk
      obtain ⟨i, k', hcons, hlk⟩ := hc
      change (interpT G q.2.ro).2 = _ at hcons
      rw [hro] at hcons
      simp only [interpT, List.map_cons, List.cons.injEq] at hcons
      obtain ⟨hi, -⟩ := hcons
      rw [List.lookup_isSome_iff] at hlk
      obtain ⟨e, he, hie⟩ := hlk
      rw [beq_iff_eq] at hie
      refine List.mem_map.mpr ⟨e, he, ?_⟩
      grind [svalE, sval, RMode.ent, pdh, G.exp_eq, G.mul_eq, DHGroup.dlog_pub, Prod.mk.inj]
    · exact absurd hc (not_slotColl_self' _ _ (by
        rw [hro]
        exact congrArg (List.map (svalE G)) (sDerive_slots G _ t.1.ro _ rk hrk)))
  by_cases hX : ∃ u ∈ t.2, X' = G.mul (G.pub 0) (G.pub u)
  · obtain ⟨u, hu, hXu⟩ := hX
    have hX0 : X' ≠ G.pub 0 := by
      rw [hXu, G.mul_pub, zero_add]
      exact fun h => hz (G.pub.injective h ▸ hu)
    refine (uniform_bind_le _ _ {y | ∃ e ∈ Zs, G.exp X' y = e} fun y hy => ?_).trans ?_
    · refine toOuterMeasure_eq_zero_of _ _ fun q hq hE => hy ?_
      rw [PMF.support_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨_, (hstep y p hp hE).2, rfl⟩
    · refine (AKE.TLSSquareGDH.uniform_list_le (fun e => {y | G.exp X' y = e})
        (fun e y₁ h₁ y₂ h₂ => G.exp_injective hX0 (h₁.trans h₂.symm)) Zs).trans ?_
      simp [Zs, interpT, add_comm]
  · refine toOuterMeasure_bind_le _ _ _ _ fun y _ => ?_
    rw [toOuterMeasure_eq_zero_of _ _ fun q hq hE => ?_]
    · exact zero_le
    rw [PMF.support_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hX (hstep y p hp hE).1

variable (O : W → W → W → Bool) (X Y : W)

omit [SampleableType W] in
/-- **The key-derivation state along the steps of the world of the reduction**: a relation that
holds reflexively, along the symbolic key derivations of every mode, along the queries and under
a new KDC offset. -/
theorem redO_ro (P : RKdf S W M Sec → RKdf S W M Sec → Prop) (hP : ∀ u, P u u)
    (hd : ∀ m u j, ∀ q ∈ (rDerive G O m u j).support, P u q.2)
    (hq : ∀ u i, ∀ q ∈ ((rKDF G O .plain).query u i).support, P u q.2)
    (hk : ∀ u v y, P u v → P u { v with koffs := y :: v.koffs })
    (t : RSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redO G A₀ O X Y t e).support, P t.1.ro z.2.1.ro := by
  intro z hz
  obtain ⟨s, offs⟩ := t
  have hsame : ∀ s' : PRStT S W N Tm M VK SK Sec (RKdf S W M Sec), s'.ro = s.ro → P s.ro s'.ro :=
    fun s' h => h ▸ hP _
  rcases e with h | e
  · simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨q, hq', rfl⟩ := hz
    exact hsame _ (realHonK_ro _ (fun u v => v = u) (fun _ => rfl) (fun u x v hv => by
      simp only [rKDF, PMF.support_pure, Set.mem_singleton_iff] at hv
      exact hv) s h q hq')
  simp only [redO, PMF.support_map, Set.mem_image] at hz
  obtain ⟨q, hq', rfl⟩ := hz
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  · simp only [redAdv, realAdvK, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq'
    subst hq'
    exact hP _
  · simp only [redAdv, realAdvK, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hq'
    subst hq'
    exact hP _
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨l, hl, rfl⟩ := hq'
    exact hsame _ (ltCAt_frame _ s pid l hl).2.2.2.2
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨l, hl, rfl⟩ := hq'
    exact hsame _ (ltKAt_frame _ s pid l hl).2.2.2.2
  · simp only [redAdv, realAdvK, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨l, hl, rfl⟩ := hq'
    exact hsame _ (corruptK_frame _ s pid l hl).2.2.2.2
  · simp only [redAdv, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨l, hl, rfl⟩ := hq'
    exact hsame _ (asReqStep_frame _ s (sid, pid) tm l hl).2.1
  · simp only [redAdv, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨y, -, p, hp, rfl⟩ := hq'
    refine hk _ _ y ?_
    rcases kdcRecvK_site _ _ true s (sid, pid) tm n1 n2 X' σ p hp with hro |
      ⟨r, c, y₀, σk, rk, -, -, -, hrk, hro⟩
    · exact hsame _ hro
    · rw [hro]
      exact hd _ _ _ rk hrk
  · simp only [redAdv, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨p, hp, rfl⟩ := hq'
    rcases cliRecvK_site _ _ true s (sid, pid) Y' σ ct p hp with hro |
      ⟨r, xs, n1, n2, rq, rk, -, -, -, hrk, hro⟩
    · exact hsame _ hro
    · change P s.ro p.2.ro
      rw [hro]
      exact hd _ _ _ rk hrk
  · simp only [redAdv, realAdvK, PMF.map_comp, PMF.support_map, Set.mem_image] at hq'
    obtain ⟨l, hl, rfl⟩ := hq'
    exact hq _ _ l hl

/-- The number of entries of a state of the reduction, plus one. -/
def entries (t : RSt S W N Tm M VK SK Sec) : ℕ := t.1.ro.tab.length + t.1.ro.slots.length + 1

omit [SampleableType W] in
/-- **A step of the world of the reduction adds at most one entry.** -/
theorem entries_step (t : RSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redO G A₀ O X Y t e).support, entries z.2 ≤ entries t + 1 := by
  have hs : ∀ (u : RKdf S W M Sec) (j : SInp W M),
      ∀ q ∈ (sroAt G O u.tab j).support, q.2.length ≤ u.tab.length + 1 := by
    intro u j q hq
    unfold sroAt at hq
    split at hq
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      exact Nat.le_succ _
    · rw [PMF.support_map] at hq
      obtain ⟨k, -, rfl⟩ := hq
      exact le_refl _
  have hdraw : ∀ (u : RKdf S W M Sec) (j : SInp W M), ∀ q ∈ (sDraw u j).support,
      q.2.tab.length + q.2.slots.length ≤ u.tab.length + u.slots.length + 1 := by
    intro u j q hq
    rw [sDraw, PMF.support_map] at hq
    obtain ⟨k, -, rfl⟩ := hq
    simp only [List.length_cons]
    omega
  have h := redO_ro G A₀ O X Y
    (fun u u' => u'.tab.length + u'.slots.length ≤ u.tab.length + u.slots.length + 1)
    (fun u => Nat.le_succ _) (fun m u j q hq => by
      cases m
      · change q ∈ (sDerive G O u j).support at hq
        unfold sDerive at hq
        split at hq
        · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          grind
        · rw [PMF.support_map] at hq
          obtain ⟨p, hp, rfl⟩ := hq
          have := hs u _ p hp
          dsimp only
          omega
      · exact hdraw u j q hq
      · change q ∈ (sFind G O u j).support at hq
        unfold sFind at hq
        split at hq
        · rw [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          grind
        · exact hdraw u j q hq)
    (fun u i q hq => by
      change q ∈ ((sroAt G O u.tab (sconst i)).map _).support at hq
      rw [PMF.support_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have := hs u _ p hp
      dsimp only
      omega) (fun u v y h => h) t e
  intro z hz
  have := h z hz
  unfold entries
  omega

/-- **The collision event of the world of the reduction at the zero exponents**: from a state
without a zero client offset, a step `kdcRecv` records a colliding slot, or a step records a zero
client offset. -/
def CollB (t : RSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × RSt S W N Tm M VK SK Sec) : Prop :=
  (0 : S) ∉ t.2 ∧
    (((∃ sid pid tm n1 n2 X σ, e = .inr (.kdcRecv sid pid tm n1 n2 X σ)) ∧
      SlotColl (interpT G t.1.ro) (interpT G z.2.1.ro)) ∨ (0 : S) ∈ z.2.2)

omit [SampleableType W] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- **A zero client offset is drawn with probability at most `1 / |S|`.** -/
theorem asReq_zero_le (t : RSt S W N Tm M VK SK Sec) (h0 : (0 : S) ∉ t.2) (x : Inst) (tm : Tm) :
    (asReqStep (Ct := Ct) { pkinitDHAlg G A₀ with pub := fun u => G.mul X (G.pub u) } t.1 x
        tm).toOuterMeasure {p | (0 : S) ∈ offsAfter t.1 p.2 x t.2} ≤
      (Fintype.card S : ℝ≥0∞)⁻¹ := by
  have hsame : (0 : S) ∉ offsAfter t.1 t.1 x t.2 := by
    unfold offsAfter
    split <;> simp_all
  unfold asReqStep
  rcases hr : t.1.st.recs x with _ | r
  · rw [toOuterMeasure_eq_zero_of _ _ fun p hp => by
      rw [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact hsame]
    exact zero_le
  · dsimp only
    split_ifs with hif
    · have hn : t.1.cli x = none := Option.isNone_iff_eq_none.mp hif.2.2
      refine toOuterMeasure_bind_le _ _ _ _ fun l hl => ?_
      refine (uniform_bind_le _ _ {0} fun u hu => ?_).trans
        (AKE.TLSSquareGDH.uniform_le_of_subsingleton _ Set.subsingleton_singleton)
      refine toOuterMeasure_eq_zero_of _ _ fun p hp hE => ?_
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
      obtain ⟨n1, -, n2, -, σ', -, rfl⟩ := hp
      simp only [Set.mem_ofPred_eq, offsAfter, hn, Function.update_self, List.mem_cons] at hE
      rcases hE with h | h
      · exact hu h.symm
      · exact h0 h
    · rw [toOuterMeasure_eq_zero_of _ _ fun p hp => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact hsame]
      exact zero_le

/-- **A step of the world of the reduction at the zero exponents makes a collision with
probability at most the number of entries over `|S|`.** -/
theorem step_coll_le (hS : ShareInj (pkinitDHAlg G A₀)) (t : RSt S W N Tm M VK SK Sec)
    (ht : GoodLog G A₀ (G.pub 0) t) (e : POEv W N Tm M Sig Ct) :
    (redO G A₀ (ddhOracle (gapDHDef G)) (G.pub 0) (G.pub 0) t e).toOuterMeasure
        {z | CollB G t e z} ≤ (entries t : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ := by
  by_cases h0 : (0 : S) ∈ t.2
  · rw [toOuterMeasure_eq_zero_of _ _ fun z _ (hz : CollB G t e z) => hz.1 h0]
    exact zero_le
  have hzero : ∀ p : PMF (POOut W N VK SK Sig Sec Ct × RSt S W N Tm M VK SK Sec),
      (∀ z ∈ p.support, z.2.2 = t.2) →
      (∀ sid pid tm n1 n2 X σ, e ≠ .inr (.kdcRecv sid pid tm n1 n2 X σ)) →
        p.toOuterMeasure {z | CollB G t e z} ≤ (entries t : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ :=
    fun p h hne => by
      rw [toOuterMeasure_eq_zero_of _ _ fun z hz hc => ?_]
      · exact zero_le
      rcases hc.2 with ⟨⟨sid, pid, tm, n1, n2, X, σ, he⟩, -⟩ | hc
      · exact hne _ _ _ _ _ _ _ he
      · exact h0 (h z hz ▸ hc)
  obtain ⟨s, offs⟩ := t
  rcases e with h | e
  · refine hzero _ (fun z hz => ?_) (fun _ _ _ _ _ _ _ he => by cases he)
    simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨q, -, rfl⟩ := hz
    rfl
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  rotate_left 5
  · have hone : (Fintype.card S : ℝ≥0∞)⁻¹ ≤
        (entries (s, offs) : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ :=
      le_mul_of_one_le_left zero_le (by unfold entries; exact_mod_cast Nat.le_add_left _ _)
    simp only [redO, redAdv, PMF.map_comp]
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (PMF.toOuterMeasure_mono _ fun p hp => ?_)
      ((asReq_zero_le G A₀ (G.pub 0) (s, offs) h0 (sid, pid) tm).trans hone)
    obtain ⟨⟨-, ⟨⟨_, _, _, _, _, _, _, he⟩, -⟩ | hz⟩, -⟩ := hp
    · cases he
    · exact hz
  · simp only [redO]
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (PMF.toOuterMeasure_mono _ fun q hq => ?_)
      ((kdc_coll_le G A₀ hS (s, offs) ht h0 sid pid tm n1 n2 X' σ).trans ?_)
    · rcases hq.1.2 with ⟨-, hc⟩ | hc
      · exact hc
      · exfalso
        have hsupp := hq.2
        simp only [redAdv, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hsupp
        obtain ⟨y, -, p, -, rfl⟩ := hsupp
        exact h0 hc
    · gcongr
      unfold entries
      exact_mod_cast Nat.le_succ _
  all_goals
    refine hzero _ (fun z hz => ?_) (fun _ _ _ _ _ _ _ he => by cases he)
    simp only [redO, PMF.support_map, Set.mem_image] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    simp only [redAdv, PMF.support_map, Set.mem_image] at hq
    obtain ⟨l, -, rfl⟩ := hq
    rfl

open Classical in
/-- **The collision of a KDC slot in the slot world**: for an oracle adversary with at most `n`
queries, under RFC 8636 with injective encodings, the flag of `KColl` is set with probability at
most `n (n + 1) / |S|`. -/
theorem kColl_le (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (n : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound n) :
    (OracleAdv.run (OracleAdv.flagWhen KColl ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      n * ((n + 1 : ℕ) * (Fintype.card S : ℝ≥0∞)⁻¹) := by
  refine (flag_transfer G A₀ hR hM hS 0 0 KColl B).trans_le ?_
  refine (OracleAdv.run_flagWhen_le_of_inv _ _ (fun t e z => CollB G t e z)
    (fun t => (0 : S) ∉ t.2) (fun t e ht z hz => ?_) B _ (by simp [redInit])).trans ?_
  · by_cases h0z : (0 : S) ∈ z.2.2
    · exact Or.inl ⟨ht, Or.inr h0z⟩
    · by_cases hc : KColl (redPhi G 0 t) e (z.1, redPhi G 0 z.2)
      · exact Or.inl ⟨ht, Or.inl hc⟩
      · exact Or.inr ⟨hc, h0z⟩
  · exact AKE.TLSSquareGDH.run_flagWhen_le_count _ _ (RInv G A₀ (G.pub 0) (G.pub 0)) entries _
      (fun t e ht z hz => ⟨redO_rInv G A₀ _ _ _ hM hS t ht e z hz,
        entries_step G A₀ _ _ _ t e z hz⟩)
      (fun t e ht => step_coll_le G A₀ hS t ht.goodLog e) B n (n + 1) hB _
      (rInv_init G A₀ _ _ _)
      (by simp [entries, redInit, pInitK, rKDF, add_comm])

end Coll

/-! ## The bad event of the slot world -/

section Main

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S] [SampleableType W]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The bad event of the slot world under gap Diffie–Hellman.** For PKINIT over the group `G`
with the key derivation of RFC 8636, injective request encodings and injective AuthPack and
KDCDHKeyInfo encodings, and every oracle adversary `B` with at most `n` queries, the probability
of `SlotBadT` in the slot world is at most the gap Diffie–Hellman advantage of the reduction
`pkinitGdhRed G A₀ B` plus `n (n + 1) / |S|`. -/
theorem slotBadProb_le_gapDH (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (n : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound n) :
    slotBadProb (pkinitDHAlg G A₀) B ≤
      GapDH_Advantage (gapDHDef G) (pkinitGdhRed G A₀ B) +
        n * ((n + 1 : ℕ) * (Fintype.card S : ℝ≥0∞)⁻¹) := by
  classical
  unfold slotBadProb
  refine (OracleAdv.run_flagWhen_le_of_inv _ _
    (fun s e z => XHit s e z ∨ KColl s e z) (fun _ => True)
    (fun s e _ z hz => ?_) B _ trivial).trans
    ((OracleAdv.run_flagWhen_or_le _ _ _ B _).trans
      (add_le_add (xhit_le_gapDH G A₀ hR hM hS B) (kColl_le G A₀ hR hM hS n B hB)))
  by_cases hb : SlotBadT s.ro z.2.ro
  · rcases slotBad_split (pkinitDHAlg G A₀) s e z hz hb with h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr ⟨hb, trivial⟩

end Main

/-! ## Forwarding simulators at a map of their states -/

section Fwd

variable {X₁ X₂ τ E O P EG OG : Type}

/-- **A forwarding simulator at a map of its states**: starts that commute with the map give
steps that commute with it. -/
theorem withSubP_finFwd_map (step : τ → EG → PMF (τ × OG))
    (res₁ : X₁ × Option P → OG → PMF ((X₁ × Option P) × (EG ⊕ O)))
    (res₂ : X₂ × Option P → OG → PMF ((X₂ × Option P) × (EG ⊕ O))) (f : Option P → OG → O)
    (st₁ : X₁ × Option P → E → PMF ((X₁ × Option P) × (EG ⊕ O)))
    (st₂ : X₂ × Option P → E → PMF ((X₂ × Option P) × (EG ⊕ O))) (F : X₂ → X₁)
    (t : (X₂ × Option P) × τ) (e : E)
    (hst : (st₂ t.1 e).map (Prod.map (Prod.map F id) id) = st₁ (Prod.map F id t.1) e) :
    (OracleGameUpToBad.withSubP st₂ step res₂ (finFwd f) 0 t e).map
        (Prod.map (Prod.map (Prod.map F id) id) id) =
      OracleGameUpToBad.withSubP st₁ step res₁ (finFwd f) 0 (Prod.map (Prod.map F id) id t) e := by
  unfold OracleGameUpToBad.withSubP
  rw [show (Prod.map (Prod.map F id) id t).1 = Prod.map F id t.1 from rfl, ← hst, PMF.bind_map,
    PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨x, o⟩, g | o'⟩
  · simp only [Function.comp_apply, Prod.map, id, OracleGameUpToBad.driveP, finFwd,
      PMF.map_bind, PMF.pure_map]
  · simp only [Function.comp_apply, Prod.map, id, OracleGameUpToBad.driveP, PMF.pure_map]

/-- **The simulator state of a forwarding simulator** after a step is the state after its
start. -/
theorem withSubP_finFwd_fst (step : τ → EG → PMF (τ × OG))
    (res : X₁ × Option P → OG → PMF ((X₁ × Option P) × (EG ⊕ O))) (f : Option P → OG → O)
    (st : X₁ × Option P → E → PMF ((X₁ × Option P) × (EG ⊕ O))) (t : (X₁ × Option P) × τ)
    (e : E) :
    (OracleGameUpToBad.withSubP st step res (finFwd f) 0 t e).map (fun z => z.1.1.1) =
      (st t.1 e).map fun r => r.1.1 := by
  unfold OracleGameUpToBad.withSubP
  rw [PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨x, o⟩, g | o'⟩
  · simp only [Function.comp_apply, OracleGameUpToBad.driveP, finFwd, PMF.map_bind,
      PMF.pure_map]
    exact PMF.bind_const _ _
  · simp only [Function.comp_apply, OracleGameUpToBad.driveP, PMF.pure_map]

end Fwd

/-! ## The simulated world of the reduction -/

section SimWorld

variable {S W N Tm M VK SK Sig Sec Ct : Type} [DecidableEq Sec]

/-- The delivery of `deliverS` at a copy with any key-derivation state. -/
def deliverT {T : Type} (rs : PRStT S W N Tm M VK SK Sec T) (x : Inst) (a : Sec)
    (o : POut W N VK SK Sig Sec Ct) :
    (PRStT S W N Tm M VK SK Sec T × Option (POut W N VK SK Sig Sec Ct)) ×
      (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  match rs.st.recs x with
  | some r =>
    if Exposed rs.st x r then ((rs, some o), .inl (.inr (.newKey x.1 x.2 a)))
    else ((rs, some o), .inl (.inr (if (rs.ak (x.1, r.peer)).all (· = a) then .newKey x.1 x.2 a
      else .newKeyUnlinked x.1 x.2 a)))
  | none => ((rs, none), .inr o)

/-- The answer of `completeS` at a copy with any key-derivation state. -/
def completeT {T : Type} (s s' : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) :
    (PRStT S W N Tm M VK SK Sec T × Option (POut W N VK SK Sig Sec Ct)) ×
      (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  match newAK s s' x with
  | some a => deliverT s' x a o
  | none => ((s', none), .inr o)

/-- `completeS` at remapped copies. -/
theorem completeS_remap {T : Type} (f : S → S) (g : T → SlotT W M Sec)
    (s s' : PRStT S W N Tm M VK SK Sec T) (x : Inst) (o : POut W N VK SK Sig Sec Ct) :
    completeS (s.remap f g) (s'.remap f g) x o =
      (((completeT s s' x o).1.1.remap f g, (completeT s s' x o).1.2), (completeT s s' x o).2) := by
  have hn : newAK (s.remap f g) (s'.remap f g) x = newAK s s' x := rfl
  unfold completeS completeT
  rw [hn]
  rcases newAK s s' x with _ | a
  · rfl
  · unfold deliverS deliverT
    change (match s'.st.recs x with
      | some r => if Exposed s'.st x r then _ else _
      | none => _) = _
    rcases s'.st.recs x with _ | r
    · rfl
    · dsimp only
      rw [show (s'.remap f g).ak = s'.ak from rfl]
      split_ifs <;> rfl

/-- The copy after `completeT` is the copy reached by the step. -/
theorem completeT_fst {T : Type} (s s' : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) : (completeT s s' x o).1.1 = s' := by
  unfold completeT deliverT
  split <;> (try split) <;> (try split_ifs) <;> rfl

variable [Field S] [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec]
  (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct) (O : W → W → W → Bool) (X Y : W)

/-- The state of the simulator over the copy of the world of the reduction. -/
abbrev RSimSt (S W N Tm M VK SK Sig Sec Ct : Type) :=
  RSt S W N Tm M VK SK Sec × Option (POut W N VK SK Sig Sec Ct)

/-- **The simulator over the copy of the world of the reduction**: `slotSimCore` with the steps
of the copy taken in the world of the reduction. -/
noncomputable def redSimCore (s : RSimSt S W N Tm M VK SK Sig Sec Ct) :
    POEv W N Tm M Sig Ct →
      PMF (RSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct))
  | .inl h => (realHonK (rKDF G O .plain) s.1.1 h).map fun p =>
      (((p.2, s.1.2), none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if Pending s.1.1 pid then PMF.pure ((s.1, none), .inr .ack) else
        (corruptK (pkinitDHAlg G A₀) s.1.1 pid).map fun p =>
          (((p.2, s.1.2), some p.1), .inl (.inr (.corrupt pid)))
  | .inr (.kdcRecv sid pid t n1 n2 X' σ) =>
      (redAdv G A₀ O X Y s.1.1 s.1.2 (.kdcRecv sid pid t n1 n2 X' σ)).map fun p =>
        ((((completeT s.1.1 p.2.1 (sid, pid) p.1).1.1, p.2.2),
          (completeT s.1.1 p.2.1 (sid, pid) p.1).1.2), (completeT s.1.1 p.2.1 (sid, pid) p.1).2)
  | .inr (.cliRecv sid pid Y' σ ct) =>
      (redAdv G A₀ O X Y s.1.1 s.1.2 (.cliRecv sid pid Y' σ ct)).map fun p =>
        ((((completeT s.1.1 p.2.1 (sid, pid) p.1).1.1, p.2.2),
          (completeT s.1.1 p.2.1 (sid, pid) p.1).1.2), (completeT s.1.1 p.2.1 (sid, pid) p.1).2)
  | .inr e => (redAdv G A₀ O X Y s.1.1 s.1.2 e).map fun p => ((p.2, none), .inr p.1)

/-- The start of the simulator over the copy of the world of the reduction. -/
noncomputable def redSimStartP (s : RSimSt S W N Tm M VK SK Sig Sec Ct)
    (e : POEv W N Tm M Sig Ct) :
    PMF (RSimSt S W N Tm M VK SK Sig Sec Ct × PDec W N VK SK Sig Sec Ct) :=
  (redSimCore G A₀ O X Y s e).map fun q => (q.1, liftPDec q.2)

/-- **The simulated world of the reduction**: the simulator over the copy of the world of the
reduction, running with `F_AKE (SPComp.sample Sec) true`. -/
noncomputable def redSimO (t : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) :
    PMF (POOut W N VK SK Sig Sec Ct × (RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)) :=
  (OracleGameUpToBad.withSubP (redSimStartP G A₀ O X Y) fStepP resFwd
    (finFwd (fwdOut .ack)) 0 t e).map Prod.swap

/-- The initial state of the simulated world of the reduction. -/
noncomputable def redSimInit : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec :=
  ((redInit G O, none), initSt)

/-- **The simulator over the copy of the world of the reduction stands for the simulator over the
slotted copy.** -/
theorem redSimCore_map (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S)
    (s : RSimSt S W N Tm M VK SK Sig Sec Ct) (ht : RInv G A₀ (G.pub a) (G.pub b) s.1)
    (e : POEv W N Tm M Sig Ct) :
    (redSimCore G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) s e).map
        (Prod.map (Prod.map (redPhi G a) id) id) =
      slotSimCore (pkinitDHAlg G A₀) (Prod.map (redPhi G a) id s) e := by
  obtain ⟨⟨c, offs⟩, o⟩ := s
  have hadv := redAdv_map G A₀ hR hM hS a b (c, offs) ht
  have hgen : ∀ e : PEv W N Tm M Sig Ct,
      (PMF.map (fun p => ((p.2, none), Sum.inr p.1))
        (redAdv G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) c offs e)).map
          (Prod.map (Prod.map (redPhi G a) id) id) =
        (realAdvK (slotKDF (slotMode (redPhi G a (c, offs)) e)) (pkinitDHAlg G A₀) true
          (redPhi G a (c, offs)) e).map fun p =>
            (((p.2, (none : Option (POut W N VK SK Sig Sec Ct))),
              (Sum.inr p.1 : FEv Sec ⊕ POut W N VK SK Sig Sec Ct))) := fun e => by
    rw [← hadv e, PMF.map_comp, PMF.map_comp]
    rfl
  have hcmp : ∀ e : PEv W N Tm M Sig Ct, ∀ x : Inst,
      (PMF.map (fun p => ((((completeT c p.2.1 x p.1).1.1, p.2.2), (completeT c p.2.1 x p.1).1.2),
          (completeT c p.2.1 x p.1).2))
        (redAdv G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) c offs e)).map
          (Prod.map (Prod.map (redPhi G a) id) id) =
        (realAdvK (slotKDF (slotMode (redPhi G a (c, offs)) e)) (pkinitDHAlg G A₀) true
          (redPhi G a (c, offs)) e).map fun p =>
            completeS (redPhi G a (c, offs)) p.2 x p.1 := fun e x => by
    rw [← hadv e, PMF.map_comp, PMF.map_comp]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map, id, redPhi]
    rw [completeS_remap]
  rcases e with h | e
  · change _ = (realHonK (slotKDF .read) (c.remap (a + ·) (interpT G)) h).map _
    rw [realHonK_remap (a + ·) (interpT G) (slotKDF .read)
      (rKDF G (ddhOracle (gapDHDef G)) .plain)
      (fun u x => (PMF.pure_map _ _).symm), PMF.map_comp]
    simp only [redSimCore, PMF.map_comp]
    rfl
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  · exact hgen .idle
  · exact hgen .poll
  · exact hgen (.pubC pid)
  · exact hgen (.pubK pid)
  · simp only [redSimCore]
    change _ = if Pending (c.remap (a + ·) (interpT G)) pid = true then _ else _
    rw [show Pending (c.remap (a + ·) (interpT G)) pid = Pending c pid from rfl]
    split_ifs
    · rw [PMF.pure_map]
      rfl
    · rw [show (Prod.map (redPhi G a) id ((c, offs), o)).1 =
          c.remap (a + ·) (interpT G) from rfl,
        corruptK_remap, PMF.map_comp, PMF.map_comp]
      rfl
  · exact hgen (.asReq sid pid tm)
  · exact hcmp (.kdcRecv sid pid tm n1 n2 X' σ) (sid, pid)
  · exact hcmp (.cliRecv sid pid Y' σ ct) (sid, pid)
  · exact hgen (.kdf i)

/-- **A step of the simulated world of the reduction stands for the step of the simulated slot
world.** -/
theorem redSimO_map (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S)
    (t : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (ht : RInv G A₀ (G.pub a) (G.pub b) t.1.1)
    (e : POEv W N Tm M Sig Ct) :
    (redSimO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t e).map
        (Prod.map id (Prod.map (Prod.map (redPhi G a) id) id)) =
      (pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ()
        (Prod.map (Prod.map (redPhi G a) id) id t) e := by
  change _ = (OracleGameUpToBad.withSubP (slotSimStartP (pkinitDHAlg G A₀)) fStepP resFwd
    (finFwd (fwdOut .ack)) 0 (Prod.map (Prod.map (redPhi G a) id) id t) e).map
      Prod.swap
  rw [← withSubP_finFwd_map fStepP resFwd resFwd (fwdOut .ack) (slotSimStartP (pkinitDHAlg G A₀))
    (redSimStartP G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b)) (redPhi G a) t e
    (by
      unfold redSimStartP slotSimStartP
      rw [← redSimCore_map G A₀ hR hM hS a b t.1 ht e, PMF.map_comp, PMF.map_comp]
      rfl), PMF.map_comp]
  unfold redSimO
  rw [PMF.map_comp]
  rfl

omit [SampleableType W] in
/-- **The copy of the simulated world of the reduction follows the world of the reduction.** -/
theorem redSimO_copy (t : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) :
    (redSimO G A₀ O X Y t e).map (fun z => z.2.1.1) = (redO G A₀ O X Y t.1.1 e).map (·.2) := by
  unfold redSimO
  rw [PMF.map_comp]
  change (OracleGameUpToBad.withSubP _ _ _ _ 0 t e).map (fun z => z.1.1.1) = _
  rw [withSubP_finFwd_fst]
  unfold redSimStartP
  rw [PMF.map_comp]
  obtain ⟨⟨⟨c, offs⟩, o⟩, f⟩ := t
  rcases e with h | e
  · simp only [redSimCore, redO, PMF.map_comp]
    rfl
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  all_goals first
    | (simp only [redSimCore, redO, PMF.map_comp]
       congr 1
       funext p
       simp only [Function.comp_apply, completeT_fst])
    | (simp only [redSimCore, redO, PMF.map_comp]
       rfl)
    | (simp only [redSimCore, redO, redAdv, realAdvK, PMF.map_comp]
       by_cases hP : Pending c pid = true
       · simp only [hP, ite_true, corruptK, PMF.pure_map]
         rfl
       · simp only [hP, Bool.false_eq_true, ite_false]
         rw [PMF.map_comp]
         rfl)

omit [SampleableType W] in
/-- A step of the simulated world of the reduction moves its copy along a step of the world of
the reduction. -/
theorem redSimO_copy_support (t : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redSimO G A₀ O X Y t e).support,
      ∃ q ∈ (redO G A₀ O X Y t.1.1 e).support, q.2 = z.2.1.1 := by
  intro z hz
  have h : z.2.1.1 ∈ ((redSimO G A₀ O X Y t e).map fun z => z.2.1.1).support := by
    rw [PMF.support_map]
    exact ⟨z, hz, rfl⟩
  rw [redSimO_copy, PMF.support_map] at h
  exact h

omit [SampleableType W] in
/-- The steps of the simulated world of the reduction keep the invariant of the copy. -/
theorem redSimO_rInv (hM : A₀.mode = .rfc8636) (hS : ShareInj (pkinitDHAlg G A₀))
    (t : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (ht : RInv G A₀ X Y t.1.1) (e : POEv W N Tm M Sig Ct) :
    ∀ z ∈ (redSimO G A₀ O X Y t e).support, RInv G A₀ X Y z.2.1.1 := by
  intro z hz
  obtain ⟨q, hq, hqz⟩ := redSimO_copy_support G A₀ O X Y t e z hz
  rw [← hqz]
  exact redO_rInv G A₀ O X Y hM hS t.1.1 ht e q hq

/-- **The output distribution of the reduction against the simulated slot world**: the
extraction from the final copy of a run of `B` against the simulated world of the reduction. -/
noncomputable def pkinitGdhOutSim
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) : PMF W :=
  (OracleAdv.run (redSimO G A₀ O X Y) B (redSimInit G O)).map
    fun p => extractR G O X Y p.2.1.1

end SimWorld

/-- **The gap Diffie–Hellman reduction against the simulated slot world** of the oracle adversary
`B`: as `pkinitGdhRed`, with `B` run against the simulator over the copy of the world of the
reduction (`redSimO`). -/
noncomputable def pkinitGdhRedSim {S W N Tm M VK SK Sig Sec Ct : Type} [DecidableEq Sec] [Field S]
    [Fintype S] [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
    [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] (G : DHGroup S W)
    (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    GapDH_Adversary W :=
  fun O X Y => liftPMF (pkinitGdhOutSim G A₀ O X Y B)

/-! ## The bad event of the simulated slot world -/

section SimMain

variable {S W N Tm M VK SK Sig Sec Ct : Type} [DecidableEq Sec] [Field S] [Fintype S]
  [SampleableType W] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M]
  [DecidableEq W] [Fintype Sec] [Nonempty Sec] (G : DHGroup S W)
  (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

omit [SampleableType W] in
/-- **The copy of the simulated slot world follows the slot world.** -/
theorem slotSimO_copy (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) :
    (OracleGameUpToBad.withSubP (slotSimStartP (pkinitDHAlg G A₀)) fStepP resFwd
        (finFwd (fwdOut .ack)) 0 t e).map (fun z => z.1.1.1) =
      ((pkinitSlotGame (pkinitDHAlg G A₀)).oracle () t.1.1 e).map
        fun x => (x.2 : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) := by
  rw [withSubP_finFwd_fst]
  unfold slotSimStartP
  rw [PMF.map_comp]
  obtain ⟨⟨c, o⟩, f⟩ := t
  rcases e with h | e
  · simp only [slotSimCore, pkinitSlotGame, PMF.map_comp]
    rfl
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, tm⟩ | ⟨sid, pid, tm, n1, n2, X', σ⟩ |
    ⟨sid, pid, Y', σ, ct⟩ | i
  all_goals first
    | (simp only [slotSimCore, pkinitSlotGame, PMF.map_comp]
       refine congrArg₂ PMF.map ?_ rfl
       funext p
       simp only [Function.comp_apply, completeS_fst])
    | (simp only [slotSimCore, pkinitSlotGame, PMF.map_comp]
       done)
    | (simp only [slotSimCore, pkinitSlotGame, realAdvK, PMF.map_comp]
       split_ifs with hP
       · simp only [corruptK, hP, ite_true, PMF.pure_map]
         rfl
       · rw [PMF.map_comp]
         rfl)

/-- The query at a slot on the copy of the simulated slot world. -/
def KHitS (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)) : Prop :=
  (∃ i, e = .inr (.kdf i)) ∧ TabHit t.1.1.ro z.2.1.1.ro

/-- The collision of a client slot on the copy of the simulated slot world. -/
def CHitS (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)) : Prop :=
  (∃ sid pid Y σ ct, e = .inr (.cliRecv sid pid Y σ ct)) ∧ SlotColl t.1.1.ro z.2.1.1.ro

/-- The collision of a KDC slot on the copy of the simulated slot world. -/
def KCollS (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)) : Prop :=
  (∃ sid pid tm n1 n2 X σ, e = .inr (.kdcRecv sid pid tm n1 n2 X σ)) ∧
    SlotColl t.1.1.ro z.2.1.1.ro

omit [SampleableType W] in
/-- **The bad transition of the simulated slot world is a query at a slot, a collision of a KDC
slot or a collision of a client slot**, on its copy. -/
theorem slotSimBad_split (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) :
    ∀ z : POOut W N VK SK Sig Sec Ct × (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec),
      z ∈ ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle () t e).support →
      SlotBadT t.1.1.ro z.2.1.1.ro → KHitS t e z ∨ KCollS t e z ∨ CHitS t e z := by
  intro z hz hb
  change z ∈ ((OracleGameUpToBad.withSubP (slotSimStartP (pkinitDHAlg G A₀)) fStepP resFwd
    (finFwd (fwdOut .ack)) 0 t e).map Prod.swap).support at hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h2 : w.1.1.1 ∈ (((pkinitSlotGame (pkinitDHAlg G A₀)).oracle () t.1.1 e).map
      fun x => (x.2 : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))).support := by
    rw [← slotSimO_copy]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩
  obtain ⟨q, hq, hqz⟩ := (PMF.mem_support_map_iff _ _ _).1 h2
  change SlotBadT t.1.1.ro w.1.1.1.ro at hb
  change KHit t.1.1 e (w.2, w.1.1.1) ∨ KColl t.1.1 e (w.2, w.1.1.1) ∨ CHit t.1.1 e (w.2, w.1.1.1)
  rw [← hqz] at hb ⊢
  exact slotBad_split (pkinitDHAlg G A₀) t.1.1 e q hq hb

open Classical in
/-- **A flag of the simulated slot world is the flag of its image in the simulated world of the
reduction.** -/
theorem flag_transferS (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S)
    (bad : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec → POEv W N Tm M Sig Ct →
      POOut W N VK SK Sig Sec Ct × (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) → Prop)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen bad ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} =
      (OracleAdv.run (OracleAdv.flagWhen
        (fun s e z => bad (Prod.map (Prod.map (redPhi G a) id) id s) e
          (z.1, Prod.map (Prod.map (redPhi G a) id) id z.2))
        (redSimO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b))) B
        (redSimInit G (ddhOracle (gapDHDef G)), false)).toOuterMeasure
          {y | y.2.2 = true} := by
  set Φ := Prod.map (Prod.map (redPhi G a (N := N) (Tm := Tm) (VK := VK) (SK := SK) (W := W)
    (M := M) (Sec := Sec)) (id : Option (POut W N VK SK Sig Sec Ct) → _)) (id : St Sec → St Sec)
  have hmap := OracleAdv.run_map_state_of_inv
    (OracleAdv.flagWhen (fun s e z => bad (Φ s) e (z.1, Φ z.2))
      (redSimO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b)))
    (OracleAdv.flagWhen bad ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ()))
    (Prod.map Φ id) (fun st => RInv G A₀ (G.pub a) (G.pub b) st.1.1.1)
    (fun st e hst x hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact redSimO_rInv G A₀ _ _ _ hM hS st.1 hst e z hz)
    (fun st e hst => by
      simp only [OracleAdv.flagWhen, Prod.map_fst]
      rw [← redSimO_map G A₀ hR hM hS a b st.1 hst e, PMF.map_comp, PMF.map_comp]
      rfl)
    B (redSimInit G (ddhOracle (gapDHDef G)), false) (rInv_init G A₀ _ _ _)
  have hinit : (pkinitSlotSimGame (pkinitDHAlg G A₀)).init =
      Φ (redSimInit G (ddhOracle (gapDHDef G))) := rfl
  rw [hinit]
  change _ = _
  rw [show ((Φ (redSimInit G (ddhOracle (gapDHDef G))), false) :
      (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) × Bool) =
    Prod.map Φ id (redSimInit G (ddhOracle (gapDHDef G)), false) from rfl,
    ← hmap, PMF.toOuterMeasure_map_apply]
  rfl

/-- The event of the simulated slot world that the reduction extracts from: a query at a slot or
a collision of a client slot on the copy. -/
def XHitS (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct)
    (z : POOut W N VK SK Sig Sec Ct × (SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)) : Prop :=
  KHitS t e z ∨ CHitS t e z

open Classical in
/-- **The extracted events of the simulated slot world at fixed challenge exponents.** -/
theorem xhitS_le_red (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (a b : S)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen XHitS
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      ((pkinitGdhOutSim G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) B).map
        fun c => decide (c = G.pub (a * b))) true := by
  rw [flag_transferS G A₀ hR hM hS a b XHitS B]
  set O₂ := redSimO G A₀ (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) (Sig := Sig) (Ct := Ct)
  refine (OracleAdv.run_flagWhen_le_of_inv O₂ _
    (fun _ _ z => RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) z.2.1.1)
    (fun t => RInv G A₀ (G.pub a) (G.pub b) t.1.1) (fun s e hs z hz => ?_) B _
    (rInv_init G A₀ _ _ _)).trans ?_
  · obtain ⟨q, hq, hqz⟩ := redSimO_copy_support G A₀ _ _ _ s e z hz
    by_cases hk : XHit (redPhi G a s.1.1) e (q.1, redPhi G a q.2)
    · left
      rw [← hqz]
      rcases hk with hk | hk
      · exact khit_good G A₀ a b s.1.1 hs e q hq hk
      · exact chit_good G A₀ hR hM hS a b s.1.1 hs e q hq hk
    · right
      refine ⟨fun hk' => hk ?_, redSimO_rInv G A₀ _ _ _ hM hS s hs e z hz⟩
      change KHit _ e (q.1, _) ∨ CHit _ e (q.1, _)
      rw [hqz]
      exact hk'
  · have hmono : ∀ (s : RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct),
        RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) s.1.1 →
          ∀ z ∈ (O₂ s e).support, RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) z.2.1.1 :=
      fun s e hs z hz => by
        obtain ⟨q, hq, hqz⟩ := redSimO_copy_support G A₀ _ _ _ s e z hz
        rw [← hqz]
        exact rGood_mono G _ _ _ (redO_mono G A₀ _ _ _ s.1.1 e q hq) hs
    refine (AKE.X3DHSquareGDH.run_flag_le_final O₂
      (fun t => RGood G (ddhOracle (gapDHDef G)) (G.pub a) (G.pub b) t.1.1) hmono B _).trans ?_
    rw [pkinitGdhOutSim, PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply]
    refine PMF.toOuterMeasure_mono _ fun p hp => ?_
    have h := extractR_of_good G _ _ _ hp.1
    simp only [ddhOracle, decide_eq_true_eq, cdh_pub] at h
    simp [h]

/-- **The advantage of the reduction against the simulated slot world** as a probability over
the challenge exponents. -/
theorem gapDH_advantage_pkinitGdhRedSim
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    GapDH_Advantage (gapDHDef G) (pkinitGdhRedSim G A₀ B) =
      ((PMF.uniformFintype S).bind fun x => (PMF.uniformFintype S).bind fun y =>
        (pkinitGdhOutSim G A₀ (ddhOracle (gapDHDef G)) (G.pub x) (G.pub y) B).map
          fun c => decide (c = G.pub (x * y))) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  have hk : (gapDHDef G).keygen =
      liftPMF ((PMF.uniformFintype S).map fun s => (G.pub s, G.pub s)) := rfl
  simp only [SPComp.monad_bind_eq, pkinitGdhRedSim, hk]
  rw [liftPMF_bind_apply, PMF.bind_map]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun x => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp_apply]
  rw [liftPMF_bind_apply, PMF.map_comp, cdh_pub, ← PMF.bind_pure_comp]
  congr 1
  funext c
  simp only [Function.comp_apply]
  exact (congrArg (fun b => PMF.pure (some (b, h))) (decide_eq_decide.mpr Iff.rfl) :)

open Classical in
/-- **The extracted events of the simulated slot world under gap Diffie–Hellman.** -/
theorem xhitS_le_gapDH (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀))
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen XHitS
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      GapDH_Advantage (gapDHDef G) (pkinitGdhRedSim G A₀ B) := by
  rw [gapDH_advantage_pkinitGdhRedSim, PMF.bind_apply]
  set F := (OracleAdv.run (OracleAdv.flagWhen XHitS
    ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ())) B
    ((pkinitSlotSimGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true}
  calc F = ∑' a : S, PMF.uniformFintype S a * F := by
        simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := tsum_le_tsum fun a => by
        gcongr
        rw [PMF.bind_apply]
        calc F = ∑' b : S, PMF.uniformFintype S b * F := by
              simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := tsum_le_tsum fun b => by
              gcongr
              exact xhitS_le_red G A₀ hR hM hS a b B

open Classical in
/-- **The collision of a KDC slot in the simulated slot world**: for an oracle adversary with at
most `n` queries, under RFC 8636 with injective encodings, the flag of `KCollS` on the copy is set
with probability at most `n (n + 1) / |S|`. -/
theorem kCollS_le (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (n : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound n) :
    (OracleAdv.run (OracleAdv.flagWhen KCollS
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).oracle ())) B
        ((pkinitSlotSimGame (pkinitDHAlg G A₀)).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      n * ((n + 1 : ℕ) * (Fintype.card S : ℝ≥0∞)⁻¹) := by
  refine (flag_transferS G A₀ hR hM hS 0 0 KCollS B).trans_le ?_
  set O₂ := redSimO G A₀ (ddhOracle (gapDHDef G)) (G.pub 0) (G.pub 0) (Sig := Sig) (Ct := Ct)
  refine (OracleAdv.run_flagWhen_le_of_inv O₂ _
    (fun t e z => CollB G t.1.1 e ((Sum.inr .ack : POOut W N VK SK Sig Sec Ct), z.2.1.1))
    (fun t => (0 : S) ∉ t.1.1.2) (fun t e ht z hz => ?_) B _ (by simp [redSimInit, redInit])).trans
    ?_
  · by_cases h0z : (0 : S) ∈ z.2.1.1.2
    · exact Or.inl ⟨ht, Or.inr h0z⟩
    · by_cases hc : KCollS (Prod.map (Prod.map (redPhi G 0) id) id t) e
        (z.1, Prod.map (Prod.map (redPhi G 0) id) id z.2)
      · exact Or.inl ⟨ht, Or.inl hc⟩
      · exact Or.inr ⟨hc, h0z⟩
  · refine AKE.TLSSquareGDH.run_flagWhen_le_count O₂ _
      (fun t => RInv G A₀ (G.pub 0) (G.pub 0) t.1.1)
      (fun t => entries t.1.1) _ (fun t e ht z hz => ?_) (fun t e ht => ?_) B n (n + 1) hB _
      (rInv_init G A₀ _ _ _)
      (by simp [entries, redSimInit, redInit, pInitK, rKDF, add_comm])
    · obtain ⟨q, hq, hqz⟩ := redSimO_copy_support G A₀ _ _ _ t e z hz
      refine ⟨redSimO_rInv G A₀ _ _ _ hM hS t ht e z hz, ?_⟩
      rw [← hqz]
      exact entries_step G A₀ _ _ _ t.1.1 e q hq
    · have hset : {z : POOut W N VK SK Sig Sec Ct × (RSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) |
          CollB G t.1.1 e ((Sum.inr .ack : POOut W N VK SK Sig Sec Ct), z.2.1.1)} =
          (fun z => z.2.1.1) ⁻¹'
            {c | CollB G t.1.1 e ((Sum.inr .ack : POOut W N VK SK Sig Sec Ct), c)} := rfl
      rw [hset, ← PMF.toOuterMeasure_map_apply, redSimO_copy, PMF.toOuterMeasure_map_apply]
      exact step_coll_le G A₀ hS t.1.1 ht.goodLog e

/-- **The bad event of the simulated slot world under gap Diffie–Hellman.** For PKINIT over the
group `G` with the key derivation of RFC 8636, injective request encodings and injective AuthPack
and KDCDHKeyInfo encodings, and every oracle adversary `B` with at most `n` queries, the
probability of `SlotBadT` in the simulated slot world is at most the gap Diffie–Hellman advantage
of the reduction `pkinitGdhRedSim G A₀ B` plus `n (n + 1) / |S|`. -/
theorem slotSimBadProb_le_gapDH (hR : ReqInj (pkinitDHAlg G A₀)) (hM : A₀.mode = .rfc8636)
    (hS : ShareInj (pkinitDHAlg G A₀)) (n : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound n) :
    slotSimBadProb (pkinitDHAlg G A₀) B ≤
      GapDH_Advantage (gapDHDef G) (pkinitGdhRedSim G A₀ B) +
        n * ((n + 1 : ℕ) * (Fintype.card S : ℝ≥0∞)⁻¹) := by
  classical
  unfold slotSimBadProb
  refine (OracleAdv.run_flagWhen_le_of_inv _ _
    (fun t e z => XHitS t e z ∨ KCollS t e z) (fun _ => True)
    (fun t e _ z hz => ?_) B _ trivial).trans
    ((OracleAdv.run_flagWhen_or_le _ _ _ B _).trans
      (add_le_add (xhitS_le_gapDH G A₀ hR hM hS B) (kCollS_le G A₀ hR hM hS n B hB)))
  by_cases hb : SlotBadT t.1.1.ro z.2.1.1.ro
  · rcases slotSimBad_split G A₀ t e z hz hb with h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inr ⟨hb, trivial⟩

end SimMain

end CatCrypt.Crypto.PKINIT

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.BasicHash
public import CatCryptCore.Squirrel.CryptoRule.Games.XOR

/-!
# Unlinkability of the tags of the Molnar–Wagner protocol

The tags of the RFID protocol of Molnar and Wagner (CCS 2004), `k` identities with `m` sessions
each, over the names of BasicHash (`BasicHash.uNames`). The tag `T(i, j)` with key map `κ` and
identities `idv` outputs `⟨n[i, j], idv (κ (i, j)) ⊕ H(n[i, j], key[κ (i, j)])⟩`: its nonce, and
its identity padded with the keyed hash of its nonce. The real side has one key and one identity
per tag (`realKey`), the ideal side one key and one identity per session (`idealKey`). The hash
does not read a challenge of the reader, and the reader is not part of the protocol.

The proof is the composition of three rule instances on each side: `prf_names` replaces every
hash `H(n[i, j], key[κ (i, j)])` by the fresh name `fresh[inl (i, j)]` (bound the PRF advantage
of an explicit reduction plus the collision term of the nonces of one key); a rewriting by equal
values puts the fresh name into the pad position; and the `crypto` rule at the one-time-pad
equivalence `xorEquiv`, of advantage `0`, replaces each padded identity by its pad. Both sides
reach the protocol `mwFresh`, whose tag outputs its nonce and a fresh name.

## Main results

* `mwFun` — the function signature: the keyed hash `H`, the group operation `⊕` on `X` and the
  fresh names as data.
* `tags`, `mw`, `mwX`, `mwFresh` — the tag protocols.
* `xorSim`, `xorSim_replay`, `xorSim_deduces`, `xorSim_wf` — the simulator of the one-time-pad
  step, the flag of an unused pad in the replayed state, its deduction against the sides `xSide`
  of the slot specifications `xSpec`, and the calls of its reduction.
* `mw_equiv_fresh` — each side is equivalent to `mwFresh`.
* `mw_unlinkable` — the real and the ideal side are equivalent with bound the PRF advantages of
  `G H` against two explicit reductions plus `k · m · (m - 1) / |V|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.MW

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open CatCrypt.Crypto.SquirrelLogic.Examples.BasicHash
open scoped ENNReal

variable {k m : ℕ} {V X : Type} [Fintype V] [Nonempty V] [Fintype X] [Nonempty X] [AddGroup X]

/-- The fresh names form the group `X`. -/
instance uVal.addGroup : AddGroup (uVal V X USym.fresh) := ‹AddGroup X›

/-- The group element a message stands for: a datum, or the value of a fresh name. -/
def padOf : Msg (uNames k m V X) X → Option X
  | .dat a => some a
  | .name USym.fresh v => some v
  | _ => none

variable (k m V X) in
/-- The function signature of the tags with the keyed hash `H`: data in `X`, the function
symbol that puts a fresh name into the message as data, the hash `true` with
`h(x, key[v]) = H v x`, and the hash `false`, the sum of the group elements its arguments stand
for. -/
noncomputable abbrev mwFun (H : V → Msg (uNames k m V X) X → X) : FunSig (uNames k m V X) where
  D := X
  Fn := Unit
  Hs := Bool
  fn _ x := match x with
    | .name USym.fresh v => .dat v
    | _ => .empty
  hash h x y := if h then
      (match y with
        | .name USym.key v => .dat (H v x)
        | _ => .empty)
    else
      (match padOf x, padOf y with
        | some a, some b => .dat (a + b)
        | _, _ => .empty)

/-! ## The protocols -/

variable (k m) in
/-- The actions of the tags: the tag session `(i, j)`. -/
abbrev mwActs : ActSig where
  Act := Unit
  Ix _ := Fin k × Fin m

section Protocols

variable (H : V → Msg (uNames k m V X) X → X)

/-- Terms of the protocols over `H`. -/
abbrev MTm := STm (uNames k m V X) (mwFun k m V X H) Empty

/-- The tags with the second output component `t (i, j)`: the tag `T(i, j)` outputs
`⟨n[i, j], t (i, j)⟩`. -/
noncomputable def tags (t : Fin k × Fin m → MTm H) :
    SqProto (uNames k m V X) (mwFun k m V X H) (mwActs k m) where
  cond _ _ := .bool true
  out _ ij := .pair (.name USym.nonce ij) (t ij)
  dep _ _ _ _ := false

/-- The hash `H(n[i, j], key[κ (i, j)])`. -/
noncomputable def hashAt (κ : Fin k × Fin m → KIdx k m) (ij : Fin k × Fin m) : MTm H :=
  .hash true (.name USym.nonce ij) (.name USym.key (κ ij))

/-- **The tags of Molnar–Wagner** with the key map `κ` and the identities `idv`: the tag
`T(i, j)` outputs `⟨n[i, j], idv (κ (i, j)) ⊕ H(n[i, j], key[κ (i, j)])⟩`. -/
noncomputable def mw (κ : Fin k × Fin m → KIdx k m) (idv : KIdx k m → X) :
    SqProto (uNames k m V X) (mwFun k m V X H) (mwActs k m) :=
  tags H fun ij => .hash false (.cst (idv (κ ij))) (hashAt H κ ij)

/-- The tags whose second component is the template of `xorEquiv` at the pad `fresh[inl (i, j)]`
on the datum `x (i, j)`: `x (i, j) ⊕ fresh[inl (i, j)]` (`b = true`) or `fresh[inl (i, j)]`
(`b = false`). -/
noncomputable def mwX (b : Bool) (x : Fin k × Fin m → X) :
    SqProto (uNames k m V X) (mwFun k m V X H) (mwActs k m) :=
  tags H fun ij => (xorTmpl USym.fresh false () b (Sum.inl ij)).bind fun _ => .cst (x ij)

/-- The tags with fresh names: the tag `T(i, j)` outputs `⟨n[i, j], fresh[inl (i, j)]⟩`. -/
noncomputable def mwFresh : SqProto (uNames k m V X) (mwFun k m V X H) (mwActs k m) :=
  tags H fun ij => .fn () (.name USym.fresh (.inl ij))

end Protocols

/-! ## The hash points -/

section Spot

variable (H : V → Msg (uNames k m V X) X → X)

/-- The hash points of the tags with the key map `κ`: `(κ (i, j), (i, j))`, with the fresh names
of `BasicHash.rho`. -/
noncomputable abbrev spot (κ : Fin k × Fin m → KIdx k m) :
    NameSpot (uNames k m V X) (mwFun k m V X H) where
  k := USym.key
  n := USym.nonce
  r := USym.fresh
  h₀ := true
  femb := ()
  ρ := rho κ
  S := Finset.univ.image fun ij => (κ ij, ij)

/-- The keys of the tags occur only at their hash points. -/
theorem mw_namePos (κ : Fin k × Fin m → KIdx k m) (idv : KIdx k m → X) :
    (mw H κ idv).NamePos (spot H κ) := by
  intro a ij
  simp [mw, tags, hashAt, STm.NamePos, STm.keyIdx]

/-- The real side has `k · m · (m - 1)` ordered pairs of hash points with the same key and
different nonces. -/
theorem collCard_real : (spot H realKey).collCard = k * (m * m - m) := by
  let φ : Fin k × (Fin m × Fin m) →
      (KIdx k m × (Fin k × Fin m)) × (KIdx k m × (Fin k × Fin m)) :=
    fun x => ((.inl x.1, (x.1, x.2.1)), (.inl x.1, (x.1, x.2.2)))
  have hφ : Function.Injective φ := by
    intro x y h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h
    grind
  have hP : (spot H realKey).collPairs =
      (Finset.univ ×ˢ (Finset.univ : Finset (Fin m)).offDiag).image φ := by
    ext ⟨⟨x, i, j⟩, ⟨x', i', j'⟩⟩
    simp [NameSpot.collPairs, realKey, φ]
    grind
  rw [NameSpot.collCard, hP]
  exact (Finset.card_image_of_injective _ hφ).trans (by simp [Finset.offDiag_card])

/-- The ideal side has no two hash points with the same key. -/
theorem collCard_ideal : (spot H idealKey).collCard = 0 := by
  simp only [NameSpot.collCard, Finset.card_eq_zero]
  ext ⟨⟨x, ij⟩, ⟨x', ij'⟩⟩
  simp [NameSpot.collPairs, idealKey]
  grind

/-- **Fresh pads.** The tags with the hashes replaced by fresh names have the values of the tags
`mwX true` with the identities `idv ∘ κ`. -/
theorem toFresh_equiv (κ : Fin k × Fin m → KIdx k m) (idv : KIdx k m → X) :
    Indist ((mw H κ idv).toFresh (spot H κ)).sys (mwX H true fun ij => idv (κ ij)).sys
      fun _ _ => 0 := fun ζ => by
  have h := fun Z : Strat ζ _ _ =>
    SqProto.view_sys_eq_of_vals (P := (mw H κ idv).toFresh (spot H κ))
      (Q := mwX H true fun ij => idv (κ ij)) (fun _ _ _ _ => rfl)
      (fun ν a ij inp => by
        simp [SqProto.outVal, SqProto.toFresh, mw, mwX, tags, hashAt, xorTmpl, STm.toFresh,
          STm.keyIdx, rho, STm.eval, STm.bind, padOf]) rfl Z
  rw [funext h]
  exact DistC.refl _

end Spot

/-! ## The one-time-pad step -/

section XORStep

variable (H : V → Msg (uNames k m V X) X → X)

/-- The group element a message stands for, `0` for a message that stands for none. -/
def mwDec (x : SqMsg (mwFun k m V X H)) : X := (padOf x).getD 0

/-- The slot specification of the side `b` of the one-time-pad equivalence with the fresh names
as pads, at the call bound `q`. -/
noncomputable abbrev xSpec (b : Bool) (q : ℕ) :=
  xorSpec (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh false () (mwDec H) id
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The side `b` of the one-time-pad equivalence with the fresh names as pads, at the call bound
`q`. -/
noncomputable abbrev xSide (b : Bool) (q : ℕ) :=
  xorSide (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh false () (mwDec H) id
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q

/-- The one-time-pad equivalence with the fresh names as pads, at the call bound `q`. -/
noncomputable abbrev xE (q : ℕ) :=
  xorEquiv (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh false () (mwDec H) id
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) q

/-- The signature extension of the one-time-pad step: the decoding of a message to a group
element. -/
noncomputable abbrev xExt :=
  xorExt (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh (mwDec H) id

/-- The simulator of the one-time-pad step: the tag `T(i, j)` outputs its nonce and the call of
`xor` at the offset `inl (i, j)` on the datum `x (i, j)`. -/
noncomputable def xorSim (x : Fin k × Fin m → X) :
    SimProto (xorIface (N := uNames k m V X) USym.fresh (mwDec H) id) (mwActs k m) where
  cond _ _ := .bool true
  out _ ij := .pair (.name USym.nonce ij) (.call () (.inl ij) fun _ => .cst (x ij))
  dep _ _ _ _ := false

/-- Before the tag `T(i, j)`, the flag of the pad `fresh[inl (i, j)]` holds `false` in the
replayed state of the raw form of `xorSim` against the side `b` at the call bound `q`. -/
theorem xorSim_replay (b : Bool) (q : ℕ) (x : Fin k × Fin m → X)
    (ν : NameVal (uNames k m V X)) (ij : Fin k × Fin m) :
    ∀ h : SqHist (mwFun k m V X H) (mwActs k m),
      (⟨(), ij⟩ : (_ : Unit) × (Fin k × Fin m)) ∉ h.map Entry.key →
      (xSpec H b q).cellsOf (fun _ => q) (fun _ => 0)
          (((xorSim H x).toRaw (xExt H)).replay (xSide H b q) ν h)
          (offNum (Sum.inl ij : (uNames k m V X).Idx USym.fresh)) =
        msgVal (.bool false)
  | [], _ => xorSpec_initMem_cell (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh
      false () (mwDec H) id (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b q _ (Sum.inl ij)
  | e :: h, he => by
    simp only [List.map_cons, List.mem_cons, not_or] at he
    have ih := xorSim_replay b q x ν ij h he.2
    have hcells : ∀ κ s (i : (uNames k m V X).Idx USym.fresh) args,
        i ≠ Sum.inl ij →
        (xSpec H b q).cellsOf (fun _ => q) (fun _ => 0)
          ((xSpec H b q).next (fun _ => q) (fun _ => 0) κ s () i args)
          (offNum (Sum.inl ij : (uNames k m V X).Idx USym.fresh)) =
        (xSpec H b q).cellsOf (fun _ => q) (fun _ => 0) s
          (offNum (Sum.inl ij : (uNames k m V X).Idx USym.fresh)) := by
      intro κ s i args hi
      rw [xorSpec_cellsOf_next (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh false ()
        (mwDec H) id (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) _ _ b q κ s i args]
      split
      · exact Function.update_of_ne (fun h' => hi ((Fintype.equivFin _).injective
          (Fin.ext h'.symm))) _ _
      · rfl
    rw [SimProto.replay]
    unfold SimProto.stepPost
    rcases e with ⟨⟨⟩, il, inp, ex, o⟩
    have hne : (Sum.inl il : (uNames k m V X).Idx USym.fresh) ≠ .inl ij := by
      intro h'
      exact he.1 (by simp only [Sum.inl.injEq] at h'; subst h'; rfl)
    split
    · simp only [SimProto.toRaw, DTm.toRaw, xorSim, DTm.post, DTm.postSeq]
      exact (hcells _ _ _ _ hne).trans ih
    · exact ih

/-- The raw form of the simulator of the one-time-pad step deduces `mwX b x` against the side
`b` at the call bound of the budget of `xorSim`. -/
theorem xorSim_deduces (b : Bool) (x : Fin k × Fin m → X) :
    ∃ Inv, ((xorSim H x).toRaw (xExt H)).Deduces (xSide H b (xorSim H x).budget) (mwX H b x)
      Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (xSpec H b (xorSim H x).budget)
    (fun _ => (xorSim H x).budget) (fun _ => 0) (fun _ => le_rfl) _ _
    (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw]
    rfl
  · intro o ix ν inp ρ
    cases b <;> rfl
  · intro a i
    simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.PrevFree]
  · intro a i
    rfl
  · intro a i
    cases b <;> rfl
  · intro a i
    simp [xorSim, SimProto.toRaw, DTm.toRaw, DTm.SimNames, EquivSide.ofTmpl, SlotSpec.lens,
      nameLens, xSpec, xorSpec, mem_prfNames (N := uNames k m V X)]
  · intro ν h e _ hen
    rcases e with ⟨⟨⟩, ij, inp⟩
    have hr := xorSim_replay H b (xorSim H x).budget x ν ij h hen.1
    refine ⟨trivial, fun _ => ⟨trivial, ⟨trivial, trivial⟩, ⟨x ij, rfl⟩, ?_⟩⟩
    exact (xorSpec_cond_eval (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh false ()
      (mwDec H) id (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) b _ (Sum.inl ij) _ _).2
      ((congrArg (fun c => asMsg (c (offNum (Sum.inl ij : (uNames k m V X).Idx USym.fresh))))
        ((xSpec H b (xorSim H x).budget).callMem_cell _ _ _ _)).trans (congrArg asMsg hr))

/-- The queries of the reduction against the raw form of `xorSim` are calls. -/
theorem xorSim_wf (x : Fin k × Fin m → X) {ζ : Type}
    (Z : Env (Strat ζ (SqEv (mwFun k m V X H) (mwActs k m)) (SqOut (mwFun k m V X H))) ζ) :
    (((xorSim H x).toRaw (xExt H)).oprot.reduction Z).IsQueryBoundBy
      (fun y => if wfSlot (xExt H) (fun _ : Unit => 1) y = none then 1 else 0) 0 := by
  refine ((xorSim H x).toRaw (xExt H)).isQueryBoundBy_reduction_zero _ (fun o ix ms => ?_) Z
  have := wfSlot_argVals (xExt H) (fun _ : Unit => 1)
    (⟨o, ix⟩ : (_ : Unit) × (uNames k m V X).Idx USym.fresh) ms
  change (if wfSlot (xExt H) (fun _ : Unit => 1)
    ((⟨o, ix⟩ : (_ : Unit) × (uNames k m V X).Idx USym.fresh), SlotSpec.argVals (xExt H) ms) =
      none then 1 else 0) = 0
  erw [this]
  rfl

end XORStep

/-! ## Unlinkability -/

section Unlink

variable (H : V → Msg (uNames k m V X) X → X)

/-- The keyed function of the hash: `G s (x, msg) = H (s x) msg`. -/
def G : (KIdx k m → V) → HQuery (mwFun k m V X H) USym.key → X := fun s q => H (s q.1) q.2

open Classical in
/-- **Each side of the tags is equivalent to the tags with fresh names.** The bound is the PRF
advantage of `G H` against `prfRed` plus the collision term of the hash points; the one-time-pad
step adds `0`. -/
theorem mw_equiv_fresh (κ : Fin k × Fin m → KIdx k m) (idv : KIdx k m → X) :
    Indist (mw H κ idv).sys (mwFresh H).sys fun _ Z =>
      PRF_q_Advantage (G H) (prfRed (mw H κ idv) USym.key Msg.dat Z) +
        ((spot H κ).collCard : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have h1 := prf_names (mw H κ idv) (spot H κ) (mw_namePos H κ idv)
    (by decide : USym.nonce ≠ USym.key) (by decide : USym.fresh ≠ USym.nonce)
    Msg.dat (fun _ => rfl) (rho_injective κ) (G H) (fun _ _ _ => rfl)
  obtain ⟨_, hXL⟩ := xorSim_deduces H true fun ij => idv (κ ij)
  obtain ⟨_, hXR⟩ := xorSim_deduces H false fun ij => idv (κ ij)
  have h3 := crypto_rule (xE H (xorSim H fun ij => idv (κ ij)).budget)
    (mwX H true fun ij => idv (κ ij)) (mwFresh H) _ hXL hXR
  have h := (h1.trans (toFresh_equiv H κ idv)).trans h3
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  have hq := ((xorSim H fun ij => idv (κ ij)).toRaw (xExt H)).isQueryBound_reduction_budget Z
  rw [SimProto.budget_toRaw] at hq
  have hx := xorEquiv_adv (N := uNames k m V X) (F := mwFun k m V X H) USym.fresh false ()
    (mwDec H) id (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (xorSim H fun ij => idv (κ ij)).budget
    (((xorSim H fun ij => idv (κ ij)).toRaw (xExt H)).oprot.reduction Z)
    (xorSim_wf H _ Z) hq
  beta_reduce
  rw [add_zero]
  exact (add_le_add le_rfl hx.le).trans (le_of_eq (add_zero _))

open Classical in
/-- **Unlinkability of the Molnar–Wagner tags.** The tags with one key and one identity per tag
and the tags with one key and one identity per session are equivalent with bound, at the
environment `Z`, the PRF advantages of `G H` against the reductions `prfRed` of the two sides,
plus `k · m · (m - 1) / |V|`, the collisions of the nonces of one identity. -/
theorem mw_unlinkable (idv : KIdx k m → X) (idv' : KIdx k m → X) :
    Indist (mw H realKey idv).sys (mw H idealKey idv').sys fun _ Z =>
      PRF_q_Advantage (G H) (prfRed (mw H realKey idv) USym.key Msg.dat Z) +
        PRF_q_Advantage (G H) (prfRed (mw H idealKey idv') USym.key Msg.dat Z) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have h := (mw_equiv_fresh H realKey idv).trans
    (UCCoupling.realizes_symm (mw_equiv_fresh H idealKey idv'))
  intro ζ Z
  refine (h ζ Z).trans (le_of_eq ?_)
  rw [collCard_real, collCard_ideal]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  ring

end Unlink

end CatCrypt.Crypto.SquirrelLogic.Examples.MW

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHSampler
public import CatCryptCore.Crypto.FiatShamirROM.MPCitHTreeHops

/-!
# The hops from the seven-round signer to the ideal sampler

The samplers between the real signer of `Params7.protocol` and its ideal sampler
`Params7.idealSampler`, for a commitment whose acceptance of an opening does not depend on the
root (`Params7.AccFixed`). Each sampler draws the data of the attempt (the opening of the
hidden leaves, the leaf seeds and the leaf strings) from a law that depends only on the hidden
leaves of the values.

* `lawReal`: the opening of a uniform root, its leaves and their expansions.
* `lawGgm`: the opening of a uniform root with uniform seeds at the hidden leaves and their
  expansions; the hop from `lawReal` is the hiding of the commitment.
* `lawMid`: the leaves of a uniform root, fresh seeds at the hidden leaves and the expansions
  of other uniform seeds as their strings; it differs from `lawGgm` at hidden points only.
* `lawIdeal`: the same with uniform strings at the hidden leaves; the hop from `lawMid` is the
  PRG game of the expansion, and its sampler is the ideal sampler.

The hiding and PRG hops are instances of the weighted slot hybrid
`advantage_chalGame_slotSampler_le_wt` of `MPCitHTreeHops`, with the hidden leaves of the values
as the slot.

## Main definitions

* `Protocol.Attempt.freezeAt` — an attempt frozen at the values
* `Params7.datAtt`, `Params7.datSampler` — the attempt of the data and its samplers
* `Params7.lawReal`, `Params7.lawGgm`, `Params7.lawMid`, `Params7.lawIdeal` — the laws
* `Params7.hideRed`, `Params7.prgRed` — the reductions to the hiding and to the PRG

## Main statements

* `chalGame_congr_freezeAt` — samplers with the same frozen attempts have the same challenge
  games
* `Params7.advantage_chalGame_real_ggm_le` — the hiding hop
* `Params7.ggm_hidCoupledAt_mid` — the coupling up to hidden points
* `Params7.advantage_chalGame_mid_ideal_le` — the PRG hop
* `Params7.advantage_chalGame_witSampler_idealSampler_le` — the hybrid term between the signer
  and the ideal sampler
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## Attempts frozen at the values -/

section Freeze

variable {G : Protocol}

/-- The attempt `a` frozen at the values `e`: at all values, its points, public marks and
answer at `e`. -/
def Protocol.Attempt.freezeAt (e : Fin G.μ → G.Ch) (a : G.Attempt) : G.Attempt where
  key _ := a.key e
  key_causal _ _ _ _ := rfl
  key_inj _ i j h := a.key_inj e i j h
  pub _ := a.pub e
  sign _ := a.sign e

/-- Attempts with the same points, public marks and answer at `e` have the same frozen
attempt at `e`. -/
theorem Protocol.Attempt.freezeAt_congr {e : Fin G.μ → G.Ch} {a₁ a₂ : G.Attempt}
    (hk : a₁.key e = a₂.key e) (hp : a₁.pub e = a₂.pub e) (hs : a₁.sign e = a₂.sign e) :
    a₁.freezeAt e = a₂.freezeAt e := by
  unfold Protocol.Attempt.freezeAt
  congr 1 <;> simp only [hk, hp, hs]

/-- When all entries are programmed, the values of an attempt are the given values. -/
theorem Protocol.Attempt.vals_of_programmed (hev : ∀ i, G.ev i = false) (a : G.Attempt)
    (look : G.Key → Option G.Ch) (e : Fin G.μ → G.Ch) : a.vals look e = e := by
  unfold Protocol.Attempt.vals
  exact effVec_of_none _ _ a.key_causal e fun i => by simp [hev i]

/-- When all entries are programmed, the signing answer of an attempt is the answer of the
attempt frozen at its values. -/
theorem attSignOut_freezeAt (hev : ∀ i, G.ev i = false) (t : G.Tables) (b : Bool) (m : G.Msg)
    (e : Fin G.μ → G.Ch) (a : G.Attempt) :
    attSignOut t b m e (a.freezeAt e) = attSignOut t b m e a := by
  simp only [attSignOut, Protocol.Attempt.vals_of_programmed hev]
  rfl

/-- **Samplers with the same frozen attempts have the same challenge games**, when all entries
are programmed. -/
theorem chalGame_congr_freezeAt (hev : ∀ i, G.ev i = false) {C₁ C₂ : G.Sampler}
    (h : ∀ xw m e, (C₁ xw m e).map (Protocol.Attempt.freezeAt e) =
      (C₂ xw m e).map (Protocol.Attempt.freezeAt e))
    (B : G.ChalDist) : chalGame C₁ B = chalGame C₂ B := by
  have hO : ∀ xw, chalOracle C₁ xw = chalOracle C₂ xw := by
    intro xw
    funext u q
    have hA : ∀ e, (C₁ xw q.1 e).map (attSignOut q.2.1 q.2.2 q.1 e) =
        (C₂ xw q.1 e).map (attSignOut q.2.1 q.2.2 q.1 e) := by
      intro e
      have hf : attSignOut q.2.1 q.2.2 q.1 e =
          attSignOut q.2.1 q.2.2 q.1 e ∘ Protocol.Attempt.freezeAt e :=
        funext fun a => (attSignOut_freezeAt hev _ _ _ _ a).symm
      rw [hf, ← PMF.map_comp, ← PMF.map_comp, h]
    simp only [chalOracle, attSign, hA]
  unfold chalGame
  simp only [hO]

end Freeze

namespace VOLEitH

section Hops

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace Params7

variable (P : Params7 F K)

/-! ## Hidden leaves fixed by the values -/

/-- The acceptance of an opening does not depend on the root. -/
def AccFixed : Prop :=
  ∀ (r r' : P.B.Root) (i : Hid P.L.X), (P.B.openAt r i).isSome = (P.B.openAt r' i).isSome

/-- The counter of the values at a fixed root. -/
noncomputable def selE (v : P.Vals) : Option (Fin P.nCtr) := P.selOf (Classical.arbitrary _) v

/-- The hidden leaves of the values at a fixed root. -/
noncomputable def hidE (v : P.Vals) : Option (Hid P.L.X) := P.hidOf (Classical.arbitrary _) v

/-- The law of the hidden leaves of uniform values: `P.hidWt h` is the probability that uniform
values have the hidden leaves `h`. -/
noncomputable def hidWt : PMF (Option (Hid P.L.X)) := slotWt P.hidE

/-- When the acceptance does not depend on the root, the counter of the signer does not. -/
theorem selOf_eq_selE (hA : P.AccFixed) (r : P.B.Root) (v : P.Vals) :
    P.selOf r v = P.selE v := by
  unfold selE selOf
  simp only [hA r (Classical.arbitrary _)]

/-- When the acceptance does not depend on the root, the hidden leaves do not. -/
theorem hidOf_eq_hidE (hA : P.AccFixed) (r : P.B.Root) (v : P.Vals) :
    P.hidOf r v = P.hidE v := by
  unfold hidE hidOf
  rw [P.selOf_eq_selE hA, P.selOf_eq_selE hA]

/-- The hidden leaves of the values have an accepted opening at every root. -/
theorem isSome_openAt_of_hidE (hA : P.AccFixed) {v : P.Vals} {i : Hid P.L.X}
    (h : P.hidE v = some i) (r : P.B.Root) : (P.B.openAt r i).isSome = true := by
  unfold hidE hidOf at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold selOf firstOk at hk
  have hp := List.find?_some hk
  simp only [Bool.and_eq_true] at hp
  rw [hA r (Classical.arbitrary _)]
  exact hp.2

/-! ## The attempt of the data -/

/-- The data of an attempt: the opening of the hidden leaves, the leaf seeds and the leaf
strings. -/
abbrev Dat : Type := Option P.B.Open × (P.LeafIdx → P.B.Leaf) × P.Leaves

/-- The answer with the opening `o`, the salt `s` and the messages `z` at the counter of the
values `v`, and nothing when no counter passes. -/
noncomputable def sigD (o : Option P.B.Open) (s : P.Salt) (z : P.Msgs) (v : P.Vals) :
    Option P.Sig :=
  (P.selE v).bind fun k =>
    o.map fun o =>
      { salt := s
        corr := z.1
        uH := z.2.1
        d := z.2.2.2.1
        a := z.2.2.2.2
        c3 := P.c3At v k
        ctr := k
        opening := o
        hidCom := P.hidComOf (P.decode (P.c3At v k)) v }

/-- The answer of an attempt on a root is the answer with the opening of its hidden leaves. -/
theorem sigOf_eq_sigD (hA : P.AccFixed) (r : P.B.Root) (s : P.Salt) (z : P.Msgs) (v : P.Vals) :
    P.sigOf r s z v = P.sigD ((P.hidE v).bind (P.B.openAt r)) s z v := by
  rw [show P.hidE v = (P.selE v).map fun k => P.decode (P.c3At v k) from rfl]
  unfold sigOf sigD
  rw [P.selOf_eq_selE hA]
  cases P.selE v <;> simp

variable (M : Type) [DecidableEq M]

/-- The attempt of the data `d` with the salt `s` on the values `e`: the points of the leaf
seeds and of the messages of the leaf strings of `d`, the public marks of the hidden leaves of
`e`, and the answer with the opening of `d`. -/
noncomputable def datAtt (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (d : P.Dat) (s : P.Salt) :
    (P.protocol M).Attempt where
  key v := P.zKey M y m s d.2.1 (P.msgs x (P.c1Of e) (P.chOf e) d.2.2) v
  key_causal v v' i h := P.entKey_causal M _ _ _ _ _ _ _ _ _ v v' i h
  key_inj v i j h := P.entKey_inj M _ _ _ _ _ _ _ _ _ v i j h
  pub _ := P.pubAt (P.hidE e)
  sign v := P.sigD d.1 s (P.msgs x (P.c1Of e) (P.chOf e) d.2.2) v

/-- The sampler that draws the data from the law `Λ` of the hidden leaves of the values and a
uniform salt. -/
noncomputable def datSampler (Λ : Option (Hid P.L.X) → PMF P.Dat) : (P.protocol M).Sampler :=
  slotSampler (fun _ _ e => P.hidE e)
    (fun xw m e d => (PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e d)) Λ

/-- The attempts of data with the same opening and strings and with seeds that agree off the
hidden leaves of the values agree up to hidden points. -/
theorem datAtt_hidAgreeAt (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals) (s : P.Salt)
    (d₁ d₂ : P.Dat) (ho : d₁.1 = d₂.1) (hr : d₁.2.2 = d₂.2.2)
    (hs : ∀ i, P.hidE e = some i → ∀ l : P.LeafIdx, l.2 ≠ i l.1 → d₁.2.1 l = d₂.2.1 l) :
    (P.datAtt M y x m e d₁ s).HidAgreeAt e (P.datAtt M y x m e d₂ s) := by
  refine ⟨fun v i hi => absurd (show false = true from hi) Bool.false_ne_true, fun look => ?_⟩
  rw [Protocol.Attempt.vals_of_programmed (fun _ => rfl) _ look e]
  refine ⟨rfl, ?_, ?_⟩
  · simp only [datAtt, ho, hr]
  · intro j hj
    cases hh : P.hidE e with
    | none => simp [datAtt, hh, pubAt] at hj
    | some i =>
      simp only [datAtt, hr]
      exact P.zKey_seed_congr M y m s _ e i (hs i hh) j (by simpa [datAtt, hh] using hj)

/-- Attempts on values without hidden leaves agree up to hidden points. -/
theorem datAtt_hidAgreeAt_none (y : P.R.Y) (x : P.R.X) (m : M) (e : P.Vals)
    (he : P.hidE e = none) (d₁ d₂ : P.Dat) (s₁ s₂ : P.Salt) :
    (P.datAtt M y x m e d₁ s₁).HidAgreeAt e (P.datAtt M y x m e d₂ s₂) := by
  have hsel : P.selE e = none := by
    rw [show P.hidE e = (P.selE e).map fun k => P.decode (P.c3At e k) from rfl] at he
    simpa using he
  refine ⟨fun v i hi => absurd (show false = true from hi) Bool.false_ne_true, fun look => ?_⟩
  rw [Protocol.Attempt.vals_of_programmed (fun _ => rfl) _ look e]
  refine ⟨by simp only [datAtt, he], by simp only [datAtt, sigD, hsel, Option.bind_none], ?_⟩
  intro j hj
  simp [datAtt, he, pubAt] at hj

/-! ## The laws of the data -/

/-- The leaf seeds from the opening `o` of the hidden leaves `i`, with the seeds `u` at the
hidden leaves. -/
noncomputable def seedsD (i : Hid P.L.X) (o : Option P.B.Open) (u : Fin P.L.τ → P.B.Leaf) :
    P.LeafIdx → P.B.Leaf := fun l =>
  if l.2 = i l.1 then u l.1 else P.B.recon i (o.getD (Classical.arbitrary _)) l.1 l.2

/-- The data of an opening of the hidden leaves `i` and seeds at the hidden leaves: the leaf
seeds `seedsD` and their expansions. -/
noncomputable def embedD (i : Hid P.L.X) (q : Option P.B.Open × (Fin P.L.τ → P.B.Leaf)) :
    P.Dat :=
  (q.1, P.seedsD i q.1 q.2, fun j x => P.expand (P.seedsD i q.1 q.2 ⟨j, x⟩))

/-- An accepted opening of a root gives the leaf seeds of the root. -/
theorem seedsD_openAt (i : Hid P.L.X) (r : P.B.Root) (hr : (P.B.openAt r i).isSome = true) :
    P.seedsD i (P.B.openAt r i) (fun j => P.B.leaf r j (i j)) = fun l => P.B.leaf r l.1 l.2 := by
  funext l
  unfold seedsD
  split_ifs with h
  · rw [h]
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hr
    rw [ho, Option.getD_some]
    exact P.B.recon_openAt r i o ho l.1 l.2 h

/-- The data of the ideal sampler at the hidden leaves `h`: the opening of the root, the fresh
seeds at the hidden leaves and the strings `p.2` at the hidden leaves. -/
noncomputable def datOf (h : Option (Hid P.L.X))
    (p : (P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str)) : P.Dat :=
  (h.bind (P.B.openAt p.1.1), P.seedOf h p.1.1 p.1.2, P.fillOpt h (P.leavesOf p.1.1) p.2)

/-- The law of the real signer: the opening of a uniform root, its leaf seeds and their
expansions. -/
noncomputable def lawReal : Option (Hid P.L.X) → PMF P.Dat
  | some i => (PMF.uniformFintype P.B.Root).map fun r =>
      P.embedD i (P.B.openAt r i, fun j => P.B.leaf r j (i j))
  | none => (PMF.uniformFintype P.B.Root).map fun r =>
      (none, fun l => P.B.leaf r l.1 l.2, P.leavesOf r)

/-- The law with uniform seeds at the hidden leaves and their expansions. -/
noncomputable def lawGgm : Option (Hid P.L.X) → PMF P.Dat
  | some i => (PMF.uniformFintype (P.B.Root × (Fin P.L.τ → P.B.Leaf))).map fun p =>
      P.embedD i (P.B.openAt p.1 i, p.2)
  | none => P.lawReal none

/-- The expansion of seeds at each vector. -/
def expandTau (u : Fin P.L.τ → P.B.Leaf) : Fin P.L.τ → P.L.Str := fun j => P.expand (u j)

/-- The law with fresh seeds at the hidden leaves and the expansions of other uniform seeds as
the strings of the hidden leaves. -/
noncomputable def lawMid (h : Option (Hid P.L.X)) : PMF P.Dat :=
  (PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.B.Leaf))).map
    fun p => P.datOf h (p.1, P.expandTau p.2)

/-- The law of the ideal sampler: fresh seeds and uniform strings at the hidden leaves. -/
noncomputable def lawIdeal (h : Option (Hid P.L.X)) : PMF P.Dat :=
  (PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str))).map
    (P.datOf h)

/-! ## The real signer and the ideal sampler as data samplers -/

/-- **The real signer has the challenge games of the data sampler of `lawReal`.** -/
theorem chalGame_witSampler_eq (hA : P.AccFixed) (B : (P.protocol M).ChalDist) :
    chalGame (P.protocol M).witSampler B = chalGame (P.datSampler M P.lawReal) B := by
  refine chalGame_congr_freezeAt (fun _ => rfl) (fun xw m e => ?_) B
  obtain ⟨g, hg, hg1, hg2, hg3⟩ : ∃ g : P.B.Root → P.Dat,
      P.lawReal (P.hidE e) = (PMF.uniformFintype P.B.Root).map g ∧
      (∀ r, (g r).1 = (P.hidE e).bind (P.B.openAt r)) ∧
      (∀ r, (g r).2.1 = fun l => P.B.leaf r l.1 l.2) ∧ (∀ r, (g r).2.2 = P.leavesOf r) := by
    cases h : P.hidE e with
    | none => exact ⟨fun r => (none, fun l => P.B.leaf r l.1 l.2, P.leavesOf r), rfl,
        fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    | some i =>
      have hs := fun r => P.seedsD_openAt i r (P.isSome_openAt_of_hidE hA h r)
      refine ⟨fun r => P.embedD i (P.B.openAt r i, fun j => P.B.leaf r j (i j)), rfl,
        fun _ => rfl, fun r => hs r, fun r => ?_⟩
      funext j x
      exact congrArg P.expand (congrFun (hs r) ⟨j, x⟩)
  simp only [Protocol.witSampler, datSampler, slotSampler, hg]
  rw [PMF.uniform_prod_eq_bind]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine PMF.bind_congr_support _ _ _ fun r _ => ?_
  congr 1
  funext s
  refine Protocol.Attempt.freezeAt_congr ?_ ?_ ?_
  · change P.keyAt M xw.1 xw.2 m (r, s) e =
      P.zKey M xw.1 m s (g r).2.1 (P.msgs xw.2 (P.c1Of e) (P.chOf e) (g r).2.2) e
    rw [hg2, hg3]
    rfl
  · change P.pubAt (P.hidOf r e) = P.pubAt (P.hidE e)
    rw [P.hidOf_eq_hidE hA]
  · change P.signAt xw.2 (r, s) e =
      P.sigD (g r).1 s (P.msgs xw.2 (P.c1Of e) (P.chOf e) (g r).2.2) e
    rw [hg1, hg3]
    exact P.sigOf_eq_sigD hA r s _ e

/-- **The ideal sampler has the challenge games of the data sampler of `lawIdeal`.** -/
theorem chalGame_idealSampler_eq (hA : P.AccFixed) (B : (P.protocol M).ChalDist) :
    chalGame (P.idealSampler M) B = chalGame (P.datSampler M P.lawIdeal) B := by
  refine chalGame_congr_freezeAt (fun _ => rfl) (fun xw m e => ?_) B
  let E : ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str)) × P.Salt ≃ P.IdRand :=
    ⟨fun y => ((y.1.1.1, y.2, y.1.2), y.1.1.2), fun q => (((q.1.1, q.2), q.1.2.2), q.1.2.1),
      fun _ => rfl, fun _ => rfl⟩
  simp only [idealSampler, datSampler, slotSampler, lawIdeal]
  rw [← PMF.uniformFintype_map_equiv E, PMF.uniform_prod_eq_bind]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine PMF.bind_congr_support _ _ _ fun p _ => ?_
  congr 1
  funext s
  refine Protocol.Attempt.freezeAt_congr ?_ ?_ ?_
  · change P.zKey M xw.1 m s (P.seedOf (P.hidOf p.1.1 e) p.1.1 p.1.2)
        (P.msgs xw.2 (P.c1Of e) (P.chOf e) (P.fillOpt (P.hidOf p.1.1 e) (P.leavesOf p.1.1) p.2)) e =
      P.zKey M xw.1 m s (P.seedOf (P.hidE e) p.1.1 p.1.2)
        (P.msgs xw.2 (P.c1Of e) (P.chOf e) (P.fillOpt (P.hidE e) (P.leavesOf p.1.1) p.2)) e
    rw [P.hidOf_eq_hidE hA]
  · change P.pubAt (P.hidOf p.1.1 e) = P.pubAt (P.hidE e)
    rw [P.hidOf_eq_hidE hA]
  · change P.sigOf p.1.1 s
        (P.msgs xw.2 (P.c1Of e) (P.chOf e) (P.fillOpt (P.hidOf p.1.1 e) (P.leavesOf p.1.1) p.2)) e =
      P.sigD ((P.hidE e).bind (P.B.openAt p.1.1)) s
        (P.msgs xw.2 (P.c1Of e) (P.chOf e) (P.fillOpt (P.hidE e) (P.leavesOf p.1.1) p.2)) e
    rw [P.hidOf_eq_hidE hA]
    exact P.sigOf_eq_sigD hA _ s _ e

/-! ## The hiding hop -/

/-- **The reduction to the hiding of the commitment at the hidden leaves `i`.** On an opening
and seeds at the hidden leaves it runs `slotRedW` at the hidden leaves `i` on their data. -/
noncomputable def hideRed (B : (P.protocol M).ChalDist) (i : Hid P.L.X)
    (q : Option P.B.Open × (Fin P.L.τ → P.B.Leaf)) : SPComp Bool :=
  slotRedW (G := P.protocol M) P.hidE
    (fun xw m e d => (PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e d))
    B (some i) (P.embedD i q)

/-- The hop from `lawReal` to `lawGgm` at the hidden leaves `i` is the hiding advantage of
the commitment with the identity expansion. -/
theorem advantageA_lawReal_lawGgm (i : Hid P.L.X) (D : P.Dat → SPComp Bool) :
    AdvantageA (liftPMF (P.lawReal (some i))) (liftPMF (P.lawGgm (some i))) D =
      P.B.hideAdv id i (fun q => D (P.embedD i q)) := by
  have h1 : liftPMF (P.lawReal (some i)) =
      (liftPMF ((PMF.uniformFintype P.B.Root).map fun r =>
        (P.B.openAt r i, fun j => id (P.B.leaf r j (i j))))).bind
        fun q => SPComp.pure (P.embedD i q) := by
    rw [liftPMF_bind_pure, PMF.map_comp]
    rfl
  have h2 : liftPMF (P.lawGgm (some i)) =
      (liftPMF ((PMF.uniformFintype (P.B.Root × (Fin P.L.τ → P.B.Leaf))).map fun p =>
        (P.B.openAt p.1 i, p.2))).bind fun q => SPComp.pure (P.embedD i q) := by
    rw [liftPMF_bind_pure, PMF.map_comp]
    rfl
  rw [h1, h2, CatCrypt.Relational.advantage_factorization]
  unfold BAVC.hideAdv
  simp only [SPComp.pure_bind]

/-- **The hiding hop.** The advantage between the challenge games of the data samplers of
`lawReal` and `lawGgm` is at most the sum over the hidden leaves `i` of the probability
`P.hidWt (some i)` that uniform values hide `i` times the hiding advantage of `hideRed` at
`i`. -/
theorem advantage_chalGame_real_ggm_le (B : (P.protocol M).ChalDist)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame (P.datSampler M P.lawReal) B) (chalGame (P.datSampler M P.lawGgm) B) ≤
      ∑ i : Hid P.L.X, P.hidWt (some i) * P.B.hideAdv id i (P.hideRed M B i) := by
  refine (advantage_chalGame_slotSampler_le_wt _ _ _ _ B hB).trans (le_of_eq ?_)
  rw [Fintype.sum_option, show P.lawGgm none = P.lawReal none from rfl,
    show ∀ D, AdvantageA (liftPMF (P.lawReal none)) (liftPMF (P.lawReal none)) D = 0 from
      fun D => Advantage_self _, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [P.advantageA_lawReal_lawGgm]
  rfl

/-! ## The coupling up to hidden points -/

/-- **The data samplers of `lawGgm` and `lawMid` are coupled up to hidden points.** -/
theorem ggm_hidCoupledAt_mid (hA : P.AccFixed) (xw : P.R.Y × P.R.X) :
    (P.protocol M).HidCoupledAt (P.datSampler M P.lawGgm) (P.datSampler M P.lawMid) xw := by
  intro m e
  have key : ∀ Qd : PMF (P.Dat × P.Dat), Qd.map Prod.fst = P.lawGgm (P.hidE e) →
      Qd.map Prod.snd = P.lawMid (P.hidE e) →
      (∀ p ∈ Qd.support, ∀ s, (P.datAtt M xw.1 xw.2 m e p.1 s).HidAgreeAt e
        (P.datAtt M xw.1 xw.2 m e p.2 s)) →
      ∃ Q : PMF ((P.protocol M).Attempt × (P.protocol M).Attempt),
        PMF.map Prod.fst Q = P.datSampler M P.lawGgm xw m e ∧
        PMF.map Prod.snd Q = P.datSampler M P.lawMid xw m e ∧
        ∀ p ∈ Q.support, Protocol.Attempt.HidAgreeAt e p.1 p.2 := by
    intro Qd h1 h2 h3
    refine ⟨Qd.bind fun p => (PMF.uniformFintype P.Salt).map fun s =>
      (P.datAtt M xw.1 xw.2 m e p.1 s, P.datAtt M xw.1 xw.2 m e p.2 s), ?_, ?_, ?_⟩
    · simp only [datSampler, slotSampler, ← h1, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    · simp only [datSampler, slotSampler, ← h2, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    · intro p hp
      simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
      obtain ⟨d, hd, s, -, rfl⟩ := hp
      exact h3 d hd s
  cases h : P.hidE e with
  | none =>
    refine key ((P.lawGgm none).bind fun d₁ => (P.lawMid none).map (d₁, ·)) ?_ ?_ ?_
    · have h0 : ∀ (a : P.Dat) (μ : PMF P.Dat), μ.map (fun _ => a) = PMF.pure a :=
        fun a μ => PMF.map_const _ _
      rw [h]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, h0, PMF.bind_pure]
    · rw [h]
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
      exact PMF.map_id _
    · intro p _ s
      exact P.datAtt_hidAgreeAt_none M _ _ m e h _ _ _ _
  | some i =>
    have hrec : ∀ (r : P.B.Root) (u : Fin P.L.τ → P.B.Leaf) (l : P.LeafIdx), l.2 ≠ i l.1 →
        P.seedsD i (P.B.openAt r i) u l = P.B.leaf r l.1 l.2 := by
      intro r u l hl
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (P.isSome_openAt_of_hidE hA h r)
      unfold seedsD
      simp only [hl, ↓reduceIte, ho, Option.getD_some]
      exact P.B.recon_openAt r i o ho l.1 l.2 hl
    let E : ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.B.Leaf)) ≃
        ((P.B.Root × (Fin P.L.τ → P.B.Leaf)) × (P.LeafIdx → P.B.Leaf)) :=
      ⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩
    have hπ : (PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) ×
          (Fin P.L.τ → P.B.Leaf))).map (fun q => (q.1.1, q.2)) =
        PMF.uniformFintype (P.B.Root × (Fin P.L.τ → P.B.Leaf)) := by
      rw [← PMF.map_uniform_fst (A := P.B.Root × (Fin P.L.τ → P.B.Leaf))
        (B := P.LeafIdx → P.B.Leaf), ← PMF.uniformFintype_map_equiv E, PMF.map_comp]
      rfl
    refine key ((PMF.uniformFintype ((P.B.Root × (P.LeafIdx → P.B.Leaf)) ×
        (Fin P.L.τ → P.B.Leaf))).map fun q =>
      (P.embedD i (P.B.openAt q.1.1 i, q.2), P.datOf (some i) (q.1, P.expandTau q.2))) ?_ ?_ ?_
    · rw [h, PMF.map_comp]
      change _ = PMF.map (fun p => P.embedD i (P.B.openAt p.1 i, p.2))
        (PMF.uniformFintype (P.B.Root × (Fin P.L.τ → P.B.Leaf)))
      rw [← hπ, PMF.map_comp]
      rfl
    · rw [h, PMF.map_comp]
      rfl
    · intro p hp s
      simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨q, -, rfl⟩ := hp
      refine P.datAtt_hidAgreeAt M _ _ m e s _ _ rfl ?_ ?_
      · funext j x
        change P.expand (P.seedsD i (P.B.openAt q.1.1 i) q.2 ⟨j, x⟩) =
          if x = i j then P.expand (q.2 j) else P.expand (P.B.leaf q.1.1 j x)
        split_ifs with hx
        · subst hx
          simp [seedsD]
        · rw [hrec _ _ ⟨j, x⟩ hx]
      · intro i' hi' l hl
        obtain rfl : i = i' := Option.some.inj (h.symm.trans hi')
        change P.seedsD i (P.B.openAt q.1.1 i) q.2 l = P.seedOf (some i) q.1.1 q.1.2 l
        rw [hrec _ _ l hl]
        simp [seedOf, hl]

/-- **The coupling hop.** The `k`-th hybrid distinguisher with the predicate `winsOrFlag` has
advantage at most the two flag probabilities between the data samplers of `lawGgm` and
`lawMid`. -/
theorem advantage_chalGame_ggm_mid_le (hA : P.AccFixed) (D D' : (P.protocol M).Sampler) (k : ℕ)
    {qH qS : ℕ} (A : (P.protocol M).Adversary qH qS) :
    Advantage (chalGame (P.datSampler M P.lawGgm) (hybDistBy winsOrFlag D D' k A))
        (chalGame (P.datSampler M P.lawMid) (hybDistBy winsOrFlag D D' k A)) ≤
      hybFlagProb D D' (P.datSampler M P.lawGgm) k A +
        hybFlagProb D D' (P.datSampler M P.lawMid) k A :=
  Protocol.advantage_chalGame_hidCoupled _ _ _ _ k A fun xw _ => P.ggm_hidCoupledAt_mid M hA xw

/-! ## The PRG hop -/

/-- **The reduction to the PRG of the expansion at the hidden leaves `h`.** On a root, fresh
seeds and strings it runs `slotRedW` at the hidden leaves `h` on their data. -/
noncomputable def prgRed (B : (P.protocol M).ChalDist) (h : Option (Hid P.L.X))
    (p : (P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str)) : SPComp Bool :=
  slotRedW (G := P.protocol M) P.hidE
    (fun xw m e d => (PMF.uniformFintype P.Salt).map (P.datAtt M xw.1 xw.2 m e d))
    B h (P.datOf h p)

/-- The hop from `lawMid` to `lawIdeal` is the PRG advantage of the expansion. -/
theorem advantageA_lawMid_lawIdeal (h : Option (Hid P.L.X)) (D : P.Dat → SPComp Bool) :
    AdvantageA (liftPMF (P.lawMid h)) (liftPMF (P.lawIdeal h)) D =
      CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
        (MPCitH.expandRed fun p => D (P.datOf h p)) := by
  have hX : liftPMF (P.lawMid h) =
      ((SPComp.sample ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.B.Leaf))).bind
        fun y => SPComp.pure (y.1, P.expandTau y.2)).bind
        fun p => SPComp.pure (P.datOf h p) := by
    rw [SPComp.bind_assoc]
    simp only [SPComp.pure_bind]
    rw [sample_eq_liftPMF, liftPMF_bind_pure]
    rfl
  have hY : liftPMF (P.lawIdeal h) =
      (liftPMF (PMF.uniformFintype
        ((P.B.Root × (P.LeafIdx → P.B.Leaf)) × (Fin P.L.τ → P.L.Str)))).bind
        fun p => SPComp.pure (P.datOf h p) := by
    rw [liftPMF_bind_pure]
    rfl
  rw [hX, hY, CatCrypt.Relational.advantage_factorization, ← MPCitH.advantageA_sample_expand]
  simp only [SPComp.pure_bind]

/-- **The PRG hop.** The advantage between the challenge games of the data samplers of
`lawMid` and `lawIdeal` is at most the sum over the hidden leaves `h` of the probability
`P.hidWt h` that uniform values have them times the PRG advantage of the expansion of the
reduction `prgRed` at `h`. -/
theorem advantage_chalGame_mid_ideal_le (B : (P.protocol M).ChalDist)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame (P.datSampler M P.lawMid) B) (chalGame (P.datSampler M P.lawIdeal) B) ≤
      ∑ h : Option (Hid P.L.X), P.hidWt h *
        CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
          (MPCitH.expandRed (P.prgRed M B h)) :=
  (advantage_chalGame_slotSampler_le_wt _ _ _ _ B hB).trans
    (le_of_eq (Finset.sum_congr rfl fun h _ => by rw [P.advantageA_lawMid_lawIdeal]; rfl))

/-! ## The hybrid term -/

/-- **The hybrid term between the seven-round signer and the ideal sampler.** At the `k`-th
hybrid distinguisher, the advantage between the challenge games of the real signer and the ideal
sampler is at most the hiding advantages of `hideRed`, the two flag probabilities of the
coupling up to hidden points, and the PRG advantages of `prgRed`. -/
theorem advantage_chalGame_witSampler_idealSampler_le (hA : P.AccFixed) (k : ℕ) {qH qS : ℕ}
    (A : (P.protocol M).Adversary qH qS) :
    Advantage
        (chalGame (P.protocol M).witSampler
          (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A))
        (chalGame (P.idealSampler M)
          (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A)) ≤
      ∑ i : Hid P.L.X, P.hidWt (some i) * P.B.hideAdv id i (P.hideRed M
          (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A) i) +
        (hybFlagProb (P.protocol M).witSampler (P.idealSampler M) (P.datSampler M P.lawGgm) k A +
          hybFlagProb (P.protocol M).witSampler (P.idealSampler M) (P.datSampler M P.lawMid) k A)
        + ∑ h : Option (Hid P.L.X), P.hidWt h *
          CatCrypt.Examples.PRG.PRG_Adv (MPCitH.expandScheme P.expandTau)
            (MPCitH.expandRed (P.prgRed M
              (hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A) h)) := by
  have hB := isQueryBound_hybDistBy winsOrFlag (P.protocol M).witSampler (P.idealSampler M) k A
  rw [P.chalGame_witSampler_eq M hA, P.chalGame_idealSampler_eq M hA]
  refine (advantage_triangle _ _ _).trans (add_le_add ((advantage_triangle _ _ _).trans
    (add_le_add (P.advantage_chalGame_real_ggm_le M _ hB) ?_))
    (P.advantage_chalGame_mid_ideal_le M _ hB))
  exact P.advantage_chalGame_ggm_mid_le M hA _ _ k A

/-! ## Time certificates -/

time_cert_try derive_reduction hideRed
time_cert_try derive_reduction prgRed

end Params7

end Hops

end VOLEitH

end CatCrypt.Crypto.FiatShamirROM

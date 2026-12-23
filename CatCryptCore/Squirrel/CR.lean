/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Squirrel.Examples.BasicHashFlow
public import CatCryptCore.Crypto.Assumptions.CR

/-!
# The `collision` rule of Squirrel's logic with a concrete bound

Known-key collision resistance: the key of the hash is the name `k[i₀]`, which may occur
anywhere in the protocol. At every executed action instance, the messages `u` and `v` of the
instance either differ under the hash or are equal, except with probability the collision
advantage of an explicit reduction. The reduction receives the key, draws the other names, runs
the environment against the protocol and outputs a colliding pair found in the history.

## Main results

* `crFml` — the local formula `H(κ, u) = H(κ, v) → u = v`, the key `κ` the value of `k[i₀]`.
* `crRed` — the reduction, a collision-finding adversary of `CR_Search_Game`.
* `prBad_sys_eq_sample` — the run of the system of a protocol is the run from a valuation drawn
  at the start.
* `collision_rule` — `SqHolds P (crFml …)` with the bound `CR_Search_Advantage hs (crRed P … Z)`.

The section `Examples` instantiates the rule at BasicHash with the identity encoding.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Game CR_Search_Advantage)
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## The run from a valuation drawn at the start -/

/-- A step of the lazily keyed system of a protocol from a state with the valuation `ν` is the
step `stepK` at `ν`. -/
theorem SqProto.keyed_lazy_step_some (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) :
    (P.keyed.lazy (nameDist N)).step (some ν, h) e =
      SPComp.pure ((some ν, (P.stepK ν h e).1), (P.stepK ν h e).2) := by
  simp [KeyedSys.lazy, KeyedSys.lazyStep, SqProto.keyed]

/-- The flag of the run of the system of a protocol, read at the Squirrel state of a
configuration (`SqProtoS.absS`), is the flag of the run of the lazily keyed system `P.keyed` from
a valuation drawn at the start, when no state with the empty history is bad. -/
theorem prBad_sys_eq_sample (P : SqProto N F A) (bad : SqState F A → Bool)
    (hbad : ∀ o, bad (o, []) = false) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sys (fun c => bad ((P.toS.absS c).1, (P.toS.absS c).2.1)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (loop (P.keyed.lazy (nameDist N)) bad Z.input Z.input.rounds
          (Z.input.init, (some ν, []), false)) fun c => SPComp.pure c.2.2) Z.heap := by
  rw [prTrue_bind_sample]
  refine (P.toS.prBad_sysS_eq (fun s => bad (s.1, s.2.1)) (fun o => hbad o) Z).trans
    (Finset.sum_congr rfl fun ν _ => ?_)
  congr 1
  have hm := loop_map (P.toS.stepSys ν) (P.keyed.lazy (nameDist N)) (fun t => (some ν, t.1))
    (fun t => bad (some ν, t.1)) bad Z.input (fun t e => ?_) (fun _ => rfl) Z.input.rounds
    (Z.input.init, (P.toS.stepSys ν).init, false)
  · have hb0 : bad (some ν, []) = false := hbad _
    unfold prBad run
    change prTrue (SPComp.bind (loop (P.toS.stepSys ν) (fun t => bad (some ν, t.1)) Z.input
      Z.input.rounds (Z.input.init, (P.toS.stepSys ν).init, bad (some ν, []))) _) _ = _
    rw [hb0, show loop (P.keyed.lazy (nameDist N)) bad Z.input Z.input.rounds
      (Z.input.init, (some ν, []), false) = _ from hm.symm]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  · rcases t with ⟨h, w⟩
    simp [SqProtoS.stepSys, SqProto.toS_stepKS, P.keyed_lazy_step_some, SPComp.map_pure]

/-! ## The rule -/

section Rule

variable (hs : HashScheme) (k : N.Sym) (i₀ : N.Idx k) (e : hs.Key ≃ N.Val k)
  (enc : SqMsg F → hs.Input) (u v : (a : A.Act) → A.Ix a → STm N F Empty)

/-- The value of the term `u` at an executed instance. -/
noncomputable def termAt (ν : NameVal N) (x : Entry A (SqMsg F)) : SqMsg F :=
  (u x.act x.ix).eval ν x.inp Empty.elim

open Classical in
/-- The local formula of `collision`: under the key `κ`, the value of `k[i₀]`, the encodings of
`u` and `v` either have different hashes or are equal. -/
noncomputable def crFml (ν : NameVal N) (x : Entry A (SqMsg F)) : Bool :=
  decide (hs.hash (e.symm (ν k i₀)) (enc (termAt u ν x)) =
      hs.hash (e.symm (ν k i₀)) (enc (termAt v ν x)) →
    enc (termAt u ν x) = enc (termAt v ν x))

/-- The pair output by the reduction from a state: the encodings of `u` and `v` at the newest
entry of the history that falsifies `crFml`, and a pair of equal inputs when there is none. -/
noncomputable def crWitness : SqState F A → hs.Input × hs.Input
  | (some ν, h) => match h.find? (fun x => !crFml hs k i₀ e enc u v ν x) with
    | some x => (enc (termAt u ν x), enc (termAt v ν x))
    | none => (enc .empty, enc .empty)
  | (none, _) => (enc .empty, enc .empty)

/-- **The reduction of `collision`.** Given the key `κ`, it draws the other names, sets `k[i₀]`
to the value of `κ`, runs the environment `Z` from its heap against the protocol keyed by that
valuation (the lazily keyed system `P.keyed` from the valuation), and outputs the pair of
`crWitness` at the final state. -/
noncomputable def crRed (P : SqProto N F A) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : Assumptions.CR_Search_Adversary hs :=
  fun κ _ => (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
    SPComp.bind (loop (P.keyed.lazy (nameDist N)) (locBad (crFml hs k i₀ e enc u v)) Z.input
      Z.input.rounds (Z.input.init, (some (ν.set k i₀ (e κ)), []), false)) fun c =>
        SPComp.pure (crWitness hs k i₀ e enc u v c.2.1)) Z.heap

/-- At a state whose valuation gives `k[i₀]` the value of `κ`, a falsified `crFml` gives a
collision of `hs` under `κ`. -/
theorem crWitness_collides (κ : hs.Key) (ν : NameVal N) (hν : ν k i₀ = e κ)
    (h : SqHist F A) (hb : locBad (crFml hs k i₀ e enc u v) (some ν, h) = true) :
    hs.hash κ (crWitness hs k i₀ e enc u v (some ν, h)).1 =
        hs.hash κ (crWitness hs k i₀ e enc u v (some ν, h)).2 ∧
      (crWitness hs k i₀ e enc u v (some ν, h)).1 ≠
        (crWitness hs k i₀ e enc u v (some ν, h)).2 := by
  have hκ : e.symm (ν k i₀) = κ := by rw [hν]; simp
  simp only [locBad, List.any_eq_true] at hb
  obtain ⟨x, hx, hnx⟩ := hb
  cases hf : h.find? (fun x => !crFml hs k i₀ e enc u v ν x) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd hnx (hf x hx)
  | some y =>
    have hy := List.find?_some hf
    simp only [crWitness, hf]
    simp only [crFml, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_imp,
      hκ] at hy
    exact hy

/-- Along the run from a state with valuation `ν`, the flag is at most the collision test of the
witness at the final state. -/
theorem prTrue_loop_flag_le_witness (P : SqProto N F A) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) (κ : hs.Key) (ν : NameVal N) (hν : ν k i₀ = e κ) :
    ∀ (n : ℕ) (z : ζ) (h : SqHist F A) (b : Bool) (h₀ : Heap),
      (b = true → locBad (crFml hs k i₀ e enc u v) (some ν, h) = true) →
      prTrue (SPComp.bind (loop (P.keyed.lazy (nameDist N)) (locBad (crFml hs k i₀ e enc u v)) Z
          n (z, (some ν, h), b)) fun c => SPComp.pure c.2.2) h₀ ≤
        prTrue (SPComp.bind (loop (P.keyed.lazy (nameDist N)) (locBad (crFml hs k i₀ e enc u v)) Z n
          (z, (some ν, h), b)) fun c => SPComp.pure
            (decide (hs.hash κ (crWitness hs k i₀ e enc u v c.2.1).1 =
                hs.hash κ (crWitness hs k i₀ e enc u v c.2.1).2 ∧
              (crWitness hs k i₀ e enc u v c.2.1).1 ≠
                (crWitness hs k i₀ e enc u v c.2.1).2))) h₀ := by
  intro n
  induction n with
  | zero =>
    intro z h b h₀ hb
    simp only [loop, SPComp.pure_bind]
    cases b
    · simp [prTrue_pure]
    · have := crWitness_collides hs k i₀ e enc u v κ ν hν h (hb rfl)
      simp [prTrue_pure, this]
  | succ n ih =>
    intro z h b h₀ hb
    simp only [loop, SPComp.bind_assoc, P.keyed_lazy_step_some, SPComp.pure_bind]
    refine prTrue_bind_le_of_le _ _ _ _ fun a _ => ?_
    refine prTrue_bind_le_of_le _ _ _ _ fun z' h' => ?_
    refine ih z' _ _ h' fun hb' => ?_
    have := locBad_stepK_or P (crFml hs k i₀ e enc u v) ν ν h a.2
    cases b <;> simp_all

/-- **The `collision` rule.** If the key of the hash `hs` is the name `k[i₀]` (through the
bijection `e`), then at every executed action instance the encodings of `u` and `v` have
different hashes or are equal, except with probability the collision advantage of the reduction
`crRed`. No condition is put on the occurrences of `k[i₀]`: the reduction knows the key. -/
theorem collision_rule (P : SqProto N F A) :
    SqHolds P (crFml hs k i₀ e enc u v) fun _ Z =>
      CR_Search_Advantage hs (crRed hs k i₀ e enc u v P Z) := by
  intro ζ Z
  have hloc : (fun c => locBadH (fun ν _ x => crFml hs k i₀ e enc u v ν x)
      ((P.toS.absS c).1, (P.toS.absS c).2.1)) =
      fun c => locBad (crFml hs k i₀ e enc u v) ((P.toS.absS c).1, (P.toS.absS c).2.1) := by
    funext c
    generalize ((P.toS.absS c).1, (P.toS.absS c).2.1) = s
    rcases s with ⟨_ | ν, h⟩ <;> rfl
  change prBad P.sys (fun c => locBadH (fun ν _ x => crFml hs k i₀ e enc u v ν x)
    ((P.toS.absS c).1, (P.toS.absS c).2.1)) Z ≤ _
  rw [hloc, prBad_sys_eq_sample P _ (fun o => by cases o <;> rfl) Z, sample_bind_set k i₀,
    SPComp.isPure_bind_comm_left (SPComp.sample (NameVal N)) (SPComp.sample (N.Val k)) _
      (SPComp.sample_isPure _), prTrue_bind_sample]
  unfold CR_Search_Advantage CR_Search_Game
  change _ ≤ prTrue (SPComp.bind (SPComp.sample hs.Key) fun κ =>
    SPComp.bind (crRed hs k i₀ e enc u v P Z κ) fun p =>
      SPComp.pure (decide (hs.hash κ p.1 = hs.hash κ p.2 ∧ p.1 ≠ p.2))) Heap.empty
  rw [prTrue_bind_sample, ← Equiv.sum_comp e, Fintype.card_congr e]
  refine Finset.sum_le_sum fun κ _ => mul_le_mul_right ?_ _
  change _ ≤ prTrue (SPComp.bind (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
    SPComp.bind (loop (P.keyed.lazy (nameDist N)) (locBad (crFml hs k i₀ e enc u v)) Z.input
      Z.input.rounds (Z.input.init, (some (ν.set k i₀ (e κ)), []), false)) fun c =>
        SPComp.pure (crWitness hs k i₀ e enc u v c.2.1)) fun p =>
      SPComp.pure (decide (hs.hash κ p.1 = hs.hash κ p.2 ∧ p.1 ≠ p.2))) Z.heap
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  refine prTrue_bind_le_of_le _ _ _ _ fun ν h' => ?_
  exact prTrue_loop_flag_le_witness hs k i₀ e enc u v P Z.input κ _ (by simp [NameVal.set]) _ _ _
    false h' (by simp)

end Rule

/-! ## Examples -/

namespace Examples

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]
  [DecidableEq R]

open Classical in
/-- The keyed function `H` on the messages of `F` as a hash scheme with keys `V`. -/
noncomputable abbrev msgHash (F : FunSig (bhNames k m V)) (H : V → SqMsg F → R) :
    HashScheme where
  Key := V
  Input := SqMsg F
  Output := R
  hash := H

/-- **`collision` on BasicHash.** At every executed instance of BasicHash, the first component
of the input and the nonce `n[i₀, j₀]` have different hashes under `key[i₀]` or are equal,
except with probability the collision advantage of `crRed`. -/
theorem basicHash_collision (F : FunSig (bhNames k m V)) (h : F.Hs) (H : V → SqMsg F → R)
    (i₀ : Fin k) (j₀ : Fin m) :
    SqHolds (basicHash F h)
      (crFml (msgHash F H) (N := bhNames k m V) BHSym.key i₀ (Equiv.refl V) id
        (fun _ _ => .fst .input) fun _ _ => .name BHSym.nonce (i₀, j₀)) fun _ Z =>
      CR_Search_Advantage (msgHash F H)
        (crRed (msgHash F H) BHSym.key i₀ (Equiv.refl V) id (fun _ _ => .fst .input)
          (fun _ _ => .name BHSym.nonce (i₀, j₀)) (basicHash F h) Z) :=
  collision_rule _ _ _ _ _ _ _ _

end Examples

end CatCrypt.Crypto.SquirrelLogic

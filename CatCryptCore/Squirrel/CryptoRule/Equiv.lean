/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.ForMathlib.PMFUniform

/-!
# Game equivalences in CryptoVerif's format

A game equivalence is CryptoVerif's `equiv L <=(p)=> R`: two early-sampled oracle games on one
query interface, whose distance is the advantage of an explicit adversary in place of the
probability `p`. Each side carries a lens from the valuations of the protocol's names onto its
key, which names the protocol names that the game samples, and one term per oracle, the value
that the oracle computes from the key and the arguments under a precondition on the key and the
game state.

## Main results

* `GameIface` — the query interface of the two sides: oracle names, arities, offsets, queries
  and the reading of answers as messages.
* `NameLens` — a lawful lens from name valuations onto a key, with the names it owns;
  `NameLens.sym` (the names of one symbol) and `NameLens.empty` (no name).
* `NameLens.sample_bind_set` — resampling the owned names: drawing a valuation and then a key
  from the image of the uniform distribution, and setting the key into the valuation, is drawing
  a valuation.
* `NameLens.map_get_nameDist` — the key of a uniform valuation is uniform.
* `EquivSide`, `GameEquiv`, `GameEquiv.adv` — one side of an equivalence, the equivalence, and
  its advantage `KeyedGame.advantage` at an adversary.
* `Indist.ofEquiv` — CryptoVerif's `crypto` step: a system that is a context over the left
  game realizes a system that is the context over the right game, with bound at `Z` the
  advantage of the reduction of `Z` against the context.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-- The query interface shared by the two sides of an equivalence: oracle names, arities,
offsets (the indices of the names that a call reads: replication indices and local samplings),
queries and answers, the query of an oracle call, and the message an answer stands for. -/
structure GameIface (N : NameSig) (F : FunSig N) where
  /-- Oracle names. -/
  Orc : Type
  /-- Number of arguments of an oracle. -/
  arity : Orc → ℕ
  /-- Offsets of an oracle. -/
  Ix : Orc → Type
  /-- Queries. -/
  Q : Type
  /-- Answers. -/
  A : Type
  /-- The query of the call of `o` at the offset `ix` with the arguments `args`. -/
  query : (o : Orc) → Ix o → (Fin (arity o) → SqMsg F) → Q
  /-- The message an answer stands for. -/
  read : A → SqMsg F

/-- A lawful lens from name valuations onto a key of type `K`: the names a game samples. `owns`
marks the names the key determines; `set` changes no other name. -/
structure NameLens (N : NameSig) (K : Type) where
  /-- The key of a valuation. -/
  get : NameVal N → K
  /-- The valuation with its key replaced. -/
  set : NameVal N → K → NameVal N
  /-- The names the key determines. -/
  owns : (s : N.Sym) → N.Idx s → Bool
  /-- Reading a key that was set. -/
  get_set : ∀ ν κ, get (set ν κ) = κ
  /-- Setting the key a valuation has. -/
  set_get : ∀ ν, set ν (get ν) = ν
  /-- The second key set wins. -/
  set_set : ∀ ν κ κ', set (set ν κ) κ' = set ν κ'
  /-- Setting the key changes only the owned names. -/
  set_other : ∀ ν κ s i, owns s i = false → set ν κ s i = ν s i

namespace NameLens

variable {N : NameSig} {K : Type}

attribute [simp] get_set set_get set_set

/-- The lens onto the names of the symbol `k`: the key is the family of their values. -/
def sym (k : N.Sym) : NameLens N (N.Idx k → N.Val k) where
  get ν := ν k
  set ν κ := Function.update ν k κ
  owns s _ := decide (s = k)
  get_set := by grind
  set_get := by grind
  set_set := by grind
  set_other := by simp_all

/-- The lens onto no name. -/
def empty : NameLens N Unit where
  get _ := ()
  set ν _ := ν
  owns _ _ := false
  get_set := by grind
  set_get := by grind
  set_set := by grind
  set_other := by grind

/-- The exchange of the keys of two valuations, an involution of pairs of valuations. -/
def swapEquiv (L : NameLens N K) : NameVal N × NameVal N ≃ NameVal N × NameVal N where
  toFun p := (L.set p.1 (L.get p.2), L.set p.2 (L.get p.1))
  invFun p := (L.set p.1 (L.get p.2), L.set p.2 (L.get p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- **Resampling the owned names.** Drawing a valuation `ν`, then a key `κ` from the image of
the uniform distribution of valuations, and continuing with `ν` with its key set to `κ`, is
drawing a valuation. -/
theorem sample_bind_set (L : NameLens N K) {β : Type} (f : NameVal N → SPComp β) :
    SPComp.bind (SPComp.sample (NameVal N)) (fun ν =>
      SPComp.bind (sampleFrom (ofPMF ((nameDist N).map L.get))) fun κ => f (L.set ν κ)) =
    SPComp.bind (SPComp.sample (NameVal N)) f := by
  have h1 : ∀ G : NameVal N × NameVal N → SPComp β,
      SPComp.bind (SPComp.sample (NameVal N × NameVal N)) G =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          SPComp.bind (SPComp.sample (NameVal N)) fun ν' => G (ν, ν') := by
    intro G
    rw [SPComp.sample_prod_eq]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  have h2 := SPComp.sample_bind_equiv L.swapEquiv fun p => f p.1
  rw [h1, h1] at h2
  simp only [swapEquiv, Equiv.coe_fn_mk] at h2
  have h3 : ∀ ν : NameVal N,
      SPComp.bind (sampleFrom (ofPMF ((nameDist N).map L.get))) (fun κ => f (L.set ν κ)) =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν' => f (L.set ν (L.get ν')) := by
    intro ν
    rw [sampleFrom_ofPMF_map, SPComp.bind_assoc, nameDist, ofPMF_uniformFintype,
      sampleFrom_uniform]
    simp only [SPComp.pure_bind]
  simp only [h3]
  rw [h2]
  congr 1
  funext ν
  rw [← sampleFrom_uniform, dead_sampleFrom]
  rw [← ofPMF_uniformFintype]
  exact mass_ofPMF _

/-- The image of the uniform valuation under the key of a lawful lens onto a finite type is
uniform: a valuation is its key and the valuation with a fixed key. -/
theorem map_get_nameDist [Fintype K] [Nonempty K] (L : NameLens N K) :
    (nameDist N).map L.get = PMF.uniformFintype K := by
  classical
  let ν₀ : NameVal N := Classical.arbitrary _
  let e : NameVal N ≃ K × {ν : NameVal N // L.get ν = L.get ν₀} :=
    { toFun := fun ν => (L.get ν, ⟨L.set ν (L.get ν₀), L.get_set _ _⟩)
      invFun := fun p => L.set p.2.1 p.1
      left_inv := fun ν => by simp
      right_inv := fun p => by
        obtain ⟨κ, ν, hν⟩ := p
        simp only [get_set, set_set, Prod.mk.injEq, Subtype.mk.injEq, true_and]
        rw [← hν, set_get] }
  have : Nonempty {ν : NameVal N // L.get ν = L.get ν₀} := ⟨⟨ν₀, rfl⟩⟩
  have hfst : L.get = Prod.fst ∘ e := rfl
  rw [nameDist, hfst, ← PMF.map_comp, PMF.uniformFintype_map_equiv, PMF.map_uniform_fst]

end NameLens

variable {N : NameSig} {F : FunSig N}

/-- One side of an equivalence: an early-sampled oracle game, the names it samples (`lens`,
with the key distributed as the image of the uniform valuation), and the term that its oracle
computes, CryptoVerif's oracle body `O(x⃗)[ix] := return(M)`, at the keys and states satisfying
`pre`, with the next game state `next` at a key. -/
structure EquivSide (I : GameIface N F) where
  /-- The game. -/
  game : KeyedGame I.Q I.A
  /-- The names the game samples. -/
  lens : NameLens N game.Key
  /-- The key is the key of a uniform valuation. -/
  key_eq : game.keyDist = (nameDist N).map lens.get
  /-- The term each oracle computes, over its arguments. -/
  tmpl : (o : I.Orc) → I.Ix o → STm N F (Fin (I.arity o))
  /-- The keys, game states and calls at which the oracle computes its term. -/
  pre : game.Key → game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop
  /-- The game state after a call at a key. -/
  next : game.Key → game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) →
    game.State
  /-- Under `pre` at the key of the valuation, a call answers the value of its term at the
  valuation and moves to `next`. -/
  coh : ∀ ν s o ix args, pre (lens.get ν) s o ix args →
    (game.oracle (lens.get ν) s (I.query o ix args)).map (fun p => (I.read p.1, p.2)) =
      PMF.pure ((tmpl o ix).eval ν .empty args, next (lens.get ν) s o ix args)

/-- A game equivalence `L ≈ R`: CryptoVerif's `equiv L <=(p)=> R` on one query interface, with
`p` the advantage of an explicit adversary (`GameEquiv.adv`). -/
structure GameEquiv (N : NameSig) (F : FunSig N) where
  /-- The query interface. -/
  I : GameIface N F
  /-- The left side. -/
  L : EquivSide I
  /-- The right side. -/
  R : EquivSide I

/-- The advantage of the adversary `B` between the two sides of an equivalence. -/
noncomputable def GameEquiv.adv (E : GameEquiv N F) (B : OracleAdv E.I.Q E.I.A Bool) : ℝ≥0∞ :=
  KeyedGame.advantage E.L.game E.R.game B

/-- **CryptoVerif's `crypto` step.** If the system `S` has the views of the context `P` over the
left game and the context over the right game has the views of `T`, then `S` realizes `T` with
bound at `Z` the advantage of the reduction `P.reduction Z` between the two sides. -/
theorem Indist.ofEquiv {τ X O : Type} (E : GameEquiv N F) (P : OProt τ X O E.I.Q E.I.A)
    {υ υ' : Type} {S : Sys υ X O} {T : Sys υ' X O}
    (hL : Indist S (P.sys E.L.game) fun _ _ => 0)
    (hR : Indist (P.sys E.R.game) T fun _ _ => 0) :
    Indist S T fun _ Z => E.adv (P.reduction Z) := by
  have h := (hL.trans (Realizes.ofOracleGame P E.L.game E.R.game)).trans hR
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  simp only [zero_add, add_zero, GameEquiv.adv, le_refl]

end CatCrypt.Crypto.SquirrelLogic

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Coll
public import CatCryptCore.GameLang.Link

/-!
# Collision elimination over imports: the sum of the imports and the test

`simplifyColl` (core `Pass/Coll.lean`) is the `crypto` step at the collision equivalence over a
context of the game, whose bodies import the test only. Over a package `P` with imports `Imp`, the
context imports both: the sum `Imp.sum (collImp S)` of the imports of `P` and the import of the
test (`ImpSig.sum`), and its denotation runs over the sum `K.sum G` of the keyed game `K` of the
imports and a keyed game `G` of the test (`KeyedGame.sum`).

An adversary of `K.sum G` is an adversary of `G` that draws the key of `K` and answers the queries
of `K` itself (`sumSimLeft`, `sumRed`), with the same acceptance
(`KeyedGame.accept_sum`) and no more queries (`OracleAdv.isQueryBound_simSum`). So a realization of
keyed games of the test transfers to their sums with `K` (`KeyedGame.realizes_sum`), and the
context over `K` with the test game `collReal` realizes it with the failing test game `collIdeal`
with bound the number of tests times the collision probability (`Pkg.realizes_sysOver_sum_coll`):
the middle step of the soundness of `simplifyColl` over imports.

The two outer steps, at distance `0`, relate the package `P` over `K` to its context over
`K.sum (collReal …)` (the draw `r` of `P` moved into the key of the test game,
`Pkg.realizes_collCtxOver_real` in `Pass/CollOverKeyed.lean`) and the context over
`K.sum (collIdeal …)` to the package with the tests replaced by `false` over `K`
(`Pkg.realizes_collCtxOver_ideal` in `Pass/CollOverIdeal.lean`); `simplifyColl_sound_over`
composes the three steps.

## Main results

* `ImpSig.sum`, `collImp`, `Body.unCollOver`, `collCtxOver` — the sum of import signatures, the
  import of the test, and the context of a package over imports.
* `KeyedGame.sum`, `sumSimLeft`, `sumRed`, `KeyedGame.accept_sum`,
  `KeyedGame.advantage_sum`, `OracleAdv.isQueryBound_simSum`, `KeyedGame.realizes_sum` — the sum of
  keyed games and the reduction of its adversaries.
* `Pkg.realizes_sysOver_sum_coll` — the middle step over imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Sums of import signatures -/

/-- **The sum of two import signatures**: the operations of both, and the queries and answers of
their import games side by side. -/
def ImpSig.sum (Imp Imp' : ImpSig S) : ImpSig S where
  Op := Imp.Op ⊕ Imp'.Op
  argTy
    | .inl q => Imp.argTy q
    | .inr q => Imp'.argTy q
  resTy
    | .inl q => Imp.resTy q
    | .inr q => Imp'.resTy q
  Q := Imp.Q ⊕ Imp'.Q
  A := Imp.A ⊕ Imp'.A
  query
    | .inl q, vs => .inl (Imp.query q vs)
    | .inr q, vs => .inr (Imp'.query q vs)
  answer
    | .inl q, .inl a => Imp.answer q a
    | .inr q, .inr a => Imp'.answer q a
    | _, _ => []

variable (S) in
/-- **The import of the test**: one operation, whose query is the compared value and whose answer
is the Boolean of the test. -/
abbrev collImp : ImpSig S where
  Op := Unit
  argTy _ := []
  resTy _ := [S.boolTy]
  Q := Val S
  A := Bool
  query _ vs := vs.headD S.dfltVal
  answer _ b := [S.boolVal b]

/-! ## The context of a package over imports -/

section Ctx

variable {Imp : ImpSig S} {I : CvIface} (c : CollCert S)

mutual

/-- A body over the imports `Imp` with each test `z <- eq(r[], M)` turned into the call
`z <- call test(M)` of the import of the test, and each call of `Imp` kept. -/
def Body.unCollOver : Body S Imp → Body S (Imp.sum (collImp S))
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (Body.unCollOver k)
  | .assign x m k =>
    match collArg? c m with
    | some a => .call [x] (.inr ()) [a] (Body.unCollOver k)
    | none => .assign x m (Body.unCollOver k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.unCollOver k₁) (Body.unCollOver k₂)
  | .setCell cl m k => .setCell cl m (Body.unCollOver k)
  | .ite b k₁ k₂ => .ite b (Body.unCollOver k₁) (Body.unCollOver k₂)
  | .find bs k => .find (Branches.unCollOver bs) (Body.unCollOver k)
  | .event e ms k => .event e ms (Body.unCollOver k)
  | .insert t ms k => .insert t ms (Body.unCollOver k)
  | .get t ps b k₁ k₂ => .get t ps b (Body.unCollOver k₁) (Body.unCollOver k₂)
  | .call xs q ms k => .call xs (.inl q) ms (Body.unCollOver k)
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.unCollOver b₁) (Body.unCollOver b₀)

/-- `Body.unCollOver` on the branches of a `find`. -/
def Branches.unCollOver : Branches S Imp → Branches S (Imp.sum (collImp S))
  | .nil => .nil
  | .cons us defd b k rest => .cons us defd b (Body.unCollOver k) (Branches.unCollOver rest)

end

/-- `Body.unCollOver` on the bodies of an oracle set. -/
def OSet.unCollOver : OSet S Imp I → OSet S (Imp.sum (collImp S)) I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (OSet.unCollOver Q₁) (OSet.unCollOver Q₂)
  | .repl i n Q => .repl i n (OSet.unCollOver Q)
  | .decl o xs b g => .decl o xs (Body.unCollOver c b) g

/-- **The context of a package over imports for collision elimination.** The first draw of the
first activation removed, each test `z <- eq(r[], M)` turned into a call of the test, and each
call of the imports kept. -/
def collCtxOver (P : Pkg S Imp I) : Pkg S (Imp.sum (collImp S)) I where
  init := P.init.tail
  cells := P.cells
  oracles := OSet.unCollOver c P.oracles
  sites := P.sites.map fun e => (e.1, OSet.unCollOver c e.2)

end Ctx

/-! ## Sums of keyed games -/

section Sum

variable {Q A Q' A' : Type}

/-- **The sum of two keyed games**: the keys and the states of both, each query answered by the
game of its side. -/
noncomputable abbrev _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.sum (K : KeyedGame Q A)
    (G : KeyedGame Q' A') : KeyedGame (Q ⊕ Q') (A ⊕ A') where
  Key := K.Key × G.Key
  State := K.State × G.State
  keyDist := K.keyDist.bind fun k => G.keyDist.map fun g => (k, g)
  oracle kg s
    | .inl q => (K.oracle kg.1 s.1 q).map fun r => (.inl r.1, (r.2, s.2))
    | .inr q => (G.oracle kg.2 s.2 q).map fun r => (.inr r.1, (s.1, r.2))
  init := (K.init, G.init)

/-- **The adversary of the right game of a sum** that runs `B` and answers its queries of the
left side by the oracle of `K` at the key `k`, from the state `s` of `K`. -/
noncomputable def sumSimLeft {α : Type} (K : KeyedGame Q A)
    (k : K.Key) : OracleAdv (Q ⊕ Q') (A ⊕ A') α → K.State → OracleAdv Q' A' α
  | .ret a, _ => .ret a
  | .rand p f, s => .rand p fun x => sumSimLeft K k (f x) s
  | .query (.inl q) f, s => .rand (K.oracle k s q) fun r => sumSimLeft K k (f (.inl r.1)) r.2
  | .query (.inr q) f, s => .query q fun a => sumSimLeft K k (f (.inr a)) s

/-- **The reduction of an adversary of a sum** to the right game: draw the key of `K` and run
`sumSimLeft` from the initial state of `K`. -/
noncomputable def sumRed {α : Type} (K : KeyedGame Q A)
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) : OracleAdv Q' A' α :=
  .rand K.keyDist fun k => sumSimLeft K k B K.init

/-- The run of an adversary against a sum is the run of its simulation against the right game. -/
theorem OracleAdv.run_sum_simLeft {α : Type} (K : KeyedGame Q A) (G : KeyedGame Q' A')
    (k : K.Key) (g : G.Key) (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) :
    ∀ (s : K.State) (t : G.State),
      (OracleAdv.run ((K.sum G).oracle (k, g)) B (s, t)).map Prod.fst =
        (OracleAdv.run (G.oracle g) (sumSimLeft K k B s) t).map Prod.fst := by
  induction B with
  | ret a => intro s t; simp [sumSimLeft, OracleAdv.run_ret, PMF.pure_map]
  | rand p f ih =>
    intro s t
    simp only [sumSimLeft, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x s t)
  | query d f ih =>
    intro s t
    cases d with
    | inl q =>
      simp only [sumSimLeft, OracleAdv.run_query, OracleAdv.run_rand, PMF.map_bind,
        KeyedGame.sum, PMF.bind_map]
      exact congrArg _ (funext fun r => ih (.inl r.1) r.2 t)
    | inr q =>
      simp only [sumSimLeft, OracleAdv.run_query, PMF.map_bind, KeyedGame.sum,
        PMF.bind_map]
      exact congrArg _ (funext fun r => ih (.inr r.1) s r.2)

/-- **The acceptance of a sum** is the acceptance of the reduction against the right game. -/
theorem KeyedGame.accept_sum (K : KeyedGame Q A) (G : KeyedGame Q' A')
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') Bool) :
    (K.sum G).accept B = G.accept (sumRed K B) := by
  change ((K.keyDist.bind fun k => G.keyDist.map fun g => (k, g)).bind fun kg =>
      (OracleAdv.run ((K.sum G).oracle kg) B (K.init, G.init)).map Prod.fst) true =
    (G.keyDist.bind fun g => (OracleAdv.run (G.oracle g) (sumRed K B) G.init).map Prod.fst) true
  simp only [sumRed, OracleAdv.run_rand, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
  rw [PMF.bind_comm K.keyDist]
  congr 2
  funext g
  congr 1
  funext k
  exact OracleAdv.run_sum_simLeft K G k g B K.init G.init

/-- **The advantage against two sums** with the same left game is the advantage of the reduction
against the right games. -/
theorem KeyedGame.advantage_sum (K : KeyedGame Q A) (G₀ G₁ : KeyedGame Q' A')
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') Bool) :
    KeyedGame.advantage (K.sum G₀) (K.sum G₁) B =
      KeyedGame.advantage G₀ G₁ (sumRed K B) := by
  simp only [KeyedGame.advantage, KeyedGame.accept_sum]

/-- The simulation of the left game asks no more queries than the adversary. -/
theorem OracleAdv.isQueryBound_simLeft {α : Type} (K : KeyedGame Q A) (k : K.Key)
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) :
    ∀ (n : ℕ) (s : K.State), B.IsQueryBound n → (sumSimLeft K k B s).IsQueryBound n := by
  induction B with
  | ret a => intro n s _; trivial
  | rand p f ih => intro n s h x; exact ih x n s (h x)
  | query d f ih =>
    intro n s h
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases d with
      | inl q => exact fun r => (ih (.inl r.1) n r.2 (h _)).mono (Nat.le_succ n)
      | inr q => exact fun a => ih (.inr a) n s (h _)

/-- **The reduction of an adversary of a sum asks no more queries than the adversary.** -/
theorem OracleAdv.isQueryBound_simSum {α : Type} (K : KeyedGame Q A)
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) (n : ℕ) (h : B.IsQueryBound n) :
    (sumRed K B).IsQueryBound n := fun k =>
  OracleAdv.isQueryBound_simLeft K k B n K.init h

/-- **A realization of keyed games transfers to their sums with a keyed game**, with the bound at
the reduction. -/
theorem KeyedGame.realizes_sum (K : KeyedGame Q A) {G₀ G₁ : KeyedGame Q' A'}
    {ε : OracleAdv Q' A' Bool → ℝ≥0∞} (h : (gameTheory Q' A').Realizes G₀ G₁ ε) :
    (gameTheory (Q ⊕ Q') (A ⊕ A')).Realizes (K.sum G₀) (K.sum G₁)
      fun B => ε (sumRed K B) := fun B => by
  change KeyedGame.advantage (K.sum G₀) (K.sum G₁) B ≤ ε (sumRed K B)
  exact le_of_eq_of_le (KeyedGame.advantage_sum K G₀ G₁ B) (h _)

end Sum

/-! ## The middle step over imports -/

section Middle

variable {Imp : ImpSig S} {I : CvIface}

/-- **The middle step of collision elimination over imports.** If the reduction of every
environment against a package `C` over the imports and the test asks at most `m ζ Z` queries,
then `C` over the sum of `K` and the test game of a draw realizes `C` over the sum of `K` and the
failing test game, with bound `m ζ Z` times the collision probability of the draw. -/
theorem Pkg.realizes_sysOver_sum_coll (ρ : ParamVal) (enc : ExportEnc S I)
    (C : Pkg S (Imp.sum (collImp S)) I) (K : KeyedGame Imp.Q Imp.A) {α : Type} (μ : PMF α)
    (g : α → Val S) (m : (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℕ)
    (hm : ∀ ζ Z, ((C.den ρ enc).prot.reduction Z).IsQueryBound (m ζ Z)) :
    Realizes (C.sysOver ρ enc (K.sum (collReal μ g))) (C.sysOver ρ enc (K.sum (collIdeal (Val S))))
      fun ζ Z => (m ζ Z : ℝ≥0∞) * collProb μ g := by
  have hG : (gameTheory (Val S) Bool).Realizes (collReal μ g) (collIdeal (Val S))
      fun B => ⨅ (q : ℕ) (_ : B.IsQueryBound q), (q : ℝ≥0∞) * collProb μ g := fun B =>
    le_iInf₂ fun q hq => advantage_collReal_le μ g B q hq
  refine (Pkg.realizes_sysOver ρ enc C (KeyedGame.realizes_sum K hG)).mono fun ζ Z => ?_
  exact iInf₂_le (f := fun (q : ℕ) (_ : _) => (q : ℝ≥0∞) * collProb μ g) (m ζ Z)
    (OracleAdv.isQueryBound_simSum K _ (m ζ Z) (hm ζ Z))

end Middle

end CatCrypt.GameLang

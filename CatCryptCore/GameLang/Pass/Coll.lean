/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.CryptoVerif.Collision

/-!
# The pass `simplifyColl` of the game language

CryptoVerif's collision elimination as a pass of the game language: an equality test
`z <- eq(r[], M)` between a value `r` drawn at the first activation and a term `M` independent
of `r` is replaced by `z <- false()`, at the cost of the collision probability of the draw for
each test.

The pass is an instance of the `crypto` step at the collision equivalence `collEquiv`, the
equivalence of the packages of two stateless sides (`CvEquiv.ofSides`). Its left side draws the
key `r` and answers the operation `test(y)` by `eq(r, y)`; its right side has no key and answers
`false()`. The keyed games of the two sides are the test game `collReal` and the failing game
`collIdeal` of `CryptoVerif/Collision.lean` after a translation of the adversary (`collAdv`), so
the bound of the equivalence is the number of tests times `collProb`.

The context of the step (`collCtx`) is the game with the draw of `r` removed and each test
`z <- eq(r[], M)` turned into the call `z <- call test(M)`. The `crypto` step checks the
independence syntactically: the key `r` occurs nowhere in the context (`Pkg.plugPkgOk`), so `r`
is read only by the tests and no compared term `M` reads it, and plugging the left side back into
the context gives the game.

## Main results

* `CollCert` — the draw, its type, and the equality and false symbols with their meaning.
* `collL`, `collR`, `collL_toPkgOk`, `collR_toPkgOk`, `collEquiv` — the sides, the side
  conditions of their packages and the collision equivalence.
* `collAdv`, `advantage_coll_le` — the translation of an adversary of the keyed games of the
  sides to the test game, and the bound of the equivalence.
* `collCtx`, `simplifyColl` — the context of a game and the pass.
* `simplifyColl_sound` — the pass realizes its game with bound the number of tests times the
  collision probability of the draw.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-- **A certificate of collision elimination.** The variable `r` drawn at the first activation
with type `t`, a function symbol `eqF` interpreted as equality of values and a constant
`falseF` interpreted as `false`.

The field `eq_interp` states the law of `eqF` at every pair of values. A signature that coerces an
ill-typed argument to a default value, such as `PrimSig.toCvSigTot`, has no such symbol: there
`eqF` returns `true` at a value of another type and the default of its type. The certificate
therefore has instances only at signatures whose equality symbol tests the types of its arguments,
and none at the four CryptoVerif imports; the dev pass `CollTerm` states the law against a reading
map (`CollSyms.EqFn`) for those. -/
structure CollCert (S : CvSig) where
  /-- The drawn variable. -/
  r : Var
  /-- Its type. -/
  t : S.Ty
  /-- The equality symbol. -/
  eqF : S.Fn
  /-- The constant `false`. -/
  falseF : S.Fn
  /-- The equality symbol decides equality of values. -/
  eq_interp : ∀ a b : Val S, S.interp eqF [a, b] = S.boolVal (decide (a = b))
  /-- The constant `false` is `false`. -/
  false_interp : S.interp falseF [] = S.boolVal false

namespace CollCert

variable (c : CollCert S)

/-- The argument variable of the test operation, distinct from the drawn variable. -/
def y : Var := c.r + 1

/-- The left side of the collision equivalence: the key `r`, and `test(y) := eq(r, y)`. -/
def collL : Side S Unit where
  keys := [(c.r, c.t)]
  args _ := [c.y]
  res _ := [.app c.eqF [.var c.r [], .var c.y []]]

/-- The right side of the collision equivalence: no key, and `test(y) := false()`. -/
def collR : Side S Unit where
  keys := []
  args _ := [c.y]
  res _ := [.app c.falseF []]

end CollCert

/-- The value compared by the test: the first key value. -/
def collKey (k : List (Val S)) : Val S := k.headD S.dfltVal

/-- The translation of an adversary of the keyed games of the sides to the test game: a call
`test(vs)` becomes the query of the first argument value, and the answer `b` becomes `[b]`. -/
def collAdv : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool → OracleAdv (Val S) Bool Bool
  | .ret b => .ret b
  | .rand p k => .rand p fun x => collAdv (k x)
  | .query d k => .query (d.2.headD S.dfltVal) fun b => collAdv (k [S.boolVal b])

/-- The translation keeps a query bound. -/
theorem isQueryBound_collAdv (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    ∀ q, B.IsQueryBound q → (collAdv B).IsQueryBound q := by
  induction B with
  | ret b => intro q _; trivial
  | rand p k ih => intro q hq b; exact ih b q (hq b)
  | query d k ih =>
    intro q hq
    cases q with
    | zero => exact hq.elim
    | succ q => exact fun b => ih _ q (hq _)

namespace CollCert

variable (c : CollCert S)

/-- The left side answers a test by the equality of the first key value and the first argument
value. -/
theorem collL_answer (k vs : List (Val S)) :
    c.collL.answer k () vs = [S.boolVal (decide (collKey k = vs.headD S.dfltVal))] := by
  have hry : c.r ≠ c.y := by simp [y]
  cases k <;> cases vs <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, collL, Exp.evalList, Exp.eval, Mem.env,
      Mem.write, Mem.empty, collKey, c.eq_interp, hry, hry.symm, Function.update]

/-- The right side answers every test by `false`. -/
theorem collR_answer (k vs : List (Val S)) : c.collR.answer k () vs = [S.boolVal false] := by
  simp [Side.answer, collR, Exp.evalList, Exp.eval, c.false_interp]

/-- Against the left side with the key `k`, an adversary runs as its translation against the
test game with the key `k`. -/
theorem run_collL (k : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    OracleAdv.run (c.collL.keyed.oracle k) B () =
      OracleAdv.run ((collReal (keyListDist c.collL.keys) collKey).oracle k) (collAdv B) () := by
  induction B with
  | ret b => rfl
  | rand p k' ih =>
    rw [collAdv, OracleAdv.run_rand]
    erw [OracleAdv.run_rand]
    simp only [ih]
    rfl
  | query d k' ih =>
    have h1 : c.collL.keyed.oracle k () d =
        PMF.pure ([S.boolVal (decide (collKey k = d.2.headD S.dfltVal))], ()) := by
      rw [← c.collL_answer]
    have h2 : (collReal (keyListDist c.collL.keys) collKey).oracle k () (d.2.headD S.dfltVal) =
        PMF.pure (decide (collKey k = d.2.headD S.dfltVal), ()) := rfl
    rw [collAdv, OracleAdv.run_query, h1, PMF.pure_bind]
    erw [OracleAdv.run_query, h2, PMF.pure_bind]
    exact ih _

/-- Against the right side, an adversary runs as its translation against the failing game. -/
theorem run_collR (k : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    OracleAdv.run (c.collR.keyed.oracle k) B () =
      OracleAdv.run ((collIdeal (Val S)).oracle ()) (collAdv B) () := by
  induction B with
  | ret b => rfl
  | rand p k' ih =>
    rw [collAdv, OracleAdv.run_rand]
    erw [OracleAdv.run_rand]
    simp only [ih]
    rfl
  | query d k' ih =>
    have h1 : c.collR.keyed.oracle k () d = PMF.pure ([S.boolVal false], ()) := by
      rw [← c.collR_answer k d.2]
    have h2 : (collIdeal (Val S)).oracle () () (d.2.headD S.dfltVal) =
        PMF.pure (false, ()) := rfl
    rw [collAdv, OracleAdv.run_query, h1, PMF.pure_bind]
    erw [OracleAdv.run_query, h2, PMF.pure_bind]
    exact ih _

/-- The acceptance of the left side is the acceptance of the translation in the test game. -/
theorem accept_collL (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    c.collL.keyed.accept B = (collReal (keyListDist c.collL.keys) collKey).accept (collAdv B) := by
  change ((keyListDist c.collL.keys).bind fun k =>
      (OracleAdv.run (c.collL.keyed.oracle k) B ()).map Prod.fst) true =
    ((keyListDist c.collL.keys).bind fun k => (OracleAdv.run
      ((collReal (keyListDist c.collL.keys) collKey).oracle k) (collAdv B) ()).map Prod.fst) true
  simp only [c.run_collL]
  rfl

/-- The acceptance of the right side is the acceptance of the translation in the failing game. -/
theorem accept_collR (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    c.collR.keyed.accept B = (collIdeal (Val S)).accept (collAdv B) := by
  change ((PMF.pure []).bind fun k =>
      (OracleAdv.run (c.collR.keyed.oracle k) B ()).map Prod.fst) true =
    ((PMF.pure ()).bind fun k => (OracleAdv.run
      ((collIdeal (Val S)).oracle k) (collAdv B) ()).map Prod.fst) true
  rw [PMF.pure_bind, PMF.pure_bind, c.run_collR]
  rfl

/-- The key of the left side, read as a value, is distributed as a draw of type `t`. -/
theorem map_keyListDist : (keyListDist c.collL.keys).map collKey =
    (S.dist c.t).map fun v => (⟨c.t, v⟩ : Val S) := by
  simp only [collL, keyListDist, PMF.map_bind, PMF.pure_map, collKey, List.headD_cons]
  exact PMF.bind_pure_comp _ _

/-- **The bound of the collision equivalence.** Between the keyed games of the two sides, a
`q`-query adversary has advantage at most `q` times the collision probability of the draw. -/
theorem advantage_coll_le (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (q : ℕ)
    (hq : B.IsQueryBound q) :
    KeyedGame.advantage c.collL.keyed c.collR.keyed B ≤
      q * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S) := by
  have h := advantage_collReal_le (keyListDist c.collL.keys) collKey (collAdv B) q
    (isQueryBound_collAdv B q hq)
  rw [collProb, ← map_keyListDist c]
  simpa [KeyedGame.advantage, accept_collL, accept_collR, collProb] using h

/-- The side conditions of the package of the left side. -/
theorem collL_toPkgOk : c.collL.toPkgOk [()] = true := by
  simp [Side.toPkgOk, collL, y, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The side conditions of the package of the right side. -/
theorem collR_toPkgOk : c.collR.toPkgOk [()] = true := by
  simp [Side.toPkgOk, collR, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- **The collision equivalence.** The packages of the sides: the left side draws `r` and answers
`test(y)` by `eq(r, y)`; the right side answers `false()`. Its bound at an adversary is the least
number of its queries times the collision probability of the draw. -/
noncomputable def collEquiv : CvEquiv S :=
  CvEquiv.ofSides (fun _ => [c.t]) (fun _ => [S.boolTy]) c.collL c.collR [()]
    (fun _ => List.mem_singleton_self _) (fun _ => 0) (fun _ _ _ => rfl) []
    c.collL_toPkgOk c.collR_toPkgOk
    (fun B => ⨅ (q : ℕ) (_ : B.IsQueryBound q),
      (q : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S))
    fun B => le_iInf₂ fun q hq => c.advantage_coll_le B q hq

end CollCert

/-! ## The context of a game -/

variable {I : CvIface} (c : CollCert S)

/-- The compared term of a test `eq(r[], M)` of the certificate. -/
def collArg? : Exp S → Option (Exp S)
  | .app f [.var x [], m] => if f = c.eqF ∧ x = c.r then some m else none
  | _ => none

mutual

/-- A body with each test `z <- eq(r[], M)` turned into the call `z <- call test(M)`. -/
def Body.unColl : Body S (ImpSig.empty S) → Body S c.collEquiv.imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (Body.unColl k)
  | .assign x m k =>
    match collArg? c m with
    | some a => .call [x] () [a] (Body.unColl k)
    | none => .assign x m (Body.unColl k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.unColl k₁) (Body.unColl k₂)
  | .setCell cl m k => .setCell cl m (Body.unColl k)
  | .ite b k₁ k₂ => .ite b (Body.unColl k₁) (Body.unColl k₂)
  | .find bs k => .find (Branches.unColl bs) (Body.unColl k)
  | .event e ms k => .event e ms (Body.unColl k)
  | .insert t ms k => .insert t ms (Body.unColl k)
  | .get t ps b k₁ k₂ => .get t ps b (Body.unColl k₁) (Body.unColl k₂)
  | .call _ q _ _ => nomatch q
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.unColl b₁) (Body.unColl b₀)

/-- `Body.unColl` on the branches of a `find`. -/
def Branches.unColl : Branches S (ImpSig.empty S) → Branches S c.collEquiv.imp
  | .nil => .nil
  | .cons us defd b k rest => .cons us defd b (Body.unColl k) (Branches.unColl rest)

end

/-- `Body.unColl` on the bodies of an oracle set. -/
def OSet.unColl : OSet S (ImpSig.empty S) I → OSet S c.collEquiv.imp I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (OSet.unColl Q₁) (OSet.unColl Q₂)
  | .repl i n Q => .repl i n (OSet.unColl Q)
  | .decl o xs b g => .decl o xs (Body.unColl c b) g

/-- **The context of a game for collision elimination.** The first draw of the first activation
removed, and each test `z <- eq(r[], M)` turned into the call `z <- call test(M)`. -/
def collCtx (G : Game S I) : CryptoCtx S c.collEquiv I where
  init := G.init.tail
  cells := G.cells
  oracles := OSet.unColl c G.oracles
  sites := G.sites.map fun e => (e.1, OSet.unColl c e.2)

/-- **CryptoVerif's collision elimination.** When the key `r` occurs in the context only through
the tests, and the context with the left side substituted is `G`, the game with each test
`z <- eq(r[], M)` replaced by `z <- false()` and the draw of `r` removed. -/
def simplifyColl (G : Game S I) : Option (Game S I) :=
  cryptoSides (Imp := slotImp S Unit (fun _ => [c.t]) (fun _ => [S.boolTy])) (fun _ => 0)
    ((c.collL.game [()] fun _ => [c.t]).reuse 0 0 fun _ => 0)
    ((c.collR.game [()] fun _ => [c.t]).reuse 0 0 fun _ => 0) (collCtx c G) G

/-- **Soundness of `simplifyColl`.** If the reduction of every environment against the protocol
of the context asks at most `m ζ Z` tests, the game realizes its collision elimination with bound
`m ζ Z` times the collision probability of the draw. -/
theorem simplifyColl_sound (ρ : ParamVal) (enc : ExportEnc S I) [Finite I.Orc]
    {G G' : Game S I}
    (h : simplifyColl c G = some G')
    (m : (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℕ)
    (hm : ∀ ζ Z, (((collCtx c G).den ρ enc).prot.reduction Z).IsQueryBound (m ζ Z)) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys
      fun ζ Z => (m ζ Z : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S) :=
  have : Fintype I.Orc := Fintype.ofFinite I.Orc
  fun ζ => (crypto_sound ρ enc h ζ).mono fun Z =>
    iInf₂_le (f := fun (q : ℕ) (_ : _) =>
      (q : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S)) (m ζ Z) (hm ζ Z)

end CatCrypt.GameLang

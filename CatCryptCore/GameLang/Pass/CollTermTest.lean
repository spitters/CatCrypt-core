/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm
public import CatCryptCore.GameLang.Pass.CollTermTot
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_17_22

/-!
# Tests of collision elimination with several terms

A game with a replicated oracle that draws a block and tests it twice against its argument:

```
game:    foreach i₀ <= n₀ do O(x₅ : blk) :=
           x₁ <-R blk; z₆ <- eq(x₁[i₀], x₅[i₀]); z₇ <- eq(x₁[i₀], x₅[i₀]); return z₆
result:  foreach i₀ <= n₀ do O(x₅ : blk) :=
           z₆ <- false(); z₇ <- false(); return z₆
```

The `drawVal` term of `x₁` accepts it; the variant that also returns `x₁` is refused, since `x₁`
is read outside a test. A second game draws a block `x₁` at the first activation and tests it in
every instance against `false()`; the `law` term over `x₁`, whose statement is proved here with
probability `0`, replaces the test. On the HPKE Base import, the `drawVal` term of the draw `69`
of type `keys_t` in game 20, the instruction with the collision term
`#Ochall * Qcperuser / |key_t|`, is refused: the draw is read by projections outside a test, and
it is replicated and read at an index found by a `find`.

## Main results

* `tSig`, `tIface`, `tEnc`, `tGame`, `tGame'`, `tGameBad` — the fixture.
* `t_simplifyColls`, `t_count` — the pass accepts the fixture, with count `2 · n₀`.
* `t_refusal_bad`, `t_simplifyColls_bad` — the refusal of a read outside a test.
* `tLaw`, `lGame`, `lGame'`, `t_law_valid`, `t_law_simplifyColls`, `t_law_sound` — a `law` term,
  its statement, the pass and its soundness on its game.
* `t_syms_eqAt`, `t_law_eqValid`, `t_drawVal_eqValid` — the equality symbol of the fixture
  decides equality at every pair of values (test), and the tests of the `law` and `drawVal` terms.
* `t_hpke_refusal`, `t_hpke_simplifyColls` — the refusal on the HPKE Base instruction.
* `hpkeValidSyms`, `hpke_syms_valid`, `hpke_eqOn_app` — valid symbols of the HPKE Base signature
  at its coercing interpretation, and the decided tests between applications of result type
  `bitstring`.
* `hpke_eqFn_bitstring`, `hpke_eqValid_drawVal` — the test of a `bitstring` draw is decided by
  `eq_bitstring` at the reading of the compared value as a bitstring, so the equality hypothesis
  of a `drawVal` term of a `bitstring` draw holds at the HPKE Base signature.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CollTermTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- Type codes of the test: Booleans, replication indices and blocks. -/
inductive TTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Blocks. -/
  | blk
  deriving DecidableEq

/-- Carriers of the test. -/
def tCar : TTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .blk => Bool

instance (t : TTy) : DecidableEq (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

instance (t : TTy) : Inhabited (tCar t) := by
  cases t <;> unfold tCar <;> infer_instance

/-- Function symbols of the test: equality of blocks and the constant `false`. -/
inductive TFn
  /-- Equality of blocks. -/
  | eq
  /-- The constant `false`. -/
  | ff
  deriving DecidableEq

/-- The interpretation of the function symbols. -/
def tInterp : TFn → List ((t : TTy) × tCar t) → (t : TTy) × tCar t
  | .eq, [a, b] => ⟨.bool, decide (a = b)⟩
  | .eq, _ => ⟨.bool, false⟩
  | .ff, _ => ⟨.bool, false⟩

/-- The signature of the test. -/
noncomputable def tSig : CvSig where
  Ty := TTy
  Car := tCar
  dist := fun _ => PMF.pure default
  Fn := TFn
  dom
    | .eq => [.blk, .blk]
    | .ff => []
  cod := fun _ => .bool
  interp := tInterp
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The symbols of the test. -/
def tSyms : CollSyms tSig := ⟨TFn.eq, TFn.ff⟩

/-- The interface of the test: one oracle with two instances, from blocks to Booleans. -/
def tIface : CvIface where
  Orc := Unit
  Idx := fun _ => Fin 2
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg _ := Bool
  Res _ := Bool
  Ev := Unit
  decEv := inferInstance

/-- The oracle names of the test interface are finite. -/
instance : Fintype tIface.Orc := inferInstanceAs (Fintype Unit)

/-- The encodings of the test: an instance by its index. -/
def tEnc : ExportEnc tSig tIface where
  idx _ i := [i.val]
  arg _ b := [⟨TTy.blk, (b : Bool)⟩]
  res _ _ := false
  ev _ _ := ()

/-- The test term `eq(x₁[i₀], x₅[i₀])`. -/
def tTest : Exp tSig := .app TFn.eq [.var 1 [.idx 0], .var 5 [.idx 0]]

/-- The game: a replicated draw of `x₁` with two tests. -/
def tGame : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.sample 1 TTy.blk (.assign 6 tTest (.assign 7 tTest (.ret [.var 6 [.idx 0]] 0)))))
  sites := []

/-- The game with the draw removed and both tests replaced by `false`. -/
def tGame' : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.ff []) (.assign 7 (.app TFn.ff []) (.ret [.var 6 [.idx 0]] 0))))
  sites := []

/-- The game that also returns `x₁`. -/
def tGameBad : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.sample 1 TTy.blk (.assign 6 tTest (.ret [.var 1 [.idx 0]] 0))))
  sites := []

/-- **The pass accepts the replicated draw** and returns the game with both tests replaced. -/
theorem t_simplifyColls :
    simplifyColls tSyms [.drawVal 1 TTy.blk none] tGame = some tGame' := by
  decide +kernel

/-- **The count of the term**: two tests in each of the `n₀ = 2` instances. -/
theorem t_count :
    (CollTerm.drawVal 1 TTy.blk none).count (fun _ => 2) tEnc tSyms tGame = 4 := by
  decide +kernel

/-- **A read outside a test is refused**, with the condition named. -/
theorem t_refusal_bad :
    drawValRefusal tSyms 1 none TTy.blk tGameBad =
      some "x is read outside a test, or defined other than by a draw of its type" := by
  decide +kernel

/-- The pass refuses the game that returns the draw. -/
theorem t_simplifyColls_bad :
    simplifyColls tSyms [.drawVal 1 TTy.blk none] tGameBad = none := by
  decide +kernel

section Law

/-- The law of the test: the block `x₁` drawn at the first activation never equals the Boolean
`false()`, which has another type. -/
def tLaw : CollTerm tSig := .law [(1, TTy.blk)] (.var 1 []) (.app TFn.ff []) 0

/-- The game of the law: `x₁` drawn at the first activation and tested in every instance. -/
def lGame : Game tSig tIface where
  init := [(1, TTy.blk)]
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.eq [.var 1 [], .app TFn.ff []]) (.ret [.var 6 [.idx 0]] 0)))
  sites := []

/-- The game of the law with its test replaced by `false()`. -/
def lGame' : Game tSig tIface where
  init := [(1, TTy.blk)]
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.ff []) (.ret [.var 6 [.idx 0]] 0)))
  sites := []

/-- **The statement of the law holds** with probability `0`: a block and a Boolean are never
equal values. -/
theorem t_law_valid : tLaw.Valid := by
  intro e
  refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
    (Set.disjoint_left.2 fun vs hvs heq => ?_))
  simp only [tSig, drawsDist, PMF.pure_bind, PMF.support_map, PMF.support_pure,
    Set.image_singleton] at hvs
  subst hvs
  have h2 := congrArg Sigma.fst (show (_ : Val tSig) = ⟨TTy.bool, false⟩ from heq)
  cases h2

/-- The symbols of the test mean equality and `false`. -/
theorem t_syms_valid : tSyms.Valid :=
  ⟨fun _ _ _ => rfl, rfl⟩

/-- The equality symbol of the test decides equality at every pair of values; a test, by unfolding
`tInterp`. -/
theorem t_syms_eqAt (a b : Val tSig) : tSyms.EqAt a b :=
  rfl

/-- The equality symbol of the test decides equality of the two sides of the law. -/
theorem t_law_eqValid : tLaw.EqValid tSyms :=
  fun _ => t_syms_eqAt _ _

/-- The equality symbol of the test decides the tests of the `drawVal` term of `x₁`, with the
identity as reading. -/
theorem t_drawVal_eqValid : (CollTerm.drawVal 1 TTy.blk none : CollTerm tSig).EqValid tSyms :=
  ⟨id, fun _ _ => t_syms_eqAt _ _⟩

/-- The arguments of the exported calls of the law game have their sizes. -/
theorem t_law_argsSized : tEnc.ArgsSized lGame := by
  intro o xs b hd a
  simp only [lGame, Pkg.decls, OSet.decls, List.flatMap_nil, List.append_nil,
    List.mem_singleton] at hd
  obtain ⟨rfl, rfl, rfl⟩ := hd
  simp [tEnc]

/-- **The pass accepts the law** and returns the game with the test replaced. -/
theorem t_law_simplifyColls : simplifyColls tSyms [tLaw] lGame = some lGame' := by
  decide +kernel

/-- **Soundness on the law game**: the game and its result have equal views up to the bound of
the law, `1 · 0`. -/
theorem t_law_sound (ρ : ParamVal) :
    Indist (lGame.game ρ tEnc).sys (lGame'.game ρ tEnc).sys
      fun _ _ => collBound ρ tEnc tSyms [tLaw] lGame :=
  simplifyColls_sound ρ tEnc tSyms t_syms_valid [tLaw] (by simpa using t_law_valid)
    (by simpa using t_law_eqValid) t_law_argsSized t_law_simplifyColls

end Law

section HPKE

open CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

/-- Symbols for the HPKE Base signature; the check reads only the equality symbol. -/
def hpkeSyms : CollSyms (hpkeCvSig hpkeCvPrims₀) := ⟨HpkeCvFn.eq_bitstring, HpkeCvFn.cfalse⟩

/-- **The HPKE Base instruction is refused**: in game 20, the draw `69` of `keys_t` is read by
the projections `x1_proj_tuple_key_nonce` and `x2_proj_tuple_key_nonce`, outside a test. The
draw is also replicated (sampled as `69[i₀, i₂]`) and read at an index found by a `find`
(`69[i₀, x55[i₀, i₁]]`), so neither the `drawVal` term nor a `law` term, whose draws are drawn
once at the first activation, applies to it. -/
theorem t_hpke_refusal :
    (hpkeCvG₂₀ hpkeCvPrims₀ 0 0 0).allDecl
      (collTDeclOk hpkeSyms 69 none HpkeCvTy.keys_t) = false := by
  decide +kernel

/-- The step refuses the HPKE Base instruction. -/
theorem t_hpke_simplifyColls :
    simplifyColls hpkeSyms [.drawVal 69 HpkeCvTy.keys_t none] (hpkeCvG₂₀ hpkeCvPrims₀ 0 0 0) =
      none := by
  simp [simplifyColls, simplifyCollTerm, drawValOk, t_hpke_refusal]

/-- Valid symbols for the HPKE Base signature: equality of bitstrings, and the constant
`cfalse` as `false`. -/
def hpkeValidSyms (P : HpkeCvPrims) : CollSyms (hpkeCvSig P) :=
  ⟨HpkeCvFn.eq_bitstring, HpkeCvFn.cfalse⟩

/-- **The symbols of the HPKE Base signature are valid**: at its coercing interpretation,
`eq_bitstring` decides equality of two bitstring values and `cfalse()` is `false`. -/
theorem hpke_syms_valid (P : HpkeCvPrims) : (hpkeValidSyms P).Valid := by
  refine ⟨fun ⟨ta, a⟩ ⟨tb, b⟩ h => ?_, ?_⟩
  · have h' : [HpkeCvTy.bitstring, .bitstring] = [ta, tb] := h
    injection h' with h1 h2
    injection h2 with h3
    subst h1 h3
    refine ((hpkeCvPrim P).toCvSigTot_interp₂ HpkeCvFn.eq_bitstring HpkeCvTy.bitstring
      HpkeCvTy.bitstring (fun (a b : P.bitstring) => decide (a = b)) rfl HEq.rfl _ _).trans ?_
    change (⟨HpkeCvTy.bool, (fun (x y : P.bitstring) => decide (x = y)) a b⟩ : Val (hpkeCvSig P)) =
      ⟨HpkeCvTy.bool, decide _⟩
    refine congrArg (fun z : Bool => (⟨HpkeCvTy.bool, z⟩ : Val (hpkeCvSig P))) ?_
    exact decide_eq_decide.2 ⟨fun e => e ▸ rfl, fun e => eq_of_heq (Sigma.mk.inj e).2⟩
  · rfl

/-- At the HPKE Base signature, `eq_bitstring` decides equality of two applications whose result
type is `bitstring`, in every environment. -/
theorem hpke_eqOn_app (P : HpkeCvPrims) (f g : HpkeCvFn) (as bs : List (Exp (hpkeCvSig P)))
    (hf : hpkeCvCod f = .bitstring) (hg : hpkeCvCod g = .bitstring) :
    (hpkeValidSyms P).EqOn (.app f as) (.app g bs) :=
  (hpke_syms_valid P).eqOn fun _ => by
    change [HpkeCvTy.bitstring, .bitstring] = [hpkeCvCod f, hpkeCvCod g]
    rw [hf, hg]

/-- **The test of a `bitstring` draw at the HPKE Base signature** is decided by `eq_bitstring`
at the reading of the compared value as a bitstring. -/
theorem hpke_eqFn_bitstring (P : HpkeCvPrims) :
    (hpkeValidSyms P).EqFn HpkeCvTy.bitstring none ((hpkeCvPrim P).readAt HpkeCvTy.bitstring) :=
  (hpkeCvPrim P).eqFn_tot_none _ _ (fun a b : P.bitstring => decide (a = b)) rfl HEq.rfl
    (fun _ _ => rfl)

/-- **The equality hypothesis of a `drawVal` term of a `bitstring` draw holds** at the HPKE Base
signature. -/
theorem hpke_eqValid_drawVal (P : HpkeCvPrims) (x : Var) :
    (CollTerm.drawVal x HpkeCvTy.bitstring none : CollTerm (hpkeCvSig P)).EqValid
      (hpkeValidSyms P) :=
  ⟨_, hpke_eqFn_bitstring P⟩

end HPKE

end CatCrypt.GameLang.CollTermTest

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.OwSig
public import CatCryptCore.GameLang.FDHRom
public import CatCryptCore.GameLang.FDHEagerOw
public import CatCryptCore.GameLang.ArrNilMapSig

/-!
# FDH: the `crypto` step `ow(f)` from game 13

CryptoVerif's step from game 13 to game 14 of the trace of `fdh.ocv` applies `ow(f)` to the
preimages `x` (variable `22`) that `OH` draws. In the signature extended for `ow` at one key and
`qH + 1` preimages (`fdhOwSig P 0 qH`), the equivalence is `owEquivTyped` at `fdhOwSyms`
(`fdhOwEquiv`), and its context (`fdhOwCtx`) is game 13 with the operations of `ow` called where
game 13 reads the key and the preimages:

* `Ogen` returns the public key `Opk(0)` and keeps it in `8`;
* `OH` keeps in `22` the image `Oy(0, i)` of the preimage at its own slot, which it returns, and
  returns `f(8, x_1)` on a message already signed;
* `OS` returns the preimage `Ox(0, j)` of a message hashed by the instance `j` of `OH`;
* `OT` asks `Oeq(0, j, s)` of the signature `s` of a message hashed by the instance `j`.

The key index is read modulo one key, so any value of the index type names it. With the left side
plugged (`fdhCvG₁₃L`) `crypto` accepts and gives the game with the right side plugged
(`fdhCvG₁₃R`), whose comparison holds only at an opened preimage (`fdhCvG₁₃L_crypto`). The
context is well formed and its reductions are typed adversaries, so the bound of the step is the
one-wayness bound `owBound` at the reduction of the context (`fdhCvG₁₃L_indist_G₁₃R`): the sum
over the preimages of the one-wayness advantages of `owGuessRed` at the relabelled reduction.

Game 13 realizes its eager form with bound `0` (`GameLang/FDHEagerOw.lean`). The two links of bound
`0` around the step, from the eager form to the left plug (the seed of the key replaced by the
table of key pairs, `22` holding the image of the preimage in place of the preimage, and the cell of
opened preimages, which the left side writes and does not read) and from the right plug to game 14
(the cell read as the `find` of game 14 over the instances of `OS` that opened a preimage), are the
hypotheses of `fdhCvG₁₃_indist_G₁₄_of_links`.

## Main results

* `fdhOwNq`, `fdhOwEquiv` — the replication parameters and the equivalence `ow` at `fdhOwSyms`.
* `fdhOwCtx`, `fdhOwSigMap`, `fdhOwImpMap`, `fdhOwCtx_wf`, `fdhOwCtx_arrNil` — the context of
  the step, its well-formedness and the absence of facts over array reads, evaluated at the
  closed instance.
* `fdhCvG₁₃L`, `fdhCvG₁₃R` — the context with the left and the right side plugged.
* `fdhOwCtx_plugPkgOk_lhs`, …, `fdhOwCtx_siteCurOk`, `fdhCvG₁₃L_crypto` — the side conditions of
  `crypto`, and its acceptance of the context at the left side.
* `fdhOwCtx_argsSized`, `fdhOwCtx_argsTyped` — the encodings give the declarations of the context
  their arguments, of their types.
* `fdhOwRed` — the reduction of the step: an environment run against the context.
* `fdhCvG₁₃L_indist_G₁₃R`, `fdhOw_cryptoBound` — the left plug realizes the right plug with the
  one-wayness bound of the reduction, which is the bound of the `crypto` step.
* `fdhCvG₁₃_indist_G₁₄_of_links` — game 13 realizes game 14 with that bound, from the links of
  bound `0` between the eager form of game 13 and the left plug and between the right plug and
  game 14.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The replication parameters of the operations of `ow` in the step: `2`, `3`, `4` and `5`,
distinct from the parameters `0` and `1` of the replications of the games. -/
def fdhOwNq : OwOp → ParamId
  | .pk => 2
  | .y => 3
  | .x => 4
  | .eq => 5

/-- The replication parameters of the step are distinct. -/
theorem fdhOwNq_injective : Function.Injective fdhOwNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [fdhOwNq]

/-- **`ow(f)` at the signature extended for `ow`**, at one key and `qH + 1` preimages, against
typed adversaries. -/
noncomputable def fdhOwEquiv (qH : ℕ) : CvEquiv (fdhOwSig P 0 qH) :=
  owEquivTyped (fdhOwSyms P 0 qH) fdhOwNq fdhOwNq_injective []

/-- A symbol of the import in the extension for `ow`. -/
abbrev fdhOwB {P : FdhCvPrims} {mK mF : ℕ} (g : FdhCvFn) : (fdhOwPrim P mK mF).Fn := .inl g

/-- **The context of `ow(f)` from game 13.** `Ogen` keeps the public key `Opk(0)` in `8`; `OH`
keeps the image `Oy(0, i)` of the preimage at its slot in `22`; `OS` opens the preimage `Ox(0, j)`
of a message hashed by the instance `j` of `OH`; `OT` compares by `Oeq(0, j, s)`. -/
noncomputable def fdhOwCtx (qH qS : ℕ) :
    CryptoCtx (fdhOwSig P 0 qH) (fdhOwEquiv P qH) (fdhCvIface P qH qS) where
  init := []
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen []
      (.call [8] OwOp.pk [.app (Sum.inr FdhOwFn.idx0) []] (.ret [.var 8 []] 1))
  sites :=
    [(1,
      .par
        (.par
           (.repl 0 0
              (.decl FdhCvOrc.OH
                 [(2, .inl FdhCvTy.bitstring)]
                 (.find
                    (.cons
                       [(13, 0)]
                       [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
                       (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
                       (.ret [.var 22 [.var 13 [.idx 0]]] 2)
                       (.cons
                          [(10, 1)]
                          [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
                          (.app (fdhOwB .eq_bitstring)
                            [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
                          (.ret [.app (fdhOwB .f) [.var 8 [], .var 21 [.var 10 [.idx 0]]]] 2)
                          .nil))
                    (.call [22] OwOp.y [.idx 0, .idx 0] (.ret [.var 22 [.idx 0]] 2)))))
           (.repl 1 1
              (.decl FdhCvOrc.OS
                 [(3, .inl FdhCvTy.bitstring)]
                 (.find
                    (.cons
                       [(16, 0)]
                       [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
                       (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
                       (.call [24] OwOp.x [.idx 1, .var 16 [.idx 1]] (.ret [.var 24 [.idx 1]] 3))
                       (.cons
                          [(15, 1)]
                          [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
                          (.app (fdhOwB .eq_bitstring)
                            [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
                          (.ret [.var 21 [.var 15 [.idx 1]]] 3)
                          .nil))
                    (.sample 21 (.inl FdhCvTy.D) (.ret [.var 21 [.idx 1]] 3))))))
        (.decl FdhCvOrc.OT
           [(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)]
           (.find
              (.cons
                 [(20, 0)]
                 [(22, [.var 20 []]), (2, [.var 20 []])]
                 (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
                 (.call [26] OwOp.eq [.var 20 [], .var 20 [], .var 6 []]
                    (.ite (.var 26 [])
                       (.find
                          (.cons
                             [(7, 1)]
                             [(3, [.var 7 []])]
                             (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]])
                             .yield
                             .nil)
                          (.event FdhCvEv.forge [.app (fdhOwB .tuple_unit) []] .yield))
                       .yield))
                 .nil)
              .yield)))]

/-- The identity on type codes, function symbols, events and tables, as a map from the
extension for `ow` at the closed instance and one key and one preimage. -/
def fdhOwSigMap (mK mF : ℕ) : CvSig.Map (fdhOwSig fdhCvPrims₀ 0 0) (fdhOwSig P mK mF) where
  ty := id
  fn := id
  ev := id
  tbl := id
  ty_inj := Function.injective_id
  fn_inj := Function.injective_id
  dom_fn x := by rcases x with g | g <;> cases g <;> rfl
  cod_fn x := by rcases x with g | g <;> cases g <;> rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl t := t.elim

/-- The identity on the operations of `ow`, as a map of the import signatures of `fdhOwEquiv`
along `fdhOwSigMap`. -/
noncomputable def fdhOwImpMap (qH : ℕ) :
    ImpSig.Map (fdhOwSigMap P 0 qH) (fdhOwEquiv fdhCvPrims₀ 0).imp (fdhOwEquiv P qH).imp where
  op o := o
  argTy_op o := by cases o <;> rfl
  resTy_op o := by cases o <;> rfl

/-- The context of `ow(f)` is well formed: its check is that of the context at the closed
instance (`Pkg.wfB_of_mapSig_eq`), evaluated by the kernel. -/
theorem fdhOwCtx_wf (qH qS : ℕ) : (fdhOwCtx P qH qS).WF :=
  Pkg.wfB_sound _ (Pkg.wfB_of_mapSig_eq (fdhOwSigMap P 0 qH) (fdhOwImpMap P qH)
    (fun o : FdhCvOrc => o) (P₀ := fdhOwCtx fdhCvPrims₀ 0 0) rfl (by decide +kernel))

/-- The context has no facts over array reads: its check is that of the context at the closed
instance (`Pkg.arrNil_of_mapSig_eq`), evaluated by the kernel. -/
theorem fdhOwCtx_arrNil (qH qS : ℕ) : (fdhOwCtx P qH qS).ArrNil :=
  Pkg.arrNil_of_mapSig_eq (fdhOwSigMap P 0 qH) (fdhOwImpMap P qH)
    (fun o : FdhCvOrc => o) (P₀ := fdhOwCtx fdhCvPrims₀ 0 0) rfl (by decide +kernel)

/-- Game 13 in the context of `ow(f)` with the left side plugged: the key and the preimages are
drawn in the first activation, `OH` keeps the image of the preimage at its slot. -/
noncomputable def fdhCvG₁₃L (qH qS : ℕ) : Game (fdhOwSig P 0 qH) (fdhCvIface P qH qS) :=
  (fdhOwCtx P qH qS).plugPkg ((fdhOwEquiv P qH).lhs 0)

/-- Game 13 in the context of `ow(f)` with the right side plugged: the comparison of `OT` holds
only at a preimage that `OS` has opened. -/
noncomputable def fdhCvG₁₃R (qH qS : ℕ) : Game (fdhOwSig P 0 qH) (fdhCvIface P qH qS) :=
  (fdhOwCtx P qH qS).plugPkg ((fdhOwEquiv P qH).rhs 0)

/-- The left side of `ow(f)` can be plugged into its context. -/
theorem fdhOwCtx_plugPkgOk_lhs (qH qS : ℕ) :
    (fdhOwCtx P qH qS).plugPkgOk ((fdhOwEquiv P qH).lhs 0) = true := by rfl

/-- The right side of `ow(f)` can be plugged into its context. -/
theorem fdhOwCtx_plugPkgOk_rhs (qH qS : ℕ) :
    (fdhOwCtx P qH qS).plugPkgOk ((fdhOwEquiv P qH).rhs 0) = true := by rfl

/-- The left side of `ow(f)` is separated from its context. -/
theorem fdhOwCtx_plugSepOk_lhs (qH qS : ℕ) :
    (fdhOwCtx P qH qS).plugSepOk ((fdhOwEquiv P qH).lhs 0) = true := by rfl

/-- The right side of `ow(f)` is separated from its context. -/
theorem fdhOwCtx_plugSepOk_rhs (qH qS : ℕ) :
    (fdhOwCtx P qH qS).plugSepOk ((fdhOwEquiv P qH).rhs 0) = true := by rfl

/-- The left side of `ow(f)` passes the side conditions of a side package. -/
theorem fdhOwEquiv_sideOk_lhs (qH : ℕ) :
    ((fdhOwEquiv P qH).lhs 0).sideOk (fdhOwEquiv P qH).nq = true := by rfl

/-- The right side of `ow(f)` passes the side conditions of a side package. -/
theorem fdhOwEquiv_sideOk_rhs (qH : ℕ) :
    ((fdhOwEquiv P qH).rhs 0).sideOk (fdhOwEquiv P qH).nq = true := by rfl

/-- The context of `ow(f)` passes the site check. -/
theorem fdhOwCtx_siteCurOk (qH qS : ℕ) : (fdhOwCtx P qH qS).siteCurOk = true := by rfl

/-- **`crypto` accepts the context of `ow(f)`** at the left plug and returns the right plug. -/
theorem fdhCvG₁₃L_crypto (qH qS : ℕ) :
    crypto (fdhOwEquiv P qH) (fdhOwCtx P qH qS) (fdhCvG₁₃L P qH qS) =
      some (fdhCvG₁₃R P qH qS) := by
  exact crypto_eq_some (fdhOwCtx_plugPkgOk_lhs ..) (fdhOwCtx_plugPkgOk_rhs ..)
    (fdhOwCtx_plugSepOk_lhs ..) (fdhOwCtx_plugSepOk_rhs ..) (fdhOwEquiv_sideOk_lhs ..)
    (fdhOwEquiv_sideOk_rhs ..) (fdhOwCtx_siteCurOk ..) rfl

/-- The encodings of the interface in the extension for `ow` give each declaration of the context
of `ow(f)` its arguments. -/
theorem fdhOwCtx_argsSized (qH qS : ℕ) : (fdhOwEnc P 0 qH qH qS).ArgsSized (fdhOwCtx P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhOwCtx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhOwEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc]

/-- The encodings of the interface in the extension for `ow` give each declaration of the context
of `ow(f)` arguments of the types of its argument variables. -/
theorem fdhOwCtx_argsTyped (qH qS : ℕ) : (fdhOwEnc P 0 qH qH qS).ArgsTyped (fdhOwCtx P qH qS) := by
  intro o xs b h a p hp
  simp only [Pkg.decls, OSet.decls, fdhOwCtx, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp only [fdhOwEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl <;> rfl

/-- **The reduction of `ow(f)` from game 13**: the environment `Z` run against the protocol of the
denotation of the context `fdhOwCtx`, an adversary of the replications of the sides of `ow`. -/
noncomputable def fdhOwRed (qH qS : ℕ) (ρ : ParamVal) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (CvCall (fdhCvIface P qH qS)) (CvOut (fdhCvIface P qH qS))) ζ) :
    OracleAdv (OwOp × List (Val (fdhOwSig P 0 qH))) (List (Val (fdhOwSig P 0 qH))) Bool :=
  ((fdhOwCtx P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).prot.reduction Z

/-- **The `crypto` step `ow(f)` from game 13**: the left plug realizes the right plug with the
one-wayness bound `owBound` of the reduction of the environment against the context, the sum over
the preimages of the one-wayness advantages of `owGuessRed` at the relabelled reduction. The
reduction is a typed adversary (`Pkg.typed_reduction`), so the bound of `owEquivTyped` is
`owBound`. -/
theorem fdhCvG₁₃L_indist_G₁₃R (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₃L P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ Z =>
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ Z) := by
  have hb : (fdhOwEquiv P qH).bound = typedBound (fdhOwEquiv P qH).argTy (fdhOwEquiv P qH).resTy
      (fun _ B => owBound (fdhOwSyms P 0 qH) B) := rfl
  have hc : ∀ c ∈ (fdhOwCtx P qH qS).cells,
      Exp.HasTy ⟨(fdhOwCtx P qH qS).tyEnv.var, []⟩ c.2.2 c.2.1 := fun c hc => by
    simp [fdhOwCtx] at hc
  exact crypto_sound_typed_of_wellTyped ρ (fdhOwEnc P 0 qH qH qS)
    (PrimSig.toCvSigTot_typed (fdhOwPrim P 0 qH)) hb (fdhCvG₁₃L_crypto P qH qS)
    (fdhOwCtx_wf P qH qS) hc (fdhOwCtx_argsSized P qH qS) (fdhOwCtx_argsTyped P qH qS)
    (fdhOwCtx_arrNil P qH qS)

/-- The bound of the `crypto` step `ow(f)` from game 13 is the one-wayness bound `owBound` of the
reduction of the environment against the context. -/
theorem fdhOw_cryptoBound (qH qS : ℕ) (ρ : ParamVal) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (CvCall (fdhCvIface P qH qS)) (CvOut (fdhCvIface P qH qS))) ζ) :
    cryptoBound ρ (fdhOwEnc P 0 qH qH qS) (fdhOwEquiv P qH) (fdhOwCtx P qH qS) ζ Z =
      owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ Z) := by
  have hb : (fdhOwEquiv P qH).bound = typedBound (fdhOwEquiv P qH).argTy (fdhOwEquiv P qH).resTy
      (fun _ B => owBound (fdhOwSyms P 0 qH) B) := rfl
  have hc : ∀ c ∈ (fdhOwCtx P qH qS).cells,
      Exp.HasTy ⟨(fdhOwCtx P qH qS).tyEnv.var, []⟩ c.2.2 c.2.1 := fun c hc => by
    simp [fdhOwCtx] at hc
  exact cryptoBound_typed ρ (fdhOwEnc P 0 qH qH qS) (PrimSig.toCvSigTot_typed (fdhOwPrim P 0 qH)) hb
    (fdhOwCtx_wf P qH qS) hc (fdhOwCtx_argsSized P qH qS) (fdhOwCtx_argsTyped P qH qS)
    (fdhOwCtx_arrNil P qH qS) Z

/-- **Game 13 realizes game 14 with the one-wayness bound**, from the two links of bound `0`
around the `crypto` step: the eager form of game 13 against the left plug (`hL`) and the right
plug against game 14 (`hR`). Game 13 realizes its eager form with bound `0`
(`fdhCvG₁₃_indist_G₁₃E`), and the left plug the right plug with the bound `owBound` of the
reduction (`fdhCvG₁₃L_indist_G₁₃R`). -/
theorem fdhCvG₁₃_indist_G₁₄_of_links (qH qS : ℕ) (ρ : ParamVal)
    (hL : Indist ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₃L P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0)
    (hR : Indist ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0) :
    Indist ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ Z =>
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ Z) := by
  have h := (((fdhCvG₁₃_indist_G₁₃E P qH qS ρ).1.trans hL).trans
    (fdhCvG₁₃L_indist_G₁₃R P qH qS ρ)).trans hR
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.TabSig
public import CatCryptCore.GameLang.FDHRom
public import CatCryptCore.GameLang.ArrNilMapSig

/-!
# FDH: the `crypto` step `remove_invf(f)` from game 8

CryptoVerif's step from game 8 to game 9 of the trace of `fdh.ocv` applies `remove_invf(f)` to the
preimages that `OH` (variable `14`) and `OS` (variable `12`) draw. Both replicated groups read one
table of the left side: in the signature extended by key pairs and tables of `2 (qH + qS) + 1`
entries (`fdhTabSig P (2 * (qH + qS))`), the instance `i` of `OH` reads the slot `even(i) = 2 i`
and the instance `j` of `OS` the slot `odd(j) = 2 j + 1`. The equivalence is
`removeInvfEquivTyped` at `fdhTdpSyms` (`fdhRemoveEquiv`, keys `40` and `41`, slot arguments `42`
and `43`), and its context (`fdhRemoveCtx`) is game 8 with the operations of `remove_invf` called
where game 8 reads the key and the preimages:

* `Ogen` returns the public key `pk()` and keeps it in `8`;
* `OH` keeps in `14` the value `im(even(i))` of its slot, which it returns;
* `OS` returns `ant(even(j))` of a message hashed by the instance `j` of `OH`, `ant(odd(j))` of a
  message signed by the instance `j` of `OS`, and otherwise keeps `im(odd(j))` in `12` and returns
  `ant(odd(j))`;
* `OT` compares `f(8, s)` with `14[j]`, as game 8.

On the left side `im(s)` is the entry of the table at `s` and `ant(s)` its inverse under the secret
key: the plugged context (`fdhCvG₈L`) is game 8 with the draws of `14` and `12` read off the table
and the key pair drawn in place of the seed. On the right side `ant(s)` is the entry and `im(s)` its
image under the public key: the right plug (`fdhCvG₈R`) is game 9 with `14` and `12` holding the
images of the preimages `22` and `21` of game 9. `crypto` accepts the context
(`fdhCvG₈L_crypto`); it is well formed and its reductions are typed adversaries, so the bound of
the step is `0` (`fdhCvG₈L_indist_G₈R`).

## Main results

* `fdhRemoveEquiv` — `remove_invf` at `fdhTdpSyms`, against typed adversaries.
* `fdhRemoveCtx`, `fdhTabSigMap`, `fdhRemoveImpMap`, `fdhRemoveCtx_wf`, `fdhRemoveCtx_arrNil` —
  the context of the step, its well-formedness and the absence of facts over array reads,
  evaluated at the closed instance.
* `fdhCvG₈L`, `fdhCvG₈R` — the context with the left and the right side plugged.
* `fdhRemoveCtx_plugPkgOk_lhs`, …, `fdhRemoveCtx_siteCurOk`, `fdhCvG₈L_crypto` — the side
  conditions of `crypto`, and its acceptance of the context at the left side.
* `fdhRemoveCtx_argsSized`, `fdhRemoveCtx_argsTyped` — the encodings give the declarations of the
  context their arguments, of their types.
* `fdhCvG₈L_indist_G₈R`, `fdhRemove_cryptoBound` — the left plug realizes the right plug with
  bound `0`, which is the bound of the `crypto` step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- **`remove_invf(f)` at the signature extended by key pairs and tables** of `n + 1` entries,
against typed adversaries: the key pair `40`, the table `41`, the slot arguments `42` of `ant` and
`43` of `im`. -/
noncomputable def fdhRemoveEquiv (n : ℕ) : CvEquiv (fdhTabSig P n) :=
  removeInvfEquivTyped (fdhTdpSyms P n) (vk := 40) (vt := 41) (vi := 42) (vj := 43)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The even slot `2 i` of a term. -/
abbrev fdhEven {n : ℕ} (e : Exp (fdhTabSig P n)) : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.even) [e]

/-- The odd slot `2 i + 1` of a term. -/
abbrev fdhOdd {n : ℕ} (e : Exp (fdhTabSig P n)) : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.odd) [e]

/-- **The context of `remove_invf(f)` from game 8.** `Ogen` keeps the public key in `8`; `OH` keeps
`im(even(i))` in `14`; `OS` answers by `ant` at the slot of the instance that hashed or signed the
message, and otherwise keeps `im(odd(j))` in `12` and answers `ant(odd(j))`; `OT` is that of
game 8. -/
noncomputable def fdhRemoveCtx (qH qS : ℕ) :
    CryptoCtx (fdhTabSig P (2 * (qH + qS))) (fdhRemoveEquiv P (2 * (qH + qS)))
      (fdhCvIface P qH qS) where
  init := []
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen []
      (.call [8] RemoveOp.pk [] (.ret [.var 8 []] 1))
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
                       [(14, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
                       (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
                       (.ret [.var 14 [.var 13 [.idx 0]]] 2)
                       (.cons
                          [(10, 1)]
                          [(12, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
                          (.app (fdhTabB .eq_bitstring)
                            [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
                          (.ret [.var 12 [.var 10 [.idx 0]]] 2)
                          .nil))
                    (.call [14] RemoveOp.im [fdhEven P (.idx 0)] (.ret [.var 14 [.idx 0]] 2)))))
           (.repl 1 1
              (.decl FdhCvOrc.OS
                 [(3, .inl FdhCvTy.bitstring)]
                 (.find
                    (.cons
                       [(16, 0)]
                       [(14, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
                       (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
                       (.call [31] RemoveOp.ant [fdhEven P (.var 16 [.idx 1])]
                          (.ret [.var 31 [.idx 1]] 3))
                       (.cons
                          [(15, 1)]
                          [(12, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
                          (.app (fdhTabB .eq_bitstring)
                            [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
                          (.call [32] RemoveOp.ant [fdhOdd P (.var 15 [.idx 1])]
                             (.ret [.var 32 [.idx 1]] 3))
                          .nil))
                    (.call [12] RemoveOp.im [fdhOdd P (.idx 1)]
                       (.call [33] RemoveOp.ant [fdhOdd P (.idx 1)]
                          (.ret [.var 33 [.idx 1]] 3)))))))
        (.decl FdhCvOrc.OT
           [(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)]
           (.find
              (.cons
                 [(20, 0)]
                 [(14, [.var 20 []]), (2, [.var 20 []])]
                 (.app (fdhTabB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
                 (.assign 18
                    (.app (fdhTabB .f) [.var 8 [], .var 6 []])
                    (.ite
                       (.app (fdhTabB .eq_D) [.var 18 [], .var 14 [.var 20 []]])
                       (.find
                          (.cons
                             [(7, 1)]
                             [(3, [.var 7 []])]
                             (.app (fdhTabB .eq_bitstring) [.var 5 [], .var 3 [.var 7 []]])
                             .yield
                             .nil)
                          (.event FdhCvEv.forge [.app (fdhTabB .tuple_unit) []] .yield))
                       .yield))
                 .nil)
              .yield)))]

/-- The identity on type codes, function symbols, events and tables, as a map from the extension
by key pairs and tables at the closed instance and one slot. -/
def fdhTabSigMap (n : ℕ) : CvSig.Map (fdhTabSig fdhCvPrims₀ 0) (fdhTabSig P n) where
  ty := id
  fn := id
  ev := id
  tbl := id
  ty_inj := Function.injective_id
  fn_inj := Function.injective_id
  dom_fn x := by
    cases x with
    | inl g => exact (List.map_id _).symm
    | inr g => cases g <;> rfl
  cod_fn x := by
    cases x with
    | inl g => rfl
    | inr g => cases g <;> rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl t := t.elim

/-- The identity on the operations of `remove_invf`, as a map of the import signatures of
`fdhRemoveEquiv` along `fdhTabSigMap`. -/
noncomputable def fdhRemoveImpMap (n : ℕ) :
    ImpSig.Map (fdhTabSigMap P n) (fdhRemoveEquiv fdhCvPrims₀ 0).imp (fdhRemoveEquiv P n).imp where
  op o := o
  argTy_op o := by cases o <;> rfl
  resTy_op o := by cases o <;> rfl

/-- The context of `remove_invf(f)` is well formed: its check is that of the context at the closed
instance (`Pkg.wfB_of_mapSig_eq`), evaluated by the kernel. -/
theorem fdhRemoveCtx_wf (qH qS : ℕ) : (fdhRemoveCtx P qH qS).WF :=
  Pkg.wfB_sound _ (Pkg.wfB_of_mapSig_eq (fdhTabSigMap P (2 * (qH + qS)))
    (fdhRemoveImpMap P (2 * (qH + qS))) (fun o : FdhCvOrc => o)
    (P₀ := fdhRemoveCtx fdhCvPrims₀ 0 0) rfl (by decide +kernel))

/-- The context has no facts over array reads: its check is that of the context at the closed
instance (`Pkg.arrNil_of_mapSig_eq`), evaluated by the kernel. -/
theorem fdhRemoveCtx_arrNil (qH qS : ℕ) : (fdhRemoveCtx P qH qS).ArrNil :=
  Pkg.arrNil_of_mapSig_eq (fdhTabSigMap P (2 * (qH + qS))) (fdhRemoveImpMap P (2 * (qH + qS)))
    (fun o : FdhCvOrc => o) (P₀ := fdhRemoveCtx fdhCvPrims₀ 0 0) rfl (by decide +kernel)

/-- Game 8 in the context of `remove_invf(f)` with the left side plugged: the key pair and the
table are drawn in the first activation, `OH` and `OS` read their preimages off the table and `OS`
inverts them under the secret key. -/
noncomputable def fdhCvG₈L (qH qS : ℕ) :
    Game (fdhTabSig P (2 * (qH + qS))) (fdhCvIface P qH qS) :=
  (fdhRemoveCtx P qH qS).plugPkg ((fdhRemoveEquiv P (2 * (qH + qS))).lhs 0)

/-- Game 8 in the context of `remove_invf(f)` with the right side plugged: `OS` answers with the
entries of the table and `OH` with their images under the public key. -/
noncomputable def fdhCvG₈R (qH qS : ℕ) :
    Game (fdhTabSig P (2 * (qH + qS))) (fdhCvIface P qH qS) :=
  (fdhRemoveCtx P qH qS).plugPkg ((fdhRemoveEquiv P (2 * (qH + qS))).rhs 0)

/-- The left side of `remove_invf(f)` can be plugged into its context. -/
theorem fdhRemoveCtx_plugPkgOk_lhs (qH qS : ℕ) :
    (fdhRemoveCtx P qH qS).plugPkgOk ((fdhRemoveEquiv P (2 * (qH + qS))).lhs 0) = true := by rfl

/-- The right side of `remove_invf(f)` can be plugged into its context. -/
theorem fdhRemoveCtx_plugPkgOk_rhs (qH qS : ℕ) :
    (fdhRemoveCtx P qH qS).plugPkgOk ((fdhRemoveEquiv P (2 * (qH + qS))).rhs 0) = true := by rfl

/-- The left side of `remove_invf(f)` is separated from its context. -/
theorem fdhRemoveCtx_plugSepOk_lhs (qH qS : ℕ) :
    (fdhRemoveCtx P qH qS).plugSepOk ((fdhRemoveEquiv P (2 * (qH + qS))).lhs 0) = true := by rfl

/-- The right side of `remove_invf(f)` is separated from its context. -/
theorem fdhRemoveCtx_plugSepOk_rhs (qH qS : ℕ) :
    (fdhRemoveCtx P qH qS).plugSepOk ((fdhRemoveEquiv P (2 * (qH + qS))).rhs 0) = true := by rfl

/-- The left side of `remove_invf(f)` passes the side conditions of a side package. -/
theorem fdhRemoveEquiv_sideOk_lhs (n : ℕ) :
    ((fdhRemoveEquiv P n).lhs 0).sideOk (fdhRemoveEquiv P n).nq = true := by rfl

/-- The right side of `remove_invf(f)` passes the side conditions of a side package. -/
theorem fdhRemoveEquiv_sideOk_rhs (n : ℕ) :
    ((fdhRemoveEquiv P n).rhs 0).sideOk (fdhRemoveEquiv P n).nq = true := by rfl

/-- The context of `remove_invf(f)` passes the site check. -/
theorem fdhRemoveCtx_siteCurOk (qH qS : ℕ) : (fdhRemoveCtx P qH qS).siteCurOk = true := by rfl

/-- **`crypto` accepts the context of `remove_invf(f)`** at the left plug and returns the right
plug. -/
theorem fdhCvG₈L_crypto (qH qS : ℕ) :
    crypto (fdhRemoveEquiv P (2 * (qH + qS))) (fdhRemoveCtx P qH qS) (fdhCvG₈L P qH qS) =
      some (fdhCvG₈R P qH qS) := by
  exact crypto_eq_some (fdhRemoveCtx_plugPkgOk_lhs ..) (fdhRemoveCtx_plugPkgOk_rhs ..)
    (fdhRemoveCtx_plugSepOk_lhs ..) (fdhRemoveCtx_plugSepOk_rhs ..)
    (fdhRemoveEquiv_sideOk_lhs ..) (fdhRemoveEquiv_sideOk_rhs ..) (fdhRemoveCtx_siteCurOk ..) rfl

/-- The encodings of the interface in the extension by key pairs and tables give each declaration
of the context of `remove_invf(f)` its arguments. -/
theorem fdhRemoveCtx_argsSized (qH qS : ℕ) :
    (fdhTabEnc P (2 * (qH + qS)) qH qS).ArgsSized (fdhRemoveCtx P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhRemoveCtx, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc]

/-- The encodings of the interface in the extension by key pairs and tables give each declaration
of the context of `remove_invf(f)` arguments of the types of its argument variables. -/
theorem fdhRemoveCtx_argsTyped (qH qS : ℕ) :
    (fdhTabEnc P (2 * (qH + qS)) qH qS).ArgsTyped (fdhRemoveCtx P qH qS) := by
  intro o xs b h a p hp
  simp only [Pkg.decls, OSet.decls, fdhRemoveCtx, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp only [fdhTabEnc, PrimSig.extEnc, fdhCvEnc, PrimSig.extV, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl <;> rfl

/-- **The `crypto` step `remove_invf(f)` from game 8**: the left plug realizes the right plug with
bound `0`. The reduction of the context is a typed adversary (`Pkg.typed_reduction`), at which the
bound of `removeInvfEquivTyped` is `0`. -/
theorem fdhCvG₈L_indist_G₈R (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₈L P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys
      ((fdhCvG₈R P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys fun _ _ => 0 := by
  have hb : (fdhRemoveEquiv P (2 * (qH + qS))).bound =
      typedBound (fdhRemoveEquiv P (2 * (qH + qS))).argTy (fdhRemoveEquiv P (2 * (qH + qS))).resTy
        (fun _ _ => 0) := rfl
  have hc : ∀ c ∈ (fdhRemoveCtx P qH qS).cells,
      Exp.HasTy ⟨(fdhRemoveCtx P qH qS).tyEnv.var, []⟩ c.2.2 c.2.1 := fun c hc => by
    simp [fdhRemoveCtx] at hc
  exact crypto_sound_typed_of_wellTyped ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)
    (PrimSig.toCvSigTot_typed (fdhTabPrim P (2 * (qH + qS)))) hb (fdhCvG₈L_crypto P qH qS)
    (fdhRemoveCtx_wf P qH qS) hc (fdhRemoveCtx_argsSized P qH qS) (fdhRemoveCtx_argsTyped P qH qS)
    (fdhRemoveCtx_arrNil P qH qS)

/-- The bound of the `crypto` step `remove_invf(f)` from game 8 is `0` at every environment. -/
theorem fdhRemove_cryptoBound (qH qS : ℕ) (ρ : ParamVal) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (CvCall (fdhCvIface P qH qS)) (CvOut (fdhCvIface P qH qS))) ζ) :
    cryptoBound ρ (fdhTabEnc P (2 * (qH + qS)) qH qS) (fdhRemoveEquiv P (2 * (qH + qS)))
      (fdhRemoveCtx P qH qS) ζ Z = 0 := by
  have hb : (fdhRemoveEquiv P (2 * (qH + qS))).bound =
      typedBound (fdhRemoveEquiv P (2 * (qH + qS))).argTy (fdhRemoveEquiv P (2 * (qH + qS))).resTy
        (fun _ _ => 0) := rfl
  have hc : ∀ c ∈ (fdhRemoveCtx P qH qS).cells,
      Exp.HasTy ⟨(fdhRemoveCtx P qH qS).tyEnv.var, []⟩ c.2.2 c.2.1 := fun c hc => by
    simp [fdhRemoveCtx] at hc
  exact cryptoBound_typed ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)
    (PrimSig.toCvSigTot_typed (fdhTabPrim P (2 * (qH + qS)))) hb (fdhRemoveCtx_wf P qH qS) hc
    (fdhRemoveCtx_argsSized P qH qS) (fdhRemoveCtx_argsTyped P qH qS)
    (fdhRemoveCtx_arrNil P qH qS) Z

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

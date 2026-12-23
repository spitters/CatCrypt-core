/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHEnd

/-!
# The random-oracle term of FDH at the call bound of its context

The bound of the `crypto` step `rom(hash)` of the FDH trace at the context `fdhCvRomCtx` is
at most `1/|D|` (`fdhCvRom_cryptoBound_le`): the reduction of every environment against the
context is a typed adversary (`Pkg.typed_reduction`), so the bound of `fdhCvRomEquiv` is
`romBound` at the call bound of the context, and the context asks one comparison and no collision
test. The end theorem `fdhCv_forge_concrete` replaces the random-oracle term of `fdhCv_forge` by
`1/|D|`.

## Main results

* `fdhCvRom_cryptoBound_le`: at every environment the bound of the step `rom(hash)` at the
  context is at most `1/|D|`.
* `fdhCv_forge_concrete`: in the first game of the trace a forgery has probability at most
  `1/|D|` plus the one-wayness advantage of `fdhOwRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib
open scoped ENNReal

variable (P : FdhCvPrims)

/-- The replicated oracle `OH` of the context of `rom(hash)` calls only `O`. -/
theorem fdhCvRomCtx_callsAt_OH (qH qS : ℕ) (ρ : ParamVal) (op : (fdhCvRomEquiv P).imp.Op)
    (hop : op ≠ RomOp.O)
    (o : FdhCvOrc) (r : List ℕ) :
    OSet.callsAt (I := fdhCvIface P qH qS) ρ op
      (OSet.repl 0 0 (OSet.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)]
        (Body.call [21] RomOp.O [Exp.var 2 [Exp.idx 0]] (Body.ret [Exp.var 21 [Exp.idx 0]] 2))) :
        OSet (fdhCvSig P) (fdhCvRomEquiv P).imp (fdhCvIface P qH qS))
      o r = 0 := by
  cases r <;> simp [OSet.callsAt, Body.callsOf, Ne.symm hop]

/-- The replicated oracle `OS` of the context of `rom(hash)` calls only `O`. -/
theorem fdhCvRomCtx_callsAt_OS (qH qS : ℕ) (ρ : ParamVal) (op : (fdhCvRomEquiv P).imp.Op)
    (hop : op ≠ RomOp.O)
    (o : FdhCvOrc) (r : List ℕ) :
    OSet.callsAt (I := fdhCvIface P qH qS) ρ op
      (OSet.repl 1 1 (OSet.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)]
        (Body.call [22] RomOp.O [Exp.var 3 [Exp.idx 1]]
          (Body.ret [Exp.app FdhCvFn.invf [Exp.var 4 [], Exp.var 22 [Exp.idx 1]]] 3))) :
        OSet (fdhCvSig P) (fdhCvRomEquiv P).imp (fdhCvIface P qH qS))
      o r = 0 := by
  cases r <;> simp [OSet.callsAt, Body.callsOf, Ne.symm hop]

/-- The identity on the operations of `rom`, as a map of the import signatures of `fdhCvRomEquiv`
along `fdhCvSigMap`. -/
noncomputable def fdhCvRomImpMap :
    ImpSig.Map (fdhCvSigMap P) (fdhCvRomEquiv fdhCvPrims₀).imp (fdhCvRomEquiv P).imp where
  op o := o
  argTy_op o := by cases o <;> rfl
  resTy_op o := by cases o <;> rfl

/-- The context of `rom(hash)` is well formed: its check is that of the context at the closed
instance, evaluated by the kernel. -/
theorem fdhCvRomCtx_wf (qH qS : ℕ) : (fdhCvRomCtx P qH qS).WF :=
  Pkg.wfB_sound _ (Pkg.wfB_of_mapSig_eq (fdhCvSigMap P) (fdhCvRomImpMap P)
    (fun o : FdhCvOrc => o) (P₀ := fdhCvRomCtx fdhCvPrims₀ 0 0) rfl (by decide +kernel))

/-- The context of `rom(hash)` has no facts over array reads. -/
theorem fdhCvRomCtx_arrNil (qH qS : ℕ) : (fdhCvRomCtx P qH qS).ArrNil :=
  Pkg.arrNil_of_mapSig_eq (fdhCvSigMap P) (fdhCvRomImpMap P)
    (fun o : FdhCvOrc => o) (P₀ := fdhCvRomCtx fdhCvPrims₀ 0 0) rfl (by decide +kernel)

open Classical in
/-- The call bound of the context at an operation other than `O`: the comparison oracle `OT` is
the only oracle that calls it, once. -/
theorem fdhCvRomCtx_callBound_le (qH qS : ℕ) (ρ : ParamVal) (op : (fdhCvRomEquiv P).imp.Op)
    (hop : op ≠ RomOp.O) :
    (fdhCvRomCtx P qH qS).callBound ρ (fdhCvEnc P qH qS) op ≤ if RomOp.Oeq = op then 1 else 0 := by
  have hH := fdhCvRomCtx_callsAt_OH P qH qS ρ op hop
  have hS := fdhCvRomCtx_callsAt_OS P qH qS ρ op hop
  simp only [Pkg.callBound, Pkg.instCalls, fdhCvRomCtx, List.map_cons, List.map_nil, OSet.callsAt,
    List.drop_eq_nil_iff, Body.callsOf, ite_self, List.map_const', List.length_inits,
    List.sum_replicate, nsmul_zero, Branches.callsOf, max_self, add_zero, List.sum_map_add,
    List.sum_cons, List.sum_nil, zero_add, Fintype.sum_sigma]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x1 _ =>
    (?_ : _ ≤ if x = FdhCvOrc.OT then (if RomOp.Oeq = op then 1 else 0) else 0)).trans ?_
  · refine (add_le_add (add_le_add (le_of_eq (List.sum_eq_zero ?_))
      (le_of_eq (List.sum_eq_zero ?_))) le_rfl).trans ?_
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact hH _ _
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact hS _ _
    · cases x <;> simp [fdhCvEnc]
      grind
  · refine le_of_eq_of_le (Finset.sum_eq_single (s := Finset.univ) FdhCvOrc.OT
      (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp only [hx, ite_false])
      (fun h => absurd (Finset.mem_univ _) h)) ?_
    split_ifs <;>
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, mul_zero, le_refl,
        Nat.zero_le, Fintype.card_le_one_iff_subsingleton]
    exact inferInstanceAs (Subsingleton Unit)

/-- The encodings of the interface give each declaration of the context of `rom(hash)` its
arguments. -/
theorem fdhCvRomCtx_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvRomCtx P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvRomCtx, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of the context of `rom(hash)` arguments
of the types of its argument variables. -/
theorem fdhCvRomCtx_argsTyped (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsTyped (fdhCvRomCtx P qH qS) := by
  intro o xs b h a p hp
  simp only [Pkg.decls, OSet.decls, fdhCvRomCtx, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp only [fdhCvEnc, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
      List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl <;> rfl

/-- **The bound of the `crypto` step `rom(hash)`** at the context `fdhCvRomCtx` is `1/|D|`: the
reduction of every environment against the context is a typed adversary
(`Pkg.typed_reduction`), so the bound of `fdhCvRomEquiv` is `romBound` at the call bound of the
context, which asks one comparison and no collision test. -/
theorem fdhCvRom_cryptoBound_le (qH qS : ℕ) (ρ : ParamVal) {ζ : Type}
    (Z : UCConcrete.Env (Strat ζ (CvCall (fdhCvIface P qH qS)) (CvOut (fdhCvIface P qH qS))) ζ) :
    cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) ζ Z ≤
      1 / (Fintype.card P.D : ℝ≥0∞) := by
  have hb : (fdhCvRomEquiv P).bound = typedBound (fdhCvRomEquiv P).argTy (fdhCvRomEquiv P).resTy
      (fun q _ => romBound P.D q) := rfl
  have hc : ∀ c ∈ (fdhCvRomCtx P qH qS).cells,
      Exp.HasTy ⟨(fdhCvRomCtx P qH qS).tyEnv.var, []⟩ c.2.2 c.2.1 := fun c hc => by
    simp [fdhCvRomCtx] at hc
  rw [cryptoBound_typed ρ (fdhCvEnc P qH qS) (PrimSig.toCvSigTot_typed (fdhCvPrim P)) hb
    (fdhCvRomCtx_wf P qH qS) hc (fdhCvRomCtx_argsSized P qH qS) (fdhCvRomCtx_argsTyped P qH qS)
    (fdhCvRomCtx_arrNil P qH qS) Z]
  have hE := fdhCvRomCtx_callBound_le P qH qS ρ RomOp.Oeq (by grind)
  have hC := fdhCvRomCtx_callBound_le P qH qS ρ RomOp.Ocoll (by grind)
  simp only [romBound]
  have hC0 : (fdhCvRomCtx P qH qS).callBound ρ (fdhCvEnc P qH qS) RomOp.Ocoll = 0 := by
    simpa using hC
  rw [hC0]
  simp only [ite_true, add_zero]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast (by simpa using hE : _ ≤ 1)

/-- **The FDH end theorem with the random-oracle term at `1/|D|`.** -/
theorem fdhCv_forge_concrete (qH qS : ℕ) (ρ : ParamVal) :
    CvEventBound ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)) FdhCvEv.forge fun _ Z =>
      1 / (Fintype.card P.D : ℝ≥0∞) +
        owBound (fdhOwSyms P 0 qH) (fdhOwRed P qH qS ρ (watchEnv Z (cvWatch FdhCvEv.forge))) :=
  fun ζ Z => (fdhCv_forge P qH qS ρ ζ Z).trans
    (add_le_add_left (fdhCvRom_cryptoBound_le P qH qS ρ _) _)

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

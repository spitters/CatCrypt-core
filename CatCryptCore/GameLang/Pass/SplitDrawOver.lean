/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.EraseOver
public import CatCryptCore.GameLang.Pass.SplitDraw

/-!
# `splitDraw` over imports

Soundness of `splitDraw` for packages with imports, over every keyed game of the imports. The
simulation of a body and its image, `Body.agreeEraseOver_splitDraw` (`Pass/SplitDraw.lean`), is
stated against every oracle; the comparison goes through the systems erasing the components at
the end of each activation (`Pkg.realizes_sysOverE`, `erase_sound_over`).

## Main results

* `splitDrawWith_sound_over` — soundness over imports of `splitDrawWith`.
* `splitDraw_sound_over` — soundness over imports of `splitDraw`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

section SplitDrawOver

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- **Soundness of `splitDrawWith` over imports.** A well-formed package whose encoding gives
every declaration its arguments, and the package `splitDrawWith tupTy ts f x xs` returns, realize
each other at distance `0` over every keyed game of the imports, when a fresh value of `tupTy` is
distributed as `f` of fresh values of `ts`. -/
theorem splitDrawWith_sound_over {tupTy : S.Ty} {ts : List S.Ty} {f : S.Fn} {x : Var}
    {xs : List Var}
    (hd : (S.dist tupTy).map (fun v => (⟨tupTy, v⟩ : Val S)) =
      (keyListDist (Lib.splitKeys ts)).map (S.interp f))
    {P P' : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized) (henc : enc.ArgsSized P)
    (h : splitDrawWith tupTy ts f x xs P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  obtain ⟨cur, hcur, hn, hl, hocc, hg, rfl, hw, hloc⟩ := splitDrawWith_spec h
  have h2 : Realizes (P.sysOverE ρ enc K [])
      ((P.mapBody (Body.splitDraw tupTy ts f x xs cur)).sysOverE ρ enc K xs) fun _ _ => 0 := by
    refine Pkg.realizes_sysOverE ρ enc K P _ [] xs (Mem.erase xs) P.DenInv P.denInv_initSt
      (P.initMem_erase xs) (fun st _ => by rw [Mem.erase_nil, Mem.erase_idem])
      (fun st _ o ĩ vs => P.guardOk_erase ρ xs (fun av o ĩ ι g hgd c hc y hy => by
        obtain ⟨_, _, hdd⟩ := Pkg.allDecl_guard? ρ _ P hg hgd
        simp only [guardOffX, List.all_eq_true, Bool.not_eq_true'] at hdd
        exact hdd c hc y hy) _ _ o ĩ vs) ?_ ?_ ?_
    · intro st hst
      simpa only [Mem.erase_nil] using hst
    · intro st o i a r hst hr
      have := Pkg.den_body_inv ρ hP hImp henc hst o i a r hr
      simp only [Mem.erase_nil]
      exact this
    · intro k st o i a ι args b hst hi
      obtain ⟨-, hnd, -, -⟩ := Pkg.inst?_entry ρ hP hst hi
      have hc : x ∈ b.samples → cur.map ι.get = ι.vals := fun hx => by
        rw [← hcur _ (Pkg.drawIdx_inst? ρ x hst hi hx)]
        exact IdxEnv.map_get ι hnd
      have hb : ∀ z ∈ xs, b.occurs z = false := by
        obtain ⟨g, hdc⟩ := Pkg.allDecl_inst? ρ _ P hocc hi
        simpa only [List.all_eq_true, Bool.not_eq_true'] using hdc
      have hbody := Body.agreeEraseOver_splitDraw (ρ := ρ) (O := K.oracle k) hd hn hl ι b hb hc
      have hcall : AgreeEraseOver ρ (K.oracle k) xs
          (P.callProg ρ st.started ι args (enc.arg o a) b)
          (P.callProg ρ st.started ι args (enc.arg o a)
            (b.splitDraw tupTy ts f x xs cur)) := by
        have hwr : AgreeEraseOver ρ (K.oracle k) xs
            (.liftBind (CvOp.write ι.vals ((args.map Prod.fst).zip (enc.arg o a)))
              fun _ => b.lower ρ ι)
            (.liftBind (CvOp.write ι.vals ((args.map Prod.fst).zip (enc.arg o a)))
              fun _ => (b.splitDraw tupTy ts f x xs cur).lower ρ ι) :=
          agreeEraseOver_liftBind (.write _ _) (by trivial) fun _ => hbody
        unfold Pkg.callProg
        cases st.started
        · simp only [Bool.false_eq_true, ↓reduceIte]
          unfold Pkg.initProg
          exact agreeEraseOver_initFold hwr _
        · simp only [↓reduceIte]
          exact hwr
      have hF : (fun m : Mem S => (m.erase []).erase xs) = Mem.erase xs :=
        funext fun m => by rw [Mem.erase_nil]
      rw [hF]
      exact hcall _ _ (Mem.agree_erase xs st.mem) rfl
  have h3 := erase_sound_over ρ enc K xs (Pkg.wfB_sound _ hw) hImp
    (ExportEnc.argsSized_mapBody _ henc) hloc
    (by rw [Pkg.allDecl_guardOffX_mapBody]; exact hg)
  have h := ((P.realizes_sysOver_sysOverE_nil ρ enc K).trans h2).trans fun ζ => (h3 ζ).symm
  simpa using h

/-- **Soundness of `splitDraw` over imports.** A well-formed package whose encoding gives every
declaration its arguments, and the package `splitDraw Y x xs` returns, realize each other at
distance `0` over every keyed game of the imports. -/
theorem splitDraw_sound_over (Y : Lib.SplitSyms S) {x : Var} {xs : List Var}
    {P P' : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized) (henc : enc.ArgsSized P)
    (h : splitDraw Y x xs P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 :=
  splitDrawWith_sound_over ρ enc K Y.dist_split hP hImp henc h

end SplitDrawOver

end CatCrypt.GameLang

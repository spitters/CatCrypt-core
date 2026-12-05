/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody

/-!
# A game with its bodies mapped and other draws of the first activation

`Pkg.realizes_mapBody` (core `GameLang/Pass/Exact.lean`) compares a game with the game whose
bodies are mapped by `T`: the two share their draws of the first activation, and the call
programs are simulated through a map of memories. The left side of a `crypto` step plugged into a
context draws its keys in the first activation where the game of the trace draws a seed in the
initial oracle and reads a table under another name, so the plugged game is the game of the trace
with its bodies mapped *and* other draws of the first activation (`Pkg.withInit`). The call
program of the first activation runs those draws on each side, and the simulation of the call
programs relates them.

## Main results

* `Pkg.withInit` — a package with its draws of the first activation replaced.
* `Pkg.inst?_withInit`, `Pkg.guard?_withInit`, `Pkg.initMem_withInit` — instances, guard terms
  and the initial memory do not depend on the draws of the first activation.
* `Pkg.den_body_of_inst?_map`, `Pkg.den_body_mapBody_withInit` — a call of a game and a call of a
  game with its instances mapped (its bodies mapped and other draws), from a memory and its image.
* `Pkg.realizes_mapBody_withInit` — the two games realize one another with bound `0` when the
  call programs are simulated on an invariant kept by the calls.
* `Pkg.withCells`, `Pkg.realizes_mapBody_withInitCells` — the same with other cells.
* `Mem.write_arr_isSome_congr`, `FindBr.holds_congr_defd`, `FindQ.dist_congr_defd` — a `find` draws
  equally at memories that agree on the arrays its conditions read and define the same entries of
  the arrays it only requires.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The package `P` with the draws `init` in its first activation. -/
def Pkg.withInit (P : Pkg S Imp I) (init : List (Var × S.Ty)) : Pkg S Imp I :=
  { P with init := init }

variable (ρ : ParamVal)

/-- The instances of a package do not depend on the draws of its first activation. -/
@[simp] theorem Pkg.inst?_withInit (P : Pkg S Imp I) (init : List (Var × S.Ty)) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) : (P.withInit init).inst? ρ av o ĩ = P.inst? ρ av o ĩ := rfl

/-- The guard terms of a package do not depend on the draws of its first activation. -/
@[simp] theorem Pkg.guard?_withInit (P : Pkg S Imp I) (init : List (Var × S.Ty)) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) : (P.withInit init).guard? ρ av o ĩ = P.guard? ρ av o ĩ := rfl

/-- The initial memory of a package does not depend on the draws of its first activation. -/
@[simp] theorem Pkg.initMem_withInit (P : Pkg S Imp I) (init : List (Var × S.Ty)) :
    (P.withInit init).initMem = P.initMem := rfl

variable (enc : ExportEnc S I)

/-- **A call of a game and of a game with its instances mapped.** When the instances of `G'` are
those of `G` with their bodies mapped by `T`, a call of the denotation of `G`, with the memory of
its final state mapped by `F`, is the call of `G'` from the state with its memory mapped by `F`,
when the call programs are simulated under `F` and the identity from a memory and its image. -/
theorem Pkg.den_body_of_inst?_map (G G' : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (hinst : ∀ av o ĩ, G'.inst? ρ av o ĩ = (G.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, T r.2.2))
    (F : Mem S → Mem S) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (hstep : ∀ ι xs b, G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G'.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).map
        (fun y => ((({ y.1.1 with mem := F y.1.1.mem } : DenSt S), y.2), y.1.2)) =
      (OracleAdv.run (noOracle Unit) ((G'.den ρ enc).body { st with mem := F st.mem } o i a)
          ()).map (fun y => ((({ y.1.1 with mem := y.1.1.mem } : DenSt S), y.2), y.1.2)) := by
  simp only [Pkg.den]
  rw [hinst]
  have hav : ({ st with mem := F st.mem } : DenSt S).avail = st.avail := rfl
  rw [hav]
  cases hi : G.inst? ρ st.avail o (enc.idx o i) with
  | none =>
    change PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
    rw [PMF.pure_map, PMF.pure_map]
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    dsimp only [Option.map_some]
    refine (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _) (run_bind_ret _ _ _ ())).symm
    rw [PMF.map_comp, PMF.map_comp]
    have h := congrArg (PMF.map fun z : Out S × Mem S × List (S.EvName × List (Val S)) =>
      ((st.after ι z.1.2 z.2.1, ()), CvRet.map (enc.res o) z.1.1,
        z.2.2.map fun ev => enc.ev ev.1 ev.2)) (hstep ι xs b hi)
    unfold Sim runL at h
    rw [PMF.map_comp, PMF.map_comp] at h
    exact h

/-- **A call of a game and of its body map with other draws.** A call of the denotation of `G`,
with the memory of its final state mapped by `F`, is the call of `G` with its bodies mapped by `T`
and the draws `init` in its first activation, from the state with its memory mapped by `F`, when
the call programs of the two games are simulated under `F` and the identity from a memory and its
image. -/
theorem Pkg.den_body_mapBody_withInit (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (init : List (Var × S.Ty))
    (F : Mem S → Mem S) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (hstep : ∀ ι xs b, G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (((G.mapBody T).withInit init).callProg ρ st.started ι xs (enc.arg o a) (T b))
        (st.mem, []) (F st.mem, [])) :
    (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).map
        (fun y => ((({ y.1.1 with mem := F y.1.1.mem } : DenSt S), y.2), y.1.2)) =
      (OracleAdv.run (noOracle Unit)
        ((((G.mapBody T).withInit init).den ρ enc).body { st with mem := F st.mem } o i a)
          ()).map (fun y => ((({ y.1.1 with mem := y.1.1.mem } : DenSt S), y.2), y.1.2)) :=
  Pkg.den_body_of_inst?_map ρ enc G _ T (fun av o ĩ => by
    rw [Pkg.inst?_withInit, Pkg.inst?_mapBody]) F st o i a hstep

/-! ## Other cells -/

/-- The package `P` with the cells `cells`. -/
def Pkg.withCells (P : Pkg S Imp I) (cells : List (CellId × S.Ty × Exp S)) : Pkg S Imp I :=
  { P with cells := cells }

/-- The instances of a package do not depend on its cells. -/
@[simp] theorem Pkg.inst?_withCells (P : Pkg S Imp I) (cells : List (CellId × S.Ty × Exp S))
    (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.withCells cells).inst? ρ av o ĩ = P.inst? ρ av o ĩ := rfl

/-- The guard terms of a package do not depend on its cells. -/
@[simp] theorem Pkg.guard?_withCells (P : Pkg S Imp I) (cells : List (CellId × S.Ty × Exp S))
    (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.withCells cells).guard? ρ av o ĩ = P.guard? ρ av o ĩ := rfl

/-- **A game and its body map with other draws and other cells realize one another.** The form of
`Pkg.realizes_mapBody_withInit` for a target game with the cells `cells`: the memory map sends the
initial memory of `G` to the initial memory of the target. -/
theorem Pkg.realizes_mapBody_withInitCells (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (init : List (Var × S.Ty))
    (cells : List (CellId × S.Ty × Exp S))
    (F : Mem S → Mem S) (Inv : DenSt S → ((o : I.Orc) → I.Idx o → Bool) → Prop)
    (h0 : Inv G.initSt fun _ _ => false)
    (hF0 : F G.initMem = (((G.mapBody T).withInit init).withCells cells).initMem)
    (hguard : ∀ st used, Inv st used → ∀ o ĩ vs,
      (((G.mapBody T).withInit init).withCells cells).guardOk ρ (F st.mem) st.avail o ĩ vs =
        G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st used o i a r, Inv st used → used o i = false →
      ((G.den ρ enc).body st o i a).Returns r →
      Inv r.1 (Function.update used o (Function.update (used o) i true)))
    (hstep : ∀ (st : DenSt S) used (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b,
      Inv st used → used o i = false →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        ((((G.mapBody T).withInit init).withCells cells).callProg ρ st.started ι xs
          (enc.arg o a) (T b))
        (st.mem, []) (F st.mem, [])) :
    Realizes (G.game ρ enc).sys
      ((((G.mapBody T).withInit init).withCells cells).game ρ enc).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf (fun c => Inv c.st.1 c.used)
    (fun s => (({ s.1 with mem := F s.1.mem } : DenSt S), s.2)) h0 ?_ ?_ ?_ ?_ ?_
  · change (({ G.initSt with mem := F G.initMem } : DenSt S), ()) =
      ((((G.mapBody T).withInit init).withCells cells).initSt, ())
    rw [hF0]
    rfl
  · intro c o i _
    change (((((G.mapBody T).withInit init).withCells cells).inst? ρ c.st.1.avail o
        (enc.idx o i)).isSome) = (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_withCells, Pkg.inst?_withInit, Pkg.inst?_mapBody, Option.isSome_map]
  · intro c a hc hb r hr
    simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact hkeep _ _ _ _ _ _ hc hb.1.1.2 (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o, i, a⟩ hc hb
    simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
    have hu := hb.1.1.2
    change PMF.map _ (PMF.map _ (OracleAdv.run _ ((G.den ρ enc).body st o i a) ())) =
      PMF.map _ (OracleAdv.run _ (((((G.mapBody T).withInit init).withCells cells).den ρ
        enc).body { st with mem := F st.mem } o i a) ())
    have h := Pkg.den_body_of_inst?_map ρ enc G _ T (fun av o ĩ => by
      rw [Pkg.inst?_withCells, Pkg.inst?_withInit, Pkg.inst?_mapBody]) F st o i a
      fun ι xs b hi => hstep st used o i a ι xs b hc hu hi
    rw [PMF.map_comp]
    exact h
  · intro c o i a hc
    exact hguard _ _ hc o (enc.idx o i) (enc.arg o a)

/-- **A game and its body map with other draws of the first activation realize one another.** On
the states of an invariant of the state of the denotation and of the instances already called,
let the call programs of `G` at unused instances be simulated by those of `G` with its bodies
mapped by `T` and the draws `init` in its first activation, from a memory and its image under
`F`; let an answered call at an unused instance keep the invariant once the instance is marked
used, the guards of the mapped game at the image hold as those of `G`, and `F` keep the initial
memory. Then the two games realize one another with bound `0`. -/
theorem Pkg.realizes_mapBody_withInit (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (init : List (Var × S.Ty))
    (F : Mem S → Mem S) (Inv : DenSt S → ((o : I.Orc) → I.Idx o → Bool) → Prop)
    (h0 : Inv G.initSt fun _ _ => false) (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ st used, Inv st used → ∀ o ĩ vs,
      ((G.mapBody T).withInit init).guardOk ρ (F st.mem) st.avail o ĩ vs =
        G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st used o i a r, Inv st used → used o i = false →
      ((G.den ρ enc).body st o i a).Returns r →
      Inv r.1 (Function.update used o (Function.update (used o) i true)))
    (hstep : ∀ (st : DenSt S) used (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b,
      Inv st used → used o i = false →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (((G.mapBody T).withInit init).callProg ρ st.started ι xs (enc.arg o a) (T b))
        (st.mem, []) (F st.mem, [])) :
    Realizes (G.game ρ enc).sys (((G.mapBody T).withInit init).game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_mapBody_withInitCells ρ enc G T init G.cells F Inv h0 hF0 hguard hkeep hstep

/-! ## `find` at memories that agree up to the values of some arrays -/

/-- Writes keep whether two memories define the same entries of an array. -/
theorem Mem.write_arr_isSome_congr (m m' : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S)) (y : Var)
    (h : ∀ w, (m.arr y w).isSome = (m'.arr y w).isSome) (w : List ℕ) :
    ((m.write ĩ bs).arr y w).isSome = ((m'.write ĩ bs).arr y w).isSome := by
  induction bs generalizing m m' with
  | nil => exact h w
  | cons b bs ih =>
    apply ih
    intro w'
    by_cases hb : y = b.1
    · subst hb
      by_cases hw : w' = ĩ
      · subst hw
        simp
      · simp [Function.update_of_ne hw, h w']
    · simp [Function.update_of_ne hb, h w']

/-- **The condition of a `find` branch at memories that agree up to the values of `Y`.** When the
memories agree on the arrays `X` that the condition and the index terms of the required arrays
read, and every required array is in `X` or in `Y`, on which the memories define the same entries,
the condition holds equally at both. -/
theorem FindBr.holds_congr_defd {m m' : Mem S} {X Y : Var → Prop} (hm : Mem.AgreeOn X m m')
    (hY : ∀ y, Y y → ∀ w, (m.arr y w).isSome = (m'.arr y w).isSome)
    (ι : IdxEnv) (br : FindBr S) (vs : List ℕ)
    (hX : ∀ x, (br.2.1.any (fun d => Exp.occursList x d.2) || br.2.2.occurs x) = true → X x)
    (hd : ∀ d ∈ br.2.1, X d.1 ∨ Y d.1) :
    br.holds m ι vs = br.holds m' ι vs := by
  have hw : ∀ x, X x → (m.write ι.vals (findBind br.1 vs)).arr x =
      (m'.write ι.vals (findBind br.1 vs)).arr x :=
    fun x hx => Mem.write_arr_congr_at _ _ _ _ _ (hm.1 x hx)
  have hcell : ((m.write ι.vals (findBind br.1 vs)).env ι).cell =
      ((m'.write ι.vals (findBind br.1 vs)).env ι).cell := by simp [Mem.env, hm.2.1]
  simp only [FindBr.holds]
  rw [Exp.eval_congr (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hcell br.2.2
      fun x hx => Mem.env_congr ι (hw x (hX x (by simp [hx]))),
    list_all_congr _ _ _ fun d hd' => ?_]
  rw [Exp.evalList_congr (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hcell d.2
      fun x hx => Mem.env_congr ι (hw x (hX x (by
      simp only [Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨d, hd', hx⟩)))]
  rcases hd d hd' with h | h
  · rw [(Mem.env_congr ι (hw d.1 h)).2]
  · simp only [Mem.env]
    exact Mem.write_arr_isSome_congr _ _ _ _ _ (hY d.1 h) _

/-- **A `find` at memories that agree up to the values of `Y`** draws equally at both
(`FindBr.holds_congr_defd`). -/
theorem FindQ.dist_congr_defd {m m' : Mem S} {X Y : Var → Prop} (hm : Mem.AgreeOn X m m')
    (hY : ∀ y, Y y → ∀ w, (m.arr y w).isSome = (m'.arr y w).isSome)
    (ρ : ParamVal) (q : FindQ S) (ι : IdxEnv)
    (hX : ∀ br ∈ q, ∀ x,
      (br.2.1.any (fun d => Exp.occursList x d.2) || br.2.2.occurs x) = true → X x)
    (hd : ∀ br ∈ q, ∀ d ∈ br.2.1, X d.1 ∨ Y d.1) :
    q.dist ρ m ι = q.dist ρ m' ι := by
  unfold FindQ.dist
  congr 2
  funext k
  rcases hq : q[((q.cands ρ)[k]).1]? with _ | br
  · rfl
  · exact FindBr.holds_congr_defd hm hY ι br _ (hX br (List.mem_of_getElem? hq))
      (hd br (List.mem_of_getElem? hq))

end CatCrypt.GameLang

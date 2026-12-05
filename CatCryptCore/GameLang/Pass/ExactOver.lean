/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports
public import CatCryptCore.GameLang.Pass.Exact

/-!
# `moveDown` and `removeAssign` over imports

CryptoVerif's `move` (`moveDown`, a binder moved into both branches of a following test that
does not read it) and `remove_assign` (`removeAssign`, the reads of a variable defined only by
`x <- M` replaced by `M` and its definitions removed) are simulated against every oracle, so they
are sound over every keyed game of the imports.

The simulations are those of the game passes (core `GameLang/Pass/Exact.lean`) with a case for a
call of an imported operation: both runs ask the query of the same values and write the answer to
the result variables. For `removeAssign` the result variables are not `x` and outside the
variables `M` reads (the side condition `Body.raOk` and the definitions of the body), so the
invariant of `x` (`InvX`: every defined cell of `x` holds the value of `M`) is kept by the call,
and the memories stay related by the erasure of `x` (`Body.simOver_rmA`, `Body.lower_xwr_over`).

`removeAssign_sound_over` asks that the answers of the imported operations have as many values
as their result types (`ImpSig.WellSized`): the invariant of the denotation (`Pkg.DenInv`) and
the definedness of the reads of a run (`Pkg.den_readsDefd`), on which the simulation rests, hold
for runs whose calls write every result variable. At the empty import signature it holds
(`ImpSig.wellSized_empty`). It also asks that the sites carry no facts over array reads
(`Pkg.ArrNil`): those hold only along a system that consumes the instances it calls (core
`Pkg.DenArrKept`), which is proved for the system of a game (`GameLang/ConfInv.lean`) and not yet for
the system over imports.

## Main results

* `Body.simOver_mvD`, `moveDown_sound_over` — `moveDown` over imports.
* `Body.simOver_rmA`, `memH_invX_over`, `Prog.invX_of_safe_over`, `Body.lower_xwr_over`,
  `initFold_xwr_over`, `simOver_rmA_call` — the simulation of `removeAssign` against an oracle and
  the invariant of `x` along runs with calls.
* `removeAssign_sound_over` — `removeAssign` over imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## `moveDown` -/

section MoveDownOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))

mutual

/-- **Simulation of `moveDown` in a body**, from equal states. -/
theorem Body.simOver_mvD (xs : List Var) (ι : IdxEnv) :
    ∀ (b : Body S Imp) (s : HSt S),
      SimOver ρ O id id (b.lower ρ ι) ((b.mvD xs).lower ρ ι) s s
  | .ret ms n, s => simOver_read rfl (simOver_pure _ rfl rfl)
  | .yield, s => simOver_pure _ rfl rfl
  | .abort _, s => simOver_event (simOver_pure _ rfl rfl)
  | .sample x t k, s => by
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mvD]
      split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hce : ∀ v : S.Car t,
            Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c] =
              Exp.evalList (s.1.env ι) [c] := fun v =>
          Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc.2])
        intro u
        have h1 : OracleAdv.run O (Prog.run (memH ρ) ((Body.sample x t (.ite c k₁ k₂)).lower ρ ι) s)
            u = (S.dist t).bind fun v => OracleAdv.run O (Prog.run (memH ρ)
              (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
                k₁.lower ρ ι else k₂.lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) u := by
          change (S.dist t).bind (fun v => OracleAdv.run O (Prog.run (memH ρ)
            (if (Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c]).headD S.dfltVal =
              S.boolVal true then k₁.lower ρ ι else k₂.lower ρ ι)
            (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) u) = _
          simp only [hce]
        have h2 : OracleAdv.run O (Prog.run (memH ρ)
            ((Body.ite c (.sample x t (k₁.mvD xs)) (.sample x t (k₂.mvD xs))).lower ρ ι) s) u =
            OracleAdv.run O (Prog.run (memH ρ)
              (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
                (Body.sample x t (k₁.mvD xs)).lower ρ ι
                else (Body.sample x t (k₂.mvD xs)).lower ρ ι) s) u := rfl
        rw [h1, h2]
        split_ifs
        · change ((S.dist t).bind _).map _ = ((S.dist t).bind fun v =>
            OracleAdv.run O (Prog.run (memH ρ) ((k₁.mvD xs).lower ρ ι)
              (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) u).map _
          rw [PMF.map_bind, PMF.map_bind]
          congr 1
          funext v
          exact Body.simOver_mvD xs ι k₁ _ u
        · change ((S.dist t).bind _).map _ = ((S.dist t).bind fun v =>
            OracleAdv.run O (Prog.run (memH ρ) ((k₂.mvD xs).lower ρ ι)
              (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) u).map _
          rw [PMF.map_bind, PMF.map_bind]
          congr 1
          funext v
          exact Body.simOver_mvD xs ι k₂ _ u
      · refine simOver_sample fun v _ => simOver_write (simOver_read rfl ?_)
        split_ifs
        · exact Body.simOver_mvD xs ι k₁ _
        · exact Body.simOver_mvD xs ι k₂ _
    | _ => exact simOver_sample fun v _ => simOver_write (Body.simOver_mvD xs ι _ _)
  | .assign x m k, s => by
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mvD]
      split_ifs with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        refine simOver_readL (simOver_writeL (simOver_read
          (Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc.2])).symm ?_))
        split_ifs
        · exact simOver_readR (simOver_writeR (Body.simOver_mvD xs ι k₁ _))
        · exact simOver_readR (simOver_writeR (Body.simOver_mvD xs ι k₂ _))
      · refine simOver_read rfl (simOver_write (simOver_read rfl ?_))
        split_ifs
        · exact Body.simOver_mvD xs ι k₁ _
        · exact Body.simOver_mvD xs ι k₂ _
    | _ => exact simOver_read rfl (simOver_write (Body.simOver_mvD xs ι _ _))
  | .letPat p m k₁ k₂, s => by
    refine simOver_read rfl (simOver_matchPat rfl ?_)
    split
    · exact simOver_write (Body.simOver_mvD xs ι k₁ _)
    · exact Body.simOver_mvD xs ι k₂ _
  | .setCell _ _ k, s => simOver_read rfl (simOver_setCell (Body.simOver_mvD xs ι k _))
  | .ite c k₁ k₂, s => by
    refine simOver_read rfl ?_
    split
    · exact Body.simOver_mvD xs ι k₁ _
    · exact Body.simOver_mvD xs ι k₂ _
  | .find bs k, s => by
    refine simOver_find (by rw [Branches.query_mvD]) fun r _ => ?_
    cases r with
    | none => exact Body.simOver_mvD xs ι k _
    | some jv =>
      dsimp only
      have hv : (Branches.mvD xs bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_mvD]
      rw [hv]
      exact simOver_write (Branches.simOver_mvD xs ι bs jv.1 _)
  | .event _ _ k, s => simOver_read rfl (simOver_event (Body.simOver_mvD xs ι k _))
  | .insert _ _ k, s => simOver_read rfl (simOver_insert (Body.simOver_mvD xs ι k _))
  | .get t ps c k₁ k₂, s => by
    refine simOver_get rfl fun r _ => ?_
    cases r with
    | none => exact Body.simOver_mvD xs ι k₂ _
    | some bs => exact simOver_write (Body.simOver_mvD xs ι k₁ _)
  | .call _ _ _ k, s =>
    simOver_read rfl (simOver_call fun _ => simOver_write (Body.simOver_mvD xs ι k _))
  | .hybrid i n b₁ b₀, s => by
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.simOver_mvD xs ι b₁ _
    · exact Body.simOver_mvD xs ι b₀ _

/-- **Simulation of `moveDown` in the branches of a `find`**, from equal states. -/
theorem Branches.simOver_mvD (xs : List Var) (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S),
      SimOver ρ O id id (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.mvD xs bs) j) s s
  | .nil, _, _ => simOver_pure _ rfl rfl
  | .cons _ _ _ k _, 0, s => Body.simOver_mvD xs ι k s
  | .cons _ _ _ _ rest, j + 1, s => Branches.simOver_mvD xs ι rest j s

end

/-- **Soundness of `moveDown` over imports.** A package and the package `moveDown xs` returns
realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem moveDown_sound_over (enc : ExportEnc S I) {P P' : Pkg S Imp I} (xs : List Var)
    (h : moveDown xs P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold moveDown at h
  split_ifs at h
  cases h
  exact P.realizes_sysOver_mapBody ρ enc (Body.mvD xs) id (fun _ => True) trivial rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => trivial) K fun k _ _ _ _ ι _ b _ _ =>
      simOver_bind_same ρ (K.oracle k) _ (fun _ s => simOver_write
        (Body.simOver_mvD ρ (K.oracle k) xs ι b _)) _

end MoveDownOver

/-! ## `removeAssign`: the simulation -/

section SimRAOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {x : Var} {M : Exp S}
  {V : List Var}

mutual

/-- **Simulation of `removeAssign` in a body.** From a memory where every defined cell of `x`
holds the value of `M`, a run of a body whose reads are defined and the run of the body with
`M` substituted for `x` from the memory with `x` erased agree on the outcome, the events and the
memory with `x` erased. -/
theorem Body.simOver_rmA (hM : M.closedIn V = true) (hx : x ∉ V) (ι : IdxEnv) :
    ∀ (b : Body S Imp), b.raOk x M = true → (∀ y ∈ b.defs, y ∉ V) →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    InvX x M ML → Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) (ML, e) →
    SimOver ρ O (Mem.erase [x]) id (b.lower ρ ι) ((b.rmA x M).lower ρ ι) (ML, e) (ML.erase [x], e)
  | .ret ms n, hok, _, ML, e, post, hinv, hs =>
    simOver_read (Exp.evalList_raSubst hM hx hinv ι ms hok hs.1) (simOver_pure _ rfl rfl)
  | .yield, _, _, ML, e, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, ML, e, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample y t k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    have hyV : y ∉ V := hV y (by simp [Body.defs])
    refine simOver_sample fun v hv => simOver_write ?_
    rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hok.1)]
    exact Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
      (invX_write_other hM hinv _ _ (by simpa using ⟨hok.1, hyV⟩))
      ((hs.2 (v, (ML, e)) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _))
  | .assign y m k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    by_cases hy : y = x
    · have hy' : x = y := hy.symm
      subst hy'
      have hm : M = m := (by simpa using hok.1 : m = M).symm
      subst hm
      have hT : Body.rmA x M (.assign x M k) = k.rmA x M := by simp [Body.rmA]
      rw [hT]
      refine simOver_readL (simOver_writeL ?_)
      have hv : (Exp.evalList (ML.env ι) [M]).headD S.dfltVal = M.eval (ML.env []) :=
        Exp.eval_closedIn (e := ML.env ι) (e' := ML.env []) (fun _ _ => rfl) M hM
      rw [← Mem.erase_write_of_mem [x] ι.vals
        [(x, (Exp.evalList (ML.env ι) [M]).headD S.dfltVal)] ML (by simp)]
      exact Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        (invX_write_x hM hx hinv _ _ hv) ((hs.2 _ (.ret _)).2 _ (.ret _))
    · have hT : Body.rmA x M (.assign y m k) =
          .assign y (m.subst (raSubst x M) .idx) (k.rmA x M) := by simp [Body.rmA, hy]
      rw [hT]
      have hm : m.noDef x = true := by simpa [hy] using hok.1
      have hyV : y ∉ V := hV y (by simp [Body.defs])
      refine simOver_read (Exp.evalList_raSubst hM hx hinv ι [m] (by simp [Exp.noDefList, hm]) hs.1)
        (simOver_write ?_)
      rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hy)]
      exact Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        (invX_write_other hM hinv _ _ (by simpa using ⟨hy, hyV⟩)) ((hs.2 _ (.ret _)).2 _ (.ret _))
  | .letPat p m k₁ k₂, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    refine simOver_read (Exp.evalList_raSubst hM hx hinv ι [m] (by simp [Exp.noDefList, hm]) hs.1) ?_
    have hs2 := (hs.2 _ (.ret _)).2 _ (.ret _)
    refine simOver_matchPat ?_ ?_
    · refine Pat.matchIn_congr (e := (ML.erase [x]).env ι) (e' := ML.env ι) rfl rfl p _
        fun y hy => Mem.env_congr ι
        (Mem.erase_arr_of_not_mem [x] ML y ?_)
      simp only [List.mem_singleton]
      rintro rfl
      rw [hpo] at hy
      cases hy
    · dsimp only at hs2 ⊢
      split
      · rename_i bs hbs
        rw [hbs] at hs2
        have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
          have hbp : b.1 ∈ p.vars := Pat.matchIn_vars _ p _ bs hbs ▸ List.mem_map_of_mem hb
          refine ⟨fun h => ?_, hV _ (by simp [Body.defs, hbp])⟩
          rw [h] at hbp
          simp [hbp] at hpv
        refine simOver_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using (hb b hb').1]
        exact Body.simOver_rmA hM hx ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          (invX_write_other hM hinv _ _ hb) (hs2.2 _ (.ret _))
      · rename_i hbs
        rw [hbs] at hs2
        exact Body.simOver_rmA hM hx ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          hinv hs2
  | .setCell c m k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact simOver_read (Exp.evalList_raSubst hM hx hinv ι [m] (by simp [Exp.noDefList, hok.1]) hs.1)
      (simOver_setCell (Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e
        post (invX_of_arr_eq hM hinv rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .ite c k₁ k₂, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine simOver_read (Exp.evalList_raSubst hM hx hinv ι [c] (by simp [Exp.noDefList, hok.1.1])
      hs.1) ?_
    have hs1 := hs.2 _ (.ret _)
    dsimp only at hs1 ⊢
    split_ifs at hs1 ⊢
    · exact Body.simOver_rmA hM hx ι k₁ hok.1.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e
        post hinv hs1
    · exact Body.simOver_rmA hM hx ι k₂ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        hinv hs1
  | .find bs k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    have hq := Branches.raOk_query x M bs hok.1
    refine simOver_find ?_ fun r hr => ?_
    · change (Branches.rmA x M bs).query.dist ρ (ML.erase [x]) ι = bs.query.dist ρ ML ι
      rw [Branches.query_rmA]
      exact FindQ.dist_congr (Mem.erase_agree [x] ML) ρ bs.query ι fun br hbr y hy => by
        simpa using (hq br hbr).1 y hy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none =>
        exact Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          hinv hs1
      | some jv =>
        dsimp only at hs1 ⊢
        have hv : (Branches.rmA x M bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_rmA]
        rw [hv]
        have hb : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x ∧ b.1 ∉ V :=
          fun b hb => by
            obtain ⟨u, hu, hbu⟩ := mem_findBind hb
            rw [hbu]
            exact ⟨Branches.raOk_vars x M bs hok.1 _ u hu,
              hV _ (by simp [Body.defs, Branches.mem_vars_defs bs _ u hu])⟩
        refine simOver_write ?_
        rw [← Mem.erase_write [x] ι.vals _ ML fun b hb' => by simpa using (hb b hb').1]
        exact Branches.simOver_rmA hM hx ι bs jv.1 hok.1 (fun z hz => hV z (by simp [Body.defs, hz]))
          _ e post (invX_write_other hM hinv _ _ hb) (hs1.2 _ (.ret _))
  | .event ev ms k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact simOver_read (Exp.evalList_raSubst hM hx hinv ι ms hok.1 hs.1)
      (simOver_event (Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ _
        post hinv ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .insert t ms k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact simOver_read (Exp.evalList_raSubst hM hx hinv ι ms hok.1 hs.1)
      (simOver_insert (Body.simOver_rmA hM hx ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ _
        post (invX_of_arr_eq hM hinv rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .get t ps c k₁ k₂, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hok
    refine simOver_get ?_ fun r hr => ?_
    · refine getDist_congr (Mem.erase_agree [x] ML) ι t ps c fun y hy => ?_
      simp only [List.mem_singleton]
      rintro rfl
      simp [hpo, hco] at hy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none =>
        exact Body.simOver_rmA hM hx ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          hinv hs1
      | some bs =>
        dsimp only at hs1 ⊢
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
        have hvs := Pat.matchList_vars _ ps ent bs hm
        have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
          have hbp : b.1 ∈ Pat.varsList ps := hvs ▸ List.mem_map_of_mem hb
          refine ⟨fun h => ?_, hV _ (by simp [Body.defs, hbp])⟩
          rw [h] at hbp
          simp [hbp] at hpv
        refine simOver_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using (hb b hb').1]
        exact Body.simOver_rmA hM hx ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
          (invX_write_other hM hinv _ _ hb) (hs1.2 _ (.ret _))
  | .call ys q ms k, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hys, hms⟩, hk⟩ := hok
    refine simOver_read (Exp.evalList_raSubst hM hx hinv ι ms hms hs.1) (simOver_call fun a => ?_)
    have hs2 := (hs.2 _ (.ret _)).2 _ (.query _ _ a _ (.ret _))
    have hb : ∀ b ∈ ys.zip (Imp.answer q a), b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
      have hm := (List.of_mem_zip hb).1
      refine ⟨fun h => ?_, hV _ (by simp [Body.defs, hm])⟩
      rw [h] at hm
      simp [hm] at hys
    refine simOver_write ?_
    rw [← Mem.erase_write [x] ι.vals _ ML fun b hb' => by simpa using (hb b hb').1]
    exact Body.simOver_rmA hM hx ι k hk (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
      (invX_write_other hM hinv _ _ hb) (hs2.2 _ (.ret _))
  | .hybrid i n b₁ b₀, hok, hV, ML, e, post, hinv, hs => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    have hs' : Prog.Safe (memH ρ) CvOp.ReadsDefd post
        (if ι.get i < ρ n then b₁.lower ρ ι else b₀.lower ρ ι) (ML, e) := hs
    split_ifs at hs' ⊢
    · exact Body.simOver_rmA hM hx ι b₁ hok.1 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        hinv hs'
    · exact Body.simOver_rmA hM hx ι b₀ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _ e post
        hinv hs'

/-- **Simulation of `removeAssign` in the branches of a `find`.** -/
theorem Branches.simOver_rmA (hM : M.closedIn V = true) (hx : x ∉ V) (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ), Branches.raOk x M bs = true →
    (∀ y ∈ bs.defs, y ∉ V) →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    InvX x M ML → Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) (ML, e) →
    SimOver ρ O (Mem.erase [x]) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.rmA x M bs) j) (ML, e) (ML.erase [x], e)
  | .nil, _, _, _, ML, e, _, _, _ => simOver_pure _ rfl rfl
  | .cons _ _ _ k _, 0, hok, hV, ML, e, post, hinv, hs => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Body.simOver_rmA hM hx ι k hok.1.2 (fun z hz => hV z (by simp [Branches.defs, hz])) ML e
      post hinv hs
  | .cons _ _ _ _ rest, j + 1, hok, hV, ML, e, post, hinv, hs => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Branches.simOver_rmA hM hx ι rest j hok.2 (fun z hz => hV z (by simp [Branches.defs, hz]))
      ML e post hinv hs

end

end SimRAOver

/-! ## `removeAssign`: the invariant of `x` over runs with calls -/

section XWrOver

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var}

/-- An effect whose writes keep the invariant of `x` keeps it. -/
theorem memH_invX_over (hM : M.closedIn V = true) (hx : x ∉ V) {op : CvOp S Imp}
    {s : HSt S} {r : op.Res × HSt S} (h : InvX x M s.1) (hw : CvOp.XWr x M V op s)
    (hr : (memH ρ op s).Returns r) : InvX x M r.2.1 := by
  cases op with
  | write ĩ bs =>
    rw [memH_write_eq ρ hr]
    rcases hw with hw | ⟨hw, hu⟩
    · exact invX_write hM hx ĩ bs _ h hw
    · intro w v hv
      have hxb : x ∉ bs.map Prod.fst := fun hm => by
        obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
        exact hw b hb he
      rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl hxb), hu w] at hv
      cases hv
  | _ => exact invX_of_arr_eq hM h (memH_arr_eq_of_unit ρ (fun _ _ h' => by cases h') hr)

/-- A run whose effects keep the invariant of `x` keeps it. -/
theorem Prog.invX_of_safe_over (hM : M.closedIn V = true) (hx : x ∉ V) {α : Type}
    {post : α → HSt S → Prop} (prog : Prog S Imp α) (s : HSt S)
    (hs : Prog.Safe (memH ρ) (CvOp.XWr x M V) post prog s) (h : InvX x M s.1) {a : α}
    {s' : HSt S} (hr : (Prog.run (memH ρ) prog s).Returns (a, s')) : InvX x M s'.1 := by
  induction prog generalizing s with
  | pure y =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
    exact h
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    exact ih r.1 r.2 (hs.2 r hr1) (memH_invX_over ρ hM hx h hs.1 hr1) hr2

mutual

/-- The effects of a run of a body satisfying the side condition of `removeAssign` keep the
invariant of `x`. -/
theorem Body.lower_xwr_over (hM : M.closedIn V = true) (ι : IdxEnv) :
    ∀ (b : Body S Imp), b.raOk x M = true → (∀ y ∈ b.defs, y ∉ V) →
    ∀ s : HSt S, Prog.Safe (memH ρ) (CvOp.XWr x M V) (fun _ _ => True) (b.lower ρ ι) s
  | .ret _ _, _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .yield, _, _, _ => trivial
  | .abort _, _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .sample y t k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    refine ⟨trivial, fun _ _ => ⟨Or.inl fun b hb => ?_, fun _ _ =>
      Body.lower_xwr_over hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨hV y (by simp [Body.defs]), fun h => absurd h hok.1⟩
  | .assign y m k, hok, hV, s => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨Or.inl fun b hb => ?_, fun _ _ =>
      Body.lower_xwr_over hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨hV y (by simp [Body.defs]), fun hy => ?_⟩
    have hm : m = M := by grind
    subst hm
    exact Exp.eval_closedIn (e := s.1.env ι) (e' := s.1.env []) (fun _ _ => rfl) m hM
  | .letPat p m k₁ k₂, hok, hV, s => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨_, hpv⟩, _⟩, hk₁⟩, hk₂⟩ := hok
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r hr => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_xwr_over hM ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _
    · have hr := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
      refine ⟨Or.inl fun b hb => ?_, fun _ _ =>
        Body.lower_xwr_over hM ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
      have hbp : b.1 ∈ p.vars := Pat.matchIn_vars _ p _ bs hr.1.symm ▸ List.mem_map_of_mem hb
      refine ⟨hV _ (by simp [Body.defs, hbp]), fun h => ?_⟩
      rw [h] at hbp
      simp [hbp] at hpv
  | .setCell _ _ k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_xwr_over hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
  | .ite _ k₁ k₂, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun _ _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_xwr_over hM ι k₁ hok.1.2 (fun z hz => hV z (by simp [Body.defs, hz])) _
    · exact Body.lower_xwr_over hM ι k₂ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _
  | .find bs k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_xwr_over hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _
    · refine ⟨Or.inl fun b hb => ?_, fun _ _ => Branches.lower_xwr_over hM ι bs jv.1 hok.1
        (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact ⟨hV _ (by simp [Body.defs, Branches.mem_vars_defs bs _ u hu]),
        fun h => absurd h (Branches.raOk_vars x M bs hok.1 _ u hu)⟩
  | .event _ _ k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_xwr_over hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
  | .insert _ _ k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    exact ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_xwr_over hM ι k hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩
  | .get t ps c k₁ k₂, hok, hV, s => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨_, hpv⟩, _⟩, hk₁⟩, hk₂⟩ := hok
    refine ⟨trivial, fun r hr => ?_⟩
    simp only [memH, OracleAdv.returns_rand_iff, OracleAdv.returns_ret_iff] at hr
    obtain ⟨o, ho, rfl⟩ := hr
    rcases o with _ | bs
    · exact Body.lower_xwr_over hM ι k₂ hk₂ (fun z hz => hV z (by simp [Body.defs, hz])) _
    · refine ⟨Or.inl fun b hb => ?_, fun _ _ =>
        Body.lower_xwr_over hM ι k₁ hk₁ (fun z hz => hV z (by simp [Body.defs, hz])) _⟩
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hbp : b.1 ∈ Pat.varsList ps := Pat.matchList_vars _ ps ent bs hm ▸ List.mem_map_of_mem hb
      refine ⟨hV _ (by simp [Body.defs, hbp]), fun h => ?_⟩
      rw [h] at hbp
      simp [hbp] at hpv
  | .call ys q ms k, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hys, _⟩, hk⟩ := hok
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r _ => ⟨Or.inl fun b hb => ?_, fun _ _ =>
      Body.lower_xwr_over hM ι k hk (fun z hz => hV z (by simp [Body.defs, hz])) _⟩⟩⟩
    have hm := (List.of_mem_zip hb).1
    refine ⟨hV _ (by simp [Body.defs, hm]), fun h => ?_⟩
    rw [h] at hm
    simp [hm] at hys
  | .hybrid i n b₁ b₀, hok, hV, _ => by
    simp only [Body.raOk, Bool.and_eq_true] at hok
    simp only [Body.lower]
    split
    · exact Body.lower_xwr_over hM ι b₁ hok.1 (fun z hz => hV z (by simp [Body.defs, hz])) _
    · exact Body.lower_xwr_over hM ι b₀ hok.2 (fun z hz => hV z (by simp [Body.defs, hz])) _

/-- The effects of a run of a branch of a `find` satisfying the side condition keep the
invariant of `x`. -/
theorem Branches.lower_xwr_over (hM : M.closedIn V = true) (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ), Branches.raOk x M bs = true →
    (∀ y ∈ bs.defs, y ∉ V) → ∀ s : HSt S,
    Prog.Safe (memH ρ) (CvOp.XWr x M V) (fun _ _ => True) (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _, _ => trivial
  | .cons _ _ _ k _, 0, hok, hV, s => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Body.lower_xwr_over hM ι k hok.1.2 (fun z hz => hV z (by simp [Branches.defs, hz])) s
  | .cons _ _ _ _ rest, j + 1, hok, hV, s => by
    simp only [Branches.raOk, Bool.and_eq_true] at hok
    exact Branches.lower_xwr_over hM ι rest j hok.2 (fun z hz => hV z (by simp [Branches.defs, hz])) s

end

end XWrOver

/-- The draws of the first activation of variables other than `x`, from a memory where `x` is
undefined, keep the invariant of `x`. -/
theorem initFold_xwr_over (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var} (hx : x ∉ V) :
    ∀ (l : List (Var × S.Ty)) (s : HSt S), (∀ xt ∈ l, xt.1 ∈ V) → (∀ w, s.1.arr x w = none) →
      Prog.Safe (memH ρ) (CvOp.XWr x M V) (fun _ _ => True)
        (initFold l (.pure ()) : Prog S Imp Unit) s
  | [], _, _, _ => trivial
  | xt :: l, s, hl, hu => by
    have hxt : xt.1 ≠ x := fun h => hx (h ▸ hl xt (by simp))
    refine ⟨trivial, fun r hr => ⟨Or.inr ⟨fun b hb => ?_, fun w => ?_⟩, fun r' hr' => ?_⟩⟩
    · simp only [List.mem_singleton] at hb
      subst hb
      exact hxt
    · rw [memH_sample_eq ρ hr]
      exact hu w
    · refine initFold_xwr_over ρ hx l _ (fun xt' h' => hl xt' (by simp [h'])) fun w => ?_
      rw [memH_write_eq ρ hr', memH_sample_eq ρ hr, Mem.write_arr_of_not_mem _ _ _ _ _
        (Or.inl (by simpa using hxt.symm))]
      exact hu w

/-! ## `removeAssign` -/

section RemoveAssignOver

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Simulation of the writes of the arguments and the body of a call for `removeAssign`**,
against an oracle. -/
theorem simOver_rmA_call {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {x : Var} {M : Exp S}
    {V : List Var} (hM : M.closedIn V = true) (hx : x ∉ V) (ι : IdxEnv)
    (bs : List (Var × Val S)) (hbs : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V) (b : Body S Imp)
    (hok : b.raOk x M = true) (hV : ∀ y ∈ b.defs, y ∉ V) (ML : Mem S)
    (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop) (hinv : InvX x M ML)
    (hs : Prog.Safe (memH ρ) CvOp.ReadsDefd post
      (.liftBind (CvOp.write ι.vals bs) fun _ => b.lower ρ ι) (ML, e)) :
    SimOver ρ O (Mem.erase [x]) id (.liftBind (CvOp.write ι.vals bs) fun _ => b.lower ρ ι)
      (.liftBind (CvOp.write ι.vals bs) fun _ => (b.rmA x M).lower ρ ι) (ML, e)
      (ML.erase [x], e) := by
  refine simOver_write ?_
  rw [← Mem.erase_write [x] ι.vals bs ML fun b hb => by simpa using (hbs b hb).1]
  exact Body.simOver_rmA ρ O hM hx ι b hok hV _ e post (invX_write_other hM hinv _ _ hbs)
    (hs.2 _ (.ret _))

/-- **Soundness of `removeAssign` over imports.** A well-formed package whose imported operations
answer with as many values as their result types and whose sites carry no facts over array reads
(`Pkg.ArrNil`), and the package `removeAssign x` returns, realize each other at distance `0` over
every keyed game `K` of the imports. -/
theorem removeAssign_sound_over {P P' : Pkg S Imp I} (x : Var) (hP : P.WF)
    (hImp : Imp.WellSized) (henc : enc.ArgsSized P) (hA : P.ArrNil)
    (h : removeAssign x P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold removeAssign at h
  split at h
  · cases h
  rename_i M _
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hM, hx⟩, hall⟩ := hc
  have hx' : x ∉ P.init.map Prod.fst := by simpa using hx
  -- the declaration of an instance satisfies the side condition and avoids the draws
  have hdecl : ∀ (st : DenSt S), P.DenInv st → ∀ o ĩ ι xs b,
      P.inst? ρ st.avail o ĩ = some (ι, xs, b) →
      (∀ y ∈ xs.map Prod.fst, y ≠ x ∧ y ∉ P.init.map Prod.fst) ∧ b.raOk x M = true ∧
        ∀ y ∈ b.defs, y ∉ P.init.map Prod.fst := by
    intro st hst o ĩ ι xs b hi
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P hall hi
    obtain ⟨-, -, hd, -⟩ := Pkg.inst?_entry ρ hP hst hi
    simp only [raDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hg
    refine ⟨fun y hy => ⟨?_, Pkg.decl_not_init hP hd y (by simp [hy])⟩, hg.1.2,
      fun y hy => Pkg.decl_not_init hP hd y (by simp [hy])⟩
    obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hy
    exact hg.1.1 xt hxt
  refine P.realizes_sysOver_mapBody ρ enc (Body.rmA x M) (Mem.erase [x])
    (fun st => P.DenInv st ∧ InvX x M st.mem ∧ (st.started = false → ∀ w, st.mem.arr x w = none))
    ⟨P.denInv_initSt, fun w v h => (by cases h), fun _ w => rfl⟩ ?_ ?_ ?_ K ?_
  · unfold Mem.erase Pkg.initMem
    congr 1
    funext y
    split <;> rfl
  · intro st _ o ĩ
    refine P.guardOk_erase ρ [x] (fun av o ĩ ι g hgd c hc y hy => ?_) _ _ o ĩ
    obtain ⟨xs, b, hg⟩ := Pkg.allDecl_guard? ρ _ P hall hgd
    simp only [raDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
    simp only [List.mem_singleton] at hy
    exact hy ▸ hg.2 c hc
  · intro st o i a r hst hr
    refine ⟨Pkg.den_body_inv ρ hP hImp henc hst.1 o i a r hr, ?_⟩
    simp only [Pkg.den] at hr
    split at hr
    · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact hst.2
    · rename_i ι xs b hi
      obtain ⟨⟨out, s'⟩, hx1, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      refine ⟨?_, fun h' => by simp [DenSt.after] at h'⟩
      obtain ⟨hxs, hok, hV⟩ := hdecl st hst.1 o _ ι xs b hi
      refine Prog.invX_of_safe_over ρ hM hx' (post := fun _ _ => True) _ _ ?_ hst.2.1 hx1
      unfold Pkg.callProg
      refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ _ _ =>
        ⟨Or.inl fun bv hbv => ?_, fun _ _ => Body.lower_xwr_over ρ hM ι b hok hV _⟩
      · cases hs : st.started
        · exact initFold_xwr_over ρ hx' P.init _ (fun xt hxt => List.mem_map_of_mem hxt)
            (hst.2.2 hs)
        · trivial
      · have hm := (List.of_mem_zip hbv).1
        exact ⟨(hxs _ hm).2, fun h' => absurd h' (hxs _ hm).1⟩
  · intro k st o i a ι xs b hst hi
    obtain ⟨hxs, hok, hV⟩ := hdecl st hst.1 o _ ι xs b hi
    have hs := Pkg.den_readsDefd ρ hP hImp henc hst.1 (Pkg.denArrInv_of_arrNil hA hst.1) a hi
    have hbs : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), bv.1 ≠ x ∧ bv.1 ∉ P.init.map Prod.fst :=
      fun bv hbv => hxs _ (List.of_mem_zip hbv).1
    unfold Pkg.callProg at hs ⊢
    cases hstarted : st.started
    · simp only [hstarted, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      unfold Pkg.initProg at hs ⊢
      exact simOver_initFold (P.init.map Prod.fst) CvOp.ReadsDefd
        (Rel := fun ML MR => MR = ML.erase [x] ∧ ∀ w, ML.arr x w = none)
        (fun ML MR y v hy hr => ⟨by
          rw [hr.1, Mem.erase_write [x] [] _ ML (by
            simp only [List.mem_singleton, forall_eq]
            rintro rfl
            exact hx' hy)], fun w => by
          rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            rintro rfl
            exact hx' hy))]
          exact hr.2 w⟩)
        (fun ML MR e hr hs' => by
          rw [hr.1]
          exact simOver_rmA_call ρ (K.oracle k) hM hx' ι _ hbs b hok hV ML e _ (fun w v hv => by
            rw [hr.2 w] at hv
            cases hv) hs')
        P.init st.mem (st.mem.erase [x]) [] (fun xt hxt => List.mem_map_of_mem hxt)
        ⟨rfl, hst.2.2 hstarted⟩ hs
    · simp only [hstarted, ↓reduceIte] at hs ⊢
      exact simOver_rmA_call ρ (K.oracle k) hM hx' ι _ hbs b hok hV st.mem [] _ hst.2.1 hs

end RemoveAssignOver

end CatCrypt.GameLang

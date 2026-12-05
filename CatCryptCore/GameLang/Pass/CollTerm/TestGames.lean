/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm.Defs

/-!
# Collision terms: the test games

The test games `collTReal` and `collTIdeal` of a family of draws and the bound
`advantage_collTReal_le` on their distance, the middle step of the proof of a `drawVal` term
(`Pkg.realizes_sysOver_sum_collT`), and packages over different imports related by their
activations (`Pkg.realizes_sysOver_of_act`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## The test games of a family of draws -/

section Games

variable {α : Type}

/-- The answer of a test of the value `o` of a slot against `y`: whether `g` of the value is `y`,
`false` at a slot never drawn. -/
def collTAns (g : α → Val S) (y : Val S) : Option α → Bool
  | some v => decide (g v = y)
  | none => false

/-- **The test game of a family of draws**, the tested value read by `c`: the state holds the
drawn value of each slot; `draw(ĩ)` draws the slot, `test(ĩ, y)` answers whether `g` of the value
of the slot is `c y`, and `false` at a slot never drawn. -/
noncomputable def collTReal (μ : PMF α) (g : α → Val S) (c : Val S → Val S) :
    KeyedGame (CollTQ S) Bool where
  Key := Unit
  State := List ℕ → Option α
  keyDist := PMF.pure ()
  oracle _ s
    | .draw sl => μ.map fun v => (false, Function.update s sl (some v))
    | .test sl y => PMF.pure (collTAns g (c y) (s sl), s)
  init _ := none

/-- The expectation of `F` under the distribution `ν`. -/
noncomputable def pexp {β : Type} (ν : PMF β) (F : β → ℝ≥0∞) : ℝ≥0∞ := ∑' b, ν b * F b

section Pexp

variable {β γ : Type}

/-- The expectation under a point mass. -/
theorem pexp_pure (a : β) (F : β → ℝ≥0∞) : pexp (PMF.pure a) F = F a := by
  simp [pexp, PMF.pure_apply, ite_mul]

/-- The expectation of a constant. -/
theorem pexp_const (ν : PMF β) (c : ℝ≥0∞) : pexp ν (fun _ => c) = c := by
  rw [pexp, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The expectation under a bind. -/
theorem pexp_bind (ν : PMF β) (f : β → PMF γ) (F : γ → ℝ≥0∞) :
    pexp (ν.bind f) F = pexp ν fun b => pexp (f b) F := by
  simp only [pexp, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => by ring

/-- The expectation under an image. -/
theorem pexp_map (ν : PMF β) (h : β → γ) (F : γ → ℝ≥0∞) :
    pexp (ν.map h) F = pexp ν (F ∘ h) := by
  rw [PMF.map, pexp_bind]
  simp only [Function.comp_apply, pexp_pure]
  rfl

/-- Expectations under two distributions commute. -/
theorem pexp_comm (ν : PMF β) (p : PMF γ) (F : β → γ → ℝ≥0∞) :
    (pexp ν fun b => pexp p fun c => F b c) = pexp p fun c => pexp ν fun b => F b c := by
  simp only [pexp, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => by ring

/-- The expectation of a sum. -/
theorem pexp_add (ν : PMF β) (F G : β → ℝ≥0∞) :
    pexp ν (fun b => F b + G b) = pexp ν F + pexp ν G := by
  simp only [pexp, mul_add]
  exact tsum_add

/-- The expectation is monotone. -/
theorem pexp_mono {ν : PMF β} {F G : β → ℝ≥0∞} (h : ∀ b, F b ≤ G b) : pexp ν F ≤ pexp ν G :=
  CompleteLattice.summable.tsum_le_tsum (fun b => by gcongr; exact h b) CompleteLattice.summable

/-- The expectation of the indicator of a point is its probability. -/
theorem pexp_ite_eq [DecidableEq β] (ν : PMF β) (a : β) :
    pexp ν (fun b => if b = a then 1 else 0) = ν a := by
  simp [pexp, mul_ite]

end Pexp

/-- **One test against a family of draws** with sub-`μ` marginals answers `true` with probability
at most the collision probability. -/
theorem pexp_collTAns_le [DecidableEq α] (μ : PMF α) (g : α → Val S)
    (ν : PMF (List ℕ → Option α)) (sl : List ℕ) (y : Val S)
    (hν : ∀ j v, pexp ν (fun s => if s j = some v then 1 else 0) ≤ μ v) :
    pexp ν (fun s => if collTAns g y (s sl) then 1 else 0) ≤ collProb μ g := by
  have hpt : ∀ s : List ℕ → Option α, (if collTAns g y (s sl) then (1 : ℝ≥0∞) else 0) =
      ∑' v, (if g v = y then 1 else 0) * (if s sl = some v then 1 else 0) := by
    intro s
    rcases hs : s sl with _ | w
    · simp [collTAns]
    · rw [tsum_eq_single w fun v hv => by simp [Ne.symm hv]]
      simp [collTAns]
  calc pexp ν (fun s => if collTAns g y (s sl) then 1 else 0)
      = ∑' v, (if g v = y then 1 else 0) * pexp ν (fun s => if s sl = some v then 1 else 0) := by
        simp only [hpt, pexp, ← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring
    _ ≤ ∑' v, (if g v = y then 1 else 0) * μ v :=
        CompleteLattice.summable.tsum_le_tsum (fun v => by gcongr; exact hν sl v)
          CompleteLattice.summable
    _ = (μ.map g) y := by
        rw [PMF.map_apply]
        refine tsum_congr fun v => ?_
        rcases eq_or_ne (g v) y with h | h
        · simp [h]
        · simp [h, Ne.symm h]
    _ ≤ collProb μ g := map_apply_le_collProb μ g y

variable (S) in
/-- **The failing test game**: every query is answered `false`. -/
noncomputable def collTIdeal : KeyedGame (CollTQ S) Bool where
  Key := Unit
  State := Unit
  keyDist := PMF.pure ()
  oracle _ _ _ := PMF.pure (false, ())
  init := ()

/-- **The bound of the test games.** An adversary with at most `q` tests has advantage at most
`q` times the collision probability of the draws between the test game and the failing test
game, whatever its number of draws. -/
theorem advantage_collTReal_le (μ : PMF α) (g : α → Val S) (c : Val S → Val S)
    (B : OracleAdv (CollTQ S) Bool Bool) (q : ℕ) (hq : B.IsQueryBoundBy collTW q) :
    KeyedGame.advantage (collTReal μ g c) (collTIdeal S) B ≤ q * collProb μ g := by
  classical
  set P := collProb μ g
  let accR : (List ℕ → Option α) → OracleAdv (CollTQ S) Bool Bool → ℝ≥0∞ := fun s B =>
    (OracleAdv.run ((collTReal μ g c).oracle ()) B s).map Prod.fst true
  let accI : OracleAdv (CollTQ S) Bool Bool → ℝ≥0∞ := fun B =>
    (OracleAdv.run ((collTIdeal S).oracle ()) B ()).map Prod.fst true
  have hR1 : ∀ s B, accR s B ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  -- the claim of the induction, at a distribution `ν` of the states with sub-`μ` marginals
  have key : ∀ (B : OracleAdv (CollTQ S) Bool Bool) (q : ℕ), B.IsQueryBoundBy collTW q →
      ∀ ν : PMF (List ℕ → Option α), (∀ j v, pexp ν (fun s => if s j = some v then 1 else 0) ≤
        μ v) →
      pexp ν (fun s => accR s B) ≤ accI B + q * P ∧
        accI B ≤ pexp ν (fun s => accR s B) + q * P := by
    intro B
    induction B with
    | ret b =>
      intro q _ ν _
      have h : ∀ s, accR s (.ret b) = accI (.ret b) := fun s => by
        simp only [accR, accI]
        erw [OracleAdv.run_ret, OracleAdv.run_ret, PMF.pure_map, PMF.pure_map]
      simp only [h, pexp_const]
      exact ⟨le_self_add, le_self_add⟩
    | rand p k ih =>
      intro q hq ν hν
      have hR : ∀ s, accR s (.rand p k) = pexp p fun x => accR s (k x) := fun s => by
        simp only [accR]
        erw [OracleAdv.run_rand]
        rw [PMF.map_bind, PMF.bind_apply]
        rfl
      have hI : accI (.rand p k) = pexp p fun x => accI (k x) := by
        simp only [accI]
        erw [OracleAdv.run_rand]
        rw [PMF.map_bind, PMF.bind_apply]
        rfl
      have hswap : pexp ν (fun s => accR s (.rand p k)) =
          pexp p fun x => pexp ν fun s => accR s (k x) := by
        simp only [hR]
        exact pexp_comm ν p _
      rw [hswap, hI]
      constructor
      · refine (pexp_mono fun x => (ih x q (hq x) ν hν).1).trans ?_
        rw [pexp_add, pexp_const]
      · refine (pexp_mono fun x => (ih x q (hq x) ν hν).2).trans ?_
        rw [pexp_add, pexp_const]
    | query d k ih =>
      intro q hq ν hν
      have hI : accI (.query d k) = accI (k false) := by
        simp [accI, OracleAdv.run_query, collTIdeal]
      cases d with
      | draw sl =>
        have hR : ∀ s, accR s (.query (.draw sl) k) =
            pexp μ fun v => accR (Function.update s sl (some v)) (k false) := fun s => by
          simp only [accR, OracleAdv.run_query, collTReal, PMF.bind_map, PMF.map_bind,
            PMF.bind_apply, pexp, Function.comp_def]
        set ν' := ν.bind fun s => μ.map fun v => Function.update s sl (some v)
        have hν' : ∀ j v, pexp ν' (fun s => if s j = some v then 1 else 0) ≤ μ v := by
          intro j v
          simp only [ν', pexp_bind, pexp_map, Function.comp_def]
          by_cases hj : j = sl
          · subst hj
            simp only [Function.update_self, Option.some.injEq]
            rw [pexp_ite_eq μ v, pexp_const]
          · simp only [Function.update_of_ne hj, pexp_const]
            exact hν j v
        have hE : pexp ν (fun s => accR s (.query (.draw sl) k)) =
            pexp ν' fun s => accR s (k false) := by
          simp only [hR, ν', pexp_bind, pexp_map, Function.comp_def]
        rw [hE, hI]
        exact ih false q (by simpa [collTW] using hq.2 false) ν' hν'
      | test sl y₀ =>
        have hR : ∀ s, accR s (.query (.test sl y₀) k) = accR s (k (collTAns g (c y₀) (s sl))) :=
          fun s => by simp [accR, OracleAdv.run_query, collTReal]
        generalize c y₀ = y at hR
        have hq1 : 1 ≤ q := hq.1
        obtain ⟨h₁, h₂⟩ := ih false (q - 1) (by simpa [collTW] using hq.2 false) ν hν
        let bad : (List ℕ → Option α) → ℝ≥0∞ := fun s => if collTAns g y (s sl) then 1 else 0
        have hbad : pexp ν bad ≤ P := pexp_collTAns_le μ g ν sl y hν
        have hpt₁ : ∀ s, accR s (k (collTAns g y (s sl))) ≤ accR s (k false) + bad s := by
          intro s
          by_cases hb : collTAns g y (s sl) = true
          · simpa [bad, hb] using (hR1 s _).trans le_add_self
          · simp [bad, Bool.eq_false_iff.2 hb]
        have hpt₂ : ∀ s, accR s (k false) ≤ accR s (k (collTAns g y (s sl))) + bad s := by
          intro s
          by_cases hb : collTAns g y (s sl) = true
          · simpa [bad, hb] using (hR1 s _).trans le_add_self
          · simp [bad, Bool.eq_false_iff.2 hb]
        have hcast : (q : ℝ≥0∞) * P = ((q - 1 : ℕ) : ℝ≥0∞) * P + P := by
          rw [show q = (q - 1) + 1 by omega]
          push_cast
          grind
        simp only [hR, hI, hcast]
        constructor
        · calc pexp ν (fun s => accR s (k (collTAns g y (s sl))))
              ≤ pexp ν (fun s => accR s (k false)) + pexp ν bad := by
                rw [← pexp_add]; exact pexp_mono hpt₁
            _ ≤ (accI (k false) + ((q - 1 : ℕ) : ℝ≥0∞) * P) + P := by gcongr
            _ = _ := by ring
        · calc accI (k false) ≤ pexp ν (fun s => accR s (k false)) + ((q - 1 : ℕ) : ℝ≥0∞) * P := h₂
            _ ≤ (pexp ν (fun s => accR s (k (collTAns g y (s sl)))) + pexp ν bad) +
                ((q - 1 : ℕ) : ℝ≥0∞) * P := by
                gcongr; rw [← pexp_add]; exact pexp_mono hpt₂
            _ ≤ (pexp ν (fun s => accR s (k (collTAns g y (s sl)))) + P) +
                ((q - 1 : ℕ) : ℝ≥0∞) * P := by gcongr
            _ = _ := by ring
  obtain ⟨h₁, h₂⟩ := key B q hq (PMF.pure fun _ => none) fun j v => by simp [pexp_pure]
  have hRacc : (collTReal μ g c).accept B = pexp (PMF.pure fun _ => none) fun s => accR s B := by
    simp [KeyedGame.accept, collTReal, pexp_pure, accR]
  have hIacc : (collTIdeal S).accept B = accI B := by
    simp [KeyedGame.accept, collTIdeal, accI]
  rw [KeyedGame.advantage, hRacc, hIacc]
  exact max_le (tsub_le_iff_left.2 h₁) (tsub_le_iff_left.2 h₂)

end Games

/-! ## The middle step -/

section Middle

variable {Imp : ImpSig S} {I : CvIface} {Q A Q' : Type}

/-- The reduction of an adversary of a sum asks no more queries of the right game, counted by a
weight, than the adversary. -/
theorem OracleAdv.isQueryBoundBy_sumRed {A' α : Type} (K : KeyedGame Q A) (w : Q' → ℕ)
    (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) (n : ℕ)
    (h : B.IsQueryBoundBy (Sum.elim (fun _ => 0) w) n) :
    (sumRed K B).IsQueryBoundBy w n := fun k => by
  suffices H : ∀ (B : OracleAdv (Q ⊕ Q') (A ⊕ A') α) (n : ℕ) (s : K.State),
      B.IsQueryBoundBy (Sum.elim (fun _ => 0) w) n → (sumSimLeft K k B s).IsQueryBoundBy w n from
    H B n K.init h
  intro B
  induction B with
  | ret a => intro n s _; trivial
  | rand p f ih => intro n s h x; exact ih x n s (h x)
  | query d f ih =>
    intro n s h
    cases d with
    | inl q => exact fun r => by simpa using ih (.inl r.1) n r.2 (by simpa using h.2 (.inl r.1))
    | inr q => exact ⟨h.1, fun a => ih (.inr a) _ s (h.2 _)⟩

section Weighted

variable (ρ : ParamVal) (w : Imp.Q → ℕ) (op : Imp.Op)

/-- The draws of the first activation ask no query, counted by a weight. -/
theorem isQueryBoundBy_run_initFold_weighted (l : List (Var × S.Ty)) (s : HSt S) :
    (Prog.run (memH ρ) (initFold (Imp := Imp) l (.pure ())) s).IsQueryBoundBy w 0 := by
  induction l generalizing s with
  | nil => trivial
  | cons xt l ih => exact fun v => ih _

mutual

/-- **Calls of a lowered body, by a weight**: when the weight of a query of an operation is `1`
for `op` and `0` otherwise, the run asks queries of weight at most `Body.callsOf op`. -/
theorem Body.isQueryBoundBy_run_lower_weighted
    (hw : ∀ o vs, w (Imp.query o vs) = if o = op then 1 else 0)
    (ι : IdxEnv) : ∀ (b : Body S Imp) (s : HSt S),
      (Prog.run (memH ρ) (b.lower ρ ι) s).IsQueryBoundBy w (b.callsOf op)
  | .ret _ _, _ => trivial
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample _ _ k, _ => fun _ => Body.isQueryBoundBy_run_lower_weighted hw ι k _
  | .assign _ _ k, _ => Body.isQueryBoundBy_run_lower_weighted hw ι k _
  | .letPat p m k₁ k₂, s => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Body.callsOf]
    split
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₁ _).mono (le_max_left _ _)
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₂ _).mono (le_max_right _ _)
  | .setCell _ _ k, _ => Body.isQueryBoundBy_run_lower_weighted hw ι k _
  | .ite c k₁ k₂, s => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Body.callsOf]
    split
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₁ _).mono (le_max_left _ _)
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₂ _).mono (le_max_right _ _)
  | .find bs k, s => by
    intro r
    simp only [Body.callsOf]
    rcases r with _ | jv
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k _).mono (le_max_right _ _)
    · exact (Branches.isQueryBoundBy_run_lowerAt_weighted hw ι bs jv.1 _).mono (le_max_left _ _)
  | .event _ _ k, _ => Body.isQueryBoundBy_run_lower_weighted hw ι k _
  | .insert _ _ k, _ => Body.isQueryBoundBy_run_lower_weighted hw ι k _
  | .get t ps c k₁ k₂, s => by
    intro r
    simp only [Body.callsOf]
    rcases r with _ | bs
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₂ _).mono (le_max_right _ _)
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₁ _).mono (le_max_left _ _)
  | .call xs q ms k, s => by
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Body.callsOf]
    refine ⟨by rw [hw]; split <;> omega, fun a => ?_⟩
    rw [hw, Nat.add_sub_cancel_left]
    exact Body.isQueryBoundBy_run_lower_weighted hw ι k _
  | .hybrid i n k₁ k₀, s => by
    simp only [Body.lower, Body.callsOf]
    split
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₁ _).mono (le_max_left _ _)
    · exact (Body.isQueryBoundBy_run_lower_weighted hw ι k₀ _).mono (le_max_right _ _)

/-- Calls of a lowered branch of a `find`, by a weight. -/
theorem Branches.isQueryBoundBy_run_lowerAt_weighted
    (hw : ∀ o vs, w (Imp.query o vs) = if o = op then 1 else 0)
    (ι : IdxEnv) : ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S),
      (Prog.run (memH ρ) (bs.lowerAt ρ ι j) s).IsQueryBoundBy w (bs.callsOf op)
  | .nil, _, _ => trivial
  | .cons _ _ _ k _, 0, _ =>
    (Body.isQueryBoundBy_run_lower_weighted hw ι k _).mono (le_max_left _ _)
  | .cons _ _ _ _ rest, n + 1, _ =>
    (Branches.isQueryBoundBy_run_lowerAt_weighted hw ι rest n _).mono (le_max_right _ _)

end

/-- The body of an exported instance asks queries of weight at most `Pkg.instCalls`. -/
theorem Pkg.isQueryBoundBy_den_body_weighted (enc : ExportEnc S I) (P : Pkg S Imp I)
    (hw : ∀ o vs, w (Imp.query o vs) = if o = op then 1 else 0) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) :
    ((P.den ρ enc).body st o i a).IsQueryBoundBy w (P.instCalls ρ op o (enc.idx o i)) := by
  simp only [Pkg.den]
  split
  · trivial
  · rename_i ι xs b hinst
    have hb := Pkg.callsOf_le_instCalls ρ P op st.avail o _ _ hinst
    refine ((OracleAdv.isQueryBoundBy_bind (a := b.callsOf op) (b := 0) ?_
      fun _ => ?_).mono ?_)
    · simp only [Pkg.callProg, Prog.run_freeBind]
      have h := OracleAdv.isQueryBoundBy_bind (a := 0) (b := b.callsOf op)
        (A := Prog.run (memH ρ) (if st.started = true then .pure () else P.initProg) (st.mem, []))
        (f := fun r => Prog.run (memH ρ) (.liftBind (CvOp.write ι.vals
          ((xs.map Prod.fst).zip (enc.arg o a))) fun _ => b.lower ρ ι) r.2) ?_
        fun r => Body.isQueryBoundBy_run_lower_weighted ρ w op hw ι b _
      · simpa using h
      · split
        · trivial
        · exact isQueryBoundBy_run_initFold_weighted ρ w _ _
    · trivial
    · simpa using hb

/-- A step of the protocol asks queries of weight plus the potential of the next configuration
at most the potential of the configuration. -/
theorem Pkg.prot_step_callPot_weighted (enc : ExportEnc S I) [Fintype I.Orc] (P : Pkg S Imp I)
    (hw : ∀ o vs, w (Imp.query o vs) = if o = op then 1 else 0) (c : CvConf (P.den ρ enc).skel)
    (a : CvCall I) :
    ((P.den ρ enc).prot.step c a).IsQueryBoundByRet w
      (fun p => P.callPot ρ op enc p.1) (P.callPot ρ op enc c) := by
  simp only [CvCtx.prot]
  split
  · exact le_refl _
  · rename_i hb
    have hu : c.used a.1 a.2.1 = false := by
      simp only [CvGame.blocked, Bool.or_eq_true, not_or] at hb
      simpa using hb.1.1.2
    have hle := Pkg.callPot_ans ρ op enc P c a hu
    exact OracleAdv.isQueryBoundByRet_bind_ret
      (Pkg.isQueryBoundBy_den_body_weighted ρ w op enc P hw c.st a.1 a.2.1 a.2.2)
      (by
        have h := Finset.single_le_sum (f := fun x : (o : I.Orc) × I.Idx o =>
          if c.used x.1 x.2 then 0 else P.instCalls ρ op x.1 (enc.idx x.1 x.2))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨a.1, a.2.1⟩)
        simpa [hu, Pkg.callPot] using h) fun r => (hle r).le

/-- **The call bound bounds every run, by a weight.** -/
theorem Pkg.isQueryBoundBy_reduction_weighted (enc : ExportEnc S I) [Fintype I.Orc]
    (P : Pkg S Imp I)
    (hw : ∀ o vs, w (Imp.query o vs) = if o = op then 1 else 0) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    ((P.den ρ enc).prot.reduction Z).IsQueryBoundBy w (P.callBound ρ enc op) := by
  have h := OProt.isQueryBoundBy_reduce_pot _ Z.input Z.dist _ (P.callPot ρ op enc)
    (fun c a => P.prot_step_callPot_weighted ρ w op enc hw c a) Z.input.rounds Z.input.init
    (P.den ρ enc).prot.init Z.heap
  have hinit : P.callPot ρ op enc (P.den ρ enc).prot.init = P.callBound ρ enc op := by
    simp [Pkg.callPot, Pkg.callBound, CvCtx.prot, CvGame.sys]
  rw [hinit] at h
  exact h

end Weighted

/-- **The tests of every reduction of a context are at most its call bound.** -/
theorem Pkg.isQueryBoundBy_reduction_test (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (C : Pkg S (Imp.sum (collTImp S)) I) {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    ((C.den ρ enc).prot.reduction Z).IsQueryBoundBy (Sum.elim (fun _ => 0) collTW)
      (C.callBound ρ enc (.inr CollTOp.test)) :=
  Pkg.isQueryBoundBy_reduction_weighted ρ _ _ enc C (fun o vs => by
    rcases o with o | o
    · rfl
    · cases o <;> rfl) Z

/-- **The middle step**: a context over the sum of `K` with the test game realizes it over the sum
with the failing test game, with bound its call bound of the test operation times the collision
probability of the draws. -/
theorem Pkg.realizes_sysOver_sum_collT (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (C : Pkg S (Imp.sum (collTImp S)) I) (K : KeyedGame Imp.Q Imp.A) {α : Type} (μ : PMF α)
    (g : α → Val S) (c : Val S → Val S) :
    Realizes (C.sysOver ρ enc (K.sum (collTReal μ g c)))
      (C.sysOver ρ enc (K.sum (collTIdeal S)))
      fun _ _ => (C.callBound ρ enc (.inr CollTOp.test) : ℝ≥0∞) * collProb μ g := by
  have hG : (gameTheory (CollTQ S) Bool).Realizes (collTReal μ g c) (collTIdeal S)
      fun B => ⨅ (q : ℕ) (_ : B.IsQueryBoundBy collTW q), (q : ℝ≥0∞) * collProb μ g := fun B =>
    le_iInf₂ fun q hq => advantage_collTReal_le μ g c B q hq
  refine (Pkg.realizes_sysOver ρ enc C (KeyedGame.realizes_sum K hG)).mono fun ζ Z => ?_
  exact iInf₂_le (f := fun (q : ℕ) (_ : _) => (q : ℝ≥0∞) * collProb μ g) _
    (OracleAdv.isQueryBoundBy_sumRed K collTW _ _ (Pkg.isQueryBoundBy_reduction_test ρ enc C Z))

end Middle

/-! ## Packages over different imports related by their activations -/

section ActMap

variable {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Packages over different keyed games related by their activations.** When, on the states of
an invariant kept by the bodies of `P₁`, the activation of `P₂` over `K₂` at the image of the key,
the memory and the state is the image of the activation of `P₁` over `K₁`, the two packages realize
each other at distance `0`. -/
theorem Pkg.realizes_sysOver_of_act {Imp₁ Imp₂ : ImpSig S} (P₁ : Pkg S Imp₁ I)
    (P₂ : Pkg S Imp₂ I) (K₁ : KeyedGame Imp₁.Q Imp₁.A) (K₂ : KeyedGame Imp₂.Q Imp₂.A)
    (φ : K₁.Key → K₂.Key) (hμ : K₂.keyDist = K₁.keyDist.map φ)
    (G : Mem S × K₁.State → Mem S × K₂.State) (hT0 : P₂.treeInit = P₁.treeInit)
    (hG0 : G (P₁.initMem, K₁.init) = (P₂.initMem, K₂.init)) (Inv : DenSt S → Prop)
    (h0 : Inv P₁.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((P₁.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hact : ∀ k s m σ a, Inv (s.denSt m) →
      P₂.actDistK ρ enc K₂ (φ k) s (G (m, σ)).1 (G (m, σ)).2 a =
        (P₁.actDistK ρ enc K₁ k s m σ a).map fun z =>
          ((z.1.1, (G (z.1.2.1, z.1.2.2)).1, (G (z.1.2.1, z.1.2.2)).2), z.2)) :
    Realizes (P₁.sysOver ρ enc K₁) (P₂.sysOver ρ enc K₂) fun _ _ => 0 := by
  classical
  let Y := {y : TreeSt I × Mem S × K₁.State // Inv (y.1.denSt y.2.1)}
  have h0' : Inv (P₁.treeInit.denSt P₁.initMem) := h0
  let y₀ : Y := ⟨(P₁.treeInit, P₁.initMem, K₁.init), h0'⟩
  let lift : TreeSt I × Mem S × K₁.State → Y := fun y =>
    if h : Inv (y.1.denSt y.2.1) then ⟨y, h⟩ else y₀
  have hlift : ∀ k (y : Y) a, ∀ z ∈ (P₁.actDistK ρ enc K₁ k y.1.1 y.1.2.1 y.1.2.2 a).support,
      (lift z.1).1 = z.1 := by
    intro k y a z hz
    have h := P₁.inv_of_mem_actDistK ρ enc K₁ Inv hkeep k _ _ _ a y.2 z hz
    simp only [lift]
    split
    · rfl
    · exact absurd h ‹_›
  let Q : KeyedSys K₁.Key Y (CvCall I) (CvOut I) :=
    { init := y₀
      step := fun k y a =>
        liftPMF ((P₁.actDistK ρ enc K₁ k y.1.1 y.1.2.1 y.1.2.2 a).map fun z => (lift z.1, z.2))
      step₀ := fun _ _ => SPComp.fail
      uses := fun _ _ => true }
  have hmap : ∀ {β : Type} (g : TreeSt I × Mem S × K₁.State → β) k (y : Y) a,
      (P₁.actDistK ρ enc K₁ k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g (lift z.1).1, z.2)) =
        (P₁.actDistK ρ enc K₁ k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g z.1, z.2)) := by
    intro β g k y a
    rw [PMF.map, PMF.map]
    exact pmf_bind_congr_on_support _ fun z hz => by
      simp only [Function.comp_apply, hlift k y a z hz]
  have h₁ : Realizes (Q.lazy K₁.keyDist) (P₁.treeSysOver ρ enc K₁) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K₁.keyDist
      (fun y => (P₁.tree ρ enc (y.1.1, .idle), y.1.2.1, y.1.2.2)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act (P₁.treeActK_idle ρ enc K₁ k y.1.1 y.1.2.1 y.1.2.2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp]
        exact congrArg liftPMF (hmap (fun y => (P₁.tree ρ enc (y.1, .idle), y.2.1, y.2.2)) k y a)
  have h₂ : Realizes (Q.lazy K₁.keyDist)
      ((treeKSys ρ K₂ (P₂.tree ρ enc (P₂.treeInit, .idle)) P₂.initMem).lazy
        (K₁.keyDist.map φ)) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap_key Q _ K₁.keyDist φ
      (fun y => (P₂.tree ρ enc (y.1.1, .idle), (G (y.1.2.1, y.1.2.2)).1,
        (G (y.1.2.1, y.1.2.2)).2))
      (by
        change (P₂.tree ρ enc (P₁.treeInit, .idle), (G (P₁.initMem, K₁.init)).1,
          (G (P₁.initMem, K₁.init)).2) = _
        rw [hG0, ← hT0]
        rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act (P₂.treeActK_idle ρ enc K₂ (φ k) y.1.1
          (G (y.1.2.1, y.1.2.2)).1 (G (y.1.2.1, y.1.2.2)).2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp, hact k y.1.1 y.1.2.1 y.1.2.2 a y.2, PMF.map_comp]
        exact congrArg liftPMF (hmap (fun y => (P₂.tree ρ enc (y.1, .idle),
          (G (y.2.1, y.2.2)).1, (G (y.2.1, y.2.2)).2)) k y a)
  have e : P₂.treeSysOver ρ enc K₂ =
      (treeKSys ρ K₂ (P₂.tree ρ enc (P₂.treeInit, .idle)) P₂.initMem).lazy
        (K₁.keyDist.map φ) := by
    unfold Pkg.treeSysOver GameLang.treeSysOver
    rw [hμ]
  have h₃ := P₁.realizes_treeSysOver ρ enc K₁
  have h₄ := P₂.realizes_treeSysOver ρ enc K₂
  rw [e] at h₄
  intro ζ
  simpa using (((h₃ ζ).triangle (h₁ ζ).symm).triangle (h₂ ζ)).triangle (h₄ ζ).symm

end ActMap

end CatCrypt.GameLang

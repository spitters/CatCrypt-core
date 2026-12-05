/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Sim

/-!
# Change of variables in a draw

A draw `x <-R t` of a value of a joint type, for instance a pair `(r, G)` of a coin and a table
drawn from the product distribution, may be replaced by a draw of `(r', G')` and the bijection
`φ : (r, G) ↦ (r', G')` applied at every use, when `φ` maps the distribution of the draw to
itself; for a uniform draw every permutation of the finite carrier does. The pass `drawBij x t f`
substitutes `f(x[ĩ])` for every read `x[ĩ]` of a game (`Body.subst` with `drawSubst x f`), where
the function symbol `f` is interpreted as the permutation `e` at the values of type `t` and as
the identity at the others (`permVal`).

The simulation relates the memory of the original game to the memory of the substituted game
whose array `x` holds the images under `e⁻¹` (`mapArr`). A draw `w` of the original game is
coupled with the draw `v = e⁻¹ w` of the substituted game (`sim_sample_map`), and the read
`f(x[ĩ])` of the substituted game gives `e (e⁻¹ w) = w` (`Exp.eval_drawSubst`). The checker
requires that `x` is defined only by draws of type `t`, not by the first activation nor as an
argument, that no guard reads `x`, and it refuses bodies with a pattern match, a `find` or a
`get`.

The pass realizes the game at distance `0` (`drawBij_sound`).

## Main definitions

* `permVal` — a permutation of the carrier of a type acting on values.
* `mapArr` — the memory with the array of a variable mapped by a function on values.
* `drawSubst` — the substitution of `f(x[ĩ])` for the reads `x[ĩ]`.
* `Body.drawBijOk`, `drawBijDeclOk`, `drawBij` — the checker and the pass.

## Main results

* `sim_sample_map` — simulation at two draws coupled by a map keeping the distribution.
* `Exp.eval_drawSubst`, `Exp.evalList_drawSubst` — evaluation of substituted terms.
* `Body.sim_drawBij` — a body accepted by the checker and its substitution simulate each other.
* `drawBij_sound` — the pass realizes the game at distance `0`.

## References

* [Hofheinz, Hövelmanns, Kiltz, A Modular Analysis of the Fujisaki–Okamoto Transformation,
  TCC 2017], §4.1, Theorem 4.4
* [Barthe, Grégoire, Zanella Béguelin, Formal Certification of Code-Based Cryptographic Proofs,
  POPL 2009] (the rule for a bijective change of variables in a random sampling)

Search words: GameLang, change of variables, bijection, permutation, uniform draw, random
sampling, rnd rule.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang

open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open scoped ENNReal ComplexOrder

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Values and memories mapped at a type and a variable -/

/-- The permutation `e` of the carrier of `t` acting on values: values of type `t` are mapped by
`e`, values of the other types are fixed. -/
def permVal (t : S.Ty) (e : Equiv.Perm (S.Car t)) (v : Val S) : Val S :=
  if h : v.1 = t then ⟨t, e (cast (congrArg S.Car h) v.2)⟩ else v

/-- `permVal` at a value of type `t`. -/
@[simp] theorem permVal_mk (t : S.Ty) (e : Equiv.Perm (S.Car t)) (c : S.Car t) :
    permVal t e ⟨t, c⟩ = ⟨t, e c⟩ := by
  simp [permVal]

/-- `permVal` at a value of another type. -/
theorem permVal_of_ne (t : S.Ty) (e : Equiv.Perm (S.Car t)) (v : Val S) (h : v.1 ≠ t) :
    permVal t e v = v := by
  simp [permVal, h]

/-- `permVal e` inverts `permVal e⁻¹`. -/
@[simp] theorem permVal_symm (t : S.Ty) (e : Equiv.Perm (S.Car t)) (v : Val S) :
    permVal t e (permVal t e.symm v) = v := by
  obtain ⟨u, c⟩ := v
  by_cases h : u = t
  · subst h
    simp
  · rw [permVal_of_ne t e.symm ⟨u, c⟩ h, permVal_of_ne t e ⟨u, c⟩ h]

/-- The memory with the array of `x` mapped by `g`. -/
def mapArr (x : Var) (g : Val S → Val S) (m : Mem S) : Mem S :=
  { m with arr := fun y => if y = x then fun l => (m.arr x l).map g else m.arr y }

/-- A write of another variable commutes with `mapArr`. -/
theorem mapArr_write_ne (x : Var) (g : Val S → Val S) (m : Mem S) (ĩ : List ℕ) (y : Var)
    (v : Val S) (h : y ≠ x) :
    mapArr x g (m.write ĩ [(y, v)]) = (mapArr x g m).write ĩ [(y, v)] := by
  cases m
  simp only [Mem.write, mapArr, Mem.mk.injEq, and_true]
  funext z
  by_cases hz : z = x
  · subst z
    simp [Function.update_of_ne (Ne.symm h)]
  · by_cases hzy : z = y
    · subst z
      simp [hz]
    · simp [hz, Function.update_of_ne hzy]

/-- A write of the mapped variable is the write of its image. -/
theorem mapArr_write_self (x : Var) (g : Val S → Val S) (m : Mem S) (ĩ : List ℕ) (v : Val S) :
    mapArr x g (m.write ĩ [(x, v)]) = (mapArr x g m).write ĩ [(x, g v)] := by
  cases m
  simp only [Mem.write, mapArr, Mem.mk.injEq, and_true]
  funext z
  by_cases hz : z = x
  · subst z
    funext l
    by_cases hl : l = ĩ
    · subst l
      simp
    · simp [Function.update_of_ne hl]
  · simp [hz]

/-- Writes of other variables commute with `mapArr`. -/
theorem mapArr_write_of_not_mem (x : Var) (g : Val S → Val S) (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (∀ b ∈ bs, b.1 ≠ x) →
      mapArr x g (m.write ĩ bs) = (mapArr x g m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    rw [show b :: bs = [b] ++ bs from rfl, Mem.write_append, Mem.write_append,
      mapArr_write_of_not_mem x g ĩ bs _ fun b' hb' => h b' (by simp [hb']),
      mapArr_write_ne x g m ĩ b.1 b.2 (h b (by simp))]

/-! ## The substitution and its evaluation -/

/-- The substitution of `f(x[ĩ])` for the reads `x[ĩ]`; other reads are kept. -/
def drawSubst (x : Var) (f : S.Fn) (y : Var) (ms : List (Exp S)) : Exp S :=
  if y = x then .app f [.var x ms] else .var y ms

section Eval

variable {x : Var} {t : S.Ty} {f : S.Fn} {e : Equiv.Perm (S.Car t)}
  (hf : ∀ v, S.interp f [v] = permVal t e v) (hd : permVal t e S.dfltVal = S.dfltVal)
  (m : Mem S) (ι : IdxEnv)

include hf hd in
/-- **A substituted term** evaluates at the memory with the array of `x` mapped by `e⁻¹` as the
term at the memory. -/
theorem Exp.eval_drawSubst (M : Exp S) :
    (M.subst (drawSubst x f) .idx).eval ((mapArr x (permVal t e.symm) m).env ι) =
      M.eval (m.env ι) := by
  refine Exp.eval_subst (σ := drawSubst x f) (τ := Exp.idx)
    (e := (mapArr x (permVal t e.symm) m).env ι) (e' := m.env ι) (fun y ms => ?_)
    (fun _ => rfl) ?_ rfl M
  · unfold drawSubst
    split
    · subst y
      simp only [Exp.eval, Exp.evalList, hf]
      simp only [Mem.env, mapArr, ite_true]
      cases m.arr x _ <;> simp [hd]
    · simp [Exp.eval, Mem.env, mapArr, *]
  · funext y vs
    by_cases hy : y = x <;> simp [Mem.env, mapArr, hy]

include hf hd in
/-- `Exp.eval_drawSubst` on lists of terms. -/
theorem Exp.evalList_drawSubst (ms : List (Exp S)) :
    Exp.evalList ((mapArr x (permVal t e.symm) m).env ι) (Exp.substList (drawSubst x f) .idx ms) =
      Exp.evalList (m.env ι) ms := by
  induction ms with
  | nil => rfl
  | cons M ms ih =>
    simp only [Exp.substList, Exp.evalList, Exp.eval_drawSubst hf hd m ι M, ih]

end Eval

/-! ## Simulation of the substituted body -/

section Sim

variable (ρ : ParamVal)

/-- **Simulation at two draws coupled by a map** `e` keeping the distribution: the draw `e v` of
the left program against the draw `v` of the right program. -/
theorem sim_sample_map {FL FR : Mem S → Mem S} {α : Type} {t : S.Ty} (e : S.Car t → S.Car t)
    (he : (S.dist t).map e = S.dist t) {kL kR : S.Car t → Prog S (ImpSig.empty S) α}
    {sL sR : HSt S} (h : ∀ v ∈ (S.dist t).support, Sim ρ FL FR (kL (e v)) (kR v) sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.sample t) kL) (.liftBind (CvOp.sample t) kR) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.sample t) kL : Prog S (ImpSig.empty S) α) sL =
      (S.dist t).bind fun v => runL ρ (kL v) sL := rfl
  have h2 : runL ρ (.liftBind (CvOp.sample t) kR : Prog S (ImpSig.empty S) α) sR =
      (S.dist t).bind fun v => runL ρ (kR v) sR := rfl
  unfold Sim
  rw [h1, h2, ← he, PMF.bind_map, he, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_on_support _ h

/-- Whether `x` is defined in a body only by draws of type `t`, and the body has no pattern
match, `find` or `get`. -/
def Body.drawBijOk (x : Var) (t : S.Ty) : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample y u k => (y != x || u == t) && k.drawBijOk x t
  | .assign y _ k => y != x && k.drawBijOk x t
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.drawBijOk x t
  | .call xs _ _ k => !(xs.contains x) && k.drawBijOk x t
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.drawBijOk x t && k₂.drawBijOk x t
  | .letPat .. | .find .. | .get .. => false

variable {x : Var} {t : S.Ty} {f : S.Fn} {e : Equiv.Perm (S.Car t)}
  (he : (S.dist t).map e = S.dist t)
  (hf : ∀ v, S.interp f [v] = permVal t e v) (hd : permVal t e S.dfltVal = S.dfltVal)

include he hf hd in
/-- **Simulation of the substituted body.** A body accepted by `Body.drawBijOk x t` and its
substitution by `drawSubst x f` simulate each other from a memory and the memory with the array
of `x` mapped by `e⁻¹`. -/
theorem Body.sim_drawBij (ι : IdxEnv) : ∀ (b : Body S (ImpSig.empty S)), b.drawBijOk x t = true →
    ∀ s : HSt S, Sim ρ (mapArr x (permVal t e.symm)) id (b.lower ρ ι)
      ((b.subst (drawSubst x f) .idx).lower ρ ι) s (mapArr x (permVal t e.symm) s.1, s.2)
  | .ret ms n, _, s => sim_read (Exp.evalList_drawSubst hf hd s.1 ι ms) (sim_pure _ rfl rfl)
  | .yield, _, s => sim_pure _ rfl rfl
  | .abort _, _, s => sim_event (sim_pure _ rfl rfl)
  | .sample y u k, hb, s => by
    simp only [Body.drawBijOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hb
    by_cases hy : y = x
    · subst y
      have hu : u = t := hb.1.resolve_left (not_not.2 rfl)
      subst u
      refine sim_sample_map ρ e he fun v _ => sim_write ?_
      have h := Body.sim_drawBij ι k hb.2 (s.1.write ι.vals [(x, ⟨t, e v⟩)], s.2)
      rw [mapArr_write_self] at h
      simpa using h
    · refine sim_sample fun v _ => sim_write ?_
      have h := Body.sim_drawBij ι k hb.2 (s.1.write ι.vals [(y, ⟨u, v⟩)], s.2)
      rwa [mapArr_write_ne _ _ _ _ _ _ hy] at h
  | .assign y m k, hb, s => by
    simp only [Body.drawBijOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    refine sim_read (Exp.evalList_drawSubst hf hd s.1 ι [m]) (sim_write ?_)
    have h := Body.sim_drawBij ι k hb.2
      (s.1.write ι.vals [(y, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)], s.2)
    rwa [mapArr_write_ne _ _ _ _ _ _ hb.1] at h
  | .setCell _ m k, hb, s => sim_read (Exp.evalList_drawSubst hf hd s.1 ι [m]) (sim_setCell
      (Body.sim_drawBij ι k hb _))
  | .ite c k₁ k₂, hb, s => by
    simp only [Body.drawBijOk, Bool.and_eq_true] at hb
    refine sim_read (Exp.evalList_drawSubst hf hd s.1 ι [c]) ?_
    split
    · exact Body.sim_drawBij ι k₁ hb.1 s
    · exact Body.sim_drawBij ι k₂ hb.2 s
  | .event _ ms k, hb, s => sim_read (Exp.evalList_drawSubst hf hd s.1 ι ms)
      (sim_event (Body.sim_drawBij ι k hb _))
  | .insert _ ms k, hb, s => sim_read (Exp.evalList_drawSubst hf hd s.1 ι ms)
      (sim_insert (Body.sim_drawBij ι k hb _))
  | .call _ q _ _, _, _ => by cases q
  | .hybrid i n b₁ b₀, hb, s => by
    simp only [Body.drawBijOk, Bool.and_eq_true] at hb
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_drawBij ι b₁ hb.1 s
    · exact Body.sim_drawBij ι b₀ hb.2 s
  | .letPat .., hb, _ | .find .., hb, _ | .get .., hb, _ => by simp [Body.drawBijOk] at hb

end Sim

/-! ## The pass -/

/-- The side condition of `drawBij` on a declaration: its arguments are not `x`, its body passes
`Body.drawBijOk x t`, and no term of its guard reads `x`. -/
def drawBijDeclOk (x : Var) (t : S.Ty) (xs : List (Var × S.Ty)) (b : Body S Imp)
    (g : List (Exp S)) : Bool :=
  xs.all (fun xt => xt.1 != x) && b.drawBijOk x t && g.all fun c => !c.occurs x

/-- **The change of variables in the draws of `x`.** When the first activation does not draw `x`
and every declaration passes `drawBijDeclOk x t`, the package with `f(x[ĩ])` substituted for
every read `x[ĩ]`. -/
def drawBij (x : Var) (t : S.Ty) (f : S.Fn) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.init.all (fun xt => xt.1 != x) && P.allDecl (drawBijDeclOk x t) then
    some (P.mapBody (Body.subst (drawSubst x f) .idx))
  else none

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I) {x : Var} {t : S.Ty} {f : S.Fn}
  {e : Equiv.Perm (S.Car t)} (he : (S.dist t).map e = S.dist t)
  (hf : ∀ v, S.interp f [v] = permVal t e v) (hd : permVal t e S.dfltVal = S.dfltVal)

/-- `mapArr` keeps the initial memory of a package. -/
theorem mapArr_initMem (g : Val S → Val S) (P : Pkg S Imp I) :
    mapArr x g P.initMem = P.initMem := by
  simp only [mapArr, Pkg.initMem]
  congr 1
  funext y
  split <;> rfl

/-- A guard of a game accepted by `drawBij` holds equally at a memory and at its image under
`mapArr`. -/
theorem drawBij_guardOk (g : Val S → Val S) (G : Game S I)
    (hall : G.allDecl (drawBijDeclOk x t) = true) (st : DenSt S) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) :
    G.guardOk ρ (mapArr x g st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs := by
  unfold Pkg.guardOk
  rcases hgd : G.guard? ρ st.avail o ĩ with _ | ⟨ι, gd⟩
  · rfl
  · obtain ⟨xs, b, hdc⟩ := Pkg.allDecl_guard? ρ _ G hall hgd
    simp only [drawBijDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hdc
    dsimp only
    unfold Mem.guardHolds
    refine list_all_congr _ _ _ fun c hc => ?_
    rw [Exp.eval_congr
      (e := (((mapArr x g st.mem).erase (G.init.map Prod.fst)).write ι.vals
        (G.argBinds ρ st.avail o ĩ vs)).env ι)
      (e' := ((st.mem.erase (G.init.map Prod.fst)).write ι.vals
        (G.argBinds ρ st.avail o ĩ vs)).env ι)
      rfl (by simp only [Mem.env, Mem.write_cell]; rfl) c fun y hy =>
        Mem.env_congr ι (Mem.write_arr_congr_at _ _ _ _ _ ?_)]
    have hyx : y ≠ x := by
      rintro rfl
      rw [hdc.2 c hc] at hy
      cases hy
    by_cases hyi : y ∈ G.init.map Prod.fst <;> simp [Mem.erase, mapArr, hyi, hyx]

include he hf hd in
/-- The call programs of a game accepted by `drawBij` and of the substituted game simulate each
other from a memory and its image under `mapArr`. -/
theorem drawBij_callProg (G : Game S I) (hinit : G.init.all (fun xt => xt.1 != x) = true)
    (hall : G.allDecl (drawBijDeclOk x t) = true) (st : DenSt S) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S (ImpSig.empty S))
    (hi : G.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    Sim ρ (mapArr x (permVal t e.symm)) id (G.callProg ρ st.started ι xs vs b)
      (G.callProg ρ st.started ι xs vs (b.subst (drawSubst x f) .idx)) (st.mem, [])
      (mapArr x (permVal t e.symm) st.mem, []) := by
  obtain ⟨g, hdc⟩ := Pkg.allDecl_inst? ρ _ G hall hi
  simp only [drawBijDeclOk, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at hdc
  have hbs : ∀ bv ∈ (xs.map Prod.fst).zip vs, bv.1 ≠ x := fun bv hbv => by
    obtain ⟨xt, hxt, hx⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
    rw [← hx]
    exact hdc.1.1 xt hxt
  have hcall : ∀ ML : Mem S, ∀ ev,
      Sim ρ (mapArr x (permVal t e.symm)) id
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs))
          fun _ => (b.subst (drawSubst x f) .idx).lower ρ ι)
        (ML, ev) (mapArr x (permVal t e.symm) ML, ev) := by
    intro ML ev
    refine sim_write ?_
    rw [← mapArr_write_of_not_mem x _ ι.vals _ ML hbs]
    exact Body.sim_drawBij ρ he hf hd ι b hdc.1.2 _
  unfold Pkg.callProg
  cases st.started
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Pkg.initProg
    exact sim_initFold (G.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
      (Rel := fun ML MR => MR = mapArr x (permVal t e.symm) ML)
      (fun ML MR y v hy hr => by
        rw [hr, mapArr_write_ne x _ ML [] y v (by
          obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hy
          simpa using (List.all_eq_true.1 hinit) xt hxt)])
      (fun ML MR ev hr _ => by
        rw [hr]
        exact hcall ML ev)
      G.init st.mem _ [] (fun xt hxt => List.mem_map_of_mem hxt) rfl
      (Prog.safe_true _ _ _)
  · simp only [↓reduceIte]
    exact hcall st.mem []

include he hf hd in
/-- **Soundness of the change of variables.** A game and the game `drawBij x t f` returns are
indistinguishable with bound `0`, when the distribution of `t` is kept by the permutation `e`,
`f` is interpreted as `e` at the values of type `t` and as the identity at the others, and `e`
fixes the default value. -/
theorem drawBij_sound {G G' : Game S I} (h : drawBij x t f G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  simp only [drawBij, Bool.and_eq_true] at h
  split_ifs at h with hc
  cases h
  exact Pkg.realizes_mapBody ρ enc G _ (mapArr x (permVal t e.symm)) (fun _ => True) trivial
    (mapArr_initMem _ G) (fun st _ o ĩ vs => drawBij_guardOk ρ _ G hc.2 st o ĩ vs)
    (fun _ _ _ _ _ _ _ => trivial)
    fun st o i a ι xs b _ hi => drawBij_callProg ρ he hf hd G hc.1 hc.2 st o _ _ ι xs b hi

end Sound

end CatCrypt.GameLang

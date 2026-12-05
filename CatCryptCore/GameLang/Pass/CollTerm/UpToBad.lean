/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm.Defs

/-!
# Collision terms: identical until bad on the memory

Identical until bad for a package and the package with its bodies mapped, at an event of the
memory (`Pkg.realizes_sysOver_mapBody_upToBadAt`, `Pkg.realizes_sysOver_mapBody_upToBadMem`), and
the runs of a body and of its `mapTest` that are equal up to an event on the memory
(`GateEq`, `Body.gateEq_mapTest`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Identical until bad on the memory -/

section UpToBadMem

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)
  (L : Mem S → Bool)

/-- An outcome of a run against an oracle, `none` when its final memory satisfies `L`. -/
noncomputable def gateMem {α σ : Type} (r : (α × HSt S) × σ) : Option ((α × HSt S) × σ) :=
  if L r.1.2.1 then none else some r

/-- **Runs with equal images.** From every handler state and every state of the oracle, the runs
of `pL` and `pR` against `O` have the same image under `F`. -/
def RunMapEq {τ β α : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (F : (α × HSt S) × τ → β)
    (pL pR : Prog S Imp α) : Prop :=
  ∀ s u, (OracleAdv.run O (Prog.run (memH ρ) pL s) u).map F =
    (OracleAdv.run O (Prog.run (memH ρ) pR s) u).map F

/-- Runs with equal images at an effect followed by continuations with equal images. -/
theorem runMapEq_liftBind {τ β α : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))
    (F : (α × HSt S) × τ → β) (op : CvOp S Imp) {kL kR : op.Res → Prog S Imp α}
    (h : ∀ r, RunMapEq ρ O F (kL r) (kR r)) :
    RunMapEq ρ O F (.liftBind op kL) (.liftBind op kR) := by
  intro s u
  rw [run_prog_liftBind, run_prog_liftBind, PMF.map_bind, PMF.map_bind]
  congr 1
  funext x
  exact h x.1.1 x.1.2 x.2

/-- Runs with equal images of a common prefix followed by continuations with equal images. -/
theorem runMapEq_bind {τ β α γ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))
    (F : (α × HSt S) × τ → β) (p : Prog S Imp γ) {f g : γ → Prog S Imp α}
    (h : ∀ a, RunMapEq ρ O F (f a) (g a)) :
    RunMapEq ρ O F (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) := by
  induction p with
  | pure a => exact h a
  | liftBind op k ih => exact runMapEq_liftBind ρ O F op ih

/-- Distributions with equal images under `gateMem L` have equal images under a map that factors
through `gateMem L`. -/
theorem map_eq_of_gateMem {α σ β : Type} {p₁ p₂ : PMF ((α × HSt S) × σ)}
    (F : (α × HSt S) × σ → β) (F' : Option ((α × HSt S) × σ) → β)
    (hF : ∀ x, F x = F' (gateMem L x)) (h : p₁.map (gateMem L) = p₂.map (gateMem L)) :
    p₁.map F = p₂.map F := by
  have e : F = F' ∘ gateMem L := funext hF
  rw [e, ← PMF.map_comp, ← PMF.map_comp, h]

/-- **The step programs up to an event of the state.** `B` is an event of the state of the
denotation that, after a call, is `L` at the memory; `G` is a condition on the state. When the
call programs of `P.mapBody T₁` and `P.mapBody T₂` have, from every state satisfying `G`, equal
images under `gateMem L` against `O`, the two step programs have, from a configuration satisfying
`G`, the same distribution of outcomes whose state is outside `B`. -/
theorem Pkg.prot_step_gateAt (B : DenSt S → Bool)
    (hB : ∀ (st : DenSt S) (ι : IdxEnv) (s? : Option Site) (m : Mem S),
      B (st.after ι s? m) = L m)
    (G : DenSt S → Prop) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (P : Pkg S Imp I)
    (T₁ T₂ : Body S Imp → Body S Imp)
    (hagree : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b u,
      G st → P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      (OracleAdv.run O (Prog.run (memH ρ)
          ((P.mapBody T₁).callProg ρ st.started ι xs (enc.arg o a) (T₁ b)) (st.mem, [])) u).map
          (gateMem L) =
        (OracleAdv.run O (Prog.run (memH ρ)
          ((P.mapBody T₂).callProg ρ st.started ι xs (enc.arg o a) (T₂ b)) (st.mem, [])) u).map
          (gateMem L))
    (c : CvConf ((P.mapBody T₁).den ρ enc).skel) (a : CvCall I) (u : τ) (hc : G c.st) :
    (OracleAdv.run O (((P.mapBody T₁).den ρ enc).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel => B c.st) =
      (OracleAdv.run O ((P.denWithBody ρ enc T₁ T₂).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel => B c.st) := by
  by_cases hb : ((P.mapBody T₁).den ρ enc).skel.blocked c a = true
  · rw [CvCtx.prot_step_blocked _ c a hb,
      CvCtx.prot_step_blocked (P.denWithBody ρ enc T₁ T₂) c a hb]
  have hb' : ((P.mapBody T₁).den ρ enc).skel.blocked c a = false := by simpa using hb
  rw [CvCtx.run_prot_step_unblocked O _ c a hb' u,
    CvCtx.run_prot_step_unblocked O (P.denWithBody ρ enc T₁ T₂) c a hb' u, PMF.map_comp,
    PMF.map_comp]
  cases hi : P.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) with
  | none =>
    have hB' : ∀ T : Body S Imp → Body S Imp,
        ((P.mapBody T).den ρ enc).body c.st a.1 a.2.1 a.2.2 = .ret (c.st, .yield, []) :=
      fun T => by
      simp only [Pkg.den, Pkg.inst?_mapBody, hi, Option.map_none]
    change PMF.map _ (OracleAdv.run O (((P.mapBody T₁).den ρ enc).body c.st a.1 a.2.1 a.2.2) u) =
      PMF.map _ (OracleAdv.run O (((P.mapBody T₂).den ρ enc).body c.st a.1 a.2.1 a.2.2) u)
    rw [hB', hB']
    rfl
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    have hB' : ∀ T : Body S Imp → Body S Imp,
        ((P.mapBody T).den ρ enc).body c.st a.1 a.2.1 a.2.2 =
        (Prog.run (memH ρ) ((P.mapBody T).callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) (T b))
          (c.st.mem, [])).bind fun r => .ret (c.st.after ι r.1.2 r.2.1, r.1.1.map (enc.res a.1),
            r.2.2.map fun ev => enc.ev ev.1 ev.2) := fun T => by
      simp only [Pkg.den, Pkg.inst?_mapBody, hi, Option.map_some]
    change PMF.map _ (OracleAdv.run O (((P.mapBody T₁).den ρ enc).body c.st a.1 a.2.1 a.2.2) u) =
      PMF.map _ (OracleAdv.run O (((P.mapBody T₂).den ρ enc).body c.st a.1 a.2.1 a.2.2) u)
    rw [hB', hB']
    erw [run_bind_ret, run_bind_ret, PMF.map_comp]
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    refine map_eq_of_gateMem L _ (fun o => o.map fun w =>
        (((P.mapBody T₁).den ρ enc).skel.ans c a (c.st.after ι w.1.1.2 w.1.2.1,
          w.1.1.1.map (enc.res a.1), w.1.2.2.map fun ev => enc.ev ev.1 ev.2), w.2))
      (fun w => ?_) (hagree c.st a.1 a.2.1 a.2.2 ι xs b u hc hi)
    have hBw : B (c.st.after ι w.1.1.2 w.1.2.1) = L w.1.2.1 := hB c.st ι w.1.1.2 w.1.2.1
    simp only [Function.comp_apply, gateBad, gateMem]
    by_cases hw : L w.1.2.1 = true
    · simp [hw, CvGame.ans, CvGame.next, hBw.trans hw]
    · simp [hw, CvGame.ans, CvGame.next, hBw.trans (Bool.not_eq_true _ ▸ hw)]

/-- **Identical until bad at an event of the state, over imports.** A package and the package
with its bodies mapped by `T`, whose call programs have, against every oracle of `K` and from
every state outside `B`, equal images under `gateMem L`, realize each other over `K` with bound
the probability that the run of the package reaches a configuration whose state satisfies `B`. -/
theorem Pkg.realizes_sysOver_mapBody_upToBadAt (B : DenSt S → Bool)
    (hB : ∀ (st : DenSt S) (ι : IdxEnv) (s? : Option Site) (m : Mem S),
      B (st.after ι s? m) = L m)
    (P : Pkg S Imp I) (T : Body S Imp → Body S Imp) (K : KeyedGame Imp.Q Imp.A)
    (hagree : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b u,
      B st = false → P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])) u).map (gateMem L) =
        (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          ((P.mapBody T).callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, [])) u).map
          (gateMem L)) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K)
      fun _ Z => prBad (P.sysOver ρ enc K) (fun x => B x.2.1.st) Z := by
  have h1 : Realizes ((P.mapBody id).sysOver ρ enc K) ((P.denWithBody ρ enc id T).prot.sys K)
      fun _ Z => prBad ((P.mapBody id).sysOver ρ enc K) (fun x => B x.2.1.st) Z :=
    OProt.realizes_sys_upToBad ((P.mapBody id).den ρ enc).prot
    (P.denWithBody ρ enc id T).prot rfl K
    (fun c : CvConf ((P.mapBody id).den ρ enc).skel => B c.st)
    fun k t σ a hb => Pkg.prot_step_gateAt ρ enc L B hB (fun st => B st = false) (K.oracle k) P
      id T (fun st o i a ι xs b u hst hi => hagree k st o i a ι xs b u hst hi) t a σ hb
  rw [Pkg.denWithBody_eq, Pkg.mapBody_id] at h1
  exact h1

/-- **The step programs up to configurations bad on the memory.** When the call programs of
`P.mapBody T₁` and `P.mapBody T₂` have equal images under `gateMem L` against `O`, the step
programs of the protocol of the context of `P.mapBody T₁` and of its context with the bodies of
`P.mapBody T₂` have the same distribution of outcomes whose configuration is started with its
memory outside `L`. -/
theorem Pkg.prot_step_gateMem {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (P : Pkg S Imp I)
    (T₁ T₂ : Body S Imp → Body S Imp)
    (hagree : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b u,
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      (OracleAdv.run O (Prog.run (memH ρ)
          ((P.mapBody T₁).callProg ρ st.started ι xs (enc.arg o a) (T₁ b)) (st.mem, [])) u).map
          (gateMem L) =
        (OracleAdv.run O (Prog.run (memH ρ)
          ((P.mapBody T₂).callProg ρ st.started ι xs (enc.arg o a) (T₂ b)) (st.mem, [])) u).map
          (gateMem L))
    (c : CvConf ((P.mapBody T₁).den ρ enc).skel) (a : CvCall I) (u : τ) :
    (OracleAdv.run O (((P.mapBody T₁).den ρ enc).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel => c.st.started && L c.st.mem) =
      (OracleAdv.run O ((P.denWithBody ρ enc T₁ T₂).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel => c.st.started && L c.st.mem) :=
  Pkg.prot_step_gateAt ρ enc L (fun st => st.started && L st.mem)
    (fun _ _ _ _ => by simp [DenSt.after]) (fun _ => True) O P T₁ T₂
    (fun st o i a ι xs b u _ hi => hagree st o i a ι xs b u hi) c a u trivial

/-- **Identical until bad on the memory, over imports.** A package and the package with its
bodies mapped by `T`, whose call programs have, against every oracle of `K`, equal images under
`gateMem L`, realize each other over `K` with bound the probability that the run of the package
reaches a started configuration whose memory satisfies `L`. -/
theorem Pkg.realizes_sysOver_mapBody_upToBadMem (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (K : KeyedGame Imp.Q Imp.A)
    (hagree : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b u,
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])) u).map (gateMem L) =
        (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          ((P.mapBody T).callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, [])) u).map
          (gateMem L)) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K)
      fun _ Z => prBad (P.sysOver ρ enc K) (fun x => x.2.1.st.started && L x.2.1.st.mem) Z :=
  Pkg.realizes_sysOver_mapBody_upToBadAt ρ enc L (fun st => st.started && L st.mem)
    (fun _ _ _ _ => by simp [DenSt.after]) P T K
    (fun k st o i a ι xs b u _ hi => hagree k st o i a ι xs b u hi)

end UpToBadMem

/-! ## Equal runs up to an event on the memory -/

/-- No variable of the list `l` is in `X`. -/
def noX (X l : List Var) : Bool := l.all fun z => !X.contains z

/-- `noX` as membership. -/
theorem noX_iff {X l : List Var} : noX X l = true ↔ ∀ z ∈ l, z ∉ X := by
  simp [noX]

/-- A program writes no array of `X` along its runs from `s`. -/
def SafeX (ρ : ParamVal) {Imp : ImpSig S} (X : List Var) {α : Type} (p : Prog S Imp α)
    (s : HSt S) : Prop :=
  ∀ y ∈ X, Prog.Safe (memH ρ) (fun op _ => op.NoWr y) (fun _ _ => True) p s

/-- A distribution whose outcomes all have their memory in `L` has the image `none` under
`gateMem L`. -/
theorem map_gateMem_eq_none {β σ : Type} {L : Mem S → Bool} (p : PMF ((β × HSt S) × σ))
    (h : ∀ x ∈ p.support, L x.1.2.1 = true) : p.map (gateMem L) = PMF.pure none := by
  rw [← PMF.bind_pure_comp,
    pmf_bind_congr_on_support p (g := fun _ => PMF.pure none) fun x hx => by
      simp [gateMem, h x hx]]
  exact PMF.bind_const _ _

section GateCheck

variable {Imp : ImpSig S}

/-- The continuation of a body after the draws of `xs` in order at its head, `none` when it does
not start with them. -/
def Body.afterDraws : List (Var × S.Ty) → Body S Imp → Option (Body S Imp)
  | [], b => some b
  | (x, t) :: xs, .sample y u k => if x = y ∧ t = u then Body.afterDraws xs k else none
  | _ :: _, _ => none

/-- **A suffix of the draws followed by a body defining no variable of `X`.** -/
def Body.drawTailOk (X : List Var) : Body S Imp → Bool
  | .sample y _ k => (X.contains y && Body.drawTailOk X k) || (!X.contains y && noX X k.defs)
  | b => noX X b.defs

mutual

/-- **The check of an indexed law on a body.** The variables `X` of the draws `xs` are defined
only by the draws of `xs` in order, after which the body defines none of them, and are bound by
no other instruction. -/
def Body.lawIdxOk (X : List Var) (xs : List (Var × S.Ty)) : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample y u k =>
    if X.contains y then ((Body.afterDraws xs (.sample y u k)).map fun k' => noX X k'.defs).getD
      false
    else Body.lawIdxOk X xs k
  | .assign z _ k => !X.contains z && Body.lawIdxOk X xs k
  | .letPat p _ k₁ k₂ => noX X p.vars && Body.lawIdxOk X xs k₁ && Body.lawIdxOk X xs k₂
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => Body.lawIdxOk X xs k
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => Body.lawIdxOk X xs k₁ && Body.lawIdxOk X xs k₂
  | .find bs k => Branches.lawIdxOk X xs bs && Body.lawIdxOk X xs k
  | .get _ ps _ k₁ k₂ =>
    noX X (Pat.varsList ps) && Body.lawIdxOk X xs k₁ && Body.lawIdxOk X xs k₂
  | .call ys _ _ k => noX X ys && Body.lawIdxOk X xs k

/-- `Body.lawIdxOk` on the branches of a `find`, whose index variables are not in `X`. -/
def Branches.lawIdxOk (X : List Var) (xs : List (Var × S.Ty)) : Branches S Imp → Bool
  | .nil => true
  | .cons us _ _ k rest =>
    noX X (us.map Prod.fst) && Body.lawIdxOk X xs k && Branches.lawIdxOk X xs rest

end

variable {X : List Var} {xs : List (Var × S.Ty)}

/-- A body defining no variable of `X` is a suffix of draws followed by such a body. -/
theorem Body.drawTailOk_of_free {b : Body S Imp} (h : noX X b.defs = true) :
    b.drawTailOk X = true := by
  cases b <;> simp_all [Body.drawTailOk, Body.defs, noX]

mutual

/-- A body defining no variable of `X` passes the check of a law over `X`. -/
theorem Body.lawIdxOk_of_free : ∀ b : Body S Imp, noX X b.defs = true → b.lawIdxOk X xs = true
  | .ret .., _ | .yield, _ | .abort _, _ => by simp [Body.lawIdxOk]
  | .sample y u k, h => by
    simp only [Body.defs, noX, List.all_cons, Bool.and_eq_true] at h
    have hy : X.contains y = false := by simpa using h.1
    simp only [Body.lawIdxOk, hy, Bool.false_eq_true, ↓reduceIte]
    exact Body.lawIdxOk_of_free k h.2
  | .assign z m k, h => by
    simp only [Body.defs, noX, List.all_cons, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨h.1, Body.lawIdxOk_of_free k h.2⟩
  | .letPat p m k₁ k₂, h => by
    simp only [Body.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨⟨h.1.1, Body.lawIdxOk_of_free k₁ h.1.2⟩, Body.lawIdxOk_of_free k₂ h.2⟩
  | .setCell _ _ k, h => by
    simp only [Body.defs] at h; simp only [Body.lawIdxOk]; exact Body.lawIdxOk_of_free k h
  | .event _ _ k, h => by
    simp only [Body.defs] at h; simp only [Body.lawIdxOk]; exact Body.lawIdxOk_of_free k h
  | .insert _ _ k, h => by
    simp only [Body.defs] at h; simp only [Body.lawIdxOk]; exact Body.lawIdxOk_of_free k h
  | .ite _ k₁ k₂, h => by
    simp only [Body.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨Body.lawIdxOk_of_free k₁ h.1, Body.lawIdxOk_of_free k₂ h.2⟩
  | .hybrid _ _ k₁ k₂, h => by
    simp only [Body.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨Body.lawIdxOk_of_free k₁ h.1, Body.lawIdxOk_of_free k₂ h.2⟩
  | .find bs k, h => by
    simp only [Body.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨Branches.lawIdxOk_of_free bs h.1, Body.lawIdxOk_of_free k h.2⟩
  | .get _ ps _ k₁ k₂, h => by
    simp only [Body.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨⟨h.1.1, Body.lawIdxOk_of_free k₁ h.1.2⟩, Body.lawIdxOk_of_free k₂ h.2⟩
  | .call ys _ _ k, h => by
    simp only [Body.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Body.lawIdxOk, Bool.and_eq_true]
    exact ⟨h.1, Body.lawIdxOk_of_free k h.2⟩

/-- `Body.lawIdxOk_of_free` on the branches of a `find`. -/
theorem Branches.lawIdxOk_of_free : ∀ bs : Branches S Imp, noX X bs.defs = true →
    Branches.lawIdxOk X xs bs = true
  | .nil, _ => rfl
  | .cons us _ _ k rest, h => by
    simp only [Branches.defs, noX, List.all_append, Bool.and_eq_true] at h
    simp only [Branches.lawIdxOk, Bool.and_eq_true]
    exact ⟨⟨h.1.1, Body.lawIdxOk_of_free k h.1.2⟩, Branches.lawIdxOk_of_free rest h.2⟩

end

/-- A body that is the draws of `l`, all in `X`, followed by a body defining no variable of
`X`, is a suffix of draws followed by such a body. -/
theorem Body.drawTailOk_of_afterDraws : ∀ (l : List (Var × S.Ty)) (k k' : Body S Imp),
    (∀ z ∈ l, X.contains z.1 = true) → Body.afterDraws l k = some k' → noX X k'.defs = true →
    k.drawTailOk X = true
  | [], k, k', _, h, hf => by
    simp only [Body.afterDraws, Option.some.injEq] at h
    subst h
    exact Body.drawTailOk_of_free hf
  | (x, t) :: l, k, k', hl, h, hf => by
    cases k with
    | sample y u k₂ =>
      simp only [Body.afterDraws] at h
      split_ifs at h with hxy
      obtain ⟨rfl, rfl⟩ := hxy
      have hx : X.contains x = true := hl (x, t) (by simp)
      simp only [Body.drawTailOk, hx, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.or_false]
      exact Body.drawTailOk_of_afterDraws l k₂ k' (fun z hz => hl z (by simp [hz])) h hf
    | _ => simp [Body.afterDraws] at h

/-- The check of a body drawing a variable of `X` at its head: the rest is a suffix of draws
followed by a body defining no variable of `X`. -/
theorem Body.drawTailOk_of_lawIdxOk {y : Var} {u : S.Ty} {k : Body S Imp}
    (hxs : ∀ z ∈ xs, X.contains z.1 = true) (hy : X.contains y = true)
    (h : (Body.sample y u k).lawIdxOk X xs = true) : k.drawTailOk X = true := by
  simp only [Body.lawIdxOk, hy, ↓reduceIte] at h
  obtain ⟨k', hk', hf⟩ : ∃ k', Body.afterDraws xs (.sample y u k) = some k' ∧
      noX X k'.defs = true := by
    cases h' : Body.afterDraws xs (.sample y u k) <;> simp_all
  have := Body.drawTailOk_of_afterDraws xs _ k' hxs hk' hf
  grind [Body.drawTailOk]

/-- The index variables of the branches of a `find` passing the check are not in `X`. -/
theorem Branches.vars_noX : ∀ (bs : Branches S Imp) (j : ℕ),
    Branches.lawIdxOk X xs bs = true → noX X ((bs.vars j).map Prod.fst) = true
  | .nil, j, _ => by simp [Branches.vars, Branches.query, noX]
  | .cons us _ _ _ _, 0, h => by
    simp only [Branches.lawIdxOk, Bool.and_eq_true] at h
    simpa [Branches.vars, Branches.query] using h.1.1
  | .cons _ _ _ _ rest, j + 1, h => by
    simp only [Branches.lawIdxOk, Bool.and_eq_true] at h
    have := Branches.vars_noX rest j h.2
    simpa [Branches.vars, Branches.query] using this

end GateCheck

section Gate

variable {Imp : ImpSig S} (ρ : ParamVal) (L : Mem S → Bool) {α : Type}

/-- **Runs with equal images under the gate of `L`** from the state `s`, against every oracle. -/
def GateEq (pL pR : Prog S Imp α) (s : HSt S) : Prop :=
  ∀ (τ : Type) (O : τ → Imp.Q → PMF (Imp.A × τ)) (u : τ),
    (OracleAdv.run O (Prog.run (memH ρ) pL s) u).map (gateMem L) =
      (OracleAdv.run O (Prog.run (memH ρ) pR s) u).map (gateMem L)

variable {ρ L}

/-- A common effect followed by continuations with equal images from its outcomes. -/
theorem GateEq.liftBind (op : CvOp S Imp) {kL kR : op.Res → Prog S Imp α} {s : HSt S}
    (h : ∀ r, (memH ρ op s).Returns r → GateEq ρ L (kL r.1) (kR r.1) r.2) :
    GateEq ρ L (.liftBind op kL) (.liftBind op kR) s := by
  intro τ O u
  rw [run_prog_liftBind, run_prog_liftBind, PMF.map_bind, PMF.map_bind]
  refine pmf_bind_congr_on_support _ fun x hx => ?_
  exact h x.1 (OracleAdv.returns_of_mem_support_run _ _ _ x hx) τ O x.2

/-- Reads with equal values followed by continuations with equal images. -/
theorem GateEq.read {msL msR : List (Exp S)} {ι' : IdxEnv} {kL kR : List (Val S) → Prog S Imp α}
    {s : HSt S} (hv : Exp.evalList (s.1.env ι') msL = Exp.evalList (s.1.env ι') msR)
    (h : ∀ vs, GateEq ρ L (kL vs) (kR vs) s) :
    GateEq ρ L (.liftBind (CvOp.read msL ι') kL) (.liftBind (CvOp.read msR ι') kR) s := by
  intro τ O u
  change (OracleAdv.run O (Prog.run (memH ρ) (kL (Exp.evalList (s.1.env ι') msL)) s) u).map _ =
    (OracleAdv.run O (Prog.run (memH ρ) (kR (Exp.evalList (s.1.env ι') msR)) s) u).map _
  rw [hv]
  exact h _ τ O u

variable {X : List Var}

/-- A common effect writing no array of `X`, from a state off an event that depends on the
arrays of `X` only, followed by continuations with equal images from its outcomes off the
event. -/
theorem GateEq.liftBind_off (hc : ∀ m m' : Mem S, (∀ y ∈ X, m.arr y = m'.arr y) → L m = L m')
    (op : CvOp S Imp) {kL kR : op.Res → Prog S Imp α} {s : HSt S} (hop : ∀ y ∈ X, op.NoWr y)
    (hs : L s.1 = false)
    (h : ∀ r, (memH ρ op s).Returns r → L r.2.1 = false → GateEq ρ L (kL r.1) (kR r.1) r.2) :
    GateEq ρ L (.liftBind op kL) (.liftBind op kR) s :=
  GateEq.liftBind op fun r hret => h r hret (by
    rw [hc r.2.1 s.1 fun y hy => memH_arr_noWr ρ y hret (hop y hy), hs])

/-- On an event that depends on the arrays of `X` only, runs writing no array of `X` both end
on it. -/
theorem GateEq.of_L (hc : ∀ m m' : Mem S, (∀ y ∈ X, m.arr y = m'.arr y) → L m = L m')
    {pL pR : Prog S Imp α} {s : HSt S} (hL : L s.1 = true)
    (hsL : SafeX ρ X pL s) (hsR : SafeX ρ X pR s) : GateEq ρ L pL pR s := by
  intro τ O u
  have hkeep : ∀ p : Prog S Imp α, SafeX ρ X p s →
      ∀ x ∈ (OracleAdv.run O (Prog.run (memH ρ) p s) u).support, L x.1.2.1 = true :=
    fun p hp x hx => by
    have hret := OracleAdv.returns_of_mem_support_run _ _ _ x hx
    rw [← hL]
    exact hc _ _ fun y hy => Prog.run_arr_noWr ρ y p s (hp y hy) hret
  rw [map_gateMem_eq_none _ (hkeep _ hsL), map_gateMem_eq_none _ (hkeep _ hsR)]

/-- Writes of variables outside `X` write no array of `X`. -/
theorem noWr_write {w : List ℕ} {bs : List (Var × Val S)} {l : List Var} (hl : noX X l = true)
    (h : ∀ b ∈ bs, b.1 ∈ l) : ∀ y ∈ X, (CvOp.write w bs : CvOp S Imp).NoWr y :=
  fun _ hy b hb e => noX_iff.1 hl b.1 (h b hb) (e ▸ hy)

/-- A body defining no variable of `X` writes no array of `X`. -/
theorem safeX_lower {ι : IdxEnv} {b : Body S Imp} (hb : noX X b.defs = true) (s : HSt S) :
    SafeX ρ X (b.lower ρ ι) s := by
  intro y hy
  refine Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
    (Body.lower_writes ρ ι b.defs b (fun _ h => h) s)
  cases op
  case write w bs => exact fun bv hbv e => noX_iff.1 hb _ (hw.2 bv hbv) (by rw [e]; exact hy)
  all_goals trivial

/-- A prefix writing no array of `X`, from a state off an event that depends on the arrays of
`X` only, followed by continuations with equal images from every state off the event. -/
theorem GateEq.bind_off (hc : ∀ m m' : Mem S, (∀ y ∈ X, m.arr y = m'.arr y) → L m = L m')
    {γ : Type} {f g : γ → Prog S Imp α}
    (hfg : ∀ a s, L s.1 = false → GateEq ρ L (f a) (g a) s) :
    ∀ (p : Prog S Imp γ) (s : HSt S), SafeX ρ X p s → L s.1 = false →
      GateEq ρ L (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) s := by
  intro p
  induction p with
  | pure a => exact fun s _ hs => hfg a s hs
  | liftBind op k ih =>
    exact fun s hp hs => GateEq.liftBind_off hc op (fun y hy => (hp y hy).1) hs
      fun r hret hL => ih r.1 r.2 (fun y hy => (hp y hy).2 r hret) hL

variable {ι : IdxEnv} {xs : List (Var × S.Ty)} {t : Exp S → Bool} {r₀ : Exp S}

/-- A state either is on the event with a body defining no variable of `X`, or is off it with a
body passing the check. -/
theorem good_split {b : Body S Imp} {s : HSt S}
    (hns : b.drawTailOk X = true → noX X b.defs = true)
    (hg : (b.lawIdxOk X xs = true ∧ L s.1 = false) ∨ b.drawTailOk X = true) :
    (L s.1 = true ∧ noX X b.defs = true) ∨ (b.lawIdxOk X xs = true ∧ L s.1 = false) := by
  rcases hg with h | hd
  · exact Or.inr h
  · cases hL : L s.1
    · exact Or.inr ⟨Body.lawIdxOk_of_free _ (hns hd), rfl⟩
    · exact Or.inl ⟨rfl, hns hd⟩

/-- On an event that depends on the arrays of `X` only, a body defining no variable of `X` and
its `mapTest` end on it. -/
theorem GateEq.free (hc : ∀ m m' : Mem S, (∀ y ∈ X, m.arr y = m'.arr y) → L m = L m')
    {b : Body S Imp} {s : HSt S} (hf : noX X b.defs = true) (hL : L s.1 = true) :
    GateEq ρ L (b.lower ρ ι) ((Body.mapTest t r₀ b).lower ρ ι) s :=
  GateEq.of_L hc hL (safeX_lower hf s) (safeX_lower (by rw [Body.defs_mapTest]; exact hf) s)

mutual

/-- **The runs of a body and of its `mapTest` agree up to an event on the memory.** The event `L`
depends on the arrays of `X` only, and off `L` a term passing the test has the value of its
replacement. The runs agree up to `L` from a state off `L` at a body passing the check of `X`,
and from every state at a suffix of the draws of `X` followed by a body defining none of them. -/
theorem Body.gateEq_mapTest
    (hc : ∀ m m' : Mem S, (∀ y ∈ X, m.arr y = m'.arr y) → L m = L m')
    (ht : ∀ (m : Mem S) (ι' : IdxEnv) (e : Exp S), L m = false → t e = true →
      Exp.evalList (m.env ι') [e] = Exp.evalList (m.env ι') [r₀])
    (hxs : ∀ z ∈ xs, X.contains z.1 = true) :
    ∀ (b : Body S Imp) (s : HSt S),
      (b.lawIdxOk X xs = true ∧ L s.1 = false) ∨ b.drawTailOk X = true →
      GateEq ρ L (b.lower ρ ι) ((Body.mapTest t r₀ b).lower ρ ι) s
  | .ret _ _, _, _ => fun _ _ _ => rfl
  | .yield, _, _ => fun _ _ _ => rfl
  | .abort _, _, _ => fun _ _ _ => rfl
  | .sample y u k, s, hg => by
    simp only [Body.mapTest, Body.lower]
    by_cases hy : X.contains y = true
    · have hk : k.drawTailOk X = true := by
        rcases hg with ⟨hok, -⟩ | hd
        · exact Body.drawTailOk_of_lawIdxOk hxs hy hok
        · grind [Body.drawTailOk]
      exact GateEq.liftBind _ fun _ _ => GateEq.liftBind _ fun r _ =>
        Body.gateEq_mapTest hc ht hxs k r.2 (Or.inr hk)
    · simp only [Bool.not_eq_true] at hy
      rcases hg with ⟨hok, hL⟩ | hd
      · simp only [Body.lawIdxOk, hy, Bool.false_eq_true, ↓reduceIte] at hok
        exact GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
          GateEq.liftBind_off hc _ (noWr_write (l := [y]) (by simp [noX]; grind) (by simp)) hL₁
            fun r _ hL₂ => Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok, hL₂⟩)
      · have hk : noX X k.defs = true := by grind [Body.drawTailOk]
        exact GateEq.liftBind _ fun _ _ => GateEq.liftBind _ fun r _ =>
          Body.gateEq_mapTest hc ht hxs k r.2 (Or.inr (Body.drawTailOk_of_free hk))
  | .assign z m k, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      have hw : ∀ (w : List ℕ) (bs : List (Var × Val S)), (∀ b ∈ bs, b.1 ∈ [z]) →
          ∀ y ∈ X, (CvOp.write w bs : CvOp S Imp).NoWr y :=
        fun _ _ h => noWr_write (by simp [noX]; grind) h
      by_cases htm : t m = true
      · simp only [Body.mapTest, htm, ↓reduceIte, Body.lower]
        exact GateEq.read (ht s.1 ι m hL htm) fun vs =>
          GateEq.liftBind_off hc _ (hw _ _ (by simp)) hL
            fun r _ hL₂ => Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok.2, hL₂⟩)
      · simp only [Body.mapTest, htm, Bool.false_eq_true, ↓reduceIte, Body.lower]
        exact GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
          GateEq.liftBind_off hc _ (hw _ _ (by simp)) hL₁ fun r _ hL₂ =>
            Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok.2, hL₂⟩)
  | .letPat p m k₁ k₂, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true] at hok
      simp only [Body.mapTest, Body.lower]
      refine GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
        GateEq.liftBind_off hc _ (fun _ _ => trivial) hL₁ fun r hret hL₂ => ?_
      rcases r with ⟨_ | bs, s'⟩
      · exact Body.gateEq_mapTest hc ht hxs k₂ s' (Or.inl ⟨hok.2, hL₂⟩)
      · have hm := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hret)
        have hv := Pat.matchIn_vars _ p _ bs hm.1.symm
        exact GateEq.liftBind_off hc _
          (noWr_write hok.1.1 fun b hb => hv ▸ List.mem_map_of_mem hb) hL₂
          fun r _ hL₃ => Body.gateEq_mapTest hc ht hxs k₁ r.2 (Or.inl ⟨hok.1.2, hL₃⟩)
  | .setCell _ _ k, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk] at hok
      simp only [Body.mapTest, Body.lower]
      exact GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
        GateEq.liftBind_off hc _ (fun _ _ => trivial) hL₁ fun r _ hL₂ =>
          Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok, hL₂⟩)
  | .event _ _ k, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk] at hok
      simp only [Body.mapTest, Body.lower]
      exact GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
        GateEq.liftBind_off hc _ (fun _ _ => trivial) hL₁ fun r _ hL₂ =>
          Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok, hL₂⟩)
  | .insert _ _ k, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk] at hok
      simp only [Body.mapTest, Body.lower]
      exact GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
        GateEq.liftBind_off hc _ (fun _ _ => trivial) hL₁ fun r _ hL₂ =>
          Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok, hL₂⟩)
  | .ite _ k₁ k₂, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true] at hok
      simp only [Body.mapTest, Body.lower]
      refine GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun r _ hL₁ => ?_
      split_ifs
      · exact Body.gateEq_mapTest hc ht hxs k₁ r.2 (Or.inl ⟨hok.1, hL₁⟩)
      · exact Body.gateEq_mapTest hc ht hxs k₂ r.2 (Or.inl ⟨hok.2, hL₁⟩)
  | .hybrid _ _ k₁ k₂, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true] at hok
      simp only [Body.mapTest, Body.lower]
      split_ifs
      · exact Body.gateEq_mapTest hc ht hxs k₁ s (Or.inl ⟨hok.1, hL⟩)
      · exact Body.gateEq_mapTest hc ht hxs k₂ s (Or.inl ⟨hok.2, hL⟩)
  | .find bs k, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true] at hok
      simp only [Body.mapTest, Body.lower]
      rw [Branches.query_mapTest]
      refine GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun o _ hL₁ => ?_
      rcases o with ⟨_ | jv, s'⟩
      · exact Body.gateEq_mapTest hc ht hxs k s' (Or.inl ⟨hok.2, hL₁⟩)
      · have hv : (Branches.mapTest t r₀ bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_mapTest]
        dsimp only
        rw [hv]
        refine GateEq.liftBind_off hc _ (noWr_write (Branches.vars_noX bs jv.1 hok.1)
          fun b hb => ?_) hL₁ fun r _ hL₂ =>
            Branches.gateEq_mapTest hc ht hxs bs jv.1 r.2 ⟨hok.1, hL₂⟩
        obtain ⟨u, hu, hbu⟩ := mem_findBind hb
        rw [hbu]
        exact List.mem_map_of_mem hu
  | .get _ ps _ k₁ k₂, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true] at hok
      simp only [Body.mapTest, Body.lower]
      refine GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun r hret hL₁ => ?_
      simp only [memH, OracleAdv.returns_rand_iff, OracleAdv.returns_ret_iff] at hret
      obtain ⟨o, ho, rfl⟩ := hret
      rcases o with _ | bs
      · exact Body.gateEq_mapTest hc ht hxs k₂ _ (Or.inl ⟨hok.2, hL₁⟩)
      · obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
        have hv := Pat.matchList_vars _ ps ent bs hm
        exact GateEq.liftBind_off hc _
          (noWr_write hok.1.1 fun b hb => hv ▸ List.mem_map_of_mem hb) hL₁
          fun r _ hL₂ => Body.gateEq_mapTest hc ht hxs k₁ r.2 (Or.inl ⟨hok.1.2, hL₂⟩)
  | .call _ _ _ k, s, hg => by
    rcases good_split (L := L) (hns := fun h => by simpa [Body.drawTailOk] using h) hg with
      ⟨hL, hf⟩ | ⟨hok, hL⟩
    · exact GateEq.free hc hf hL
    · simp only [Body.lawIdxOk, Bool.and_eq_true] at hok
      simp only [Body.mapTest, Body.lower]
      exact GateEq.liftBind_off hc _ (fun _ _ => trivial) hL fun _ _ hL₁ =>
        GateEq.liftBind_off hc _ (fun _ _ => trivial) hL₁ fun _ _ hL₂ =>
          GateEq.liftBind_off hc _ (noWr_write hok.1 fun b hb => (List.of_mem_zip hb).1)
            hL₂ fun r _ hL₃ => Body.gateEq_mapTest hc ht hxs k r.2 (Or.inl ⟨hok.2, hL₃⟩)

/-- `Body.gateEq_mapTest` on the branches of a `find`. -/
theorem Branches.gateEq_mapTest
    (hc : ∀ m m' : Mem S, (∀ y ∈ X, m.arr y = m'.arr y) → L m = L m')
    (ht : ∀ (m : Mem S) (ι' : IdxEnv) (e : Exp S), L m = false → t e = true →
      Exp.evalList (m.env ι') [e] = Exp.evalList (m.env ι') [r₀])
    (hxs : ∀ z ∈ xs, X.contains z.1 = true) :
    ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S),
      Branches.lawIdxOk X xs bs = true ∧ L s.1 = false →
      GateEq ρ L (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.mapTest t r₀ bs) j) s
  | .nil, _, _, _ => fun _ _ _ => rfl
  | .cons _ _ _ k _, 0, s, h => by
    simp only [Branches.lawIdxOk, Bool.and_eq_true] at h
    exact Body.gateEq_mapTest hc ht hxs k s (Or.inl ⟨h.1.1.2, h.2⟩)
  | .cons _ _ _ _ rest, j + 1, s, h => by
    simp only [Branches.lawIdxOk, Bool.and_eq_true] at h
    exact Branches.gateEq_mapTest hc ht hxs rest j s ⟨h.1.2, h.2⟩

end

end Gate

end CatCrypt.GameLang

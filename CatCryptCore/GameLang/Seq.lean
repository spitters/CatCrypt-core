/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Coll
public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.EventFel
public import CatCryptCore.GameLang.Pass.Normalize
public import CatCryptCore.GameLang.Pass.Hybrid
public import CatCryptCore.GameLang.Pass.Simplify
public import CatCryptCore.GameLang.Pass.Swap
public import CatCryptCore.GameLang.Pass.Sim
public import CatCryptCore.GameLang.Pass.LiftIf
public import CatCryptCore.GameLang.Pass.InsertTest
public import CatCryptCore.GameLang.CryptoLoc
public import CatCryptCore.CryptoVerif.Secret

/-!
# The checker of a game sequence

A step of a game sequence is one of the passes of the game language with its arguments; a
sequence is a list of steps. The checker runs the steps from a game and re-checks the
well-formedness of each game it reaches with `Pkg.wfB`. Its soundness theorem bounds the
distance between the first and the last game by the sum of the bounds of the steps.

* `Body.usesParam`, `OSet.usesParam`, `Pkg.usesParam` — whether a parameter occurs in a package:
  as the bound of a `foreach`, the bound of an index variable of a `find`, or the parameter of a
  hybrid.
* `Pkg.den_param`, `Pkg.game_update` — a package does not depend on a parameter that does not
  occur in it: its denotations at valuations that agree outside the parameter are equal.
* `Step` — the passes `removeAssign`, `moveDown`, `simplify`, `insertEvent`, `insertEventFel`,
  `simplifyColl`, `crypto`, `hybrid`, `swap`, `moveUp`, `lazify`, `checkSim`, `exactHop`,
  `saRename`, `moveDownE`, `dropDead`, `insertAssign`, `inlineLocal`, `useVar`, `liftIf`,
  `insertTest` and `cryptoLoc` with their arguments and certificates, and `cert`, a certified
  pass (`PassCert`: a pass with its hypothesis, bound and soundness) defined above this module.
  The step `hybrid` requires that its parameter occurs neither in the game nor in its result. The rules of a `simplify` step are sound
  in the sense `Sd`, a parameter of `Step`, by default at every environment (`Rule.Valid`).
* `Step.pass`, `Step.run` — the pass of a step, and the pass followed by the check of
  well-formedness of its result.
* `Step.Hyp` — the semantic hypothesis of a step at a valuation, an encoding and a game: the
  argument bound of the encoding for `removeAssign`, `exactHop`, `saRename`, `moveDownE`,
  `dropDead`, `insertAssign`, `inlineLocal` and `useVar`, the per-instance probabilities for
  `insertEventFel`, the query bound of the reduction for `simplifyColl`, the hybrid chain for
  `hybrid`, the injectivity of the encoding at the empty index list for `cryptoLoc`, the
  hypothesis of the certified pass for `cert`; `True` for the other steps.
* `Step.bound`, `Step.pass_sound_of`, `Step.sound` — the bound of a step and its soundness, at
  every soundness of rules from the soundness of its `simplify` steps.
* `Seq.run`, `Seq.Hyp`, `Seq.bound`, `Seq.sound` — the same for a list of steps, with the
  bounds summed along the sequence through `Realizes.trans`.
* `Seq.event` — an event bound of the last game and the bound of the sequence bound the event in
  the first game (`CvEventBound.transport`).
* `Seq.secret` — two sequences from the games with a secret bit `false` and `true` to one game
  prove the secrecy of the bit at the sum of their bounds (`CvSecretBit.of_chain`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## Parameters a package does not read -/

section Param

variable {Imp : ImpSig S}

mutual

/-- Whether the parameter `k` occurs in a body: as the parameter of a hybrid, or as the bound of
an index variable of a `find`. -/
def Body.usesParam (k : ParamId) : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => false
  | .sample _ _ b | .assign _ _ b | .setCell _ _ b | .event _ _ b | .insert _ _ b
  | .call _ _ _ b => b.usesParam k
  | .letPat _ _ b₁ b₂ | .ite _ b₁ b₂ | .get _ _ _ b₁ b₂ => b₁.usesParam k || b₂.usesParam k
  | .find bs b => Branches.usesParam k bs || b.usesParam k
  | .hybrid _ n b₁ b₀ => n == k || b₁.usesParam k || b₀.usesParam k

/-- `Body.usesParam` in the branches of a `find`, with the bounds of their index variables. -/
def Branches.usesParam (k : ParamId) : Branches S Imp → Bool
  | .nil => false
  | .cons us _ _ b rest => us.any (·.2 == k) || b.usesParam k || Branches.usesParam k rest

end

/-- Whether the parameter `k` occurs in an oracle set: as the bound of a `foreach` or in a
body. -/
def OSet.usesParam (k : ParamId) : OSet S Imp I → Bool
  | .nil => false
  | .par Q₁ Q₂ => Q₁.usesParam k || Q₂.usesParam k
  | .repl _ n Q => n == k || Q.usesParam k
  | .decl _ _ b _ => b.usesParam k

/-- Whether the parameter `k` occurs in the initial oracle set or in the oracle set of a site of
a package. -/
def Pkg.usesParam (k : ParamId) (P : Pkg S Imp I) : Bool :=
  P.oracles.usesParam k || P.sites.any fun e => e.2.usesParam k

/-- An effect whose handling does not read the parameter `k`: a `find` whose index variables have
bounds other than `k`, or any other effect. -/
def CvOp.ParamFree (k : ParamId) : CvOp S Imp → Prop
  | .find q _ => ∀ br ∈ q, ∀ u ∈ br.1, u.2 ≠ k
  | _ => True

variable {k : ParamId} {ρ ρ' : ParamVal}

mutual

/-- A body without the parameter `k` lowers alike at valuations that agree outside `k`. -/
theorem Body.lower_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (ι : IdxEnv) :
    ∀ b : Body S Imp, b.usesParam k = false → b.lower ρ' ι = b.lower ρ ι
  | .ret .., _ | .yield, _ | .abort _, _ => rfl
  | .sample x t b, h => by
    simp only [Body.lower, Body.lower_param hρ ι b h]
  | .assign x m b, h => by
    simp only [Body.lower, Body.lower_param hρ ι b h]
  | .setCell c m b, h => by
    simp only [Body.lower, Body.lower_param hρ ι b h]
  | .event e ms b, h => by
    simp only [Body.lower, Body.lower_param hρ ι b h]
  | .insert t ms b, h => by
    simp only [Body.lower, Body.lower_param hρ ι b h]
  | .call xs q ms b, h => by
    simp only [Body.lower, Body.lower_param hρ ι b h]
  | .letPat p m b₁ b₂, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    simp only [Body.lower, Body.lower_param hρ ι b₁ h.1, Body.lower_param hρ ι b₂ h.2]
  | .ite c b₁ b₂, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    simp only [Body.lower, Body.lower_param hρ ι b₁ h.1, Body.lower_param hρ ι b₂ h.2]
  | .get t ps c b₁ b₂, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    simp only [Body.lower, Body.lower_param hρ ι b₁ h.1, Body.lower_param hρ ι b₂ h.2]
  | .find bs b, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    simp only [Body.lower, Branches.lowerAt_param hρ ι bs h.1, Body.lower_param hρ ι b h.2]
  | .hybrid i n b₁ b₀, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [Body.lower, hρ n h.1.1, Body.lower_param hρ ι b₁ h.1.2,
      Body.lower_param hρ ι b₀ h.2]

/-- `Body.lower_param` at the branches of a `find`. -/
theorem Branches.lowerAt_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (ι : IdxEnv) :
    ∀ bs : Branches S Imp, Branches.usesParam k bs = false →
    ∀ j, Branches.lowerAt ρ' ι bs j = Branches.lowerAt ρ ι bs j
  | .nil, _, _ => rfl
  | .cons _ _ _ b _, h, 0 => by
    simp only [Branches.usesParam, Bool.or_eq_false_iff] at h
    exact Body.lower_param hρ ι b h.1.2
  | .cons _ _ _ _ rest, h, j + 1 => by
    simp only [Branches.usesParam, Bool.or_eq_false_iff] at h
    exact Branches.lowerAt_param hρ ι rest h.2 j

end

/-- The index variables of the branch conditions of branches without the parameter `k` have
bounds other than `k`. -/
theorem Branches.query_paramFree : ∀ bs : Branches S Imp, Branches.usesParam k bs = false →
    ∀ br ∈ bs.query, ∀ u ∈ br.1, u.2 ≠ k
  | .nil, _ => by simp [Branches.query]
  | .cons us defd c b rest, h => by
    simp only [Branches.usesParam, Bool.or_eq_false_iff] at h
    intro br hbr u hu
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · grind
    · exact Branches.query_paramFree rest h.2 br hbr u hu

mutual

/-- Every effect of a lowered body without the parameter `k` is `CvOp.ParamFree k`. -/
theorem Body.lower_paramFree (ρ : ParamVal) (ι : IdxEnv) : ∀ b : Body S Imp,
    b.usesParam k = false → Prog.AllOps (CvOp.ParamFree k) (b.lower ρ ι)
  | .ret .., _ => ⟨trivial, fun _ => trivial⟩
  | .yield, _ => trivial
  | .abort _, _ => ⟨trivial, fun _ => trivial⟩
  | .sample x t b, h => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b h⟩⟩
  | .assign x m b, h => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b h⟩⟩
  | .setCell c m b, h => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b h⟩⟩
  | .event e ms b, h => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b h⟩⟩
  | .insert t ms b, h => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b h⟩⟩
  | .call xs q ms b, h =>
    ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b h⟩⟩⟩
  | .letPat p m b₁ b₂, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    exact ⟨trivial, fun _ => ⟨trivial, fun r => by
      rcases r with _ | bs
      · exact Body.lower_paramFree ρ ι b₂ h.2
      · exact ⟨trivial, fun _ => Body.lower_paramFree ρ ι b₁ h.1⟩⟩⟩
  | .ite c b₁ b₂, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    exact ⟨trivial, fun vs => by
      dsimp only
      split
      · exact Body.lower_paramFree ρ ι b₁ h.1
      · exact Body.lower_paramFree ρ ι b₂ h.2⟩
  | .get t ps c b₁ b₂, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    exact ⟨trivial, fun r => by
      rcases r with _ | bs
      · exact Body.lower_paramFree ρ ι b₂ h.2
      · exact ⟨trivial, fun _ => Body.lower_paramFree ρ ι b₁ h.1⟩⟩
  | .find bs b, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    exact ⟨Branches.query_paramFree bs h.1, fun r => by
      rcases r with _ | jv
      · exact Body.lower_paramFree ρ ι b h.2
      · exact ⟨trivial, fun _ => Branches.lowerAt_paramFree ρ ι bs h.1 jv.1⟩⟩
  | .hybrid i n b₁ b₀, h => by
    simp only [Body.usesParam, Bool.or_eq_false_iff] at h
    simp only [Body.lower]
    split
    · exact Body.lower_paramFree ρ ι b₁ h.1.2
    · exact Body.lower_paramFree ρ ι b₀ h.2

/-- `Body.lower_paramFree` at the branches of a `find`. -/
theorem Branches.lowerAt_paramFree (ρ : ParamVal) (ι : IdxEnv) : ∀ bs : Branches S Imp,
    Branches.usesParam k bs = false →
    ∀ j, Prog.AllOps (CvOp.ParamFree k) (Branches.lowerAt ρ ι bs j)
  | .nil, _, _ => trivial
  | .cons _ _ _ b _, h, 0 => by
    simp only [Branches.usesParam, Bool.or_eq_false_iff] at h
    exact Body.lower_paramFree ρ ι b h.1.2
  | .cons _ _ _ _ rest, h, j + 1 => by
    simp only [Branches.usesParam, Bool.or_eq_false_iff] at h
    exact Branches.lowerAt_paramFree ρ ι rest h.2 j

end

/-- The draws of the first activation are `CvOp.ParamFree k`. -/
theorem initFold_paramFree : ∀ l : List (Var × S.Ty),
    Prog.AllOps (CvOp.ParamFree k) (initFold l (.pure ()) : Prog S Imp Unit)
  | [] => trivial
  | _ :: l => ⟨trivial, fun _ => ⟨trivial, fun _ => initFold_paramFree l⟩⟩

/-- Every effect of a program followed by a continuation satisfies `P` when every effect of the
program and of each continuation does. -/
theorem Prog.allOps_bind {P : CvOp S Imp → Prop} {α β : Type} (p : Prog S Imp α)
    (f : α → Prog S Imp β) (hp : Prog.AllOps P p) (hf : ∀ a, Prog.AllOps P (f a)) :
    Prog.AllOps P (PFunctor.FreeM.bind p f) := by
  induction p with
  | pure a => exact hf a
  | liftBind op k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩

/-- Runs of a program against two handlers that agree on its effects are equal. -/
theorem Prog.run_eq_of_allOps {σ D R : Type}
    {h h' : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ)} {P : CvOp S Imp → Prop}
    (hop : ∀ op, P op → h op = h' op) {α : Type} (prog : Prog S Imp α)
    (hP : Prog.AllOps P prog) (s : σ) : Prog.run h prog s = Prog.run h' prog s := by
  induction prog generalizing s with
  | pure x => rfl
  | liftBind op k ih =>
    change (h op s).bind (fun r => Prog.run h (k r.1) r.2) =
      (h' op s).bind (fun r => Prog.run h' (k r.1) r.2)
    rw [hop op hP.1]
    exact congrArg _ (funext fun r => ih r.1 (hP.2 _) r.2)

/-- The candidates of a `find` whose index variables have bounds other than `k` are alike at
valuations that agree outside `k`. -/
theorem FindQ.cands_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (q : FindQ S)
    (hq : ∀ br ∈ q, ∀ u ∈ br.1, u.2 ≠ k) : q.cands ρ' = q.cands ρ := by
  unfold FindQ.cands
  refine List.flatMap_congr fun bj hbj => ?_
  have hm := List.fst_mem_of_mem_zipIdx hbj
  rw [List.map_congr_left fun u hu => hρ u.2 (hq _ hm u hu)]

/-- The `find` of branch conditions whose index variables have bounds other than `k` draws alike
at valuations that agree outside `k`. -/
theorem FindQ.dist_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (q : FindQ S)
    (hq : ∀ br ∈ q, ∀ u ∈ br.1, u.2 ≠ k) (m : Mem S) (ι : IdxEnv) :
    q.dist ρ' m ι = q.dist ρ m ι := by
  have key : ∀ l l' : List (ℕ × List ℕ), l = l' →
      (cvFind fun j : Fin l.length => match q[(l[j]).1]? with
        | some br => br.holds m ι (l[j]).2
        | none => false).map (Option.map fun j => l[j]) =
      (cvFind fun j : Fin l'.length => match q[(l'[j]).1]? with
        | some br => br.holds m ι (l'[j]).2
        | none => false).map (Option.map fun j => l'[j]) := by
    rintro l _ rfl
    rfl
  exact key _ _ (FindQ.cands_param hρ q hq)

/-- The memory handler at an effect `CvOp.ParamFree k` is alike at valuations that agree outside
`k`. -/
theorem memH_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (op : CvOp S Imp) (hop : op.ParamFree k) :
    memH ρ' op = memH ρ op := by
  funext s
  cases op with
  | find q ι =>
    change OracleAdv.rand (q.dist ρ' s.1 ι) _ = OracleAdv.rand (q.dist ρ s.1 ι) _
    rw [FindQ.dist_param hρ q hop]
  | _ => rfl

/-- The instances of an oracle set without the parameter `k` are alike at valuations that agree
outside `k`. -/
theorem OSet.inst?_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) : ∀ Q : OSet S Imp I,
    Q.usesParam k = false → ∀ (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    Q.inst? ρ' ι o ĩ = Q.inst? ρ ι o ĩ
  | .nil, _, _, _, _ => rfl
  | .par Q₁ Q₂, h, ι, o, ĩ => by
    simp only [OSet.usesParam, Bool.or_eq_false_iff] at h
    simp only [OSet.inst?, OSet.inst?_param hρ Q₁ h.1, OSet.inst?_param hρ Q₂ h.2]
  | .repl i n Q, h, ι, o, v :: ĩ => by
    simp only [OSet.usesParam, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [OSet.inst?, hρ n h.1, OSet.inst?_param hρ Q h.2]
  | .repl _ _ _, _, _, _, [] => rfl
  | .decl .., _, _, _, _ => rfl

/-- The guards of an oracle set without the parameter `k` are alike at valuations that agree
outside `k`. -/
theorem OSet.guard?_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) : ∀ Q : OSet S Imp I,
    Q.usesParam k = false → ∀ (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    Q.guard? ρ' ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _, _ => rfl
  | .par Q₁ Q₂, h, ι, o, ĩ => by
    simp only [OSet.usesParam, Bool.or_eq_false_iff] at h
    simp only [OSet.guard?, OSet.guard?_param hρ Q₁ h.1, OSet.guard?_param hρ Q₂ h.2]
  | .repl i n Q, h, ι, o, v :: ĩ => by
    simp only [OSet.usesParam, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    simp only [OSet.guard?, hρ n h.1, OSet.guard?_param hρ Q h.2]
  | .repl _ _ _, _, _, _, [] => rfl
  | .decl .., _, _, _, _ => rfl

/-- Every declaration of an oracle set without the parameter `k` has a body without `k`. -/
theorem OSet.allDecl_usesParam : ∀ Q : OSet S Imp I, Q.usesParam k = false →
    Q.allDecl (fun _ b _ => !b.usesParam k) = true
  | .nil, _ => rfl
  | .par Q₁ Q₂, h => by
    simp only [OSet.usesParam, Bool.or_eq_false_iff] at h
    simp only [OSet.allDecl, OSet.allDecl_usesParam Q₁ h.1, OSet.allDecl_usesParam Q₂ h.2,
      Bool.and_self]
  | .repl _ _ Q, h => by
    simp only [OSet.usesParam, Bool.or_eq_false_iff] at h
    exact OSet.allDecl_usesParam Q h.2
  | .decl _ _ b _, h => by simpa [OSet.allDecl, OSet.usesParam] using h

/-- The oracle set of a site of a package without the parameter `k` is without `k`. -/
theorem Pkg.usesParam_oset? {P : Pkg S Imp I} (hP : P.usesParam k = false) {s : Option Site}
    {Q : OSet S Imp I} (h : P.oset? s = some Q) : Q.usesParam k = false := by
  simp only [Pkg.usesParam, Bool.or_eq_false_iff, List.any_eq_false] at hP
  cases s with
  | none =>
    simp only [Pkg.oset?, Option.some.injEq] at h
    exact h ▸ hP.1
  | some n =>
    simp only [Pkg.oset?, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    simpa using hP.2 e (List.mem_of_find?_eq_some he)

/-- The body of an instance of a package without the parameter `k` is without `k`. -/
theorem Pkg.usesParam_inst? {P : Pkg S Imp I} (hP : P.usesParam k = false) {av : AvailMap}
    {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ av o ĩ = some (ι, xs, b)) : b.usesParam k = false := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  obtain ⟨g, hg⟩ := OSet.allDecl_inst? ρ _ Q _ _ _
    (OSet.allDecl_usesParam Q (Pkg.usesParam_oset? hP hQ)) hi
  simpa using hg

/-- The instances of a package without the parameter `k` are alike at valuations that agree
outside `k`. -/
theorem Pkg.inst?_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (P : Pkg S Imp I)
    (hP : P.usesParam k = false) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    P.inst? ρ' av o ĩ = P.inst? ρ av o ĩ := by
  unfold Pkg.inst?
  congr 1
  funext sp
  cases hQ : P.oset? sp.1 with
  | none => simp
  | some Q => simp only [Option.bind_some, OSet.inst?_param hρ Q (Pkg.usesParam_oset? hP hQ)]

/-- The guards of a package without the parameter `k` hold alike at valuations that agree
outside `k`. -/
theorem Pkg.guardOk_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (P : Pkg S Imp I)
    (hP : P.usesParam k = false) (m : Mem S) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) : P.guardOk ρ' m av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
  have hg : P.guard? ρ' av o ĩ = P.guard? ρ av o ĩ := by
    unfold Pkg.guard?
    congr 1
    funext sp
    cases hQ : P.oset? sp.1 with
    | none => simp
    | some Q => simp only [Option.bind_some, OSet.guard?_param hρ Q (Pkg.usesParam_oset? hP hQ)]
  unfold Pkg.guardOk Pkg.argBinds
  rw [hg, Pkg.inst?_param hρ P hP]

/-- The run of a call program of a body without the parameter `k` is alike at valuations that
agree outside `k`. -/
theorem Pkg.run_callProg_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (P : Pkg S Imp I)
    (started : Bool) (ι : IdxEnv) (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp)
    (hb : b.usesParam k = false) (s : HSt S) :
    Prog.run (memH ρ') (P.callProg ρ' started ι xs vs b) s =
      Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) s := by
  have hc : P.callProg ρ' started ι xs vs b = P.callProg ρ started ι xs vs b := by
    simp only [Pkg.callProg, Body.lower_param hρ ι b hb]
  rw [hc]
  refine Prog.run_eq_of_allOps (P := CvOp.ParamFree k) (fun op hop => memH_param hρ op hop) _
    ?_ s
  refine Prog.allOps_bind _ _ ?_ fun _ => ⟨trivial, fun _ => Body.lower_paramFree ρ ι b hb⟩
  split
  · trivial
  · exact initFold_paramFree _

/-- **A package does not depend on a parameter it does not use.** The denotations of a package
without the parameter `k` are equal at valuations that agree outside `k`. -/
theorem Pkg.den_param (hρ : ∀ n, n ≠ k → ρ' n = ρ n) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (hP : P.usesParam k = false) : P.den ρ' enc = P.den ρ enc := by
  unfold Pkg.den
  simp only [Pkg.inst?_param hρ P hP, Pkg.guardOk_param hρ P hP]
  congr 1
  funext st o i a
  split
  · rfl
  · rename_i ι xs b hi
    rw [Pkg.run_callProg_param hρ P _ ι xs _ b (Pkg.usesParam_inst? hP hi)]

/-- **A game does not depend on a parameter it does not use**: a game without the parameter `k`
is the same game at `ρ` and at `ρ[k ↦ j]`. -/
theorem Pkg.game_update (enc : ExportEnc S I) (G : Game S I) (hG : G.usesParam k = false)
    (ρ : ParamVal) (j : ℕ) : G.game (Function.update ρ k j) enc = G.game ρ enc :=
  congrArg (fun c => c.over (noOracle Unit) ())
    (Pkg.den_param (fun _ hn => Function.update_of_ne hn _ _) enc G hG)

end Param

/-! ## Certified passes -/

/-- **A certified pass**: a pass on games with its semantic hypothesis, its bound and its
soundness, all at a valuation and an encoding. It carries a pass whose definition and soundness
proof live above this module (a pass module of the game language) into the checker through
`Step.cert`. -/
structure PassCert (S : CvSig) (I : CvIface) where
  /-- The pass. -/
  pass : Game S I → Option (Game S I)
  /-- The semantic hypothesis at a valuation, an encoding and a game. -/
  Hyp : ParamVal → ExportEnc S I → Game S I → Prop
  /-- The bound at a valuation, an encoding and a game. -/
  bound : ParamVal → ExportEnc S I → Game S I → CvBound I
  /-- A well-formed game and the game the pass returns are indistinguishable with the bound,
  under the hypothesis. -/
  sound : ∀ (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I}, G.WF → Hyp ρ enc G →
    pass G = some G' → Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (bound ρ enc G)

/-- **A step of a game sequence**: a pass of the game language with its arguments. The rules of a
`simplify` step are sound in the sense `Sd`, by default at every environment (`Rule.Valid`). -/
inductive Step (S : CvSig) (I : CvIface) (Sd : Exp S → Exp S → PathFacts S → Prop := Rule.Valid)
    where
  /-- `removeAssign x`. -/
  | removeAssign (x : Var)
  /-- `moveDown xs`. -/
  | moveDown (xs : List Var)
  /-- `simplify R h`. -/
  | simplify (R : RuleSet S Sd) (h : SimpHints)
  /-- `insertEvent e c s p q`, with the probability of the event as bound. -/
  | insertEvent (e : S.EvName) (c : Exp S) (s : Option Site) (p q : Path)
  /-- `insertEvent e c s p q`, with the bound `∑' (o, i), εAt o i` of the event by instances. -/
  | insertEventFel (e : S.EvName) (c : Exp S) (s : Option Site) (p q : Path)
      (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
  /-- `simplifyColl c`, with the number of tests `m` of the reduction of each environment, over
  finitely many oracles. -/
  | simplifyColl (c : CollCert S) (m : (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℕ)
      [fin : Finite I.Orc]
  /-- `crypto E C`, over finitely many oracles. -/
  | crypto (E : CvEquiv S) (C : CryptoCtx S E I) [fin : Finite I.Orc]
  /-- The hybrid over the parameter `k`: the body at the path `p` of the site `s` replaced by
  `b₁`, through `hybridIntro s p i n k b₁`, with `N` hybrid steps of bounds `ε j`. -/
  | hybrid (s : Option Site) (p : Path) (i : RepIdx) (n k : ParamId)
      (b₁ : Body S (ImpSig.empty S)) (N : ℕ) (ε : ℕ → CvBound I)
  /-- `swap p`. -/
  | swap (p : Path)
  /-- `moveUp x`. -/
  | moveUp (x : Var)
  /-- `lazify x`. -/
  | lazify (x : Var)
  /-- `checkSim c G'`: the game `G'`, accepted by the simulation certificate `c`. -/
  | checkSim (c : SimCert) (G' : Game S I)
  /-- `exactHop G'`: the game `G'`, with the normal form of the game. -/
  | exactHop (G' : Game S I)
  /-- `saRename x nm`. -/
  | saRename (x : Var) (nm : List (Path × Var))
  /-- `moveDownE xs`. -/
  | moveDownE (xs : List Var)
  /-- `dropDead xs`. -/
  | dropDead (xs : List Var)
  /-- `insertAssign s p x M`. -/
  | insertAssign (s : Option Site) (p : Path) (x : Var) (M : Exp S)
  /-- `inlineLocal x`. -/
  | inlineLocal (x : Var)
  /-- `useVar x M`. -/
  | useVar (x : Var) (M : Exp S)
  /-- `liftIf F p`, with the conditional symbol `F`. -/
  | liftIf (F : IfSym S) (p : Path)
  /-- `insertTest s p c`. -/
  | insertTest (s : Option Site) (p : Path) (c : Exp S)
  /-- `cryptoLoc E C σ`: `crypto E C` after moving the key draws placed by `σ`, over finitely
  many oracles. -/
  | cryptoLoc (E : CvEquiv S) (C : CryptoCtx S E I) (σ : LocSpec) [fin : Finite I.Orc]
  /-- `cert c`: the certified pass `c`, with its hypothesis, bound and soundness. -/
  | cert (c : PassCert S I)

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- The pass of a step. -/
def pass : Step S I Sd → Game S I → Option (Game S I)
  | .removeAssign x, G => GameLang.removeAssign x G
  | .moveDown xs, G => GameLang.moveDown xs G
  | .simplify R h, G => GameLang.simplify R h G
  | .insertEvent e c s p q, G => GameLang.insertEvent e c s p q G
  | .insertEventFel e c s p q _, G => GameLang.insertEvent e c s p q G
  | @simplifyColl _ _ _ c _ _, G => GameLang.simplifyColl c G
  | @crypto _ _ _ E C _, G => GameLang.crypto E C G
  | .hybrid s p i n k b₁ _ _, G =>
    match hybridIntro s p i n k b₁ G with
    | some _ =>
      if !G.usesParam k && !(G.replace s p b₁).usesParam k then some (G.replace s p b₁) else none
    | none => none
  | .swap p, G => GameLang.swap p G
  | .moveUp x, G => GameLang.moveUp x G
  | .lazify x, G => GameLang.lazify x G
  | .checkSim c G', G => if GameLang.checkSim c G G' then some G' else none
  | .exactHop G', G =>
    if G.wfB = true ∧ G'.wfB = true ∧ normalize G = normalize G' then some G' else none
  | .saRename x nm, G => GameLang.saRename x nm G
  | .moveDownE xs, G => GameLang.moveDownE xs G
  | .dropDead xs, G => GameLang.dropDead xs G
  | .insertAssign s p x M, G => GameLang.insertAssign s p x M G
  | .inlineLocal x, G => GameLang.inlineLocal x G
  | .useVar x M, G => GameLang.useVar x M G
  | .liftIf F p, G => GameLang.liftIf F p G
  | .insertTest s p c, G => GameLang.insertTest s p c G
  | @cryptoLoc _ _ _ E C σ _, G => GameLang.cryptoLoc E C σ G
  | .cert c, G => c.pass G

/-- **A step of the checker**: the pass of the step, refused when its result fails `Pkg.wfB`. -/
def run (st : Step S I Sd) (G : Game S I) : Option (Game S I) :=
  (st.pass G).bind fun G' => if G'.wfB then some G' else none

/-- A result of the checker is a result of the pass and passes `Pkg.wfB`. -/
theorem run_eq_some {st : Step S I Sd} {G G' : Game S I} (h : st.run G = some G') :
    st.pass G = some G' ∧ G'.wfB = true := by
  simp only [run, Option.bind_eq_some_iff] at h
  obtain ⟨G₁, h₁, h₂⟩ := h
  split_ifs at h₂ with hw
  cases h₂
  exact ⟨h₁, hw⟩

/-- A result of the checker is well-formed. -/
theorem run_wf {st : Step S I Sd} {G G' : Game S I} (h : st.run G = some G') : G'.WF :=
  Pkg.wfB_sound _ (run_eq_some h).2

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The semantic hypothesis of a step** at the valuation `ρ`, the encoding `enc` and the game
`G`: the argument bound of `enc` and the facts over array reads kept along the system
(`Pkg.DenArrKept`) for `removeAssign`; the bound `εAt` of the event by instances of
the game `insertEvent` returns for `insertEventFel`; the query bound `m` of the reduction of the
collision context for `simplifyColl`; for `hybrid`, at the hybrid game `H` that `hybridIntro`
returns, `ρ n ≤ N` and the hybrid steps at `ρ[k ↦ j]` with bounds `ε j`; the argument bound of
`enc` for `saRename`, `moveDownE`, `dropDead`, `insertAssign`, `inlineLocal` and `useVar`, and at
both games for `exactHop`; for `cryptoLoc`, that the encoding sends at most one index of each
oracle to the empty index list (the hypothesis of `cryptoLoc_sound`). -/
def Hyp : Step S I Sd → Game S I → Prop
  | .removeAssign _, G => enc.ArgsSized G ∧ G.DenArrKept ρ enc
  | .insertAssign .., G => enc.ArgsSized G
  | .inlineLocal _, G => enc.ArgsSized G
  | .useVar _ _, G => enc.ArgsSized G
  | .exactHop G', G => enc.ArgsSized G ∧ enc.ArgsSized G'
  | .saRename _ _, G => enc.ArgsSized G
  | .moveDownE _, G => enc.ArgsSized G
  | .dropDead _, G => enc.ArgsSized G
  | @cryptoLoc _ _ _ _ _ _ _, _ =>
      ∀ (o : I.Orc) (i i' : I.Idx o), enc.idx o i = [] → enc.idx o i' = [] → i = i'
  | .insertEventFel e c s p q εAt, G =>
      ∀ G' : Game S I, GameLang.insertEvent e c s p q G = some G' →
      ∀ (k : ℕ) (cf : CvConf (G'.game ρ enc)) (a : CvCall I) (hp : Heap),
      (G'.game ρ enc).sys.ReachAt ((G'.game ρ enc).evBad (enc.ev e [])) k cf →
      (G'.game ρ enc).evBad (enc.ev e []) cf = false → (G'.game ρ enc).blocked cf a = false →
      prTrue (SPComp.bind ((G'.game ρ enc).call cf.st a.1 a.2.1 a.2.2) fun r =>
        SPComp.pure (decide (enc.ev e [] ∈ r.2.2))) hp ≤ εAt a.1 a.2.1
  | @simplifyColl _ _ _ c m _, G =>
      ∀ ζ Z, (((collCtx c G).den ρ enc).prot.reduction Z).IsQueryBound (m ζ Z)
  | .hybrid s p i n k b₁ N ε, G => ∀ H : Game S I, hybridIntro s p i n k b₁ G = some H →
      ρ n ≤ N ∧
      ∀ j < N, Realizes (H.game (Function.update ρ k j) enc).sys
        (H.game (Function.update ρ k (j + 1)) enc).sys (ε j)
  | .cert c, G => c.Hyp ρ enc G
  | _, _ => True

/-- **The bound of a step** at the valuation `ρ`, the encoding `enc` and the game `G`. -/
noncomputable def bound : Step S I Sd → Game S I → CvBound I
  | .insertEvent e c s p q, G =>
    match GameLang.insertEvent e c s p q G with
    | some G' => fun _ Z => prBad (G'.game ρ enc).sys ((G'.game ρ enc).evBad (enc.ev e [])) Z
    | none => fun _ _ => 0
  | .insertEventFel _ _ _ _ _ εAt, _ => fun _ _ => ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2
  | @simplifyColl _ _ _ c m _, _ => fun ζ Z =>
      (m ζ Z : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S)
  | @crypto _ _ _ E C _, _ =>
    letI : Fintype I.Orc := Fintype.ofFinite I.Orc
    cryptoBound ρ enc E C
  | @cryptoLoc _ _ _ E C _ _, _ =>
    letI : Fintype I.Orc := Fintype.ofFinite I.Orc
    cryptoBound ρ enc E C
  | .hybrid _ _ _ _ _ _ N ε, _ => fun ζ Z => ∑ j ∈ Finset.range N, ε j ζ Z
  | .cert c, G => c.bound ρ enc G
  | _, _ => fun _ _ => 0

/-- **Soundness of the pass of a step, from the soundness of its `simplify`**, at every soundness
`Sd` of rules: when the step is `simplify R hs` and its pass returns `G'`, `G` realizes `G'` at
bound `0` (`hsimp`). -/
theorem pass_sound_of : ∀ (st : Step S I Sd) {G G' : Game S I}, G.WF → st.Hyp ρ enc G →
    (∀ (R : RuleSet S Sd) (hs : SimpHints), st = .simplify R hs →
      GameLang.simplify R hs G = some G' → Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
        fun _ _ => 0) →
    st.pass G = some G' → Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (st.bound ρ enc G)
  | .removeAssign x, _, _, hG, hH, _, h => removeAssign_sound (ρ := ρ) (enc := enc) x hG hH.1 hH.2 h
  | .moveDown xs, _, _, _, _, _, h => moveDown_sound (ρ := ρ) enc xs h
  | .simplify R hs, _, _, _, _, hsimp, h => hsimp R hs rfl h
  | .insertEvent e c s p q, G, _, _, _, _, h => by
    simp only [bound, pass] at h ⊢
    rw [h]
    exact insertEvent_sound ρ enc e c s p q h
  | .insertEventFel e c s p q εAt, _, _, _, hH, _, h =>
    insertEventFel_sound ρ enc e c s p q h εAt (hH _ h)
  | @simplifyColl _ _ _ c m _, _, _, _, hH, _, h => simplifyColl_sound c ρ enc h m hH
  | @crypto _ _ _ E C _, _, _, _, _, _, h =>
    letI : Fintype I.Orc := Fintype.ofFinite I.Orc
    crypto_sound ρ enc h
  | .hybrid s p i n k b₁ N ε, G, G', _, hH, _, h => by
    simp only [pass] at h
    split at h
    · rename_i H hI
      split_ifs at h with hu
      cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
      obtain ⟨hn, hstep⟩ := hH H hI
      have h0 := (hybrid_ends enc hI).1 (Function.update ρ k 0) (by simp)
      rw [Pkg.game_update enc G hu.1] at h0
      have h1 := hybrid_sound (ρ := ρ) (enc := enc) H k N ε hstep
      have h2 := (hybrid_ends enc hI).2 (Function.update ρ k N) (by
        by_cases hnk : n = k
        · subst hnk
          simp
        · simpa [Function.update_of_ne hnk] using hn)
      rw [Pkg.game_update enc _ hu.2] at h2
      exact fun ζ => (((h0 ζ).symm.triangle (h1 ζ)).triangle (h2 ζ)).mono
        fun Z => by simp [bound]
    · cases h
  | .swap p, _, _, _, _, _, h => swap_sound ρ enc p h
  | .moveUp x, _, _, _, _, _, h => moveUp_sound ρ enc x h
  | .lazify x, _, _, _, _, _, h => lazify_sound ρ enc x h
  | .checkSim c G', G, _, _, _, _, h => by
    simp only [pass] at h
    split_ifs at h with hc
    cases h
    exact checkSim_sound ρ enc c hc
  | .exactHop G'', G, _, _, hH, _, h => by
    simp only [pass] at h
    split_ifs at h with hc
    cases h
    exact GameLang.exactHop ρ enc hc.1 hc.2.1 hH.1 hH.2 hc.2.2
  | .saRename x nm, _, _, _, hH, _, h => GameLang.saRename_sound ρ enc x nm hH h
  | .moveDownE xs, _, _, _, hH, _, h => GameLang.moveDownE_sound ρ enc xs hH h
  | .dropDead xs, _, _, _, hH, _, h => GameLang.dropDead_sound ρ enc xs hH h
  | .insertAssign .., _, _, _, hH, _, h => GameLang.insertAssign_sound ρ enc hH h
  | .inlineLocal x, _, _, _, hH, _, h => GameLang.inlineLocal_sound ρ enc x hH h
  | .useVar x M, _, _, _, hH, _, h => GameLang.useVar_sound ρ enc x M hH h
  | .liftIf F p, _, _, _, _, _, h => GameLang.liftIf_sound ρ enc F p h
  | .insertTest s p c, _, _, _, _, _, h => GameLang.insertTest_sound ρ enc s p c h
  | @cryptoLoc _ _ _ E C σ _, _, _, _, hH, _, h =>
    letI : Fintype I.Orc := Fintype.ofFinite I.Orc
    cryptoLoc_sound ρ enc hH h
  | .cert c, _, _, hG, hH, _, h => c.sound ρ enc hG hH h

/-- **Soundness of the pass of a step.** -/
theorem pass_sound : ∀ (st : Step S I) {G G' : Game S I}, G.WF → st.Hyp ρ enc G →
    st.pass G = some G' → Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (st.bound ρ enc G) :=
  fun st _ _ hG hH h =>
    pass_sound_of ρ enc st hG hH (fun R hs _ h' => simplify_sound (ρ := ρ) (R := R) enc hs h') h

/-- **Soundness of a step of the checker.** A well-formed game and the game a step returns are
indistinguishable with the bound of the step, under the hypothesis of the step. -/
theorem sound (st : Step S I) {G G' : Game S I} (hG : G.WF) (hH : st.Hyp ρ enc G)
    (h : st.run G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (st.bound ρ enc G) :=
  pass_sound ρ enc st hG hH (run_eq_some h).1

end Step

namespace Seq

section Generic

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The checker of a game sequence**: the steps run in order from the game. -/
def run : List (Step S I Sd) → Game S I → Option (Game S I)
  | [], G => some G
  | st :: ss, G => (st.run G).bind (run ss)

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The hypotheses of the steps of a sequence, each at the game the sequence reaches before it. -/
def Hyp : List (Step S I Sd) → Game S I → Prop
  | [], _ => True
  | st :: ss, G => st.Hyp ρ enc G ∧ ∀ G' : Game S I, st.run G = some G' → Hyp ss G'

/-- **The bound of a game sequence**: the sum of the bounds of its steps, each at the game the
sequence reaches before it. -/
noncomputable def bound : List (Step S I Sd) → Game S I → CvBound I
  | [], _ => fun _ _ => 0
  | st :: ss, G =>
    match st.run G with
    | some G' => fun ζ Z => st.bound ρ enc G ζ Z + bound ss G' ζ Z
    | none => fun _ _ => 0

end Generic

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of the checker of a game sequence.** A well-formed game and the game a sequence
returns are indistinguishable with the bound of the sequence, under the hypotheses of its
steps. -/
theorem sound : ∀ (ss : List (Step S I)) {G G' : Game S I}, G.WF → Hyp ρ enc ss G →
    run ss G = some G' → Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (bound ρ enc ss G)
  | [], G, G', _, _, h => by
    cases h
    exact fun ζ => DistC.refl _
  | st :: ss, G, G', hG, hH, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨G₁, h₁, h₂⟩ := h
    have hs := (st.sound ρ enc hG hH.1 h₁).trans (sound ss (Step.run_wf h₁) (hH.2 G₁ h₁) h₂)
    simp only [bound, h₁]
    exact hs

/-- **Events along a game sequence.** If the event `e` has probability at most `δ` in the game a
sequence returns, it has probability at most `δ` plus the bound of the sequence, at the
environment that watches `e`, in the first game. -/
theorem event (ss : List (Step S I)) {G G' : Game S I} (hG : G.WF) (hH : Hyp ρ enc ss G)
    (h : run ss G = some G') {e : I.Ev} {δ : CvBound I}
    (hδ : CvEventBound (G'.game ρ enc) e δ) :
    CvEventBound (G.game ρ enc) e fun ζ Z =>
      δ ζ Z + bound ρ enc ss G (ζ × Bool) (watchEnv Z (cvWatch e)) :=
  CvEventBound.transport (sound ρ enc ss hG hH h) hδ

/-- **Secrecy of a bit along two game sequences.** If a sequence from the game with the bit
`false` and a sequence from the game with the bit `true` return the same game, the bit is secret
at the sum of the bounds of the two sequences. -/
theorem secret (G : Bool → Game S I) {H : Game S I} (ss ss' : List (Step S I))
    (h₀ : (G false).WF) (h₁ : (G true).WF) (hH₀ : Hyp ρ enc ss (G false))
    (hH₁ : Hyp ρ enc ss' (G true)) (hr₀ : run ss (G false) = some H)
    (hr₁ : run ss' (G true) = some H) :
    CvSecretBit (fun b => (G b).game ρ enc) fun ζ Z =>
      bound ρ enc ss (G false) ζ Z + bound ρ enc ss' (G true) ζ Z :=
  CvSecretBit.of_chain (sound ρ enc ss h₀ hH₀ hr₀) fun ζ => (sound ρ enc ss' h₁ hH₁ hr₁ ζ).symm

end Seq

end CatCrypt.GameLang

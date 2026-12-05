/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.OracleAdversaryTimedBind

/-!
# Time certificates of the game language from its syntax

The node count of a body (`Body.nodes`) counts one per constructor and per node of its terms
and patterns; a `find` adds, for each branch, the number of index tuples of the branch times the
size of its condition and of its definedness tests, and a branching instruction counts its
longer branch. The node count of a package (`Pkg.maxNodes`) is the number of draws of its first
activation plus the largest node count of a body of its oracle sets. Both are polynomial in the
values of the replication parameters.

An effect of a lowered body is a sample, query or no node of the oracle program of the memory
handler (`memH_timeBound`), and the effects of a lowered body that are nodes are bounded by its
node count (`Body.timeBound_lower`). A step of the protocol of a package's denotation is
therefore an oracle program of time at most the package's node count (`Pkg.timeBound_step`),
and the costed environment reduction against that protocol (`OProt.reduction.timed`) runs in
time the costs of the environment plus, per activation, the package's node count and a
constant (`Pkg.reduction_timeBound`). The bound of the `crypto` step (`cryptoBound`) is the
bound of the equivalence at this reduction.

## Main definitions

* `Exp.size`, `Pat.size`, `Branches.scan` — sizes of terms and patterns, and the scan of a
  `find`.
* `Body.nodes`, `Branches.maxNodes`, `OSet.maxNodes`, `Pkg.maxNodes` — node counts.
* `CvOp.nodes` — the nodes of the oracle program of an effect.
* `Prog.TimeBound` — a bound on the nodes of the run of a program against the memory handler.

## Main results

* `memH_timeBound`, `Prog.TimeBound.liftBind`, `Prog.TimeBound.bind_initFold` — node counts of
  effects, of an effect with its continuations, and of the draws of the first activation.
* `OSet.nodes_le_of_inst?`, `Pkg.nodes_le_of_inst?` — an instance has at most the node count of
  its oracle set and of its package.
* `Body.timeBound_lower`, `Pkg.timeBound_callProg` — the run of a lowered body and of a call.
* `Pkg.timeBound_step` — a step of the protocol of a package's denotation.
* `Pkg.reduction_timeBound` — time of the environment reduction against that protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.OracleAdv.Timed

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Sizes and node counts -/

mutual

/-- The number of nodes of a term. -/
def Exp.size : Exp S → ℕ
  | .var _ ix => 1 + Exp.sizeList ix
  | .idx _ => 1
  | .cell _ => 1
  | .isDef _ ix => 1 + Exp.sizeList ix
  | .app _ args => 1 + Exp.sizeList args

/-- The number of nodes of a list of terms. -/
def Exp.sizeList : List (Exp S) → ℕ
  | [] => 0
  | m :: ms => m.size + Exp.sizeList ms

end

mutual

/-- The number of nodes of a pattern. -/
def Pat.size : Pat S → ℕ
  | .var _ _ => 1
  | .app _ ps => 1 + Pat.sizeList ps
  | .eq m => 1 + m.size

/-- The number of nodes of a list of patterns. -/
def Pat.sizeList : List (Pat S) → ℕ
  | [] => 0
  | p :: ps => p.size + Pat.sizeList ps

end

/-- The scan of a `find`: for each branch, the number of its index tuples times the size of its
condition and of its definedness tests. -/
def Branches.scan (ρ : ParamVal) : Branches S Imp → ℕ
  | .nil => 0
  | .cons us defd c _ rest =>
    (us.map fun u => ρ u.2).prod * (1 + c.size + (defd.map fun d => 1 + Exp.sizeList d.2).sum) +
      Branches.scan ρ rest

mutual

/-- **Node count of a body.** One per constructor and per node of its terms and patterns; a
`find` adds its scan (`Branches.scan`), and a branching instruction counts its longer branch. -/
def Body.nodes (ρ : ParamVal) : Body S Imp → ℕ
  | .ret ms _ => 1 + Exp.sizeList ms
  | .yield => 1
  | .abort _ => 1
  | .sample _ _ k => 1 + k.nodes ρ
  | .assign _ m k => 1 + m.size + k.nodes ρ
  | .letPat p m k₁ k₂ => 1 + p.size + m.size + max (k₁.nodes ρ) (k₂.nodes ρ)
  | .setCell _ m k => 1 + m.size + k.nodes ρ
  | .ite c k₁ k₂ => 1 + c.size + max (k₁.nodes ρ) (k₂.nodes ρ)
  | .find bs k => 1 + bs.scan ρ + max (Branches.maxNodes ρ bs) (k.nodes ρ)
  | .event _ ms k => 1 + Exp.sizeList ms + k.nodes ρ
  | .insert _ ms k => 1 + Exp.sizeList ms + k.nodes ρ
  | .get _ ps c k₁ k₂ => 1 + Pat.sizeList ps + c.size + max (k₁.nodes ρ) (k₂.nodes ρ)
  | .call _ _ ms k => 1 + Exp.sizeList ms + k.nodes ρ
  | .hybrid _ _ b₁ b₀ => 1 + max (b₁.nodes ρ) (b₀.nodes ρ)

/-- The largest node count of the bodies of the branches of a `find`. -/
def Branches.maxNodes (ρ : ParamVal) : Branches S Imp → ℕ
  | .nil => 0
  | .cons _ _ _ k rest => max (k.nodes ρ) (Branches.maxNodes ρ rest)

end

/-- The largest node count of a body of an oracle set. -/
def OSet.maxNodes (ρ : ParamVal) : OSet S Imp I → ℕ
  | .nil => 0
  | .par Q₁ Q₂ => max (Q₁.maxNodes ρ) (Q₂.maxNodes ρ)
  | .repl _ _ Q => Q.maxNodes ρ
  | .decl _ _ b _ => b.nodes ρ

/-- **Node count of a package.** The draws of its first activation plus the largest node count
of a body of its oracle sets: a bound on the nodes of one activation. -/
def Pkg.maxNodes (ρ : ParamVal) (P : Pkg S Imp I) : ℕ :=
  P.init.length + max (P.oracles.maxNodes ρ) ((P.sites.map fun e => e.2.maxNodes ρ).foldr max 0)

/-! ## Nodes of effects and programs -/

/-- The nodes of the oracle program of an effect: one for a draw, a `find`, a `get` and a call,
none otherwise. -/
def CvOp.nodes : CvOp S Imp → ℕ
  | .sample _ | .find .. | .get .. | .call .. => 1
  | _ => 0

/-- The oracle program of an effect has at most the nodes of the effect. -/
theorem memH_timeBound (ρ : ParamVal) (op : CvOp S Imp) (s : HSt S) :
    (ofAdv (memH ρ op s)).TimeBound op.nodes := by
  cases op <;> simp [memH, ofAdv, TimeBound, CvOp.nodes]

/-- The run of `p` against the memory handler has at most `n` nodes from every state. -/
def Prog.TimeBound (ρ : ParamVal) {α : Type} (p : Prog S Imp α) (n : ℕ) : Prop :=
  ∀ s, (ofAdv (Prog.run (memH ρ) p s)).TimeBound n

namespace Prog.TimeBound

variable {ρ : ParamVal} {α β : Type}

/-- A node bound of a program is a node bound at every larger count. -/
theorem mono {p : Prog S Imp α} {m n : ℕ} (h : Prog.TimeBound ρ p m) (hmn : m ≤ n) :
    Prog.TimeBound ρ p n :=
  fun s => (h s).mono hmn

/-- A returned value has no node. -/
theorem pure (a : α) (n : ℕ) : Prog.TimeBound ρ (.pure a : Prog S Imp α) n :=
  fun _ => trivial

/-- An effect followed by continuations of at most `n` nodes has at most the nodes of the effect
and `n`. -/
theorem liftBind {op : CvOp S Imp} {k : (cvEff S Imp).B op → Prog S Imp α} {n m : ℕ}
    (hk : ∀ r, Prog.TimeBound ρ (k r) n) (hm : CvOp.nodes op + n ≤ m) :
    Prog.TimeBound ρ (.liftBind op k : Prog S Imp α) m :=
  fun s => (ofAdv_bind_nodeCount_le _ _ (memH_timeBound ρ op s) fun r => hk r.1 r.2).mono hm

/-- The draws of `l` followed by `f ()` have at most `l.length` nodes more than `f ()`. -/
theorem bind_initFold {f : Unit → Prog S Imp α} {n : ℕ} (hf : Prog.TimeBound ρ (f ()) n) :
    ∀ l : List (Var × S.Ty),
      Prog.TimeBound ρ ((initFold l (.pure ())).bind f) (l.length + n)
  | [] => hf.mono (by simp)
  | _ :: l => Prog.TimeBound.liftBind (n := l.length + n)
      (fun _ => Prog.TimeBound.liftBind (n := l.length + n) (fun _ => bind_initFold hf l)
        (by simp [CvOp.nodes]))
      (by simp only [CvOp.nodes, List.length_cons]; omega)

end Prog.TimeBound

/-! ## Lowered bodies -/

mutual

/-- **Nodes of a lowered body.** The run of the lowering of a body has at most its node count
of nodes. -/
theorem Body.timeBound_lower (ρ : ParamVal) (ι : IdxEnv) :
    ∀ b : Body S Imp, Prog.TimeBound ρ (b.lower ρ ι) (b.nodes ρ)
  | .ret ms s => by
    rw [Body.lower]
    exact Prog.TimeBound.liftBind (n := 0) (fun _ => .pure _ _) (by simp [CvOp.nodes])
  | .yield => Prog.TimeBound.pure _ _
  | .abort e => by
    rw [Body.lower]
    exact Prog.TimeBound.liftBind (n := 0) (fun _ => .pure _ _) (by simp [CvOp.nodes])
  | .sample x t k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := k.nodes ρ) (fun _ => Prog.TimeBound.liftBind
      (n := k.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k) (by simp [CvOp.nodes])) ?_
    simp only [CvOp.nodes, Body.nodes]; omega
  | .assign x m k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := k.nodes ρ) (fun _ => Prog.TimeBound.liftBind
      (n := k.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k) (by simp [CvOp.nodes])) ?_
    simp only [CvOp.nodes, Body.nodes]; omega
  | .letPat p m k₁ k₂ => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := max (k₁.nodes ρ) (k₂.nodes ρ)) (fun _ =>
      Prog.TimeBound.liftBind (n := max (k₁.nodes ρ) (k₂.nodes ρ)) (fun r => ?_)
        (by simp [CvOp.nodes])) ?_
    · cases r with
      | none => exact (Body.timeBound_lower ρ ι k₂).mono (le_max_right _ _)
      | some bs =>
        exact Prog.TimeBound.liftBind (n := k₁.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k₁)
          (by simp [CvOp.nodes])
    · simp only [CvOp.nodes, Body.nodes]; omega
  | .setCell c m k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := k.nodes ρ) (fun _ => Prog.TimeBound.liftBind
      (n := k.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k) (by simp [CvOp.nodes])) ?_
    simp only [CvOp.nodes, Body.nodes]; omega
  | .ite c k₁ k₂ => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := max (k₁.nodes ρ) (k₂.nodes ρ)) (fun _ => ?_) ?_
    · split
      · exact (Body.timeBound_lower ρ ι k₁).mono (le_max_left _ _)
      · exact (Body.timeBound_lower ρ ι k₂).mono (le_max_right _ _)
    · simp only [CvOp.nodes, Body.nodes]; omega
  | .find bs k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := max (Branches.maxNodes ρ bs) (k.nodes ρ))
      (fun r => ?_) ?_
    · cases r with
      | none => exact (Body.timeBound_lower ρ ι k).mono (le_max_right _ _)
      | some jv =>
        exact Prog.TimeBound.liftBind (n := Branches.maxNodes ρ bs)
          (fun _ => Branches.timeBound_lowerAt ρ ι bs jv.1) (by simp [CvOp.nodes])
    · simp only [CvOp.nodes, Body.nodes]; omega
  | .event e ms k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := k.nodes ρ) (fun _ => Prog.TimeBound.liftBind
      (n := k.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k) (by simp [CvOp.nodes])) ?_
    simp only [CvOp.nodes, Body.nodes]; omega
  | .insert t ms k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := k.nodes ρ) (fun _ => Prog.TimeBound.liftBind
      (n := k.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k) (by simp [CvOp.nodes])) ?_
    simp only [CvOp.nodes, Body.nodes]; omega
  | .get t ps c k₁ k₂ => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := max (k₁.nodes ρ) (k₂.nodes ρ)) (fun r => ?_) ?_
    · cases r with
      | none => exact (Body.timeBound_lower ρ ι k₂).mono (le_max_right _ _)
      | some bs =>
        exact Prog.TimeBound.liftBind (n := k₁.nodes ρ) (fun _ => Body.timeBound_lower ρ ι k₁)
          (by simp [CvOp.nodes])
    · simp only [CvOp.nodes, Body.nodes]; omega
  | .call xs q ms k => by
    rw [Body.lower]
    refine Prog.TimeBound.liftBind (n := 1 + k.nodes ρ) (fun _ => Prog.TimeBound.liftBind
      (n := k.nodes ρ) (fun _ => Prog.TimeBound.liftBind (n := k.nodes ρ)
        (fun _ => Body.timeBound_lower ρ ι k) (by simp [CvOp.nodes]))
      (by simp [CvOp.nodes])) ?_
    simp only [CvOp.nodes, Body.nodes]; omega
  | .hybrid i n b₁ b₀ => by
    rw [Body.lower]
    split
    · exact (Body.timeBound_lower ρ ι b₁).mono (by simp only [Body.nodes]; omega)
    · exact (Body.timeBound_lower ρ ι b₀).mono (by simp only [Body.nodes]; omega)

/-- **Nodes of a lowered branch.** The run of the lowering of the body of any branch of a
`find` has at most the largest node count of the branches. -/
theorem Branches.timeBound_lowerAt (ρ : ParamVal) (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ), Prog.TimeBound ρ (Branches.lowerAt ρ ι bs j)
      (Branches.maxNodes ρ bs)
  | .nil, _ => Prog.TimeBound.pure _ _
  | .cons _ _ _ k _, 0 => by
    rw [Branches.lowerAt]
    exact (Body.timeBound_lower ρ ι k).mono (le_max_left _ _)
  | .cons _ _ _ _ rest, n + 1 => by
    rw [Branches.lowerAt]
    exact (Branches.timeBound_lowerAt ρ ι rest n).mono (le_max_right _ _)

end

/-! ## Calls, steps and the reduction -/

/-- **Nodes of a call.** The program of a call of an instance with body `b` has at most the
draws of the first activation and the node count of `b` of nodes. -/
theorem Pkg.timeBound_callProg (ρ : ParamVal) (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) :
    Prog.TimeBound ρ (P.callProg ρ started ι xs vs b) (P.init.length + b.nodes ρ) := by
  have hw : Prog.TimeBound ρ (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs))
      fun _ => b.lower ρ ι : Prog S Imp (Out S)) (b.nodes ρ) :=
    Prog.TimeBound.liftBind (fun _ => Body.timeBound_lower ρ ι b) (by simp [CvOp.nodes])
  unfold Pkg.callProg
  cases started
  · exact Prog.TimeBound.bind_initFold hw P.init
  · exact hw.mono (Nat.le_add_left _ _)

/-- An element of a list of naturals is at most its right fold by `max` from `0`. -/
theorem le_foldr_max {x : ℕ} : ∀ {l : List ℕ}, x ∈ l → x ≤ l.foldr max 0
  | _ :: _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

/-- The body of an instance of an oracle set has at most the set's largest node count. -/
theorem OSet.nodes_le_of_inst? (ρ : ParamVal) :
    ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ) (ι' : IdxEnv)
      (xs : List (Var × S.Ty)) (b : Body S Imp), Q.inst? ρ ι o ĩ = some (ι', xs, b) →
      b.nodes ρ ≤ Q.maxNodes ρ
  | .nil, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ι, o, ĩ, ι', xs, b, h => by
    simp only [OSet.inst?, Option.or_eq_some_iff] at h
    rcases h with h | ⟨_, h⟩
    · exact (OSet.nodes_le_of_inst? ρ Q₁ _ _ _ _ _ _ h).trans (le_max_left _ _)
    · exact (OSet.nodes_le_of_inst? ρ Q₂ _ _ _ _ _ _ h).trans (le_max_right _ _)
  | .repl i n Q, ι, o, v :: ĩ, ι', xs, b, h => by
    simp only [OSet.inst?] at h
    split at h
    · exact OSet.nodes_le_of_inst? ρ Q _ _ _ _ _ _ h
    · simp at h
  | .repl .., _, _, [], _, _, _, h => by simp [OSet.inst?] at h
  | .decl o' _ b' _, ι, o, ĩ, ι', xs, b, h => by
    simp only [OSet.inst?] at h
    split at h
    · cases h
      exact le_refl _
    · simp at h

/-- The oracle set of a site of a package has at most the largest node count of the package's
oracle sets. -/
theorem Pkg.maxNodes_le_of_oset? (ρ : ParamVal) (P : Pkg S Imp I) (s : Option Site)
    (Q : OSet S Imp I) (h : P.oset? s = some Q) :
    Q.maxNodes ρ ≤
      max (P.oracles.maxNodes ρ) ((P.sites.map fun e => e.2.maxNodes ρ).foldr max 0) := by
  cases s with
  | none =>
    cases h
    exact le_max_left _ _
  | some s =>
    simp only [Pkg.oset?, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact (le_foldr_max (List.mem_map_of_mem (f := fun e : Site × OSet S Imp I => e.2.maxNodes ρ)
      (List.mem_of_find?_eq_some he))).trans (le_max_right _ _)

/-- An instance of a package has at most the package's node count of nodes, with the draws of
the first activation. -/
theorem Pkg.nodes_le_of_inst? (ρ : ParamVal) (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S Imp)
    (h : P.inst? ρ av o ĩ = some (ι, xs, b)) : P.init.length + b.nodes ρ ≤ P.maxNodes ρ := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  have h1 := OSet.nodes_le_of_inst? ρ Q _ _ _ _ _ _ hi
  have h2 := Pkg.maxNodes_le_of_oset? ρ P _ Q hQ
  unfold Pkg.maxNodes
  omega

/-- **Nodes of a body of the denotation.** The oracle program of a call of the denotation of a
package has at most the package's node count of nodes. -/
theorem Pkg.timeBound_den_body (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) :
    (ofAdv ((P.den ρ enc).body st o i a)).TimeBound (P.maxNodes ρ) := by
  unfold Pkg.den
  dsimp only
  split
  · trivial
  · rename_i ι xs b h
    refine (ofAdv_bind_nodeCount_le _ _ (n := 0)
      (Pkg.timeBound_callProg ρ P st.started ι xs (enc.arg o a) b (st.mem, [])) ?_).mono ?_
    · intro
      trivial
    · have := Pkg.nodes_le_of_inst? ρ P _ _ _ _ _ _ h
      omega

/-- **Nodes of a step.** A step of the protocol of the denotation of a package is an oracle
program with at most the package's node count of nodes. -/
theorem Pkg.timeBound_step (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (t : CvConf (P.den ρ enc).skel) (e : CvCall I) :
    (ofAdv ((P.den ρ enc).prot.step t e)).TimeBound (P.maxNodes ρ) := by
  unfold CvCtx.prot
  dsimp only
  split
  · trivial
  · refine ofAdv_bind_nodeCount_le (n := 0) _ _
      (Pkg.timeBound_den_body ρ enc P t.st e.1 e.2.1 e.2.2) ?_
    intro
    trivial

/-- **Running time of the reduction against a package.** If the distinguisher of `Z` costs at
most `cd`, the steps `next` and `obs` of `Z` at most `cn` and `co`, and the cost companion
`stepCost` of the steps of the protocol of the denotation of `P` at most `cs`, then the costed
environment reduction of `Z` against that protocol takes
`1 + Z.input.rounds * (cn + cs + P.maxNodes ρ + co + 12) + (cd + 7)` steps. With `P` the context
of a `crypto` step, this is the reduction at which `cryptoBound` evaluates the bound of the
equivalence. -/
theorem Pkg.reduction_timeBound (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    {ζ : Type} (Z : UCConcrete.Env (Strat ζ (CvCall I) (CvOut I)) ζ)
    (distCost nextCost : ζ → ℕ) (stepCost : CvConf (P.den ρ enc).skel → CvCall I → ℕ)
    (obsCost : ζ → CvOut I → ℕ) {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co) :
    StepTimeBound (OProt.reduction.timed (P.den ρ enc).prot Z distCost nextCost stepCost obsCost)
      (1 + (Z.input.rounds * (cn + cs + P.maxNodes ρ + co + 12) + (cd + 7))) :=
  (OProt.reduction.timeBound_timed (P.den ρ enc).prot Z distCost nextCost stepCost obsCost hd hn
    hs ho (Pkg.timeBound_step ρ enc P)).mono (by omega)

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Swapping independent instructions, eager and lazy draws in a body

EasyCrypt's `swap` and the eager/lazy steps inside a body as passes of the game language, each
with a soundness theorem of bound `0`.

* `Body.swapHead` exchanges two adjacent instructions, each a draw `x <-R t` or an assignment
  `x <- M`, of distinct variables, when neither term reads the variable the other instruction
  defines. A `call`, an `event` and a write of a cell are not exchanged.
* `swap p` exchanges the two instructions at the path `p` of every declaration body.
* `moveUp x` moves each draw of `x` above every preceding instruction it can be exchanged with
  (the eager form); `lazify x` moves each draw of `x` below every following instruction it can be
  exchanged with, and into both branches of an `if` whose condition does not read `x` (the lazy
  form, the draw at its first use).

The soundness proofs compare the runs of the lowered bodies (`ProgEq`): two exchanged draws are
`PMF.bind_comm`, and writes of distinct variables commute (`Mem.write_swap`). Equal runs are a
congruence for the continuations of every instruction (`Body.leq_rw`, `Body.leq_setChild`), and a
game with its bodies mapped to bodies of equal runs realizes the game with bound `0`
(`Pkg.realizes_of_leq`).

## Main results

* `ProgEq`, `Body.LEq` — programs and bodies with equal runs from every state.
* `Body.swapHead`, `Body.swapHead_sound`.
* `Body.rw`, `Body.leq_rw` — the bottom-up rewrite of a body by a partial node map, and its
  soundness from the soundness of the node map.
* `Body.swapAt`, `swap`, `swap_sound`.
* `Body.pushDraw`, `moveUp`, `moveUp_sound`, `lazify`, `lazify_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Programs with equal runs -/

section ProgEq

variable (ρ : ParamVal)

/-- Two programs of games with equal runs from every handler state. -/
def ProgEq {α : Type} (p q : Prog S (ImpSig.empty S) α) : Prop :=
  ∀ s, runL ρ p s = runL ρ q s

variable {ρ} {α : Type}

/-- Equal runs are reflexive. -/
theorem ProgEq.refl (p : Prog S (ImpSig.empty S) α) : ProgEq ρ p p := fun _ => rfl

/-- Equal runs are transitive. -/
theorem ProgEq.trans {p q r : Prog S (ImpSig.empty S) α} (h₁ : ProgEq ρ p q)
    (h₂ : ProgEq ρ q r) : ProgEq ρ p r := fun s => (h₁ s).trans (h₂ s)

/-- Equal runs are a congruence for the continuation of an effect. -/
theorem ProgEq.liftBind (op : CvOp S (ImpSig.empty S))
    {k k' : op.Res → Prog S (ImpSig.empty S) α} (h : ∀ r, ProgEq ρ (k r) (k' r)) :
    ProgEq ρ (.liftBind op k) (.liftBind op k') := by
  intro s
  unfold runL
  rw [Prog.run_liftBind, Prog.run_liftBind]
  refine (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ()).trans ?_
  refine Eq.trans ?_ (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ()).symm
  congr 1
  funext y
  obtain ⟨⟨r, s'⟩, ⟨⟩⟩ := y
  exact h r s'

/-- Programs with equal runs simulate each other from equal states. -/
theorem ProgEq.sim {p q : Prog S (ImpSig.empty S) α} (h : ProgEq ρ p q) (s : HSt S) :
    Sim ρ id id p q s s := by
  unfold Sim
  rw [h s]

end ProgEq

/-- Two bodies of games whose lowerings have equal runs at every replication indices. -/
def Body.LEq (ρ : ParamVal) (b b' : Body S (ImpSig.empty S)) : Prop :=
  ∀ ι, ProgEq ρ (b.lower ρ ι) (b'.lower ρ ι)

/-- `Body.LEq` is reflexive. -/
theorem Body.LEq.refl (ρ : ParamVal) (b : Body S (ImpSig.empty S)) : Body.LEq ρ b b :=
  fun _ => ProgEq.refl _

/-- `Body.LEq` is transitive. -/
theorem Body.LEq.trans {ρ : ParamVal} {b₁ b₂ b₃ : Body S (ImpSig.empty S)}
    (h₁ : Body.LEq ρ b₁ b₂) (h₂ : Body.LEq ρ b₂ b₃) : Body.LEq ρ b₁ b₃ :=
  fun ι => (h₁ ι).trans (h₂ ι)

/-! ## Realization from bodies with equal runs -/

section Realize

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Realization from bodies with equal runs.** A game and the game with its bodies mapped by a
map `T` into bodies with equal runs are indistinguishable with bound `0`. -/
theorem Pkg.realizes_of_leq (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hT : ∀ b, Body.LEq ρ b (T b)) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_mapBody ρ enc G T id (fun _ => True) trivial rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => trivial) fun _ _ _ _ ι _ b _ _ =>
      sim_bind_same ρ _ (fun _ _ => sim_write ((hT b ι).sim _)) _

end Realize

/-! ## Writes of distinct variables -/

/-- Writes of distinct variables at the same indices commute. -/
theorem Mem.write_swap (m : Mem S) (ĩ : List ℕ) {x y : Var} (hxy : x ≠ y) (v w : Val S) :
    (m.write ĩ [(x, v)]).write ĩ [(y, w)] = (m.write ĩ [(y, w)]).write ĩ [(x, v)] := by
  cases m
  simp only [Mem.write, Mem.mk.injEq, and_true]
  grind [Function.update_comm, Function.update_of_ne]

/-! ## Exchanging two instructions -/

/-- The body with its first two instructions exchanged, when both are draws or assignments of
distinct variables and neither term reads the variable the other instruction defines; `none`
otherwise. -/
def Body.swapHead : Body S Imp → Option (Body S Imp)
  | .sample x t (.sample y u k) =>
    if x ≠ y then some (.sample y u (.sample x t k)) else none
  | .sample x t (.assign y m k) =>
    if x ≠ y ∧ m.occurs x = false then some (.assign y m (.sample x t k)) else none
  | .assign x m (.sample y u k) =>
    if x ≠ y ∧ m.occurs y = false then some (.sample y u (.assign x m k)) else none
  | .assign x m (.assign y m' k) =>
    if x ≠ y ∧ m'.occurs x = false ∧ m.occurs y = false then
      some (.assign y m' (.assign x m k))
    else none
  | _ => none

section SwapSound

variable {ρ : ParamVal}

/-- Two draws of distinct variables exchanged keep the runs. -/
theorem Body.leq_swap_ss {x y : Var} (t u : S.Ty) (k : Body S (ImpSig.empty S)) (hxy : x ≠ y) :
    Body.LEq ρ (.sample x t (.sample y u k)) (.sample y u (.sample x t k)) := by
  intro ι s
  have h1 : runL ρ ((Body.sample x t (.sample y u k)).lower ρ ι) s =
      (S.dist t).bind fun v => (S.dist u).bind fun w => runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(x, ⟨t, v⟩)]).write ι.vals [(y, ⟨u, w⟩)], s.2) := rfl
  have h2 : runL ρ ((Body.sample y u (.sample x t k)).lower ρ ι) s =
      (S.dist u).bind fun w => (S.dist t).bind fun v => runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(y, ⟨u, w⟩)]).write ι.vals [(x, ⟨t, v⟩)], s.2) := rfl
  rw [h1, h2, PMF.bind_comm]
  simp only [Mem.write_swap _ _ hxy]

/-- A draw and a following assignment that does not read it, exchanged, keep the runs. -/
theorem Body.leq_swap_sa {x y : Var} (t : S.Ty) (m : Exp S) (k : Body S (ImpSig.empty S))
    (hxy : x ≠ y) (hm : m.occurs x = false) :
    Body.LEq ρ (.sample x t (.assign y m k)) (.assign y m (.sample x t k)) := by
  intro ι s
  have hv : ∀ v : S.Car t, Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [m] =
      Exp.evalList (s.1.env ι) [m] := fun v =>
    Exp.evalList_write_other _ _ _ _ _ [m] (by simp [Exp.occursList, hm])
  have h1 : runL ρ ((Body.sample x t (.assign y m k)).lower ρ ι) s =
      (S.dist t).bind fun v => runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(x, ⟨t, v⟩)]).write ι.vals
          [(y, (Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [m]).headD S.dfltVal)],
          s.2) := rfl
  have h2 : runL ρ ((Body.assign y m (.sample x t k)).lower ρ ι) s =
      (S.dist t).bind fun v => runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(y, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
          [(x, ⟨t, v⟩)], s.2) := rfl
  rw [h1, h2]
  simp only [hv, Mem.write_swap _ _ hxy]

/-- An assignment whose term does not read the variable of a following draw, exchanged with the
draw, keeps the runs. -/
theorem Body.leq_swap_as {x y : Var} (m : Exp S) (u : S.Ty) (k : Body S (ImpSig.empty S))
    (hxy : x ≠ y) (hm : m.occurs y = false) :
    Body.LEq ρ (.assign x m (.sample y u k)) (.sample y u (.assign x m k)) := by
  intro ι s
  have hv : ∀ w : S.Car u, Exp.evalList ((s.1.write ι.vals [(y, ⟨u, w⟩)]).env ι) [m] =
      Exp.evalList (s.1.env ι) [m] := fun w =>
    Exp.evalList_write_other _ _ _ _ _ [m] (by simp [Exp.occursList, hm])
  have h1 : runL ρ ((Body.assign x m (.sample y u k)).lower ρ ι) s =
      (S.dist u).bind fun w => runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
          [(y, ⟨u, w⟩)], s.2) := rfl
  have h2 : runL ρ ((Body.sample y u (.assign x m k)).lower ρ ι) s =
      (S.dist u).bind fun w => runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(y, ⟨u, w⟩)]).write ι.vals
          [(x, (Exp.evalList ((s.1.write ι.vals [(y, ⟨u, w⟩)]).env ι) [m]).headD S.dfltVal)],
          s.2) := rfl
  rw [h1, h2]
  simp only [hv, Mem.write_swap _ _ hxy]

/-- Two assignments of distinct variables, neither term reading the other variable, exchanged,
keep the runs. -/
theorem Body.leq_swap_aa {x y : Var} (m m' : Exp S) (k : Body S (ImpSig.empty S))
    (hxy : x ≠ y) (hm' : m'.occurs x = false) (hm : m.occurs y = false) :
    Body.LEq ρ (.assign x m (.assign y m' k)) (.assign y m' (.assign x m k)) := by
  intro ι s
  have h1 : runL ρ ((Body.assign x m (.assign y m' k)).lower ρ ι) s =
      runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).write ι.vals
          [(y, (Exp.evalList ((s.1.write ι.vals
            [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)]).env ι) [m']).headD
              S.dfltVal)], s.2) := rfl
  have h2 : runL ρ ((Body.assign y m' (.assign x m k)).lower ρ ι) s =
      runL ρ (k.lower ρ ι)
        ((s.1.write ι.vals [(y, (Exp.evalList (s.1.env ι) [m']).headD S.dfltVal)]).write ι.vals
          [(x, (Exp.evalList ((s.1.write ι.vals
            [(y, (Exp.evalList (s.1.env ι) [m']).headD S.dfltVal)]).env ι) [m]).headD
              S.dfltVal)], s.2) := rfl
  rw [h1, h2, Exp.evalList_write_other _ _ _ _ _ [m'] (by simp [Exp.occursList, hm']),
    Exp.evalList_write_other _ _ _ _ _ [m] (by simp [Exp.occursList, hm]),
    Mem.write_swap _ _ hxy]

/-- **Soundness of an exchange.** A body and the body with its first two instructions exchanged
have equal runs. -/
theorem Body.swapHead_sound {b b' : Body S (ImpSig.empty S)} (h : b.swapHead = some b') :
    Body.LEq ρ b b' := by
  unfold Body.swapHead at h
  split at h <;> (try split_ifs at h with hc) <;> cases h
  · exact Body.leq_swap_ss _ _ _ hc
  · exact Body.leq_swap_sa _ _ _ hc.1 hc.2
  · exact Body.leq_swap_as _ _ _ hc.1 hc.2
  · exact Body.leq_swap_aa _ _ _ hc.1 hc.2.1 hc.2.2

end SwapSound

/-! ## Congruence -/

section Congr

variable {ρ : ParamVal} {α : Type}

/-- Equal runs are a congruence for both branches of an `if`. -/
theorem ProgEq.ite {c : Prop} [Decidable c] {p p' q q' : Prog S (ImpSig.empty S) α}
    (h₁ : ProgEq ρ p p') (h₂ : ProgEq ρ q q') :
    ProgEq ρ (if c then p else q) (if c then p' else q') := by
  split <;> assumption

/-- Equal runs of the continuations of `find`s with equal branch conditions. -/
theorem ProgEq.liftBind_find {q q' : FindQ S} (ι : IdxEnv) (hq : q = q')
    {k k' : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α} (h : ∀ r, ProgEq ρ (k r) (k' r)) :
    ProgEq ρ (.liftBind (CvOp.find q ι) k) (.liftBind (CvOp.find q' ι) k') := by
  subst hq
  exact ProgEq.liftBind _ h

/-- Equal runs of the continuations of equal writes. -/
theorem ProgEq.liftBind_write (ĩ : List ℕ) {bs bs' : List (Var × Val S)} (hb : bs = bs')
    {k k' : Unit → Prog S (ImpSig.empty S) α} (h : ProgEq ρ (k ()) (k' ())) :
    ProgEq ρ (.liftBind (CvOp.write ĩ bs) k) (.liftBind (CvOp.write ĩ bs') k') := by
  subst hb
  exact ProgEq.liftBind _ fun _ => h

end Congr

/-! ## Bottom-up rewriting of bodies -/

/-- The image of a body under a partial map, the body itself where the map has none. -/
def tryNode (f : Body S Imp → Option (Body S Imp)) (b : Body S Imp) : Body S Imp :=
  (f b).getD b

mutual

/-- The bottom-up rewrite of a body by a partial node map `f`: the continuations are rewritten,
then `f` is tried at the node. -/
def Body.rw (f : Body S Imp → Option (Body S Imp)) : Body S Imp → Body S Imp
  | .ret ms s => tryNode f (.ret ms s)
  | .yield => tryNode f .yield
  | .abort e => tryNode f (.abort e)
  | .sample x t k => tryNode f (.sample x t (k.rw f))
  | .assign x m k => tryNode f (.assign x m (k.rw f))
  | .letPat p m k₁ k₂ => tryNode f (.letPat p m (k₁.rw f) (k₂.rw f))
  | .setCell c m k => tryNode f (.setCell c m (k.rw f))
  | .ite c k₁ k₂ => tryNode f (.ite c (k₁.rw f) (k₂.rw f))
  | .find bs k => tryNode f (.find (Branches.rw f bs) (k.rw f))
  | .event e ms k => tryNode f (.event e ms (k.rw f))
  | .insert t ms k => tryNode f (.insert t ms (k.rw f))
  | .get t ps c k₁ k₂ => tryNode f (.get t ps c (k₁.rw f) (k₂.rw f))
  | .call xs q ms k => tryNode f (.call xs q ms (k.rw f))
  | .hybrid i n b₁ b₀ => tryNode f (.hybrid i n (b₁.rw f) (b₀.rw f))

/-- `Body.rw` in the bodies of the branches of a `find`. -/
def Branches.rw (f : Body S Imp → Option (Body S Imp)) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.rw f) (Branches.rw f rest)

end

/-- `Branches.rw` keeps the branch conditions. -/
theorem Branches.query_rw (f : Body S Imp → Option (Body S Imp)) :
    ∀ bs : Branches S Imp, (Branches.rw f bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.rw, Branches.query, Branches.query, Branches.query_rw f rest]

section RwSound

variable {ρ : ParamVal} {f : Body S (ImpSig.empty S) → Option (Body S (ImpSig.empty S))}

/-- The image of a body under a node map whose images have equal runs has equal runs. -/
theorem tryNode_leq (hf : ∀ b b', f b = some b' → Body.LEq ρ b b')
    (b : Body S (ImpSig.empty S)) : Body.LEq ρ b (tryNode f b) := by
  unfold tryNode
  cases h : f b with
  | none => exact Body.LEq.refl ρ b
  | some b' => exact hf b b' h

mutual

/-- **Soundness of a bottom-up rewrite.** A rewrite by a node map whose images have equal runs
has equal runs. -/
theorem Body.leq_rw (hf : ∀ b b', f b = some b' → Body.LEq ρ b b') :
    ∀ b : Body S (ImpSig.empty S), Body.LEq ρ b (b.rw f)
  | .ret ms s => tryNode_leq hf _
  | .yield => tryNode_leq hf _
  | .abort e => tryNode_leq hf _
  | .sample x t k => Body.LEq.trans (b₂ := .sample x t (k.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_rw hf k ι) (tryNode_leq hf _)
  | .assign x m k => Body.LEq.trans (b₂ := .assign x m (k.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_rw hf k ι) (tryNode_leq hf _)
  | .letPat p m k₁ k₂ => Body.LEq.trans (b₂ := .letPat p m (k₁.rw f) (k₂.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEq.liftBind _ fun _ => Body.leq_rw hf k₁ ι
        | none => exact Body.leq_rw hf k₂ ι) (tryNode_leq hf _)
  | .setCell c m k => Body.LEq.trans (b₂ := .setCell c m (k.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_rw hf k ι) (tryNode_leq hf _)
  | .ite c k₁ k₂ => Body.LEq.trans (b₂ := .ite c (k₁.rw f) (k₂.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.ite (Body.leq_rw hf k₁ ι) (Body.leq_rw hf k₂ ι))
      (tryNode_leq hf _)
  | .find bs k => Body.LEq.trans (b₂ := .find (Branches.rw f bs) (k.rw f))
      (fun ι => ProgEq.liftBind_find ι (Branches.query_rw f bs).symm fun r => by
        cases r with
        | none => exact Body.leq_rw hf k ι
        | some jv =>
          refine ProgEq.liftBind_write _ ?_ (Branches.leq_rw hf bs jv.1 ι)
          unfold Branches.vars
          rw [Branches.query_rw]) (tryNode_leq hf _)
  | .event e ms k => Body.LEq.trans (b₂ := .event e ms (k.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_rw hf k ι) (tryNode_leq hf _)
  | .insert t ms k => Body.LEq.trans (b₂ := .insert t ms (k.rw f)) (fun ι =>
      ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_rw hf k ι) (tryNode_leq hf _)
  | .get t ps c k₁ k₂ => Body.LEq.trans (b₂ := .get t ps c (k₁.rw f) (k₂.rw f)) (fun ι =>
      ProgEq.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEq.liftBind _ fun _ => Body.leq_rw hf k₁ ι
        | none => exact Body.leq_rw hf k₂ ι) (tryNode_leq hf _)
  | .call _ q _ _ => by cases q
  | .hybrid i n b₁ b₀ => Body.LEq.trans (b₂ := .hybrid i n (b₁.rw f) (b₀.rw f)) (fun ι =>
      ProgEq.ite (Body.leq_rw hf b₁ ι) (Body.leq_rw hf b₀ ι)) (tryNode_leq hf _)

/-- `Body.leq_rw` in the branches of a `find`. -/
theorem Branches.leq_rw (hf : ∀ b b', f b = some b' → Body.LEq ρ b b') :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (ι : IdxEnv),
      ProgEq ρ (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.rw f bs) j)
  | .nil, _, _ => ProgEq.refl _
  | .cons _ _ _ k _, 0, ι => Body.leq_rw hf k ι
  | .cons _ _ _ _ rest, j + 1, ι => Branches.leq_rw hf rest j ι

end

end RwSound

/-! ## Replacing a continuation -/

/-- Replacing a branch body keeps the branch conditions. -/
theorem Branches.query_setChild :
    ∀ (bs : Branches S Imp) (n : ℕ) (b : Body S Imp), (bs.setChild n b).query = bs.query
  | .nil, _, _ => rfl
  | .cons .., 0, _ => rfl
  | .cons us defd c k rest, n + 1, b => by
    rw [Branches.setChild, Branches.query, Branches.query, Branches.query_setChild rest n b]

section SetChild

variable {ρ : ParamVal}

/-- Replacing a branch body by one with equal runs keeps the runs of every branch. -/
theorem Branches.leq_setChild : ∀ (bs : Branches S (ImpSig.empty S)) (n : ℕ)
    (c c' : Body S (ImpSig.empty S)), bs.child? n = some c → Body.LEq ρ c c' →
    ∀ (j : ℕ) (ι : IdxEnv),
      ProgEq ρ (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (bs.setChild n c') j)
  | .nil, _, _, _, _, _, _, _ => ProgEq.refl _
  | .cons .., 0, _, _, hc, h, 0, ι => by
    cases hc
    exact h ι
  | .cons .., 0, _, _, _, _, _ + 1, _ => ProgEq.refl _
  | .cons .., _ + 1, _, _, _, _, 0, _ => ProgEq.refl _
  | .cons _ _ _ _ rest, n + 1, c, c', hc, h, j + 1, ι =>
    Branches.leq_setChild rest n c c' hc h j ι

/-- **Congruence for a continuation.** Replacing a continuation by one with equal runs keeps the
runs. -/
theorem Body.leq_setChild (b : Body S (ImpSig.empty S)) (n : ℕ) (c c' : Body S (ImpSig.empty S))
    (hc : b.child? n = some c) (h : Body.LEq ρ c c') : Body.LEq ρ b (b.setChild n c') := by
  intro ι
  cases b with
  | ret ms s => simp [Body.child?] at hc
  | yield => simp [Body.child?] at hc
  | abort e => simp [Body.child?] at hc
  | sample x t k =>
    rcases n with _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => h ι
    · simp [Body.child?] at hc
  | assign x m k =>
    rcases n with _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => h ι
    · simp [Body.child?] at hc
  | letPat p m k₁ k₂ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEq.liftBind _ fun _ => h ι
        | none => exact ProgEq.refl _
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEq.refl _
        | none => exact h ι
    · simp [Body.child?] at hc
  | setCell cl m k =>
    rcases n with _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => h ι
    · simp [Body.child?] at hc
  | ite e k₁ k₂ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.ite (h ι) (ProgEq.refl _)
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.ite (ProgEq.refl _) (h ι)
    · simp [Body.child?] at hc
  | find bs k =>
    simp only [Body.child?] at hc
    simp only [Body.setChild]
    split_ifs at hc ⊢ with hn
    · cases hc
      exact ProgEq.liftBind _ fun r => by
        cases r with
        | none => exact h ι
        | some jv => exact ProgEq.refl _
    · exact ProgEq.liftBind_find ι (Branches.query_setChild bs n c').symm fun r => by
        cases r with
        | none => exact ProgEq.refl _
        | some jv =>
          refine ProgEq.liftBind_write _ ?_ (Branches.leq_setChild bs n c c' hc h jv.1 ι)
          unfold Branches.vars
          rw [Branches.query_setChild]
  | event e ms k =>
    rcases n with _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => h ι
    · simp [Body.child?] at hc
  | insert t ms k =>
    rcases n with _ | n
    · cases hc
      exact ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => h ι
    · simp [Body.child?] at hc
  | get t ps e k₁ k₂ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEq.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEq.liftBind _ fun _ => h ι
        | none => exact ProgEq.refl _
    · cases hc
      exact ProgEq.liftBind _ fun r => by
        cases r with
        | some bs => exact ProgEq.refl _
        | none => exact h ι
    · simp [Body.child?] at hc
  | call xs q ms k => cases q
  | hybrid i k b₁ b₀ =>
    rcases n with _ | _ | n
    · cases hc
      exact ProgEq.ite (h ι) (ProgEq.refl _)
    · cases hc
      exact ProgEq.ite (ProgEq.refl _) (h ι)
    · simp [Body.child?] at hc

end SetChild

/-! ## The pass `swap` -/

/-- The body with the two instructions at the path `p` exchanged by `Body.swapHead`; the body
itself when the path leads nowhere or the exchange is refused. -/
def Body.swapAt : Path → Body S Imp → Body S Imp
  | [], b => tryNode Body.swapHead b
  | n :: p, b => match b.child? n with
    | some c => b.setChild n (Body.swapAt p c)
    | none => b

/-- An exchange at a path keeps the runs. -/
theorem Body.leq_swapAt {ρ : ParamVal} :
    ∀ (p : Path) (b : Body S (ImpSig.empty S)), Body.LEq ρ b (b.swapAt p)
  | [], b => tryNode_leq (fun _ _ h => Body.swapHead_sound h) b
  | n :: p, b => by
    rw [Body.swapAt]
    split
    · rename_i c hc
      exact Body.leq_setChild b n c _ hc (Body.leq_swapAt p c)
    · exact Body.LEq.refl ρ b

/-- **EasyCrypt's `swap`.** The two instructions at the path `p` of every declaration body
exchanged; `none` when no body changes. -/
def swap (p : Path) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.mapBody (Body.swapAt p) = P then none else some (P.mapBody (Body.swapAt p))

/-- **Soundness of `swap`.** A game and the game `swap p` returns are indistinguishable with
bound `0`. -/
theorem swap_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (p : Path)
    (h : swap p G = some G') : Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold swap at h
  split_ifs at h
  cases h
  exact Pkg.realizes_of_leq ρ enc G _ (Body.leq_swapAt p)

/-! ## Eager and lazy draws in a body -/

/-- The body `x <-R t; b` with the draw moved below every following draw or assignment it can be
exchanged with, and into both branches of an `if` whose condition does not read `x`. -/
def Body.pushDraw (x : Var) (t : S.Ty) : Body S Imp → Body S Imp
  | .sample y u k =>
    if x ≠ y then .sample y u (Body.pushDraw x t k) else .sample x t (.sample y u k)
  | .assign y m k =>
    if x ≠ y ∧ m.occurs x = false then .assign y m (Body.pushDraw x t k)
    else .sample x t (.assign y m k)
  | .ite c k₁ k₂ =>
    if c.occurs x = false then .ite c (Body.pushDraw x t k₁) (Body.pushDraw x t k₂)
    else .sample x t (.ite c k₁ k₂)
  | .ret ms s => .sample x t (.ret ms s)
  | .yield => .sample x t .yield
  | .abort e => .sample x t (.abort e)
  | .letPat p m k₁ k₂ => .sample x t (.letPat p m k₁ k₂)
  | .setCell c m k => .sample x t (.setCell c m k)
  | .find bs k => .sample x t (.find bs k)
  | .event e ms k => .sample x t (.event e ms k)
  | .insert tb ms k => .sample x t (.insert tb ms k)
  | .get tb ps c k₁ k₂ => .sample x t (.get tb ps c k₁ k₂)
  | .call xs q ms k => .sample x t (.call xs q ms k)
  | .hybrid i n b₁ b₀ => .sample x t (.hybrid i n b₁ b₀)

section Lazy

variable {ρ : ParamVal}

/-- A draw before an `if` whose condition does not read the drawn variable is the draw in both
branches. -/
theorem Body.leq_sample_ite {x : Var} (t : S.Ty) (c : Exp S) (k₁ k₂ : Body S (ImpSig.empty S))
    (hc : c.occurs x = false) :
    Body.LEq ρ (.sample x t (.ite c k₁ k₂)) (.ite c (.sample x t k₁) (.sample x t k₂)) := by
  intro ι s
  have hce : ∀ v : S.Car t, Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c] =
      Exp.evalList (s.1.env ι) [c] := fun v =>
    Exp.evalList_write_other _ _ _ _ _ [c] (by simp [Exp.occursList, hc])
  have h1 : runL ρ ((Body.sample x t (.ite c k₁ k₂)).lower ρ ι) s =
      (S.dist t).bind fun v => runL ρ
        (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
          k₁.lower ρ ι else k₂.lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2) := by
    change (S.dist t).bind (fun v => runL ρ
      (if (Exp.evalList ((s.1.write ι.vals [(x, ⟨t, v⟩)]).env ι) [c]).headD S.dfltVal =
        S.boolVal true then k₁.lower ρ ι else k₂.lower ρ ι)
      (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) = _
    simp only [hce]
  have h2 : runL ρ ((Body.ite c (.sample x t k₁) (.sample x t k₂)).lower ρ ι) s =
      runL ρ (if (Exp.evalList (s.1.env ι) [c]).headD S.dfltVal = S.boolVal true then
        (Body.sample x t k₁).lower ρ ι else (Body.sample x t k₂).lower ρ ι) s := rfl
  rw [h1, h2]
  split_ifs <;> rfl

/-- **Soundness of a lazy move.** A draw moved by `Body.pushDraw` keeps the runs. -/
theorem Body.leq_pushDraw (x : Var) (t : S.Ty) :
    ∀ b : Body S (ImpSig.empty S), Body.LEq ρ (.sample x t b) (b.pushDraw x t)
  | .sample y u k => by
    rw [Body.pushDraw]
    split_ifs with h
    · exact (Body.leq_swap_ss t u k h).trans fun ι =>
        ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_pushDraw x t k ι
    · exact Body.LEq.refl _ _
  | .assign y m k => by
    rw [Body.pushDraw]
    split_ifs with h
    · exact (Body.leq_swap_sa t m k h.1 h.2).trans fun ι =>
        ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_pushDraw x t k ι
    · exact Body.LEq.refl _ _
  | .ite c k₁ k₂ => by
    rw [Body.pushDraw]
    split_ifs with h
    · exact (Body.leq_sample_ite t c k₁ k₂ h).trans fun ι => ProgEq.liftBind _ fun _ =>
        ProgEq.ite (Body.leq_pushDraw x t k₁ ι) (Body.leq_pushDraw x t k₂ ι)
    · exact Body.LEq.refl _ _
  | .ret .. | .yield | .abort _ | .letPat .. | .setCell .. | .find .. | .event ..
  | .insert .. | .get .. | .call .. | .hybrid .. => Body.LEq.refl _ _

end Lazy

/-- The node map of `lazify x`: a draw of `x` moved down by `Body.pushDraw`. -/
def Body.lazyNode (x : Var) : Body S Imp → Option (Body S Imp)
  | .sample y t k => if y = x then some (k.pushDraw x t) else none
  | _ => none

/-- The node map of `moveUp x`: a draw of `x` exchanged with the instruction before it. -/
def Body.upNode (x : Var) (b : Body S Imp) : Option (Body S Imp) :=
  match b with
  | .sample _ _ (.sample y _ _) | .assign _ _ (.sample y _ _) =>
    if y = x then b.swapHead else none
  | _ => none

/-- The images of `Body.lazyNode` have equal runs. -/
theorem Body.lazyNode_sound {ρ : ParamVal} (x : Var) {b b' : Body S (ImpSig.empty S)}
    (h : Body.lazyNode x b = some b') : Body.LEq ρ b b' := by
  unfold Body.lazyNode at h
  split at h
  · split_ifs at h with hy
    cases h
    subst hy
    exact Body.leq_pushDraw _ _ _
  · cases h

/-- The images of `Body.upNode` have equal runs. -/
theorem Body.upNode_sound {ρ : ParamVal} (x : Var) {b b' : Body S (ImpSig.empty S)}
    (h : Body.upNode x b = some b') : Body.LEq ρ b b' := by
  unfold Body.upNode at h
  split at h <;> (try split_ifs at h) <;> first | cases h | exact Body.swapHead_sound h

/-- **Lazy sampling in a body.** Every draw of `x` moved down to its first use: below the
draws and assignments it can be exchanged with, and into both branches of an `if` whose
condition does not read `x`; `none` when no body changes. -/
def lazify (x : Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.mapBody (Body.rw (Body.lazyNode x)) = P then none
  else some (P.mapBody (Body.rw (Body.lazyNode x)))

/-- **Eager sampling in a body.** Every draw of `x` moved up above the draws and assignments
before it that it can be exchanged with; `none` when no body changes. -/
def moveUp (x : Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.mapBody (Body.rw (Body.upNode x)) = P then none
  else some (P.mapBody (Body.rw (Body.upNode x)))

/-- **Soundness of `lazify`.** A game and the game `lazify x` returns are indistinguishable
with bound `0`. -/
theorem lazify_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (x : Var)
    (h : lazify x G = some G') : Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold lazify at h
  split_ifs at h
  cases h
  exact Pkg.realizes_of_leq ρ enc G _ (Body.leq_rw fun _ _ h => Body.lazyNode_sound x h)

/-- **Soundness of `moveUp`.** A game and the game `moveUp x` returns are indistinguishable
with bound `0`. -/
theorem moveUp_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (x : Var)
    (h : moveUp x G = some G') : Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold moveUp at h
  split_ifs at h
  cases h
  exact Pkg.realizes_of_leq ρ enc G _ (Body.leq_rw fun _ _ h => Body.upNode_sound x h)

end CatCrypt.GameLang

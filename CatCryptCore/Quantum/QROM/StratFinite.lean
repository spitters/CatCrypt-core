/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratAbsorb
public import CatCryptCore.Quantum.QROM.SigGameStratNF

/-!
# A finite control state from a finite invariant

The link of a strategy without signing calls with the general forger
(`qEUFCMAStrat_zero_le_gen`) needs an equivalence of the control state of the strategy with a
finite type. A strategy whose control state is infinite, such as the absorbing environment,
whose states carry counters and a suspended program, still reaches finitely many states along a
bounded run.

An environment restricted to a set `Inv` of control states that holds initially and that its
steps keep (`QStrat.restrict`) reads its state in the subtype of `Inv`; the inclusion of the
subtype is a morphism of environments, so the accumulated view, the winning probability of a
strategy and the EUF-CMA advantage of a strategy are unchanged. When the subtype is finite the
link applies to the restricted strategy.

## Main definitions

* `stRetr`, `stratRestrict` — an environment with its control state read in a subtype
* `RWProg.subs` — the subtrees of a program over the random oracle
* `absInv` — the control states of the absorbing environment within a budget
* `absProgs`, `absProgsPk` — the programs that the absorbing environment suspends

## Main results

* `viewAcc_hom` — the accumulated view under a morphism of environments
* `qEUFCMAStrat_restrict` — the EUF-CMA advantage of a strategy and of its restriction
* `qEUFCMAStrat_zero_le_gen_of_inv` — the link at a strategy with a finite invariant set
* `RWProg.subs_finite`, `RWProg.mem_subs_trans`, `RWProg.progAfter_mem_subs` — the subtrees of a
  program are finite, closed under subtrees and contain the program after an operation
* `absInv_finite`, `absInv_init`, `absNext_branch_inv`, `absObs_branch_inv` — the invariant of
  the absorbing environment is finite, holds initially and is kept by its steps
* `absProgs_finite`, `sig_mem_absProgs`, `progAfter_mem_absProgs`, `absInv_absProgs_finite` —
  the suspended programs are finite, contain the programs of the signer and are closed under
  operations, so the invariant at them is a finite type
* `qEUFCMAStrat_absorb_zero_le_gen` — the absorbed strategy is a general forger
* `absProgsPk_finite`, `absInv_absProgsPk_finite`, `qEUFCMAStrat_absorbPk_zero_le_gen` — the
  same for a finite family of signers indexed by the public key
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open _root_.Quantum CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Morphisms of environments -/

section Relabel

variable {H : Type} [Fintype H] [DecidableEq H] {τ ζ ζ' E O : Type} {d : ℕ}

/-- **The accumulated view under a morphism of environments.** A map of control states that
sends the initial state of `G₁` to that of `G₂`, commutes with the steps and carries the
acceptance measurement of `G₂` back to that of `G₁` keeps the acceptance probability. -/
theorem viewAcc_hom (S : QSys H τ E O d) (G₁ : QStratAcc ζ E O d) (G₂ : QStratAcc ζ' E O d)
    (f : ζ → ζ') (hr : G₁.strat.rounds = G₂.strat.rounds) (hinit : G₁.init = G₂.init)
    (hz : f G₁.strat.init = G₂.strat.init)
    (hn : ∀ z, (G₁.strat.next z).bind (fun p => SubInstrument.pure (f p.1, p.2)) =
      G₂.strat.next (f z))
    (ho : ∀ z o, (G₁.strat.obs z o).bind (fun z' => SubInstrument.pure (f z')) =
      G₂.strat.obs (f z) o)
    (hp : ∀ z, G₁.post z = G₂.post (f z)) :
    viewAcc S G₁ = viewAcc S G₂ := by
  unfold viewAcc
  rw [hinit, ← qview_hom S G₁.strat G₂.strat f hr hz hn ho]
  refine congrArg (fun C => CPComp.prTrue C G₂.init) ?_
  simp only [CPComp.qbind, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  exact congrArg _ (funext hp)

end Relabel

/-! ## An environment on a set of control states -/

section Restrict

variable {ζ E O : Type} {d : ℕ}

open Classical in
/-- The control state `z` read in the subtype of `Inv`, read as `z₀` outside `Inv`. -/
def stRetr (Inv : ζ → Prop) {z₀ : ζ} (h0 : Inv z₀) (z : ζ) : {z // Inv z} :=
  if h : Inv z then ⟨z, h⟩ else ⟨z₀, h0⟩

/-- A state of `Inv` is read as itself. -/
theorem stRetr_val (Inv : ζ → Prop) {z₀ : ζ} (h0 : Inv z₀) {z : ζ} (h : Inv z) :
    (stRetr Inv h0 z : ζ) = z := by
  simp [stRetr, h]

/-- **An environment on a set of control states.** `stratRestrict Z Inv h0` runs `Z` with its
control state read in the subtype of `Inv`. -/
def stratRestrict (Z : QStrat ζ E O d) (Inv : ζ → Prop) (h0 : Inv Z.init) :
    QStrat {z // Inv z} E O d where
  rounds := Z.rounds
  init := ⟨Z.init, h0⟩
  next z := CPComp.qbind (Z.next z.1) fun p => CPComp.qpure (stRetr Inv h0 p.1, p.2)
  obs z o := CPComp.qbind (Z.obs z.1 o) fun z' => CPComp.qpure (stRetr Inv h0 z')

/-- The inclusion of the subtype commutes with the choice of the next event of a restricted
environment, when every event reached from a state of `Inv` keeps `Inv`. -/
theorem restrict_next_hom (Z : QStrat ζ E O d) (Inv : ζ → Prop) (h0 : Inv Z.init)
    (hnext : ∀ z p, Inv z → (Z.next z).branch p ≠ 0 → Inv p.1) (z : {z // Inv z}) :
    ((stratRestrict Z Inv h0).next z).bind (fun p => SubInstrument.pure ((p.1 : ζ), p.2)) =
      Z.next (z : ζ) := by
  simp only [stratRestrict, CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  refine Eq.trans (bind_congr_of_branch fun p hp => ?_) (SubInstrument.bind_pure _)
  rw [stRetr_val Inv h0 (hnext (z : ζ) p z.2 hp)]

/-- The inclusion of the subtype commutes with the observation of a restricted environment,
when every state reached from a state of `Inv` keeps `Inv`. -/
theorem restrict_obs_hom (Z : QStrat ζ E O d) (Inv : ζ → Prop) (h0 : Inv Z.init)
    (hobs : ∀ z o z', Inv z → (Z.obs z o).branch z' ≠ 0 → Inv z') (z : {z // Inv z}) (o : O) :
    ((stratRestrict Z Inv h0).obs z o).bind (fun z' => SubInstrument.pure ((z' : ζ))) =
      Z.obs (z : ζ) o := by
  simp only [stratRestrict, CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  refine Eq.trans (bind_congr_of_branch fun z' hz' => ?_) (SubInstrument.bind_pure _)
  rw [stRetr_val Inv h0 (hobs (z : ζ) o z' z.2 hz')]

end Restrict


/-! ## The EUF-CMA advantage of a restricted strategy -/

section Game

variable {m n w c a T : ℕ} [NeZero n] {Msg PK SK Sig X Y ζ : Type}

omit [NeZero n] in
/-- The inclusion of the subtype commutes with the choice of the next event of the logged
restricted environment. -/
theorem loggedStrat_restrict_next_hom (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (Inv : ζ → Prop) (h0 : Inv Z.init)
    (hnext : ∀ z p, Inv z → (Z.next z).branch p ≠ 0 → Inv p.1)
    (s : {z // Inv z} × List (Fin c)) :
    ((loggedStrat (stratRestrict Z Inv h0)).next s).bind
        (fun q => SubInstrument.pure (((q.1.1 : ζ), q.1.2), q.2)) =
      (loggedStrat Z).next ((s.1 : ζ), s.2) := by
  simp only [loggedStrat, CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  rw [← restrict_next_hom Z Inv h0 hnext s.1]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]

omit [NeZero n] in
/-- The inclusion of the subtype commutes with the observation of the logged restricted
environment. -/
theorem loggedStrat_restrict_obs_hom (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (Inv : ζ → Prop) (h0 : Inv Z.init)
    (hobs : ∀ z o z', Inv z → (Z.obs z o).branch z' ≠ 0 → Inv z')
    (s : {z // Inv z} × List (Fin c)) (o : QROMOut a) :
    ((loggedStrat (stratRestrict Z Inv h0)).obs s o).bind
        (fun q => SubInstrument.pure ((q.1 : ζ), q.2)) =
      (loggedStrat Z).obs ((s.1 : ζ), s.2) o := by
  simp only [loggedStrat, CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc,
    SubInstrument.pure_bind]
  rw [← restrict_obs_hom Z Inv h0 hobs s.1 o]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- **The winning probability of a restricted strategy.** A strategy and its restriction to a
set of control states that holds initially and that its steps keep win with the same
probability. -/
theorem prForgeStrat_restrict [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (k : ℕ) (Inv : ζ → Prop) (h0 : ∀ pk, Inv (Z pk).init)
    (hnext : ∀ pk z p, Inv z → ((Z pk).next z).branch p ≠ 0 → Inv p.1)
    (hobs : ∀ pk z o z', Inv z → ((Z pk).obs z o).branch z' ≠ 0 → Inv z')
    (ks : PK × SK) (H : Fin m → Fin n) :
    prForgeStrat S eX eY eQ eA Z ρ forge k ks H =
      prForgeStrat S eX eY eQ eA (fun pk => stratRestrict (Z pk) Inv (h0 pk)) ρ
        (fun pk z => forge pk (z : ζ)) k ks H := by
  unfold prForgeStrat
  refine (viewAcc_hom _ _ _ (fun q => ((q.1 : ζ), q.2)) ?hr ?hi ?hz ?hn ?ho ?hp).symm
  case hn => exact loggedStrat_restrict_next_hom (Z ks.1) Inv (h0 ks.1) (hnext ks.1)
  case ho => exact loggedStrat_restrict_obs_hom (Z ks.1) Inv (h0 ks.1) (hobs ks.1)
  case hr => rfl
  case hi => rfl
  case hz => rfl
  case hp => exact fun _ => rfl

/-- **The EUF-CMA advantage of a restricted strategy.** A strategy and its restriction to a set
of control states that holds initially and that its steps keep have the same advantage. -/
theorem qEUFCMAStrat_restrict [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (k : ℕ) (Inv : ζ → Prop) (h0 : ∀ pk, Inv (Z pk).init)
    (hnext : ∀ pk z p, Inv z → ((Z pk).next z).branch p ≠ 0 → Inv p.1)
    (hobs : ∀ pk z o z', Inv z → ((Z pk).obs z o).branch z' ≠ 0 → Inv z') :
    qEUFCMAStrat S eX eY eQ eA Z ρ forge k =
      qEUFCMAStrat S eX eY eQ eA (fun pk => stratRestrict (Z pk) Inv (h0 pk)) ρ
        (fun pk z => forge pk (z : ζ)) k := by
  unfold qEUFCMAStrat
  simp only [prForgeStrat_restrict S eX eY eQ eA Z ρ forge k Inv h0 hnext hobs]

/-- **A strategy with a finite invariant set is a general forger.** A strategy without signing
calls whose control states of a set that holds initially and that its steps keep form a finite
type wins with at most the advantage of `stratGen` at its restriction. -/
theorem qEUFCMAStrat_zero_le_gen_of_inv [NeZero m] [NeZero c] [DecidableEq Msg] [Fintype Msg]
    [Inhabited Sig] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (q : ℕ) (hq : ∀ pk, (Z pk).rounds ≤ q) (Inv : ζ → Prop) [Finite {z // Inv z}]
    (h0 : ∀ pk, Inv (Z pk).init)
    (hnext : ∀ pk z p, Inv z → ((Z pk).next z).branch p ≠ 0 → Inv p.1)
    (hobs : ∀ pk z o z', Inv z → ((Z pk).obs z o).branch z' ≠ 0 → Inv z') :
    qEUFCMAStrat S eX eY eQ eA Z ρ forge 0 ≤
      qEUFCMAAdvantageGen S eX eY eQ eA
        (stratGen (Finite.equivFin {z // Inv z}) eQ eA
          (fun pk => stratRestrict (Z pk) Inv (h0 pk)) ρ (fun pk z => forge pk (z : ζ)) q) := by
  rw [qEUFCMAStrat_restrict S eX eY eQ eA Z ρ forge 0 Inv h0 hnext hobs]
  exact qEUFCMAStrat_zero_le_gen S eX eY eQ eA (Finite.equivFin _) _ ρ _ q hq

end Game

/-! ## The subtrees of a program -/

section Subs

variable {m n : ℕ} {α : Type}

/-- The subtrees of a program: the program itself and the subtrees of its continuations. -/
def RWProg.subs : RWProg m n α → Set (RWProg m n α)
  | .ret r => {.ret r}
  | .read x k => insert (.read x k) (⋃ v, (k v).subs)
  | .write x v k => insert (.write x v k) k.subs

/-- A program is a subtree of itself. -/
theorem RWProg.self_mem_subs (P : RWProg m n α) : P ∈ P.subs := by
  cases P <;> simp [RWProg.subs]

/-- A program has finitely many subtrees. -/
theorem RWProg.subs_finite (P : RWProg m n α) : P.subs.Finite := by
  induction P with
  | ret r => simp only [RWProg.subs]; exact Set.finite_singleton _
  | read x k ih => simp only [RWProg.subs]; exact (Set.finite_iUnion ih).insert _
  | write x v k ih => simp only [RWProg.subs]; exact ih.insert _

/-- A subtree of a subtree is a subtree. -/
theorem RWProg.mem_subs_trans {P Q R : RWProg m n α} (hQ : Q ∈ P.subs) (hR : R ∈ Q.subs) :
    R ∈ P.subs := by
  revert hQ
  induction P with
  | ret r =>
    intro hQ
    simp only [RWProg.subs, Set.mem_singleton_iff] at hQ
    exact hQ ▸ hR
  | read x k ih =>
    intro hQ
    rw [RWProg.subs, Set.mem_insert_iff] at hQ
    rcases hQ with rfl | hQ
    · exact hR
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.1 hQ
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨v, ih v hv⟩)
  | write x v k ih =>
    intro hQ
    rw [RWProg.subs, Set.mem_insert_iff] at hQ
    rcases hQ with rfl | hQ
    · exact hR
    · exact Set.mem_insert_of_mem _ (ih hQ)

/-- The program after an operation is a subtree. -/
theorem RWProg.progAfter_mem_subs (p : Fin m → Option (Fin n)) (P : RWProg m n α) (v : Fin n) :
    progAfter p P v ∈ P.subs := by
  cases P with
  | ret r => simp only [progAfter, RWProg.subs, Set.mem_singleton_iff]
  | read x k =>
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨_, RWProg.self_mem_subs _⟩)
  | write x v k => exact Set.mem_insert_of_mem _ (RWProg.self_mem_subs _)

end Subs

/-! ## A finite invariant for the absorbing environment -/

section AbsFin

variable {m n w c a : ℕ} [NeZero m] [NeZero n] {σ ζ : Type}

/-- The control states of the absorbing environment with at most `J` activations of the
environment left, at most `r` activations left in the round and a suspended program in
`Ps`. -/
def absInv (J r : ℕ) (Ps : Set (RWProg m n (σ × Fin a))) : AbsSt ζ σ m n a → Prop
  | .run _ _ _ j => j ≤ J
  | .qry _ _ _ j => j ≤ J
  | .rnd _ _ _ j P => j ≤ J ∧ P ∈ Ps
  | .prog _ _ _ j P i => j ≤ J ∧ P ∈ Ps ∧ i ≤ r
  | .pad _ _ _ => True

/-- A finite type indexing the control states of `absInv J r Ps`. -/
abbrev AbsCode (ζ σ : Type) (m n a J r : ℕ) (Ps : Set (RWProg m n (σ × Fin a))) : Type :=
  ζ × σ × (Fin m → Option (Fin n)) ×
    (Fin (J + 1) ⊕ Fin (J + 1) ⊕ (Fin (J + 1) × Ps) ⊕ (Fin (J + 1) × Ps × Fin (r + 1)) ⊕ Unit)

/-- The control state of a code. -/
def absDecode (J r : ℕ) (Ps : Set (RWProg m n (σ × Fin a))) :
    AbsCode ζ σ m n a J r Ps → AbsSt ζ σ m n a
  | (z, s, p, .inl j) => .run z s p j
  | (z, s, p, .inr (.inl j)) => .qry z s p j
  | (z, s, p, .inr (.inr (.inl (j, P)))) => .rnd z s p j P
  | (z, s, p, .inr (.inr (.inr (.inl (j, P, i))))) => .prog z s p j P i
  | (z, s, p, .inr (.inr (.inr (.inr ())))) => .pad z s p

omit [NeZero m] [NeZero n] in
/-- **The invariant is finite.** The control states of `absInv J r Ps` form a finite set when
the state of the environment, the state of the signer and the set `Ps` are finite. -/
theorem absInv_finite [Finite ζ] [Finite σ] (J r : ℕ) (Ps : Set (RWProg m n (σ × Fin a)))
    (hPs : Ps.Finite) : {st : AbsSt ζ σ m n a | absInv (a := a) J r Ps st}.Finite := by
  have hfin : Finite Ps := hPs.to_subtype
  refine Set.Finite.subset (Set.finite_range (absDecode (ζ := ζ) J r Ps)) ?_
  rintro st hst
  simp only [Set.mem_ofPred_eq] at hst
  cases st with
  | run z s p j => exact ⟨(z, s, p, .inl ⟨j, Nat.lt_succ_of_le hst⟩), rfl⟩
  | qry z s p j => exact ⟨(z, s, p, .inr (.inl ⟨j, Nat.lt_succ_of_le hst⟩)), rfl⟩
  | rnd z s p j Q =>
    exact ⟨(z, s, p, .inr (.inr (.inl (⟨j, Nat.lt_succ_of_le hst.1⟩, ⟨Q, hst.2⟩)))), rfl⟩
  | prog z s p j Q i =>
    exact ⟨(z, s, p, .inr (.inr (.inr (.inl (⟨j, Nat.lt_succ_of_le hst.1⟩, ⟨Q, hst.2.1⟩,
      ⟨i, Nat.lt_succ_of_le hst.2.2⟩))))), rfl⟩
  | pad z s p => exact ⟨(z, s, p, .inr (.inr (.inr (.inr ())))), rfl⟩

/-- The initial control state of the absorbing environment lies in the invariant. -/
theorem absInv_init (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K J : ℕ)
    (Ps : Set (RWProg m n (σ × Fin a)))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (hJ : G.strat.rounds ≤ J) :
    absInv (a := a) J r Ps (absorbAcc (w := w) s₀ sig r K G).strat.init := hJ

/-- The outcomes with a nonzero branch of a sequence satisfy a predicate when those of every
continuation reached with a nonzero branch do. -/
theorem branch_ne_imp_of_bind {A B C α β : Type} [Fintype A] [Fintype B] [Fintype C]
    {p : SubInstrument A B α} {k : α → SubInstrument B C β} {Q : β → Prop} {b : β}
    (h : ∀ x, p.branch x ≠ 0 → ∀ y, (k x).branch y ≠ 0 → Q y) (hb : (p.bind k).branch b ≠ 0) :
    Q b := by
  by_contra hq
  refine hb (branch_bind_eq_zero_of fun x hx => ?_)
  by_contra hk
  exact hq (h x hx b hk)

/-- An outcome with a nonzero branch of a trivial instrument is its value. -/
theorem eq_of_branch_qpure_ne {d : ℕ} {α : Type} {x y : α}
    (h : (CPComp.qpure (d := d) x).branch y ≠ 0) : y = x := by
  by_contra hne
  exact h (SubInstrument.branch_pure_of_ne hne)

/-- An outcome with a nonzero branch of a sequence that ends in a trivial instrument satisfies
every predicate that the values of that instrument satisfy. -/
theorem imp_of_bind_qpure {d : ℕ} {α β : Type} (Q : β → Prop) {C : CPComp d α} {g : α → β}
    {b : β} (hb : (CPComp.qbind C fun x => CPComp.qpure (g x)).branch b ≠ 0)
    (h : ∀ x, Q (g x)) : Q b := by
  refine branch_ne_imp_of_bind (Q := Q) (fun x _ y hy => ?_) hb
  rw [eq_of_branch_qpure_ne hy]
  exact h x

omit [NeZero m] [NeZero n] in
/-- Every control state reached at the end of a round has the activations of the environment
left, so it lies in the invariant. -/
theorem absFinish_branch_inv (J r : ℕ) (Ps : Set (RWProg m n (σ × Fin a)))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (z : ζ) (s : σ)
    (p : Fin m → Option (Fin n)) (j : ℕ) (hj : j ≤ J) (P : RWProg m n (σ × Fin a))
    (st' : AbsSt ζ σ m n a) (hp : (absFinish (w := w) G z s p j P).branch st' ≠ 0) :
    absInv J r Ps st' := by
  cases P with
  | ret q =>
    simp only [absFinish] at hp
    exact imp_of_bind_qpure (absInv J r Ps) hp (fun _ => hj)
  | read x k =>
    simp only [absFinish] at hp
    rw [eq_of_branch_qpure_ne hp]
    exact hj
  | write x v k =>
    simp only [absFinish] at hp
    rw [eq_of_branch_qpure_ne hp]
    exact hj

/-- The choice of the next event of the absorbing environment keeps the invariant. -/
theorem absNext_branch_inv (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r J : ℕ)
    (Ps : Set (RWProg m n (σ × Fin a))) (hsig : ∀ s y, sig s y ∈ Ps)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (st : AbsSt ζ σ m n a)
    (p : AbsSt ζ σ m n a × QROMEvent c) (hst : absInv J r Ps st)
    (hp : (absNext (w := w) G sig st).branch p ≠ 0) : absInv J r Ps p.1 := by
  cases st with
  | run z s q j =>
    cases j with
    | zero =>
      simp only [absNext] at hp
      refine branch_ne_imp_of_bind (Q := fun x => absInv J r Ps x.1) (fun _ _ y hy => ?_) hp
      rw [eq_of_branch_qpure_ne hy]
      trivial
    | succ j =>
      simp only [absNext] at hp
      refine branch_ne_imp_of_bind (Q := fun x => absInv J r Ps x.1) (fun ze _ y hy => ?_) hp
      obtain ⟨z', e⟩ := ze
      cases e with
      | query =>
        refine branch_ne_imp_of_bind (Q := fun x => absInv J r Ps x.1) (fun _ _ y' hy' => ?_) hy
        rw [eq_of_branch_qpure_ne hy']
        exact Nat.le_of_succ_le hst
      | round y' =>
        refine branch_ne_imp_of_bind (Q := fun x => absInv J r Ps x.1) (fun _ _ y' hy' => ?_) hy
        rw [eq_of_branch_qpure_ne hy']
        exact ⟨Nat.le_of_succ_le hst, hsig _ _⟩
  | qry z s q j =>
    simp only [absNext] at hp
    exact imp_of_bind_qpure (fun x => absInv J r Ps x.1) hp (fun _ => hst)
  | rnd z s q j P =>
    simp only [absNext] at hp
    exact imp_of_bind_qpure (fun x => absInv J r Ps x.1) hp (fun _ => hst)
  | prog z s q j P i =>
    simp only [absNext] at hp
    exact imp_of_bind_qpure (fun x => absInv J r Ps x.1) hp (fun _ => hst)
  | pad z s q =>
    simp only [absNext] at hp
    exact imp_of_bind_qpure (fun x => absInv J r Ps x.1) hp (fun _ => hst)

/-- The observation of the absorbing environment keeps the invariant. -/
theorem absObs_branch_inv (r J : ℕ) (Ps : Set (RWProg m n (σ × Fin a)))
    (hPs : ∀ P ∈ Ps, ∀ (q : Fin m → Option (Fin n)) (v : Fin n), progAfter q P v ∈ Ps)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (st : AbsSt ζ σ m n a)
    (o : QROMOut a) (st' : AbsSt ζ σ m n a) (hst : absInv J r Ps st)
    (hp : (absObs (w := w) (σ := σ) G r st o).branch st' ≠ 0) : absInv J r Ps st' := by
  cases st with
  | run z s q j =>
    simp only [absObs] at hp
    rw [eq_of_branch_qpure_ne hp]
    exact hst
  | qry z s q j =>
    simp only [absObs] at hp
    refine branch_ne_imp_of_bind (Q := absInv J r Ps) (fun _ _ y hy => ?_) hp
    exact imp_of_bind_qpure (absInv J r Ps) hy (fun _ => hst)
  | rnd z s q j P =>
    simp only [absObs] at hp
    refine branch_ne_imp_of_bind (Q := absInv J r Ps) (fun _ _ y hy => ?_) hp
    split at hy
    · exact absFinish_branch_inv J r Ps G z s q j hst.1 P y hy
    · rw [eq_of_branch_qpure_ne hy]
      exact ⟨hst.1, hst.2, Nat.sub_le r 1⟩
  | prog z s q j P i =>
    cases i with
    | zero =>
      simp only [absObs] at hp
      refine branch_ne_imp_of_bind (Q := absInv J r Ps) (fun v _ y hy => ?_) hp
      exact absFinish_branch_inv J r Ps G z s (tabAfter q P) j hst.1 (progAfter q P v) y hy
    | succ i =>
      simp only [absObs] at hp
      refine branch_ne_imp_of_bind (Q := absInv J r Ps) (fun v _ y hy => ?_) hp
      rw [eq_of_branch_qpure_ne hy]
      exact ⟨hst.1, hPs P hst.2.1 q v, Nat.le_of_succ_le hst.2.2⟩
  | pad z s q =>
    simp only [absObs] at hp
    exact imp_of_bind_qpure (absInv J r Ps) hp (fun _ => trivial)

end AbsFin

/-! ## The absorbed strategy as a general forger -/

section AbsLink

variable {m n c a : ℕ} {σ : Type}

/-- The programs that the absorbing environment of the signer program `sig` suspends: the
subtrees of the programs of `sig`. -/
def absProgs (sig : σ → Fin c → RWProg m n (σ × Fin a)) : Set (RWProg m n (σ × Fin a)) :=
  ⋃ s, ⋃ y, (sig s y).subs

/-- The suspended programs of a signer with a finite state are finitely many. -/
theorem absProgs_finite [Finite σ] (sig : σ → Fin c → RWProg m n (σ × Fin a)) :
    (absProgs sig).Finite :=
  Set.finite_iUnion fun s => Set.finite_iUnion fun y => (sig s y).subs_finite

/-- A program of the signer is a suspended program. -/
theorem sig_mem_absProgs (sig : σ → Fin c → RWProg m n (σ × Fin a)) (s : σ) (y : Fin c) :
    sig s y ∈ absProgs sig :=
  Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨y, RWProg.self_mem_subs _⟩⟩

/-- The program after an operation of a suspended program is a suspended program. -/
theorem progAfter_mem_absProgs (sig : σ → Fin c → RWProg m n (σ × Fin a)) :
    ∀ P ∈ absProgs sig, ∀ (q : Fin m → Option (Fin n)) (v : Fin n),
      progAfter q P v ∈ absProgs sig := by
  intro P hP q v
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hP
  obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hs
  exact Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2
    ⟨y, RWProg.mem_subs_trans hy (RWProg.progAfter_mem_subs q P v)⟩⟩

/-- The control states of the absorbing environment within a budget form a finite type when
the state of the environment and the state of the signer are finite. -/
instance absInv_absProgs_finite {ζ : Type} [Finite ζ] [Finite σ] (J r : ℕ)
    (sig : σ → Fin c → RWProg m n (σ × Fin a)) :
    Finite {st : AbsSt ζ σ m n a // absInv J r (absProgs sig) st} :=
  (absInv_finite J r _ (absProgs_finite sig)).to_subtype

end AbsLink

section AbsLinkPk

variable {m n c a : ℕ} {σ ι : Type}

/-- The programs that the absorbing environments of a family of signer programs suspend. -/
def absProgsPk (sig : ι → σ → Fin c → RWProg m n (σ × Fin a)) : Set (RWProg m n (σ × Fin a)) :=
  ⋃ i, absProgs (sig i)

/-- The suspended programs of a finite family of signers with a finite state are finitely
many. -/
theorem absProgsPk_finite [Finite ι] [Finite σ] (sig : ι → σ → Fin c → RWProg m n (σ × Fin a)) :
    (absProgsPk sig).Finite :=
  Set.finite_iUnion fun i => absProgs_finite (sig i)

/-- A program of a signer of the family is a suspended program. -/
theorem sig_mem_absProgsPk (sig : ι → σ → Fin c → RWProg m n (σ × Fin a)) (i : ι) (s : σ)
    (y : Fin c) : sig i s y ∈ absProgsPk sig :=
  Set.mem_iUnion.2 ⟨i, sig_mem_absProgs (sig i) s y⟩

/-- The program after an operation of a suspended program of the family is a suspended
program. -/
theorem progAfter_mem_absProgsPk (sig : ι → σ → Fin c → RWProg m n (σ × Fin a)) :
    ∀ P ∈ absProgsPk sig, ∀ (q : Fin m → Option (Fin n)) (v : Fin n),
      progAfter q P v ∈ absProgsPk sig := by
  intro P hP q v
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hP
  exact Set.mem_iUnion.2 ⟨i, progAfter_mem_absProgs (sig i) P hi q v⟩

/-- The control states of the absorbing environments of a finite family of signers within a
budget form a finite type when the state of the environment and the state of the signer are
finite. -/
instance absInv_absProgsPk_finite {ζ : Type} [Finite ζ] [Finite σ] [Finite ι] (J r : ℕ)
    (sig : ι → σ → Fin c → RWProg m n (σ × Fin a)) :
    Finite {st : AbsSt ζ σ m n a // absInv J r (absProgsPk sig) st} :=
  (absInv_finite J r _ (absProgsPk_finite sig)).to_subtype

end AbsLinkPk

section AbsGame

variable {m n w c a T : ℕ} [NeZero n] {Msg PK SK Sig X Y ζ σ : Type}

/-- **The absorbed strategy is a general forger.** The absorbing environment of a strategy
`G pk` with at most `J` activations and of a signer program `sig` with a finite state, run
for at most `q` activations, wins without signing calls with at most the advantage of
`stratGen` at its restriction to the invariant `absInv J r (absProgs sig)`. -/
theorem qEUFCMAStrat_absorb_zero_le_gen [NeZero m] [NeZero c] [DecidableEq Msg] [Fintype Msg]
    [Inhabited Sig] [Finite ζ] [Finite σ] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a) (s₀ : PK → σ)
    (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K J q : ℕ)
    (G : PK → QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * absW m n w))
    (forge : PK → AbsSt ζ σ m n a → CPComp (m * n * absW m n w) (Msg × Sig))
    (hJ : ∀ pk, (G pk).strat.rounds ≤ J) (hq : ∀ pk, (G pk).strat.rounds + K * r ≤ q) :
    qEUFCMAStrat S eX eY eQ eA (fun pk => (absorbAcc (s₀ pk) sig r K (G pk)).strat) ρ forge 0 ≤
      qEUFCMAAdvantageGen S eX eY eQ eA
        (stratGen (Finite.equivFin {st // absInv (ζ := ζ) J r (absProgs sig) st}) eQ eA
          (fun pk => stratRestrict (absorbAcc (s₀ pk) sig r K (G pk)).strat
            (absInv J r (absProgs sig))
            (absInv_init (s₀ pk) sig r K J (absProgs sig) (G pk) (hJ pk)))
          ρ (fun pk z => forge pk (z : AbsSt ζ σ m n a)) q) :=
  qEUFCMAStrat_zero_le_gen_of_inv S eX eY eQ eA _ ρ forge q hq (absInv J r (absProgs sig))
    (fun pk => absInv_init (s₀ pk) sig r K J (absProgs sig) (G pk) (hJ pk))
    (fun pk z p hz hp => absNext_branch_inv sig r J _ (sig_mem_absProgs sig) (G pk) z p hz hp)
    (fun pk z o z' hz hp =>
      absObs_branch_inv r J _ (progAfter_mem_absProgs sig) (G pk) z o z' hz hp)

/-- **The absorbed strategy of a signer that reads the public key is a general forger.** The
absorbing environment of a strategy `G pk` with at most `J` activations and of the signer
program `sig pk`, for a finite type of public keys and a signer with a finite state, run for
at most `q` activations, wins without signing calls with at most the advantage of `stratGen`
at its restriction to the invariant `absInv J r (absProgsPk sig)`. -/
theorem qEUFCMAStrat_absorbPk_zero_le_gen [NeZero m] [NeZero c] [DecidableEq Msg] [Fintype Msg]
    [Inhabited Sig] [Finite ζ] [Finite σ] [Finite PK] (S : QROMSigV Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (s₀ : PK → σ) (sig : PK → σ → Fin c → RWProg m n (σ × Fin a)) (r K J q : ℕ)
    (G : PK → QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * absW m n w))
    (forge : PK → AbsSt ζ σ m n a → CPComp (m * n * absW m n w) (Msg × Sig))
    (hJ : ∀ pk, (G pk).strat.rounds ≤ J) (hq : ∀ pk, (G pk).strat.rounds + K * r ≤ q) :
    qEUFCMAStrat S eX eY eQ eA (fun pk => (absorbAcc (s₀ pk) (sig pk) r K (G pk)).strat) ρ
        forge 0 ≤
      qEUFCMAAdvantageGen S eX eY eQ eA
        (stratGen (Finite.equivFin {st // absInv (ζ := ζ) J r (absProgsPk sig) st}) eQ eA
          (fun pk => stratRestrict (absorbAcc (s₀ pk) (sig pk) r K (G pk)).strat
            (absInv J r (absProgsPk sig))
            (absInv_init (s₀ pk) (sig pk) r K J (absProgsPk sig) (G pk) (hJ pk)))
          ρ (fun pk z => forge pk (z : AbsSt ζ σ m n a)) q) :=
  qEUFCMAStrat_zero_le_gen_of_inv S eX eY eQ eA _ ρ forge q hq (absInv J r (absProgsPk sig))
    (fun pk => absInv_init (s₀ pk) (sig pk) r K J (absProgsPk sig) (G pk) (hJ pk))
    (fun pk z p hz hp =>
      absNext_branch_inv (sig pk) r J _ (sig_mem_absProgsPk sig pk) (G pk) z p hz hp)
    (fun pk z o z' hz hp =>
      absObs_branch_inv r J _ (progAfter_mem_absProgsPk sig) (G pk) z o z' hz hp)

end AbsGame

end CatCrypt.Quantum.QROM

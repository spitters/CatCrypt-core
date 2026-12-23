/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RO
public import CatCryptCore.Squirrel.State.NameGuess

/-!
# Secrecy of random-oracle answers used only as keys

A protocol at the random oracle (`SqProtoS.withRO`) whose secret answers, the answers `d.ans b j`
of the sites with `sec b j`, occur only at the key components of oracle keys keeps them secret:
no clean key of the oracle table and no hash query of the adversary equals a secret answer, and
no two secret answers collide, except with a probability bounded by the number of activations
squared over the number `κ` of values of a secret answer, once the queries reveal no secret answer.

The proof runs the protocol symbolically. Over the names with symbolic values (`NameSig.symb`) a
secret name `s[y]` has the value `inr y`, and the symbolic run computes each message as a symbolic
message (`SymMsg`) whose real message at a valuation (`SymMsg.real`) is the message of the real
run, as long as no key of a lookup stands for a secret answer (`keys_faithful`). The type
discipline `STm.secTy` (`ROKeyOnly`) makes every term clean (`SymMsg.clean`) except at the key
components of oracle keys, so the symbolic run reads no secret value. The values of the secret
names are then sampled after the run (`NameVal.ovS`, `sample_bind_ovS`), and each step hits one
of them with probability at most `K · (2m + 1) / κ` (`prTrue_newHit_le`).

## Main results

* `NameSig.symb`, `SymMsg.lift`, `SymMsg.lower`, `SymMsg.real`, `SymMsg.clean` — names with
  symbolic values and the maps between messages and symbolic messages.
* `SecTy`, `STm.secTy`, `ROKeyOnly` — the type discipline of secret answers: clean, secret only at
  the key components of oracle keys, or a pair of them.
* `HitAt`, `secFml`, `revealFml` — the hit of a secret answer at an entry, its local formula and
  the local formula that a hash query reveals no secret answer.
* `step_sim`, `storeOf_sim` — the run without hit is the real reading of the symbolic run.
* `prTrue_newHit_le`, `secret_loop_le` — the per-step bound on a new hit and the deferred-sampling
  induction over the run.
* `ro_secret_ruleS` — **the secrecy rule**: `secFml` holds with error
  `δ + q · (1 + nsite) · q · nsite / κ + (q · nsite)² / κ`, `δ` the error of `revealFml`.
* `instTy_eq_preTy`, `updsTy_of_single`, `STm.secTy_tblFound`, `STm.secTy_tblVal` — the typing of
  an instance whose only update with sites is that of one cell, and of table lookups.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Symbolic names -/

/-- The names of `N` with a symbolic value `inr y` beside every value: in the symbolic run the
secret name `s[y]` has the value `inr y`, distinct from every other name and from every value. -/
abbrev NameSig.symb (N : NameSig) : NameSig where
  Sym := N.Sym
  Idx := N.Idx
  Val s := N.Val s ⊕ N.Idx s

variable {N : NameSig} {D : Type}

/-- Symbolic messages: messages over the names with symbolic values. -/
abbrev SymMsg (N : NameSig) (D : Type) := Msg N.symb D

namespace SymMsg

/-- A message as a symbolic message without symbolic name. -/
def lift : Msg N D → SymMsg N D
  | .name s v => .name s (.inl v)
  | .dat c => .dat c
  | .bool b => .bool b
  | .pair x y => .pair (lift x) (lift y)
  | .empty => .empty

/-- A symbolic message with every symbolic name replaced by the empty message. -/
def lower : SymMsg N D → Msg N D
  | .name s (.inl v) => .name s v
  | .name _ (.inr _) => .empty
  | .dat c => .dat c
  | .bool b => .bool b
  | .pair x y => .pair (lower x) (lower y)
  | .empty => .empty

/-- The message a symbolic message stands for at the valuation `ν`: the symbolic name `s[y]`
stands for the name `s` with the value `ν s y`. -/
def real (ν : NameVal N) : SymMsg N D → Msg N D
  | .name s (.inl v) => .name s v
  | .name s (.inr y) => .name s (ν s y)
  | .dat c => .dat c
  | .bool b => .bool b
  | .pair x y => .pair (real ν x) (real ν y)
  | .empty => .empty

/-- Whether a symbolic message has no symbolic name. -/
def clean : SymMsg N D → Bool
  | .name _ (.inl _) => true
  | .name _ (.inr _) => false
  | .dat _ => true
  | .bool _ => true
  | .pair x y => clean x && clean y
  | .empty => true

@[simp] theorem lower_lift (m : Msg N D) : lower (lift m) = m := by
  induction m <;> simp_all [lift, lower]

@[simp] theorem real_lift (ν : NameVal N) (m : Msg N D) : real ν (lift m) = m := by
  induction m <;> simp_all [lift, real]

@[simp] theorem clean_lift (m : Msg N D) : clean (lift m) = true := by
  induction m <;> simp_all [lift, clean]

/-- A clean symbolic message stands for its lowering. -/
theorem real_of_clean (ν : NameVal N) {m : SymMsg N D} (h : clean m = true) :
    real ν m = lower m := by
  induction m with
  | name s v => cases v <;> simp_all [clean, real, lower]
  | pair x y ihx ihy =>
    simp only [clean, Bool.and_eq_true] at h
    simp [real, lower, ihx h.1, ihy h.2]
  | _ => rfl

/-- A clean symbolic message is the lift of its lowering. -/
theorem lift_lower_of_clean {m : SymMsg N D} (h : clean m = true) : lift (lower m) = m := by
  induction m with
  | name s v => cases v <;> simp_all [clean, lift, lower]
  | pair x y ihx ihy =>
    simp only [clean, Bool.and_eq_true] at h
    simp [lift, lower, ihx h.1, ihy h.2]
  | _ => rfl

/-- The lift is injective. -/
theorem lift_injective : Function.Injective (lift : Msg N D → SymMsg N D) := fun m m' h => by
  rw [← lower_lift m, h, lower_lift]

/-- The standing for of a clean message is injective on clean messages. -/
theorem real_inj_of_clean (ν : NameVal N) {m m' : SymMsg N D} (h : clean m = true)
    (h' : clean m' = true) (he : real ν m = real ν m') : m = m' := by
  rw [← lift_lower_of_clean h, ← lift_lower_of_clean h', ← real_of_clean ν h,
    ← real_of_clean ν h', he]

theorem real_fst (ν : NameVal N) (m : SymMsg N D) : real ν m.fst = (real ν m).fst := by
  cases m with
  | name s v => cases v <;> rfl
  | _ => rfl

theorem real_snd (ν : NameVal N) (m : SymMsg N D) : real ν m.snd = (real ν m).snd := by
  cases m with
  | name s v => cases v <;> rfl
  | _ => rfl

theorem isTrue_real (ν : NameVal N) (m : SymMsg N D) : (real ν m).isTrue = m.isTrue := by
  cases m with
  | name s v => cases v <;> rfl
  | _ => rfl

@[simp] theorem isTrue_lift (m : Msg N D) : (lift m).isTrue = m.isTrue := by
  cases m <;> rfl

theorem clean_fst {m : SymMsg N D} (h : clean m = true) : clean m.fst = true := by
  cases m <;> simp_all [clean, Msg.fst]

theorem clean_snd {m : SymMsg N D} (h : clean m = true) : clean m.snd = true := by
  cases m <;> simp_all [clean, Msg.snd]

end SymMsg

/-! ## The symbolic signature -/

/-- The function signature over the symbolic names: every interpretation of `F` applied to the
lowered arguments, its result lifted. -/
abbrev FunSig.symb (F : FunSig N) : FunSig N.symb where
  D := F.D
  Fn := F.Fn
  Hs := F.Hs
  fn f m := SymMsg.lift (F.fn f (SymMsg.lower m))
  hash h m k := SymMsg.lift (F.hash h (SymMsg.lower m) (SymMsg.lower k))

/-- The inclusion of a signature into its symbolic signature. -/
def SqSigMap.symb (F : FunSig N) : SqSigMap N F N.symb F.symb where
  sym s := s
  idx _ i := i
  dat c := c
  fn f := f
  hs h := h

@[simp] theorem SqSigMap.symb_sym (F : FunSig N) (s : N.Sym) : (SqSigMap.symb F).sym s = s := rfl
@[simp] theorem SqSigMap.symb_idx (F : FunSig N) (s : N.Sym) (i : N.Idx s) :
    (SqSigMap.symb F).idx s i = i := rfl
@[simp] theorem SqSigMap.symb_dat (F : FunSig N) (c : F.D) : (SqSigMap.symb F).dat c = c := rfl
@[simp] theorem SqSigMap.symb_fn (F : FunSig N) (f : F.Fn) : (SqSigMap.symb F).fn f = f := rfl
@[simp] theorem SqSigMap.symb_hs (F : FunSig N) (h : F.Hs) : (SqSigMap.symb F).hs h = h := rfl

/-- The symbolic valuation: a name of a secret symbol (`secS`) has its symbolic value, every
other name the value of `ν`. -/
def NameVal.symb (secS : N.Sym → Bool) (ν : NameVal N) : NameVal N.symb :=
  fun s y => if secS s then .inr y else .inl (ν s y)

namespace STm

variable {F : FunSig N} {V : Type}

/-- **Evaluation of a term without secret names.** A term in which no name of a secret symbol
occurs evaluates symbolically, at lifted input and variables, to the lift of its value at `ν`. -/
theorem eval_mapSig_symb_lift (secS : N.Sym → Bool) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (t : STm N F V) (ht : ∀ s y, t.occurs s y = true → secS s = false) :
    (t.mapSig (SqSigMap.symb F)).eval (NameVal.symb secS ν) (SymMsg.lift inp)
        (fun x => SymMsg.lift (ρ x)) = SymMsg.lift (t.eval ν inp ρ) := by
  induction t with
  | name s y =>
    have h := ht s y (by simp [occurs])
    simp only [mapSig, eval, SqSigMap.symb, NameVal.symb, h, SymMsg.lift]
    rfl
  | cst c => rfl
  | bool b => rfl
  | fn f t ih =>
    simp only [mapSig, eval]
    rw [ih fun s y h => ht s y (by simpa [occurs] using h)]
    simp [FunSig.symb, SqSigMap.symb]
  | hash h t k iht ihk =>
    simp only [mapSig, eval]
    rw [iht fun s y h => ht s y (by simp [occurs, h]),
      ihk fun s y h => ht s y (by simp [occurs, h])]
    simp [FunSig.symb, SqSigMap.symb]
  | pair t u iht ihu =>
    simp only [mapSig, eval]
    rw [iht fun s y h => ht s y (by simp [occurs, h]),
      ihu fun s y h => ht s y (by simp [occurs, h])]
    rfl
  | fst t ih =>
    simp only [mapSig, eval]
    rw [ih fun s y h => ht s y (by simpa [occurs] using h)]
    cases t.eval ν inp ρ <;> rfl
  | snd t ih =>
    simp only [mapSig, eval]
    rw [ih fun s y h => ht s y (by simpa [occurs] using h)]
    cases t.eval ν inp ρ <;> rfl
  | ite c t e ihc iht ihe =>
    simp only [mapSig, eval]
    rw [ihc fun s y h => ht s y (by simp [occurs, h]),
      iht fun s y h => ht s y (by simp [occurs, h]),
      ihe fun s y h => ht s y (by simp [occurs, h])]
    rw [SymMsg.isTrue_lift]
    split <;> rfl
  | eq t u iht ihu =>
    simp only [mapSig, eval]
    rw [iht fun s y h => ht s y (by simp [occurs, h]),
      ihu fun s y h => ht s y (by simp [occurs, h])]
    exact congrArg (fun b => (SymMsg.lift (.bool b) : SymMsg N F.D))
      (decide_eq_decide.mpr SymMsg.lift_injective.eq_iff)
  | input => rfl
  | var x => rfl

end STm

/-! ## Table terms at every depth -/

namespace STm

variable {F : FunSig N} {W : Type}

open Classical in
/-- The upsert of depth `n` keeps the table when the key is among its first `n` entries and
prepends the entry otherwise, on every table. -/
theorem eval_tblUpsert_take (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (n : ℕ)
    (c k v : STm N F W) (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l) :
    (tblUpsert n c k v).eval ν inp ρ =
      if ∃ e ∈ l.take n, e.1 = k.eval ν inp ρ then tblMsg l
      else tblMsg ((k.eval ν inp ρ, v.eval ν inp ρ) :: l) := by
  have hf := eval_tblFound_take ν inp ρ k n c l hc
  by_cases h : ∃ e ∈ l.take n, e.1 = k.eval ν inp ρ
  · simp only [h, ↓reduceIte]
    simp only [tblUpsert, eval, hf]
    simp [h, Msg.isTrue, hc]
  · simp only [h, ↓reduceIte]
    simp only [tblUpsert, eval, hf]
    simp [h, Msg.isTrue, tblIns, eval, hc, tblMsg]

variable {N' : NameSig} {F' : FunSig N'}

theorem mapSig_tblFound (σ : SqSigMap N F N' F') :
    ∀ (n : ℕ) (c k : STm N F W),
      (tblFound n c k).mapSig σ = tblFound n (c.mapSig σ) (k.mapSig σ)
  | 0, _, _ => rfl
  | n + 1, c, k => by simp [tblFound, mapSig, mapSig_tblFound σ n]

theorem mapSig_tblVal (σ : SqSigMap N F N' F') :
    ∀ (n : ℕ) (c k : STm N F W),
      (tblVal n c k).mapSig σ = tblVal n (c.mapSig σ) (k.mapSig σ)
  | 0, _, _ => rfl
  | n + 1, c, k => by simp [tblVal, mapSig, mapSig_tblVal σ n]

theorem mapSig_tblUpsert (σ : SqSigMap N F N' F') (n : ℕ) (c k v : STm N F W) :
    (tblUpsert n c k v).mapSig σ = tblUpsert n (c.mapSig σ) (k.mapSig σ) (v.mapSig σ) := by
  simp [tblUpsert, tblIns, mapSig, mapSig_tblFound]

end STm

/-! ## Tables standing for tables -/

namespace SymMsg

variable {F : FunSig N}

/-- An entry of a symbolic table read at `ν`. -/
def realE (ν : NameVal N) (e : SymMsg N F.D × SymMsg N F.D) : SqMsg F × SqMsg F :=
  (real ν e.1, real ν e.2)

theorem real_tblMsg (ν : NameVal N) (l : List (SymMsg N F.D × SymMsg N F.D)) :
    real ν (tblMsg (F := F.symb) l) = tblMsg (F := F) (l.map (realE ν)) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [tblMsg, real, ih, realE]

/-- The keys of a symbolic table are faithful to the key `K` when an entry whose key stands for
the same message as `K` has the key `K`. -/
def KeyFaith (ν : NameVal N) (l : List (SymMsg N F.D × SymMsg N F.D)) (K : SymMsg N F.D) :
    Prop :=
  ∀ e ∈ l, real ν e.1 = real ν K → e.1 = K

theorem keyFaith_take {ν : NameVal N} {l : List (SymMsg N F.D × SymMsg N F.D)}
    {K : SymMsg N F.D} (h : KeyFaith (F := F) ν l K) (n : ℕ) : KeyFaith (F := F) ν (l.take n) K :=
  fun e he => h e (List.mem_of_mem_take he)

/-- A search on a faithful table finds an entry exactly when the search on its reading does. -/
theorem exists_realE_iff {ν : NameVal N} {l : List (SymMsg N F.D × SymMsg N F.D)}
    {K : SymMsg N F.D} (h : KeyFaith (F := F) ν l K) :
    (∃ e ∈ l.map (realE (F := F) ν), e.1 = real ν K) ↔ ∃ e ∈ l, e.1 = K := by
  constructor
  · rintro ⟨e, he, hk⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨e', he', h e' he' hk⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩

open Classical in
/-- The first entry found on the reading of a faithful table is the reading of the first entry
found on the table. -/
theorem find?_realE {ν : NameVal N} {l : List (SymMsg N F.D × SymMsg N F.D)}
    {K : SymMsg N F.D} (h : KeyFaith (F := F) ν l K) :
    (l.map (realE (F := F) ν)).find? (fun e => decide (e.1 = real ν K)) =
      (l.find? fun e => decide (e.1 = K)).map (realE ν) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih' := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    by_cases he : e.1 = K
    · simp [he, realE]
    · have hr : ¬ real ν e.1 = real ν K := fun hr => he (h e List.mem_cons_self hr)
      simp only [List.map_cons, List.find?_cons, realE] at ih' ⊢
      simp [hr, he, ih']

end SymMsg

/-! ## The type discipline -/

/-- Types of symbolic messages: no symbolic name, a symbolic name or none, and pairs. -/
inductive SecTy
  /-- No symbolic name. -/
  | clean
  /-- A symbolic name, or no symbolic name. -/
  | sec
  /-- A pair, or no symbolic name. -/
  | pr (τ σ : SecTy)
  deriving DecidableEq

namespace SecTy

variable {D : Type}

/-- The symbolic messages of a type. -/
def sem : SecTy → SymMsg N D → Prop
  | .clean, m => SymMsg.clean m = true
  | .sec, m => SymMsg.clean m = true ∨ ∃ s y, m = .name s (.inr y)
  | .pr τ σ, m => SymMsg.clean m = true ∨ ∃ x y, m = .pair x y ∧ sem τ x ∧ sem σ y

/-- Subtyping. -/
def le : SecTy → SecTy → Bool
  | .clean, _ => true
  | .sec, .sec => true
  | .pr τ σ, .pr τ' σ' => le τ τ' && le σ σ'
  | _, _ => false

/-- The type of a pair: `clean` for two clean components. -/
def mkPr (τ σ : SecTy) : SecTy :=
  if τ = .clean ∧ σ = .clean then .clean else .pr τ σ

/-- A common supertype of two types, if any. -/
def join : SecTy → SecTy → Option SecTy
  | .clean, τ => some τ
  | .sec, .clean => some .sec
  | .sec, .sec => some .sec
  | .pr τ σ, .clean => some (.pr τ σ)
  | .pr τ σ, .pr τ' σ' => (join τ τ').bind fun a => (join σ σ').map fun b => mkPr a b
  | _, _ => none

/-- The type of a first projection. -/
def fstTy : SecTy → SecTy
  | .pr τ _ => τ
  | _ => .clean

/-- The type of a second projection. -/
def sndTy : SecTy → SecTy
  | .pr _ σ => σ
  | _ => .clean

theorem sem_of_clean (τ : SecTy) {m : SymMsg N D} (h : SymMsg.clean m = true) : τ.sem m := by
  cases τ <;> simp [sem, h]

theorem sem_le : ∀ (τ σ : SecTy), τ.le σ = true → ∀ m : SymMsg N D, τ.sem m → σ.sem m
  | .clean, σ, _, m, h => sem_of_clean σ h
  | .sec, .sec, _, _, h => h
  | .pr τ σ, .pr τ' σ', hle, m, h => by
    simp only [le, Bool.and_eq_true] at hle
    rcases h with h | ⟨x, y, rfl, hx, hy⟩
    · exact Or.inl h
    · exact Or.inr ⟨x, y, rfl, sem_le τ τ' hle.1 x hx, sem_le σ σ' hle.2 y hy⟩
  | .sec, .clean, h, _, _ => by simp [le] at h
  | .sec, .pr _ _, h, _, _ => by simp [le] at h
  | .pr _ _, .clean, h, _, _ => by simp [le] at h
  | .pr _ _, .sec, h, _, _ => by simp [le] at h

theorem sem_mkPr (τ σ : SecTy) {x y : SymMsg N D} (hx : τ.sem x) (hy : σ.sem y) :
    (mkPr τ σ).sem (.pair x y) := by
  unfold mkPr
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp only [sem] at hx hy ⊢
    simp [SymMsg.clean, hx, hy]
  · exact Or.inr ⟨x, y, rfl, hx, hy⟩

theorem sem_join : ∀ (τ σ ρ : SecTy), join τ σ = some ρ → ∀ m : SymMsg N D,
    (τ.sem m → ρ.sem m) ∧ (σ.sem m → ρ.sem m)
  | .clean, σ, ρ, h, m => by
    simp only [join, Option.some.injEq] at h
    subst h
    exact ⟨fun hm => sem_of_clean _ hm, id⟩
  | .sec, .clean, ρ, h, m => by
    simp only [join, Option.some.injEq] at h
    subst h
    exact ⟨id, fun hm => sem_of_clean _ hm⟩
  | .sec, .sec, ρ, h, m => by
    simp only [join, Option.some.injEq] at h
    subst h
    exact ⟨id, id⟩
  | .pr τ σ, .clean, ρ, h, m => by
    simp only [join, Option.some.injEq] at h
    subst h
    exact ⟨id, fun hm => sem_of_clean _ hm⟩
  | .pr τ σ, .pr τ' σ', ρ, h, m => by
    simp only [join, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases hm with hm | ⟨x, y, rfl, hx, hy⟩
      · exact sem_of_clean _ hm
      · exact sem_mkPr a b ((sem_join τ τ' a ha x).1 hx) ((sem_join σ σ' b hb y).1 hy)
    · rcases hm with hm | ⟨x, y, rfl, hx, hy⟩
      · exact sem_of_clean _ hm
      · exact sem_mkPr a b ((sem_join τ τ' a ha x).2 hx) ((sem_join σ σ' b hb y).2 hy)
  | .sec, .pr _ _, _, h, _ => by simp [join] at h
  | .pr _ _, .sec, _, h, _ => by simp [join] at h

theorem sem_fstTy (τ : SecTy) {m : SymMsg N D} (h : τ.sem m) : τ.fstTy.sem m.fst := by
  cases τ with
  | clean => exact SymMsg.clean_fst h
  | sec =>
    rcases h with h | ⟨s, y, rfl⟩
    · exact SymMsg.clean_fst h
    · rfl
  | pr τ σ =>
    rcases h with h | ⟨x, y, rfl, hx, _⟩
    · exact sem_of_clean _ (SymMsg.clean_fst h)
    · exact hx

theorem sem_sndTy (τ : SecTy) {m : SymMsg N D} (h : τ.sem m) : τ.sndTy.sem m.snd := by
  cases τ with
  | clean => exact SymMsg.clean_snd h
  | sec =>
    rcases h with h | ⟨s, y, rfl⟩
    · exact SymMsg.clean_snd h
    · rfl
  | pr τ σ =>
    rcases h with h | ⟨x, y, rfl, _, hy⟩
    · exact sem_of_clean _ (SymMsg.clean_snd h)
    · exact hy

end SecTy

/-- The shape of a label: a Boolean constant, a pair, or any message. -/
inductive LabShape
  /-- Any message. -/
  | any
  /-- The Boolean `b`. -/
  | bool (b : Bool)
  /-- A pair. -/
  | pair (L₁ L₂ : LabShape)

namespace LabShape

variable {N : NameSig} {D : Type}

/-- The messages of a shape. -/
def fits : LabShape → Msg N D → Prop
  | .any, _ => True
  | .bool b, m => m = .bool b
  | .pair L₁ L₂, m => ∃ x y, m = .pair x y ∧ fits L₁ x ∧ fits L₂ y

/-- Two shapes without a common message. -/
def apart : LabShape → LabShape → Bool
  | .bool b, .bool b' => b != b'
  | .bool _, .pair _ _ => true
  | .pair _ _, .bool _ => true
  | .pair L₁ L₂, .pair L₁' L₂' => apart L₁ L₁' || apart L₂ L₂'
  | _, _ => false

/-- A shape whose messages fit the second shape. -/
def refines : LabShape → LabShape → Bool
  | _, .any => true
  | .bool b, .bool b' => b == b'
  | .pair L₁ L₂, .pair L₁' L₂' => refines L₁ L₁' && refines L₂ L₂'
  | _, _ => false

theorem not_fits_of_apart : ∀ (L L' : LabShape), apart L L' = true → ∀ m : Msg N D,
    fits L m → fits L' m → False
  | .bool b, .bool b', h, m, h1, h2 => by
    simp only [fits] at h1 h2
    subst h1
    simp only [Msg.bool.injEq] at h2
    simp [apart, h2] at h
  | .bool _, .pair _ _, _, m, h1, h2 => by
    obtain ⟨x, y, rfl, -⟩ := h2
    simp [fits] at h1
  | .pair _ _, .bool _, _, m, h1, h2 => by
    obtain ⟨x, y, rfl, -⟩ := h1
    simp [fits] at h2
  | .pair L₁ L₂, .pair L₁' L₂', h, m, h1, h2 => by
    obtain ⟨x, y, rfl, hx, hy⟩ := h1
    obtain ⟨x', y', he, hx', hy'⟩ := h2
    obtain ⟨rfl, rfl⟩ := Msg.pair.inj he
    simp only [apart, Bool.or_eq_true] at h
    rcases h with h | h
    · exact not_fits_of_apart L₁ L₁' h x hx hx'
    · exact not_fits_of_apart L₂ L₂' h y hy hy'
  | .any, _, h, _, _, _ => by simp [apart] at h
  | .bool _, .any, h, _, _, _ => by simp [apart] at h
  | .pair _ _, .any, h, _, _, _ => by simp [apart] at h

theorem fits_of_refines : ∀ (L L' : LabShape), refines L L' = true → ∀ m : Msg N D,
    fits L m → fits L' m
  | _, .any, _, _, _ => trivial
  | .bool b, .bool b', h, m, h1 => by
    simp only [refines, beq_iff_eq] at h
    subst h
    exact h1
  | .pair L₁ L₂, .pair L₁' L₂', h, m, h1 => by
    simp only [refines, Bool.and_eq_true] at h
    obtain ⟨x, y, rfl, hx, hy⟩ := h1
    exact ⟨x, y, rfl, fits_of_refines L₁ L₁' h.1 x hx, fits_of_refines L₂ L₂' h.2 y hy⟩
  | .any, .bool _, h, _, _ => by simp [refines] at h
  | .any, .pair _ _, h, _, _ => by simp [refines] at h
  | .bool _, .pair _ _, h, _, _ => by simp [refines] at h
  | .pair _ _, .bool _, h, _, _ => by simp [refines] at h

end LabShape

/-- The shape of a term: its Boolean constants and pairs. -/
def STm.labShape {N : NameSig} {F : FunSig N} {V : Type} : STm N F V → LabShape
  | .bool b => .bool b
  | .pair t u => .pair t.labShape u.labShape
  | _ => .any

namespace STm

variable {N : NameSig} {F : FunSig N} {A : ActSig} {q : ℕ} {V : Type}

/-- **The type of a term with its random-oracle sites**, from the site number `j` of the
instance of the action `b`, in the context `Γ` of the variables: the type and the site number
after the term, or `none` when the term violates the discipline. A site `h(t, k)` of an oracle
symbol, numbered as by `roize`, has a clean label `t` and a key `k` of type at most `sec`, clean
exactly when `kc` says so; its value has type `sec` when the site is secret (`sec`) and is clean
otherwise. The label of a secret site refines a shape of `labs h`, the label of another site is
apart from every shape of `labs h`, so that a site that is not secret never finds the entry of a
secret site. Function symbols, other hash symbols and equality tests apply to clean terms. -/
def secTy (d : ROSpot N F A q) (b : A.Act ⊕ Unit) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
    (labs : F.Hs → List LabShape) (Γ : V → SecTy) : STm N F V → ℕ → Option (SecTy × ℕ)
  | name _ _, j => some (.clean, j)
  | cst _, j => some (.clean, j)
  | bool _, j => some (.clean, j)
  | fn _ t, j => (t.secTy d b sec kc labs Γ j).bind fun r =>
      if r.1 = .clean then some (.clean, r.2) else none
  | hash h t k, j => (t.secTy d b sec kc labs Γ j).bind fun r₁ =>
      (k.secTy d b sec kc labs Γ r₁.2).bind fun r₂ =>
        if d.isRO h then
          if hj : r₂.2 < d.nsite then
            if r₁.1 = .clean ∧ r₂.1.le .sec = true ∧
                kc b ⟨r₂.2, hj⟩ = decide (r₂.1 = .clean) ∧
                (if sec b ⟨r₂.2, hj⟩ then (labs h).any fun L => t.labShape.refines L
                  else (labs h).all fun L => t.labShape.apart L) = true then
              some (if sec b ⟨r₂.2, hj⟩ then .sec else .clean, r₂.2 + 1)
            else none
          else none
        else if r₁.1 = .clean ∧ r₂.1 = .clean then some (.clean, r₂.2) else none
  | pair t u, j => (t.secTy d b sec kc labs Γ j).bind fun r₁ =>
      (u.secTy d b sec kc labs Γ r₁.2).map fun r₂ => (SecTy.mkPr r₁.1 r₂.1, r₂.2)
  | fst t, j => (t.secTy d b sec kc labs Γ j).map fun r => (r.1.fstTy, r.2)
  | snd t, j => (t.secTy d b sec kc labs Γ j).map fun r => (r.1.sndTy, r.2)
  | ite c t e, j => (c.secTy d b sec kc labs Γ j).bind fun r₁ =>
      (t.secTy d b sec kc labs Γ r₁.2).bind fun r₂ =>
        (e.secTy d b sec kc labs Γ r₂.2).bind fun r₃ =>
          (SecTy.join r₂.1 r₃.1).map fun τ => (τ, r₃.2)
  | eq t u, j => (t.secTy d b sec kc labs Γ j).bind fun r₁ =>
      (u.secTy d b sec kc labs Γ r₁.2).bind fun r₂ =>
        if r₁.1 = .clean ∧ r₂.1 = .clean then some (.clean, r₂.2) else none
  | input, j => some (.clean, j)
  | var x, j => some (Γ x, j)

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

/-- The types of the updates of the cells of the list `L` at the instance `(a, i)`, threaded
as in `roUpds`: the site number after them, when every update has a type below that of its
cell. -/
def updsTy (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) : List (CRef C) → ℕ → Option ℕ
  | [], j => some j
  | r :: rs, j =>
    match P.upd a i r with
    | none => updsTy P d sec kc labs Γ a i rs j
    | some u => (u.secTy d (.inl a) sec kc labs Γ j).bind fun r₁ =>
        if r₁.1.le (Γ r) = true then updsTy P d sec kc labs Γ a i rs r₁.2 else none

/-- The types of the condition, the output and the updates of the instance `(a, i)`, threaded
as in `roThread`: the output is clean. -/
noncomputable def instTy (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) : Option ℕ :=
  ((P.cond a i).secTy d (.inl a) sec kc labs Γ 0).bind fun c =>
    ((P.out a i).secTy d (.inl a) sec kc labs Γ c.2).bind fun o =>
      if o.1 = .clean then
        P.updsTy d sec kc labs Γ a i (Finset.univ : Finset (CRef C)).toList o.2
      else none

/-- **Secret answers used only as keys.** In `P.withRO d` the answers of the secret sites
(`sec`) are names whose values occur only at the key component of random-oracle keys: the
answer symbols do not occur in `P`, the hash queries have no secret site, and every instance is
typed by `instTy` in the cell context `Γ`. -/
structure ROKeyOnly (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) : Prop where
  /-- The answer symbols do not occur in `P`. -/
  ansFree : P.AnsFree d
  /-- The hash queries have no secret site. -/
  qry : ∀ j, sec (.inr ()) j = false
  /-- Every instance is typed. -/
  typed : ∀ a i, (P.instTy d sec kc labs Γ a i).isSome = true

end SqProtoS

/-! ## Symbolic evaluation of the threaded sites -/

namespace STm

variable {N : NameSig} {F : FunSig N} {V W : Type} {N' : NameSig} {F' : FunSig N'}

theorem mapSig_bind (σ : SqSigMap N F N' F') (τ : V → STm N F W) (t : STm N F V) :
    (t.bind τ).mapSig σ = (t.mapSig σ).bind fun x => (τ x).mapSig σ := by
  induction t <;> simp_all [bind, mapSig]

/-- The shape of a term fits the value of its thread at every evaluation. -/
theorem fits_labShape_roize {A : ActSig} {q : ℕ} (d : ROSpot N F A q) (site : ℕ → STm N F V)
    (ν : NameVal N.symb) (inp : SqMsg F.symb) (ρ : V → SqMsg F.symb) (t : STm N F V)
    (st : ℕ × STm N F V) :
    LabShape.fits t.labShape (((t.roize d site st).1.mapSig (SqSigMap.symb F)).eval ν inp ρ) := by
  induction t generalizing st with
  | bool b => rfl
  | pair t u iht ihu =>
    exact ⟨_, _, rfl, iht st, ihu _⟩
  | _ => trivial

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

/-- The secret symbols: the answer symbols of the secret sites. -/
noncomputable def secSym (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
    (s : N.Sym) : Bool := by
  classical
  exact decide (∃ p : (A.Act ⊕ Unit) × Fin d.nsite, sec p.1 p.2 = true ∧ d.ans p.1 p.2 = s)

theorem secSym_ans (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
    (b : A.Act ⊕ Unit) (j : Fin d.nsite) : secSym d sec (d.ans b j) = sec b j := by
  classical
  unfold secSym
  by_cases h : sec b j = true
  · simp only [h, decide_eq_true_eq]
    exact ⟨(b, j), h, rfl⟩
  · simp only [Bool.not_eq_true] at h
    simp only [h, decide_eq_false_iff_not, not_exists, not_and]
    intro p hp he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (d.ans_inj he)
    simp_all

/-- A symbol of a name occurring in a protocol without answer symbols is not secret. -/
theorem secSym_of_ansFree_occ (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
    {V : Type} (t : STm N F V) (ht : ∀ b j y, t.occurs (d.ans b j) y = false) (s : N.Sym)
    (y : N.Idx s) (h : t.occurs s y = true) : secSym d sec s = false := by
  classical
  unfold secSym
  simp only [decide_eq_false_iff_not, not_exists, not_and]
  rintro ⟨b, j⟩ - rfl
  rw [ht b j y] at h
  exact absurd h Bool.false_ne_true

/-- **The table invariant of the symbolic run.** Every entry has a clean key or a key
`⟨tag, ⟨t, s[y]⟩⟩` with a clean tag and label and a symbolic key component, and a clean value
or a symbolic value; an entry with a symbolic value has the key of a secret site: the tag of an
oracle symbol `h` and a label fitting a shape of `labs h`. -/
def SymTblInv (d : ROSpot N F A q) (labs : F.Hs → List LabShape) (ν₀ : NameVal N)
    (l : List (SymMsg N F.D × SymMsg N F.D)) : Prop :=
  ∀ e ∈ l,
    (SymMsg.clean e.1 = true ∨ ∃ tg lab s y, e.1 = .pair tg (.pair lab (.name s (.inr y))) ∧
      SymMsg.clean tg = true ∧ SymMsg.clean lab = true) ∧
    (SymMsg.clean e.2 = true ∨ (∃ s y, e.2 = .name s (.inr y)) ∧
      ∃ h, d.isRO h = true ∧ ∃ lab k, e.1 = .pair
        (SymMsg.lift ((d.tag h).eval ν₀ .empty Empty.elim)) (.pair lab k) ∧
        ∃ L ∈ labs h, LabShape.fits L lab)

end SqProtoS

/-- Tags read no input. -/
def ROSpot.TagConst {N : NameSig} {F : FunSig N} {A : ActSig} {q : ℕ} (d : ROSpot N F A q) :
    Prop :=
  ∀ h (ν : NameVal N) (inp : SqMsg F),
    (d.tag h).eval ν inp Empty.elim = (d.tag h).eval ν .empty Empty.elim

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

section Lift

variable {f : F.Fn} {h : F.Hs} {t k u : STm N F (CRef C)}

theorem liftC_fn : liftC (.fn f t) = .fn f (liftC t) := rfl
theorem liftC_hash : liftC (.hash h t k) = .hash h (liftC t) (liftC k) := rfl
theorem liftC_pair : liftC (.pair t u) = .pair (liftC t) (liftC u) := rfl
theorem liftC_fst : liftC (.fst t) = .fst (liftC t) := rfl
theorem liftC_snd : liftC (.snd t) = .snd (liftC t) := rfl
theorem liftC_ite : liftC (.ite t k u) = .ite (liftC t) (liftC k) (liftC u) := rfl
theorem liftC_eq : liftC (.eq t u) = .eq (liftC t) (liftC u) := rfl

end Lift

variable (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)

/-- The symbolic value of a tag is the lift of its value. -/
theorem eval_tag_symb (htag : d.TagConst) (ν₀ : NameVal N) (h : F.Hs) {W : Type}
    (inp : SqMsg F) (ρ' : W → SymMsg N F.D) :
    (((d.tag h).bind (Empty.elim : Empty → STm N F W)).mapSig (SqSigMap.symb F)).eval
        (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
      SymMsg.lift ((d.tag h).eval ν₀ .empty Empty.elim) := by
  rw [STm.mapSig_bind, STm.eval_bind]
  have he : (fun x : Empty => ((Empty.elim x : STm N F W).mapSig (SqSigMap.symb F)).eval
      (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') =
      fun x => SymMsg.lift ((Empty.elim : Empty → SqMsg F) x) := funext fun x => x.elim
  rw [he, STm.eval_mapSig_symb_lift (secSym d sec) ν₀ inp Empty.elim (d.tag h)
    (fun s y hy => by rw [d.tag_occ] at hy; exact absurd hy Bool.false_ne_true), htag]

/-- The value of a tag. -/
theorem eval_tag (htag : d.TagConst) (ν ν₀ : NameVal N) (h : F.Hs) {W : Type}
    (inp : SqMsg F) (ρ : W → SqMsg F) :
    ((d.tag h).bind (Empty.elim : Empty → STm N F W)).eval ν inp ρ =
      (d.tag h).eval ν₀ .empty Empty.elim := by
  rw [STm.eval_bind]
  have he : (fun x : Empty => (Empty.elim x : STm N F W).eval ν inp ρ) =
      (Empty.elim : Empty → SqMsg F) := funext fun x => x.elim
  rw [he, htag]
  exact STm.eval_congr _ _ _ fun s y hy => by
    rw [d.tag_occ] at hy; exact absurd hy Bool.false_ne_true

/-- The symbolic value of an answer: the symbolic name at a secret site, the name at `ν₀`
otherwise. -/
theorem eval_siteAns_symb (ν₀ : NameVal N) (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ)
    (hj : j < d.nsite) {W : Type} (inp : SqMsg F.symb) (ρ' : W → SymMsg N F.D) :
    ((d.siteAns (V := W) x j).mapSig (SqSigMap.symb F)).eval (NameVal.symb (secSym d sec) ν₀)
        inp ρ' =
      .name (d.ans (ActSig.instAct x) ⟨j, hj⟩)
        (if sec (ActSig.instAct x) ⟨j, hj⟩ then .inr (d.ix ⟨j, hj⟩ x)
          else .inl (ν₀ _ (d.ix ⟨j, hj⟩ x))) := by
  simp only [ROSpot.siteAns, hj, dite_true, STm.mapSig, STm.eval, SqSigMap.symb, NameVal.symb,
    secSym_ans]

/-- The value of an answer stands for itself. -/
theorem eval_siteAns_real (ν₀ ν : NameVal N)
    (hν : ∀ s y, secSym d sec s = false → ν s y = ν₀ s y)
    (x : ((a : A.Act) × A.Ix a) ⊕ Fin q) (j : ℕ) {W : Type} (inp : SqMsg F) (ρ : W → SqMsg F)
    (inp' : SqMsg F.symb) (ρ' : W → SymMsg N F.D) :
    (d.siteAns (V := W) x j).eval ν inp ρ =
      SymMsg.real ν (((d.siteAns (V := W) x j).mapSig (SqSigMap.symb F)).eval
        (NameVal.symb (secSym d sec) ν₀) inp' ρ') := by
  by_cases hj : j < d.nsite
  · rw [eval_siteAns_symb d sec ν₀ x j hj]
    simp only [ROSpot.siteAns, hj, dite_true, STm.eval]
    split_ifs with hs
    · rfl
    · simp only [SymMsg.real]
      rw [hν _ _ (by rw [secSym_ans]; simpa using hs)]
  · simp [ROSpot.siteAns, hj, STm.eval, STm.mapSig, SymMsg.real]

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

theorem labShape_liftC (t : STm N F (CRef C)) : (liftC t).labShape = t.labShape := by
  induction t with
  | pair t u iht ihu => simp only [liftC_pair, STm.labShape, iht, ihu]
  | bool b => rfl
  | _ => rfl

theorem tblInv_append {d : ROSpot N F A q} {labs : F.Hs → List LabShape} {ν₀ : NameVal N}
    {l l' : List (SymMsg N F.D × SymMsg N F.D)} (h : SymTblInv d labs ν₀ l)
    (h' : SymTblInv d labs ν₀ l') : SymTblInv d labs ν₀ (l ++ l') := fun e he => by
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · exact h' e he

variable (d : ROSpot N F A q) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (Γ : CRef C → SecTy)

local notation "σS" => SqSigMap.symb F

open Classical in
/-- **The symbolic thread of a typed term.** From a site number and a table term whose symbolic
value is a table of the invariant, the thread of a typed term of the instance `(a, i)` reaches
the site number of its type, a table of the invariant extended by at most one entry per site,
and a symbolic value of its type. -/
theorem roize_symb (htag : d.TagConst) (ν₀ : NameVal N) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (t : STm N F (CRef C)) :
    ∀ (st : ℕ × STm N F (CRef C.withTbl)) (τ : SecTy) (j' : ℕ)
      (l : List (SymMsg N F.D × SymMsg N F.D)),
      (∀ b j y, t.occurs (d.ans b j) y = false) →
      t.secTy d (.inl a) sec kc labs Γ st.1 = some (τ, j') →
      (st.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
        tblMsg l → SymTblInv d labs ν₀ l →
      ((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.1 = j' ∧
      (∃ Δ, (((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' = tblMsg (Δ ++ l) ∧
        SymTblInv d labs ν₀ (Δ ++ l) ∧ Δ.length + st.1 ≤ j') ∧
      τ.sem ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') := by
  set ν' := NameVal.symb (secSym d sec) ν₀ with hν'
  induction t with
  | name s y =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    have hs : secSym d sec s = false := secSym_of_ansFree_occ d sec _ h0 s y (by simp [STm.occurs])
    refine ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simp⟩, ?_⟩
    simp [liftC, STm.bind, STm.roize, STm.mapSig, STm.eval, SqSigMap.symb, hν', NameVal.symb, hs,
      SecTy.sem, SymMsg.clean]
  | cst c =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simp⟩, rfl⟩
  | bool b =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simp⟩, rfl⟩
  | input =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simp⟩, SymMsg.clean_lift inp⟩
  | var r =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.some.injEq, Prod.mk.injEq] at hty
    obtain ⟨rfl, rfl⟩ := hty
    exact ⟨rfl, ⟨[], by simpa [liftC, STm.bind, STm.roize] using hT, by simpa using hinv,
      by simp⟩, hΓ r⟩
  | fn f t ih =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty
    simp only at hr
    split_ifs at hr with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, -⟩ := ih st τ₀ j₀ l (fun b j y => by simpa [STm.occurs] using h0 b j y) ht
      hT hinv
    refine ⟨h1, h2, ?_⟩
    simp [liftC_fn, STm.roize, STm.mapSig, STm.eval, SecTy.sem]
  | hash h t k iht ihk =>
    intro st τ j' l h0 hty hT hinv
    have h0t : ∀ b j y, t.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1
    have h0k : ∀ b j y, k.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hk, hr⟩ := hty
    obtain ⟨c1, ⟨Δ₁, e1, i1, n1⟩, s1⟩ := iht st τ₁ j₁ l h0t ht hT hinv
    obtain ⟨c2, ⟨Δ₂, e2, i2, n2⟩, s2⟩ := ihk _ τ₂ j₂ _ h0k (by simpa [c1] using hk) e1 i1
    simp only at hr c1 c2 n1 n2
    by_cases hro : d.isRO h = true
    · simp only [hro, ite_true] at hr
      by_cases hj : j₂ < d.nsite
      · simp only [hj, dite_true] at hr
        have key : ∀ {c : Prop} [Decidable c] {x y : SecTy × ℕ},
            (if c then some x else none) = some y → c ∧ x = y := by
          intro c _ x y h
          split at h
          · exact ⟨‹_›, Option.some.inj h⟩
          · cases h
        obtain ⟨⟨hτ₁, hτ₂, hkc, hlab⟩, hxy⟩ := key hr
        obtain ⟨hτ, rfl⟩ := Prod.mk.inj hxy
        subst hτ hτ₁
        rw [liftC_hash, STm.roize_hash_ro d _ h (liftC t) (liftC k) st hro]
        simp only [STm.mapSig_tblVal, STm.mapSig_tblUpsert]
        generalize hrt : (liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st = rt at *
        generalize hrk : (liftC k).roize d (d.siteAns (.inl ⟨a, i⟩)) rt.2 = rk at *
        subst c1 c2
        generalize ht' : (rt.1.mapSig σS).eval ν' (SymMsg.lift inp) ρ' = t' at *
        generalize hk' : (rk.1.mapSig σS).eval ν' (SymMsg.lift inp) ρ' = k' at *
        set tagv := (d.tag h).eval ν₀ .empty Empty.elim with htagv
        set K'' : SymMsg N F.D := .pair (SymMsg.lift tagv) (.pair t' k') with hK''
        set l₂ := Δ₂ ++ (Δ₁ ++ l) with hl₂
        have hK : ((STm.roKey d h rt.1 rk.1).mapSig σS).eval ν' (SymMsg.lift inp) ρ' = K'' := by
          simp only [STm.roKey, STm.mapSig, STm.eval, hK'', ← ht', ← hk']
          rw [eval_tag_symb d sec htag ν₀ h inp ρ']
        have hfitt : LabShape.fits t.labShape t' := by
          have := STm.fits_labShape_roize d (d.siteAns (.inl ⟨a, i⟩)) ν' (SymMsg.lift inp) ρ'
            (liftC t) st
          rwa [labShape_liftC, hrt, ht'] at this
        have hkshape : SymMsg.clean k' = true ∨ ∃ s y, k' = .name s (.inr y) := by
          cases τ₂ with
          | clean => exact Or.inl s2
          | sec => exact s2
          | pr _ _ => simp [SecTy.le] at hτ₂
        have hupd := STm.eval_tblUpsert_take ν' (SymMsg.lift inp) ρ' d.cap (rk.2.2.mapSig σS)
          ((STm.roKey d h rt.1 rk.1).mapSig σS)
          ((d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) rk.2.1).mapSig σS) l₂ e2
        rw [hK] at hupd
        refine ⟨rfl, ?_⟩
        have hval : ∀ e ∈ l₂, e.1 = K'' →
            (if sec (.inl a) ⟨rk.2.1, hj⟩ then SecTy.sec else SecTy.clean).sem e.2 := by
          intro e he hek
          obtain ⟨-, hv2⟩ := i2 e he
          by_cases hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true
          · simp only [hs, ↓reduceIte]
            rcases hv2 with hc | ⟨hs', -⟩
            · exact Or.inl hc
            · exact Or.inr hs'
          · simp only [hs, Bool.false_eq_true, ↓reduceIte]
            rcases hv2 with hc | ⟨-, h'', hro'', lab, kk, hkey, L, hL, hfit⟩
            · exact hc
            · exfalso
              rw [hek, hK''] at hkey
              obtain ⟨htg, hrest⟩ := Msg.pair.inj hkey
              obtain ⟨hlab', -⟩ := Msg.pair.inj hrest
              have hh : h = h'' := d.tag_inj h h'' hro hro'' ν₀ (SymMsg.lift_injective htg)
              subst hh hlab'
              simp only [hs, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hlab
              exact LabShape.not_fits_of_apart _ _ (hlab L hL) _ hfitt hfit
        by_cases hf : ∃ e ∈ l₂.take d.cap, e.1 = K''
        · simp only [hf, ↓reduceIte] at hupd
          refine ⟨⟨Δ₂ ++ Δ₁, by rw [hupd, hl₂, List.append_assoc],
            by simpa [List.append_assoc] using i2, by simp only [List.length_append]; omega⟩, ?_⟩
          rw [STm.eval_tblVal_take (F := F.symb) ν' (SymMsg.lift inp) ρ' _ (d.cap + 1) _ l₂ hupd,
            hK]
          obtain ⟨e, he, hek⟩ := hf
          obtain ⟨e', he'⟩ : ∃ e', (l₂.take (d.cap + 1)).find?
              (fun e => decide (e.1 = K'')) = some e' :=
            Option.isSome_iff_exists.mp (List.find?_isSome.mpr
              ⟨e, List.take_subset_take_left _ (Nat.le_succ _) he, by simp [hek]⟩)
          rw [he']
          exact hval e' (List.mem_of_mem_take (List.mem_of_find?_eq_some he'))
            (by simpa using List.find?_some he')
        · simp only [hf, ↓reduceIte] at hupd
          have hv := eval_siteAns_symb d sec ν₀ (.inl ⟨a, i⟩) rk.2.1 hj (W := CRef C.withTbl)
            (SymMsg.lift inp) ρ'
          generalize hv' : ((d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) rk.2.1).mapSig
            σS).eval ν' (SymMsg.lift inp) ρ' = v' at hv hupd
          have hvsem : (if sec (.inl a) ⟨rk.2.1, hj⟩ then SecTy.sec else SecTy.clean).sem v' := by
            rw [hv]
            by_cases hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true
            · simp only [hs, ↓reduceIte, ActSig.instAct]
              exact Or.inr ⟨_, _, rfl⟩
            · simp [hs, ActSig.instAct, SecTy.sem, SymMsg.clean]
          refine ⟨⟨(K'', v') :: (Δ₂ ++ Δ₁), by rw [hupd, hl₂]; simp, ?_,
            by simp only [List.length_cons, List.length_append]; omega⟩, ?_⟩
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · refine ⟨?_, ?_⟩
              · rcases hkshape with hc | ⟨s', y', rfl⟩
                · have s1' : SymMsg.clean t' = true := s1
                  exact Or.inl (by simp [hK'', SymMsg.clean, s1', hc])
                · exact Or.inr ⟨_, t', s', y', rfl, SymMsg.clean_lift _, s1⟩
              · by_cases hs : sec (.inl a) ⟨rk.2.1, hj⟩ = true
                · refine Or.inr ⟨⟨d.ans (.inl a) ⟨rk.2.1, hj⟩, d.ix ⟨rk.2.1, hj⟩ (.inl ⟨a, i⟩),
                    by rw [hv]; simp [hs, ActSig.instAct]⟩, h, hro, t', k', rfl, ?_⟩
                  simp only [hs, ↓reduceIte, List.any_eq_true] at hlab
                  obtain ⟨L, hL, hr⟩ := hlab
                  exact ⟨L, hL, LabShape.fits_of_refines _ _ hr _ hfitt⟩
                · simp only [hs, Bool.false_eq_true, ↓reduceIte, SecTy.sem] at hvsem
                  exact Or.inl hvsem
            · exact i2 e (by rw [hl₂, ← List.append_assoc]; exact he)
          · rw [STm.eval_tblVal_take (F := F.symb) ν' (SymMsg.lift inp) ρ' _ (d.cap + 1) _
              ((K'', v') :: l₂) hupd, hK]
            simp only [List.take_succ_cons, List.find?_cons, decide_true, Option.map_some,
              Option.getD_some]
            exact hvsem
      · simp [hj] at hr
    · simp only [hro, Bool.false_eq_true, ite_false] at hr
      split_ifs at hr with hcl
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨by simpa [liftC_hash, STm.roize, hro] using c2,
        ⟨Δ₂ ++ Δ₁, by simpa [liftC_hash, STm.roize, hro] using e2, by simpa using i2,
          by simp; omega⟩, ?_⟩
      simp [liftC_hash, STm.roize, hro, STm.mapSig, STm.eval, SecTy.sem, SqSigMap.symb]
  | pair t u iht ihu =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hu, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, ⟨Δ₁, e1, i1, n1⟩, s1⟩ := iht st τ₁ j₁ l (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1)
      ht hT hinv
    obtain ⟨c2, ⟨Δ₂, e2, i2, n2⟩, s2⟩ := ihu _ τ₂ j₂ _ (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2)
      (by simpa [c1] using hu) e1 i1
    refine ⟨by simpa [liftC_pair, STm.roize] using c2,
      ⟨Δ₂ ++ Δ₁, by simpa [liftC_pair, STm.roize] using e2, by simpa using i2,
        by simp at n1 n2 ⊢; omega⟩, ?_⟩
    simp only [liftC_pair, STm.roize, STm.mapSig, STm.eval]
    exact SecTy.sem_mkPr τ₁ τ₂ s1 s2
  | fst t ih =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, h3⟩ := ih st τ₀ j₀ l (fun b j y => by simpa [STm.occurs] using h0 b j y) ht
      hT hinv
    refine ⟨h1, h2, ?_⟩
    simp only [liftC_fst, STm.roize, STm.mapSig, STm.eval]
    exact SecTy.sem_fstTy τ₀ h3
  | snd t ih =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨h1, h2, h3⟩ := ih st τ₀ j₀ l (fun b j y => by simpa [STm.occurs] using h0 b j y) ht
      hT hinv
    refine ⟨h1, h2, ?_⟩
    simp only [liftC_snd, STm.roize, STm.mapSig, STm.eval]
    exact SecTy.sem_sndTy τ₀ h3
  | ite c t e ihc iht ihe =>
    intro st τ j' l h0 hty hT hinv
    have h0' := fun b j y => h0 b j y
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0'
    simp only [STm.secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, hc, ⟨τ₂, j₂⟩, ht, ⟨τ₃, j₃⟩, he, τ₀, hj, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, ⟨Δ₁, e1, i1, n1⟩, -⟩ := ihc st τ₁ j₁ l (fun b j y => (h0' b j y).1.1) hc hT hinv
    obtain ⟨c2, ⟨Δ₂, e2, i2, n2⟩, s2⟩ := iht _ τ₂ j₂ _ (fun b j y => (h0' b j y).1.2)
      (by simpa [c1] using ht) e1 i1
    obtain ⟨c3, ⟨Δ₃, e3, i3, n3⟩, s3⟩ := ihe _ τ₃ j₃ _ (fun b j y => (h0' b j y).2)
      (by simpa [c2] using he) e2 i2
    refine ⟨by simpa [liftC_ite, STm.roize] using c3,
      ⟨Δ₃ ++ Δ₂ ++ Δ₁, by simpa [liftC_ite, STm.roize] using e3, by simpa using i3,
        by simp at n1 n2 n3 ⊢; omega⟩, ?_⟩
    simp only [liftC_ite, STm.roize, STm.mapSig, STm.eval]
    have hj' := SecTy.sem_join (N := N) (D := F.D) τ₂ τ₃ τ₀ hj
    split
    · exact (hj' _).1 s2
    · exact (hj' _).2 s3
  | eq t u iht ihu =>
    intro st τ j' l h0 hty hT hinv
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hu, hr⟩ := hty
    simp only at hr
    split_ifs at hr with hcl
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, ⟨Δ₁, e1, i1, n1⟩, -⟩ := iht st τ₁ j₁ l (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1)
      ht hT hinv
    obtain ⟨c2, ⟨Δ₂, e2, i2, n2⟩, -⟩ := ihu _ τ₂ j₂ _ (fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2)
      (by simpa [c1] using hu) e1 i1
    refine ⟨by simpa [liftC_eq, STm.roize] using c2,
      ⟨Δ₂ ++ Δ₁, by simpa [liftC_eq, STm.roize] using e2, by simpa using i2,
        by simp at n1 n2 ⊢; omega⟩, ?_⟩
    simp [liftC_eq, STm.roize, STm.mapSig, STm.eval, SecTy.sem, SymMsg.clean]

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable (d : ROSpot N F A q) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (Γ : CRef C → SecTy)

local notation "σS" => SqSigMap.symb F

/-- The entries of a table term's symbolic value lie in `K`. -/
def KeysIn (K : Set (SymMsg N F.D)) (m : SymMsg N F.D) : Prop :=
  ∀ e ∈ tblEntries (F := F.symb) m, e.1 ∈ K

theorem keysIn_of_append {K : Set (SymMsg N F.D)} {Δ l : List (SymMsg N F.D × SymMsg N F.D)}
    (h : KeysIn K (tblMsg (F := F.symb) (Δ ++ l))) : KeysIn K (tblMsg (F := F.symb) l) :=
  fun e he => h e (by simp only [tblEntries_tblMsg] at he ⊢; exact List.mem_append_right _ he)

open Classical in
/-- **One lookup of the oracle, read.** If the table, the key and the answer stand for their
symbolic values and the keys of the table after the upsert stand for distinct messages, the
upsert and the lookup after it stand for their symbolic values. -/
theorem lookup_real {W : Type} (n : ℕ) (ν : NameVal N) (ν' : NameVal N.symb) (inp : SqMsg F)
    (inp' : SqMsg F.symb) (ρ : W → SqMsg F) (ρ' : W → SymMsg N F.D) (T Kt vt : STm N F W)
    (l : List (SymMsg N F.D × SymMsg N F.D)) (K'' v' : SymMsg N F.D) (K : Set (SymMsg N F.D))
    (hKF : ∀ K₁ ∈ K, ∀ K₂ ∈ K, SymMsg.real ν K₁ = SymMsg.real ν K₂ → K₁ = K₂)
    (hT' : (T.mapSig σS).eval ν' inp' ρ' = tblMsg l) (hK' : (Kt.mapSig σS).eval ν' inp' ρ' = K'')
    (hv' : (vt.mapSig σS).eval ν' inp' ρ' = v')
    (hT : T.eval ν inp ρ = SymMsg.real ν (tblMsg (F := F.symb) l))
    (hK : Kt.eval ν inp ρ = SymMsg.real ν K'') (hv : vt.eval ν inp ρ = SymMsg.real ν v')
    (hin : KeysIn K (((STm.tblUpsert n T Kt vt).mapSig σS).eval ν' inp' ρ')) :
    (STm.tblUpsert n T Kt vt).eval ν inp ρ =
        SymMsg.real ν (((STm.tblUpsert n T Kt vt).mapSig σS).eval ν' inp' ρ') ∧
      (STm.tblVal (n + 1) (STm.tblUpsert n T Kt vt) Kt).eval ν inp ρ =
        SymMsg.real ν (((STm.tblVal (n + 1) (STm.tblUpsert n T Kt vt) Kt).mapSig σS).eval ν'
          inp' ρ') := by
  rw [SymMsg.real_tblMsg] at hT
  have hup' := STm.eval_tblUpsert_take (F := F.symb) ν' inp' ρ' n (T.mapSig σS) (Kt.mapSig σS)
    (vt.mapSig σS) l hT'
  rw [hK', hv'] at hup'
  have hup := STm.eval_tblUpsert_take ν inp ρ n T Kt vt _ hT
  rw [hK, hv] at hup
  rw [STm.mapSig_tblUpsert] at hin ⊢
  rw [STm.mapSig_tblVal, STm.mapSig_tblUpsert]
  -- the keys of the new table, and the key itself, lie in `K`
  have hnew : ∀ l' : List (SymMsg N F.D × SymMsg N F.D),
      (STm.tblUpsert n (T.mapSig σS) (Kt.mapSig σS) (vt.mapSig σS)).eval ν' inp' ρ' =
        tblMsg l' → (∀ e ∈ l, e ∈ l') → (∃ e ∈ l', e.1 = K'') →
      (STm.tblUpsert n T Kt vt).eval ν inp ρ = SymMsg.real ν (tblMsg (F := F.symb) l') →
      (STm.tblUpsert n T Kt vt).eval ν inp ρ =
          SymMsg.real ν ((STm.tblUpsert n (T.mapSig σS) (Kt.mapSig σS) (vt.mapSig σS)).eval ν'
            inp' ρ') ∧
        (STm.tblVal (n + 1) (STm.tblUpsert n T Kt vt) Kt).eval ν inp ρ =
          SymMsg.real ν ((STm.tblVal (n + 1)
            (STm.tblUpsert n (T.mapSig σS) (Kt.mapSig σS) (vt.mapSig σS))
            (Kt.mapSig σS)).eval ν' inp' ρ') := by
    intro l' hl' _ hkey hreal
    have hinl : ∀ e ∈ l', e.1 ∈ K := by
      intro e he
      exact hin e (by rw [hl', tblEntries_tblMsg]; exact he)
    obtain ⟨e₀, he₀, hk₀⟩ := hkey
    have hKK : K'' ∈ K := hk₀ ▸ hinl e₀ he₀
    have hfaith : SymMsg.KeyFaith (F := F) ν (l'.take (n + 1)) K'' := fun e he hr =>
      hKF _ (hinl e (List.mem_of_mem_take he)) _ hKK hr
    refine ⟨by rw [hl']; exact hreal, ?_⟩
    rw [SymMsg.real_tblMsg] at hreal
    rw [STm.eval_tblVal_take ν inp ρ Kt (n + 1) _ _ hreal,
      STm.eval_tblVal_take (F := F.symb) ν' inp' ρ' (Kt.mapSig σS) (n + 1) _ l' hl', hK, hK',
      ← List.map_take, SymMsg.find?_realE hfaith]
    cases (l'.take (n + 1)).find? (fun e => decide (e.1 = K'')) <;> rfl
  have hfaithc : SymMsg.KeyFaith (F := F) ν (l.take n) K'' := by
    intro e he hr
    by_cases hf : ∃ e ∈ l.take n, e.1 = K''
    · rw [ite_eq_left hf] at hup'
      have hinl : ∀ e ∈ l, e.1 ∈ K := fun e he => hin e (by
        rw [hup', tblEntries_tblMsg]; exact he)
      obtain ⟨e₀, he₀, hk₀⟩ := hf
      exact hKF _ (hinl e (List.mem_of_mem_take he)) _
        (hk₀ ▸ hinl e₀ (List.mem_of_mem_take he₀)) hr
    · rw [ite_eq_right hf] at hup'
      have hinl : ∀ e ∈ (K'', v') :: l, e.1 ∈ K := fun e he => hin e (by
        rw [hup', tblEntries_tblMsg]; exact he)
      exact hKF _ (hinl e (List.mem_cons_of_mem _ (List.mem_of_mem_take he))) _
        (hinl _ List.mem_cons_self) hr
  have hiff : (∃ e ∈ (l.map (SymMsg.realE (F := F) ν)).take n, e.1 = SymMsg.real ν K'') ↔
      ∃ e ∈ l.take n, e.1 = K'' := by
    rw [← List.map_take]
    exact SymMsg.exists_realE_iff hfaithc
  by_cases hf : ∃ e ∈ l.take n, e.1 = K''
  · rw [ite_eq_left hf] at hup'
    rw [ite_eq_left (hiff.mpr hf)] at hup
    obtain ⟨e₀, he₀, hk₀⟩ := hf
    exact hnew l hup' (fun e he => he) ⟨e₀, List.mem_of_mem_take he₀, hk₀⟩
      (by rw [hup, SymMsg.real_tblMsg])
  · rw [ite_eq_right hf] at hup'
    rw [ite_eq_right (fun h => hf (hiff.mp h))] at hup
    exact hnew _ hup' (fun e he => List.mem_cons_of_mem _ he) ⟨_, List.mem_cons_self, rfl⟩
      (by rw [hup, SymMsg.real_tblMsg]; rfl)

open Classical in
/-- **The real thread of a typed term.** When the keys of the final symbolic table pairwise stand
for distinct messages (`hKF`), the thread of a typed term evaluates at the real valuation `ν`
and the cells standing for the symbolic cells to the messages its symbolic value and its
symbolic table stand for. -/
theorem roize_real (htag : d.TagConst) (ν₀ ν : NameVal N)
    (hν : ∀ s y, secSym d sec s = false → ν s y = ν₀ s y) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (K : Set (SymMsg N F.D))
    (hKF : ∀ K₁ ∈ K, ∀ K₂ ∈ K, SymMsg.real ν K₁ = SymMsg.real ν K₂ → K₁ = K₂)
    (t : STm N F (CRef C)) :
    ∀ (st : ℕ × STm N F (CRef C.withTbl)) (τ : SecTy) (j' : ℕ)
      (l : List (SymMsg N F.D × SymMsg N F.D)),
      (∀ b j y, t.occurs (d.ans b j) y = false) →
      t.secTy d (.inl a) sec kc labs Γ st.1 = some (τ, j') →
      (st.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
        tblMsg l → SymTblInv d labs ν₀ l →
      st.2.eval ν inp (fun r => SymMsg.real ν (ρ' r)) = SymMsg.real ν (tblMsg (F := F.symb) l) →
      KeysIn K ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') →
      ((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.eval ν inp
          (fun r => SymMsg.real ν (ρ' r)) =
        SymMsg.real ν ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).1.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') ∧
      ((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.eval ν inp
          (fun r => SymMsg.real ν (ρ' r)) =
        SymMsg.real ν ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') := by
  set ν' := NameVal.symb (secSym d sec) ν₀ with hν'
  induction t with
  | name s y =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have hs : secSym d sec s = false := secSym_of_ansFree_occ d sec _ h0 s y (by simp [STm.occurs])
    refine ⟨?_, by simpa [liftC, STm.bind, STm.roize, hT] using hTr⟩
    simp [liftC, STm.bind, STm.roize, STm.mapSig, STm.eval, SqSigMap.symb, hν', NameVal.symb, hs,
      SymMsg.real, hν s y hs]
  | cst c =>
    intro st τ j' l h0 hty hT hinv hTr hK
    exact ⟨rfl, by simpa [liftC, STm.bind, STm.roize, hT] using hTr⟩
  | bool b =>
    intro st τ j' l h0 hty hT hinv hTr hK
    exact ⟨rfl, by simpa [liftC, STm.bind, STm.roize, hT] using hTr⟩
  | input =>
    intro st τ j' l h0 hty hT hinv hTr hK
    exact ⟨(SymMsg.real_lift ν inp).symm, by simpa [liftC, STm.bind, STm.roize, hT] using hTr⟩
  | var r =>
    intro st τ j' l h0 hty hT hinv hTr hK
    exact ⟨rfl, by simpa [liftC, STm.bind, STm.roize, hT] using hTr⟩
  | fn f t ih =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have hty' := hty
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty'
    obtain ⟨⟨τ₀, j₀⟩, ht, hr⟩ := hty'
    simp only at hr
    split_ifs at hr with hc
    subst hc
    have h0' : ∀ b j y, t.occurs (d.ans b j) y = false := fun b j y => by
      simpa [STm.occurs] using h0 b j y
    obtain ⟨-, -, s1⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ t st _ _ l h0' ht hT hinv
    obtain ⟨e1, e2⟩ := ih st _ _ l h0' ht hT hinv hTr (by simpa [liftC_fn, STm.roize] using hK)
    refine ⟨?_, by simpa [liftC_fn, STm.roize] using e2⟩
    simp only [liftC_fn, STm.roize, STm.mapSig, STm.eval, e1, SqSigMap.symb_fn, FunSig.symb,
      SymMsg.real_lift]
    rw [SymMsg.real_of_clean ν s1]
  | pair t u iht ihu =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have h0t : ∀ b j y, t.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1
    have h0u : ∀ b j y, u.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2
    have hty' := hty
    simp only [STm.secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty'
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hu, -⟩ := hty'
    obtain ⟨c1, ⟨Δ₁, e1, i1, -⟩, -⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ t st τ₁ j₁ l h0t ht hT hinv
    have hu' := hu
    rw [← c1] at hu'
    obtain ⟨-, ⟨Δ₂, e2, -, -⟩, -⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ u _ τ₂ j₂ _ h0u hu' e1 i1
    have hKu := hK
    simp only [liftC_pair, STm.roize] at hKu
    have hKt : KeysIn K ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
        ν' (SymMsg.lift inp) ρ') := by
      rw [e1]; rw [e2] at hKu; exact keysIn_of_append hKu
    obtain ⟨a1, b1⟩ := iht st τ₁ j₁ l h0t ht hT hinv hTr hKt
    obtain ⟨a2, b2⟩ := ihu _ τ₂ j₂ _ h0u hu' e1 i1 (by rw [b1, e1]) hKu
    refine ⟨?_, by simpa [liftC_pair, STm.roize] using b2⟩
    simp only [liftC_pair, STm.roize, STm.mapSig, STm.eval, a1, a2, SymMsg.real]
  | eq t u iht ihu =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have h0t : ∀ b j y, t.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1
    have h0u : ∀ b j y, u.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2
    have hty' := hty
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty'
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hu, hr⟩ := hty'
    simp only at hr
    split_ifs at hr with hcl
    obtain ⟨rfl, rfl⟩ := hcl
    obtain ⟨c1, ⟨Δ₁, e1, i1, -⟩, s1⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ t st _ j₁ l h0t ht hT hinv
    have hu' := hu
    rw [← c1] at hu'
    obtain ⟨-, ⟨Δ₂, e2, -, -⟩, s2⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ u _ _ j₂ _ h0u hu' e1 i1
    have hKu := hK
    simp only [liftC_eq, STm.roize] at hKu
    have hKt : KeysIn K ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
        ν' (SymMsg.lift inp) ρ') := by
      rw [e1]; rw [e2] at hKu; exact keysIn_of_append hKu
    obtain ⟨a1, b1⟩ := iht st _ j₁ l h0t ht hT hinv hTr hKt
    obtain ⟨a2, b2⟩ := ihu _ _ j₂ _ h0u hu' e1 i1 (by rw [b1, e1]) hKu
    refine ⟨?_, by simpa [liftC_eq, STm.roize] using b2⟩
    simp only [liftC_eq, STm.roize, STm.mapSig, STm.eval, a1, a2, SymMsg.real]
    exact congrArg Msg.bool (decide_eq_decide.mpr
      ⟨SymMsg.real_inj_of_clean ν s1 s2, fun h => h ▸ rfl⟩)
  | fst t ih =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have hty' := hty
    simp only [STm.secTy, Option.map_eq_some_iff] at hty'
    obtain ⟨⟨τ₀, j₀⟩, ht, -⟩ := hty'
    obtain ⟨a1, b1⟩ := ih st τ₀ j₀ l (fun b j y => by simpa [STm.occurs] using h0 b j y) ht hT
      hinv hTr (by simpa [liftC_fst, STm.roize] using hK)
    refine ⟨?_, by simpa [liftC_fst, STm.roize] using b1⟩
    simp only [liftC_fst, STm.roize, STm.mapSig, STm.eval, a1, SymMsg.real_fst]
  | snd t ih =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have hty' := hty
    simp only [STm.secTy, Option.map_eq_some_iff] at hty'
    obtain ⟨⟨τ₀, j₀⟩, ht, -⟩ := hty'
    obtain ⟨a1, b1⟩ := ih st τ₀ j₀ l (fun b j y => by simpa [STm.occurs] using h0 b j y) ht hT
      hinv hTr (by simpa [liftC_snd, STm.roize] using hK)
    refine ⟨?_, by simpa [liftC_snd, STm.roize] using b1⟩
    simp only [liftC_snd, STm.roize, STm.mapSig, STm.eval, a1, SymMsg.real_snd]
  | ite c t e ihc iht ihe =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have h0' := fun b j y => h0 b j y
    simp only [STm.occurs, Bool.or_eq_false_iff] at h0'
    have hty' := hty
    simp only [STm.secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty'
    obtain ⟨⟨τ₁, j₁⟩, hc, ⟨τ₂, j₂⟩, ht, ⟨τ₃, j₃⟩, he, -⟩ := hty'
    obtain ⟨c1, ⟨Δ₁, e1, i1, -⟩, -⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ c st τ₁ j₁ l (fun b j y => (h0' b j y).1.1)
        hc hT hinv
    have ht' := ht
    rw [← c1] at ht'
    obtain ⟨c2, ⟨Δ₂, e2, i2, -⟩, -⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ t _ τ₂ j₂ _ (fun b j y => (h0' b j y).1.2)
        ht' e1 i1
    have he' := he
    rw [← c2] at he'
    obtain ⟨-, ⟨Δ₃, e3, -, -⟩, -⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ e _ τ₃ j₃ _ (fun b j y => (h0' b j y).2)
        he' e2 i2
    have hKe := hK
    simp only [liftC_ite, STm.roize] at hKe
    have hKt : KeysIn K ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩))
        ((liftC c).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2).2.2.mapSig σS).eval
        ν' (SymMsg.lift inp) ρ') := by
      rw [e2]; rw [e3] at hKe; exact keysIn_of_append hKe
    have hKc : KeysIn K ((((liftC c).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
        ν' (SymMsg.lift inp) ρ') := by
      rw [e1]; rw [e2] at hKt; exact keysIn_of_append hKt
    obtain ⟨a1, b1⟩ := ihc st τ₁ j₁ l (fun b j y => (h0' b j y).1.1) hc hT hinv hTr hKc
    obtain ⟨a2, b2⟩ := iht _ τ₂ j₂ _ (fun b j y => (h0' b j y).1.2) ht' e1 i1 (by rw [b1, e1]) hKt
    obtain ⟨a3, b3⟩ := ihe _ τ₃ j₃ _ (fun b j y => (h0' b j y).2) he' e2 i2 (by rw [b2, e2]) hKe
    refine ⟨?_, by simpa [liftC_ite, STm.roize] using b3⟩
    simp only [liftC_ite, STm.roize, STm.mapSig, STm.eval, a1, a2, a3, SymMsg.isTrue_real]
    split <;> rfl
  | hash h t k iht ihk =>
    intro st τ j' l h0 hty hT hinv hTr hK
    have h0t : ∀ b j y, t.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.1
    have h0k : ∀ b j y, k.occurs (d.ans b j) y = false := fun b j y => by
      have := h0 b j y; simp only [STm.occurs, Bool.or_eq_false_iff] at this; exact this.2
    have hty' := hty
    simp only [STm.secTy, Option.bind_eq_some_iff] at hty'
    obtain ⟨⟨τ₁, j₁⟩, ht, ⟨τ₂, j₂⟩, hk, hr⟩ := hty'
    obtain ⟨c1, ⟨Δ₁, e1, i1, -⟩, s1⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ t st τ₁ j₁ l h0t ht hT hinv
    have hk' := hk
    rw [← c1] at hk'
    obtain ⟨-, ⟨Δ₂, e2, -, -⟩, s2⟩ :=
      roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ k _ τ₂ j₂ _ h0k hk' e1 i1
    by_cases hro : d.isRO h = true
    · rw [liftC_hash, STm.roize_hash_ro d _ h (liftC t) (liftC k) st hro] at hK ⊢
      simp only at hK ⊢
      have hKk : KeysIn K (((((liftC k).roize d (d.siteAns (.inl ⟨a, i⟩))
          ((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2).2.2).mapSig σS).eval ν'
          (SymMsg.lift inp) ρ') := by
        have hK2 := hK
        rw [STm.mapSig_tblUpsert, STm.eval_tblUpsert_take (F := F.symb) _ _ _ _ _ _ _ _ e2]
          at hK2
        rw [e2]
        split_ifs at hK2
        · exact hK2
        · exact keysIn_of_append (Δ := [_]) hK2
      have hKt : KeysIn K ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          ν' (SymMsg.lift inp) ρ') := by
        rw [e1]; rw [e2] at hKk; exact keysIn_of_append hKk
      obtain ⟨a1, b1⟩ := iht st τ₁ j₁ l h0t ht hT hinv hTr hKt
      obtain ⟨a2, b2⟩ := ihk _ τ₂ j₂ _ h0k hk' e1 i1 (by rw [b1, e1]) hKk
      have key := lookup_real d.cap ν ν' inp (SymMsg.lift inp)
        (fun r => SymMsg.real ν (ρ' r)) ρ' _ _ _ _ _ _ K hKF e2 rfl rfl
        (b2.trans (by rw [e2])) ?_ (eval_siteAns_real d sec ν₀ ν hν _ _ _ _ _ _) hK
      · exact ⟨key.2, key.1⟩
      · simp only [STm.roKey, STm.mapSig, STm.eval, a1, a2, SymMsg.real]
        rw [eval_tag d htag ν ν₀ h inp, eval_tag_symb d sec htag ν₀ h inp ρ', SymMsg.real_lift]
    · simp only [hro, Bool.false_eq_true, ite_false] at hr
      split_ifs at hr with hcl
      obtain ⟨rfl, rfl⟩ := hcl
      have hKk := hK
      simp only [liftC_hash, STm.roize, hro, Bool.false_eq_true, ite_false] at hKk
      have hKt : KeysIn K ((((liftC t).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          ν' (SymMsg.lift inp) ρ') := by
        rw [e1]; rw [e2] at hKk; exact keysIn_of_append hKk
      obtain ⟨a1, b1⟩ := iht st _ j₁ l h0t ht hT hinv hTr hKt
      obtain ⟨a2, b2⟩ := ihk _ _ j₂ _ h0k hk' e1 i1 (by rw [b1, e1]) hKk
      refine ⟨?_, by simpa [liftC_hash, STm.roize, hro] using b2⟩
      simp only [liftC_hash, STm.roize, hro, Bool.false_eq_true, ite_false, STm.mapSig, STm.eval,
        a1, a2, SqSigMap.symb_hs, FunSig.symb, SymMsg.real_lift]
      rw [SymMsg.real_of_clean ν s1, SymMsg.real_of_clean ν s2]

end SqProtoS


namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable (P : SqProtoS N F A C) (d : ROSpot N F A q) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (Γ : CRef C → SecTy)

local notation "σS" => SqSigMap.symb F

/-- **The symbolic thread of the typed updates.** -/
theorem roUpds_symb (htag : d.TagConst) (ν₀ : NameVal N) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r)))
    (hans : ∀ r u, P.upd a i r = some u → ∀ b j y, u.occurs (d.ans b j) y = false) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) (j' : ℕ)
      (l : List (SymMsg N F.D × SymMsg N F.D)),
      P.updsTy d sec kc labs Γ a i L st.1 = some j' →
      (st.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
        tblMsg l → SymTblInv d labs ν₀ l →
      (P.roUpds d a i L st).2.1 = j' ∧
      (∃ Δ, ((P.roUpds d a i L st).2.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
          (SymMsg.lift inp) ρ' = tblMsg (Δ ++ l) ∧
        SymTblInv d labs ν₀ (Δ ++ l) ∧ Δ.length + st.1 ≤ j') ∧
      (∀ r t, (P.roUpds d a i L st).1 r = some t →
        (Γ r).sem ((t.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')) := by
  intro L
  induction L with
  | nil =>
    intro st j' l hty hT hinv
    simp only [updsTy, Option.some.injEq] at hty
    subst hty
    exact ⟨rfl, ⟨[], by simpa [roUpds_nil] using hT, by simpa using hinv, by simp⟩,
      fun r t ht => by simp [roUpds_nil] at ht⟩
  | cons r rs ih =>
    intro st j' l hty hT hinv
    cases hu : P.upd a i r with
    | none =>
      simp only [updsTy, hu] at hty
      obtain ⟨h1, h2, h3⟩ := ih st j' l hty hT hinv
      simp only [roUpds_cons, hu]
      exact ⟨h1, h2, h3⟩
    | some u =>
      simp only [updsTy, hu, Option.bind_eq_some_iff] at hty
      obtain ⟨⟨τ, j₁⟩, hty1, hrest⟩ := hty
      simp only at hrest
      split_ifs at hrest with hle
      obtain ⟨c1, ⟨Δ₁, e1, i1, n1⟩, s1⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ u st τ
        j₁ l (hans r u hu) hty1 hT hinv
      obtain ⟨c2, ⟨Δ₂, e2, i2, n2⟩, s2⟩ := ih _ j' _ (by rw [c1]; exact hrest) e1 i1
      simp only [roUpds_cons, hu]
      refine ⟨c2, ⟨Δ₂ ++ Δ₁, by simpa using e2, by simpa using i2, by
        simp only [List.length_append]; omega⟩, fun r' t ht => ?_⟩
      by_cases hr : r' = r
      · subst hr
        simp only [ite_true, Option.some.injEq] at ht
        subst ht
        exact SecTy.sem_le τ (Γ r') hle _ s1
      · simp only [hr, ite_false] at ht
        exact s2 r' t ht

/-- **The real thread of the typed updates.** -/
theorem roUpds_real (htag : d.TagConst) (ν₀ ν : NameVal N)
    (hν : ∀ s y, secSym d sec s = false → ν s y = ν₀ s y) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r)))
    (hans : ∀ r u, P.upd a i r = some u → ∀ b j y, u.occurs (d.ans b j) y = false)
    (K : Set (SymMsg N F.D))
    (hKF : ∀ K₁ ∈ K, ∀ K₂ ∈ K, SymMsg.real ν K₁ = SymMsg.real ν K₂ → K₁ = K₂) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) (j' : ℕ)
      (l : List (SymMsg N F.D × SymMsg N F.D)),
      P.updsTy d sec kc labs Γ a i L st.1 = some j' →
      (st.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' =
        tblMsg l → SymTblInv d labs ν₀ l →
      st.2.eval ν inp (fun r => SymMsg.real ν (ρ' r)) = SymMsg.real ν (tblMsg (F := F.symb) l) →
      KeysIn K (((P.roUpds d a i L st).2.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
          (SymMsg.lift inp) ρ') →
      (∀ r, ((P.roUpds d a i L st).1 r).map (·.eval ν inp (fun r => SymMsg.real ν (ρ' r))) =
        ((P.roUpds d a i L st).1 r).map fun t => SymMsg.real ν ((t.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')) ∧
      (P.roUpds d a i L st).2.2.eval ν inp (fun r => SymMsg.real ν (ρ' r)) =
        SymMsg.real ν (((P.roUpds d a i L st).2.2.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') := by
  intro L
  induction L with
  | nil =>
    intro st j' l hty hT hinv hTr hK
    exact ⟨fun r => rfl, by simpa [roUpds_nil, hT] using hTr⟩
  | cons r rs ih =>
    intro st j' l hty hT hinv hTr hK
    cases hu : P.upd a i r with
    | none =>
      simp only [updsTy, hu] at hty
      simp only [roUpds_cons, hu] at hK ⊢
      exact ih st j' l hty hT hinv hTr hK
    | some u =>
      simp only [updsTy, hu, Option.bind_eq_some_iff] at hty
      obtain ⟨⟨τ, j₁⟩, hty1, hrest⟩ := hty
      simp only at hrest
      split_ifs at hrest with hle
      obtain ⟨c1, ⟨Δ₁, e1, i1, -⟩, -⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ u st τ
        j₁ l (hans r u hu) hty1 hT hinv
      have hrest' : P.updsTy d sec kc labs Γ a i rs
          ((liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.1 = some j' := by rw [c1]; exact hrest
      obtain ⟨-, ⟨Δ₂, e2, -, -⟩, -⟩ := roUpds_symb P d sec kc labs Γ htag ν₀ a i inp ρ' hΓ hans
        rs _ j' _ hrest' e1 i1
      simp only [roUpds_cons, hu] at hK ⊢
      have hKu : KeysIn K ((((liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.2.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') := by
        rw [e1]; rw [e2] at hK; exact keysIn_of_append hK
      obtain ⟨a1, b1⟩ := roize_real d sec kc labs Γ htag ν₀ ν hν a i inp ρ' hΓ K hKF u st τ j₁ l
        (hans r u hu) hty1 hT hinv hTr hKu
      obtain ⟨a2, b2⟩ := ih _ j' _ hrest' e1 i1 (by rw [b1, e1]) hK
      refine ⟨fun r' => ?_, b2⟩
      by_cases hr : r' = r
      · simp [hr, a1]
      · simp only [hr, ite_false]
        exact a2 r'

end SqProtoS

namespace STm

variable {N : NameSig} {F : FunSig N} {A : ActSig} {q : ℕ} {V : Type}

/-- The site numbers of a typed term stay below `nsite` once a site is passed. -/
theorem secTy_le (d : ROSpot N F A q) (b : A.Act ⊕ Unit)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (t : STm N F V) :
    ∀ (j : ℕ) (τ : SecTy) (j' : ℕ), t.secTy d b sec kc labs Γ j = some (τ, j') →
      j ≤ j' ∧ (j' = j ∨ j' ≤ d.nsite) := by
  induction t with
  | fn f t ih =>
    intro j τ j' h
    simp only [secTy, Option.bind_eq_some_iff] at h
    obtain ⟨⟨τ₀, j₀⟩, h1, h2⟩ := h
    simp only at h2
    split_ifs at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ih j τ₀ j₀ h1
  | hash h t k iht ihk =>
    intro j τ j' hty
    simp only [secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, hr⟩ := hty
    have a1 := iht j τ₁ j₁ h1
    have a2 := ihk j₁ τ₂ j₂ h2
    simp only at hr
    split_ifs at hr with hro hj
    · simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨by omega, Or.inr hj⟩
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨by omega, by omega⟩
  | pair t u iht ihu =>
    intro j τ j' hty
    simp only [secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have a1 := iht j τ₁ j₁ h1
    have a2 := ihu j₁ τ₂ _ h2
    exact ⟨by omega, by omega⟩
  | fst t ih =>
    intro j τ j' hty
    simp only [secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, h1, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ih j τ₀ _ h1
  | snd t ih =>
    intro j τ j' hty
    simp only [secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₀, j₀⟩, h1, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ih j τ₀ _ h1
  | ite c t e ihc iht ihe =>
    intro j τ j' hty
    simp only [secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, ⟨τ₃, j₃⟩, h3, τ₀, -, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have a1 := ihc j τ₁ j₁ h1
    have a2 := iht j₁ τ₂ j₂ h2
    have a3 := ihe j₂ τ₃ _ h3
    exact ⟨by omega, by omega⟩
  | eq t u iht ihu =>
    intro j τ j' hty
    simp only [secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, hr⟩ := hty
    simp only at hr
    split_ifs at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have a1 := iht j τ₁ j₁ h1
    have a2 := ihu j₁ τ₂ j₂ h2
    exact ⟨by omega, by omega⟩
  | _ =>
    intro j τ j' hty
    simp only [secTy, Option.some.injEq, Prod.mk.injEq] at hty
    exact ⟨by omega, Or.inl (by omega)⟩

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

theorem updsTy_le (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) :
    ∀ (L : List (CRef C)) (j j' : ℕ), P.updsTy d sec kc labs Γ a i L j = some j' →
      j ≤ j' ∧ (j' = j ∨ j' ≤ d.nsite) := by
  intro L
  induction L with
  | nil => intro j j' h; simp only [updsTy, Option.some.injEq] at h; omega
  | cons r rs ih =>
    intro j j' h
    cases hu : P.upd a i r with
    | none => simp only [updsTy, hu] at h; exact ih j j' h
    | some u =>
      simp only [updsTy, hu, Option.bind_eq_some_iff] at h
      obtain ⟨⟨τ, j₁⟩, h1, h2⟩ := h
      simp only at h2
      split_ifs at h2
      have a1 := STm.secTy_le d (.inl a) sec kc labs Γ u j τ j₁ h1
      have a2 := ih j₁ j' h2
      exact ⟨by omega, by omega⟩

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

/-- The types of the condition, the output and the updates of a typed instance. -/
theorem ROKeyOnly.instTy_spec (hP : P.ROKeyOnly d sec kc labs Γ) (a : A.Act) (i : A.Ix a) :
    ∃ τc jc jo j', (P.cond a i).secTy d (.inl a) sec kc labs Γ 0 = some (τc, jc) ∧
      (P.out a i).secTy d (.inl a) sec kc labs Γ jc = some (.clean, jo) ∧
      P.updsTy d sec kc labs Γ a i (Finset.univ : Finset (CRef C)).toList jo = some j' ∧
      j' ≤ d.nsite := by
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.mp (hP.typed a i)
  unfold instTy at hj'
  simp only [Option.bind_eq_some_iff] at hj'
  obtain ⟨⟨τc, jc⟩, hc, ⟨τo, jo⟩, ho, hr⟩ := hj'
  simp only at hr
  split_ifs at hr with hτo
  subst hτo
  have b1 := STm.secTy_le d (.inl a) sec kc labs Γ _ 0 τc jc hc
  have b2 := STm.secTy_le d (.inl a) sec kc labs Γ _ jc _ jo ho
  have b3 := updsTy_le P d sec kc labs Γ a i _ jo j' hr
  exact ⟨τc, jc, jo, j', hc, ho, hr, by omega⟩

/-- **The symbolic thread of a typed instance**: the final table extends the table by at most
`nsite` entries and keeps the invariant, the output is clean and the updates have the types of
their cells. -/
theorem thread_symb (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν₀ : NameVal N)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (l : List (SymMsg N F.D × SymMsg N F.D))
    (hT : ρ' C.roTbl = tblMsg (F := F.symb) l) (hinv : SymTblInv d labs ν₀ l) :
    (∃ Δ, (((P.roThread d a i).2.2).mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
        (SymMsg.lift inp) ρ' = tblMsg (Δ ++ l) ∧ SymTblInv d labs ν₀ (Δ ++ l) ∧
        Δ.length ≤ d.nsite) ∧
      SymMsg.clean ((((P.roThread d a i).1.2.1).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') = true ∧
      (∀ r t, (P.roThread d a i).1.2.2 r = some t →
        (Γ r).sem ((t.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')) := by
  obtain ⟨τc, jc, jo, j', hc, ho, hu, hj'⟩ := hP.instTy_spec a i
  have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' = tblMsg l := hT
  obtain ⟨cc, ⟨Δ₁, e1, i1, n1⟩, -⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ
    (P.cond a i) (0, .var C.roTbl) τc jc l (hP.ansFree.cond a i) hc hT' hinv
  obtain ⟨co, ⟨Δ₂, e2, i2, n2⟩, so⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ
    (P.out a i) _ .clean jo _ (hP.ansFree.out a i) (by rw [cc]; exact ho) e1 i1
  obtain ⟨-, ⟨Δ₃, e3, i3, n3⟩, su⟩ := roUpds_symb P d sec kc labs Γ htag ν₀ a i inp ρ' hΓ
    (fun r u hu b j y => hP.ansFree.upd a i r u b j y hu) _ _ j' _ (by rw [co]; exact hu) e2 i2
  refine ⟨⟨Δ₃ ++ Δ₂ ++ Δ₁, by simpa [roThread_eq] using e3, by simpa using i3, ?_⟩, so, su⟩
  simp only [List.length_append]
  simp only at n1 n2 n3
  omega

/-- **The real thread of a typed instance.** When the keys of its final symbolic table stand for
distinct messages, the condition, the output, the updates and the final table of the thread of a
typed instance evaluate at `ν` to what their symbolic values stand for. -/
theorem thread_real (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν₀ ν : NameVal N)
    (hν : ∀ s y, secSym d sec s = false → ν s y = ν₀ s y) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) (ρ' : CRef C.withTbl → SymMsg N F.D)
    (hΓ : ∀ r, (Γ r).sem (ρ' (CellSig.embRef r))) (l : List (SymMsg N F.D × SymMsg N F.D))
    (hT : ρ' C.roTbl = tblMsg (F := F.symb) l) (hinv : SymTblInv d labs ν₀ l)
    (K : Set (SymMsg N F.D))
    (hKF : ∀ K₁ ∈ K, ∀ K₂ ∈ K, SymMsg.real ν K₁ = SymMsg.real ν K₂ → K₁ = K₂)
    (hK : KeysIn K ((((P.roThread d a i).2.2).mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
      (SymMsg.lift inp) ρ')) :
    (P.roThread d a i).1.1.eval ν inp (fun r => SymMsg.real ν (ρ' r)) =
        SymMsg.real ν (((P.roThread d a i).1.1.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
          (SymMsg.lift inp) ρ') ∧
      (P.roThread d a i).1.2.1.eval ν inp (fun r => SymMsg.real ν (ρ' r)) =
        SymMsg.real ν (((P.roThread d a i).1.2.1.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') ∧
      (∀ r, ((P.roThread d a i).1.2.2 r).map (·.eval ν inp (fun r => SymMsg.real ν (ρ' r))) =
        ((P.roThread d a i).1.2.2 r).map fun t => SymMsg.real ν ((t.mapSig σS).eval
          (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ')) ∧
      (P.roThread d a i).2.2.eval ν inp (fun r => SymMsg.real ν (ρ' r)) =
        SymMsg.real ν (((P.roThread d a i).2.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
          (SymMsg.lift inp) ρ') := by
  obtain ⟨τc, jc, jo, j', hc, ho, hu, -⟩ := hP.instTy_spec a i
  have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ' = tblMsg l := hT
  have hTr : (STm.var C.roTbl : STm N F (CRef C.withTbl)).eval ν inp
      (fun r => SymMsg.real ν (ρ' r)) = SymMsg.real ν (tblMsg (F := F.symb) l) := by
    simp only [STm.eval, hT]
  have hans := fun r u hu b j y => hP.ansFree.upd a i r u b j y hu
  obtain ⟨cc, ⟨Δ₁, e1, i1, -⟩, -⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ
    (P.cond a i) (0, .var C.roTbl) τc jc l (hP.ansFree.cond a i) hc hT' hinv
  have ho' := ho
  rw [← cc] at ho'
  obtain ⟨co, ⟨Δ₂, e2, i2, -⟩, -⟩ := roize_symb d sec kc labs Γ htag ν₀ a i inp ρ' hΓ
    (P.out a i) _ .clean jo _ (hP.ansFree.out a i) ho' e1 i1
  have hu' := hu
  rw [← co] at hu'
  obtain ⟨-, ⟨Δ₃, e3, -, -⟩, -⟩ := roUpds_symb P d sec kc labs Γ htag ν₀ a i inp ρ' hΓ hans
    _ _ j' _ hu' e2 i2
  simp only [roThread_eq] at hK ⊢
  have hKo : KeysIn K ((((liftC (P.out a i)).roize d (d.siteAns (.inl ⟨a, i⟩))
      ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2).2.2.mapSig
        σS).eval (NameVal.symb (secSym d sec) ν₀) (SymMsg.lift inp) ρ') := by
    rw [e2]; rw [e3] at hK; exact keysIn_of_append hK
  have hKc : KeysIn K ((((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩))
      (0, .var C.roTbl)).2.2.mapSig σS).eval (NameVal.symb (secSym d sec) ν₀)
        (SymMsg.lift inp) ρ') := by
    rw [e1]; rw [e2] at hKo; exact keysIn_of_append hKo
  obtain ⟨a1, b1⟩ := roize_real d sec kc labs Γ htag ν₀ ν hν a i inp ρ' hΓ K hKF (P.cond a i)
    (0, .var C.roTbl) τc jc l (hP.ansFree.cond a i) hc hT' hinv hTr hKc
  obtain ⟨a2, b2⟩ := roize_real d sec kc labs Γ htag ν₀ ν hν a i inp ρ' hΓ K hKF (P.out a i)
    _ .clean jo _ (hP.ansFree.out a i) ho' e1 i1 (by rw [b1, e1]) hKo
  obtain ⟨a3, b3⟩ := roUpds_real P d sec kc labs Γ htag ν₀ ν hν a i inp ρ' hΓ hans K hKF
    _ _ j' _ hu' e2 i2 (by rw [b2, e2]) hK
  exact ⟨a1, a2, a3, b3⟩

end SqProtoS

/-! ## The symbolic run and the formula of secrecy -/

namespace SymMsg

variable {N : NameSig} {D : Type}

/-- The symbolic name `ξ` occurs in a symbolic message. -/
def HasSym (ξ : (s : N.Sym) × N.Idx s) : SymMsg N D → Prop
  | .name s (.inr y) => (⟨s, y⟩ : (s : N.Sym) × N.Idx s) = ξ
  | .pair x y => HasSym ξ x ∨ HasSym ξ y
  | _ => False

theorem not_hasSym_of_clean {ξ : (s : N.Sym) × N.Idx s} {m : SymMsg N D}
    (h : clean m = true) : ¬ HasSym ξ m := by
  induction m with
  | name s v => cases v <;> simp_all [clean, HasSym]
  | pair x y ihx ihy =>
    simp only [clean, Bool.and_eq_true] at h
    simp only [HasSym, not_or]
    exact ⟨ihx h.1, ihy h.2⟩
  | _ => simp [HasSym]

theorem hasSym_fst {ξ : (s : N.Sym) × N.Idx s} {m : SymMsg N D} (h : HasSym ξ m.fst) :
    HasSym ξ m := by
  cases m with
  | pair x y => exact Or.inl h
  | name s v => cases v <;> simp [Msg.fst, HasSym] at h
  | _ => simp [Msg.fst, HasSym] at h

theorem hasSym_snd {ξ : (s : N.Sym) × N.Idx s} {m : SymMsg N D} (h : HasSym ξ m.snd) :
    HasSym ξ m := by
  cases m with
  | pair x y => exact Or.inr h
  | name s v => cases v <;> simp [Msg.snd, HasSym] at h
  | _ => simp [Msg.snd, HasSym] at h

end SymMsg

namespace STm

variable {N : NameSig} {F : FunSig N} {V : Type}

/-- **The symbolic names of a symbolic value** come from the secret names of the term or from
the values of its variables. -/
theorem hasSym_eval (secS : N.Sym → Bool) (ν₀ : NameVal N) (inp : SqMsg F)
    (ρ' : V → SymMsg N F.D) (ξ : (s : N.Sym) × N.Idx s) (t : STm N F V)
    (h : SymMsg.HasSym ξ ((t.mapSig (SqSigMap.symb F)).eval (NameVal.symb secS ν₀)
      (SymMsg.lift inp) ρ')) :
    (t.occurs ξ.1 ξ.2 = true ∧ secS ξ.1 = true) ∨ ∃ x, SymMsg.HasSym ξ (ρ' x) := by
  induction t with
  | name s y =>
    simp only [mapSig, eval, SqSigMap.symb_sym, SqSigMap.symb_idx, NameVal.symb] at h
    split_ifs at h with hs
    · simp only [SymMsg.HasSym] at h
      subst h
      exact Or.inl ⟨by simp [occurs], hs⟩
    · simp [SymMsg.HasSym] at h
  | cst c => simp [mapSig, eval, SymMsg.HasSym] at h
  | bool b => simp [mapSig, eval, SymMsg.HasSym] at h
  | fn f t ih =>
    simp only [mapSig, eval, FunSig.symb] at h
    exact absurd h (SymMsg.not_hasSym_of_clean (SymMsg.clean_lift _))
  | hash h' t k iht ihk =>
    simp only [mapSig, eval, FunSig.symb] at h
    exact absurd h (SymMsg.not_hasSym_of_clean (SymMsg.clean_lift _))
  | pair t u iht ihu =>
    simp only [mapSig, eval, SymMsg.HasSym] at h
    rcases h with h | h
    · rcases iht h with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨by simp [occurs, h1], h2⟩
      · exact Or.inr h
    · rcases ihu h with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨by simp [occurs, h1], h2⟩
      · exact Or.inr h
  | fst t ih =>
    simp only [mapSig, eval] at h
    rcases ih (SymMsg.hasSym_fst h) with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨by simp [occurs, h1], h2⟩
    · exact Or.inr h
  | snd t ih =>
    simp only [mapSig, eval] at h
    rcases ih (SymMsg.hasSym_snd h) with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨by simp [occurs, h1], h2⟩
    · exact Or.inr h
  | ite c t e ihc iht ihe =>
    simp only [mapSig, eval] at h
    split at h
    · rcases iht h with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨by simp [occurs, h1], h2⟩
      · exact Or.inr h
    · rcases ihe h with ⟨h1, h2⟩ | h
      · exact Or.inl ⟨by simp [occurs, h1], h2⟩
      · exact Or.inr h
  | eq t u iht ihu => simp [mapSig, eval, SymMsg.HasSym] at h
  | input =>
    simp only [mapSig, eval] at h
    exact absurd h (SymMsg.not_hasSym_of_clean (SymMsg.clean_lift _))
  | var x => exact Or.inr ⟨x, h⟩

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

local notation "σS" => SqSigMap.symb F

variable (P : SqProtoS N F A C) (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)

/-- The secret answers of an entry: the answer names of the secret sites of its instance. -/
def secIdsOf (x : Entry (A.withRO q) (SqMsg F)) : List ((s : N.Sym) × N.Idx s) :=
  (List.finRange d.nsite).filterMap fun j =>
    if sec (ActSig.instAct (ActSig.roInst x.act x.ix)) j then
      some ⟨d.ans (ActSig.instAct (ActSig.roInst x.act x.ix)) j, d.ix j (ActSig.roInst x.act x.ix)⟩
    else none

/-- The secret answers of the entries of a history. -/
def secIds (h : SqHist F (A.withRO q)) : List ((s : N.Sym) × N.Idx s) :=
  h.flatMap (secIdsOf d sec)

/-- An entry with symbolic messages. -/
def liftEntry {A' : ActSig} (x : Entry A' (SqMsg F)) : Entry A' (SqMsg F.symb) :=
  ⟨x.act, x.ix, SymMsg.lift x.inp, x.exec, SymMsg.lift x.out⟩

/-- **The symbolic store** after a history: the store of `P.withRO d` read over the symbolic
names at the symbolic valuation, the secret answers kept as symbolic names. -/
noncomputable def symStoreOf (ν : NameVal N) (h : SqHist F (A.withRO q)) :
    SqStore F.symb C.withTbl :=
  ((P.withRO d).mapSig σS).storeOf (NameVal.symb (secSym d sec) ν) (h.map liftEntry)

/-- The symbolic table of the instance of an entry after a history: the value of its table
update at the symbolic store, whether or not it executes. -/
noncomputable def symTblAt (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) : SymMsg N F.D :=
  match ((P.withRO d).mapSig σS).upd x.act x.ix C.roTbl with
  | some u => u.eval (NameVal.symb (secSym d sec) ν) (SymMsg.lift x.inp)
      (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν) (P.symStoreOf d sec ν pre))
  | none => ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
      (P.symStoreOf d sec ν pre) C.roTbl

/-- **A hit at an entry.** In the symbolic table of its instance a clean key has the key
component of the value of a secret answer of the history, or two distinct secret answers of the
history have the same value. -/
def HitAt (ν : NameVal N) (pre : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F)) :
    Prop :=
  (∃ e ∈ tblEntries (F := F.symb) (P.symTblAt d sec ν pre x), SymMsg.clean e.1 = true ∧
      ∃ ξ ∈ secIds d sec (x :: pre), SymMsg.lower e.1.snd.snd = .name ξ.1 (ν ξ.1 ξ.2)) ∨
    ∃ ξ ∈ secIds d sec (x :: pre), ∃ ξ' ∈ secIds d sec (x :: pre), ξ ≠ ξ' ∧
      (Msg.name ξ.1 (ν ξ.1 ξ.2) : SqMsg F) = .name ξ'.1 (ν ξ'.1 ξ'.2)

open Classical in
/-- **The formula of secrecy.** No hit at an executed instance: the hash query inputs and the
clean key components of the protocol sites, which the symbolic table holds as the key
components of its clean keys, differ from the values of the secret answers, and the secret
answers are pairwise distinct. -/
noncomputable def secFml (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  !decide (P.HitAt d sec ν pre x)

open Classical in
/-- **The formula of no revelation.** A hash query does not read an entry of the symbolic table
whose value is a secret answer: its input is not the key of such an entry. -/
noncomputable def revealFml (ν : NameVal N) (pre : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) : Bool :=
  match x.act with
  | .inl _ => true
  | .inr _ => !decide (∃ e ∈ tblEntries (F := F.symb)
      (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
        (P.symStoreOf d sec ν pre) C.roTbl),
      e.1 = SymMsg.lift x.inp ∧ SymMsg.clean e.2 = false)

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

theorem hasSym_tblMsg {ξ : (s : N.Sym) × N.Idx s} {l : List (SymMsg N F.D × SymMsg N F.D)}
    {e : SymMsg N F.D × SymMsg N F.D} (he : e ∈ l) (h : SymMsg.HasSym ξ e.1) :
    SymMsg.HasSym ξ (tblMsg (F := F.symb) l) := by
  induction l with
  | nil => simp at he
  | cons e' l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (ih he))

/-- A secret symbol is an answer symbol. -/
theorem secSym_ans_of (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
    {s : N.Sym} (h : secSym d sec s = true) :
    ∃ b j, sec b j = true ∧ d.ans b j = s := by
  classical
  unfold secSym at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨⟨b, j⟩, h1, h2⟩ := h
  exact ⟨b, j, h1, h2⟩

/-- A secret name occurring in a term of the thread of an instance is a secret answer of it. -/
theorem mem_secIdsOf_of_occurs (hP : P.ROKeyOnly d sec kc labs Γ) (a : A.Act) (i : A.Ix a)
    (x : Entry (A.withRO q) (SqMsg F)) (hx : x.act = .inl a) (hxi : HEq x.ix i)
    (ξ : (s : N.Sym) × N.Idx s) (hs : secSym d sec ξ.1 = true)
    (hocc : (P.roThread d a i).1.1.occurs ξ.1 ξ.2 = true ∨
      (P.roThread d a i).1.2.1.occurs ξ.1 ξ.2 = true ∨
      (∃ r t, (P.roThread d a i).1.2.2 r = some t ∧ t.occurs ξ.1 ξ.2 = true) ∨
      (P.roThread d a i).2.2.occurs ξ.1 ξ.2 = true) :
    ξ ∈ secIdsOf d sec x := by
  obtain ⟨⟨b, j, hbj, hans⟩⟩ : Nonempty (∃ b j, sec b j = true ∧ d.ans b j = ξ.1) :=
    ⟨secSym_ans_of d sec hs⟩
  obtain ⟨s, y⟩ := ξ
  simp only at hans hs hocc
  subst hans
  by_contra hnot
  have hns : ∀ j', (d.siteAns (V := CRef C.withTbl) (.inl ⟨a, i⟩) j').occurs (d.ans b j) y =
      false := by
    intro j'
    by_contra hc
    have hc' := Bool.eq_true_of_not_eq_false hc
    have hro := d.roAns_of_occurs (b, j) (.inl a) i j' y hc'
    apply hnot
    cases x with
    | mk act ix inp ex out =>
      simp only at hx hxi
      subst hx
      obtain rfl := eq_of_heq hxi
      rcases b with b | u
      · simp only [ROSpot.roAns] at hro
        split_ifs at hro with hab
        subst hab
        have hy : d.ix j (.inl ⟨a, ix⟩) = y := Option.some.inj hro
        subst hy
        simp only [secIdsOf, ActSig.roInst, ActSig.instAct, List.mem_filterMap, List.mem_finRange,
          true_and]
        exact ⟨j, by simp [hbj]⟩
      · simp [ROSpot.roAns] at hro
  have h0 := occurs_roThread_eq_false P d a i (d.ans b j) y (hP.ansFree.cond a i b j y)
    (hP.ansFree.out a i b j y) (fun r u hu => hP.ansFree.upd a i r u b j y hu) hns
  rcases hocc with h | h | ⟨r, t, hr, h⟩ | h
  · rw [h0.1] at h; exact absurd h Bool.false_ne_true
  · rw [h0.2.1] at h; exact absurd h Bool.false_ne_true
  · rw [h0.2.2.1 r t hr] at h; exact absurd h Bool.false_ne_true
  · rw [h0.2.2.2] at h; exact absurd h Bool.false_ne_true

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable (P : SqProtoS N F A C) (d : ROSpot N F A q) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool)
  (labs : F.Hs → List LabShape) (Γ : CRef C → SecTy)

local notation "σS" => SqSigMap.symb F

/-- **The invariant of the symbolic store** after a history `h`: the table is a table of the
invariant with at most `nsite + 1` entries per entry of `h`, the cells of `P` have their types,
and every symbolic name in the store is a secret answer of `h`. -/
structure SymInv (ν : NameVal N) (h : SqHist F (A.withRO q)) (ws : SqStore F.symb C.withTbl) :
    Prop where
  /-- The table. -/
  tbl : ∃ l, ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν) ws C.roTbl =
      tblMsg (F := F.symb) l ∧ SymTblInv d labs ν l ∧ l.length ≤ (d.nsite + 1) * h.length
  /-- The cells of `P`. -/
  cells : ∀ r, (Γ r).sem (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν) ws
      (CellSig.embRef r))
  /-- The symbolic names. -/
  syms : ∀ r ξ, SymMsg.HasSym ξ (((P.withRO d).mapSig σS).cellVal
      (NameVal.symb (secSym d sec) ν) ws r) → ξ ∈ secIds d sec h

variable {P d sec kc labs Γ}

theorem cellVal_updStore {N' : NameSig} {F' : FunSig N'} {A' : ActSig} {C' : CellSig}
    (Q : SqProtoS N' F' A' C') (ν : NameVal N') (w : SqStore F' C') (a : A'.Act) (i : A'.Ix a)
    (inp : SqMsg F') (r : CRef C') :
    Q.cellVal ν (Q.updStore ν w a i inp) r =
      match Q.upd a i r with
      | some t => t.eval ν inp (Q.cellVal ν w)
      | none => Q.cellVal ν w r := by
  unfold cellVal updStore
  cases Q.upd a i r <;> rfl

theorem storeOf_cons_liftEntry {A' : ActSig} {C' : CellSig}
    (Q : SqProtoS N.symb F.symb A' C') (ν : NameVal N.symb) (x : Entry A' (SqMsg F))
    (h : List (Entry A' (SqMsg F.symb))) :
    Q.storeOf ν (liftEntry x :: h) =
      if x.exec then Q.updStore ν (Q.storeOf ν h) x.act x.ix (SymMsg.lift x.inp)
      else Q.storeOf ν h := rfl

/-- The symbolic value of an initial term is the lift of its value. -/
theorem cellVal_symb_init (hP : P.ROKeyOnly d sec kc labs Γ) (ν : NameVal N)
    (r : CRef C.withTbl) :
    (((P.withRO d).mapSig σS).init r).eval (NameVal.symb (secSym d sec) ν) .empty Empty.elim =
      SymMsg.lift (((P.withRO d).init r).eval ν .empty Empty.elim) := by
  have h := STm.eval_mapSig_symb_lift (secSym d sec) ν (.empty : SqMsg F) Empty.elim
    ((P.withRO d).init r) (fun s y hy => by
      rcases r with ⟨c | u, x⟩
      · have : secSym d sec s = true → False := fun hs => by
          obtain ⟨b, j, -, rfl⟩ := secSym_ans_of d sec hs
          have := hP.ansFree.init ⟨c, x⟩ b j y
          simp only [withRO] at hy
          rw [this] at hy
          exact absurd hy Bool.false_ne_true
        cases hs : secSym d sec s
        · rfl
        · exact (this hs).elim
      · simp [withRO, STm.occurs] at hy)
  have he : (fun x : Empty => SymMsg.lift ((Empty.elim : Empty → SqMsg F) x)) =
      (Empty.elim : Empty → SymMsg N F.D) := funext fun x => x.elim
  rw [he] at h
  exact h

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

theorem secIds_cons (x : Entry (A.withRO q) (SqMsg F)) (h : SqHist F (A.withRO q)) :
    secIds d sec (x :: h) = secIdsOf d sec x ++ secIds d sec h := rfl

theorem length_secIdsOf (x : Entry (A.withRO q) (SqMsg F)) :
    (secIdsOf d sec x).length ≤ d.nsite := by
  unfold secIdsOf
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- The value of an answer of a hash query is clean. -/
theorem clean_eval_siteAns_qry (hP : P.ROKeyOnly d sec kc labs Γ) (ν : NameVal N) (k : Fin q)
    (j : ℕ) {W : Type} (inp : SqMsg F.symb) (ρ' : W → SymMsg N F.D) :
    SymMsg.clean (((d.siteAns (V := W) (.inr k) j).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν) inp ρ') = true := by
  by_cases hj : j < d.nsite
  · rw [eval_siteAns_symb d sec ν (.inr k) j hj]
    simp [ActSig.instAct, hP.qry, SymMsg.clean]
  · simp [ROSpot.siteAns, hj, STm.mapSig, STm.eval, SymMsg.clean]

theorem upd_symb_inl_tbl (a : A.Act) (i : A.Ix a) :
    ((P.withRO d).mapSig σS).upd (.inl a) i C.roTbl = some ((P.roThread d a i).2.2.mapSig σS) :=
  rfl

theorem upd_symb_inl_emb (a : A.Act) (i : A.Ix a) (r : CRef C) :
    ((P.withRO d).mapSig σS).upd (.inl a) i (CellSig.embRef r) =
      ((P.roThread d a i).1.2.2 r).map (STm.mapSig σS) :=
  rfl

theorem upd_symb_inr_tbl (k : Fin q) :
    ((P.withRO d).mapSig σS).upd (.inr ()) k C.roTbl = some ((roQuery d k).mapSig σS) :=
  rfl

theorem upd_symb_inr_emb (k : Fin q) (r : CRef C) :
    ((P.withRO d).mapSig σS).upd (.inr ()) k (CellSig.embRef r) = none :=
  rfl

/-- **The symbolic store keeps its invariant** along every history. -/
theorem symInv_storeOf (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν : NameVal N) :
    ∀ h : SqHist F (A.withRO q), SymInv P d sec labs Γ ν h (P.symStoreOf d sec ν h) := by
  intro h
  induction h with
  | nil =>
    refine ⟨⟨[], ?_, fun e he => by simp at he, by simp⟩, fun r => ?_, fun r ξ hξ => ?_⟩
    · show (((P.withRO d).mapSig σS).init C.roTbl).eval (NameVal.symb (secSym d sec) ν) .empty
        Empty.elim = _
      rw [cellVal_symb_init hP]
      rfl
    · show (Γ r).sem ((((P.withRO d).mapSig σS).init _).eval (NameVal.symb (secSym d sec) ν)
        .empty Empty.elim)
      rw [cellVal_symb_init hP]
      exact SecTy.sem_of_clean _ (SymMsg.clean_lift _)
    · change SymMsg.HasSym ξ ((((P.withRO d).mapSig σS).init r).eval
        (NameVal.symb (secSym d sec) ν) .empty Empty.elim) at hξ
      rw [cellVal_symb_init hP] at hξ
      exact absurd hξ (SymMsg.not_hasSym_of_clean (SymMsg.clean_lift _))
  | cons x h ih =>
    obtain ⟨⟨l, hT, hinv, hlen⟩, hcells, hsyms⟩ := ih
    have hsub : ∀ ξ, ξ ∈ secIds d sec h → ξ ∈ secIds d sec (x :: h) := fun ξ hξ => by
      rw [secIds_cons]; exact List.mem_append_right _ hξ
    have hst : P.symStoreOf d sec ν (x :: h) = if x.exec then
        ((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)
        else P.symStoreOf d sec ν h := rfl
    rw [hst]
    by_cases hex : x.exec = true
    · simp only [hex, ite_true]
      rcases x with ⟨a | u, i, inp, ex, out⟩
      · obtain ⟨⟨Δ, eΔ, iΔ, nΔ⟩, -, hupd⟩ := thread_symb hP htag ν a i inp
          (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
            (P.symStoreOf d sec ν h)) hcells l hT hinv
        refine ⟨⟨Δ ++ l, ?_, iΔ, ?_⟩, fun r => ?_, fun r ξ hξ => ?_⟩
        · rw [cellVal_updStore]; erw [upd_symb_inl_tbl]
          exact eΔ
        · simp only [List.length_append, List.length_cons]
          nlinarith
        · rw [cellVal_updStore]; erw [upd_symb_inl_emb]
          cases hu : (P.roThread d a i).1.2.2 r with
          | none =>
            simp only [Option.map_none]
            exact hcells r
          | some t =>
            simp only [Option.map_some]
            exact hupd r t hu
        · rw [cellVal_updStore] at hξ
          have hmem :
              ((P.roThread d a i).1.1.occurs ξ.1 ξ.2 = true ∨
                (P.roThread d a i).1.2.1.occurs ξ.1 ξ.2 = true ∨
                (∃ r t', (P.roThread d a i).1.2.2 r = some t' ∧ t'.occurs ξ.1 ξ.2 = true) ∨
                (P.roThread d a i).2.2.occurs ξ.1 ξ.2 = true) →
              secSym d sec ξ.1 = true → ξ ∈ secIds d sec (⟨.inl a, i, inp, ex, out⟩ :: h) :=
            fun hocc hs => by
              rw [secIds_cons]
              exact List.mem_append_left _
                (mem_secIdsOf_of_occurs hP a i ⟨.inl a, i, inp, ex, out⟩ rfl HEq.rfl ξ hs hocc)
          rcases r with ⟨c | w, y⟩
          · erw [upd_symb_inl_emb (r := ⟨c, y⟩)] at hξ
            cases hu : (P.roThread d a i).1.2.2 ⟨c, y⟩ with
            | none =>
              simp only [hu, Option.map_none] at hξ
              exact hsub ξ (hsyms _ ξ hξ)
            | some t =>
              simp only [hu, Option.map_some] at hξ
              rcases STm.hasSym_eval (secSym d sec) ν inp _ ξ t hξ with ⟨ho, hs⟩ | ⟨r', hr'⟩
              · exact hmem (Or.inr (Or.inr (Or.inl ⟨_, t, hu, ho⟩))) hs
              · exact hsub ξ (hsyms r' ξ hr')
          · cases w
            cases y
            erw [upd_symb_inl_tbl] at hξ
            simp only at hξ
            rcases STm.hasSym_eval (secSym d sec) ν inp _ ξ _ hξ with ⟨ho, hs⟩ | ⟨r', hr'⟩
            · exact hmem (Or.inr (Or.inr (Or.inr ho))) hs
            · exact hsub ξ (hsyms r' ξ hr')
      · cases u
        have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
            (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp)
            (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
              (P.symStoreOf d sec ν h)) = tblMsg (F := F.symb) l := hT
        have hup := STm.eval_tblUpsert_take (F := F.symb) _ (SymMsg.lift inp) _ d.cap
          ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS)
          ((STm.input : STm N F (CRef C.withTbl)).mapSig σS)
          ((d.siteAns (V := CRef C.withTbl) (.inr i) 0).mapSig σS) l hT'
        have hcl := clean_eval_siteAns_qry hP ν i 0 (W := CRef C.withTbl) (SymMsg.lift inp)
          (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
            (P.symStoreOf d sec ν h))
        refine ⟨?_, fun r => ?_, fun r ξ hξ => ?_⟩
        · rw [cellVal_updStore]; erw [upd_symb_inr_tbl]
          simp only [roQuery, STm.mapSig_tblUpsert]
          erw [hup]
          split_ifs
          · exact ⟨l, rfl, hinv, by simp only [List.length_cons]; nlinarith⟩
          · refine ⟨_ :: l, rfl, fun e he => ?_, by simp only [List.length_cons]; nlinarith⟩
            rcases List.mem_cons.mp he with rfl | he
            · exact ⟨Or.inl (SymMsg.clean_lift _), Or.inl hcl⟩
            · exact hinv e he
        · rw [cellVal_updStore]; erw [upd_symb_inr_emb]
          exact hcells r
        · rw [cellVal_updStore] at hξ
          rcases r with ⟨c | w, y⟩
          · erw [upd_symb_inr_emb (r := ⟨c, y⟩)] at hξ
            exact hsub ξ (hsyms _ ξ hξ)
          · cases w
            cases y
            erw [upd_symb_inr_tbl] at hξ
            simp only at hξ
            rcases STm.hasSym_eval (secSym d sec) ν inp _ ξ _ hξ with ⟨ho, hs⟩ | ⟨r', hr'⟩
            · exfalso
              obtain ⟨b, j, hbj, hans⟩ := secSym_ans_of d sec hs
              have h1 := STm.occurs_tblUpsert_eq_false ξ.1 ξ.2 d.cap
                (.var C.roTbl : STm N F (CRef C.withTbl)) .input
                (d.siteAns (.inr i) 0) rfl rfl (by
                  unfold ROSpot.siteAns
                  split
                  · simp only [STm.occurs, decide_eq_false_iff_not]
                    intro he
                    have := (Sigma.mk.inj he).1
                    rw [← hans] at this
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (d.ans_inj this)
                    simp [hP.qry] at hbj
                  · rfl)
              simp only [roQuery] at ho
              rw [h1] at ho
              exact absurd ho Bool.false_ne_true
            · exact hsub ξ (hsyms r' ξ hr')
    · simp only [hex, Bool.false_eq_true, ite_false]
      refine ⟨⟨l, hT, hinv, ?_⟩, hcells, fun r ξ hξ => hsub ξ (hsyms r ξ hξ)⟩
      simp only [List.length_cons]
      nlinarith

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

theorem eq_pair_of_real {ν : NameVal N} {m : SymMsg N F.D} (hm : SymMsg.clean m = true)
    {X Y Z : SqMsg F} (h : SymMsg.real ν m = .pair X (.pair Y Z)) :
    ∃ a b c, m = .pair a (.pair b c) ∧ SymMsg.lower c = Z ∧ SymMsg.clean c = true := by
  rcases m with ⟨s, v⟩ | c | b | ⟨a, m'⟩ | _
  · rcases v with v | v <;> simp [SymMsg.real] at h
  · simp [SymMsg.real] at h
  · simp [SymMsg.real] at h
  · simp only [SymMsg.real, Msg.pair.injEq] at h
    obtain ⟨-, h2⟩ := h
    rcases m' with ⟨s, v⟩ | c | b | ⟨b', c'⟩ | _
    · rcases v with v | v <;> simp [SymMsg.real] at h2
    · simp [SymMsg.real] at h2
    · simp [SymMsg.real] at h2
    · simp only [SymMsg.real, Msg.pair.injEq] at h2
      simp only [SymMsg.clean, Bool.and_eq_true] at hm
      exact ⟨a, b', c', rfl, by rw [← SymMsg.real_of_clean ν hm.2.2]; exact h2.2, hm.2.2⟩
    · simp [SymMsg.real] at h2
  · simp [SymMsg.real] at h

/-- **No hit makes the keys faithful.** If the keys of a symbolic table of the invariant carry
only secret answers of `S`, and no clean key has the key component of the value of an answer of
`S` and no two answers of `S` have the same value, then keys standing for the same message are
equal. -/
theorem keys_faithful (ν : NameVal N) (l : List (SymMsg N F.D × SymMsg N F.D))
    (hinv : SymTblInv d labs ν l) (S : List ((s : N.Sym) × N.Idx s))
    (hS : ∀ e ∈ l, ∀ ξ, SymMsg.HasSym ξ e.1 → ξ ∈ S)
    (hg : ∀ e ∈ l, SymMsg.clean e.1 = true → ∀ ξ ∈ S,
      SymMsg.lower e.1.snd.snd ≠ .name ξ.1 (ν ξ.1 ξ.2))
    (hc : ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' →
      (Msg.name ξ.1 (ν ξ.1 ξ.2) : SqMsg F) ≠ .name ξ'.1 (ν ξ'.1 ξ'.2)) :
    ∀ K₁ ∈ {K | ∃ e ∈ l, e.1 = K}, ∀ K₂ ∈ {K | ∃ e ∈ l, e.1 = K},
      SymMsg.real ν K₁ = SymMsg.real ν K₂ → K₁ = K₂ := by
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hr
  have hside : ∀ (e e' : SymMsg N F.D × SymMsg N F.D), e ∈ l → e' ∈ l →
      SymMsg.clean e.1 = true → ∀ tg lab s y, e'.1 = .pair tg (.pair lab (.name s (.inr y))) →
      SymMsg.real ν e.1 = SymMsg.real ν e'.1 → False := by
    intro e e' he he' hce tg lab s y hk hre
    rw [hk] at hre
    simp only [SymMsg.real] at hre
    obtain ⟨a, b, c, hab, hlc, -⟩ := eq_pair_of_real hce hre
    have hξ : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ∈ S :=
      hS e' he' ⟨s, y⟩ (by rw [hk]; exact Or.inr (Or.inr rfl))
    exact hg e he hce ⟨s, y⟩ hξ (by rw [hab]; exact hlc)
  rcases (hinv e₁ he₁).1 with h1 | ⟨tg, lab, s, y, hk1, hct, hcl⟩ <;>
    rcases (hinv e₂ he₂).1 with h2 | ⟨tg', lab', s', y', hk2, hct', hcl'⟩
  · exact SymMsg.real_inj_of_clean ν h1 h2 hr
  · exact (hside e₁ e₂ he₁ he₂ h1 tg' lab' s' y' hk2 hr).elim
  · exact (hside e₂ e₁ he₂ he₁ h2 tg lab s y hk1 hr.symm).elim
  · rw [hk1, hk2] at hr ⊢
    simp only [SymMsg.real, Msg.pair.injEq] at hr
    obtain ⟨htg, hlab, hname⟩ := hr
    rw [SymMsg.real_of_clean ν hct, SymMsg.real_of_clean ν hct'] at htg
    rw [SymMsg.real_of_clean ν hcl, SymMsg.real_of_clean ν hcl'] at hlab
    have htg' : tg = tg' := by
      rw [← SymMsg.lift_lower_of_clean hct, ← SymMsg.lift_lower_of_clean hct', htg]
    have hlab' : lab = lab' := by
      rw [← SymMsg.lift_lower_of_clean hcl, ← SymMsg.lift_lower_of_clean hcl', hlab]
    subst htg' hlab'
    by_cases hξ : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) = ⟨s', y'⟩
    · obtain ⟨rfl, hy⟩ := Sigma.mk.inj hξ
      obtain rfl := eq_of_heq hy
      rfl
    · exfalso
      exact hc ⟨s, y⟩ (hS e₁ he₁ _ (by rw [hk1]; exact Or.inr (Or.inr rfl))) ⟨s', y'⟩
        (hS e₂ he₂ _ (by rw [hk2]; exact Or.inr (Or.inr rfl))) hξ hname

/-- The value of a cell stands for the value of the symbolic cell. -/
theorem cellVal_real (hP : P.ROKeyOnly d sec kc labs Γ) (ν : NameVal N)
    (w : SqStore F C.withTbl) (ws : SqStore F.symb C.withTbl)
    (hw : ∀ r, w r = (ws r).map (SymMsg.real ν)) (r : CRef C.withTbl) :
    (P.withRO d).cellVal ν w r =
      SymMsg.real ν (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν) ws r) := by
  unfold cellVal
  rw [hw r]
  cases ws r with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    rw [cellVal_symb_init hP ν r, SymMsg.real_lift]
  | some m => rfl

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

theorem upd_withRO_inl_tbl (a : A.Act) (i : A.Ix a) :
    (P.withRO d).upd (.inl a) i C.roTbl = some (P.roThread d a i).2.2 := rfl

theorem upd_withRO_inl_emb (a : A.Act) (i : A.Ix a) (r : CRef C) :
    (P.withRO d).upd (.inl a) i (CellSig.embRef r) = (P.roThread d a i).1.2.2 r := rfl

theorem upd_withRO_inr_tbl (k : Fin q) :
    (P.withRO d).upd (.inr ()) k C.roTbl = some (roQuery d k) := rfl

theorem upd_withRO_inr_emb (k : Fin q) (r : CRef C) :
    (P.withRO d).upd (.inr ()) k (CellSig.embRef r) = none := rfl

theorem not_hitAt_iff (ν : NameVal N) (h : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) :
    ¬ P.HitAt d sec ν h x ↔
      (∀ e ∈ tblEntries (F := F.symb) (P.symTblAt d sec ν h x), SymMsg.clean e.1 = true →
        ∀ ξ ∈ secIds d sec (x :: h), SymMsg.lower e.1.snd.snd ≠ .name ξ.1 (ν ξ.1 ξ.2)) ∧
      (∀ ξ ∈ secIds d sec (x :: h), ∀ ξ' ∈ secIds d sec (x :: h), ξ ≠ ξ' →
        (Msg.name ξ.1 (ν ξ.1 ξ.2) : SqMsg F) ≠ .name ξ'.1 (ν ξ'.1 ξ'.2)) := by
  unfold HitAt
  constructor
  · intro h'
    refine ⟨fun e he hc ξ hξ heq => h' (Or.inl ⟨e, he, hc, ξ, hξ, heq⟩),
      fun ξ hξ ξ' hξ' hne heq => h' (Or.inr ⟨ξ, hξ, ξ', hξ', hne, heq⟩)⟩
  · rintro ⟨h1, h2⟩ (⟨e, he, hc, ξ, hξ, heq⟩ | ⟨ξ, hξ, ξ', hξ', hne, heq⟩)
    · exact h1 e he hc ξ hξ heq
    · exact h2 ξ hξ ξ' hξ' hne heq

/-- **A step of the protocol at the random oracle, read symbolically.** At a history without a
hit at the entry `x`, from a store standing for the symbolic store of the history, the
condition, the output and the updates of the instance of `x` are what their symbolic values stand
for; the symbolic output is clean unless the entry is a hash query that reveals a secret. -/
theorem step_sim (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν : NameVal N)
    (h : SqHist F (A.withRO q)) (w : SqStore F C.withTbl)
    (hw : ∀ r, w r = (P.symStoreOf d sec ν h r).map (SymMsg.real ν))
    (x : Entry (A.withRO q) (SqMsg F)) (hx : ¬ P.HitAt d sec ν h x) :
    (P.withRO d).condVal ν w x.act x.ix x.inp =
        ((P.withRO d).mapSig σS).condVal (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp) ∧
      (P.withRO d).outVal ν w x.act x.ix x.inp =
        SymMsg.real ν (((P.withRO d).mapSig σS).outVal (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)) ∧
      (∀ r, (P.withRO d).updStore ν w x.act x.ix x.inp r =
        (((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp) r).map (SymMsg.real ν)) ∧
      (P.revealFml d sec ν h x = true →
        SymMsg.clean (((P.withRO d).mapSig σS).outVal (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)) = true) := by
  obtain ⟨⟨l, hT, hinv, -⟩, hcells, hsyms⟩ := symInv_storeOf hP htag ν h
  set ρ' := ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
    (P.symStoreOf d sec ν h) with hρ'
  have hρ : (P.withRO d).cellVal ν w = fun r => SymMsg.real ν (ρ' r) :=
    funext fun r => cellVal_real hP ν w _ hw r
  rw [not_hitAt_iff] at hx
  obtain ⟨hg, hc⟩ := hx
  rcases x with ⟨a | u, i, inp, ex, out⟩
  · obtain ⟨⟨Δ, eΔ, iΔ, -⟩, hclean, -⟩ := thread_symb hP htag ν a i inp ρ' hcells l hT hinv
    have hVT : P.symTblAt d sec ν h ⟨.inl a, i, inp, ex, out⟩ = tblMsg (F := F.symb) (Δ ++ l) := by
      unfold symTblAt
      erw [upd_symb_inl_tbl]
      exact eΔ
    rw [hVT, tblEntries_tblMsg] at hg
    have hS : ∀ e ∈ Δ ++ l, ∀ ξ, SymMsg.HasSym ξ e.1 →
        ξ ∈ secIds d sec (⟨.inl a, i, inp, ex, out⟩ :: h) := by
      intro e he ξ hξ
      have hξ' := hasSym_tblMsg he hξ
      rw [← eΔ] at hξ'
      rcases STm.hasSym_eval (secSym d sec) ν inp ρ' ξ _ hξ' with ⟨ho, hs⟩ | ⟨r', hr'⟩
      · rw [secIds_cons]
        exact List.mem_append_left _
          (mem_secIdsOf_of_occurs hP a i _ rfl HEq.rfl ξ hs (Or.inr (Or.inr (Or.inr ho))))
      · rw [secIds_cons]; exact List.mem_append_right _ (hsyms r' ξ hr')
    have hKF := keys_faithful ν (Δ ++ l) iΔ _ hS hg hc
    have hK : KeysIn {K | ∃ e ∈ Δ ++ l, e.1 = K} ((((P.roThread d a i).2.2).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ') := by
      rw [eΔ]
      intro e he
      rw [tblEntries_tblMsg] at he
      exact ⟨e, he, rfl⟩
    obtain ⟨c1, c2, c3, c4⟩ := thread_real hP htag ν ν (fun _ _ _ => rfl) a i inp ρ' hcells l hT
      hinv _ hKF hK
    refine ⟨?_, ?_, fun r => ?_, fun _ => hclean⟩
    · show ((P.roThread d a i).1.1.eval ν inp ((P.withRO d).cellVal ν w)).isTrue =
        ((((P.roThread d a i).1.1).mapSig σS).eval (NameVal.symb (secSym d sec) ν)
          (SymMsg.lift inp) ρ').isTrue
      rw [hρ, c1, SymMsg.isTrue_real]
    · show (P.roThread d a i).1.2.1.eval ν inp ((P.withRO d).cellVal ν w) = _
      rw [hρ, c2]
      rfl
    · rcases r with ⟨c | v, y⟩
      · have h3 := c3 ⟨c, y⟩
        unfold updStore
        erw [upd_withRO_inl_emb a i ⟨c, y⟩, upd_symb_inl_emb a i ⟨c, y⟩]
        rw [hρ]
        cases ht : (P.roThread d a i).1.2.2 ⟨c, y⟩ with
        | none => simpa using hw ⟨.inl c, y⟩
        | some t =>
          rw [ht] at h3
          simpa using h3
      · cases v
        cases y
        unfold updStore
        erw [upd_withRO_inl_tbl a i, upd_symb_inl_tbl a i]
        rw [hρ]
        simp only [Option.map_some]
        rw [c4]
  · cases u
    classical
    have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ' = tblMsg (F := F.symb) l := hT
    have hTr : (STm.var C.roTbl : STm N F (CRef C.withTbl)).eval ν inp
        (fun r => SymMsg.real ν (ρ' r)) = SymMsg.real ν (tblMsg (F := F.symb) l) := by
      simp only [STm.eval, hT]
    have hv₀ := clean_eval_siteAns_qry hP ν i 0 (W := CRef C.withTbl) (SymMsg.lift inp) ρ'
    have hup' := STm.eval_tblUpsert_take (F := F.symb) (NameVal.symb (secSym d sec) ν)
      (SymMsg.lift inp) ρ' d.cap ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS)
      ((STm.input : STm N F (CRef C.withTbl)).mapSig σS)
      ((d.siteAns (V := CRef C.withTbl) (.inr i) 0).mapSig σS) l hT'
    have hinp : ((STm.input : STm N F (CRef C.withTbl)).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ' = SymMsg.lift inp := rfl
    rw [hinp] at hup'
    set v₀ := ((d.siteAns (V := CRef C.withTbl) (.inr i) 0).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ' with hv₀'
    set lnew : List (SymMsg N F.D × SymMsg N F.D) :=
      if ∃ e ∈ l.take d.cap, e.1 = SymMsg.lift inp then l else (SymMsg.lift inp, v₀) :: l
      with hlnew
    have hup : (((roQuery (C := C) d i)).mapSig σS).eval (NameVal.symb (secSym d sec) ν)
        (SymMsg.lift inp) ρ' = tblMsg (F := F.symb) lnew := by
      simp only [roQuery, STm.mapSig_tblUpsert]
      rw [hup', hlnew]
      split_ifs <;> rfl
    have hsub : ∀ e ∈ lnew, e ∈ l ∨ e = (SymMsg.lift inp, v₀) := by
      intro e he
      rw [hlnew] at he
      split_ifs at he
      · exact Or.inl he
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr rfl
        · exact Or.inl he
    have hVT : P.symTblAt d sec ν h ⟨.inr (), i, inp, ex, out⟩ = tblMsg (F := F.symb) lnew := by
      unfold symTblAt
      erw [upd_symb_inr_tbl]
      exact hup
    rw [hVT, tblEntries_tblMsg] at hg
    have hinvn : SymTblInv d labs ν lnew := fun e he => by
      rcases hsub e he with he | rfl
      · exact hinv e he
      · exact ⟨Or.inl (SymMsg.clean_lift _), Or.inl hv₀⟩
    have hS : ∀ e ∈ lnew, ∀ ξ, SymMsg.HasSym ξ e.1 →
        ξ ∈ secIds d sec (⟨.inr (), i, inp, ex, out⟩ :: h) := by
      intro e he ξ hξ
      rcases hsub e he with he | rfl
      · have := hsyms C.roTbl ξ (by rw [hT]; exact hasSym_tblMsg he hξ)
        rw [secIds_cons]; exact List.mem_append_right _ this
      · exact absurd hξ (SymMsg.not_hasSym_of_clean (SymMsg.clean_lift _))
    have hKF := keys_faithful ν lnew hinvn _ hS hg hc
    have hin : KeysIn {K | ∃ e ∈ lnew, e.1 = K} ((((roQuery (C := C) d i)).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ') := by
      rw [hup]
      intro e he
      rw [tblEntries_tblMsg] at he
      exact ⟨e, he, rfl⟩
    obtain ⟨u1, u2⟩ := lookup_real d.cap ν (NameVal.symb (secSym d sec) ν) inp (SymMsg.lift inp)
      (fun r => SymMsg.real ν (ρ' r)) ρ' (.var C.roTbl) .input (d.siteAns (.inr i) 0) l
      (SymMsg.lift inp) v₀ _ hKF hT' rfl rfl hTr (SymMsg.real_lift ν inp).symm
      (eval_siteAns_real d sec ν ν (fun _ _ _ => rfl) _ _ _ _ _ _) hin
    refine ⟨rfl, ?_, fun r => ?_, fun hrev => ?_⟩
    · show (STm.tblVal (d.cap + 1) (roQuery d i) .input).eval ν inp
        ((P.withRO d).cellVal ν w) = _
      rw [hρ]
      erw [u2]
      rfl
    · rcases r with ⟨c | v, y⟩
      · unfold updStore
        erw [upd_withRO_inr_emb i ⟨c, y⟩, upd_symb_inr_emb i ⟨c, y⟩]
        exact hw ⟨.inl c, y⟩
      · cases v
        cases y
        unfold updStore
        erw [upd_withRO_inr_tbl i, upd_symb_inr_tbl i]
        rw [hρ]
        simp only [Option.map_some]
        erw [u1]
        rfl
    · simp only [revealFml, Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and] at hrev
      have hrev' : ∀ e ∈ l, e.1 = SymMsg.lift inp → SymMsg.clean e.2 = true := by
        intro e he he1
        have := hrev e (by rw [← hρ', hT, tblEntries_tblMsg]; exact he) he1
        simpa using this
      show SymMsg.clean (((STm.tblVal (d.cap + 1) (roQuery d i) .input).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ') = true
      rw [STm.mapSig_tblVal, STm.eval_tblVal_take (F := F.symb) _ _ _ _ (d.cap + 1) _ lnew
        hup]
      cases hf : (lnew.take (d.cap + 1)).find?
          (fun e => decide (e.1 = (STm.mapSig σS STm.input).eval (NameVal.symb (secSym d sec) ν)
            (SymMsg.lift inp) ρ')) with
      | none => rfl
      | some e =>
        simp only [Option.map_some, Option.getD_some]
        have he := List.mem_of_mem_take (List.mem_of_find?_eq_some hf)
        have he1 : e.1 = SymMsg.lift inp := by
          have := List.find?_some hf
          simp only [decide_eq_true_eq] at this
          exact this
        rcases hsub e he with he | rfl
        · exact hrev' e he he1
        · exact hv₀

end SqProtoS

/-! ## Probability lemmas -/

section Prob

variable {N : NameSig}

/-- The valuation with the names of the symbols `P` read in `ν₁` and the others in `ν₀`. -/
def NameVal.ovS (P : N.Sym → Bool) (ν₀ ν₁ : NameVal N) : NameVal N :=
  fun s y => if P s then ν₁ s y else ν₀ s y

/-- Drawing a valuation is drawing two valuations and reading the names of the symbols `P` in the
second. -/
theorem sample_bind_ovS (P : N.Sym → Bool) {β : Type} (k : NameVal N → SPComp β) :
    SPComp.bind (SPComp.sample (NameVal N)) k =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν₀ =>
        SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ => k (NameVal.ovS P ν₀ ν₁) := by
  have h1 : ∀ K : NameVal N × NameVal N → SPComp β,
      SPComp.bind (SPComp.sample (NameVal N × NameVal N)) K =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          SPComp.bind (SPComp.sample (NameVal N)) fun w => K (ν, w) := by
    intro K
    rw [SPComp.sample_prod_eq]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  let e : NameVal N × NameVal N ≃ NameVal N × NameVal N :=
    { toFun := fun p => (NameVal.ovS P p.1 p.2, NameVal.ovS P p.2 p.1)
      invFun := fun p => (NameVal.ovS P p.1 p.2, NameVal.ovS P p.2 p.1)
      left_inv := by
        rintro ⟨a, b⟩
        ext s y <;> by_cases hs : P s <;> simp [NameVal.ovS, hs]
      right_inv := by
        rintro ⟨a, b⟩
        ext s y <;> by_cases hs : P s <;> simp [NameVal.ovS, hs] }
  have h2 := SPComp.sample_bind_equiv e fun p => k p.1
  rw [h1, h1] at h2
  simp only [e, Equiv.coe_fn_mk] at h2
  rw [h2]
  congr 1
  funext ν
  rw [← sampleFrom_uniform, dead_sampleFrom]
  rw [← ofPMF_uniformFintype]
  exact mass_ofPMF _

/-- A union bound for two events of a uniform value. -/
theorem prTrue_sample_or_le {V : Type} [Fintype V] [Nonempty V] (B₁ B₂ : V → Bool) (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (B₁ w || B₂ w)) h₀ ≤
      prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (B₁ w)) h₀ +
        prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (B₂ w)) h₀ := by
  simp only [prTrue_bind_sample, prTrue_pure, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_right ?_ _
  cases B₁ w <;> cases B₂ w <;> simp

/-- A union bound over a list of events of a uniform value. -/
theorem prTrue_sample_any_sum_le {V ι : Type} [Fintype V] [Nonempty V] (E : ι → V → Bool)
    (h₀ : Heap) (L : List ι) (ε : ℝ≥0∞)
    (hE : ∀ p ∈ L, prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (E p w)) h₀ ≤ ε) :
    prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (L.any fun p => E p w)) h₀ ≤
      L.length * ε := by
  induction L with
  | nil =>
    simp only [List.any_nil, List.length_nil, Nat.cast_zero, zero_mul]
    exact prTrue_bind_le_const _ _ _ _ fun _ _ => by simp [prTrue_pure]
  | cons p L ih =>
    simp only [List.any_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (prTrue_sample_or_le _ _ h₀).trans ?_
    rw [add_comm]
    exact add_le_add (ih fun p' hp' => hE p' (List.mem_cons_of_mem _ hp'))
      (hE p List.mem_cons_self)

/-- Splitting a uniform value along an event. -/
theorem prTrue_sample_split {V : Type} [Fintype V] [Nonempty V] (B : V → Bool)
    (G : V → SPComp Bool) (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample V) G) h₀ ≤
      prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (B w)) h₀ +
        prTrue (SPComp.bind (SPComp.sample V) fun w => if B w then SPComp.pure false else G w)
          h₀ := by
  simp only [prTrue_bind_sample, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_right ?_ _
  cases B w
  · simp [prTrue_pure]
  · simp only [prTrue_pure, ite_true]
    exact le_add_right (prTrue_le_one _ _)

variable {D : Type}

open Classical in
/-- A name of a uniform valuation is a given message with probability at most one over the
values of its symbol. -/
theorem prTrue_name_eq_le (s : N.Sym) (y : N.Idx s) (g : Msg N D) (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
      SPComp.pure (decide (g = .name s (ν s y)))) h₀ ≤ 1 / Fintype.card (N.Val s) := by
  rw [sample_bind_set s y]
  refine prTrue_bind_le_const _ _ _ _ fun ν h' => ?_
  simp only [NameVal.set, Function.update_self]
  have := prTrue_sample_any_le (N.Val s) [fun w => decide (g = .name s w)] (by
    intro p hp w w' hw hw'
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [decide_eq_true_eq] at hw hw'
    rw [hw] at hw'
    exact eq_of_heq (Msg.name.inj hw').2) h'
  simpa using this

open Classical in
/-- Two distinct names of a uniform valuation have the same value with probability at most one
over the values of the first symbol. -/
theorem prTrue_name_coll_le (ξ ξ' : (s : N.Sym) × N.Idx s) (hne : ξ ≠ ξ') (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
      SPComp.pure (decide ((Msg.name ξ.1 (ν ξ.1 ξ.2) : Msg N D) = .name ξ'.1 (ν ξ'.1 ξ'.2))))
        h₀ ≤ 1 / Fintype.card (N.Val ξ.1) := by
  rw [sample_bind_set ξ.1 ξ.2]
  refine prTrue_bind_le_const _ _ _ _ fun ν h' => ?_
  have hset : ∀ w, ν.set ξ.1 ξ.2 w ξ'.1 ξ'.2 = ν ξ'.1 ξ'.2 := fun w => by
    obtain ⟨s', y'⟩ := ξ'
    obtain ⟨s, y⟩ := ξ
    by_cases hs : s' = s
    · subst hs
      have hy : y' ≠ y := fun h => hne (by rw [h])
      simp [NameVal.set, hy]
    · simp [NameVal.set, hs]
  have hself : ∀ w, ν.set ξ.1 ξ.2 w ξ.1 ξ.2 = w := fun w => by simp [NameVal.set]
  simp only [hset, hself]
  have := prTrue_sample_any_le (N.Val ξ.1)
    [fun w => decide ((Msg.name ξ.1 w : Msg N D) = .name ξ'.1 (ν ξ'.1 ξ'.2))] (by
    intro p hp w w' hw hw'
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [decide_eq_true_eq] at hw hw'
    rw [← hw'] at hw
    exact eq_of_heq (Msg.name.inj hw).2) h'
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by simp)))
  simp

end Prob

/-! ## Runs of the protocol at the random oracle -/

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable (P : SqProtoS N F A C) (d : ROSpot N F A q) (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool)

local notation "σS" => SqSigMap.symb F

/-- No hit at any entry of a history. -/
def RunOK (ν : NameVal N) : SqHist F (A.withRO q) → Prop
  | [] => True
  | x :: h => RunOK ν h ∧ ¬ P.HitAt d sec ν h x

/-- No revelation at any entry of a history. -/
def NoReveal (ν : NameVal N) : SqHist F (A.withRO q) → Prop
  | [] => True
  | x :: h => NoReveal ν h ∧ P.revealFml d sec ν h x = true

/-- No hit at any entry of a history whose history up to it has no revelation. -/
def RunOKG (ν : NameVal N) : SqHist F (A.withRO q) → Prop
  | [] => True
  | x :: h => RunOKG ν h ∧ (P.NoReveal d sec ν (x :: h) → ¬ P.HitAt d sec ν h x)

variable {P d sec}

theorem runOK_of_runOKG {ν : NameVal N} :
    ∀ {h : SqHist F (A.withRO q)}, P.RunOKG d sec ν h → P.NoReveal d sec ν h → P.RunOK d sec ν h
  | [], _, _ => trivial
  | _ :: _, ⟨h1, h2⟩, hn => ⟨runOK_of_runOKG h1 hn.1, h2 hn⟩

theorem runOKG_of_runOK {ν : NameVal N} :
    ∀ {h : SqHist F (A.withRO q)}, P.RunOK d sec ν h → P.RunOKG d sec ν h
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => ⟨runOKG_of_runOK h1, fun _ => h2⟩

theorem runOKG_cons_of_reveal {ν : NameVal N} {h : SqHist F (A.withRO q)}
    {x : Entry (A.withRO q) (SqMsg F)} (hg : P.RunOKG d sec ν h)
    (hr : ¬ P.NoReveal d sec ν (x :: h)) : P.RunOKG d sec ν (x :: h) :=
  ⟨hg, fun hn => (hr hn).elim⟩

/-- **The run is read symbolically.** Along a history without hit and without revelation, the
store of `P.withRO d` stands for the symbolic store. -/
theorem storeOf_sim {kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool} {labs : F.Hs → List LabShape}
    {Γ : CRef C → SecTy} (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst)
    (ν : NameVal N) :
    ∀ h : SqHist F (A.withRO q), P.RunOK d sec ν h → P.NoReveal d sec ν h →
      ∀ r, (P.withRO d).storeOf ν h r = (P.symStoreOf d sec ν h r).map (SymMsg.real ν)
  | [], _, _, _ => rfl
  | x :: h, ⟨h1, h2⟩, ⟨n1, _⟩, r => by
    have ih := storeOf_sim hP htag ν h h1 n1
    have hst : P.symStoreOf d sec ν (x :: h) = if x.exec then
        ((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)
        else P.symStoreOf d sec ν h := rfl
    rw [hst]
    simp only [storeOf]
    split
    · exact (step_sim hP htag ν h _ ih x h2).2.2.1 r
    · exact ih r

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

theorem symb_ovS (ν₀ ν₁ : NameVal N) :
    NameVal.symb (secSym d sec) (NameVal.ovS (secSym d sec) ν₀ ν₁) =
      NameVal.symb (secSym d sec) ν₀ := by
  funext s y
  by_cases hs : secSym d sec s = true <;> simp [NameVal.symb, NameVal.ovS, hs]

theorem symStoreOf_ovS (ν₀ ν₁ : NameVal N) (h : SqHist F (A.withRO q)) :
    P.symStoreOf d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h = P.symStoreOf d sec ν₀ h := by
  unfold symStoreOf; rw [symb_ovS]

theorem symTblAt_ovS (ν₀ ν₁ : NameVal N) (h : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) :
    P.symTblAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h x = P.symTblAt d sec ν₀ h x := by
  unfold symTblAt; rw [symb_ovS, symStoreOf_ovS]

theorem revealFml_ovS (ν₀ ν₁ : NameVal N) (h : SqHist F (A.withRO q))
    (x : Entry (A.withRO q) (SqMsg F)) :
    P.revealFml d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h x = P.revealFml d sec ν₀ h x := by
  unfold revealFml; rw [symb_ovS, symStoreOf_ovS]

theorem noReveal_ovS (ν₀ ν₁ : NameVal N) :
    ∀ h : SqHist F (A.withRO q),
      P.NoReveal d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ↔ P.NoReveal d sec ν₀ h
  | [] => Iff.rfl
  | x :: h => by simp only [NoReveal, noReveal_ovS ν₀ ν₁ h, revealFml_ovS]

theorem secSym_of_mem_secIdsOf {x : Entry (A.withRO q) (SqMsg F)}
    {ξ : (s : N.Sym) × N.Idx s} (h : ξ ∈ secIdsOf d sec x) : secSym d sec ξ.1 = true := by
  unfold secIdsOf at h
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at h
  obtain ⟨j, hj⟩ := h
  split_ifs at hj with hs
  simp only [Option.some.injEq] at hj
  subst hj
  rw [secSym_ans]
  exact hs

theorem secSym_of_mem_secIds {h : SqHist F (A.withRO q)} {ξ : (s : N.Sym) × N.Idx s}
    (hξ : ξ ∈ secIds d sec h) : secSym d sec ξ.1 = true := by
  unfold secIds at hξ
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hξ
  exact secSym_of_mem_secIdsOf hx

theorem length_secIds (h : SqHist F (A.withRO q)) :
    (secIds d sec h).length ≤ d.nsite * h.length := by
  induction h with
  | nil => simp [secIds]
  | cons x h ih =>
    rw [secIds_cons, List.length_append, List.length_cons]
    have := length_secIdsOf (d := d) (sec := sec) x
    nlinarith

/-- **The symbolic table at an entry** extends the table of the history by at most `nsite + 1`
entries of the invariant. -/
theorem symTblAt_spec (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν : NameVal N)
    (h : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F))
    (l : List (SymMsg N F.D × SymMsg N F.D))
    (hT : ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
      (P.symStoreOf d sec ν h) C.roTbl = tblMsg (F := F.symb) l) :
    ∃ Δ, P.symTblAt d sec ν h x = tblMsg (F := F.symb) (Δ ++ l) ∧ Δ.length ≤ d.nsite + 1 := by
  classical
  obtain ⟨⟨l', hT', hinv, -⟩, hcells, -⟩ := symInv_storeOf hP htag ν h
  rw [hT] at hT'
  obtain rfl : l = l' := by
    have := congrArg tblEntries hT'
    simpa using this
  rcases x with ⟨a | u, i, inp, ex, out⟩
  · obtain ⟨⟨Δ, eΔ, -, nΔ⟩, -, -⟩ := thread_symb hP htag ν a i inp _ hcells l hT hinv
    refine ⟨Δ, ?_, by omega⟩
    unfold symTblAt
    erw [upd_symb_inl_tbl]
    exact eΔ
  · cases u
    have hT2 : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
        (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp)
        (((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h)) = tblMsg (F := F.symb) l := hT
    have hup := STm.eval_tblUpsert_take (F := F.symb) (NameVal.symb (secSym d sec) ν)
      (SymMsg.lift inp) _ d.cap ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS)
      ((STm.input : STm N F (CRef C.withTbl)).mapSig σS)
      ((d.siteAns (V := CRef C.withTbl) (.inr i) 0).mapSig σS) l hT2
    unfold symTblAt
    erw [upd_symb_inr_tbl]
    simp only [roQuery, STm.mapSig_tblUpsert]
    erw [hup]
    split_ifs
    · exact ⟨[], rfl, by simp⟩
    · exact ⟨[_], rfl, by simp⟩

/-- The table of the symbolic store after an entry lies in the symbolic table at the entry. -/
theorem tbl_sub_symTblAt (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν : NameVal N)
    (h : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F)) :
    ∀ e ∈ tblEntries (F := F.symb) (((P.withRO d).mapSig σS).cellVal
      (NameVal.symb (secSym d sec) ν) (P.symStoreOf d sec ν (x :: h)) C.roTbl),
      e ∈ tblEntries (F := F.symb) (P.symTblAt d sec ν h x) := by
  obtain ⟨⟨l, hT, -, -⟩, -, -⟩ := symInv_storeOf hP htag ν h
  obtain ⟨Δ, hΔ, -⟩ := symTblAt_spec hP htag ν h x l hT
  intro e he
  have hst : P.symStoreOf d sec ν (x :: h) = if x.exec then
      ((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
        (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)
      else P.symStoreOf d sec ν h := rfl
  rw [hst] at he
  split at he
  · rw [cellVal_updStore] at he
    unfold symTblAt
    rcases x with ⟨a | u, i, inp, ex, out⟩
    · erw [upd_symb_inl_tbl] at he ⊢
      exact he
    · cases u
      erw [upd_symb_inr_tbl] at he ⊢
      exact he
  · rw [hΔ, tblEntries_tblMsg]
    rw [hT, tblEntries_tblMsg] at he
    exact List.mem_append_right _ he

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun a' ha' => hf a' (List.mem_cons_of_mem _ ha')
    nlinarith

theorem card_of_mem_secIdsOf {x : Entry (A.withRO q) (SqMsg F)} {ξ : (s : N.Sym) × N.Idx s}
    (h : ξ ∈ secIdsOf d sec x) : ∃ b j, sec b j = true ∧ ξ.1 = d.ans b j := by
  unfold secIdsOf at h
  simp only [List.mem_filterMap, List.mem_finRange, true_and] at h
  obtain ⟨j, hj⟩ := h
  split_ifs at hj with hs
  simp only [Option.some.injEq] at hj
  subst hj
  exact ⟨_, j, hs, rfl⟩

theorem card_of_mem_secIds {h : SqHist F (A.withRO q)} {ξ : (s : N.Sym) × N.Idx s}
    (hξ : ξ ∈ secIds d sec h) : ∃ b j, sec b j = true ∧ ξ.1 = d.ans b j := by
  unfold secIds at hξ
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hξ
  exact card_of_mem_secIdsOf hx

open Classical in
/-- **A new hit at a step.** After a hit-free history without revelation, the entry `x` makes a
hit with probability at most `K · (2m + 1) / κ` over the values of the secret names, `m` the
length of the history and `K = (nsite + 1) · nsite + nsite²`. -/
theorem prTrue_newHit_le (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (κ : ℕ)
    (hκ : ∀ b j, sec b j = true → Fintype.card (N.Val (d.ans b j)) = κ) (ν₀ : NameVal N)
    (h : SqHist F (A.withRO q)) (x : Entry (A.withRO q) (SqMsg F))
    (hNR : P.NoReveal d sec ν₀ h) (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
      SPComp.pure (decide (P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
        P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h x))) h₀ ≤
      ((((d.nsite + 1) * d.nsite + d.nsite * d.nsite) * (2 * h.length + 1) : ℕ) : ℝ≥0∞) / κ := by
  obtain ⟨⟨l, hT, -, hlen⟩, -, -⟩ := symInv_storeOf hP htag ν₀ h
  obtain ⟨Δ, hΔ, nΔ⟩ := symTblAt_spec hP htag ν₀ h x l hT
  set S := secIds d sec h with hS
  set Sx := secIdsOf d sec x with hSx
  let g : SymMsg N F.D × SymMsg N F.D → SqMsg F := fun e => SymMsg.lower e.1.snd.snd
  let L₁ : List (SqMsg F × ((s : N.Sym) × N.Idx s)) :=
    Δ.flatMap (fun e => (Sx ++ S).map fun ξ => (g e, ξ)) ++
      l.flatMap (fun e => Sx.map fun ξ => (g e, ξ))
  let L₂ : List (((s : N.Sym) × N.Idx s) × ((s : N.Sym) × N.Idx s)) :=
    Sx.flatMap fun ξ => (Sx ++ S).map fun ξ' => (ξ, ξ')
  let L : List ((SqMsg F × ((s : N.Sym) × N.Idx s)) ⊕
      (((s : N.Sym) × N.Idx s) × ((s : N.Sym) × N.Idx s))) := L₁.map .inl ++ L₂.map .inr
  let E : ((SqMsg F × ((s : N.Sym) × N.Idx s)) ⊕
      (((s : N.Sym) × N.Idx s) × ((s : N.Sym) × N.Idx s))) → NameVal N → Bool
    | .inl p, ν₁ => decide (p.1 = .name p.2.1 (ν₁ p.2.1 p.2.2))
    | .inr p, ν₁ => decide (p.1 ≠ p.2 ∧
        (Msg.name p.1.1 (ν₁ p.1.1 p.1.2) : SqMsg F) = .name p.2.1 (ν₁ p.2.1 p.2.2))
  have hsecx : ∀ ξ ∈ Sx ++ S, secSym d sec ξ.1 = true := fun ξ hξ => by
    rcases List.mem_append.mp hξ with hξ | hξ
    · exact secSym_of_mem_secIdsOf hξ
    · exact secSym_of_mem_secIds hξ
  have hov : ∀ ν₁ (ξ : (s : N.Sym) × N.Idx s), secSym d sec ξ.1 = true →
      NameVal.ovS (secSym d sec) ν₀ ν₁ ξ.1 ξ.2 = ν₁ ξ.1 ξ.2 := fun ν₁ ξ hs => by
    simp [NameVal.ovS, hs]
  -- the event implies a hit among the new pairs
  have himp : ∀ ν₁, (P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
      P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h x) → L.any (fun p => E p ν₁) = true := by
    rintro ν₁ ⟨hg, hhit⟩
    set ν := NameVal.ovS (secSym d sec) ν₀ ν₁ with hνdef
    have hov' : ∀ (ξ : (s : N.Sym) × N.Idx s), secSym d sec ξ.1 = true →
        ν ξ.1 ξ.2 = ν₁ ξ.1 ξ.2 := fun ξ hs => hov ν₁ ξ hs
    have hok : P.RunOK d sec ν h :=
      runOK_of_runOKG hg ((noReveal_ovS ν₀ ν₁ h).mpr hNR)
    -- the pairs of the history do not hit
    have hold : (∀ e ∈ l, SymMsg.clean e.1 = true → ∀ ξ ∈ S,
        SymMsg.lower e.1.snd.snd ≠ .name ξ.1 (ν ξ.1 ξ.2)) ∧
        (∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' →
          (Msg.name ξ.1 (ν ξ.1 ξ.2) : SqMsg F) ≠ .name ξ'.1 (ν ξ'.1 ξ'.2)) := by
      cases h with
      | nil =>
        have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst this
        simp [hS, secIds]
      | cons y h' =>
        obtain ⟨-, hy⟩ := hok
        rw [not_hitAt_iff] at hy
        refine ⟨fun e he hc ξ hξ => hy.1 e ?_ hc ξ hξ, hy.2⟩
        have hT' := hT
        rw [← symStoreOf_ovS ν₀ ν₁, ← symb_ovS (d := d) (sec := sec) ν₀ ν₁] at hT'
        have := tbl_sub_symTblAt hP htag ν h' y e
        rw [hT', tblEntries_tblMsg] at this
        exact this he
    unfold HitAt at hhit
    rw [symTblAt_ovS, hΔ, tblEntries_tblMsg, secIds_cons] at hhit
    simp only [List.any_eq_true]
    rcases hhit with ⟨e, he, hc, ξ, hξ, heq⟩ | ⟨ξ, hξ, ξ', hξ', hne, heq⟩
    · rw [hov' ξ (hsecx ξ hξ)] at heq
      rcases List.mem_append.mp he with he | he
      · exact ⟨.inl (g e, ξ), List.mem_append_left _ (List.mem_map.mpr ⟨_,
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨ξ, hξ, rfl⟩⟩),
          rfl⟩), by simpa [E] using heq⟩
      · rcases List.mem_append.mp hξ with hξ | hξ
        · exact ⟨.inl (g e, ξ), List.mem_append_left _ (List.mem_map.mpr ⟨_,
            List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨ξ, hξ, rfl⟩⟩),
            rfl⟩), by simpa [E] using heq⟩
        · exact (hold.1 e he hc ξ hξ (by rw [hov' ξ (secSym_of_mem_secIds hξ)]; exact heq)).elim
    · rw [hov' ξ (hsecx ξ hξ), hov' ξ' (hsecx ξ' hξ')] at heq
      rcases List.mem_append.mp hξ with hξx | hξs
      · exact ⟨.inr (ξ, ξ'), List.mem_append_right _ (List.mem_map.mpr ⟨_,
          List.mem_flatMap.mpr ⟨ξ, hξx, List.mem_map.mpr ⟨ξ', hξ', rfl⟩⟩, rfl⟩),
          by simp only [E, decide_eq_true_eq]; exact ⟨hne, heq⟩⟩
      · rcases List.mem_append.mp hξ' with hξ'x | hξ's
        · exact ⟨.inr (ξ', ξ), List.mem_append_right _ (List.mem_map.mpr ⟨_,
            List.mem_flatMap.mpr ⟨ξ', hξ'x, List.mem_map.mpr ⟨ξ, hξ, rfl⟩⟩, rfl⟩),
            by simp only [E, decide_eq_true_eq]; exact ⟨Ne.symm hne, heq.symm⟩⟩
        · exact (hold.2 ξ hξs ξ' hξ's hne (by
            rw [hov' ξ (secSym_of_mem_secIds hξs), hov' ξ' (secSym_of_mem_secIds hξ's)]
            exact heq)).elim
  have hcard : ∀ ξ ∈ Sx ++ S, Fintype.card (N.Val ξ.1) = κ := fun ξ hξ => by
    have : ∃ b j, sec b j = true ∧ ξ.1 = d.ans b j := by
      rcases List.mem_append.mp hξ with hξ | hξ
      · exact card_of_mem_secIdsOf hξ
      · exact card_of_mem_secIds hξ
    obtain ⟨b, j, hbj, he⟩ := this
    rw [he]
    exact hκ b j hbj
  have hEle : ∀ p ∈ L, prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
      SPComp.pure (E p ν₁)) h₀ ≤ 1 / κ := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨g', ξ⟩, hq, rfl⟩ := List.mem_map.mp hp
      have hξ : ξ ∈ Sx ++ S := by
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hq
          obtain ⟨ξ', hξ', he'⟩ := List.mem_map.mp he
          cases he'
          exact hξ'
        · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hq
          obtain ⟨ξ', hξ', he'⟩ := List.mem_map.mp he
          cases he'
          exact List.mem_append_left _ hξ'
      have := prTrue_name_eq_le (D := F.D) ξ.1 ξ.2 g' h₀
      rw [hcard ξ hξ] at this
      exact this
    · obtain ⟨⟨ξ, ξ'⟩, hq, rfl⟩ := List.mem_map.mp hp
      have hξ : ξ ∈ Sx ++ S := by
        obtain ⟨ξ₀, hξ₀, he⟩ := List.mem_flatMap.mp hq
        obtain ⟨_, -, he'⟩ := List.mem_map.mp he
        cases he'
        exact List.mem_append_left _ hξ₀
      by_cases hne : ξ = ξ'
      · subst hne
        simp only [E, ne_eq, not_true_eq_false, false_and, decide_false]
        exact prTrue_bind_le_const _ _ _ _ fun _ _ => by simp [prTrue_pure]
      · have := prTrue_name_coll_le (D := F.D) ξ ξ' hne h₀
        rw [hcard ξ hξ] at this
        simpa [E, hne] using this
  have hlenL : L.length ≤ ((d.nsite + 1) * d.nsite + d.nsite * d.nsite) * (2 * h.length + 1) := by
    have hSx : Sx.length ≤ d.nsite := length_secIdsOf x
    have hS' : S.length ≤ d.nsite * h.length := length_secIds h
    have hSS : (Sx ++ S).length ≤ d.nsite * (h.length + 1) := by
      rw [List.length_append]; nlinarith
    have h1 : (Δ.flatMap (fun e => (Sx ++ S).map fun ξ => (g e, ξ))).length ≤
        Δ.length * (d.nsite * (h.length + 1)) :=
      length_flatMap_le _ _ _ fun e _ => by rw [List.length_map]; exact hSS
    have h2 : (l.flatMap (fun e => Sx.map fun ξ => (g e, ξ))).length ≤ l.length * d.nsite :=
      length_flatMap_le _ _ _ fun e _ => by rw [List.length_map]; exact hSx
    have h3 : L₂.length ≤ Sx.length * (d.nsite * (h.length + 1)) :=
      length_flatMap_le _ _ _ fun e _ => by rw [List.length_map]; exact hSS
    have hL : L.length = (Δ.flatMap (fun e => (Sx ++ S).map fun ξ => (g e, ξ))).length +
        (l.flatMap (fun e => Sx.map fun ξ => (g e, ξ))).length + L₂.length := by
      simp only [L, L₁, List.length_append, List.length_map]
    rw [hL]
    have e1 : Δ.length * (d.nsite * (h.length + 1)) ≤
        (d.nsite + 1) * (d.nsite * (h.length + 1)) := Nat.mul_le_mul_right _ nΔ
    have e2 : l.length * d.nsite ≤ (d.nsite + 1) * h.length * d.nsite :=
      Nat.mul_le_mul_right _ hlen
    have e3 : Sx.length * (d.nsite * (h.length + 1)) ≤ d.nsite * (d.nsite * (h.length + 1)) :=
      Nat.mul_le_mul_right _ hSx
    nlinarith
  calc prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
        SPComp.pure (decide (P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
          P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h x))) h₀
      ≤ prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
          SPComp.pure (L.any fun p => E p ν₁)) h₀ := by
        refine prTrue_bind_le_of_le _ _ _ _ fun ν₁ h' => ?_
        by_cases hb : P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
            P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h x
        · simp [hb, himp ν₁ hb, prTrue_pure]
        · simp [hb, prTrue_pure]
    _ ≤ L.length * (1 / κ) := prTrue_sample_any_sum_le E h₀ L _ hEle
    _ ≤ _ := by
        rw [mul_one_div]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr hlenL) _

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

open Classical in
/-- The flag of a hit after a history without revelation. -/
noncomputable def hitFlag (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (ν : NameVal N)
    (t : SqHist F (A.withRO q) × SqStore F C.withTbl) : Bool :=
  !decide (P.RunOKG d sec ν t.1)

theorem stepKS_hist_cases (Q : SqProtoS N F (A.withRO q) C.withTbl) (ν : NameVal N)
    (t : SqHist F (A.withRO q) × SqStore F C.withTbl) (e : SqEv F (A.withRO q)) :
    (Q.stepKS ν t e).1.1 = t.1 ∨ ∃ x, (Q.stepKS ν t e).1.1 = x :: t.1 := by
  unfold stepKS
  split_ifs <;> simp

/-- **After a revelation the flag stays down.** -/
theorem loop_reveal_zero (ν : NameVal N) {ζ' : Type}
    (Z : Strat ζ' (SqEv F (A.withRO q)) (SqOut F)) (n : ℕ) :
    ∀ (z : ζ') (t : SqHist F (A.withRO q) × SqStore F C.withTbl) (h₀ : Heap),
      ¬ P.NoReveal d sec ν t.1 → P.RunOKG d sec ν t.1 →
      prTrue (SPComp.bind (loop ((P.withRO d).stepSys ν) (P.hitFlag d sec ν) Z n (z, t, false))
        fun c => SPComp.pure c.2.2) h₀ ≤ 0 := by
  induction n with
  | zero => intro z t h₀ _ _; simp [loop, prTrue_pure]
  | succ n ih =>
    intro z t h₀ hnr hg
    simp only [loop, SPComp.bind_assoc, stepSys_step, SPComp.pure_bind]
    refine prTrue_bind_le_const _ _ _ _ fun a h₁ => ?_
    refine prTrue_bind_le_const _ _ _ _ fun z' h₂ => ?_
    have hnr' : ¬ P.NoReveal d sec ν ((P.withRO d).stepKS ν t a.2).1.1 ∧
        P.RunOKG d sec ν ((P.withRO d).stepKS ν t a.2).1.1 := by
      rcases stepKS_hist_cases (P.withRO d) ν t a.2 with he | ⟨x, he⟩
      · rw [he]; exact ⟨hnr, hg⟩
      · rw [he]
        exact ⟨fun h => hnr h.1, runOKG_cons_of_reveal hg fun h => hnr h.1⟩
    have hf : P.hitFlag d sec ν ((P.withRO d).stepKS ν t a.2).1 = false := by
      simp [hitFlag, hnr'.2]
    rw [hf, Bool.false_or]
    exact ih z' _ h₂ hnr'.1 hnr'.2

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

open Classical in
/-- A computation that does not read the sampled value commutes with the sample under a guard. -/
theorem prTrue_sample_ite_bind_le {α : Type} (X : SPComp α) (K : NameVal N → α → SPComp Bool)
    (c : NameVal N → Prop) (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
      if c ν₁ then SPComp.bind X (K ν₁) else SPComp.pure false) h₀ ≤
      prTrue (SPComp.bind X fun a => SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
        if c ν₁ then K ν₁ a else SPComp.pure false) h₀ := by
  rw [← SPComp.isPure_bind_comm_left (SPComp.sample _) X
    (fun ν₁ a => if c ν₁ then K ν₁ a else SPComp.pure false) (SPComp.sample_isPure _)]
  refine prTrue_bind_le_of_le _ _ _ _ fun ν₁ h' => ?_
  by_cases hc : c ν₁
  · simp [hc]
  · simp only [hc, ite_false, prTrue_pure]
    exact zero_le

open Classical in
/-- **The deferred-sampling induction of secrecy.** Over the values `ν₁` of the secret names, with
the other names fixed by `ν₀`, the run of `n` activations from a hit-free history `h` raises the
flag of a hit with probability at most `K · n · (2m + n) / κ`, `m` the length of `h`. -/
theorem secret_loop_le (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (κ : ℕ)
    (hκ : ∀ b j, sec b j = true → Fintype.card (N.Val (d.ans b j)) = κ) (ν₀ : NameVal N)
    {ζ' : Type} (Z : Strat ζ' (SqEv F (A.withRO q)) (SqOut F)) (n : ℕ) :
    ∀ (z : ζ') (h : SqHist F (A.withRO q)) (h₀ : Heap),
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
        if P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h then
          SPComp.bind (loop ((P.withRO d).stepSys (NameVal.ovS (secSym d sec) ν₀ ν₁))
            (P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)) Z n
            (z, (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h), false))
            fun c => SPComp.pure c.2.2
        else SPComp.pure false) h₀ ≤
      ((((d.nsite + 1) * d.nsite + d.nsite * d.nsite) * (n * (2 * h.length + n)) : ℕ) :
        ℝ≥0∞) / κ := by
  induction n with
  | zero =>
    intro z h h₀
    refine prTrue_bind_le_const _ _ _ _ fun ν₁ h' => ?_
    split <;> simp [loop, prTrue_pure]
  | succ n ih =>
    intro z h h₀
    set K := (d.nsite + 1) * d.nsite + d.nsite * d.nsite with hKdef
    have hstep : ∀ ν₁, SPComp.bind (loop ((P.withRO d).stepSys (NameVal.ovS (secSym d sec) ν₀ ν₁))
        (P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)) Z (n + 1)
        (z, (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h), false))
        (fun c => SPComp.pure c.2.2) =
        SPComp.bind (Z.next z) fun a =>
          SPComp.bind (Z.obs a.1 ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
            (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).2) fun z' =>
          SPComp.bind (loop ((P.withRO d).stepSys (NameVal.ovS (secSym d sec) ν₀ ν₁))
            (P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)) Z n
            (z', ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
              (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1,
              false || P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)
                ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
                  (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1))
            fun c => SPComp.pure c.2.2 := by
      intro ν₁
      simp only [loop, SPComp.bind_assoc, stepSys_step, SPComp.pure_bind]
    simp only [hstep]
    refine (prTrue_sample_ite_bind_le (Z.next z) _ _ h₀).trans ?_
    refine prTrue_bind_le_const _ _ _ _ fun a h₁ => ?_
    have hmono : ((K * (n * (2 * h.length + n)) : ℕ) : ℝ≥0∞) / κ ≤
        ((K * ((n + 1) * (2 * h.length + (n + 1))) : ℕ) : ℝ≥0∞) / κ :=
      ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by nlinarith))) _
    by_cases hE : (P.withRO d).Enabled h a.2.act a.2.ix
    swap
    · have hst : ∀ ν₁, (P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
          (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2 =
          ((h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h), (false, .empty)) :=
        fun ν₁ => by simp [stepKS, hE]
      simp only [hst]
      calc _ ≤ prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
              if P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h then
                SPComp.bind (Z.obs a.1 (false, .empty)) fun z' =>
                  SPComp.bind (loop ((P.withRO d).stepSys (NameVal.ovS (secSym d sec) ν₀ ν₁))
                    (P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)) Z n
                    (z', (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h), false))
                    fun c => SPComp.pure c.2.2
              else SPComp.pure false) h₁ := by
            refine prTrue_bind_le_of_le _ _ _ _ fun ν₁ h' => ?_
            by_cases hc : P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h
            · simp [hc, hitFlag]
            · simp [hc]
        _ ≤ _ := prTrue_sample_ite_bind_le _ _ _ _
        _ ≤ _ := prTrue_bind_le_const _ _ _ _ fun z' h₂ => (ih z' h h₂).trans hmono
    set cs := histExec h && ((P.withRO d).mapSig σS).condVal (NameVal.symb (secSym d sec) ν₀)
      (P.symStoreOf d sec ν₀ h) a.2.act a.2.ix (SymMsg.lift a.2.inp) with hcs
    set os : SqMsg F := if cs then SymMsg.lower (((P.withRO d).mapSig σS).outVal
      (NameVal.symb (secSym d sec) ν₀) (P.symStoreOf d sec ν₀ h) a.2.act a.2.ix
        (SymMsg.lift a.2.inp)) else .empty with hos
    set xs : Entry (A.withRO q) (SqMsg F) := ⟨a.2.act, a.2.ix, a.2.inp, cs, os⟩ with hxs
    -- the revelation and the hit at the real entry are those at `xs`
    have hrevE : ∀ ν₁, P.revealFml d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h
        ((P.withRO d).stepEntry (NameVal.ovS (secSym d sec) ν₀ ν₁)
          (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2) =
        P.revealFml d sec ν₀ h xs := fun ν₁ => by
      rw [revealFml_ovS]; rfl
    -- the zero cases: a revelation before or at the entry keeps the flag down
    have hzero : (¬ P.NoReveal d sec ν₀ h ∨ P.revealFml d sec ν₀ h xs = false) →
        prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
          if P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h then
            SPComp.bind (Z.obs a.1 ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
              (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).2) fun z' =>
            SPComp.bind (loop ((P.withRO d).stepSys (NameVal.ovS (secSym d sec) ν₀ ν₁))
              (P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)) Z n
              (z', ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
                (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1,
                false || P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)
                  ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
                    (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1))
              fun c => SPComp.pure c.2.2
          else SPComp.pure false) h₁ ≤ 0 := by
      intro hcase
      refine prTrue_bind_le_const _ _ _ _ fun ν₁ h' => ?_
      split_ifs with hc
      · refine prTrue_bind_le_const _ _ _ _ fun z' h₂ => ?_
        have hhist := (P.withRO d).stepKS_hist (NameVal.ovS (secSym d sec) ν₀ ν₁)
          (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2 hE
        have hnr' : ¬ P.NoReveal d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)
            ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
              (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1.1 := by
          rw [hhist]
          rintro ⟨hn1, hn2⟩
          rcases hcase with hc' | hc'
          · exact hc' ((noReveal_ovS ν₀ ν₁ h).mp hn1)
          · rw [hrevE] at hn2; rw [hn2] at hc'; exact Bool.noConfusion hc'
        have hg' : P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)
            ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
              (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1.1 := by
          rw [hhist]
          exact runOKG_cons_of_reveal hc (by rw [← hhist]; exact hnr')
        have hf : P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)
            ((P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
              (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2).1 = false := by
          simp [hitFlag, hg']
        rw [hf, Bool.false_or]
        exact loop_reveal_zero _ Z n z' _ h₂ hnr' hg'
      · simp [prTrue_pure]
    by_cases hNR : P.NoReveal d sec ν₀ h
    swap
    · exact (hzero (Or.inl hNR)).trans zero_le
    by_cases hrev : P.revealFml d sec ν₀ h xs = true
    swap
    · exact (hzero (Or.inr (by simpa using hrev))).trans zero_le
    -- the simulation of the step when there is no hit
    have hsim : ∀ ν₁, P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h →
        ¬ P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h xs →
        (P.withRO d).stepKS (NameVal.ovS (secSym d sec) ν₀ ν₁)
          (h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2 =
          ((xs :: h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) (xs :: h)),
            (cs, os)) := by
      intro ν₁ hc hnh
      have hok := runOK_of_runOKG hc ((noReveal_ovS ν₀ ν₁ h).mpr hNR)
      have hw := storeOf_sim hP htag _ h hok ((noReveal_ovS ν₀ ν₁ h).mpr hNR)
      obtain ⟨b1, b2, -, b4⟩ := step_sim hP htag _ h _ hw xs hnh
      rw [symb_ovS, symStoreOf_ovS] at b1 b2 b4
      have hcl := b4 (by rw [revealFml_ovS]; exact hrev)
      have hb1 : (P.withRO d).condVal (NameVal.ovS (secSym d sec) ν₀ ν₁)
          ((P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2.act a.2.ix a.2.inp =
          ((P.withRO d).mapSig σS).condVal (NameVal.symb (secSym d sec) ν₀)
            (P.symStoreOf d sec ν₀ h) a.2.act a.2.ix (SymMsg.lift a.2.inp) := b1
      have hb2 : (P.withRO d).outVal (NameVal.ovS (secSym d sec) ν₀ ν₁)
          ((P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) h) a.2.act a.2.ix a.2.inp =
          SymMsg.lower (((P.withRO d).mapSig σS).outVal (NameVal.symb (secSym d sec) ν₀)
            (P.symStoreOf d sec ν₀ h) a.2.act a.2.ix (SymMsg.lift a.2.inp)) := by
        rw [← SymMsg.real_of_clean _ hcl]; exact b2
      simp only [stepKS, hE, ↓reduceIte, hb1, hb2]
      rfl
    have harith : ((K * (2 * h.length + 1) : ℕ) : ℝ≥0∞) / κ +
        ((K * (n * (2 * (h.length + 1) + n)) : ℕ) : ℝ≥0∞) / κ ≤
        ((K * ((n + 1) * (2 * h.length + (n + 1))) : ℕ) : ℝ≥0∞) / κ := by
      rw [ENNReal.div_add_div_same, ← Nat.cast_add]
      exact le_of_eq (congrArg (fun t : ℕ => (t : ℝ≥0∞) / κ) (by ring))
    refine (prTrue_sample_split (fun ν₁ =>
      decide (P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
        P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h xs)) _ h₁).trans ?_
    refine (add_le_add (prTrue_newHit_le hP htag κ hκ ν₀ h xs hNR h₁) ?_).trans harith
    calc _ ≤ prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν₁ =>
            if P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) (xs :: h) then
              SPComp.bind (Z.obs a.1 (cs, os)) fun z' =>
                SPComp.bind (loop ((P.withRO d).stepSys (NameVal.ovS (secSym d sec) ν₀ ν₁))
                  (P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)) Z n
                  (z', (xs :: h,
                    (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) (xs :: h)), false))
                  fun c => SPComp.pure c.2.2
            else SPComp.pure false) h₁ := by
          refine prTrue_bind_le_of_le _ _ _ _ fun ν₁ h' => ?_
          by_cases hB : P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
              P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h xs
          · simp [hB.1, hB.2, prTrue_pure]
          · have hBf : decide (P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h ∧
                P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h xs) = false :=
              decide_eq_false hB
            simp only [hBf, Bool.false_eq_true, ↓reduceIte]
            by_cases hc : P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h
            · have hnh : ¬ P.HitAt d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) h xs :=
                fun hh => hB ⟨hc, hh⟩
              have hc' : P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) (xs :: h) :=
                ⟨hc, fun _ => hnh⟩
              have hf : P.hitFlag d sec (NameVal.ovS (secSym d sec) ν₀ ν₁)
                  (xs :: h, (P.withRO d).storeOf (NameVal.ovS (secSym d sec) ν₀ ν₁) (xs :: h)) =
                    false := by
                simp [hitFlag, hc']
              rw [hsim ν₁ hc hnh]
              simp only [hc, hc', ↓reduceIte, hf, Bool.false_or]
              exact le_rfl
            · have hc' : ¬ P.RunOKG d sec (NameVal.ovS (secSym d sec) ν₀ ν₁) (xs :: h) :=
                fun h'' => hc h''.1
              simp [hc, hc', prTrue_pure]
      _ ≤ _ := prTrue_sample_ite_bind_le _ _ _ _
      _ ≤ _ := prTrue_bind_le_const _ _ _ _ fun z' h₂ => ih z' (xs :: h) h₂

/-! ## The secrecy rule -/

/-- Under pairwise distinct instances, a local formula fails at a history with a newer entry iff
it fails at that entry or at the rest of the history. -/
theorem locBadH_cons_of_nodup {A' : ActSig}
    (φ : NameVal N → SqHist F A' → Entry A' (SqMsg F) → Bool) (ν : NameVal N)
    (x : Entry A' (SqMsg F)) (h : SqHist F A') (hnd : ((x :: h).map Entry.key).Nodup) :
    locBadH φ (some ν, x :: h) = (!φ ν h x || locBadH φ (some ν, h)) := by
  rw [List.map_cons, List.nodup_cons] at hnd
  have hb : ∀ y ∈ h, histBefore (x :: h) y = histBefore h y := fun y hy =>
    histBefore_cons_of_ne h fun hyx => hnd.1 (List.mem_map.mpr ⟨y, hy, by rw [hyx]⟩)
  have hany : (h.any fun y => !φ ν (histBefore (x :: h) y) y) =
      h.any fun y => !φ ν (histBefore h y) y := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact ⟨fun ⟨y, hy, hy'⟩ => ⟨y, hy, by rwa [hb y hy] at hy'⟩,
      fun ⟨y, hy, hy'⟩ => ⟨y, hy, by rwa [hb y hy]⟩⟩
  simp only [locBadH, List.any_cons, histBefore_cons_self, hany]

theorem noReveal_iff_locBadH (ν : NameVal N) :
    ∀ (h : SqHist F (A.withRO q)), (h.map Entry.key).Nodup →
      (P.NoReveal d sec ν h ↔ locBadH (P.revealFml d sec) (some ν, h) = false)
  | [], _ => by simp [NoReveal, locBadH]
  | x :: h, hnd => by
    rw [locBadH_cons_of_nodup _ ν x h hnd, NoReveal,
      noReveal_iff_locBadH ν h (List.nodup_cons.mp (List.map_cons ▸ hnd)).2]
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false']
    exact and_comm

theorem runOK_iff_locBadH (ν : NameVal N) :
    ∀ (h : SqHist F (A.withRO q)), (h.map Entry.key).Nodup →
      (P.RunOK d sec ν h ↔ locBadH (P.secFml d sec) (some ν, h) = false)
  | [], _ => by simp [RunOK, locBadH]
  | x :: h, hnd => by
    rw [locBadH_cons_of_nodup _ ν x h hnd, RunOK,
      runOK_iff_locBadH ν h (List.nodup_cons.mp (List.map_cons ▸ hnd)).2]
    simp only [secFml, Bool.not_not, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact and_comm

/-- A step keeps the instances of a history pairwise distinct. -/
theorem nodup_stepKS (Q : SqProtoS N F A C) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) (hnd : (t.1.map Entry.key).Nodup) :
    ((Q.stepKS ν t e).1.1.map Entry.key).Nodup := by
  by_cases hE : Q.Enabled t.1 e.act e.ix
  · rw [Q.stepKS_hist ν t e hE, List.map_cons, List.nodup_cons]
    exact ⟨hE.1, hnd⟩
  · simpa [stepKS, hE] using hnd

open Classical in
/-- **The secrecy rule at the random oracle.** If the secret answers (`sec`) of the oracle occur
only at the key components of oracle keys (`ROKeyOnly`), the tags of the oracle read no input
(`TagConst`), each secret answer symbol has `κ` values, and the queries of the adversary reveal
no secret answer except with error `δ` (`revealFml`), then no clean key of the oracle table and
no hash query hits a secret answer, and no two secret answers collide (`secFml`), except with
error `δ` plus `q · (1 + nsite) · q · nsite / κ` and the birthday term `(q · nsite)² / κ`, `q`
the number of activations. -/
theorem ro_secret_ruleS (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (κ : ℕ)
    (hκ : ∀ b j, sec b j = true → Fintype.card (N.Val (d.ans b j)) = κ)
    {δ : SqBound F (A.withRO q)} (hrev : SqHoldsHS (P.withRO d) (P.revealFml d sec) δ) :
    SqHoldsHS (P.withRO d) (P.secFml d sec) fun ζ Z => δ ζ Z +
      (((Z.input.rounds * (1 + d.nsite) * (Z.input.rounds * d.nsite) : ℕ) : ℝ≥0∞) / κ +
        (((Z.input.rounds * d.nsite) ^ 2 : ℕ) : ℝ≥0∞) / κ) := by
  intro ζ Z
  set K := (d.nsite + 1) * d.nsite + d.nsite * d.nsite with hKdef
  let dupB : SqStateS F (A.withRO q) C.withTbl → Bool := fun s => match s with
    | (none, _) => false
    | (some _, t) => !decide ((t.1.map Entry.key).Nodup)
  let hitB : SqStateS F (A.withRO q) C.withTbl → Bool := fun s => match s with
    | (none, _) => false
    | (some ν, t) => P.hitFlag d sec ν t
  have hpt : ∀ s : SqStateS F (A.withRO q) C.withTbl,
      locBadH (P.secFml d sec) (s.1, s.2.1) = true →
        (locBadH (P.revealFml d sec) (s.1, s.2.1) || (dupB s || hitB s)) = true := by
    rintro ⟨_ | ν, t⟩ hs
    · simp [locBadH] at hs
    · by_cases hnd : (t.1.map Entry.key).Nodup
      · have hok : ¬ P.RunOK d sec ν t.1 := fun hok => by
          rw [(runOK_iff_locBadH ν t.1 hnd).mp hok] at hs
          exact Bool.noConfusion hs
        by_cases hNR : P.NoReveal d sec ν t.1
        · have hg : ¬ P.RunOKG d sec ν t.1 := fun hg => hok (runOK_of_runOKG hg hNR)
          simp [hitB, hitFlag, hg]
        · have hr : locBadH (P.revealFml d sec) (some ν, t.1) = true := by
            by_contra hc
            exact hNR ((noReveal_iff_locBadH ν t.1 hnd).mpr (by simpa using hc))
          simp [hr]
      · simp [dupB, hnd]
  have hdup : prBad (P.withRO d).sysS (fun c => dupB ((P.withRO d).absS c)) Z = 0 := by
    rw [(P.withRO d).prBad_sysS_eq dupB (fun o => by cases o <;> simp [dupB]) Z]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [DetFunc.prBad_eq_zero_of_inv ((P.withRO d).stepSys ν) (fun t => dupB (some ν, t))
      ((P.withRO d).stepKS ν) (fun _ _ => rfl)
      (fun t => (t.1.map Entry.key).Nodup) List.nodup_nil
      (fun t e ht => nodup_stepKS _ ν t e ht) (fun t ht => by simp [dupB, ht]) Z, mul_zero]
  have hhit : prBad (P.withRO d).sysS (fun c => hitB ((P.withRO d).absS c)) Z ≤
      ((K * (Z.input.rounds * Z.input.rounds) : ℕ) : ℝ≥0∞) / κ := by
    have hf0 : ∀ ν, P.hitFlag d sec ν ([], fun _ => none) = false := fun ν => by
      simp only [hitFlag, Bool.not_eq_false']
      exact decide_eq_true trivial
    rw [(P.withRO d).prBad_sysS_eq hitB (fun o => by cases o <;> simp [hitB, hf0]) Z]
    have hsum : ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad ((P.withRO d).stepSys ν) (fun t => hitB (some ν, t)) Z =
        prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          SPComp.bind (loop ((P.withRO d).stepSys ν) (P.hitFlag d sec ν)
            Z.input Z.input.rounds (Z.input.init, ([], fun _ => none), false))
            fun c => SPComp.pure c.2.2) Z.heap := by
      rw [prTrue_bind_sample]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hi : ((P.withRO d).stepSys ν).init = ([], fun _ => none) := rfl
      simp only [hitB, prBad, run, hi, hf0]
    rw [hsum, sample_bind_ovS (secSym d sec)]
    refine prTrue_bind_le_const _ _ _ _ fun ν₀ h₂ => ?_
    refine le_trans (le_of_eq ?_) ((secret_loop_le hP htag κ hκ ν₀ Z.input Z.input.rounds
      Z.input.init [] h₂).trans (le_of_eq ?_))
    · congr 1
      refine congrArg _ (funext fun ν₁ => ?_)
      simp only [RunOKG, ↓reduceIte]
      rfl
    · exact congrArg (fun t : ℕ => (t : ℝ≥0∞) / κ) (by simp [hKdef])
  have hK : ((K * (Z.input.rounds * Z.input.rounds) : ℕ) : ℝ≥0∞) / κ =
      ((Z.input.rounds * (1 + d.nsite) * (Z.input.rounds * d.nsite) : ℕ) : ℝ≥0∞) / κ +
        (((Z.input.rounds * d.nsite) ^ 2 : ℕ) : ℝ≥0∞) / κ := by
    rw [ENNReal.div_add_div_same, ← Nat.cast_add]
    exact congrArg (fun t : ℕ => (t : ℝ≥0∞) / κ) (by rw [hKdef]; ring)
  calc prBad (P.withRO d).sysS (fun c => locBadH (P.secFml d sec)
          (((P.withRO d).absS c).1, ((P.withRO d).absS c).2.1)) Z
      ≤ prBad (P.withRO d).sysS (fun c => locBadH (P.revealFml d sec)
          (((P.withRO d).absS c).1, ((P.withRO d).absS c).2.1) ||
            (dupB ((P.withRO d).absS c) || hitB ((P.withRO d).absS c))) Z :=
        prBad_mono _ (fun c => hpt _) Z
    _ ≤ _ := prBad_or_le _ _ _ Z
    _ ≤ δ ζ Z + (0 + ((K * (Z.input.rounds * Z.input.rounds) : ℕ) : ℝ≥0∞) / κ) :=
        add_le_add (hrev ζ Z) ((prBad_or_le _ _ _ Z).trans (add_le_add hdup.le hhit))
    _ = _ := by rw [zero_add, hK]

end SqProtoS

/-! ## Typing of the updates by one cell -/

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

/-- The typing of the updates of a list of distinct cells that contains `r₀`, when the update of
every other cell is clean and has no site: the site number after the update of `r₀`. -/
theorem updsTy_of_single (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) (r₀ : CRef C) (j₀ j₁ : ℕ)
    (h₀ : ∃ u, P.upd a i r₀ = some u ∧ ∃ τ, u.secTy d (.inl a) sec kc labs Γ j₀ = some (τ, j₁) ∧
      τ.le (Γ r₀) = true)
    (h₁ : ∀ r, r ≠ r₀ → ∀ u, P.upd a i r = some u → ∀ j, ∃ τ,
      u.secTy d (.inl a) sec kc labs Γ j = some (τ, j) ∧ τ.le (Γ r) = true) :
    ∀ L : List (CRef C), L.Nodup → r₀ ∈ L → P.updsTy d sec kc labs Γ a i L j₀ = some j₁ := by
  have hfree : ∀ L : List (CRef C), r₀ ∉ L → ∀ j, P.updsTy d sec kc labs Γ a i L j = some j := by
    intro L
    induction L with
    | nil => intro _ j; rfl
    | cons r rs ih =>
      intro hL j
      have hne : r ≠ r₀ := fun h => hL (h ▸ List.mem_cons_self)
      have hrs : r₀ ∉ rs := fun h => hL (List.mem_cons_of_mem _ h)
      cases hu : P.upd a i r with
      | none => simp only [updsTy, hu]; exact ih hrs j
      | some u =>
        obtain ⟨τ, hτ, hle⟩ := h₁ r hne u hu j
        simp only [updsTy, hu, hτ, Option.bind_some, hle, ↓reduceIte]
        exact ih hrs j
  intro L
  induction L with
  | nil => intro _ h; simp at h
  | cons r rs ih =>
    intro hnd hL
    rw [List.nodup_cons] at hnd
    by_cases hr : r = r₀
    · subst hr
      obtain ⟨u, hu, τ, hτ, hle⟩ := h₀
      simp only [updsTy, hu, hτ, Option.bind_some, hle, ↓reduceIte]
      exact hfree rs hnd.1 j₁
    · have hL' : r₀ ∈ rs := by
        rcases List.mem_cons.mp hL with h | h
        · exact absurd h.symm hr
        · exact h
      cases hu : P.upd a i r with
      | none => simp only [updsTy, hu]; exact ih hnd.2 hL'
      | some u =>
        obtain ⟨τ, hτ, hle⟩ := h₁ r hr u hu j₀
        simp only [updsTy, hu, hτ, Option.bind_some, hle, ↓reduceIte]
        exact ih hnd.2 hL'

/-- The updates of a list of distinct cells that contains `r₀` are typed when the update of `r₀` is
typed and the update of every other cell is clean and has no site. -/
theorem updsTy_isSome_of_single (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) (r₀ : CRef C) (j₀ : ℕ)
    (h₀ : ∃ u, P.upd a i r₀ = some u ∧ ∃ τ j₁, u.secTy d (.inl a) sec kc labs Γ j₀ =
      some (τ, j₁) ∧ τ.le (Γ r₀) = true)
    (h₁ : ∀ r, r ≠ r₀ → ∀ u, P.upd a i r = some u → ∀ j, ∃ τ,
      u.secTy d (.inl a) sec kc labs Γ j = some (τ, j) ∧ τ.le (Γ r) = true)
    (L : List (CRef C)) (hL : L.Nodup) (hm : r₀ ∈ L) :
    (P.updsTy d sec kc labs Γ a i L j₀).isSome = true := by
  obtain ⟨u, hu, τ, j₁, hτ, hle⟩ := h₀
  rw [updsTy_of_single P d sec kc labs Γ a i r₀ j₀ j₁ ⟨u, hu, τ, hτ, hle⟩ h₁ L hL hm]
  rfl

/-- The types of the condition and the output of the instance `(a, i)`, threaded as in
`instTy`: the site number after them, when the output is clean. -/
def preTy (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) : Option ℕ :=
  ((P.cond a i).secTy d (.inl a) sec kc labs Γ 0).bind fun c =>
    ((P.out a i).secTy d (.inl a) sec kc labs Γ c.2).bind fun o =>
      if o.1 = .clean then some o.2 else none

/-- The typing of an instance is the typing of its condition and output followed by that of its
updates. -/
theorem instTy_eq_preTy (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) :
    P.instTy d sec kc labs Γ a i = (P.preTy d sec kc labs Γ a i).bind
      (P.updsTy d sec kc labs Γ a i (Finset.univ : Finset (CRef C)).toList) := by
  simp only [instTy, preTy, Option.bind_assoc]
  congr 1
  funext c
  congr 1
  funext o
  split <;> rfl

end SqProtoS

namespace STm

variable {N : NameSig} {F : FunSig N} {A : ActSig} {q : ℕ} {V : Type} (d : ROSpot N F A q)
  (b : A.Act ⊕ Unit) (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
  (Γ : V → SecTy)

/-- A lookup in a clean table at a clean key is clean and has no site. -/
theorem secTy_tblFound : ∀ (n : ℕ) (c k : STm N F V),
    (∀ j, c.secTy d b sec kc labs Γ j = some (.clean, j)) →
    (∀ j, k.secTy d b sec kc labs Γ j = some (.clean, j)) →
    ∀ j, (tblFound n c k).secTy d b sec kc labs Γ j = some (.clean, j)
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk, j => by
    have hs : ∀ j, (STm.snd (STm.snd c)).secTy d b sec kc labs Γ j = some (.clean, j) :=
      fun j => by simp [secTy, hc, SecTy.sndTy]
    simp [tblFound, secTy, hc, hk, secTy_tblFound n _ k hs hk, SecTy.join, SecTy.fstTy,
      SecTy.sndTy]

/-- The value of a lookup in a clean table at a clean key is clean and has no site. -/
theorem secTy_tblVal : ∀ (n : ℕ) (c k : STm N F V),
    (∀ j, c.secTy d b sec kc labs Γ j = some (.clean, j)) →
    (∀ j, k.secTy d b sec kc labs Γ j = some (.clean, j)) →
    ∀ j, (tblVal n c k).secTy d b sec kc labs Γ j = some (.clean, j)
  | 0, _, _, _, _, _ => rfl
  | n + 1, c, k, hc, hk, j => by
    have hs : ∀ j, (STm.snd (STm.snd c)).secTy d b sec kc labs Γ j = some (.clean, j) :=
      fun j => by simp [secTy, hc, SecTy.sndTy]
    simp [tblVal, secTy, hc, hk, secTy_tblVal n _ k hs hk, SecTy.join, SecTy.fstTy,
      SecTy.sndTy]

end STm

end CatCrypt.Crypto.SquirrelLogic

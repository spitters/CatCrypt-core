/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCCA
public import CatCryptCore.Crypto.UCRoundHybrid

/-!
# The KEM IND-CCA rule with post-processed decapsulation over `m` sessions

The KEM IND-CCA rule at a protocol with `m` challenge encapsulations
`hencap(fpk(sk[isk]), r[ir j])` under one key seed, whose outputs and whose decapsulation
condition and output are contexts over holes: the public key, the challenge pair of a session and
the decapsulated key. The decapsulated key of the KEM ciphertext `ct` read from the input is the
guard chain `if ct = fst(ch j) then snd(ch j) else …` over the sessions, with base
`hdec(ct, sk[isk])`. This is the shape of the decapsulation of the KEM combiners of Baelde,
Dallon, Delaune, Jacomme and Koutsos (CCS 2026), which on the challenge ciphertext use the
challenge key.

The rule is a hybrid over the sessions: the step `i` turns the challenge of session `i` from the
real into the ideal pair `⟨fst(hencap(…)), femb(kk[ik i])⟩` by the single-challenge rule at
`kccEquiv`, with the simulator `kcpSim`, which calls `encap` for session `i`, computes the other
sessions from their names and answers the decapsulation by the guard chain over the calls and a
call of `dec`.

## Main results

* `STm.toDTm` — a protocol term over holes as a simulator term; `STm.proj_toDTm`.
* `KcHole`, `KcPost`, `KcmSpot` — the holes, the post-processing contexts and the shapes.
* `kcpProtoH`, `kcpProtoB`, `kcpProto`, `kcpProtoU` — the protocols with the holes filled.
* `kcpSim`, `kcpSim_deduces` — the simulator of a hybrid step and its deductions.
* `kcpProto_step`, `kcpProto_kemCca` — a step of the hybrid and the `m`-session rule.
* `kcpProtoU_guard` — the unguarded real protocol is the guarded one, under perfect correctness.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ## Protocol terms as simulator terms -/

namespace STm

variable {I : GameIface N F} {A : ActSig} {V : Type}

/-- The simulator term of a protocol term whose variables are the simulator terms `σ`. -/
def toDTm (σ : V → DTm I A) : STm N F V → DTm I A
  | name s i => .name s i
  | cst d => .cst d
  | bool b => .bool b
  | fn f t => .fn f (t.toDTm σ)
  | hash h t k => .hash h (t.toDTm σ) (k.toDTm σ)
  | pair t u => .pair (t.toDTm σ) (u.toDTm σ)
  | fst t => .fst (t.toDTm σ)
  | snd t => .snd (t.toDTm σ)
  | ite c t e => .ite (c.toDTm σ) (t.toDTm σ) (e.toDTm σ)
  | eq t u => .eq (t.toDTm σ) (u.toDTm σ)
  | input => .input
  | var x => σ x

/-- Substitution into a term without variables is the identity. -/
theorem bind_empty {W : Type} (σ : Empty → STm N F W) (t : STm N F Empty) :
    t.bind σ = t.bind Empty.elim := by
  induction t with
  | var x => exact x.elim
  | _ => simp_all [bind]

/-- Substitution of the variables by themselves is the identity. -/
theorem bind_elim_self (t : STm N F Empty) : t.bind Empty.elim = t := by
  induction t with
  | var x => exact x.elim
  | _ => simp_all [bind]

/-- **The protocol term of a simulator term of a protocol term** on a side is the protocol term
with each variable replaced by the protocol term of its simulator term. -/
theorem proj_toDTm (S : EquivSide I) (σ : V → DTm I A) {W : Type} (env : List (STm N F W))
    (t : STm N F V) : (t.toDTm σ).proj S env = t.bind fun x => (σ x).proj S env := by
  induction t <;> simp_all [toDTm, DTm.proj, bind]

/-- The raw form of the simulator term of a protocol term is the simulator term at the raw
forms. -/
theorem toRaw_toDTm (X : SqExt N F) (σ : V → DTm I A) (t : STm N F V) :
    (t.toDTm σ).toRaw X = t.toDTm fun x => (σ x).toRaw X := by
  induction t <;> simp_all [toDTm, DTm.toRaw]

/-- The simulator term of a protocol term has no `prev` node when its variables have none. -/
theorem prevFree_toDTm (σ : V → DTm I A) (hσ : ∀ x, (σ x).PrevFree) (t : STm N F V) :
    (t.toDTm σ).PrevFree := by
  induction t <;> simp_all [toDTm, DTm.PrevFree]

/-- The simulator term of a protocol term samples no name of the side when no name of the side
occurs in the term and the simulator terms of its variables sample none. -/
theorem simNames_toDTm (S : EquivSide I) (σ : V → DTm I A) (hσ : ∀ x, (σ x).SimNames S)
    (t : STm N F V) (ht : ∀ s i, t.occurs s i = true → S.lens.owns s i = false) :
    (t.toDTm σ).SimNames S := by
  induction t with
  | name s i => exact ht s i (by simp [occurs])
  | _ => simp_all [toDTm, DTm.SimNames, occurs]

end STm

section ToDTm

variable {I : GameIface N F} {A : ActSig}

/-- The raw form of a simulator term of a term without variables makes no call: it leaves the
state unchanged. -/
theorem post_toDTm (X : SqExt N F) (S : EquivSide (I.toRaw X)) (ν : NameVal N) (h : SqHist F A)
    (inp : SqMsg F) (env : List (SqMsg F)) (t : STm N F Empty) :
    ∀ s, (((t.toDTm (I := I) (A := A) Empty.elim).toRaw X).post S ν h inp env s) = s := by
  rw [STm.toRaw_toDTm]
  induction t with
  | ite c t e ihc iht ihe =>
    intro s
    simp only [STm.toDTm, DTm.post]
    split <;> simp only [ihc, iht, ihe]
  | var x => exact x.elim
  | _ => intro s; simp_all [STm.toDTm, DTm.post]

/-- The raw form of a simulator term of a term without variables meets every precondition. -/
theorem preP_toDTm (X : SqExt N F) (S : EquivSide (I.toRaw X))
    (p : S.game.Key → S.game.State → (o : (I.toRaw X).Orc) → (I.toRaw X).Ix o →
      (Fin ((I.toRaw X).arity o) → SqMsg F) → Prop)
    (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (env : List (SqMsg F)) (t : STm N F Empty) :
    ∀ s, ((t.toDTm (I := I) (A := A) Empty.elim).toRaw X).PreP S p ν h inp env s := by
  rw [STm.toRaw_toDTm]
  induction t with
  | ite c t e ihc iht ihe =>
    intro s
    simp only [STm.toDTm, DTm.PreP]
    exact ⟨ihc s, by split <;> simp only [iht, ihe]⟩
  | var x => exact x.elim
  | _ => intro s; simp_all [STm.toDTm, DTm.PreP]

/-- The protocol term of the raw form of a simulator term of a term without variables is the
term. -/
theorem proj_toDTm_empty (X : SqExt N F) (S : EquivSide (I.toRaw X)) (t : STm N F Empty) :
    ((t.toDTm (I := I) (A := A) Empty.elim).toRaw X).proj S ([] : List (STm N F Empty)) = t := by
  rw [STm.toRaw_toDTm, STm.proj_toDTm, STm.bind_empty, STm.bind_elim_self]

/-- The raw form of a simulator term of a term without variables has no `prev` node. -/
theorem prevFree_toDTm_empty (X : SqExt N F) (t : STm N F Empty) :
    ((t.toDTm (I := I) (A := A) Empty.elim).toRaw X).PrevFree := by
  rw [STm.toRaw_toDTm]
  exact STm.prevFree_toDTm _ (fun x => x.elim) t

end ToDTm

/-! ## The holes, the post-processing and the shapes -/

/-- The holes of the post-processing contexts over `m` sessions. -/
inductive KcHole (m : ℕ)
  /-- The public key. -/
  | pk
  /-- The challenge pair of the session `j`. -/
  | ch (j : Fin m)
  /-- The decapsulated key of the KEM ciphertext of the input. -/
  | dk

/-- The post-processing of a protocol over `m` sessions: the contexts of the public output, of
the output of each challenge, of the condition and the output of a decapsulation, and the KEM
ciphertext that a decapsulation reads from its input. -/
structure KcPost (N : NameSig) (F : FunSig N) (m : ℕ) where
  /-- The output of the publication. -/
  pubO : STm N F (KcHole m)
  /-- The output of the challenge of each session. -/
  encO : Fin m → STm N F (KcHole m)
  /-- The KEM ciphertext of a decapsulation, read from its input. -/
  ct : STm N F Empty
  /-- The condition of a decapsulation. -/
  decC : STm N F (KcHole m)
  /-- The output of a decapsulation. -/
  decO : STm N F (KcHole m)

/-- The shapes of the KEM IND-CCA equivalence over `m` sessions: those of `KccSpot` with a
family of coins `r[ir j]` and of random keys `kk[ik j]`, one of each per session. -/
structure KcmSpot (N : NameSig) (F : FunSig N) (m : ℕ) where
  /-- The public key of a key seed. -/
  fpk : F.Fn
  /-- Encapsulation. -/
  hencap : F.Hs
  /-- A name as a key. -/
  femb : F.Fn
  /-- Decapsulation. -/
  hdec : F.Hs
  /-- Symbol of the key seed. -/
  sk : N.Sym
  /-- Index of the key seed. -/
  isk : N.Idx sk
  /-- Symbol of the coins. -/
  r : N.Sym
  /-- Index of the coins of each session. -/
  ir : Fin m → N.Idx r
  /-- Symbol of the random keys. -/
  kk : N.Sym
  /-- Index of the random key of each session. -/
  ik : Fin m → N.Idx kk
  /-- The sessions have distinct coins. -/
  ir_inj : Function.Injective ir
  /-- The sessions have distinct random keys. -/
  ik_inj : Function.Injective ik

namespace KcmSpot

variable {m : ℕ} (d : KcmSpot N F m)

/-- The shapes of the single-challenge equivalence at the session `j`. -/
abbrev spot (j : Fin m) : KccSpot N F :=
  ⟨d.fpk, d.hencap, d.femb, d.hdec, d.sk, d.isk, d.r, d.ir j, d.kk, d.ik j⟩

/-- The public key `fpk(sk[isk])`. -/
def pkT : STm N F Empty := .fn d.fpk (.name d.sk d.isk)

/-- The challenge pair of the session `j`: real (`sel j`) or ideal. -/
def chT (sel : Fin m → Bool) (j : Fin m) : STm N F Empty :=
  if sel j then (d.spot j).encT else (d.spot j).idealT

/-- No name of the shapes (the key seed, the coins and the random keys) occurs in a term. -/
def AvoidsT {V : Type} (t : STm N F V) : Prop :=
  t.occurs d.sk d.isk = false ∧
    ∀ j, t.occurs d.r (d.ir j) = false ∧ t.occurs d.kk (d.ik j) = false

end KcmSpot

/-- No context of the post-processing mentions a name of the shapes. -/
def KcPost.Avoids {m : ℕ} (P : KcPost N F m) (d : KcmSpot N F m) : Prop :=
  d.AvoidsT P.pubO ∧ (∀ j, d.AvoidsT (P.encO j)) ∧ d.AvoidsT P.ct ∧ d.AvoidsT P.decC ∧
    d.AvoidsT P.decO

/-- The guard chain over the sessions: `x` decapsulates to `snd(E j)` at the first session `j`
with `x = fst(E j)`, and to `base` when there is none. -/
def kcDch {m : ℕ} {V : Type} (E : Fin m → STm N F V) (base x : STm N F V) : STm N F V :=
  (List.finRange m).foldr (fun j t => .ite (.eq x (.fst (E j))) (.snd (E j)) t) base

/-- The guard chain of `kcDch` as a simulator term. -/
def kcDchD {I : GameIface N F} {A : ActSig} {m : ℕ} (E : Fin m → DTm I A) (base x : DTm I A) :
    DTm I A :=
  (List.finRange m).foldr (fun j t => .ite (.eq x (.fst (E j))) (.snd (E j)) t) base

/-- The holes filled at the selection `sel` of real sessions and the decapsulation `base`: the
public key, the challenge pairs `chT sel j` and the guard chain over them with base
`base ct`. -/
def KcmSpot.holeT {m : ℕ} (d : KcmSpot N F m) (P : KcPost N F m) (sel : Fin m → Bool)
    (base : STm N F Empty → STm N F Empty) : KcHole m → STm N F Empty
  | .pk => d.pkT
  | .ch j => d.chT sel j
  | .dk => kcDch (d.chT sel) (base P.ct) P.ct

/-- The holes of the real protocol without guard: the public key, the real challenge pairs and
the decapsulation `hdec(ct, sk[isk])`. -/
def KcmSpot.holeU {m : ℕ} (d : KcmSpot N F m) (P : KcPost N F m) : KcHole m → STm N F Empty
  | .pk => d.pkT
  | .ch j => (d.spot j).encT
  | .dk => .hash d.hdec P.ct (.name d.sk d.isk)

/-! ## The protocols -/

/-- The actions of the protocol: the publication, the challenge of a session and a
decapsulation. -/
inductive KcpAct
  /-- The publication. -/
  | pub
  /-- The challenge of a session. -/
  | encap
  /-- A decapsulation of the input. -/
  | dec
  deriving DecidableEq

/-- The three actions. -/
instance KcpAct.fintype : Fintype KcpAct :=
  ⟨{.pub, .encap, .dec}, fun x => by cases x <;> simp⟩

/-- One publication, `m` challenges and `n` decapsulations. -/
abbrev kcpIx (m n : ℕ) : KcpAct → Type
  | .pub => Unit
  | .encap => Fin m
  | .dec => Fin n

/-- The index types of the actions are finite. -/
instance kcpIx.fintype (m n : ℕ) (a : KcpAct) : Fintype (kcpIx m n a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance kcpIx.decEq (m n : ℕ) (a : KcpAct) : DecidableEq (kcpIx m n a) := by
  cases a <;> infer_instance

/-- The actions of the protocol with `m` challenges and `n` decapsulations. -/
abbrev kcpActs (m n : ℕ) : ActSig where
  Act := KcpAct
  Ix := kcpIx m n

variable {m : ℕ}

/-- The protocol of the post-processing `P` with the holes filled by `σ`: the condition of a
decapsulation is `decC`, the other conditions are `true`; the outputs are `pubO`, `encO j` and
`decO`. -/
def kcpProtoH (P : KcPost N F m) (σ : KcHole m → STm N F Empty) (n : ℕ) :
    SqProto N F (kcpActs m n) where
  cond a := match a with
    | .dec => fun _ => P.decC.bind σ
    | _ => fun _ => .bool true
  out a := match a with
    | .pub => fun _ => P.pubO.bind σ
    | .encap => fun j => (P.encO j).bind σ
    | .dec => fun _ => P.decO.bind σ
  dep _ _ _ _ := false

/-- The protocol at the selection `sel` of real sessions, with the guard chain of base `base`. -/
def kcpProtoB (P : KcPost N F m) (d : KcmSpot N F m) (sel : Fin m → Bool)
    (base : STm N F Empty → STm N F Empty) (n : ℕ) : SqProto N F (kcpActs m n) :=
  kcpProtoH P (d.holeT P sel base) n

/-- The protocol at the selection `sel` of real sessions, the guard chain with base the
decapsulation `hdec(ct, sk[isk])`. -/
def kcpProto (P : KcPost N F m) (d : KcmSpot N F m) (sel : Fin m → Bool) (n : ℕ) :
    SqProto N F (kcpActs m n) :=
  kcpProtoB P d sel (fun x => .hash d.hdec x (.name d.sk d.isk)) n

/-- The real protocol without guard: the decapsulated key is `hdec(ct, sk[isk])`. -/
def kcpProtoU (P : KcPost N F m) (d : KcmSpot N F m) (n : ℕ) : SqProto N F (kcpActs m n) :=
  kcpProtoH P (d.holeU P) n

/-- The selection of the hybrid `i`: the sessions of number at least `i` are real. -/
def hybSelK (i : ℕ) (j : Fin m) : Bool := decide (i ≤ j.val)

/-- The hybrid `i` keeps the session `i` real. -/
theorem hybSelK_update_self (i : ℕ) (hi : i < m) :
    Function.update (hybSelK i) (⟨i, hi⟩ : Fin m) true = hybSelK i := by
  funext j
  by_cases hj : j = ⟨i, hi⟩
  · subst hj
    simp [hybSelK]
  · rw [Function.update_of_ne hj]

/-- The hybrid `i` with the session `i` ideal is the hybrid `i + 1`. -/
theorem hybSelK_update_succ (i : ℕ) (hi : i < m) :
    Function.update (hybSelK i) (⟨i, hi⟩ : Fin m) false = hybSelK (i + 1) := by
  funext j
  by_cases hj : j = ⟨i, hi⟩
  · subst hj
    simp [hybSelK]
  · rw [Function.update_of_ne hj]
    have : j.val ≠ i := fun h => hj (Fin.ext h)
    simp only [hybSelK]
    grind

/-- The hybrid `0` is all real. -/
theorem hybSelK_zero : hybSelK (m := m) 0 = fun _ => true := by
  funext j
  simp [hybSelK]

/-- The hybrid `m` is all ideal. -/
theorem hybSelK_self : hybSelK (m := m) m = fun _ => false := by
  funext j
  simp [hybSelK, j.isLt]

/-! ## The values of the protocols -/

/-- Two hole maps of equal values give protocols of equal views. -/
theorem kcpProtoH_indist_of_eval (P : KcPost N F m) {σ σ' : KcHole m → STm N F Empty}
    (h : ∀ x ν inp, (σ x).eval ν inp Empty.elim = (σ' x).eval ν inp Empty.elim) (n : ℕ) :
    Indist (kcpProtoH P σ n).sys (kcpProtoH P σ' n).sys fun _ _ => 0 := by
  intro ζ
  have hv : (view (kcpProtoH P σ n).sys : Strat ζ (SqEv F _) (SqOut F) → SPComp ζ) =
      view (kcpProtoH P σ' n).sys :=
    funext <| SqProto.view_sys_eq_of_vals (P := kcpProtoH P σ n) (Q := kcpProtoH P σ' n)
      (fun ν a i inp => by cases a <;> simp only [SqProto.condVal, kcpProtoH, STm.eval_bind, h])
      (fun ν a i inp => by cases a <;> simp only [SqProto.outVal, kcpProtoH, STm.eval_bind, h])
      rfl
  rw [hv]
  exact DistC.refl _

/-- The guard chain over a list with two bases agrees when the bases agree at every input
other than the ciphertext of the session `j₀`, if `j₀` is in the list or the input is not its
ciphertext. -/
theorem eval_foldr_base_congr {V : Type} (E : Fin m → STm N F V) (b₁ b₂ x : STm N F V)
    (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) (j₀ : Fin m)
    (hb : x.eval ν inp ρ ≠ ((E j₀).eval ν inp ρ).fst →
      b₁.eval ν inp ρ = b₂.eval ν inp ρ) :
    ∀ l : List (Fin m), (j₀ ∈ l ∨ x.eval ν inp ρ ≠ ((E j₀).eval ν inp ρ).fst) →
      (l.foldr (fun j t => .ite (.eq x (.fst (E j))) (.snd (E j)) t) b₁).eval ν inp ρ =
        (l.foldr (fun j t => .ite (.eq x (.fst (E j))) (.snd (E j)) t) b₂).eval ν inp ρ
  | [], h => hb (by simpa using h)
  | j :: l, h => by
    simp only [List.foldr_cons, STm.eval]
    by_cases hx : x.eval ν inp ρ = ((E j).eval ν inp ρ).fst
    · simp [hx, Msg.isTrue]
    · have ih := eval_foldr_base_congr E b₁ b₂ x ν inp ρ j₀ hb l (by
        rcases h with h | h
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inr (h ▸ hx)
          · exact Or.inl h
        · exact Or.inr h)
      simp [hx, Msg.isTrue, ih]

/-- The guard chain over a list is its base when at each session of the list whose ciphertext
the input is, the key of the session is the base. -/
theorem eval_foldr_of_snd {V : Type} (E : Fin m → STm N F V) (b x : STm N F V)
    (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    ∀ l : List (Fin m), (∀ j ∈ l, x.eval ν inp ρ = ((E j).eval ν inp ρ).fst →
        ((E j).eval ν inp ρ).snd = b.eval ν inp ρ) →
      (l.foldr (fun j t => .ite (.eq x (.fst (E j))) (.snd (E j)) t) b).eval ν inp ρ =
        b.eval ν inp ρ
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.foldr_cons, STm.eval]
    by_cases hx : x.eval ν inp ρ = ((E j).eval ν inp ρ).fst
    · simp [hx, Msg.isTrue, h j List.mem_cons_self hx]
    · simp [hx, Msg.isTrue,
        eval_foldr_of_snd E b x ν inp ρ l fun j' hj' => h j' (List.mem_cons_of_mem _ hj')]

/-- The ciphertext of a challenge pair is the ciphertext of the real pair. -/
theorem KcmSpot.eval_fst_chT (d : KcmSpot N F m) (sel : Fin m → Bool) (j : Fin m)
    (ν : NameVal N) (inp : SqMsg F) (ρ : Empty → SqMsg F) :
    ((d.chT sel j).eval ν inp ρ).fst = ((d.spot j).encT.eval ν inp ρ).fst := by
  unfold KcmSpot.chT
  cases sel j <;> simp [KccSpot.idealT, STm.eval, Msg.fst]

/-- The guard chain with base `hdec(ct, sk[isk])` and with base the refusing decapsulation of
the session `j₀` have equal values. -/
theorem KcmSpot.eval_holeT_decT (d : KcmSpot N F m) (P : KcPost N F m) (sel : Fin m → Bool)
    (j₀ : Fin m) (x : KcHole m) (ν : NameVal N) (inp : SqMsg F) :
    (d.holeT P sel (fun x => .hash d.hdec x (.name d.sk d.isk)) x).eval ν inp Empty.elim =
      (d.holeT P sel (fun x => (d.spot j₀).decT x) x).eval ν inp Empty.elim := by
  cases x with
  | pk => rfl
  | ch j => rfl
  | dk =>
    refine eval_foldr_base_congr _ _ _ _ ν inp Empty.elim j₀ (fun hne => ?_) _
      (Or.inl (List.mem_finRange j₀))
    rw [d.eval_fst_chT] at hne
    simp [KccSpot.decT, STm.eval, Msg.isTrue, hne]

/-! ## The simulator -/

section Sim

variable {PK C K : Type} (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : K → SqMsg F)
  (decMsg : Option K → SqMsg F) (P : KcPost N F m) (d : KcmSpot N F m) (n : ℕ)

/-- The call of `pk`. -/
abbrev kcpPkD : DTm (kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) (kcpActs m n) :=
  .call KccOrc.pk () Fin.elim0

/-- The challenge pair of the session `j` in the simulator of the step at the session `j₀`: the
call of `encap` at `j₀`, and at another session the pair of the selection `sel` computed from the
call of `pk` and the names of the session. -/
def kcpChD (j₀ : Fin m) (sel : Fin m → Bool) (j : Fin m) :
    DTm (kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) (kcpActs m n) :=
  if j = j₀ then .call KccOrc.encap () Fin.elim0
  else if sel j then .hash d.hencap (kcpPkD pkMsg cMsg kMsg decMsg n) (.name d.r (d.ir j))
  else .pair (.fst (.hash d.hencap (kcpPkD pkMsg cMsg kMsg decMsg n) (.name d.r (d.ir j))))
    (.fn d.femb (.name d.kk (d.ik j)))

/-- The KEM ciphertext of a decapsulation as a simulator term. -/
abbrev kcpCtD : DTm (kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) (kcpActs m n) :=
  P.ct.toDTm Empty.elim

/-- The simulator terms of the holes in the step at the session `j₀`: the call of `pk`, the
challenge pairs `kcpChD` and the guard chain over them with base the call of `dec` at the
KEM ciphertext. -/
def kcpHoleD (j₀ : Fin m) (sel : Fin m → Bool) :
    KcHole m → DTm (kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) (kcpActs m n)
  | .pk => kcpPkD pkMsg cMsg kMsg decMsg n
  | .ch j => kcpChD pkMsg cMsg kMsg decMsg d n j₀ sel j
  | .dk => kcDchD (kcpChD pkMsg cMsg kMsg decMsg d n j₀ sel)
      (.call KccOrc.dec () fun _ => kcpCtD pkMsg cMsg kMsg decMsg P n)
      (kcpCtD pkMsg cMsg kMsg decMsg P n)

/-- **The simulator of the step at the session `j₀`** of the hybrid at the selection `sel`: the
contexts of `P` over the simulator terms `kcpHoleD` of the holes. -/
def kcpSim (j₀ : Fin m) (sel : Fin m → Bool) :
    SimProto (kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) (kcpActs m n) where
  cond a := match a with
    | .dec => fun _ => P.decC.toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)
    | _ => fun _ => .bool true
  out a := match a with
    | .pub => fun _ => P.pubO.toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)
    | .encap => fun j => (P.encO j).toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)
    | .dec => fun _ => P.decO.toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)
  dep _ _ _ _ := false

end Sim

/-! ## The deductions of the simulator -/

/-- The protocol term of the raw form of a guard chain of simulator terms is the guard chain of
the protocol terms. -/
theorem proj_toRaw_foldr {I : GameIface N F} {A : ActSig} (X : SqExt N F)
    (S : EquivSide (I.toRaw X)) (E : Fin m → DTm I A) (b x : DTm I A) {V : Type}
    (env : List (STm N F V)) (l : List (Fin m)) :
    ((l.foldr (fun j t => DTm.ite (.eq x (.fst (E j))) (.snd (E j)) t) b).toRaw X).proj S env =
      l.foldr (fun j t => STm.ite (.eq ((x.toRaw X).proj S env)
          (.fst (((E j).toRaw X).proj S env)))
        (.snd (((E j).toRaw X).proj S env)) t) ((b.toRaw X).proj S env) := by
  induction l <;> simp_all [DTm.toRaw, DTm.proj]

/-- The raw form of a guard chain of simulator terms without `prev` has no `prev` node. -/
theorem prevFree_toRaw_foldr {I : GameIface N F} {A : ActSig} (X : SqExt N F)
    (E : Fin m → DTm I A) (b x : DTm I A) (hE : ∀ j, ((E j).toRaw X).PrevFree)
    (hb : (b.toRaw X).PrevFree) (hx : (x.toRaw X).PrevFree) (l : List (Fin m)) :
    ((l.foldr (fun j t => DTm.ite (.eq x (.fst (E j))) (.snd (E j)) t) b).toRaw X).PrevFree := by
  induction l <;> simp_all [DTm.toRaw, DTm.PrevFree]

/-- The raw form of a guard chain of simulator terms that sample no name of the side samples
none. -/
theorem simNames_toRaw_foldr {I : GameIface N F} {A : ActSig} (X : SqExt N F)
    (S : EquivSide (I.toRaw X)) (E : Fin m → DTm I A) (b x : DTm I A)
    (hE : ∀ j, ((E j).toRaw X).SimNames S) (hb : (b.toRaw X).SimNames S)
    (hx : (x.toRaw X).SimNames S) (l : List (Fin m)) :
    ((l.foldr (fun j t => DTm.ite (.eq x (.fst (E j))) (.snd (E j)) t) b).toRaw X).SimNames S := by
  induction l <;> simp_all [DTm.toRaw, DTm.SimNames]

section Deduce

variable {PK C K : Type} (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : K → SqMsg F)
  (decMsg : Option K → SqMsg F) (P : KcPost N F m) (d : KcmSpot N F m) (n : ℕ)
  (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk)

/-- No name of the side of the session `j₀` occurs in a term that avoids the shapes. -/
theorem KcmSpot.owns_of_avoidsT {V : Type} (t : STm N F V) (ht : d.AvoidsT t) (j₀ : Fin m)
    (real : Bool) (q : ℕ) (s : N.Sym) (i : N.Idx s) (hs : t.occurs s i = true) :
    (kccSide (d.spot j₀) hsr hsk hrk real q).lens.owns s i = false := by
  change decide (_ ∈ (d.spot j₀).names) = false
  simp only [KccSpot.names, KcmSpot.spot, List.mem_cons, List.mem_nil_iff, or_false,
    decide_eq_false_iff_not]
  rintro (h | h | h) <;> cases h
  · simp [ht.1] at hs
  · simp [(ht.2 j₀).1] at hs
  · simp [(ht.2 j₀).2] at hs

/-- The protocol term of a challenge pair of the simulator is the challenge pair at the
selection with the session `j₀` set to the side. -/
theorem proj_kcpChD (j₀ : Fin m) (sel : Fin m → Bool) (real : Bool) (q : ℕ) (j : Fin m) :
    ((kcpChD pkMsg cMsg kMsg decMsg d n j₀ sel j).toRaw SqExt.none).proj
        (kccSide (d.spot j₀) hsr hsk hrk real q) [] =
      d.chT (Function.update sel j₀ real) j := by
  unfold kcpChD KcmSpot.chT
  by_cases hj : j = j₀
  · subst hj
    cases real <;> simp <;> rfl
  · rw [Function.update_of_ne hj]
    cases sel j <;> simp [hj] <;> rfl

/-- The protocol terms of the holes of the simulator are the holes of the protocol at the
selection with the session `j₀` set to the side, with the guard chain of base the refusing
decapsulation of the session `j₀`. -/
theorem proj_kcpHoleD (j₀ : Fin m) (sel : Fin m → Bool) (real : Bool) (q : ℕ) (x : KcHole m) :
    ((kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel x).toRaw SqExt.none).proj
        (kccSide (d.spot j₀) hsr hsk hrk real q) [] =
      d.holeT P (Function.update sel j₀ real) (fun x => (d.spot j₀).decT x) x := by
  cases x with
  | pk => rfl
  | ch j => exact proj_kcpChD pkMsg cMsg kMsg decMsg d n hsr hsk hrk j₀ sel real q j
  | dk =>
    have hct : ((kcpCtD pkMsg cMsg kMsg decMsg P n).toRaw SqExt.none).proj
        (kccSide (d.spot j₀) hsr hsk hrk real q) [] = P.ct := by
      rw [kcpCtD, STm.toRaw_toDTm, STm.proj_toDTm, STm.bind_empty, STm.bind_elim_self]
    simp only [kcpHoleD, kcDchD, KcmSpot.holeT, kcDch]
    refine (proj_toRaw_foldr (I := kccIface (N := N) (F := F) pkMsg cMsg kMsg decMsg) SqExt.none
      (kccSide (d.spot j₀) hsr hsk hrk real q) _ _ _ [] _).trans ?_
    simp only [hct, proj_kcpChD pkMsg cMsg kMsg decMsg d n hsr hsk hrk j₀ sel real q]
    congr 1
    rw [← hct]
    rfl

/-- The raw forms of the simulator terms of the holes have no `prev` node. -/
theorem prevFree_kcpHoleD (j₀ : Fin m) (sel : Fin m → Bool) (x : KcHole m) :
    ((kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel x).toRaw SqExt.none).PrevFree := by
  have hch : ∀ j, ((kcpChD pkMsg cMsg kMsg decMsg d n j₀ sel j).toRaw SqExt.none).PrevFree := by
    intro j
    unfold kcpChD
    split_ifs <;> simp [DTm.toRaw, DTm.PrevFree]
  have hct : ((kcpCtD pkMsg cMsg kMsg decMsg P n).toRaw SqExt.none).PrevFree := by
    rw [kcpCtD, STm.toRaw_toDTm]
    exact STm.prevFree_toDTm _ (fun x => x.elim) _
  cases x with
  | pk => exact fun j => j.elim0
  | ch j => exact hch j
  | dk =>
    exact prevFree_toRaw_foldr SqExt.none _
      (.call KccOrc.dec () fun _ => kcpCtD pkMsg cMsg kMsg decMsg P n) _ hch (fun _ => hct) hct _

/-- The raw forms of the simulator terms of the holes sample no name of the side of the
session `j₀`. -/
theorem simNames_kcpHoleD (hct : d.AvoidsT P.ct) (j₀ : Fin m) (sel : Fin m → Bool)
    (real : Bool) (q : ℕ) (x : KcHole m) :
    ((kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel x).toRaw SqExt.none).SimNames
      (kccSide (d.spot j₀) hsr hsk hrk real q) := by
  have hch : ∀ j, ((kcpChD pkMsg cMsg kMsg decMsg d n j₀ sel j).toRaw SqExt.none).SimNames
      (kccSide (d.spot j₀) hsr hsk hrk real q) := by
    intro j
    unfold kcpChD
    split_ifs with hj
    · simp [DTm.toRaw, DTm.SimNames]
    all_goals
      have hr : (kccSide (d.spot j₀) hsr hsk hrk real q).lens.owns d.r (d.ir j) = false := by
        change decide (_ ∈ (d.spot j₀).names) = false
        simp [KccSpot.names, hsr.symm, hrk, d.ir_inj.ne hj]
      have hk : (kccSide (d.spot j₀) hsr hsk hrk real q).lens.owns d.kk (d.ik j) = false := by
        change decide (_ ∈ (d.spot j₀).names) = false
        simp [KccSpot.names, hsk.symm, hrk.symm, d.ik_inj.ne hj]
    · exact ⟨fun j => j.elim0, hr⟩
    · exact ⟨⟨fun j => j.elim0, hr⟩, hk⟩
  have hctD : ((kcpCtD pkMsg cMsg kMsg decMsg P n).toRaw SqExt.none).SimNames
      (kccSide (d.spot j₀) hsr hsk hrk real q) := by
    rw [kcpCtD, STm.toRaw_toDTm]
    exact STm.simNames_toDTm _ _ (fun x => x.elim) _
      (d.owns_of_avoidsT hsr hsk hrk _ hct j₀ real q)
  cases x with
  | pk => exact fun j => j.elim0
  | ch j => exact hch j
  | dk =>
    exact simNames_toRaw_foldr SqExt.none _ _
      (.call KccOrc.dec () fun _ => kcpCtD pkMsg cMsg kMsg decMsg P n) _ hch (fun _ => hctD)
      hctD _

/-- **The raw form of the simulator of the step at `j₀` deduces the protocol** at the selection
`sel` with the session `j₀` set to the side `real`, with the guard chain of base the refusing
decapsulation of the session `j₀`, against the side `real` of the single-challenge equivalence
at the session `j₀` at a call bound of at least its budget. -/
theorem kcpSim_deduces (hP : P.Avoids d) (j₀ : Fin m) (sel : Fin m → Bool) (real : Bool)
    (q : ℕ) (hq : (kcpSim pkMsg cMsg kMsg decMsg P d n j₀ sel).budget ≤ q) :
    ∃ Inv, ((kcpSim pkMsg cMsg kMsg decMsg P d n j₀ sel).toRaw SqExt.none).Deduces
      (kccSide (d.spot j₀) hsr hsk hrk real q)
      (kcpProtoB P d (Function.update sel j₀ real) (fun x => (d.spot j₀).decT x) n) Inv := by
  have hproj : ∀ t : STm N F (KcHole m),
      ((t.toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)).toRaw SqExt.none).proj
        (kccSide (d.spot j₀) hsr hsk hrk real q) [] =
        t.bind (d.holeT P (Function.update sel j₀ real) fun x => (d.spot j₀).decT x) := by
    intro t
    rw [STm.toRaw_toDTm, STm.proj_toDTm]
    congr 1
    funext x
    exact proj_kcpHoleD pkMsg cMsg kMsg decMsg P d n hsr hsk hrk j₀ sel real q x
  have hpf : ∀ t : STm N F (KcHole m),
      ((t.toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)).toRaw SqExt.none).PrevFree := by
    intro t
    rw [STm.toRaw_toDTm]
    exact STm.prevFree_toDTm _ (prevFree_kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel) t
  have hsn : ∀ t : STm N F (KcHole m), d.AvoidsT t →
      ((t.toDTm (kcpHoleD pkMsg cMsg kMsg decMsg P d n j₀ sel)).toRaw SqExt.none).SimNames
        (kccSide (d.spot j₀) hsr hsk hrk real q) := by
    intro t ht
    rw [STm.toRaw_toDTm]
    exact STm.simNames_toDTm _ _
      (simNames_kcpHoleD pkMsg cMsg kMsg decMsg P d n hsr hsk hrk hP.2.2.1 j₀ sel real q) t
      (d.owns_of_avoidsT hsr hsk hrk t ht j₀ real q)
  refine ⟨_, SimProto.deduces_of_proj_budget (kccSpec (d.spot j₀) hsr hsk hrk real q)
    (fun _ => q) (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True)
    (fun _ => (SimProto.budget_toRaw _ _).trans_le hq) ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, hpf _⟩
    · exact ⟨trivial, hpf _⟩
    · exact ⟨hpf _, hpf _⟩
  · intro a i
    cases a
    · rfl
    · rfl
    · exact hproj _
  · intro a i
    cases a
    · exact hproj _
    · exact hproj _
    · exact hproj _
  · intro a i
    cases a
    · exact ⟨trivial, hsn _ hP.1⟩
    · exact ⟨trivial, hsn _ (hP.2.1 i)⟩
    · exact ⟨hsn _ hP.2.2.2.1, hsn _ hP.2.2.2.2⟩
  · intro ν h e _ _
    exact SimProto.stepPreP_of_forall _ _ _ (fun _ _ _ _ _ => ⟨trivial, rfl⟩) ν h e

end Deduce

/-! ## The rule -/

section Rule

variable {PK SK C : Type} [DecidableEq C] (P : KcPost N F m) (d : KcmSpot N F m)
  (hsr : d.sk ≠ d.r) (hsk : d.sk ≠ d.kk) (hrk : d.r ≠ d.kk) (hP : P.Avoids d)
  (S : KEM.Games.Scheme PK SK (N.Val d.kk) C) (kg : N.Val d.sk → PK × SK)
  (ec : PK → N.Val d.r → N.Val d.kk × C)
  (pkMsg : PK → SqMsg F) (cMsg : C → SqMsg F) (kMsg : N.Val d.kk → SqMsg F)
  (decMsg : Option (N.Val d.kk) → SqMsg F) (cDec : SqMsg F → Option C)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hencap : ∀ pk w, F.hash d.hencap (pkMsg pk) (.name d.r w) =
    .pair (cMsg (ec pk w).2) (kMsg (ec pk w).1))
  (hemb : ∀ w, F.fn d.femb (.name d.kk w) = kMsg w)
  (hdec : ∀ v x, F.hash d.hdec x (.name d.sk v) = decMsg ((cDec x).bind (S.decaps (kg v).2)))
  (hrej : decMsg none = .bool false) (hcDec : ∀ x c, cDec x = some c ↔ x = cMsg c)
  (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
  (henc : ∀ pk, S.encaps pk = (PMF.uniformFintype (N.Val d.r)).map (ec pk)) (n : ℕ)

include hsr hsk hrk hP hpk hencap hemb hdec hrej hcDec hkg henc in
/-- **A step of the hybrid.** The hybrid `i` realizes the hybrid `i + 1`, with bound at the
environment `Z` the IND-CCA advantage of core of the reduction `kemCcaRed` run on the reduction
of `Z` against the simulator of the step at the session `i`. -/
theorem kcpProto_step (i : ℕ) (hi : i < m) :
    Indist (kcpProto P d (hybSelK i) n).sys (kcpProto P d (hybSelK (i + 1)) n).sys fun _ Z =>
      KEM.Games.indccaAdvantage S (kemCcaRed cDec
        (kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).budget
        ((kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := kcpSim_deduces pkMsg cMsg kMsg decMsg P d n hsr hsk hrk hP ⟨i, hi⟩
    (hybSelK i) true _ le_rfl
  obtain ⟨_, hR⟩ := kcpSim_deduces pkMsg cMsg kMsg decMsg P d n hsr hsk hrk hP ⟨i, hi⟩
    (hybSelK i) false _ le_rfl
  have h := crypto_rule (kccEquiv (d.spot ⟨i, hi⟩) hsr hsk hrk
    (kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).budget) _ _ _ hL hR
  have hc : ∀ (o : KccOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((kccRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) KccOrc.arity
      (⟨o, ix⟩ : (_ : KccOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) KccOrc.arity
      ((⟨o, ix⟩ : (_ : KccOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  have hstep : Indist
      (kcpProtoB P d (Function.update (hybSelK i) ⟨i, hi⟩ true)
        (fun x => (d.spot ⟨i, hi⟩).decT x) n).sys
      (kcpProtoB P d (Function.update (hybSelK i) ⟨i, hi⟩ false)
        (fun x => (d.spot ⟨i, hi⟩).decT x) n).sys fun _ Z =>
      KEM.Games.indccaAdvantage S (kemCcaRed cDec
        (kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).budget
        ((kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).oprot.reduction Z)) := by
    intro ζ
    refine DistC.mono (h ζ) fun Z => le_of_eq ((kccEquiv_adv (d.spot ⟨i, hi⟩) hsr hsk hrk S kg
      ec pkMsg cMsg kMsg decMsg cDec hpk hencap hemb hdec hrej hcDec hkg henc _ _
      (((kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).toRaw
        SqExt.none).isQueryBoundBy_reduction_zero _ hc Z)
      (by
        have hb := ((kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).toRaw
          SqExt.none).isQueryBound_reduction_budget Z
        rwa [SimProto.budget_toRaw] at hb)).trans ?_)
    exact congrArg (fun B => KEM.Games.indccaAdvantage S (kemCcaRed cDec _ B))
      (SimProto.reduction_toRaw SqExt.none
        (kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)) Z).symm
  rw [hybSelK_update_self, hybSelK_update_succ] at hstep
  have h0 := kcpProtoH_indist_of_eval P
    (fun x ν inp => d.eval_holeT_decT P (hybSelK i) ⟨i, hi⟩ x ν inp) n
  have h1 := kcpProtoH_indist_of_eval P
    (fun x ν inp => (d.eval_holeT_decT P (hybSelK (i + 1)) ⟨i, hi⟩ x ν inp).symm) n
  exact fun ζ => (((h0.trans hstep).trans h1) ζ).mono fun Z => by simp

include hsr hsk hrk hP hpk hencap hemb hdec hrej hcDec hkg henc in
/-- **The `m`-session KEM IND-CCA rule with post-processed decapsulation.** The protocol with
the real challenges of all `m` sessions realizes the protocol with their ideal challenges, the
decapsulation of each the guard chain over the sessions with base `hdec(ct, sk[isk])`, with bound
at the environment `Z` the sum over the sessions `j` of the IND-CCA advantage of core of the
reduction `kemCcaRed` run on the reduction of `Z` against the simulator of the step at `j`, when
the key generation of `S` is `kg` of a uniform seed and its encapsulation `ec` of uniform
coins. -/
theorem kcpProto_kemCca :
    Indist (kcpProto P d (fun _ => true) n).sys (kcpProto P d (fun _ => false) n).sys fun _ Z =>
      ∑ j : Fin m, KEM.Games.indccaAdvantage S (kemCcaRed cDec
        (kcpSim pkMsg cMsg kMsg decMsg P d n j (hybSelK j.val)).budget
        ((kcpSim pkMsg cMsg kMsg decMsg P d n j (hybSelK j.val)).oprot.reduction Z)) := by
  have h := Realizes.hybrid (fun i => (kcpProto P d (hybSelK i) n).sys)
    (fun i _ Z => if hi : i < m then KEM.Games.indccaAdvantage S (kemCcaRed cDec
        (kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).budget
        ((kcpSim pkMsg cMsg kMsg decMsg P d n ⟨i, hi⟩ (hybSelK i)).oprot.reduction Z)) else 0) m
    (fun i hi => by
      simpa only [hi, dite_true] using kcpProto_step P d hsr hsk hrk hP S kg ec pkMsg cMsg kMsg
        decMsg cDec hpk hencap hemb hdec hrej hcDec hkg henc n i hi)
  beta_reduce at h
  rw [hybSelK_zero, hybSelK_self] at h
  refine fun ζ => (h ζ).mono fun Z => le_of_eq ?_
  grind [Finset.sum_range]

omit [DecidableEq C] in
include hpk hencap hdec hcDec in
/-- **The guard under perfect correctness.** When decapsulation of every encapsulation returns
its key, the real protocol whose decapsulated key is `hdec(ct, sk[isk])` realizes the real
protocol with the guard chain over the sessions at distance `0`. -/
theorem kcpProtoU_guard
    (hcorr : ∀ v w, S.decaps (kg v).2 (ec (kg v).1 w).2 = some (ec (kg v).1 w).1)
    (hsome : ∀ k, decMsg (some k) = kMsg k) :
    Indist (kcpProtoU P d n).sys (kcpProto P d (fun _ => true) n).sys fun _ _ => 0 := by
  refine kcpProtoH_indist_of_eval P (fun x ν inp => ?_) n
  cases x with
  | pk => rfl
  | ch j => rfl
  | dk =>
    simp only [KcmSpot.holeU, KcmSpot.holeT, kcDch]
    refine (eval_foldr_of_snd _ _ _ ν inp Empty.elim _ fun j _ hx => ?_).symm
    simp only [KcmSpot.chT, ite_true, KccSpot.encT, KccSpot.pkT, STm.eval, KcmSpot.spot, hpk,
      hencap, Msg.fst, Msg.snd] at hx ⊢
    rw [hdec, hx, (hcDec _ _).2 rfl]
    simp [hcorr, hsome]

end Rule

end CatCrypt.Crypto.SquirrelLogic

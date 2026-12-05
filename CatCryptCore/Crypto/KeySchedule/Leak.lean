/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Modular

/-!
# Compromise closure on a key-derivation graph

A scenario is a set `S` of revealed names of a key-derivation graph. `KDGraph.known S` is the
least set of names that contains `S` and is closed under the derivation flows (Singh, Ginesin,
Gancher, Parno, ePrint 2026/3014, §4, Fig. 4: the knowledge set `K(S)`). The instance
`KDInst.leak I S` makes the names of `S` readable and removes the closure from the keying names
of the proof; `taint` reports a key read at a name of a set as dishonest.

## Main definitions

* `KDGraph.flow`, `KDGraph.known`, `KDGraph.Known` — the flows, the closure, and the closure as
  Horn clauses.
* `KDGraph.hClean`, `KDGraph.hKnown`, `KDInst.wfH` — handles with a clean keying path, handles
  computed from revealed keys, and well-formed handles.
* `taint`, `KDInst.rev`, `KDInst.leak` — the taint of a set of names and the instance of a
  scenario.
* `RN`, `rGraph`, `stateLeak`, `laterLeak` — a ratchet graph of four epochs and its state
  compromise.

## Main results

* `KDGraph.known_iff` — the computed closure is the closure of the Horn clauses.
* `KDGraph.known_mono`, `KDGraph.known_idem` — monotonicity and idempotence of the closure.
* `hKnown_of_known` — a well-formed handle at a name of the closure is computed from revealed
  keys.
* `cfgIdeal_leak_I` — the last configuration samples the children of every keying name outside
  the closure.
* windows of the ratchet by evaluation (forward secrecy and post-compromise security).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource stopAt)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}

/-! ## The closure of a revealed set -/

/-- **The flow into a name** (ePrint 2026/3014 Fig. 4): the name is computed from the names of
`K`. A constant is public; a base name and a source have no flow; a name extracted under one
keying parent follows that parent (the other parent is a constant handle); a name extracted by a
source follows its salt and its source together; an expanded name follows its parent. -/
def KDGraph.flow (G : KDGraph N L) (K : N → Bool) (n : N) : Bool :=
  match G.kind n with
  | .base => false
  | .source => false
  | .const => true
  | .xtr s _ .salt => K s
  | .xtr _ i .ikm => K i
  | .xtr s i .src => K s && K i
  | .xpd p => K p
  | .mac p => K p

/-- One round of the closure: the revealed names and the names with a flow from `K`. -/
def KDGraph.knownStep [Fintype N] [DecidableEq N] (G : KDGraph N L) (S : N → Bool)
    (K : Finset N) : Finset N :=
  Finset.univ.filter fun n => S n || G.flow (fun m => decide (m ∈ K)) n

/-- The closure as a finite set: `card N` rounds from the empty set. -/
def KDGraph.knownF [Fintype N] [DecidableEq N] (G : KDGraph N L) (S : N → Bool) : Finset N :=
  (G.knownStep S)^[Fintype.card N] ∅

/-- **The closure of the revealed set `S`**: the names computed from keys of names of `S`. -/
def KDGraph.known [Fintype N] [DecidableEq N] (G : KDGraph N L) (S : N → Bool) (n : N) : Bool :=
  decide (n ∈ G.knownF S)

/-- **The closure as Horn clauses** (ePrint 2026/3014 Fig. 4). -/
inductive KDGraph.Known (G : KDGraph N L) (S : N → Bool) : N → Prop where
  /-- A revealed name. -/
  | stolen (n : N) : S n = true → KDGraph.Known G S n
  /-- A name with a flow from known names. -/
  | flow (n : N) (K : N → Bool) : (∀ m, K m = true → KDGraph.Known G S m) →
      G.flow K n = true → KDGraph.Known G S n

/-- The clauses are monotone in the revealed set. -/
theorem KDGraph.Known.mono (G : KDGraph N L) {S S' : N → Bool}
    (h : ∀ n, S n = true → S' n = true) {n : N} (hn : G.Known S n) : G.Known S' n := by
  induction hn with
  | stolen n hs => exact .stolen n (h n hs)
  | flow n K _ hf ih => exact .flow n K ih hf

/-- The flow is monotone in the set of known names. -/
theorem KDGraph.flow_mono (G : KDGraph N L) {K K' : N → Bool}
    (h : ∀ m, K m = true → K' m = true) (n : N) (hf : G.flow K n = true) :
    G.flow K' n = true := by
  unfold KDGraph.flow at hf ⊢
  cases hk : G.kind n with
  | xtr s i k => cases k <;> simp_all
  | _ => simp_all

section Closure

variable [Fintype N] [DecidableEq N]

/-- One round of the closure is monotone. -/
theorem KDGraph.knownStep_mono (G : KDGraph N L) (S : N → Bool) {K K' : Finset N}
    (h : K ⊆ K') : G.knownStep S K ⊆ G.knownStep S K' := by
  intro n hn
  simp only [KDGraph.knownStep, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true] at hn ⊢
  rcases hn with hn | hn
  · exact Or.inl hn
  · exact Or.inr (G.flow_mono (fun m hm => by simpa using h (by simpa using hm)) n hn)

/-- The iterates of the round from `∅` increase. -/
theorem KDGraph.iter_subset_succ (G : KDGraph N L) (S : N → Bool) (k : ℕ) :
    (G.knownStep S)^[k] ∅ ⊆ (G.knownStep S)^[k + 1] ∅ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' (G.knownStep S) k, Function.iterate_succ_apply'
      (G.knownStep S) (k + 1)]
    exact G.knownStep_mono S ih

/-- The iterates are stationary or strictly gain an element at every round. -/
theorem KDGraph.iter_stable (G : KDGraph N L) (S : N → Bool) (k : ℕ) :
    (G.knownStep S)^[k] ∅ = (G.knownStep S)^[k + 1] ∅ ∨
      k + 1 ≤ ((G.knownStep S)^[k + 1] ∅).card := by
  induction k with
  | zero =>
    by_cases h : (G.knownStep S)^[1] ∅ = ∅
    · exact Or.inl h.symm
    · right
      simpa using Finset.nonempty_iff_ne_empty.2 h |>.card_pos
  | succ k ih =>
    by_cases he : (G.knownStep S)^[k + 1] ∅ = (G.knownStep S)^[k + 2] ∅
    · exact Or.inl he
    · right
      have hss : (G.knownStep S)^[k + 1] ∅ ⊂ (G.knownStep S)^[k + 2] ∅ :=
        Finset.ssubset_iff_subset_ne.2 ⟨G.iter_subset_succ S (k + 1), he⟩
      have hlt := Finset.card_lt_card hss
      rcases ih with h | h
      · exfalso
        apply he
        rw [Function.iterate_succ_apply' (G.knownStep S) (k + 1), ← h,
          ← Function.iterate_succ_apply' (G.knownStep S) k]
        exact h
      · grind

/-- The computed closure is a fixed point of the round. -/
theorem KDGraph.knownStep_knownF (G : KDGraph N L) (S : N → Bool) :
    G.knownStep S (G.knownF S) = G.knownF S := by
  rcases G.iter_stable S (Fintype.card N) with h | h
  · unfold KDGraph.knownF
    rw [Function.iterate_succ_apply'] at h
    exact h.symm
  · have := Finset.card_le_univ ((G.knownStep S)^[Fintype.card N + 1] ∅)
    omega

/-- **The computed closure is the least set closed under the clauses.** -/
theorem KDGraph.known_iff (G : KDGraph N L) (S : N → Bool) (n : N) :
    G.known S n = true ↔ G.Known S n := by
  have hF := G.knownStep_knownF S
  constructor
  · intro hn
    have key : ∀ k, ∀ m ∈ (G.knownStep S)^[k] ∅, G.Known S m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro m hm
        rw [Function.iterate_succ_apply'] at hm
        simp only [KDGraph.knownStep, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.or_eq_true] at hm
        rcases hm with hs | hf
        · exact .stolen m hs
        · exact .flow m _ (fun x hx => ih x (by simpa using hx)) hf
    exact key (Fintype.card N) n (of_decide_eq_true hn)
  · intro hn
    induction hn with
    | stolen n hs =>
      have : n ∈ G.knownStep S (G.knownF S) := by simp [KDGraph.knownStep, hs]
      rw [hF] at this
      simpa [KDGraph.known] using this
    | flow n K _ hf ih =>
      have : n ∈ G.knownStep S (G.knownF S) := by
        simp only [KDGraph.knownStep, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.or_eq_true]
        exact Or.inr (G.flow_mono (fun m hm => by simpa [KDGraph.known] using ih m hm) n hf)
      rw [hF] at this
      simpa [KDGraph.known] using this

/-- A revealed name is known. -/
theorem KDGraph.subset_known (G : KDGraph N L) (S : N → Bool) (n : N) (h : S n = true) :
    G.known S n = true :=
  (G.known_iff S n).2 (.stolen n h)

/-- The closure is closed under the flows. -/
theorem KDGraph.known_closed (G : KDGraph N L) (S : N → Bool) (n : N)
    (h : G.flow (G.known S) n = true) : G.known S n = true :=
  (G.known_iff S n).2 (.flow n (G.known S) (fun m hm => (G.known_iff S m).1 hm) h)

/-- **Monotonicity** (ePrint 2026/3014 §4.3): a larger scenario knows more. A `□` query is
decided at the greatest scenario and a `◇` query at the least. -/
theorem KDGraph.known_mono (G : KDGraph N L) {S S' : N → Bool}
    (h : ∀ n, S n = true → S' n = true) (n : N) (hn : G.known S n = true) :
    G.known S' n = true :=
  (G.known_iff S' n).2 (((G.known_iff S n).1 hn).mono G h)

/-- **Idempotence**: revealing the closure reveals nothing more. -/
theorem KDGraph.known_idem (G : KDGraph N L) (S : N → Bool) (n : N)
    (hn : G.known (G.known S) n = true) : G.known S n = true := by
  have h := (G.known_iff (G.known S) n).1 hn
  clear hn
  induction h with
  | stolen n hs => exact hs
  | flow n K _ hf ih =>
    refine (G.known_iff S n).2 (.flow n K (fun m hm => (G.known_iff S m).1 (ih m hm)) hf)

/-- A known name is revealed or has a flow from known names. -/
theorem KDGraph.known_cases (G : KDGraph N L) (S : N → Bool) (n : N)
    (h : G.known S n = true) : S n = true ∨ G.flow (G.known S) n = true := by
  cases (G.known_iff S n).1 h with
  | stolen _ hs => exact Or.inl hs
  | flow _ K hK hf =>
    exact Or.inr (G.flow_mono (fun m hm => (G.known_iff S m).2 (hK m hm)) n hf)

end Closure

/-! ## Honesty of handles under a tainted set -/

/-- **A handle whose keying path avoids `K`**: no key read by the layer on the way to the handle
is a key of a name of `K`. A name extracted by a source has two keying parents and carries no
condition. -/
def KDGraph.hClean (G : KDGraph N L) (K : N → Bool) : GH N SH A → Bool
  | .xtr n h₁ h₂ =>
    match G.kind n with
    | .xtr _ _ .salt => !K h₁.name && G.hClean K h₁
    | .xtr _ _ .ikm => !K h₂.name && G.hClean K h₂
    | _ => true
  | .xpd n h _ =>
    match G.kind n with
    | .xpd _ => !K h.name && G.hClean K h
    | .mac _ => !K h.name && G.hClean K h
    | _ => true
  | _ => true

/-- **A handle computed from revealed keys**: the handle is at a revealed name, or a constant,
or its keying parents are computed from revealed keys. -/
def KDGraph.hKnown (G : KDGraph N L) (S : N → Bool) : GH N SH A → Bool
  | .const _ => true
  | .base n _ => S n
  | .src n _ => S n
  | .xtr n h₁ h₂ =>
    S n ||
      match G.kind n with
      | .xtr _ _ .salt => G.hKnown S h₁
      | .xtr _ _ .ikm => G.hKnown S h₂
      | .xtr _ _ .src => G.hKnown S h₁ && G.hKnown S h₂
      | _ => false
  | .xpd n h _ => S n || G.hKnown S h

/-- An expanded handle with a clean path has a parent outside the tainted set. -/
theorem KDGraph.hClean_xpd (G : KDGraph N L) (K : N → Bool) (n p : N) (h : GH N SH A) (a : A)
    (hk : G.kind n = .xpd p) (hc : G.hClean K (.xpd n h a) = true) : K h.name = false := by
  simp_all [KDGraph.hClean]

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

/-- **A well-formed handle without a source step**: the handle that the layer registers from
the handles of its parents (`doXtr`, `doXpd`). -/
def KDInst.wfH (I : KDInst N L SH SQ SA W A Hs Sec) : GH N SH A → Bool
  | .const n => I.G.zeroH n
  | .base n _ => decide (I.G.kind n = .base)
  | .src _ _ => false
  | .xtr n h₁ h₂ =>
    match I.G.kind n with
    | .xtr s i .salt => decide (h₁.name = s) && decide (h₂ = .const i) && I.wfH h₁
    | .xtr s i .ikm => decide (h₁ = .const s) && decide (h₂.name = i) && I.wfH h₂
    | _ => false
  | .xpd n h a =>
    match I.G.kind n with
    | .xpd p => decide (h.name = p) && I.chk n h a && (I.G.lab n).isSome && I.wfH h
    | .mac p => decide (h.name = p) && I.chk n h a && I.wfH h
    | _ => false

/-! ## The game with a revealed set -/

/-- The instance with the names of `T` readable by `GET`. -/
def KDInst.rev (I : KDInst N L SH SQ SA W A Hs Sec) (T : N → Bool) :
    KDInst N L SH SQ SA W A Hs Sec :=
  { I with G := { I.G with out := fun n => I.G.out n || T n } }

/-- The answer with the honesty of a key of a name of `K` cleared. -/
def taintA (K : N → Bool) (a : HA N SH SA A Hs Sec) : HA N SH SA A Hs Sec :=
  match a with
  | ⟨.key n, .key k hon⟩ => ⟨.key n, .key k (hon && !K n)⟩
  | a => a

/-- **The taint of the names `K`**: every query is forwarded, and a key of a name of `K` is
answered as dishonest. Below the layer it makes each key derived from a key of a name of `K`
a dishonest key, which no configuration samples. -/
def taint (K : N → Bool) :
    OProt Unit (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec) where
  init := ()
  step _ q := .query q fun a => .ret ((), taintA K a)

variable [Fintype N]

/-- **The instance of the scenario `S`**: the names of `S` are readable, and the names of the
closure are removed from the keying names of the proof, so that no hop idealises a child of a
known name. -/
def KDInst.leak (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) :
    KDInst N L SH SQ SA W A Hs Sec :=
  { I.rev S with order := I.order.filter fun p => !I.G.known S p }

/-- The taint clears the honesty of a key of a tainted name and keeps every other answer. -/
example (K : N → Bool) (n : N) (k : Sec) :
    taintA (SH := SH) (SA := SA) (A := A) (Hs := Hs) K ⟨.key n, .key k true⟩ =
      ⟨.key n, .key k (!K n)⟩ ∧
    taintA (SH := SH) (SA := SA) (A := A) (Hs := Hs) (Sec := Sec) K (deadA false) =
      deadA false := by
  simp [taintA, deadA]

/-! ## The hop table of the instance of a scenario -/

omit [DecidableEq L] [Fintype N] in
/-- The honesty set of a chain of hops only grows. -/
theorem seqOf_I_mono (G : KDGraph N L) (hs : List (Hop N)) (g₀ : Cfg N) (n : N) (i j : ℕ)
    (hij : i ≤ j) (h : (seqOf G hs g₀ i).I n = true) : (seqOf G hs g₀ j).I n = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    simp only [seqOf]
    cases hx : hs[j]? with
    | none => exact ih
    | some x => cases x <;> simp_all [Hop.apply, Cfg.pat, Cfg.srcI, Cfg.idl]

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **The last configuration samples the children of every keying name outside the closure.** -/
theorem cfgIdeal_leak_I (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) (p n : N)
    (hp : p ∈ I.order) (hk : I.G.known S p = false) (hc : I.G.chld p n = true) :
    (cfgIdeal (I.leak S)).I n = true := by
  have hmem : Hop.prf p ∈ secondHops (I.leak S) := by
    simp only [secondHops, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map]
    refine Or.inl (Or.inr ⟨p, ?_, ?_⟩)
    · simp [KDInst.leak, KDInst.rev, hp, hk]
    · simp
  obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hmem
  have hlt : i < (secondHops (I.leak S)).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hx
    exact absurd hx (by simp)
  have h1 : (seqOf (I.leak S).G (secondHops (I.leak S)) (cfgResalt (I.leak S)) (i + 1)).I n
      = true := by
    have hc' : (I.leak S).G.chld p n = true := hc
    simp only [seqOf, hx, Option.elim, Hop.apply, Cfg.idl, hc', Bool.or_true]
  exact seqOf_I_mono _ _ _ n _ _ hlt h1

/-! ## Tightness: handles computed from revealed keys -/

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A well-formed handle at a name of the closure is computed from revealed keys. -/
theorem hKnown_of_known (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) (h : GH N SH A)
    (hw : I.wfH h = true) (hk : I.G.known S h.name = true) :
    I.G.hKnown S h = true := by
  induction h with
  | const n => simp [KDGraph.hKnown]
  | base n i =>
    rcases I.G.known_cases S n hk with hs | hf
    · simpa [KDGraph.hKnown] using hs
    · simp only [KDInst.wfH, decide_eq_true_eq] at hw
      simp [KDGraph.flow, hw] at hf
  | src n s => simp [KDInst.wfH] at hw
  | xtr n h₁ h₂ ih₁ ih₂ =>
    rcases I.G.known_cases S n hk with hs | hf
    · simp [KDGraph.hKnown, hs]
    · simp only [KDGraph.hKnown, Bool.or_eq_true]
      right
      simp only [KDInst.wfH] at hw
      unfold KDGraph.flow at hf
      rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, _ | _ | _⟩ | p | p <;>
        simp only [hkn] at hw hf ⊢ <;> try simp only [Bool.false_eq_true] at hw
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ih₁ hw.2 (hw.1.1 ▸ hf)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ih₂ hw.2 (hw.1.2 ▸ hf)
  | xpd n h a ih =>
    rcases I.G.known_cases S n hk with hs | hf
    · simp [KDGraph.hKnown, hs]
    · simp only [KDGraph.hKnown, Bool.or_eq_true]
      right
      simp only [KDInst.wfH] at hw
      unfold KDGraph.flow at hf
      rcases hkn : I.G.kind n with _ | _ | _ | ⟨s, i, k⟩ | p | p <;>
        simp only [hkn] at hw hf ⊢ <;> try simp only [Bool.false_eq_true] at hw
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ih hw.2 (hw.1.1.1 ▸ hf)
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact ih hw.2 (hw.1.1 ▸ hf)

end CatCrypt.Crypto.KeySchedule

/-! ## A ratchet graph of four epochs: windows by evaluation -/

namespace CatCrypt.Crypto.KeySchedule.Ratchet

open CatCrypt.Crypto.KeySchedule

/-- **The names of a ratchet of four epochs** (ePrint 2026/3014 Fig. 5, the Double Ratchet):
the root key before epoch `i`, the Diffie-Hellman value of epoch `i`, the extract of the root
step, the chain key and the message key of epoch `i`. -/
inductive RN where
  /-- The root key before epoch `i`. -/
  | rk (i : Fin 5)
  /-- The Diffie-Hellman value of epoch `i`. -/
  | dh (i : Fin 4)
  /-- The extract of the root step of epoch `i`. -/
  | x (i : Fin 4)
  /-- The chain key of epoch `i`. -/
  | ck (i : Fin 4)
  /-- The message key of epoch `i`. -/
  | mk (i : Fin 4)
  deriving DecidableEq, Fintype

/-- The kinds: the root step extracts from the root key (salt) and the Diffie-Hellman value
(a source); the next root key and the chain key expand the extract; the message key expands
the chain key. -/
def rKind : RN → NodeKind RN
  | .rk i => if h : i.val = 0 then .base else .xpd (.x ⟨i.val - 1, by omega⟩)
  | .dh _ => .source
  | .x i => .xtr (.rk i.castSucc) (.dh i) .src
  | .ck i => .xpd (.x i)
  | .mk i => .xpd (.ck i)

/-- The ratchet graph. The message keys are the outputs. -/
def rGraph : KDGraph RN Bool where
  kind := rKind
  lab
    | .rk _ => some true
    | .ck _ => some false
    | .mk _ => some true
    | _ => none
  out
    | .mk _ => true
    | _ => false
  zeroH _ := false

/-- **The state compromise at epoch `e`**: the root key, the chain keys of the `r` latest
epochs (`r` retained chains), and the Diffie-Hellman values of the epochs `e` and `e + 1` when
`two` (the party's secret key of epoch `e` enters both), of the epoch `e` otherwise. -/
def stateLeak (r : ℕ) (two : Bool) (e : ℕ) : RN → Bool
  | .rk i => i.val == e
  | .dh i => i.val == e || (two && i.val == e + 1)
  | .ck i => decide (i.val ≤ e ∧ e < i.val + r)
  | _ => false

/-- The compromise of every name of the epochs after `e`. -/
def laterLeak (e : ℕ) : RN → Bool
  | .rk i => decide (e + 1 < i.val)
  | .dh i => decide (e < i.val)
  | .x i => decide (e < i.val)
  | .ck i => decide (e < i.val)
  | .mk i => decide (e < i.val)

/-- Forward secrecy: the message key of epoch 1 is outside the closure of every later name. -/
example : rGraph.known (laterLeak 1) (.mk 1) = false := by decide

/-- Tightness of the window: with the root key before epoch 2 revealed as well, and the
Diffie-Hellman value of epoch 1 the adversary's, the message key of epoch 1 is still outside
the closure; with the root key before epoch 1 it is inside. -/
example : rGraph.known (fun n => laterLeak 1 n || n == .rk 1 || n == .dh 1) (.mk 1) = true := by
  decide

/-- Post-compromise security with the Diffie-Hellman value of one epoch revealed: healed after
one epoch. -/
example : rGraph.known (stateLeak 1 false 1) (.mk 2) = false := by decide

/-- Post-compromise security when the party's secret key enters two epochs: the message key of
the next epoch is inside the closure (`ΔPCS = 1` is refuted), and that of the epoch after is
outside (`ΔPCS = 2`). -/
example : rGraph.known (stateLeak 1 true 1) (.mk 2) = true ∧
    rGraph.known (stateLeak 1 true 1) (.mk 3) = false := by decide

/-- Forward secrecy with three retained chains: the message keys of the two epochs before the
compromise are inside the closure, the third before is outside. -/
example : rGraph.known (stateLeak 3 false 3) (.mk 2) = true ∧
    rGraph.known (stateLeak 3 false 3) (.mk 1) = true ∧
    rGraph.known (stateLeak 3 false 3) (.mk 0) = false := by decide

/-- A revealed salt alone, a revealed input key material alone, and both. -/
example : rGraph.known (fun n => n == .rk 1) (.x 1) = false ∧
    rGraph.known (fun n => n == .dh 1) (.x 1) = false ∧
    rGraph.known (fun n => n == .rk 1 || n == .dh 1) (.x 1) = true := by decide

/-- Reveal, then derive: the children of a revealed chain key are known. -/
example : rGraph.known (fun n => n == .ck 1) (.mk 1) = true ∧
    rGraph.known (fun n => n == .ck 1) (.ck 2) = false := by decide

end CatCrypt.Crypto.KeySchedule.Ratchet

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.PRF
public import CatCryptCore.Crypto.KDFLazyEager
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.ForMathlib.PMFUniform
public import CatCryptCore.Crypto.UCDeferred

/-!
# Hashes at name points and fresh names

The protocols whose names of symbol `k` occur only in hashes `h₀(n[y], k[i])` of names of
symbol `n`, at points `(i, y)` of a finite set `S`, and the protocol in which every such hash is
the fresh name `r[ρ (i, y)]` put into the message by a function symbol `femb`. Against an oracle
that answers the hash at the name point `(i, v)` by `f (i, v)` for a function `f` drawn in
advance, the oracle form of such a protocol computes the protocol with fresh names at the
valuation that gives `r[ρ (i, y)]` the value `f (i, n[y])`. Two points `(i, y) ≠ (i, y')` of `S`
with equal nonce values have equal hashes, while their fresh names are independent.

## Main results

* `NameSpot` — the symbols `k`, `n`, `r`, the hash `h₀`, the embedding `femb`, the injection
  `ρ` of the hash points into the indices of `r` and the finite set `S` of hash points.
* `STm.NamePos`, `SqProto.NamePos` — `k` occurs only in hashes `h₀(n[y], k[i])` with
  `(i, y) ∈ S`, and `r` does not occur.
* `STm.toFresh`, `SqProto.toFresh` — every hash `h(n[y], k[i])` replaced by `femb(r[ρ (i, y)])`.
* `STm.keyPos_of_namePos` — such a term has its key names in key position (`STm.KeyPos`).
* `NameSpot.freshVal` — the valuation with the fresh name of each hash point `(i, y)` set to
  `f (i, n[y])`.
* `NameSpot.eagerOracle` — the random function with the values at name points read from a
  function `f` drawn in advance, lazily sampled elsewhere.
* `STm.run_sim_prfSim_eager`, `SqProto.run_prog_prfSim_eager` — against `d.eagerOracle f`, the
  program of the PRF simulator term of a term and of an activation of the PRF simulator returns
  the value with fresh names at `d.freshVal ν f`.
* `NameSpot.accept_rfKeyedGame_eq` — the lazily sampled random function and the eager game, whose
  key is a uniform `f`, accept every adversary with the same probability (kernel
  `NameSpot.eagerKernel`).
* `SqProto.view_eagerGame` — the oracle protocol over the eager game is the mixture over
  `d.freshDist` of the views of `P.toFresh d`.
* `NameSpot.absDiff_freshDist_le` — the mixtures over `d.freshDist` and over uniform valuations
  differ by at most `collCard / |Val n|`, where `NameSpot.collCard` counts the ordered pairs of
  hash points with the same key index and different nonce indices (`NameSpot.uniform_coll_le`).
* `prf_names` — `P` and `P.toFresh d` are equivalent with bound the PRF advantage of `G` against
  `prfRed P d.k enc Z` plus `collCard / |Val n|`.
* `Examples.bhTags_prf_names` — the rule at the BasicHash tags, with collision term
  `k · m · (m - 1) / |V|` (`Examples.bhSpot_collCard`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PRPPRF
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Hashes at name points -/

/-- The data of the rule: the key symbol `k`, the nonce symbol `n`, the fresh symbol `r`, the
hash `h₀`, the function symbol `femb` that puts a fresh name into a message, the injection `ρ`
of the hash points `(i, y)` into the indices of `r`, and the finite set `S` of hash points. -/
structure NameSpot (N : NameSig) (F : FunSig N) where
  /-- The key symbol. -/
  k : N.Sym
  /-- The nonce symbol. -/
  n : N.Sym
  /-- The fresh symbol. -/
  r : N.Sym
  /-- The hash. -/
  h₀ : F.Hs
  /-- The embedding of a fresh name into the messages. -/
  femb : F.Fn
  /-- The index of the fresh name of a hash point. -/
  ρ : N.Idx k × N.Idx n → N.Idx r
  /-- The hash points. -/
  S : Finset (N.Idx k × N.Idx n)

/-- The value of a message that is a name of symbol `s`. -/
def nameValOf {D : Type} (s : N.Sym) : Msg N D → Option (N.Val s)
  | .name s' v => if h : s' = s then some (h ▸ v) else none
  | _ => none

/-- The name value of a name of symbol `s`. -/
@[simp] theorem nameValOf_name {D : Type} (s : N.Sym) (v : N.Val s) :
    nameValOf (D := D) s (.name s v) = some v := by
  simp [nameValOf]

/-- A message with a name value of symbol `s` is that name. -/
theorem eq_name_of_nameValOf {D : Type} {s : N.Sym} {m : Msg N D} {v : N.Val s}
    (h : nameValOf s m = some v) : m = .name s v := by
  cases m <;> simp only [nameValOf, reduceCtorEq] at h
  rename_i s' w
  by_cases hs : s' = s
  · subst hs
    simp only [dite_true, Option.some.injEq] at h
    rw [h]
  · simp [hs] at h

namespace STm

variable {V : Type}

/-- Every hash `h(n[y], k[i])` replaced by `femb(r[ρ (i, y)])`. -/
def toFresh (d : NameSpot N F) : STm N F V → STm N F V
  | name s i => name s i
  | cst c => cst c
  | bool b => bool b
  | fn f t => fn f (t.toFresh d)
  | hash h t u => match u.keyIdx d.k, t.keyIdx d.n with
    | some i, some y => fn d.femb (name d.r (d.ρ (i, y)))
    | _, _ => hash h (t.toFresh d) (u.toFresh d)
  | pair t u => pair (t.toFresh d) (u.toFresh d)
  | fst t => fst (t.toFresh d)
  | snd t => snd (t.toFresh d)
  | ite c t e => ite (c.toFresh d) (t.toFresh d) (e.toFresh d)
  | eq t u => eq (t.toFresh d) (u.toFresh d)
  | input => input
  | var x => var x

variable [DecidableEq F.Hs]

/-- The symbol `k` occurs only in hashes `h₀(n[y], k[i])` with `(i, y) ∈ S`, and the symbol
`r` does not occur. -/
def NamePos (d : NameSpot N F) : STm N F V → Bool
  | name s _ => !decide (s = d.k) && !decide (s = d.r)
  | cst _ => true
  | bool _ => true
  | fn _ t => t.NamePos d
  | hash h t u => match u.keyIdx d.k with
    | some i => decide (h = d.h₀) && match t.keyIdx d.n with
      | some y => decide ((i, y) ∈ d.S)
      | none => false
    | none => t.NamePos d && u.NamePos d
  | pair t u => t.NamePos d && u.NamePos d
  | fst t => t.NamePos d
  | snd t => t.NamePos d
  | ite c t e => c.NamePos d && t.NamePos d && e.NamePos d
  | eq t u => t.NamePos d && u.NamePos d
  | input => true
  | var _ => true

/-- A term with its key names at name points has them in key position. -/
theorem keyPos_of_namePos (d : NameSpot N F) (hnk : d.n ≠ d.k) (t : STm N F V)
    (ht : t.NamePos d = true) : t.KeyPos d.k d.h₀ = true := by
  induction t with
  | hash h t u iht ihu =>
    simp only [NamePos] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      simp only [Bool.and_eq_true] at ht
      simp [KeyPos, hu, iht ht.1, ihu ht.2]
    · rw [hu] at ht
      rcases htn : t.keyIdx d.n with _ | y
      · simp [htn] at ht
      · rw [htn] at ht
        obtain rfl := eq_name_of_keyIdx htn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        simp [KeyPos, hu, ht.1, hnk]
  | _ => simp_all [NamePos, KeyPos]

end STm

namespace SqProto

/-- The protocol with every hash `h(n[y], k[i])` replaced by `femb(r[ρ (i, y)])`. -/
def toFresh (P : SqProto N F A) (d : NameSpot N F) : SqProto N F A where
  cond a i := (P.cond a i).toFresh d
  out a i := (P.out a i).toFresh d
  dep := P.dep

/-- The symbol `d.k` occurs in `P` only in hashes `h₀(n[y], k[i])` with `(i, y) ∈ S`, and the
symbol `d.r` does not occur. -/
def NamePos [DecidableEq F.Hs] (P : SqProto N F A) (d : NameSpot N F) : Prop :=
  ∀ a i, (P.cond a i).NamePos d = true ∧ (P.out a i).NamePos d = true

end SqProto

/-! ## The valuation with the fresh names read from a function -/

namespace NameSpot

variable (d : NameSpot N F)

open Classical in
/-- The hash point whose fresh name has the index `x`, if any. -/
noncomputable def pick (x : N.Idx d.r) : Option (N.Idx d.k × N.Idx d.n) :=
  if h : ∃ p ∈ d.S, d.ρ p = x then some h.choose else none

/-- A picked point is a hash point with that index. -/
theorem pick_spec {x : N.Idx d.r} {p : N.Idx d.k × N.Idx d.n} (h : d.pick x = some p) :
    p ∈ d.S ∧ d.ρ p = x := by
  unfold pick at h
  split_ifs at h with hx
  cases h
  exact hx.choose_spec

/-- The point picked at the index of a hash point is that point. -/
theorem pick_ρ (hρ : Function.Injective d.ρ) {p : N.Idx d.k × N.Idx d.n} (hp : p ∈ d.S) :
    d.pick (d.ρ p) = some p := by
  have hx : ∃ q ∈ d.S, d.ρ q = d.ρ p := ⟨p, hp, rfl⟩
  have hq := hx.choose_spec
  unfold pick
  rw [dite_eq_left_of_eq_true (eq_true hx), hρ hq.2]

/-- The values of the fresh names given the nonce values `w`, the values `u` of the fresh names
and the function `f`: at the index of a hash point `(i, y)` the value `f (i, w y)`, elsewhere
`u`. -/
noncomputable def sel (w : N.Idx d.n → N.Val d.n) (u : N.Idx d.r → N.Val d.r)
    (f : N.Idx d.k × N.Val d.n → N.Val d.r) (x : N.Idx d.r) : N.Val d.r :=
  match d.pick x with
  | some p => f (p.1, w p.2)
  | none => u x

/-- The valuation `ν` with the fresh name of each hash point `(i, y)` set to `f (i, ν n[y])`. -/
noncomputable def freshVal (ν : NameVal N) (f : N.Idx d.k × N.Val d.n → N.Val d.r) :
    NameVal N :=
  Function.update ν d.r (d.sel (ν d.n) (ν d.r) f)

open Classical in
/-- The random function with the values at the name points `(i, n-value v)` read from `f`, and
lazily sampled elsewhere. -/
noncomputable def eagerOracle (f : N.Idx d.k × N.Val d.n → N.Val d.r)
    (t : List (HQuery F d.k × N.Val d.r)) (q : HQuery F d.k) :
    PMF (N.Val d.r × List (HQuery F d.k × N.Val d.r)) :=
  match nameValOf d.n q.2 with
  | some v => PMF.pure (f (q.1, v), t)
  | none => rfOracle t q

end NameSpot

namespace STm

variable [DecidableEq F.Hs]

/-- **Evaluation against the eager oracle.** For a term with its key names at name points, the
run of the program of its PRF simulator term against `d.eagerOracle f` returns the value of the
term with the hashes replaced by fresh names, at the valuation `d.freshVal ν f`. -/
theorem run_sim_prfSim_eager (d : NameSpot N F) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ)
    (f : N.Idx d.k × N.Val d.n → N.Val d.r) (ν : NameVal N) (hist : SqHist F A) (inp : SqMsg F)
    (env : List (SqMsg F)) (t : STm N F Empty) (ht : t.NamePos d = true)
    (s : List (HQuery F d.k × N.Val d.r)) :
    OracleAdv.run (d.eagerOracle f) ((t.prfSim (A := A) d.k enc).sim ν hist inp env) s =
      PMF.pure ((t.toFresh d).eval (d.freshVal ν f) inp Empty.elim, s) := by
  induction t
  case name s' i =>
    simp only [NamePos, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    simp [prfSim, DTm.sim, toFresh, eval, NameSpot.freshVal, Function.update_of_ne ht.2]
  case hash h t u iht ihu =>
    simp only [NamePos] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      simp only [Bool.and_eq_true] at ht
      simp [prfSim, DTm.sim, toFresh, eval, hu, OracleAdv.run_bind, iht ht.1, ihu ht.2]
    · rw [hu] at ht
      rcases htn : t.keyIdx d.n with _ | y
      · simp [htn] at ht
      · rw [htn] at ht
        obtain rfl := eq_name_of_keyIdx htn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
        have hsel : d.freshVal ν f d.r (d.ρ (i, y)) = f (i, ν d.n y) := by
          simp [NameSpot.freshVal, NameSpot.sel, d.pick_ρ hρ ht.2]
        simp only [prfSim, hu, DTm.sim_call_prfIface]
        simp [DTm.sim, toFresh, eval, hu, htn, NameSpot.eagerOracle, hemb, hsel]
  case ite c t e ihc iht ihe =>
    simp only [NamePos, Bool.and_eq_true] at ht
    simp only [prfSim, DTm.sim, toFresh, eval, OracleAdv.run_bind, ihc ht.1.1, PMF.pure_bind]
    split_ifs <;> simp_all
  case var x => exact x.elim
  all_goals simp_all [prfSim, DTm.sim, toFresh, eval, NamePos, OracleAdv.run_bind,
    PMF.pure_bind]

end STm

namespace SqProto

variable [DecidableEq F.Hs]

/-- The run of the program of an activation of the PRF simulator against `d.eagerOracle f` is the
step of `P.toFresh d` at the valuation `d.freshVal ν f`, and keeps the table. -/
theorem run_prog_prfSim_eager (P : SqProto N F A) (d : NameSpot N F) (hP : P.NamePos d)
    (enc : N.Val d.r → SqMsg F) (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v)
    (hρ : Function.Injective d.ρ) (f : N.Idx d.k × N.Val d.n → N.Val d.r) (ν : NameVal N)
    (h : SqHist F A) (e : SqEv F A) (s : List (HQuery F d.k × N.Val d.r)) :
    OracleAdv.run (d.eagerOracle f) ((P.prfSim d.k enc).prog ν h e) s =
      PMF.pure ((P.toFresh d).stepK (d.freshVal ν f) h e, s) := by
  have hc := STm.run_sim_prfSim_eager d enc hemb hρ f ν h e.inp [] _ (hP e.act e.ix).1
  have ho := STm.run_sim_prfSim_eager d enc hemb hρ f ν h e.inp [] _ (hP e.act e.ix).2
  have hcv : (((P.cond e.act e.ix).toFresh d).eval (d.freshVal ν f) e.inp Empty.elim).isTrue =
      (P.toFresh d).condVal (d.freshVal ν f) e.act e.ix e.inp := rfl
  have hen : (P.toFresh d).Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix := Iff.rfl
  have hen' : (P.prfSim d.k enc).Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix :=
    SimProto.enabled_iff rfl h _ _
  unfold SimProto.prog stepK
  by_cases he : P.Enabled h e.act e.ix
  · simp only [hen'.2 he, hen.2 he, ite_true]
    simp only [SqProto.prfSim, OracleAdv.run_bind, hc, PMF.pure_bind, hcv]
    cases histExec h <;> cases (P.toFresh d).condVal (d.freshVal ν f) e.act e.ix e.inp <;>
      simp [OracleAdv.run_bind, ho, outVal, toFresh]
  · simp [he, hen, hen']

end SqProto

/-! ## The random function with the values at name points drawn in advance -/

/-- **Resampling one point.** A uniform function `f` with its value `f x` is a uniform value `a`
and a uniform function with its value at `x` replaced by `a`. -/
theorem PMF.uniform_bind_map_update {X β : Type} {R : X → Type} [Fintype X] [DecidableEq X]
    [∀ x, Fintype (R x)] [∀ x, Nonempty (R x)] (x : X) (g : R x → ((y : X) → R y) → β) :
    ((PMF.uniformFintype (R x)).bind fun a =>
        (PMF.uniformFintype ((y : X) → R y)).map fun f => g a (Function.update f x a)) =
      (PMF.uniformFintype ((y : X) → R y)).map fun f => g (f x) f := by
  let e : ((y : X) → R y) × R x ≃ ((y : X) → R y) × R x :=
    { toFun := fun p => (Function.update p.1 x p.2, p.1 x)
      invFun := fun p => (Function.update p.1 x p.2, p.1 x)
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  have h1 : ((PMF.uniformFintype (R x)).bind fun a =>
        (PMF.uniformFintype ((y : X) → R y)).map fun f => g a (Function.update f x a)) =
      (PMF.uniformFintype (((y : X) → R y) × R x)).map fun p =>
        g p.2 (Function.update p.1 x p.2) := by
    rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  have h2 : (PMF.uniformFintype ((y : X) → R y)).map (fun f => g (f x) f) =
      (PMF.uniformFintype (((y : X) → R y) × R x)).map fun p => g (p.1 x) p.1 := by
    rw [← PMF.map_uniform_fst (A := (y : X) → R y) (B := R x), PMF.map_comp]
    rfl
  rw [h1, h2]
  conv_lhs => rw [← PMF.uniformFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext p
  simp [e]

namespace NameSpot

variable (d : NameSpot N F)

open Classical in
/-- The function `f` with the values recorded in the table `t` at the name points. -/
noncomputable def complete (t : List (HQuery F d.k × N.Val d.r))
    (f : N.Idx d.k × N.Val d.n → N.Val d.r) (x : N.Idx d.k × N.Val d.n) : N.Val d.r :=
  match t.lookup (x.1, .name d.n x.2) with
  | some a => a
  | none => f x

/-- The entries of a table at queries that are not name points. -/
def offNames (t : List (HQuery F d.k × N.Val d.r)) : List (HQuery F d.k × N.Val d.r) :=
  t.filter fun p => (nameValOf d.n p.1.2).isNone

open Classical in
/-- The kernel from the table of the lazily sampled random function to the state of the eager
oracle: a uniform function completed by the recorded values at name points, and the recorded
entries elsewhere. -/
noncomputable def eagerKernel (t : List (HQuery F d.k × N.Val d.r)) :
    PMF ((N.Idx d.k × N.Val d.n → N.Val d.r) × List (HQuery F d.k × N.Val d.r)) :=
  (PMF.uniformFintype _).map fun f => (d.complete t f, d.offNames t)

open Classical in
/-- The eager oracle with the function as part of its state. -/
noncomputable def eagerOracleS
    (s : (N.Idx d.k × N.Val d.n → N.Val d.r) × List (HQuery F d.k × N.Val d.r))
    (q : HQuery F d.k) :
    PMF (N.Val d.r × ((N.Idx d.k × N.Val d.n → N.Val d.r) × List (HQuery F d.k × N.Val d.r))) :=
  (d.eagerOracle s.1 s.2 q).map (Prod.map id fun t => (s.1, t))

open Classical in
/-- A name point is not recorded among the entries off the name points. -/
theorem lookup_offNames_name (t : List (HQuery F d.k × N.Val d.r)) (i : N.Idx d.k)
    (v : N.Val d.n) : (d.offNames t).lookup (i, .name d.n v) = none := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨⟨j, m⟩, a⟩ := p
    unfold offNames at ih ⊢
    by_cases hm : (nameValOf d.n m).isNone
    · have hne : ((i, Msg.name d.n v) == (j, m)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
        rintro - rfl
        simp at hm
      simp only [List.filter_cons, hm, ite_true, List.lookup, hne]
      exact ih
    · simp only [List.filter_cons, hm]
      exact ih

open Classical in
/-- A query off the name points has the same record among the entries off the name points. -/
theorem lookup_offNames_of_isNone (t : List (HQuery F d.k × N.Val d.r)) (q : HQuery F d.k)
    (hq : (nameValOf d.n q.2).isNone = true) : (d.offNames t).lookup q = t.lookup q := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    grind only [nameValOf, offNames, = List.lookup_cons, = List.lookup_eq_none_iff,
      = List.filter_cons, = List.mem_filter]

open Classical in
/-- **The kernel step.** One query to the eager oracle from a state drawn from the kernel is one
query to the lazily sampled random function followed by a draw from the kernel. -/
theorem eagerKernel_step (t : List (HQuery F d.k × N.Val d.r)) (q : HQuery F d.k) :
    ((d.eagerKernel t).bind fun s' => d.eagerOracleS s' q) =
      (rfOracle t q).bind fun x => (d.eagerKernel x.2).map fun s' => (x.1, s') := by
  obtain ⟨i, m⟩ := q
  rw [eagerKernel, PMF.bind_map]
  rcases hm : nameValOf d.n m with _ | v
  · have hq : (nameValOf d.n (i, m).2).isNone = true := by simp [hm]
    have hoff : ∀ a, d.offNames (((i, m), a) :: t) = ((i, m), a) :: d.offNames t := by
      intro a
      simp [offNames, hm]
    have hcomp : ∀ a f, d.complete (((i, m), a) :: t) f = d.complete t f := by
      intro a f
      funext x
      have hne : ((x.1, Msg.name d.n x.2) == (i, m)) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, not_and]
        rintro - rfl
        simp at hm
      simp [complete, List.lookup, hne]
    have hl := d.lookup_offNames_of_isNone t (i, m) hq
    simp only [Function.comp_def, eagerOracleS, eagerOracle, hm, rfOracle, hl]
    cases hlk : t.lookup (i, m) with
    | some a =>
      simp only [PMF.pure_map, PMF.pure_bind, eagerKernel, PMF.map_comp, Prod.map]
      rw [← PMF.bind_pure_comp]
      rfl
    | none =>
      simp only [PMF.map_comp, PMF.bind_map, eagerKernel, hoff, hcomp, Function.comp_def,
        Prod.map, id]
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _
  · obtain rfl := eq_name_of_nameValOf hm
    simp only [Function.comp_def, eagerOracleS, eagerOracle, nameValOf_name, rfOracle]
    cases hlk : t.lookup (i, Msg.name d.n v) with
    | some a =>
      have hfa : ∀ f, d.complete t f (i, v) = a := fun f => by simp [complete, hlk]
      simp [eagerKernel, ← PMF.bind_pure_comp, Function.comp_def, hfa]
    | none =>
      have hoffN : ∀ a, d.offNames (((i, Msg.name d.n v), a) :: t) = d.offNames t := by
        intro a
        simp [offNames]
      have hcompN : ∀ a f, d.complete (((i, Msg.name d.n v), a) :: t) f =
          d.complete t (Function.update f (i, v) a) := by
        intro a f
        funext x
        by_cases hx : x = (i, v)
        · subst hx
          simp [complete, List.lookup, hlk]
        · have hne : ((x.1, (Msg.name d.n x.2 : SqMsg F)) == (i, Msg.name d.n v)) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq, Msg.name.injEq, heq_eq_eq,
              true_and, not_and]
            intro h1 h2
            exact hx (Prod.ext h1 h2)
          simp [complete, List.lookup, hne, hx]
      have hfx : ∀ f, d.complete t f (i, v) = f (i, v) := fun f => by simp [complete, hlk]
      simp only [PMF.pure_map, Prod.map, id, hfx, PMF.bind_map, Function.comp_def, eagerKernel,
        PMF.map_comp, hoffN, hcompN]
      rw [PMF.uniform_bind_map_update (i, v) fun a f => (a, (d.complete t f, d.offNames t))]
      rw [← PMF.bind_pure_comp]
      rfl

open Classical in
/-- The oracle game with the values at the name points drawn in advance: a uniform function `f`
as the key and the oracle `d.eagerOracle f` from the empty table. -/
noncomputable abbrev eagerGame : KeyedGame (HQuery F d.k) (N.Val d.r) where
  Key := N.Idx d.k × N.Val d.n → N.Val d.r
  State := List (HQuery F d.k × N.Val d.r)
  keyDist := PMF.uniformFintype _
  oracle := d.eagerOracle
  init := []

open Classical in
/-- **Lazy and eager sampling at the name points.** The random-function game and the eager game
accept every adversary with the same probability. -/
theorem accept_rfKeyedGame_eq (B : OracleAdv (HQuery F d.k) (N.Val d.r) Bool) :
    (rfKeyedGame (HQuery F d.k) (N.Val d.r)).accept B = d.eagerGame.accept B := by
  have hk := OracleAdv.run_map_fst_eq_of_kernel rfOracle d.eagerOracleS d.eagerKernel
    (fun _ => True) (fun t q _ => d.eagerKernel_step t q) (fun _ _ _ _ _ => trivial) B [] trivial
  have hS : ∀ f, (OracleAdv.run d.eagerOracleS B (f, [])).map Prod.fst =
      (OracleAdv.run (d.eagerOracle f) B []).map Prod.fst := by
    intro f
    rw [← OracleAdv.run_map_state (d.eagerOracle f) d.eagerOracleS (fun t => (f, t))
      (fun s q => rfl) B [], PMF.map_comp]
    rfl
  have h0 : d.eagerKernel [] = (PMF.uniformFintype _).map fun f => (f, []) := by
    simp only [eagerKernel, offNames, List.filter_nil]
    rfl
  simp only [KeyedGame.accept, rfKeyedGame, PMF.pure_bind, ← hk, h0, PMF.bind_map,
    Function.comp_def, hS]

end NameSpot

/-! ## Collisions of nonce values -/

/-- Sampling from the image of a distribution is sampling from it and applying the map. -/
theorem sampleFrom_ofPMF_map_bind {α β γ : Type} (p : PMF α) (g : α → β) (K : β → SPComp γ) :
    SPComp.bind (sampleFrom (ofPMF (p.map g))) K =
      SPComp.bind (sampleFrom (ofPMF p)) fun a => K (g a) := by
  rw [← PMF.bind_pure_comp, sampleFrom_ofPMF_bind, SPComp.bind_assoc]
  simp only [Function.comp_def, sampleFrom_ofPMF_pure, SPComp.pure_bind]

namespace NameSpot

variable (d : NameSpot N F)

/-- The ordered pairs of hash points with the same key index and different nonce indices. -/
def collPairs : Finset ((N.Idx d.k × N.Idx d.n) × (N.Idx d.k × N.Idx d.n)) :=
  (d.S ×ˢ d.S).filter fun pq => pq.1.1 = pq.2.1 ∧ pq.1.2 ≠ pq.2.2

/-- The number of ordered pairs of hash points with the same key index and different nonce
indices. -/
def collCard : ℕ := d.collPairs.card

/-- The nonce values `w` collide: two hash points with the same key index and different nonce
indices have equal nonce values. -/
def Coll (w : N.Idx d.n → N.Val d.n) : Prop := ∃ pq ∈ d.collPairs, w pq.1.2 = w pq.2.2

open Classical in
/-- Two uniform values at different indices are equal with probability `|Val n|⁻¹`. -/
theorem uniform_eq_apply {y y' : N.Idx d.n} (hy : y ≠ y') :
    (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).toOuterMeasure {w | w y = w y'} =
      (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
  have hs : PMF.uniformFintype (N.Idx d.n → N.Val d.n) =
      (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).bind fun f =>
        (PMF.uniformFintype (N.Val d.n)).map fun a => Function.update f y a := by
    have h := PMF.uniform_bind_map_update (R := fun _ : N.Idx d.n => N.Val d.n) y fun _ f => f
    calc PMF.uniformFintype (N.Idx d.n → N.Val d.n)
        = (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).map fun f => f := (PMF.map_id _).symm
      _ = _ := h.symm
      _ = _ := by
        simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _
  have hf : ∀ f : N.Idx d.n → N.Val d.n,
      ((PMF.uniformFintype (N.Val d.n)).map fun a => Function.update f y a).toOuterMeasure
        {w | w y = w y'} = (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
    intro f
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun a => Function.update f y a) ⁻¹' {w | w y = w y'} = {f y'} := by
      ext a
      simp [Function.update_of_ne hy.symm]
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformFintype_apply]
  rw [hs, PMF.toOuterMeasure_bind_apply]
  simp only [hf, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

open Classical in
/-- **The union bound.** Uniform nonce values collide with probability at most
`collCard / |Val n|`. -/
theorem uniform_coll_le :
    (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).toOuterMeasure {w | d.Coll w} ≤
      (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
  have hsub : {w | d.Coll w} ⊆
      ⋃ pq ∈ d.collPairs, {w : N.Idx d.n → N.Val d.n | w pq.1.2 = w pq.2.2} := by
    rintro w ⟨pq, hpq, h⟩
    exact Set.mem_biUnion hpq h
  calc _ ≤ _ := MeasureTheory.measure_mono hsub
    _ ≤ ∑ pq ∈ d.collPairs, (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).toOuterMeasure
          {w | w pq.1.2 = w pq.2.2} := MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ _pq ∈ d.collPairs, (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun pq hpq => d.uniform_eq_apply (Finset.mem_filter.1 hpq).2.2
    _ = _ := by simp [collCard]

open Classical in
/-- Without collision, the values of the fresh names read from a uniform function at the hash
points and from a uniform family elsewhere are uniform. -/
theorem bind_map_sel {w : N.Idx d.n → N.Val d.n}
    (hw : ¬ d.Coll w) :
    ((PMF.uniformFintype (N.Idx d.k × N.Val d.n → N.Val d.r)).bind fun f =>
        (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).map fun u => d.sel w u f) =
      PMF.uniformFintype (N.Idx d.r → N.Val d.r) := by
  let enc : N.Idx d.r → (N.Idx d.k × N.Val d.n) ⊕ N.Idx d.r := fun x =>
    match d.pick x with
    | some p => .inl (p.1, w p.2)
    | none => .inr x
  have henc : Function.Injective enc := by
    intro x x' hx
    rcases hp : d.pick x with _ | p <;> rcases hp' : d.pick x' with _ | p' <;>
      simp only [enc, hp, hp', reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq] at hx
    · exact hx
    · obtain ⟨hpS, rfl⟩ := d.pick_spec hp
      obtain ⟨hpS', rfl⟩ := d.pick_spec hp'
      have hpp : p = p' := by
        by_contra hne
        have hy : p.2 ≠ p'.2 := fun hy => hne (Prod.ext hx.1 hy)
        exact hw ⟨(p, p'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpS, hpS'⟩, hx.1, hy⟩,
          hx.2⟩
      rw [hpp]
  let E := Equiv.sumArrowEquivProdArrow (N.Idx d.k × N.Val d.n) (N.Idx d.r) (N.Val d.r)
  have hE : PMF.uniformFintype ((N.Idx d.k × N.Val d.n) ⊕ N.Idx d.r → N.Val d.r) =
      (PMF.uniformFintype ((N.Idx d.k × N.Val d.n → N.Val d.r) ×
        (N.Idx d.r → N.Val d.r))).map E.symm := (PMF.uniformFintype_map_equiv E.symm).symm
  conv_rhs => rw [← PMF.map_uniform_comp_injective henc, hE, PMF.map_comp,
    PMF.uniform_prod_eq_bind, PMF.map_bind]
  congr 1
  funext f
  rw [PMF.map_comp]
  congr 1
  funext u
  funext x
  simp only [Function.comp_apply, E, enc, sel]
  split <;> rfl

open Classical in
/-- The distribution of the valuation with the fresh names read from a uniform function. -/
noncomputable def freshDist : PMF (NameVal N) :=
  (PMF.uniformFintype (N.Idx d.k × N.Val d.n → N.Val d.r)).bind fun f =>
    (PMF.uniformFintype (NameVal N)).map fun ν => d.freshVal ν f

/-- A uniform valuation is a uniform valuation with the names of symbol `s` redrawn. -/
theorem uniform_map_eq_bind_update (s : N.Sym) {β : Type} (g : NameVal N → β) :
    (PMF.uniformFintype (NameVal N)).map g =
      (PMF.uniformFintype (N.Idx s → N.Val s)).bind fun u =>
        (PMF.uniformFintype (NameVal N)).map fun ν => g (Function.update ν s u) :=
  (PMF.uniform_bind_map_update (R := fun s => N.Idx s → N.Val s) s fun _ ν => g ν).symm

open Classical in
/-- Without collision of the nonce values `w`, the valuation with fresh names read from a
uniform function is a uniform valuation with nonce values `w`. -/
theorem bind_map_freshVal (hrn : d.r ≠ d.n)
    {w : N.Idx d.n → N.Val d.n} (hw : ¬ d.Coll w) :
    ((PMF.uniformFintype (N.Idx d.k × N.Val d.n → N.Val d.r)).bind fun f =>
        (PMF.uniformFintype (NameVal N)).map fun ν => d.freshVal (Function.update ν d.n w) f) =
      (PMF.uniformFintype (NameVal N)).map fun ν => Function.update ν d.n w := by
  have hR : ∀ (ν : NameVal N) (u : N.Idx d.r → N.Val d.r),
      Function.update (Function.update ν d.r u) d.n w =
        Function.update (Function.update ν d.n w) d.r u := fun ν u =>
    Function.update_comm hrn u w ν
  have hfv : ∀ (ν : NameVal N) (u : N.Idx d.r → N.Val d.r) f,
      d.freshVal (Function.update (Function.update ν d.r u) d.n w) f =
        Function.update (Function.update ν d.n w) d.r (d.sel w u f) := by
    intro ν u f
    have h1 : Function.update (Function.update ν d.r u) d.n w d.n = w :=
      Function.update_self _ _ _
    have h2 : Function.update (Function.update ν d.r u) d.n w d.r = u := by
      rw [Function.update_of_ne hrn, Function.update_self]
    rw [freshVal, h1, h2, hR, Function.update_idem]
  have hL : ∀ f, ((PMF.uniformFintype (NameVal N)).map fun ν =>
      d.freshVal (Function.update ν d.n w) f) =
        (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).bind fun u =>
          (PMF.uniformFintype (NameVal N)).map fun ν =>
            Function.update (Function.update ν d.n w) d.r (d.sel w u f) := by
    intro f
    rw [uniform_map_eq_bind_update d.r]
    simp only [hfv]
  have hRt : ((PMF.uniformFintype (NameVal N)).map fun ν => Function.update ν d.n w) =
      (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).bind fun u =>
        (PMF.uniformFintype (NameVal N)).map fun ν =>
          Function.update (Function.update ν d.n w) d.r u := by
    rw [uniform_map_eq_bind_update d.r]
    simp only [hR]
  simp only [hL, hRt]
  conv_rhs => rw [← d.bind_map_sel hw, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

open Classical in
/-- **The mixture step.** The mixtures of `K` over the valuations with fresh names read from a
uniform function and over uniform valuations differ by at most `collCard / |Val n|`. -/
theorem absDiff_freshDist_le (hrn : d.r ≠ d.n)
    (K : NameVal N → SPComp Bool) (h₀ : Heap) :
    absDiff (prTrue (SPComp.bind (sampleFrom (ofPMF d.freshDist)) K) h₀)
      (prTrue (SPComp.bind (SPComp.sample (NameVal N)) K) h₀) ≤
      (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
  have h0 : PMF.uniformFintype (NameVal N) =
      (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).bind fun w =>
        (PMF.uniformFintype (NameVal N)).map fun ν => Function.update ν d.n w := by
    conv_lhs => rw [← PMF.map_id (PMF.uniformFintype (NameVal N)),
      uniform_map_eq_bind_update d.n id]
    rfl
  have h1 : d.freshDist = (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).bind fun w =>
      (PMF.uniformFintype (N.Idx d.k × N.Val d.n → N.Val d.r)).bind fun f =>
        (PMF.uniformFintype (NameVal N)).map fun ν => d.freshVal (Function.update ν d.n w) f := by
    have hs : ∀ f : N.Idx d.k × N.Val d.n → N.Val d.r,
        ((PMF.uniformFintype (NameVal N)).map fun ν => d.freshVal ν f) =
          (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).bind fun w =>
            (PMF.uniformFintype (NameVal N)).map fun ν =>
              d.freshVal (Function.update ν d.n w) f :=
      fun f => uniform_map_eq_bind_update d.n _
    rw [freshDist]
    simp only [hs]
    exact PMF.bind_comm _ _ _
  rw [← sampleFrom_uniform, ← ofPMF_uniformFintype, h0, h1, sampleFrom_ofPMF_bind,
    sampleFrom_ofPMF_bind, SPComp.bind_assoc, SPComp.bind_assoc]
  refine (absDiff_prTrue_bind_le_bind _ _ _ (fun w => SPComp.pure (decide (d.Coll w))) h₀
    fun w h => ?_).trans ?_
  · by_cases hw : d.Coll w
    · simp only [hw, decide_true, prTrue_pure, ite_true]
      exact max_le (tsub_le_self.trans (prTrue_le_one _ _))
        (tsub_le_self.trans (prTrue_le_one _ _))
    · rw [d.bind_map_freshVal hrn hw, absDiff_self]
      exact bot_le
  · refine le_trans (le_of_eq ?_) d.uniform_coll_le
    rw [prTrue_bind_sampleFrom, PMF.toOuterMeasure_apply]
    refine tsum_congr fun w => ?_
    by_cases hw : d.Coll w <;> simp [prTrue_pure, ofPMF_apply_some, hw, Set.indicator]

end NameSpot

/-! ## The rule -/

namespace SqProto

variable [DecidableEq F.Hs]

/-- The protocol with fresh names at the valuation `d.freshVal ν f`, keyed by `ν`. -/
noncomputable def freshKeyed (P : SqProto N F A) (d : NameSpot N F)
    (f : N.Idx d.k × N.Val d.n → N.Val d.r) :
    KeyedSys (NameVal N) (SqHist F A) (SqEv F A) (SqOut F) where
  init := []
  step ν h e := SPComp.pure ((P.toFresh d).stepK (d.freshVal ν f) h e)
  step₀ h _ := SPComp.pure (h, (false, .empty))
  uses _ _ := true

open Classical in
/-- **The eager system as a mixture.** The view of the oracle protocol over the eager game is
the mixture over `d.freshDist` of the views of `P.toFresh d` with the valuation drawn at the
start. -/
theorem view_eagerGame (P : SqProto N F A) (d : NameSpot N F) (hP : P.NamePos d)
    (enc : N.Val d.r → SqMsg F) (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v)
    (hρ : Function.Injective d.ρ) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view ((P.toOProt d.k enc).sys d.eagerGame) Z =
      SPComp.bind (sampleFrom (ofPMF d.freshDist)) fun ν =>
        view ((P.toFresh d).keyed.withKey ν) Z := by
  have hO : ∀ f, view (((P.toOProt d.k enc).keyed d.eagerGame).withKey f) Z =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        view ((P.toFresh d).keyed.withKey (d.freshVal ν f)) Z := by
    intro f
    refine (view_eq_of_stepMap ((P.freshKeyed d f).lazy (PMF.uniformFintype (NameVal N)))
      (((P.toOProt d.k enc).keyed d.eagerGame).withKey f) (fun t => (t, [])) rfl ?_
      Z).symm.trans ?_
    swap
    · rw [KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [freshKeyed] at h),
        ofPMF_uniformFintype, sampleFrom_uniform]
      rfl
    rintro ⟨_ | ν, h⟩ e
    · simp only [KeyedSys.lazy, KeyedSys.lazyStep, freshKeyed, ite_true, OProt.keyed,
        KeyedSys.withKey, OProt.plugStep, toOProt, SimProto.oprot, simOProt, nameDist,
        OracleAdv.run_rand, OracleAdv.run_bind, run_prog_prfSim_eager P d hP enc hemb hρ f,
        PMF.pure_bind, OracleAdv.run_ret]
      rw [sampleFrom_ofPMF_bind]
      simp [sampleFrom_ofPMF_pure, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · simp only [KeyedSys.lazy, KeyedSys.lazyStep, freshKeyed, OProt.keyed,
        KeyedSys.withKey, OProt.plugStep, toOProt, SimProto.oprot, simOProt,
        OracleAdv.run_bind, run_prog_prfSim_eager P d hP enc hemb hρ f, PMF.pure_bind,
        OracleAdv.run_ret]
      simp [sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind]
  rw [OProt.sys, KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h)]
  simp only [hO]
  rw [NameSpot.freshDist, sampleFrom_ofPMF_bind, SPComp.bind_assoc]
  congr 1
  funext f
  rw [sampleFrom_ofPMF_map_bind, ofPMF_uniformFintype, sampleFrom_uniform]

end SqProto

open Classical in
/-- **Hashes at name points are fresh names.** If the key symbol `d.k` occurs in `P` only in
hashes `h₀(n[y], k[i])` at the hash points `(i, y) ∈ d.S`, with `h₀(m, k[κ i]) = enc (G κ (i, m))`,
then `P` and the protocol `P.toFresh d`, in which each such hash is the fresh name
`r[ρ (i, y)]`, are equivalent with bound, at the environment `Z`, the PRF advantage of `G`
against `prfRed P d.k enc Z` plus `collCard / |Val n|`, the bound on the probability that two
hash points with the same key index and different nonce indices have equal nonce values. -/
theorem prf_names [DecidableEq F.Hs] (P : SqProto N F A) (d : NameSpot N F) (hP : P.NamePos d)
    (hnk : d.n ≠ d.k) (hrn : d.r ≠ d.n) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ)
    (G : (N.Idx d.k → N.Val d.k) → HQuery F d.k → N.Val d.r)
    (hG : ∀ κ i m, F.hash d.h₀ m (.name d.k (κ i)) = enc (G κ (i, m))) :
    Indist P.sys (P.toFresh d).sys fun _ Z =>
      PRF_q_Advantage G (prfRed P d.k enc Z) +
        (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
  have hK : P.KeyPos d.k d.h₀ := fun a i =>
    ⟨STm.keyPos_of_namePos d hnk _ (hP a i).1, STm.keyPos_of_namePos d hnk _ (hP a i).2⟩
  have h2 : Indist (P.hashToRF d.k enc) (P.toFresh d).sys fun _ _ =>
      (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
    intro ζ Z
    have hz : prTrue (SPComp.bind (view (P.hashToRF d.k enc) Z.input) Z.dist) Z.heap =
        prTrue (SPComp.bind (view ((P.toOProt d.k enc).sys d.eagerGame) Z.input) Z.dist)
          Z.heap := by
      rw [SqProto.hashToRF, OProt.prTrue_view_sys, OProt.prTrue_view_sys,
        d.accept_rfKeyedGame_eq]
    rw [Env.gap, hz, P.view_eagerGame d hP enc hemb hρ, (P.toFresh d).view_sys,
      SPComp.bind_assoc, SPComp.bind_assoc]
    exact d.absDiff_freshDist_le hrn
      (fun ν => SPComp.bind (view ((P.toFresh d).keyed.withKey ν) Z.input) Z.dist) Z.heap
  exact (prf_rule P d.k d.h₀ hK enc G hG).trans h2

/-! ## BasicHash tags -/

namespace Examples

/-- Name symbols of the BasicHash tags with fresh names: the keys, the nonces and the fresh
names. -/
inductive BHFSym
  | key
  | nonce
  | fresh
  deriving DecidableEq

/-- The three name symbols. -/
instance BHFSym.fintype : Fintype BHFSym :=
  ⟨{.key, .nonce, .fresh}, fun x => by cases x <;> simp⟩

/-- Index types: `key[i]`, `nonce[i, j]`, and `fresh[i, (i', j)]` for the hash point
`(i, (i', j))`. -/
abbrev bhfIdx (k m : ℕ) : BHFSym → Type
  | .key => Fin k
  | .nonce => Fin k × Fin m
  | .fresh => Fin k × (Fin k × Fin m)

/-- Value types: keys and nonces in `V`, fresh names in the range `R` of the hash. -/
abbrev bhfVal (V R : Type) : BHFSym → Type
  | .fresh => R
  | _ => V

/-- The index types are finite. -/
instance bhfIdx.fintype (k m : ℕ) (s : BHFSym) : Fintype (bhfIdx k m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance bhfIdx.decEq (k m : ℕ) (s : BHFSym) : DecidableEq (bhfIdx k m s) := by
  cases s <;> infer_instance

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]

/-- The value types are finite. -/
instance bhfVal.fintype (s : BHFSym) : Fintype (bhfVal V R s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance bhfVal.nonempty (s : BHFSym) : Nonempty (bhfVal V R s) := by
  cases s <;> infer_instance

variable (k m V R) in
/-- The names of the BasicHash tags with `k` identities, `m` sessions, keys and nonces in `V`
and fresh names in `R`. -/
noncomputable abbrev bhfNames : NameSig where
  Sym := BHFSym
  Idx := bhfIdx k m
  Val := bhfVal V R

variable (k m V R) in
/-- The function signature with the keyed function `H`: data in `R`, the function symbol that
puts a fresh name `r` into the message `r` as data, and one hash with `h(x, k[v]) = H v x`. -/
noncomputable abbrev bhfFun (H : V → Msg (bhfNames k m V R) R → R) : FunSig (bhfNames k m V R) where
  D := R
  Fn := Unit
  Hs := Unit
  fn _ x := match nameValOf (N := bhfNames k m V R) BHFSym.fresh x with
    | some v => .dat v
    | none => .empty
  hash _ x key := match nameValOf (N := bhfNames k m V R) BHFSym.key key with
    | some v => .dat (H v x)
    | none => .empty

variable (k m) in
/-- The actions of the tags: the tag session `(i, j)`. -/
abbrev bhTagActs : ActSig where
  Act := Unit
  Ix _ := Fin k × Fin m

/-- **The BasicHash tags.** The tag `T(i, j)` outputs `⟨n[i, j], h(n[i, j], key[i])⟩`. -/
noncomputable def bhTags (F : FunSig (bhfNames k m V R)) (h : F.Hs) :
    SqProto (bhfNames k m V R) F (bhTagActs k m) where
  cond _ _ := .bool true
  out _ ij :=
    .pair (.name BHFSym.nonce ij) (.hash h (.name BHFSym.nonce ij) (.name BHFSym.key ij.1))
  dep _ _ _ _ := false

variable (k m V R) in
/-- The hash points of the tags: `(i, (i, j))`, with the fresh name `fresh[i, (i, j)]`. -/
noncomputable abbrev bhSpot (H : V → Msg (bhfNames k m V R) R → R) :
    NameSpot (bhfNames k m V R) (bhfFun k m V R H) where
  k := BHFSym.key
  n := BHFSym.nonce
  r := BHFSym.fresh
  h₀ := ()
  femb := ()
  ρ := fun p => p
  S := Finset.univ.image fun ij : Fin k × Fin m => (ij.1, ij)

/-- The keys of the tags occur only at the hash points. -/
theorem bhTags_namePos (H : V → Msg (bhfNames k m V R) R → R) :
    (bhTags (bhfFun k m V R H) ()).NamePos (bhSpot k m V R H) := by
  intro a ij
  simp [bhTags, bhSpot, STm.NamePos, STm.keyIdx]

/-- The tags have `k · m · (m - 1)` ordered pairs of hash points with the same key and different
nonces. -/
theorem bhSpot_collCard (H : V → Msg (bhfNames k m V R) R → R) :
    (bhSpot k m V R H).collCard = k * (m * m - m) := by
  let φ : Fin k × (Fin m × Fin m) →
      (Fin k × (Fin k × Fin m)) × (Fin k × (Fin k × Fin m)) :=
    fun x => ((x.1, (x.1, x.2.1)), (x.1, (x.1, x.2.2)))
  have hφ : Function.Injective φ := by
    intro x y h
    simp only [φ, Prod.mk.injEq] at h
    grind
  have hP : (bhSpot k m V R H).collPairs =
      (Finset.univ ×ˢ (Finset.univ : Finset (Fin m)).offDiag).image φ := by
    ext ⟨⟨i, i', j⟩, ⟨l, l', j'⟩⟩
    simp [NameSpot.collPairs, bhSpot, φ]
    grind
  rw [NameSpot.collCard, hP]
  exact (Finset.card_image_of_injective _ hφ).trans (by simp [Finset.offDiag_card])

open Classical in
/-- **Fresh names for the BasicHash tags.** The tags of BasicHash and the tags whose hash
`h(n[i, j], key[i])` is the fresh name `fresh[i, (i, j)]` are equivalent with bound the PRF
advantage of `G κ (i, x) = H (κ i) x` against `prfRed` plus `k · m · (m - 1) / |V|`, the
number of ordered pairs of sessions of one identity over the number of nonce values. -/
theorem bhTags_prf_names (H : V → Msg (bhfNames k m V R) R → R) :
    Indist (bhTags (bhfFun k m V R H) ()).sys
      ((bhTags (bhfFun k m V R H) ()).toFresh (bhSpot k m V R H)).sys fun _ Z =>
        PRF_q_Advantage
          (fun (κ : Fin k → V) (q : HQuery (bhfFun k m V R H) BHFSym.key) => H (κ q.1) q.2)
          (prfRed (bhTags (bhfFun k m V R H) ()) BHFSym.key Msg.dat Z) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have h := prf_names _ (bhSpot k m V R H) (bhTags_namePos H) (by simp) (by simp)
    Msg.dat (fun v => by simp [nameValOf]) (fun _ _ h => h)
    (fun (κ : Fin k → V) (q : HQuery (bhfFun k m V R H) BHFSym.key) => H (κ q.1) q.2)
    fun _ _ _ => by simp [nameValOf]
  rwa [bhSpot_collCard] at h

end Examples

end CatCrypt.Crypto.SquirrelLogic

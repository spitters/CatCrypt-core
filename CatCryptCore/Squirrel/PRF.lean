/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Squirrel.Examples.BasicHashFlow
public import CatCryptCore.Squirrel.CryptoRule.Games.PRF

/-!
# The `prf` rule of Squirrel's logic with a concrete bound

A protocol whose names of symbol `k` occur only as keys of the hash `h₀` (`SqProto.KeyPos`)
runs, with the hash `h₀(_, k[i])` answered by an oracle, as an oracle protocol
(`SqProto.toOProt`) over the PRF game of a keyed function `G` whose key is the family `κ` of the
values of the names `k[i]`, with `h₀(m, k[κ i]) = enc (G κ (i, m))`. The oracle protocol is the
oracle protocol of the PRF simulator `SqProto.prfSim` of the generic `crypto` rule. The rule
replaces every `h₀(_, k[i])` by a random function of `(i, m)`, with bound the PRF advantage of
`G` against an explicit reduction. For the multi-key function `G κ (i, m) = H (κ i) m` the hybrid
over the keys of `CatCryptCore.Crypto.MultiKeyPRF` bounds that advantage by a sum of PRF
advantages of `H`.

## Main results

* `STm.KeyPos`, `SqProto.KeyPos` — the condition that `k` occurs only in key position of `h₀`;
  it is decidable.
* `STm.prfSimR`, `SqProto.prfSimR` — the simulator over the raw interface of the PRF
  equivalence; `STm.simNames_prfSimR`, `STm.proj_prfSimR` — its term of a term in which `k`
  occurs only in key position samples no name of `k` and denotes the term on the real side.
* `SqProto.prfSimR_deduces` — the simulator deduces the protocol against the real side of the
  PRF equivalence when its budget is within the call bound, by `SimProto.deduces_of_proj_budget`.
* `STm.sim_prfSimR`, `SqProto.mapQA_oprot_prfSimR`, `prfRawAdv_reduction` — with its raw queries
  decoded, the simulator over the raw interface is the PRF simulator `SqProto.prfSim`, and the
  PRF reduction of its reduction is `prfRed`.
* `SqProto.toOProt` — the oracle protocol of the simulator: the protocol with the hash
  `h₀(_, k[i])` asked as the query `(i, m)`; it draws the names at its first activation.
* `SqProto.hashToRF` — the system of the protocol with `h₀(_, k[i])` replaced by independent
  random functions.
* `prfRed P k enc Z` — the reduction: the environment `Z` run against `P.toOProt k enc`.
* `prf_rule` — `P` realizes `P.hashToRF k enc` with bound `PRF_q_Advantage G (prfRed P k enc Z)`:
  the left half of the `crypto` rule at the PRF equivalence with call bound the budget of the
  simulator, whose right world is the system of `P.toOProt k enc` over the random function.
* `prf_rule_both` — `prf` applied to both sides of an equivalence whose random-function worlds
  are equivalent, the form in which Squirrel uses the rule once per projection.

The section `Examples` instantiates the rule at BasicHash (`basicHash_prf`), at an environment
that chooses the identity of a tag after seeing an earlier output (`basicHash_prf_adaptive`), at
a hash with a one-point range, whose PRF advantage is `0` (`prfAdvantage_unit`,
`basicHash_prf_unit`), and at the hash `H v x = v`, which ignores the message
(`basicHash_prf_constHash`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PRPPRF
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Key positions -/

namespace STm

variable {V : Type} [DecidableEq F.Hs]

/-- The name symbol `k` occurs in the term only as the key of the hash `h₀`: in subterms
`h₀(t, k[i])`. -/
def KeyPos (k : N.Sym) (h₀ : F.Hs) : STm N F V → Bool
  | name s _ => !decide (s = k)
  | cst _ => true
  | bool _ => true
  | fn _ t => t.KeyPos k h₀
  | hash h t u => t.KeyPos k h₀ && match u.keyIdx k with
    | some _ => decide (h = h₀)
    | none => u.KeyPos k h₀
  | pair t u => t.KeyPos k h₀ && u.KeyPos k h₀
  | fst t => t.KeyPos k h₀
  | snd t => t.KeyPos k h₀
  | ite c t e => c.KeyPos k h₀ && t.KeyPos k h₀ && e.KeyPos k h₀
  | eq t u => t.KeyPos k h₀ && u.KeyPos k h₀
  | input => true
  | var _ => true

/-- A finite disjunction of terms in which `k` occurs only as the key of `h₀` is such a term. -/
theorem keyPos_anyOf {α : Type} (k : N.Sym) (h₀ : F.Hs) (L : List α) (c : α → STm N F V)
    (hc : ∀ a ∈ L, (c a).KeyPos k h₀ = true) : (STm.anyOf L c).KeyPos k h₀ = true := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp only [KeyPos, Bool.and_eq_true]
    grind

end STm

/-- The name symbol `k` occurs in the conditions and outputs of `P` only as the key of the hash
`h₀`. -/
def SqProto.KeyPos [DecidableEq F.Hs] (P : SqProto N F A) (k : N.Sym) (h₀ : F.Hs) : Prop :=
  ∀ a i, (P.cond a i).KeyPos k h₀ = true ∧ (P.out a i).KeyPos k h₀ = true

/-! ## The simulator over the raw interface deduces the protocol -/

section RawSim

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic

variable {R : Type} [Fintype R] [Nonempty R]

/-- The simulator term over the raw interface of a protocol term for the PRF equivalence: every
hash under a name of `k`, `h(t, k[i])`, becomes the call of the oracle at the offset `i` with
argument `t`. -/
noncomputable def STm.prfSimR [DecidableEq (SqMsg F)] (k : N.Sym) (enc : R → SqMsg F) :
    STm N F Empty → DTm (prfRawIface k enc) A
  | .name s i => .name s i
  | .cst d => .cst d
  | .bool b => .bool b
  | .fn f t => .fn f (prfSimR k enc t)
  | .hash h t u => match u.keyIdx k with
    | some i => .call () i fun _ => prfSimR k enc t
    | none => .hash h (prfSimR k enc t) (prfSimR k enc u)
  | .pair t u => .pair (prfSimR k enc t) (prfSimR k enc u)
  | .fst t => .fst (prfSimR k enc t)
  | .snd t => .snd (prfSimR k enc t)
  | .ite c t e => .ite (prfSimR k enc c) (prfSimR k enc t) (prfSimR k enc e)
  | .eq t u => .eq (prfSimR k enc t) (prfSimR k enc u)
  | .input => .input
  | .var x => x.elim

/-- The simulator term over the raw interface has no `prev` node. -/
theorem STm.prevFree_prfSimR [DecidableEq (SqMsg F)] (k : N.Sym) (enc : R → SqMsg F)
    (t : STm N F Empty) : (STm.prfSimR (A := A) k enc t).PrevFree := by
  induction t with
  | hash h t u iht ihu =>
    simp only [prfSimR]
    split
    · exact fun _ => iht
    · exact ⟨iht, ihu⟩
  | var x => exact x.elim
  | _ => simp_all [STm.prfSimR, DTm.PrevFree]

/-- The program of a raw query of the PRF equivalence over the PRF game: the query `prfDec` of
the raw query, with the answer `r` read as the value of `enc r`. -/
noncomputable def prfImpl [DecidableEq (SqMsg F)] (k : N.Sym) (enc : R → SqMsg F)
    (x : (prfRawIface k enc).Q) : OracleAdv (HQuery F k) R (prfRawIface k enc).A :=
  .query (prfDec k enc x) fun r => .ret [msgVal (enc r)]

/-- **The program of the simulator term over the raw interface, with the raw queries asked over
the PRF game, is the program of the PRF simulator term.** -/
theorem STm.sim_prfSimR [DecidableEq (SqMsg F)] (k : N.Sym) (enc : R → SqMsg F)
    (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (t : STm N F Empty)
    (env : List (SqMsg F)) :
    ((STm.prfSimR (A := A) k enc t).sim ν h inp env).subst (prfImpl k enc) =
      (t.prfSim k enc).sim ν h inp env := by
  induction t with
  | hash g t u iht ihu =>
    cases hu : u.keyIdx k with
    | some i =>
      simp only [STm.prfSimR, STm.prfSim, hu, DTm.sim, DTm.seqArgs, OracleAdv.subst_bind,
        OracleAdv.subst_ret, iht, prfImpl, OracleAdv.subst_query]
      congr 1
    | none =>
      simp only [STm.prfSimR, STm.prfSim, hu, DTm.sim, OracleAdv.subst_bind,
        OracleAdv.subst_ret, iht, ihu]
  | ite c t e ihc iht ihe =>
    simp only [STm.prfSimR, STm.prfSim, DTm.sim, OracleAdv.subst_bind, ihc]
    congr 1
    funext b
    split
    · exact iht
    · exact ihe
  | var x => exact x.elim
  | _ => simp_all [STm.prfSimR, STm.prfSim, DTm.sim, OracleAdv.subst_bind, OracleAdv.subst_ret]

/-- The simulator over the raw interface of a protocol for the PRF equivalence: the simulator
terms `STm.prfSimR` of its conditions and outputs. -/
noncomputable def SqProto.prfSimR [DecidableEq (SqMsg F)] (P : SqProto N F A) (k : N.Sym)
    (enc : R → SqMsg F) : SimProto (prfRawIface k enc) A where
  cond a i := STm.prfSimR k enc (P.cond a i)
  out a i := STm.prfSimR k enc (P.out a i)
  dep := P.dep

/-- The program of one activation of the simulator over the raw interface, with the raw queries
asked over the PRF game, is the program of the PRF simulator. -/
theorem SqProto.prog_prfSimR [DecidableEq (SqMsg F)] (P : SqProto N F A) (k : N.Sym)
    (enc : R → SqMsg F) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    ((SqProto.prfSimR P k enc).prog ν h e).subst (prfImpl k enc) =
      (P.prfSim k enc).prog ν h e := by
  unfold SimProto.prog
  by_cases hen : (P.prfSim k enc).Enabled h e.act e.ix
  · rw [ite_eq_left (show (SqProto.prfSimR P k enc).Enabled h e.act e.ix from hen),
      ite_eq_left hen, OracleAdv.subst_bind]
    simp only [SqProto.prfSimR, SqProto.prfSim, apply_ite (OracleAdv.subst _),
      OracleAdv.subst_bind, OracleAdv.subst_ret]
    rw [STm.sim_prfSimR]
    congr 1
    funext c
    split
    · rw [STm.sim_prfSimR]
    · rfl
  · rw [ite_eq_right (show ¬ (SqProto.prfSimR P k enc).Enabled h e.act e.ix from hen),
      ite_eq_right hen]
    rfl

open Classical in
/-- A term in which `k` occurs only as the key of `h₀` has a simulator term over the raw
interface that samples no name of `k`. -/
theorem STm.simNames_prfSimR [DecidableEq F.Hs] (k : N.Sym) (h₀ : F.Hs) (enc : R → SqMsg F)
    (q : ℕ) (t : STm N F Empty) (ht : t.KeyPos k h₀ = true) :
    (STm.prfSimR (A := A) k enc t).SimNames (prfEquiv k h₀ enc q).L := by
  induction t with
  | hash h t u iht ihu =>
    simp only [STm.KeyPos, Bool.and_eq_true] at ht
    simp only [prfSimR]
    split
    · exact fun _ => iht ht.1
    · rename_i hu
      rw [hu] at ht
      exact ⟨iht ht.1, ihu ht.2⟩
  | var x => exact x.elim
  | _ => simp_all [STm.prfSimR, DTm.SimNames, STm.KeyPos, prfEquiv, EquivSide.ofTmpl,
      SlotSpec.lens, nameLens, prfSpec]

open Classical in
/-- On the real side of the PRF equivalence, the simulator term over the raw interface of a term
in which `k` occurs only as the key of `h₀` denotes the term. -/
theorem STm.proj_prfSimR [DecidableEq F.Hs] (k : N.Sym) (h₀ : F.Hs) (enc : R → SqMsg F)
    (q : ℕ) (t : STm N F Empty) (ht : t.KeyPos k h₀ = true) :
    (STm.prfSimR (A := A) k enc t).proj (prfEquiv k h₀ enc q).L [] = t := by
  induction t with
  | hash h t u iht ihu =>
    simp only [STm.KeyPos, Bool.and_eq_true] at ht
    simp only [prfSimR]
    split
    · rename_i i hu
      rw [hu] at ht
      have hh : h = h₀ := by simpa using ht.2
      subst hh
      obtain rfl := STm.eq_name_of_keyIdx hu
      simp only [DTm.proj, iht ht.1]
      rfl
    · rename_i hu
      rw [hu] at ht
      simp [DTm.proj, iht ht.1, ihu ht.2]
  | var x => exact x.elim
  | _ => simp_all [STm.prfSimR, DTm.proj, STm.KeyPos]

open Classical in
/-- **The simulator over the raw interface deduces the protocol.** If `k` occurs in `P` only as
the key of `h₀` and the budget of the simulator is at most `q`, the simulator deduces `P` against
the real side of the PRF equivalence at the bound `q`. -/
theorem SqProto.prfSimR_deduces {_ : DecidableEq F.Hs} (P : SqProto N F A) (k : N.Sym)
    (h₀ : F.Hs) (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (q : ℕ)
    (hq : (SqProto.prfSimR P k enc).budget ≤ q) :
    (SqProto.prfSimR P k enc).Deduces (prfEquiv k h₀ enc q).L P
      ((SqProto.prfSimR P k enc).budgetInv (prfEquiv k h₀ enc q).L
        (fun ν => (prfSpec (prfExt k enc) k h₀ q).Reach (fun _ => q) (fun _ => 0)
          ((prfSpec (prfExt k enc) k h₀ q).lens.get ν))
        ((prfSpec (prfExt k enc) k h₀ q).cntSum (fun _ => q) (fun _ => 0))
        (SqProto.prfSimR P k enc).budget fun _ _ => True) :=
  SimProto.deduces_of_proj_budget (prfSpec (prfExt k enc) k h₀ q) (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) _ P _ (fun _ => hq) (fun _ _ _ _ _ => rfl)
    (fun _ _ => ⟨STm.prevFree_prfSimR k enc _, STm.prevFree_prfSimR k enc _⟩)
    (fun a i => STm.proj_prfSimR k h₀ enc q _ (hP a i).1)
    (fun a i => STm.proj_prfSimR k h₀ enc q _ (hP a i).2) rfl
    (fun a i => ⟨STm.simNames_prfSimR k h₀ enc q _ (hP a i).1,
      STm.simNames_prfSimR k h₀ enc q _ (hP a i).2⟩)
    (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun ν h e _ _ => SimProto.stepPreP_of_forall _ _ _ (fun _ _ _ _ _ => ⟨trivial, rfl⟩) ν h e)

end RawSim

/-! ## The oracle form -/

namespace SqProto

variable {R : Type}

/-- **The protocol over the hash oracle**: the oracle protocol of the PRF simulator. Its state is
the valuation of the names, drawn at the first activation, and the history; each activation runs
the program `SimProto.prog` of the simulator, which asks `h₀(m, k[i])` as the query `(i, m)`. -/
noncomputable def toOProt (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    OProt (Option (NameVal N) × SqHist F A) (SqEv F A) (SqOut F) (HQuery F k) R :=
  (P.prfSim k enc).oprot

open Classical in
/-- The system of `P` with every hash `h₀(_, k[i])` replaced by a random function, independent
for distinct indices `i`: the oracle protocol `P.toOProt k enc` over the random-function
game. -/
noncomputable def hashToRF [Fintype R] [Nonempty R] (P : SqProto N F A) (k : N.Sym)
    (enc : R → SqMsg F) :
    Sys (Option Unit × ((Option (NameVal N) × SqHist F A) × List (HQuery F k × R)))
      (SqEv F A) (SqOut F) :=
  (P.toOProt k enc).sys (rfKeyedGame (HQuery F k) R)

end SqProto

/-- Sampling from a bound probability mass function is sampling the first value and then from
its continuation. -/
theorem sampleFrom_ofPMF_bind {α β : Type} (p : PMF α) (f : α → PMF β) :
    sampleFrom (ofPMF (p.bind f)) =
      SPComp.bind (sampleFrom (ofPMF p)) fun a => sampleFrom (ofPMF (f a)) := by
  rw [sampleFrom_bind_sampleFrom]
  congr 1
  simp only [ofPMF, CatCrypt.Prob.SDistr.bind, PMF.map_bind, PMF.bind_map, Function.comp_def]

/-- Sampling from a point mass is returning its point. -/
theorem sampleFrom_ofPMF_pure {α : Type} (a : α) :
    sampleFrom (ofPMF (PMF.pure a)) = SPComp.pure a := by
  rw [← sampleFrom_pure]
  congr 1
  simp [ofPMF, CatCrypt.Prob.SDistr.pure, PMF.pure_map]

/-- **The reduction of `prf`**: the environment `Z` run against the oracle form of `P`. -/
noncomputable def prfRed {R : Type} (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : OracleAdv (HQuery F k) R Bool :=
  (P.toOProt k enc).reduction Z

/-- **The oracle form of the PRF simulator is the simulator over the raw interface with its
queries decoded.** -/
theorem SqProto.mapQA_oprot_prfSimR [DecidableEq (SqMsg F)] {R : Type} [Fintype R] [Nonempty R]
    (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    (SqProto.prfSimR P k enc).oprot.mapQA (prfDec k enc) (fun r => [msgVal (enc r)]) =
      P.toOProt k enc := by
  simp only [OProt.mapQA, SqProto.toOProt, SimProto.oprot, simOProt]
  congr 1
  funext t e
  rcases t with ⟨_ | ν, s⟩
  · simp only [OracleAdv.subst_rand, OracleAdv.subst_bind, OracleAdv.subst_ret,
      ← SqProto.prog_prfSimR]
    rfl
  · simp only [OracleAdv.subst_bind, OracleAdv.subst_ret, ← SqProto.prog_prfSimR]
    rfl

/-- **The reduction of `prf` is the PRF reduction of the reduction against the simulator over the
raw interface.** -/
theorem prfRawAdv_reduction [DecidableEq (SqMsg F)] {R : Type} [Fintype R] [Nonempty R]
    (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prfRawAdv k enc ((SqProto.prfSimR P k enc).oprot.reduction Z) = prfRed P k enc Z := by
  rw [prfRed, ← SqProto.mapQA_oprot_prfSimR P k enc, OProt.reduction_mapQA]
  exact OracleAdv.mapQueryAnswer_eq_subst _ _ _

open Classical in
/-- **The `prf` rule.** If the name symbol `k` occurs in `P` only as the key of the hash `h₀`,
and `h₀(m, k[κ i]) = enc (G κ (i, m))`, then `P` realizes the system `P.hashToRF k enc`, in
which `h₀(_, k[_])` is a random function of the index and the message, with bound at the
environment `Z` the PRF advantage of `G` against the reduction `prfRed P k enc Z`. It is the left
half of the `crypto` rule at the PRF equivalence, with the simulator `P.prfSim k enc`. -/
theorem prf_rule {_ : DecidableEq F.Hs} {R : Type} [Fintype R] [Nonempty R] (P : SqProto N F A)
    (k : N.Sym) (h₀ : F.Hs) (hP : P.KeyPos k h₀) (enc : R → SqMsg F)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) :
    Indist P.sys (P.hashToRF k enc) fun _ Z => PRF_q_Advantage G (prfRed P k enc Z) := by
  have h1 := crypto_rule_left (prfEquiv k h₀ enc (SqProto.prfSimR P k enc).budget) P _
    (SqProto.prfSimR_deduces P k h₀ hP enc _ le_rfl)
  have h2 : Indist ((SqProto.prfSimR P k enc).oprot.sys
      (prfEquiv k h₀ enc (SqProto.prfSimR P k enc).budget).R.game) (P.hashToRF k enc)
      fun _ _ => 0 := by
    intro ζ Z
    change adv _ _ Z ≤ 0
    rw [adv_eq]
    erw [OProt.prTrue_view_sys, OProt.prTrue_view_sys,
      accept_prfR k h₀ enc _ _ ((SqProto.prfSimR P k enc).isQueryBound_reduction_budget Z),
      prfRawAdv_reduction]
    exact (absDiff_self _).le
  have hc : ∀ (o : Unit) (ix : N.Idx k) (ms : Fin 1 → SqMsg F),
      (fun x => if wfSlot (prfExt k enc) (fun _ : Unit => 1) x = none then 1 else 0)
        ((prfRawIface k enc).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (prfExt k enc) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × N.Idx k) ms
    change (if wfSlot (prfExt k enc) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × N.Idx k), SlotSpec.argVals (prfExt k enc) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono ((h1.trans h2) ζ) fun Z => le_of_eq ?_
  refine (add_zero _).trans ((prfEquiv_adv k h₀ enc G hG _ _
    ((SqProto.prfSimR P k enc).isQueryBoundBy_reduction_zero _ hc Z)
    ((SqProto.prfSimR P k enc).isQueryBound_reduction_budget Z)).trans ?_)
  rw [prfRawAdv_reduction]

open Classical in
/-- **`prf` on both sides.** If `k` occurs only as the key of `h₀` in `P` and in `Q`, and the
random-function worlds of `P` and `Q` are at distance `δ`, then `P` and `Q` are equivalent with
the bounds of `prf_rule` for both protocols added to `δ`. -/
theorem prf_rule_both {_ : DecidableEq F.Hs} {R : Type} [Fintype R] [Nonempty R]
    (P Q : SqProto N F A) (k : N.Sym) (h₀ : F.Hs) (hP : P.KeyPos k h₀) (hQ : Q.KeyPos k h₀)
    (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (δ : SqBound F A)
    (hRF : Indist (P.hashToRF k enc) (Q.hashToRF k enc) δ) :
    Indist P.sys Q.sys fun ζ Z =>
      PRF_q_Advantage G (prfRed P k enc Z) + δ ζ Z + PRF_q_Advantage G (prfRed Q k enc Z) := by
  have h1 := (prf_rule P k h₀ hP enc G hG).trans hRF
  have h2 := prf_rule Q k h₀ hQ enc G hG
  exact h1.trans fun ζ' => (h2 ζ').symm

/-! ## Examples -/

namespace Examples

/-- The function signature of BasicHash with the keyed function `H`: data in `R`, no function
symbol, one hash symbol with `h(x, k[v]) = H v x`. -/
abbrev bhFun (k m : ℕ) (V R : Type) [Fintype V] [Nonempty V]
    (H : V → Msg (bhNames k m V) R → R) : FunSig (bhNames k m V) where
  D := R
  Fn := Empty
  Hs := Unit
  fn f := f.elim
  hash _ x key := match key with
    | .name _ v => .dat (H v x)
    | _ => .empty

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V]

/-- The reader's condition of BasicHash reads the keys only in key position. -/
theorem keyPos_bhExists (H : V → Msg (bhNames k m V) R → R) :
    STm.KeyPos BHSym.key () (bhExists (F := bhFun k m V R H) ()) = true := by
  unfold bhExists
  exact STm.keyPos_anyOf _ _ _ _ fun _ _ => by simp [STm.KeyPos, bhCheck, STm.keyIdx]

open Classical in
/-- The keys of BasicHash occur only in key position of its hash. -/
theorem basicHash_keyPos (H : V → Msg (bhNames k m V) R → R) :
    (basicHash (bhFun k m V R H) ()).KeyPos BHSym.key () := by
  intro a i
  cases a
  · simp [STm.KeyPos, STm.keyIdx]
  · simp [STm.KeyPos, keyPos_bhExists H]
  · simp [STm.KeyPos, keyPos_bhExists H]

variable [Fintype R] [Nonempty R]

open Classical in
/-- **`prf` on BasicHash.** BasicHash realizes BasicHash with the hash under the keys replaced
by a random function, with bound the PRF advantage of the keyed function
`G κ (i, x) = H (κ i) x` against `prfRed`. -/
theorem basicHash_prf (H : V → Msg (bhNames k m V) R → R) :
    Indist (basicHash (bhFun k m V R H) ()).sys
      ((basicHash (bhFun k m V R H) ()).hashToRF BHSym.key Msg.dat) fun _ Z =>
        PRF_q_Advantage
          (fun (κ : Fin k → V) (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
          (prfRed (basicHash (bhFun k m V R H) ()) BHSym.key Msg.dat Z) :=
  prf_rule _ _ () (basicHash_keyPos H) _ _ fun _ _ _ => rfl

open Classical in
/-- An environment of BasicHash with two identities that chooses the identity of its second tag
session after seeing the output of the first: identity `0` first, then identity `1` when the
first output is not empty. -/
noncomputable def adaptiveEnv (H : V → Msg (bhNames 2 2 V) R → R) :
    Env (Strat (SqMsg (bhFun 2 2 V R H)) (SqEv (bhFun 2 2 V R H) (bhActs 2 2))
      (SqOut (bhFun 2 2 V R H))) (SqMsg (bhFun 2 2 V R H)) where
  input :=
    { rounds := 2
      init := .empty
      next z := SPComp.pure (z, ⟨BHAct.tag, (if z = .empty then 0 else 1, 0), .empty⟩)
      obs _ o := SPComp.pure o.2
      next_noFail _ := SPComp.pure_noFail _
      obs_noFail _ _ := SPComp.pure_noFail _ }
  heap := Heap.empty
  dist z := SPComp.pure (decide (z = .empty))

open Classical in
/-- **Adaptive identities (risk 1).** Against the environment that chooses the identity of a
tag after seeing an earlier output, the bound of `prf` is the PRF advantage against one
reduction, with no factor for guessing the identity. -/
theorem basicHash_prf_adaptive (H : V → Msg (bhNames 2 2 V) R → R) :
    Env.gap (view (basicHash (bhFun 2 2 V R H) ()).sys)
        (view ((basicHash (bhFun 2 2 V R H) ()).hashToRF BHSym.key Msg.dat)) (adaptiveEnv H) ≤
      PRF_q_Advantage
        (fun (κ : Fin 2 → V) (q : HQuery (bhFun 2 2 V R H) BHSym.key) => H (κ q.1) q.2)
        (prfRed (basicHash (bhFun 2 2 V R H) ()) BHSym.key Msg.dat (adaptiveEnv H)) :=
  basicHash_prf H _ (adaptiveEnv H)

/-- With a one-point range, the random function and every keyed function answer alike. -/
theorem run_rfOracle_unit {K D : Type} [DecidableEq D] (G : K → D → Unit) (κ : K)
    (B : OracleAdv D Unit Bool) (t : List (D × Unit)) :
    (OracleAdv.run rfOracle B t).map Prod.fst =
      (OracleAdv.run (keyedOracle G κ) B ()).map Prod.fst := by
  induction B generalizing t with
  | ret a => simp [PMF.pure_map]
  | rand p c ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query d c ih =>
    simp only [OracleAdv.run_query, keyedOracle, PMF.pure_bind, rfOracle]
    split
    · simp only [PMF.pure_bind]; exact ih () _
    · simp only [PMF.bind_map, Function.comp_def]
      rw [show PMF.uniformFintype Unit = PMF.pure () from PMF.ext fun x => by simp, PMF.pure_bind]
      exact ih () _

/-- **Falsification gate, perfect family (risk 8).** A keyed function with a one-point range
has PRF advantage `0` against every adversary. -/
theorem prfAdvantage_unit {K D : Type} [Fintype K] [Nonempty K] [DecidableEq D]
    (G : K → D → Unit) (B : OracleAdv D Unit Bool) : PRF_q_Advantage G B = 0 := by
  have h : realGame G B = rfGame B := by
    simp only [realGame, rfGame, ← run_rfOracle_unit G _ B [], PMF.bind_const]
  simp [PRF_q_Advantage, Advantage, h]

open Classical in
/-- **Falsification gate, perfect family (risk 8).** With a one-point range of the hash,
BasicHash and its random-function world are at distance `0`. -/
theorem basicHash_prf_unit (H : V → Msg (bhNames k m V) Unit → Unit) :
    Indist (basicHash (bhFun k m V Unit H) ()).sys
      ((basicHash (bhFun k m V Unit H) ()).hashToRF BHSym.key Msg.dat) fun _ _ => 0 := by
  intro ζ
  refine DistC.mono (basicHash_prf H ζ) fun Z => ?_
  simp only [prfAdvantage_unit, le_refl]

open Classical in
/-- **Falsification gate, a concrete keyed hash (risk 8).** BasicHash over Boolean names with
the hash `H v x = v`, which ignores the message: the rule holds with the PRF advantage of
`G κ (i, x) = κ i`, a function that a distinguisher tells from a random function with two
queries at one index. -/
theorem basicHash_prf_constHash :
    Indist (basicHash (bhFun 1 2 Bool Bool fun v _ => v) ()).sys
      ((basicHash (bhFun 1 2 Bool Bool fun v _ => v) ()).hashToRF BHSym.key Msg.dat) fun _ Z =>
        PRF_q_Advantage
          (fun (κ : Fin 1 → Bool) (q : HQuery (bhFun 1 2 Bool Bool fun v _ => v) BHSym.key) =>
            κ q.1)
          (prfRed (basicHash (bhFun 1 2 Bool Bool fun v _ => v) ()) BHSym.key Msg.dat Z) :=
  basicHash_prf _

end Examples

end CatCrypt.Crypto.SquirrelLogic

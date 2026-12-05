/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody
public import CatCryptCore.GameLang.RunsInit
public import CatCryptCore.Crypto.UCRoundHybrid

/-!
# Hybrid over a replication index

The body `Body.hybrid i k b₁ b₀` runs `b₁` at the instances whose replication index `i` is below
the value of the parameter `k`, and `b₀` at the others. A package with such a body, read at the
valuations `ρ[k ↦ j]` for `j = 0, …, ρ n`, is a chain of hybrid games: at `k ↦ 0` every instance
runs `b₀`, and at `k ↦ ρ n`, when `i` is bound by `foreach i <= n`, every instance runs `b₁`.

* `Body.resolve k v` replaces every hybrid over the parameter `k` by its first branch (`v`
  true) or its second branch (`v` false); `Body.hybIdx k` lists the replication indices of the
  hybrids over `k`.
* `Body.lower_resolve` — the lowering of a body with its hybrids over `k` resolved to `v` is the
  lowering of the body at index values where `i < ρ k` is `v` for each of those hybrids.
* `OSet.hybOk`, `Pkg.hybOk` — the Boolean check that every hybrid over `k` of the initial oracle
  set has an index bound by a `foreach i <= n` that no outer `foreach` binds, and that no oracle
  set of a site has a hybrid over `k`; `Pkg.inst?_hybIdx_lt` — at such a package, the index of
  each hybrid over `k` of an available instance is below `ρ n`.
* `Pkg.realizes_resolve_false`, `Pkg.realizes_resolve_true` — a game and the game with its
  hybrids over `k` resolved are indistinguishable with bound `0`, at `ρ k = 0` and at
  `ρ n ≤ ρ k` under `Pkg.hybOk`.
* `hybridIntro s p i n k b₁` — the pass that replaces the body `b₀` at the path `p` of the oracle
  set of the site `s` by `hybrid i k b₁ b₀`, refused unless the hybrids over `k` resolve to the
  game and to the game with `b₁` at `p`, and `Pkg.hybOk` holds.
* `hybrid_ends` — the hybrid game at a valuation with `ρ k = 0` realizes the game, and at a
  valuation with `ρ n ≤ ρ k` the game with `b₁` at `p`, with bound `0`.
* `hybrid_sound` — the telescoping bound over the valuations `ρ[k ↦ j]`, `j < N`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Resolving the hybrids over a parameter -/

mutual

/-- The body with every hybrid over the parameter `k` replaced by its first branch (`v` true) or
its second branch (`v` false). -/
def Body.resolve (k : ParamId) (v : Bool) : Body S Imp → Body S Imp
  | .ret ms s => .ret ms s
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t b => .sample x t (b.resolve k v)
  | .assign x m b => .assign x m (b.resolve k v)
  | .letPat p m b₁ b₂ => .letPat p m (b₁.resolve k v) (b₂.resolve k v)
  | .setCell c m b => .setCell c m (b.resolve k v)
  | .ite c b₁ b₂ => .ite c (b₁.resolve k v) (b₂.resolve k v)
  | .find bs b => .find (Branches.resolve k v bs) (b.resolve k v)
  | .event e ms b => .event e ms (b.resolve k v)
  | .insert t ms b => .insert t ms (b.resolve k v)
  | .get t ps c b₁ b₂ => .get t ps c (b₁.resolve k v) (b₂.resolve k v)
  | .call xs q ms b => .call xs q ms (b.resolve k v)
  | .hybrid i n b₁ b₀ =>
    if n = k then (if v then b₁.resolve k v else b₀.resolve k v)
    else .hybrid i n (b₁.resolve k v) (b₀.resolve k v)

/-- `Body.resolve` in the bodies of the branches of a `find`. -/
def Branches.resolve (k : ParamId) (v : Bool) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c b rest => .cons us defd c (b.resolve k v) (Branches.resolve k v rest)

end

mutual

/-- The replication indices of the hybrids over the parameter `k` of a body. -/
def Body.hybIdx (k : ParamId) : Body S Imp → List RepIdx
  | .ret .. | .yield | .abort _ => []
  | .sample _ _ b | .assign _ _ b | .setCell _ _ b | .event _ _ b | .insert _ _ b
  | .call _ _ _ b => b.hybIdx k
  | .letPat _ _ b₁ b₂ | .ite _ b₁ b₂ | .get _ _ _ b₁ b₂ => b₁.hybIdx k ++ b₂.hybIdx k
  | .find bs b => Branches.hybIdx k bs ++ b.hybIdx k
  | .hybrid i n b₁ b₀ => (if n = k then [i] else []) ++ (b₁.hybIdx k ++ b₀.hybIdx k)

/-- `Body.hybIdx` of the bodies of the branches of a `find`. -/
def Branches.hybIdx (k : ParamId) : Branches S Imp → List RepIdx
  | .nil => []
  | .cons _ _ _ b rest => b.hybIdx k ++ Branches.hybIdx k rest

end

/-- `Branches.resolve` keeps the branch conditions. -/
theorem Branches.query_resolve (k : ParamId) (v : Bool) :
    ∀ bs : Branches S Imp, (Branches.resolve k v bs).query = bs.query
  | .nil => rfl
  | .cons us defd c b rest => by
    rw [Branches.resolve, Branches.query, Branches.query, Branches.query_resolve k v rest]

/-- `Branches.resolve` keeps the index variables of the branches. -/
theorem Branches.vars_resolve (k : ParamId) (v : Bool) (bs : Branches S Imp) (j : ℕ) :
    (Branches.resolve k v bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_resolve]

section Lower

variable (ρ : ParamVal) (ι : IdxEnv) (k : ParamId) (v : Bool)

mutual

/-- **Lowering of a resolved body.** At index values where `i < ρ k` is `v` for every hybrid
`hybrid i k _ _` of the body, the body with its hybrids over `k` resolved to `v` lowers to the
lowering of the body. -/
theorem Body.lower_resolve : ∀ b : Body S Imp,
    (∀ i ∈ b.hybIdx k, decide (ι.get i < ρ k) = v) → (b.resolve k v).lower ρ ι = b.lower ρ ι
  | .ret .., _ | .yield, _ | .abort _, _ => rfl
  | .sample x t b, h => by
    simp only [Body.resolve, Body.lower, Body.lower_resolve b (by simpa [Body.hybIdx] using h)]
  | .assign x m b, h => by
    simp only [Body.resolve, Body.lower, Body.lower_resolve b (by simpa [Body.hybIdx] using h)]
  | .setCell c m b, h => by
    simp only [Body.resolve, Body.lower, Body.lower_resolve b (by simpa [Body.hybIdx] using h)]
  | .event e ms b, h => by
    simp only [Body.resolve, Body.lower, Body.lower_resolve b (by simpa [Body.hybIdx] using h)]
  | .insert t ms b, h => by
    simp only [Body.resolve, Body.lower, Body.lower_resolve b (by simpa [Body.hybIdx] using h)]
  | .call xs q ms b, h => by
    simp only [Body.resolve, Body.lower, Body.lower_resolve b (by simpa [Body.hybIdx] using h)]
  | .letPat p m b₁ b₂, h => by
    simp only [Body.hybIdx, List.mem_append] at h
    simp only [Body.resolve, Body.lower, Body.lower_resolve b₁ (fun i hi => h i (.inl hi)),
      Body.lower_resolve b₂ (fun i hi => h i (.inr hi))]
  | .ite c b₁ b₂, h => by
    simp only [Body.hybIdx, List.mem_append] at h
    simp only [Body.resolve, Body.lower, Body.lower_resolve b₁ (fun i hi => h i (.inl hi)),
      Body.lower_resolve b₂ (fun i hi => h i (.inr hi))]
  | .get t ps c b₁ b₂, h => by
    simp only [Body.hybIdx, List.mem_append] at h
    simp only [Body.resolve, Body.lower, Body.lower_resolve b₁ (fun i hi => h i (.inl hi)),
      Body.lower_resolve b₂ (fun i hi => h i (.inr hi))]
  | .find bs b, h => by
    simp only [Body.hybIdx, List.mem_append] at h
    have hb := Body.lower_resolve b (fun i hi => h i (.inr hi))
    have hbs := Branches.lowerAt_resolve bs (fun i hi => h i (.inl hi))
    have hv : (Branches.resolve k v bs).vars = bs.vars := funext (Branches.vars_resolve k v bs)
    simp only [Body.resolve, Body.lower, hb, hbs]
    rw [Branches.query_resolve, hv]
    exact congrArg _ (funext fun r => by cases r <;> rfl)
  | .hybrid i n b₁ b₀, h => by
    simp only [Body.hybIdx, List.mem_append] at h
    have h₁ := Body.lower_resolve b₁ (fun i hi => h i (.inr (.inl hi)))
    have h₀ := Body.lower_resolve b₀ (fun i hi => h i (.inr (.inr hi)))
    by_cases hn : n = k
    · subst hn
      have hi := h i (.inl (by simp))
      cases v <;> simp_all [Body.resolve, Body.lower]
    · simp only [Body.resolve, Body.lower, hn, ↓reduceIte, h₁, h₀]

/-- `Body.lower_resolve` at the branches of a `find`. -/
theorem Branches.lowerAt_resolve : ∀ bs : Branches S Imp,
    (∀ i ∈ Branches.hybIdx k bs, decide (ι.get i < ρ k) = v) →
    ∀ j, Branches.lowerAt ρ ι (Branches.resolve k v bs) j = Branches.lowerAt ρ ι bs j
  | .nil, _, _ => rfl
  | .cons _ _ _ b _, h, 0 => by
    simp only [Branches.hybIdx, List.mem_append] at h
    exact Body.lower_resolve b (fun i hi => h i (.inl hi))
  | .cons _ _ _ _ rest, h, j + 1 => by
    simp only [Branches.hybIdx, List.mem_append] at h
    exact Branches.lowerAt_resolve rest (fun i hi => h i (.inr hi)) j

end

end Lower

variable (ρ : ParamVal)

/-! ## Indices of the hybrids of the instances -/

/-- Whether every hybrid over `k` of an oracle set has an index of `good` or bound inside by a
`foreach i <= n` whose index is not in `cur`, the indices bound outside. -/
def OSet.hybOk (k n : ParamId) (cur good : List RepIdx) : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.hybOk k n cur good && Q₂.hybOk k n cur good
  | .repl i n' Q =>
    Q.hybOk k n (cur ++ [i]) (if n' = n ∧ i ∉ cur then i :: good else good)
  | .decl _ _ b _ => (b.hybIdx k).all fun i => i ∈ good

/-- Whether every hybrid over `k` of the initial oracle set of a package has an index bound by a
`foreach i <= n` that no outer `foreach` binds, and no oracle set of a site has a hybrid over
`k`. -/
def Pkg.hybOk (k n : ParamId) (P : Pkg S Imp I) : Bool :=
  P.oracles.hybOk k n [] [] && P.sites.all fun e => e.2.allDecl fun _ b _ => (b.hybIdx k).isEmpty

/-- The value of a replication index bound last and nowhere before. -/
theorem IdxEnv.get_append_of_not_mem (ι : IdxEnv) (i : RepIdx) (x : ℕ)
    (h : i ∉ ι.map Prod.fst) : IdxEnv.get (ι ++ [(i, x)]) i = x := by
  unfold IdxEnv.get
  grind

/-- The instance of an oracle set passing `OSet.hybOk`: the index of each of its hybrids over
`k` is below `ρ n`. -/
theorem OSet.inst?_hybIdx_lt (k n : ParamId) : ∀ (Q : OSet S Imp I) (cur good : List RepIdx)
    (ιo : IdxEnv) (o : I.Orc) (ĩ : List ℕ) (ι' : IdxEnv) (xs : List (Var × S.Ty))
    (b : Body S Imp), Q.hybOk k n cur good = true → cur = ιo.map Prod.fst →
    (∀ j ∈ good, j ∈ cur ∧ ιo.get j < ρ n) → Q.inst? ρ ιo o ĩ = some (ι', xs, b) →
    ∀ j ∈ b.hybIdx k, ι'.get j < ρ n
  | .nil, _, _, _, _, _, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, cur, good, ιo, o, ĩ, ι', xs, b, hok, hcur, hgood, h => by
    simp only [OSet.hybOk, Bool.and_eq_true] at hok
    rw [OSet.inst?] at h
    cases h' : Q₁.inst? ρ ιo o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      exact OSet.inst?_hybIdx_lt k n Q₂ cur good ιo o ĩ ι' xs b hok.2 hcur hgood h
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      exact OSet.inst?_hybIdx_lt k n Q₁ cur good ιo o ĩ ι' xs b hok.1 hcur hgood h'
  | .repl _ _ _, _, _, _, _, [], _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .repl i n' Q, cur, good, ιo, o, x :: ĩ, ι', xs, b, hok, hcur, hgood, h => by
    rw [OSet.inst?] at h
    split at h
    · rename_i hx
      refine OSet.inst?_hybIdx_lt k n Q _ _ (ιo ++ [(i, x)]) o ĩ ι' xs b hok (by simp [hcur])
        ?_ h
      have hold : ∀ j ∈ good, j ∈ cur ++ [i] ∧ IdxEnv.get (ιo ++ [(i, x)]) j < ρ n :=
        fun j hj => by
          obtain ⟨h1, h2⟩ := hgood j hj
          refine ⟨List.mem_append_left _ h1, ?_⟩
          rw [IdxEnv.get_append_of_mem ιo _ j (hcur ▸ h1)]
          exact h2
      intro j hj
      split_ifs at hj with hc
      · rcases List.mem_cons.1 hj with rfl | hj
        · refine ⟨by simp, ?_⟩
          rw [IdxEnv.get_append_of_not_mem ιo j x (hcur ▸ hc.2)]
          exact hc.1 ▸ hx
        · exact hold j hj
      · exact hold j hj
    · cases h
  | .decl o' xs' b' g, cur, good, ιo, o, ĩ, ι', xs, b, hok, hcur, hgood, h => by
    rw [OSet.inst?] at h
    split at h
    · cases h
      intro j hj
      simp only [OSet.hybOk, List.all_eq_true, decide_eq_true_eq] at hok
      exact (hgood j (hok j hj)).2
    · cases h

/-- The available instance of a package passing `Pkg.hybOk`, at an availability that makes the
initial oracle set available at the empty indices only: the index of each of its hybrids over
`k` is below `ρ n`. -/
theorem Pkg.inst?_hybIdx_lt {k n : ParamId} {P : Pkg S Imp I} (hP : P.hybOk k n = true)
    {av : AvailMap} (hav : ∀ pre ι, av none pre = some ι → ι = []) {o : I.Orc} {ĩ : List ℕ}
    {ι' : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ av o ĩ = some (ι', xs, b)) : ∀ j ∈ b.hybIdx k, ι'.get j < ρ n := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, hav0, Q, hQ, hi⟩ := hsp
  simp only [Pkg.hybOk, Bool.and_eq_true, List.all_eq_true] at hP
  rcases sp with ⟨_ | s, pre⟩
  · obtain rfl := hav _ _ hav0
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact OSet.inst?_hybIdx_lt ρ k n P.oracles [] [] [] o _ ι' xs b hP.1 rfl (by simp) hi
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    obtain ⟨g, hg⟩ :=
      OSet.allDecl_inst? ρ _ e.2 _ _ _ (hP.2 e (List.mem_of_find?_eq_some he)) hi
    intro j hj
    simp only [List.isEmpty_iff] at hg
    simp [hg] at hj

/-! ## Realization of the resolved games -/

variable (enc : ExportEnc S I)

/-- **Realization from equal lowerings.** A game and the game with its bodies mapped by `T` are
indistinguishable with bound `0` when, on the states of an invariant kept by the calls, each
available instance has a body whose image under `T` lowers to its lowering. -/
theorem Pkg.realizes_mapBody_lower (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  refine Pkg.realizes_mapBody ρ enc G T id Inv h0 rfl (fun _ _ _ _ _ => rfl) hkeep
    fun st o i a ι xs b hst hi => ?_
  refine sim_bind_same ρ _ (fun _ s => sim_write ?_) _
  rw [hlow st o _ ι xs b hst hi]
  rfl

/-- The initial oracle set is available at the empty indices only: true initially and kept by
every call. -/
theorem Pkg.initAvail_keep (G : Game S I) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (r : DenSt S × CvRet (I.Res o) × List I.Ev)
    (hst : ∀ pre ι, st.avail none pre = some ι → ι = [])
    (hr : ((G.den ρ enc).body st o i a).Returns r) :
    ∀ pre ι, r.1.avail none pre = some ι → ι = [] := by
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hst
  · obtain ⟨⟨out, s'⟩, -, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    intro pre ι h
    apply hst pre ι
    rcases hs : out.2 with _ | s0 <;> simp_all [DenSt.after]

/-- **The hybrids at `ρ k = 0`.** A game and the game with its hybrids over `k` resolved to their
second branches are indistinguishable with bound `0` at a valuation with `ρ k = 0`. -/
theorem Pkg.realizes_resolve_false (G : Game S I) (k : ParamId) (hk : ρ k = 0) :
    Realizes (G.game ρ enc).sys ((G.mapBody (Body.resolve k false)).game ρ enc).sys
      fun _ _ => 0 :=
  Pkg.realizes_mapBody_lower ρ enc G _ (fun _ => True) trivial (fun _ _ _ _ _ _ _ => trivial)
    fun _ _ _ ι _ b _ _ => Body.lower_resolve ρ ι k false b fun i _ => by simp [hk]

/-- **The hybrids at `ρ n ≤ ρ k`.** A game passing `Pkg.hybOk k n` and the game with its hybrids
over `k` resolved to their first branches are indistinguishable with bound `0` at a valuation
with `ρ n ≤ ρ k`. -/
theorem Pkg.realizes_resolve_true (G : Game S I) (k n : ParamId) (hG : G.hybOk k n = true)
    (hk : ρ n ≤ ρ k) :
    Realizes (G.game ρ enc).sys ((G.mapBody (Body.resolve k true)).game ρ enc).sys
      fun _ _ => 0 :=
  Pkg.realizes_mapBody_lower ρ enc G _ (fun st => ∀ pre ι, st.avail none pre = some ι → ι = [])
    (Pkg.initSt_initAvail G)
    (fun st o i a r hst hr => Pkg.initAvail_keep ρ enc G st o i a r hst hr)
    fun _ _ _ ι _ b hst hi => Body.lower_resolve ρ ι k true b fun j hj => by
      have := Pkg.inst?_hybIdx_lt ρ hG hst hi j hj
      simp only [decide_eq_true_eq]
      omega

/-! ## The pass and its soundness -/

/-- **Hybrid introduction.** The package with the body `b₀` at the path `p` of the oracle set of
the site `s` replaced by `hybrid i k b₁ b₀`; refused when the path leads nowhere, when resolving
the hybrids over `k` does not give the package and the package with `b₁` at `p`, or when the
result does not pass `Pkg.hybOk k n`. -/
def hybridIntro (s : Option Site) (p : Path) (i : RepIdx) (n k : ParamId) (b₁ : Body S Imp)
    (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.at? s p with
  | none => none
  | some b₀ =>
    let H := P.replace s p (.hybrid i k b₁ b₀)
    if H.mapBody (Body.resolve k false) = P ∧ H.mapBody (Body.resolve k true) = P.replace s p b₁ ∧
        H.hybOk k n = true then some H else none

/-- **The ends of the hybrid.** The game `hybridIntro` returns realizes the game with bound `0` at
a valuation with `ρ k = 0`, and the game with `b₁` at the path at a valuation with `ρ n ≤ ρ k`. -/
theorem hybrid_ends {s : Option Site} {p : Path} {i : RepIdx} {n k : ParamId}
    {b₁ : Body S (ImpSig.empty S)} {G H : Game S I} (h : hybridIntro s p i n k b₁ G = some H) :
    (∀ ρ : ParamVal, ρ k = 0 → Realizes (H.game ρ enc).sys (G.game ρ enc).sys fun _ _ => 0) ∧
    (∀ ρ : ParamVal, ρ n ≤ ρ k →
      Realizes (H.game ρ enc).sys ((G.replace s p b₁).game ρ enc).sys fun _ _ => 0) := by
  unfold hybridIntro at h
  split at h
  · cases h
  · rename_i b₀ _
    dsimp only at h
    split_ifs at h with hc
    cases h
    obtain ⟨h0, h1, hok⟩ := hc
    refine ⟨fun ρ hk => ?_, fun ρ hk => ?_⟩
    · have := Pkg.realizes_resolve_false ρ enc (G.replace s p (.hybrid i k b₁ b₀)) k hk
      rwa [h0] at this
    · have := Pkg.realizes_resolve_true ρ enc _ k n hok hk
      rwa [h1] at this

/-- **Hybrid argument over a parameter.** If the game at `ρ[k ↦ j]` realizes the game at
`ρ[k ↦ j + 1]` with bound `ε j` for each `j < N`, the game at `ρ[k ↦ 0]` realizes the game at
`ρ[k ↦ N]` with bound `∑_{j<N} ε j`. -/
theorem hybrid_sound (H : Game S I) (k : ParamId) (N : ℕ)
    (ε : ℕ → (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℝ≥0∞)
    (hstep : ∀ j < N, Realizes (H.game (Function.update ρ k j) enc).sys
      (H.game (Function.update ρ k (j + 1)) enc).sys (ε j)) :
    Realizes (H.game (Function.update ρ k 0) enc).sys (H.game (Function.update ρ k N) enc).sys
      fun ζ Z => ∑ j ∈ Finset.range N, ε j ζ Z :=
  Realizes.hybrid (fun j => (H.game (Function.update ρ k j) enc).sys) ε N hstep

end CatCrypt.GameLang

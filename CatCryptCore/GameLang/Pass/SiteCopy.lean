/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Normalize
public import CatCryptCore.GameLang.Eagerize
public import CatCryptCore.GameLang.Seq

/-!
# Copying the oracle set of a site

CryptoVerif's `expand` copies the continuation of a test into both branches; when the
continuation outputs, the oracles made available by the output are copied too, so the expanded
game declares the same oracles at two sites, one returned to by each branch (Noise NK, game 4:
site 13 is a copy of site 4). The site-copy pass `siteCopy s s' q p` makes this split as a step
of the checker: it inserts a copy of the oracle set of the site `s` at a fresh site `s'` right
after `s`, and sends the returns to `s` of the body at the path `p` of the site `q` to `s'`.

The pass builds its result and accepts it through a static check of the copy (`siteCopyOk`):
the game with every return to `s'` sent back to `s` (`Body.mapRet`, `copySite`) is the game
with the site `s'` inserted after `s`, holding the oracle set of `s`; the result passes
`Pkg.wfB`; each oracle of the copied set is declared at one depth of replications
(`OSet.depthsOk`); and the sites `s` and `s'` have the same replication indices. Soundness is
proved once for the check, whatever the returns sent to `s'`.

**The proof.** A state of the game with the copy is sent to a state of the game without it by
merging the availability of `s'` into that of `s` (`AvailMap.merge`). Under the invariant of
the denotation (`Pkg.DenInv`) the index environments available at `s` and at `s'` for the same
index values are equal, since both carry the indices of the site; so the merge commutes with the
state after a return (`DenSt.mergeCopy_after`). An instance is looked up site by site, and for
one oracle at most one prefix of the indices can hold an instance of the copied set, so the
lookup in the game with the copy finds what the lookup at the merged availability finds
(`Pkg.siteFind_copy`), its body with its returns sent back (`Body.run_lower_mapRet`). The bound
is `0`.

## Main definitions

* `Body.mapRet`, `copySite` — returns sent through a map of sites.
* `OSet.declDepths`, `OSet.depthsOk` — the depths of the declarations of an oracle set.
* `siteCopyOk`, `siteCopyBuild`, `siteCopy` — the check, the construction and the pass.
* `PassCert.siteCopy`, `Step.siteCopy` — the certified pass and the step of the checker.

## Main results

* `Body.run_lower_mapRet` — the run of a body with its returns mapped.
* `Pkg.siteFind_copy` — the lookup of instances in the game with the copy.
* `siteCopyOk_sound`, `siteCopy_sound` — soundness at bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Returns sent through a map of sites -/

mutual

/-- The body with the site of every return mapped by `σ`. -/
def Body.mapRet (σ : Site → Site) : Body S Imp → Body S Imp
  | .ret ms s => .ret ms (σ s)
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (k.mapRet σ)
  | .assign x m k => .assign x m (k.mapRet σ)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.mapRet σ) (k₂.mapRet σ)
  | .setCell c m k => .setCell c m (k.mapRet σ)
  | .ite c k₁ k₂ => .ite c (k₁.mapRet σ) (k₂.mapRet σ)
  | .find bs k => .find (Branches.mapRet σ bs) (k.mapRet σ)
  | .event e ms k => .event e ms (k.mapRet σ)
  | .insert t ms k => .insert t ms (k.mapRet σ)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.mapRet σ) (k₂.mapRet σ)
  | .call xs q ms k => .call xs q ms (k.mapRet σ)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.mapRet σ) (b₀.mapRet σ)

/-- The branches of a `find` with the site of every return mapped by `σ`. -/
def Branches.mapRet (σ : Site → Site) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.mapRet σ) (Branches.mapRet σ rest)

end

/-- Mapping the returns keeps the conditions of a `find`. -/
theorem Branches.query_mapRet (σ : Site → Site) :
    ∀ bs : Branches S Imp, (Branches.mapRet σ bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.mapRet, Branches.query, Branches.query_mapRet σ rest]

/-- Mapping the returns keeps the index variables of the branches of a `find`. -/
theorem Branches.vars_mapRet (σ : Site → Site) (bs : Branches S Imp) (j : ℕ) :
    (Branches.mapRet σ bs).vars j = bs.vars j := by
  simp only [Branches.vars, Branches.query_mapRet]

section Lower

variable (ρ : ParamVal) {σs Q A : Type}
  (h : (op : CvOp S Imp) → σs → OracleAdv Q A (op.Res × σs))
  (σ : Site → Site) (ι : IdxEnv)

mutual

/-- **The run of a body with its returns mapped** is the run of the body, with the site of its
output mapped. -/
theorem Body.run_lower_mapRet : ∀ (b : Body S Imp) (s : σs),
    Prog.run h ((b.mapRet σ).lower ρ ι) s =
      (Prog.run h (b.lower ρ ι) s).bind fun r => .ret ((r.1.1, r.1.2.map σ), r.2)
  | .ret ms n, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc, OracleAdv.bind_ret]; rfl
  | .yield, s => rfl
  | .abort e, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc, OracleAdv.bind_ret]; rfl
  | .sample x t k, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc,
      Body.run_lower_mapRet k]
  | .assign x m k, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc,
      Body.run_lower_mapRet k]
  | .letPat p m k₁ k₂, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc]
    congr 1; funext r; congr 1; funext r'
    rcases r'.1 with _ | bs
    · exact Body.run_lower_mapRet k₂ _
    · simp only [Prog.run, OracleAdv.bind_assoc, Body.run_lower_mapRet k₁]
  | .setCell c m k, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc,
      Body.run_lower_mapRet k]
  | .ite c k₁ k₂, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc]
    congr 1; funext r
    split
    · exact Body.run_lower_mapRet k₁ _
    · exact Body.run_lower_mapRet k₂ _
  | .find bs k, s => by
    simp only [Body.mapRet, Body.lower]
    rw [Branches.query_mapRet]
    simp only [Prog.run, OracleAdv.bind_assoc]
    congr 1; funext r
    rcases r.1 with _ | jv
    · exact Body.run_lower_mapRet k _
    · dsimp only
      rw [Branches.vars_mapRet]
      simp only [Prog.run, OracleAdv.bind_assoc, Branches.run_lowerAt_mapRet bs]
  | .event e ms k, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc,
      Body.run_lower_mapRet k]
  | .insert t ms k, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc,
      Body.run_lower_mapRet k]
  | .get t ps c k₁ k₂, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc]
    congr 1; funext r
    rcases r.1 with _ | bs
    · exact Body.run_lower_mapRet k₂ _
    · simp only [Prog.run, OracleAdv.bind_assoc, Body.run_lower_mapRet k₁]
  | .call xs q ms k, s => by
    simp only [Body.mapRet, Body.lower, Prog.run, OracleAdv.bind_assoc,
      Body.run_lower_mapRet k]
  | .hybrid i n b₁ b₀, s => by
    simp only [Body.mapRet, Body.lower]
    split
    · exact Body.run_lower_mapRet b₁ _
    · exact Body.run_lower_mapRet b₀ _

/-- `Body.run_lower_mapRet` at the branches of a `find`. -/
theorem Branches.run_lowerAt_mapRet : ∀ (bs : Branches S Imp) (j : ℕ) (s : σs),
    Prog.run h ((Branches.mapRet σ bs).lowerAt ρ ι j) s =
      (Prog.run h (bs.lowerAt ρ ι j) s).bind fun r => .ret ((r.1.1, r.1.2.map σ), r.2)
  | .nil, _, _ => rfl
  | .cons _ _ _ k _, 0, s => Body.run_lower_mapRet k s
  | .cons _ _ _ _ rest, j + 1, s => Branches.run_lowerAt_mapRet rest j s

end

end Lower

/-! ## Depths of declarations -/

/-- The oracles declared by an oracle set, each with the number of replications above its
declaration. -/
def OSet.declDepths : OSet S Imp I → List (I.Orc × ℕ)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.declDepths ++ Q₂.declDepths
  | .repl _ _ Q => Q.declDepths.map fun d => (d.1, d.2 + 1)
  | .decl o _ _ _ => [(o, 0)]

/-- Whether each oracle of an oracle set is declared at one depth of replications. -/
def OSet.depthsOk (Q : OSet S Imp I) : Bool :=
  Q.declDepths.all fun a => Q.declDepths.all fun b => decide (a.1 = b.1 → a.2 = b.2)

/-- An instance of an oracle set is found at the depth of a declaration of the oracle. -/
theorem OSet.inst?_declDepths (ρ : ParamVal) : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc)
    (r : List ℕ), (Q.inst? ρ ι o r).isSome → (o, r.length) ∈ Q.declDepths
  | .nil, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ι, o, r, h => by
    simp only [OSet.inst?, Option.isSome_or, Bool.or_eq_true] at h
    simp only [OSet.declDepths, List.mem_append]
    exact h.imp (OSet.inst?_declDepths ρ Q₁ ι o r) (OSet.inst?_declDepths ρ Q₂ ι o r)
  | .repl i n Q, ι, o, v :: r, h => by
    simp only [OSet.inst?] at h
    split_ifs at h with hv
    · simp only [OSet.declDepths, List.mem_map, List.length_cons, Prod.mk.injEq]
      exact ⟨_, OSet.inst?_declDepths ρ Q _ o r h, rfl, rfl⟩
    · simp at h
  | .repl .., _, _, [], h => by simp [OSet.inst?] at h
  | .decl o' _ _ _, ι, o, r, h => by
    simp only [OSet.inst?] at h
    split_ifs at h with hc
    · obtain ⟨rfl, rfl⟩ := hc
      simp [OSet.declDepths]
    · simp at h

/-- In an oracle set whose oracles are declared at one depth each, the indices of two instances
of one oracle have one length. -/
theorem OSet.length_eq_of_inst? (ρ : ParamVal) {Q : OSet S Imp I} (hQ : Q.depthsOk = true)
    {ι ι' : IdxEnv} {o : I.Orc} {r r' : List ℕ} (h : (Q.inst? ρ ι o r).isSome)
    (h' : (Q.inst? ρ ι' o r').isSome) : r.length = r'.length := by
  simp only [OSet.depthsOk, List.all_eq_true, decide_eq_true_eq] at hQ
  exact hQ _ (OSet.inst?_declDepths ρ Q ι o r h) _ (OSet.inst?_declDepths ρ Q ι' o r' h') rfl

/-- Mapping the bodies keeps the depths of the declarations. -/
theorem OSet.declDepths_mapBody (T : Body S Imp → Body S Imp) :
    ∀ Q : OSet S Imp I, (Q.mapBody T).declDepths = Q.declDepths
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapBody, OSet.declDepths, OSet.declDepths_mapBody T Q₁,
      OSet.declDepths_mapBody T Q₂]
  | .repl i n Q => by simp only [OSet.mapBody, OSet.declDepths, OSet.declDepths_mapBody T Q]
  | .decl .. => rfl

/-! ## The check of a copy -/

/-- The map of sites of a copy: the copy `s'` to the site `s`. -/
def copySite (s s' : Site) (t : Site) : Site := if t = s' then s else t

/-- The sites of a package split at the first entry of the site `s`: the entries before it, its
oracle set and the entries after it. -/
def splitSite (s : Site) :
    List (Site × OSet S Imp I) →
      Option (List (Site × OSet S Imp I) × OSet S Imp I × List (Site × OSet S Imp I))
  | [] => none
  | e :: l => if e.1 = s then some ([], e.2, l) else (splitSite s l).map fun r => (e :: r.1, r.2)

/-- A split of the sites at `s` is a decomposition at the first entry of `s`. -/
theorem splitSite_spec (s : Site) :
    ∀ {l A : List (Site × OSet S Imp I)} {Q : OSet S Imp I} {B : List (Site × OSet S Imp I)},
      splitSite s l = some (A, Q, B) → l = A ++ (s, Q) :: B ∧ s ∉ A.map Prod.fst
  | [], _, _, _, h => by simp [splitSite] at h
  | e :: l, A, Q, B, h => by
    simp only [splitSite] at h
    split_ifs at h with he
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [← he]
    · obtain ⟨⟨A', Q', B'⟩, hr, e'⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl, rfl⟩ := e'
      obtain ⟨h1, h2⟩ := splitSite_spec s hr
      exact ⟨by simp [h1], by simp [h2, Ne.symm he]⟩

/-- **The check of a copy of the site `s` at `s'`.** The game `G'` with its returns to `s'` sent
back to `s` is `G` with the oracle set of `s` copied at `s'` right after `s`; `G'` passes
`Pkg.wfB`; each oracle of the set is declared at one depth; and `s` and `s'` have the same
replication indices in `G'`. -/
def siteCopyOk (s s' : Site) (G G' : Game S I) : Bool :=
  match splitSite s (G'.mapBody (Body.mapRet (copySite s s'))).sites with
  | some (A, Q, (t, Q') :: B) =>
    decide (t = s') && decide (Q' = Q) && decide (G.sites = A ++ (s, Q) :: B) &&
      decide (G'.mapBody (Body.mapRet (copySite s s')) =
        { G with sites := A ++ (s, Q) :: (s', Q) :: B }) &&
      G'.wfB && Q.depthsOk &&
      decide ((G'.siteCtx s).map Ctx.cur = (G'.siteCtx s').map Ctx.cur)
  | _ => false

/-- The content of the check of a copy. -/
theorem siteCopyOk_spec {s s' : Site} {G G' : Game S I} (h : siteCopyOk s s' G G' = true) :
    ∃ A Q B, G.sites = A ++ (s, Q) :: B ∧ s ∉ A.map Prod.fst ∧
      G'.mapBody (Body.mapRet (copySite s s')) =
        { G with sites := A ++ (s, Q) :: (s', Q) :: B } ∧
      G'.wfB = true ∧ Q.depthsOk = true ∧
      (G'.siteCtx s).map Ctx.cur = (G'.siteCtx s').map Ctx.cur := by
  rcases hs : splitSite s (G'.mapBody (Body.mapRet (copySite s s'))).sites with
    _ | ⟨A, Q, _ | ⟨⟨t, Q'⟩, B⟩⟩
  · simp [siteCopyOk, hs] at h
  · simp [siteCopyOk, hs] at h
  · rw [siteCopyOk, hs] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, -⟩, hG⟩, hH⟩, hw⟩, hd⟩, hc⟩ := h
    exact ⟨A, Q, B, hG, (splitSite_spec s hs).2, hH, hw, hd, hc⟩

/-! ## The lookup of instances in a game with a copy -/

/-- `List.findSome?` of functions agreeing on the members of the list. -/
theorem findSome?_congr_of_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (by simp),
      findSome?_congr_of_mem fun x hx => h x (by simp [hx])]

/-- **`List.findSome?` of a pointwise `Option.or`** when at most one member is found by either
function: searching with each function and taking the first result is searching with the
pointwise `Option.or`. -/
theorem findSome?_or_of_unique {α β : Type} (fA fB fM : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, fM x = (fA x).or (fB x)) →
      (∀ x ∈ l, ∀ y ∈ l, ((fA x).isSome ∨ (fB x).isSome) →
        ((fA y).isSome ∨ (fB y).isSome) →
        x = y) →
      (l.findSome? fA).or (l.findSome? fB) = l.findSome? fM
  | [], _, _ => rfl
  | a :: l, hM, hU => by
    have hM' := hM a (by simp)
    rw [List.findSome?_cons, List.findSome?_cons, List.findSome?_cons, hM']
    cases hA : fA a with
    | some v => rfl
    | none =>
      cases hB : fB a with
      | some w =>
        have hl : l.findSome? fA = none := by
          rw [List.findSome?_eq_none_iff]
          intro y hy
          cases hy' : fA y with
          | none => rfl
          | some u =>
            have := hU a (by simp) y (by simp [hy]) (Or.inr (by simp [hB]))
              (Or.inl (by simp [hy']))
            subst this
            rw [hA] at hy'
            cases hy'
        simp [hl]
      | none =>
        simp only [Option.none_or]
        exact findSome?_or_of_unique fA fB fM l (fun x hx => hM x (by simp [hx]))
          fun x hx y hy => hU x (by simp [hx]) y (by simp [hy])

/-- The lookup of the first site and prefix of the indices `ĩ` whose oracle set is available
under `av` and gives a result of `K`: `Pkg.inst?` at `K Q ι r = Q.inst? ρ ι o r` and
`Pkg.guard?` at `K Q ι r = Q.guard? ρ ι o r`. -/
def Pkg.siteFind {β : Type} (P : Pkg S Imp I) (av : AvailMap)
    (K : OSet S Imp I → IdxEnv → List ℕ → Option β) (ĩ : List ℕ) : Option β :=
  (P.siteList.flatMap fun s => ĩ.inits.map fun pre => (s, pre)).findSome? fun sp =>
    (av sp.1 sp.2).bind fun ι => (P.oset? sp.1).bind fun Q => K Q ι (ĩ.drop sp.2.length)

/-- The availability of a game with a copy `s'` of the site `s`, seen in the game without it:
`s` is available where `s` or `s'` is, at the environment of `s` first, and `s'` nowhere. -/
def AvailMap.merge (s s' : Site) (av : AvailMap) : AvailMap := fun t pre =>
  if t = some s then (av (some s) pre).or (av (some s') pre)
  else if t = some s' then none else av t pre

/-- The sites `s` and `s'` are available at the same environment wherever both are. -/
def AvailMap.CopyCons (s s' : Site) (av : AvailMap) : Prop :=
  ∀ pre ι ι', av (some s) pre = some ι → av (some s') pre = some ι' → ι = ι'

/-- The oracle set of a site in a list of sites split at a first entry. -/
theorem find?_sites_append {A B : List (Site × OSet S Imp I)} {a : Site}
    (ha : a ∉ A.map Prod.fst) :
    (A ++ B).find? (·.1 == a) = B.find? (·.1 == a) := by
  rw [List.find?_append, List.find?_eq_none.2 fun e he h => ha ?_, Option.none_or]
  simp only [beq_iff_eq] at h
  exact List.mem_map.2 ⟨e, he, h⟩

/-- **The lookup in a game with a copy.** Let `P` have the sites `A ++ (s, Q) :: B` and `H` be
`P` with the copy `(s', Q)` inserted after `s`, with distinct sites. If the instances of `K` in
`Q` have indices of one length and the availability is consistent at `s` and `s'`, the lookup
in `H` finds what the lookup in `P` at the merged availability finds. -/
theorem Pkg.siteFind_copy {β : Type} (P : Pkg S Imp I) {A B : List (Site × OSet S Imp I)}
    {s s' : Site} {Q : OSet S Imp I} (hP : P.sites = A ++ (s, Q) :: B)
    (hnd : ((A ++ (s, Q) :: (s', Q) :: B).map Prod.fst).Nodup) {av : AvailMap}
    (hav : av.CopyCons s s') (K : OSet S Imp I → IdxEnv → List ℕ → Option β)
    (hK : ∀ ι ι' r r', (K Q ι r).isSome → (K Q ι' r').isSome → r.length = r'.length)
    (ĩ : List ℕ) :
    ({ P with sites := A ++ (s, Q) :: (s', Q) :: B } : Pkg S Imp I).siteFind av K ĩ =
      P.siteFind (av.merge s s') K ĩ := by
  set H : Pkg S Imp I := { P with sites := A ++ (s, Q) :: (s', Q) :: B } with hH
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_cons,
    not_or] at hnd
  obtain ⟨hndA, ⟨⟨hss', hsB⟩, ⟨hs'B, hndB⟩⟩, hAx⟩ := hnd
  have hsA : s ∉ A.map Prod.fst := fun h => hAx s h s (by simp) rfl
  have hs'A : s' ∉ A.map Prod.fst := fun h => hAx s' h s' (by simp) rfl
  -- the oracle sets of the sites
  have hoA : ∀ a ∈ A.map Prod.fst, H.oset? (some a) = P.oset? (some a) := by
    intro a ha
    simp only [Pkg.oset?, hH, hP, List.find?_append]
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    have : (A.find? (·.1 == e.1)).isSome := List.find?_isSome.2 ⟨e, he, by simp⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
    rw [hx]
    rfl
  have hoB : ∀ b ∈ B.map Prod.fst, H.oset? (some b) = P.oset? (some b) := by
    intro b hb
    have hbA : b ∉ A.map Prod.fst := fun h => hAx b h b (by simp [hb]) rfl
    have hbs : b ≠ s := fun h => hsB (h ▸ hb)
    have hbs' : b ≠ s' := fun h => hs'B (h ▸ hb)
    simp [Pkg.oset?, hH, hP, find?_sites_append hbA, Ne.symm hbs, Ne.symm hbs']
  have hos : H.oset? (some s) = some Q := by
    simp [Pkg.oset?, hH, find?_sites_append hsA]
  have hos' : H.oset? (some s') = some Q := by
    simp [Pkg.oset?, hH, find?_sites_append hs'A, hss']
  have hPs : P.oset? (some s) = some Q := by
    simp [Pkg.oset?, hP, find?_sites_append hsA]
  -- the lists of sites
  have hLH : H.siteList = (none :: A.map fun e => some e.1) ++ [some s] ++ [some s'] ++
      B.map fun e => some e.1 := by
    simp [Pkg.siteList, hH]
  have hLP : P.siteList = (none :: A.map fun e => some e.1) ++ [some s] ++
      B.map fun e => some e.1 := by
    simp [Pkg.siteList, hP]
  unfold Pkg.siteFind
  rw [hLH, hLP]
  simp only [List.flatMap_append, List.findSome?_append, List.flatMap_singleton]
  -- the sites other than `s` and `s'`
  have hout : ∀ t, t ≠ some s → t ≠ some s' → H.oset? t = P.oset? t →
      ∀ pre, (av t pre).bind (fun ι => (H.oset? t).bind fun Q => K Q ι (ĩ.drop pre.length)) =
        (av.merge s s' t pre).bind fun ι =>
          (P.oset? t).bind fun Q => K Q ι (ĩ.drop pre.length) := by
    intro t hts hts' ho pre
    simp only [AvailMap.merge, hts, hts', ↓reduceIte, ho]
  have h1 : (List.flatMap (fun s => ĩ.inits.map fun pre => (s, pre))
      (none :: A.map fun e => some e.1)).findSome? (fun sp => (av sp.1 sp.2).bind fun ι =>
        (H.oset? sp.1).bind fun Q => K Q ι (ĩ.drop sp.2.length)) =
      (List.flatMap (fun s => ĩ.inits.map fun pre => (s, pre))
      (none :: A.map fun e => some e.1)).findSome? (fun sp => (av.merge s s' sp.1 sp.2).bind
        fun ι => (P.oset? sp.1).bind fun Q => K Q ι (ĩ.drop sp.2.length)) := by
    refine findSome?_congr_of_mem fun sp hsp => ?_
    simp only [List.mem_flatMap, List.mem_cons, List.mem_map] at hsp
    obtain ⟨t, ht, pre, -, rfl⟩ := hsp
    rcases ht with rfl | ⟨e, he, rfl⟩
    · exact hout none (by simp) (by simp) rfl pre
    · have hea : e.1 ∈ A.map Prod.fst := List.mem_map.2 ⟨e, he, rfl⟩
      exact hout _ (fun h => hsA (Option.some.inj h ▸ hea))
        (fun h => hs'A (Option.some.inj h ▸ hea)) (hoA _ hea) pre
  have h3 : (List.flatMap (fun s => ĩ.inits.map fun pre => (s, pre))
      (B.map fun e => some e.1)).findSome? (fun sp => (av sp.1 sp.2).bind fun ι =>
        (H.oset? sp.1).bind fun Q => K Q ι (ĩ.drop sp.2.length)) =
      (List.flatMap (fun s => ĩ.inits.map fun pre => (s, pre))
      (B.map fun e => some e.1)).findSome? (fun sp => (av.merge s s' sp.1 sp.2).bind
        fun ι => (P.oset? sp.1).bind fun Q => K Q ι (ĩ.drop sp.2.length)) := by
    refine findSome?_congr_of_mem fun sp hsp => ?_
    simp only [List.mem_flatMap, List.mem_map] at hsp
    obtain ⟨t, ⟨e, he, rfl⟩, pre, -, rfl⟩ := hsp
    have heb : e.1 ∈ B.map Prod.fst := List.mem_map.2 ⟨e, he, rfl⟩
    exact hout _ (fun h => hsB (Option.some.inj h ▸ heb))
      (fun h => hs'B (Option.some.inj h ▸ heb))
      (hoB _ heb) pre
  rw [h1, h3]
  congr 1
  rw [Option.or_assoc]
  congr 1
  simp only [List.findSome?_map, Function.comp_def, hos, hos', hPs, Option.bind_some]
  refine findSome?_or_of_unique _ _ _ _ (fun pre _ => ?_) ?_
  · simp only [AvailMap.merge, ↓reduceIte]
    cases h1 : av (some s) pre with
    | none => simp
    | some ι =>
      cases h2 : av (some s') pre with
      | none => simp
      | some ι' =>
        obtain rfl := hav pre ι ι' h1 h2
        simp only [Option.some_or, Option.bind_some]
        cases K Q ι (ĩ.drop pre.length) <;> rfl
  · intro x hx y hy hgx hgy
    have hlen : ∀ z ∈ ĩ.inits,
        ((av (some s) z).bind fun ι => K Q ι (ĩ.drop z.length)).isSome ∨
        ((av (some s') z).bind fun ι => K Q ι (ĩ.drop z.length)).isSome →
        ∃ ι, (K Q ι (ĩ.drop z.length)).isSome := by
      intro z _ hz
      rcases hz with hz | hz <;>
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hz
        obtain ⟨ι0, -, h0⟩ := Option.bind_eq_some_iff.1 hv
        exact ⟨ι0, by simp [h0]⟩
    obtain ⟨ι, hι⟩ := hlen x hx hgx
    obtain ⟨ι', hι'⟩ := hlen y hy hgy
    have hl := hK ι ι' _ _ hι hι'
    rw [List.mem_inits, List.prefix_iff_eq_take] at hx hy
    have hxl : x.length ≤ ĩ.length := by rw [hx]; simp
    have hyl : y.length ≤ ĩ.length := by rw [hy]; simp
    simp only [List.length_drop] at hl
    rw [hx, hy, show x.length = y.length by omega]

/-! ## States of a game with a copy -/

/-- A state of the game with a copy `s'` of `s`, seen in the game without it. -/
def DenSt.mergeCopy (s s' : Site) (st : DenSt S) : DenSt S :=
  { st with avail := st.avail.merge s s' }

/-- **The merge commutes with the state after a call** returning to a site, when a return to
the copy finds `s` unavailable or available at the environment of the call. -/
theorem DenSt.mergeCopy_after {s s' : Site} (hss' : s ≠ s') (st : DenSt S) (ι : IdxEnv)
    (s? : Option Site) (m : Mem S)
    (hc : s? = some s' → ∀ ι₀, st.avail (some s) ι.vals = some ι₀ → ι₀ = ι) :
    (st.after ι s? m).mergeCopy s s' =
      (st.mergeCopy s s').after ι (s?.map (copySite s s')) m := by
  rcases s? with _ | t
  · rfl
  · simp only [DenSt.mergeCopy, DenSt.after, Option.map_some, DenSt.mk.injEq, and_true]
    refine ⟨trivial, ?_⟩
    funext u pre
    simp only [AvailMap.merge, copySite, Function.update_apply]
    split_ifs <;> simp only [AvailMap.merge, Function.update_apply] <;> split_ifs <;>
      subst_vars <;> first
      | rfl
      | grind
      | (cases h0 : st.avail (some s) ι.vals <;> grind)

/-- **The call program of a body with its returns mapped** runs as the call program of the
body, with the site of its output mapped. -/
theorem Pkg.run_callProg_mapRet (ρ : ParamVal) (P : Pkg S Imp I) {σs Q A : Type}
    (h : (op : CvOp S Imp) → σs → OracleAdv Q A (op.Res × σs)) (σ : Site → Site)
    (started : Bool) (ι : IdxEnv) (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp)
    (s : σs) :
    Prog.run h (P.callProg ρ started ι xs vs (b.mapRet σ)) s =
      (Prog.run h (P.callProg ρ started ι xs vs b) s).bind
        fun r => .ret ((r.1.1, r.1.2.map σ), r.2) := by
  simp only [Pkg.callProg, Prog.run_freeBind, OracleAdv.bind_assoc, Prog.run,
    Body.run_lower_mapRet]

/-- The index environments of a state whose availability is recorded at their index values. -/
def AvailMap.ValsOk (av : AvailMap) : Prop := ∀ t pre ι, av t pre = some ι → ι.vals = pre

/-- Two index environments with the same replication indices and values are equal. -/
theorem IdxEnv.eq_of_fst_vals {ι ι' : IdxEnv} (h₁ : ι.map Prod.fst = ι'.map Prod.fst)
    (h₂ : ι.vals = ι'.vals) : ι = ι' := by
  rw [← List.zip_unzip ι, ← List.zip_unzip ι', List.unzip_fst, List.unzip_snd, List.unzip_fst,
    List.unzip_snd, h₁]
  exact congrArg _ h₂

/-- In a well-formed game where `s` and `s'` have the same replication indices, a state
satisfying the invariant of the denotation, with its availability at its index values, is
consistent at `s` and `s'`. -/
theorem Pkg.copyCons_of_denInv {P : Pkg S Imp I} {s s' : Site}
    (hcur : (P.siteCtx s).map Ctx.cur = (P.siteCtx s').map Ctx.cur) {st : DenSt S}
    (hst : P.DenInv st) (hv : st.avail.ValsOk) : st.avail.CopyCons s s' := by
  intro pre ι ι' h h'
  obtain ⟨c, hc, hk, -⟩ := hst.site s pre ι h
  obtain ⟨c', hc', hk', -⟩ := hst.site s' pre ι' h'
  rw [hc, hc', Option.map_some, Option.map_some, Option.some.injEq] at hcur
  exact IdxEnv.eq_of_fst_vals (by rw [hk, hk', hcur]) (by rw [hv _ _ _ h, hv _ _ _ h'])

/-- A call keeps the availability recorded at the index values. -/
theorem AvailMap.valsOk_after {st : DenSt S} (hv : st.avail.ValsOk) (ι : IdxEnv)
    (s? : Option Site) (m : Mem S) : (st.after ι s? m).avail.ValsOk := by
  intro t pre ι' h
  rcases s? with _ | n
  · exact hv t pre ι' h
  · simp only [DenSt.after] at h
    by_cases ht : t = some n
    · subst ht
      rw [Function.update_self] at h
      by_cases hp : pre = ι.vals
      · subst hp
        rw [Function.update_self] at h
        cases h
        rfl
      · rw [Function.update_of_ne hp] at h
        exact hv _ _ _ h
    · rw [Function.update_of_ne ht] at h
      exact hv _ _ _ h

/-! ## Soundness -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of the check of a copy.** A game and a game that passes the check of a copy of
one of its sites are indistinguishable at bound `0`, when the encoded arguments are sized. -/
theorem siteCopyOk_sound {s s' : Site} {G G' : Game S I} (henc : enc.ArgsSized G)
    (h : siteCopyOk s s' G G' = true) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨A, Q, B, hGs, -, hH, hw, hd, hcur⟩ := siteCopyOk_spec h
  set T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S) := Body.mapRet (copySite s s')
    with hT
  have hW : G'.WF := Pkg.wfB_sound G' hw
  have hinit : G'.init = G.init := by simpa [Pkg.mapBody] using congrArg Pkg.init hH
  have hcells : G'.cells = G.cells := by simpa [Pkg.mapBody] using congrArg Pkg.cells hH
  have hnd : ((A ++ (s, Q) :: (s', Q) :: B).map Prod.fst).Nodup := by
    have h2 := congrArg (fun P : Game S I => P.sites.map Prod.fst) hH
    simp only [Pkg.mapBody, List.map_map, Function.comp_def] at h2
    rw [← h2]
    exact hW.sitesNodup
  have hss' : s ≠ s' := by
    rintro rfl
    simp [List.nodup_append, List.nodup_cons] at hnd
  have henc' : enc.ArgsSized G' := by
    intro o xs b hdl a
    have hm : (o, xs, T b) ∈ (G'.mapBody T).decls := by
      rw [Pkg.decls_mapBody]
      exact List.mem_map.2 ⟨_, hdl, rfl⟩
    rw [hH] at hm
    refine henc o xs (T b) ?_ a
    simp only [Pkg.decls, List.mem_append, List.mem_flatMap, hGs, List.mem_cons] at hm ⊢
    grind
  have hinst : ∀ av : AvailMap, av.CopyCons s s' → ∀ o ĩ,
      G.inst? ρ (av.merge s s') o ĩ =
        (G'.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, T r.2.2) := by
    intro av hav o ĩ
    rw [← Pkg.inst?_mapBody T ρ G' av o ĩ, hH]
    exact (Pkg.siteFind_copy G hGs hnd hav (fun Q ι r => Q.inst? ρ ι o r)
      (fun _ _ _ _ h h' => OSet.length_eq_of_inst? ρ hd h h') ĩ).symm
  have hguard : ∀ av : AvailMap, av.CopyCons s s' → ∀ o ĩ,
      G.guard? ρ (av.merge s s') o ĩ = G'.guard? ρ av o ĩ := by
    intro av hav o ĩ
    rw [← Pkg.guard?_mapBody T ρ G' av o ĩ, hH]
    exact (Pkg.siteFind_copy G hGs hnd hav (fun Q ι r => Q.guard? ρ ι o r)
      (fun _ _ _ _ h h' => by
        rw [OSet.guard?_isSome] at h h'
        exact OSet.length_eq_of_inst? ρ hd h h') ĩ).symm
  have hgok : ∀ av : AvailMap, av.CopyCons s s' → ∀ m o ĩ vs,
      G.guardOk ρ m (av.merge s s') o ĩ vs = G'.guardOk ρ m av o ĩ vs := by
    intro av hav m o ĩ vs
    have ha : G.argBinds ρ (av.merge s s') o ĩ vs = G'.argBinds ρ av o ĩ vs := by
      unfold Pkg.argBinds
      rw [hinst av hav]
      cases G'.inst? ρ av o ĩ <;> rfl
    unfold Pkg.guardOk
    rw [hguard av hav, hinit, ha]
  let Inv : DenSt S → Prop := fun st => G'.DenInv st ∧ st.avail.ValsOk
  have hcons : ∀ st, Inv st → st.avail.CopyCons s s' := fun st hst =>
    Pkg.copyCons_of_denInv hcur hst.1 hst.2
  have hkeep : ∀ (st : DenSt S) o i a r, Inv st → ((G'.den ρ enc).body st o i a).Returns r →
      Inv r.1 := by
    intro st o i a r hst hr
    refine ⟨Pkg.den_body_inv ρ hW ImpSig.wellSized_empty henc' hst.1 o i a r hr, ?_⟩
    simp only [Pkg.den] at hr
    split at hr
    · rw [(OracleAdv.returns_ret_iff _ _).1 hr]
      exact hst.2
    · obtain ⟨x, -, hx⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      rw [(OracleAdv.returns_ret_iff _ _).1 hx]
      exact AvailMap.valsOk_after hst.2 _ _ _
  suffices H : Realizes (G'.game ρ enc).sys (G.game ρ enc).sys fun _ _ => 0 from
    fun ζ => (H ζ).symm
  refine CvGame.realizes_of_map_conf (fun c => Inv c.st.1)
    (fun x => (x.1.mergeCopy s s', x.2)) ⟨G'.denInv_initSt, ?_⟩ ?_ ?_ ?_ ?_ ?_
  · intro t pre ι hι
    simp only [CvGame.sys, Pkg.den, Pkg.initSt] at hι
    split_ifs at hι with ht
    cases hι
    simp [IdxEnv.vals, ht.2]
  · change ((G'.initSt.mergeCopy s s'), ()) = (G.initSt, ())
    simp only [DenSt.mergeCopy, Pkg.initSt, Pkg.initMem, hcells, Prod.mk.injEq, and_true]
    congr 1
    funext t pre
    simp only [AvailMap.merge]
    split_ifs <;> simp_all
  · intro c o i hc
    change (G.inst? ρ (c.st.1.avail.merge s s') o (enc.idx o i)).isSome =
      (G'.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [hinst _ (hcons _ hc), Option.isSome_map]
  · intro c a hc _ r hr
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact hkeep _ _ _ _ _ hc (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o, i, a⟩ hc hb
    obtain ⟨-, hav⟩ := Pkg.game_unblocked ρ enc hb
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    have hi' : G.inst? ρ (st.avail.merge s s') o (enc.idx o i) = some (ι, xs, T b) := by
      rw [hinst _ (hcons _ hc), hi]
      rfl
    have hb' : (G'.den ρ enc).body st o i a =
        (Prog.run (memH ρ) (G'.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])).bind
          fun r => .ret (st.after ι r.1.2 r.2.1, r.1.1.map (enc.res o),
            r.2.2.map fun ev => enc.ev ev.1 ev.2) := by
      simp only [Pkg.den, hi]
    have hcp : G.callProg ρ st.started ι xs (enc.arg o a) (T b) =
        G'.callProg ρ st.started ι xs (enc.arg o a) (T b) := by
      unfold Pkg.callProg Pkg.initProg
      rw [hinit]
    have hbG : (G.den ρ enc).body (st.mergeCopy s s') o i a =
        (Prog.run (memH ρ) (G'.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])).bind
          fun r => .ret ((st.mergeCopy s s').after ι (r.1.2.map (copySite s s')) r.2.1,
            r.1.1.map (enc.res o), r.2.2.map fun ev => enc.ev ev.1 ev.2) := by
      have e1 : (st.mergeCopy s s').avail = st.avail.merge s s' := rfl
      simp only [Pkg.den, e1, hi']
      rw [show (st.mergeCopy s s').started = st.started from rfl,
        show (st.mergeCopy s s').mem = st.mem from rfl, hcp, Pkg.run_callProg_mapRet,
        OracleAdv.bind_assoc]
      rfl
    change PMF.map _ (PMF.map _
        (OracleAdv.run (noOracle Unit) ((G'.den ρ enc).body st o i a) ())) =
      PMF.map _ (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body (st.mergeCopy s s') o i a) ())
    erw [hb', hbG, run_bind_ret, run_bind_ret]
    rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
    simp only [← PMF.bind_pure_comp]
    refine pmf_bind_congr_on_support _ fun x hx => ?_
    simp only [Function.comp_apply]
    have hret : ((G'.den ρ enc).body st o i a).Returns (st.after ι x.1.1.2 x.1.2.1,
        x.1.1.1.map (enc.res o), x.1.2.2.map fun ev => enc.ev ev.1 ev.2) := by
      rw [hb']
      exact (OracleAdv.returns_bind_iff _ _ _).2
        ⟨x.1, OracleAdv.returns_of_mem_support_run _ _ _ _ hx, .ret _⟩
    have hpost := hkeep _ _ _ _ _ hc hret
    rw [DenSt.mergeCopy_after hss' st ι x.1.1.2 x.1.2.1 fun hs ι₀ h0 => ?_]
    have hc2 := hcons _ hpost ι.vals ι₀ ι
    simp only [DenSt.after, hs, Function.update_apply, Option.some.injEq, hss', ↓reduceIte] at hc2
    exact hc2 h0 (by simp)
  · intro c o i a hc
    change G.guardOk ρ c.st.1.mem (c.st.1.avail.merge s s') o (enc.idx o i) (enc.arg o a) =
      G'.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [hgok _ (hcons _ hc)]

end Sound

/-! ## The pass -/

/-- The map of sites of a split: the site `s` to its copy `s'`. -/
def retargetSite (s s' : Site) (t : Site) : Site := if t = s then s' else t

/-- **The construction of a copy**: the game with the oracle set of `s` copied at `s'` right after
`s`, and the returns to `s` of the body at the path `p` of the site `q` sent to `s'`; `none` when
`s` has no oracle set or the path leads nowhere. -/
def siteCopyBuild (s s' : Site) (q : Option Site) (p : Path) (G : Game S I) :
    Option (Game S I) :=
  match G.oset? (some s), G.at? q p with
  | some Q, some b =>
    let G₁ := G.replace q p (b.mapRet (retargetSite s s'))
    some { G₁ with sites := G₁.sites.flatMap fun e => if e.1 = s then [e, (s', Q)] else [e] }
  | _, _ => none

/-- **The site-copy pass** `siteCopy s s' q p`: the construction of the copy, accepted by the
check of a copy (`siteCopyOk`). -/
def siteCopy (s s' : Site) (q : Option Site) (p : Path) (G : Game S I) : Option (Game S I) :=
  (siteCopyBuild s s' q p G).bind fun G' => if siteCopyOk s s' G G' then some G' else none

/-- **Soundness of the site-copy pass** at bound `0`, when the encoded arguments are sized. -/
theorem siteCopy_sound (ρ : ParamVal) (enc : ExportEnc S I) {s s' : Site} {q : Option Site}
    {p : Path} {G G' : Game S I} (henc : enc.ArgsSized G) (h : siteCopy s s' q p G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  simp only [siteCopy, Option.bind_eq_some_iff] at h
  obtain ⟨G₁, -, h₁⟩ := h
  split_ifs at h₁ with hok
  cases h₁
  exact siteCopyOk_sound ρ enc henc hok

/-- The certified pass of `siteCopy s s' q p`: hypothesis the sized encoded arguments, bound `0`
(`siteCopy_sound`). -/
def PassCert.siteCopy (s s' : Site) (q : Option Site) (p : Path) : PassCert S I where
  pass := GameLang.siteCopy s s' q p
  Hyp _ enc G := enc.ArgsSized G
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ hH h := siteCopy_sound ρ enc hH h

/-- **The step `siteCopy s s' q p`**: the oracle set of the site `s` copied at `s'`, returned to
by the returns to `s` of the body at the path `p` of the site `q`. -/
def Step.siteCopy {Sd : Exp S → Exp S → PathFacts S → Prop} (s s' : Site) (q : Option Site)
    (p : Path) : Step S I Sd :=
  .cert (.siteCopy s s' q p)

/-- The checker at the step `siteCopy`. -/
theorem Step.siteCopy_run {Sd : Exp S → Exp S → PathFacts S → Prop} (s s' : Site)
    (q : Option Site) (p : Path) (G : Game S I) :
    (Step.siteCopy (Sd := Sd) s s' q p).run G =
      (GameLang.siteCopy s s' q p G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The bound of the step `siteCopy` is `0`. -/
theorem Step.siteCopy_bound {Sd : Exp S → Exp S → PathFacts S → Prop} (ρ : ParamVal)
    (enc : ExportEnc S I) (s s' : Site) (q : Option Site) (p : Path) (G : Game S I) :
    (Step.siteCopy (Sd := Sd) s s' q p).bound ρ enc G = fun _ _ => 0 :=
  rfl

end CatCrypt.GameLang

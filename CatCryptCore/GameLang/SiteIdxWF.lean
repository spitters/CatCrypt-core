/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF
public import CatCryptCore.GameLang.RunsSiteIdx
public import CatCryptCore.GameLang.Pass.LocB

/-!
# Replication indices of sites and the contexts of the check

The replication indices of a site computed without facts (`Pkg.siteIdx`) are those of its
context of the well-formedness check (`Pkg.siteCtx`), and the check of call-local variables
over `Pkg.siteIdx` is the check over the indices of `Pkg.siteCtx`.

## Main results

* `Body.retCtxs_map_cur`, `OSet.retCtxs_map_cur`, `Pkg.retCtxs_map_cur` — the contexts of
  returns with only their replication indices kept are the returns of `OSet.retIdxs`,
  `Pkg.retIdxs`.
* `Pkg.siteCtx_map_cur` — `(P.siteCtx s).map Ctx.cur = P.siteIdx s`.
* `Pkg.locB_eq_siteCtx` — `Pkg.locB` in its form over `Pkg.siteCtx`.
* `Pkg.locB_inst?` — the body of an instance available at a state of the invariant of the
  denotation, in a package passing `Pkg.locB`, passes `Body.locB`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

mutual

/-- The contexts of the returns of a body, with only their replication indices kept, are its
sites under the indices `cur`. -/
theorem Body.retCtxs_map_cur (cur : List RepIdx) :
    ∀ (b : Body S Imp) (F : Facts S),
      (b.retCtxs cur F).map (fun e => (e.1, e.2.cur)) = b.retSites.map fun s => (s, cur)
  | .ret _ _, _ | .yield, _ | .abort _, _ => rfl
  | .sample _ _ k, _ | .assign _ _ k, _ | .setCell _ _ k, _ | .event _ _ k, _
  | .insert _ _ k, _ | .call _ _ _ k, _ => by
    simp only [Body.retCtxs, Body.retSites, Body.retCtxs_map_cur cur k]
  | .letPat _ _ k₁ k₂, _ | .ite _ k₁ k₂, _ | .get _ _ _ k₁ k₂, _ | .hybrid _ _ k₁ k₂, _ => by
    simp only [Body.retCtxs, Body.retSites, List.map_append, Body.retCtxs_map_cur cur k₁,
      Body.retCtxs_map_cur cur k₂]
  | .find bs k, _ => by
    simp only [Body.retCtxs, Body.retSites, List.map_append, Branches.retCtxs_map_cur cur bs,
      Body.retCtxs_map_cur cur k]

/-- The contexts of the returns of the branches of a `find`, with only their replication indices
kept, are their sites under the indices `cur`. -/
theorem Branches.retCtxs_map_cur (cur : List RepIdx) :
    ∀ (bs : Branches S Imp) (F : Facts S),
      (Branches.retCtxs cur F bs).map (fun e => (e.1, e.2.cur)) =
        (Branches.retSites bs).map fun s => (s, cur)
  | .nil, _ => rfl
  | .cons _ _ _ k rest, _ => by
    simp only [Branches.retCtxs, Branches.retSites, List.map_append, Body.retCtxs_map_cur cur k,
      Branches.retCtxs_map_cur cur rest]

end

/-- The contexts of the returns of an oracle set, with only their replication indices kept, are
`OSet.retIdxs`. -/
theorem OSet.retCtxs_map_cur :
    ∀ (Q : OSet S Imp I) (cur : List RepIdx) (F : Facts S),
      (Q.retCtxs cur F).map (fun e => (e.1, e.2.cur)) = Q.retIdxs cur
  | .nil, _, _ => rfl
  | .par Q₁ Q₂, cur, F => by
    simp only [OSet.retCtxs, OSet.retIdxs, List.map_append, OSet.retCtxs_map_cur Q₁,
      OSet.retCtxs_map_cur Q₂]
  | .repl _ _ Q, cur, F => by
    simp only [OSet.retCtxs, OSet.retIdxs, OSet.retCtxs_map_cur Q]
  | .decl _ _ b _, cur, F => by
    simp only [OSet.retCtxs, OSet.retIdxs, Body.retCtxs_map_cur]

/-- The context of a site from contexts of returns, with only its replication indices kept, is
the replication indices of the site from those returns. -/
theorem siteCtxOf_map_cur (L : List (Site × Ctx S)) (s : Site) :
    (siteCtxOf L s).map Ctx.cur = siteIdxOf (L.map fun e => (e.1, e.2.cur)) s := by
  simp [siteCtxOf, siteIdxOf, List.find?_map, Function.comp_def]

/-- The contexts of the returns of a package, with only their replication indices kept, are
`Pkg.retIdxs`. -/
theorem Pkg.retCtxs_map_cur (P : Pkg S Imp I) :
    P.retCtxs.map (fun e => (e.1, e.2.cur)) = P.retIdxs := by
  unfold Pkg.retCtxs Pkg.retIdxs
  rw [← OSet.retCtxs_map_cur P.oracles [] P.initFacts]
  generalize P.oracles.retCtxs [] P.initFacts = L
  induction P.sites generalizing L with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    have h := siteCtxOf_map_cur L e.1
    cases hc : siteCtxOf L e.1 with
    | none =>
      rw [hc, Option.map_none] at h
      rw [← h]
    | some c =>
      rw [hc, Option.map_some] at h
      rw [← h]
      simp only [List.map_append, OSet.retCtxs_map_cur]

/-- **The replication indices of a site are those of its context.** -/
theorem Pkg.siteCtx_map_cur (P : Pkg S Imp I) (s : Site) :
    (P.siteCtx s).map Ctx.cur = P.siteIdx s := by
  rw [Pkg.siteCtx, siteCtxOf_map_cur, Pkg.retCtxs_map_cur, Pkg.siteIdx]

/-- `Pkg.locB` in its form over the contexts of the well-formedness check: the oracle set of
each site is checked under the replication indices of the context of the site. -/
theorem Pkg.locB_eq_siteCtx (X : List Var) (P : Pkg S Imp I) :
    P.locB X = (P.oracles.locB X [] && P.sites.all fun e => match P.siteCtx e.1 with
      | some c => e.2.locB X c.cur
      | none => true) := by
  unfold Pkg.locB
  congr 2
  funext e
  rw [← Pkg.siteCtx_map_cur]
  cases P.siteCtx e.1 <;> rfl

/-- The body of an instance available at a state satisfying the invariant of the denotation, in a
package passing the check, passes `Body.locB` at the indices of the instance with its arguments
defined. -/
theorem Pkg.locB_inst? (ρ : ParamVal) {X : List Var} {P : Pkg S Imp I} (hP : P.locB X = true)
    {st : DenSt S} (hst : P.DenInv st) {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S Imp} (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    b.locB X (ι.map Prod.fst) (xs.map Prod.fst) = true := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  simp only [Pkg.locB, Bool.and_eq_true, List.all_eq_true] at hP
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact OSet.locB_inst? ρ X P.oracles [] o _ ι xs b hP.1 hinst
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have heq := List.find?_some he
    simp only [beq_iff_eq] at heq
    have h2 := hP.2 e (List.mem_of_find?_eq_some he)
    rw [heq, ← Pkg.siteCtx_map_cur, hc, Option.map_some] at h2
    exact OSet.locB_inst? ρ X e.2 ι0 o _ ι xs b (by rw [hcur]; exact h2) hinst

end CatCrypt.GameLang

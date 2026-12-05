/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ExactTyped
public import CatCryptCore.GameLang.CryptoEquiv

/-!
# The `crypto` pass keeps packages well typed

`crypto E C G` returns the context `C` with the right side of the equivalence `E` plugged
(`Pkg.plugPkg`, core `GameLang/CryptoPkgPlug.lean`): each call `x̃ <- call o(M̃); k` of the
context becomes the body of the declaration of `o` in the side at the call site
(`Body.callAt`), with the argument variables substituted by `M̃`, the temporaries renamed by
the tag of the call site, and every `return(Ñ)` replaced by the assignments of `Ñ` to `x̃`
followed by `k`.

The side is a package of the slot interface, typed at the result types of its operations
(`Pkg.WellTyped T L (fun o => some (Imp.resTy o))`, `GameLang/Typing.lean`): its returns have
the result types of their oracle, so the assignments of a return to the variables of a call,
which the context types at the result types of the operation, are well typed. Substitutions of
terms of the types of the variables they replace keep bodies well typed (`Body.wellTyped_subst`),
so do renamings of binders to variables of the same types (`Body.wellTyped_renB`) and the
replacement of typed returns by assignments (`Body.wellTyped_retAssign`); the body of a side at a
call site is therefore well typed (`Body.wellTyped_callAt`), and so is a context with a side
plugged (`Body.wellTyped_plugPkg`, `OSet.wellTyped_plugPkg`, `Pkg.wellTyped_plugPkg`). The
`crypto` pass keeps packages well typed (`crypto_wellTyped`) when the context and the right side
are well typed, the arguments of the side have the argument types of their operations, and the
tags of the temporaries of the side at the calls of the context have the types of the
temporaries.

## Main results

* `Pat.hasTy_subst`, `Pat.hasTy_renB` — patterns under substitutions and renamings of binders.
* `Body.wellTyped_subst`, `Body.wellTyped_renB`, `Body.wellTyped_assigns`,
  `Body.wellTyped_retAssign` — the three steps of the body of a side at a call site.
* `Body.wellTyped_callAt` — the body of a side at a call site is well typed.
* `Body.calls`, `OSet.calls`, `Pkg.calls` — the calls of a package.
* `OSet.wellTyped_declOf?` — the declaration of an oracle of a well-typed oracle set.
* `Body.wellTyped_plugPkg`, `OSet.wellTyped_plugPkg`, `Pkg.wellTyped_plugPkg` — a context with a
  side plugged is well typed.
* `crypto_wellTyped` — the `crypto` pass keeps packages well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-! ## Patterns -/

section Pat

variable {σ : Var → List (Exp S) → Exp S} {τ : RepIdx → Exp S}

mutual

/-- A substitution that keeps the types of terms keeps the types of patterns. -/
theorem Pat.hasTy_subst
    (hσ : ∀ y ix t, Exp.HasTyList T ix (List.replicate ix.length S.idxTy) →
      T.var.lookup y = some t → Exp.HasTy T (σ y ix) t)
    (hτ : ∀ i, Exp.HasTy T (τ i) S.idxTy) :
    ∀ (p : Pat S) (t : S.Ty), Pat.HasTy T p t → Pat.HasTy T (p.subst σ τ) t
  | .var _ _, _, h => by
    rw [Pat.subst]
    exact h
  | .app f ps, _, h => by
    cases h with
    | app hps =>
      rw [Pat.subst]
      show Pat.HasTy T (.app f (ps.attach.map fun x => (x.1 : Pat S).subst σ τ)) _
      rw [List.attach_map_val]
      exact .app (Pat.hasTyList_subst hσ hτ ps _ hps)
  | .eq m, _, h => by
    cases h with
    | eq hm =>
      rw [Pat.subst]
      exact .eq (Exp.hasTy_subst hσ hτ m _ hm)

/-- `Pat.hasTy_subst` on lists of patterns. -/
theorem Pat.hasTyList_subst
    (hσ : ∀ y ix t, Exp.HasTyList T ix (List.replicate ix.length S.idxTy) →
      T.var.lookup y = some t → Exp.HasTy T (σ y ix) t)
    (hτ : ∀ i, Exp.HasTy T (τ i) S.idxTy) :
    ∀ (ps : List (Pat S)) (ts : List S.Ty), Pat.HasTyList T ps ts →
      Pat.HasTyList T (ps.map (Pat.subst σ τ)) ts
  | [], _, h => by cases h; exact .nil
  | p :: ps, _, h => by
    cases h with
    | cons hp hps =>
      exact .cons (Pat.hasTy_subst hσ hτ p _ hp) (Pat.hasTyList_subst hσ hτ ps _ hps)

end

end Pat

section Ren

variable {r : Var → Var}

mutual

/-- A renaming of binders to variables of the same types keeps the types of patterns. -/
theorem Pat.hasTy_renB (hr : ∀ x, T.var.lookup (r x) = T.var.lookup x) :
    ∀ (p : Pat S) (t : S.Ty), Pat.HasTy T p t → Pat.HasTy T (p.renB r) t
  | .var x _, _, h => by
    cases h with
    | var hx => exact .var ((hr x).trans hx)
  | .app f ps, _, h => by
    cases h with
    | app hps => exact .app (Pat.hasTyList_renB hr ps _ hps)
  | .eq _, _, h => h

/-- `Pat.hasTy_renB` on lists of patterns. -/
theorem Pat.hasTyList_renB (hr : ∀ x, T.var.lookup (r x) = T.var.lookup x) :
    ∀ (ps : List (Pat S)) (ts : List S.Ty), Pat.HasTyList T ps ts →
      Pat.HasTyList T (Pat.renBList r ps) ts
  | [], _, h => by cases h; exact .nil
  | p :: ps, _, h => by
    cases h with
    | cons hp hps => exact .cons (Pat.hasTy_renB hr p _ hp) (Pat.hasTyList_renB hr ps _ hps)

end

end Ren

/-! ## The body of a side at a call site -/

section Subst

variable {σ : Var → List (Exp S) → Exp S} {τ : RepIdx → Exp S}
  (hσ : ∀ y ix t, Exp.HasTyList T ix (List.replicate ix.length S.idxTy) →
    T.var.lookup y = some t → Exp.HasTy T (σ y ix) t)
  (hτ : ∀ i, Exp.HasTy T (τ i) S.idxTy) (rt : Option (List S.Ty))
include hσ hτ

/-- A substitution that keeps the types of terms keeps typed returns. -/
theorem Exp.retTyped_subst : ∀ (rt : Option (List S.Ty)) (ms : List (Exp S)),
    Exp.RetTyped T rt ms → Exp.RetTyped T rt (Exp.substList σ τ ms)
  | none, ms, h => fun m hm => by
    rw [Exp.substList_eq_map] at hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    obtain ⟨t, ht⟩ := h m' hm'
    exact ⟨t, Exp.hasTy_subst hσ hτ m' t ht⟩
  | some _, ms, h => Exp.hasTyList_subst hσ hτ ms _ h

/-- Substituted terms that all have types still all have types. -/
theorem Exp.forall_hasTy_subst (ms : List (Exp S)) (h : ∀ m ∈ ms, ∃ t, Exp.HasTy T m t) :
    ∀ m ∈ Exp.substList σ τ ms, ∃ t, Exp.HasTy T m t :=
  Exp.retTyped_subst hσ hτ none ms h

mutual

/-- **A substitution that keeps the types of terms keeps bodies well typed.** -/
theorem Body.wellTyped_subst : ∀ b : Body S Imp, b.WellTyped T rt → (b.subst σ τ).WellTyped T rt
  | .ret ms _, hw => Exp.retTyped_subst hσ hτ rt ms hw
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample _ _ k, hw => ⟨hw.1, Body.wellTyped_subst k hw.2⟩
  | .assign _ m k, hw => by
    obtain ⟨t, hm, hx⟩ := hw.1
    exact ⟨⟨t, Exp.hasTy_subst hσ hτ m t hm, hx⟩, Body.wellTyped_subst k hw.2⟩
  | .letPat p m k₁ k₂, hw => by
    obtain ⟨t, hp, hm⟩ := hw.1
    exact ⟨⟨t, Pat.hasTy_subst hσ hτ p t hp, Exp.hasTy_subst hσ hτ m t hm⟩,
      Body.wellTyped_subst k₁ hw.2.1, Body.wellTyped_subst k₂ hw.2.2⟩
  | .setCell _ m k, hw => by
    obtain ⟨t, hm, hc⟩ := hw.1
    exact ⟨⟨t, Exp.hasTy_subst hσ hτ m t hm, hc⟩, Body.wellTyped_subst k hw.2⟩
  | .ite c k₁ k₂, hw =>
    ⟨Exp.hasTy_subst hσ hτ c _ hw.1, Body.wellTyped_subst k₁ hw.2.1,
      Body.wellTyped_subst k₂ hw.2.2⟩
  | .find bs k, hw => ⟨Branches.wellTyped_subst bs hw.1, Body.wellTyped_subst k hw.2⟩
  | .event _ ms k, hw => ⟨Exp.forall_hasTy_subst hσ hτ ms hw.1, Body.wellTyped_subst k hw.2⟩
  | .insert _ ms k, hw => ⟨Exp.hasTyList_subst hσ hτ ms _ hw.1, Body.wellTyped_subst k hw.2⟩
  | .get _ ps c k₁ k₂, hw =>
    ⟨Pat.hasTyList_subst hσ hτ ps _ hw.1, Exp.hasTy_subst hσ hτ c _ hw.2.1,
      Body.wellTyped_subst k₁ hw.2.2.1, Body.wellTyped_subst k₂ hw.2.2.2⟩
  | .call _ _ ms k, hw =>
    ⟨Exp.hasTyList_subst hσ hτ ms _ hw.1, hw.2.1, Body.wellTyped_subst k hw.2.2⟩
  | .hybrid _ _ b₁ b₀, hw => ⟨Body.wellTyped_subst b₁ hw.1, Body.wellTyped_subst b₀ hw.2⟩

/-- `Body.wellTyped_subst` in the branches of a `find`. -/
theorem Branches.wellTyped_subst : ∀ bs : Branches S Imp, bs.WellTyped T rt →
    (Branches.subst σ τ bs).WellTyped T rt
  | .nil, _ => trivial
  | .cons _ defd c k rest, hw => by
    refine ⟨hw.1, fun d hd => ?_, Exp.hasTy_subst hσ hτ c _ hw.2.2.1,
      Body.wellTyped_subst k hw.2.2.2.1, Branches.wellTyped_subst rest hw.2.2.2.2⟩
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    have h := Exp.hasTyList_subst hσ hτ d'.2 _ (hw.2.1 d' hd')
    rwa [Exp.substList_eq_map, List.length_map, ← Exp.substList_eq_map]

end

end Subst

section RenB

variable {r : Var → Var} (hr : ∀ x, T.var.lookup (r x) = T.var.lookup x)
  (rt : Option (List S.Ty))
include hr

mutual

/-- **A renaming of binders to variables of the same types keeps bodies well typed.** -/
theorem Body.wellTyped_renB : ∀ b : Body S Imp, b.WellTyped T rt → (b.renB r).WellTyped T rt
  | .ret _ _, hw => hw
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample x _ k, hw => ⟨(hr x).trans hw.1, Body.wellTyped_renB k hw.2⟩
  | .assign x _ k, hw => by
    obtain ⟨t, hm, hx⟩ := hw.1
    exact ⟨⟨t, hm, (hr x).trans hx⟩, Body.wellTyped_renB k hw.2⟩
  | .letPat p _ k₁ k₂, hw => by
    obtain ⟨t, hp, hm⟩ := hw.1
    exact ⟨⟨t, Pat.hasTy_renB hr p t hp, hm⟩, Body.wellTyped_renB k₁ hw.2.1,
      Body.wellTyped_renB k₂ hw.2.2⟩
  | .setCell _ _ k, hw => ⟨hw.1, Body.wellTyped_renB k hw.2⟩
  | .ite _ k₁ k₂, hw => ⟨hw.1, Body.wellTyped_renB k₁ hw.2.1, Body.wellTyped_renB k₂ hw.2.2⟩
  | .find bs k, hw => ⟨Branches.wellTyped_renB bs hw.1, Body.wellTyped_renB k hw.2⟩
  | .event _ _ k, hw => ⟨hw.1, Body.wellTyped_renB k hw.2⟩
  | .insert _ _ k, hw => ⟨hw.1, Body.wellTyped_renB k hw.2⟩
  | .get _ ps _ k₁ k₂, hw =>
    ⟨Pat.hasTyList_renB hr ps _ hw.1, hw.2.1, Body.wellTyped_renB k₁ hw.2.2.1,
      Body.wellTyped_renB k₂ hw.2.2.2⟩
  | .call xs _ _ k, hw => by
    refine ⟨hw.1, ?_, Body.wellTyped_renB k hw.2.2⟩
    rw [List.map_map, ← hw.2.1]
    exact List.map_congr_left fun x _ => hr x
  | .hybrid _ _ b₁ b₀, hw => ⟨Body.wellTyped_renB b₁ hw.1, Body.wellTyped_renB b₀ hw.2⟩

/-- `Body.wellTyped_renB` in the branches of a `find`. -/
theorem Branches.wellTyped_renB : ∀ bs : Branches S Imp, bs.WellTyped T rt →
    (Branches.renB r bs).WellTyped T rt
  | .nil, _ => trivial
  | .cons _ _ _ k rest, hw => by
    refine ⟨fun u hu => ?_, hw.2.1, hw.2.2.1, Body.wellTyped_renB k hw.2.2.2.1,
      Branches.wellTyped_renB rest hw.2.2.2.2⟩
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
    exact (hr u'.1).trans (hw.1 u' hu')

end

end RenB

/-- **Assignments of typed terms to variables of their types** before a well-typed body are well
typed. -/
theorem Body.wellTyped_assigns {rt : Option (List S.Ty)} {k : Body S Imp} (hk : k.WellTyped T rt) :
    ∀ (xs : List Var) (ms : List (Exp S)) (ts : List S.Ty), Exp.HasTyList T ms ts →
      xs.map (fun x => T.var.lookup x) = ts.map some →
      ((xs.zip ms).foldr (fun xm b => .assign xm.1 xm.2 b) k).WellTyped T rt
  | [], _, _, _, _ => hk
  | _ :: _, [], _, _, _ => hk
  | x :: xs, m :: ms, ts, h, hx => by
    cases h with
    | cons hm hms =>
      simp only [List.map_cons, List.cons.injEq] at hx
      exact ⟨⟨_, hm, hx.1⟩, Body.wellTyped_assigns hk xs ms _ hms hx.2⟩

section RetAssign

variable {ts : List S.Ty} {xs : List Var} {rt : Option (List S.Ty)} {k : Body S Imp}

mutual

/-- **Returns at the result types replaced by assignments to variables of these types**, followed
by a well-typed body, give a well-typed body. -/
theorem Body.wellTyped_retAssign (hxs : xs.map (fun x => T.var.lookup x) = ts.map some)
    (hk : k.WellTyped T rt) : ∀ b : Body S Imp, b.WellTyped T (some ts) →
    (b.retAssign xs k).WellTyped T rt
  | .ret ms _, hw => Body.wellTyped_assigns hk xs ms ts hw hxs
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample _ _ b, hw => ⟨hw.1, Body.wellTyped_retAssign hxs hk b hw.2⟩
  | .assign _ _ b, hw => ⟨hw.1, Body.wellTyped_retAssign hxs hk b hw.2⟩
  | .letPat _ _ b₁ b₂, hw =>
    ⟨hw.1, Body.wellTyped_retAssign hxs hk b₁ hw.2.1, Body.wellTyped_retAssign hxs hk b₂ hw.2.2⟩
  | .setCell _ _ b, hw => ⟨hw.1, Body.wellTyped_retAssign hxs hk b hw.2⟩
  | .ite _ b₁ b₂, hw =>
    ⟨hw.1, Body.wellTyped_retAssign hxs hk b₁ hw.2.1, Body.wellTyped_retAssign hxs hk b₂ hw.2.2⟩
  | .find bs b, hw =>
    ⟨Branches.wellTyped_retAssign hxs hk bs hw.1, Body.wellTyped_retAssign hxs hk b hw.2⟩
  | .event _ _ b, hw => ⟨hw.1, Body.wellTyped_retAssign hxs hk b hw.2⟩
  | .insert _ _ b, hw => ⟨hw.1, Body.wellTyped_retAssign hxs hk b hw.2⟩
  | .get _ _ _ b₁ b₂, hw =>
    ⟨hw.1, hw.2.1, Body.wellTyped_retAssign hxs hk b₁ hw.2.2.1,
      Body.wellTyped_retAssign hxs hk b₂ hw.2.2.2⟩
  | .call _ _ _ b, hw => ⟨hw.1, hw.2.1, Body.wellTyped_retAssign hxs hk b hw.2.2⟩
  | .hybrid _ _ b₁ b₀, hw =>
    ⟨Body.wellTyped_retAssign hxs hk b₁ hw.1, Body.wellTyped_retAssign hxs hk b₀ hw.2⟩

/-- `Body.wellTyped_retAssign` in the branches of a `find`. -/
theorem Branches.wellTyped_retAssign (hxs : xs.map (fun x => T.var.lookup x) = ts.map some)
    (hk : k.WellTyped T rt) : ∀ bs : Branches S Imp, bs.WellTyped T (some ts) →
    (Branches.retAssign bs xs k).WellTyped T rt
  | .nil, _ => trivial
  | .cons _ _ _ b rest, hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, Body.wellTyped_retAssign hxs hk b hw.2.2.2.1,
      Branches.wellTyped_retAssign hxs hk rest hw.2.2.2.2⟩

end

end RetAssign

/-- The term a variable of `as` reads at the call with the arguments `ms` has the type of the
variable, when the variables have the types `ts` of the arguments. -/
theorem Exp.hasTy_lookup_zip :
    ∀ (ys : List (Var × S.Ty)) (ms : List (Exp S)) (ts : List S.Ty),
      (∀ y ∈ ys, T.var.lookup y.1 = some y.2) → ys.map Prod.snd = ts →
      Exp.HasTyList T ms ts → ∀ (a : Var) (m : Exp S) (u : S.Ty),
      ((ys.map Prod.fst).zip ms).lookup a = some m → T.var.lookup a = some u → Exp.HasTy T m u
  | [], _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, h, _ => by simp at h
  | y :: ys, m' :: ms, ts, hys, hts, hms, a, m, u, h, ha => by
    subst hts
    cases hms with
    | cons hm' hms' =>
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h
      by_cases hay : a = y.1
      · subst hay
        simp only [beq_self_eq_true] at h
        cases h
        rw [hys y List.mem_cons_self, Option.some.injEq] at ha
        exact ha ▸ hm'
      · simp only [beq_false_of_ne hay] at h
        exact Exp.hasTy_lookup_zip ys ms _ (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy'))
          rfl hms' a m u h ha

/-- **The body of a side at a call site is well typed.** The body `b` of a declaration with the
arguments `ys`, well typed at the result types `ts`, at the call `xs <- call o(ms); k` whose
arguments have the types of `ys` and whose variables `xs` have the types `ts`, followed by a
well-typed `k`, when the tags of the temporaries of `b` at the call site have the types of the
temporaries. -/
theorem Body.wellTyped_callAt {rt : Option (List S.Ty)} {ts tys : List S.Ty} (b : Body S Imp)
    (ys : List (Var × S.Ty)) (xs : List Var) (ms : List (Exp S)) (cur : List RepIdx)
    {k : Body S Imp} (hb : b.WellTyped T (some ts)) (hys : ∀ y ∈ ys, T.var.lookup y.1 = some y.2)
    (hyt : ys.map Prod.snd = tys) (hms : Exp.HasTyList T ms tys)
    (hxs : xs.map (fun x => T.var.lookup x) = ts.map some)
    (htag : ∀ x ∈ b.defs, T.var.lookup (plugTag xs x) = T.var.lookup x) (hk : k.WellTyped T rt) :
    (b.callAt (ys.map Prod.fst) xs ms cur k).WellTyped T rt := by
  unfold Body.callAt
  refine Body.wellTyped_retAssign hxs hk _ (Body.wellTyped_renB (fun x => ?_) _ _
    (Body.wellTyped_subst (fun y ix t hix hy => ?_) (fun i => .idx i) _ b hb))
  · unfold plugRen
    split
    · rename_i hx
      exact htag x (List.contains_iff_mem.1 hx)
    · rfl
  · unfold plugSubst
    split
    · rename_i m hm
      exact Exp.hasTy_lookup_zip ys ms tys hys hyt hms y m t hm hy
    · split
      · rename_i hy'
        refine .var ?_ ((htag y (List.contains_iff_mem.1 hy')).trans hy)
        rw [List.length_map]
        clear hy' hix
        induction cur with
        | nil => exact .nil
        | cons i cur ih =>
          rw [List.map_cons, List.length_cons, List.replicate_succ]
          exact .cons (.idx i) ih
      · exact .var hix hy

/-! ## The plug of a side into a context -/

mutual

/-- The calls of a body: the variables each defines and its operation. -/
def Body.calls : Body S Imp → List (List Var × Imp.Op)
  | .ret .. | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.calls
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.calls ++ k₂.calls
  | .find bs k => Branches.calls bs ++ k.calls
  | .call xs q _ k => (xs, q) :: k.calls

/-- The calls of the branches of a `find`. -/
def Branches.calls : Branches S Imp → List (List Var × Imp.Op)
  | .nil => []
  | .cons _ _ _ k rest => k.calls ++ Branches.calls rest

end

/-- The calls of the bodies of an oracle set. -/
def OSet.calls : OSet S Imp I → List (List Var × Imp.Op)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.calls ++ Q₂.calls
  | .repl _ _ Q => Q.calls
  | .decl _ _ b _ => b.calls

/-- The calls of the bodies of a package. -/
def Pkg.calls (P : Pkg S Imp I) : List (List Var × Imp.Op) :=
  P.oracles.calls ++ P.sites.flatMap fun e => e.2.calls

/-- **The declaration of an oracle of a well-typed oracle set** has arguments of their types and
a body well typed at the result types of the oracle. -/
theorem OSet.wellTyped_declOf? {J : CvIface} {R : J.Orc → Option (List S.Ty)} (o : J.Orc) :
    ∀ (Q : OSet S Imp J) {d : List (Var × S.Ty) × Body S Imp}, Q.WellTyped T R →
      Q.declOf? o = some d → (∀ y ∈ d.1, T.var.lookup y.1 = some y.2) ∧ d.2.WellTyped T (R o)
  | .nil, _, _, h => by cases h
  | .par Q₁ Q₂, _, hw, h => by
    simp only [OSet.declOf?] at h
    cases h₁ : Q₁.declOf? o with
    | some d' =>
      rw [h₁, Option.some_or] at h
      cases h
      exact OSet.wellTyped_declOf? o Q₁ hw.1 h₁
    | none =>
      rw [h₁, Option.none_or] at h
      exact OSet.wellTyped_declOf? o Q₂ hw.2 h
  | .repl _ _ Q, _, hw, h => OSet.wellTyped_declOf? o Q hw h
  | .decl o' xs b _, _, hw, h => by
    simp only [OSet.declOf?] at h
    split_ifs at h with ho
    cases h
    subst ho
    exact ⟨hw.1, hw.2.1⟩

section Plug

variable {q : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q))
  (rt : Option (List S.Ty)) (cur : List RepIdx)

mutual

/-- **A well-typed body with a side plugged is well typed**, when the tags of the temporaries of
the side at its calls have the types of the temporaries. -/
theorem Body.wellTyped_plugPkg (hL : L.oracles.WellTyped T fun o => some (Imp.resTy o))
    (hargs : ∀ o d, L.oracles.declOf? o = some d → d.1.map Prod.snd = Imp.argTy o) :
    ∀ b : Body S Imp, b.WellTyped T rt →
    (∀ c ∈ b.calls, ∀ d, L.oracles.declOf? c.2 = some d →
      ∀ x ∈ d.2.defs, T.var.lookup (plugTag c.1 x) = T.var.lookup x) →
    (b.plugPkg L cur).WellTyped T rt
  | .ret _ _, hw, _ => hw
  | .yield, _, _ => trivial
  | .abort _, _, _ => trivial
  | .sample _ _ k, hw, hc => ⟨hw.1, Body.wellTyped_plugPkg hL hargs k hw.2 hc⟩
  | .assign _ _ k, hw, hc => ⟨hw.1, Body.wellTyped_plugPkg hL hargs k hw.2 hc⟩
  | .letPat _ _ k₁ k₂, hw, hc =>
    ⟨hw.1, Body.wellTyped_plugPkg hL hargs k₁ hw.2.1 fun c h => hc c (List.mem_append_left _ h),
      Body.wellTyped_plugPkg hL hargs k₂ hw.2.2 fun c h => hc c (List.mem_append_right _ h)⟩
  | .setCell _ _ k, hw, hc => ⟨hw.1, Body.wellTyped_plugPkg hL hargs k hw.2 hc⟩
  | .ite _ k₁ k₂, hw, hc =>
    ⟨hw.1, Body.wellTyped_plugPkg hL hargs k₁ hw.2.1 fun c h => hc c (List.mem_append_left _ h),
      Body.wellTyped_plugPkg hL hargs k₂ hw.2.2 fun c h => hc c (List.mem_append_right _ h)⟩
  | .find bs k, hw, hc =>
    ⟨Branches.wellTyped_plugPkg hL hargs bs hw.1 fun c h => hc c (List.mem_append_left _ h),
      Body.wellTyped_plugPkg hL hargs k hw.2 fun c h => hc c (List.mem_append_right _ h)⟩
  | .event _ _ k, hw, hc => ⟨hw.1, Body.wellTyped_plugPkg hL hargs k hw.2 hc⟩
  | .insert _ _ k, hw, hc => ⟨hw.1, Body.wellTyped_plugPkg hL hargs k hw.2 hc⟩
  | .get _ _ _ k₁ k₂, hw, hc =>
    ⟨hw.1, hw.2.1,
      Body.wellTyped_plugPkg hL hargs k₁ hw.2.2.1 fun c h => hc c (List.mem_append_left _ h),
      Body.wellTyped_plugPkg hL hargs k₂ hw.2.2.2 fun c h => hc c (List.mem_append_right _ h)⟩
  | .call xs o ms k, hw, hc => by
    simp only [Body.plugPkg]
    split
    · rename_i d hd
      obtain ⟨hys, hb⟩ := OSet.wellTyped_declOf? o L.oracles hL hd
      exact Body.wellTyped_callAt d.2 d.1 xs ms cur hb hys (hargs o d hd) hw.1 hw.2.1
        (hc (xs, o) List.mem_cons_self d hd)
        (Body.wellTyped_plugPkg hL hargs k hw.2.2 fun c h => hc c (List.mem_cons_of_mem _ h))
    · trivial
  | .hybrid _ _ b₁ b₀, hw, hc =>
    ⟨Body.wellTyped_plugPkg hL hargs b₁ hw.1 fun c h => hc c (List.mem_append_left _ h),
      Body.wellTyped_plugPkg hL hargs b₀ hw.2 fun c h => hc c (List.mem_append_right _ h)⟩

/-- `Body.wellTyped_plugPkg` in the branches of a `find`. -/
theorem Branches.wellTyped_plugPkg (hL : L.oracles.WellTyped T fun o => some (Imp.resTy o))
    (hargs : ∀ o d, L.oracles.declOf? o = some d → d.1.map Prod.snd = Imp.argTy o) :
    ∀ bs : Branches S Imp, bs.WellTyped T rt →
    (∀ c ∈ Branches.calls bs, ∀ d, L.oracles.declOf? c.2 = some d →
      ∀ x ∈ d.2.defs, T.var.lookup (plugTag c.1 x) = T.var.lookup x) →
    (Branches.plugPkg L cur bs).WellTyped T rt
  | .nil, _, _ => trivial
  | .cons _ _ _ k rest, hw, hc =>
    ⟨hw.1, hw.2.1, hw.2.2.1,
      Body.wellTyped_plugPkg hL hargs k hw.2.2.2.1 fun c h => hc c (List.mem_append_left _ h),
      Branches.wellTyped_plugPkg hL hargs rest hw.2.2.2.2 fun c h =>
        hc c (List.mem_append_right _ h)⟩

end

end Plug

section PlugOSet

variable {q : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q))
  (hL : L.oracles.WellTyped T fun o => some (Imp.resTy o))
  (hargs : ∀ o d, L.oracles.declOf? o = some d → d.1.map Prod.snd = Imp.argTy o)
include hL hargs

/-- **A well-typed oracle set with a side plugged is well typed**, at every result types of its
oracles. -/
theorem OSet.wellTyped_plugPkg {R : I.Orc → Option (List S.Ty)} :
    ∀ (Q : OSet S Imp I) (cur : List RepIdx), Q.WellTyped T R →
      (∀ c ∈ Q.calls, ∀ d, L.oracles.declOf? c.2 = some d →
        ∀ x ∈ d.2.defs, T.var.lookup (plugTag c.1 x) = T.var.lookup x) →
      (Q.plugPkg L cur).WellTyped T R
  | .nil, _, _, _ => trivial
  | .par Q₁ Q₂, cur, hw, hc =>
    ⟨OSet.wellTyped_plugPkg Q₁ cur hw.1 fun c h => hc c (List.mem_append_left _ h),
      OSet.wellTyped_plugPkg Q₂ cur hw.2 fun c h => hc c (List.mem_append_right _ h)⟩
  | .repl _ _ Q, _, hw, hc => OSet.wellTyped_plugPkg Q _ hw hc
  | .decl o _ b _, cur, hw, hc =>
    ⟨hw.1, Body.wellTyped_plugPkg L (R o) cur hL hargs b hw.2.1 hc, hw.2.2⟩

end PlugOSet

/-- **A well-typed context with a well-typed side plugged is well typed**, when the tags of the
temporaries of the side at the calls of the context have the types of the temporaries; the draws
and the cells of the side and of the context are typed under the same types. -/
theorem Pkg.wellTyped_plugPkg {q : Imp.Op → ℕ} {L : Game S (slotIface S Imp.Op q)}
    {C : Pkg S Imp I} (hC : C.WellTyped T) (hLw : L.WellTyped T fun o => some (Imp.resTy o))
    (hargs : ∀ o d, L.oracles.declOf? o = some d → d.1.map Prod.snd = Imp.argTy o)
    (hc : ∀ c ∈ C.calls, ∀ d, L.oracles.declOf? c.2 = some d →
      ∀ x ∈ d.2.defs, T.var.lookup (plugTag c.1 x) = T.var.lookup x) :
    (C.plugPkg L).WellTyped T where
  init x hx := by
    rcases List.mem_append.1 hx with hx | hx
    · exact hLw.init x hx
    · exact hC.init x hx
  cellTys c := by
    have hL' := hLw.cellTys c
    simp only [Pkg.plugPkg, List.find?_append]
    cases h : L.cells.find? (·.1 == c) with
    | some e => rw [hL', h, Option.some_or]
    | none =>
      rw [h, Option.map_none] at hL'
      rw [Option.none_or, ← hC.cellTys c, hL']
  cells c hc' := by
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact hLw.cells c hc'
    · exact hC.cells c hc'
  oracles := OSet.wellTyped_plugPkg L hLw.oracles hargs C.oracles [] hC.oracles
    fun c h => hc c (List.mem_append_left _ h)
  sites e he := by
    simp only [Pkg.plugPkg, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact OSet.wellTyped_plugPkg L hLw.oracles hargs e'.2 _ (hC.sites e' he') fun c h =>
      hc c (List.mem_append_right _ (List.mem_flatMap.2 ⟨e', he', h⟩))


/-- **The `crypto` pass keeps packages well typed.** When `crypto E C G` returns `G'`, the
context `C` is well typed, the right side of `E` is well typed and its oracles return values of
the result types of their operations, the arguments of its declarations have the argument types
of their operations, and the tags of its temporaries at the calls of the context have the types of
the temporaries, the game `G'` is well typed. -/
theorem crypto_wellTyped {E : CvEquiv S} {C : CryptoCtx S E I} {G G' : Game S I}
    (h : crypto E C G = some G') (hC : C.WellTyped T)
    (hR : (E.rhs 0).WellTyped T fun o => some (E.resTy o))
    (hargs : ∀ o d, (E.rhs 0).oracles.declOf? o = some d → d.1.map Prod.snd = E.argTy o)
    (htag : ∀ c ∈ C.calls, ∀ d, (E.rhs 0).oracles.declOf? c.2 = some d →
      ∀ x ∈ d.2.defs, T.var.lookup (plugTag c.1 x) = T.var.lookup x) :
    G'.WellTyped T := by
  unfold crypto cryptoSides at h
  split_ifs at h
  cases h
  exact Pkg.wellTyped_plugPkg hC hR hargs htag

end CatCrypt.GameLang

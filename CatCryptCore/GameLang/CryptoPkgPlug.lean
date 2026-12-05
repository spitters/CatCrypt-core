/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkg
public import CatCryptCore.GameLang.RunsSiteIdx

/-!
# The plug of a side package into a context

`C.plugPkg L` is the composite `C ∘ !_q L` of a context `C`, a package importing the operations
`Imp.Op`, with a side package `L` over the slot interface, as syntax. Each call
`x̃ <- call o(M̃); k` of the context becomes the body of the declaration of `o` in `L`
(`OSet.declOf?`) at the call site (`Body.callAt`):

* a read of an argument variable of `o` is the corresponding term of `M̃`;
* a temporary of the body (a variable it defines) is renamed by the tag of the call site,
  `plugTag x̃`, an injective renaming keyed by the variables the call defines, and is read at the
  current replication indices of the context;
* every `return(Ñ)` becomes the assignments of `Ñ` to `x̃`, followed by `k`.

The draws of the first activation of `L` are drawn first, then those of the context, and the cells
of `L` join those of the context. For the package of a side of `Crypto.lean` (`Side.toPkg`),
which has no temporaries, each call becomes the assignments of the returned terms of the side,
with the argument terms for the argument variables.

The plugged context keeps the guards of the context (`Pkg.guard?_plugPkg`, `Pkg.guardOk_plugPkg`)
and its instances, with the side plugged into their bodies at the replication indices of the
instance, under an availability whose index environments have the replication indices of their
sites (`Pkg.inst?_plugPkg`).

## Main results

* `Body.renB`, `Body.retAssign`, `plugTag`, `plugSubst`, `Body.callAt` — the body of a side at a
  call site.
* `OSet.declOf?`, `Body.plugPkg`, `Branches.plugPkg`, `OSet.plugPkg`, `Pkg.plugPkg` — the plug
  of a side package into a context.
* `Pkg.sideCallOk`, `Body.plugPkgOk`, `OSet.plugPkgOk`, `Pkg.plugPkgOk` — its side conditions.
* `OSet.inst?_plugPkg`, `Pkg.inst?_plugPkg`, `Pkg.guard?_plugPkg`, `Pkg.guardOk_plugPkg` — the
  instances and guards of a plugged context.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-! ## The body of a side at a call site -/

mutual

/-- The pattern with every bound variable renamed by `r`. -/
def Pat.renB (r : Var → Var) : Pat S → Pat S
  | .var x t => .var (r x) t
  | .app f ps => .app f (Pat.renBList r ps)
  | .eq m => .eq m

/-- `Pat.renB` on a list of patterns. -/
def Pat.renBList (r : Var → Var) : List (Pat S) → List (Pat S)
  | [] => []
  | p :: ps => p.renB r :: Pat.renBList r ps

end

section Body

variable {Imp : ImpSig S}

mutual

/-- The body with every bound variable renamed by `r`: the drawn and assigned variables, the
variables of patterns, the index variables of `find` and the results of calls. Reads are kept. -/
def Body.renB (r : Var → Var) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample (r x) t (k.renB r)
  | .assign x m k => .assign (r x) m (k.renB r)
  | .letPat p m k₁ k₂ => .letPat (p.renB r) m (k₁.renB r) (k₂.renB r)
  | .setCell c m k => .setCell c m (k.renB r)
  | .ite c k₁ k₂ => .ite c (k₁.renB r) (k₂.renB r)
  | .find bs k => .find (Branches.renB r bs) (k.renB r)
  | .event e ms k => .event e ms (k.renB r)
  | .insert t ms k => .insert t ms (k.renB r)
  | .get t ps c k₁ k₂ => .get t (Pat.renBList r ps) c (k₁.renB r) (k₂.renB r)
  | .call xs o ms k => .call (xs.map r) o ms (k.renB r)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.renB r) (b₀.renB r)

/-- `Body.renB` in the branches of a `find`. -/
def Branches.renB (r : Var → Var) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest =>
    .cons (us.map fun u => (r u.1, u.2)) defd c (k.renB r) (Branches.renB r rest)

end

mutual

/-- The body with every `return(Ñ)` replaced by the assignments of `Ñ` to the variables `xs`,
followed by `k`. -/
def Body.retAssign : Body S Imp → List Var → Body S Imp → Body S Imp
  | .ret ms _, xs, k => (xs.zip ms).foldr (fun xm b => .assign xm.1 xm.2 b) k
  | .yield, _, _ => .yield
  | .abort e, _, _ => .abort e
  | .sample x t b, xs, k => .sample x t (b.retAssign xs k)
  | .assign x m b, xs, k => .assign x m (b.retAssign xs k)
  | .letPat p m b₁ b₂, xs, k => .letPat p m (b₁.retAssign xs k) (b₂.retAssign xs k)
  | .setCell c m b, xs, k => .setCell c m (b.retAssign xs k)
  | .ite c b₁ b₂, xs, k => .ite c (b₁.retAssign xs k) (b₂.retAssign xs k)
  | .find bs b, xs, k => .find (Branches.retAssign bs xs k) (b.retAssign xs k)
  | .event e ms b, xs, k => .event e ms (b.retAssign xs k)
  | .insert t ms b, xs, k => .insert t ms (b.retAssign xs k)
  | .get t ps c b₁ b₂, xs, k => .get t ps c (b₁.retAssign xs k) (b₂.retAssign xs k)
  | .call ys o ms b, xs, k => .call ys o ms (b.retAssign xs k)
  | .hybrid i n b₁ b₀, xs, k => .hybrid i n (b₁.retAssign xs k) (b₀.retAssign xs k)

/-- `Body.retAssign` in the branches of a `find`. -/
def Branches.retAssign : Branches S Imp → List Var → Body S Imp → Branches S Imp
  | .nil, _, _ => .nil
  | .cons us defd c b rest, xs, k =>
    .cons us defd c (b.retAssign xs k) (Branches.retAssign rest xs k)

end

end Body

/-- The key of a call site: an injective encoding of the list of the variables the call
defines. -/
def callKey (xs : List Var) : ℕ := xs.foldr (fun y a => Nat.pair y a + 1) 0

/-- **The tag of a call site.** The name of the temporary `x` of a side at the call site that
defines the variables `xs`. -/
def plugTag (xs : List Var) (x : Var) : Var := Nat.pair x (callKey xs)

/-- The renaming of the temporaries `ts` of a side at the call site that defines `xs`. -/
def plugRen (xs ts : List Var) (x : Var) : Var := if ts.contains x then plugTag xs x else x

/-- The substitution of a call site into the body of a side: a read of an argument variable of
`as` is its term of `ms`, a read of a temporary of `ts` is the tagged temporary at the current
replication indices `cur` of the context, and every other read is kept. -/
def plugSubst (xs as : List Var) (ms : List (Exp S)) (ts : List Var) (cur : List RepIdx)
    (x : Var) (ix : List (Exp S)) : Exp S :=
  match (as.zip ms).lookup x with
  | some m => m
  | none => if ts.contains x then .var (plugTag xs x) (cur.map .idx) else .var x ix

/-- **The body of a side at a call site.** The body `b` of an operation with the argument
variables `as`, at the call `xs <- call o(ms); k` under the replication indices `cur`: the
arguments substituted, the temporaries tagged, and every return replaced by the assignments of
the returned terms to `xs`, followed by `k`. -/
def Body.callAt {Imp : ImpSig S} (b : Body S Imp) (as xs : List Var) (ms : List (Exp S))
    (cur : List RepIdx) (k : Body S Imp) : Body S Imp :=
  ((b.subst (plugSubst xs as ms b.defs cur) .idx).renB (plugRen xs b.defs)).retAssign xs k

/-- The argument declarations and the body of the first declaration of the oracle `o` in an
oracle set. -/
def OSet.declOf? {Imp : ImpSig S} {J : CvIface} (o : J.Orc) :
    OSet S Imp J → Option (List (Var × S.Ty) × Body S Imp)
  | .nil => none
  | .par Q₁ Q₂ => (Q₁.declOf? o).or (Q₂.declOf? o)
  | .repl _ _ Q => Q.declOf? o
  | .decl o' xs b _ => if o' = o then some (xs, b) else none

/-! ## The plug -/

section Plug

variable {Imp : ImpSig S} {I : CvIface} {q : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q))

mutual

/-- **The plug of a side package into a body** under the replication indices `cur`: every call of
an operation becomes the body of its declaration in `L` at the call site (`Body.callAt`); a call
of an operation without a declaration becomes `yield`. -/
def Body.plugPkg (cur : List RepIdx) : Body S Imp → Body S (ImpSig.empty S)
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (k.plugPkg cur)
  | .assign x m k => .assign x m (k.plugPkg cur)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.plugPkg cur) (k₂.plugPkg cur)
  | .setCell c m k => .setCell c m (k.plugPkg cur)
  | .ite c k₁ k₂ => .ite c (k₁.plugPkg cur) (k₂.plugPkg cur)
  | .find bs k => .find (Branches.plugPkg cur bs) (k.plugPkg cur)
  | .event e ms k => .event e ms (k.plugPkg cur)
  | .insert t ms k => .insert t ms (k.plugPkg cur)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.plugPkg cur) (k₂.plugPkg cur)
  | .call xs o ms k => match L.oracles.declOf? o with
    | some d => d.2.callAt (d.1.map Prod.fst) xs ms cur (k.plugPkg cur)
    | none => .yield
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.plugPkg cur) (b₀.plugPkg cur)

/-- `Body.plugPkg` in the branches of a `find`. -/
def Branches.plugPkg (cur : List RepIdx) : Branches S Imp → Branches S (ImpSig.empty S)
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.plugPkg cur) (Branches.plugPkg cur rest)

end

/-- `Body.plugPkg` in the bodies of an oracle set under the replication indices `cur`, extended
at each replication. -/
def OSet.plugPkg (cur : List RepIdx) : OSet S Imp I → OSet S (ImpSig.empty S) I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (Q₁.plugPkg cur) (Q₂.plugPkg cur)
  | .repl i n Q => .repl i n (Q.plugPkg (cur ++ [i]))
  | .decl o xs b g => .decl o xs (b.plugPkg L cur) g

/-- The replication indices of a site of a package: none for the initial oracle set, those of
the indices of the site (`Pkg.siteIdx`) otherwise. -/
def Pkg.siteCur (C : Pkg S Imp I) : Option Site → List RepIdx
  | none => []
  | some s => (C.siteIdx s).getD []

/-- **The composite `C ∘ !_q L` as syntax.** The draws of the first activation of `L` are drawn
first, then those of `C`; the cells of `L` join those of `C`; every body of `C` has `L` plugged
at the replication indices of its site. -/
def Pkg.plugPkg (C : Pkg S Imp I) (L : Game S (slotIface S Imp.Op q)) : Game S I where
  init := L.init ++ C.init
  cells := L.cells ++ C.cells
  oracles := C.oracles.plugPkg L []
  sites := C.sites.map fun e => (e.1, e.2.plugPkg L (C.siteCur (some e.1)))

/-! ## Side conditions -/

/-- Whether the call `xs <- call o(ms)` can take the side package `L`, where `occ` holds of the
variables of the context: `o` has a declaration in `L`, the variables `xs` do not occur in `ms`,
the argument variables of `o` are distinct, at most as many as `ms` and not defined by its body,
and the tagged temporaries of the body are neither variables of the context nor draws of the
first activation of `L`. -/
def Pkg.sideCallOk (xs : List Var) (o : Imp.Op) (ms : List (Exp S)) (occ : Var → Bool) : Bool :=
  match L.oracles.declOf? o with
  | some d => xs.all (fun x => !Exp.occursList x ms) && decide (d.1.length ≤ ms.length) &&
      decide (d.1.map Prod.fst).Nodup && (d.1.map Prod.fst).all (fun a => !d.2.defs.contains a) &&
      d.2.defs.all fun t => !occ (plugTag xs t) && !(L.init.map Prod.fst).contains (plugTag xs t)
  | none => false

mutual

/-- Whether every call of a body can take the side package `L` (`Pkg.sideCallOk`). -/
def Body.plugPkgOk (occ : Var → Bool) : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k =>
    k.plugPkgOk occ
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.plugPkgOk occ && k₂.plugPkgOk occ
  | .find bs k => Branches.plugPkgOk occ bs && k.plugPkgOk occ
  | .call xs o ms k => L.sideCallOk xs o ms occ && k.plugPkgOk occ

/-- Whether every call of the branches of a `find` can take the side package `L`. -/
def Branches.plugPkgOk (occ : Var → Bool) : Branches S Imp → Bool
  | .nil => true
  | .cons _ _ _ k rest => k.plugPkgOk occ && Branches.plugPkgOk occ rest

end

/-- Whether every call of an oracle set can take the side package `L`. -/
def OSet.plugPkgOk (occ : Var → Bool) : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.plugPkgOk occ && Q₂.plugPkgOk occ
  | .repl _ _ Q => Q.plugPkgOk occ
  | .decl _ _ b _ => b.plugPkgOk L occ

/-- **The side conditions of `Pkg.plugPkg`.** The draws of the first activation of `L` are
distinct and do not occur in the context, the cells of `L` are not cells of the context, and
every call of the context can take `L`. -/
def Pkg.plugPkgOk (C : Pkg S Imp I) (L : Game S (slotIface S Imp.Op q)) : Bool :=
  decide (L.init.map Prod.fst).Nodup && (L.init.map Prod.fst).all (fun x => !C.occurs x) &&
    L.cells.all (fun c => !(C.cells.map Prod.fst).contains c.1) &&
    C.oracles.plugPkgOk L (C.occurs ·) && C.sites.all fun e => e.2.plugPkgOk L (C.occurs ·)

/-! ## Instances and guards of a plugged context -/

variable (ρ : ParamVal)

/-- Plugging a side package keeps the guards of an oracle set. -/
theorem OSet.guard?_plugPkg : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (ι : IdxEnv)
    (o : I.Orc) (ĩ : List ℕ), (Q.plugPkg L cur).guard? ρ ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _, _ => rfl
  | .par Q₁ Q₂, cur, ι, o, ĩ => by
    rw [OSet.plugPkg, OSet.guard?, OSet.guard?, OSet.guard?_plugPkg Q₁,
      OSet.guard?_plugPkg Q₂]
  | .repl i n Q, cur, ι, o, v :: ĩ => by
    rw [OSet.plugPkg, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_plugPkg Q _ _ o ĩ
    · rfl
  | .repl _ _ _, _, _, _, [] => rfl
  | .decl o' xs b g, cur, ι, o, ĩ => by
    rw [OSet.plugPkg, OSet.guard?, OSet.guard?]

/-- **The instances of a plugged oracle set.** Under replication indices `cur` that are those of
the index environment `ι`, the instances of the oracle set with `L` plugged are those of the
oracle set, with `L` plugged into their bodies at the replication indices of the instance. -/
theorem OSet.inst?_plugPkg : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (ι : IdxEnv),
    ι.map Prod.fst = cur → ∀ (o : I.Orc) (ĩ : List ℕ),
      (Q.plugPkg L cur).inst? ρ ι o ĩ =
        (Q.inst? ρ ι o ĩ).map fun r => (r.1, r.2.1, Body.plugPkg L (r.1.map Prod.fst) r.2.2)
  | .nil, _, _, _, _, _ => rfl
  | .par Q₁ Q₂, cur, ι, h, o, ĩ => by
    rw [OSet.plugPkg, OSet.inst?, OSet.inst?, OSet.inst?_plugPkg Q₁ cur ι h,
      OSet.inst?_plugPkg Q₂ cur ι h]
    cases Q₁.inst? ρ ι o ĩ <;> rfl
  | .repl i n Q, cur, ι, h, o, v :: ĩ => by
    rw [OSet.plugPkg, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_plugPkg Q _ _ (by simp [h]) o ĩ
    · rfl
  | .repl _ _ _, _, _, _, _, [] => rfl
  | .decl o' xs b g, cur, ι, h, o, ĩ => by
    rw [OSet.plugPkg, OSet.inst?, OSet.inst?]
    subst h
    split <;> rfl

/-- The oracle sets of the sites of a plugged context: those of the context, with `L` plugged at
the replication indices of the site. -/
theorem Pkg.oset?_plugPkg (C : Pkg S Imp I) (st : Option Site) :
    (C.plugPkg L).oset? st = (C.oset? st).map (OSet.plugPkg L (C.siteCur st)) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.plugPkg]
    generalize C.siteCur = g
    induction C.sites with
    | nil => rfl
    | cons e l ih => grind

/-- The sites of a plugged context are those of the context. -/
theorem Pkg.siteList_plugPkg (C : Pkg S Imp I) : (C.plugPkg L).siteList = C.siteList := by
  simp [Pkg.siteList, Pkg.plugPkg, List.map_map, Function.comp_def]

/-- **The instances of a plugged context.** Under an availability whose index environments have
the replication indices of their sites, the instances of the context with `L` plugged are those
of the context, with `L` plugged into their bodies at the replication indices of the instance. -/
theorem Pkg.inst?_plugPkg (C : Pkg S Imp I) (av : AvailMap)
    (hav : ∀ st pre ι, av st pre = some ι → ι.map Prod.fst = C.siteCur st) (o : I.Orc)
    (ĩ : List ℕ) :
    (C.plugPkg L).inst? ρ av o ĩ =
      (C.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, Body.plugPkg L (r.1.map Prod.fst) r.2.2) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_plugPkg, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_plugPkg]
  cases h : av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases C.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_plugPkg L ρ Q _ ι (hav _ _ ι h) o _

/-- Plugging a side package keeps the guards of a context. -/
theorem Pkg.guard?_plugPkg (C : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (C.plugPkg L).guard? ρ av o ĩ = C.guard? ρ av o ĩ := by
  unfold Pkg.guard?
  rw [Pkg.siteList_plugPkg]
  congr 1
  funext sp
  rw [Pkg.oset?_plugPkg]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases C.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.guard?_plugPkg L ρ Q _ ι o _

/-- Plugging a side package keeps the arguments of the instances of an oracle set. -/
theorem OSet.inst?_args_plugPkg : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (ι : IdxEnv)
    (o : I.Orc) (ĩ : List ℕ),
    ((Q.plugPkg L cur).inst? ρ ι o ĩ).map (fun r => r.2.1) = (Q.inst? ρ ι o ĩ).map fun r => r.2.1
  | .nil, _, _, _, _ => rfl
  | .par Q₁ Q₂, cur, ι, o, ĩ => by
    have h1 := OSet.inst?_args_plugPkg Q₁ cur ι o ĩ
    have h2 := OSet.inst?_args_plugPkg Q₂ cur ι o ĩ
    rw [OSet.plugPkg, OSet.inst?, OSet.inst?]
    cases ha : (Q₁.plugPkg L cur).inst? ρ ι o ĩ <;> cases hb : Q₁.inst? ρ ι o ĩ <;>
      simp_all
  | .repl i n Q, cur, ι, o, v :: ĩ => by
    rw [OSet.plugPkg, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_args_plugPkg Q _ _ o ĩ
    · rfl
  | .repl _ _ _, _, _, _, [] => rfl
  | .decl o' xs b g, cur, ι, o, ĩ => by
    rw [OSet.plugPkg, OSet.inst?, OSet.inst?]
    split <;> rfl

/-- Plugging a side package keeps the bindings of the arguments of a call of a context. -/
theorem Pkg.argBinds_plugPkg (C : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) : (C.plugPkg L).argBinds ρ av o ĩ vs = C.argBinds ρ av o ĩ vs := by
  have h : ((C.plugPkg L).inst? ρ av o ĩ).map (fun r => r.2.1) =
      (C.inst? ρ av o ĩ).map fun r => r.2.1 := by
    unfold Pkg.inst?
    rw [Pkg.siteList_plugPkg, List.map_findSome?, List.map_findSome?]
    congr 1
    funext sp
    simp only [Function.comp_apply]
    rw [Pkg.oset?_plugPkg]
    cases av sp.1 sp.2 with
    | none => rfl
    | some ι =>
      cases C.oset? sp.1 with
      | none => rfl
      | some Q => exact OSet.inst?_args_plugPkg L ρ Q _ ι o _
  unfold Pkg.argBinds
  cases h1 : (C.plugPkg L).inst? ρ av o ĩ <;> cases h2 : C.inst? ρ av o ĩ <;> simp_all

/-- **The guards of a plugged context.** The guard of the context with `L` plugged holds against a
memory on given argument values exactly when the guard of the context holds against the memory
with the draws of the first activation of `L` erased. -/
theorem Pkg.guardOk_plugPkg (C : Pkg S Imp I) (m : Mem S) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (vs : List (Val S)) :
    (C.plugPkg L).guardOk ρ m av o ĩ vs =
      C.guardOk ρ (m.erase (L.init.map Prod.fst)) av o ĩ vs := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_plugPkg, Pkg.argBinds_plugPkg, Mem.erase_erase]
  simp only [Pkg.plugPkg, List.map_append]

end Plug

end CatCrypt.GameLang

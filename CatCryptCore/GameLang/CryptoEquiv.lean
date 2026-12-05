/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgRealize

/-!
# Equivalences of side packages and CryptoVerif's `crypto` step

An equivalence `L ≈ R` of the game language, `CvEquiv`, is a graded 2-cell: two side packages
over the slot interface at every grade `q`, the same syntax at every grade (`Pkg.mapOrc` of the
package at grade `0`), and a bound, monotone in `q`, on the advantage between their
replications `!_q` (`Pkg.repl`) at every adversary within `q`. `CvEquiv.realizes` is the
realization at every adversary. An equivalence of the keyed games of two stateless sides is an
equivalence of their packages (`CvEquiv.ofSides`, `Lib/Equiv.lean`).

A context of an equivalence is a package importing its operations (`CryptoCtx`). `crypto E C G`
checks the side conditions of the plug of both sides of `E` into `C` (`Pkg.plugPkgOk`,
`Pkg.plugSepOk`, `Pkg.sideOk`, `Pkg.siteCurOk`) and that `G` is `C` with the left side plugged,
and returns `C` with the right side plugged. Its soundness is whiskering: by the inlining theorem
(`Pkg.plugPkg_realizes`) at the grade `C.callBound ρ enc`, each plugged game and the context over
the replication of its side realize one another at distance `0`, and the equivalence, pulled
back along the reduction of the environment against the context (`Pkg.realizes_sysOver`), relates
the two contexts over the replications.

## Main results

* `OSet.mapOrc`, `Pkg.mapOrc` — a package with its oracle names mapped; the structural lemmas
  `Pkg.plugPkg_mapOrc_id`, `Pkg.plugPkgOk_mapOrc_id`, `Pkg.plugSepOk_mapOrc_id`,
  `Pkg.sideOk_mapOrc_id`, `OSet.sideDecl?_mapOrc_id` between slot interfaces.
* `CvEquiv`, `CvEquiv.imp`, `CryptoCtx`, `CvEquiv.realizes` — equivalences of side packages,
  their import signature, their contexts and their realization.
* `crypto`, `cryptoBound`, `crypto_sound`, `crypto_sound_of_le` — the `crypto` step, its bound at
  the call bound of the context, and its soundness.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Oracle names mapped -/

section MapOrc

variable {Imp : ImpSig S} {I J : CvIface}

/-- An oracle set with its oracle names mapped by `f`. -/
def OSet.mapOrc (f : I.Orc → J.Orc) : OSet S Imp I → OSet S Imp J
  | .nil => .nil
  | .par Q₁ Q₂ => .par (Q₁.mapOrc f) (Q₂.mapOrc f)
  | .repl i n Q => .repl i n (Q.mapOrc f)
  | .decl o xs b g => .decl (f o) xs b g

/-- A package with the oracle names of its oracle sets mapped by `f`. -/
def Pkg.mapOrc (f : I.Orc → J.Orc) (P : Pkg S Imp I) : Pkg S Imp J where
  init := P.init
  cells := P.cells
  oracles := P.oracles.mapOrc f
  sites := P.sites.map fun e => (e.1, e.2.mapOrc f)

/-- Mapping the oracle names keeps the tables of an oracle set. -/
theorem OSet.tblNames_mapOrc (f : I.Orc → J.Orc) :
    ∀ Q : OSet S Imp I, (Q.mapOrc f).tblNames = Q.tblNames
  | .nil => rfl
  | .par Q₁ Q₂ => by
    rw [OSet.mapOrc, OSet.tblNames, OSet.tblNames, OSet.tblNames_mapOrc f Q₁,
      OSet.tblNames_mapOrc f Q₂]
  | .repl _ _ Q => by rw [OSet.mapOrc, OSet.tblNames, OSet.tblNames, OSet.tblNames_mapOrc f Q]
  | .decl .. => rfl

/-- Mapping the oracle names keeps the tables of a package. -/
theorem Pkg.tblNames_mapOrc (f : I.Orc → J.Orc) (P : Pkg S Imp I) :
    (P.mapOrc f).tblNames = P.tblNames := by
  simp [Pkg.tblNames, Pkg.mapOrc, OSet.tblNames_mapOrc, List.flatMap_map]

end MapOrc

section MapOrcSlot

variable {Imp : ImpSig S} {Op : Type} [DecidableEq Op] {q q' : Op → ℕ}

/-- Between slot interfaces, the identity on oracle names keeps the declarations. -/
theorem OSet.declOf?_mapOrc_id (o : Op) :
    ∀ Q : OSet S Imp (slotIface S Op q),
      (Q.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id).declOf? o = Q.declOf? o
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapOrc, OSet.declOf?, OSet.declOf?_mapOrc_id o Q₁,
      OSet.declOf?_mapOrc_id o Q₂]
  | .repl _ _ Q => by simp only [OSet.mapOrc, OSet.declOf?, OSet.declOf?_mapOrc_id o Q]
  | .decl .. => rfl

/-- Between slot interfaces, the identity on oracle names keeps the side declarations. -/
theorem OSet.sideDecl?_mapOrc_id (o : Op) :
    ∀ Q : OSet S Imp (slotIface S Op q),
      (Q.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id).sideDecl? o = Q.sideDecl? o
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapOrc, OSet.sideDecl?, OSet.sideDecl?_mapOrc_id o Q₁,
      OSet.sideDecl?_mapOrc_id o Q₂]
  | .repl _ _ Q => by cases Q <;> rfl
  | .decl .. => rfl

/-- Between slot interfaces, the identity on oracle names keeps the list of side
declarations. -/
theorem OSet.sideDecls_mapOrc_id :
    ∀ Q : OSet S Imp (slotIface S Op q),
      (Q.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id).sideDecls = Q.sideDecls
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapOrc, OSet.sideDecls, OSet.sideDecls_mapOrc_id Q₁,
      OSet.sideDecls_mapOrc_id Q₂]
  | .repl _ _ Q => by cases Q <;> rfl
  | .decl .. => rfl

/-- Between slot interfaces, the identity on oracle names keeps the side conditions of an
oracle set. -/
theorem OSet.sideOk_mapOrc_id (nq : Op → ParamId) (Cs ks : List ℕ) :
    ∀ Q : OSet S Imp (slotIface S Op q),
      (Q.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id).sideOk nq Cs ks =
        Q.sideOk nq Cs ks
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapOrc, OSet.sideOk, OSet.sideOk_mapOrc_id nq Cs ks Q₁,
      OSet.sideOk_mapOrc_id nq Cs ks Q₂]
  | .repl _ _ Q => by cases Q <;> rfl
  | .decl .. => rfl

/-- Between slot interfaces, the identity on oracle names keeps the side conditions of a side
package. -/
theorem Pkg.sideOk_mapOrc_id (L : Game S (slotIface S Op q)) (nq : Op → ParamId) :
    (L.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id).sideOk nq = L.sideOk nq := by
  simp only [Pkg.sideOk, Pkg.mapOrc]
  rw [OSet.sideOk_mapOrc_id, OSet.sideDecls_mapOrc_id]

end MapOrcSlot

/-! ## Plugging packages with the same declarations -/

section Congr

variable {Imp : ImpSig S} {I : CvIface} {q q' : Imp.Op → ℕ}
  {L : Game S (slotIface S Imp.Op q)} {L' : Game S (slotIface S Imp.Op q')}

mutual

/-- Plugging side packages with the same declarations into a body gives the same body. -/
theorem Body.plugPkg_congr (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o)
    (cur : List RepIdx) : ∀ b : Body S Imp, b.plugPkg L cur = b.plugPkg L' cur
  | .ret .. | .yield | .abort _ => rfl
  | .sample x t k => by rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k]
  | .assign x m k => by rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k]
  | .letPat p m k₁ k₂ => by
    rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k₁, Body.plugPkg_congr hd cur k₂]
  | .setCell c m k => by rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k]
  | .ite c k₁ k₂ => by
    rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k₁, Body.plugPkg_congr hd cur k₂]
  | .find bs k => by
    rw [Body.plugPkg, Body.plugPkg, Branches.plugPkg_congr hd cur bs,
      Body.plugPkg_congr hd cur k]
  | .event e ms k => by rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k]
  | .insert t ms k => by rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k]
  | .get t ps c k₁ k₂ => by
    rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur k₁, Body.plugPkg_congr hd cur k₂]
  | .call xs o ms k => by rw [Body.plugPkg, Body.plugPkg, hd o, Body.plugPkg_congr hd cur k]
  | .hybrid i n b₁ b₀ => by
    rw [Body.plugPkg, Body.plugPkg, Body.plugPkg_congr hd cur b₁, Body.plugPkg_congr hd cur b₀]

/-- Plugging side packages with the same declarations into branches gives the same branches. -/
theorem Branches.plugPkg_congr (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o)
    (cur : List RepIdx) : ∀ bs : Branches S Imp, Branches.plugPkg L cur bs =
      Branches.plugPkg L' cur bs
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.plugPkg, Branches.plugPkg, Body.plugPkg_congr hd cur k,
      Branches.plugPkg_congr hd cur rest]

end

/-- Plugging side packages with the same declarations into an oracle set gives the same oracle
set. -/
theorem OSet.plugPkg_congr (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) :
    ∀ (Q : OSet S Imp I) (cur : List RepIdx), Q.plugPkg L cur = Q.plugPkg L' cur
  | .nil, _ => rfl
  | .par Q₁ Q₂, cur => by
    rw [OSet.plugPkg, OSet.plugPkg, OSet.plugPkg_congr hd Q₁, OSet.plugPkg_congr hd Q₂]
  | .repl i n Q, cur => by rw [OSet.plugPkg, OSet.plugPkg, OSet.plugPkg_congr hd Q]
  | .decl o xs b g, cur => by rw [OSet.plugPkg, OSet.plugPkg, Body.plugPkg_congr hd cur b]

/-- Plugging side packages with the same draws, cells and declarations into a context gives the
same game. -/
theorem Pkg.plugPkg_congr (C : Pkg S Imp I) (hi : L.init = L'.init) (hc : L.cells = L'.cells)
    (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) :
    C.plugPkg L = C.plugPkg L' := by
  simp only [Pkg.plugPkg, hi, hc, OSet.plugPkg_congr hd]

mutual

/-- The side conditions of a body are the same for side packages with the same draws and
declarations. -/
theorem Body.plugPkgOk_congr (hi : L.init = L'.init)
    (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) (occ : Var → Bool) :
    ∀ b : Body S Imp, b.plugPkgOk L occ = b.plugPkgOk L' occ
  | .ret .. | .yield | .abort _ => rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => by
    simp only [Body.plugPkgOk, Body.plugPkgOk_congr hi hd occ k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.plugPkgOk, Body.plugPkgOk_congr hi hd occ k₁,
      Body.plugPkgOk_congr hi hd occ k₂]
  | .find bs k => by
    simp only [Body.plugPkgOk, Branches.plugPkgOk_congr hi hd occ bs,
      Body.plugPkgOk_congr hi hd occ k]
  | .call xs o ms k => by
    simp only [Body.plugPkgOk, Pkg.sideCallOk, hi, hd o, Body.plugPkgOk_congr hi hd occ k]

/-- The side conditions of branches are the same for side packages with the same draws and
declarations. -/
theorem Branches.plugPkgOk_congr (hi : L.init = L'.init)
    (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) (occ : Var → Bool) :
    ∀ bs : Branches S Imp, Branches.plugPkgOk L occ bs = Branches.plugPkgOk L' occ bs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.plugPkgOk, Body.plugPkgOk_congr hi hd occ k,
      Branches.plugPkgOk_congr hi hd occ rest]

end

/-- The side conditions of an oracle set are the same for side packages with the same draws and
declarations. -/
theorem OSet.plugPkgOk_congr (hi : L.init = L'.init)
    (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) (occ : Var → Bool) :
    ∀ Q : OSet S Imp I, Q.plugPkgOk L occ = Q.plugPkgOk L' occ
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.plugPkgOk, OSet.plugPkgOk_congr hi hd occ Q₁,
      OSet.plugPkgOk_congr hi hd occ Q₂]
  | .repl _ _ Q => by simp only [OSet.plugPkgOk, OSet.plugPkgOk_congr hi hd occ Q]
  | .decl _ _ b _ => by simp only [OSet.plugPkgOk, Body.plugPkgOk_congr hi hd occ b]

/-- The side conditions of a plug are the same for side packages with the same draws, cells
and declarations. -/
theorem Pkg.plugPkgOk_congr (C : Pkg S Imp I) (hi : L.init = L'.init) (hc : L.cells = L'.cells)
    (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) :
    C.plugPkgOk L = C.plugPkgOk L' := by
  simp only [Pkg.plugPkgOk, hi, hc, OSet.plugPkgOk_congr hi hd]

/-- The separation conditions are the same for side packages with the same cells, tables and
declarations. -/
theorem Pkg.plugSepOk_congr (C : Pkg S Imp I) (hc : L.cells = L'.cells)
    (ht : L.tblNames = L'.tblNames)
    (hd : ∀ o : Imp.Op, L.oracles.declOf? o = L'.oracles.declOf? o) :
    C.plugSepOk L = C.plugSepOk L' := by
  simp only [Pkg.plugSepOk, Pkg.plugTags, hc, ht, hd]

end Congr

section MapOrcPlug

variable {Op : Type} [DecidableEq Op] {q q' : Op → ℕ} {argTy resTy : Op → List S.Ty}
  {I : CvIface}

/-- Regrading a side package keeps its plug into a context. -/
theorem Pkg.plugPkg_mapOrc_id (C : Pkg S (slotImp S Op argTy resTy) I)
    (L : Game S (slotIface S Op q)) :
    C.plugPkg (L.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id) = C.plugPkg L :=
  Pkg.plugPkg_congr C rfl rfl fun o => OSet.declOf?_mapOrc_id o L.oracles

/-- Regrading a side package keeps the side conditions of its plug. -/
theorem Pkg.plugPkgOk_mapOrc_id (C : Pkg S (slotImp S Op argTy resTy) I)
    (L : Game S (slotIface S Op q)) :
    C.plugPkgOk (L.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id) = C.plugPkgOk L :=
  Pkg.plugPkgOk_congr C rfl rfl fun o => OSet.declOf?_mapOrc_id o L.oracles

/-- Regrading a side package keeps the separation conditions of its plug. -/
theorem Pkg.plugSepOk_mapOrc_id (C : Pkg S (slotImp S Op argTy resTy) I)
    (L : Game S (slotIface S Op q)) :
    C.plugSepOk (L.mapOrc (I := slotIface S Op q) (J := slotIface S Op q') id) = C.plugSepOk L :=
  Pkg.plugSepOk_congr C rfl (Pkg.tblNames_mapOrc _ L) fun o => OSet.declOf?_mapOrc_id o L.oracles

end MapOrcPlug

/-! ## Equivalences between side packages -/

/-- **An equivalence between side packages.** Two side packages over the slot interface at every
grade `q`, the regrading of their syntax at grade `0`, replicated with the injective parameter
`nq o` for the operation `o` and the default answer `dflt`, with a declaration for every
operation, and a bound monotone in the grade on the advantage between their replications at
every adversary within the grade. -/
structure CvEquiv (S : CvSig) where
  /-- The operations. -/
  Op : Type
  /-- Operations have decidable equality. -/
  [decOp : DecidableEq Op]
  /-- Argument types of an operation. -/
  argTy : Op → List S.Ty
  /-- Result types of an operation. -/
  resTy : Op → List S.Ty
  /-- The replication parameter of each operation. -/
  nq : Op → ParamId
  /-- Distinct operations have distinct replication parameters. -/
  nq_inj : Function.Injective nq
  /-- The answer past the grade. -/
  dflt : List (Val S)
  /-- The left side at the grade `q`. -/
  lhs : (q : Op → ℕ) → Game S (slotIface S Op q)
  /-- The right side at the grade `q`. -/
  rhs : (q : Op → ℕ) → Game S (slotIface S Op q)
  /-- The left side at every grade is the left side at grade `0`. -/
  lhs_eq : ∀ q, lhs q = (lhs 0).mapOrc (I := slotIface S Op 0) (J := slotIface S Op q) id
  /-- The right side at every grade is the right side at grade `0`. -/
  rhs_eq : ∀ q, rhs q = (rhs 0).mapOrc (I := slotIface S Op 0) (J := slotIface S Op q) id
  /-- The left side is a side package. -/
  lhs_side : ∀ q, (lhs q).SideB = true
  /-- The right side is a side package. -/
  rhs_side : ∀ q, (rhs q).SideB = true
  /-- The left side declares every operation. -/
  lhs_decl : ∀ o, ((lhs 0).oracles.sideDecl? o).isSome = true
  /-- The right side declares every operation. -/
  rhs_decl : ∀ o, ((rhs 0).oracles.sideDecl? o).isSome = true
  /-- The bound at a grade and an adversary of the replications. -/
  bound : (Op → ℕ) → OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞
  /-- The bound is monotone in the grade. -/
  bound_mono : ∀ B, Monotone fun q => bound q B
  /-- The advantage between the replications at an adversary within the grade is below the
  bound. -/
  adv_le : ∀ (q : Op → ℕ) (ρ : ParamVal), (∀ o, ρ (nq o) = q o) → ∀ B,
    B.IsSlotBound Prod.fst q →
      KeyedGame.advantage ((lhs q).repl ρ dflt) ((rhs q).repl ρ dflt) B ≤ bound q B

attribute [instance] CvEquiv.decOp

/-- The import signature of an equivalence: the slot signature of its operations. -/
abbrev CvEquiv.imp (E : CvEquiv S) : ImpSig S := slotImp S E.Op E.argTy E.resTy

/-- A context of an equivalence with exports `I`: a package importing the operations of the
equivalence. -/
abbrev CryptoCtx (S : CvSig) (E : CvEquiv S) (I : CvIface) := Pkg S E.imp I

/-- **The 2-cell of an equivalence of side packages.** At the grade `q`, the replication of the
left side realizes that of the right side in the theory of oracle games, at the bound of the
cut of the adversary at `q`. -/
theorem CvEquiv.realizes (E : CvEquiv S) (q : E.Op → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (E.nq o) = q o) :
    (gameTheory _ _).Realizes ((E.lhs q).repl ρ E.dflt) ((E.rhs q).repl ρ E.dflt)
      fun B => E.bound q (B.cap q Prod.fst E.dflt) := by
  intro (B : OracleAdv (E.Op × List (Val S)) (List (Val S)) Bool)
  change KeyedGame.advantage
      (((E.lhs q).keyedGame ρ (slotEnc S E.Op q)).over (OProt.number q E.dflt))
      (((E.rhs q).keyedGame ρ (slotEnc S E.Op q)).over (OProt.number q E.dflt)) B ≤
    E.bound q (B.cap q Prod.fst E.dflt)
  rw [KeyedGame.advantage_over, ← OProt.simRed_number_cap, ← KeyedGame.advantage_over]
  exact E.adv_le q ρ hρ _ (OracleAdv.isSlotBound_cap _ _ _ _)

/-! ## Stateless sides -/

section OfSides

variable {Op : Type} [DecidableEq Op]

/-- The oracle set of a side at a grade is its oracle set at grade `0`, regraded. -/
theorem Side.oset_mapOrc_id (s : Side S Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) : ∀ ops : List Op,
      (s.oset argTy nq 0 ops).mapOrc (I := slotIface S Op 0) (J := slotIface S Op q) id =
        s.oset argTy nq q ops
  | [] => rfl
  | o :: os => by simp only [Side.oset, OSet.mapOrc, id, Side.oset_mapOrc_id s argTy nq q os]

/-- The oracle set of a side declares each operation of its list. -/
theorem Side.sideDecl?_oset (s : Side S Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) (o : Op) : ∀ ops : List Op, o ∈ ops →
      ((s.oset argTy nq q ops).sideDecl? o).isSome = true
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [Side.oset, OSet.sideDecl?]
    · have h' : o ∈ os := by grind
      simp [Side.oset, OSet.sideDecl?, ho, Side.sideDecl?_oset s argTy nq q o os h']

end OfSides

/-! ## The `crypto` step -/

variable {I : CvIface}

/-- **The `crypto` step on two side games.** When the context `C` takes both side games `L` and
`R` (stateless at the parameters `nq`) and `G` is `C` with `L` plugged, the game `C` with `R`
plugged. -/
def cryptoSides {Imp : ImpSig S} (nq : Imp.Op → ParamId) (L R : Game S (slotIface S Imp.Op 0))
    (C : Pkg S Imp I) (G : Game S I) : Option (Game S I) :=
  if C.plugPkgOk L && C.plugPkgOk R && C.plugSepOk L && C.plugSepOk R && L.sideOk nq &&
      R.sideOk nq && C.siteCurOk && decide (C.plugPkg L = G)
  then some (C.plugPkg R) else none

/-- **CryptoVerif's `crypto` step.** When the context `C` takes both sides of `E` (at grade
`0`) and `G` is `C` with the left side plugged, the game `C` with the right side plugged. -/
def crypto (E : CvEquiv S) (C : CryptoCtx S E I) (G : Game S I) : Option (Game S I) :=
  cryptoSides E.nq (E.lhs 0) (E.rhs 0) C G

/-- The `crypto` step accepts the context `C` on `G` when its seven checks hold and `G` is `C`
with the left side plugged; it returns `C` with the right side plugged. -/
theorem crypto_eq_some {E : CvEquiv S} {C : CryptoCtx S E I} {G : Game S I}
    (h₁ : C.plugPkgOk (E.lhs 0) = true) (h₂ : C.plugPkgOk (E.rhs 0) = true)
    (h₃ : C.plugSepOk (E.lhs 0) = true) (h₄ : C.plugSepOk (E.rhs 0) = true)
    (h₅ : (E.lhs 0).sideOk E.nq = true) (h₆ : (E.rhs 0).sideOk E.nq = true)
    (h₇ : C.siteCurOk = true) (hG : C.plugPkg (E.lhs 0) = G) :
    crypto E C G = some (C.plugPkg (E.rhs 0)) := by
  unfold crypto cryptoSides
  split_ifs with hc
  · rfl
  · exact absurd (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, hG⟩) hc

/-- The bound of the `crypto` step: at the environment `Z`, the bound of the equivalence at the
call bound of the context and the reduction of `Z` against the protocol of the context's
denotation. -/
noncomputable def cryptoBound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (E : CvEquiv S) (C : CryptoCtx S E I) : CvBound I :=
  fun _ Z => E.bound (C.callBound ρ enc) ((C.den ρ enc).prot.reduction Z)

/-- **Soundness of the `crypto` step at a grade.** When `crypto E C G = some G'` and the grade
`q` bounds the calls of the context, the game `G` realizes `G'` with bound, at the environment
`Z`, the bound of the equivalence at `q` and the reduction of `Z` against the context. -/
theorem crypto_sound_of_le (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    {E : CvEquiv S} {C : CryptoCtx S E I} {G G' : Game S I} (h : crypto E C G = some G')
    {q : E.Op → ℕ} (hq : C.callBound ρ enc ≤ q) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ Z => E.bound q ((C.den ρ enc).prot.reduction Z) := by
  classical
  unfold crypto cryptoSides at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨hokL, hokR⟩, hsepL⟩, hsepR⟩, hsideL⟩, hsideR⟩, hC⟩, rfl⟩ := hc
    let ρL : ParamVal := fun p => if hp : ∃ o, E.nq o = p then q hp.choose else 0
    have hρ : ∀ o, ρL (E.nq o) = q o := fun o => by
      have hp : ∃ o', E.nq o' = E.nq o := ⟨o, rfl⟩
      simp only [ρL, hp, ↓reduceDIte]
      rw [E.nq_inj hp.choose_spec]
    have hL := E.lhs_eq q
    have hR := E.rhs_eq q
    have hplL : C.plugPkg (E.lhs q) = C.plugPkg (E.lhs 0) := by
      rw [hL]; exact Pkg.plugPkg_mapOrc_id C _
    have hplR : C.plugPkg (E.rhs q) = C.plugPkg (E.rhs 0) := by
      rw [hR]; exact Pkg.plugPkg_mapOrc_id C _
    have h₁ := (Pkg.plugPkg_realizes (ρ := ρ) (ρL := ρL) (enc := enc) (dflt := E.dflt) (C := C)
      (L := E.lhs q) (nq := E.nq)
      (by rw [hL, Pkg.plugPkgOk_mapOrc_id]; exact hokL)
      (by rw [hL, Pkg.plugSepOk_mapOrc_id]; exact hsepL) (E.lhs_side q)
      (by rw [hL, Pkg.sideOk_mapOrc_id]; exact hsideL) hC hρ
      (fun o => by rw [hL, Pkg.mapOrc, OSet.sideDecl?_mapOrc_id]; exact E.lhs_decl o)
      (fun o => hq o)).1
    have h₂ := (Pkg.plugPkg_realizes (ρ := ρ) (ρL := ρL) (enc := enc) (dflt := E.dflt) (C := C)
      (L := E.rhs q) (nq := E.nq)
      (by rw [hR, Pkg.plugPkgOk_mapOrc_id]; exact hokR)
      (by rw [hR, Pkg.plugSepOk_mapOrc_id]; exact hsepR) (E.rhs_side q)
      (by rw [hR, Pkg.sideOk_mapOrc_id]; exact hsideR) hC hρ
      (fun o => by rw [hR, Pkg.mapOrc, OSet.sideDecl?_mapOrc_id]; exact E.rhs_decl o)
      (fun o => hq o)).2
    rw [hplL] at h₁
    rw [hplR] at h₂
    have hmid := Pkg.realizes_sysOver ρ enc C (E.realizes q ρL hρ)
    intro ζ
    refine (((h₁.trans hmid).trans h₂) ζ).mono fun Z => ?_
    have hs : ((C.den ρ enc).prot.reduction Z).IsSlotBound
        (Prod.fst : E.Op × List (Val S) → E.Op) (C.callBound ρ enc) :=
      C.isSlotBound_reduction ρ Prod.fst enc (fun _ _ => rfl) Z
    have hB : ((C.den ρ enc).prot.reduction Z).IsSlotBound Prod.fst q := fun o =>
      (hs o).mono (hq o)
    simp [OracleAdv.cap_eq_of_isSlotBound E.dflt hB]
  · cases h

/-- **Soundness of the `crypto` step.** When `crypto E C G = some G'`, the game `G` realizes
`G'` with bound, at the environment `Z`, the bound of the equivalence at the call bound of the
context and the reduction of `Z` against the protocol of the context. -/
theorem crypto_sound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] {E : CvEquiv S}
    {C : CryptoCtx S E I} {G G' : Game S I} (h : crypto E C G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (cryptoBound ρ enc E C) :=
  crypto_sound_of_le ρ enc h le_rfl

end CatCrypt.GameLang

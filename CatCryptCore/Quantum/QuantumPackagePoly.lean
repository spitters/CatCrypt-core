/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QuantumPackage
public import PolyFun.PFunctor.Handler.Stateful.Link
public import CatCryptCore.Container.StatefulHandlerLaws

/-!
# Quantum packages as stateful handlers of polynomial interfaces

An oracle interface `QIface` is a polynomial functor (`QIface.toPF`): its queries are the
positions and the answer types the directions. The instruments of a `D`-dimensional system form
the polynomial `instrSig D`, whose positions are a register, an outcome type and an instrument on
the register, and whose direction at such a position is the outcome. A program `QProg D R I` is a
free program (`PFunctor.FreeM`, PolyFun) over the sum `progSig R I` of the instruments on the
registers `R` and the interface `I` (`QProg.equivFree`). Forgetting that a register lies in `R`
is a lens `progSig R I → instrSig D + I.toPF`, and `QProg.embed` is the free program along it.

A package `P : QPkg D I E` is then a stateful handler `P.handler` of `E.toPF` over free programs
of `instrSig D + I.toPF` (a package of PolyFun's `Handler.Stateful.Link`), and an implementation
`QImpl D T I` is literally a stateful handler of `I.toPF` in the monad `CPComp D`. The semantics
`QPkg.sem` is PolyFun's `link` of the package with the sum `regImpl impl` of the register lifts and
`impl` (`QPkg.sem_eq_link`). Linking of quantum packages is PolyFun's `link` with the inner package
extended by the identity on instruments (`QPkg.handler_link`), and parallel composition is
PolyFun's `sumMap` relabelled along the lens `mergeLens` that sends both copies of the instruments
to one (`QPkg.handler_par`). Register disjointness enters only to form `QPkg.link` and `QPkg.par`.

The associativity of linking and the interchange law of `QuantumPackage` follow as corollaries of
PolyFun's `Stateful.link_assoc` and `Stateful.sumMap_link_sumMap`.

## Main definitions

* `QIface.toPF`, `instrSig`, `instrSigOn`, `progSig`: interfaces and instruments as polynomials.
* `QProg.toFree`, `QProg.ofFree`, `QProg.equivFree`: programs are free programs over `progSig`.
* `QProg.embed`: a program as a free program over the register-free signature.
* `QPkg.handlerOn`, `QPkg.handler`: a package as a PolyFun stateful handler.
* `regImpl`: the handler of the instruments and the imports in the monad `CPComp D`.
* `instrExt`: a package extended by the identity on instruments.
* `mergeLens`: the lens merging the instruments of two parallel packages.

## Main results

* `QProg.embed_eq_mapLens_toFree`, `QPkg.handler_eq_mapLens`: the register-free form is the
  indexed form along the forgetful lens.
* `QProg.interp_eq_liftM`: interpretation is PolyFun's `FreeM.liftM`.
* `QPkg.sem_eq_link`: the semantics of a package is PolyFun's `link`.
* `QPkg.handler_link`, `QPkg.handler_par`: linking and parallel composition of quantum packages
  are PolyFun's `link` and `sumMap`.
* `QPkg.link_assoc_of_stateful`: associativity of linking, from `Stateful.link_assoc`.
* `QPkg.link_par_interchange_of_sumMap`: the interchange law, from `Stateful.sumMap_link_sumMap`.
* `QPkg.link_assoc`: linking is associative.
* `QPkg.link_par_interchange`: the interchange law of parallel composition and linking.
* `QPkg.play_link_assoc`, `QPkg.qGameAdvBound_link_iff`: the reduction lemma.

## References

* N. Niu and D. I. Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*,
  §6.3.1 (left distributivity of the composition product over sums).
* Brzuska, Delignat-Lavaud, Fournet, Kohbrok, Kohlweiss, *State Separation for Code-Based
  Game-Playing Proofs*, ASIACRYPT 2018.

## Search words

quantum package, SSP, state separation, polynomial functor, PolyFun, stateful handler, free
monad, link, interchange law, associativity of linking, instrument signature.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QuantumPackage

open PFunctor PFunctor.Handler CatCrypt.Crypto.HandlerLaws CatCrypt.Crypto.UCMonad.CPCompUC

universe u v w w'

variable {D : ℕ}

/-! ## Interfaces and instruments as polynomials -/

/-- An oracle interface as a polynomial functor: queries are positions, answers directions. -/
abbrev QIface.toPF (I : QIface) : PFunctor.{0, 0} where
  A := I.Q
  B := I.A

/-- The instruments of a `D`-dimensional system: a position is a register, an outcome type and
an instrument on the register; its direction is the outcome. -/
abbrev instrSig (D : ℕ) : PFunctor.{1, 0} where
  A := (r : QReg D) × (β : Type) × CPComp r.dim β
  B x := x.2.1

/-- The instruments on the registers `R`. -/
abbrev instrSigOn (R : Set (QReg D)) : PFunctor.{1, 0} where
  A := (r : R) × (β : Type) × CPComp r.1.dim β
  B x := x.2.1

/-- The signature of programs over the registers `R` calling the interface `I`. -/
abbrev progSig (R : Set (QReg D)) (I : QIface) : PFunctor.{1, 0} := instrSigOn R + I.toPF

/-- The lens forgetting that a register lies in `R`. -/
def instrForget (R : Set (QReg D)) : Lens (instrSigOn R) (instrSig D) where
  toFunA x := ⟨x.1.1, x.2.1, x.2.2⟩
  toFunB _ b := b

/-- The lens from `progSig R I` to the register-free signature `instrSig D + I.toPF`. -/
def progForget (R : Set (QReg D)) (I : QIface) : Lens (progSig R I) (instrSig D + I.toPF) :=
  Lens.sumMap (instrForget R) (Lens.id I.toPF)

/-! ## Programs are free programs -/

namespace QProg

variable {R R' : Set (QReg D)} {I J : QIface} {α β : Type}

/-- A program as a free program over `progSig R I`. -/
def toFree : QProg D R I α → FreeM (progSig R I) α
  | ret a => .pure a
  | op r C k => .liftBind (.inl ⟨r, _, C⟩) fun b => toFree (k b)
  | call q k => .liftBind (.inr q) fun x => toFree (k x)

/-- A free program over `progSig R I` as a program. -/
def ofFree : FreeM (progSig R I) α → QProg D R I α
  | .pure a => ret a
  | .liftBind (.inl x) k => op x.1 x.2.2 fun b => ofFree (k b)
  | .liftBind (.inr q) k => call q fun y => ofFree (k y)

/-- Programs over the registers `R` calling `I` are the free monad on `progSig R I`. -/
def equivFree : QProg D R I α ≃ FreeM (progSig R I) α where
  toFun := toFree
  invFun := ofFree
  left_inv p := by
    induction p with
    | ret a => rfl
    | op r C k ih => exact congrArg (op r C) (funext ih)
    | call q k ih => exact congrArg (call q) (funext ih)
  right_inv x := by
    induction x with
    | pure a => rfl
    | lift_bind a k ih =>
      cases a with
      | inl y => exact congrArg (FreeM.liftBind (P := progSig R I) (Sum.inl y)) (funext ih)
      | inr q => exact congrArg (FreeM.liftBind (P := progSig R I) (Sum.inr q)) (funext ih)

/-- A program as a free program over the register-free signature `instrSig D + I.toPF`. -/
def embed : QProg D R I α → FreeM (instrSig D + I.toPF) α
  | ret a => .pure a
  | op r C k => .liftBind (.inl ⟨r.1, _, C⟩) fun b => embed (k b)
  | call q k => .liftBind (.inr q) fun x => embed (k x)

/-- The register-free form is the free program transported along the forgetful lens. -/
theorem embed_eq_mapLens_toFree (p : QProg D R I α) :
    p.embed = p.toFree.mapLens (progForget R I) := by
  induction p with
  | ret a => rfl
  | op r C k ih => exact congrArg (FreeM.liftBind _) (funext ih)
  | call q k ih => exact congrArg (FreeM.liftBind _) (funext ih)

/-- `embed` commutes with sequencing. -/
theorem embed_bind (p : QProg D R I α) (f : α → QProg D R I β) :
    (p >>= f).embed = p.embed >>= fun a => (f a).embed := by
  induction p with
  | ret a => rfl
  | op r C k ih => exact congrArg (FreeM.liftBind _) (funext ih)
  | call q k ih => exact congrArg (FreeM.liftBind _) (funext ih)

/-- `embed` commutes with mapping. -/
theorem embed_map (p : QProg D R I α) (f : α → β) : (f <$> p).embed = f <$> p.embed := by
  rw [map_eq_bind_pure_comp, embed_bind, map_eq_bind_pure_comp]
  rfl

/-- **Interpretation is `FreeM.liftM`.** A program interpreted by meanings of the instruments and
calls that factor through a handler `h` of the register-free signature is the free program
interpreted by `h`. -/
theorem interp_eq_liftM {M : Type → Type u} [Monad M] (h : Handler M (instrSig D + I.toPF))
    (hop : (r : R) → (β : Type) → CPComp r.1.dim β → M β) (hcall : (q : I.Q) → M (I.A q))
    (hh : ∀ (r : R) (β : Type) (C : CPComp r.1.dim β), hop r β C = h (.inl ⟨r.1, β, C⟩))
    (hc : ∀ q, hcall q = h (.inr q)) (p : QProg D R I α) :
    p.interp hop hcall = p.embed.liftM h := by
  induction p with
  | ret a => rfl
  | op r C k ih =>
    rw [interp_op, hh]
    exact congrArg (h _ >>= ·) (funext ih)
  | call q k ih =>
    rw [interp_call, hc]
    exact congrArg (h _ >>= ·) (funext ih)

/-- Renaming into a larger register set with each call kept is invisible to `embed`. -/
theorem embed_rename_ret (h : R ⊆ R') (p : QProg D R I α) :
    (p.rename h fun q => call q ret).embed = p.embed := by
  induction p with
  | ret a => rfl
  | op r C k ih => exact congrArg (FreeM.liftBind _) (funext ih)
  | call q k ih => exact congrArg (FreeM.liftBind _) (funext ih)

/-- Renaming the calls along a lens of interfaces is `FreeM.mapLens` along the lens. -/
theorem embed_rename_call (h : R ⊆ R') (l : Lens I.toPF J.toPF)
    (g : (q : I.Q) → QProg D R' J (I.A q))
    (hg : ∀ q, g q = call (l.toFunA q) fun x => ret (l.toFunB q x)) (p : QProg D R I α) :
    (p.rename h g).embed = p.embed.mapLens (Lens.sumMap (Lens.id (instrSig D)) l) := by
  induction p with
  | ret a => rfl
  | op r C k ih => exact congrArg (FreeM.liftBind _) (funext ih)
  | call q k ih =>
    change (g q >>= fun x => (k x).rename h g).embed = _
    rw [hg]
    exact congrArg (FreeM.liftBind _) (funext fun x => ih _)

/-- `embed` with the state passed along, as a morphism of monads. -/
def embedSt {U : Type} :
    QMonadHom (StateT U (QProg D R I)) (StateT U (FreeM (instrSig D + I.toPF))) where
  app y := StateT.mk fun u => (y.run u).embed
  map_pure _ := rfl
  map_bind y f := by
    refine StateT.ext fun u => ?_
    change ((y >>= f).run u).embed = _
    rw [StateT.run_bind, embed_bind, StateT.run_bind]
    rfl

end QProg

open QProg

/-! ## Packages are stateful handlers -/

/-- The handler of the instruments and of the imports in the monad `CPComp D`: an instrument is
lifted from its register to the system, an imported call is answered by `impl`. -/
def regImpl {T : Type} {I : QIface} (impl : QImpl D T I) :
    Handler.Stateful (CPComp D) T (instrSig D + I.toPF) :=
  Handler.sum (Handler.mk fun x => StateT.lift (x.1.lift x.2.1 x.2.2)) (Handler.mk impl)

/-- The instruments passed through to the imports, with the state unchanged. -/
def instrPass {J : QIface} {U : Type} :
    Handler.Stateful (FreeM (instrSig D + J.toPF)) U (instrSig D) :=
  ⟨fun x => StateT.lift (FreeM.lift (P := instrSig D + J.toPF) (Sum.inl x))⟩

/-- A package extended by the identity on instruments. -/
def instrExt {I J : QIface} {U : Type}
    (h : Handler.Stateful (FreeM (instrSig D + J.toPF)) U I.toPF) :
    Handler.Stateful (FreeM (instrSig D + J.toPF)) U (instrSig D + I.toPF) :=
  Handler.sum instrPass h

/-- The left injection of interfaces into their sum `QIface.sum`. -/
def sumInl (I₁ I₂ : QIface) : Lens I₁.toPF (I₁.sum I₂).toPF where
  toFunA := Sum.inl
  toFunB _ d := d

/-- The right injection of interfaces into their sum `QIface.sum`. -/
def sumInr (I₁ I₂ : QIface) : Lens I₂.toPF (I₁.sum I₂).toPF where
  toFunA := Sum.inr
  toFunB _ d := d

/-- The lens merging the instruments of two parallel packages into one copy. -/
def mergeLens (I₁ I₂ : QIface) :
    Lens ((instrSig D + I₁.toPF) + (instrSig D + I₂.toPF)) (instrSig D + (I₁.sum I₂).toPF) :=
  Lens.sumPair (Lens.sumMap (Lens.id (instrSig D)) (sumInl I₁ I₂))
    (Lens.sumMap (Lens.id (instrSig D)) (sumInr I₁ I₂))

/-! ## Laws of PolyFun's packages used for the corollaries -/

section HandlerLaws

variable {m : Type → Type v} [Monad m] [LawfulMonad m] {M : PFunctor.{w, 0}}
  {N : PFunctor.{w', 0}} {E' : PFunctor.{u, 0}} {S S' U : Type}

/-- Transport along a state equivalence commutes with relabelling the imports. -/
theorem mapLens_stateCongr (l : Lens M N) (e : S ≃ S') (h : Handler.Stateful (FreeM M) S E') :
    (Stateful.stateCongr e h).mapLens l = Stateful.stateCongr e (h.mapLens l) := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun s => ?_
  simp only [Stateful.mapLens_apply_run, Stateful.stateCongr_apply_run, FreeM.mapLens_map]

end HandlerLaws

/-- Extending by the identity on instruments commutes with linking an extended package. -/
theorem instrExt_link {I J K : QIface} {U V : Type}
    (g : Handler.Stateful (FreeM (instrSig D + J.toPF)) U I.toPF)
    (k : Handler.Stateful (FreeM (instrSig D + K.toPF)) V J.toPF) :
    instrExt (g.link (instrExt k)) = (instrExt g).link (instrExt k) := by
  refine Handler.ext fun a => ?_
  rcases a with x | q
  · refine StateT.ext fun st => ?_
    obtain ⟨u, v⟩ := st
    rw [Stateful.link_apply_run]
    rfl
  · rfl

/-- Extending a parallel package by the identity on instruments, reindexed along `mergeLens`, is
the parallel composite of the extended packages. -/
theorem instrExt_sumMap_reindex {I₁ I₂ J₁ J₂ : QIface} {U₁ U₂ : Type}
    (a : Handler.Stateful (FreeM (instrSig D + J₁.toPF)) U₁ I₁.toPF)
    (b : Handler.Stateful (FreeM (instrSig D + J₂.toPF)) U₂ I₂.toPF) :
    (instrExt (I := I₁.sum I₂) ((Stateful.sumMap a b).mapLens (mergeLens J₁ J₂))).reindex
        (Handler.ofLens (mergeLens I₁ I₂))
      = (Stateful.sumMap (instrExt a) (instrExt b)).mapLens (mergeLens J₁ J₂) := by
  refine Handler.ext fun x => ?_
  rcases x with (y | q) | (y | q) <;> refine StateT.ext fun st => ?_ <;> obtain ⟨u₁, u₂⟩ := st
  · rfl
  · exact bind_pure (((Stateful.sumMap a b).mapLens (mergeLens J₁ J₂) (Sum.inl q)).run (u₁, u₂))
  · rfl
  · exact bind_pure (((Stateful.sumMap a b).mapLens (mergeLens J₁ J₂) (Sum.inr q)).run (u₁, u₂))

/-- A transported implementation simulates the original one along the equivalence. -/
theorem QImpl.simulates_of_stateCongr_eq {E : QIface} {S S' : Type} {f : S → S'}
    {X : QImpl D S E} {Y : QImpl D S' E} (e : S ≃ S')
    (hY : Y = ⇑(Handler.Stateful.stateCongr e ⟨X⟩ : Handler.Stateful (CPComp D) S' E.toPF))
    (hf : ∀ s, f s = e s) :
    QImpl.Simulates f X Y := by
  intro q t
  rw [hY, Stateful.stateCongr_apply_run, hf, Equiv.symm_apply_apply]
  exact congrArg (· <$> (X q).run t) (funext fun p => by simp only [Prod.map, hf])

/-- An implementation transported along an equivalence is simulated by the original one along
the inverse equivalence. -/
theorem QImpl.simulates_of_eq_stateCongr {E : QIface} {S S' : Type} {f : S → S'}
    {X : QImpl D S E} {Y : QImpl D S' E} (e : S' ≃ S)
    (hX : X = ⇑(Handler.Stateful.stateCongr e ⟨Y⟩ : Handler.Stateful (CPComp D) S E.toPF))
    (hf : ∀ s, f s = e.symm s) :
    QImpl.Simulates f X Y := by
  intro q t
  rw [hX, Stateful.stateCongr_apply_run, Functor.map_map, hf]
  refine (id_map _).symm.trans (congrArg (· <$> (Y q).run (e.symm t)) (funext fun p => ?_))
  simp only [Prod.map, hf, Equiv.symm_apply_apply, _root_.id]

namespace QPkg

variable {I J K E E₁ E₂ I₁ I₂ J₁ J₂ : QIface} {T : Type}

/-- A package as a stateful handler of its exports over free programs of `progSig`. -/
def handlerOn (P : QPkg D I E) : Handler.Stateful (FreeM (progSig P.regs I)) P.S E.toPF :=
  ⟨fun q => StateT.mk fun s => ((P.oracle q).run s).toFree⟩

/-- A package as a stateful handler of its exports over free programs of the register-free
signature: a package of PolyFun. -/
def handler (P : QPkg D I E) : Handler.Stateful (FreeM (instrSig D + I.toPF)) P.S E.toPF :=
  ⟨fun q => StateT.mk fun s => ((P.oracle q).run s).embed⟩

/-- The register-free handler is the indexed handler along the forgetful lens. -/
theorem handler_eq_mapLens (P : QPkg D I E) :
    P.handler = P.handlerOn.mapLens (progForget P.regs I) := by
  refine Handler.ext fun q => ?_
  exact StateT.ext fun s => embed_eq_mapLens_toFree _

/-- **The semantics is PolyFun's `link`.** -/
theorem sem_eq_link (P : QPkg D I E) (impl : QImpl D T I) :
    P.sem impl = ⇑(P.handler.link (regImpl impl)) := by
  funext q
  refine StateT.ext fun st => ?_
  rw [sem_run, Stateful.link_apply_run]
  rw [QuantumPackage.run, interp_eq_liftM (regImpl impl)
    (fun r β C => StateT.lift (r.1.lift β C)) impl (fun _ _ _ => rfl) (fun _ => rfl)]
  rfl

/-- **Linking is PolyFun's `link`** with the inner package extended by the identity on
instruments. -/
theorem handler_link (P : QPkg D I E) (Q : QPkg D J I) (h : RegsDisjoint P.regs Q.regs) :
    (P.link Q h).handler = P.handler.link (instrExt Q.handler) := by
  refine Handler.ext fun q => ?_
  refine StateT.ext fun st => ?_
  rw [Stateful.link_apply_run]
  change ((stApp (M := QProg D (P.regs ∪ Q.regs) J)
    (fun (r : P.regs) _ C => op ⟨r.1, Set.mem_union_left _ r.2⟩ C ret)
    (fun q' => widenSt Set.subset_union_right (Q.oracle q')) (P.oracle q)).run st).embed = _
  rw [stApp_run, embed_map]
  congr 1
  have e := interp_hom (embedSt (U := Q.S))
    (fun (r : P.regs) β C => StateT.lift (op ⟨r.1, Set.mem_union_left _ r.2⟩ C ret :
      QProg D (P.regs ∪ Q.regs) J β))
    (fun q' => widenSt Set.subset_union_right (Q.oracle q')) ((P.oracle q).run st.1)
  refine (congrArg (fun z => z.run st.2) e).trans ?_
  have e2 := interp_eq_liftM (instrExt Q.handler)
    (fun (r : P.regs) β C => (embedSt (U := Q.S)).app
      (StateT.lift (op ⟨r.1, Set.mem_union_left _ r.2⟩ C ret : QProg D (P.regs ∪ Q.regs) J β)))
    (fun q' => (embedSt (U := Q.S)).app
      (widenSt (R' := P.regs ∪ Q.regs) Set.subset_union_right (Q.oracle q')))
    (fun _ _ _ => rfl) (fun _ => StateT.ext fun _ => embed_rename_ret Set.subset_union_right _)
    ((P.oracle q).run st.1)
  exact congrArg (fun z => z.run st.2) e2

/-- **Parallel composition is PolyFun's `sumMap`**, relabelled along `mergeLens`. -/
theorem handler_par (P₁ : QPkg D I₁ E₁) (P₂ : QPkg D I₂ E₂) (h : RegsDisjoint P₁.regs P₂.regs) :
    (P₁.par P₂ h).handler
      = (Stateful.sumMap P₁.handler P₂.handler).mapLens (mergeLens I₁ I₂) := by
  refine Handler.ext fun q => ?_
  rcases q with q | q <;> refine StateT.ext fun st => ?_
  · refine (embed_map _ _).trans ?_
    refine (congrArg (Functor.map _)
      (embed_rename_call _ (sumInl I₁ I₂) _ (fun _ => rfl) _)).trans ?_
    refine Eq.trans ?_ (rfl : (Prod.map id (·, st.2) <$>
      (((P₁.oracle q).run st.1).embed.mapLens Lens.inl)).mapLens (mergeLens I₁ I₂) = _)
    rw [FreeM.mapLens_map, FreeM.mapLens_mapLens]
    rfl
  · refine (embed_map _ _).trans ?_
    refine (congrArg (Functor.map _)
      (embed_rename_call _ (sumInr I₁ I₂) _ (fun _ => rfl) _)).trans ?_
    refine Eq.trans ?_ (rfl : (Prod.map id (st.1, ·) <$>
      (((P₂.oracle q).run st.2).embed.mapLens Lens.inr)).mapLens (mergeLens I₁ I₂) = _)
    rw [FreeM.mapLens_map, FreeM.mapLens_mapLens]
    rfl

/-- **Associativity of linking**, as a corollary of PolyFun's `Stateful.link_assoc`: `(A ∘ P) ∘ Q`
and `A ∘ (P ∘ Q)` have the same semantics up to the reassociation of their states. -/
theorem link_assoc_of_stateful (A : QPkg D I E) (P : QPkg D J I) (Q : QPkg D K J)
    (hAP : RegsDisjoint A.regs P.regs) (hAPQ : RegsDisjoint (A.link P hAP).regs Q.regs)
    (hPQ : RegsDisjoint P.regs Q.regs) (hA : RegsDisjoint A.regs (P.link Q hPQ).regs)
    (impl : QImpl D T K) :
    QImpl.Simulates
      (fun st : (((A.S × P.S) × Q.S) × T) => ((st.1.1.1, (st.1.1.2, st.1.2)), st.2))
      (((A.link P hAP).link Q hAPQ).sem impl) ((A.link (P.link Q hPQ) hA).sem impl) := by
  refine QImpl.simulates_of_eq_stateCongr
    ((Equiv.prodAssoc A.S P.S Q.S).symm.prodCongr (Equiv.refl T)) ?_ (fun _ => rfl)
  rw [sem_eq_link, sem_eq_link]
  simp only [handler_link]
  rw [Stateful.link_assoc A.handler (instrExt P.handler) (instrExt Q.handler), ← instrExt_link,
    stateCongr_link]

/-- **The interchange law**, as a corollary of PolyFun's `Stateful.sumMap_link_sumMap`:
`(P₁ ∥ P₂) ∘ (Q₁ ∥ Q₂)` and `(P₁ ∘ Q₁) ∥ (P₂ ∘ Q₂)` have the same semantics up to the exchange of
the middle states. -/
theorem link_par_interchange_of_sumMap (P₁ : QPkg D I₁ E₁) (P₂ : QPkg D I₂ E₂)
    (Q₁ : QPkg D J₁ I₁) (Q₂ : QPkg D J₂ I₂) (hP : RegsDisjoint P₁.regs P₂.regs)
    (hQ : RegsDisjoint Q₁.regs Q₂.regs)
    (hPQ : RegsDisjoint (P₁.par P₂ hP).regs (Q₁.par Q₂ hQ).regs)
    (h₁ : RegsDisjoint P₁.regs Q₁.regs) (h₂ : RegsDisjoint P₂.regs Q₂.regs)
    (hL : RegsDisjoint (P₁.link Q₁ h₁).regs (P₂.link Q₂ h₂).regs)
    (impl : QImpl D T (J₁.sum J₂)) :
    QImpl.Simulates
      (fun st : ((P₁.S × Q₁.S) × (P₂.S × Q₂.S)) × T =>
        (((st.1.1.1, st.1.2.1), (st.1.1.2, st.1.2.2)), st.2))
      (((P₁.link Q₁ h₁).par (P₂.link Q₂ h₂) hL).sem impl)
      (((P₁.par P₂ hP).link (Q₁.par Q₂ hQ) hPQ).sem impl) := by
  refine QImpl.simulates_of_stateCongr_eq
    ((Equiv.prodProdProdComm P₁.S Q₁.S P₂.S Q₂.S).prodCongr (Equiv.refl T)) ?_ (fun _ => rfl)
  rw [sem_eq_link, sem_eq_link]
  simp only [handler_link, handler_par]
  have e1 := (link_reindex_ofLens (mergeLens I₁ I₂) (Stateful.sumMap P₁.handler P₂.handler)
    (instrExt (I := I₁.sum I₂)
      ((Stateful.sumMap Q₁.handler Q₂.handler).mapLens (mergeLens J₁ J₂)))).symm
  rw [instrExt_sumMap_reindex, ← Stateful.mapLens_link, Stateful.sumMap_link_sumMap,
    mapLens_stateCongr] at e1
  refine congrArg Handler.toFun ?_
  refine (congrArg (fun z => Stateful.link z (regImpl impl)) e1).trans ?_
  exact stateCongr_link _ _ _

/-- **Associativity of linking.** `(A ∘ P) ∘ Q` and `A ∘ (P ∘ Q)` have the same semantics up
to the reassociation of their states. -/
theorem link_assoc (A : QPkg D I E) (P : QPkg D J I) (Q : QPkg D K J)
    (hAP : RegsDisjoint A.regs P.regs) (hAPQ : RegsDisjoint (A.link P hAP).regs Q.regs)
    (hPQ : RegsDisjoint P.regs Q.regs) (hA : RegsDisjoint A.regs (P.link Q hPQ).regs)
    (impl : QImpl D T K) :
    QImpl.Simulates
      (fun st : (((A.S × P.S) × Q.S) × T) => ((st.1.1.1, (st.1.1.2, st.1.2)), st.2))
      (((A.link P hAP).link Q hAPQ).sem impl) ((A.link (P.link Q hPQ) hA).sem impl) :=
  link_assoc_of_stateful A P Q hAP hAPQ hPQ hA impl

/-- **The interchange law.** `(P₁ ∥ P₂) ∘ (Q₁ ∥ Q₂)` and `(P₁ ∘ Q₁) ∥ (P₂ ∘ Q₂)` have the same
semantics up to the exchange of the middle states. -/
theorem link_par_interchange (P₁ : QPkg D I₁ E₁) (P₂ : QPkg D I₂ E₂) (Q₁ : QPkg D J₁ I₁)
    (Q₂ : QPkg D J₂ I₂) (hP : RegsDisjoint P₁.regs P₂.regs) (hQ : RegsDisjoint Q₁.regs Q₂.regs)
    (hPQ : RegsDisjoint (P₁.par P₂ hP).regs (Q₁.par Q₂ hQ).regs)
    (h₁ : RegsDisjoint P₁.regs Q₁.regs) (h₂ : RegsDisjoint P₂.regs Q₂.regs)
    (hL : RegsDisjoint (P₁.link Q₁ h₁).regs (P₂.link Q₂ h₂).regs)
    (impl : QImpl D T (J₁.sum J₂)) :
    QImpl.Simulates
      (fun st : ((P₁.S × Q₁.S) × (P₂.S × Q₂.S)) × T =>
        (((st.1.1.1, st.1.2.1), (st.1.1.2, st.1.2.2)), st.2))
      (((P₁.link Q₁ h₁).par (P₂.link Q₂ h₂) hL).sem impl)
      (((P₁.par P₂ hP).link (Q₁.par Q₂ hQ) hPQ).sem impl) :=
  link_par_interchange_of_sumMap P₁ P₂ Q₁ Q₂ hP hQ hPQ h₁ h₂ hL impl

/-- **The reduction lemma.** The game of the adversary `A` against `P ∘ Q` is the game of the
reduction `A ∘ P` against `Q`. -/
theorem play_link_assoc {hon : Type} (A : QPkg D I (QIface.main hon)) (P : QPkg D J I)
    (Q : QPkg D QIface.empty J)
    (hAP : RegsDisjoint A.regs P.regs) (hAPQ : RegsDisjoint (A.link P hAP).regs Q.regs)
    (hPQ : RegsDisjoint P.regs Q.regs) (hA : RegsDisjoint A.regs (P.link Q hPQ).regs)
    (x : hon) :
    (A.link (P.link Q hPQ) hA).play x = ((A.link P hAP).link Q hAPQ).play x := by
  have e := link_assoc A P Q hAP hAPQ hPQ hA emptyImpl x (((A.init, P.init), Q.init), ())
  dsimp only at e
  refine (congrArg (Prod.fst <$> ·) e).trans ?_
  rw [Functor.map_map]
  rfl

/-- **The reduction lemma at the advantage.** The adversary `A` distinguishes `P ∘ Q₀` from
`P ∘ Q₁` with advantage at most `ε` exactly when the reduction `A ∘ P` distinguishes `Q₀` from
`Q₁` with advantage at most `ε`. -/
theorem qGameAdvBound_link_iff {hon : Type} (A : QPkg D I (QIface.main hon)) (P : QPkg D J I)
    (Q₀ Q₁ : QPkg D QIface.empty J) (hAP : RegsDisjoint A.regs P.regs)
    (hAPQ₀ : RegsDisjoint (A.link P hAP).regs Q₀.regs)
    (hAPQ₁ : RegsDisjoint (A.link P hAP).regs Q₁.regs)
    (hPQ₀ : RegsDisjoint P.regs Q₀.regs) (hPQ₁ : RegsDisjoint P.regs Q₁.regs)
    (hA₀ : RegsDisjoint A.regs (P.link Q₀ hPQ₀).regs)
    (hA₁ : RegsDisjoint A.regs (P.link Q₁ hPQ₁).regs) (ε : ENNReal) :
    QGameAdvBound (fun x => (A.link (P.link Q₀ hPQ₀) hA₀).play x)
        (fun x => (A.link (P.link Q₁ hPQ₁) hA₁).play x) ε ↔
      QGameAdvBound (fun x => ((A.link P hAP).link Q₀ hAPQ₀).play x)
        (fun x => ((A.link P hAP).link Q₁ hAPQ₁).play x) ε := by
  have e₀ : (fun x => (A.link (P.link Q₀ hPQ₀) hA₀).play x)
      = fun x => ((A.link P hAP).link Q₀ hAPQ₀).play x :=
    funext fun x => play_link_assoc A P Q₀ hAP hAPQ₀ hPQ₀ hA₀ x
  have e₁ : (fun x => (A.link (P.link Q₁ hPQ₁) hA₁).play x)
      = fun x => ((A.link P hAP).link Q₁ hAPQ₁).play x :=
    funext fun x => play_link_assoc A P Q₁ hAP hAPQ₁ hPQ₁ hA₁ x
  rw [e₀, e₁]

end QPkg

end CatCrypt.Quantum.QuantumPackage

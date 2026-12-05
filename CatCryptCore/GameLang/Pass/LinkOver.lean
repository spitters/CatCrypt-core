/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SwapOver
public import CatCryptCore.GameLang.LinkLaws
public import CatCryptCore.Crypto.OracleAdversaryStateMap

/-!
# Passes over imports in link contexts

A pass sound over every keyed game of the imports is sound in every link context.

**The package as the importer.** The link of a package `P` with a protocol `R` that answers its
imports is, over a keyed game `K`, the package over `K` seen through `R`
(`OProt.link_realizes`), so soundness over every keyed game gives soundness in the context
`(−).link R` (`Pkg.realizes_link_left_of_over`), and in particular in the link `Pkg.link P P₂ N`
of the package with a package `P₂` answering its imports through the encoding `N`
(`Pkg.realizes_link_of_over`). With associativity of the link (`Pkg.den_link_assoc`,
`GameLang/LinkLaws.lean`) this covers a chain of links with the package at its head
(`Pkg.realizes_link_assoc_of_over`).

**The package as the imported one.** In the link `Pkg.link P₁ P N` the package `P` answers the
imports of `P₁`, which sees it as the keyed game `K.over (P.exportProt N)`. A realization of the
systems of `P` over `K` does not bound the adversaries of this keyed game, which may ask any
number of queries, so the congruence rests on the coupled activations of the proof of soundness
over imports: the oracle of `K` seen through the protocol of a package and of the package with its
bodies mapped are images of one oracle on seeds, memories and states of `K`
(`Pkg.simOracle_impl_actOracle`), on the states of an invariant kept by the bodies, so the two keyed
games accept every adversary with the same probability (`Pkg.accept_over_mapBody`), and the links
realize each other at distance `0` (`Pkg.realizes_link_right_mapBody`). The example is `swap` on the
imported package of a link (`swap_sound_link_right`).

## Main definitions

* `Pkg.actOracle` — the activations of a package over a keyed game as an oracle.

## Main results

* `Pkg.realizes_link_left_of_over`, `Pkg.realizes_link_of_over`,
  `Pkg.realizes_link_assoc_of_over` — the package as the importer of a link.
* `OProt.simRed_link`, `KeyedGame.accept_over_link` — reductions through a link.
* `Pkg.simOracle_impl_actOracle`, `Pkg.accept_over_mapBody`, `Pkg.realizes_link_right_mapBody`,
  `Pkg.realizes_link_right_of_leqOver` — the package as the imported one.
* `swap_sound_link_right` — `swap` on the imported package of a link.

## References

* Canetti, *Universally composable security*, J. ACM 2020 (composition with a context).
* Brzuska, Delignat-Lavaud, Fournet, Kohbrok, Kohlweiss, *State separating proofs*,
  ASIACRYPT 2018 (the link of packages).

Search words: link, context, congruence, composition, imports, keyed game, soundness over imports,
state separating proofs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp Imp₂ Imp₃ : ImpSig S} {I I₂ I₃ : CvIface}

/-! ## The package as the importer of a link -/

section Left

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness in a link context, the package importing.** Packages `P` and `P'` that realize
each other at distance `0` over every keyed game of their imports realize each other at distance
`0` linked with any protocol `R` answering their imports, over every keyed game of the imports of
`R`. -/
theorem Pkg.realizes_link_left_of_over {P P' : Pkg S Imp I}
    (h : ∀ K : KeyedGame Imp.Q Imp.A, Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun _ _ => 0)
    {υ Q A : Type} (R : OProt υ Imp.Q Imp.A Q A) (K : KeyedGame Q A) :
    Realizes (((P.den ρ enc).prot.link R).sys K) (((P'.den ρ enc).prot.link R).sys K)
      fun _ _ => 0 := by
  have h₁ := OProt.link_realizes (P.den ρ enc).prot R K
  have h₂ := h (K.over R)
  have h₃ := OProt.link_realizes (P'.den ρ enc).prot R K
  intro ζ
  simpa using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ).symm

/-- **Soundness in the link of packages, the package importing.** Packages `P` and `P'` that
realize each other at distance `0` over every keyed game of their imports realize each other at
distance `0` linked with a package `P₂` through the import encoding `N`. -/
theorem Pkg.realizes_link_of_over {P P' : Pkg S Imp I}
    (h : ∀ K : KeyedGame Imp.Q Imp.A, Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun _ _ => 0)
    {σ : Type} (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂)) (K : KeyedGame Imp₂.Q Imp₂.A) :
    Realizes ((Pkg.link ρ enc P enc₂ P₂ N).sys K) ((Pkg.link ρ enc P' enc₂ P₂ N).sys K)
      fun _ _ => 0 :=
  Pkg.realizes_link_left_of_over ρ enc h (P₂.exportProt ρ enc₂ N) K

/-- **Soundness at the head of a chain of links.** Packages `P` and `P'` that realize each other
at distance `0` over every keyed game of their imports realize each other at distance `0` at the
head of the chain `(P ∘ P₂) ∘ P₃` of links, by associativity of the link. -/
theorem Pkg.realizes_link_assoc_of_over {P P' : Pkg S Imp I}
    (h : ∀ K : KeyedGame Imp.Q Imp.A, Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun _ _ => 0)
    {σ₂ σ₃ : Type} (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂) (enc₃ : ExportEnc S I₃)
    (P₃ : Pkg S Imp₃ I₃) (N₂ : OProt σ₂ Imp.Q Imp.A (CvCall I₂) (CvOut I₂))
    (N₃ : OProt σ₃ Imp₂.Q Imp₂.A (CvCall I₃) (CvOut I₃)) (K : KeyedGame Imp₃.Q Imp₃.A) :
    Realizes (((Pkg.link ρ enc P enc₂ P₂ N₂).link (P₃.exportProt ρ enc₃ N₃)).sys K)
      (((Pkg.link ρ enc P' enc₂ P₂ N₂).link (P₃.exportProt ρ enc₃ N₃)).sys K) fun _ _ => 0 := by
  have h₁ := Sys.traceEq_iff_realizes_zero.1
    (Pkg.den_link_assoc ρ enc P enc₂ P₂ enc₃ P₃ N₂ N₃ K)
  have h₂ := Pkg.realizes_link_left_of_over ρ enc h (N₂.link (Pkg.link ρ enc₂ P₂ enc₃ P₃ N₃)) K
  have h₃ := Sys.traceEq_iff_realizes_zero.1
    (Pkg.den_link_assoc ρ enc P' enc₂ P₂ enc₃ P₃ N₂ N₃ K)
  intro ζ
  simpa using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ).symm

end Left

/-! ## Reductions through a link -/

/-- The reduction through a link is the reduction through its second protocol of the reduction
through its first. -/
theorem OProt.simRed_link {υ υ' Q A Q' A' Q'' A'' : Type} (R : OProt υ Q A Q' A')
    (R' : OProt υ' Q' A' Q'' A'') (B : OracleAdv Q A Bool) :
    (R.link R').simRed B = R'.simRed (R.simRed B) := by
  unfold OProt.simRed
  change (OracleAdv.simulate (R.link R').impl B (R.init, R'.init)).bind _ = _
  rw [OProt.simulate_link_impl, OracleAdv.simulate_bind]
  simp only [OracleAdv.bind_assoc]
  rfl

/-- The acceptance probability of `B` in a keyed game seen through a link is that of the
reduction of `B` through the first protocol in the keyed game seen through the second. -/
theorem KeyedGame.accept_over_link {υ υ' Q A Q' A' Q'' A'' : Type} (K : KeyedGame Q'' A'')
    (R : OProt υ Q A Q' A') (R' : OProt υ' Q' A' Q'' A'') (B : OracleAdv Q A Bool) :
    (K.over (R.link R')).accept B = (K.over R').accept (R.simRed B) := by
  rw [KeyedGame.accept_over, KeyedGame.accept_over, OProt.simRed_link]

/-! ## The package as the imported one -/

section Right

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) (P : Pkg S Imp I)

/-- **The activations of a package over a keyed game as an oracle** with the key `k`: a call at
a seed, a memory and a state of `K` answers the output of the activation and moves to its seed,
memory and state. -/
noncomputable def Pkg.actOracle (k : K.Key) (y : TreeSt I × Mem S × K.State) (a : CvCall I) :
    PMF (CvOut I × (TreeSt I × Mem S × K.State)) :=
  (P.actDistK ρ enc K k y.1 y.2.1 y.2.2 a).map fun z => (z.2, z.1)

/-- **The keyed game seen through the protocol of a package** is, at each key, the image of the
activation oracle under the map of configurations to their seeds and memories. -/
theorem Pkg.simOracle_impl_actOracle (k : K.Key) (c : CvConf (P.den ρ enc).skel) (σ : K.State)
    (a : CvCall I) :
    (OracleAdv.simOracle (P.den ρ enc).prot.impl (K.oracle k) (c, σ) a).map
        (Prod.map id fun x => (P.seedOver ρ enc x.1, x.1.st.mem, x.2)) =
      P.actOracle ρ enc K k (P.seedOver ρ enc c, c.st.mem, σ) a := by
  unfold OracleAdv.simOracle OProt.impl Pkg.actOracle
  rw [run_bind_ret, ← P.run_protStep ρ enc K k c σ a, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

/-- **Equal acceptance of the keyed games seen through a package and its bodies mapped.** Under
the hypotheses of `Pkg.realizes_sysOver_mapBody`, every adversary of the keyed game `K` seen
through the protocol of the package accepts with the same probability as through the protocol of
the package with its bodies mapped by `T`. -/
theorem Pkg.accept_over_mapBody (T : Body S Imp → Body S Imp) (F : Mem S → Mem S)
    (Inv : DenSt S → Prop) (h0 : Inv P.initSt) (hF0 : F P.initMem = P.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      P.guardOk ρ (F st.mem) st.avail o ĩ vs = P.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((P.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hstep : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) F id (P.callProg ρ st.started ι xs (enc.arg o a) b)
        (P.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, []))
    (B : OracleAdv (CvCall I) (CvOut I) Bool) :
    (K.over (P.den ρ enc).prot).accept B = (K.over ((P.mapBody T).den ρ enc).prot).accept B := by
  suffices key : ∀ k, (OracleAdv.run (OracleAdv.simOracle (P.den ρ enc).prot.impl (K.oracle k)) B
      ((P.den ρ enc).prot.init, K.init)).map Prod.fst =
      (OracleAdv.run (OracleAdv.simOracle ((P.mapBody T).den ρ enc).prot.impl (K.oracle k)) B
        (((P.mapBody T).den ρ enc).prot.init, K.init)).map Prod.fst by
    simp only [KeyedGame.accept, KeyedGame.over, key]
  intro k
  let g₁ : CvConf (P.den ρ enc).skel × K.State → TreeSt I × Mem S × K.State :=
    fun x => (P.seedOver ρ enc x.1, x.1.st.mem, x.2)
  let g₂ : CvConf ((P.mapBody T).den ρ enc).skel × K.State → TreeSt I × Mem S × K.State :=
    fun x => ((P.mapBody T).seedOver ρ enc x.1, x.1.st.mem, x.2)
  let f : TreeSt I × Mem S × K.State → TreeSt I × Mem S × K.State :=
    fun y => (y.1, F y.2.1, y.2.2)
  have e₁ := OracleAdv.run_map_state _ (P.actOracle ρ enc K k) g₁
    (fun s d => P.simOracle_impl_actOracle ρ enc K k s.1 s.2 d) B ((P.den ρ enc).prot.init, K.init)
  have e₂ := OracleAdv.run_map_state _ ((P.mapBody T).actOracle ρ enc K k) g₂
    (fun s d => (P.mapBody T).simOracle_impl_actOracle ρ enc K k s.1 s.2 d) B
    (((P.mapBody T).den ρ enc).prot.init, K.init)
  have e₃ := OracleAdv.run_map_state_of_inv (P.actOracle ρ enc K k)
    ((P.mapBody T).actOracle ρ enc K k) f (fun y => Inv (y.1.denSt y.2.1))
    (fun y a hy x hx => by
      unfold Pkg.actOracle at hx
      rw [PMF.support_map] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact P.inv_of_mem_actDistK ρ enc K Inv hkeep k _ _ _ a hy z hz)
    (fun y a hy => by
      unfold Pkg.actOracle
      rw [P.actDistK_mapBody ρ enc K T F k y.1 y.2.1 y.2.2 a (hguard _ hy)
        (fun ι xs b hi => hstep k _ a.1 a.2.1 a.2.2 ι xs b hy hi), PMF.map_comp, PMF.map_comp]
      rfl)
    B (g₁ ((P.den ρ enc).prot.init, K.init)) h0
  have hinit : f (g₁ ((P.den ρ enc).prot.init, K.init)) =
      g₂ (((P.mapBody T).den ρ enc).prot.init, K.init) := by
    change (_, F P.initMem, K.init) = (_, P.initMem, K.init)
    rw [hF0]
    rfl
  rw [hinit] at e₃
  have hfst : ∀ {X Y : Type} (h : X → Y) (p : PMF (Bool × X)),
      (p.map (Prod.map id h)).map Prod.fst = p.map Prod.fst := fun h p => by
    rw [PMF.map_comp]
    rfl
  rw [← hfst g₁, e₁, ← hfst f, e₃, ← e₂, hfst]

/-- **Soundness in the link of packages, the package imported.** Under the hypotheses of
`Pkg.realizes_sysOver_mapBody` at every keyed game of the imports of `P`, the link of a package
`P₁` with `P` through the import encoding `N` and its link with `P` with its bodies mapped by `T`
realize each other at distance `0` over every keyed game of the imports of `P`. -/
theorem Pkg.realizes_link_right_mapBody (T : Body S Imp → Body S Imp) (F : Mem S → Mem S)
    (Inv : DenSt S → Prop) (h0 : Inv P.initSt) (hF0 : F P.initMem = P.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      P.guardOk ρ (F st.mem) st.avail o ĩ vs = P.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((P.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hstep : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) F id (P.callProg ρ st.started ι xs (enc.arg o a) b)
        (P.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, []))
    {σ : Type} (enc₁ : ExportEnc S I₂) (P₁ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp₂.Q Imp₂.A (CvCall I) (CvOut I)) :
    Realizes ((Pkg.link ρ enc₁ P₁ enc P N).sys K) ((Pkg.link ρ enc₁ P₁ enc (P.mapBody T) N).sys K)
      fun _ _ => 0 := by
  have hK : (gameTheory Imp₂.Q Imp₂.A).Realizes (K.over (P.exportProt ρ enc N))
      (K.over ((P.mapBody T).exportProt ρ enc N)) fun _ => 0 := fun B => by
    change absDiff _ _ ≤ 0
    rw [Pkg.exportProt, Pkg.exportProt, KeyedGame.accept_over_link K N (P.den ρ enc).prot B,
      KeyedGame.accept_over_link K N ((P.mapBody T).den ρ enc).prot B, P.accept_over_mapBody ρ enc K T F Inv h0 hF0 hguard hkeep hstep, absDiff_self]
  have h₁ := Pkg.link_realizes ρ enc₁ P₁ enc P N K
  have h₂ := Pkg.realizes_sysOver ρ enc₁ P₁ hK
  have h₃ := Pkg.link_realizes ρ enc₁ P₁ enc (P.mapBody T) N K
  intro ζ
  simpa using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ).symm

/-- **Soundness in the link of packages of a map of bodies that keeps the runs**, the package
imported: the link of `P₁` with `P` and with `P` with its bodies mapped into bodies with equal
runs against every oracle realize each other at distance `0`. -/
theorem Pkg.realizes_link_right_of_leqOver (T : Body S Imp → Body S Imp)
    (hT : ∀ b, Body.LEqOver ρ b (T b)) {σ : Type} (enc₁ : ExportEnc S I₂) (P₁ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp₂.Q Imp₂.A (CvCall I) (CvOut I)) :
    Realizes ((Pkg.link ρ enc₁ P₁ enc P N).sys K) ((Pkg.link ρ enc₁ P₁ enc (P.mapBody T) N).sys K)
      fun _ _ => 0 :=
  P.realizes_link_right_mapBody ρ enc K T id (fun _ => True) trivial rfl (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => trivial) (fun k _ _ _ _ ι _ b _ _ =>
      (ProgEqOver.bind_right _ fun _ => ProgEqOver.liftBind _ fun _ =>
        hT b (K.oracle k) ι).simOver _) enc₁ P₁ N

/-- **`swap` on the imported package of a link.** The link of a package `P₁` with `P` through the
import encoding `N`, and its link with the package `swap p` returns, realize each other at
distance `0` over every keyed game of the imports of `P`. -/
theorem swap_sound_link_right {P' : Pkg S Imp I} (p : Path) (h : swap p P = some P') {σ : Type}
    (enc₁ : ExportEnc S I₂) (P₁ : Pkg S Imp₂ I₂) (N : OProt σ Imp₂.Q Imp₂.A (CvCall I) (CvOut I)) :
    Realizes ((Pkg.link ρ enc₁ P₁ enc P N).sys K) ((Pkg.link ρ enc₁ P₁ enc P' N).sys K)
      fun _ _ => 0 := by
  unfold swap at h
  split_ifs at h
  cases h
  exact P.realizes_link_right_of_leqOver ρ enc K _ (Body.leqOver_swapAt p) enc₁ P₁ N

end Right

end CatCrypt.GameLang

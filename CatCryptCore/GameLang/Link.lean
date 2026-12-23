/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation
public import CatCryptCore.Crypto.UCPullbackMetric
public import CatCryptCore.Crypto.OracleSubst

/-!
# Packages with imports: denotation against an imported game, and link

A package `P` of the game language with imports `Imp` denotes a context over its import oracle
(`Pkg.den`). Against an imported keyed game `K` with the queries and answers of `Imp`, it denotes
the system `P.sysOver ρ enc K` (`⟦P⟧[K]`): the protocol of the context over `K`, with the key of
`K` drawn at the first activation.

Link is semantic. A protocol `R` over the oracle `(Q', A')` whose events are queries `Q` and whose
outputs are answers `A` exports the oracle `(Q, A)`. The link `P.link R` of a protocol `P` over
`(Q, A)` with `R` runs each oracle program of `P` with every query answered by the program of `R`
(`OracleAdv.simulate`). A keyed game `K` over `(Q', A')` seen through `R` is the keyed game
`K.over R` over `(Q, A)`, whose oracle runs the program of `R` against the oracle of `K`
(`OracleAdv.simOracle`). The adversary `B` of `K.over R` is the adversary `R.simRed B` of `K`
(`KeyedGame.advantage_over`), which makes `R` a pullback of oracle-game theories
(`OProt.toGamePullback`).

A protocol without state (`OProt.ofImpl`) answers each query by a program over its oracle; its
link with `P` is the substitution of that program for the queries of `P`
(`OProt.link_ofImpl_indist`).

For packages, a package `P₂` exports the imports of `P₁` through an import encoding `N`, a
protocol whose events are the queries of `P₁` and whose oracle is the interface of `P₂`
(`Pkg.exportProt`); `Pkg.link` is the link of the protocol of `P₁` with it. The stateless
encoding of a query as one call and of an output as an answer is `ImpEnc.prot`; a stateful
encoding sends successive queries to different instances of `P₂`.

## Main results

* `OProt.impl`, `OProt.link`, `OProt.simRed`, `OProt.rename` — a protocol as a simulator of
  the oracle it exports, the link of two protocols, the reduction of an adversary through a
  protocol, and the renaming of events and outputs.
* `KeyedGame.over`, `KeyedGame.accept_over`, `KeyedGame.advantage_over` — a keyed game seen
  through a protocol, and its acceptance and advantage as those of the reduction.
* `OProt.toGamePullback` — a protocol as a pullback of oracle-game theories.
* `OProt.run_link`, `OProt.link_indist`, `OProt.indist_link` — the run of a linked program,
  the linked protocol over `K` and the protocol over `K.over R` at distance `0`, and the transfer
  of a realization of keyed games through a link.
* `OProt.ofImpl`, `OProt.link_ofImpl_indist` — a stateless protocol, and the link with it as a
  substitution of programs for queries.
* `ImpEnc`, `ImpEnc.prot`, `Pkg.sysOver`, `Pkg.exportProt`, `Pkg.link` — stateless encodings of
  imports as exported calls and their protocol, the denotation of a package against an imported
  keyed game, a package with an import encoding as a protocol exporting imports, and the link of
  two packages.
* `Pkg.indist_sysOver`, `Pkg.link_indist`, `Pkg.indist_link` — realization of the imports
  transfers through a package and through a link of packages, with the bound at the reduction.
* `Pkg.ucEmulatesCSim_link` — the UC reading of `Pkg.indist_link`.
* `Prog.run_freeBind` — the run of a bind of programs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

/-! ## Link of protocols over oracles -/

namespace OProt

variable {τ υ E O E' O' Q A Q' A' : Type}

/-- The protocol `R` as a simulator of the oracle it exports: the query `q` at the state `u` is
answered by the program of `R` on the event `q`. -/
def impl (R : OProt υ Q A Q' A') (u : υ) (q : Q) : OracleAdv Q' A' (A × υ) :=
  (R.step u q).bind fun p => .ret (p.2, p.1)

/-- **Link of protocols.** The protocol `P` over `(Q, A)` linked with the protocol `R` exporting
`(Q, A)` over `(Q', A')`: each program of `P` runs with every query answered by the program of
`R`. -/
def link (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') : OProt (τ × υ) E O Q' A' where
  init := (P.init, R.init)
  step t e := (OracleAdv.simulate R.impl (P.step t.1 e) t.2).bind fun x =>
    .ret ((x.1.1, x.2), x.1.2)

/-- **The reduction through a protocol.** The adversary `B` of the oracle `(Q, A)` with every
query answered by the program of `R` from its initial state. -/
def simRed (R : OProt υ Q A Q' A') (B : OracleAdv Q A Bool) : OracleAdv Q' A' Bool :=
  (OracleAdv.simulate R.impl B R.init).bind fun x => .ret x.1

/-- **The queries of the reduction through a protocol, charged by cost.** If `B` has cost at
most `n` under `c`, and each query `q` of `B` is answered by a program of `R` of cost at most
`k * c q` under `c'`, then `R.simRed B` has cost at most `k * n` under `c'`. -/
theorem simRed_isQueryBoundBy (R : OProt υ Q A Q' A') {c : Q → ℕ} {c' : Q' → ℕ} {k : ℕ}
    (hR : ∀ u q, (R.step u q).IsQueryBoundBy c' (k * c q)) {B : OracleAdv Q A Bool} {n : ℕ}
    (hB : B.IsQueryBoundBy c n) : (R.simRed B).IsQueryBoundBy c' (k * n) := by
  have h := OracleAdv.isQueryBoundBy_simulate R.impl (fun q => k * c q) c'
    (fun u q => by
      simpa [impl] using OracleAdv.isQueryBoundBy_bind (hR u q) (b := 0)
        (f := fun p : υ × A => (OracleAdv.ret (p.2, p.1) : OracleAdv Q' A' (A × υ)))
        fun _ => trivial)
    (hB.mul_left k) R.init
  simpa [simRed] using OracleAdv.isQueryBoundBy_bind h (b := 0)
    (f := fun x => (OracleAdv.ret x.1 : OracleAdv Q' A' Bool)) fun _ => trivial

/-- The protocol `P` with events renamed by `f` and outputs by `g`. -/
def rename (P : OProt τ E O Q A) (f : E' → E) (g : O → O') : OProt τ E' O' Q A where
  init := P.init
  step t e := (P.step t (f e)).bind fun p => .ret (p.1, g p.2)

end OProt

namespace KeyedGame

variable {υ Q A Q' A' : Type}

/-- **A keyed game seen through a protocol.** The keyed game `K` over `(Q', A')` with the
protocol `R` exporting `(Q, A)`: the key of `K`, and the oracle that runs the program of `R`
against the oracle of `K`. -/
noncomputable def over (K : KeyedGame Q' A') (R : OProt υ Q A Q' A') : KeyedGame Q A where
  Key := K.Key
  State := υ × K.State
  keyDist := K.keyDist
  oracle k := OracleAdv.simOracle R.impl (K.oracle k)
  init := (R.init, K.init)

/-- The acceptance probability of `B` in `K.over R` is that of the reduction `R.simRed B` in
`K`. -/
theorem accept_over (K : KeyedGame Q' A') (R : OProt υ Q A Q' A') (B : OracleAdv Q A Bool) :
    (K.over R).accept B = K.accept (R.simRed B) := by
  unfold accept over OProt.simRed
  simp only [OracleAdv.run_simulate_fst]

/-- The advantage of `B` between `K₀.over R` and `K₁.over R` is the advantage of the reduction
`R.simRed B` between `K₀` and `K₁`. -/
theorem advantage_over (K₀ K₁ : KeyedGame Q' A') (R : OProt υ Q A Q' A')
    (B : OracleAdv Q A Bool) :
    advantage (K₀.over R) (K₁.over R) B = advantage K₀ K₁ (R.simRed B) := by
  grind [advantage, accept_over]

end KeyedGame

/-- **A protocol as a pullback of oracle-game theories.** A keyed game `K` over `(Q', A')` is
related to `K.over R`, and an adversary `B` over `(Q, A)` is pulled back to `R.simRed B`. -/
noncomputable def OProt.toGamePullback {υ Q A Q' A' : Type} (R : OProt υ Q A Q' A') :
    AdvPullback (gameTheory Q' A') (gameTheory Q A) where
  Rel K X := X = K.over R
  pull := R.simRed
  adv_rel := by
    rintro K _ K' _ rfl rfl B
    exact KeyedGame.advantage_over K K' R B

namespace OProt

variable {τ υ E O Q A Q' A' S : Type}

/-- The run of a program of the linked protocol is the run of the program of `P` against the
composite oracle that runs the programs of `R`. -/
theorem run_link (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') (orc : S → Q' → PMF (A' × S))
    (t : τ) (u : υ) (e : E) (s : S) :
    OracleAdv.run orc ((P.link R).step (t, u) e) s =
      (OracleAdv.run (OracleAdv.simOracle R.impl orc) (P.step t e) (u, s)).map
        fun x => (((x.1.1, x.2.1), x.1.2), x.2.2) := by
  simp only [link, OracleAdv.run_bind, OracleAdv.run_simulate, OracleAdv.run_ret, PMF.bind_map]
  rfl

/-- A step of the linked protocol against `orc` is a step of `P` against the composite oracle,
up to the regrouping of the states. -/
theorem plugStep_link (P : OProt τ E O Q A) (R : OProt υ Q A Q' A')
    (orc : S → Q' → PMF (A' × S)) (t : τ) (u : υ) (s : S) (e : E) :
    SPComp.map (fun p => ((p.1.1.1, (p.1.1.2, p.1.2)), p.2))
        ((P.link R).plugStep orc ((t, u), s) e) =
      P.plugStep (OracleAdv.simOracle R.impl orc) (t, (u, s)) e := by
  simp only [plugStep, run_link, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  simp only [CryptoVerifLogic.sampleFrom_ofPMF_eq_liftPMF, liftPMF_bind_pure, PMF.map_comp]
  rfl

/-- **Link and seeing through.** The linked protocol over `K` realizes the protocol `P` over
`K.over R` at distance `0`. -/
theorem link_indist (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') (K : KeyedGame Q' A') :
    Indist ((P.link R).sys K) (P.sys (K.over R)) fun _ _ => 0 := by
  refine realizes_zero_of_stepMap _ _
    (fun x => (x.1, (x.2.1.1, (x.2.1.2, x.2.2)))) rfl ?_
  rintro ⟨_ | k, ⟨t, u⟩, s⟩ e
  · have h := fun k => plugStep_link P R (K.oracle k) t u s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, KeyedGame.over,
      ↓reduceIte, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]
  · have h := plugStep_link P R (K.oracle k) t u s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, KeyedGame.over,
      SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]

/-- **Transfer of a realization through a link.** If the keyed game `K` realizes `K'` with bound
`ε`, then the linked protocol over `K` realizes it over `K'` with bound, at the environment `Z`,
`ε` at the reduction through `R` of the reduction of `Z` against `P`. -/
theorem indist_link (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') {K K' : KeyedGame Q' A'}
    {ε : OracleAdv Q' A' Bool → ℝ≥0∞} (hK : (gameTheory Q' A').Realizes K K' ε) :
    Indist ((P.link R).sys K) ((P.link R).sys K') fun _ Z => ε (R.simRed (P.reduction Z)) := by
  have h₁ := link_indist P R K
  have h₂ := link_indist P R K'
  have h := Realizes.ofOracleGame P (K.over R) (K'.over R)
  refine Realizes.mono ((h₁.trans h).trans fun ζ => (h₂ ζ).symm) fun ζ Z => ?_
  simp only [zero_add, add_zero, KeyedGame.advantage_over]
  exact hK _

/-! ## Stateless protocols -/

section OfImpl

open CatCrypt.Crypto.CryptoVerifLogic

variable {τ₂ : Type}

/-- **A stateless import as a protocol.** The query `d` is answered by the program `impl d`
over the oracle `(Q', A')`; the state is trivial. -/
def ofImpl (impl : Q → OracleAdv Q' A' A) : OProt Unit Q A Q' A' where
  init := ()
  step _ d := (impl d).bind fun a => .ret ((), a)

/-- The simulator of a stateless import answers by its program, with the trivial state. -/
theorem impl_ofImpl (impl : Q → OracleAdv Q' A' A) :
    (ofImpl impl).impl = fun _ d => (impl d).bind fun a => .ret (a, ()) := by
  funext u d
  simp only [OProt.impl, ofImpl, OracleAdv.bind_assoc, OracleAdv.bind_ret]

/-- A step of the link with a stateless import, with the trivial state dropped, is the step of
`P` with the program of the import substituted for each query. -/
theorem link_ofImpl_step (P : OProt τ E O Q A) (impl : Q → OracleAdv Q' A' A) (t : τ)
    (u : Unit) (e : E) {β : Type} (g : τ × O → β) :
    ((P.link (ofImpl impl)).step (t, u) e).bind (fun x => .ret (g (x.1.1, x.2))) =
      OracleAdv.subst impl ((P.step t e).bind fun p => .ret (g p)) := by
  simp only [link, impl_ofImpl, OracleAdv.subst, OracleAdv.simulate_bind, OracleAdv.bind_assoc,
    OracleAdv.bind_ret, OracleAdv.simulate]

/-- **Link with a stateless import.** If the steps of `P₂` are the steps of `P`, with states
mapped by `φ`, and the program `impl` substituted for each query, then the link of `P` with the
import over `K` realizes `P₂` over `K` at distance `0`. -/
theorem link_ofImpl_indist (P : OProt τ E O Q A) (impl : Q → OracleAdv Q' A' A)
    (P₂ : OProt τ₂ E O Q' A') (φ : τ → τ₂) (hinit : φ P.init = P₂.init)
    (hstep : ∀ t e, P₂.step (φ t) e =
      OracleAdv.subst impl ((P.step t e).bind fun p => .ret (φ p.1, p.2)))
    (K : KeyedGame Q' A') :
    Indist ((P.link (ofImpl impl)).sys K) (P₂.sys K) fun _ _ => 0 := by
  have hplug : ∀ {S : Type} (orc : S → Q' → PMF (A' × S)) (t : τ) (u : Unit) (s : S) (e : E),
      SPComp.map (fun p => ((φ p.1.1.1, p.1.2), p.2))
          ((P.link (ofImpl impl)).plugStep orc ((t, u), s) e) =
        P₂.plugStep orc (φ t, s) e := by
    intro S orc t u s e
    have h := (hstep t e).trans (link_ofImpl_step P impl t u e fun p => (φ p.1, p.2)).symm
    simp only [plugStep, h, GameLang.run_bind_ret, SPComp.map, sampleFrom_ofPMF_eq_liftPMF,
      liftPMF_bind_pure, PMF.map_comp]
    rfl
  refine realizes_zero_of_stepMap _ _ (fun x => (x.1, (φ x.2.1.1, x.2.2))) ?_ ?_
  · simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, link, ofImpl, hinit]
  rintro ⟨_ | k, ⟨t, u⟩, s⟩ e
  · have h := fun k => hplug (K.oracle k) t u s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, ↓reduceIte, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]
  · have h := hplug (K.oracle k) t u s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]

end OfImpl

end OProt

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp Imp₂ : ImpSig S} {I I₂ : CvIface}

/-- The run of a bind of programs is the bind of the runs. -/
theorem Prog.run_freeBind {σ Q A α β : Type}
    (h : (op : CvOp S Imp) → σ → OracleAdv Q A (op.Res × σ)) (p : Prog S Imp α)
    (f : α → Prog S Imp β) (s : σ) :
    Prog.run h (PFunctor.FreeM.bind p f) s =
      (Prog.run h p s).bind fun r => Prog.run h (f r.1) r.2 := by
  induction p generalizing s with
  | pure a => rfl
  | liftBind op k ih =>
    simp only [PFunctor.FreeM.bind, Prog.run, OracleAdv.bind_assoc]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- An encoding of the imports `Imp` of a package as calls of the interface `I₂` exported by
another package: the call of a query, and the answer of an output. -/
structure ImpEnc (Imp : ImpSig S) (I₂ : CvIface) where
  /-- The call of the exported interface that answers a query. -/
  call : Imp.Q → CvCall I₂
  /-- The answer of an output of the exported interface. -/
  ans : CvOut I₂ → Imp.A

/-- **The stateless import encoding as a protocol.** A query `q` is the call `L.call q` of the
exported interface, and its output is decoded by `L.ans`; the state is trivial. -/
def ImpEnc.prot (L : ImpEnc Imp I₂) : OProt Unit Imp.Q Imp.A (CvCall I₂) (CvOut I₂) :=
  OProt.ofImpl fun q => .query (L.call q) fun o => .ret (L.ans o)

/-- **Denotation against an imported game** (`⟦P⟧[K]`). The protocol of the context of `P` over
the keyed game `K` of its imports, with the key of `K` drawn at the first activation. -/
noncomputable abbrev Pkg.sysOver (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (K : KeyedGame Imp.Q Imp.A) :
    Sys (Option K.Key × (CvConf (P.den ρ enc).skel × K.State)) (CvCall I) (CvOut I) :=
  (P.den ρ enc).prot.sys K

/-- **A package as a protocol exporting imports.** The package `P` with the import encoding `N`,
a protocol whose events are the queries of the imports `Imp` of another package and whose
oracle is the interface `I₂` exported by `P`: the link of `N` with the protocol of the context
of `P`. A stateful `N` sends successive queries to different instances of `P`; the stateless
encoding is `ImpEnc.prot`. -/
noncomputable def Pkg.exportProt {σ : Type} (ρ : ParamVal) (enc : ExportEnc S I₂)
    (P : Pkg S Imp₂ I₂) (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂)) :
    OProt (σ × CvConf (P.den ρ enc).skel) Imp.Q Imp.A Imp₂.Q Imp₂.A :=
  N.link (P.den ρ enc).prot

/-- **Link of packages.** The package `P₁` importing `Imp` linked with the package `P₂` that
exports `Imp` through the import encoding `N`: the link of the protocol of the context of `P₁`
with `P₂` as a protocol over the imports of `P₂`. -/
noncomputable def Pkg.link {σ : Type} (ρ : ParamVal) (enc₁ : ExportEnc S I) (P₁ : Pkg S Imp I)
    (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂)) :
    OProt (CvConf (P₁.den ρ enc₁).skel × (σ × CvConf (P₂.den ρ enc₂).skel)) (CvCall I)
      (CvOut I) Imp₂.Q Imp₂.A :=
  (P₁.den ρ enc₁).prot.link (P₂.exportProt ρ enc₂ N)

/-- **Realization of the imports transfers through a package.** If the keyed game `K` realizes
`K'` with bound `ε`, then `⟦P⟧[K]` realizes `⟦P⟧[K']` with bound, at the environment `Z`, `ε` at
the reduction of `Z` against the protocol of the context of `P`. -/
theorem Pkg.indist_sysOver (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    {K K' : KeyedGame Imp.Q Imp.A} {ε : OracleAdv Imp.Q Imp.A Bool → ℝ≥0∞}
    (hK : (gameTheory Imp.Q Imp.A).Realizes K K' ε) :
    Indist (P.sysOver ρ enc K) (P.sysOver ρ enc K')
      fun _ Z => ε ((P.den ρ enc).prot.reduction Z) :=
  Realizes.mono (Realizes.ofOracleGame (P.den ρ enc).prot K K') fun _ _ => hK _

/-- The link of two packages over `K` realizes `⟦P₁⟧[K.over (P₂.exportProt ρ enc₂ N)]` at
distance `0`. -/
theorem Pkg.link_indist {σ : Type} (ρ : ParamVal) (enc₁ : ExportEnc S I) (P₁ : Pkg S Imp I)
    (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂)) (K : KeyedGame Imp₂.Q Imp₂.A) :
    Indist ((Pkg.link ρ enc₁ P₁ enc₂ P₂ N).sys K)
      (P₁.sysOver ρ enc₁ (K.over (P₂.exportProt ρ enc₂ N))) fun _ _ => 0 :=
  OProt.link_indist _ _ K

/-- **Realization transfers through a link of packages.** If the keyed game `K` of the imports of
`P₂` realizes `K'` with bound `ε`, then the link of `P₁` with `P₂` over `K` realizes it over `K'`
with bound, at the environment `Z`, `ε` at the reduction through `P₂` of the reduction of `Z`
against `P₁`. -/
theorem Pkg.indist_link {σ : Type} (ρ : ParamVal) (enc₁ : ExportEnc S I) (P₁ : Pkg S Imp I)
    (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂))
    {K K' : KeyedGame Imp₂.Q Imp₂.A} {ε : OracleAdv Imp₂.Q Imp₂.A Bool → ℝ≥0∞}
    (hK : (gameTheory Imp₂.Q Imp₂.A).Realizes K K' ε) :
    Indist ((Pkg.link ρ enc₁ P₁ enc₂ P₂ N).sys K) ((Pkg.link ρ enc₁ P₁ enc₂ P₂ N).sys K')
      fun _ Z => ε ((P₂.exportProt ρ enc₂ N).simRed ((P₁.den ρ enc₁).prot.reduction Z)) :=
  OProt.indist_link _ _ hK

/-- **UC reading of the link.** Under the hypothesis of `Pkg.indist_link`, the link of `P₁`
with `P₂` over `K` UC-emulates it over `K'` in the sense of `UCEmulatesCSim`, with the adversary
part of the environment and the identity simulator map (`Realizes.toUCEmulatesCSim`). -/
theorem Pkg.ucEmulatesCSim_link {σ : Type} (ρ : ParamVal) (enc₁ : ExportEnc S I)
    (P₁ : Pkg S Imp I) (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂))
    {K K' : KeyedGame Imp₂.Q Imp₂.A} {ε : OracleAdv Imp₂.Q Imp₂.A Bool → ℝ≥0∞}
    (hK : (gameTheory Imp₂.Q Imp₂.A).Realizes K K' ε) (ζ V : Type) :
    UCEmulatesCSim ⟨Strat ζ (CvCall I) (CvOut I), ζ, Empty, Empty, V⟩
      (fun s => SPComp.bind (view ((Pkg.link ρ enc₁ P₁ enc₂ P₂ N).sys K) s)
        fun z => SPComp.pure (Sum.inl z))
      (fun s => SPComp.bind (view ((Pkg.link ρ enc₁ P₁ enc₂ P₂ N).sys K') s)
        fun z => SPComp.pure (Sum.inl z)) id
      (fun A Z => ε ((P₂.exportProt ρ enc₂ N).simRed ((P₁.den ρ enc₁).prot.reduction
        (Env.postcomp (fun z => SPComp.pure (Sum.inl z))
          (Env.postcomp (mapSum SPComp.pure A) Z))))) :=
  (Pkg.indist_link ρ enc₁ P₁ enc₂ P₂ N hK).toUCEmulatesCSim ζ V

end CatCrypt.GameLang

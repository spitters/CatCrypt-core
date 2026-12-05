/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link
public import CatCryptCore.Crypto.TraceEquiv

/-!
# Laws of the link of packages

The link of protocols over oracles (`OProt.link`, `GameLang/Link.lean`) is associative, and the
protocol `OProt.oracle`, which forwards each event to the oracle as a query, is its unit, up to
trace equivalence of the systems over every keyed game. Each law is a map of protocol states that
commutes with every step (`OProt.sys_traceEq_of_stepMap`): the states of the two bracketings are
reassociated, and the trivial state of the forwarding protocol is dropped. The maps are written
on the programs of the steps (`OracleAdv.simulate` composed with itself), so the laws hold
against every oracle, not only after a run.

For packages, the link `Pkg.link` of `P₁` with `P₂` through an import encoding is the link of the
protocol of the context of `P₁` with the protocol `P₂.exportProt`; the package laws are the
protocol laws at these protocols. A CryptoVerif instance answers once, so the unit of the link of
packages is the forwarding protocol of the exported calls, `OProt.oracle` at `CvCall I`, not a
package: a package that forwards a call to its import marks its own instance used even when the
imported instance refuses the call.

## Main results

* `OracleAdv.bind_ret_right` — binding the return is the identity.
* `OProt.sys_traceEq_of_stepMap` — protocols related by a map of states that commutes with every
  step have trace-equivalent systems over every keyed game.
* `OProt.link_step`, `OProt.impl_link`, `OProt.impl_oracle` — unfolding lemmas of the link and of
  the simulators of a link and of the forwarding protocol.
* `OProt.simulate_impl_map`, `OProt.simulate_link_impl`, `OProt.simulate_oracle_impl` — the
  simulation of an adversary through a protocol with mapped states, through a link, and through
  the forwarding protocol.
* `OProt.link_step_map_left`, `OProt.link_step_map_right`, `OProt.link_assoc_step` — step maps of
  links.
* `OProt.link_assoc`, `OProt.link_oracle_left`, `OProt.link_oracle_right` — associativity and the
  unit laws of the link of protocols.
* `Pkg.den_link_assoc`, `Pkg.den_link_id_left`, `Pkg.den_link_id_right` — the laws at the
  denotations of packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

variable {D R α : Type}

/-- Binding the return is the identity. -/
theorem bind_ret_right (A : OracleAdv D R α) : A.bind (fun a => ret a) = A := by
  induction A with
  | ret a => rfl
  | rand p k ih => simp only [bind, ih]
  | query d k ih => simp only [bind, ih]

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

namespace OProt

variable {τ τ' υ υ' E O Q A Q' A' Q'' A'' : Type}

/-- **Trace equivalence from a map of protocol states.** If the map `f` sends the initial state of
`P` to that of `P'` and every step of `P'` at `f t` is the step of `P` at `t` with its state mapped
by `f`, the systems of `P` and `P'` over every keyed game are trace equivalent. -/
theorem sys_traceEq_of_stepMap (P : OProt τ E O Q A) (P' : OProt τ' E O Q A) (f : τ → τ')
    (hinit : f P.init = P'.init)
    (hstep : ∀ t e, P'.step (f t) e = (P.step t e).bind fun x => .ret (f x.1, x.2))
    (K : KeyedGame Q A) : Sys.TraceEq (P.sys K) (P'.sys K) := by
  have hplug : ∀ {S : Type} (orc : S → Q → PMF (A × S)) (t : τ) (s : S) (e : E),
      SPComp.map (fun p => ((f p.1.1, p.1.2), p.2)) (P.plugStep orc (t, s) e) =
        P'.plugStep orc (f t, s) e := by
    intro S orc t s e
    simp only [plugStep, hstep, GameLang.run_bind_ret, SPComp.map, sampleFrom_ofPMF_eq_liftPMF,
      liftPMF_bind_pure, PMF.map_comp]
    rfl
  refine Sys.traceEq_iff_realizes_zero.mpr
    (realizes_zero_of_stepMap _ _ (fun x => (x.1, (f x.2.1, x.2.2))) ?_ ?_)
  · simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, hinit]
  rintro ⟨_ | k, t, s⟩ e
  · have h := fun k => hplug (K.oracle k) t s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, ↓reduceIte, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]
  · have h := hplug (K.oracle k) t s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]

/-- Simulating through a protocol whose steps are those of `R` with states mapped by `g` is
simulating through `R`, with the final state mapped. -/
theorem simulate_impl_map (R : OProt υ Q A Q' A') (R' : OProt υ' Q A Q' A') (g : υ → υ')
    (hstep : ∀ u q, R'.step (g u) q = (R.step u q).bind fun x => .ret (g x.1, x.2))
    {α : Type} (B : OracleAdv Q A α) (u : υ) :
    OracleAdv.simulate R'.impl B (g u) =
      (OracleAdv.simulate R.impl B u).bind fun x => .ret (x.1, g x.2) := by
  induction B generalizing u with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.bind, ih]
  | query d k ih =>
    simp only [OracleAdv.simulate, impl, hstep, OracleAdv.bind_assoc, OracleAdv.bind_ret, ih]

/-- The step of a link (unfolding lemma of `OProt.link`). -/
theorem link_step (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') (t : τ) (u : υ) (e : E) :
    (P.link R).step (t, u) e =
      (OracleAdv.simulate R.impl (P.step t e) u).bind fun x => .ret ((x.1.1, x.2), x.1.2) :=
  rfl

/-- The simulator of a link answers a query by the program of the left protocol, simulated
through the right one. -/
theorem impl_link (R : OProt υ Q A Q' A') (R' : OProt υ' Q' A' Q'' A'') (u : υ) (u' : υ')
    (q : Q) :
    (R.link R').impl (u, u') q =
      (OracleAdv.simulate R'.impl (R.step u q) u').bind fun x => .ret (x.1.2, (x.1.1, x.2)) := by
  simp only [impl, link, OracleAdv.bind_assoc, OracleAdv.bind_ret]

/-- The simulator of the forwarding protocol answers a query by the query. -/
theorem impl_oracle (q : Q) :
    (OProt.oracle (Q := Q) (A := A)).impl () q = .query q fun a => .ret (a, ()) :=
  rfl

/-- Simulating through a link is simulating through its two protocols in turn. -/
theorem simulate_link_impl (R : OProt υ Q A Q' A') (R' : OProt υ' Q' A' Q'' A'') {α : Type}
    (B : OracleAdv Q A α) (u : υ) (u' : υ') :
    OracleAdv.simulate (R.link R').impl B (u, u') =
      (OracleAdv.simulate R'.impl (OracleAdv.simulate R.impl B u) u').bind
        fun x => .ret (x.1.1, (x.1.2, x.2)) := by
  induction B generalizing u u' with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.bind, ih]
  | query d k ih =>
    simp only [OracleAdv.simulate, impl_link, OracleAdv.bind_assoc, OracleAdv.bind_ret, ih]
    simp only [impl, OracleAdv.bind_assoc, OracleAdv.bind_ret, OracleAdv.simulate_bind]

/-- Simulating through the forwarding protocol is the adversary itself. -/
theorem simulate_oracle_impl {α : Type} (B : OracleAdv Q A α) :
    OracleAdv.simulate (OProt.oracle (Q := Q) (A := A)).impl B () =
      B.bind fun a => .ret (a, ()) := by
  induction B with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.bind, ih]
  | query d k ih =>
    simp only [OracleAdv.simulate, impl_oracle, OracleAdv.bind, ih]

/-- A map of the states of the left protocol of a link that commutes with its steps commutes with
the steps of the link. -/
theorem link_step_map_left (P : OProt τ E O Q A) (P' : OProt τ' E O Q A) (f : τ → τ')
    (hstep : ∀ t e, P'.step (f t) e = (P.step t e).bind fun x => .ret (f x.1, x.2))
    (R : OProt υ Q A Q' A') (t : τ) (u : υ) (e : E) :
    (P'.link R).step (f t, u) e =
      ((P.link R).step (t, u) e).bind fun x => .ret ((f x.1.1, x.1.2), x.2) := by
  simp only [link, hstep, OracleAdv.simulate_bind, OracleAdv.simulate, OracleAdv.bind_assoc,
    OracleAdv.bind_ret]

/-- A map of the states of the right protocol of a link that commutes with its steps commutes
with the steps of the link. -/
theorem link_step_map_right (P : OProt τ E O Q A) (R : OProt υ Q A Q' A')
    (R' : OProt υ' Q A Q' A') (g : υ → υ')
    (hstep : ∀ u q, R'.step (g u) q = (R.step u q).bind fun x => .ret (g x.1, x.2))
    (t : τ) (u : υ) (e : E) :
    (P.link R').step (t, g u) e =
      ((P.link R).step (t, u) e).bind fun x => .ret ((x.1.1, g x.1.2), x.2) := by
  simp only [link, simulate_impl_map R R' g hstep, OracleAdv.bind_assoc, OracleAdv.bind_ret]

/-- The steps of the two bracketings of a link of three protocols, up to the reassociation of
their states. -/
theorem link_assoc_step (P : OProt τ E O Q A) (R : OProt υ Q A Q' A')
    (R' : OProt υ' Q' A' Q'' A'') (t : τ) (u : υ) (u' : υ') (e : E) :
    (P.link (R.link R')).step (t, (u, u')) e =
      (((P.link R).link R').step ((t, u), u') e).bind
        fun x => .ret ((x.1.1.1, (x.1.1.2, x.1.2)), x.2) := by
  simp only [link_step, simulate_link_impl, OracleAdv.simulate_bind, OracleAdv.simulate,
    OracleAdv.bind_assoc, OracleAdv.bind_ret]

/-- **Associativity of the link.** The two bracketings of a link of three protocols are trace
equivalent over every keyed game. -/
theorem link_assoc (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') (R' : OProt υ' Q' A' Q'' A'')
    (K : KeyedGame Q'' A'') :
    Sys.TraceEq (((P.link R).link R').sys K) ((P.link (R.link R')).sys K) :=
  sys_traceEq_of_stepMap _ _ (fun x => (x.1.1, (x.1.2, x.2))) rfl
    (fun x e => link_assoc_step P R R' x.1.1 x.1.2 x.2 e) K

/-- **The forwarding protocol is a right unit of the link.** -/
theorem link_oracle_right (P : OProt τ E O Q A) (K : KeyedGame Q A) :
    Sys.TraceEq ((P.link OProt.oracle).sys K) (P.sys K) :=
  sys_traceEq_of_stepMap _ _ Prod.fst rfl (fun ⟨t, ⟨⟩⟩ e => by
    simp only [link_step, simulate_oracle_impl, OracleAdv.bind_assoc, OracleAdv.bind_ret]
    exact (OracleAdv.bind_ret_right _).symm) K

/-- **The forwarding protocol is a left unit of the link.** -/
theorem link_oracle_left (R : OProt υ Q A Q' A') (K : KeyedGame Q' A') :
    Sys.TraceEq ((OProt.oracle.link R).sys K) (R.sys K) :=
  sys_traceEq_of_stepMap _ _ Prod.snd rfl (fun ⟨_, u⟩ e => by
    simp only [link_step, oracle, impl, OracleAdv.simulate, OracleAdv.bind_assoc,
      OracleAdv.bind_ret]
    exact (OracleAdv.bind_ret_right _).symm) K

end OProt

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp₁ Imp₂ Imp₃ : ImpSig S} {I₁ I₂ I₃ : CvIface}

/-- **Associativity of the link of packages.** The link of `P₁` with `P₂`, linked with `P₃`, and
the link of `P₁` with the link of `P₂` with `P₃`, through the import encodings `N₂` and `N₃`, are
trace equivalent over every keyed game of the imports of `P₃`. -/
theorem Pkg.den_link_assoc {σ₂ σ₃ : Type} (ρ : ParamVal) (enc₁ : ExportEnc S I₁)
    (P₁ : Pkg S Imp₁ I₁) (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂) (enc₃ : ExportEnc S I₃)
    (P₃ : Pkg S Imp₃ I₃) (N₂ : OProt σ₂ Imp₁.Q Imp₁.A (CvCall I₂) (CvOut I₂))
    (N₃ : OProt σ₃ Imp₂.Q Imp₂.A (CvCall I₃) (CvOut I₃)) (K : KeyedGame Imp₃.Q Imp₃.A) :
    Sys.TraceEq (((Pkg.link ρ enc₁ P₁ enc₂ P₂ N₂).link (P₃.exportProt ρ enc₃ N₃)).sys K)
      (((P₁.den ρ enc₁).prot.link (N₂.link (Pkg.link ρ enc₂ P₂ enc₃ P₃ N₃))).sys K) := by
  have h₁ := OProt.link_assoc (P₁.den ρ enc₁).prot (P₂.exportProt ρ enc₂ N₂)
    (P₃.exportProt ρ enc₃ N₃) K
  have h₂ := OProt.sys_traceEq_of_stepMap
    ((P₁.den ρ enc₁).prot.link ((P₂.exportProt ρ enc₂ N₂).link (P₃.exportProt ρ enc₃ N₃)))
    ((P₁.den ρ enc₁).prot.link (N₂.link (Pkg.link ρ enc₂ P₂ enc₃ P₃ N₃)))
    (fun x => (x.1, (x.2.1.1, (x.2.1.2, x.2.2)))) rfl
    (fun x e => OProt.link_step_map_right _ _ _ _
      (fun u q => OProt.link_assoc_step N₂ (P₂.den ρ enc₂).prot (P₃.exportProt ρ enc₃ N₃)
        u.1.1 u.1.2 u.2 q) x.1 x.2 e) K
  exact fun hs => (h₁ hs).trans (h₂ hs)

/-- **The forwarding protocol is a right unit of the link of a package.** -/
theorem Pkg.den_link_id_right (ρ : ParamVal) (enc : ExportEnc S I₁) (P : Pkg S Imp₁ I₁)
    (K : KeyedGame Imp₁.Q Imp₁.A) :
    Sys.TraceEq (((P.den ρ enc).prot.link OProt.oracle).sys K) (P.sysOver ρ enc K) :=
  OProt.link_oracle_right _ K

/-- **The forwarding protocol of the exported calls is a left unit of the link of a package.** -/
theorem Pkg.den_link_id_left (ρ : ParamVal) (enc : ExportEnc S I₁) (P : Pkg S Imp₁ I₁)
    (K : KeyedGame Imp₁.Q Imp₁.A) :
    Sys.TraceEq ((OProt.oracle.link (P.den ρ enc).prot).sys K) (P.sysOver ρ enc K) :=
  OProt.link_oracle_left _ K

end CatCrypt.GameLang

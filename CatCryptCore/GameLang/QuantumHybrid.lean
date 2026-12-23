/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.QuantumEmbed
public import CatCryptCore.GameLang.Pass.Hybrid
public import CatCryptCore.GameLang.WF

/-!
# The hybrid pass against quantum adversaries

A protocol over an oracle with an invariant `Inv` on its states, kept by its activations, has a
restriction `protRestrict` to the states satisfying `Inv`. For a protocol whose programs make
no query, the embedded restriction is simulated by the embedded protocol along the inclusion of
the subtype (`protQPkg_restrict_simulates`), and by the embedded protocol `P₂` along a state map
`φ` that commutes with the probability mass functions of the activations at the states of `Inv`
(`protQPkg_restrict_simulates_of_run`). Both simulations start from the initial state, so every
quantum adversary package has the same game against the embedded `P` and the embedded `P₂`
(`protQPkg_play_eq_of_run_on`).

For GameLang games this is the quantum form of `Pkg.indist_mapBody_lower`: a body map whose
images lower to the lowerings of the bodies of the available instances, on the states of an
invariant kept by the calls, gives equal games against every quantum adversary package
(`Pkg.toQGame_play_mapBody_lower`, `Pkg.toQGame_qGameAdvBound_mapBody_lower`). Its instances at
the hypotheses of `Pkg.indist_resolve_false` and `Pkg.indist_resolve_true` resolve the
hybrids over a parameter (`Pkg.toQGame_play_resolve_false`, `Pkg.toQGame_play_resolve_true`),
which give the two ends of the hybrid pass `hybridIntro` (`hybrid_ends_quantum`). The bounds of
the steps of a hybrid sum to the bound between its ends (`hybrid_sound_quantum`).

## Main definitions

* `clampInv` — a state sent to the subtype of an invariant, a fixed state outside it.
* `protRestrict` — a protocol restricted to the states of an invariant.

## Main results

* `protRestrict_run` — the probability mass functions of the restriction are those of the
  protocol.
* `protQPkg_restrict_simulates`, `protQPkg_restrict_simulates_of_run`,
  `protQPkg_play_eq_of_run_on` — transfer at distance `0` from a state map commuting with the
  activations on an invariant.
* `prot_step_run_mapBody_at`, `Pkg.toQGame_play_mapBody_lower`,
  `Pkg.toQGame_qGameAdvBound_mapBody_lower` — the quantum form of `Pkg.indist_mapBody_lower`.
* `Pkg.toQGame_play_resolve_false`, `Pkg.toQGame_play_resolve_true`, `hybrid_ends_quantum`,
  `hybrid_sound_quantum` — the hybrid pass against quantum adversaries.

## References

* [Song, A Note on Quantum Security for Post-Quantum Cryptography, PQCrypto 2014]
* [Blanchet, A Computationally Sound Mechanized Prover for Security Protocols, IEEE TDSC 2008]

Search words: GameLang, hybrid argument, quantum adversary, invariant, restriction, subtype,
quantum package, embedding, CryptoVerif, quantum SSP.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang

open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Quantum.QuantumPackage CatCrypt.Quantum.QuantumPackage.QProg
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open scoped ENNReal ComplexOrder

variable {D : ℕ}

/-! ## Protocols restricted to an invariant -/

section Restrict

variable {τ τ₂ E O Q A : Type}

open Classical in
/-- The state `t` in the subtype of `Inv` when it satisfies `Inv`, and `t₀` otherwise. -/
def clampInv (Inv : τ → Prop) (t₀ : {t // Inv t}) (t : τ) : {t // Inv t} :=
  if h : Inv t then ⟨t, h⟩ else t₀

/-- At a state satisfying the invariant, `clampInv` is the state. -/
theorem clampInv_val (Inv : τ → Prop) (t₀ : {t // Inv t}) (t : τ) (h : Inv t) :
    (clampInv Inv t₀ t).1 = t := by
  simp [clampInv, h]

/-- **A protocol restricted to an invariant.** Its states are the states satisfying `Inv`, and
each activation is the activation of `P` with its final state sent to the subtype by
`clampInv`. -/
def protRestrict (P : OProt τ E O Q A) (Inv : τ → Prop) (h0 : Inv P.init) :
    OProt {t // Inv t} E O Q A where
  init := ⟨P.init, h0⟩
  step t e := (P.step t.1 e).bind fun p => .ret (clampInv Inv ⟨P.init, h0⟩ p.1, p.2)

/-- **The probability mass functions of a restriction** are those of the protocol, when the
activations keep the invariant. -/
theorem protRestrict_run (P : OProt τ E O Q A) (Inv : τ → Prop) (h0 : Inv P.init)
    (hkeep : ∀ t e x, Inv t → (P.step t e).Returns x → Inv x.1)
    (O₀ : Unit → Q → PMF (A × Unit)) (t : {t // Inv t}) (e : E) {β : Type} (F : τ × O → β) :
    (OracleAdv.run O₀ ((protRestrict P Inv h0).step t e) ()).map (fun x => F (x.1.1.1, x.1.2)) =
      (OracleAdv.run O₀ (P.step t.1 e) ()).map fun x => F x.1 := by
  change (OracleAdv.run O₀ ((P.step t.1 e).bind _) ()).map _ = _
  rw [run_bind_ret, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine pmf_bind_congr_on_support _ fun x hx => ?_
  have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
  simp only [Function.comp_apply, clampInv_val Inv _ _ (hkeep t.1 e x.1 t.2 hr)]

variable [IsEmpty Q]

/-- **The embedded protocol simulates its embedded restriction** along the inclusion of the
subtype. -/
theorem protQPkg_restrict_simulates (P : OProt τ E O Q A) (Inv : τ → Prop) (h0 : Inv P.init)
    (hkeep : ∀ t e x, Inv t → (P.step t e).Returns x → Inv x.1)
    (O₀ : Unit → Q → PMF (A × Unit)) (J : QIface) (g : Q → QProg D (coinRegs D) J A)
    {T : Type} (impl : QImpl D T J) :
    QImpl.Simulates (Prod.map Subtype.val id) ((protQPkg (protRestrict P Inv h0) J g).sem impl)
      ((protQPkg P J g).sem impl) :=
  protQPkg_simulates_of_run _ _ _ O₀
    (fun t e => (protRestrict_run P Inv h0 hkeep O₀ t e id).symm) J g impl

/-- **A state map commuting with the probability mass functions on an invariant** is a
simulation of the embedded restriction by the embedded `P₂`. -/
theorem protQPkg_restrict_simulates_of_run (P : OProt τ E O Q A) (P₂ : OProt τ₂ E O Q A)
    (φ : τ → τ₂) (Inv : τ → Prop) (h0 : Inv P.init)
    (hkeep : ∀ t e x, Inv t → (P.step t e).Returns x → Inv x.1)
    (O₀ : Unit → Q → PMF (A × Unit))
    (hstep : ∀ t e, Inv t → (OracleAdv.run O₀ (P₂.step (φ t) e) ()).map Prod.fst =
      (OracleAdv.run O₀ (P.step t e) ()).map fun x => (φ x.1.1, x.1.2))
    (J : QIface) (g : Q → QProg D (coinRegs D) J A) {T : Type} (impl : QImpl D T J) :
    QImpl.Simulates (Prod.map (φ ∘ Subtype.val) id)
      ((protQPkg (protRestrict P Inv h0) J g).sem impl) ((protQPkg P₂ J g).sem impl) :=
  protQPkg_simulates_of_run _ _ _ O₀
    (fun t e => (hstep t.1 e t.2).trans
      (protRestrict_run P Inv h0 hkeep O₀ t e fun y => (φ y.1, y.2)).symm) J g impl

/-- **Transfer at distance `0` from a state map commuting with the activations on an
invariant.** Every quantum adversary package has the same game against the embedded `P` and
the embedded `P₂`. -/
theorem protQPkg_play_eq_of_run_on (P : OProt τ E O Q A) (P₂ : OProt τ₂ E O Q A)
    (φ : τ → τ₂) (Inv : τ → Prop) (h0 : Inv P.init) (hφ0 : φ P.init = P₂.init)
    (hkeep : ∀ t e x, Inv t → (P.step t e).Returns x → Inv x.1)
    (O₀ : Unit → Q → PMF (A × Unit))
    (hstep : ∀ t e, Inv t → (OracleAdv.run O₀ (P₂.step (φ t) e) ()).map Prod.fst =
      (OracleAdv.run O₀ (P.step t e) ()).map fun x => (φ x.1.1, x.1.2))
    (g : Q → QProg D (coinRegs D) QIface.empty A) {hon : Type}
    (Ad : QPkg D (QIface.oneShot E O) (QIface.main hon)) (x : hon) :
    (Ad.link (protQPkg P QIface.empty g) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link (protQPkg P₂ QIface.empty g) (regsDisjoint_coinRegs_right _)).play x := by
  rw [← play_link_eq_of_simulates Ad (protQPkg (protRestrict P Inv h0) QIface.empty g) _ _ rfl
      (protQPkg_restrict_simulates P Inv h0 hkeep O₀ _ g emptyImpl)
      (regsDisjoint_coinRegs_right _) (regsDisjoint_coinRegs_right _) x]
  exact play_link_eq_of_simulates Ad _ _ _ (Prod.ext hφ0 rfl)
    (protQPkg_restrict_simulates_of_run P P₂ φ Inv h0 hkeep O₀ hstep _ g emptyImpl)
    (regsDisjoint_coinRegs_right _) (regsDisjoint_coinRegs_right _) x

end Restrict

/-! ## Body maps with equal lowerings on an invariant -/

section MapBody

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The protocol of a game with its bodies mapped** has the probability mass function of the
protocol of the game at a configuration where the call programs of the two games have equal
runs. -/
theorem prot_step_run_mapBody_at (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (c : CvConf (G.den ρ enc).skel) (a : CvCall I)
    (hstep : ∀ ι xs b, G.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      Sim ρ id id (G.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) b)
        (G.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) (T b)) (c.st.mem, [])
        (c.st.mem, [])) :
    (OracleAdv.run (noOracle Unit) (((G.mapBody T).den ρ enc).prot.step
        (mapBodyConf ρ enc G T c) a) ()).map Prod.fst =
      (OracleAdv.run (noOracle Unit) ((G.den ρ enc).prot.step c a) ()).map
        fun x => (mapBodyConf ρ enc G T x.1.1, x.1.2) := by
  have havail : ((G.mapBody T).den ρ enc).avail c.st a.1 a.2.1 =
      (G.den ρ enc).avail c.st a.1 a.2.1 := by
    change ((G.mapBody T).inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome =
      (G.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  have hacc : ((G.mapBody T).den ρ enc).acc c.st a.1 a.2.1 a.2.2 =
      (G.den ρ enc).acc c.st a.1 a.2.1 a.2.2 := by
    change (G.mapBody T).guardOk ρ c.st.mem c.st.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2) =
      G.guardOk ρ c.st.mem c.st.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2)
    rw [Pkg.guardOk_mapBody]
  have hb : ((G.mapBody T).den ρ enc).skel.blocked (mapBodyConf ρ enc G T c) a =
      (G.den ρ enc).skel.blocked c a := by
    change (c.stopped || c.used a.1 a.2.1 || !((G.mapBody T).den ρ enc).avail c.st a.1 a.2.1 ||
        !((G.mapBody T).den ρ enc).acc c.st a.1 a.2.1 a.2.2) =
      (c.stopped || c.used a.1 a.2.1 || !(G.den ρ enc).avail c.st a.1 a.2.1 ||
        !(G.den ρ enc).acc c.st a.1 a.2.1 a.2.2)
    rw [havail, hacc]
  unfold CvCtx.prot
  dsimp only
  rw [hb]
  split
  · erw [OracleAdv.run_ret, OracleAdv.run_ret]
    simp only [PMF.pure_map]
  · erw [run_bind_ret, run_bind_ret]
    rw [PMF.map_comp, PMF.map_comp]
    have hd := Pkg.den_body_mapBody ρ enc G T id id id c.st a.1 a.2.1 a.2.2 rfl hstep
    have hk := congrArg (PMF.map fun z =>
      ((G.mapBody T).den ρ enc).skel.ans (mapBodyConf ρ enc G T c) a (z.1.1, z.2)) hd
    rw [PMF.map_comp, PMF.map_comp] at hk
    exact hk.symm

/-- The activations of the protocol of a game keep an invariant of its states kept by the
calls. -/
theorem prot_returns_keep (G : Game S I) (Inv : DenSt S → Prop)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (c : CvConf (G.den ρ enc).skel) (a : CvCall I) (x : CvConf (G.den ρ enc).skel × CvOut I)
    (hc : Inv c.st) (hx : ((G.den ρ enc).prot.step c a).Returns x) : Inv x.1.st := by
  unfold CvCtx.prot at hx
  dsimp only at hx
  split at hx
  · rw [OracleAdv.returns_ret_iff] at hx
    subst hx
    exact hc
  · obtain ⟨r, hr, hx⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hx
    rw [OracleAdv.returns_ret_iff] at hx
    subst hx
    exact hkeep c.st a.1 a.2.1 a.2.2 r hc hr

/-- **Equal lowerings on an invariant against quantum adversaries.** A game and the game with
its bodies mapped by `T` have the same game against every quantum adversary package when, on
the states of an invariant kept by the calls, each available instance has a body whose image
under `T` lowers to its lowering (the hypotheses of `Pkg.indist_mapBody_lower`). -/
theorem Pkg.toQGame_play_mapBody_lower (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι)
    {hon : Type} (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon))
    (x : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link ((G.mapBody T).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x :=
  protQPkg_play_eq_of_run_on (G.den ρ enc).prot ((G.mapBody T).den ρ enc).prot
    (mapBodyConf ρ enc G T) (fun c => Inv c.st) h0 rfl
    (fun c a x hc hx => prot_returns_keep ρ enc G Inv hkeep c a x hc hx) (noOracle Unit)
    (fun c a hc => prot_step_run_mapBody_at ρ enc G T c a fun ι xs b hi => by
      refine sim_bind_same ρ _ (fun _ s => sim_write ?_) _
      rw [hlow c.st a.1 _ ι xs b hc hi]
      rfl)
    _ Ad x

/-- **Equal lowerings on an invariant against quantum adversaries, as an advantage bound.** -/
theorem Pkg.toQGame_qGameAdvBound_mapBody_lower (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι)
    {hon : Type} (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    QGameAdvBound (fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link ((G.mapBody T).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      0 :=
  QGameAdvBound.mk fun x σ => by
    rw [Pkg.toQGame_play_mapBody_lower ρ enc G T Inv h0 hkeep hlow Ad x,
      CatCrypt.Quantum.absDiff_self]

end MapBody

/-! ## The hybrid pass against quantum adversaries -/

section Hybrid

variable {S : CvSig} {I : CvIface} (enc : ExportEnc S I)

/-- **The hybrids at `ρ k = 0` against quantum adversaries.** A game and the game with its
hybrids over `k` resolved to their second branches have the same game against every quantum
adversary package at a valuation with `ρ k = 0`. -/
theorem Pkg.toQGame_play_resolve_false (ρ : ParamVal) (G : Game S I) (k : ParamId)
    (hk : ρ k = 0) {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link ((G.mapBody (Body.resolve k false)).toQGame ρ enc)
        (regsDisjoint_coinRegs_right _)).play x :=
  Pkg.toQGame_play_mapBody_lower ρ enc G _ (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ ι _ b _ _ => Body.lower_resolve ρ ι k false b fun i _ => by simp [hk]) Ad x

/-- **The hybrids at `ρ n ≤ ρ k` against quantum adversaries.** A game passing `Pkg.hybOk k n`
and the game with its hybrids over `k` resolved to their first branches have the same game
against every quantum adversary package at a valuation with `ρ n ≤ ρ k`. -/
theorem Pkg.toQGame_play_resolve_true (ρ : ParamVal) (G : Game S I) (k n : ParamId)
    (hG : G.hybOk k n = true) (hk : ρ n ≤ ρ k) {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link ((G.mapBody (Body.resolve k true)).toQGame ρ enc)
        (regsDisjoint_coinRegs_right _)).play x :=
  Pkg.toQGame_play_mapBody_lower ρ enc G _
    (fun st => ∀ pre ι, st.avail none pre = some ι → ι = [])
    (Pkg.denInv_initSt G).initAvail
    (fun st o i a r hst hr => Pkg.initAvail_keep ρ enc G st o i a r hst hr)
    (fun _ _ _ ι _ b hst hi => Body.lower_resolve ρ ι k true b fun j hj => by
      have := Pkg.inst?_hybIdx_lt ρ hG hst hi j hj
      simp only [decide_eq_true_eq]
      omega) Ad x

/-- **The ends of the hybrid against quantum adversaries.** The game `hybridIntro` returns has
the same game as the game against every quantum adversary package at a valuation with
`ρ k = 0`, and the same game as the game with `b₁` at the path at a valuation with
`ρ n ≤ ρ k`. -/
theorem hybrid_ends_quantum {s : Option Site} {p : Path} {i : RepIdx} {n k : ParamId}
    {b₁ : Body S (ImpSig.empty S)} {G H : Game S I} (h : hybridIntro s p i n k b₁ G = some H) :
    (∀ ρ : ParamVal, ρ k = 0 → ∀ {hon : Type}
      (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon),
      (Ad.link (H.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
        (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) ∧
    (∀ ρ : ParamVal, ρ n ≤ ρ k → ∀ {hon : Type}
      (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon),
      (Ad.link (H.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
        (Ad.link ((G.replace s p b₁).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) := by
  unfold hybridIntro at h
  split at h
  · cases h
  · rename_i b₀ _
    dsimp only at h
    split_ifs at h with hc
    cases h
    obtain ⟨h0, h1, hok⟩ := hc
    refine ⟨fun ρ hk hon Ad x => ?_, fun ρ hk hon Ad x => ?_⟩
    · have := Pkg.toQGame_play_resolve_false enc ρ (G.replace s p (.hybrid i k b₁ b₀)) k hk Ad x
      rwa [h0] at this
    · have := Pkg.toQGame_play_resolve_true enc ρ _ k n hok hk Ad x
      rwa [h1] at this

/-- **Hybrid argument over a parameter against a quantum adversary.** If the games of `Ad`
against the game at `ρ[k ↦ j]` and at `ρ[k ↦ j + 1]` have advantage at most `ε j` for each
`j < N`, the games against the game at `ρ[k ↦ 0]` and at `ρ[k ↦ N]` have advantage at most
`∑_{j<N} ε j`. -/
theorem hybrid_sound_quantum (ρ : ParamVal) (H : Game S I) (k : ParamId) (N : ℕ) {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (ε : ℕ → ℝ≥0∞)
    (hstep : ∀ j < N,
      QGameAdvBound
        (fun x => (Ad.link (H.toQGame (Function.update ρ k j) enc)
          (regsDisjoint_coinRegs_right _)).play x)
        (fun x => (Ad.link (H.toQGame (Function.update ρ k (j + 1)) enc)
          (regsDisjoint_coinRegs_right _)).play x) (ε j)) :
    QGameAdvBound
      (fun x => (Ad.link (H.toQGame (Function.update ρ k 0) enc)
        (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link (H.toQGame (Function.update ρ k N) enc)
        (regsDisjoint_coinRegs_right _)).play x)
      (∑ j ∈ Finset.range N, ε j) :=
  QGameHops.qGameAdvBound_of_hops
    (fun j x => (Ad.link (H.toQGame (Function.update ρ k j) enc)
      (regsDisjoint_coinRegs_right _)).play x) ε N hstep

end Hybrid

end CatCrypt.GameLang

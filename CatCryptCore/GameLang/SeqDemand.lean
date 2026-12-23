/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCConstruction
public import CatCryptCore.GameLang.Seq

/-!
# The demand of a game sequence

The bound of a checked game sequence is the bound of a demand: a multiset of primitive
challenges for each environment. A cryptographic step demands the reduction of the environment
against its game equivalence, an inserted event demands a bound on its probability, a collision
step and an event bounded by instances demand a statistical term, and the exact steps demand
nothing. The steps `hybrid` and `cert` carry an arbitrary bound; their demand is an entry of its
own, which names the bound as unanalysed.

## Main definitions

* `SeqIndex`, `SeqAssumption`: the assumptions of game sequences.
* `Step.demand`, `Seq.demand`: the demand of a step and of a sequence.
* `Step.analysed`: whether a step is neither `hybrid` nor `cert`.
* `Seq.sound_construction`: the construction of the last game from the first.

## Main results

* `Step.bound_eq_demand`, `Seq.bound_eq_demand`: the bound is the bound of the demand.
* `Seq.unanalysed_notMem_demand`: a sequence of analysed steps has no unanalysed entry.
* `Seq.sound_qdn`: a checked sequence is a sound quantitative Diller–Nahm realiser.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCConstruction CatCrypt.Crypto.UCDialecticaRealizes
open CatCrypt.Container
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## The assumptions of game sequences -/

/-- The names of the assumptions of a game sequence. -/
inductive SeqIndex (S : CvSig) (I : CvIface) : Type 1
  /-- The game equivalence `E`. -/
  | equiv (E : CvEquiv S)
  /-- The event `e`, without arguments, in the game `G`. -/
  | event (G : Game S I) (e : S.EvName)
  /-- The bound `b` of a `hybrid` or `cert` step, not analysed into primitive challenges. -/
  | unanalysed (b : CvBound I)

/-- **The assumptions of game sequences** at the valuation `ρ` and the encoding `enc`. An
adversary against a game equivalence is a grade with an oracle adversary, and its error is the
bound of the equivalence. The adversaries of an event are the environments, and the error is the
probability of the event. The error of an unanalysed bound is its value at the environment. -/
noncomputable def SeqAssumption (ρ : ParamVal) (enc : ExportEnc S I) :
    SeqIndex S I → Assumption.{1}
  | .equiv E =>
    { Adv := (E.Op → ℕ) × OracleAdv (E.Op × List (Val S)) (List (Val S)) Bool
      err := fun B => E.bound B.1 B.2 }
  | .event G e =>
    { Adv := RChal (CvCall I) (CvOut I)
      err := fun x => prBad (G.game ρ enc).sys ((G.game ρ enc).evBad (enc.ev e [])) x.2 }
  | .unanalysed b =>
    { Adv := RChal (CvCall I) (CvOut I)
      err := fun x => b x.1 x.2 }

/-! ## The demand of a step -/

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- The demand of a cryptographic step: the reduction of the environment against the equivalence
`E` through the context `C`, at the call bound of `C`. Its error is `cryptoBound`. -/
noncomputable def cryptoDemand (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (E : CvEquiv S) (C : CryptoCtx S E I) :
    Demand (SeqAssumption ρ enc) (CvCall I) (CvOut I) := fun x =>
  let B : (SeqAssumption ρ enc (.equiv E)).Adv :=
    Prod.mk (C.callBound ρ enc) ((C.den ρ enc).prot.reduction x.2)
  {Challenge.prim (.equiv E) B}

/-- The bound of the demand of a cryptographic step is `cryptoBound`. -/
@[simp, grind =]
theorem cryptoDemand_bound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (E : CvEquiv S) (C : CryptoCtx S E I) :
    (cryptoDemand ρ enc E C).bound = cryptoBound ρ enc E C := by
  funext ζ Z
  exact Demand.bound_singleton _ ζ Z

/-- **The demand of a step** at the valuation `ρ`, the encoding `enc` and the game `G`: the
challenges whose errors sum to `Step.bound`. -/
noncomputable def demand (ρ : ParamVal) (enc : ExportEnc S I) :
    Step S I Sd → Game S I → Demand (SeqAssumption ρ enc) (CvCall I) (CvOut I)
  | .insertEvent e c s p q, G =>
    match GameLang.insertEvent e c s p q G with
    | some G' => fun x => {Challenge.prim (.event G' e) x}
    | none => 0
  | .insertEventFel _ _ _ _ _ εAt, _ => fun _ =>
      {Challenge.stat (∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2)}
  | @simplifyColl _ _ _ c m _, _ => fun x =>
      {Challenge.stat ((m x.1 x.2 : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S))}
  | @crypto _ _ _ E C _, _ =>
    letI : Fintype I.Orc := Fintype.ofFinite I.Orc
    cryptoDemand ρ enc E C
  | @cryptoLoc _ _ _ E C _ _, _ =>
    letI : Fintype I.Orc := Fintype.ofFinite I.Orc
    cryptoDemand ρ enc E C
  | .hybrid _ _ _ _ _ _ N ε, _ => fun x =>
      {Challenge.prim (.unanalysed (fun ζ Z => ∑ j ∈ Finset.range N, ε j ζ Z)) x}
  | .cert c, G => fun x => {Challenge.prim (.unanalysed (c.bound ρ enc G)) x}
  | _, _ => 0

/-- **The bound of a step is the bound of its demand.** -/
theorem bound_eq_demand (ρ : ParamVal) (enc : ExportEnc S I) (st : Step S I Sd) (G : Game S I) :
    st.bound ρ enc G = (st.demand ρ enc G).bound := by
  funext ζ Z
  cases st
  case insertEvent e c s p q =>
    cases h : GameLang.insertEvent e c s p q G
    · simp [bound, demand, h]
    · simp only [bound, demand, h]
      symm
      exact Demand.bound_singleton _ ζ Z
  case hybrid | cert =>
    simp only [bound, demand]
    symm
    exact Demand.bound_singleton _ ζ Z
  all_goals simp [bound, demand]

/-- Whether a step is neither `hybrid` nor `cert`: its demand has no unanalysed entry. -/
def analysed : Step S I Sd → Bool
  | .hybrid .. | .cert _ => false
  | _ => true

/-- The demand of an analysed step contains no unanalysed entry. -/
theorem unanalysed_notMem_demand (ρ : ParamVal) (enc : ExportEnc S I) {st : Step S I Sd}
    (h : st.analysed = true) (G : Game S I) (x : RChal (CvCall I) (CvOut I)) (b : CvBound I)
    (B : (SeqAssumption ρ enc (.unanalysed b)).Adv) :
    Challenge.prim (.unanalysed b) B ∉ st.demand ρ enc G x := by
  cases st
  case insertEvent e c s p q =>
    cases h' : GameLang.insertEvent e c s p q G
    · simp [demand, h']
    · simp only [demand, h', Multiset.mem_singleton]
      nofun
  case crypto | cryptoLoc =>
    simp only [demand, cryptoDemand, Multiset.mem_singleton]
    nofun
  case hybrid | cert => cases h
  all_goals simp [demand]

end Step

/-! ## The demand of a sequence -/

namespace Seq

section Generic

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The demand of a game sequence**: the sum of the demands of its steps, each at the game the
sequence reaches before it. As for `Seq.bound`, the steps from the first one that fails on
contribute nothing. -/
noncomputable def demand (ρ : ParamVal) (enc : ExportEnc S I) :
    List (Step S I Sd) → Game S I → Demand (SeqAssumption ρ enc) (CvCall I) (CvOut I)
  | [], _ => 0
  | st :: ss, G =>
    match st.run G with
    | some G' => st.demand ρ enc G + demand ρ enc ss G'
    | none => 0

/-- **The bound of a sequence is the bound of its demand.** -/
theorem bound_eq_demand (ρ : ParamVal) (enc : ExportEnc S I) (ss : List (Step S I Sd))
    (G : Game S I) : bound ρ enc ss G = (demand ρ enc ss G).bound := by
  induction ss generalizing G with
  | nil => funext ζ Z; simp [bound, demand]
  | cons st ss ih =>
    funext ζ Z
    cases h : st.run G <;> simp [bound, demand, h, ih, Step.bound_eq_demand]

/-- **A sequence of analysed steps demands no unanalysed entry**: each challenge is an adversary
against a game equivalence, an event, or a statistical term. -/
theorem unanalysed_notMem_demand (ρ : ParamVal) (enc : ExportEnc S I)
    {ss : List (Step S I Sd)} (hs : ∀ st ∈ ss, st.analysed = true) (G : Game S I)
    (x : RChal (CvCall I) (CvOut I)) (b : CvBound I)
    (B : (SeqAssumption ρ enc (.unanalysed b)).Adv) :
    Challenge.prim (.unanalysed b) B ∉ demand ρ enc ss G x := by
  induction ss generalizing G with
  | nil => simp [demand]
  | cons st ss ih =>
    have h₁ := Step.unanalysed_notMem_demand ρ enc (hs st (by simp)) G x b B
    have h₂ := ih fun s h => hs s (by simp [h])
    cases h : st.run G <;> simp [demand, h, h₁, h₂]

end Generic

variable (ρ : ParamVal) (enc : ExportEnc S I) (V : PubView (CvCall I) (CvOut I))

/-- **The construction of a checked game sequence**: the first game realizes the last behind the
identity simulator, with the demand of the sequence, under the hypotheses of `Seq.sound`. -/
noncomputable def sound_construction (ss : List (Step S I)) {G G' : Game S I} (hG : G.WF)
    (hH : Hyp ρ enc ss G) (h : run ss G = some G') :
    Construction (SeqAssumption ρ enc) (G.game ρ enc).sys (G'.game ρ enc).sys V V where
  sim := Simulator.id (CvCall I) (CvOut I) V
  demand := demand ρ enc ss G
  sound := bound_eq_demand ρ enc ss G ▸ sound ρ enc ss hG hH h

/-- **A checked game sequence is a sound quantitative Diller–Nahm realiser**, with the identity
simulator as forward and the demand of the sequence as backward component. -/
theorem sound_qdn (ss : List (Step S I)) {G G' : Game S I} (hG : G.WF)
    (hH : Hyp ρ enc ss G) (h : run ss G = some G') :
    QDNSound (P := PFunctor.monomial PUnit.{1} (Challenge (SeqAssumption ρ enc)))
      (fun _ => Challenge.err) (rsErr (G.game ρ enc).sys (G'.game ρ enc).sys)
      (rsRealiser (Simulator.id (CvCall I) (CvOut I) V) (demand ρ enc ss G)) :=
  (sound_construction ρ enc V ss hG hH h).qdnSound

end Seq

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMID
public import CatCryptCore.Crypto.UCFeedbackLaws

/-!
# The reduction to a base scheme with a ghost state

The module is a proof step with no numbered counterpart in ACD19 (Alwen, Coretti and Dodis,
EUROCRYPT 2019).

`SMIDScheme.Over` (`CatCryptCore.Crypto.Messaging.SMID`) asks that the success of the key lookup
and the corruption answer of a scheme with headers be functions of the bookkeeping of the game
and the epoch counters. For a scheme whose key lookup depends on the history of the run, such
as the result of a check made at the receipt of an epoch and recorded in the party state, the
bookkeeping does not determine them: the inputs of the check are lost by later deliveries. An
invariant that asserts the existence of the recorded value does not suffice, since the view is
part of the reduction, which has to compute the value.

The reduction of this file carries a ghost value `γ : Γ` beside the bookkeeping. The view
`SMIDViewG Γ` reads the ghost value in the key lookup and the corruption answer, starts it at
`γ₀`, and updates it at every query of the corruption game that passes the gate by `step`,
from the bookkeeping and the epoch counters before the query. The game itself is unchanged.

## Main definitions

* `SMIDViewG` — a view with a ghost state; `SMIDViewG.view` — the view at a fixed ghost value
* `smIDStepG` — the update of the ghost value by a query of the game with immediate decryption
* `smIDImplG`, `smIDRedG` — the simulator and the reduction with the ghost state
* `SMIDScheme.OverG` — a scheme with headers over a base scheme, with an invariant relating the
  game states and the ghost values
* `SMIDViewG.ofView`, `SMIDScheme.Over.toOverG` — every view and every `Over` at `Γ = Unit`

## Main results

* `smIDGame_logDec_eq_G` — the game with decryption from the log is the corruption game of
  `smIDRedG`
* `SMIDScheme.OverG.idAdvantage_le` —
  `Adv_id(A) ≤ Adv_int(A) + Adv_corrupt,M₀(smIDRedG A)`
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

section Ghost

variable {Γ St St₀ Pub Pub₀ Rand W W₀ Ct Leak Leak₀ Hdr K : Type}

/-- **A view with a ghost state.** The header of the next ciphertext, the message of the base
scheme and the public values are those of `SMIDView`; the success of the key lookup and the
corruption answer read in addition a ghost value `γ : Γ`, which starts at `γ₀` and is updated
by `step` from the bookkeeping and the epoch counters before a query of the corruption game. -/
structure SMIDViewG (Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀ : Type) where
  /-- The header of the next ciphertext of a party. -/
  hdr : SMIDAux W Pub Hdr Ct → CKAGameSt Unit Unit → CKAParty → Hdr
  /-- Whether the key lookup of a header by a party succeeds, at a ghost value. -/
  rkeyOk : Γ → SMIDAux W Pub Hdr Ct → CKAGameSt Unit Unit → CKAParty → Hdr → Bool
  /-- The corruption answer of a party from that of the base scheme, at a ghost value. -/
  leak : Γ → SMIDAux W Pub Hdr Ct → CKAGameSt Unit Unit → CKAParty → Leak₀ → Leak
  /-- The message of the base scheme for a message with a header. -/
  msg : Hdr → W × W → W₀ × W₀
  /-- The public value of the epoch a party opens, from the base public value. -/
  pub : SMIDAux W Pub Hdr Ct → CKAGameSt Unit Unit → CKAParty → Pub₀ → Pub
  /-- The public value of the initialisation, from the base public value. -/
  pubInit : Pub₀ → Pub
  /-- The initial ghost value. -/
  γ₀ : Γ
  /-- The ghost value after a query of the corruption game. -/
  step : SMIDAux W Pub Hdr Ct → CKAGameSt Unit Unit → SMQuery W → Γ → Γ

/-- The view of a view with a ghost state at the ghost value `γ`. -/
def SMIDViewG.view (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) (γ : Γ) :
    SMIDView W Pub Hdr Ct Leak W₀ Pub₀ Leak₀ where
  hdr := V.hdr
  rkeyOk := V.rkeyOk γ
  leak := V.leak γ
  msg := V.msg
  pub := V.pub
  pubInit := V.pubInit

/-- A view as a view with the ghost state `Unit`. -/
def SMIDViewG.ofView (V : SMIDView W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) :
    SMIDViewG Unit W Pub Hdr Ct Leak W₀ Pub₀ Leak₀ where
  hdr := V.hdr
  rkeyOk _ := V.rkeyOk
  leak _ := V.leak
  msg := V.msg
  pub := V.pub
  pubInit := V.pubInit
  γ₀ := ()
  step _ _ _ _ := ()

variable [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct]

/-- The ghost value after the query `d` of the game with immediate decryption from the
bookkeeping `x` and the epoch counters `sh`: `V.step` after a query of the corruption game that
passes `smIDGate`, unchanged otherwise. -/
def smIDStepG (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) (x : SMIDAux W Pub Hdr Ct)
    (sh : CKAGameSt Unit Unit) : SMIDQuery W Hdr Ct → Γ → Γ
  | .sm q, γ => if smIDGate x sh q then V.step x sh q γ else γ
  | .deliver _ _ _ _, γ => γ

/-- The simulator of the reduction with a ghost state. Its state is the epoch counters, the
bookkeeping and the ghost value: a query of the corruption game that passes `smIDGate` is
forwarded with the message of the base scheme, its answer is completed by the header and the
corruption answer of `V` at the ghost value, it is logged, and the ghost value moves by
`V.step`; a delivery is answered from the log by `smIDLogDeliver` at the ghost value. -/
def smIDImplG (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) (ΔFS ΔPCS : ℕ)
    (σ : (CKAGameSt Unit Unit × SMIDAux W Pub Hdr Ct) × Γ) :
    SMIDQuery W Hdr Ct → OracleAdv (SMQuery W₀) (SMSchemeAns Pub₀ Ct Leak₀)
      (SMIDAns Pub Hdr Ct Leak W × ((CKAGameSt Unit Unit × SMIDAux W Pub Hdr Ct) × Γ))
  | .sm q =>
    if smIDGate σ.1.2 σ.1.1 q then
      .query (q.mapMsg (V.msg (V.hdr σ.1.2 σ.1.1 q.party))) fun a =>
        .ret (.sm ((a.map (V.pub σ.1.2 σ.1.1 q.party) id (V.leak σ.2 σ.1.2 σ.1.1 q.party)).withHdr
            (V.hdr σ.1.2 σ.1.1 q.party)),
          ((ckaShadowStep σ.1.1 q, σ.1.2.upd M.hdrPos σ.1.1 q
            ((a.map (V.pub σ.1.2 σ.1.1 q.party) id (V.leak σ.2 σ.1.2 σ.1.1 q.party)).withHdr
              (V.hdr σ.1.2 σ.1.1 q.party))), V.step σ.1.2 σ.1.1 q σ.2))
    else .ret (.sm .none, σ)
  | .deliver p h ad c =>
    .ret (SMIDAns.dec (smIDLogDeliver M (V.view σ.2) ΔFS ΔPCS σ.1 p h ad c).1,
      ((smIDLogDeliver M (V.view σ.2) ΔFS ΔPCS σ.1 p h ad c).2, σ.2))

/-- **The reduction with a ghost state to the corruption game of a base scheme**: the adversary
of `smCorruptGame` that keeps the challenge epoch of `A` and runs `A` against the simulator
`smIDImplG`, started at the public value `V.pubInit` of the base public value and the ghost
value `V.γ₀`. -/
def smIDRedG (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) (ΔFS ΔPCS : ℕ)
    (A : SMIDAdv Pub W Hdr Ct Leak) : SMSchemeAdv Pub₀ W₀ Ct Leak₀ where
  tStar := A.tStar
  play t pub := (OracleAdv.simulate (smIDImplG M V ΔFS ΔPCS) (A.play t (V.pubInit pub))
    ((CKAGameSt.init () () (), SMIDAux.init (V.pubInit pub)), V.γ₀)).bind fun r => .ret r.1

/-- The state of the simulator with a ghost state and of the corruption game of the base scheme
that a state of the game with immediate decryption and a ghost value correspond to. -/
def smIDEmbG (π : St → St₀) (πP : Pub → Pub₀)
    (s : (SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) × Γ) :
    ((CKAGameSt Unit Unit × SMIDAux W Pub Hdr Ct) × Γ) × SMSchemeSt St₀ Pub₀ :=
  (((smIDEmb π πP s.1).1, s.2), (smIDEmb π πP s.1).2)

variable [Fintype Rand] [Nonempty Rand]

/-- The oracle of the game with decryption from the log, extended by the ghost value, which it
updates by `smIDStepG` and never reads. -/
noncomputable def smIDOracleG (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) (ΔFS ΔPCS t : ℕ) (idealC : Bool)
    (s : (SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) × Γ) (d : SMIDQuery W Hdr Ct) :
    PMF (SMIDAns Pub Hdr Ct Leak W × ((SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) × Γ)) :=
  (smIDOracleAt M ΔFS ΔPCS t idealC (fun _ => true) s.1 d).map fun z =>
    (z.1, (z.2, smIDStepG V s.1.2 (ckaShadow s.1.1.ck) d s.2))

/-- **A scheme with headers over a base scheme, with a ghost state.** The fields of
`SMIDScheme.Over`, with the invariant `Inv` relating a state of the game with decryption from
the log to a ghost value: it holds initially at `V.γ₀`, and every call of the oracle keeps it at
the ghost value updated by `smIDStepG`; on related states the public value of an opened epoch,
the header, the success of the key lookup at a matching log entry and, when
`SMIDAux.storeClear` allows the corruption, the corruption answer are those that `V` computes
from the bookkeeping and the ghost value. -/
structure SMIDScheme.OverG (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (M₀ : SMScheme St₀ Pub₀ Rand W₀ Ct Leak₀) (π : St → St₀) (πP : Pub → Pub₀) (ι : St₀ → St)
    (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀)
    (Inv : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Γ → Prop) : Prop where
  /-- The initialisation. -/
  init : M.init = SPComp.bind M₀.init fun i => SPComp.pure (V.pubInit i.1, ι i.2.1, ι i.2.2)
  /-- The projection of the embedding. -/
  proj_emb : ∀ x, π (ι x) = x
  /-- The projection of the initial public value. -/
  proj_pubInit : ∀ T, πP (V.pubInit T) = T
  /-- The projection of the public value of an epoch. -/
  proj_pub : ∀ x sh p T, πP (V.pub x sh p T) = T
  /-- Opening an epoch: the state. -/
  ratchet : ∀ x r, π (M.ratchet x r).1 = (M₀.ratchet (π x) r).1
  /-- Opening an epoch: the public value. -/
  ratchet_pub : ∀ s γ p r, Inv s γ → s.1.ck.canSend p = true →
    (M.ratchet (s.1.ck.st p) r).2 =
      V.pub s.2 (ckaShadow s.1.ck) p (M₀.ratchet (π (s.1.ck.st p)) r).2
  /-- Receiving. -/
  recv : ∀ x T, π (M.recv x T) = M₀.recv (π x) (πP T)
  /-- Sending. -/
  send : ∀ x m, (M.send x m).map (Prod.map π id) = M₀.send (π x) (V.msg (M.hdr x) m)
  /-- The ideal ciphertexts. -/
  idealCt : M.idealCt = M₀.idealCt
  /-- The key lookup keeps the projection. -/
  rkey : ∀ x h y, M.rkey x h = some y → π y.1 = π x
  /-- The invariant holds initially, at the initial ghost value, for each possible outcome of
  the initialisation of the base scheme. -/
  inv_init : ∀ i : Pub₀ × St₀ × St₀, UCTransparent.IsOutcome M₀.init i →
    Inv (SMSchemeSt.init (V.pubInit i.1, ι i.2.1, ι i.2.2), SMIDAux.init (V.pubInit i.1)) V.γ₀
  /-- The oracle with decryption from the log keeps the invariant at the updated ghost value. -/
  inv_step : ∀ ΔFS ΔPCS t idealC s γ d, Inv s γ →
    ∀ z ∈ (smIDOracleAt M ΔFS ΔPCS t idealC (fun _ => true) s d).support,
      Inv z.2 (smIDStepG V s.2 (ckaShadow s.1.ck) d γ)
  /-- The headers. -/
  hdr_eq : ∀ s γ p, Inv s γ → M.hdr (s.1.ck.st p) = V.hdr s.2 (ckaShadow s.1.ck) p
  /-- The success of the key lookup at a matching log entry. -/
  rkeyOk_eq : ∀ s γ p h e ad c, Inv s γ →
    s.2.epochOf (ckaShadow s.1.ck) p (M.hdrPub h) = some e → (s.2.findEntry e h ad c).isSome →
      (M.rkey (s.1.ck.st p) h).isSome = V.rkeyOk γ s.2 (ckaShadow s.1.ck) p h
  /-- The corruption answers under the restricted gate. -/
  expose : ∀ s γ p, Inv s γ → s.2.storeClear (ckaShadow s.1.ck) p = true →
    M.expose (s.1.ck.st p) = V.leak γ s.2 (ckaShadow s.1.ck) p (M₀.expose (π (s.1.ck.st p)))

/-- **Every scheme over a base scheme is one with the ghost state `Unit`.** -/
theorem SMIDScheme.Over.toOverG {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {M₀ : SMScheme St₀ Pub₀ Rand W₀ Ct Leak₀} {π : St → St₀} {πP : Pub → Pub₀} {ι : St₀ → St}
    {V : SMIDView W Pub Hdr Ct Leak W₀ Pub₀ Leak₀}
    {Inv : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Prop} (hM : M.Over M₀ π πP ι V Inv) :
    M.OverG M₀ π πP ι (SMIDViewG.ofView V) fun s _ => Inv s where
  init := hM.init
  proj_emb := hM.proj_emb
  proj_pubInit := hM.proj_pubInit
  proj_pub := hM.proj_pub
  ratchet := hM.ratchet
  ratchet_pub s _ p r hs hc := hM.ratchet_pub s p r hs hc
  recv := hM.recv
  send := hM.send
  idealCt := hM.idealCt
  rkey := hM.rkey
  inv_init i _ := hM.inv_init i
  inv_step ΔFS ΔPCS t idealC s _ d hs := hM.inv_step ΔFS ΔPCS t idealC s d hs
  hdr_eq s _ p hs := hM.hdr_eq s p hs
  rkeyOk_eq s _ p h e ad c hs := hM.rkeyOk_eq s p h e ad c hs
  expose s _ p hs := hM.expose s p hs

/-- **The delivery from the log is the delivery of the reduction, at a ghost value.** On a
state related to the ghost value `γ`, the delivery with decryption from the log, mapped to the
states of the reduction and of the base game, is the delivery of `smIDLogDeliver` at `γ`, which
keeps the base state. -/
theorem smIDDeliver_embG {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {M₀ : SMScheme St₀ Pub₀ Rand W₀ Ct Leak₀} {π : St → St₀} {πP : Pub → Pub₀} {ι : St₀ → St}
    {V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀}
    {Inv : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Γ → Prop} (hM : M.OverG M₀ π πP ι V Inv)
    (ΔFS ΔPCS : ℕ) (s : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) (γ : Γ) (hs : Inv s γ)
    (p : CKAParty) (h : Hdr) (ad : W) (c : Ct) :
    Prod.map id (smIDEmb π πP) (smIDDeliver M ΔFS ΔPCS (fun _ => true) s p h ad c) =
      ((smIDLogDeliver M (V.view γ) ΔFS ΔPCS (ckaShadow s.1.ck, s.2) p h ad c).1,
        ((smIDLogDeliver M (V.view γ) ΔFS ΔPCS (ckaShadow s.1.ck, s.2) p h ad c).2,
          (smIDEmb π πP s).2)) := by
  rcases s with ⟨s1, x⟩
  dsimp only at hs ⊢
  simp only [smIDDeliver, smIDLogDeliver]
  cases he : x.epochOf (ckaShadow s1.ck) p (M.hdrPub h) with
  | none => rfl
  | some e =>
    dsimp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e (M.hdrPos h) = true
    · cases hf : x.findEntry e h ad c with
      | none =>
        simp only [hsafe, ite_true, Option.map_none]
        cases M.rkey (s1.ck.st p) h <;> simp [smIDEmb]
      | some l =>
        have hk := hM.rkeyOk_eq (s1, x) γ p h e ad c hs he (by simp [hf])
        dsimp only at hk
        cases hr : M.rkey (s1.ck.st p) h with
        | none =>
          rw [hr] at hk
          have hk' : (V.view γ).rkeyOk x (ckaShadow s1.ck) p h = false := by
            simpa [SMIDViewG.view] using hk.symm
          simp [hsafe, hk', smIDEmb]
        | some y =>
          rw [hr] at hk
          have hk' : (V.view γ).rkeyOk x (ckaShadow s1.ck) p h = true := by
            simpa [SMIDViewG.view] using hk.symm
          have hy := hM.rkey _ _ _ hr
          have hproj : (fun q => π (Function.update s1.ck.st p y.1 q)) =
              fun q => π (s1.ck.st q) := by
            funext q
            by_cases hq : q = p
            · subst hq; simp [hy]
            · simp [Function.update_of_ne hq]
          simp only [hsafe, hk', Bool.and_true, ite_true, Option.map_some, smIDEmb,
            SMSchemeSt.upd, hproj, Prod.map]
          rfl
    · simp [hsafe, smIDEmb]

/-- **The simulator with a ghost state is the oracle with decryption from the log.** On a state
related to its ghost value, each call of the oracle with decryption from the log extended by the
ghost value, mapped to the states of the reduction and of the base game, is the call of
`smIDImplG` against the oracle of the corruption game over the base scheme. -/
theorem smID_stepG {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {M₀ : SMScheme St₀ Pub₀ Rand W₀ Ct Leak₀} {π : St → St₀} {πP : Pub → Pub₀} {ι : St₀ → St}
    {V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀}
    {Inv : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Γ → Prop} (hM : M.OverG M₀ π πP ι V Inv)
    (ΔFS ΔPCS t : ℕ) (idealC : Bool) (s : (SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct) × Γ)
    (hs : Inv s.1 s.2) (d : SMIDQuery W Hdr Ct) :
    (smIDOracleG M V ΔFS ΔPCS t idealC s d).map (Prod.map id (smIDEmbG π πP)) =
      OracleAdv.simOracle (smIDImplG M V ΔFS ΔPCS) (smSchemeOracle M₀ ΔFS ΔPCS t idealC)
        (smIDEmbG π πP s) d := by
  rcases s with ⟨s, γ⟩
  dsimp only at hs ⊢
  cases d with
  | sm q =>
    by_cases hg : smIDGate s.2 (ckaShadow s.1.ck) q = true
    · have hL := smSchemeOracle_proj M M₀ π πP V.msg hM.ratchet hM.recv hM.send hM.idealCt ΔFS
        ΔPCS t idealC s.1 q (V.pub s.2 (ckaShadow s.1.ck) q.party)
        (V.leak γ s.2 (ckaShadow s.1.ck) q.party) (hM.proj_pub _ _ _)
        (fun p hq hcs r => by subst hq; exact hM.ratchet_pub s γ p r hs hcs)
        (fun p hq => by subst hq; exact hM.expose s γ p hs hg)
      have hH := hM.hdr_eq s γ q.party hs
      simp only [smIDOracleG, smIDOracleAt, smIDStepG, hg, ite_true, OracleAdv.simOracle,
        smIDEmbG, smIDEmb, smIDImplG, OracleAdv.run_query, OracleAdv.run_ret, ← hH,
        PMF.map_comp]
      let G : SMSchemeAns Pub Ct Leak × SMSchemeSt St₀ Pub₀ → SMIDAns Pub Hdr Ct Leak W ×
          (((CKAGameSt Unit Unit × SMIDAux W Pub Hdr Ct) × Γ) × SMSchemeSt St₀ Pub₀) :=
        fun z => (.sm (z.1.withHdr (M.hdr (s.1.ck.st q.party))),
          (((ckaShadowStep (ckaShadow s.1.ck) q, s.2.upd M.hdrPos (ckaShadow s.1.ck) q
            (z.1.withHdr (M.hdr (s.1.ck.st q.party)))), V.step s.2 (ckaShadow s.1.ck) q γ), z.2))
      refine (?_ : _ = ((smSchemeOracle M.toSMScheme ΔFS ΔPCS t idealC s.1 q).map
          (fun y => (y.1, (⟨⟨fun p => π (y.2.ck.st p), y.2.ck.t, πP y.2.ck.msg⟩, y.2.done⟩ :
            SMSchemeSt St₀ Pub₀)))).map G).trans ?_
      · rw [PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
        refine PMF.bind_congr_support _ _ _ fun y hy => ?_
        have hsh := smSchemeOracle_shadow M.toSMScheme ΔFS ΔPCS t idealC s.1 q y hy
        simp only [Function.comp_apply, Prod.map, id_eq, smIDEmbG, smIDEmb, G, hsh]
      · rw [hL, PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
        simp only [PMF.pure_map]
        rfl
    · simp [smIDOracleG, smIDOracleAt, smIDStepG, hg, OracleAdv.simOracle, smIDEmbG, smIDEmb,
        smIDImplG, PMF.pure_map]
  | deliver p h ad c =>
    simp only [smIDOracleG, smIDOracleAt, smIDStepG, OracleAdv.simOracle, smIDImplG,
      OracleAdv.run_ret, PMF.pure_map]
    congr 1
    have := smIDDeliver_embG hM ΔFS ΔPCS s γ hs p h ad c
    simp only [Prod.map, smIDEmb, smIDEmbG] at this ⊢
    grind

/-- **The game with decryption from the log is the corruption game of the reduction with a
ghost state.** Over a scheme `M` over the base scheme `M₀` with a ghost state, the game with
immediate decryption and decryption from the log is the corruption game over `M₀` of the
reduction `smIDRedG M V ΔFS ΔPCS A`. -/
theorem smIDGame_logDec_eq_G {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {M₀ : SMScheme St₀ Pub₀ Rand W₀ Ct Leak₀} {π : St → St₀} {πP : Pub → Pub₀} {ι : St₀ → St}
    {V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀}
    {Inv : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Γ → Prop} (hM : M.OverG M₀ π πP ι V Inv)
    (ΔFS ΔPCS : ℕ) (idealC : Bool) (A : SMIDAdv Pub W Hdr Ct Leak) :
    smIDGame M ΔFS ΔPCS idealC true A =
      smCorruptGame M₀ ΔFS ΔPCS idealC (smIDRedG M V ΔFS ΔPCS A) := by
  simp only [smIDGame, smIDGameAt, smCorruptGame, hM.init, SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun t => UCTransparent.bind_congr_isOutcome fun i hi => congrArg _ ?_)
  simp only [smIDRedG]
  rw [OracleAdv.run_simulate_fst]
  have he : smIDEmbG π πP
      (((SMSchemeSt.init (V.pubInit i.1, ι i.2.1, ι i.2.2) : SMSchemeSt St Pub),
        (SMIDAux.init (V.pubInit i.1) : SMIDAux W Pub Hdr Ct)), V.γ₀) =
      (((CKAGameSt.init () () (), SMIDAux.init (V.pubInit i.1)), V.γ₀), SMSchemeSt.init i) := by
    simp only [smIDEmbG, smIDEmb, SMSchemeSt.init, ckaShadow_init, Prod.mk.injEq, true_and]
    simp only [CKAGameSt.init, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq, and_true,
      hM.proj_pubInit]
    funext p
    cases p <;> simp [hM.proj_emb]
  rw [← he]
  have h1 := OracleAdv.run_map_fst_of_map_state_inv (smIDOracleG M V ΔFS ΔPCS t idealC)
    (smIDOracleAt M ΔFS ΔPCS t idealC (fun _ => true)) Prod.fst (fun _ => True)
    (fun _ _ _ _ _ => trivial)
    (fun s d _ => by simp only [smIDOracleG, PMF.map_comp]; exact PMF.map_id _)
    (A.play t (V.pubInit i.1))
    ((SMSchemeSt.init (V.pubInit i.1, ι i.2.1, ι i.2.2), SMIDAux.init (V.pubInit i.1)), V.γ₀)
    trivial
  refine h1.symm.trans ?_
  exact OracleAdv.run_map_fst_of_map_state_inv _ _ (smIDEmbG π πP) (fun s => Inv s.1 s.2)
    (fun s d hs z hz => by
      simp only [smIDOracleG, PMF.support_map, Set.mem_image] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact hM.inv_step ΔFS ΔPCS t idealC s.1 s.2 d hs z' hz')
    (fun s d hs => smID_stepG hM ΔFS ΔPCS t idealC s hs d) _ _ (hM.inv_init i hi)

/-- **Immediate decryption from integrity and the corruption game of the base scheme, with a
ghost state.** For a scheme `M` over the base scheme `M₀` with a ghost state and every
adversary `A`, the advantage of `A` in the game with immediate decryption over `M` is at most
its integrity advantage plus the corruption advantage over `M₀` of the reduction
`smIDRedG M V ΔFS ΔPCS A`. -/
theorem SMIDScheme.OverG.idAdvantage_le {M : SMIDScheme St Pub Rand W Ct Leak Hdr K}
    {M₀ : SMScheme St₀ Pub₀ Rand W₀ Ct Leak₀} {π : St → St₀} {πP : Pub → Pub₀} {ι : St₀ → St}
    {V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀}
    {Inv : SMSchemeSt St Pub × SMIDAux W Pub Hdr Ct → Γ → Prop} (hM : M.OverG M₀ π πP ι V Inv)
    (ΔFS ΔPCS : ℕ) (A : SMIDAdv Pub W Hdr Ct Leak) :
    M.idAdvantage ΔFS ΔPCS A ≤
      M.intAdvantage ΔFS ΔPCS A + M₀.corruptAdvantage ΔFS ΔPCS (smIDRedG M V ΔFS ΔPCS A) := by
  unfold SMIDScheme.idAdvantage SMIDScheme.intAdvantage SMScheme.corruptAdvantage
  rw [← smIDGame_logDec_eq_G hM, ← smIDGame_logDec_eq_G hM]
  exact advantage_triangle _ _ _

end Ghost

end CatCrypt.Crypto.Messaging

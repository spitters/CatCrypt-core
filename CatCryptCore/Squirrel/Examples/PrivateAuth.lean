/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Squirrel.CryptoRule.Games.EncKP

/-!
# Private Authentication: anonymity of the initiator

The Private Authentication protocol of Abadi and Fournet (TCS 2004), one session between an
initiator and the responder `B`, with the messages of the honest run. The public keys
`fpk(k[true])` and `fpk(k[false])` of the two identities `A`, `A'` and `fpk(kB)` of `B` are
published. The initiator of identity `x` sends `henc(⟨nA, fpk(k[x])⟩, ⟨fpk(kB), r[true]⟩)`, and
the responder answers the identity `y` with `henc(⟨nA, ⟨nB, fpk(kB)⟩⟩, ⟨fpk(k[y]), r[false]⟩)`.
The responder's answer is the one of the honest run, computed from the initiator's nonce; the
responder does not decrypt a message of the attacker.

Anonymity: the run of `A` (`paProto true true`) and the run of `A'` (`paProto false false`) are
equivalent, with bound the IK-CPA advantage of the scheme against the reduction of the
environment through the simulator `kpSim` (the answer encrypted to `A` or to `A'`, by the
`crypto` rule at `enckpEquiv`), plus its IND-CCA1 advantage (with no decryption query) against
the reduction of `cca1_rule` (the identity inside the initiator's message).

## Main results

* `pNames`, `pFun` — the names and the function signature over a public-key scheme `S`.
* `paProto x y` — the run of the initiator `x` with the answer encrypted to `y`.
* `kpSim`, `kpSim_replay`, `kpSim_deduces` — the simulator of the key-privacy step.
* `pa_ccaPos`, `pa_qCount`, `pa_ccaAt` — the side conditions of `cca1_rule` at the initiator's
  message.
* `privateAuth_anonymity` — the anonymity of the initiator with the two advantages as bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.PrivateAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.PKE.Games
open scoped ENNReal

/-! ## Names and function symbols -/

/-- Name symbols: the key seeds of the identities, the key seed of the responder, the two
nonces and the coins. -/
inductive PSym
  | k
  | kB
  | nA
  | nB
  | r
  deriving DecidableEq

/-- The five name symbols. -/
instance PSym.fintype : Fintype PSym :=
  ⟨{.k, .kB, .nA, .nB, .r}, fun x => by cases x <;> simp⟩

/-- Index types: two identities, two coins (`true` for the initiator, `false` for the
responder), one name otherwise. -/
abbrev pIdx : PSym → Type
  | .k => Bool
  | .r => Bool
  | _ => Unit

/-- Value types: seeds in `V`, coins in `Rc`, nonces in `Nn`. -/
abbrev pVal (V Rc Nn : Type) : PSym → Type
  | .k => V
  | .kB => V
  | .r => Rc
  | _ => Nn

/-- The index types are finite. -/
instance pIdx.fintype (s : PSym) : Fintype (pIdx s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance pIdx.decEq (s : PSym) : DecidableEq (pIdx s) := by
  cases s <;> infer_instance

variable {V Rc Nn PK SK : Type} [Fintype V] [Nonempty V] [Fintype Rc] [Nonempty Rc]
  [Fintype Nn] [Nonempty Nn]

/-- The value types are finite. -/
instance pVal.fintype (s : PSym) : Fintype (pVal V Rc Nn s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance pVal.nonempty (s : PSym) : Nonempty (pVal V Rc Nn s) := by
  cases s <;> infer_instance

variable (V Rc Nn) in
/-- The names of the protocol. -/
noncomputable abbrev pNames : NameSig where
  Sym := PSym
  Idx := pIdx
  Val := pVal V Rc Nn

/-- The function signature over the scheme `S` with public keys as data: `fpk(k[v])` and
`fpk(kB[v])` are the public key of `kg v`, `henc(x, ⟨pk, r[w]⟩)` (hash `true`) encrypts `x`
under `pk` with coins `w`, and `hdec(c, kB[v])` (hash `false`) decrypts `c`. -/
abbrev pFun (S : Scheme PK SK (Msg (pNames V Rc Nn) PK) (Msg (pNames V Rc Nn) PK) Rc)
    (kg : V → PK × SK) : FunSig (pNames V Rc Nn) where
  D := PK
  Fn := Unit
  Hs := Bool
  fn _ x := match x with
    | .name PSym.k v => .dat (kg v).1
    | .name PSym.kB v => .dat (kg v).1
    | _ => .empty
  hash h x k := if h then
      (match k with
        | .pair (.dat pk) (.name PSym.r w) => S.enc pk x w
        | _ => .empty)
    else
      (match k with
        | .name PSym.kB v => (S.dec (kg v).2 x).getD .empty
        | _ => .empty)

/-! ## The protocol -/

/-- Actions: publication of the public keys, the initiator's message, the responder's
answer. -/
inductive PAct
  | pub
  | init
  | resp
  deriving DecidableEq

/-- The three actions. -/
instance PAct.fintype : Fintype PAct :=
  ⟨{.pub, .init, .resp}, fun x => by cases x <;> simp⟩

/-- One instance of each action. -/
abbrev paActs : ActSig where
  Act := PAct
  Ix _ := Unit

section Protocol

variable (S : Scheme PK SK (Msg (pNames V Rc Nn) PK) (Msg (pNames V Rc Nn) PK) Rc)
  (kg : V → PK × SK)

/-- Terms of the protocol. -/
abbrev PTm := STm (pNames V Rc Nn) (pFun S kg) Empty

/-- The message of a public key. -/
def pkMsg (p : PK) : SqMsg (pFun S kg) := .dat p

/-- The public key `fpk(k[x])` of the identity `x`. -/
noncomputable def pkA (x : Bool) : PTm S kg := .fn () (.name PSym.k x)

/-- The public key `fpk(kB)` of the responder. -/
noncomputable def pkB : PTm S kg := .fn () (.name PSym.kB ())

/-- The plaintext `⟨nA, fpk(k[x])⟩` of the initiator of identity `x`. -/
noncomputable def msgI (x : Bool) : PTm S kg := .pair (.name PSym.nA ()) (pkA S kg x)

/-- **The run of Private Authentication** of the initiator `x`, answered by the responder with
the encryption to `y`. -/
noncomputable def paProto (x y : Bool) : SqProto (pNames V Rc Nn) (pFun S kg) paActs where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (pkA S kg true) (.pair (pkA S kg false) (pkB S kg))
    | .init => fun _ => .hash true (msgI S kg x) (.pair (pkB S kg) (.name PSym.r true))
    | .resp => fun _ => .hash true
        (.pair (.name PSym.nA ()) (.pair (.name PSym.nB ()) (pkB S kg)))
        (.pair (pkA S kg y) (.name PSym.r false))
  dep _ _ _ _ := false

end Protocol

/-! ## The key-privacy step -/

section KeyPrivacy

variable (S : Scheme PK SK (Msg (pNames V Rc Nn) PK) (Msg (pNames V Rc Nn) PK) Rc)
  (kg : V → PK × SK)

/-- The key-privacy shapes: the seeds `k[true]`, `k[false]` and the responder's coins
`r[false]`. -/
noncomputable abbrev kpSpot : KPSpot (pNames V Rc Nn) (pFun S kg) :=
  ⟨(), true, PSym.k, true, false, PSym.r, false⟩

/-- The simulator of the key-privacy step: the public keys of the identities are the calls
`pk₀`, `pk₁`, the answer of the responder is the challenge. -/
noncomputable def kpSim : SimProto (kpIface (N := pNames V Rc Nn) (pkMsg S kg)) paActs where
  cond _ _ := .bool true
  out a := match a with
    | .pub => fun _ => .pair (.call KPOrc.pk₀ () Fin.elim0)
        (.pair (.call KPOrc.pk₁ () Fin.elim0) (.fn () (.name PSym.kB ())))
    | .init => fun _ => .hash true (.pair (.name PSym.nA ()) (.call KPOrc.pk₀ () Fin.elim0))
        (.pair (.fn () (.name PSym.kB ())) (.name PSym.r true))
    | .resp => fun _ => .call KPOrc.chal ()
        ![.pair (.name PSym.nA ()) (.pair (.name PSym.nB ()) (.fn () (.name PSym.kB ())))]
  dep _ _ _ _ := false

/-- The slot specification of the side `b` of the key-privacy equivalence at the identities, at
the call bound of `kpSim`. -/
noncomputable abbrev kSpec (b : Bool) :=
  kpSpec (kpSpot S kg) (by simp) (by simp) b (kpSim S kg).budget

/-- The side `b` of the key-privacy equivalence at the call bound of `kpSim`. -/
noncomputable abbrev kSide (b : Bool) :=
  kpSide (kpSpot S kg) (by simp) (by simp) b (kpSim S kg).budget

/-- The key-privacy equivalence at the identities, at the call bound of `kpSim`. -/
noncomputable abbrev kpE :=
  enckpEquiv (kpSpot S kg) (by simp) (by simp) (kpSim S kg).budget

/-- Before the answer of the responder, the replayed state of the raw form of `kpSim` against
the side `b` holds the initial cells. -/
theorem kpSim_replay_cells (b : Bool) (ν : NameVal (pNames V Rc Nn)) :
    ∀ h : SqHist (pFun S kg) paActs,
      (⟨PAct.resp, ()⟩ : (_ : PAct) × Unit) ∉ h.map Entry.key →
      (kSpec S kg b).cellsOf (fun _ => (kpSim S kg).budget) (fun _ => 0)
          (((kpSim S kg).toRaw SqExt.none).replay (kSide S kg b) ν h) =
        ((kSpec S kg b).pkg (fun _ => 0)).initMem.cell
  | [], _ => rfl
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := kpSim_replay_cells b ν h hx.2
    have hpub : ∀ k s (o : KPOrc) args, o ≠ .chal →
        (kSpec S kg b).cellsOf (fun _ => (kpSim S kg).budget) (fun _ => 0)
          ((kSpec S kg b).next (fun _ => (kpSim S kg).budget) (fun _ => 0) k s o () args) =
        (kSpec S kg b).cellsOf (fun _ => (kpSim S kg).budget) (fun _ => 0) s :=
      fun k s o args ho => kpSpec_cellsOf_next_pub (kpSpot S kg) (by simp) (by simp) b _ k s o ho
        args
    rw [SimProto.replay]
    unfold SimProto.stepPost
    rcases x with ⟨a, i, inp, ex, o⟩
    cases a with
    | resp => exact (hx.1 rfl).elim
    | pub =>
      split
      · exact (hpub _ _ .pk₁ _ (by decide)).trans ((hpub _ _ .pk₀ _ (by decide)).trans ih)
      · exact ih
    | init =>
      split
      · exact (hpub _ _ .pk₀ _ (by decide)).trans ih
      · exact ih

/-- The raw form of the simulator of the key-privacy step deduces `paProto true b` against the
side `b`. -/
theorem kpSim_deduces (b : Bool) :
    ∃ Inv, ((kpSim S kg).toRaw SqExt.none).Deduces (kSide S kg b) (paProto S kg true b) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (kSpec S kg b) (fun _ => (kpSim S kg).budget)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True)
    (fun _ => (SimProto.budget_toRaw _ _).le) ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases b <;> rfl
  · intro a i
    cases a <;> simp [SimProto.toRaw, DTm.toRaw, kpSim, DTm.PrevFree]
  · intro a i
    rfl
  · intro a i
    cases a <;> cases b <;> rfl
  · intro a i
    cases a <;> simp [SimProto.toRaw, DTm.toRaw, kpSim, DTm.SimNames, EquivSide.ofTmpl,
      SlotSpec.lens, nameLens, kpSpec, KPSpot.names]
  · intro ν h e _ hen
    have hpk : ∀ o : KPOrc, o ≠ .chal → ∀ (M : GameLang.Mem (sqSigX (pNames V Rc Nn) (pFun S kg)
        SqExt.none)) (ι : GameLang.IdxEnv), ((kSpec S kg b).cond o ()).eval (M.env ι) =
        (sqSigX (pNames V Rc Nn) (pFun S kg) SqExt.none).boolVal true := by
      intro o ho M ι
      cases o
      · rfl
      · rfl
      · exact absurd rfl ho
    rcases e with ⟨a, ⟨⟩, inp⟩
    cases a with
    | resp =>
      have hr := kpSim_replay_cells S kg b ν h hen.1
      have hcond : ∀ (s : (kSpec S kg b).St (fun _ => (kpSim S kg).budget) (fun _ => 0))
          (n : ℕ) (args : Fin 1 → SqMsg (pFun S kg)),
          (kSpec S kg b).cellsOf (fun _ => (kpSim S kg).budget) (fun _ => 0) s =
            ((kSpec S kg b).pkg (fun _ => 0)).initMem.cell →
          ((kSpec S kg b).cond .chal ()).eval
            (((kSpec S kg b).callMem ((kSpec S kg b).lens.get ν) s.2.st.1 n (o := .chal)
              args).env [(0, n)]) =
            (sqSigX (pNames V Rc Nn) (pFun S kg) SqExt.none).boolVal true := by
        intro s n args hs
        have hc := (kSpec S kg b).callMem_cell ((kSpec S kg b).lens.get ν) s.2.st.1 n
          (o := .chal) args
        exact ((kpSpot S kg).condE_eval_iff .chal _ _ false
          (by rw [hc]; exact congrFun hs 0)).2 rfl
      refine ⟨trivial, fun _ => ⟨?_, trivial, hcond _ _ _ hr⟩⟩
      simp [DTm.PreP, DTm.preSeq, DTm.toRaw]
    | pub =>
      refine ⟨trivial, fun _ => ?_⟩
      exact ⟨⟨trivial, trivial, hpk .pk₀ (by decide) _ _⟩,
        ⟨trivial, trivial, hpk .pk₁ (by decide) _ _⟩, trivial⟩
    | init =>
      refine ⟨trivial, fun _ => ?_⟩
      exact ⟨⟨trivial, trivial, trivial, hpk .pk₀ (by decide) _ _⟩, trivial, trivial⟩

end KeyPrivacy

/-! ## The IND-CCA1 step at the initiator's message -/

section CPA

variable (S : Scheme PK SK (Msg (pNames V Rc Nn) PK) (Msg (pNames V Rc Nn) PK) Rc)
  (kg : V → PK × SK)

/-- The encryption shapes of the initiator's message: the responder's seed `kB` and the coins
`r[true]`. -/
noncomputable abbrev ccaSpot : CCASpot (pNames V Rc Nn) (pFun S kg) :=
  ⟨(), false, true, PSym.kB, (), PSym.r, true⟩

/-- The decryption answer as a message. -/
def decMsg (o : Option (SqMsg (pFun S kg))) : SqMsg (pFun S kg) := o.getD .empty

/-- The side conditions of `cca1` at the initiator's message, with the plaintexts of the two
identities. -/
theorem pa_ccaPos :
    (paProto S kg true false).CCAPos (ccaSpot S kg) PAct.init () (msgI S kg true)
      (msgI S kg false) where
  skr := by simp
  pos a i := by
    cases a <;> simp [paProto, pkA, pkB, CCASpot.SkPos, CCASpot.isSk]
  posL := by simp [msgI, pkA, CCASpot.SkPos, CCASpot.isSk]
  posR := by simp [msgI, pkA, CCASpot.SkPos, CCASpot.isSk]
  dep b j := by
    cases b <;> simp [paProto, msgI, pkA, pkB, CCASpot.hasDec, CCASpot.isSk]

/-- Every instance asks at most two queries with the challenge. -/
theorem pa_qCount (a : PAct) (i : Unit) :
    (ccaSpot S kg).qCount ((paProto S kg true false).cond a i) +
      (ccaSpot S kg).qCount ((paProto S kg true false).out a i) +
      (ccaSpot S kg).qCount (msgI S kg true) + (ccaSpot S kg).qCount (msgI S kg false) + 1 ≤
        2 := by
  cases a <;> simp [paProto, msgI, pkA, pkB, CCASpot.qCount, CCASpot.isSk]

/-- The initiator's message replaced by the challenge encryption of the plaintext of `x` is
the run of the initiator `x`. -/
theorem pa_ccaAt (x : Bool) :
    (paProto S kg true false).ccaAt (ccaSpot S kg) PAct.init () (msgI S kg x) =
      paProto S kg x false := by
  simp only [SqProto.ccaAt, SqProto.withOut, paProto, SqProto.mk.injEq, true_and, and_true]
  funext a i
  cases a <;> simp [Function.update, CCASpot.encT, pkB]

end CPA

/-! ## Anonymity -/

/-- **Anonymity of the initiator of Private Authentication.** The run of the identity `A` and
the run of the identity `A'` are equivalent with bound, at the environment `Z`, the IK-CPA
advantage of `S` against `keyPrivSplit` of the reduction of `Z` through `kpSim`, plus the
IND-CCA advantage of `S` against the split reduction of `cca1_rule`, which asks no decryption. -/
theorem privateAuth_anonymity [DecidableEq (Msg (pNames V Rc Nn) PK)]
    (S : Scheme PK SK (Msg (pNames V Rc Nn) PK) (Msg (pNames V Rc Nn) PK) Rc)
    (kg : V → PK × SK) (hkg : S.keygen = (PMF.uniformFintype V).map kg) :
    Indist (paProto S kg true true).sys (paProto S kg false false).sys fun _ Z =>
      keyPrivAdvantage S (keyPrivSplit .empty ((kpSim S kg).oprot.reduction Z)) +
        indccaAdvantage S (ccaSplit S .empty
          (((paProto S kg true false).ccaOProt (ccaSpot S kg) PAct.init () (msgI S kg true)
            (msgI S kg false) (pkMsg S kg) (decMsg S kg)).reduction Z) (Z.input.rounds * 2)
          ((paProto S kg true false).isQueryBound_ccaReduction (ccaSpot S kg) PAct.init () _ _
            _ _ 2 (pa_qCount S kg) Z)) := by
  obtain ⟨_, hL⟩ := kpSim_deduces S kg true
  obtain ⟨_, hR⟩ := kpSim_deduces S kg false
  have h1 := crypto_rule (kpE S kg) _ _ _ hL hR
  have h2 := cca1_rule (paProto S kg true false) (ccaSpot S kg) PAct.init () _ _
    (pa_ccaPos S kg) S kg hkg (pkMsg S kg) (decMsg S kg) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) 2 (pa_qCount S kg)
  rw [pa_ccaAt, pa_ccaAt] at h2
  have h := h1.trans h2
  intro ζ
  refine DistC.mono (h ζ) fun Z => ?_
  have hc : ∀ (o : KPOrc) (ix : Unit) (ms : Fin o.arity → SqMsg (pFun S kg)),
      (fun x => if wfSlot (SqExt.none (N := pNames V Rc Nn) (F := pFun S kg)) KPOrc.arity
        (Ix := fun _ => Unit) x = none then 1 else 0)
        ((kpRawIface (N := pNames V Rc Nn) (F := pFun S kg)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := pNames V Rc Nn) (F := pFun S kg)) KPOrc.arity
      (⟨o, ix⟩ : (_ : KPOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := pNames V Rc Nn) (F := pFun S kg)) KPOrc.arity
      ((⟨o, ix⟩ : (_ : KPOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  have hk := enckpEquiv_adv (kpSpot S kg) (by simp) (by simp) S kg (pkMsg S kg) (fun _ => rfl)
    (fun _ _ _ => rfl) hkg .empty _ _
    (((kpSim S kg).toRaw SqExt.none).isQueryBoundBy_reduction_zero _ hc Z)
    (by simpa using ((kpSim S kg).toRaw SqExt.none).isQueryBound_reduction_budget Z)
  dsimp only
  rw [SimProto.reduction_toRaw_enc SqExt.none (kpSim S kg) (kpEnc (pkMsg S kg))
    (ansMsg_kpEnc (pkMsg S kg)) Z]
  exact add_le_add hk.le le_rfl

end CatCrypt.Crypto.SquirrelLogic.Examples.PrivateAuth

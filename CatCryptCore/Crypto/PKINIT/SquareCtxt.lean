/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareSlot
public import CatCryptCore.Crypto.PKINIT.SquareGDH
public import CatCryptCore.GameLang.Link
public import CatCryptCore.GameLang.Lib.AEADKeys
public import CatCryptCore.Crypto.OracleAdversaryStateMap

/-!
# PKINIT against the key-exchange functionality: the seals under the slot keys

Facts about the seals of EncASRepPart under the reply keys of the slot worlds, towards the bound
of the advantage between the slot world `pkinitSlotGame A` and the simulated slot world
`pkinitSlotSimGame A` by the ciphertext integrity and the one-time IND-CPA security of the
reply-key AEAD.

**One KDC session per input.** Under RFC 8636 with `ReqInj A`, the input of a key derivation
of a KDC session determines the session: OtherInfo determines the client, the KDC party and the
AS-REQ bytes, the AS-REQ bytes determine the request body, and the request body determines the
session identifier (`kdfIn_kdc_inj`). A KDC session derives its reply key at most once: a
`kdcRecv` at a KDC session that holds an AK leaves the state unchanged (`kdcRecvK_of_ak`).
Together, at most one seal of EncASRepPart is made at each input of the key derivation, and so
under each slot key.

**The linked slot world.** The protocol `pkinitSlotProt A` runs the steps of the slot world with
the reply keys of the slots held in the sessions of a multi-key reply-key AEAD game, and the seals
and openings under them asked as queries; `linkSlotGame A i` is this protocol over the hybrid world
`i` of `ctxtGameLz`, whose sessions `j < i` decrypt ideally. The confounder of a seal is drawn at
the seal (`ctxtGameLz`), as in the slot world, and `accept_ctxtGameLz` relates this game to the
one-time INT-CTXT game `ctxtGame`.

## Main results

* `kdfIn_kdc_inj`: the input of the key derivation of a KDC session determines its session
  identifier, its KDC party and its client.
* `kdcRecvK_of_ak`: a KDC session that holds an AK does not answer again.
* `slotGame_accept_eq_link`: the slot world accepts as the linked slot world over the real
  reply-key AEAD; the proof couples the steps with the relation `SlotLinkRel`, whose part
  `SealInv` states one seal per slot.
* `slot_ctxt_hop`: the advantage between the slot world and the linked slot world with ideal
  decryption at its first `q` sessions is at most the sum of the one-time INT-CTXT advantages of
  the reductions `slotCtxtRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.GameLang.Lib (CtxtQ ctxtOracle ctxtGame ctxtOneRed ctxt_le_otctxt)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD otctxtAdvantage)
open scoped ENNReal

section Inj

variable {S W N Tm M VK SK Sig Sec Ct : Type} (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The input of the key derivation of a KDC session determines the session**: under RFC 8636
with `ReqInj A`, two inputs at AS-REQs of the request bodies of `(sid, c, k)` and
`(sid', c', k')` are equal only when `sid = sid'`, `k = k'` and `c = c'`. -/
theorem kdfIn_kdc_inj (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    {sid sid' : SessionId} {c c' k k' : PartyId} {n1 n1' : N} {a a' rp rp' : M} {σ σ' : Sig}
    {Z Z' : W}
    (h : kdfIn A c k (A.asReq (A.body sid c k n1) a σ) rp Z =
      kdfIn A c' k' (A.asReq (A.body sid' c' k' n1') a' σ') rp' Z') :
    sid = sid' ∧ k = k' ∧ c = c' := by
  simp only [kdfIn, hmode, KInp.mk.injEq, Option.some.injEq] at h
  obtain ⟨hc, hrq⟩ := hinj.otherInfo_inj _ _ _ _ _ _ _ _ h.2
  exact ⟨hinj.body_sid _ _ _ _ _ _ _ _ (hinj.asReq_inj _ _ _ _ _ _ hrq).1,
    hinj.otherInfo_kdc _ _ _ _ _ _ _ _ h.2, hc⟩

end Inj

section Once

variable {S W N Tm M VK SK Sig Sec Ct T : Type} [Fintype S] [Nonempty S]
  [DecidableEq Tm] [DecidableEq M] [Fintype Sec] [Nonempty Sec]
  (κ : CatCrypt.Crypto.AKE.X3DHSquare.KDFOp T (KInp W M) Sec)
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **A KDC session that holds an AK does not answer again**: `kdcRecv` at it refuses and
leaves the state unchanged, so it derives no reply key and seals nothing. -/
theorem kdcRecvK_of_ak (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) (hx : (s.ak x).isSome) :
    kdcRecvK κ A filt s x t n1 n2 X σ = PMF.pure (.rep none, s) := by
  have hn : (s.ak x).isNone = false := by
    cases h : s.ak x <;> simp_all
  unfold kdcRecvK
  split <;> simp [hn]

end Once

/-! ## The linked slot world -/

section Linked

open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp)
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt)
open CatCrypt.Crypto.AKE.TLSSquareGDH (Coupled coupled_pure coupled_same coupled_bind coupled_map)

/-- The key-derivation state of a linked slot world: the table of the key derivation, the
slots as session indices of the reply-key AEAD at their inputs, and the least unused session
index. -/
abbrev LinkT (W M Sec : Type) := List (KInp W M × Sec) × List (KInp W M × ℕ) × ℕ

/-- The queries of the multi-key reply-key AEAD: a session index and a query of one key. -/
abbrev RQ (N Sec Ct : Type) := ℕ × CtxtQ Unit (Sec × N × PartyId) Ct

/-- The answers of the multi-key reply-key AEAD. -/
abbrev RA (N Sec Ct : Type) := Option (Ct ⊕ (Sec × N × PartyId))

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The key derivation of a linked slot world off the slots: sessions derive in the table, and
the adversary queries the table. -/
noncomputable def linkKDF : KDFOp (LinkT W M Sec) (KInp W M) Sec where
  init := ([], [], 0)
  start t _ := PMF.pure t
  derive t _ i := (roAt t.1 i).map fun p => (p.1, p.2, t.2)
  query t i := (roAt t.1 i).map fun p => (p.1, p.2, t.2)

/-- A new slot at the input `i`: the least unused session index. -/
def linkNew (t : LinkT W M Sec) (i : KInp W M) : (Sec ⊕ ℕ) × LinkT W M Sec :=
  (.inr t.2.2, (t.1, (i, t.2.2) :: t.2.1, t.2.2 + 1))

/-- **The key handle of a session in a linked slot world**: in the mode `read`, the session index
of the slot at the input or a key of the table; in the mode `draw`, a new slot; in the mode
`find`, the slot at the input or a new slot. -/
noncomputable def linkDerive (md : SlotMode) (t : LinkT W M Sec) (i : KInp W M) :
    PMF ((Sec ⊕ ℕ) × LinkT W M Sec) :=
  match md with
  | .draw => PMF.pure (linkNew t i)
  | .read => match t.2.1.lookup i with
    | some j => PMF.pure (.inr j, t)
    | none => (roAt t.1 i).map fun p => (.inl p.1, p.2, t.2)
  | .find => match t.2.1.lookup i with
    | some j => PMF.pure (.inr j, t)
    | none => PMF.pure (linkNew t i)

/-- The seal of EncASRepPart `p` under a key handle: under a key of the table, an encryption at a
uniform confounder; under a slot, an encryption query to its session, `none` when refused. -/
noncomputable def linkSeal (h : Sec ⊕ ℕ) (p : Sec × N × PartyId) :
    OracleAdv (RQ N Sec Ct) (RA N Sec Ct) (Option Ct) :=
  match h with
  | .inl k => .rand (A.encDist k p) fun ct => .ret (some ct)
  | .inr j => .query (j, .enc () p) fun r => .ret (match r with
    | some (.inl ct) => some ct
    | _ => none)

/-- The opening of EncASRepPart `ct` under a key handle: under a key of the table, `decPart`;
under a slot, a decryption query to its session. -/
noncomputable def linkOpen (h : Sec ⊕ ℕ) (ct : Ct) :
    OracleAdv (RQ N Sec Ct) (RA N Sec Ct) (Option (Sec × N × PartyId)) :=
  match h with
  | .inl k => .ret (A.decPart k ct)
  | .inr j => .query (j, .dec () ct) fun r => .ret (match r with
    | some (.inr p) => some p
    | _ => none)

/-- The answer of a KDC session after its seal: the AS-REP fields with the sealed EncASRepPart
and the state `s'`, or a refusal with the state `s''` when the seal was refused. -/
def lkdcOut {T : Type} (Y : W) (σk : Sig) (s' s'' : T) :
    Option Ct → OracleAdv (RQ N Sec Ct) (RA N Sec Ct) (POut W N VK SK Sig Sec Ct × T)
  | some ct => .ret (.rep (some (Y, σk, ct)), s')
  | none => .ret (.rep none, s'')

/-- The answer of an accepting KDC session in a linked slot world: `kdcAnswer` with the reply key
a key handle in the mode `md` and the seal by `linkSeal`. -/
noncomputable def lkdcAnswer (md : SlotMode) (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    OracleAdv (RQ N Sec Ct) (RA N Sec Ct)
      (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) :=
  .rand (ltKAt A { s with cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) }
    x.2) fun l => .rand (PMF.uniformFintype S) fun y =>
    .rand (A.sigK.sign l.1.2 (A.dhKeyInfo (A.pub y) n2)) fun σk =>
      .rand (linkDerive md l.2.ro (kdfIn A r.peer x.2
        (A.asReq (A.body x.1 r.peer x.2 n1)
          (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ)
        (A.asRep (A.dhKeyInfo (A.pub y) n2) σk) (A.dh y X))) fun rk =>
        .rand (PMF.uniformFintype Sec) fun a =>
          (linkSeal A rk.1 (a, n1, x.2)).bind (lkdcOut (A.pub y) σk
            (setKeyAK (signedK l.2 x.2 (A.dhKeyInfo (A.pub y) n2)) x a rk.2)
            { l.2 with ro := rk.2 })

/-- `kdcRecv` in a linked slot world: `kdcRecvK` with the answer `lkdcAnswer`. -/
noncomputable def lkdcRecv (md : SlotMode) (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    OracleAdv (RQ N Sec Ct) (RA N Sec Ct)
      (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.ak x).isNone then
      .rand (kdcCheck A true s x r t n1 n2 X σ) fun c => .rand (ltKAt A c.2 x.2) fun lk =>
        if c.1 then lkdcAnswer A md lk.2 x r t n1 n2 X σ else .ret (.rep none, lk.2)
    else .ret (.rep none, s)
  | none => .ret (.rep none, s)

/-- The completion of a client session `x` on an opened EncASRepPart: it accepts the AK when the
plaintext carries its nonce `n1` and its peer, with the key-derivation state `ro`. -/
def lcliOut {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (ro : T) (n1 : N)
    (peer : PartyId) : Option (Sec × N × PartyId) →
      POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T
  | some (a, n1', sn) =>
    if n1' = n1 ∧ sn = peer then (.done true, setKeyAK s x a ro)
    else (.done false, { s with ro := ro })
  | none => (.done false, { s with ro := ro })

/-- `cliRecv` in a linked slot world: `cliRecvK` with the reply key a key handle in the mode
`md` and the opening by `linkOpen`. -/
noncomputable def lcliRecv (md : SlotMode) (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (Y : W) (σ : Sig) (ct : Ct) :
    OracleAdv (RQ N Sec Ct) (RA N Sec Ct)
      (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) :=
  match s.st.recs x, s.cli x with
  | some r, some (xs, n1, n2, rq) =>
    if r.role = .initiator ∧ r.key.isNone then
      .rand (ltKAt A s r.peer) fun l =>
        if A.sigK.verify l.1.1 (A.dhKeyInfo Y n2) σ ∧
            (l.2.st.corrupt r.peer || decide (A.dhKeyInfo Y n2 ∈ l.2.logK r.peer)) then
          .rand (linkDerive md l.2.ro (kdfIn A x.2 r.peer rq (A.asRep (A.dhKeyInfo Y n2) σ)
            (A.dh xs Y))) fun rk => (linkOpen A rk.1 ct).bind fun o =>
              .ret (lcliOut l.2 x rk.2 n1 r.peer o)
        else .ret (.done false, l.2)
    else .ret (.done false, s)
  | _, _ => .ret (.done false, s)

/-- A step of the adversary port of a linked slot world. -/
noncomputable def linkAdv (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) :
    PEv W N Tm M Sig Ct → OracleAdv (RQ N Sec Ct) (RA N Sec Ct)
      (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
  | .kdcRecv sid pid t n1 n2 X σ =>
    lkdcRecv A (slotMode (Ct := Ct) s (.kdcRecv sid pid t n1 n2 X σ)) s (sid, pid) t n1 n2 X σ
  | .cliRecv sid pid Y σ ct =>
    lcliRecv A (slotMode (Sig := Sig) s (.cliRecv sid pid Y σ ct)) s (sid, pid) Y σ ct
  | e => .rand (realAdvK linkKDF A true s e) .ret

/-- **The protocol of the slot world over the reply-key AEAD**: the steps of the slot world with
the reply keys of the slots in the sessions of a multi-key AEAD game, the seals and openings
under them as queries. -/
noncomputable def pkinitSlotProt :
    OProt (PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (POEv W N Tm M Sig Ct)
      (POOut W N VK SK Sig Sec Ct) (RQ N Sec Ct) (RA N Sec Ct) where
  init := pInitK linkKDF
  step s
    | .inl h => .rand (realHonK linkKDF s h) fun p => .ret (p.2, .inl p.1)
    | .inr e => (linkAdv A s e).bind fun p => .ret (p.2, .inr p.1)

variable [DecidableEq Ct]

/-- The one-time INT-CTXT game of the reply-key AEAD with the confounder drawn at the seal. -/
noncomputable def replyLz (ideal : Bool) :
    KeyedGame (CtxtQ Unit (Sec × N × PartyId) Ct) (Option (Ct ⊕ (Sec × N × PartyId))) :=
  ctxtGameLz A.replyAEAD (fun k _ ct => A.decPart k ct) ideal

/-- **The linked slot world at the hybrid `i`**: the protocol `pkinitSlotProt A` over the
multi-key reply-key AEAD whose sessions `j < i` decrypt ideally. -/
noncomputable def linkSlotGame (i : ℕ) :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  (KeyedGame.hybGame (replyLz A false) (replyLz A true) i).over (pkinitSlotProt A)

/-! ### The relation of the slot world with the linked slot world -/

/-- The states of the sessions of the multi-key reply-key AEAD. -/
abbrev LSess := KeyedGame.SessSt (replyLz A false) (replyLz A true)

variable [Inhabited Sec]

/-- The key of the session `j`, once drawn. -/
def sessKey (m : ℕ → LSess A) (j : ℕ) : Sec :=
  match (m j).1 with
  | some (k, _) => k
  | none => default

/-- **The relation of the key-derivation states**: equal tables; the slots of the slot world are
the slots of the linked world at the keys of their sessions; the session indices of the slots
are the indices below the counter, most recent first; the sessions below the counter have
drawn their keys in the real game, the others are untouched. -/
def LinkRel (m : ℕ → LSess A) (t : SlotT W M Sec) (u : LinkT W M Sec) : Prop :=
  t.1 = u.1 ∧ t.2 = u.2.1.map (fun e => (e.1, sessKey A m e.2)) ∧
    u.2.1.map Prod.snd = (List.range u.2.2).reverse ∧
    (∀ j, j < u.2.2 → (m j).1.isSome ∧ (m j).2 = none) ∧ ∀ j, u.2.2 ≤ j → m j = (none, none)

/-- **At most one seal per slot**: a session of the reply-key AEAD that sealed belongs to a slot
whose input is the input of a KDC session that holds an AK. -/
def SealInv (m : ℕ → LSess A) (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) : Prop :=
  ∀ j k p, (m j).1 = some (k, some p) → ∀ i, (i, j) ∈ u.ro.2.1 →
    ∃ (sid : SessionId) (kk c : PartyId) (n1 : N) (a : M) (σ : Sig) (rp : M) (Z : W),
      i = kdfIn A c kk (A.asReq (A.body sid c kk n1) a σ) rp Z ∧ (u.ak (sid, kk)).isSome

/-- The relation of a state of the slot world with a state of the linked slot world. -/
def SlotLinkRel (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × (ℕ → LSess A)) : Prop :=
  s.skel = v.1.skel ∧ LinkRel A v.2 s.ro v.1.ro ∧ SealInv A v.2 v.1

omit [Inhabited Sec] in
/-- The oracle of a linked slot world runs the step of `pkinitSlotProt A` against the sessions of
the reply-key AEAD. -/
theorem linkSlotGame_oracle (i : ℕ) (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) ×
    (ℕ → LSess A)) (e : POEv W N Tm M Sig Ct) :
    (linkSlotGame A i).oracle () v e =
      (OracleAdv.run (KeyedGame.multiOracle (KeyedGame.hybOrc (replyLz A false) (replyLz A true)
        i)) ((pkinitSlotProt A).step v.1 e) v.2).map fun x => (x.1.2, (x.1.1, x.2)) := by
  simp only [linkSlotGame, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  simp only [PMF.pure_map, Function.comp_def]
  rfl

/-- Whether an event of the adversary port derives a reply key. -/
def derivEv : PEv W N Tm M Sig Ct → Bool
  | .kdcRecv .. => true
  | .cliRecv .. => true
  | _ => false

/-- The key derivation of a linked slot world seen from the slot world at the sessions `m`:
a session reads the key of the session of its slot or derives in the table. -/
noncomputable def linkKDFm (m : ℕ → LSess A) : KDFOp (LinkT W M Sec) (KInp W M) Sec where
  init := ([], [], 0)
  start t _ := PMF.pure t
  derive t _ i := match t.2.1.lookup i with
    | some j => PMF.pure (sessKey A m j, t)
    | none => (roAt t.1 i).map fun p => (p.1, p.2, t.2)
  query t i := (roAt t.1 i).map fun p => (p.1, p.2, t.2)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct]
  [Inhabited Sec] in
/-- The lookup in a list with its values mapped. -/
theorem lookup_map_snd {α β γ : Type} [DecidableEq α] (f : β → γ) (l : List (α × β)) (i : α) :
    (l.map fun e => (e.1, f e.2)).lookup i = (l.lookup i).map f := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : i = a
    · subst h
      simp [List.lookup]
    · simp [List.lookup, ih]
      grind

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] in
/-- The slotted key derivation in the mode `read` and `linkKDFm` are coupled on related
states. -/
theorem slot_linkm_derive_coupled (m : ℕ → LSess A) :
    DeriveCoupled (LinkRel A m) (fun _ _ => False) (slotKDF (W := W) (M := M) (Sec := Sec) .read)
      (linkKDFm A m) := by
  intro t u x i hr
  obtain ⟨h1, h2, h3⟩ := hr
  change Coupled (slotDerive t i) _ _
  simp only [slotDerive, linkKDFm, h2, lookup_map_snd, h1]
  rcases u.2.1.lookup i with _ | j
  · refine coupled_map _ _ ((coupled_same _).mono fun a b hab => ?_)
    subst hab
    exact Or.inr ⟨rfl, rfl, rfl, h3⟩
  · exact coupled_pure (Or.inr ⟨rfl, h1, h2, h3⟩)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] in
/-- The queries of the slotted key derivation and of `linkKDFm` are coupled on related
states. -/
theorem slot_linkm_query_coupled (m : ℕ → LSess A) :
    QueryCoupled (LinkRel A m) (fun _ _ => False) (slotKDF (W := W) (M := M) (Sec := Sec) .read)
      (linkKDFm A m) := by
  intro t u i hr
  obtain ⟨h1, h2, h3⟩ := hr
  change Coupled ((roAt t.1 i).map _) ((roAt u.1 i).map _) _
  rw [h1]
  refine coupled_map _ _ ((coupled_same _).mono fun a b hab => ?_)
  subst hab
  exact Or.inr ⟨rfl, rfl, h2, h3⟩

omit [DecidableEq Ct] [Inhabited Sec] in
/-- Off the derivation events, the linked step is the step of the protocol at `linkKDF`. -/
theorem linkAdv_of_not_deriv (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (e : PEv W N Tm M Sig Ct) (he : derivEv e = false) :
    linkAdv A s e = .rand (realAdvK linkKDF A true s e) .ret := by
  cases e <;> first | rfl | simp [derivEv] at he

/-- Off the derivation events, a step at `linkKDF` is a step at `linkKDFm`, and it keeps the
AKs and the slots. -/
theorem realAdvK_link_of_not_deriv (m : ℕ → LSess A)
    (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (e : PEv W N Tm M Sig Ct)
    (he : derivEv e = false) :
    realAdvK linkKDF A true s e = realAdvK (linkKDFm A m) A true s e ∧
      ∀ z ∈ (realAdvK linkKDF A true s e).support, z.2.ak = s.ak ∧ z.2.ro.2 = s.ro.2 := by
  refine ⟨by cases e <;> first | rfl | simp [derivEv] at he, fun z hz => ?_⟩
  cases e with
  | idle => simp_all [realAdvK]
  | poll => simp_all [realAdvK]
  | pubC pid =>
    simp only [realAdvK, PMF.support_map, Set.mem_image] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    rw [(ltCAt_support A s pid l hl).1]
    exact ⟨rfl, rfl⟩
  | pubK pid =>
    simp only [realAdvK, PMF.support_map, Set.mem_image] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    rw [(ltKAt_support A s pid l hl).1]
    exact ⟨rfl, rfl⟩
  | corrupt pid =>
    simp only [realAdvK, corruptK] at hz
    split_ifs at hz
    · simp_all
    · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨c, hc, k, hk, rfl⟩ := hz
      obtain ⟨hc2, -⟩ := ltCAt_support A s pid c hc
      obtain ⟨hk2, -⟩ := ltKAt_support A c.2 pid k hk
      simp only [hk2, hc2, modK, modC]
      grind
  | asReq sid pid t =>
    simp only [realAdvK, asReqStep] at hz
    split at hz
    · split_ifs at hz
      · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hz
        obtain ⟨l, hl, xs, -, n1, -, n2, -, σ, -, rfl⟩ := hz
        obtain ⟨hl2, -⟩ := ltCAt_support A s pid l hl
        simp only [hl2, modC]
        grind
      · simp_all
    · simp_all
  | kdcRecv => simp [derivEv] at he
  | cliRecv => simp [derivEv] at he
  | kdf i =>
    simp only [realAdvK, linkKDF, PMF.map_comp, PMF.support_map, Set.mem_image] at hz
    obtain ⟨p, -, rfl⟩ := hz
    exact ⟨rfl, rfl⟩

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- `SealInv` depends on the AKs and the slots only. -/
theorem sealInv_congr {m : ℕ → LSess A} {u u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    (h : SealInv A m u) (hak : u'.ak = u.ak) (hro : u'.ro.2.1 = u.ro.2.1) : SealInv A m u' := by
  intro j k p hj i hi
  rw [hro] at hi
  rw [hak]
  exact h j k p hj i hi

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct]
  [Inhabited Sec] in
/-- An entry found by `lookup` is in the list. -/
theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α] {l : List (α × β)} {i : α} {j : β}
    (h : l.lookup i = some j) : (i, j) ∈ l := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases hi : i = a
    · subst hi
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp only [List.lookup] at h
      exact List.mem_cons_of_mem _ (ih (by grind))

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct]
  [Inhabited Sec] in
/-- The session indices of the slots are below the counter. -/
theorem slot_idx_lt {l : List (KInp W M × ℕ)} {n : ℕ} (h : l.map Prod.snd = (List.range n).reverse)
    {i : KInp W M} {j : ℕ} (hij : (i, j) ∈ l) : j < n := by
  have : j ∈ l.map Prod.snd := List.mem_map.2 ⟨_, hij, rfl⟩
  rw [h, List.mem_reverse, List.mem_range] at this
  exact this

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct]
  [Inhabited Sec] in
/-- A session index belongs to at most one slot. -/
theorem slot_idx_unique {l : List (KInp W M × ℕ)} {n : ℕ}
    (h : l.map Prod.snd = (List.range n).reverse) {i i' : KInp W M} {j : ℕ} (hij : (i, j) ∈ l)
    (hij' : (i', j) ∈ l) : i = i' := by
  have hnd : (l.map Prod.snd).Nodup := by
    rw [h]
    exact List.nodup_reverse.2 List.nodup_range
  have := List.inj_on_of_nodup_map hnd hij hij' rfl
  simpa using this

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] in
/-- The keys of the sessions of the slots do not change when a session outside them changes. -/
theorem map_sessKey_update {l : List (KInp W M × ℕ)} {n : ℕ}
    (h : l.map Prod.snd = (List.range n).reverse) (m : ℕ → LSess A) (z : LSess A) :
    l.map (fun e => (e.1, sessKey A (Function.update m n z) e.2)) =
      l.map (fun e => (e.1, sessKey A m e.2)) := by
  refine List.map_congr_left fun e he => ?_
  have := slot_idx_lt h (i := e.1) (j := e.2) he
  simp [sessKey, Function.update_of_ne this.ne]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- `SealInv` is kept when the AKs grow and the slots and sessions stay. -/
theorem sealInv_mono {m : ℕ → LSess A} {u u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    (h : SealInv A m u) (hak : ∀ y, (u.ak y).isSome → (u'.ak y).isSome)
    (hro : u'.ro.2.1 = u.ro.2.1) : SealInv A m u' := by
  intro j k p hj i hi
  rw [hro] at hi
  obtain ⟨sid, kk, c, n1, a, σ, rp, Z, hi', hs⟩ := h j k p hj i hi
  exact ⟨sid, kk, c, n1, a, σ, rp, Z, hi', hak _ hs⟩

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct]
  [Inhabited Sec] in
/-- `setKeyAK` and `signedK` keep every AK and add the AK of `x`. -/
theorem ak_setKeyAK_signedK {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (D : M)
    (x : Inst) (a : Sec) (r : T) (y : Inst) (h : (s.ak y).isSome) :
    ((setKeyAK (signedK s p D) x a r).ak y).isSome := by
  simp only [setKeyAK, signedK]
  by_cases hy : y = x
  · subst hy
    simp
  · simpa [Function.update_of_ne hy] using h

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- **`SealInv` after a seal** of the session `j` by the KDC session `x` at the input of its
slots. -/
theorem sealInv_seal {m : ℕ → LSess A} {u u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {j : ℕ} {x : Inst} {c : PartyId} {n1 : N} {a₀ : M} {σ₀ : Sig} {rp : M} {Z : W}
    (z : LSess A) (h : SealInv A m u) (hmono : ∀ y, (u.ak y).isSome → (u'.ak y).isSome)
    (hx : (u'.ak x).isSome)
    (hold : ∀ i' j', j' ≠ j → (i', j') ∈ u'.ro.2.1 → (i', j') ∈ u.ro.2.1)
    (huniq : ∀ i', (i', j) ∈ u'.ro.2.1 →
      i' = kdfIn A c x.2 (A.asReq (A.body x.1 c x.2 n1) a₀ σ₀) rp Z) :
    SealInv A (Function.update m j z) u' := by
  intro j' k p hj' i hi
  by_cases hjj : j' = j
  · subst hjj
    exact ⟨x.1, x.2, c, n1, a₀, σ₀, rp, Z, huniq i hi, hx⟩
  · rw [Function.update_of_ne hjj] at hj'
    obtain ⟨sid, kk, c', n1', a', σ', rp', Z', hi', hs⟩ := h j' k p hj' i (hold i j' hjj hi)
    exact ⟨sid, kk, c', n1', a', σ', rp', Z', hi', hmono _ hs⟩

/-- The oracle of the sessions of the real reply-key AEAD. -/
noncomputable abbrev realOrc :=
  KeyedGame.multiOracle (KeyedGame.hybOrc (replyLz A false) (replyLz A true) 0)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- An encryption query to a session that holds a key and sealed nothing. -/
theorem realOrc_enc_keyed (m : ℕ → LSess A) (j : ℕ) (k : Sec)
    (hmj : m j = (some (k, none), none)) (p : Sec × N × PartyId) :
    realOrc A m (j, .enc () p) = (PMF.uniformFintype A.Conf).map fun cf =>
      ((some (Sum.inl (A.encPart k cf p)) : RA N Sec Ct),
        Function.update m j (some (k, some ((), p, A.encPart k cf p)), none)) := by
  simp only [realOrc, KeyedGame.multiOracle, KeyedGame.hybOrc, Nat.not_lt_zero, ite_false,
    KeyedGame.realSess, hmj, KeyedGame.lazyOracle, replyLz, ctxtGameLz, ctxtOracleLz,
    PMF.map_comp]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- An encryption query to a session that holds no key. -/
theorem realOrc_enc_fresh (m : ℕ → LSess A) (j : ℕ) (hmj : m j = (none, none))
    (p : Sec × N × PartyId) :
    realOrc A m (j, .enc () p) = (PMF.uniformFintype Sec).bind fun k =>
      (PMF.uniformFintype A.Conf).map fun cf =>
        ((some (Sum.inl (A.encPart k cf p)) : RA N Sec Ct),
          Function.update m j (some (k, some ((), p, A.encPart k cf p)), none)) := by
  simp only [realOrc, KeyedGame.multiOracle, KeyedGame.hybOrc, Nat.not_lt_zero, ite_false,
    KeyedGame.realSess, hmj, KeyedGame.lazyOracle, replyLz, ctxtGameLz, ctxtOracleLz,
    PMF.map_comp, PMF.map_bind]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- A decryption query to a session that holds a key. -/
theorem realOrc_dec_keyed (m : ℕ → LSess A) (j : ℕ) (k : Sec)
    (st : Option (Unit × (Sec × N × PartyId) × Ct)) (hmj : m j = (some (k, st), none))
    (ct : Ct) :
    realOrc A m (j, .dec () ct) = PMF.pure ((A.decPart k ct).map .inr, m) := by
  simp only [realOrc, KeyedGame.multiOracle, KeyedGame.hybOrc, Nat.not_lt_zero,
    KeyedGame.realSess, hmj, KeyedGame.lazyOracle, replyLz, ctxtGameLz, ctxtOracleLz,
    PMF.pure_map, Bool.false_eq_true, ↓reduceIte]
  have h := Function.update_eq_self j m
  rw [hmj] at h
  exact congrArg (fun z => PMF.pure (Option.map Sum.inr (A.decPart k ct), z)) h

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- A decryption query to a session that holds no key. -/
theorem realOrc_dec_fresh (m : ℕ → LSess A) (j : ℕ) (hmj : m j = (none, none)) (ct : Ct) :
    realOrc A m (j, .dec () ct) = (PMF.uniformFintype Sec).map fun k =>
      ((A.decPart k ct).map .inr, Function.update m j (some (k, none), none)) := by
  simp only [realOrc, KeyedGame.multiOracle, KeyedGame.hybOrc, Nat.not_lt_zero,
    KeyedGame.realSess, hmj, KeyedGame.lazyOracle, replyLz, ctxtGameLz, ctxtOracleLz,
    PMF.pure_map, PMF.map_bind, Bool.false_eq_true, ↓reduceIte]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] in
/-- **The seal of a KDC session** in the slot world and in the linked slot world, in the mode
`read` or `draw`, are coupled with equal answers and related states. -/
theorem kdc_seal_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (l : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (l₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A l (l₂, m)) (x : Inst) (hak : (l₂.ak x).isNone)
    (c : PartyId) (n1 : N) (a₀ : M) (σ₀ : Sig) (rp : M) (Z : W) (Y : W) (σk : Sig) (D : M)
    (md : SlotMode) (hmd : md ≠ .find) :
    Coupled
      (((slotKDF md).derive l.ro x (kdfIn A c x.2 (A.asReq (A.body x.1 c x.2 n1) a₀ σ₀) rp Z)).bind
        fun rk => (PMF.uniformFintype Sec).bind fun a => (A.encDist rk.1 (a, n1, x.2)).map
          fun ct => ((POut.rep (some (Y, σk, ct)) : POut W N VK SK Sig Sec Ct),
            setKeyAK (signedK l x.2 D) x a rk.2))
      ((linkDerive md l₂.ro (kdfIn A c x.2 (A.asReq (A.body x.1 c x.2 n1) a₀ σ₀) rp Z)).bind
        fun rk => (PMF.uniformFintype Sec).bind fun a => OracleAdv.run (realOrc A)
          ((linkSeal A rk.1 (a, n1, x.2)).bind (lkdcOut Y σk
            (setKeyAK (signedK l₂ x.2 D) x a rk.2) { l₂ with ro := rk.2 })) m)
      fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ SlotLinkRel A z₁.2 (z₂.1.2, z₂.2) := by
  obtain ⟨hsk, ⟨h1, h2, h3, h4, h5⟩, hseal⟩ := hv
  cases md with
  | find => exact absurd rfl hmd
  | draw =>
    set i := kdfIn A c x.2 (A.asReq (A.body x.1 c x.2 n1) a₀ σ₀) rp Z with hi
    dsimp only at hsk hseal h1 h2 h3 h4 h5
    simp only [slotKDF, slotDraw, linkDerive, linkNew, PMF.pure_bind, PMF.bind_map,
      Function.comp_def]
    rw [PMF.bind_comm]
    refine coupled_bind (coupled_same _) fun a a' ha => ?_
    subst ha
    have hmj : m l₂.ro.2.2 = (none, none) := h5 _ le_rfl
    simp only [linkSeal, OracleAdv.bind, OracleAdv.run_query]
    rw [realOrc_enc_fresh A m _ hmj]
    simp only [PMF.bind_bind, PMF.bind_map, PkinitAlg.encDist, PMF.map_comp, Function.comp_def,
      lkdcOut, OracleAdv.run_ret]
    refine coupled_bind (coupled_same _) fun k k' hk => ?_
    subst hk
    rw [← PMF.bind_pure_comp]
    refine coupled_bind (coupled_same _) fun cf cf' hcf => coupled_pure ?_
    subst hcf
    dsimp only
    have hlt : ∀ i' j', (i', j') ∈ l₂.ro.2.1 → j' < l₂.ro.2.2 := fun i' j' h =>
      slot_idx_lt h3 h
    refine ⟨rfl, ?_, ⟨h1, ?_, ?_, fun j' hj' => ?_, fun j' hj' => ?_⟩, ?_⟩
    · rw [skel_setKeyAK, skel_setKeyAK, skel_signedK, skel_signedK, hsk]
    · change (i, k) :: l.ro.2 = (i, sessKey A _ l₂.ro.2.2) :: _
      rw [map_sessKey_update A h3, ← h2]
      simp [sessKey]
    · change l₂.ro.2.2 :: l₂.ro.2.1.map Prod.snd = (List.range (l₂.ro.2.2 + 1)).reverse
      rw [h3, List.range_succ, List.reverse_append]
      rfl
    · by_cases he : j' = l₂.ro.2.2
      · subst he
        simp
      · have hj'' : j' < l₂.ro.2.2 := by
          change j' < l₂.ro.2.2 + 1 at hj'
          omega
        simpa [Function.update_of_ne he] using h4 j' hj''
    · have hne : j' ≠ l₂.ro.2.2 := by
        change l₂.ro.2.2 + 1 ≤ j' at hj'
        omega
      simp only [Function.update_of_ne hne]
      exact h5 j' (by change l₂.ro.2.2 + 1 ≤ j' at hj'; omega)
    · refine sealInv_seal A (x := x) (c := c) (n1 := n1) (a₀ := a₀) (σ₀ := σ₀) (rp := rp)
        (Z := Z) _ hseal (ak_setKeyAK_signedK _ _ _ _ _ _) (by simp [setKeyAK])
        (fun i' j' hne h => ?_) fun i' hi' => ?_
      · change (i', j') ∈ (i, l₂.ro.2.2) :: l₂.ro.2.1 at h
        rcases List.mem_cons.1 h with h | h
        · exact absurd (Prod.ext_iff.1 h).2 hne
        · exact h
      · change (i', l₂.ro.2.2) ∈ (i, l₂.ro.2.2) :: l₂.ro.2.1 at hi'
        rcases List.mem_cons.1 hi' with h | h
        · exact (Prod.ext_iff.1 h).1.trans hi
        · exact absurd (hlt _ _ h) (lt_irrefl _)
  | read =>
    set i := kdfIn A c x.2 (A.asReq (A.body x.1 c x.2 n1) a₀ σ₀) rp Z with hi
    simp only [slotKDF, slotDerive, linkDerive, h2, lookup_map_snd]
    rcases hl : l₂.ro.2.1.lookup i with _ | j
    · simp only [Option.map_none, h1, PMF.bind_map]
      refine coupled_bind (coupled_same _) fun p p' hp => ?_
      subst hp
      refine coupled_bind (coupled_same _) fun a a' ha => ?_
      subst ha
      simp only [linkSeal, OracleAdv.bind, lkdcOut, OracleAdv.run_rand, OracleAdv.run_ret]
      rw [← PMF.bind_pure_comp]
      refine coupled_bind (coupled_same _) fun ct ct' hct => coupled_pure ?_
      subst hct
      dsimp only at hsk ⊢
      refine ⟨rfl, ?_, ⟨rfl, rfl, h3, h4, h5⟩, ?_⟩
      · rw [skel_setKeyAK, skel_setKeyAK, skel_signedK, skel_signedK, hsk]
      · exact sealInv_mono A hseal (ak_setKeyAK_signedK _ _ _ _ _ _) rfl
    · dsimp only at hsk hseal h1 h2 h3 h4 h5
      have hmem := mem_of_lookup_eq_some hl
      have hj := slot_idx_lt h3 hmem
      obtain ⟨hk, hn⟩ := h4 j hj
      obtain ⟨⟨k, st⟩, hkst⟩ := Option.isSome_iff_exists.1 hk
      have hkey : sessKey A m j = k := by
        simp only [sessKey, hkst]
        rfl
      cases st with
      | some p =>
        exfalso
        obtain ⟨sid, kk, c', n1', a', σ', rp', Z', hii, hs⟩ := hseal j k p hkst i hmem
        obtain ⟨hsid, hkk, -⟩ := kdfIn_kdc_inj A hmode hinj (hi.symm.trans hii)
        have hx : x = (sid, kk) := Prod.ext hsid hkk
        subst hx
        simp_all
      | none =>
        simp only [Option.map_some, hkey, PMF.pure_bind]
        refine coupled_bind (coupled_same _) fun a a' ha => ?_
        subst ha
        have hmj : m j = (some (k, none), none) := Prod.ext hkst hn
        simp only [linkSeal, OracleAdv.bind, OracleAdv.run_query]
        rw [realOrc_enc_keyed A m j k hmj]
        simp only [PMF.bind_map, PkinitAlg.encDist, PMF.map_comp, Function.comp_def, lkdcOut,
          OracleAdv.run_ret]
        rw [← PMF.bind_pure_comp]
        refine coupled_bind (coupled_same _) fun cf cf' hcf => coupled_pure ?_
        subst hcf
        have hsk' : ∀ e, sessKey A (Function.update m j
            (some (k, some ((), (a, n1, x.2), A.encPart k cf (a, n1, x.2))), none)) e =
              sessKey A m e := by
          intro e
          by_cases he : e = j
          · subst he
            simp only [sessKey, Function.update_self, hkst]
            rfl
          · simp only [sessKey, Function.update_of_ne he]
        dsimp only
        refine ⟨rfl, ?_, ⟨h1, ?_, h3, fun j' hj' => ?_, fun j' hj' => ?_⟩, ?_⟩
        · rw [skel_setKeyAK, skel_setKeyAK, skel_signedK, skel_signedK, hsk]
        · simp only [hsk']
          exact h2
        · by_cases he : j' = j
          · subst he
            simp
          · simpa [Function.update_of_ne he] using h4 j' hj'
        · have hne : j' ≠ j := by
            change l₂.ro.2.2 ≤ j' at hj'
            omega
          simp only [Function.update_of_ne hne]
          exact h5 j' hj'
        · refine sealInv_seal A (x := x) (c := c) (n1 := n1) (a₀ := a₀) (σ₀ := σ₀) (rp := rp)
            (Z := Z) _ hseal (ak_setKeyAK_signedK _ _ _ _ _ _) (by simp [setKeyAK])
            (fun i' j' _ h => h) fun i' hi' => ?_
          exact (slot_idx_unique h3 hi' hmem).trans hi

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] in
open CatCrypt.Crypto.PKINIT (coupled_of_nat) in
/-- `ltKAt` in the slot world and in the linked slot world are coupled with equal answers and
related states, and keeps the AKs. -/
theorem ltKAt_link_coupled (l : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (l₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A l (l₂, m)) (p : PartyId) :
    Coupled (ltKAt A l p) (ltKAt A l₂ p)
      fun z z₂ => z.1 = z₂.1 ∧ SlotLinkRel A z.2 (z₂.2, m) ∧ z₂.2.ak = l₂.ak := by
  obtain ⟨hsk, hr, hseal⟩ := hv
  refine (coupled_and_right (fun z₂ => z₂.2.ak = l₂.ak ∧ z₂.2.ro = l₂.ro)
    (coupled_of_nat (ltKAt_nat A l p) (by rw [ltKAt_nat A l₂ p, ← hsk])) ?_).mono ?_
  · intro z hz
    rw [(ltKAt_support A l₂ p z hz).1]
    exact ⟨rfl, rfl⟩
  · rintro z z₂ ⟨⟨h1, h2, h3, -⟩, hak, hro⟩
    refine ⟨h1, ⟨h2, ?_, sealInv_mono A hseal (fun y hy => by rwa [hak]) (by rw [hro])⟩, hak⟩
    rw [h3, hro]
    exact hr

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W] in
open CatCrypt.Crypto.PKINIT (coupled_of_nat) in
/-- `kdcCheck` in the slot world and in the linked slot world are coupled with equal answers and
related states, and keeps the AKs. -/
theorem kdcCheck_link_coupled (l : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (l₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A l (l₂, m)) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W)
    (σ : Sig) :
    Coupled (kdcCheck A true l x r t n1 n2 X σ) (kdcCheck A true l₂ x r t n1 n2 X σ)
      fun z z₂ => z.1 = z₂.1 ∧ SlotLinkRel A z.2 (z₂.2, m) ∧ z₂.2.ak = l₂.ak := by
  obtain ⟨hsk, hr, hseal⟩ := hv
  refine (coupled_and_right (fun z₂ => z₂.2.ak = l₂.ak ∧ z₂.2.ro = l₂.ro)
    (coupled_of_nat (kdcCheck_nat A true l x r t n1 n2 X σ)
      (by rw [kdcCheck_nat A true l₂, ← hsk])) ?_).mono ?_
  · intro z hz
    simp only [kdcCheck, PMF.support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [(ltCAt_support A l₂ r.peer w hw).1]
    exact ⟨rfl, rfl⟩
  · rintro z z₂ ⟨⟨h1, h2, h3, -⟩, hak, hro⟩
    refine ⟨h1, ⟨h2, ?_, sealInv_mono A hseal (fun y hy => by rwa [hak]) (by rw [hro])⟩, hak⟩
    rw [h3, hro]
    exact hr

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] [DecidableEq M]
  [DecidableEq W] in
/-- The completions of a client session at related states are related. -/
theorem lcliOut_rel (l : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (l₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A) (ro : SlotT W M Sec)
    (ro₂ : LinkT W M Sec) (hv : SlotLinkRel A { l with ro := ro } ({ l₂ with ro := ro₂ }, m))
    (x : Inst) (n1 : N) (peer : PartyId) (o : Option (Sec × N × PartyId)) :
    (lcliOut (Sig := Sig) (Ct := Ct) l x ro n1 peer o).1 =
        (lcliOut (Sig := Sig) (Ct := Ct) l₂ x ro₂ n1 peer o).1 ∧
      SlotLinkRel A (lcliOut (Sig := Sig) (Ct := Ct) l x ro n1 peer o).2
        ((lcliOut (Sig := Sig) (Ct := Ct) l₂ x ro₂ n1 peer o).2, m) := by
  obtain ⟨hsk, hr, hseal⟩ := hv
  rcases o with _ | ⟨a, n1', sn⟩
  · exact ⟨rfl, hsk, hr, hseal⟩
  · simp only [lcliOut]
    split_ifs
    · refine ⟨rfl, ?_, hr, sealInv_mono A hseal (fun y hy => ?_) rfl⟩
      · have h := congrArg (fun q : PRStT S W N Tm M VK SK Sec Unit => setKeyAK q x a ()) hsk
        exact h
      · simp only [setKeyAK]
        by_cases hyx : y = x
        · subst hyx
          simp
        · simpa [Function.update_of_ne hyx] using hy
    · exact ⟨rfl, hsk, hr, hseal⟩

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Inhabited Sec] in
/-- `SealInv` after a new slot whose session holds a key and sealed nothing. -/
theorem sealInv_fresh {m : ℕ → LSess A} {u u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {j : ℕ} (k : Sec) (h : SealInv A m u) (hak : u'.ak = u.ak)
    (hold : ∀ i' j', j' ≠ j → (i', j') ∈ u'.ro.2.1 → (i', j') ∈ u.ro.2.1) :
    SealInv A (Function.update m j (some (k, none), none)) u' := by
  intro j' k' p hj' i hi
  by_cases hjj : j' = j
  · subst hjj
    simp only [Function.update_self] at hj'
    cases hj'
  · rw [Function.update_of_ne hjj] at hj'
    rw [hak]
    exact h j' k' p hj' i (hold i j' hjj hi)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] in
/-- **The opening of a client session** in the slot world and in the linked slot world, in the
mode `read` or `find`, are coupled with equal answers and related states. -/
theorem cli_open_coupled (l : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (l₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A l (l₂, m)) (x : Inst) (i : KInp W M) (n1 : N) (peer : PartyId)
    (ct : Ct) (md : SlotMode) (hmd : md ≠ .draw) :
    Coupled
      (((slotKDF md).derive l.ro x i).map fun rk =>
        lcliOut (Sig := Sig) (Ct := Ct) l x rk.2 n1 peer (A.decPart rk.1 ct))
      ((linkDerive md l₂.ro i).bind fun rk => OracleAdv.run (realOrc A)
        ((linkOpen A rk.1 ct).bind fun o =>
          .ret (lcliOut (Sig := Sig) (Ct := Ct) l₂ x rk.2 n1 peer o)) m)
      fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ SlotLinkRel A z₁.2 (z₂.1.2, z₂.2) := by
  obtain ⟨hsk, ⟨h1, h2, h3, h4, h5⟩, hseal⟩ := hv
  dsimp only at hsk hseal h1 h2 h3 h4 h5
  have hit : ∀ j, l₂.ro.2.1.lookup i = some j → Coupled
      ((PMF.pure (sessKey A m j, l.ro)).map fun rk =>
        lcliOut (Sig := Sig) (Ct := Ct) l x rk.2 n1 peer (A.decPart rk.1 ct))
      ((PMF.pure ((Sum.inr j : Sec ⊕ ℕ), l₂.ro)).bind fun rk => OracleAdv.run (realOrc A)
        ((linkOpen A rk.1 ct).bind fun o =>
          .ret (lcliOut (Sig := Sig) (Ct := Ct) l₂ x rk.2 n1 peer o)) m)
      fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ SlotLinkRel A z₁.2 (z₂.1.2, z₂.2) := by
    intro j hl
    have hj := slot_idx_lt h3 (mem_of_lookup_eq_some hl)
    obtain ⟨hk, hn⟩ := h4 j hj
    obtain ⟨⟨k, st⟩, hkst⟩ := Option.isSome_iff_exists.1 hk
    have hkey : sessKey A m j = k := by
      simp only [sessKey, hkst]
      rfl
    have hmj : m j = (some (k, st), none) := Prod.ext hkst hn
    simp only [PMF.pure_map, PMF.pure_bind, linkOpen, OracleAdv.bind, OracleAdv.run_query]
    rw [realOrc_dec_keyed A m j k st hmj]
    simp only [PMF.pure_bind, OracleAdv.run_ret, hkey]
    generalize A.decPart k ct = o
    cases o <;> exact coupled_pure (lcliOut_rel A l l₂ m l.ro l₂.ro
      ⟨hsk, ⟨h1, h2, h3, h4, h5⟩, hseal⟩ x n1 peer _)
  have hmiss : l₂.ro.2.1.lookup i = none → Coupled
      (((roAt l.ro.1 i).map fun p => (p.1, p.2, l.ro.2)).map fun rk =>
        lcliOut (Sig := Sig) (Ct := Ct) l x rk.2 n1 peer (A.decPart rk.1 ct))
      (((roAt l₂.ro.1 i).map fun p => ((Sum.inl p.1 : Sec ⊕ ℕ), p.2, l₂.ro.2)).bind fun rk =>
        OracleAdv.run (realOrc A) ((linkOpen A rk.1 ct).bind fun o =>
          .ret (lcliOut (Sig := Sig) (Ct := Ct) l₂ x rk.2 n1 peer o)) m)
      fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ SlotLinkRel A z₁.2 (z₂.1.2, z₂.2) := by
    intro _
    rw [h1, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
    refine coupled_bind (coupled_same _) fun p p' hp => coupled_pure ?_
    subst hp
    simp only [Function.comp_apply]
    exact lcliOut_rel A l l₂ m (p.2, l.ro.2) (p.2, l₂.ro.2)
      ⟨hsk, ⟨rfl, h2, h3, h4, h5⟩, hseal⟩ x n1 peer _
  cases md with
  | draw => exact absurd rfl hmd
  | read =>
    simp only [slotKDF, slotDerive, linkDerive]
    rw [h2, lookup_map_snd, ← h2]
    rcases hl : l₂.ro.2.1.lookup i with _ | j
    · exact hmiss hl
    · exact hit j hl
  | find =>
    simp only [slotKDF, slotFind, linkDerive]
    rw [h2, lookup_map_snd]
    rcases hl : l₂.ro.2.1.lookup i with _ | j
    · simp only [Option.map_none, slotDraw, linkNew, PMF.pure_bind, PMF.map_comp, linkOpen,
        OracleAdv.bind, OracleAdv.run_query]
      have hmj : m l₂.ro.2.2 = (none, none) := h5 _ le_rfl
      rw [realOrc_dec_fresh A m _ hmj]
      simp only [PMF.bind_map, OracleAdv.run_ret, Function.comp_def]
      rw [← PMF.bind_pure_comp]
      refine coupled_bind (coupled_same _) fun k k' hk => ?_
      subst hk
      have hrel : SlotLinkRel A { l with ro := (l.ro.1, (i, k) :: l.ro.2) }
          ({ l₂ with ro := (l₂.ro.1, (i, l₂.ro.2.2) :: l₂.ro.2.1, l₂.ro.2.2 + 1) },
            Function.update m l₂.ro.2.2 (some (k, none), none)) := by
        refine ⟨hsk ▸ rfl, ⟨h1, ?_, ?_, fun j' hj' => ?_, fun j' hj' => ?_⟩, ?_⟩
        · change (i, k) :: l.ro.2 = (i, sessKey A _ l₂.ro.2.2) :: _
          rw [map_sessKey_update A h3, ← h2]
          simp [sessKey]
        · change l₂.ro.2.2 :: l₂.ro.2.1.map Prod.snd = (List.range (l₂.ro.2.2 + 1)).reverse
          rw [h3, List.range_succ, List.reverse_append]
          rfl
        · by_cases he : j' = l₂.ro.2.2
          · subst he
            simp
          · have hj'' : j' < l₂.ro.2.2 := by
              change j' < l₂.ro.2.2 + 1 at hj'
              omega
            simpa [Function.update_of_ne he] using h4 j' hj''
        · have hne : j' ≠ l₂.ro.2.2 := by
            change l₂.ro.2.2 + 1 ≤ j' at hj'
            omega
          simp only [Function.update_of_ne hne]
          exact h5 j' (by change l₂.ro.2.2 + 1 ≤ j' at hj'; omega)
        · refine sealInv_fresh A k hseal rfl fun i' j' hne h => ?_
          change (i', j') ∈ (i, l₂.ro.2.2) :: l₂.ro.2.1 at h
          rcases List.mem_cons.1 h with h | h
          · exact absurd (Prod.ext_iff.1 h).2 hne
          · exact h
      refine coupled_pure ?_
      rcases hd : A.decPart k ct with _ | p
      · simp only [hd]
        exact lcliOut_rel A l l₂ _ _ _ hrel x n1 peer none
      · simp only [hd]
        exact lcliOut_rel A l l₂ _ _ _ hrel x n1 peer (some p)
    · exact hit j hl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] in
/-- **`cliRecv`** in the slot world and in the linked slot world are coupled with equal answers
and related states. -/
theorem cliRecv_link_coupled (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A s (u, m)) (md : SlotMode) (hmd : md ≠ .draw) (x : Inst) (Y : W)
    (σ : Sig) (ct : Ct) :
    Coupled (cliRecvK (slotKDF md) A true s x Y σ ct)
      (OracleAdv.run (realOrc A) (lcliRecv A md u x Y σ ct) m)
      fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ SlotLinkRel A z₁.2 (z₂.1.2, z₂.2) := by
  have hst : s.st = u.st := congrArg PRStT.st hv.1
  have hcli : s.cli = u.cli := congrArg PRStT.cli hv.1
  unfold cliRecvK lcliRecv
  rw [hst, hcli]
  rcases u.st.recs x with _ | r <;> rcases u.cli x with _ | ⟨xs, n1, n2, rq⟩
  · exact coupled_pure ⟨rfl, hv⟩
  · exact coupled_pure ⟨rfl, hv⟩
  · exact coupled_pure ⟨rfl, hv⟩
  · dsimp only
    split_ifs with hc
    · simp only [OracleAdv.run_rand]
      refine coupled_bind (ltKAt_link_coupled A s u m hv r.peer) fun l l₂ ⟨hl1, hlv, _⟩ => ?_
      have hlst : l.2.st = l₂.2.st := congrArg PRStT.st hlv.1
      have hlk : l.2.logK = l₂.2.logK := congrArg PRStT.logK hlv.1
      rw [hl1, hlst, hlk]
      simp only [Bool.not_true, Bool.false_or]
      split_ifs
      · simp only [OracleAdv.run_rand]
        convert cli_open_coupled A l.2 l₂.2 m hlv x _ n1 r.peer ct md hmd using 2
        funext rk
        rcases A.decPart rk.1 ct with _ | ⟨a, n1', sn⟩ <;> simp [lcliOut] <;> grind
      · exact coupled_pure ⟨rfl, hlv⟩
    · exact coupled_pure ⟨rfl, hv⟩

omit [Fintype N] [Nonempty N] [DecidableEq N] in
/-- **`kdcRecv`** in the slot world and in the linked slot world are coupled with equal answers
and related states. -/
theorem kdcRecv_link_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A s (u, m)) (md : SlotMode) (hmd : md ≠ .find) (x : Inst) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) :
    Coupled (kdcRecvK (slotKDF md) A true s x t n1 n2 X σ)
      (OracleAdv.run (realOrc A) (lkdcRecv A md u x t n1 n2 X σ) m)
      fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ SlotLinkRel A z₁.2 (z₂.1.2, z₂.2) := by
  have hst : s.st = u.st := congrArg PRStT.st hv.1
  have hak : s.ak = u.ak := congrArg PRStT.ak hv.1
  unfold kdcRecvK lkdcRecv
  rw [hst, hak]
  rcases u.st.recs x with _ | r
  · exact coupled_pure ⟨rfl, hv⟩
  · dsimp only
    split_ifs with hc
    · simp only [OracleAdv.run_rand]
      refine coupled_bind (kdcCheck_link_coupled A s u m hv x r t n1 n2 X σ)
        fun c c₂ ⟨hc1, hcv, hcak⟩ => ?_
      refine coupled_bind (ltKAt_link_coupled A c.2 c₂.2 m hcv x.2)
        fun lk lk₂ ⟨hk1, hkv, hkak⟩ => ?_
      rw [hc1]
      split_ifs
      · unfold kdcAnswer lkdcAnswer
        simp only [OracleAdv.run_rand]
        have hcache : SlotLinkRel A
            { lk.2 with cache := Function.update lk.2.cache x.2 ((r.peer, t) :: lk.2.cache x.2) }
            ({ lk₂.2 with
              cache := Function.update lk₂.2.cache x.2 ((r.peer, t) :: lk₂.2.cache x.2) }, m) :=
          ⟨congrArg (fun q : PRStT S W N Tm M VK SK Sec Unit =>
            ({ q with cache := Function.update q.cache x.2 ((r.peer, t) :: q.cache x.2) } :
              PRStT S W N Tm M VK SK Sec Unit)) hkv.1, hkv.2.1,
            sealInv_mono A hkv.2.2 (fun _ h => h) rfl⟩
        refine coupled_bind (ltKAt_link_coupled A _ _ m hcache x.2)
          fun l l₂ ⟨hl1, hlv, hlak⟩ => ?_
        rw [hl1]
        refine coupled_bind (coupled_same _) fun y y' hy => ?_
        subst hy
        refine coupled_bind (coupled_same _) fun σk σk' h => ?_
        subst h
        refine kdc_seal_coupled A hmode hinj l.2 l₂.2 m hlv x ?_ r.peer n1 _ σ _ _ _ σk _ md hmd
        rw [hlak]
        change (lk₂.2.ak x).isNone = true
        rw [hkak, hcak]
        exact hc.2.2
      · exact coupled_pure ⟨rfl, hkv⟩
    · exact coupled_pure ⟨rfl, hv⟩

/-- **An honest step** of the slot world and of the linked slot world are coupled. -/
theorem slot_link_hon_coupled (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × (ℕ → LSess A))
    (hv : SlotLinkRel A s v) (h : HEv) :
    Coupled ((pkinitSlotGame A).oracle () s (.inl h)) ((linkSlotGame A 0).oracle () v (.inl h))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ SlotLinkRel A z₁.2 z₂.2 := by
  obtain ⟨u, m⟩ := v
  obtain ⟨hsk, hr, hseal⟩ := hv
  rw [linkSlotGame_oracle]
  simp only [pkinitSlotGame, pkinitSlotProt, OracleAdv.run_rand, OracleAdv.run_ret]
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  simp only [PMF.pure_map]
  refine coupled_bind ((coupled_and_right (fun b => b.2.ak = u.ak ∧ b.2.ro = u.ro)
    (realHonK_coupled (ρ := LinkRel A m) (B := fun _ _ => False) (κ₁ := slotKDF .read)
      (κ₂ := linkKDF) (fun _ _ _ hr => coupled_pure (Or.inr hr)) s u hsk hr h) ?_))
    fun a b hab => coupled_pure ?_
  · intro b hb
    rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
    · simp only [realHonK] at hb
      split_ifs at hb
      · simp only [linkKDF, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hb
        subst hb
        exact ⟨rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hb
        subst hb
        exact ⟨rfl, rfl⟩
    · simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hb
      subst hb
      exact ⟨rfl, rfl⟩
  · obtain ⟨hab | ⟨h1, h2, h3⟩, hak, hro⟩ := hab
    · exact hab.elim
    · exact ⟨by simp [h1], h2, h3, sealInv_congr A hseal hak (by rw [hro])⟩

/-- **A step off the derivation events** of the slot world and of the linked slot world are
coupled. -/
theorem slot_link_simple_coupled (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × (ℕ → LSess A))
    (hv : SlotLinkRel A s v) (e : PEv W N Tm M Sig Ct) (he : derivEv e = false) :
    Coupled ((pkinitSlotGame A).oracle () s (.inr e)) ((linkSlotGame A 0).oracle () v (.inr e))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ SlotLinkRel A z₁.2 z₂.2 := by
  obtain ⟨u, m⟩ := v
  obtain ⟨hsk, hr, hseal⟩ := hv
  have hmd : slotMode s e = .read := by cases e <;> simp_all [derivEv, slotMode]
  obtain ⟨heq, hsup⟩ := realAdvK_link_of_not_deriv A m u e he
  rw [linkSlotGame_oracle]
  simp only [pkinitSlotGame, pkinitSlotProt, hmd, linkAdv_of_not_deriv A u e he]
  simp only [OracleAdv.bind, OracleAdv.run_rand, OracleAdv.run_ret]
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  simp only [PMF.pure_map]
  have hc := coupled_and_right (fun b => b.2.ak = u.ak ∧ b.2.ro.2 = u.ro.2)
    (realAdvK_coupled A (slot_linkm_derive_coupled A m) (slot_linkm_query_coupled A m) true s u
      hsk hr e) (by rw [← heq]; exact hsup)
  rw [← heq] at hc
  refine coupled_bind hc fun a b hab => coupled_pure ?_
  obtain ⟨hab | ⟨h1, h2, h3⟩, hak, hro⟩ := hab
  · exact hab.elim
  · exact ⟨by simp [h1], h2, h3, sealInv_congr A hseal hak (by rw [hro])⟩

/-- **A step of the slot world and of the linked slot world are coupled** with equal answers
and related states. -/
theorem slot_link_step_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × (ℕ → LSess A))
    (hv : SlotLinkRel A s v) (e : POEv W N Tm M Sig Ct) :
    Coupled ((pkinitSlotGame A).oracle () s e) ((linkSlotGame A 0).oracle () v e)
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ SlotLinkRel A z₁.2 z₂.2 := by
  obtain ⟨u, m⟩ := v
  rcases e with h | e
  · exact slot_link_hon_coupled A s (u, m) hv h
  · cases hd : derivEv e
    · exact slot_link_simple_coupled A s (u, m) hv e hd
    · have hst : s.st = u.st := congrArg PRStT.st hv.1
      rw [linkSlotGame_oracle]
      cases e with
      | kdcRecv sid pid t n1 n2 X σ =>
        simp only [pkinitSlotGame, pkinitSlotProt, linkAdv, realAdvK, OracleAdv.run_bind,
          OracleAdv.run_ret]
        have hmd : slotMode (Ct := Ct) s (.kdcRecv sid pid t n1 n2 X σ) =
            slotMode (Ct := Ct) u (.kdcRecv sid pid t n1 n2 X σ) := by
          simp only [slotMode, hst]
        rw [hmd, PMF.map_bind, ← PMF.bind_pure_comp]
        refine coupled_bind (kdcRecv_link_coupled A hmode hinj s u m hv _ ?_ _ t n1 n2 X σ)
          fun a b hab => ?_
        · simp only [slotMode]
          split <;> (try split_ifs) <;> simp
        · simp only [PMF.pure_map, Function.comp_apply]
          exact coupled_pure ⟨by rw [hab.1], hab.2⟩
      | cliRecv sid pid Y σ ct =>
        simp only [pkinitSlotGame, pkinitSlotProt, linkAdv, realAdvK, OracleAdv.run_bind,
          OracleAdv.run_ret]
        have hmd : slotMode (Sig := Sig) s (.cliRecv sid pid Y σ ct) =
            slotMode u (.cliRecv sid pid Y σ ct) := by
          simp only [slotMode, hst]
        rw [hmd, PMF.map_bind, ← PMF.bind_pure_comp]
        refine coupled_bind (cliRecv_link_coupled A s u m hv _ ?_ _ Y σ ct)
          fun a b hab => ?_
        · simp only [slotMode]
          split <;> (try split_ifs) <;> simp
        · simp only [PMF.pure_map, Function.comp_apply]
          exact coupled_pure ⟨by rw [hab.1], hab.2⟩
      | _ => simp [derivEv] at hd

/-- **The slot world is the linked slot world over the real reply-key AEAD**: under RFC 8636
with `ReqInj A`, every adversary accepts in `pkinitSlotGame A` as in `linkSlotGame A 0`. -/
theorem slotGame_accept_eq_link (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (pkinitSlotGame A).accept B = (linkSlotGame A 0).accept B := by
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  refine map_fst_run_true_eq_of_coupled _ _ (SlotLinkRel A)
    (fun s v e hv => slot_link_step_coupled A hmode hinj s v hv e) B _ _ ?_
  refine ⟨rfl, ⟨rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => rfl⟩, ?_⟩
  intro j k p _ i hi
  simp [linkSlotGame, KeyedGame.over, pkinitSlotProt, pInitK, linkKDF] at hi

/-! ### The ciphertext-integrity hop of the slot world -/

omit [Inhabited Sec] [DecidableEq Ct] in
/-- Every step of `pkinitSlotProt A` asks the reply-key AEAD at most once. -/
theorem pkinitSlotProt_impl_isQueryBound (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (e : POEv W N Tm M Sig Ct) : ((pkinitSlotProt A).impl u e).IsQueryBound 1 := by
  have hseal : ∀ {β : Type} (h : Sec ⊕ ℕ) (p : Sec × N × PartyId)
      (f : Option Ct → OracleAdv (RQ N Sec Ct) (RA N Sec Ct) β),
      (∀ x, (f x).IsQueryBound 0) → ((linkSeal A h p).bind f).IsQueryBound 1 := by
    intro β h p f hf
    cases h with
    | inl k => exact fun ct => (hf _).mono (Nat.zero_le _)
    | inr j => exact fun r => hf _
  have hopen : ∀ {β : Type} (h : Sec ⊕ ℕ) (ct : Ct)
      (f : Option (Sec × N × PartyId) → OracleAdv (RQ N Sec Ct) (RA N Sec Ct) β),
      (∀ x, (f x).IsQueryBound 0) → ((linkOpen A h ct).bind f).IsQueryBound 1 := by
    intro β h ct f hf
    cases h with
    | inl k => exact (hf _).mono (Nat.zero_le _)
    | inr j => exact fun r => hf _
  have hout : ∀ {T : Type} (Y : W) (σk : Sig) (s' s'' : T) (x : Option Ct),
      (lkdcOut (VK := VK) (SK := SK) (N := N) (Sec := Sec) Y σk s' s'' x).IsQueryBound 0 := by
    intro T Y σk s' s'' x
    cases x <;> trivial
  have hadv : ∀ e' : PEv W N Tm M Sig Ct, (linkAdv A u e').IsQueryBound 1 := by
    intro e'
    cases e' with
    | kdcRecv sid pid t n1 n2 X σ =>
      simp only [linkAdv, lkdcRecv]
      split
      · split_ifs
        · intro c lk
          split_ifs
          · exact fun l y σk rk a => hseal _ _ _ fun _ => hout _ _ _ _ _
          · trivial
        · trivial
      · trivial
    | cliRecv sid pid Y σ ct =>
      simp only [linkAdv, lcliRecv]
      split
      · split_ifs
        · intro l
          dsimp only
          split_ifs
          · exact fun rk => hopen _ _ _ fun _ => trivial
          · trivial
        · trivial
      · trivial
    | _ => exact fun _ => trivial
  rcases e with h | e
  · exact fun _ => trivial
  · simpa [OProt.impl, pkinitSlotProt, OracleAdv.bind_assoc] using
      OracleAdv.isQueryBound_bind (n := 0)
        (f := fun p => (OracleAdv.ret (p.2, (Sum.inr p.1 : POOut W N VK SK Sig Sec Ct)) :
          OracleAdv (RQ N Sec Ct) (RA N Sec Ct) _).bind fun p => .ret (p.2, p.1))
        (hadv e) fun _ => trivial

omit [Inhabited Sec] [DecidableEq Ct] in
/-- The reduction through `pkinitSlotProt A` of a `q`-query adversary asks at most `q`
queries. -/
theorem pkinitSlotProt_simRed_isQueryBound {q : ℕ}
    {B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool}
    (hB : B.IsQueryBound q) : ((pkinitSlotProt A).simRed B).IsQueryBound q := by
  have h := OracleAdv.isQueryBound_bind (n := 0) (f := fun x => OracleAdv.ret x.1)
    (OracleAdv.isQueryBound_simulate_mul (pkinitSlotProt_impl_isQueryBound A) hB
      (pkinitSlotProt A).init) fun _ => trivial
  simpa [OProt.simRed] using h

variable [Inhabited N]

/-- **The reduction to one-time INT-CTXT of the reply-key AEAD at the slot `j`**: the
adversary `B` through the protocol `pkinitSlotProt A`, then `ctxtLzRed` at the session `j`. -/
noncomputable def slotCtxtRed (q j : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    CatCrypt.Crypto.HPKE.BaseCCA.OTCTXTAdversary Unit (Sec × N × PartyId) Ct q :=
  ctxtLzRed (E := A.replyAEAD) (dec' := fun k _ ct => A.decPart k ct) q j
    ((pkinitSlotProt A).simRed B) (pkinitSlotProt_simRed_isQueryBound A hB)

/-- **The ciphertext-integrity hop of the slot world.** Under RFC 8636 with `ReqInj A` and a
correct encryption of EncASRepPart, the advantage of a `q`-query adversary `B` between the slot
world and the linked slot world whose first `q` reply-key sessions decrypt ideally is at most the
sum over `j < q` of the one-time INT-CTXT advantages of `slotCtxtRed`. -/
theorem slot_ctxt_hop (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (henc : ∀ k cf p, A.decPart k (A.encPart k cf p) = some p) (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (pkinitSlotGame A) (linkSlotGame A q) B ≤
      ∑ j ∈ Finset.range q, otctxtAdvantage A.replyAEAD (slotCtxtRed A q j B hB) := by
  have h := ctxtLz_hyb_le (E := A.replyAEAD) (dec' := fun k _ ct => A.decPart k ct)
    (replyAEAD_correct A henc) (fun _ _ _ _ => rfl) q q _
    (pkinitSlotProt_simRed_isQueryBound A hB)
  rw [← KeyedGame.advantage_over] at h
  simp only [KeyedGame.advantage] at h ⊢
  rw [slotGame_accept_eq_link A hmode hinj B]
  exact h

end Linked

end CatCrypt.Crypto.PKINIT

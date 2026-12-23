/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalAuthMain

/-!
# The payload correspondence of Signal

Fix B of CV2F* (Blanchet, Fromherz, Jacomme, Lipp, Mera, HAL hal-05741445, 2026, section 5, the
fix of libsignal commits 98794de and 81afdfe) puts the user identifiers into the associated data
of the AEAD. Its user-level correspondence reads the payload a receiver decrypts: the plaintext
with the associated data. The correspondences of `SignalAuthCore` relate a receipt to the
ciphertext of an executed sending block and to the session key of its record, but not to its
payload. This module adds the payload: at an executed receipt, the decryption of the received
ciphertext under the receiver's message key is the payload that the sending block encrypted.

The argument is that of `sig_recv_sender`, which finds the key name `k[w]` read by the receiver's
message key and the sending block whose message key read the same name, with one more step: the
sender's output is `enc(PT, MK)` (`sig_send_out`, `sig_enc_step`), so by the correctness of the
AEAD at the group instance, `hcorr : ∀ x k, aux .dec (aux .enc x k) k = x`, the decryption of the
ciphertext under the common message key is the value of `PT`. `hcorr` is the only hypothesis
beyond those of `sig_recv_sender`; it does not enter the INT-CTXT reduction.

## Main results

* `SignalAuth.sig_recv_payload` — **the payload correspondence at a receipt**: the conclusion of
  `sig_recv_sender` together with the payload term `PT` of the sending block's output
  `enc(PT, MK)` and the equality of the receiver's decryption with the value of `PT` at the
  sender's history.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

namespace Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open SignalFlow SignalRO
open scoped ENNReal

section Generic

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The flow of Signal at the syntactic interpretations. -/
local notation "SFl" => signalFlow n m V D (synI n m V D) (synH n m V D) pm

/-- **The payload of a sending block**: the pair of the plaintext and the associated data that
it encrypts, at the payload mode (`sigPay`, `sigPayAD`): Alice's blocks 2, 3, 5 send `m1`, `m2`,
`m4` from her device, Bob's block 5 sends `m3` from his. -/
def sigEncPT : (a : (sActs n m).Act) → Fin n × Fin m → SigTm n m V K q D I H pm
  | ⟨.alice o, b⟩, x =>
    if b.val = 2 then
      .pair (sigPay n m V K q D I H pm o .m1 x) (sigPayAD n m V K q D I H pm x.1 false)
    else if b.val = 3 then
      .pair (sigPay n m V K q D I H pm o .m2 x) (sigPayAD n m V K q D I H pm x.1 false)
    else if b.val = 5 then
      .pair (sigPay n m V K q D I H pm o .m4 x) (sigPayAD n m V K q D I H pm x.1 false)
    else .bool false
  | ⟨.bob o, b⟩, x =>
    if b.val = 5 then
      .pair (sigPay n m V K q D I H pm o .m3 x) (sigPayAD n m V K q D I H pm x.1 true)
    else .bool false
  | ⟨.leak, _⟩, _ => .bool false

/-- The received ciphertext of a receiving block: the second component of the input at Alice's
block 4 and Bob's block 6, the input elsewhere. -/
def sigRecvC : (sActs n m).Act → SigTm n m V K q D I H pm
  | ⟨.alice _, b⟩ => if b.val = 4 then .snd .input else .input
  | ⟨.bob _, b⟩ => if b.val = 6 then .snd .input else .input
  | ⟨.leak, _⟩ => .input

/-- **The message key of a receiving block**: `sigMsgKey3` at Alice's block 4, `sigMsgKey1`,
`sigMsgKey2`, `sigMsgKey4` at Bob's blocks 3, 4, 6. -/
def sigRecvMk : (a : (sActs n m).Act) → Fin n × Fin m → SigTm n m V K q D I H pm
  | ⟨.alice o, b⟩, x =>
    if b.val = 4 then
      sigMsgKey3 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x)
        (sigD1A n m V K q D I H pm o x)
        (.hash SHs.dhD (.fst .input) (.fst (.snd (sigR1 n m V K q D I H pm (.alice o) x))))
    else .bool false
  | ⟨.bob o, b⟩, x =>
    if b.val = 3 then
      sigMsgKey1 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x)
        (sigD1B n m V K q D I H pm o x)
    else if b.val = 4 then
      sigMsgKey2 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x)
        (sigD1B n m V K q D I H pm o x)
    else if b.val = 6 then
      sigMsgKey4 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x)
        (sigD1B n m V K q D I H pm o x)
        (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q D I H pm (.bob o) x))))
          (.var (sigCell n m V D pm (.bob o) x ⟨5, by cases o <;> decide⟩)))
        (.hash SHs.dhD (.fst .input)
          (.var (sigCell n m V D pm (.bob o) x ⟨5, by cases o <;> decide⟩)))
    else .bool false
  | ⟨.leak, _⟩, _ => .bool false

/-- **The decryption of a receipt** at the cell values `cv`: the received ciphertext decrypted
under the receiver's message key, read by the sites of the receiving block at the oracle with
the table of `cv`. At the cells of `signalReplRO` this is the decryption of the receiver's
condition (`sigRV`). -/
noncomputable def sigDecAt (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (cv : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (inp : SqMsg (roFun n m V K q D I H)) : SqMsg (roFun n m V K q D I H) :=
  H SHs.dec ((SqProtoS.liftC (sigRecvC n m V K q D I H pm a)).eval ν inp cv)
    ((SqProtoS.liftC (sigRecvMk n m V K q D I H pm a x)).roEval (sigRO n m V K q D I H cap)
      ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, x⟩)) ν inp cv
      (0, tblEntries (cv (SFl).cellsP.roTbl))).1

/-- The decryption of a receipt at an entry (`sigDecAt`); the empty message at a hash query. -/
noncomputable def sigDecE (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (cv : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) :
    Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → SqMsg (roFun n m V K q D I H)
  | ⟨.inl a, x, inp, _, _⟩ => sigDecAt n m V K q D I H pm cap ν cv a x inp
  | ⟨.inr _, _, _, _, _⟩ => .empty

/-- **The payload of a sending entry**: the value of `sigEncPT` at its input. The payload terms
read no cell, so no cell values are needed. -/
noncomputable def sigPayE (ν : NameVal (roNames n m V K q)) :
    Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → SqMsg (roFun n m V K q D I H)
  | ⟨.inl a, x, inp, _, _⟩ =>
    (SqProtoS.liftC (sigEncPT n m V K q D I H pm a x)).eval ν inp fun _ => .empty
  | ⟨.inr _, _, _, _, _⟩ => .empty

/-- The payload terms read no cell. -/
theorem sigEncPT_eval (ν : NameVal (roNames n m V K q)) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (inp : SqMsg (roFun n m V K q D I H))
    (cv cv' : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) :
    (SqProtoS.liftC (sigEncPT n m V K q D I H pm a x)).eval ν inp cv =
      (SqProtoS.liftC (sigEncPT n m V K q D I H pm a x)).eval ν inp cv' := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> cases pm <;> simp only [sigEncPT] <;> first | rfl | (split_ifs <;> rfl)

open Classical in
/-- **The payload correspondence of Signal**, over histories and cell values. An executed
receipt before the switch, of Bob's session `(i, j)` of variant `o` (block 3, 4 or 6) or of
Alice's session (block 4), follows an executed sending block of a session `(i, j')` of the peer of
variant `o` whose output carries the ciphertext received and whose payload is the receiver's
decryption at the cell values `cv` (`sigDecE`, `sigPayE`). -/
noncomputable def sigPayS (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (cv : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  match sigInst n m q x with
  | some (.bob o, b, (i, _)) => match sigSender b with
    | some b' => !(x.exec && !sigSwitched n m V K q D I H pm pre) ||
        @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.alice o, b', (i, j')) ∧
          sigCipher Msg.snd (.alice o) b' y.out = sigCipher Msg.snd (.bob o) b x.inp ∧
          sigDecE n m V K q D I H pm cap ν cv x = sigPayE n m V K q D I H pm ν y)
          (Classical.propDecidable _)
    | none => true
  | some (.alice o, 4, (i, _)) => !(x.exec && !sigSwitched n m V K q D I H pm pre) ||
      @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.bob o, 5, (i, j')) ∧
        sigCipher Msg.snd (.bob o) 5 y.out = sigCipher Msg.snd (.alice o) 4 x.inp ∧
        sigDecE n m V K q D I H pm cap ν cv x = sigPayE n m V K q D I H pm ν y)
        (Classical.propDecidable _)
  | _ => true

/-- The payload correspondence at a protocol `P` at the random oracle: read at the cell values
of the store of `P` after the history. -/
noncomputable def sigPayAt (cap : ℕ)
    (P : SqProtoS (roNames n m V K q) (roFun n m V K q D I H) ((sActs n m).withRO q)
      (SFl).cellsP.withTbl)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  sigPayS n m V K q D I H pm cap ν (P.cellVal ν (P.storeOf ν pre)) pre x

/-- After the switch of the leak the payload correspondence holds. -/
theorem sigPayS_of_switched (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (cv : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (hs : sigSwitched n m V K q D I H pm pre = true) :
    sigPayS n m V K q D I H pm cap ν cv pre x = true := by
  simp only [sigPayS, hs, Bool.not_true, Bool.and_false, Bool.not_false, Bool.true_or]
  repeat' split
  all_goals rfl

/-- **The sending blocks' payloads.** The output of a sending block of the rewritten cut is
`enc(PT, MK)` or `⟨PK, enc(PT, MK)⟩` with the payload `PT = sigEncPT` and the message key
`MK = sigEncMk`. -/
theorem sig_send_pt (a : (sActs n m).Act) (x : Fin n × Fin m) (ha : sigEncBlk a.1 a.2.val = true) :
    ∃ (PK : SigTm n m V K q D I H pm) (pr : Bool),
      (signalRepl n m V K q D I H pm).out a x = (bif pr then
        .pair PK (.hash SHs.enc (sigEncPT n m V K q D I H pm a x)
          (sigEncMk n m V K q D I H pm a x))
        else .hash SHs.enc (sigEncPT n m V K q D I H pm a x) (sigEncMk n m V K q D I H pm a x)) := by
  obtain ⟨r, b⟩ := a
  have hl : r ≠ .leak := by
    rintro rfl
    simp [sigEncBlk] at ha
  have h2 : 2 ≤ b.val := sigEncBlk_ge ha
  have h1 : sigOld n m V K q D I H pm ⟨r, b⟩ x = .input := by
    rcases r with o | o | _
    · simp only [sigOld]
      split
      · omega
      · rfl
    · rfl
    · rfl
  rw [sig_repl_out_ne n m V K q D I H pm _ x hl h1]
  rcases r with o | o | _
  · cases pm <;> cases o <;> fin_cases b <;> first
      | exact absurd ha (by decide)
      | exact ⟨.bool false, false, sig_alice2_out_eq n m V K q D I H _ _ x⟩
      | exact ⟨.bool false, false, sig_alice3_out_eq n m V K q D I H _ _ x⟩
      | exact ⟨_, true, sig_alice5_out_eq n m V K q D I H _ _ x⟩
  · cases pm <;> cases o <;> fin_cases b <;> first
      | exact absurd ha (by decide)
      | exact ⟨_, true, sig_bob5_out_eq n m V K q D I H _ _ x⟩
  · exact absurd rfl hl

/-- Two outputs of the shape of a sending block with the same value have the same payload. -/
theorem sig_send_shape_inj {PK PK' PT PT' MK MK' : SigTm n m V K q D I H pm} {pr pr' : Bool}
    (h : (bif pr then .pair PK (.hash SHs.enc PT MK) else .hash SHs.enc PT MK :
        SigTm n m V K q D I H pm) =
      bif pr' then .pair PK' (.hash SHs.enc PT' MK') else .hash SHs.enc PT' MK') : PT = PT' := by
  cases pr <;> cases pr' <;> simp_all

end Generic

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))
  (pm : SPay n (G ⊕ L))

/-- The function symbols of Signal at the group instance. -/
local notation "GI" => grpI (fun _ x => x) gpow

/-- The hash symbols of Signal at the group instance. -/
local notation "GH" => grpH (fun _ x => x) dh ekey prf aux

/-- Signal's rewritten cut at the oracle at the group instance. -/
local notation "GRO" => signalReplRO n m V K q (G ⊕ L) GI GH pm

/-- The rewritten cut of Signal before the oracle at the group instance. -/
local notation "GP" => SqProtoS.replaceOut (SqProtoS.cut (signalSqR n m V K q (G ⊕ L) GI GH pm)
  (sigPh n m V (G ⊕ L) pm)) (sigOld n m V K q (G ⊕ L) GI GH pm) (sigNew n m V K q (G ⊕ L) GI GH pm)

/-- The oracle of Signal at the group instance. -/
local notation "GRd" => sigRO n m V K q (G ⊕ L) GI GH

/-- The spot of pair `i` at the group instance. -/
local notation "GSp" => sigGdh n m V K q (G ⊕ L) GI GH

/-- The messages of Signal at the group instance. -/
local notation "GMsg" => SqMsg (roFun n m V K q (G ⊕ L) GI GH)

/-- **The payload correspondence at a receipt.** Under the hypotheses of `sig_recv_sender` and
the correctness of the AEAD at the group instance (`hcorr`), the executed sending block `z` of
`pre` found by `sig_recv_sender` outputs `enc(PT, MK)` (or `⟨PK, enc(PT, MK)⟩`) with its message
key `MK = sigEncMk`, and the receiver's decryption of the received ciphertext under its message
key is the value of `PT` at the input of `z` and the history before it. -/
theorem sig_recv_payload (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (ar : (sActs n m).Act) (har : ar.1 ≠ .leak) (h2 : 2 ≤ ar.2.val) (i : Fin n) (j : Fin m)
    (inp out : GMsg)
    (hR : (GRO cap).Reach ν ((⟨.inl ar, (i, j), inp, true, out⟩ :
      Entry ((sActs n m).withRO q) GMsg) :: pre))
    (hsec : ∀ y ∈ (⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre,
      (GP).secFml (GRd cap) (sigSec n m K) ν
        (histBefore ((⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) ::
          pre) y) y = true)
    (hcdh : ∀ y ∈ (⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre,
      ∀ i', (GRO cap).cdhFml (GSp i') (sigAdv n m q) sigSel (fun _ => false) ν
        (histBefore ((⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) ::
          pre) y) y = true)
    (hnd : ((sigTbl n m V K q (G ⊕ L) GI GH pm cap ν
      ((⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre)).map
        Prod.snd).Nodup)
    (hfml : ∀ (b : (sActs n m).Act) (j' : Fin K), sigMk n m b j' = true → (GP).roFml (GRd cap)
      (sigAd n m V K q (G ⊕ L) GI GH cap b j') ν pre ⟨.inl ar, (i, j), inp, true, out⟩ = true)
    (c MK : SigTm n m V K q (G ⊕ L) GI GH pm)
    (hcond : (signalRepl n m V K q (G ⊕ L) GI GH pm).cond ar (i, j) =
      sigRecv n m V K q (G ⊕ L) GI GH pm i c MK)
    (hc : c = .input ∨ c = .snd .input)
    (hb : 1 < sLen ar.1) (inpB outB : GMsg)
    (hB1 : (⟨.inl ⟨ar.1, ⟨1, hb⟩⟩, (i, j), inpB, true, outB⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ pre)
    (Ls : List (GMsg × GMsg)) (hLs : SigSecSteps n m V K q gpow dh ekey prf aux Ls)
    (hLB : STm.Deriv (sigRV n m V K q (G ⊕ L) GI GH pm cap ν pre ar (i, j) inp MK).2.2
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm ar.1 (i, j)))).fst
      ((sigTagV n m V K q (G ⊕ L) GI GH (.kdf .chain), .bool false) :: Ls)
      (sigRV n m V K q (G ⊕ L) GI GH pm cap ν pre ar (i, j) inp MK).1) :
    ∃ (az : (sActs n m).Act) (iz : Fin n × Fin m) (inpz outz : GMsg),
      (⟨.inl az, iz, inpz, true, outz⟩ : Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
      sigEncBlk az.1 az.2.val = true ∧
      sigCipher Msg.snd az.1 az.2.val outz =
        (SqProtoS.liftC c).eval ν inp (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) ∧
      (∃ (hbz : 1 < sLen az.1) (inp₁ out₁ : GMsg),
        (⟨.inl ⟨az.1, ⟨1, hbz⟩⟩, iz, inp₁, true, out₁⟩ : Entry ((sActs n m).withRO q) GMsg) ∈
          pre ∧
        ((sigTagV n m V K q (G ⊕ L) GI GH (.kdf .chain), .bool false) :: Ls).map Prod.fst =
          sigEncTags n m V K q (G ⊕ L) GI GH az.1 az.2.val ∧
        (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
          (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz))).fst =
        (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
          (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm ar.1 (i, j)))).fst) ∧
      ∃ (PK PT : SigTm n m V K q (G ⊕ L) GI GH pm) (pr : Bool),
        (signalRepl n m V K q (G ⊕ L) GI GH pm).out az iz = (bif pr then
          .pair PK (.hash SHs.enc PT (sigEncMk n m V K q (G ⊕ L) GI GH pm az iz))
          else .hash SHs.enc PT (sigEncMk n m V K q (G ⊕ L) GI GH pm az iz)) ∧
        GH SHs.dec ((SqProtoS.liftC c).eval ν inp (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre))
            (sigRV n m V K q (G ⊕ L) GI GH pm cap ν pre ar (i, j) inp MK).1 =
          (SqProtoS.liftC PT).eval ν inpz (sigCV n m V K q (G ⊕ L) GI GH pm cap ν
            (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩)) := by
  have hRpre := (hR.cons_inv _ pre rfl).1
  have hne : (⟨.inl ⟨ar.1, ⟨1, hb⟩⟩, (i, j), inpB, true, outB⟩ :
      Entry ((sActs n m).withRO q) GMsg) ≠ ⟨.inl ar, (i, j), inp, true, out⟩ := by
    intro he
    have ha : (⟨ar.1, ⟨1, hb⟩⟩ : (sActs n m).Act) = ar :=
      Sum.inl_injective (congrArg (fun e : Entry ((sActs n m).withRO q) GMsg => e.act) he)
    have := congrArg (fun a : (sActs n m).Act => a.2.val) ha
    simp only at this
    omega
  have hrecx : sigCV n m V K q (G ⊕ L) GI GH pm cap ν
      ((⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre)
      (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm ar.1 (i, j))) =
      sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm ar.1 (i, j))) := by
    rw [sig_rec_stable n m V K q gpow dh ekey prf aux pm cap ν _ hR ar.1 hb (i, j) inpB outB
        (List.mem_cons_of_mem _ hB1), histBefore_cons_of_ne _ hne,
      sig_rec_stable n m V K q gpow dh ekey prf aux pm cap ν pre hRpre ar.1 hb (i, j) inpB outB hB1]
  obtain ⟨-, htbB⟩ := sig_recv_step cap ν pre ar (i, j) inp out c MK hcond
    (by rcases hc with rfl | rfl <;> rfl) hR
  have hLB' := STm.Deriv.mono htbB _ _ _ hLB
  obtain ⟨b, j', w, hmk, hw⟩ := sig_deriv_mk_site n m V K q gpow dh ekey prf aux pm cap hK hdh ν _ hR
    hsec hcdh ar.1 har hb (i, j) inpB outB (List.mem_cons_of_mem _ hB1) Ls hLs _
    (by rw [hrecx]; exact hLB')
  obtain ⟨y, hy, hrec⟩ := sig_recv_ic cap b j' hmk ν pre ar (i, j) inp out c MK hcond hc hR
    (hfml b j' hmk) w hw
  obtain ⟨az, iz, inpz, outz, hz, henc, hmkz, hcz⟩ := sig_rec_ic cap b j' hmk ν pre hRpre y _ hrec
  -- the sender's payload
  obtain ⟨PK, PT, pr, ho, hcs, hPKs, hPTs, -, -, -, hcip⟩ :=
    sig_send_out n m V K q (G ⊕ L) GI GH pm cap b j' az iz henc
  have hRz := hRpre.cons_histBefore _ hz
  have hes := (sig_enc_step cap ν (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩) az iz inpz outz
    PK PT _ pr hcs ho hPKs hPTs hRz).1
  have hpay : GH SHs.dec ((SqProtoS.liftC c).eval ν inp (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre))
      (sigRV n m V K q (G ⊕ L) GI GH pm cap ν pre ar (i, j) inp MK).1 =
      (SqProtoS.liftC PT).eval ν inpz (sigCV n m V K q (G ⊕ L) GI GH pm cap ν
        (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩)) := by
    rw [← hcz, hcip, hes, hw, ← hy, ← hmkz]
    exact hcorr _ _
  obtain ⟨hbz, inp₁, out₁, hz1, Lz, htags, hDz⟩ :=
    sig_send_deriv n m V K q gpow dh ekey prf aux pm cap hK ν pre hRpre az iz inpz outz hz henc
  have hDz' := STm.Deriv.mono (sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre
    (⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg)) _ _ _
    hDz
  rw [hmkz, hy, ← hw] at hDz'
  obtain ⟨KB, hKB⟩ := sig_x3_role n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre ar.1 har hb
    (i, j) inpB outB hB1
  have hzr : az.1 ≠ .leak := by
    obtain ⟨r, bl⟩ := az
    rintro rfl
    fin_cases bl <;> exact absurd henc (by decide)
  obtain ⟨KZ, hKZ⟩ := sig_x3_role n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre az.1 hzr hbz
    iz inp₁ out₁ hz1
  have hu := STm.deriv_unique hnd (.bool true) _ _
    ⟨KB, sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre
      (⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) _ hKB⟩
    ⟨KZ, sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre
      (⟨.inl ar, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) _ hKZ⟩ _ _ _
    (fun s hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [sigTagV]
      · rcases hLs s hs with h | h
        · rw [h]; simp [sigTagV]
        · rw [h]; simp [sigTagV])
    (fun s hs => sigEncTags_ne n m V K q gpow dh ekey prf aux az.1 az.2.val s.1
      (htags ▸ List.mem_map_of_mem hs))
    hLB' hDz'
  refine ⟨az, iz, inpz, outz, hz, henc, hcz, ⟨hbz, inp₁, out₁, hz1, ?_, hu.2.symm⟩,
    PK, PT, pr, ho, hpay⟩
  rw [hu.1, htags]

/-- The receiver's decryption of `sig_recv_payload` is the value of the payload of the sending
entry: the payload term of an output of the shape of a sending block is `sigEncPT`, and it reads
no cell. -/
theorem sig_pay_eval (az : (sActs n m).Act) (iz : Fin n × Fin m) (henc : sigEncBlk az.1 az.2.val = true)
    (PK PT : SigTm n m V K q (G ⊕ L) GI GH pm) (pr : Bool)
    (ho : (signalRepl n m V K q (G ⊕ L) GI GH pm).out az iz = (bif pr then
      .pair PK (.hash SHs.enc PT (sigEncMk n m V K q (G ⊕ L) GI GH pm az iz))
      else .hash SHs.enc PT (sigEncMk n m V K q (G ⊕ L) GI GH pm az iz)))
    (ν : NameVal (roNames n m V K q)) (inpz outz : GMsg)
    (cv : CRef (signalFlow n m V (G ⊕ L) (synI n m V (G ⊕ L)) (synH n m V (G ⊕ L))
      pm).cellsP.withTbl → GMsg) :
    (SqProtoS.liftC PT).eval ν inpz cv =
      sigPayE n m V K q (G ⊕ L) GI GH pm ν ⟨.inl az, iz, inpz, true, outz⟩ := by
  obtain ⟨PK', pr', ho'⟩ := sig_send_pt n m V K q (G ⊕ L) GI GH pm az iz henc
  obtain rfl := sig_send_shape_inj n m V K q (G ⊕ L) GI GH pm (ho.symm.trans ho')
  exact sigEncPT_eval n m V K q (G ⊕ L) GI GH pm ν az iz inpz cv _

/-- **The payloads to Bob.** Under the hypotheses of `sig_msgB_core` and the correctness of the
AEAD (`hcorr`), at an executed receipt `b` of Bob's session `(i, j)` of variant `o` whose sender is
Alice's block `b'`, block `b'` of an Alice session `(i, j')` of variant `o` executed in `pre`, its
output carries the ciphertext Bob decrypted, and its payload is Bob's decryption. -/
theorem sig_msgB_pay (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)) (o : Bool) (b b' : ℕ)
    (hbl : b < sLen (.bob o)) (hs : sigSender b = some b') (i : Fin n) (j : Fin m)
    (inp out : GMsg)
    (hR : (GRO cap).Reach ν ((⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ :
      Entry ((sActs n m).withRO q) GMsg) :: pre))
    (hsec : ∀ y ∈ (⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ :
        Entry ((sActs n m).withRO q) GMsg) :: pre,
      (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore ((⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp,
        true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre) y) y = true)
    (hcdh : ∀ y ∈ (⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ :
        Entry ((sActs n m).withRO q) GMsg) :: pre,
      ∀ i', (GRO cap).cdhFml (GSp i') (sigAdv n m q) sigSel (fun _ => false) ν
        (histBefore ((⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ :
          Entry ((sActs n m).withRO q) GMsg) :: pre) y) y = true)
    (hnd : ((sigTbl n m V K q (G ⊕ L) GI GH pm cap ν ((⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true,
      out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre)).map Prod.snd).Nodup)
    (hdhi : Function.Injective fun i => (GSp i).dhVal ν)
    (hfml : ∀ (b₀ : (sActs n m).Act) (j' : Fin K), sigMk n m b₀ j' = true → (GP).roFml (GRd cap)
      (sigAd n m V K q (G ⊕ L) GI GH cap b₀ j') ν pre
        ⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ = true) :
    ∃ (hb' : b' < sLen (.alice o)) (j' : Fin m) (inpZ outZ : GMsg),
      (⟨.inl ⟨.alice o, ⟨b', hb'⟩⟩, (i, j'), inpZ, true, outZ⟩ :
        Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
      sigCipher Msg.snd (.alice o) b' outZ = sigCipher Msg.snd (.bob o) b inp ∧
      sigDecAt n m V K q (G ⊕ L) GI GH pm cap ν (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre)
          ⟨.bob o, ⟨b, hbl⟩⟩ (i, j) inp =
        sigPayE n m V K q (G ⊕ L) GI GH pm ν
          ⟨.inl ⟨.alice o, ⟨b', hb'⟩⟩, (i, j'), inpZ, true, outZ⟩ := by
  have hRpre := (hR.cons_inv _ pre rfl).1
  have hb : 1 < sLen (.bob o) := by cases o <;> decide
  have hcase : (b = 3 ∧ b' = 2) ∨ (b = 4 ∧ b' = 3) ∨ (b = 6 ∧ b' = 5) := by
    unfold sigSender at hs
    split at hs <;> simp_all
  have hsub := sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre
    (⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg)
  obtain ⟨inpB, outB, hB1⟩ := sig_dep_chain n m V K q (G ⊕ L) GI GH pm cap ν (.bob o) (i, j) b
    (by omega) hbl pre inp out hR
  -- the end of each case: the sender is a block of Bob's pair and variant
  have finish : ∀ (b'' : ℕ) (hb'' : b'' = 2 ∨ b'' = 3 ∨ b'' = 5)
      (az : (sActs n m).Act) (iz : Fin n × Fin m) (inpz outz : GMsg),
      (⟨.inl az, iz, inpz, true, outz⟩ : Entry ((sActs n m).withRO q) GMsg) ∈ pre →
      sigEncBlk az.1 az.2.val = true →
      sigCipher Msg.snd az.1 az.2.val outz = sigCipher Msg.snd (.bob o) b inp →
      ∀ (hbz : 1 < sLen az.1) (inp₁ out₁ : GMsg),
      (⟨.inl ⟨az.1, ⟨1, hbz⟩⟩, iz, inp₁, true, out₁⟩ : Entry ((sActs n m).withRO q) GMsg) ∈ pre →
      sigEncTags n m V K q (G ⊕ L) GI GH (.alice o) b'' =
        sigEncTags n m V K q (G ⊕ L) GI GH az.1 az.2.val →
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
          (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz))).fst =
        (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
          (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm (.bob o) (i, j)))).fst →
      ∀ v : GMsg, v = sigPayE n m V K q (G ⊕ L) GI GH pm ν ⟨.inl az, iz, inpz, true, outz⟩ →
      ∃ (hb' : b'' < sLen (.alice o)) (j' : Fin m) (inpZ outZ : GMsg),
        (⟨.inl ⟨.alice o, ⟨b'', hb'⟩⟩, (i, j'), inpZ, true, outZ⟩ :
          Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
        sigCipher Msg.snd (.alice o) b'' outZ = sigCipher Msg.snd (.bob o) b inp ∧
        v = sigPayE n m V K q (G ⊕ L) GI GH pm ν
          ⟨.inl ⟨.alice o, ⟨b'', hb'⟩⟩, (i, j'), inpZ, true, outZ⟩ := by
    intro b'' hb'' az iz inpz outz hz _ hcz hbz inp₁ out₁ hz1 htags hsk v hv
    obtain ⟨o', h1, h2⟩ := sigEncTags_alice_inv n m V K q gpow dh ekey prf aux az o b'' hb'' htags
    obtain ⟨r, ⟨k, hk⟩⟩ := az
    simp only at h1 h2
    subst h1 h2
    obtain ⟨KB, hKB, hmB⟩ := sig_x3_bob n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre o hb
      (i, j) inpB outB hB1
    obtain ⟨KZ, hKZ, hmZ⟩ := sig_x3_alice n m V K q gpow dh ekey prf aux pm cap ν pre hRpre o' hbz
      iz inp₁ out₁ hz1
    rw [hsk] at hmZ
    obtain ⟨hi, ho⟩ := sig_same_pair n m V K q gpow dh ekey prf aux ν _ hnd hdhi _ _ _ _ _ _ _ hKB
      hKZ (hsub _ hmB) (hsub _ hmZ)
    subst ho
    obtain ⟨iz₁, iz₂⟩ := iz
    simp only at hi
    subst hi
    exact ⟨hk, iz₂, inpz, outz, hz, hcz, hv⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcond : (signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨3, hbl⟩⟩ (i, j) =
        sigRecv n m V K q (G ⊕ L) GI GH pm i .input
          (sigMsgKey1 n m V K q (G ⊕ L) GI GH pm (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j))
            (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))) := by
      rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
    have hLB := (sig_deriv_mk cap ((GRd cap).siteAns (.inl ⟨⟨.bob o, ⟨3, hbl⟩⟩, (i, j)⟩)) ν inp
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (0, sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre)
      (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
      (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
      rfl rfl rfl rfl).1
    obtain ⟨az, iz, inpz, outz, hz, henc, hcz, ⟨hbz, inp₁, out₁, hz1, htags, hsk⟩, PK, PT, pr, ho,
        hpay⟩ :=
      sig_recv_payload n m V K q gpow dh ekey prf aux pm hcorr cap hK hdh ν pre ⟨.bob o, ⟨3, hbl⟩⟩
        (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml .input _ hcond (Or.inl rfl) hb
        inpB outB hB1 _ (fun s hs => by rw [List.mem_singleton] at hs; exact Or.inl (by rw [hs]))
        hLB
    exact finish 2 (by simp) az iz inpz outz hz henc hcz hbz inp₁ out₁ hz1 htags hsk _
      (hpay.trans (sig_pay_eval n m V K q gpow dh ekey prf aux pm az iz henc PK PT pr ho ν inpz outz _))
  · have hcond : (signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨4, hbl⟩⟩ (i, j) =
        sigRecv n m V K q (G ⊕ L) GI GH pm i .input
          (sigMsgKey2 n m V K q (G ⊕ L) GI GH pm (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j))
            (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))) := by
      rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
    have hLB := (sig_deriv_mk cap ((GRd cap).siteAns (.inl ⟨⟨.bob o, ⟨4, hbl⟩⟩, (i, j)⟩)) ν inp
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (0, sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre)
      (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
      (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
      rfl rfl rfl rfl).2.1
    obtain ⟨az, iz, inpz, outz, hz, henc, hcz, ⟨hbz, inp₁, out₁, hz1, htags, hsk⟩, PK, PT, pr, ho,
        hpay⟩ :=
      sig_recv_payload n m V K q gpow dh ekey prf aux pm hcorr cap hK hdh ν pre ⟨.bob o, ⟨4, hbl⟩⟩
        (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml .input _ hcond (Or.inl rfl) hb
        inpB outB hB1 _
        (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl) hLB
    exact finish 3 (by simp) az iz inpz outz hz henc hcz hbz inp₁ out₁ hz1 htags hsk _
      (hpay.trans (sig_pay_eval n m V K q gpow dh ekey prf aux pm az iz henc PK PT pr ho ν inpz outz _))
  · have hcond : (signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨6, hbl⟩⟩ (i, j) =
        sigRecv n m V K q (G ⊕ L) GI GH pm i (.snd .input)
          (sigMsgKey4 n m V K q (G ⊕ L) GI GH pm (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j))
            (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
            (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j)))))
              (.var (sigCell n m V (G ⊕ L) pm (.bob o) (i, j) ⟨5, by cases o <;> decide⟩)))
            (.hash SHs.dhD (.fst .input)
              (.var (sigCell n m V (G ⊕ L) pm (.bob o) (i, j) ⟨5, by cases o <;> decide⟩)))) := by
      rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
    have hLB := (sig_deriv_mk cap ((GRd cap).siteAns (.inl ⟨⟨.bob o, ⟨6, hbl⟩⟩, (i, j)⟩)) ν inp
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (0, sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre)
      (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
      (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j)))))
        (.var (sigCell n m V (G ⊕ L) pm (.bob o) (i, j) ⟨5, by cases o <;> decide⟩)))
      (.hash SHs.dhD (.fst .input)
        (.var (sigCell n m V (G ⊕ L) pm (.bob o) (i, j) ⟨5, by cases o <;> decide⟩)))
      rfl rfl rfl rfl).2.2.2
    obtain ⟨az, iz, inpz, outz, hz, henc, hcz, ⟨hbz, inp₁, out₁, hz1, htags, hsk⟩, PK, PT, pr, ho,
        hpay⟩ :=
      sig_recv_payload n m V K q gpow dh ekey prf aux pm hcorr cap hK hdh ν pre ⟨.bob o, ⟨6, hbl⟩⟩
        (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml (.snd .input) _ hcond (Or.inr rfl)
        hb inpB outB hB1 _
        (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> exact Or.inl rfl) hLB
    exact finish 5 (by simp) az iz inpz outz hz henc hcz hbz inp₁ out₁ hz1 htags hsk _
      (hpay.trans (sig_pay_eval n m V K q gpow dh ekey prf aux pm az iz henc PK PT pr ho ν inpz outz _))

/-- **The payloads to Alice.** Under the hypotheses of `sig_alice_core` and the correctness of
the AEAD (`hcorr`), at an executed block 4 of Alice's session `(i, j)` of variant `o`, block 5 of a
Bob session `(i, j')` of variant `o` executed in `pre`, its output carries the ciphertext Alice
decrypted, and its payload is Alice's decryption. -/
theorem sig_msgA_pay (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)) (o : Bool)
    (hb4 : 4 < sLen (.alice o)) (i : Fin n) (j : Fin m) (inp out : GMsg)
    (hR : (GRO cap).Reach ν ((⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j), inp, true, out⟩ :
      Entry ((sActs n m).withRO q) GMsg) :: pre))
    (hsec : ∀ y ∈ (⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j), inp, true, out⟩ :
        Entry ((sActs n m).withRO q) GMsg) :: pre,
      (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore ((⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j),
        inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre) y) y = true)
    (hcdh : ∀ y ∈ (⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j), inp, true, out⟩ :
        Entry ((sActs n m).withRO q) GMsg) :: pre,
      ∀ i', (GRO cap).cdhFml (GSp i') (sigAdv n m q) sigSel (fun _ => false) ν
        (histBefore ((⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j), inp, true, out⟩ :
          Entry ((sActs n m).withRO q) GMsg) :: pre) y) y = true)
    (hnd : ((sigTbl n m V K q (G ⊕ L) GI GH pm cap ν ((⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j), inp,
      true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre)).map Prod.snd).Nodup)
    (hdhi : Function.Injective fun i => (GSp i).dhVal ν)
    (hfml : ∀ (b : (sActs n m).Act) (j' : Fin K), sigMk n m b j' = true → (GP).roFml (GRd cap)
      (sigAd n m V K q (G ⊕ L) GI GH cap b j') ν pre
        ⟨.inl ⟨.alice o, ⟨4, hb4⟩⟩, (i, j), inp, true, out⟩ = true) :
    ∃ (j' : Fin m) (inpZ outZ : GMsg),
      (⟨.inl ⟨.bob o, ⟨5, by cases o <;> decide⟩⟩, (i, j'), inpZ, true, outZ⟩ :
        Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
      sigCipher Msg.snd (.bob o) 5 outZ = sigCipher Msg.snd (.alice o) 4 inp ∧
      sigDecAt n m V K q (G ⊕ L) GI GH pm cap ν (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre)
          ⟨.alice o, ⟨4, hb4⟩⟩ (i, j) inp =
        sigPayE n m V K q (G ⊕ L) GI GH pm ν
          ⟨.inl ⟨.bob o, ⟨5, by cases o <;> decide⟩⟩, (i, j'), inpZ, true, outZ⟩ := by
  have hRpre := (hR.cons_inv _ pre rfl).1
  have hb : 1 < sLen (.alice o) := by omega
  obtain ⟨inpB, outB, hB1⟩ := sig_dep_chain n m V K q (G ⊕ L) GI GH pm cap ν (.alice o) (i, j) 4
    (by omega) hb4 pre inp out hR
  have hcond : (signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.alice o, ⟨4, hb4⟩⟩ (i, j) =
      sigRecv n m V K q (G ⊕ L) GI GH pm i (.snd .input)
        (sigMsgKey3 n m V K q (G ⊕ L) GI GH pm (sigSK n m V K q (G ⊕ L) GI GH pm (.alice o) (i, j))
          (sigD1A n m V K q (G ⊕ L) GI GH pm o (i, j))
          (.hash SHs.dhD (.fst .input)
            (.fst (.snd (sigR1 n m V K q (G ⊕ L) GI GH pm (.alice o) (i, j)))))) := by
    rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
  have hLB := (sig_deriv_mk cap ((GRd cap).siteAns (.inl ⟨⟨.alice o, ⟨4, hb4⟩⟩, (i, j)⟩)) ν inp
    (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (0, sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre)
    (sigSK n m V K q (G ⊕ L) GI GH pm (.alice o) (i, j)) (sigD1A n m V K q (G ⊕ L) GI GH pm o (i, j))
    (.hash SHs.dhD (.fst .input) (.fst (.snd (sigR1 n m V K q (G ⊕ L) GI GH pm (.alice o) (i, j)))))
    (sigD1A n m V K q (G ⊕ L) GI GH pm o (i, j)) rfl rfl rfl rfl).2.2.1
  obtain ⟨az, iz, inpz, outz, hz, henc, hcz, ⟨hbz, inp₁, out₁, hz1, htags, hsk⟩, PK, PT, pr, ho,
      hpay⟩ :=
    sig_recv_payload n m V K q gpow dh ekey prf aux pm hcorr cap hK hdh ν pre ⟨.alice o, ⟨4, hb4⟩⟩
      (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml (.snd .input) _ hcond
      (Or.inr rfl) hb inpB outB hB1 _
      (fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact Or.inl rfl) hLB
  have hpay' := hpay.trans
    (sig_pay_eval n m V K q gpow dh ekey prf aux pm az iz henc PK PT pr ho ν inpz outz _)
  obtain ⟨r, bl⟩ := az
  rcases r with o' | o' | _
  · exfalso
    cases o' <;> fin_cases bl <;> simp_all [sigEncTags, sigTagV]
  · have h5 : bl.val = 5 := by
      cases o' <;> fin_cases bl <;> simp_all [sigEncTags, sigTagV]
    obtain ⟨KB, hKB, hmB⟩ := sig_x3_alice n m V K q gpow dh ekey prf aux pm cap ν pre hRpre o hb
      (i, j) inpB outB hB1
    obtain ⟨KZ, hKZ, hmZ⟩ := sig_x3_bob n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre o' hbz
      iz inp₁ out₁ hz1
    rw [hsk] at hmZ
    obtain ⟨hi, ho⟩ := sig_same_pair n m V K q gpow dh ekey prf aux ν _ hnd hdhi _ _ _ _ _ _ _ hKB
      hKZ (sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre _ _ hmB)
      (sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre _ _ hmZ)
    subst ho
    obtain ⟨iz₁, iz₂⟩ := iz
    simp only at hi
    subst hi
    obtain ⟨k, hk⟩ := bl
    simp only at h5
    subst h5
    exact ⟨iz₂, inpz, outz, hz, hcz, hpay'⟩
  · exfalso
    fin_cases bl <;> simp_all [sigEncTags, sigTagV]

/-- **The payload correspondence at the core.** With the correctness of the AEAD (`hcorr`), at
least four sites per block and `dh (g^x) y = dh (g^y) x`, after a reachable history of the
rewritten cut at the oracle with `SigCore` at every entry, the payload correspondence holds at
the cells of the rewritten cut. -/
theorem sigPayCore (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) GMsg) (hR : (GRO cap).Reach ν (x :: pre))
    (hC : ∀ y ∈ x :: pre,
      SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) :
    sigPayAt n m V K q (G ⊕ L) GI GH pm cap (GRO cap) ν pre x = true := by
  obtain ⟨hsec, hcdh, hnd, hdhi, hfml⟩ :=
    sigCore_parts n m V K q gpow dh ekey prf aux pm cap ν pre x hC
  simp only [sigPayAt]
  unfold sigPayS
  split
  · rename_i o b i j hx
    split
    · rename_i b' hb
      rw [Bool.or_eq_true]
      cases he : x.exec <;> cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre <;>
        simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, true_or]
      refine Or.inr (@decide_eq_true _ (Classical.propDecidable _) ?_)
      obtain ⟨act, ix, inp, ex, out⟩ := x
      rcases act with ⟨r, ⟨k, hk⟩⟩ | u
      · simp only [sigInst, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, hk2⟩ := hx
        obtain ⟨hkb, rfl⟩ := Prod.mk.inj hk2
        subst hkb
        simp only at he
        subst he
        obtain ⟨hb', j', inpZ, outZ, hz, hcz, hpay⟩ := sig_msgB_pay n m V K q gpow dh ekey prf aux
          pm hcorr cap hK hdh ν pre o k b' hk hb i j inp out hR hsec hcdh hnd hdhi hfml
        exact ⟨_, hz, rfl, j', rfl, hcz, hpay⟩
      · simp [sigInst] at hx
    · rfl
  · rename_i o i j hx
    rw [Bool.or_eq_true]
    cases he : x.exec <;> cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre <;>
      simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, true_or]
    refine Or.inr (@decide_eq_true _ (Classical.propDecidable _) ?_)
    obtain ⟨act, ix, inp, ex, out⟩ := x
    rcases act with ⟨r, ⟨k, hk⟩⟩ | u
    · simp only [sigInst, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      simp only at he
      subst he
      obtain ⟨j', inpZ, outZ, hz, hcz, hpay⟩ := sig_msgA_pay n m V K q gpow dh ekey prf aux pm
        hcorr cap hK hdh ν pre o hk i j inp out hR hsec hcdh hnd hdhi hfml
      exact ⟨_, hz, rfl, j', rfl, hcz, hpay⟩
    · simp [sigInst] at hx
  · rfl

local instance sigPayActFin : Fintype (sActs n m).Act := (sActs n m).actFin

/-- **The payload correspondence at the rewritten cut at the oracle**, at the group instance, with
the correctness of the AEAD (`hcorr`) and the hypotheses and the bound of `signalReplRO_auth`. -/
theorem signalReplRO_pay [SampleableType G] (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (GRO cap) (sigPayAt n m V K q (G ⊕ L) GI GH pm cap (GRO cap)) fun _ Z =>
      ((((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
          (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
            (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
          ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
        ∑ j, (((0 + 1) * Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
          Fintype.card ((roNames n m V K q).Val (Function.uncurry (GRd cap).ans j))) +
        valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) +
        valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH)) +
      ∑ p ∈ sigMkSites n m K,
        (((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
             (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
           (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
             (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
           ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
             (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
         IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
           ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z)) := by
  have hg := signalReplRO_cdh n m V K q gpow dh ekey prf aux pm cap Gd priv hkey hcdh hdh hinj
  have hsg := (signalReplRO_secret n m V K q (G ⊕ L) GI GH pm cap hK
    (signalReplRO_reveal n m V K q gpow dh ekey prf aux pm cap Gd priv hkey hcdh hdh hinj
      (sigRevealDH n m V K q gpow dh ekey prf aux pm cap hK hdh))).and hg
  have hd := signalReplRO_tblDistinct n m V K q (G ⊕ L) GI GH pm cap hK
  have hv := SqHoldsHS.of_val (GRO cap) (sigAdDistinct n m V K q (G ⊕ L) GI GH)
  have hw := SqHoldsHS.of_val (GRO cap) (sigDhDistinct n m V K q (G ⊕ L) GI GH)
  have hi : ∀ p ∈ sigMkSites n m K, SqHoldsHS (GRO cap)
      ((GP).roFml (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2)) fun _ Z =>
        ((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
          (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
            (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
          ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
        IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
          ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z) :=
    fun p hp => signalReplRO_intCtxt n m V K q (G ⊕ L) GI GH pm cap p.1 p.2
      (Finset.mem_filter.1 hp).2 (hsg.weaken_hist fun ν pre x hR hall =>
        sigQry n m V K q gpow dh ekey prf aux pm cap hK hdh p.1 p.2 (Finset.mem_filter.1 hp).2 ν pre
          x hR fun y hy => by
          have h := hall y hy
          simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_univ, true_implies] at h
          exact h)
  refine ((((hsg.and hd).and hv).and hw).and (SqHoldsHS.forall _ hi)).weaken_hist
    fun ν pre x hR hall =>
      sigPayCore n m V K q gpow dh ekey prf aux pm hcorr cap hK hdh ν pre x hR fun y hy => ?_
  have h := hall y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_univ, true_implies] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

open Classical in
/-- **The payload correspondence of Signal at the random oracle.** At the group instance, with
the correctness of the AEAD (`hcorr`) and the hypotheses of `signalRO_auth`, an executed receipt
before the switch follows an executed sending block of the peer's session of the same pair and
variant whose output carries the received ciphertext and whose payload is the receiver's
decryption, read at the cells of `signalRO`, with the bound of `signalRO_auth`. -/
theorem signalRO_payCorr [SampleableType G] (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (signalRO n m V K q (G ⊕ L) GI GH pm cap)
      (sigPayAt n m V K q (G ⊕ L) GI GH pm cap (signalRO n m V K q (G ⊕ L) GI GH pm cap))
      fun _ Z =>
        (∑ i₀ : Fin n, Signatures.eufcmaAdvantage
          (sgSpot n m V K q (G ⊕ L) GI GH).sch.toSigScheme
          (Signatures.toEUFAdversary ((signalCutRO n m V K q (G ⊕ L) GI GH pm cap).eufSigRedS
            (sgSpot n m V K q (G ⊕ L) GI GH) i₀ Z))) +
        (((((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
             (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
               (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
             ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
           ∑ j, ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
             Fintype.card ((roNames n m V K q).Val (Function.uncurry (GRd cap).ans j))) +
           valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) +
           valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH)) +
         ∑ p ∈ sigMkSites n m K,
           (((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
              (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
                (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
              ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
            IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
              ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z))) := by
  have hcut := signalRO_holds_of_replS n m V K q (G ⊕ L) GI GH pm cap
    (sigPayAt n m V K q (G ⊕ L) GI GH pm cap
      ((signalRO n m V K q (G ⊕ L) GI GH pm cap).cut (sigPhase n m V q (G ⊕ L) pm)))
    (sigPayAt n m V K q (G ⊕ L) GI GH pm cap (signalCutRO n m V K q (G ⊕ L) GI GH pm cap)) _
    (fun ν h x hs => sigPayS_of_switched n m V K q (G ⊕ L) GI GH pm cap ν _ h x hs)
    (fun ν pre x he h1 => by simpa only [sigPayAt, he] using h1)
    (fun ν pre x he h2 => by
      have hc : (signalCutRO n m V K q (G ⊕ L) GI GH pm cap).cellVal ν
          ((signalCutRO n m V K q (G ⊕ L) GI GH pm cap).storeOf ν pre) =
          (GRO cap).cellVal ν ((GRO cap).storeOf ν pre) := by
        rw [he]
        rfl
      simpa only [sigPayAt, hc] using h2)
    (signalReplRO_pay n m V K q gpow dh ekey prf aux pm hcorr cap hK Gd priv hkey hcdh hdh hinj)
  intro ζ Z
  refine ((hcut.weaken_reach fun ν pre x hR h => ?_) ζ Z).trans (le_of_eq ?_)
  · cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre
    · have hst := signalRO_storeOf_cut n m V K q (G ⊕ L) GI GH pm cap ν pre
        (hR.cons_inv x pre rfl).1 hs
      have hc : ((signalRO n m V K q (G ⊕ L) GI GH pm cap).cut (sigPhase n m V q (G ⊕ L) pm)).cellVal
          ν (((signalRO n m V K q (G ⊕ L) GI GH pm cap).cut (sigPhase n m V q (G ⊕ L) pm)).storeOf
            ν pre) =
          (signalRO n m V K q (G ⊕ L) GI GH pm cap).cellVal ν
            ((signalRO n m V K q (G ⊕ L) GI GH pm cap).storeOf ν pre) := by
        rw [hst]
        rfl
      simpa only [sigPayAt, hc] using h
    · exact sigPayS_of_switched n m V K q (G ⊕ L) GI GH pm cap ν _ pre x hs
  · simp only [zero_add, one_mul]

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

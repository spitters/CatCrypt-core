/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalProtect
public import CatCryptCore.Squirrel.State.ROEval

/-!
# The key chains of Signal at the random oracle

The blocks of Signal that decrypt (Bob's blocks 2, 3, 4, 6 and Alice's block 4) have the
condition `sigRecv`: the phase test and the check that the decryption of the ciphertext under a
message key carries the associated data of the pair; the blocks that encrypt (Alice's blocks 2,
3, 5 and Bob's block 5) output one encryption under a message key; the records of block 1 hold
the `x3dh` session key (`sig_bob2_cond_eq` and the others, by kernel reduction). A message key is
the last of a chain of key derivations from the session key of the record of block 1
(`sigMsgKey1`-`sigMsgKey4`).

At the random oracle, the sites of a chain read entries of the table, which form a derivation of
the message key from the session key along the tags and labels of the chain (`sig_deriv_mk`,
`STm.Deriv`); the entries are in the table after the instance (`sig_recv_step`). In a table with
distinct values, two equal message keys therefore have the same chain and the same session key
(`STm.deriv_unique`).

## Main results

* `sigRecv`, `sigMsgKey1`-`sigMsgKey4`, `sigX3` — the condition of a receiving block, the message keys and
  the `x3dh` derivation.
* `sig_bob2_cond_eq`, `sig_alice2_out_eq`, `sig_bob1_rec_eq`, `sig_alice1_repl_rec_eq` and the
  others — the terms of the blocks.
* `sig_deriv_mk` — the chains of the message keys on the table.
* `sig_recv_roEval`, `sig_recv_step` — an executed receipt decrypts under the message key of its
  chain, whose entries are in the table after it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The flow of Signal at the syntactic interpretations. -/
local notation "SFl" => signalFlow n m V D (synI n m V D) (synH n m V D) pm

/-- Terms of Signal over the cells. -/
abbrev SigTm := STm (roNames n m V K q) (roFun n m V K q D I H)
  (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)

/-- The phase test of a block of phase 0. -/
def sigPhTest : SigTm n m V K q D I H pm := .ite (.var ⟨.inr (), ()⟩) (.bool false) (.bool true)

/-- The associated data of the pair `i`. -/
def sigAdC (i : Fin n) : SigTm n m V K q D I H pm :=
  .pair (.fn SFn.pk (.name (.inl SSym.ikA) i)) (.fn SFn.pk (.name (.inl SSym.ikB) i))

/-- The record cell of block `b` of the session `x` of the role `r`. -/
def sigCell (r : SRole) (x : Fin n × Fin m) (b : Fin (sLen r)) : CRef (SFl).cellsP :=
  ⟨.inl (.inl r), (x, b)⟩

/-- The record of block 1 of a session, as a term over the cells. -/
def sigR1 (r : SRole) (x : Fin n × Fin m) : SigTm n m V K q D I H pm := .var (sigRec1 n m V D pm r x)

/-- A session name of Signal. -/
def sigEph (o : Bool) (k : SKind) (x : Fin n × Fin m) : SigTm n m V K q D I H pm :=
  .name (.inl (SSym.eph o k)) x

/-- The associated data of a ciphertext sent by the device `side` of pair `i` at the payload mode:
the pair of the keys in mode `fresh`; in mode `env` that pair with the identifier of the sending
device and the receiver's identifier read from the input. -/
def sigPayAD (i : Fin n) (side : Bool) : SigTm n m V K q D I H pm :=
  match pm with
  | .fresh => sigAdC n m V K q D I H pm i
  | .env uid => .pair (sigAdC n m V K q D I H pm i) (.pair (.cst (uid i side)) (.fst .input))

/-- The plaintext of a message sent in the session `x` at the payload mode: the session name of
kind `k` in mode `fresh`, the second component of the input in mode `env`. -/
def sigPay (o : Bool) (k : SKind) (x : Fin n × Fin m) : SigTm n m V K q D I H pm :=
  match pm with
  | .fresh => sigEph n m V K q D I H pm o k x
  | .env _ => .snd .input

/-- The term a receipt compares with the associated data of the pair, from the decryption `dc`:
its second component in mode `fresh`, the first component of that in mode `env`. -/
def sigAdChk {W : Type} (dc : STm (roNames n m V K q) (roFun n m V K q D I H) W) :
    STm (roNames n m V K q) (roFun n m V K q D I H) W :=
  match pm with
  | .fresh => .snd dc
  | .env _ => .fst (.snd dc)

/-- The root KDF of a DH ratchet step: label `(b, d)`, key `rk`. -/
def sigRoot (b : Bool) (rk d : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  .hash (.kdf .root) (.pair (.bool b) d) rk

/-- The chain KDF: label `b`, key `ck`. -/
def sigChainK (b : Bool) (ck : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  .hash (.kdf .chain) (.bool b) ck

/-- Bob's first ratchet value `dhD(RA1, spk[i])` at his record `st = (SK, im)`. -/
def sigD1B (o : Bool) (x : Fin n × Fin m) : SigTm n m V K q D I H pm :=
  .hash SHs.dhD (.snd (.snd (.snd (sigR1 n m V K q D I H pm (.bob o) x)))) (.name (.inl SSym.spk) x.1)

/-- Alice's first ratchet value `dhE(SPK, ra1)` at her record `st = (SK, (ra1, SPK))`. -/
def sigD1A (o : Bool) (x : Fin n × Fin m) : SigTm n m V K q D I H pm :=
  .hash SHs.dhE (.snd (.snd (sigR1 n m V K q D I H pm (.alice o) x)))
    (.fst (.snd (sigR1 n m V K q D I H pm (.alice o) x)))

/-- The session key of a record. -/
def sigSK (r : SRole) (x : Fin n × Fin m) : SigTm n m V K q D I H pm :=
  .fst (sigR1 n m V K q D I H pm r x)

/-- The message key of `m1`. -/
def sigMsgKey1 (sk d : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  sigChainK n m V K q D I H pm false (sigRoot n m V K q D I H pm false sk d)

/-- The message key of `m2`. -/
def sigMsgKey2 (sk d : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  sigChainK n m V K q D I H pm false (sigChainK n m V K q D I H pm true (sigRoot n m V K q D I H pm false sk d))

/-- The message key of `m3`. -/
def sigMsgKey3 (sk d₁ d₂ : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  sigChainK n m V K q D I H pm false
    (sigRoot n m V K q D I H pm false (sigRoot n m V K q D I H pm true sk d₁) d₂)

/-- The message key of `m4`. -/
def sigMsgKey4 (sk d₁ d₂ d₃ : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  sigChainK n m V K q D I H pm false (sigRoot n m V K q D I H pm false
    (sigRoot n m V K q D I H pm true (sigRoot n m V K q D I H pm true sk d₁) d₂) d₃)

/-- The condition of a receiving block: the phase test and the check that the decryption of `c`
under `mk` carries the associated data of the pair, at the payload mode. -/
def sigRecv (i : Fin n) (c mk : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  .ite (sigPhTest n m V K q D I H pm)
    (.ite (.eq (sigAdChk n m V K q D I H pm (.hash SHs.dec c mk)) (sigAdC n m V K q D I H pm i))
      (.bool true) (.bool false))
    (.bool false)

theorem sig_bob2_cond_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).cond ⟨.bob o, ⟨2, by cases o <;> decide⟩⟩ x =
      sigRecv n m V K q D I H pm x.1 .input
        (sigMsgKey1 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x) (sigD1B n m V K q D I H pm o x)) := by
  cases pm <;> cases o <;> rfl

theorem sig_bob3_cond_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).cond ⟨.bob o, ⟨3, by cases o <;> decide⟩⟩ x =
      sigRecv n m V K q D I H pm x.1 .input
        (sigMsgKey1 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x) (sigD1B n m V K q D I H pm o x)) := by
  cases pm <;> cases o <;> rfl

theorem sig_bob4_cond_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).cond ⟨.bob o, ⟨4, by cases o <;> decide⟩⟩ x =
      sigRecv n m V K q D I H pm x.1 .input
        (sigMsgKey2 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x) (sigD1B n m V K q D I H pm o x)) := by
  cases pm <;> cases o <;> rfl

theorem sig_bob6_cond_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).cond ⟨.bob o, ⟨6, by cases o <;> decide⟩⟩ x =
      sigRecv n m V K q D I H pm x.1 (.snd .input)
        (sigMsgKey4 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x) (sigD1B n m V K q D I H pm o x)
          (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q D I H pm (.bob o) x))))
            (.var (sigCell n m V D pm (.bob o) x ⟨5, by cases o <;> decide⟩)))
          (.hash SHs.dhD (.fst .input) (.var (sigCell n m V D pm (.bob o) x ⟨5, by cases o <;> decide⟩)))) := by
  cases pm <;> cases o <;> rfl

theorem sig_alice4_cond_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).cond ⟨.alice o, ⟨4, by cases o <;> decide⟩⟩ x =
      sigRecv n m V K q D I H pm x.1 (.snd .input)
        (sigMsgKey3 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)
          (.hash SHs.dhD (.fst .input) (.fst (.snd (sigR1 n m V K q D I H pm (.alice o) x))))) := by
  cases pm <;> cases o <;> rfl

theorem sig_alice2_out_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).out ⟨.alice o, ⟨2, by cases o <;> decide⟩⟩ x =
      .hash SHs.enc (.pair (sigPay n m V K q D I H pm o .m1 x) (sigPayAD n m V K q D I H pm x.1 false))
        (sigMsgKey1 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)) := by
  cases pm <;> cases o <;> rfl

theorem sig_alice3_out_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).out ⟨.alice o, ⟨3, by cases o <;> decide⟩⟩ x =
      .hash SHs.enc (.pair (sigPay n m V K q D I H pm o .m2 x) (sigPayAD n m V K q D I H pm x.1 false))
        (sigMsgKey2 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)) := by
  cases pm <;> cases o <;> rfl

theorem sig_alice5_out_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).out ⟨.alice o, ⟨5, by cases o <;> decide⟩⟩ x =
      .pair (.fn SFn.pk (sigEph n m V K q D I H pm o .ra2 x))
        (.hash SHs.enc (.pair (sigPay n m V K q D I H pm o .m4 x) (sigPayAD n m V K q D I H pm x.1 false))
          (sigMsgKey4 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)
            (.hash SHs.dhD (.fst (.var (sigCell n m V D pm (.alice o) x ⟨4, by cases o <;> decide⟩)))
              (.fst (.snd (sigR1 n m V K q D I H pm (.alice o) x))))
            (.hash SHs.dhE (.fst (.var (sigCell n m V D pm (.alice o) x ⟨4, by cases o <;> decide⟩)))
              (sigEph n m V K q D I H pm o .ra2 x)))) := by
  cases pm <;> cases o <;> rfl

theorem sig_bob5_out_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).out ⟨.bob o, ⟨5, by cases o <;> decide⟩⟩ x =
      .pair (.fn SFn.pk (sigEph n m V K q D I H pm o .rb1 x))
        (.hash SHs.enc (.pair (sigPay n m V K q D I H pm o .m3 x) (sigPayAD n m V K q D I H pm x.1 true))
          (sigMsgKey3 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x) (sigD1B n m V K q D I H pm o x)
            (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q D I H pm (.bob o) x))))
              (sigEph n m V K q D I H pm o .rb1 x)))) := by
  cases pm <;> cases o <;> rfl

/-! ## The sites of the blocks at the oracle -/

/-- The tag of a key derivation of Signal's oracle, as a message. -/
def sigTagV : SHs → SqMsg (roFun n m V K q D I H)
  | .kdf .x3dh => .bool true
  | .kdf .root => .bool false
  | .kdf .chain => .pair (.bool true) (.bool true)
  | _ => .bool false

/-- The tag of a key derivation at every valuation, input and cells is `sigTagV`. -/
theorem sigTag_eval (cap : ℕ) (f : SKdf) (ν : NameVal (roNames n m V K q))
    (inp : SqMsg (roFun n m V K q D I H))
    (ρ : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) :
    (((sigRO n m V K q D I H cap).tag (SHs.kdf f)).bind (Empty.elim :
      Empty → STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP.withTbl))).eval
        ν inp ρ = sigTagV n m V K q D I H (.kdf f) := by
  cases f <;> rfl

variable {n m V K q D I H pm} in
/-- A key derivation with a label without site extends the derivation of the value of its key by
the step of its tag and label, on the lifted terms. -/
theorem sig_deriv_step (cap : ℕ) (site : ℕ → STm (roNames n m V K q) (roFun n m V K q D I H)
      (CRef (SFl).cellsP.withTbl)) (ν : NameVal (roNames n m V K q))
    (inp : SqMsg (roFun n m V K q D I H))
    (ρ : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (st : ℕ × List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)))
    (f : SKdf) (lab k : SigTm n m V K q D I H pm) (hlab : lab.siteFree (sigRO n m V K q D I H cap) = true)
    (b : SqMsg (roFun n m V K q D I H))
    (L : List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)))
    (hk : STm.Deriv ((SqProtoS.liftC k).roEval (sigRO n m V K q D I H cap) site ν inp ρ st).2.2 b L
      ((SqProtoS.liftC k).roEval (sigRO n m V K q D I H cap) site ν inp ρ st).1) :
    STm.Deriv ((SqProtoS.liftC (.hash (SHs.kdf f) lab k)).roEval (sigRO n m V K q D I H cap) site ν
        inp ρ st).2.2 b
      ((sigTagV n m V K q D I H (.kdf f), (SqProtoS.liftC lab).eval ν inp ρ) :: L)
      ((SqProtoS.liftC (.hash (SHs.kdf f) lab k)).roEval (sigRO n m V K q D I H cap) site ν
        inp ρ st).1 := by
  have h := STm.roEval_deriv (sigRO n m V K q D I H cap) site ν inp ρ (SHs.kdf f) (SqProtoS.liftC lab)
    (SqProtoS.liftC k) rfl (by rw [SqProtoS.siteFree_liftC]; exact hlab) st b L hk
  rw [sigTag_eval] at h
  exact h

variable {n m V K q D I H pm} in
/-- **The chains of the message keys.** The sites of the message keys of `m1`-`m4` with labels
and key components without site, read on a list of entries, derive the message key from the
session key along the steps of their tags and labels. -/
theorem sig_deriv_mk (cap : ℕ) (site : ℕ → STm (roNames n m V K q) (roFun n m V K q D I H)
      (CRef (SFl).cellsP.withTbl)) (ν : NameVal (roNames n m V K q))
    (inp : SqMsg (roFun n m V K q D I H))
    (ρ : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (st : ℕ × List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)))
    (sk d₁ d₂ d₃ : SigTm n m V K q D I H pm) (hsk : sk.siteFree (sigRO n m V K q D I H cap) = true)
    (h₁ : d₁.siteFree (sigRO n m V K q D I H cap) = true)
    (h₂ : d₂.siteFree (sigRO n m V K q D I H cap) = true)
    (h₃ : d₃.siteFree (sigRO n m V K q D I H cap) = true) :
    let ev := fun t : SigTm n m V K q D I H pm => (SqProtoS.liftC t).eval ν inp ρ
    let rv := fun t : SigTm n m V K q D I H pm =>
      (SqProtoS.liftC t).roEval (sigRO n m V K q D I H cap) site ν inp ρ st
    let tC := sigTagV n m V K q D I H (.kdf .chain)
    let tR := sigTagV n m V K q D I H (.kdf .root)
    STm.Deriv (rv (sigMsgKey1 n m V K q D I H pm sk d₁)).2.2 (ev sk)
        [(tC, .bool false), (tR, .pair (.bool false) (ev d₁))]
        (rv (sigMsgKey1 n m V K q D I H pm sk d₁)).1 ∧
      STm.Deriv (rv (sigMsgKey2 n m V K q D I H pm sk d₁)).2.2 (ev sk)
        [(tC, .bool false), (tC, .bool true), (tR, .pair (.bool false) (ev d₁))]
        (rv (sigMsgKey2 n m V K q D I H pm sk d₁)).1 ∧
      STm.Deriv (rv (sigMsgKey3 n m V K q D I H pm sk d₁ d₂)).2.2 (ev sk)
        [(tC, .bool false), (tR, .pair (.bool false) (ev d₂)), (tR, .pair (.bool true) (ev d₁))]
        (rv (sigMsgKey3 n m V K q D I H pm sk d₁ d₂)).1 ∧
      STm.Deriv (rv (sigMsgKey4 n m V K q D I H pm sk d₁ d₂ d₃)).2.2 (ev sk)
        [(tC, .bool false), (tR, .pair (.bool false) (ev d₃)), (tR, .pair (.bool true) (ev d₂)),
          (tR, .pair (.bool true) (ev d₁))]
        (rv (sigMsgKey4 n m V K q D I H pm sk d₁ d₂ d₃)).1 := by
  intro ev rv tC tR
  have hb : STm.Deriv (rv sk).2.2 (ev sk) [] (rv sk).1 :=
    STm.deriv_of_siteFree (sigRO n m V K q D I H cap) site ν inp ρ (SqProtoS.liftC sk)
      (by rw [SqProtoS.siteFree_liftC]; exact hsk) st
  have sf : ∀ (b : Bool) (d : SigTm n m V K q D I H pm),
      d.siteFree (sigRO n m V K q D I H cap) = true →
      (STm.pair (.bool b) d : SigTm n m V K q D I H pm).siteFree (sigRO n m V K q D I H cap) = true :=
    fun b d hd => by simp [STm.siteFree, hd]
  have stp := sig_deriv_step cap site ν inp ρ st
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact stp .chain (.bool false) _ rfl _ _ (stp .root _ sk (sf false d₁ h₁) _ _ hb)
  · exact stp .chain (.bool false) _ rfl _ _ (stp .chain (.bool true) _ rfl _ _
      (stp .root _ sk (sf false d₁ h₁) _ _ hb))
  · exact stp .chain (.bool false) _ rfl _ _ (stp .root _ _ (sf false d₂ h₂) _ _
      (stp .root _ sk (sf true d₁ h₁) _ _ hb))
  · exact stp .chain (.bool false) _ rfl _ _ (stp .root _ _ (sf false d₃ h₃) _ _
      (stp .root _ _ (sf true d₂ h₂) _ _ (stp .root _ sk (sf true d₁ h₁) _ _ hb)))

/-- **A passed check on the first component of the associated data.** The companion of
`STm.roEval_checked` for the check `fst(snd(h(C, M))) = AD`: when it holds, the first component of
the associated data of the decryption is `AD`, at the value of `M` on the list; its sites are
those of `M`. -/
theorem sig_roEval_checkedFst {N : NameSig} {F : FunSig N} {A : ActSig} {q₀ : ℕ} {W : Type}
    (d : ROSpot N F A q₀) (site : ℕ → STm N F W) (ν : NameVal N) (inp : SqMsg F)
    (ρ : W → SqMsg F) (h : F.Hs) (hro : d.isRO h = false)
    (PH C M AD : STm N F W) (hPH : PH.siteFree d = true) (hC : C.siteFree d = true)
    (hAD : AD.siteFree d = true) (st : ℕ × List (SqMsg F × SqMsg F))
    (ht : ((STm.ite PH (.ite (.eq (.fst (.snd (.hash h C M))) AD) (.bool true) (.bool false))
      (.bool false)).roEval d site ν inp ρ st).1.isTrue = true) :
    ((F.hash h (C.eval ν inp ρ) (M.roEval d site ν inp ρ st).1).snd).fst = AD.eval ν inp ρ ∧
      ((STm.ite PH (.ite (.eq (.fst (.snd (.hash h C M))) AD) (.bool true) (.bool false))
        (.bool false)).roEval d site ν inp ρ st).2 = (M.roEval d site ν inp ρ st).2 := by
  rw [STm.roEval_ite, STm.roEval_ite, STm.roEval_eq, STm.roEval_fst, STm.roEval_snd,
    STm.roEval_hash_of_not_ro d site ν inp ρ h C M hro,
    STm.roEval_of_siteFree d site ν inp ρ PH hPH, STm.roEval_of_siteFree d site ν inp ρ C hC,
    STm.roEval_of_siteFree d site ν inp ρ AD hAD] at ht ⊢
  simp only [STm.roEval_of_siteFree d site ν inp ρ (.bool true) rfl,
    STm.roEval_of_siteFree d site ν inp ρ (.bool false) rfl] at ht ⊢
  refine ⟨?_, trivial⟩
  by_contra h2
  simp only [Msg.isTrue] at ht
  split at ht <;> simp_all [STm.eval]

/-- The associated data of a decryption `x` the receipt checks: its second component in mode
`fresh`, the first component of that in mode `env`. -/
def sigDecAdOf (x : SqMsg (roFun n m V K q D I H)) : SqMsg (roFun n m V K q D I H) :=
  match pm with
  | .fresh => x.snd
  | .env _ => x.snd.fst

variable {n m V K q D I H pm} in
/-- **The condition of a receiving block on the list of entries of the table.** When it holds,
the decryption of `c` under the message key read by the sites of `mk` carries the associated
data, and the list after those sites is the list after the condition. -/
theorem sig_recv_roEval (cap : ℕ) (a : (sActs n m).Act) (i : Fin n × Fin m)
    (c mk : SigTm n m V K q D I H pm) (hc : c.siteFree (sigRO n m V K q D I H cap) = true)
    (ν : NameVal (roNames n m V K q)) (inp : SqMsg (roFun n m V K q D I H))
    (ρ : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (st : ℕ × List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)))
    (h : ((SqProtoS.liftC (sigRecv n m V K q D I H pm i.1 c mk)).roEval (sigRO n m V K q D I H cap)
      ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp ρ st).1.isTrue = true) :
    sigDecAdOf n m V K q D I H pm (H SHs.dec ((SqProtoS.liftC c).eval ν inp ρ)
        ((SqProtoS.liftC mk).roEval (sigRO n m V K q D I H cap)
          ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp ρ st).1) =
        (SqProtoS.liftC (sigAdC n m V K q D I H pm i.1)).eval ν inp ρ ∧
      ((SqProtoS.liftC (sigRecv n m V K q D I H pm i.1 c mk)).roEval (sigRO n m V K q D I H cap)
        ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp ρ st).2 =
      ((SqProtoS.liftC mk).roEval (sigRO n m V K q D I H cap)
          ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp ρ st).2 := by
  cases pm
  · exact STm.roEval_checked (sigRO n m V K q D I H cap) _ ν inp ρ SHs.dec rfl _ _ _ _ rfl
      (by rw [SqProtoS.siteFree_liftC]; exact hc) rfl st h
  · exact sig_roEval_checkedFst (sigRO n m V K q D I H cap) _ ν inp ρ SHs.dec rfl _ _ _ _ rfl
      (by rw [SqProtoS.siteFree_liftC]; exact hc) rfl st h

/-- The `x3dh` key derivation `kdf((d₁, d₂[, d₄]), d₃)` of the variant `o`. -/
def sigX3 (o : Bool) (d₁ d₂ d₃ d₄ : SigTm n m V K q D I H pm) : SigTm n m V K q D I H pm :=
  .hash (.kdf .x3dh) (.pair d₁ (bif o then .pair d₂ d₄ else d₂)) d₃

/-- Bob's record of block 1: his session key and Alice's initial message. -/
theorem sig_bob1_rec_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).upd ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x (sigRec1 n m V D pm (.bob o) x) =
      some (.pair (sigX3 n m V K q D I H pm o
          (.hash SHs.dhD (.fst .input) (.name (.inl SSym.spk) x.1))
          (.hash SHs.dhD (.fst (.snd .input)) (.name (.inl SSym.ikB) x.1))
          (.hash SHs.dhD (.fst (.snd .input)) (.name (.inl SSym.spk) x.1))
          (.hash SHs.dhD (.fst (.snd .input)) (.var (sigCell n m V D pm (.bob o) x ⟨0, by cases o <;> decide⟩))))
        .input) := by
  rw [show sigRec1 n m V D pm (.bob o) x = sigRec n m V D pm
    ⟨.bob o, ⟨1, by cases pm <;> cases o <;> exact (by decide : 1 < 7)⟩⟩ x from rfl, sig_upd_rec_eq]
  cases pm <;> cases o <;> rfl

/-- Alice's record of block 1: her session key, her ratchet key and the signed prekey of the
bundle. -/
theorem sig_alice1_rec_eq (o : Bool) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).upd ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩ x
        (sigRec1 n m V D pm (.alice o) x) =
      some (.pair (sigX3 n m V K q D I H pm o
          (.hash SHs.dhE (.fst .input) (.name (.inl SSym.ikA) x.1))
          (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.ikB) x.1)) (sigEph n m V K q D I H pm o .ek x))
          (.hash SHs.dhE (.fst .input) (sigEph n m V K q D I H pm o .ek x))
          (.hash SHs.dhE (.var (sigCell n m V D pm (.alice o) x ⟨0, by cases o <;> decide⟩))
            (sigEph n m V K q D I H pm o .ek x)))
        (.pair (sigEph n m V K q D I H pm o .ra1 x) (.fst .input))) := by
  rw [show sigRec1 n m V D pm (.alice o) x = sigRec n m V D pm
    ⟨.alice o, ⟨1, by cases pm <;> cases o <;> exact (by decide : 1 < 6)⟩⟩ x from rfl, sig_upd_rec_eq]
  cases pm <;> cases o <;> rfl

/-- Alice's record of block 1 in the rewritten cut: the signed prekey of the bundle is
`pk(spk[i])`. -/
theorem sig_alice1_repl_rec_eq (o : Bool) (x : Fin n × Fin m) :
    (signalRepl n m V K q D I H pm).upd ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩ x
        (sigRec1 n m V D pm (.alice o) x) =
      some (.pair (sigX3 n m V K q D I H pm o
          (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.spk) x.1)) (.name (.inl SSym.ikA) x.1))
          (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.ikB) x.1)) (sigEph n m V K q D I H pm o .ek x))
          (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.spk) x.1)) (sigEph n m V K q D I H pm o .ek x))
          (.hash SHs.dhE (.var (sigCell n m V D pm (.alice o) x ⟨0, by cases o <;> decide⟩))
            (sigEph n m V K q D I H pm o .ek x)))
        (.pair (sigEph n m V K q D I H pm o .ra1 x) (.fn SFn.pk (.name (.inl SSym.spk) x.1)))) := by
  rw [sigRepl_upd, show sigPh n m V D pm ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩ x = false from rfl,
    Bool.cond_false, sig_alice1_rec_eq]
  cases pm <;> cases o <;> simp [sigOld, sigNew, STm.replace, sigX3, sigEph, sigCell]

/-- Bob's record of block 1 in the rewritten cut. -/
theorem sig_bob1_repl_rec_eq (o : Bool) (x : Fin n × Fin m) :
    (signalRepl n m V K q D I H pm).upd ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x
        (sigRec1 n m V D pm (.bob o) x) =
      (signalSqR n m V K q D I H pm).upd ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x
        (sigRec1 n m V D pm (.bob o) x) := by
  rw [sigRepl_upd, show sigPh n m V D pm ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x = false from rfl,
    Bool.cond_false]
  have h1 : sigOld n m V K q D I H pm ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x = .input := rfl
  have h2 : sigNew n m V K q D I H pm ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x = .input := rfl
  rw [h1, h2]
  cases (signalSqR n m V K q D I H pm).upd ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x
    (sigRec1 n m V D pm (.bob o) x) <;> simp [STm.replace_self]

/-- The condition of the rewritten cut at a block of Alice or Bob is that of Signal. -/
theorem sig_repl_cond_ne_leak (a : (sActs n m).Act) (x : Fin n × Fin m) (ha : a.1 ≠ .leak) :
    (signalRepl n m V K q D I H pm).cond a x = (signalSqR n m V K q D I H pm).cond a x := by
  obtain ⟨r, b⟩ := a
  rw [sigRepl_cond]
  rcases r with o | o | _
  · rfl
  · rfl
  · exact absurd rfl ha

/-- The output of the rewritten cut at a block of Alice or Bob other than Alice's block 1 is
that of Signal. -/
theorem sig_repl_out_ne (a : (sActs n m).Act) (x : Fin n × Fin m) (ha : a.1 ≠ .leak)
    (h1 : sigOld n m V K q D I H pm a x = .input) :
    (signalRepl n m V K q D I H pm).out a x = (signalSqR n m V K q D I H pm).out a x := by
  obtain ⟨r, b⟩ := a
  have hn : sigNew n m V K q D I H pm ⟨r, b⟩ x = .input := by
    rcases r with o | o | _
    · simp only [sigOld] at h1
      simp only [sigNew]
      split_ifs with hb
      · simp [hb] at h1
      · rfl
    · rfl
    · rfl
  rw [sigRepl_out, h1, hn, STm.replace_self]
  rcases r with o | o | _
  · rfl
  · rfl
  · exact absurd rfl ha

/-! ## Executed steps at the oracle -/

/-- The cell values of the rewritten cut at the oracle after a history. -/
noncomputable abbrev sigCV (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H) :=
  (signalReplRO n m V K q D I H pm cap).cellVal ν ((signalReplRO n m V K q D I H pm cap).storeOf ν h)

/-- The entries of the table of the rewritten cut at the oracle after a history. -/
noncomputable abbrev sigTbl (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)) :=
  tblEntries (sigCV n m V K q D I H pm cap ν h (SFl).cellsP.roTbl)

/-- The table cell holds the list of its entries. -/
theorem sigCV_tbl (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    sigCV n m V K q D I H pm cap ν h (SFl).cellsP.roTbl = tblMsg (sigTbl n m V K q D I H pm cap ν h) := by
  obtain ⟨l, hl⟩ := SqProtoS.withRO_tbl_storeOf (signalRepl n m V K q D I H pm)
    (sigRO n m V K q D I H cap) ν h
  simp only [sigTbl, sigCV] at hl ⊢
  rw [hl, tblEntries_tblMsg]

/-- The value and the sites of a term of an instance `(a, i)` at the input `inp`, read on the
cells and the table after the history `h`. -/
noncomputable abbrev sigRV (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : Fin n × Fin m) (inp : SqMsg (roFun n m V K q D I H)) (t : SigTm n m V K q D I H pm) :
    SqMsg (roFun n m V K q D I H) ×
      (ℕ × List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H))) :=
  (SqProtoS.liftC t).roEval (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp (sigCV n m V K q D I H pm cap ν h)
    (0, sigTbl n m V K q D I H pm cap ν h)

variable {n m V K q D I H pm} in
/-- The table after an executed instance extends the list of the sites of its condition and of
its output. -/
theorem sig_tbl_step (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : Fin n × Fin m) (inp out : SqMsg (roFun n m V K q D I H)) :
    ∀ e ∈ ((SqProtoS.liftC ((signalRepl n m V K q D I H pm).out a i)).roEval
        (sigRO n m V K q D I H cap) ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp
        (sigCV n m V K q D I H pm cap ν pre)
        (sigRV n m V K q D I H pm cap ν pre a i inp ((signalRepl n m V K q D I H pm).cond a i)).2).2.2,
      e ∈ sigTbl n m V K q D I H pm cap ν (⟨.inl a, i, inp, true, out⟩ :: pre) := by
  intro e he
  obtain ⟨l', hl'⟩ := SqProtoS.withRO_tbl_eval (signalRepl n m V K q D I H pm)
    (sigRO n m V K q D I H cap) a i ν inp (sigCV n m V K q D I H pm cap ν pre)
    (sigTbl n m V K q D I H pm cap ν pre) (sigCV_tbl n m V K q D I H pm cap ν pre)
  have hst : sigCV n m V K q D I H pm cap ν (⟨.inl a, i, inp, true, out⟩ :: pre)
      (SFl).cellsP.roTbl = ((signalRepl n m V K q D I H pm).roThread (sigRO n m V K q D I H cap)
        a i).2.2.eval ν inp (sigCV n m V K q D I H pm cap ν pre) := by
    simp only [sigCV, SqProtoS.storeOf, ↓reduceIte]
    erw [SqProtoS.cellVal_updStore]
    rfl
  simp only [sigTbl]
  rw [hst, hl', tblEntries_tblMsg]
  exact List.mem_append_right _ he

variable {n m V K q D I H pm} in
/-- **An executed receipt at the oracle.** At an executed instance of a block whose condition is
`sigRecv i c mk`, the decryption of `c` under the message key read by the sites of `mk` carries
the associated data of the pair, and the entries read by those sites are in the table after the
instance. -/
theorem sig_recv_step (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : Fin n × Fin m) (inp out : SqMsg (roFun n m V K q D I H)) (c mk : SigTm n m V K q D I H pm)
    (hcond : (signalRepl n m V K q D I H pm).cond a i = sigRecv n m V K q D I H pm i.1 c mk)
    (hc : c.siteFree (sigRO n m V K q D I H cap) = true)
    (hR : (signalReplRO n m V K q D I H pm cap).Reach ν (⟨.inl a, i, inp, true, out⟩ :: pre)) :
    sigDecAdOf n m V K q D I H pm (H SHs.dec ((SqProtoS.liftC c).eval ν inp (sigCV n m V K q D I H pm cap ν pre))
        (sigRV n m V K q D I H pm cap ν pre a i inp mk).1) =
        (SqProtoS.liftC (sigAdC n m V K q D I H pm i.1)).eval ν inp (sigCV n m V K q D I H pm cap ν pre) ∧
      ∀ e ∈ (sigRV n m V K q D I H pm cap ν pre a i inp mk).2.2,
        e ∈ sigTbl n m V K q D I H pm cap ν (⟨.inl a, i, inp, true, out⟩ :: pre) := by
  obtain ⟨-, -, hx⟩ := hR.cons_inv _ pre rfl
  have hex := (congrArg Entry.exec hx).symm
  simp only [SqProtoS.stepEntry] at hex
  have hcv := (Bool.and_eq_true _ _ ▸ hex).2
  simp only [SqProtoS.condVal] at hcv
  rw [SqProtoS.withRO_cond_eval (signalRepl n m V K q D I H pm) (sigRO n m V K q D I H cap) a i ν inp
    _ _ (sigCV_tbl n m V K q D I H pm cap ν pre), hcond] at hcv
  obtain ⟨h1, h2⟩ := sig_recv_roEval cap a i c mk hc ν inp _ _ hcv
  refine ⟨h1, fun e he => sig_tbl_step cap ν pre a i inp out e ?_⟩
  obtain ⟨l₂, h₂⟩ := STm.roEval_suffix (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
    (SqProtoS.liftC ((signalRepl n m V K q D I H pm).out a i))
    (sigRV n m V K q D I H pm cap ν pre a i inp ((signalRepl n m V K q D I H pm).cond a i)).2
  rw [h₂]
  refine List.mem_append_right _ ?_
  simp only [sigRV] at h2 ⊢
  rw [hcond, h2]
  exact he

variable {n m V K q D I H pm} in
/-- The output of an executed instance is the value of its output term at the oracle. -/
theorem sig_out_of_reach (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : Fin n × Fin m) (inp out : SqMsg (roFun n m V K q D I H))
    (hR : (signalReplRO n m V K q D I H pm cap).Reach ν (⟨.inl a, i, inp, true, out⟩ :: pre)) :
    out = ((SqProtoS.liftC ((signalRepl n m V K q D I H pm).out a i)).roEval (sigRO n m V K q D I H cap)
      ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
      (sigRV n m V K q D I H pm cap ν pre a i inp ((signalRepl n m V K q D I H pm).cond a i)).2).1 := by
  obtain ⟨-, -, hx⟩ := hR.cons_inv _ pre rfl
  have hex := (congrArg Entry.exec hx).symm
  have hout := congrArg Entry.out hx
  simp only [SqProtoS.stepEntry] at hex hout
  rw [← hex] at hout
  simp only [↓reduceIte] at hout
  rw [hout]
  exact SqProtoS.withRO_out_eval (signalRepl n m V K q D I H pm) (sigRO n m V K q D I H cap) a i ν inp
    _ _ (sigCV_tbl n m V K q D I H pm cap ν pre)

variable {n m V K q D I H pm} in
/-- **An executed sending block at the oracle.** At an executed instance whose condition has no
site and whose output is `enc(PT, MK)` or `⟨PK, enc(PT, MK)⟩` with `PT`, `PK` without site, the
output carries the encryption of `PT` under the message key read by the sites of `MK`, and the
entries read by those sites are in the table after the instance. -/
theorem sig_enc_step (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (a : (sActs n m).Act)
    (i : Fin n × Fin m) (inp out : SqMsg (roFun n m V K q D I H))
    (PK PT MK : SigTm n m V K q D I H pm) (pr : Bool)
    (hcond : ((signalRepl n m V K q D I H pm).cond a i).siteFree (sigRO n m V K q D I H cap) = true)
    (hout : (signalRepl n m V K q D I H pm).out a i =
      bif pr then .pair PK (.hash SHs.enc PT MK) else .hash SHs.enc PT MK)
    (hPK : PK.siteFree (sigRO n m V K q D I H cap) = true)
    (hPT : PT.siteFree (sigRO n m V K q D I H cap) = true)
    (hR : (signalReplRO n m V K q D I H pm cap).Reach ν (⟨.inl a, i, inp, true, out⟩ :: pre)) :
    (bif pr then out.snd else out) =
        H SHs.enc ((SqProtoS.liftC PT).eval ν inp (sigCV n m V K q D I H pm cap ν pre))
          (sigRV n m V K q D I H pm cap ν pre a i inp MK).1 ∧
      ∀ e ∈ (sigRV n m V K q D I H pm cap ν pre a i inp MK).2.2,
        e ∈ sigTbl n m V K q D I H pm cap ν (⟨.inl a, i, inp, true, out⟩ :: pre) := by
  have sf := fun (t : SigTm n m V K q D I H pm) (ht : t.siteFree (sigRO n m V K q D I H cap) = true) =>
    STm.roEval_of_siteFree (sigRO n m V K q D I H cap)
      ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
      (SqProtoS.liftC t) (by rw [SqProtoS.siteFree_liftC]; exact ht)
  have hc0 : (sigRV n m V K q D I H pm cap ν pre a i inp ((signalRepl n m V K q D I H pm).cond a i)).2 =
      (0, sigTbl n m V K q D I H pm cap ν pre) := by
    simp only [sigRV]
    rw [sf _ hcond]
  have henc := STm.roEval_hash_of_not_ro (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, i⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
    SHs.enc (SqProtoS.liftC PT) (SqProtoS.liftC MK) rfl
  have hval := sig_out_of_reach cap ν pre a i inp out hR
  have htb := sig_tbl_step (pm := pm) cap ν pre a i inp out
  rw [hc0, hout] at hval htb
  cases pr
  · simp only [Bool.cond_false, SqProtoS.liftC_hash, henc, sf PT hPT] at hval htb ⊢
    exact ⟨hval, htb⟩
  · simp only [Bool.cond_true, SqProtoS.liftC_pair, SqProtoS.liftC_hash, STm.roEval_pair, henc,
      sf PT hPT, sf PK hPK] at hval htb ⊢
    exact ⟨by rw [hval]; rfl, htb⟩

/-! ## The records of block 1 -/

/-- A term whose hash subterms are of no oracle symbol has no site. -/
theorem sig_siteFree_of_hashSubs (cap : ℕ) :
    ∀ t : SigTm n m V K q D I H pm, (∀ e ∈ t.hashSubs, (sigRO n m V K q D I H cap).isRO e.1 = false) →
      t.siteFree (sigRO n m V K q D I H cap) = true := by
  intro t
  induction t with
  | hash h t k iht ihk =>
    intro ht
    simp only [STm.hashSubs, List.mem_cons, List.mem_append, forall_eq_or_imp] at ht
    simp [STm.siteFree, ht.1, iht fun e he => ht.2 e (Or.inl he), ihk fun e he => ht.2 e (Or.inr he)]
  | fn f t ih => exact fun ht => by simpa [STm.siteFree] using ih ht
  | fst t ih => exact fun ht => by simpa [STm.siteFree] using ih ht
  | snd t ih => exact fun ht => by simpa [STm.siteFree] using ih ht
  | pair t u iht ihu =>
    intro ht
    simp only [STm.hashSubs, List.mem_append] at ht
    simp [STm.siteFree, iht fun e he => ht e (Or.inl he), ihu fun e he => ht e (Or.inr he)]
  | eq t u iht ihu =>
    intro ht
    simp only [STm.hashSubs, List.mem_append] at ht
    simp [STm.siteFree, iht fun e he => ht e (Or.inl he), ihu fun e he => ht e (Or.inr he)]
  | ite c t e ihc iht ihe =>
    intro ht
    simp only [STm.hashSubs, List.mem_append] at ht
    simp [STm.siteFree, ihc fun x hx => ht x (Or.inl (Or.inl hx)),
      iht fun x hx => ht x (Or.inl (Or.inr hx)), ihe fun x hx => ht x (Or.inr hx)]
  | _ => exact fun _ => rfl

/-- The record of block `b` of session `y` is updated by no other instance of Signal. -/
theorem sig_upd_rec_ne (a b : (sActs n m).Act) (x y : Fin n × Fin m)
    (hne : (⟨a, x⟩ : (a : (sActs n m).Act) × (sActs n m).Ix a) ≠ ⟨b, y⟩) :
    (signalSqR n m V K q D I H pm).upd a x (sigRec n m V D pm b y) = none := by
  obtain ⟨ra, ba⟩ := a
  obtain ⟨rb, bb⟩ := b
  simp only [sigRec, signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
    FlowDescT.toSqST, Option.map_eq_none_iff]
  split_ifs with hok hc
  · exfalso
    simp only [FlowDescT.cellB] at hc
    obtain ⟨rfl, hc⟩ := hc
    exact absurd rfl hne
  · unfold FlowDescT.insUpd
    split
    · rfl
    · split
      · rename_i h
        exact absurd (congrArg Sigma.fst h) Sum.inl_ne_inr
      · rfl
  all_goals exact absurd trivial hok

/-- The record of block `b` of session `y` is updated by no other instance of the rewritten
cut. -/
theorem sig_repl_upd_rec_ne (a b : (sActs n m).Act) (x y : Fin n × Fin m)
    (hne : (⟨a, x⟩ : (a : (sActs n m).Act) × (sActs n m).Ix a) ≠ ⟨b, y⟩) :
    (signalRepl n m V K q D I H pm).upd a x (sigRec n m V D pm b y) = none := by
  rw [sigRepl_upd]
  cases sigPh n m V D pm a x <;> simp [sig_upd_rec_ne n m V K q D I H pm a b x y hne]

/-- The record of block `b` of session `y` is updated by no other instance of the rewritten cut
at the oracle. -/
theorem sig_ro_upd_rec_ne (cap : ℕ) (b : (sActs n m).Act) (y : Fin n × Fin m)
    (a : ((sActs n m).withRO q).Act) (x : ((sActs n m).withRO q).Ix a)
    (hne : (⟨a, x⟩ : (a : ((sActs n m).withRO q).Act) × ((sActs n m).withRO q).Ix a) ≠
      ⟨.inl b, y⟩) :
    (signalReplRO n m V K q D I H pm cap).upd a x (CellSig.embRef (sigRec n m V D pm b y)) = none := by
  rcases a with a | k
  · exact SqProtoS.withRO_upd_none _ _ a x _
      (sig_repl_upd_rec_ne n m V K q D I H pm a b x y fun h => hne (by cases h; rfl))
  · rfl

/-- The updates of an instance of the rewritten cut at the cells other than its record have no
site. -/
theorem sig_repl_upd_other_siteFree (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (r : CRef (SFl).cellsP) (hr : r ≠ sigRec n m V D pm a x) (u : SigTm n m V K q D I H pm)
    (hu : (signalRepl n m V K q D I H pm).upd a x r = some u) :
    u.siteFree (sigRO n m V K q D I H cap) = true := by
  rw [sigRepl_upd] at hu
  cases hph : sigPh n m V D pm a x
  · rw [hph] at hu
    simp only [Bool.cond_false, Option.map_eq_some_iff] at hu
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    rw [STm.siteFree_replace _ _ _ (sigOld_ok n m V K q D I H pm cap a x).2.1
      (sigNew_ok n m V K q D I H pm cap a x).2.1]
    exact sig_siteFree_of_hashSubs n m V K q D I H pm cap u₀
      (sig_upd_other_noRO n m V K q D I H pm cap a x r hr u₀ hu₀)
  · rw [hph] at hu
    simp at hu

variable {n m V K q D I H pm} in
/-- **An executed block 1 at the oracle.** At an executed instance of block 1 whose condition and
output have no site and whose record is `⟨kdf_x3dh(LAB, DH3), REST⟩` with pieces without site,
the record after it holds the session key read by the `x3dh` site, whose entry is in the table
after the instance. -/
theorem sig_rec1_step (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (r : SRole) (hb : 1 < sLen r)
    (x : Fin n × Fin m) (inp out : SqMsg (roFun n m V K q D I H))
    (LAB DH3 REST : SigTm n m V K q D I H pm)
    (hu : (signalRepl n m V K q D I H pm).upd ⟨r, ⟨1, hb⟩⟩ x (sigRec1 n m V D pm r x) =
      some (.pair (.hash (.kdf .x3dh) LAB DH3) REST))
    (hLAB : LAB.siteFree (sigRO n m V K q D I H cap) = true)
    (hDH3 : DH3.siteFree (sigRO n m V K q D I H cap) = true)
    (hREST : REST.siteFree (sigRO n m V K q D I H cap) = true)
    (hcond : ((signalRepl n m V K q D I H pm).cond ⟨r, ⟨1, hb⟩⟩ x).siteFree
      (sigRO n m V K q D I H cap) = true)
    (hout : ((signalRepl n m V K q D I H pm).out ⟨r, ⟨1, hb⟩⟩ x).siteFree
      (sigRO n m V K q D I H cap) = true) :
    ∃ SK, sigCV n m V K q D I H pm cap ν (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp, true, out⟩ :: pre)
        (CellSig.embRef (sigRec1 n m V D pm r x)) =
        .pair SK ((SqProtoS.liftC REST).eval ν inp (sigCV n m V K q D I H pm cap ν pre)) ∧
      (.pair (sigTagV n m V K q D I H (.kdf .x3dh))
        (.pair ((SqProtoS.liftC LAB).eval ν inp (sigCV n m V K q D I H pm cap ν pre))
          ((SqProtoS.liftC DH3).eval ν inp (sigCV n m V K q D I H pm cap ν pre))), SK) ∈
        sigTbl n m V K q D I H pm cap ν (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp, true, out⟩ :: pre) := by
  set a : (sActs n m).Act := ⟨r, ⟨1, hb⟩⟩ with ha
  have sf := fun (t : SigTm n m V K q D I H pm) (ht : t.siteFree (sigRO n m V K q D I H cap) = true) =>
    STm.roEval_of_siteFree (sigRO n m V K q D I H cap)
      ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, x⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
      (SqProtoS.liftC t) (by rw [SqProtoS.siteFree_liftC]; exact ht)
  have hoth : ∀ (r' : CRef (SFl).cellsP) (u' : SigTm n m V K q D I H pm), r' ≠ sigRec1 n m V D pm r x →
      (signalRepl n m V K q D I H pm).upd a x r' = some u' →
      u'.siteFree (sigRO n m V K q D I H cap) = true := fun r' u' hr' hu' =>
    sig_repl_upd_other_siteFree n m V K q D I H pm cap a x r' hr' u' hu'
  obtain ⟨h1, h2⟩ := SqProtoS.withRO_upd_single (signalRepl n m V K q D I H pm)
    (sigRO n m V K q D I H cap) a x ν inp (sigCV n m V K q D I H pm cap ν pre)
    (sigTbl n m V K q D I H pm cap ν pre) (sigCV_tbl n m V K q D I H pm cap ν pre) _ _ hu hoth
  simp only [sf _ hcond, sf _ hout, SqProtoS.liftC_pair] at h1 h2
  have hx3 := STm.roEval_deriv (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, x⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
    (.kdf .x3dh) (SqProtoS.liftC LAB) (SqProtoS.liftC DH3) rfl
    (by rw [SqProtoS.siteFree_liftC]; exact hLAB) (0, sigTbl n m V K q D I H pm cap ν pre) _ []
    (STm.deriv_of_siteFree (sigRO n m V K q D I H cap) _ ν inp _ (SqProtoS.liftC DH3)
      (by rw [SqProtoS.siteFree_liftC]; exact hDH3) _)
  rw [sigTag_eval] at hx3
  obtain ⟨w, hw, hmem⟩ := hx3
  have hw' : w = (SqProtoS.liftC DH3).eval ν inp (sigCV n m V K q D I H pm cap ν pre) := by
    simpa [STm.Deriv, sf DH3 hDH3] using hw
  subst hw'
  have hpair := STm.roEval_pair (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, x⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
    (0, sigTbl n m V K q D I H pm cap ν pre) (SqProtoS.liftC (.hash (SHs.kdf .x3dh) LAB DH3))
    (SqProtoS.liftC REST)
  simp only [hpair, sf REST hREST] at h1 h2
  obtain ⟨t, ht, hte⟩ := Option.map_eq_some_iff.mp h1
  refine ⟨((SqProtoS.liftC (.hash (SHs.kdf .x3dh) LAB DH3)).roEval (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, x⟩)) ν inp
    (sigCV n m V K q D I H pm cap ν pre) (0, sigTbl n m V K q D I H pm cap ν pre)).1, ?_, ?_⟩
  · simp only [sigCV, SqProtoS.storeOf, ↓reduceIte]
    have hu' : (signalReplRO n m V K q D I H pm cap).upd (Sum.inl a) x
        (CellSig.embRef (sigRec1 n m V D pm r x)) = some t := ht
    erw [SqProtoS.cellVal_updStore]
    rw [hu']
    exact hte
  · have htb : sigTbl n m V K q D I H pm cap ν (⟨.inl a, x, inp, true, out⟩ :: pre) =
        ((SqProtoS.liftC (.hash (SHs.kdf .x3dh) LAB DH3)).roEval (sigRO n m V K q D I H cap)
          ((sigRO n m V K q D I H cap).siteAns (.inl ⟨a, x⟩)) ν inp
          (sigCV n m V K q D I H pm cap ν pre) (0, sigTbl n m V K q D I H pm cap ν pre)).2.2 := by
      simp only [sigTbl, sigCV, SqProtoS.storeOf, ↓reduceIte]
      have hu' : (signalReplRO n m V K q D I H pm cap).upd (Sum.inl a) x (SFl).cellsP.roTbl =
          some ((signalRepl n m V K q D I H pm).roThread (sigRO n m V K q D I H cap) a x).2.2 := rfl
      erw [SqProtoS.cellVal_updStore]
      rw [hu']
      dsimp only
      erw [h2, tblEntries_tblMsg]
    rw [htb]
    exact hmem

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

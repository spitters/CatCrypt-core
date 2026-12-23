/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalChainSec
public import CatCryptCore.Squirrel.Examples.SignalChainDec
public import CatCryptCore.Squirrel.Examples.SignalChainEnc
public import CatCryptCore.Squirrel.Tactic.SqHist

/-!
# The receipts of Signal at the core

Along a reachable history of Signal's rewritten cut at the oracle at the group instance, with the
formulas of secrecy, of the gap Diffie-Hellman rule, of distinct table values and of INT-CTXT of
the message-key sites, an executed receipt decrypts a ciphertext of an executed sending block
whose message key derives along the same steps from the same session key. The session key of a
record of block 1 is the value of an `x3dh` entry whose key has the value `g^(ab)` of the pair as
its first Diffie-Hellman component and whose label has the shape of the variant, so two records
with the same session key belong to the same pair and variant.

## Main results

* `SignalAuth.sigEncTags`, `SignalAuth.sig_encMk_deriv` — the steps of the message key of a
  sending block.
* `SignalAuth.sig_rec_stable` — the record of block 1 keeps its value.
* `SignalAuth.SigX3Key`, `SignalAuth.sig_x3_alice`, `SignalAuth.sig_bob1_inp`,
  `SignalAuth.sig_x3_bob`, `SignalAuth.sig_x3_role` — the `x3dh` entry of a session key; Bob's
  first Diffie-Hellman value is that of the pair by his check of Alice's identity key.
* `SignalAuth.sig_same_pair` — two records with the same session key have the same pair and
  variant.
* `SignalAuth.sig_send_deriv`, `SignalAuth.sig_recv_sender` — the sender of a receipt derives
  its message key along the same steps from the same session key.
* `SignalAuth.sig_dep_blk` — the blocks of a session run in order.
* `SignalAuth.sig_bob_core`, `SignalAuth.sig_alice_core`, `SignalAuth.sig_msgB_core` — the four
  correspondences at the executed receipts: Bob authenticates Alice, Alice authenticates Bob and
  receives his message, and Bob receives Alice's messages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

namespace Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

section Generic

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The tags of the steps of the message key of a sending block, from the message key to the
session key: a chain step and a root step for `m1`, two chain steps and a root step for `m2`, a
chain step and two root steps for `m3`, a chain step and three root steps for `m4`. -/
def sigEncTags : SRole → ℕ → List (SqMsg (roFun n m V K q D I H))
  | .alice _, 2 => [sigTagV n m V K q D I H (.kdf .chain), sigTagV n m V K q D I H (.kdf .root)]
  | .alice _, 3 => [sigTagV n m V K q D I H (.kdf .chain), sigTagV n m V K q D I H (.kdf .chain),
      sigTagV n m V K q D I H (.kdf .root)]
  | .alice _, 5 => [sigTagV n m V K q D I H (.kdf .chain), sigTagV n m V K q D I H (.kdf .root),
      sigTagV n m V K q D I H (.kdf .root), sigTagV n m V K q D I H (.kdf .root)]
  | .bob _, 5 => [sigTagV n m V K q D I H (.kdf .chain), sigTagV n m V K q D I H (.kdf .root),
      sigTagV n m V K q D I H (.kdf .root)]
  | _, _ => []

variable {n m V K q D I H pm} in
/-- **The chain of the message key of a sending block.** The sites of the message key of a
sending block derive it from the session key of its record along steps with the tags
`sigEncTags`. -/
theorem sig_encMk_deriv (cap : ℕ) (site : ℕ → STm (roNames n m V K q) (roFun n m V K q D I H)
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl))
    (ν : NameVal (roNames n m V K q)) (inp : SqMsg (roFun n m V K q D I H))
    (ρ : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (st : ℕ × List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)))
    (az : (sActs n m).Act) (iz : Fin n × Fin m) (henc : sigEncBlk az.1 az.2.val = true) :
    ∃ Lz : List (SqMsg (roFun n m V K q D I H) × SqMsg (roFun n m V K q D I H)),
      Lz.map Prod.fst = sigEncTags n m V K q D I H az.1 az.2.val ∧
      STm.Deriv ((SqProtoS.liftC (sigEncMk n m V K q D I H pm az iz)).roEval
          (sigRO n m V K q D I H cap) site ν inp ρ st).2.2
        ((SqProtoS.liftC (sigSK n m V K q D I H pm az.1 iz)).eval ν inp ρ) Lz
        ((SqProtoS.liftC (sigEncMk n m V K q D I H pm az iz)).roEval
          (sigRO n m V K q D I H cap) site ν inp ρ st).1 := by
  obtain ⟨r, bl⟩ := az
  rcases r with o | o | _
  · have hd := sig_deriv_mk cap site ν inp ρ st (sigSK n m V K q D I H pm (.alice o) iz)
      (sigD1A n m V K q D I H pm o iz)
      (.hash SHs.dhD (.fst (.var (sigCell n m V D pm (.alice o) iz ⟨4, by cases o <;> decide⟩)))
        (.fst (.snd (sigR1 n m V K q D I H pm (.alice o) iz))))
      (.hash SHs.dhE (.fst (.var (sigCell n m V D pm (.alice o) iz ⟨4, by cases o <;> decide⟩)))
        (sigEph n m V K q D I H pm o .ra2 iz)) rfl rfl rfl rfl
    cases pm <;> cases o <;> fin_cases bl <;>
      first
      | exact absurd henc (by decide)
      | exact ⟨_, rfl, hd.1⟩
      | exact ⟨_, rfl, hd.2.1⟩
      | exact ⟨_, rfl, hd.2.2.2⟩
  · have hd := sig_deriv_mk cap site ν inp ρ st (sigSK n m V K q D I H pm (.bob o) iz)
      (sigD1B n m V K q D I H pm o iz)
      (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q D I H pm (.bob o) iz))))
        (sigEph n m V K q D I H pm o .rb1 iz)) (sigD1B n m V K q D I H pm o iz) rfl rfl rfl rfl
    cases pm <;> cases o <;> fin_cases bl <;>
      first
      | exact absurd henc (by decide)
      | exact ⟨_, rfl, hd.2.2.1⟩
  · cases pm <;> fin_cases bl <;> exact absurd henc (by decide)

end Generic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open SignalFlow SignalRO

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

/-- **The record of block 1 keeps its value.** Along a reachable history with an executed
block 1 of the session `x` of the role `r`, the record of that block holds the value it holds
after the block: constancy (`SqProtoS.cellVal_storeOf_eq_cons_histBefore`) at a cell that no other
instance updates, by `sq_hist`. -/
theorem sig_rec_stable (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h) (r : SRole) (hb : 1 < sLen r) (x : Fin n × Fin m)
    (inp₁ out₁ : GMsg) (h₁ : (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ h) :
    sigCV n m V K q (G ⊕ L) GI GH pm cap ν h (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x)) =
      sigCV n m V K q (G ⊕ L) GI GH pm cap ν (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ ::
        histBefore h ⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩)
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x)) := by
  sq_hist [sig_ro_upd_rec_ne n m V K q (G ⊕ L) GI GH pm cap ⟨r, ⟨1, hb⟩⟩ x]

/-- The key of the `x3dh` entry of a session of the pair `i` of variant `o`: its label has the
value `g^(ab)` of the pair as first component and the shape of the variant, a pair with the
one-time prekey and a group element without. -/
def SigX3Key (ν : NameVal (roNames n m V K q)) (i : Fin n) (o : Bool) (Kk : GMsg) : Prop :=
  ∃ Kl Kd : GMsg, Kk = .pair Kl Kd ∧ Kl.fst = (GSp i).dhVal ν ∧
    (o = true → ∃ A B : GMsg, Kl.snd = .pair A B) ∧ (o = false → ∃ g, Kl.snd = .dat g)

/-- **The `x3dh` entry of Alice's session key.** Along a reachable history with an executed
block 1 of Alice's session `x` of variant `o`, the session key of its record is the value of an
`x3dh` entry of the table whose key is that of the pair and variant. -/
theorem sig_x3_alice (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h) (o : Bool) (hb : 1 < sLen (.alice o)) (x : Fin n × Fin m)
    (inp₁ out₁ : GMsg) (h₁ : (⟨.inl ⟨.alice o, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ h) :
    ∃ Kk, SigX3Key n m V K q gpow dh ekey prf aux ν x.1 o Kk ∧
      (.pair (.bool true) Kk, (sigCV n m V K q (G ⊕ L) GI GH pm cap ν h
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm (.alice o) x))).fst) ∈
        sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h := by
  have hRb := hR.cons_histBefore _ h₁
  have hsf : ∀ t : SigTm n m V K q (G ⊕ L) GI GH pm,
      (∀ e ∈ t.hashSubs, (GRd cap).isRO e.1 = false) → t.siteFree (GRd cap) = true :=
    sig_siteFree_of_hashSubs n m V K q (G ⊕ L) GI GH pm cap
  have hcond : ((signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.alice o, ⟨1, hb⟩⟩ x).siteFree
      (GRd cap) = true := by
    rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
  have hout : ((signalRepl n m V K q (G ⊕ L) GI GH pm).out ⟨.alice o, ⟨1, hb⟩⟩ x).siteFree
      (GRd cap) = true := by
    rw [sigRepl_out, STm.siteFree_replace _ _ _ (by cases pm <;> cases o <;> rfl) (by cases o <;> rfl)]
    cases pm <;> cases o <;> rfl
  obtain ⟨SK, hrec, hmem⟩ := sig_rec1_step cap ν
    (histBefore h ⟨.inl ⟨.alice o, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩) (.alice o) hb x inp₁ out₁
    (.pair (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.spk) x.1)) (.name (.inl SSym.ikA) x.1))
      (bif o then .pair
        (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.ikB) x.1))
          (sigEph n m V K q (G ⊕ L) GI GH pm o .ek x))
        (.hash SHs.dhE (.var (sigCell n m V (G ⊕ L) pm (.alice o) x ⟨0, by cases o <;> decide⟩))
          (sigEph n m V K q (G ⊕ L) GI GH pm o .ek x))
      else .hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.ikB) x.1))
          (sigEph n m V K q (G ⊕ L) GI GH pm o .ek x)))
    (.hash SHs.dhE (.fn SFn.pk (.name (.inl SSym.spk) x.1))
      (sigEph n m V K q (G ⊕ L) GI GH pm o .ek x))
    (.pair (sigEph n m V K q (G ⊕ L) GI GH pm o .ra1 x) (.fn SFn.pk (.name (.inl SSym.spk) x.1)))
    (sig_alice1_repl_rec_eq n m V K q (G ⊕ L) GI GH pm o x)
    (by cases pm <;> cases o <;> rfl) rfl rfl hcond hout
  have hm := SqProtoS.withRO_tbl_mono _ _ ν h _ h₁ _ hmem
  rw [sig_rec_stable n m V K q gpow dh ekey prf aux pm cap ν h hR (.alice o) hb x inp₁ out₁ h₁, hrec]
  refine ⟨_, ?_, hm⟩
  refine ⟨_, _, rfl, rfl, fun ho => ?_, fun ho => ?_⟩
  · subst ho; exact ⟨_, _, rfl⟩
  · subst ho; exact ⟨_, rfl⟩

/-- At an executed block 1 of Bob's session `x` after a reachable history, the first component
of the input is Alice's identity key of the pair. -/
theorem sig_bob1_inp (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)) (o : Bool)
    (hb : 1 < sLen (.bob o)) (x : Fin n × Fin m) (inp₁ out₁ : GMsg)
    (hR : (GRO cap).Reach ν ((⟨.inl ⟨.bob o, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) GMsg) :: pre)) :
    inp₁.fst = .dat (.inl (gpow (ν (.inl SSym.ikA) x.1))) := by
  obtain ⟨-, -, hx⟩ := hR.cons_inv _ pre rfl
  have hc := congrArg Entry.exec hx
  simp only [SqProtoS.stepEntry] at hc
  have hcv := ((Bool.and_eq_true _ _).mp hc.symm).2
  unfold SqProtoS.condVal at hcv
  have hcond : (GRO cap).cond (Sum.inl ⟨.bob o, ⟨1, hb⟩⟩ : ((sActs n m).withRO q).Act) x =
      SqProtoS.liftC ((signalSqR n m V K q (G ⊕ L) GI GH pm).cond
        ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x) := by
    change ((GP).roThread (GRd cap) _ x).1.1 = _
    rw [SqProtoS.roThread_eq]
    have hcp : (GP).cond ⟨.bob o, ⟨1, hb⟩⟩ x =
        (signalSqR n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨1, by cases o <;> decide⟩⟩ x := by
      cases pm <;> cases o <;> rfl
    simp only [hcp]
    rw [STm.roize_of_siteFree _ _ _ (by
      rw [SqProtoS.siteFree_liftC, sig_bob1_cond_eq]; rfl)]
  rw [hcond, SqProtoS.liftC, STm.eval_bind] at hcv
  exact sig_bob1_cond n m V K q (G ⊕ L) GI GH pm o x ν inp₁ _ hcv

/-- **The `x3dh` entry of Bob's session key.** Along a reachable history with an executed
block 1 of Bob's session `x` of variant `o`, the session key of its record is the value of an
`x3dh` entry of the table whose key is that of the pair and variant: Bob's first Diffie-Hellman
value is `g^(ab)` by his check of Alice's identity key and `dh (g^x) y = dh (g^y) x`. -/
theorem sig_x3_bob (cap : ℕ) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h) (o : Bool) (hb : 1 < sLen (.bob o)) (x : Fin n × Fin m)
    (inp₁ out₁ : GMsg) (h₁ : (⟨.inl ⟨.bob o, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ h) :
    ∃ Kk, SigX3Key n m V K q gpow dh ekey prf aux ν x.1 o Kk ∧
      (.pair (.bool true) Kk, (sigCV n m V K q (G ⊕ L) GI GH pm cap ν h
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm (.bob o) x))).fst) ∈
        sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h := by
  have hRb := hR.cons_histBefore _ h₁
  have hinp := sig_bob1_inp n m V K q gpow dh ekey prf aux pm cap ν _ o hb x inp₁ out₁ hRb
  have hcond : ((signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨1, hb⟩⟩ x).siteFree
      (GRd cap) = true := by
    rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
  have hout : ((signalRepl n m V K q (G ⊕ L) GI GH pm).out ⟨.bob o, ⟨1, hb⟩⟩ x).siteFree
      (GRd cap) = true := by
    rw [sigRepl_out, STm.siteFree_replace _ _ _ (by cases pm <;> cases o <;> rfl) (by cases o <;> rfl)]
    cases pm <;> cases o <;> rfl
  obtain ⟨SK, hrec, hmem⟩ := sig_rec1_step cap ν
    (histBefore h ⟨.inl ⟨.bob o, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩) (.bob o) hb x inp₁ out₁
    (.pair (.hash SHs.dhD (.fst .input) (.name (.inl SSym.spk) x.1))
      (bif o then .pair
        (.hash SHs.dhD (.fst (.snd .input)) (.name (.inl SSym.ikB) x.1))
        (.hash SHs.dhD (.fst (.snd .input))
          (.var (sigCell n m V (G ⊕ L) pm (.bob o) x ⟨0, by cases o <;> decide⟩)))
      else .hash SHs.dhD (.fst (.snd .input)) (.name (.inl SSym.ikB) x.1)))
    (.hash SHs.dhD (.fst (.snd .input)) (.name (.inl SSym.spk) x.1)) .input
    ((sig_bob1_repl_rec_eq n m V K q (G ⊕ L) GI GH pm o x).trans
      (sig_bob1_rec_eq n m V K q (G ⊕ L) GI GH pm o x))
    (by cases pm <;> cases o <;> rfl) rfl rfl hcond hout
  have hm := SqProtoS.withRO_tbl_mono _ _ ν h _ h₁ _ hmem
  rw [sig_rec_stable n m V K q gpow dh ekey prf aux pm cap ν h hR (.bob o) hb x inp₁ out₁ h₁, hrec]
  refine ⟨_, ?_, hm⟩
  refine ⟨_, _, rfl, ?_, fun ho => ?_, fun ho => ?_⟩
  · cases o
    all_goals
      simp only [SqProtoS.liftC, STm.bind, STm.eval]
      rw [hinp]
      simp only [Msg.fst, GdhSpot.dhVal, sigGdh, grpH, grpI, grpOf]
      rw [hdh]
  · subst ho; exact ⟨_, _, rfl⟩
  · subst ho; exact ⟨_, rfl⟩

/-- The table after a history holds the entries of the table before its newest entry. -/
theorem sig_tbl_cons_sub (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (y : Entry ((sActs n m).withRO q) GMsg) :
    ∀ e ∈ sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h,
      e ∈ sigTbl n m V K q (G ⊕ L) GI GH pm cap ν (y :: h) := by
  intro e he
  obtain ⟨l', hl'⟩ := SqProtoS.withRO_tbl_cons _ _ ν y h _
    (sigCV_tbl n m V K q (G ⊕ L) GI GH pm cap ν h)
  have ht : sigTbl n m V K q (G ⊕ L) GI GH pm cap ν (y :: h) =
      l' ++ sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h := by
    simp only [sigTbl, sigCV] at hl' ⊢
    rw [hl', tblEntries_tblMsg]
  rw [ht]
  exact List.mem_append_right _ he

/-- **Two records with the same session key belong to the same pair and variant.** In a table
with distinct values, two `x3dh` entries of the keys of the pairs `i`, `i'` and variants `o`,
`o'` with the same value have `i = i'`, when the values `g^(ab)` of the pairs are distinct, and
`o = o'`. -/
theorem sig_same_pair (ν : NameVal (roNames n m V K q)) (l : List (GMsg × GMsg))
    (hnd : (l.map Prod.snd).Nodup) (hdhi : Function.Injective fun i => (GSp i).dhVal ν)
    (i i' : Fin n) (o o' : Bool) (Kk Kk' SK : GMsg)
    (hK : SigX3Key n m V K q gpow dh ekey prf aux ν i o Kk)
    (hK' : SigX3Key n m V K q gpow dh ekey prf aux ν i' o' Kk')
    (h₁ : (.pair (.bool true) Kk, SK) ∈ l) (h₂ : (.pair (.bool true) Kk', SK) ∈ l) :
    i = i' ∧ o = o' := by
  have hk := STm.key_eq_of_nodup hnd h₁ h₂
  obtain ⟨-, rfl⟩ := Msg.pair.inj hk
  obtain ⟨Kl, Kd, rfl, hf, ht, hd⟩ := hK
  obtain ⟨Kl', Kd', he, hf', ht', hd'⟩ := hK'
  obtain ⟨rfl, -⟩ := Msg.pair.inj he
  refine ⟨hdhi (hf.symm.trans hf'), ?_⟩
  cases o <;> cases o'
  · rfl
  · obtain ⟨g, hg⟩ := hd rfl
    obtain ⟨A, B, hAB⟩ := ht' rfl
    rw [hg] at hAB
    cases hAB
  · obtain ⟨A, B, hAB⟩ := ht rfl
    obtain ⟨g, hg⟩ := hd' rfl
    rw [hg] at hAB
    cases hAB
  · rfl

/-- A sending block is at least block 2. -/
theorem sigEncBlk_two_le (r : SRole) (k : ℕ) (h : sigEncBlk r k = true) : 2 ≤ k := by
  revert h
  rcases r with o | o | _ <;> rcases k with _ | _ | k <;> simp [sigEncBlk]

/-- **The derivation of the message key of a sending block.** Along a reachable history with an
executed sending block `z`, block 1 of its session executed, and the message key of `z` derives in
the table from the session key of the record of that block along steps with the tags
`sigEncTags`. -/
theorem sig_send_deriv (cap : ℕ) (hK : 4 ≤ K) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hRpre : (GRO cap).Reach ν pre) (az : (sActs n m).Act) (iz : Fin n × Fin m)
    (inpz outz : GMsg) (hz : (⟨.inl az, iz, inpz, true, outz⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ pre) (henc : sigEncBlk az.1 az.2.val = true) :
    ∃ (hb : 1 < sLen az.1) (inp₁ out₁ : GMsg), (⟨.inl ⟨az.1, ⟨1, hb⟩⟩, iz, inp₁, true, out₁⟩ :
        Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
      ∃ Lz : List (GMsg × GMsg),
        Lz.map Prod.fst = sigEncTags n m V K q (G ⊕ L) GI GH az.1 az.2.val ∧
        STm.Deriv (sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre)
          (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
            (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz))).fst Lz
          (sigRV n m V K q (G ⊕ L) GI GH pm cap ν
            (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩) az iz inpz
            (sigEncMk n m V K q (G ⊕ L) GI GH pm az iz)).1 := by
  have hRz := hRpre.cons_histBefore _ hz
  have h2 := sigEncBlk_two_le az.1 az.2.val henc
  have hb : 1 < sLen az.1 := by have := az.2.isLt; omega
  obtain ⟨inp₁, out₁, hm1⟩ := sig_dep_chain n m V K q (G ⊕ L) GI GH pm cap ν az.1 iz az.2.val h2
    az.2.isLt _ inpz outz hRz
  have hm1' := mem_of_mem_histBefore hm1
  obtain ⟨PK, PT, pr, hout, hcsf, hPK, hPT, -⟩ := sig_send_out n m V K q (G ⊕ L) GI GH pm cap az
    ⟨0, by omega⟩ az iz henc
  obtain ⟨-, htb⟩ := sig_enc_step cap ν _ az iz inpz outz PK PT
    (sigEncMk n m V K q (G ⊕ L) GI GH pm az iz) pr hcsf hout hPK hPT hRz
  obtain ⟨Lz, htags, hd⟩ := sig_encMk_deriv cap
    ((GRd cap).siteAns (.inl ⟨az, iz⟩)) ν inpz
    (sigCV n m V K q (G ⊕ L) GI GH pm cap ν (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩))
    (0, sigTbl n m V K q (G ⊕ L) GI GH pm cap ν (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩))
    az iz henc
  have hd' := STm.Deriv.mono (fun e he => SqProtoS.withRO_tbl_mono _ _ ν pre _ hz e (htb e he))
    _ _ _ hd
  have hRP := (hRz.cons_inv _ _ rfl).1
  have hrec : sigCV n m V K q (G ⊕ L) GI GH pm cap ν
      (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩)
      (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz)) =
      sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz)) := by
    rw [sig_rec_stable n m V K q gpow dh ekey prf aux pm cap ν _ hRP az.1 hb iz inp₁ out₁ hm1,
      sig_rec_stable n m V K q gpow dh ekey prf aux pm cap ν pre hRpre az.1 hb iz inp₁ out₁ hm1',
      ← histBefore_histBefore (hRpre.nodup.of_map _) hm1]
  refine ⟨hb, inp₁, out₁, hm1', Lz, htags, ?_⟩
  rw [← hrec]
  exact hd'

/-- The tags of the steps of a sending block are not the tag of the `x3dh` site. -/
theorem sigEncTags_ne (r : SRole) (k : ℕ) :
    ∀ t ∈ sigEncTags n m V K q (G ⊕ L) GI GH r k, t ≠ .bool true := by
  unfold sigEncTags
  split <;> simp [sigTagV]

/-- The session key of a record of block 1 of Alice or Bob is the value of an `x3dh` entry. -/
theorem sig_x3_role (cap : ℕ) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h) (r : SRole) (hr : r ≠ .leak) (hb : 1 < sLen r)
    (x : Fin n × Fin m) (inp₁ out₁ : GMsg) (h₁ : (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ h) :
    ∃ Kk, (.pair (.bool true) Kk, (sigCV n m V K q (G ⊕ L) GI GH pm cap ν h
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x))).fst) ∈
        sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h := by
  rcases r with o | o | _
  · obtain ⟨Kk, -, hm⟩ := sig_x3_alice n m V K q gpow dh ekey prf aux pm cap ν h hR o hb x inp₁ out₁ h₁
    exact ⟨Kk, hm⟩
  · obtain ⟨Kk, -, hm⟩ :=
      sig_x3_bob n m V K q gpow dh ekey prf aux pm cap hdh ν h hR o hb x inp₁ out₁ h₁
    exact ⟨Kk, hm⟩
  · exact absurd rfl hr

/-- **The sender of a receipt.** At an executed receiving block `x` of the session `(i, j)` of
the role `r` after a reachable history `pre` with the formulas of secrecy, of the gap
Diffie-Hellman rule, of distinct table values and of INT-CTXT of the message-key sites, whose
condition decrypts `c` under a message key that derives from the session key of its record along
a chain step of label `false` after secret steps `Ls`, the ciphertext is that of an executed
sending block `z` of `pre` whose message key derives from the session key of its record, with
block 1 of its session executed, along the same steps; the two session keys are equal. -/
theorem sig_recv_sender (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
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
      ∃ (hbz : 1 < sLen az.1) (inp₁ out₁ : GMsg),
        (⟨.inl ⟨az.1, ⟨1, hbz⟩⟩, iz, inp₁, true, out₁⟩ : Entry ((sActs n m).withRO q) GMsg) ∈
          pre ∧
        ((sigTagV n m V K q (G ⊕ L) GI GH (.kdf .chain), .bool false) :: Ls).map Prod.fst =
          sigEncTags n m V K q (G ⊕ L) GI GH az.1 az.2.val ∧
        (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
          (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz))).fst =
        (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
          (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm ar.1 (i, j)))).fst := by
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
  refine ⟨az, iz, inpz, outz, hz, henc, ?_, hbz, inp₁, out₁, hz1, ?_, hu.2.symm⟩
  · rw [hcz]
  · rw [hu.1, htags]

/-- **Bob authenticates Alice.** At an executed block 2 of Bob's session `(i, j)` of variant `o`
after a reachable history `pre` with the formulas of secrecy, of the gap Diffie-Hellman rule, of
distinct table values and of INT-CTXT of the message-key sites, and distinct values `g^(ab)` of
the pairs, block 1 of an Alice session `(i, j')` of variant `o` executed in `pre` with the session
key of Bob's record. -/
theorem sig_bob_core (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)) (o : Bool)
    (hb2 : 2 < sLen (.bob o)) (i : Fin n) (j : Fin m) (inp out : GMsg)
    (hR : (GRO cap).Reach ν ((⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp, true, out⟩ :
      Entry ((sActs n m).withRO q) GMsg) :: pre))
    (hsec : ∀ y ∈ (⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp, true, out⟩ :
        Entry ((sActs n m).withRO q) GMsg) :: pre,
      (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore ((⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp,
        true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre) y) y = true)
    (hcdh : ∀ y ∈ (⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp, true, out⟩ :
        Entry ((sActs n m).withRO q) GMsg) :: pre,
      ∀ i', (GRO cap).cdhFml (GSp i') (sigAdv n m q) sigSel (fun _ => false) ν
        (histBefore ((⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp, true, out⟩ :
          Entry ((sActs n m).withRO q) GMsg) :: pre) y) y = true)
    (hnd : ((sigTbl n m V K q (G ⊕ L) GI GH pm cap ν ((⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp, true,
      out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre)).map Prod.snd).Nodup)
    (hdhi : Function.Injective fun i => (GSp i).dhVal ν)
    (hfml : ∀ (b : (sActs n m).Act) (j' : Fin K), sigMk n m b j' = true → (GP).roFml (GRd cap)
      (sigAd n m V K q (G ⊕ L) GI GH cap b j') ν pre
        ⟨.inl ⟨.bob o, ⟨2, hb2⟩⟩, (i, j), inp, true, out⟩ = true) :
    ∃ (j' : Fin m) (inpA outA : GMsg),
      (⟨.inl ⟨.alice o, ⟨1, by cases o <;> decide⟩⟩, (i, j'), inpA, true, outA⟩ :
        Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
      recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.alice o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.bob o)
          (i, j) := by
  have hRpre := (hR.cons_inv _ pre rfl).1
  have hb : 1 < sLen (.bob o) := by omega
  obtain ⟨inpB, outB, hB1⟩ := sig_dep_chain n m V K q (G ⊕ L) GI GH pm cap ν (.bob o) (i, j) 2
    le_rfl hb2 pre inp out hR
  have hcond : (signalRepl n m V K q (G ⊕ L) GI GH pm).cond ⟨.bob o, ⟨2, hb2⟩⟩ (i, j) =
      sigRecv n m V K q (G ⊕ L) GI GH pm i .input
        (sigMsgKey1 n m V K q (G ⊕ L) GI GH pm (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j))
          (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))) := by
    rw [sigRepl_cond]; cases pm <;> cases o <;> rfl
  have hLB := (sig_deriv_mk cap ((GRd cap).siteAns (.inl ⟨⟨.bob o, ⟨2, hb2⟩⟩, (i, j)⟩)) ν inp
    (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (0, sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre)
    (sigSK n m V K q (G ⊕ L) GI GH pm (.bob o) (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
    (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j)) (sigD1B n m V K q (G ⊕ L) GI GH pm o (i, j))
    rfl rfl rfl rfl).1
  obtain ⟨az, iz, inpz, outz, -, -, -, hbz, inp₁, out₁, hz1, htags, hsk⟩ :=
    sig_recv_sender n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre ⟨.bob o, ⟨2, hb2⟩⟩
      (by simp) le_rfl i j inp out hR hsec hcdh hnd hfml .input _ hcond (Or.inl rfl) hb inpB outB
      hB1 _ (fun s hs => by rw [List.mem_singleton] at hs; exact Or.inl (by rw [hs])) hLB
  obtain ⟨r, bl⟩ := az
  rcases r with o' | o' | _
  · have h2 : bl.val = 2 := by
      cases o' <;> fin_cases bl <;> simp_all [sigEncTags, sigTagV]
    obtain ⟨KB, hKB, hmB⟩ := sig_x3_bob n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre o hb
      (i, j) inpB outB hB1
    obtain ⟨KZ, hKZ, hmZ⟩ := sig_x3_alice n m V K q gpow dh ekey prf aux pm cap ν pre hRpre o' hbz
      iz inp₁ out₁ hz1
    rw [hsk] at hmZ
    obtain ⟨hi, ho⟩ := sig_same_pair n m V K q gpow dh ekey prf aux ν _ hnd hdhi _ _ _ _ _ _ _ hKB
      hKZ (sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre _ _ hmB)
      (sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre _ _ hmZ)
    subst ho
    obtain ⟨iz₁, iz₂⟩ := iz
    simp only at hi
    subst hi
    exact ⟨iz₂, inp₁, out₁, hz1, hsk⟩
  · exfalso
    cases o' <;> fin_cases bl <;> simp_all [sigEncTags, sigTagV]
  · exfalso
    fin_cases bl <;> simp_all [sigEncTags, sigTagV]

/-- **The blocks of a session run in order.** In a reachable history, an executed block `k` of a
session follows an executed block `k₀` of the session for every `k₀ < k`: the dependency order
(`SqProtoS.Reach.dependsOn_mem`) along the chain of blocks (`sig_dep_succ`), by `sq_hist`. -/
theorem sig_dep_blk (cap : ℕ) (ν : NameVal (roNames n m V K q)) (r : SRole) (x : Fin n × Fin m)
    (k₀ : ℕ) :
    ∀ (k : ℕ) (h2 : k₀ < k) (hk : k < sLen r)
      (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)) (inp out : GMsg),
      (GRO cap).Reach ν
        ((⟨.inl ⟨r, ⟨k, hk⟩⟩, x, inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg) :: pre) →
      ∃ inp' out' : GMsg, (⟨.inl ⟨r, ⟨k₀, by omega⟩⟩, x, inp', true, out'⟩ :
        Entry ((sActs n m).withRO q) GMsg) ∈ pre := by
  sq_hist [sig_dep_succ n m V K q (G ⊕ L) GI GH pm cap]

/-- **Alice authenticates Bob and receives his message.** At an executed block 4 of Alice's
session `(i, j)` of variant `o` after a reachable history `pre` with the formulas of secrecy, of
the gap Diffie-Hellman rule, of distinct table values and of INT-CTXT of the message-key sites,
and distinct values `g^(ab)` of the pairs, block 5 of a Bob session `(i, j')` of variant `o`
executed in `pre`, its output carries the ciphertext Alice decrypted, block 2 of that session
executed, and its record holds the session key of Alice's record. -/
theorem sig_alice_core (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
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
      (∃ inp₂ out₂ : GMsg, (⟨.inl ⟨.bob o, ⟨2, by cases o <;> decide⟩⟩, (i, j'), inp₂, true,
        out₂⟩ : Entry ((sActs n m).withRO q) GMsg) ∈ pre) ∧
      recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.bob o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.alice o)
          (i, j) := by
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
  obtain ⟨az, iz, inpz, outz, hz, -, hcz, hbz, inp₁, out₁, hz1, htags, hsk⟩ :=
    sig_recv_sender n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre ⟨.alice o, ⟨4, hb4⟩⟩
      (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml (.snd .input) _ hcond
      (Or.inr rfl) hb inpB outB hB1 _
      (fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact Or.inl rfl) hLB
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
    have hRz := hRpre.cons_histBefore _ hz
    obtain ⟨inp₂, out₂, h2m⟩ := sig_dep_blk n m V K q gpow dh ekey prf aux pm cap ν (.bob o)
      (i, iz₂) 2 5 (by omega) hk _ inpz outz hRz
    exact ⟨iz₂, inpz, outz, hz, hcz, ⟨inp₂, out₂, mem_of_mem_histBefore h2m⟩, hsk⟩
  · exfalso
    fin_cases bl <;> simp_all [sigEncTags, sigTagV]

/-- The tags of the steps of Alice's sending block `k` are those of no other sending block. -/
theorem sigEncTags_alice_inv (az : (sActs n m).Act) (o : Bool) (k : ℕ)
    (hk : k = 2 ∨ k = 3 ∨ k = 5)
    (h : sigEncTags n m V K q (G ⊕ L) GI GH (.alice o) k =
      sigEncTags n m V K q (G ⊕ L) GI GH az.1 az.2.val) :
    ∃ o', az.1 = .alice o' ∧ az.2.val = k := by
  obtain ⟨r, bl⟩ := az
  rcases hk with rfl | rfl | rfl <;> rcases r with o' | o' | _ <;> (try cases o') <;>
    fin_cases bl <;> simp_all [sigEncTags, sigTagV]

/-- The end of a receipt of Bob: a sending block of Alice of the variant `o'` and block `b'` whose
record holds the session key of Bob's record is a block of Bob's pair and variant. -/
theorem sig_bob_recv_finish (cap : ℕ) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hRpre : (GRO cap).Reach ν pre) (l : List (GMsg × GMsg)) (hnd : (l.map Prod.snd).Nodup)
    (hsub : ∀ e ∈ sigTbl n m V K q (G ⊕ L) GI GH pm cap ν pre, e ∈ l)
    (hdhi : Function.Injective fun i => (GSp i).dhVal ν) (o : Bool) (hb : 1 < sLen (.bob o))
    (i : Fin n) (j : Fin m) (inpB outB : GMsg)
    (hB1 : (⟨.inl ⟨.bob o, ⟨1, hb⟩⟩, (i, j), inpB, true, outB⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ pre)
    (b' : ℕ) (C : GMsg) (az : (sActs n m).Act) (iz : Fin n × Fin m) (inpz outz : GMsg)
    (hz : (⟨.inl az, iz, inpz, true, outz⟩ : Entry ((sActs n m).withRO q) GMsg) ∈ pre)
    (hcz : sigCipher Msg.snd az.1 az.2.val outz = C) (hbz : 1 < sLen az.1) (inp₁ out₁ : GMsg)
    (hz1 : (⟨.inl ⟨az.1, ⟨1, hbz⟩⟩, iz, inp₁, true, out₁⟩ :
      Entry ((sActs n m).withRO q) GMsg) ∈ pre)
    (hsk : (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm az.1 iz))).fst =
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm (.bob o) (i, j)))).fst)
    (haz : ∃ o', az.1 = .alice o' ∧ az.2.val = b') :
    ∃ (hb' : b' < sLen (.alice o)) (j' : Fin m) (inpZ outZ : GMsg),
      (⟨.inl ⟨.alice o, ⟨b', hb'⟩⟩, (i, j'), inpZ, true, outZ⟩ :
        Entry ((sActs n m).withRO q) GMsg) ∈ pre ∧
      sigCipher Msg.snd (.alice o) b' outZ = C ∧
      recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.alice o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.bob o)
          (i, j) := by
  obtain ⟨o', h1, h2⟩ := haz
  obtain ⟨r, ⟨k, hk⟩⟩ := az
  simp only at h1 h2
  subst h1 h2
  obtain ⟨KB, hKB, hmB⟩ := sig_x3_bob n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre o hb
    (i, j) inpB outB hB1
  obtain ⟨KZ, hKZ, hmZ⟩ := sig_x3_alice n m V K q gpow dh ekey prf aux pm cap ν pre hRpre o' hbz
    iz inp₁ out₁ hz1
  rw [hsk] at hmZ
  obtain ⟨hi, ho⟩ := sig_same_pair n m V K q gpow dh ekey prf aux ν l hnd hdhi _ _ _ _ _ _ _ hKB
    hKZ (hsub _ hmB) (hsub _ hmZ)
  subst ho
  obtain ⟨iz₁, iz₂⟩ := iz
  simp only at hi
  subst hi
  exact ⟨hk, iz₂, inpz, outz, hz, hcz, hsk⟩

/-- **The messages to Bob.** At an executed receipt `b` of Bob's session `(i, j)` of variant `o`
whose sender is Alice's block `b'` (`sigSender`), after a reachable history `pre` with the
formulas of secrecy, of the gap Diffie-Hellman rule, of distinct table values and of INT-CTXT of
the message-key sites, and distinct values `g^(ab)` of the pairs, block `b'` of an Alice session
`(i, j')` of variant `o` executed in `pre`, its output carries the ciphertext Bob decrypted, and
its record holds the session key of Bob's record. -/
theorem sig_msgB_core (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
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
      recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.alice o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm (sigCV n m V K q (G ⊕ L) GI GH pm cap ν pre) (.bob o)
          (i, j) := by
  have hRpre := (hR.cons_inv _ pre rfl).1
  have hb : 1 < sLen (.bob o) := by cases o <;> decide
  have hcase : (b = 3 ∧ b' = 2) ∨ (b = 4 ∧ b' = 3) ∨ (b = 6 ∧ b' = 5) := by
    unfold sigSender at hs
    split at hs <;> simp_all
  have hsub := sig_tbl_cons_sub n m V K q gpow dh ekey prf aux pm cap ν pre
    (⟨.inl ⟨.bob o, ⟨b, hbl⟩⟩, (i, j), inp, true, out⟩ : Entry ((sActs n m).withRO q) GMsg)
  obtain ⟨inpB, outB, hB1⟩ := sig_dep_chain n m V K q (G ⊕ L) GI GH pm cap ν (.bob o) (i, j) b
    (by omega) hbl pre inp out hR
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
    obtain ⟨az, iz, inpz, outz, hz, -, hcz, hbz, inp₁, out₁, hz1, htags, hsk⟩ :=
      sig_recv_sender n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre ⟨.bob o, ⟨3, hbl⟩⟩
        (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml .input _ hcond (Or.inl rfl) hb
        inpB outB hB1 _ (fun s hs => by rw [List.mem_singleton] at hs; exact Or.inl (by rw [hs]))
        hLB
    refine sig_bob_recv_finish n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre _ hnd hsub hdhi
      o hb i j inpB outB hB1 2 _ az iz inpz outz hz hcz hbz inp₁ out₁ hz1 hsk ?_
    exact sigEncTags_alice_inv n m V K q gpow dh ekey prf aux az o 2 (by simp) htags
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
    obtain ⟨az, iz, inpz, outz, hz, -, hcz, hbz, inp₁, out₁, hz1, htags, hsk⟩ :=
      sig_recv_sender n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre ⟨.bob o, ⟨4, hbl⟩⟩
        (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml .input _ hcond (Or.inl rfl) hb
        inpB outB hB1 _
        (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl) hLB
    refine sig_bob_recv_finish n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre _ hnd hsub hdhi
      o hb i j inpB outB hB1 3 _ az iz inpz outz hz hcz hbz inp₁ out₁ hz1 hsk ?_
    exact sigEncTags_alice_inv n m V K q gpow dh ekey prf aux az o 3 (by simp) htags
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
    obtain ⟨az, iz, inpz, outz, hz, -, hcz, hbz, inp₁, out₁, hz1, htags, hsk⟩ :=
      sig_recv_sender n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre ⟨.bob o, ⟨6, hbl⟩⟩
        (by simp) (by simp) i j inp out hR hsec hcdh hnd hfml (.snd .input) _ hcond (Or.inr rfl)
        hb inpB outB hB1 _
        (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> exact Or.inl rfl) hLB
    refine sig_bob_recv_finish n m V K q gpow dh ekey prf aux pm cap hdh ν pre hRpre _ hnd hsub hdhi
      o hb i j inpB outB hB1 5 _ az iz inpz outz hz hcz hbz inp₁ out₁ hz1 hsk ?_
    exact sigEncTags_alice_inv n m V K q gpow dh ekey prf aux az o 5 (by simp) htags

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

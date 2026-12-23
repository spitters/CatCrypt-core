/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalChain
public import CatCryptCore.Squirrel.Examples.SignalMkQry
public import CatCryptCore.Squirrel.Examples.SignalAuthCorr

/-!
# The message keys of Signal are answers of message-key sites

Along a reachable history of Signal's rewritten cut at the oracle at the group instance, without
hit of a secret answer and with the gap Diffie-Hellman formula at every entry, a value derived in
the table from the session key of a record of block 1 along steps of secret sites (root
derivations and next chain keys) is a secret answer of the history (`sig_deriv_secret`), and a
message key derived from it by the chain derivation with label `false` is a name of the answer
symbol of a message-key site (`sig_deriv_mk_site`). The secrecy run (`symStoreOf`) stands for
the real store; a clean value at the key of a secret site is at a key of a hash query
(`ProtE.adv`), whose key component is then a secret answer, a hit; a hash query answer sits at a
clean key (`ProtE.qry`); and the label `false` of the chain derivation is that of the
message-key sites only (`MkTblInv` of the INT-CTXT run).

## Main results

* `SymMsg.exists_pair_of_real_eq_pair`, `SymMsg.eq_bool_of_real_eq_bool`,
  `SymMsg.exists_name_of_real_eq_name` — the symbolic messages standing for a pair, a Boolean
  and a name.
* `SqProtoS.hasSym_tblMsg_snd` — a symbolic name of a value of a table occurs in the table.
* `SqProtoS.lower_key_ne_of_runOK` — along a history without hit, no clean key of the symbolic
  table has the value of a secret answer as key component.
* `SignalAuth.sigCV_eq_real`, `SignalAuth.sig_tbl_sym` — the cells and the table of the secrecy
  run of Signal.
* `SignalAuth.sig_rec1_fst_secret` — the session key of a record of block 1 is a secret answer.
* `SignalAuth.sigMk_of_chain_false` — an entry at the label `false` of the chain derivation is
  at a message-key site.
* `SignalAuth.sig_deriv_secret` — values along steps of secret sites are secret answers.
* `SignalAuth.sig_deriv_mk_site` — a message key is a name of the answer symbol of a
  message-key site.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

namespace SymMsg

variable {N : NameSig} {D : Type}

/-- A symbolic message standing for a pair is a pair of symbolic messages standing for its
components. -/
theorem exists_pair_of_real_eq_pair {ν : NameVal N} {m : SymMsg N D} {X Y : Msg N D}
    (h : real ν m = .pair X Y) : ∃ a b, m = .pair a b ∧ real ν a = X ∧ real ν b = Y := by
  rcases m with ⟨s, v | v⟩ | c | b | ⟨a, b⟩ | _ <;> simp only [real, reduceCtorEq] at h
  simp only [Msg.pair.injEq] at h
  exact ⟨a, b, rfl, h.1, h.2⟩

/-- A symbolic message standing for a Boolean is that Boolean. -/
theorem eq_bool_of_real_eq_bool {ν : NameVal N} {m : SymMsg N D} {b : Bool}
    (h : real ν m = .bool b) : m = .bool b := by
  rcases m with ⟨s, v | v⟩ | c | b' | ⟨x, y⟩ | _ <;> simp only [real, reduceCtorEq] at h
  simp only [Msg.bool.injEq] at h
  rw [h]

/-- A symbolic message standing for a name of the symbol `s` is a name of `s`. -/
theorem exists_name_of_real_eq_name {ν : NameVal N} {m : SymMsg N D} {s : N.Sym}
    {w : N.Val s} (h : real ν m = .name s w) : ∃ v, m = .name s v := by
  rcases m with ⟨s', v | v⟩ | c | b | ⟨x, y⟩ | _ <;> simp only [real, reduceCtorEq] at h
  · obtain ⟨rfl, -⟩ := Msg.name.inj h
    exact ⟨_, rfl⟩
  · obtain ⟨rfl, -⟩ := Msg.name.inj h
    exact ⟨_, rfl⟩

end SymMsg

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

/-- A symbolic name in the value of an entry of a symbolic table occurs in the table. -/
theorem hasSym_tblMsg_snd {ξ : (s : N.Sym) × N.Idx s} {l : List (SymMsg N F.D × SymMsg N F.D)}
    {e : SymMsg N F.D × SymMsg N F.D} (he : e ∈ l) (h : SymMsg.HasSym ξ e.2) :
    SymMsg.HasSym ξ (tblMsg (F := F.symb) l) := by
  induction l with
  | nil => simp at he
  | cons e' l ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (ih he))

/-- **No hit at the clean keys of the symbolic table.** Along a history without hit, no entry of
the symbolic table with a clean key has the value of a secret answer of the history as its key
component. -/
theorem lower_key_ne_of_runOK (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst)
    (ν : NameVal N) (h : SqHist F (A.withRO q)) (hrun : P.RunOK d sec ν h) :
    ∀ e ∈ tblEntries (F := F.symb) (((P.withRO d).mapSig (SqSigMap.symb F)).cellVal
      (NameVal.symb (secSym d sec) ν) (P.symStoreOf d sec ν h) C.roTbl),
      SymMsg.clean e.1 = true → ∀ ξ ∈ secIds d sec h,
        SymMsg.lower e.1.snd.snd ≠ .name ξ.1 (ν ξ.1 ξ.2) := by
  cases h with
  | nil =>
    intro e _ _ ξ hξ
    simp [secIds] at hξ
  | cons x h =>
    intro e he hc ξ hξ
    exact ((not_hitAt_iff ν h x).mp hrun.2).1 e (tbl_sub_symTblAt hP htag ν h x e he) hc ξ hξ

end SqProtoS

namespace Examples.SignalAuth

open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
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

/-- The flow of Signal at the syntactic interpretations of the group instance. -/
local notation "SFlG" => signalFlow n m V (G ⊕ L) (synI n m V (G ⊕ L)) (synH n m V (G ⊕ L)) pm

/-- The steps of secret sites: root derivations and next chain keys. -/
def SigSecSteps (Ls : List (SqMsg (roFun n m V K q (G ⊕ L) GI GH) ×
    SqMsg (roFun n m V K q (G ⊕ L) GI GH))) : Prop :=
  ∀ s ∈ Ls, s.1 = sigTagV n m V K q (G ⊕ L) GI GH (.kdf .root) ∨
    s = (sigTagV n m V K q (G ⊕ L) GI GH (.kdf .chain), .bool true)

omit [SampleableType G] in
/-- **The cells of the secrecy run.** Along a reachable history of the rewritten cut at the oracle
without hit, the cells hold the reading of the cells of the symbolic store. -/
theorem sigCV_eq_real (cap : ℕ) (hK : 4 ≤ K) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h)
    (hsec : ∀ y ∈ h, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore h y) y = true)
    (r : CRef (SFlG).cellsP.withTbl) :
    sigCV n m V K q (G ⊕ L) GI GH pm cap ν h r = SymMsg.real ν
      ((((GP).withRO (GRd cap)).mapSig (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).cellVal
        (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν)
        ((GP).symStoreOf (GRd cap) (sigSec n m K) ν h) r) :=
  SqProtoS.cellVal_real (signalRepl_roKeyOnly n m V K q (G ⊕ L) GI GH pm cap hK) ν _ _
    (SqProtoS.storeOf_sim_runOK (signalRepl_roKeyOnly n m V K q (G ⊕ L) GI GH pm cap hK)
      (sigRO_tagConst n m V K q (G ⊕ L) GI GH cap) ν h
      (SqProtoS.runOK_of_secFml (P := GP) (d := GRd cap) (sec := sigSec n m K) ν h
        (hR.nodup.of_map _) hsec)) r

omit [SampleableType G] in
/-- **The table of the secrecy run.** Along a reachable history of the rewritten cut at the
oracle without hit and with the gap Diffie-Hellman formula at every entry, the table is the
reading of a symbolic table of the protected invariant in which no clean key has the value of a
secret answer of the history as key component and every symbolic name of a value is a secret
answer of the history. -/
theorem sig_tbl_sym (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h)
    (hsec : ∀ y ∈ h, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore h y) y = true)
    (hcdh : ∀ y ∈ h, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore h y) y = true) :
    ∃ l : List (SymMsg (roNames n m V K q) (G ⊕ L) × SymMsg (roNames n m V K q) (G ⊕ L)),
      sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h = l.map (SymMsg.realE ν) ∧
      SqProtoS.SymTblInv (GRd cap) sigLabs ν l ∧
      SqProtoS.ProtTbl (GRd cap) (sigKc n m K) sigLabs ν (SqProtoS.advKeys h)
        (sigProt n m V K q (G ⊕ L) GI GH ν) l ∧
      (∀ e ∈ l, SymMsg.clean e.1 = true → ∀ ξ ∈ SqProtoS.secIds (GRd cap) (sigSec n m K) h,
        SymMsg.lower e.1.snd.snd ≠ .name ξ.1 (ν ξ.1 ξ.2)) ∧
      ∀ e ∈ l, ∀ ξ, SymMsg.HasSym ξ e.2 → ξ ∈ SqProtoS.secIds (GRd cap) (sigSec n m K) h := by
  have hP := signalRepl_roKeyOnly n m V K q (G ⊕ L) GI GH pm cap hK
  have htag := sigRO_tagConst n m V K q (G ⊕ L) GI GH cap
  have hrun := SqProtoS.runOK_of_secFml (P := GP) (d := GRd cap) (sec := sigSec n m K) ν h
    (hR.nodup.of_map _) hsec
  obtain ⟨⟨l, hT, hinv, hpr⟩, -⟩ :=
    sig_protSt n m V K q gpow dh ekey prf aux pm cap hK hdh ν h hR hcdh
  obtain ⟨-, -, hsyms⟩ := SqProtoS.symInv_storeOf hP htag ν h
  have hnh := SqProtoS.lower_key_ne_of_runOK hP htag ν h hrun
  rw [hT, tblEntries_tblMsg] at hnh
  refine ⟨l, ?_, hinv, hpr, hnh, fun e he ξ hξ => hsyms (SFlG).cellsP.roTbl ξ ?_⟩
  · simp only [sigTbl]
    rw [sigCV_eq_real n m V K q gpow dh ekey prf aux pm cap hK ν h hR hsec, hT,
      SymMsg.real_tblMsg (F := roFun n m V K q (G ⊕ L) GI GH), tblEntries_tblMsg]
  · rw [hT]
    exact SqProtoS.hasSym_tblMsg_snd (F := roFun n m V K q (G ⊕ L) GI GH) he hξ

omit [SampleableType G] in
/-- **The session key of a record of block 1 is secret.** After a reachable history of the
rewritten cut at the oracle without hit and with the gap Diffie-Hellman formula at every entry,
in which block 1 of the session `x` of the role `r` executed, the first component of its record
is the value of a secret answer of the history. -/
theorem sig_rec1_fst_secret (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h)
    (hsec : ∀ y ∈ h, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore h y) y = true)
    (hcdh : ∀ y ∈ h, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore h y) y = true)
    (r : SRole) (hr : r ≠ .leak) (hb : 1 < sLen r) (x : Fin n × Fin m)
    (inp₁ out₁ : SqMsg (roFun n m V K q (G ⊕ L) GI GH))
    (h₁ : (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
        Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q (G ⊕ L) GI GH))) ∈ h) :
    ∃ ξ ∈ SqProtoS.secIds (GRd cap) (sigSec n m K) h,
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν h
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x))).fst = .name ξ.1 (ν ξ.1 ξ.2) := by
  have hP := signalRepl_roKeyOnly n m V K q (G ⊕ L) GI GH pm cap hK
  have htag := sigRO_tagConst n m V K q (G ⊕ L) GI GH cap
  obtain ⟨-, hcells⟩ := sig_protSt n m V K q gpow dh ekey prf aux pm cap hK hdh ν h hR hcdh
  obtain ⟨-, -, hsyms⟩ := SqProtoS.symInv_storeOf hP htag ν h
  have hph : sigPh n m V (G ⊕ L) pm ⟨r, ⟨1, hb⟩⟩ x = false := by
    rcases r with o | o | _
    · rfl
    · rfl
    · exact absurd rfl hr
  have hupd : ((GP).upd ⟨r, ⟨1, hb⟩⟩ x (sigRec1 n m V (G ⊕ L) pm r x)).isSome = true := by
    rw [sigRepl_upd, hph, Bool.cond_false]
    erw [sig_upd_rec_eq]
    rfl
  obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp
    (SqProtoS.symStoreOf_isSome (P := GP) (d := GRd cap) (sec := sigSec n m K) ν _ h _ x inp₁
      out₁ h₁ hupd)
  have hΓ : sigΓ n m V (G ⊕ L) pm (sigRec1 n m V (G ⊕ L) pm r x) ≠ .clean := by
    simp [sigΓ, sigRec1, hr]
  obtain ⟨s, y, z, rfl⟩ := hcells _ hΓ v₀ hv₀
  have hcell : (((GP).withRO (GRd cap)).mapSig
      (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).cellVal
        (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν)
        ((GP).symStoreOf (GRd cap) (sigSec n m K) ν h)
        (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x)) = .pair (.name s (.inr y)) z := by
    unfold SqProtoS.cellVal
    rw [hv₀]
    rfl
  refine ⟨⟨s, y⟩, hsyms (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x)) ⟨s, y⟩ ?_, ?_⟩
  · rw [hcell]
    exact Or.inl rfl
  · rw [sigCV_eq_real n m V K q gpow dh ekey prf aux pm cap hK ν h hR hsec, hcell]
    rfl

omit [SampleableType G] in
/-- **The label `false` of the chain derivation is at message-key sites only.** After every
history of the rewritten cut at the oracle at the group instance with at least four sites per
block, an entry of the table at a key of the chain derivation with label `false` whose value is
a name of the answer symbol of the site `j` of the action `b` is at a message-key site: the
symbolic table of the INT-CTXT run of a message-key site stands for the table, and its entries
with a name of the answer symbol of a site that is not a message-key site as value have labels
that fit no shape of `sigMkLabs`. -/
theorem sigMk_of_chain_false (cap : ℕ) (hK : 4 ≤ K) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (w : SqMsg (roFun n m V K q (G ⊕ L) GI GH)) (b : (sActs n m).Act) (j : Fin K)
    (y : (roNames n m V K q).Val ((GRd cap).ans (.inl b) j))
    (hmem : (.pair (sigTagV n m V K q (G ⊕ L) GI GH (.kdf .chain)) (.pair (.bool false) w),
        .name ((GRd cap).ans (.inl b) j) y) ∈ sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h) :
    sigMk n m b j = true := by
  obtain ⟨b₀, j₀, hmk₀⟩ : ∃ (b₀ : (sActs n m).Act) (j₀ : Fin K), sigMk n m b₀ j₀ = true :=
    ⟨⟨.bob false, ⟨2, by decide⟩⟩, ⟨1, by omega⟩, rfl⟩
  have hks := SqProtoS.kSites_of_ans (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap b₀ j₀)
    (sigMk n m) b₀ j₀ rfl hmk₀
  have hPk := signalRepl_mkTyped n m V K q (G ⊕ L) GI GH pm cap b₀ j₀
  have htag := sigRO_tagConst n m V K q (G ⊕ L) GI GH cap
  obtain ⟨hw, -, l, hT, hinv⟩ := SqProtoS.storeOf_symStoreK _ _ _ _ _ hPk htag hks ν h
  have hcv := congrFun (SqProtoS.cellVal_sim _ _ _ _ hPk.ansFree hks ν _ _ hw) (SFlG).cellsP.roTbl
  have htbl : sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h = l.map (SymMsg.realE ν) := by
    simp only [sigTbl, sigCV]
    rw [hcv, hT]
    exact (congrArg tblEntries (SqProtoS.real_tblMsgK (F := roFun n m V K q (G ⊕ L) GI GH) _ _ ν
      l)).trans (tblEntries_tblMsg _)
  rw [htbl] at hmem
  obtain ⟨e, he, hev⟩ := List.mem_map.mp hmem
  simp only [SymMsg.realE, Prod.mk.injEq] at hev
  obtain ⟨hk, hvv⟩ := hev
  obtain ⟨v₂, hv₂⟩ := SymMsg.exists_name_of_real_eq_name hvv
  obtain ⟨-, -, -, hlast⟩ := hinv e he
  obtain ⟨h', hro, lab, kc, he1, -, hneg⟩ := hlast b j v₂ hv₂
  rw [he1] at hk
  simp only [SymMsg.real, SymMsg.real_lift, Msg.pair.injEq] at hk
  obtain ⟨htg, hlab, -⟩ := hk
  obtain rfl : h' = .kdf .chain := (GRd cap).tag_inj h' (.kdf .chain) hro rfl ν htg
  by_contra hmk
  rw [Bool.not_eq_true] at hmk
  exact hneg hmk (.bool false) List.mem_cons_self (SymMsg.eq_bool_of_real_eq_bool hlab)

omit [SampleableType G] in
/-- **Values along secret steps are secret answers.** After a reachable history `h` of the
rewritten cut at the oracle without hit and with the gap Diffie-Hellman formula at every entry,
in which block 1 of the session `x` of the role `r` executed, a value derived in the table from
the session key of its record along steps of secret sites is the value of a secret answer of `h`. -/
theorem sig_deriv_secret (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h)
    (hsec : ∀ y ∈ h, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore h y) y = true)
    (hcdh : ∀ y ∈ h, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore h y) y = true)
    (r : SRole) (hr : r ≠ .leak) (hb : 1 < sLen r) (x : Fin n × Fin m)
    (inp₁ out₁ : SqMsg (roFun n m V K q (G ⊕ L) GI GH))
    (h₁ : (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
        Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q (G ⊕ L) GI GH))) ∈ h)
    (Ls : List (SqMsg (roFun n m V K q (G ⊕ L) GI GH) × SqMsg (roFun n m V K q (G ⊕ L) GI GH)))
    (hLs : SigSecSteps n m V K q gpow dh ekey prf aux Ls)
    (v : SqMsg (roFun n m V K q (G ⊕ L) GI GH))
    (hv : STm.Deriv (sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h)
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν h (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x))).fst
      Ls v) :
    ∃ ξ ∈ SqProtoS.secIds (GRd cap) (sigSec n m K) h, v = .name ξ.1 (ν ξ.1 ξ.2) := by
  obtain ⟨l, htbl, hinv, hpr, hnh, hsy⟩ :=
    sig_tbl_sym n m V K q gpow dh ekey prf aux pm cap hK hdh ν h hR hsec hcdh
  rw [htbl] at hv
  induction Ls generalizing v with
  | nil =>
    simp only [STm.Deriv] at hv
    subst hv
    exact sig_rec1_fst_secret n m V K q gpow dh ekey prf aux pm cap hK hdh ν h hR hsec hcdh r hr hb
      x inp₁ out₁ h₁
  | cons st Ls ih =>
    obtain ⟨w, hw, hmem⟩ := hv
    obtain ⟨ξ, hξ, rfl⟩ := ih (fun s hs => hLs s (List.mem_cons_of_mem _ hs)) w hw
    obtain ⟨e, he, hev⟩ := List.mem_map.mp hmem
    simp only [SymMsg.realE, Prod.mk.injEq] at hev
    obtain ⟨hk, hvv⟩ := hev
    rcases (hinv e he).2 with hc2 | ⟨⟨s, y, hsy2⟩, -⟩
    · exfalso
      obtain ⟨t₁, b₁, hb₁, ht₁, hrest⟩ := SymMsg.exists_pair_of_real_eq_pair hk
      obtain ⟨lab, k, rfl, hlab, hkk⟩ := SymMsg.exists_pair_of_real_eq_pair hrest
      have hadv : SqProtoS.advKeys h e.1 := by
        rcases hLs st List.mem_cons_self with hroot | rfl
        · refine (hpr e he).adv hc2 (.kdf .root) rfl lab k ?_ ⟨.any, List.mem_cons_self, trivial⟩
          rw [hb₁, SymMsg.eq_bool_of_real_eq_bool (ht₁.trans hroot)]
          rfl
        · refine (hpr e he).adv hc2 (.kdf .chain) rfl lab k ?_
            ⟨.bool true, List.mem_cons_self, SymMsg.eq_bool_of_real_eq_bool hlab⟩
          obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := SymMsg.exists_pair_of_real_eq_pair ht₁
          rw [hb₁, hu, SymMsg.eq_bool_of_real_eq_bool hu₁, SymMsg.eq_bool_of_real_eq_bool hu₂]
          rfl
      obtain ⟨y₀, -, -, -, hy₀⟩ := hadv
      have hc1 : SymMsg.clean e.1 = true := by
        rw [hy₀]
        exact SymMsg.clean_lift _
      have hkc : SymMsg.clean k = true := by
        rw [hb₁] at hc1
        simp only [SymMsg.clean, Bool.and_eq_true] at hc1
        exact hc1.2.2
      apply hnh e he hc1 ξ hξ
      rw [hb₁]
      change SymMsg.lower k = _
      rw [← SymMsg.real_of_clean ν hkc]
      exact hkk
    · refine ⟨⟨s, y⟩, hsy e he _ (by rw [hsy2]; rfl), ?_⟩
      rw [← hvv, hsy2]
      rfl

omit [SampleableType G] in
/-- **A message key is an answer of a message-key site.** Under the hypotheses of
`sig_deriv_secret`, a value derived from the session key of the record along a chain derivation
with label `false` after steps of secret sites is a name of the answer symbol of a message-key
site. -/
theorem sig_deriv_mk_site (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (hR : (GRO cap).Reach ν h)
    (hsec : ∀ y ∈ h, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore h y) y = true)
    (hcdh : ∀ y ∈ h, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore h y) y = true)
    (r : SRole) (hr : r ≠ .leak) (hb : 1 < sLen r) (x : Fin n × Fin m)
    (inp₁ out₁ : SqMsg (roFun n m V K q (G ⊕ L) GI GH))
    (h₁ : (⟨.inl ⟨r, ⟨1, hb⟩⟩, x, inp₁, true, out₁⟩ :
        Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q (G ⊕ L) GI GH))) ∈ h)
    (Ls : List (SqMsg (roFun n m V K q (G ⊕ L) GI GH) × SqMsg (roFun n m V K q (G ⊕ L) GI GH)))
    (hLs : SigSecSteps n m V K q gpow dh ekey prf aux Ls)
    (v : SqMsg (roFun n m V K q (G ⊕ L) GI GH))
    (hv : STm.Deriv (sigTbl n m V K q (G ⊕ L) GI GH pm cap ν h)
      (sigCV n m V K q (G ⊕ L) GI GH pm cap ν h (CellSig.embRef (sigRec1 n m V (G ⊕ L) pm r x))).fst
      ((sigTagV n m V K q (G ⊕ L) GI GH (.kdf .chain), .bool false) :: Ls) v) :
    ∃ (b : (sActs n m).Act) (j : Fin K) (w : V), sigMk n m b j = true ∧
      v = .name ((GRd cap).ans (.inl b) j) w := by
  obtain ⟨w, hw, hmem⟩ := hv
  obtain ⟨ξ, hξ, rfl⟩ := sig_deriv_secret n m V K q gpow dh ekey prf aux pm cap hK hdh ν h hR hsec
    hcdh r hr hb x inp₁ out₁ h₁ Ls hLs w hw
  obtain ⟨l', hl', hans⟩ :=
    (signalReplRO_tableLazy n m V K q (G ⊕ L) GI GH pm cap hK).val_name ν h
  have hmem' := hmem
  simp only [sigTbl, sigCV] at hmem'
  rw [hl', tblEntries_tblMsg] at hmem'
  obtain ⟨⟨b' | u, j⟩, y, hvy⟩ := hans _ hmem'
  · have hv' : v = .name ((GRd cap).ans (.inl b') j) (ν _ y) := hvy
    subst hv'
    exact ⟨b', j, _, sigMk_of_chain_false n m V K q gpow dh ekey prf aux pm cap hK ν h _ b' j _ hmem,
      rfl⟩
  · exfalso
    obtain ⟨l, htbl, -, hpr, hnh, -⟩ :=
      sig_tbl_sym n m V K q gpow dh ekey prf aux pm cap hK hdh ν h hR hsec hcdh
    rw [htbl] at hmem
    obtain ⟨e, he, hev⟩ := List.mem_map.mp hmem
    simp only [SymMsg.realE, Prod.mk.injEq] at hev
    obtain ⟨hk, hvv⟩ := hev
    obtain ⟨v', hv'⟩ := SymMsg.exists_name_of_real_eq_name (hvv.trans hvy)
    have hc1 : SymMsg.clean e.1 = true := (hpr e he).qry j v' hv'
    obtain ⟨t₁, b₁, hb₁, -, hrest⟩ := SymMsg.exists_pair_of_real_eq_pair hk
    obtain ⟨lab, k, rfl, -, hkk⟩ := SymMsg.exists_pair_of_real_eq_pair hrest
    have hkc : SymMsg.clean k = true := by
      rw [hb₁] at hc1
      simp only [SymMsg.clean, Bool.and_eq_true] at hc1
      exact hc1.2.2
    apply hnh e he hc1 ξ hξ
    rw [hb₁]
    change SymMsg.lower k = _
    rw [← SymMsg.real_of_clean ν hkc]
    exact hkk

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

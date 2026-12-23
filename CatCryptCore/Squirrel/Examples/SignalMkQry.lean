/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalIntCtxt
public import CatCryptCore.Squirrel.Examples.SignalProtect

/-!
# The message keys of Signal are not queried

A hash query of `P.withRO d` outputs the value of the entry of the oracle table at its input. Along
a history without hit of a secret answer (`SqProtoS.RunOK`) the real table is the reading of the
symbolic table, and the output of a query without hit is the reading of the symbolic lookup at
the clean key of its input (`SqProtoS.qry_out_ne`). So no query outputs a name of a symbol that
no entry with a clean key of the symbolic table has as value.

At Signal's rewritten cut at the oracle, at the group instance, the entries of the symbolic table
whose value is a name of the key symbol of a message-key site have a symbolic key component
(`SignalAuth.SigMkInv`, a condition on the reachable histories, proved as `SignalAuth.sigMkInv`
from the protected-key invariant of `Examples/SignalProtect.lean`), and then no hash query outputs
a message key (`SignalAuth.sigQry_of_mkInv`, `SignalAuth.sigQry`).

## Main results

* `SqProtoS.storeOf_sim_runOK` — along a history without hit the store is the reading of the
  symbolic store.
* `SqProtoS.runOK_of_secFml` — `secFml` at every entry of a history without repeated entry is a
  run without hit.
* `SqProtoS.qry_out_ne` — the output of a hash query without hit is no name of a symbol that no
  entry with a clean key of the symbolic table has as value.
* `SignalAuth.SigQry` — the condition that no executed hash query outputs a message key.
* `SignalAuth.SigMkInv` — the condition that the entries of the symbolic table of Signal with a
  message key as value have a symbolic key component.
* `SignalAuth.sigQry_of_mkInv` — the condition `SigQry` of Signal's authentication from
  `SigMkInv`.
* `SignalAuth.sigMkInv`, `SignalAuth.sigQry` — `SigMkInv` and `SigQry` hold at the group
  instance with `dh (g^x) y = dh (g^y) x` and at least four sites per block: a message-key site
  has a key that is not clean, whose key component is a symbolic name along every reachable
  history with the gap Diffie-Hellman formula (`SignalAuth.sig_protSt`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}
variable {P : SqProtoS N F A C} {d : ROSpot N F A q} {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool}
  {labs : F.Hs → List LabShape} {Γ : CRef C → SecTy}

local notation "σS" => SqSigMap.symb F

/-- **The run without hit is read symbolically.** Along a history without hit, the store of
`P.withRO d` is the reading of the symbolic store. -/
theorem storeOf_sim_runOK (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst)
    (ν : NameVal N) :
    ∀ h : SqHist F (A.withRO q), P.RunOK d sec ν h →
      ∀ r, (P.withRO d).storeOf ν h r = (P.symStoreOf d sec ν h r).map (SymMsg.real ν)
  | [], _, _ => rfl
  | x :: h, ⟨h1, h2⟩, r => by
    have ih := storeOf_sim_runOK hP htag ν h h1
    have hst : P.symStoreOf d sec ν (x :: h) = if x.exec then
        ((P.withRO d).mapSig σS).updStore (NameVal.symb (secSym d sec) ν)
          (P.symStoreOf d sec ν h) x.act x.ix (SymMsg.lift x.inp)
        else P.symStoreOf d sec ν h := rfl
    rw [hst]
    simp only [storeOf]
    split
    · exact (step_sim hP htag ν h _ ih x h2).2.2.1 r
    · exact ih r

/-- **No hit from the formula of secrecy.** On a history without repeated entry, `secFml` at
every entry with the history before it is a run without hit. -/
theorem runOK_of_secFml (ν : NameVal N) :
    ∀ h : SqHist F (A.withRO q), h.Nodup →
      (∀ y ∈ h, P.secFml d sec ν (histBefore h y) y = true) → P.RunOK d sec ν h
  | [], _, _ => trivial
  | x :: h, hnd, hs => by
    rw [List.nodup_cons] at hnd
    refine ⟨runOK_of_secFml ν h hnd.2 fun y hy => ?_, ?_⟩
    · have hyx : y ≠ x := fun e => hnd.1 (e ▸ hy)
      have := hs y (List.mem_cons_of_mem _ hy)
      rwa [histBefore_cons_of_ne h hyx] at this
    · have := hs x List.mem_cons_self
      rw [histBefore_cons_self] at this
      simpa [secFml] using this

/-- **The output of a hash query.** Along a history without hit, the output of a hash query
without hit is no name of a symbol `s` of no answer of a hash query when no entry with a clean
key of the symbolic table has a name of `s` as value. -/
theorem qry_out_ne (hP : P.ROKeyOnly d sec kc labs Γ) (htag : d.TagConst) (ν : NameVal N)
    (h : SqHist F (A.withRO q)) (hrun : P.RunOK d sec ν h) (k : Fin q) (inp : SqMsg F)
    (ex : Bool) (out : SqMsg F) (hx : ¬ P.HitAt d sec ν h ⟨.inr (), k, inp, ex, out⟩)
    (s : N.Sym) (hs : ∀ j, d.ans (.inr ()) j ≠ s)
    (hinv : ∀ l, ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
        (P.symStoreOf d sec ν h) C.roTbl = tblMsg (F := F.symb) l →
      ∀ e ∈ l, SymMsg.clean e.1 = true → ∀ v, SymMsg.real ν e.2 ≠ .name s v) (v : N.Val s) :
    (P.withRO d).outVal ν ((P.withRO d).storeOf ν h) (.inr ()) k inp ≠ .name s v := by
  classical
  have hw := storeOf_sim_runOK hP htag ν h hrun
  have ho : (P.withRO d).outVal ν ((P.withRO d).storeOf ν h) (.inr ()) k inp = _ :=
    (step_sim hP htag ν h _ hw _ hx).2.1
  rw [ho]
  obtain ⟨⟨l, hT, -, -⟩, -, -⟩ := symInv_storeOf hP htag ν h
  set ρ' := ((P.withRO d).mapSig σS).cellVal (NameVal.symb (secSym d sec) ν)
    (P.symStoreOf d sec ν h) with hρ'
  have hT' : ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ' = tblMsg (F := F.symb) l := hT
  have hup' := STm.eval_tblUpsert_take (F := F.symb) (NameVal.symb (secSym d sec) ν)
    (SymMsg.lift inp) ρ' d.cap ((STm.var C.roTbl : STm N F (CRef C.withTbl)).mapSig σS)
    ((STm.input : STm N F (CRef C.withTbl)).mapSig σS)
    ((d.siteAns (V := CRef C.withTbl) (.inr k) 0).mapSig σS) l hT'
  have hinp : ((STm.input : STm N F (CRef C.withTbl)).mapSig σS).eval
      (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ' = SymMsg.lift inp := rfl
  rw [hinp] at hup'
  set v₀ := ((d.siteAns (V := CRef C.withTbl) (.inr k) 0).mapSig σS).eval
    (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ' with hv₀'
  set lnew : List (SymMsg N F.D × SymMsg N F.D) :=
    if ∃ e ∈ l.take d.cap, e.1 = SymMsg.lift inp then l else (SymMsg.lift inp, v₀) :: l
    with hlnew
  have hup : (((roQuery (C := C) d k)).mapSig σS).eval (NameVal.symb (secSym d sec) ν)
      (SymMsg.lift inp) ρ' = tblMsg (F := F.symb) lnew := by
    simp only [roQuery, STm.mapSig_tblUpsert]
    rw [hup', hlnew]
    split_ifs <;> rfl
  have hsub : ∀ e ∈ lnew, e ∈ l ∨ e = (SymMsg.lift inp, v₀) := by
    intro e he
    rw [hlnew] at he
    split_ifs at he
    · exact Or.inl he
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr rfl
      · exact Or.inl he
  change SymMsg.real ν (((STm.tblVal (d.cap + 1) (roQuery d k) .input).mapSig σS).eval
    (NameVal.symb (secSym d sec) ν) (SymMsg.lift inp) ρ') ≠ _
  rw [STm.mapSig_tblVal, STm.eval_tblVal_take (F := F.symb) _ _ _ _ (d.cap + 1) _ lnew hup]
  cases hf : (lnew.take (d.cap + 1)).find?
      (fun e => decide (e.1 = (STm.mapSig σS STm.input).eval (NameVal.symb (secSym d sec) ν)
        (SymMsg.lift inp) ρ')) with
  | none => simp [SymMsg.real]
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    have he := List.mem_of_mem_take (List.mem_of_find?_eq_some hf)
    have he1 : e.1 = SymMsg.lift inp := by
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      exact this
    rcases hsub e he with he | rfl
    · exact hinv l hT e he (he1 ▸ SymMsg.clean_lift inp) v
    · intro hc
      by_cases hj : 0 < d.nsite
      · rw [hv₀', eval_siteAns_symb d sec ν (.inr k) 0 hj] at hc
        split_ifs at hc <;> simp only [SymMsg.real, Msg.name.injEq] at hc <;>
          exact hs ⟨0, hj⟩ hc.1
      · simp [hv₀', ROSpot.siteAns, hj, STm.mapSig, STm.eval, SymMsg.real] at hc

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

/-- **The message keys are not queried.** After a reachable history of Signal's rewritten cut at
the oracle in which no secret answer is hit (`secFml` at `sigSec`) and no hash query has the
value `g^(ab)` of a pair as its first Diffie-Hellman component (`cdhFml`), no executed hash query
outputs a name of the key symbol of a message-key site (`qryFml`). The gap Diffie-Hellman
formula keeps the adversary from the keys of the X3DH sites, so every key derived from a session
key is secret, and a query at the key of the entry of a message key would hit the secret chain
key of its block. -/
def SigQry (cap : ℕ) : Prop :=
  ∀ (b : (sActs n m).Act) (j : Fin K), sigMk n m b j = true → ∀ ν pre x,
    (GRO cap).Reach ν (x :: pre) →
    (∀ y ∈ x :: pre, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore (x :: pre) y) y = true ∧
      ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
        (histBefore (x :: pre) y) y = true) →
    qryFml (sigAd n m V K q (G ⊕ L) GI GH cap b j).k ν pre x = true

/-- **The message keys have symbolic key components.** After a reachable history of Signal's
rewritten cut at the oracle at the group instance without hit of a secret answer and with the gap
Diffie-Hellman formula at every entry, an entry of the symbolic table whose value is a name of
the key symbol of a message-key site has a key whose key component is a symbolic name. -/
def SigMkInv (cap : ℕ) : Prop :=
  ∀ (b : (sActs n m).Act) (j : Fin K), sigMk n m b j = true →
    ∀ (ν : NameVal (roNames n m V K q))
      (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q)),
    (GRO cap).Reach ν pre →
    (∀ y ∈ pre, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore pre y) y = true ∧
      ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
        (histBefore pre y) y = true) →
    ∀ (l : List (SymMsg (roNames n m V K q) (G ⊕ L) × SymMsg (roNames n m V K q) (G ⊕ L))),
    (((GP).withRO (GRd cap)).mapSig (SqSigMap.symb (roFun n m V K q (G ⊕ L) GI GH))).cellVal
      (NameVal.symb (SqProtoS.secSym (GRd cap) (sigSec n m K)) ν)
      ((GP).symStoreOf (GRd cap) (sigSec n m K) ν pre)
      (signalFlow n m V (G ⊕ L) (synI n m V (G ⊕ L)) (synH n m V (G ⊕ L)) pm).cellsP.roTbl =
        tblMsg (F := (roFun n m V K q (G ⊕ L) GI GH).symb) l →
    ∀ e ∈ l, ∀ v, SymMsg.real ν e.2 = .name ((GRd cap).ans (.inl b) j) v →
      ∃ s y, e.1.snd.snd = .name s (.inr y)

omit [SampleableType G] in
/-- **The message keys are not queried** (`SigQry`): at the group instance, when the entries
of the symbolic table with a message key as value have symbolic key components (`SigMkInv`), no
executed hash query outputs a name of the key symbol of a message-key site after a reachable
history without hit of a secret answer and with the gap Diffie-Hellman formula at every entry. -/
theorem sigQry_of_mkInv (cap : ℕ) (hK : 4 ≤ K) (hI : SigMkInv n m V K q gpow dh ekey prf aux pm cap) :
    SigQry n m V K q gpow dh ekey prf aux pm cap := by
  intro b j hmk ν pre x hR hall
  obtain ⟨a | u, k, inp, ex, out⟩ := x
  · rfl
  · cases u
    obtain ⟨hRpre, -, hx⟩ := hR.cons_inv _ pre rfl
    have hnd : (⟨.inr (), k, inp, ex, out⟩ :: pre).Nodup := hR.nodup.of_map _
    have hrun := SqProtoS.runOK_of_secFml (P := GP) (d := GRd cap) (sec := sigSec n m K) ν _ hnd
      fun y hy => (hall y hy).1
    have hpre : ∀ y ∈ pre, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore pre y) y = true ∧
        ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
          (histBefore pre y) y = true := by
      intro y hy
      have hyx : y ≠ ⟨.inr (), k, inp, ex, out⟩ := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hy)
      have := hall y (List.mem_cons_of_mem _ hy)
      rwa [histBefore_cons_of_ne pre hyx] at this
    simp only [qryFml, Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_exists]
    intro hex v hv
    have hout : out = (GRO cap).outVal ν ((GRO cap).storeOf ν pre) (.inr ()) k inp := by
      have h1 := congrArg Entry.exec hx
      have h2 := congrArg Entry.out hx
      simp only [SqProtoS.stepEntry] at h1 h2
      rw [← h1, hex] at h2
      simpa using h2
    have hs : ∀ j', (GRd cap).ans (.inr ()) j' ≠ (GRd cap).ans (.inl b) j := fun j' h =>
      Sum.inr_ne_inl (Prod.mk.inj ((GRd cap).ans_inj h)).1
    refine SqProtoS.qry_out_ne (signalRepl_roKeyOnly n m V K q (G ⊕ L) GI GH pm cap hK)
      (sigRO_tagConst n m V K q (G ⊕ L) GI GH cap) ν pre hrun.1 k inp ex out hrun.2 _ hs
      (fun l hT e he hc v' hv' => ?_) v (hout.symm.trans hv)
    obtain ⟨s, y, hsy⟩ := hI b j hmk ν pre hRpre hpre l hT e he v' hv'
    have := SymMsg.clean_snd (SymMsg.clean_snd hc)
    rw [hsy] at this
    simp [SymMsg.clean] at this

omit [SampleableType G] in
/-- **The message keys have symbolic key components** (`SigMkInv`). At the group instance with
`dh (g^x) y = dh (g^y) x` and at least four sites per block, after a reachable history with the
gap Diffie-Hellman formula at every entry, an entry of the symbolic table whose value is a name of
the key symbol of a message-key site was inserted at that site, whose key is not clean, so its key
component is a symbolic name (`sig_protSt`). -/
theorem sigMkInv (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigMkInv n m V K q gpow dh ekey prf aux pm cap := by
  intro b j hmk ν pre hR hall l hT e he v hv
  obtain ⟨⟨l', hT', -, hpr⟩, -⟩ := sig_protSt n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre hR
    fun y hy i => (hall y hy).2 i
  have hl : l = l' := by
    have := congrArg tblEntries (hT.symm.trans hT')
    simpa using this
  subst hl
  obtain ⟨w, hw⟩ : ∃ w, e.2 = .name ((GRd cap).ans (.inl b) j) w := by
    rcases he2 : e.2 with ⟨s, v'⟩ | _ | _ | _ | _ <;> rw [he2] at hv
    · cases v' with
      | inl v'' =>
        simp only [SymMsg.real, Msg.name.injEq] at hv
        obtain ⟨rfl, -⟩ := hv
        exact ⟨_, rfl⟩
      | inr y =>
        simp only [SymMsg.real, Msg.name.injEq] at hv
        obtain ⟨rfl, -⟩ := hv
        exact ⟨_, rfl⟩
    all_goals simp [SymMsg.real] at hv
  have hkc : sigKc n m K (.inl b) j = false := by
    simp only [sigMk, Bool.and_eq_true, decide_eq_true_eq] at hmk
    simp only [sigKc, beq_eq_false_iff_ne, ne_eq]
    omega
  obtain ⟨tg, lab, s, y, he1⟩ := (hpr e he).nkc b j w hw hkc
  exact ⟨s, y, by rw [he1]; rfl⟩

omit [SampleableType G] in
/-- **The message keys are not queried** (`SigQry`), at the group instance with
`dh (g^x) y = dh (g^y) x` and at least four sites per block. -/
theorem sigQry (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigQry n m V K q gpow dh ekey prf aux pm cap :=
  sigQry_of_mkInv n m V K q gpow dh ekey prf aux pm cap hK (sigMkInv n m V K q gpow dh ekey prf aux pm
    cap hK hdh)

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

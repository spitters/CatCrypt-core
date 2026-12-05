/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SCKA
public import CatCryptCore.GameLang.Bridge

/-!
# The SCKA game as a plain keyed game

The SCKA game `sckaPkg C q ideal` of the game language (ADJKS Figure 1), restated as a keyed
game whose oracle is a plain function on the ten cells of the game, the used instances and the
abort flag.

* `sckaPInit`, `sckaPSend`, `sckaPRecv`, `sckaPChall`, `sckaPCorr`, `sckaPBody` — the oracle
  bodies of `sckaPkg` as distributions over the end of the call, the cells after it and its
  events, read from the cells before it.
* `sckaRun_init`, `sckaRun_send`, `sckaRun_recv`, `sckaRun_chall`, `sckaRun_corr`,
  `sckaRun_inst` — the run of each lowered body of `sckaPkg`, read through the end of the call,
  its site, the cells and the events, is the plain body.
* `SckaSysSt`, `sckaKeyed`, `sckaSys` — the state, the keyed game and its system over the
  forwarding protocol.
* `SckaInv`, `sckaPkg_step`, `sckaPkg_pres` — the invariant of the configurations of the game
  (availability of the initial oracle set and of site `1`), and one call of the typed keyed game
  of `sckaPkg` through the state map `sckaStateMap`, which keeps the used instances, the abort
  flag and the cells.
* `sckaPkg_realizes_sckaSys` — the game `sckaPkg C q ideal` and `sckaSys C q ideal` realize one
  another at distance `0`, through `Pkg.realizes_of_stateMap`.
* `SCKA_Advantage_eq_sckaSys` — the SCKA advantage of an environment is its advantage between
  the real and the ideal plain system.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Iface

variable {IK St Msg Key Co : Type} (q : ℕ)

/-- Unfolding of the oracles of `sckaIface`: an equality of oracles of the SCKA interface is an
equality of SCKA oracles. -/
theorem sckaIface_orc_eq (o o' : SckaOrc) :
    @Eq (sckaIface IK St Msg Key Co q).Orc o o' ↔ o = o' := Iff.rfl

/-- The replication index of an instance of `Send-P` is below `q`. -/
theorem sckaIdx_send_lt (P : SCKAParty) (i : sckaIdx q (.send P)) : Fin.val (n := q) i < q :=
  Fin.isLt _

/-- The replication index of an instance of `Receive-P` is below `q`. -/
theorem sckaIdx_recv_lt (P : SCKAParty) (i : sckaIdx q (.recv P)) : Fin.val (n := q) i < q :=
  Fin.isLt _

/-- The replication index of an instance of `Chall` is below `q`. -/
theorem sckaIdx_chall_lt (i : sckaIdx q .chall) : Fin.val (n := q) i < q :=
  Fin.isLt _

/-- The replication index of an instance of `Corr-P` is below `q`. -/
theorem sckaIdx_corr_lt (P : SCKAParty) (i : sckaIdx q (.corr P)) : Fin.val (n := q) i < q :=
  Fin.isLt _

end Iface

section Plain

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- The cells of the SCKA game: a value per cell. -/
abbrev SckaCells := CellId → Val (sckaSig C)

/-- The result of a plain oracle body: the end of the call, the cells after it and its
events. -/
abbrev SckaRes := CvRet (List (Val (sckaSig C))) × SckaCells C × List Unit

/-- A function symbol applied to values. -/
noncomputable abbrev sckaF (f : SckaFn) (vs : List (Val (sckaSig C))) : Val (sckaSig C) :=
  (sckaSig C).interp f vs

/-- Whether a value is the Boolean `true`. -/
abbrev sckaTrue (v : Val (sckaSig C)) : Prop := v = (sckaSig C).boolVal true

/-- The abort on a failed assertion, at the cells `m`. -/
noncomputable def sckaPViol (m : SckaCells C) : PMF (SckaRes C) :=
  PMF.pure (.abort, m, [()])

/-- The end of a call by `yield`, at the cells `m`. -/
noncomputable def sckaPYield (m : SckaCells C) : PMF (SckaRes C) :=
  PMF.pure (.yield, m, [])

/-- Recording the key `key` at the epoch `ep` by party `P`, then `rest` (`sckaRecord`). -/
noncomputable def sckaPRecord (P : SCKAParty) (ep key : Val (sckaSig C)) (m : SckaCells C)
    (rest : SckaCells C → PMF (SckaRes C)) : PMF (SckaRes C) :=
  if sckaTrue C (sckaF C .kRecOk [ep, key, m (cKeys P), m (cKeys P.other)]) then
    rest (Function.update m (cKeys P) (sckaF C .kAdd [ep, key, m (cKeys P)]))
  else sckaPViol C m

/-- The end of `Send-P` (`sckaSendTail`) on the send output `so` and the coins `co`. -/
noncomputable def sckaPSendTail (P : SCKAParty) (so co : Val (sckaSig C)) (leak : Bool)
    (m : SckaCells C) : PMF (SckaRes C) :=
  let rest : SckaCells C → PMF (SckaRes C) := fun m =>
    if sckaTrue C (sckaF C .kPfx [sckaF C .soTsnd [so], m (cKeys P)]) then
      PMF.pure (.ret ([sckaF C .soTsnd [so], sckaF C .soHas [so], sckaF C .soEp [so],
          sckaF C .soMsg [so]] ++ if leak then [co] else []),
        Function.update m (cMsgs P)
          (sckaF C .mAdd [sckaF C .soMsg [so], sckaF C .soTsnd [so], m (cMsgs P)]), [])
    else sckaPViol C m
  if sckaTrue C (sckaF C .le [m (cTcur P), sckaF C .soTsnd [so]]) then
    let m₁ := Function.update m (cTcur P) (sckaF C .soTsnd [so])
    let m₂ := Function.update m₁ (cSt P) (sckaF C .soSt [so])
    if sckaTrue C (sckaF C .soHas [so]) then
      sckaPRecord C P (sckaF C .soEp [so]) (sckaF C .soKey [so]) m₂ rest
    else rest m₂
  else sckaPViol C m

/-- `Send-P(rleak)` (`sckaSendBody`) with the leakage flag `leak`. -/
noncomputable def sckaPSend (P : SCKAParty) (leak : Bool) (m : SckaCells C) :
    PMF (SckaRes C) :=
  if sckaTrue C ⟨SckaTy.bool, leak⟩ then
    ((sckaSig C).dist SckaTy.coins).bind fun r =>
      let co : Val (sckaSig C) := ⟨SckaTy.coins, r⟩
      let v₀ := sckaF C .vuln [m (cSt P)]
      let so := sckaF C (.send P) [m (cSt P), co]
      let nv := sckaF C .diff [sckaF C .vuln [sckaF C .soSt [so]], v₀]
      if sckaTrue C (sckaF C .disj [nv, m cChal]) then
        sckaPSendTail C P so co true
          (Function.update m cExposed (sckaF C .union [m cExposed, nv]))
      else sckaPYield C m
  else
    ((sckaSig C).dist SckaTy.coins).bind fun r =>
      sckaPSendTail C P (sckaF C (.send P) [m (cSt P), ⟨SckaTy.coins, r⟩]) ⟨SckaTy.coins, r⟩
        false m

/-- `Receive-P(n)` (`sckaRecvBody`). -/
noncomputable def sckaPRecv (P : SCKAParty) (n : ℕ) (m : SckaCells C) : PMF (SckaRes C) :=
  let nv : Val (sckaSig C) := ⟨SckaTy.nat, n⟩
  if sckaTrue C (sckaF C .mHas [nv, m (cMsgs P.other)]) then
    let ro := sckaF C (.recv P) [m (cSt P), sckaF C .mMsg [nv, m (cMsgs P.other)]]
    let m₁ := Function.update m (cSt P) (sckaF C .roSt [ro])
    if sckaTrue C (sckaF C .eqNat [sckaF C .roTrcv [ro], sckaF C .mTs [nv, m₁ (cMsgs P.other)]])
    then
      let m₂ := Function.update m₁ (cTcur P) (sckaF C .max [m₁ (cTcur P), sckaF C .roTrcv [ro]])
      let rest : SckaCells C → PMF (SckaRes C) := fun m =>
        if sckaTrue C (sckaF C .kPfx [m (cTcur P), m (cKeys P)]) then
          PMF.pure (.ret [sckaF C .roTrcv [ro], sckaF C .roHas [ro], sckaF C .roEp [ro]], m, [])
        else sckaPViol C m
      if sckaTrue C (sckaF C .roHas [ro]) then
        sckaPRecord C P (sckaF C .roEp [ro]) (sckaF C .roKey [ro]) m₂ rest
      else rest m₂
    else sckaPViol C m₁
  else sckaPYield C m

/-- The answer of a challenge at the epoch value `tv` with the recorded key `K`
(`sckaChallOut`). -/
noncomputable def sckaPChallOut (ideal : Bool) (tv K : Val (sckaSig C)) (m : SckaCells C) :
    PMF (SckaRes C) :=
  if ideal then
    ((sckaSig C).dist SckaTy.key).bind fun u =>
      PMF.pure (.ret [⟨SckaTy.key, u⟩],
        Function.update m cChal (sckaF C .ins [tv, m cChal]), [])
  else PMF.pure (.ret [K], Function.update m cChal (sckaF C .ins [tv, m cChal]), [])

/-- `Chall(t)` (`sckaChallBody`). -/
noncomputable def sckaPChall (ideal : Bool) (t : ℕ) (m : SckaCells C) : PMF (SckaRes C) :=
  let tv : Val (sckaSig C) := ⟨SckaTy.nat, t⟩
  if sckaTrue C (sckaF C .or [sckaF C .mem [tv, m cExposed], sckaF C .mem [tv, m cChal]]) then
    sckaPYield C m
  else if sckaTrue C (sckaF C .kHas [tv, m (cKeys .A)]) then
    sckaPChallOut C ideal tv (sckaF C .kGet [tv, m (cKeys .A)]) m
  else if sckaTrue C (sckaF C .kHas [tv, m (cKeys .B)]) then
    sckaPChallOut C ideal tv (sckaF C .kGet [tv, m (cKeys .B)]) m
  else sckaPYield C m

/-- `Corr-P()` (`sckaCorrBody`). -/
noncomputable def sckaPCorr (P : SCKAParty) (m : SckaCells C) : PMF (SckaRes C) :=
  if sckaTrue C (sckaF C .disj [sckaF C .vuln [m (cSt P)], m cChal]) then
    let m₁ := Function.update m cExposed
      (sckaF C .union [m cExposed, sckaF C .vuln [m (cSt P)]])
    PMF.pure (.ret [m₁ (cSt P)], m₁, [])
  else sckaPYield C m

/-- The initialisation (`sckaInitBody`). -/
noncomputable def sckaPInit (m : SckaCells C) : PMF (SckaRes C) :=
  ((sckaSig C).dist SckaTy.ikey).bind fun k =>
    let m₁ := Function.update m (cSt .A) (sckaF C (.init .A) [⟨SckaTy.ikey, k⟩])
    let m₂ := Function.update m₁ (cSt .B) (sckaF C (.init .B) [⟨SckaTy.ikey, k⟩])
    PMF.pure (.ret [], m₂, [])

/-- The plain body of an oracle. -/
noncomputable def sckaPBody (ideal : Bool) : (o : SckaOrc) → sckaArg o → SckaCells C →
    PMF (SckaRes C)
  | .init, _ => sckaPInit C
  | .send P, b => sckaPSend C P b
  | .recv P, n => sckaPRecv C P n
  | .chall, t => sckaPChall C ideal t
  | .corr P, _ => sckaPCorr C P

/-- The return site of an oracle of `sckaPkg`. -/
def sckaSite : SckaOrc → Site
  | .init => 1
  | .send .A => 11
  | .send .B => 12
  | .recv .A => 13
  | .recv .B => 14
  | .chall => 15
  | .corr .A => 16
  | .corr .B => 17

/-- The site reached by an end of a call whose return site is `n`: `n` after `return`, none
otherwise. -/
def sckaSiteAt {α : Type} (n : Site) : CvRet α → Option Site
  | .ret _ => some n
  | _ => none

/-- What the plain state reads from a run of a lowered body: the end of the call, its site, the
cells after it and its events. -/
def sckaG (r : (Out (sckaSig C) × HSt (sckaSig C)) × Unit) :
    CvRet (List (Val (sckaSig C))) × Option Site × SckaCells C × List Unit :=
  (r.1.1.1, r.1.1.2, r.1.2.1.cell, r.1.2.2.map fun _ => ())

/-- A result of a plain body whose return site is `n`, with its site. -/
def sckaH (n : Site) (x : SckaRes C) :
    CvRet (List (Val (sckaSig C))) × Option Site × SckaCells C × List Unit :=
  (x.1, sckaSiteAt n x.1, x.2.1, x.2.2)

/-! ### Runs of the bodies of the SCKA game

The run lemmas of `GameLang.Bridge` at the signature `sckaSig C`, with the types of draws in
`SckaTy`: the bodies of `sckaPkg` carry their types as elements of `SckaTy`, which the generic
lemmas, whose types live in `(sckaSig C).Ty`, do not match at reducible transparency. -/

/-- A Boolean value of the SCKA game is true exactly when its Boolean is. -/
theorem sckaBool_eq_true (x : Bool) :
    ((⟨SckaTy.bool, x⟩ : Val (sckaSig C)) = (sckaSig C).boolVal true) ↔ x = true :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h => h ▸ rfl⟩

section RunL

variable (ρ : ParamVal) (ι : IdxEnv) (s : HSt (sckaSig C))

/-- The run of a lowered draw of the SCKA game. -/
theorem sckaRunL_sample (x : Var) (t : SckaTy) (k : SckaBody C) :
    runL ρ ((Body.sample x t k).lower ρ ι) s =
      ((sckaSig C).dist t).bind fun v =>
        runL ρ (k.lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2) :=
  Body.runL_lower_sample ρ ι s x t k

/-- The run of a lowered assignment of the SCKA game. -/
theorem sckaRunL_assign (x : Var) (M : Exp (sckaSig C)) (k : SckaBody C) :
    runL ρ ((Body.assign x M k).lower ρ ι) s =
      runL ρ (k.lower ρ ι) (s.1.write ι.vals [(x, M.eval (s.1.env ι))], s.2) :=
  Body.runL_lower_assign ρ ι s x M k

/-- The run of a lowered cell write of the SCKA game. -/
theorem sckaRunL_setCell (c : CellId) (M : Exp (sckaSig C)) (k : SckaBody C) :
    runL ρ ((Body.setCell c M k).lower ρ ι) s =
      runL ρ (k.lower ρ ι)
        ({ s.1 with cell := Function.update s.1.cell c (M.eval (s.1.env ι)) }, s.2) :=
  Body.runL_lower_setCell ρ ι s c M k

/-- The run of a lowered conditional of the SCKA game. -/
theorem sckaRunL_ite (M : Exp (sckaSig C)) (k₁ k₂ : SckaBody C) :
    runL ρ ((Body.ite M k₁ k₂).lower ρ ι) s =
      if M.eval (s.1.env ι) = (sckaSig C).boolVal true then runL ρ (k₁.lower ρ ι) s
      else runL ρ (k₂.lower ρ ι) s :=
  Body.runL_lower_ite ρ ι s M k₁ k₂

/-- The run of a lowered `return` of the SCKA game. -/
theorem sckaRunL_ret (ms : List (Exp (sckaSig C))) (n : Site) :
    runL ρ ((Body.ret ms n : SckaBody C).lower ρ ι) s =
      PMF.pure (((.ret (Exp.evalList (s.1.env ι) ms), some n), s), ()) :=
  Body.runL_lower_ret ρ ι s ms n

/-- The run of a lowered `yield` of the SCKA game. -/
theorem sckaRunL_yield :
    runL ρ ((Body.yield : SckaBody C).lower ρ ι) s = PMF.pure (((.yield, none), s), ()) :=
  Body.runL_lower_yield ρ ι s

/-- The run of a lowered `abort` of the SCKA game. -/
theorem sckaRunL_abort (e : SckaEv) :
    runL ρ ((Body.abort e : SckaBody C).lower ρ ι) s =
      PMF.pure (((.abort, none), (s.1, s.2 ++
        ([(e, [])] : List ((sckaSig C).EvName × List (Val (sckaSig C)))))), ()) :=
  Body.runL_lower_abort ρ ι s e

end RunL

/-- The run of the initialisation body is the plain initialisation. -/
theorem sckaRun_init (ρ : ParamVal) (m : Mem (sckaSig C)) :
    (runL ρ ((sckaInitBody C).lower ρ []) (m, [])).map (sckaG C) =
      (sckaPInit C m.cell).map (sckaH C 1) := by
  simp only [sckaInitBody, sckaAp, sckaRunL_sample, sckaRunL_setCell, sckaRunL_ret, sckaPInit,
    PMF.map_bind, PMF.pure_map]
  rfl

/-- The run of the body of `Corr-P()` is the plain corruption. -/
theorem sckaRun_corr (ρ : ParamVal) (P : SCKAParty) (n : Site) (ι : IdxEnv)
    (m : Mem (sckaSig C)) :
    (runL ρ ((sckaCorrBody C P n).lower ρ ι) (m, [])).map (sckaG C) =
      (sckaPCorr C P m.cell).map (sckaH C n) := by
  simp only [sckaCorrBody, sckaAp, sckaRunL_ite, sckaRunL_setCell, sckaRunL_ret,
    sckaRunL_yield, sckaPCorr, sckaPYield, sckaTrue, sckaF, Exp.eval, Exp.evalList, Mem.env]
  split_ifs <;> simp only [PMF.pure_map] <;> rfl

/-- The run of the body of `Chall(t)` is the plain challenge. -/
theorem sckaRun_chall (ρ : ParamVal) (ideal : Bool) (rI : RepIdx) (b : Var) (n : Site)
    (j t : ℕ) (m : Mem (sckaSig C)) :
    (runL ρ ((sckaChallBody C ideal rI b n).lower ρ [(rI, j)])
        (m.write [j] [(b, ⟨SckaTy.nat, t⟩)], [])).map (sckaG C) =
      (sckaPChall C ideal t m.cell).map (sckaH C n) := by
  cases ideal <;>
  simp only [sckaChallBody, sckaChallOut, sckaAp, sckaLv, sckaRunL_ite, sckaRunL_setCell,
    sckaRunL_ret, sckaRunL_yield, sckaRunL_sample, sckaPChall, sckaPChallOut, sckaPYield,
    sckaTrue, sckaF, Bool.false_eq_true, ite_true, ite_false] <;>
  simp [Exp.eval, Exp.evalList, Mem.env, Mem.write, IdxEnv.get, IdxEnv.vals] <;>
  split_ifs <;> simp only [PMF.pure_map, PMF.map_bind] <;> rfl

/-- The run of the body of `Receive-P(n)` is the plain receive. -/
theorem sckaRun_recv (ρ : ParamVal) (P : SCKAParty) (rI : RepIdx) (b : Var) (n : Site)
    (j k : ℕ) (m : Mem (sckaSig C)) :
    (runL ρ ((sckaRecvBody C P rI b n).lower ρ [(rI, j)])
        (m.write [j] [(b, ⟨SckaTy.nat, k⟩)], [])).map (sckaG C) =
      (sckaPRecv C P k m.cell).map (sckaH C n) := by
  simp only [sckaRecvBody, sckaRecord, sckaViol, sckaAp, sckaLv, sckaRunL_ite,
    sckaRunL_setCell, sckaRunL_assign, sckaRunL_ret, sckaRunL_yield, sckaRunL_abort,
    sckaPRecv, sckaPRecord, sckaPViol, sckaPYield, sckaTrue, sckaF]
  simp [Exp.eval, Exp.evalList, Mem.env, Mem.write, IdxEnv.get, IdxEnv.vals]
  split_ifs <;> simp only [PMF.pure_map] <;> rfl

/-- The run of the end of `Send-P` from a memory holding the send output `so` and the coins
`co` at the instance `j` is the plain end of the send. -/
theorem sckaRun_sendTail (ρ : ParamVal) (P : SCKAParty) (rI : RepIdx) (b : Var) (n : Site)
    (j : ℕ) (leak : Bool) (m : Mem (sckaSig C)) (so co : Val (sckaSig C))
    (hso : m.arr (b + 3) [j] = some so) (hco : m.arr (b + 1) [j] = some co) :
    (runL ρ ((sckaSendTail C P rI b n leak).lower ρ [(rI, j)]) (m, [])).map (sckaG C) =
      (sckaPSendTail C P so co leak m.cell).map (sckaH C n) := by
  cases leak <;>
  simp only [sckaSendTail, sckaRecord, sckaViol, sckaAp, sckaLv, sckaRunL_ite,
    sckaRunL_setCell, sckaRunL_ret, sckaRunL_abort, sckaPSendTail, sckaPRecord, sckaPViol,
    sckaTrue, sckaF, Bool.false_eq_true, ite_true, ite_false, List.append_nil,
    List.cons_append, List.nil_append] <;>
  simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, hso, hco] <;>
  split_ifs <;> simp only [PMF.pure_map] <;> rfl

/-- The run of the body of `Send-P(rleak)` is the plain send. -/
theorem sckaRun_send (ρ : ParamVal) (P : SCKAParty) (rI : RepIdx) (b : Var) (n : Site)
    (j : ℕ) (leak : Bool) (m : Mem (sckaSig C)) :
    (runL ρ ((sckaSendBody C P rI b n).lower ρ [(rI, j)])
        (m.write [j] [(b, ⟨SckaTy.bool, leak⟩)], [])).map (sckaG C) =
      (sckaPSend C P leak m.cell).map (sckaH C n) := by
  cases leak
  · simp only [sckaSendBody, sckaAp, sckaLv, sckaRunL_ite, sckaRunL_sample, sckaRunL_assign,
      sckaPSend, sckaTrue, sckaF]
    simp only [Exp.eval, Exp.evalList, Mem.env, Mem.write, IdxEnv.get, IdxEnv.vals,
      sckaBool_eq_true]
    simp only [BEq.rfl, List.find?_cons_of_pos, Option.map_some, Option.getD_some,
      List.map_cons, CvSig.valIdx_idxVal, List.map_nil, Function.update_self, sckaBool_eq_true,
      Bool.false_eq_true, ↓reduceIte, ne_eq, Nat.add_eq_left, one_ne_zero, not_false_eq_true,
      Function.update_of_ne, Nat.add_left_cancel_iff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero,
      PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    exact sckaRun_sendTail C ρ P rI b n j false _ _ _ (by simp) (by simp)
  · simp only [sckaSendBody, sckaAp, sckaLv, sckaRunL_ite, sckaRunL_sample, sckaRunL_assign,
      sckaRunL_setCell, sckaRunL_yield, sckaPSend, sckaPYield, sckaTrue, sckaF]
    simp only [Exp.eval, Exp.evalList, Mem.env, Mem.write, IdxEnv.get, IdxEnv.vals,
      sckaBool_eq_true]
    simp only [BEq.rfl, List.find?_cons_of_pos, Option.map_some, Option.getD_some,
      List.map_cons, CvSig.valIdx_idxVal, List.map_nil, Function.update_self, sckaBool_eq_true,
      ↓reduceIte, ne_eq, Nat.add_eq_left, not_false_eq_true, Function.update_of_ne,
      Nat.add_left_cancel_iff, OfNat.ofNat_ne_one, OfNat.ofNat_ne_zero, OfNat.ofNat_eq_ofNat,
      Nat.succ_ne_self, OfNat.one_ne_ofNat, Nat.reduceEqDiff, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    split_ifs
    · exact sckaRun_sendTail C ρ P rI b n j true _
        ((sckaSig C).interp (SckaFn.send P) [m.cell (cSt P), ⟨SckaTy.coins, r⟩])
        ⟨SckaTy.coins, r⟩ (by simp) (by simp)
    · simp only [PMF.pure_map]
      rfl

/-! ### The plain keyed game -/

variable (q : ℕ)

/-- The state of the plain SCKA game: the used instances, whether the game has aborted, and the
cells. -/
structure SckaSysSt where
  /-- The instances already called. -/
  used : (o : (sckaIface IK St Msg Key Co q).Orc) → (sckaIface IK St Msg Key Co q).Idx o → Bool
  /-- Whether an assertion has failed. -/
  stopped : Bool
  /-- The cells. -/
  cell : SckaCells C

/-- The initial cells: the default value of the type of each of the ten cells. -/
noncomputable def sckaCells0 : SckaCells C
  | 0 | 1 => ⟨SckaTy.st, (default : St)⟩
  | 2 | 3 => ⟨SckaTy.nat, (0 : ℕ)⟩
  | 4 | 5 => ⟨SckaTy.keys, ([] : List (ℕ × Key))⟩
  | 6 | 7 => ⟨SckaTy.msgs, ([] : List (Msg × ℕ))⟩
  | 8 | 9 => ⟨SckaTy.eset, (∅ : Finset ℕ)⟩
  | _ => (sckaSig C).dfltVal

/-- Whether the oracle `o` is available: the initialisation always, the others once the
initialisation has been called. -/
def SckaSysSt.avail (s : SckaSysSt C q) : SckaOrc → Bool
  | .init => true
  | _ => s.used .init ()

/-- **The plain SCKA game** of the scheme `C` with `q` instances of each oracle, real
(`ideal = false`) or ideal (`ideal = true`). A call is refused after an abort, at a used
instance, and before the initialisation; otherwise the plain body of its oracle runs on the
cells, the instance becomes used, and an abort stops the game. -/
noncomputable def sckaKeyed (ideal : Bool) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) where
  Key := Unit
  State := SckaSysSt C q
  keyDist := PMF.pure ()
  oracle _ s a :=
    if s.stopped || s.used a.1 a.2.1 || !s.avail C q a.1 then PMF.pure ((none, []), s)
    else (sckaPBody C ideal a.1 a.2.2 s.cell).map fun x =>
      ((some ⟨a.1, x.1⟩, x.2.2),
        { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
          stopped := s.stopped || x.1.isAbort
          cell := x.2.1 })
  init := ⟨fun _ _ => false, false, sckaCells0 C⟩

/-- The system of the plain SCKA game over the forwarding protocol. -/
noncomputable def sckaSys (ideal : Bool) :=
  OProt.oracle.sys (sckaKeyed C q ideal)

/-! ### The game of `sckaPkg` through a state map -/

variable (ideal : Bool)

/-- The configurations of the game of `sckaPkg C q ideal`. -/
abbrev SckaConf := CvConf ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q))

/-- The state map: the used instances, the abort flag and the cells of a configuration. -/
def sckaStateMap (c : SckaConf C q ideal) : SckaSysSt C q :=
  ⟨c.used, c.stopped, c.st.1.mem.cell⟩

/-- The invariant of the configurations: the initial oracle set is available at the empty
index list, and the oracle set of site `1` exactly when the initialisation has been called. -/
def SckaInv (c : SckaConf C q ideal) : Prop :=
  c.st.1.avail none = (fun pre => if pre = [] then some [] else none) ∧
  c.st.1.avail (some 1) =
    (fun pre => if pre = [] ∧ c.used SckaOrc.init () = true then some [] else none)

/-- The instance of the oracle `o` at the replication index `i`: its index environment, its
argument variables and its body. -/
def sckaInstOf : (o : SckaOrc) → sckaIdx q o →
    IdxEnv × List (Var × (sckaSig C).Ty) × SckaBody C
  | .init, _ => ([], [], sckaInitBody C)
  | .send .A, i => ([(0, Fin.val (n := q) i)], [(10, SckaTy.bool)], sckaSendBody C .A 0 10 11)
  | .send .B, i => ([(1, Fin.val (n := q) i)], [(30, SckaTy.bool)], sckaSendBody C .B 1 30 12)
  | .recv .A, i => ([(2, Fin.val (n := q) i)], [(50, SckaTy.nat)], sckaRecvBody C .A 2 50 13)
  | .recv .B, i => ([(3, Fin.val (n := q) i)], [(70, SckaTy.nat)], sckaRecvBody C .B 3 70 14)
  | .chall, i => ([(4, Fin.val (n := q) i)], [(90, SckaTy.nat)], sckaChallBody C ideal 4 90 15)
  | .corr .A, i => ([(5, Fin.val (n := q) i)], [], sckaCorrBody C .A 16)
  | .corr .B, i => ([(6, Fin.val (n := q) i)], [], sckaCorrBody C .B 17)

/-- At a configuration of the invariant, the instance of a call is `sckaInstOf` when its oracle
is available. -/
theorem sckaPkg_inst? (c : SckaConf C q ideal) (h : SckaInv C q ideal c) (o : SckaOrc)
    (i : sckaIdx q o) :
    (sckaPkg C q ideal).inst? (fun _ => q) c.st.1.avail o ((sckaEnc C q).idx o i) =
      if (sckaStateMap C q ideal c).avail C q o then some (sckaInstOf C q ideal o i)
      else none := by
  rcases o with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | ⟨_ | _⟩ <;>
  by_cases hu : c.used SckaOrc.init () = true <;>
  simp [Pkg.inst?, Pkg.siteList, sckaPkg, sckaEnc, h.1, h.2, Pkg.oset?, OSet.inst?,
      sckaInstOf, SckaSysSt.avail, sckaStateMap, hu, sckaIface_orc_eq,
      sckaIdx_send_lt, sckaIdx_recv_lt, sckaIdx_chall_lt, sckaIdx_corr_lt]

/-- At a configuration of the invariant, the guard of a call holds exactly when its oracle is
available: the oracles of `sckaPkg` have no guards. -/
theorem sckaPkg_guardOk (c : SckaConf C q ideal) (h : SckaInv C q ideal c) (o : SckaOrc)
    (i : sckaIdx q o) (vs : List (Val (sckaSig C))) :
    (sckaPkg C q ideal).guardOk (fun _ => q) c.st.1.mem c.st.1.avail o ((sckaEnc C q).idx o i)
        vs =
      (sckaStateMap C q ideal c).avail C q o := by
  rcases o with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | ⟨_ | _⟩ <;>
  by_cases hu : c.used SckaOrc.init () = true <;>
  simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, sckaPkg, sckaEnc, h.1, h.2, Pkg.oset?,
      OSet.guard?, SckaSysSt.avail, sckaStateMap, hu, sckaIface_orc_eq, Mem.guardHolds,
      sckaIdx_send_lt, sckaIdx_recv_lt, sckaIdx_chall_lt, sckaIdx_corr_lt]

/-- At a configuration of the invariant, a call is refused exactly when the plain game refuses
it from the state of the configuration. -/
theorem sckaPkg_blocked (c : SckaConf C q ideal) (h : SckaInv C q ideal c)
    (a : CvCall (sckaIface IK St Msg Key Co q)) :
    ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).blocked c a =
      ((sckaStateMap C q ideal c).stopped || (sckaStateMap C q ideal c).used a.1 a.2.1 ||
        !(sckaStateMap C q ideal c).avail C q a.1) := by
  have hi := sckaPkg_inst? C q ideal c h a.1 a.2.1
  have hg := sckaPkg_guardOk C q ideal c h a.1 a.2.1 ((sckaEnc C q).arg a.1 a.2.2)
  simp only [CvGame.blocked, Pkg.den, hi, hg]
  cases (sckaStateMap C q ideal c).avail C q a.1 <;> simp [sckaStateMap]

/-- The run of the body of the instance of a call is the plain body of its oracle. -/
theorem sckaRun_inst (ρ : ParamVal) (o : SckaOrc) (i : sckaIdx q o) (x : sckaArg o)
    (m : Mem (sckaSig C)) :
    (runL ρ ((sckaInstOf C q ideal o i).2.2.lower ρ (sckaInstOf C q ideal o i).1)
        (m.write (sckaInstOf C q ideal o i).1.vals
          (((sckaInstOf C q ideal o i).2.1.map Prod.fst).zip ((sckaEnc C q).arg o x)), [])).map
        (sckaG C) =
      (sckaPBody C ideal o x m.cell).map (sckaH C (sckaSite o)) := by
  rcases o with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | ⟨_ | _⟩
  · exact sckaRun_init C ρ m
  · exact sckaRun_send C ρ .A 0 10 11 _ x m
  · exact sckaRun_send C ρ .B 1 30 12 _ x m
  · exact sckaRun_recv C ρ .A 2 50 13 _ x m
  · exact sckaRun_recv C ρ .B 3 70 14 _ x m
  · exact sckaRun_chall C ρ ideal 4 90 15 _ x m
  · exact sckaRun_corr C ρ .A 16 _ m
  · exact sckaRun_corr C ρ .B 17 _ m

/-- Fixing the empty list of initial draws leaves the memory. -/
theorem sckaFixKey_mem (st : DenSt (sckaSig C)) (k : List (Val (sckaSig C))) :
    (st.fixKey (sckaPkg C q ideal).init k).mem = st.mem := by
  unfold DenSt.fixKey
  split <;> rfl

/-- The initial configuration satisfies the invariant. -/
theorem sckaPkg_inv_init :
    SckaInv C q ideal ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).sys.init := by
  refine ⟨funext fun pre => ?_, funext fun pre => ?_⟩ <;>
  simp [CvGame.sys, Pkg.den, Pkg.initSt]

/-- The state map sends the initial configuration to the initial state of the plain game. -/
theorem sckaPkg_stateMap_init :
    sckaStateMap C q ideal ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).sys.init =
      (sckaKeyed C q ideal).init := by
  simp only [sckaStateMap, sckaKeyed, CvGame.sys, Pkg.den, Pkg.initSt, SckaSysSt.mk.injEq,
    true_and]
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
  simp [Pkg.initMem, sckaPkg, sckaCell, sckaCells0, sckaAp] <;> rfl

/-- What the state map reads from the answer of an unblocked call `⟨o, i, _⟩` from `c`, as a
function of what `sckaG` reads from the run of its body. -/
def sckaAnsQ (c : SckaConf C q ideal) (o : (sckaIface IK St Msg Key Co q).Orc)
    (i : (sckaIface IK St Msg Key Co q).Idx o)
    (y : CvRet (List (Val (sckaSig C))) × Option Site × SckaCells C × List Unit) :
    CvOut (sckaIface IK St Msg Key Co q) × SckaSysSt C q :=
  ((some ⟨o, y.1⟩, y.2.2.2),
    { used := Function.update c.used o (Function.update (c.used o) i true)
      stopped := c.stopped || y.1.isAbort
      cell := y.2.2.1 })

/-- At a configuration of the invariant, an unblocked call has the instance `sckaInstOf`. -/
theorem sckaPkg_inst?_of_avail (c : SckaConf C q ideal) (h : SckaInv C q ideal c) (o : SckaOrc)
    (i : sckaIdx q o) (hav : (sckaStateMap C q ideal c).avail C q o = true) :
    (sckaPkg C q ideal).inst? (fun _ => q) c.st.1.avail o ((sckaEnc C q).idx o i) =
      some ((sckaInstOf C q ideal o i).1, (sckaInstOf C q ideal o i).2.1,
        (sckaInstOf C q ideal o i).2.2) := by
  rw [sckaPkg_inst? C q ideal c h o i, ite_eq_left hav]

/-- Fixing the initial draws of a configuration leaves its memory. -/
theorem sckaConf_fixKey_mem (c : SckaConf C q ideal) (k : List (Val (sckaSig C))) :
    (DenSt.fixKey (sckaPkg C q ideal).init k c.st.1).mem = c.st.1.mem :=
  sckaFixKey_mem C q ideal c.st.1 k

/-- **One call through the state map.** At a configuration of the invariant, a call of the typed
keyed game of `sckaPkg C q ideal`, read through `sckaStateMap`, is a call of the plain game. -/
theorem sckaPkg_step (k : TKey (sckaSig C) (sckaPkg C q ideal).init) (c : SckaConf C q ideal)
    (h : SckaInv C q ideal c) (a : CvCall (sckaIface IK St Msg Key Co q)) :
    (((sckaPkg C q ideal).keyedGame (fun _ => q) (sckaEnc C q)).oracle k c a).map
        (Prod.map id (sckaStateMap C q ideal)) =
      (sckaKeyed C q ideal).oracle () (sckaStateMap C q ideal c) a := by
  obtain ⟨o, i, x⟩ := a
  have hbl := sckaPkg_blocked C q ideal c h ⟨o, i, x⟩
  by_cases hav : ((sckaStateMap C q ideal c).stopped || (sckaStateMap C q ideal c).used o i ||
      !(sckaStateMap C q ideal c).avail C q o) = true
  · have hb := hbl.trans hav
    change ((sckaPkg C q ideal).keyedOracle (fun _ => q) (sckaEnc C q) k.toList c _).map _ = _
    simp only [Pkg.keyedOracle, hb, ite_true, PMF.pure_map, sckaKeyed]
    rw [ite_eq_left hav]
    rfl
  · have hb : ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).blocked c ⟨o, i, x⟩ =
        false := by
      rw [hbl]
      simpa using hav
    have hav' : (sckaStateMap C q ideal c).avail C q o = true := by
      revert hav
      cases (sckaStateMap C q ideal c).avail C q o <;> simp
    rw [(sckaPkg C q ideal).keyedOracle_unblocked (fun _ => q) (sckaEnc C q) k c _ hb
      (sckaPkg_inst?_of_avail C q ideal c h o i hav'), PMF.map_comp]
    refine (congrArg (fun g => PMF.map g _)
      (?_ : _ = sckaAnsQ C q ideal c o i ∘ sckaG C)).trans ?_
    · funext r
      rcases r with ⟨⟨⟨ret, s⟩, m, ev⟩, ⟨⟩⟩
      cases ret <;> rfl
    · rw [← PMF.map_comp, sckaConf_fixKey_mem]
      erw [sckaRun_inst C q ideal _ o i x]
      rw [PMF.map_comp]
      exact (ite_eq_right hav).symm

/-- Every run of the plain initialisation ends with `return`. -/
theorem sckaPInit_ret (m : SckaCells C) (y : SckaRes C) (hy : y ∈ (sckaPInit C m).support) :
    ∃ vs, y.1 = .ret vs := by
  simp only [sckaPInit, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hy
  obtain ⟨_, _, rfl⟩ := hy
  exact ⟨_, rfl⟩

/-- The site of a run of the body of the instance of a call: the return site of its oracle
after `return`, none otherwise; the initialisation always returns. -/
theorem sckaRun_site (ρ : ParamVal) (o : SckaOrc) (i : sckaIdx q o) (x : sckaArg o)
    (m : Mem (sckaSig C)) (r : (Out (sckaSig C) × HSt (sckaSig C)) × Unit)
    (hr : r ∈ (runL ρ ((sckaInstOf C q ideal o i).2.2.lower ρ (sckaInstOf C q ideal o i).1)
        (m.write (sckaInstOf C q ideal o i).1.vals
          (((sckaInstOf C q ideal o i).2.1.map Prod.fst).zip ((sckaEnc C q).arg o x)),
          [])).support) :
    r.1.1.2 = sckaSiteAt (sckaSite o) r.1.1.1 ∧ (o = .init → ∃ vs, r.1.1.1 = .ret vs) := by
  have hg : sckaG C r ∈ ((sckaPBody C ideal o x m.cell).map (sckaH C (sckaSite o))).support := by
    rw [← sckaRun_inst C q ideal ρ o i x m]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
  obtain ⟨y, hy, hyr⟩ := (PMF.mem_support_map_iff _ _ _).1 hg
  simp only [sckaH, sckaG, Prod.mk.injEq] at hyr
  obtain ⟨h1, h2, -, -⟩ := hyr
  refine ⟨by rw [← h1, ← h2], fun ho => ?_⟩
  subst ho
  obtain ⟨vs, hvs⟩ := sckaPInit_ret C m.cell y hy
  exact ⟨vs, by rw [← h1, hvs]⟩

/-- Fixing the initial draws of a configuration leaves its availability. -/
theorem sckaConf_fixKey_avail (c : SckaConf C q ideal) (k : List (Val (sckaSig C))) :
    (DenSt.fixKey (sckaPkg C q ideal).init k c.st.1).avail = c.st.1.avail :=
  DenSt.fixKey_avail _ _ _

/-- A call of an oracle other than the initialisation leaves whether the initialisation has
been called. -/
theorem sckaUsed_update_init (c : SckaConf C q ideal) (o : (sckaIface IK St Msg Key Co q).Orc)
    (ho : o ≠ SckaOrc.init) (v : (sckaIface IK St Msg Key Co q).Idx o → Bool) :
    Function.update c.used o v SckaOrc.init () = c.used SckaOrc.init () := by
  rw [Function.update_of_ne (Ne.symm ho)]

/-- A call of the initialisation marks it called. -/
theorem sckaUsed_update_self (c : SckaConf C q ideal)
    (i : (sckaIface IK St Msg Key Co q).Idx (SckaOrc.init : (sckaIface IK St Msg Key Co q).Orc)) :
    Function.update c.used (SckaOrc.init : (sckaIface IK St Msg Key Co q).Orc)
      (@Function.update _ (fun _ => Bool) ((sckaIface IK St Msg Key Co q).decIdx SckaOrc.init)
        (c.used SckaOrc.init) i true) SckaOrc.init () = true := by
  cases i
  rfl

/-- The calls of the typed keyed game of `sckaPkg C q ideal` keep the invariant. -/
theorem sckaPkg_pres (k : TKey (sckaSig C) (sckaPkg C q ideal).init) (c : SckaConf C q ideal)
    (h : SckaInv C q ideal c) (a : CvCall (sckaIface IK St Msg Key Co q)) :
    ∀ z ∈ (((sckaPkg C q ideal).keyedGame (fun _ => q) (sckaEnc C q)).oracle k c a).support,
      SckaInv C q ideal z.2 := by
  intro z hz
  obtain ⟨o, i, x⟩ := a
  have hbl := sckaPkg_blocked C q ideal c h ⟨o, i, x⟩
  by_cases hav : ((sckaStateMap C q ideal c).stopped || (sckaStateMap C q ideal c).used o i ||
      !(sckaStateMap C q ideal c).avail C q o) = true
  · have hb := hbl.trans hav
    change z ∈ ((sckaPkg C q ideal).keyedOracle (fun _ => q) (sckaEnc C q) k.toList c _).support
      at hz
    simp only [Pkg.keyedOracle, hb, ite_true, PMF.support_pure] at hz
    subst hz
    exact h
  · have hb : ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).blocked c ⟨o, i, x⟩ =
        false := by
      rw [hbl]
      simpa using hav
    have hav' : (sckaStateMap C q ideal c).avail C q o = true := by
      revert hav
      cases (sckaStateMap C q ideal c).avail C q o <;> simp
    rw [(sckaPkg C q ideal).keyedOracle_unblocked (fun _ => q) (sckaEnc C q) k c _ hb
      (sckaPkg_inst?_of_avail C q ideal c h o i hav')] at hz
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    rw [sckaConf_fixKey_mem] at hr
    obtain ⟨hs, hinit⟩ := sckaRun_site C q ideal _ o i x c.st.1.mem r hr
    obtain ⟨⟨⟨ret, s⟩, m, ev⟩, ⟨⟩⟩ := r
    simp only at hs hinit
    subst hs
    rcases o with _ | ⟨_ | _⟩ | ⟨_ | _⟩ | _ | ⟨_ | _⟩
    · obtain ⟨vs, rfl⟩ := hinit rfl
      refine ⟨funext fun pre => ?_, funext fun pre => ?_⟩
      · simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after, sckaSiteAt, sckaSite,
          sckaConf_fixKey_avail, h.2, IdxEnv.vals, sckaInstOf, List.map_nil, Prod.swap_prod_mk,
          ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne, h.1]
      · simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after, sckaSiteAt, sckaSite,
          sckaConf_fixKey_avail, h.2, IdxEnv.vals, sckaInstOf, List.map_nil, Prod.swap_prod_mk,
          Function.update_self, Function.update_apply]
        erw [sckaUsed_update_self C q ideal c i]
        grind
    all_goals
      refine ⟨funext fun pre => ?_, funext fun pre => ?_⟩ <;> cases ret
    all_goals
      simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after, sckaSiteAt, sckaSite,
        sckaConf_fixKey_avail, sckaInstOf, Prod.swap_prod_mk, ne_eq, reduceCtorEq,
        not_false_eq_true, Function.update_of_ne, Option.some.injEq, OfNat.one_ne_ofNat, h.1,
        h.2]
    all_goals
      erw [sckaUsed_update_init C q ideal c _ ?_]
      intro hh
      cases hh

/-- **The SCKA game as a plain game.** The game `sckaPkg C q ideal` and the system of the plain
SCKA game `sckaSys C q ideal` realize one another at distance `0`. -/
theorem sckaPkg_realizes_sckaSys :
    Realizes ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).sys (sckaSys C q ideal)
        (fun _ _ => 0) ∧
      Realizes (sckaSys C q ideal) ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).sys
        (fun _ _ => 0) :=
  (sckaPkg C q ideal).realizes_of_stateMap (fun _ => q) (sckaEnc C q) (sckaKeyed C q ideal)
    (fun _ => ()) (PMF.map_const _ _).symm (fun _ => sckaStateMap C q ideal)
    (fun _ => SckaInv C q ideal) (fun _ => sckaPkg_inv_init C q ideal)
    (fun _ => sckaPkg_stateMap_init C q ideal) (fun k c a h => sckaPkg_pres C q ideal k c h a)
    (fun k c a h => sckaPkg_step C q ideal k c h a)

/-- An environment accepts the game `sckaPkg C q ideal` and the plain system `sckaSys C q ideal`
with the same probability. -/
theorem sckaPkg_prTrue_eq {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface IK St Msg Key Co q))
      (CvOut (sckaIface IK St Msg Key Co q))) ζ) :
    prTrue (SPComp.bind (view ((sckaPkg C q ideal).game (fun _ => q) (sckaEnc C q)).sys
        Z.input) Z.dist) Z.heap =
      prTrue (SPComp.bind (view (sckaSys C q ideal) Z.input) Z.dist) Z.heap := by
  have h : absDiff (prTrue (SPComp.bind (view ((sckaPkg C q ideal).game (fun _ => q)
      (sckaEnc C q)).sys Z.input) Z.dist) Z.heap)
      (prTrue (SPComp.bind (view (sckaSys C q ideal) Z.input) Z.dist) Z.heap) = 0 :=
    le_antisymm ((sckaPkg_realizes_sckaSys C q ideal).1 ζ Z) bot_le
  unfold absDiff at h
  have h₁ := le_antisymm (h ▸ le_sup_left) bot_le
  have h₂ := le_antisymm (h ▸ le_sup_right) bot_le
  exact le_antisymm (tsub_eq_zero_iff_le.1 h₁) (tsub_eq_zero_iff_le.1 h₂)

end Plain

section Advantage

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

/-- **The SCKA advantage through the plain game.** The SCKA advantage of an environment is its
advantage between the real and the ideal plain SCKA systems. -/
theorem SCKA_Advantage_eq_sckaSys (C : SCKADef IK St Msg Key Co) (q : ℕ) {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface IK St Msg Key Co q))
      (CvOut (sckaIface IK St Msg Key Co q))) ζ) :
    SCKA_Advantage C q Z = adv (sckaSys C q false) (sckaSys C q true) Z := by
  unfold SCKA_Advantage
  rw [adv_eq, adv_eq, sckaPkg_prTrue_eq C q false Z, sckaPkg_prTrue_eq C q true Z]

end Advantage

end CatCrypt.Crypto.Messaging

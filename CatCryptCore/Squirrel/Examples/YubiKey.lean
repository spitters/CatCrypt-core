/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.IntCtxt

/-!
# The YubiKey protocol with counter cells

The YubiKey one-time-password protocol of Squirrel's `stateful/yubikey.sp` (Baelde, Delaune,
Moreau, CSF 2020) as a protocol with cells. The token `pid` keeps a counter cell `cpt(pid)` and
the server a counter cell `SCpt(pid)`, both starting at `0`. A press `(pid, j)` increments
`cpt(pid)` and outputs `⟨nonce(pid, j), senc(⟨secret(pid), cpt(pid) + 1⟩, npr(pid, j), k(pid))⟩`.
The server session `(pid, ii)` decrypts the second component of the second component of its
input under `k(pid)`, accepts when the decryption does not fail, its first component is
`secret(pid)` and its counter exceeds `SCpt(pid)`, and then sets `SCpt(pid)` to that counter.
Counters are natural numbers with the function symbols `succ` and `lt`; the encryption and the
decryption are the hash symbols `enc` and `dec` of an arbitrary interpretation `H`, the failure
of the decryption being `false`.

## Main results

* `Examples.yubikey` — the protocol, with the INT-CTXT spot `Examples.ykSpot`
  (`Examples.yubikey_encPos`).
* `Examples.yubikey_noreplay` — two accepting server sessions of the same token accept different
  counters, with error `0`, by an invariant of the server counter cells.
* `Examples.yubikey_injective` — every successful decryption of the server under `k(pid)` is at
  a ciphertext that an earlier encryption under `k(pid)` produced, except with the INT-CTXT
  advantage of the reduction `SqProtoS.intCtxtRed` (`intctxt_ruleS`).

`yubikey_injective` is stated with the formula `SqProtoS.ctxtFml` of the INT-CTXT rule at the
spot of the protocol, a reduced form of Squirrel's `injective_correspondence`, which states that
a server acceptance has a press of the same token with the same counter.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- Name symbols of YubiKey: the keys, the encryption randomness, the secrets and the nonces. -/
inductive YkSym
  | key
  | npr
  | secret
  | nonce
  deriving DecidableEq

/-- The four name symbols of YubiKey. -/
instance YkSym.fintype : Fintype YkSym :=
  ⟨{.key, .npr, .secret, .nonce}, fun x => by cases x <;> simp⟩

/-- Index types of YubiKey: `k(pid)`, `npr(pid, j)`, `secret(pid)`, `nonce(pid, j)`. -/
abbrev ykIdx (np nj : ℕ) : YkSym → Type
  | .key => Fin np
  | .npr => Fin np × Fin nj
  | .secret => Fin np
  | .nonce => Fin np × Fin nj

/-- The index types of YubiKey are finite. -/
instance ykIdx.fintype (np nj : ℕ) (s : YkSym) : Fintype (ykIdx np nj s) := by
  cases s <;> infer_instance

/-- The index types of YubiKey have decidable equality. -/
instance ykIdx.decEq (np nj : ℕ) (s : YkSym) : DecidableEq (ykIdx np nj s) := by
  cases s <;> infer_instance

/-- The names of YubiKey with `np` tokens, `nj` presses per token and values in `V`. -/
noncomputable abbrev ykNames (np nj : ℕ) (V : Type) [Fintype V] [Nonempty V] : NameSig where
  Sym := YkSym
  Idx := ykIdx np nj
  Val _ := V

/-- Function symbols of YubiKey: the successor and the comparison of counters. -/
inductive YkFn
  | succ
  | lt

/-- Hash symbols of YubiKey: encryption and decryption. -/
inductive YkHs
  | enc
  | dec
  deriving DecidableEq

/-- The successor of a counter; the empty message on a message that is not a counter. -/
def ykSucc {N : NameSig} : Msg N ℕ → Msg N ℕ
  | .dat n => .dat (n + 1)
  | _ => .empty

/-- The comparison `a < b` of the counters of a pair `⟨a, b⟩`; `false` on other messages. -/
def ykLt {N : NameSig} : Msg N ℕ → Msg N ℕ
  | .pair (.dat a) (.dat b) => .bool (decide (a < b))
  | _ => .bool false

variable {np nj ns : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- The function signature of YubiKey: counters `ℕ`, `succ` and `lt` interpreted on counters,
and the encryption and decryption interpreted by `H`. -/
noncomputable abbrev ykFun (np nj : ℕ) (V : Type) [Fintype V] [Nonempty V]
    (H : YkHs → Msg (ykNames np nj V) ℕ → Msg (ykNames np nj V) ℕ → Msg (ykNames np nj V) ℕ) :
    FunSig (ykNames np nj V) where
  D := ℕ
  Fn := YkFn
  Hs := YkHs
  fn f := match f with
    | .succ => ykSucc
    | .lt => ykLt
  hash := H

/-- Cell symbols of YubiKey: the token counters and the server counters. -/
inductive YkCell
  | cpt
  | scpt
  deriving DecidableEq

/-- The two cell symbols of YubiKey. -/
instance YkCell.fintype : Fintype YkCell :=
  ⟨{.cpt, .scpt}, fun x => by cases x <;> simp⟩

/-- The cells of YubiKey: `cpt(pid)` and `SCpt(pid)` for `np` tokens. -/
abbrev ykCells (np : ℕ) : CellSig where
  Cell := YkCell
  Idx _ := Fin np

/-- Actions of YubiKey: the press of a token and the server session. -/
inductive YkAct
  | press
  | server
  deriving DecidableEq

/-- The two actions. -/
instance YkAct.fintype : Fintype YkAct :=
  ⟨{.press, .server}, fun x => by cases x <;> simp⟩

/-- Index types of the actions: the press `(pid, j)` and the server session `(pid, ii)`. -/
abbrev ykIx (np nj ns : ℕ) : YkAct → Type
  | .press => Fin np × Fin nj
  | .server => Fin np × Fin ns

/-- The index types of the actions are finite. -/
instance ykIx.fintype (np nj ns : ℕ) (a : YkAct) : Fintype (ykIx np nj ns a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance ykIx.decEq (np nj ns : ℕ) (a : YkAct) : DecidableEq (ykIx np nj ns a) := by
  cases a <;> infer_instance

/-- The action signature of YubiKey. -/
abbrev ykActs (np nj ns : ℕ) : ActSig where
  Act := YkAct
  Ix := ykIx np nj ns

/-- Messages of YubiKey. -/
abbrev YkMsg (np nj : ℕ) (V : Type) [Fintype V] [Nonempty V] := Msg (ykNames np nj V) ℕ

variable (H : YkHs → YkMsg np nj V → YkMsg np nj V → YkMsg np nj V)

/-- The server's decryption `sdec(snd(snd(input)), k(pid))`. -/
def ykDec (pid : Fin np) : STm (ykNames np nj V) (ykFun np nj V H) (CRef (ykCells np)) :=
  .hash YkHs.dec (.snd (.snd .input)) (.name YkSym.key pid)

/-- The token's encryption `senc(⟨secret(pid), cpt(pid) + 1⟩, npr(pid, j), k(pid))`. -/
def ykEnc (pid : Fin np) (j : Fin nj) :
    STm (ykNames np nj V) (ykFun np nj V H) (CRef (ykCells np)) :=
  .hash YkHs.enc (.pair (.pair (.name YkSym.secret pid) (.fn YkFn.succ (.var ⟨YkCell.cpt, pid⟩)))
    (.name YkSym.npr (pid, j))) (.name YkSym.key pid)

/-- **YubiKey.** The press `(pid, j)` sets `cpt(pid) := cpt(pid) + 1` and outputs
`⟨nonce(pid, j), senc(⟨secret(pid), cpt(pid) + 1⟩, npr(pid, j), k(pid))⟩`; the server session
`(pid, ii)` accepts when the decryption `m` of its input does not fail, `fst(m) = secret(pid)` and
`SCpt(pid) < snd(m)`, sets `SCpt(pid) := snd(m)` and outputs `true`. -/
noncomputable def yubikey :
    SqProtoS (ykNames np nj V) (ykFun np nj V H) (ykActs np nj ns) (ykCells np) where
  init _ := .cst 0
  cond a := match a with
    | .press => fun _ => .bool true
    | .server => fun pi =>
      .ite (.eq (ykDec H pi.1) (.bool false)) (.bool false)
        (.ite (.eq (.fst (ykDec H pi.1)) (.name YkSym.secret pi.1))
          (.fn YkFn.lt (.pair (.var ⟨YkCell.scpt, pi.1⟩) (.snd (ykDec H pi.1)))) (.bool false))
  out a := match a with
    | .press => fun pj => .pair (.name YkSym.nonce pj) (ykEnc H pj.1 pj.2)
    | .server => fun _ => .bool true
  upd a := match a with
    | .press => fun pj r =>
      if r = ⟨YkCell.cpt, pj.1⟩ then some (.fn YkFn.succ (.var ⟨YkCell.cpt, pj.1⟩)) else none
    | .server => fun pi r =>
      if r = ⟨YkCell.scpt, pi.1⟩ then some (.snd (ykDec H pi.1)) else none
  dep _ _ _ _ := false

/-- The INT-CTXT spot of YubiKey: keys `k`, randomness `npr`, `enc`, `dec`, failure `false`. -/
def ykSpot : EncSpot (ykNames np nj V) (ykFun np nj V H) where
  k := YkSym.key
  r := YkSym.npr
  hkr := fun h => nomatch h
  henc := YkHs.enc
  hdec := YkHs.dec
  fail := .bool false

/-- The keys of YubiKey occur only as keys of the encryptions and decryptions, the randomness only
as the randomness of the encryptions, and the initial values read no name. -/
theorem yubikey_encPos : (yubikey (ns := ns) H).EncPos (ykSpot H) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro a i
    cases a <;> simp [yubikey, ykSpot, ykDec, STm.EncPos, STm.encSpotCheck, STm.keyIdx]
  · intro a i
    cases a <;> simp [yubikey, ykSpot, ykDec, ykEnc, STm.EncPos, STm.encSpotCheck, STm.keyIdx]
  · intro a i c t h
    cases a <;> simp only [yubikey] at h <;> split_ifs at h <;> cases h <;>
      simp [ykSpot, ykDec, STm.EncPos, STm.encSpotCheck, STm.keyIdx]

/-- **Injectivity of YubiKey.** At every executed instance, every successful decryption of the
server is at a ciphertext that an earlier encryption under the same key produced, except with the
INT-CTXT advantage of the reduction `intCtxtRed` against the scheme of `H`. -/
theorem yubikey_injective :
    SqHoldsHS (yubikey (ns := ns) H) ((yubikey H).ctxtFml (ykSpot H)) fun _ Z =>
      IntCtxt_Advantage (ykSpot H).sch ((yubikey H).intCtxtRed (ykSpot H) Z) :=
  intctxt_ruleS _ _ (yubikey_encPos H)

/-! ## No replay -/

/-- The token of a server entry. -/
def ykSrvPid {M : Type} : Entry (ykActs np nj ns) M → Option (Fin np)
  | ⟨.server, pi, _, _, _⟩ => some pi.1
  | ⟨.press, _, _, _, _⟩ => none

/-- The counter that the server session of the token `pid` reads in its input: `snd(m)` for the
decryption `m`. -/
noncomputable def ykCtr (ν : NameVal (ykNames np nj V)) (pid : Fin np) (inp : YkMsg np nj V) :
    YkMsg np nj V :=
  (H YkHs.dec inp.snd.snd (.name YkSym.key (ν YkSym.key pid))).snd

open Classical in
/-- **The no-replay formula.** An executed server session of the token `pid` accepts a counter
that no earlier executed server session of `pid` accepted. -/
noncomputable def ykNoReplayFml (ν : NameVal (ykNames np nj V))
    (pre : SqHist (ykFun np nj V H) (ykActs np nj ns))
    (x : Entry (ykActs np nj ns) (SqMsg (ykFun np nj V H))) : Bool :=
  match ykSrvPid x with
  | none => true
  | some pid => !x.exec || pre.all fun y =>
      !(decide (ykSrvPid y = some pid) && y.exec) ||
        decide (ykCtr H ν pid y.inp ≠ ykCtr H ν pid x.inp)

/-- The comparison is true exactly at a pair of counters `⟨a, b⟩` with `a < b`. -/
theorem ykLt_isTrue {N : NameSig} (m : Msg N ℕ) :
    (ykLt m).isTrue = true ↔ ∃ a b : ℕ, m = .pair (.dat a) (.dat b) ∧ a < b := by
  rcases m with _ | _ | _ | ⟨x, y⟩ | _
  · simp [ykLt, Msg.isTrue]
  · simp [ykLt, Msg.isTrue]
  · simp [ykLt, Msg.isTrue]
  · cases x <;> cases y <;> simp [ykLt, Msg.isTrue]
  · simp [ykLt, Msg.isTrue]

/-- An accepting server session reads a server counter `a` and a counter `b` with `a < b`. -/
theorem yk_condVal_server (ν : NameVal (ykNames np nj V)) (w : SqStore (ykFun np nj V H)
    (ykCells np)) (pi : Fin np × Fin ns) (inp : YkMsg np nj V)
    (h : (yubikey H).condVal ν w YkAct.server pi inp = true) :
    ∃ a b : ℕ, (yubikey (ns := ns) H).cellVal ν w ⟨YkCell.scpt, pi.1⟩ = .dat a ∧
      ykCtr H ν pi.1 inp = .dat b ∧ a < b := by
  have hc : (yubikey (ns := ns) H).cond YkAct.server pi =
      .ite (.eq (ykDec H pi.1) (.bool false)) (.bool false)
        (.ite (.eq (.fst (ykDec H pi.1)) (.name YkSym.secret pi.1))
          (.fn YkFn.lt (.pair (.var ⟨YkCell.scpt, pi.1⟩) (.snd (ykDec H pi.1)))) (.bool false)) :=
    rfl
  rw [SqProtoS.condVal, hc] at h
  simp only [STm.eval, ykDec] at h
  unfold ykCtr
  split_ifs at h
  · simp [Msg.isTrue] at h
  · rw [ykLt_isTrue] at h
    obtain ⟨a, b, hab, hlt⟩ := h
    simp only [Msg.pair.injEq] at hab
    exact ⟨a, b, hab.1, hab.2, hlt⟩
  · simp [Msg.isTrue] at h

/-- The update of `(pid', ii)` of the server at the server cell of `pid`. -/
theorem yk_updStore_server (ν : NameVal (ykNames np nj V))
    (w : SqStore (ykFun np nj V H) (ykCells np)) (pi : Fin np × Fin ns) (inp : YkMsg np nj V)
    (pid : Fin np) :
    (yubikey (ns := ns) H).updStore ν w YkAct.server pi inp ⟨YkCell.scpt, pid⟩ =
      if pid = pi.1 then some (ykCtr H ν pi.1 inp) else w ⟨YkCell.scpt, pid⟩ := by
  by_cases hp : pid = pi.1
  · subst hp
    simp [SqProtoS.updStore, yubikey, ykCtr, ykDec, STm.eval]
  · simp [SqProtoS.updStore, yubikey, hp]

/-- The update of a press at a server cell. -/
theorem yk_updStore_press (ν : NameVal (ykNames np nj V))
    (w : SqStore (ykFun np nj V H) (ykCells np)) (pj : Fin np × Fin nj) (inp : YkMsg np nj V)
    (pid : Fin np) :
    (yubikey (ns := ns) H).updStore ν w YkAct.press pj inp ⟨YkCell.scpt, pid⟩ =
      w ⟨YkCell.scpt, pid⟩ := by
  simp [SqProtoS.updStore, yubikey]

/-- The invariant of no replay at the valuation `ν`: the store is that of the history, every
entry satisfies the formula, and every accepted counter of a token is at most its server
counter. -/
def ykInv (ν : NameVal (ykNames np nj V))
    (t : SqHist (ykFun np nj V H) (ykActs np nj ns) × SqStore (ykFun np nj V H) (ykCells np)) :
    Prop :=
  t.2 = (yubikey (ns := ns) H).storeOf ν t.1 ∧
    (∀ x ∈ t.1, ykNoReplayFml H ν (histBefore t.1 x) x = true) ∧
    ∀ pid, ∃ n : ℕ, (yubikey (ns := ns) H).cellVal ν t.2 ⟨YkCell.scpt, pid⟩ = .dat n ∧
      ∀ y ∈ t.1, ykSrvPid y = some pid → y.exec = true →
        ∃ m : ℕ, ykCtr H ν pid y.inp = .dat m ∧ m ≤ n

/-- Every step keeps the invariant of no replay. -/
theorem ykInv_step (ν : NameVal (ykNames np nj V))
    (t : SqHist (ykFun np nj V H) (ykActs np nj ns) × SqStore (ykFun np nj V H) (ykCells np))
    (e : SqEv (ykFun np nj V H) (ykActs np nj ns)) (ht : ykInv H ν t) :
    ykInv H ν ((yubikey H).stepKS ν t e).1 := by
  obtain ⟨h, w⟩ := t
  obtain ⟨hw, hφ, hc⟩ := ht
  dsimp only at hw hφ hc
  subst hw
  rcases e with ⟨a, i, inp⟩
  by_cases he : (yubikey (ns := ns) H).Enabled h a i
  swap
  · have hs : ((yubikey H).stepKS ν (h, (yubikey H).storeOf ν h) ⟨a, i, inp⟩).1 =
        (h, (yubikey H).storeOf ν h) := by simp [SqProtoS.stepKS, he]
    rw [hs]
    exact ⟨rfl, hφ, hc⟩
  have hs : ((yubikey H).stepKS ν (h, (yubikey H).storeOf ν h) ⟨a, i, inp⟩).1 =
      (⟨a, i, inp, histExec h && (yubikey H).condVal ν ((yubikey H).storeOf ν h) a i inp,
        if histExec h && (yubikey H).condVal ν ((yubikey H).storeOf ν h) a i inp then
          (yubikey H).outVal ν ((yubikey H).storeOf ν h) a i inp else .empty⟩ :: h,
        if histExec h && (yubikey H).condVal ν ((yubikey H).storeOf ν h) a i inp then
          (yubikey H).updStore ν ((yubikey H).storeOf ν h) a i inp
        else (yubikey H).storeOf ν h) := by simp [SqProtoS.stepKS, he]
  rw [hs]
  generalize hb : (histExec h && (yubikey H).condVal ν ((yubikey H).storeOf ν h) a i inp) = b
  have hxh : ∀ y ∈ h, y ≠ ⟨a, i, inp, b, if b = true then
      (yubikey H).outVal ν ((yubikey H).storeOf ν h) a i inp else .empty⟩ := by
    intro y hy hyx
    exact he.1 (List.mem_map.mpr ⟨y, hy, by rw [hyx]; rfl⟩)
  refine ⟨rfl, ?_, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [histBefore_cons_self]
      cases a with
      | press => simp [ykNoReplayFml, ykSrvPid]
      | server =>
        cases b with
        | false => simp [ykNoReplayFml, ykSrvPid]
        | true =>
          simp only [Bool.and_eq_true] at hb
          obtain ⟨a', b', hca, hcb, hlt⟩ := yk_condVal_server H ν _ i inp hb.2
          obtain ⟨n, hn, hy⟩ := hc i.1
          rw [hca, Msg.dat.injEq] at hn
          subst hn
          have hx : ykSrvPid (⟨YkAct.server, i, inp, true, if true = true then
              (yubikey H).outVal ν ((yubikey H).storeOf ν h) YkAct.server i inp else .empty⟩ :
                Entry (ykActs np nj ns) (SqMsg (ykFun np nj V H))) = some i.1 := rfl
          unfold ykNoReplayFml
          rw [hx]
          simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
          intro y hy'
          by_cases hsp : ykSrvPid y = some i.1
          · by_cases hex : y.exec = true
            · obtain ⟨m, hm, hmn⟩ := hy y hy' hsp hex
              have hne : ykCtr H ν i.1 y.inp ≠ ykCtr H ν i.1 inp := by
                rw [hm, hcb]
                intro he
                injection he with he
                omega
              simp [hne]
            · simp [hex]
          · simp [hsp]
    · rw [histBefore_cons_of_ne h (hxh y hy)]
      exact hφ y hy
  · intro pid
    obtain ⟨n, hn, hy⟩ := hc pid
    cases a with
    | press =>
      refine ⟨n, ?_, fun y hy' hsp hex => ?_⟩
      · split_ifs
        · grind [SqProtoS.cellVal, yk_updStore_press]
        · exact hn
      · rcases List.mem_cons.mp hy' with rfl | hy'
        · simp [ykSrvPid] at hsp
        · exact hy y hy' hsp hex
    | server =>
      cases b with
      | false =>
        refine ⟨n, by simpa using hn, fun y hy' hsp hex => ?_⟩
        rcases List.mem_cons.mp hy' with rfl | hy'
        · simp at hex
        · exact hy y hy' hsp hex
      | true =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨a', b', hca, hcb, hlt⟩ := yk_condVal_server H ν _ i inp hb.2
        by_cases hp : pid = i.1
        · subst hp
          rw [hca, Msg.dat.injEq] at hn
          subst hn
          refine ⟨b', ?_, fun y hy' hsp hex => ?_⟩
          · grind [SqProtoS.cellVal, yk_updStore_server]
          · rcases List.mem_cons.mp hy' with rfl | hy'
            · exact ⟨b', hcb, le_rfl⟩
            · obtain ⟨m, hm, hmn⟩ := hy y hy' hsp hex
              exact ⟨m, hm, by omega⟩
        · refine ⟨n, ?_, fun y hy' hsp hex => ?_⟩
          · grind [SqProtoS.cellVal, yk_updStore_server]
          · rcases List.mem_cons.mp hy' with rfl | hy'
            · simp only [ykSrvPid, Option.some.injEq] at hsp
              exact absurd hsp.symm hp
            · exact hy y hy' hsp hex

/-- **No replay.** Two executed server sessions of the same token accept different counters,
with error `0`. -/
theorem yubikey_noreplay :
    SqHoldsHS (yubikey (ns := ns) H) (ykNoReplayFml H) fun _ _ => 0 := by
  refine SqHoldsHS.of_inv _ _ (ykInv H) (fun ν => ⟨rfl, by simp, fun pid => ⟨0, rfl, by simp⟩⟩)
    (fun ν t e ht => ykInv_step H ν t e ht) (fun ν t ht => ?_)
  simp only [locBadH, List.any_eq_false, Bool.not_eq_true']
  intro x hx
  simpa using ht.2.1 x hx

end CatCrypt.Crypto.SquirrelLogic.Examples

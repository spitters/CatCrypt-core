/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SCKASys

/-!
# The SCKA game over typed party states

The plain SCKA game `sckaKeyed C q ideal` keeps its ten cells as values of the game language.
This module restates it over typed data: the states, current epochs, recorded keys and recorded
messages of both parties, and the sets `Exposed` and `Challenged`. The ML-KEM Braid
(`mlkemBraid K E kdf`) instantiates it.

* `SckaData`, `SckaData.enc` — the typed cells and their encoding as cells of the game; the
  lemmas `enc_cSt`, …, `enc_update_cChal` read and write encoded cells, and `sckaF_vuln`, …,
  `sckaF_mAdd` evaluate the function symbols of the game on encoded values.
* `sckaTInit`, `sckaTSend`, `sckaTRecv`, `sckaTChall`, `sckaTCorr`, `sckaTBody` — the oracle
  bodies of the SCKA game (ADJKS Figure 1) on typed data, with the algorithms of `C`.
* `sckaTBody_enc` — the plain body at the encoded cells is the typed body followed by the
  encoding.
* `SckaTSt`, `sckaTKeyed`, `sckaTSys` — the typed keyed game and its system over the forwarding
  protocol; `sckaTKeyed_step` and `sckaTKeyed_accept` relate it to `sckaKeyed` through the
  encoding.
* `SCKA_Advantage_eq_sckaTSys` — the SCKA advantage of an environment is its advantage between
  the real and the ideal typed systems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Typed

variable {IK St Msg Key Co : Type}

variable (St Msg Key) in
/-- The typed cells of the SCKA game: the state, the current epoch `t_cur`, the recorded keys
`Key[P, ·]` and the recorded messages `Msg[P, ·]` of each party, and the sets `Exposed` and
`Challenged`. -/
structure SckaData where
  /-- The state of each party. -/
  st : SCKAParty → St
  /-- The current epoch of each party. -/
  tcur : SCKAParty → ℕ
  /-- The recorded keys of each party. -/
  keys : SCKAParty → List (ℕ × Key)
  /-- The recorded messages of each party. -/
  msgs : SCKAParty → List (Msg × ℕ)
  /-- The set `Exposed`. -/
  exposed : Finset ℕ
  /-- The set `Challenged`. -/
  chal : Finset ℕ

variable [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- The encoding of typed cells as cells of the SCKA game (`cSt`, `cTcur`, `cKeys`, `cMsgs`,
`cExposed`, `cChal`). -/
noncomputable def SckaData.enc (d : SckaData St Msg Key) : SckaCells C
  | 0 => ⟨SckaTy.st, d.st .A⟩
  | 1 => ⟨SckaTy.st, d.st .B⟩
  | 2 => ⟨SckaTy.nat, d.tcur .A⟩
  | 3 => ⟨SckaTy.nat, d.tcur .B⟩
  | 4 => ⟨SckaTy.keys, d.keys .A⟩
  | 5 => ⟨SckaTy.keys, d.keys .B⟩
  | 6 => ⟨SckaTy.msgs, d.msgs .A⟩
  | 7 => ⟨SckaTy.msgs, d.msgs .B⟩
  | 8 => ⟨SckaTy.eset, d.exposed⟩
  | 9 => ⟨SckaTy.eset, d.chal⟩
  | _ => (sckaSig C).dfltVal

/-- The result of a typed body: the end of the call, the typed cells after it and its
events. -/
abbrev SckaTRes := CvRet (List (Val (sckaSig C))) × SckaData St Msg Key × List Unit

/-- The abort on a failed assertion. -/
noncomputable def sckaTViol (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  PMF.pure (.abort, d, [()])

/-- The end of a call by `yield`. -/
noncomputable def sckaTYield (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  PMF.pure (.yield, d, [])

/-- Recording the key `I` at the epoch `t` by party `P`, then `rest`. -/
noncomputable def sckaTRecord (P : SCKAParty) (t : ℕ) (I : Key) (d : SckaData St Msg Key)
    (rest : SckaData St Msg Key → PMF (SckaTRes C)) : PMF (SckaTRes C) :=
  if keysRecordOk (d.keys P) (d.keys P.other) t I = true then
    rest { d with keys := Function.update d.keys P (d.keys P ++ [(t, I)]) }
  else sckaTViol C d

/-- The end of `Send-P` on the send output `so` and the coins `r`. -/
noncomputable def sckaTSendTail (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St) (r : Co)
    (leak : Bool) (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  let rest : SckaData St Msg Key → PMF (SckaTRes C) := fun d =>
    if keysPrefix (d.keys P) so.2.2.1 = true then
      PMF.pure (.ret ([⟨SckaTy.nat, so.2.2.1⟩, ⟨SckaTy.bool, so.1.isSome⟩,
          ⟨SckaTy.nat, (so.1.map Prod.fst).getD 0⟩, ⟨SckaTy.msg, so.2.1⟩] ++
          if leak then [⟨SckaTy.coins, r⟩] else []),
        { d with msgs := Function.update d.msgs P (d.msgs P ++ [(so.2.1, so.2.2.1)]) }, [])
    else sckaTViol C d
  if d.tcur P ≤ so.2.2.1 then
    let d₁ := { d with tcur := Function.update d.tcur P so.2.2.1,
                       st := Function.update d.st P so.2.2.2 }
    match so.1 with
    | some (t, I) => sckaTRecord C P t I d₁ rest
    | none => rest d₁
  else sckaTViol C d

/-- `Send-P(rleak)` on typed cells. -/
noncomputable def sckaTSend (P : SCKAParty) (leak : Bool) (d : SckaData St Msg Key) :
    PMF (SckaTRes C) :=
  C.coins.bind fun r =>
    if leak then
      let nv := C.vuln (C.send P (d.st P) r).2.2.2 \ C.vuln (d.st P)
      if nv ∩ d.chal = ∅ then
        sckaTSendTail C P (C.send P (d.st P) r) r true { d with exposed := d.exposed ∪ nv }
      else sckaTYield C d
    else sckaTSendTail C P (C.send P (d.st P) r) r false d

/-- `Receive-P(n)` on typed cells. -/
noncomputable def sckaTRecv (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    PMF (SckaTRes C) :=
  match msgAt (d.msgs P.other) n with
  | none => sckaTYield C d
  | some (ρ, ts) =>
    let ro := C.recv P (d.st P) ρ
    let d₁ := { d with st := Function.update d.st P ro.2.2 }
    if ro.2.1 = ts then
      let d₂ := { d₁ with tcur := Function.update d₁.tcur P (max (d₁.tcur P) ro.2.1) }
      let rest : SckaData St Msg Key → PMF (SckaTRes C) := fun d =>
        if keysPrefix (d.keys P) (d.tcur P) = true then
          PMF.pure (.ret [⟨SckaTy.nat, ro.2.1⟩, ⟨SckaTy.bool, ro.1.isSome⟩,
            ⟨SckaTy.nat, (ro.1.map Prod.fst).getD 0⟩], d, [])
        else sckaTViol C d
      match ro.1 with
      | some (t, I) => sckaTRecord C P t I d₂ rest
      | none => rest d₂
    else sckaTViol C d₁

/-- The answer of a challenge at the epoch `t` with the recorded key `I`. -/
noncomputable def sckaTChallOut (ideal : Bool) (t : ℕ) (I : Key)
    (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  if ideal then
    (PMF.uniformFintype Key).bind fun u =>
      PMF.pure (.ret [⟨SckaTy.key, u⟩], { d with chal := insert t d.chal }, [])
  else PMF.pure (.ret [⟨SckaTy.key, I⟩], { d with chal := insert t d.chal }, [])

/-- `Chall(t)` on typed cells: the recorded key of `A` first, then that of `B`. -/
noncomputable def sckaTChall (ideal : Bool) (t : ℕ) (d : SckaData St Msg Key) :
    PMF (SckaTRes C) :=
  if t ∈ d.exposed ∨ t ∈ d.chal then sckaTYield C d
  else match (d.keys .A).lookup t, (d.keys .B).lookup t with
    | some I, _ => sckaTChallOut C ideal t I d
    | none, some I => sckaTChallOut C ideal t I d
    | none, none => sckaTYield C d

/-- `Corr-P()` on typed cells. -/
noncomputable def sckaTCorr (P : SCKAParty) (d : SckaData St Msg Key) :
    PMF (SckaTRes C) :=
  if C.vuln (d.st P) ∩ d.chal = ∅ then
    PMF.pure (.ret [⟨SckaTy.st, d.st P⟩], { d with exposed := d.exposed ∪ C.vuln (d.st P) }, [])
  else sckaTYield C d

/-- The initialisation on typed cells. -/
noncomputable def sckaTInit (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  C.keyGen.bind fun k =>
    PMF.pure (.ret [], { d with st := fun P => C.init P k }, [])

/-- The typed body of an oracle. -/
noncomputable def sckaTBody (ideal : Bool) : (o : SckaOrc) → sckaArg o →
    SckaData St Msg Key → PMF (SckaTRes C)
  | .init, _ => sckaTInit C
  | .send P, b => sckaTSend C P b
  | .recv P, n => sckaTRecv C P n
  | .chall, t => sckaTChall C ideal t
  | .corr P, _ => sckaTCorr C P

/-- The encoding of a typed result. -/
noncomputable def sckaTResEnc (x : SckaTRes C) : SckaRes C := (x.1, x.2.1.enc C, x.2.2)

/-! ### Function symbols on encoded values

Unfolding lemmas of `sckaInterp`: each function symbol applied to values of its argument
types. -/

section Eval

variable (P : SCKAParty)

@[simp] theorem sckaF_vuln (s : St) :
    sckaF C .vuln [⟨SckaTy.st, s⟩] = ⟨SckaTy.eset, C.vuln s⟩ := rfl
@[simp] theorem sckaF_union (a b : Finset ℕ) :
    sckaF C .union [⟨SckaTy.eset, a⟩, ⟨SckaTy.eset, b⟩] = ⟨SckaTy.eset, (a ∪ b : Finset ℕ)⟩ := rfl
@[simp] theorem sckaF_diff (a b : Finset ℕ) :
    sckaF C .diff [⟨SckaTy.eset, a⟩, ⟨SckaTy.eset, b⟩] = ⟨SckaTy.eset, (a \ b : Finset ℕ)⟩ := rfl
@[simp] theorem sckaF_disj (a b : Finset ℕ) :
    sckaF C .disj [⟨SckaTy.eset, a⟩, ⟨SckaTy.eset, b⟩] =
      ⟨SckaTy.bool, decide (a ∩ b = ∅)⟩ := rfl
@[simp] theorem sckaF_mem (t : ℕ) (a : Finset ℕ) :
    sckaF C .mem [⟨SckaTy.nat, t⟩, ⟨SckaTy.eset, a⟩] = ⟨SckaTy.bool, decide (t ∈ a)⟩ := rfl
@[simp] theorem sckaF_ins (t : ℕ) (a : Finset ℕ) :
    sckaF C .ins [⟨SckaTy.nat, t⟩, ⟨SckaTy.eset, a⟩] = ⟨SckaTy.eset, (insert t a : Finset ℕ)⟩ := rfl
@[simp] theorem sckaF_or (a b : Bool) :
    sckaF C .or [⟨SckaTy.bool, a⟩, ⟨SckaTy.bool, b⟩] = ⟨SckaTy.bool, a || b⟩ := rfl
@[simp] theorem sckaF_le (a b : ℕ) :
    sckaF C .le [⟨SckaTy.nat, a⟩, ⟨SckaTy.nat, b⟩] = ⟨SckaTy.bool, decide (a ≤ b)⟩ := rfl
@[simp] theorem sckaF_eqNat (a b : ℕ) :
    sckaF C .eqNat [⟨SckaTy.nat, a⟩, ⟨SckaTy.nat, b⟩] = ⟨SckaTy.bool, decide (a = b)⟩ := rfl
@[simp] theorem sckaF_max (a b : ℕ) :
    sckaF C .max [⟨SckaTy.nat, a⟩, ⟨SckaTy.nat, b⟩] = ⟨SckaTy.nat, (max a b : ℕ)⟩ := rfl
@[simp] theorem sckaF_init (k : (sckaSig C).Car SckaTy.ikey) :
    sckaF C (.init P) [⟨SckaTy.ikey, k⟩] = ⟨SckaTy.st, C.init P k⟩ := rfl
@[simp] theorem sckaF_send (s : St) (r : (sckaSig C).Car SckaTy.coins) :
    sckaF C (.send P) [⟨SckaTy.st, s⟩, ⟨SckaTy.coins, r⟩] = ⟨SckaTy.sout, C.send P s r⟩ := rfl
@[simp] theorem sckaF_recv (s : St) (m : Msg) :
    sckaF C (.recv P) [⟨SckaTy.st, s⟩, ⟨SckaTy.msg, m⟩] = ⟨SckaTy.rout, C.recv P s m⟩ := rfl
@[simp] theorem sckaF_soSt (o : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaF C .soSt [⟨SckaTy.sout, o⟩] = ⟨SckaTy.st, o.2.2.2⟩ := rfl
@[simp] theorem sckaF_soMsg (o : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaF C .soMsg [⟨SckaTy.sout, o⟩] = ⟨SckaTy.msg, o.2.1⟩ := rfl
@[simp] theorem sckaF_soTsnd (o : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaF C .soTsnd [⟨SckaTy.sout, o⟩] = ⟨SckaTy.nat, o.2.2.1⟩ := rfl
@[simp] theorem sckaF_soHas (o : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaF C .soHas [⟨SckaTy.sout, o⟩] = ⟨SckaTy.bool, o.1.isSome⟩ := rfl
@[simp] theorem sckaF_soEp (o : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaF C .soEp [⟨SckaTy.sout, o⟩] = ⟨SckaTy.nat, (o.1.map Prod.fst).getD 0⟩ := rfl
@[simp] theorem sckaF_soKey (o : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaF C .soKey [⟨SckaTy.sout, o⟩] = ⟨SckaTy.key, (o.1.map Prod.snd).getD default⟩ := rfl
@[simp] theorem sckaF_roSt (o : Option (ℕ × Key) × ℕ × St) :
    sckaF C .roSt [⟨SckaTy.rout, o⟩] = ⟨SckaTy.st, o.2.2⟩ := rfl
@[simp] theorem sckaF_roTrcv (o : Option (ℕ × Key) × ℕ × St) :
    sckaF C .roTrcv [⟨SckaTy.rout, o⟩] = ⟨SckaTy.nat, o.2.1⟩ := rfl
@[simp] theorem sckaF_roHas (o : Option (ℕ × Key) × ℕ × St) :
    sckaF C .roHas [⟨SckaTy.rout, o⟩] = ⟨SckaTy.bool, o.1.isSome⟩ := rfl
@[simp] theorem sckaF_roEp (o : Option (ℕ × Key) × ℕ × St) :
    sckaF C .roEp [⟨SckaTy.rout, o⟩] = ⟨SckaTy.nat, (o.1.map Prod.fst).getD 0⟩ := rfl
@[simp] theorem sckaF_roKey (o : Option (ℕ × Key) × ℕ × St) :
    sckaF C .roKey [⟨SckaTy.rout, o⟩] = ⟨SckaTy.key, (o.1.map Prod.snd).getD default⟩ := rfl
@[simp] theorem sckaF_kRecOk (t : ℕ) (I : Key) (a b : List (ℕ × Key)) :
    sckaF C .kRecOk [⟨SckaTy.nat, t⟩, ⟨SckaTy.key, I⟩, ⟨SckaTy.keys, a⟩, ⟨SckaTy.keys, b⟩] =
      ⟨SckaTy.bool, keysRecordOk a b t I⟩ := rfl
@[simp] theorem sckaF_kAdd (t : ℕ) (I : Key) (a : List (ℕ × Key)) :
    sckaF C .kAdd [⟨SckaTy.nat, t⟩, ⟨SckaTy.key, I⟩, ⟨SckaTy.keys, a⟩] =
      ⟨SckaTy.keys, a ++ [(t, I)]⟩ := rfl
@[simp] theorem sckaF_kPfx (t : ℕ) (a : List (ℕ × Key)) :
    sckaF C .kPfx [⟨SckaTy.nat, t⟩, ⟨SckaTy.keys, a⟩] = ⟨SckaTy.bool, keysPrefix a t⟩ := rfl
@[simp] theorem sckaF_kHas (t : ℕ) (a : List (ℕ × Key)) :
    sckaF C .kHas [⟨SckaTy.nat, t⟩, ⟨SckaTy.keys, a⟩] =
      ⟨SckaTy.bool, (a.lookup t).isSome⟩ := rfl
@[simp] theorem sckaF_kGet (t : ℕ) (a : List (ℕ × Key)) :
    sckaF C .kGet [⟨SckaTy.nat, t⟩, ⟨SckaTy.keys, a⟩] =
      ⟨SckaTy.key, (a.lookup t).getD default⟩ := rfl
@[simp] theorem sckaF_mHas (n : ℕ) (a : List (Msg × ℕ)) :
    sckaF C .mHas [⟨SckaTy.nat, n⟩, ⟨SckaTy.msgs, a⟩] =
      ⟨SckaTy.bool, (msgAt a n).isSome⟩ := rfl
@[simp] theorem sckaF_mMsg (n : ℕ) (a : List (Msg × ℕ)) :
    sckaF C .mMsg [⟨SckaTy.nat, n⟩, ⟨SckaTy.msgs, a⟩] =
      ⟨SckaTy.msg, ((msgAt a n).map Prod.fst).getD default⟩ := rfl
@[simp] theorem sckaF_mTs (n : ℕ) (a : List (Msg × ℕ)) :
    sckaF C .mTs [⟨SckaTy.nat, n⟩, ⟨SckaTy.msgs, a⟩] =
      ⟨SckaTy.nat, ((msgAt a n).map Prod.snd).getD 0⟩ := rfl
@[simp] theorem sckaF_mAdd (m : Msg) (t : ℕ) (a : List (Msg × ℕ)) :
    sckaF C .mAdd [⟨SckaTy.msg, m⟩, ⟨SckaTy.nat, t⟩, ⟨SckaTy.msgs, a⟩] =
      ⟨SckaTy.msgs, a ++ [(m, t)]⟩ := rfl

/-- A Boolean value is true exactly when its Boolean is. -/
@[simp] theorem sckaTrue_iff (b : Bool) : sckaTrue C ⟨SckaTy.bool, b⟩ ↔ b = true :=
  sckaBool_eq_true C b

end Eval

/-! ### Reads and writes of encoded cells -/

section Enc

variable (d : SckaData St Msg Key) (P : SCKAParty)

@[simp] theorem enc_cSt : d.enc C (cSt P) = ⟨SckaTy.st, d.st P⟩ := by cases P <;> rfl
@[simp] theorem enc_cTcur : d.enc C (cTcur P) = ⟨SckaTy.nat, d.tcur P⟩ := by cases P <;> rfl
@[simp] theorem enc_cKeys : d.enc C (cKeys P) = ⟨SckaTy.keys, d.keys P⟩ := by cases P <;> rfl
@[simp] theorem enc_cMsgs : d.enc C (cMsgs P) = ⟨SckaTy.msgs, d.msgs P⟩ := by cases P <;> rfl
@[simp] theorem enc_cExposed : d.enc C cExposed = ⟨SckaTy.eset, d.exposed⟩ := rfl
@[simp] theorem enc_cChal : d.enc C cChal = ⟨SckaTy.eset, d.chal⟩ := rfl

/-- Writing the state cell of `P`. -/
@[simp] theorem enc_update_cSt (v : St) :
    Function.update (d.enc C) (cSt P) ⟨SckaTy.st, v⟩ =
      SckaData.enc C { d with st := Function.update d.st P v } := by
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> cases P <;> rfl

/-- Writing the epoch cell of `P`. -/
@[simp] theorem enc_update_cTcur (v : ℕ) :
    Function.update (d.enc C) (cTcur P) ⟨SckaTy.nat, v⟩ =
      SckaData.enc C { d with tcur := Function.update d.tcur P v } := by
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> cases P <;> rfl

/-- Writing the key cell of `P`. -/
@[simp] theorem enc_update_cKeys (v : List (ℕ × Key)) :
    Function.update (d.enc C) (cKeys P) ⟨SckaTy.keys, v⟩ =
      SckaData.enc C { d with keys := Function.update d.keys P v } := by
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> cases P <;> rfl

/-- Writing the message cell of `P`. -/
@[simp] theorem enc_update_cMsgs (v : List (Msg × ℕ)) :
    Function.update (d.enc C) (cMsgs P) ⟨SckaTy.msgs, v⟩ =
      SckaData.enc C { d with msgs := Function.update d.msgs P v } := by
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> cases P <;> rfl

/-- Writing the cell `Exposed`. -/
@[simp] theorem enc_update_cExposed (v : Finset ℕ) :
    Function.update (d.enc C) cExposed ⟨SckaTy.eset, v⟩ =
      SckaData.enc C { d with exposed := v } := by
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> rfl

/-- Writing the cell `Challenged`. -/
@[simp] theorem enc_update_cChal (v : Finset ℕ) :
    Function.update (d.enc C) cChal ⟨SckaTy.eset, v⟩ =
      SckaData.enc C { d with chal := v } := by
  funext c
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> rfl

end Enc

/-- The plain corruption at encoded cells is the typed corruption followed by the encoding. -/
theorem sckaTCorr_enc (P : SCKAParty) (d : SckaData St Msg Key) :
    sckaPCorr C P (d.enc C) = (sckaTCorr C P d).map (sckaTResEnc C) := by
  simp only [sckaPCorr, sckaTCorr, sckaPYield, sckaTYield, enc_cSt, enc_cChal, enc_cExposed,
    sckaF_vuln, sckaF_disj, sckaF_union, sckaTrue_iff, decide_eq_true_eq, enc_update_cExposed]
  split_ifs <;> rw [PMF.pure_map] <;> rfl

/-- The plain initialisation at encoded cells is the typed one followed by the encoding. -/
theorem sckaTInit_enc (d : SckaData St Msg Key) :
    sckaPInit C (d.enc C) = (sckaTInit C d).map (sckaTResEnc C) := by
  simp only [sckaPInit, sckaTInit, sckaF_init, enc_update_cSt, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun k => ?_)
  have h : Function.update (Function.update d.st .A (C.init .A k)) .B (C.init .B k) =
      fun P => C.init P k := by
    funext P
    cases P <;> rfl
  simp only [sckaTResEnc, h]

/-- The plain answer of a challenge at encoded cells is the typed one followed by the
encoding. -/
theorem sckaTChallOut_enc (ideal : Bool) (t : ℕ) (I : Key) (d : SckaData St Msg Key) :
    sckaPChallOut C ideal ⟨SckaTy.nat, t⟩ ⟨SckaTy.key, I⟩ (d.enc C) =
      (sckaTChallOut C ideal t I d).map (sckaTResEnc C) := by
  cases ideal
  · simp only [sckaPChallOut, sckaTChallOut, enc_cChal, sckaF_ins, enc_update_cChal,
      Bool.false_eq_true, ite_false, PMF.pure_map]
    rfl
  · simp only [sckaPChallOut, sckaTChallOut, enc_cChal, sckaF_ins, enc_update_cChal,
      ite_true, PMF.map_bind, PMF.pure_map]
    rfl

/-- The plain challenge at encoded cells is the typed one followed by the encoding. -/
theorem sckaTChall_enc (ideal : Bool) (t : ℕ) (d : SckaData St Msg Key) :
    sckaPChall C ideal t (d.enc C) = (sckaTChall C ideal t d).map (sckaTResEnc C) := by
  simp only [sckaPChall, sckaTChall, enc_cExposed, enc_cChal, enc_cKeys, sckaF_mem, sckaF_or,
    sckaF_kHas, sckaF_kGet, sckaTrue_iff, Bool.or_eq_true, decide_eq_true_eq]
  by_cases h : t ∈ d.exposed ∨ t ∈ d.chal
  · simp only [h, ite_true, sckaPYield, sckaTYield, PMF.pure_map]
    rfl
  · simp only [h, ite_false]
    cases hA : (d.keys .A).lookup t <;> cases hB : (d.keys .B).lookup t <;>
      simp only [Option.isSome_some, Option.isSome_none, Option.getD_some, ite_true, ite_false,
        Bool.false_eq_true, sckaTChallOut_enc, sckaPYield, sckaTYield, PMF.pure_map,
        sckaTResEnc]

/-- The plain receive at encoded cells is the typed one followed by the encoding. -/
theorem sckaTRecv_enc (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    sckaPRecv C P n (d.enc C) = (sckaTRecv C P n d).map (sckaTResEnc C) := by
  simp only [sckaPRecv, sckaTRecv]
  cases hm : msgAt (d.msgs P.other) n with
  | none =>
    simp only [enc_cMsgs, sckaF_mHas, hm, Option.isSome_none, sckaTrue_iff, Bool.false_eq_true,
      ite_false, sckaPYield, sckaTYield, PMF.pure_map, sckaTResEnc]
  | some p =>
    obtain ⟨ρ, ts⟩ := p
    rcases hro : C.recv P (d.st P) ρ with ⟨o, tr, s'⟩
    rcases o with _ | ⟨t, I⟩ <;>
    simp only [enc_cMsgs, enc_cSt, enc_cTcur, enc_cKeys, sckaF_mHas, sckaF_mMsg, sckaF_mTs,
      sckaF_recv, sckaF_roSt, sckaF_roTrcv, sckaF_roHas, sckaF_roEp, sckaF_roKey, sckaF_eqNat,
      sckaF_max, sckaF_kPfx, sckaF_kRecOk, sckaF_kAdd, hm, hro, Option.isSome_some,
      Option.isSome_none, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
      sckaTrue_iff, decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false,
      enc_update_cSt, enc_update_cTcur, enc_update_cKeys, sckaPRecord, sckaTRecord,
      sckaPViol, sckaTViol] <;>
    split_ifs <;> simp only [PMF.pure_map, sckaTResEnc]

/-- The plain end of a send at encoded cells is the typed one followed by the encoding. -/
theorem sckaTSendTail_enc (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : (sckaSig C).Car SckaTy.coins) (leak : Bool) (d : SckaData St Msg Key) :
    sckaPSendTail C P ⟨SckaTy.sout, so⟩ ⟨SckaTy.coins, r⟩ leak (d.enc C) =
      (sckaTSendTail C P so r leak d).map (sckaTResEnc C) := by
  rcases so with ⟨o, msg, ts, s'⟩
  rcases o with _ | ⟨t, I⟩ <;> cases leak <;>
  simp only [sckaPSendTail, sckaTSendTail, enc_cMsgs, enc_cTcur, enc_cKeys,
    sckaF_soSt, sckaF_soMsg, sckaF_soTsnd, sckaF_soHas, sckaF_soEp, sckaF_soKey, sckaF_le,
    sckaF_kPfx, sckaF_kRecOk, sckaF_kAdd, sckaF_mAdd, Option.isSome_some, Option.isSome_none,
    Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, sckaTrue_iff,
    decide_eq_true_eq, Bool.false_eq_true, ite_true, ite_false, enc_update_cSt,
    enc_update_cTcur, enc_update_cKeys, enc_update_cMsgs, sckaPRecord, sckaTRecord, sckaPViol,
    sckaTViol] <;>
  split_ifs <;> simp only [PMF.pure_map, sckaTResEnc]

/-- Unfolding of the distribution of coins of the SCKA game. -/
theorem sckaSig_dist_coins : (sckaSig C).dist SckaTy.coins = C.coins := rfl

/-- The plain send at encoded cells is the typed one followed by the encoding. -/
theorem sckaTSend_enc (P : SCKAParty) (leak : Bool) (d : SckaData St Msg Key) :
    sckaPSend C P leak (d.enc C) = (sckaTSend C P leak d).map (sckaTResEnc C) := by
  cases leak <;>
  simp only [sckaPSend, sckaTSend, sckaTrue_iff, Bool.false_eq_true, ite_true, ite_false,
    sckaSig_dist_coins, PMF.map_bind] <;>
  refine congrArg _ (funext fun r => ?_)
  · simp only [enc_cSt, sckaF_send, sckaTSendTail_enc]
  · simp only [enc_cSt, enc_cChal, enc_cExposed, sckaF_send, sckaF_soSt, sckaF_vuln,
      sckaF_diff, sckaF_disj, sckaF_union, sckaTrue_iff, decide_eq_true_eq,
      enc_update_cExposed]
    split_ifs
    · exact sckaTSendTail_enc C P _ r true _
    · simp only [sckaPYield, sckaTYield, PMF.pure_map, sckaTResEnc]

/-- **The typed bodies.** The plain body of an oracle at the encoded cells is the typed body
followed by the encoding. -/
theorem sckaTBody_enc (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData St Msg Key) :
    sckaPBody C ideal o x (d.enc C) = (sckaTBody C ideal o x d).map (sckaTResEnc C) := by
  rcases o with _ | P | P | _ | P
  · exact sckaTInit_enc C d
  · exact sckaTSend_enc C P x d
  · exact sckaTRecv_enc C P x d
  · exact sckaTChall_enc C ideal x d
  · exact sckaTCorr_enc C P d

/-! ### The typed keyed game -/

variable (q : ℕ)

variable (IK St Msg Key Co) in
/-- The state of the typed SCKA game: the used instances, whether the game has aborted, and the
typed cells. -/
structure SckaTSt where
  /-- The instances already called. -/
  used : (o : (sckaIface IK St Msg Key Co q).Orc) → (sckaIface IK St Msg Key Co q).Idx o → Bool
  /-- Whether an assertion has failed. -/
  stopped : Bool
  /-- The typed cells. -/
  data : SckaData St Msg Key

/-- The initial typed cells: default states, epochs `0`, no keys, messages or exposed and
challenged epochs. -/
def sckaData0 : SckaData St Msg Key :=
  ⟨fun _ => default, fun _ => 0, fun _ => [], fun _ => [], ∅, ∅⟩

/-- The encoding of a typed state as a state of the plain game. -/
noncomputable def SckaTSt.enc (s : SckaTSt IK St Msg Key Co q) : SckaSysSt C q :=
  ⟨s.used, s.stopped, s.data.enc C⟩

/-- Whether the oracle `o` is available in the typed game. -/
def SckaTSt.avail (s : SckaTSt IK St Msg Key Co q) : SckaOrc → Bool
  | .init => true
  | _ => s.used .init ()

/-- **The typed SCKA game** of the scheme `C` with `q` instances of each oracle, real
(`ideal = false`) or ideal (`ideal = true`). -/
noncomputable def sckaTKeyed (ideal : Bool) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) where
  Key := Unit
  State := SckaTSt IK St Msg Key Co q
  keyDist := PMF.pure ()
  oracle _ s a :=
    if s.stopped || s.used a.1 a.2.1 || !s.avail q a.1 then PMF.pure ((none, []), s)
    else (sckaTBody C ideal a.1 a.2.2 s.data).map fun x =>
      ((some ⟨a.1, x.1⟩, x.2.2),
        { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
          stopped := s.stopped || x.1.isAbort
          data := x.2.1 })
  init := ⟨fun _ _ => false, false, sckaData0⟩

/-- The system of the typed SCKA game over the forwarding protocol. -/
noncomputable def sckaTSys (ideal : Bool) :=
  OProt.oracle.sys (sckaTKeyed C q ideal)

/-- The encoding keeps the availability of the oracles. -/
theorem SckaTSt.enc_avail (s : SckaTSt IK St Msg Key Co q) (o : SckaOrc) :
    (s.enc C q).avail C q o = s.avail q o := by
  cases o <;> rfl

/-- **One call of the typed game.** A call of the typed game, read through the encoding, is a
call of the plain game at the encoded state. -/
theorem sckaTKeyed_step (ideal : Bool) (s : SckaTSt IK St Msg Key Co q)
    (a : CvCall (sckaIface IK St Msg Key Co q)) :
    ((sckaTKeyed C q ideal).oracle () s a).map (Prod.map id (SckaTSt.enc C q)) =
      (sckaKeyed C q ideal).oracle () (s.enc C q) a := by
  obtain ⟨o, i, x⟩ := a
  have hav := SckaTSt.enc_avail C q s o
  by_cases h : (s.stopped || s.used o i || !s.avail q o) = true
  · have h' : ((s.enc C q).stopped || (s.enc C q).used o i || !(s.enc C q).avail C q o) =
        true := by
      rw [hav]
      exact h
    simp only [sckaTKeyed, sckaKeyed]
    rw [ite_eq_left h, ite_eq_left h', PMF.pure_map]
    rfl
  · have h' : ¬((s.enc C q).stopped || (s.enc C q).used o i ||
        !(s.enc C q).avail C q o) = true := by
      rw [hav]
      exact h
    simp only [sckaTKeyed, sckaKeyed]
    rw [ite_eq_right h, ite_eq_right h', PMF.map_comp]
    erw [sckaTBody_enc C ideal o x s.data, PMF.map_comp]
    rfl

/-- The typed and the plain SCKA games accept every adversary with the same probability. -/
theorem sckaTKeyed_accept (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q))
      (CvOut (sckaIface IK St Msg Key Co q)) Bool) :
    (sckaTKeyed C q ideal).accept B = (sckaKeyed C q ideal).accept B := by
  have hinit : (sckaTKeyed C q ideal).init.enc C q = (sckaKeyed C q ideal).init := by
    simp only [sckaTKeyed, sckaKeyed, SckaTSt.enc, SckaSysSt.mk.injEq, true_and]
    funext c
    rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> rfl
  have hrun := OracleAdv.run_map_state ((sckaTKeyed C q ideal).oracle ())
    ((sckaKeyed C q ideal).oracle ()) (SckaTSt.enc C q)
    (fun s a => sckaTKeyed_step C q ideal s a) B (sckaTKeyed C q ideal).init
  unfold KeyedGame.accept
  change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyed C q ideal).oracle k) B (sckaTKeyed C q ideal).init).map
        Prod.fst) true =
    ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaKeyed C q ideal).oracle k) B (sckaKeyed C q ideal).init).map
        Prod.fst) true
  rw [PMF.pure_bind, PMF.pure_bind, ← hinit, ← hrun, PMF.map_comp]
  rfl

/-- **The SCKA advantage over typed states.** The SCKA advantage of an environment is its
advantage between the real and the ideal typed SCKA systems. -/
theorem SCKA_Advantage_eq_sckaTSys {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface IK St Msg Key Co q))
      (CvOut (sckaIface IK St Msg Key Co q))) ζ) :
    SCKA_Advantage C q Z = adv (sckaTSys C q false) (sckaTSys C q true) Z := by
  rw [SCKA_Advantage_eq_sckaSys, sckaSys, sckaSys, sckaTSys, sckaTSys, OProt.adv_sys,
    OProt.adv_sys, KeyedGame.advantage, KeyedGame.advantage, sckaTKeyed_accept,
    sckaTKeyed_accept]

end Typed

end CatCrypt.Crypto.Messaging

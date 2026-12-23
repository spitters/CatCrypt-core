/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidHopSimRest
public import CatCryptCore.Crypto.HybridArgumentKeyed
public import CatCryptCore.Crypto.KDFLazyEager
public import CatCryptCore.Crypto.OracleCollision

/-!
# The ML-KEM Braid hybrid at the epoch bound

The real and the ideal relabelled hybrids at the epoch bound accept every adversary with the
same probability (`sckaTKeyedHybR_bound_accept`).

At the epoch bound the real and the ideal hybrids are both compared with the hybrid whose
challenge answers a fresh uniform key and records it at the challenged epoch
(`sckaTKeyedW`): the states of the hybrid at the epoch bound are those of `sckaTKeyedW` with the
recorded keys of the epochs below the bound read through uniform keys (`sckaTFillDist`), off the
challenged epochs in the real hybrid, and one call of either game commutes with this draw
(`sckaTBodyHybR_fill`, `KeyedGame.accept_eq_of_kernel`). The draw needs the recorded epochs
below the bound and a receive that never records an epoch first, which the Braid keeps
(`BraidBoundInv`).

## Main results

* `braidEpochBound` — the epoch bound of the game with `q` instances of each oracle.
* `keyFill`, `fillKeys`, `SckaData.fill`, `sckaTFillDist` — recorded keys read through uniform
  keys.
* `sckaTChallW`, `sckaTKeyedW` — the hybrid whose challenge writes a fresh key.
* `sckaTSendHybR_fill`, `sckaTChall_fill`, `sckaTBodyHybR_fill`, `sckaTKeyedW_accept` — the
  calls and the runs commute with drawing the uniform keys.
* `BraidBoundInv`, `braidBoundInv_good`, `braidBoundInv_pres` — the invariant of the Braid.
* `sckaTKeyedHybR_bound_accept` — the real and the ideal hybrids at the epoch bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

/-- The epoch bound of the SCKA game with `q` instances of each oracle: every epoch of a key
output in the game is below it. -/
def braidEpochBound (q : ℕ) : ℕ := 2 * q + 2

section Fill

variable {Key : Type}

/-- The key of epoch `t` read through the uniform keys `κ` of the epochs below `N`: `κ t` at an
epoch below `N` off the set `c`, and the recorded key `v` elsewhere. -/
def keyFill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (t : ℕ) (v : Key) : Key :=
  if h : t < N ∧ t ∉ c then κ ⟨t, h.1⟩ else v

/-- Recorded keys read through the uniform keys `κ` (`keyFill`). -/
def fillKeys (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (l : List (ℕ × Key)) : List (ℕ × Key) :=
  l.map fun x => (x.1, keyFill N c κ x.1 x.2)

/-- Recorded keys with the key of epoch `t` overwritten by `u`. -/
def writeKeys (t : ℕ) (u : Key) (l : List (ℕ × Key)) : List (ℕ × Key) :=
  l.map fun x => (x.1, if x.1 = t then u else x.2)

/-- The lookup in filled keys. -/
theorem lookup_fillKeys (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (t : ℕ) (l : List (ℕ × Key)) :
    (fillKeys N c κ l).lookup t = (l.lookup t).map (keyFill N c κ t) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨u, I⟩ := x
    simp only [fillKeys, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases h : t = u
    · subst h
      simp
    · grind

/-- An epoch is recorded in filled keys exactly when it is recorded in the keys. -/
@[simp] theorem lookup_fillKeys_beq_none [DecidableEq Key] (N : ℕ) (c : Finset ℕ)
    (κ : Fin N → Key) (t : ℕ) (l : List (ℕ × Key)) :
    ((fillKeys N c κ l).lookup t == none) = (l.lookup t == none) := by
  rw [lookup_fillKeys]
  cases l.lookup t <;> rfl

/-- Filling keeps the recorded epochs. -/
@[simp] theorem fillKeys_map_fst (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (l : List (ℕ × Key)) :
    (fillKeys N c κ l).map Prod.fst = l.map Prod.fst := by
  simp [fillKeys, Function.comp_def]

/-- Overwriting keeps the recorded epochs. -/
@[simp] theorem writeKeys_map_fst (t : ℕ) (u : Key) (l : List (ℕ × Key)) :
    (writeKeys t u l).map Prod.fst = l.map Prod.fst := by
  simp [writeKeys, Function.comp_def]

/-- Filling commutes with appending. -/
theorem fillKeys_append (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (l l' : List (ℕ × Key)) :
    fillKeys N c κ (l ++ l') = fillKeys N c κ l ++ fillKeys N c κ l' := List.map_append

/-- **Filling commutes with an update** of the recorded keys of a party. -/
theorem fillKeys_update {P : Type} [DecidableEq P] (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key)
    (ks : P → List (ℕ × Key)) (p : P) (l : List (ℕ × Key)) :
    (fun q => fillKeys N c κ (Function.update ks p l q)) =
      Function.update (fun q => fillKeys N c κ (ks q)) p (fillKeys N c κ l) := by
  funext q
  by_cases h : q = p
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The overwritten key of a filled epoch is forgotten by the fill. -/
theorem fillKeys_writeKeys (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (t : ℕ) (u : Key)
    (ht : t < N) (hc : t ∉ c) (l : List (ℕ × Key)) :
    fillKeys N c κ (writeKeys t u l) = fillKeys N c κ l := by
  simp only [fillKeys, writeKeys, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  by_cases h : x.1 = t
  · simp [keyFill, h, ht, hc]
  · simp [h]

/-- **An overwritten epoch, once excluded, holds the overwriting key**: filling off `insert t c`
after overwriting epoch `t` by `u` is filling off `c` with the key of `t` updated to `u`. -/
theorem fillKeys_writeKeys_insert (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (t : ℕ) (u : Key)
    (ht : t < N) (hc : t ∉ c) (l : List (ℕ × Key)) :
    fillKeys N (insert t c) κ (writeKeys t u l) =
      fillKeys N c (Function.update κ ⟨t, ht⟩ u) l := by
  simp only [fillKeys, writeKeys, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  by_cases h : x.1 = t
  · simp [keyFill, h, ht, hc]
  · simp [keyFill, h, Finset.mem_insert]

/-- Filling does not read the key of an epoch that is not recorded. -/
theorem fillKeys_update_of_not_mem (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (i : Fin N)
    (u : Key) (l : List (ℕ × Key)) (h : i.1 ∉ l.map Prod.fst) :
    fillKeys N c (Function.update κ i u) l = fillKeys N c κ l := by
  simp only [fillKeys]
  refine List.map_congr_left fun x hx => ?_
  have hne : x.1 ≠ i.1 := fun he => h (he ▸ List.mem_map_of_mem hx)
  simp only [keyFill]
  split_ifs with hk
  · rw [Function.update_of_ne]
    exact fun he => hne (congrArg Fin.val he)
  · rfl

end Fill

section Lazy

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- Typed cells with the recorded keys read through the uniform keys `κ` (`keyFill`). -/
def SckaData.fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (d : SckaData St Msg Key) :
    SckaData St Msg Key :=
  { d with keys := fun P => fillKeys N c κ (d.keys P) }

/-- A typed result with the recorded keys read through the uniform keys `κ`. -/
def sckaTResFill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (y : SckaTRes C) : SckaTRes C :=
  (y.1, y.2.1.fill N c κ, y.2.2)

/-- **The challenge that writes its key**: a challenge of a recorded epoch `t` answers a fresh
uniform key `u` and records `u` as the key of epoch `t` of both parties. -/
noncomputable def sckaTChallW (t : ℕ) (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  if t ∈ d.exposed ∨ t ∈ d.chal then sckaTYield C d
  else if ((d.keys .A).lookup t).isSome || ((d.keys .B).lookup t).isSome then
    (PMF.uniformFintype Key).bind fun u =>
      PMF.pure (.ret [⟨SckaTy.key, u⟩],
        { d with keys := (fun P => writeKeys t u (d.keys P)), chal := insert t d.chal }, [])
  else sckaTYield C d

/-- The bodies of the relabelled hybrid `i` with the challenge that writes its key. -/
noncomputable def sckaTBodyW (i : ℕ) : (o : SckaOrc) → sckaArg o →
    SckaData St Msg Key → PMF (SckaTRes C)
  | .init, _ => sckaTInit C
  | .send P, b => sckaTSendHybR C i P b
  | .recv P, n => sckaTRecvCopy C P n
  | .chall, t => sckaTChallW C t
  | .corr P, _ => sckaTCorr C P

variable (q : ℕ)

/-- **The relabelled hybrid `i` with the challenge that writes its key**: the keys of a
challenge are fresh uniform keys, recorded at the challenged epoch. -/
noncomputable def sckaTKeyedW (i : ℕ) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) where
  Key := Unit
  State := SckaTSt IK St Msg Key Co q
  keyDist := PMF.pure ()
  oracle _ s a :=
    if s.stopped || s.used a.1 a.2.1 || !s.avail q a.1 then PMF.pure ((none, []), s)
    else (sckaTBodyW C i a.1 a.2.2 s.data).map fun x =>
      ((some ⟨a.1, x.1⟩, x.2.2),
        { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
          stopped := s.stopped || x.1.isAbort
          data := x.2.1 })
  init := ⟨fun _ _ => false, false, sckaData0⟩

/-- The states of the relabelled hybrid `N` given a state of `sckaTKeyedW`: the recorded keys of
the epochs below `N` read through uniform keys, off the challenged epochs in the real hybrid
(`ideal = false`) and at every such epoch in the ideal hybrid. -/
noncomputable def sckaTFillDist (N : ℕ) (ideal : Bool) (s : SckaTSt IK St Msg Key Co q) :
    PMF (SckaTSt IK St Msg Key Co q) :=
  (PMF.uniformFintype (Fin N → Key)).map fun κ =>
    { s with data := s.data.fill N (if ideal then ∅ else s.data.chal) κ }

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [Inhabited Key] [DecidableEq Co] [Inhabited Co] [Fintype Key]
  [Nonempty Key] in
/-- The recording assertion on filled keys, with the peer's filled key of the epoch. -/
theorem keysRecordOk_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (own peer : List (ℕ × Key))
    (t : ℕ) (w : Key) :
    keysRecordOk (fillKeys N c κ own) (fillKeys N c κ peer) t
        (((fillKeys N c κ peer).lookup t).getD w) = (own.lookup t == none) := by
  rw [keysRecordOk_getD, lookup_beq_none_eq_epochs, lookup_beq_none_eq_epochs, fillKeys_map_fst]

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- The known prefix of filled keys. -/
theorem keysPrefix_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (l : List (ℕ × Key)) (n : ℕ) :
    keysPrefix (fillKeys N c κ l) n = keysPrefix l n := by
  rw [keysPrefix_eq_epochs, keysPrefix_eq_epochs, fillKeys_map_fst]

/-- **The end of a send on filled cells** is the end of the send read through the fill, when the
key `w` it records on the filled cells is the filled key `u` of a first recording. -/
theorem sckaTSendTailR_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (P : SCKAParty) (t : ℕ)
    (u w : Key) (m : Msg) (ts : ℕ) (s' : St) (r : Co) (leak : Bool) (d : SckaData St Msg Key)
    (hw : (d.keys P).lookup t = none → (d.keys P.other).lookup t = none →
      w = keyFill N c κ t u) :
    sckaTSendTailR C P (some (t, w), m, ts, s') r leak (d.fill N c κ) =
      (sckaTSendTailR C P (some (t, u), m, ts, s') r leak d).map (sckaTResFill C N c κ) := by
  unfold sckaTSendTailR sckaTRecord
  simp only [SckaData.fill, keysRecordOk_fill]
  rw [keysRecordOk_getD]
  have hv : (List.lookup t (d.keys P) == none) = true →
      (List.lookup t (fillKeys N c κ (d.keys P.other))).getD w =
        keyFill N c κ t ((List.lookup t (d.keys P.other)).getD u) := by
    intro h
    rw [lookup_fillKeys]
    cases hp : List.lookup t (d.keys P.other) with
    | none => simpa using hw (by simpa using h) hp
    | some v => rfl
  by_cases h1 : d.tcur P ≤ ts
  · by_cases h2 : (List.lookup t (d.keys P) == none) = true
    · simp only [hv h2]
      have hk : Function.update (fun P ↦ fillKeys N c κ (d.keys P)) P
          (fillKeys N c κ (d.keys P) ++
            [(t, keyFill N c κ t ((List.lookup t (d.keys P.other)).getD u))]) =
          fun Q => fillKeys N c κ (Function.update d.keys P
            (d.keys P ++ [(t, (List.lookup t (d.keys P.other)).getD u)]) Q) := by
        rw [fillKeys_update]
        simp [fillKeys]
      simp only [h1, h2, ite_true, hk, keysPrefix_fill]
      split_ifs <;> simp [PMF.pure_map, sckaTResFill, SckaData.fill, sckaTViol]
    · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
      simp [sckaTViol, PMF.pure_map, sckaTResFill, SckaData.fill]
  · simp [h1, sckaTViol, PMF.pure_map, sckaTResFill, SckaData.fill]

/-- The end of a send without a key on filled cells is the end of the send read through the
fill. -/
theorem sckaTSendTailR_fill_none (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (P : SCKAParty)
    (m : Msg) (ts : ℕ) (s' : St) (r : Co) (leak : Bool) (d : SckaData St Msg Key) :
    sckaTSendTailR C P (none, m, ts, s') r leak (d.fill N c κ) =
      (sckaTSendTailR C P (none, m, ts, s') r leak d).map (sckaTResFill C N c κ) := by
  unfold sckaTSendTailR
  simp only [SckaData.fill, keysPrefix_fill]
  split_ifs <;> simp [PMF.pure_map, sckaTResFill, SckaData.fill, sckaTViol]

/-- **The relabelled receive on filled cells** is the receive read through the fill, when a key
it records first is its own filled key. -/
theorem sckaTRecvCopy_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (P : SCKAParty) (n : ℕ)
    (d : SckaData St Msg Key)
    (h : ∀ ρ ts t I, msgAt (d.msgs P.other) n = some (ρ, ts) →
      (C.recv P (d.st P) ρ).1 = some (t, I) → (d.keys P).lookup t = none →
      (d.keys P.other).lookup t = none → I = keyFill N c κ t I) :
    sckaTRecvCopy C P n (d.fill N c κ) = (sckaTRecvCopy C P n d).map (sckaTResFill C N c κ) := by
  unfold sckaTRecvCopy
  simp only [SckaData.fill]
  rcases hm : msgAt (d.msgs P.other) n with _ | ⟨ρ, ts⟩
  · simp [sckaTYield, PMF.pure_map, sckaTResFill, SckaData.fill]
  rcases hro : C.recv P (d.st P) ρ with ⟨_ | ⟨t, I⟩, tr, s'⟩
  · simp only [hro, keysPrefix_fill]
    split_ifs <;> simp [sckaTViol, PMF.pure_map, sckaTResFill, SckaData.fill]
  have hw := h ρ ts t I hm (by rw [hro])
  simp only [hro, sckaTRecord, keysRecordOk_getD, lookup_fillKeys_beq_none]
  have hv : (List.lookup t (d.keys P) == none) = true →
      (List.lookup t (fillKeys N c κ (d.keys P.other))).getD I =
        keyFill N c κ t ((List.lookup t (d.keys P.other)).getD I) := by
    intro h
    rw [lookup_fillKeys]
    cases hp : List.lookup t (d.keys P.other) with
    | none => simpa using hw (by simpa using h) hp
    | some v => rfl
  by_cases h1 : tr = ts
  · by_cases h2 : (List.lookup t (d.keys P) == none) = true
    · simp only [hv h2]
      have hk : Function.update (fun P ↦ fillKeys N c κ (d.keys P)) P
          (fillKeys N c κ (d.keys P) ++
            [(t, keyFill N c κ t ((List.lookup t (d.keys P.other)).getD I))]) =
          fun Q => fillKeys N c κ (Function.update d.keys P
            (d.keys P ++ [(t, (List.lookup t (d.keys P.other)).getD I)]) Q) := by
        rw [fillKeys_update]
        simp [fillKeys]
      simp only [h1, h2, ite_true, hk, keysPrefix_fill]
      split_ifs <;> simp [PMF.pure_map, sckaTResFill, SckaData.fill, sckaTViol]
    · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
      simp [sckaTViol, PMF.pure_map, sckaTResFill, SckaData.fill]
  · simp [h1, sckaTViol, PMF.pure_map, sckaTResFill, SckaData.fill]

/-- The step of a relabelled send after its output, on filled cells, is the step read through
the fill, when the key `w` it records on the filled cells is the filled key `u` of a first
recording. -/
theorem sckaTSendStep_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (P : SCKAParty)
    (leak : Bool) (r : Co) (o o' : Option (ℕ × Key)) (m : Msg) (ts : ℕ) (s' : St)
    (d : SckaData St Msg Key)
    (ho : o = none ∧ o' = none ∨ ∃ t u w, o = some (t, w) ∧ o' = some (t, u) ∧
      ((d.keys P).lookup t = none → (d.keys P.other).lookup t = none →
        w = keyFill N c κ t u)) :
    (if leak then
        if (C.vuln s' \ C.vuln ((d.fill N c κ).st P)) ∩ (d.fill N c κ).chal = ∅ then
          sckaTSendTailR C P (o, m, ts, s') r true
            { d.fill N c κ with
              exposed := (d.fill N c κ).exposed ∪ (C.vuln s' \ C.vuln ((d.fill N c κ).st P)) }
        else sckaTYield C (d.fill N c κ)
      else sckaTSendTailR C P (o, m, ts, s') r false (d.fill N c κ)) =
    (if leak then
        if (C.vuln s' \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P (o', m, ts, s') r true
            { d with exposed := d.exposed ∪ (C.vuln s' \ C.vuln (d.st P)) }
        else sckaTYield C d
      else sckaTSendTailR C P (o', m, ts, s') r false d).map (sckaTResFill C N c κ) := by
  have htail : ∀ (lk : Bool) (d' : SckaData St Msg Key), d'.keys = d.keys →
      sckaTSendTailR C P (o, m, ts, s') r lk (d'.fill N c κ) =
        (sckaTSendTailR C P (o', m, ts, s') r lk d').map (sckaTResFill C N c κ) := by
    intro lk d' hk
    rcases ho with ⟨rfl, rfl⟩ | ⟨t, u, w, rfl, rfl, hw⟩
    · exact sckaTSendTailR_fill_none C N c κ P m ts s' r lk d'
    · exact sckaTSendTailR_fill C N c κ P t u w m ts s' r lk d' (by rw [hk]; exact hw)
  have e1 : (d.fill N c κ).st = d.st := rfl
  have e2 : (d.fill N c κ).chal = d.chal := rfl
  simp only [e1, e2]
  cases leak
  · exact htail false d rfl
  · by_cases hc : C.vuln s' \ C.vuln (d.st P) ∩ d.chal = ∅
    · simp only [ite_true, hc]
      exact htail true { d with exposed := d.exposed ∪ (C.vuln s' \ C.vuln (d.st P)) } rfl
    · simp only [ite_true, hc]
      change ¬ (C.vuln s' \ C.vuln (d.st P) ∩ d.chal = ∅) at hc
      simp [sckaTYield, PMF.pure_map, sckaTResFill, SckaData.fill]

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- A draw before a deterministic map of a distribution is a draw after it. -/
theorem bind_map_comm {X Y Z : Type} (μ : PMF X) (ν : PMF Y) (f : X → Y → Z) :
    (μ.bind fun x => ν.map (f x)) = ν.bind fun y => μ.map fun x => f x y := by
  simp only [PMF.map, Function.comp_def]
  exact PMF.bind_comm _ _ _

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co] in
/-- A uniform key drawn into the coordinate `i` of uniform keys leaves them uniform. -/
theorem uniform_bind_update_fresh {N : ℕ} {X Y : Type} (i : Fin N) (μ : PMF X)
    (f : (Fin N → Key) → X → Y) :
    ((PMF.uniformFintype (Fin N → Key)).bind fun κ => (PMF.uniformFintype Key).bind fun u =>
      μ.map (f (Function.update κ i u))) =
      (PMF.uniformFintype (Fin N → Key)).bind fun κ => μ.map (f κ) := by
  rw [PMF.bind_comm]
  exact (OracleAdv.uniform_bind_eq_bind_update i fun κ => μ.map (f κ)).symm

/-- **A relabelled hybrid send on filled cells.** Drawing uniform keys and sending from the cells
filled with them is sending and drawing uniform keys for the cells after the send: a key that
the send records first is uniform, as is the key of its epoch in the fill. -/
theorem sckaTSendHybR_fill (N : ℕ) (c : Finset ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData St Msg Key) :
    ((PMF.uniformFintype (Fin N → Key)).bind fun κ => sckaTSendHybR C N P leak (d.fill N c κ)) =
      (sckaTSendHybR C N P leak d).bind fun y =>
        (PMF.uniformFintype (Fin N → Key)).map fun κ => sckaTResFill C N c κ y := by
  have e1 : ∀ κ : Fin N → Key, (d.fill N c κ).st = d.st := fun _ => rfl
  simp only [sckaTSendHybR, sckaTSendHybRc, e1, PMF.bind_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  rcases hso : C.send P (d.st P) r with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩
  · simp only [sckaHybKey, PMF.pure_bind]
    exact (congrArg _ (funext fun κ => sckaTSendStep_fill C N c κ P leak r none none m ts s' d
      (Or.inl ⟨rfl, rfl⟩))).trans (bind_map_comm _ _ (sckaTResFill C N c))
  by_cases ht : t < N
  swap
  · simp only [sckaHybKey, ht, ite_false, PMF.pure_bind]
    exact (congrArg _ (funext fun κ => sckaTSendStep_fill C N c κ P leak r (some (t, I))
      (some (t, I)) m ts s' d (Or.inr ⟨t, I, I, rfl, rfl, fun _ _ => by simp [keyFill, ht]⟩))).trans
      (bind_map_comm _ _ (sckaTResFill C N c))
  simp only [sckaHybKey, ht, ite_true, PMF.bind_map, Function.comp_def]
  by_cases hfr : (d.keys P).lookup t = none ∧ (d.keys P.other).lookup t = none ∧ t ∉ c
  · obtain ⟨hA, hB, hc⟩ := hfr
    have hmem : ∀ Q, t ∉ (d.keys Q).map Prod.fst := by
      intro Q hQ
      have h1 := lookup_isSome_eq_mem (d.keys Q) t
      rcases eq_or_ne Q P with rfl | hQ'
      · simp [hA, hQ] at h1
      · rw [party_eq_other hQ'] at hQ h1
        simp [hB, hQ] at h1
    have hfill : ∀ (κ : Fin N → Key) (u : Key),
        d.fill N c κ = d.fill N c (Function.update κ ⟨t, ht⟩ u) := by
      intro κ u
      simp only [SckaData.fill, fillKeys_update_of_not_mem N c κ ⟨t, ht⟩ u _ (hmem _)]
    have h1 := fun (κ : Fin N → Key) (u : Key) =>
      sckaTSendStep_fill C N c κ P leak r (some (t, κ ⟨t, ht⟩)) (some (t, u)) m ts s' d
        (Or.inr ⟨t, u, κ ⟨t, ht⟩, rfl, rfl, fun _ _ => by simp [keyFill, ht, hc]⟩)
    refine (congrArg _ (funext fun κ => congrArg _ (funext fun u =>
      (congrArg (fun d' => (if leak then
        if (C.vuln s' \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P (some (t, u), m, ts, s') r true
            { d' with exposed := d.exposed ∪ (C.vuln s' \ C.vuln (d.st P)) }
        else sckaTYield C d'
      else sckaTSendTailR C P (some (t, u), m, ts, s') r false d')) (hfill κ u)).trans
      (by
        have h := h1 (Function.update κ ⟨t, ht⟩ u) I
        simp only [Function.update_self] at h
        exact h)))).trans ?_
    refine (uniform_bind_update_fresh ⟨t, ht⟩ _ (sckaTResFill C N c)).trans ?_
    symm
    refine (congrArg _ (funext fun u => (bind_map_comm _ _ (sckaTResFill C N c)).symm)).trans ?_
    refine (congrArg _ (funext fun u => congrArg _ (funext fun κ =>
      (h1 κ u).symm.trans (h1 κ I)))).trans ?_
    exact PMF.bind_const _ _
  · have hw : ∀ (κ : Fin N → Key) (u : Key), (d.keys P).lookup t = none →
        (d.keys P.other).lookup t = none → u = keyFill N c κ t u := by
      intro κ u hA hB
      have hc : t ∈ c := by
        by_contra hc
        exact hfr ⟨hA, hB, hc⟩
      simp [keyFill, hc]
    refine (congrArg _ (funext fun κ => congrArg _ (funext fun u =>
      sckaTSendStep_fill C N c κ P leak r (some (t, u)) (some (t, u)) m ts s' d
        (Or.inr ⟨t, u, u, rfl, rfl, hw κ u⟩)))).trans ?_
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun u => bind_map_comm _ _ _)

/-- **The challenge on filled cells.** Drawing uniform keys and challenging the cells filled with
them is the challenge that writes a fresh key, followed by drawing uniform keys: in the real
challenge the answered key is the uniform key of its epoch, which the challenge excludes from
the fill. -/
theorem sckaTChall_fill (N : ℕ) (ideal : Bool) (t : ℕ) (d : SckaData St Msg Key)
    (hN : ∀ P, ∀ t' ∈ (d.keys P).map Prod.fst, t' < N) :
    ((PMF.uniformFintype (Fin N → Key)).bind fun κ =>
      sckaTChall C ideal t (d.fill N (if ideal then ∅ else d.chal) κ)) =
      (sckaTChallW C t d).bind fun y => (PMF.uniformFintype (Fin N → Key)).map fun κ =>
        sckaTResFill C N (if ideal then ∅ else y.2.1.chal) κ y := by
  unfold sckaTChallW sckaTChall
  by_cases hx : t ∈ d.exposed ∨ t ∈ d.chal
  · simp only [SckaData.fill, hx, ite_true, sckaTYield, PMF.pure_bind]
    simp [PMF.map, sckaTResFill, SckaData.fill, Function.comp_def]
  have hx' : ∀ (c : Finset ℕ) (κ : Fin N → Key),
      ¬ (t ∈ (d.fill N c κ).exposed ∨ t ∈ (d.fill N c κ).chal) := fun _ _ => hx
  simp only [hx', hx, ite_false]
  simp only [SckaData.fill, lookup_fillKeys]
  have hmem : ∀ (P : SCKAParty) (v : Key), (d.keys P).lookup t = some v → t < N :=
    fun P v h => hN P t (of_decide_eq_true (by rw [← lookup_isSome_eq_mem, h]; rfl))
  have hc : t ∉ d.chal := fun h => hx (Or.inr h)
  rcases hA : (d.keys .A).lookup t with _ | vA <;> rcases hB : (d.keys .B).lookup t with _ | vB
  · simp [PMF.map, sckaTYield, sckaTResFill, SckaData.fill, Function.comp_def]
  all_goals
    have htN : t < N := by
      first
        | exact hmem .A _ hA
        | exact hmem .B _ hB
    cases ideal
    · simp only [Bool.false_eq_true, ite_false, Option.map_some, Option.map_none,
        Option.isSome_some, Option.isSome_none, Bool.true_or, Bool.or_true,
        ite_true, sckaTChallOut, PMF.bind_bind, PMF.pure_bind,
        keyFill, htN, hc, not_false_eq_true, and_self, ↓reduceDIte]
      rw [OracleAdv.uniform_bind_eq_bind_update ⟨t, htN⟩]
      refine congrArg _ (funext fun u => ?_)
      simp [PMF.map, sckaTResFill, SckaData.fill, Function.comp_def,
        fillKeys_writeKeys_insert N d.chal _ t u htN hc]
    · simp only [ite_true, Option.map_some, Option.map_none, Option.isSome_some,
        Option.isSome_none, Bool.true_or, Bool.or_true,
        sckaTChallOut, PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun u => ?_)
      simp [PMF.map, sckaTResFill, SckaData.fill, Function.comp_def,
        fillKeys_writeKeys N ∅ _ t u htN (Finset.notMem_empty t)]

/-- The initialisation on filled cells is the initialisation read through the fill. -/
theorem sckaTInit_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (d : SckaData St Msg Key) :
    sckaTInit C (d.fill N c κ) = (sckaTInit C d).map (sckaTResFill C N c κ) := by
  simp [sckaTInit, PMF.map_bind, PMF.pure_map, sckaTResFill, SckaData.fill]

/-- The corruption on filled cells is the corruption read through the fill. -/
theorem sckaTCorr_fill (N : ℕ) (c : Finset ℕ) (κ : Fin N → Key) (P : SCKAParty)
    (d : SckaData St Msg Key) :
    sckaTCorr C P (d.fill N c κ) = (sckaTCorr C P d).map (sckaTResFill C N c κ) := by
  unfold sckaTCorr
  split_ifs with h1 h2 h2 <;>
    simp_all [sckaTYield, PMF.pure_map, sckaTResFill, SckaData.fill]

/-- A relabelled send leaves `Challenged`. -/
theorem sckaTSendHybR_chal (i : ℕ) (P : SCKAParty) (leak : Bool) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendHybR C i P leak d).support, y.2.1.chal = d.chal := by
  intro y hy
  simp only [sckaTSendHybR, sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
  obtain ⟨r, -, so, -, hy⟩ := hy
  split_ifs at hy
  · exact sckaTSendTailR_chal C P so r true
      { d with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) } y hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  · exact sckaTSendTailR_chal C P so r false d y hy

/-- A body whose filled form is its output read through the fill, and which leaves
`Challenged`, satisfies the step of the fill kernel. -/
theorem bind_fill_of_comm (N : ℕ) (ideal : Bool) (d : SckaData St Msg Key) (X : PMF (SckaTRes C))
    (g : (Fin N → Key) → PMF (SckaTRes C))
    (hg : ∀ κ, g κ = X.map (sckaTResFill C N (if ideal then ∅ else d.chal) κ))
    (hc : ∀ y ∈ X.support, y.2.1.chal = d.chal) :
    (PMF.uniformFintype (Fin N → Key)).bind g = X.bind fun y =>
      (PMF.uniformFintype (Fin N → Key)).map fun κ =>
        sckaTResFill C N (if ideal then ∅ else y.2.1.chal) κ y := by
  rw [show g = fun κ => X.map (sckaTResFill C N (if ideal then ∅ else d.chal) κ) from funext hg,
    bind_map_comm]
  refine PMF.bind_congr_support _ _ _ fun y hy => ?_
  rw [hc y hy]

/-- **The step of the fill kernel on the bodies.** Drawing uniform keys and running a body of the
relabelled hybrid `N` on the cells filled with them is running the body with the challenge that
writes its key, followed by drawing uniform keys, when the recorded epochs are below `N` and a
receive never records an epoch that neither party has recorded. -/
theorem sckaTBodyHybR_fill (N : ℕ) (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData St Msg Key) (hN : ∀ P, ∀ t ∈ (d.keys P).map Prod.fst, t < N)
    (hR : ∀ P n ρ ts t I, msgAt (d.msgs P.other) n = some (ρ, ts) →
      (C.recv P (d.st P) ρ).1 = some (t, I) → (d.keys P).lookup t = none →
      (d.keys P.other).lookup t = none → False) :
    ((PMF.uniformFintype (Fin N → Key)).bind fun κ =>
      sckaTBodyHybR C N ideal o x (d.fill N (if ideal then ∅ else d.chal) κ)) =
      (sckaTBodyW C N o x d).bind fun y => (PMF.uniformFintype (Fin N → Key)).map fun κ =>
        sckaTResFill C N (if ideal then ∅ else y.2.1.chal) κ y := by
  rcases o with _ | P | P | _ | P
  · refine bind_fill_of_comm C N ideal d (sckaTInit C d) _ (fun κ => sckaTInit_fill C N _ κ d) ?_
    intro y hy
    simp only [sckaTInit, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  · exact (sckaTSendHybR_fill C N _ P x d).trans
      (PMF.bind_congr_support _ _ _ fun y hy => by rw [sckaTSendHybR_chal C N P x d y hy])
  · exact bind_fill_of_comm C N ideal d (sckaTRecvCopy C P x d) _
      (fun κ => sckaTRecvCopy_fill C N _ κ P x d
        fun ρ ts t I h1 h2 h3 h4 => (hR P x ρ ts t I h1 h2 h3 h4).elim)
      (sckaTRecvCopy_chal C P x d)
  · exact sckaTChall_fill C N ideal x d hN
  · refine bind_fill_of_comm C N ideal d (sckaTCorr C P d) _ (fun κ => sckaTCorr_fill C N _ κ P d)
      ?_
    intro y hy
    simp only [sckaTCorr] at hy
    split_ifs at hy <;>
    simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy <;>
    subst hy <;> rfl

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- Availability of an oracle does not read the cells. -/
@[simp] theorem SckaTSt.avail_data (s : SckaTSt IK St Msg Key Co q) (D : SckaData St Msg Key)
    (o : (sckaIface IK St Msg Key Co q).Orc) :
    SckaTSt.avail q { s with data := D } o = s.avail q o := rfl

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- Recording the key of epoch `t` appends `t` to the recorded epochs of the party. -/
theorem update_append_map_fst (ks : SCKAParty → List (ℕ × Key)) (P Q : SCKAParty)
    (p : ℕ × Key) :
    (Function.update ks P (ks P ++ [p]) Q).map Prod.fst =
      (ks Q).map Prod.fst ++ (if Q = P then [p.1] else []) := by
  by_cases hQ : Q = P
  · subst hQ
    simp
  · simp [hQ]

/-- An end of a send that does not abort moves the sender, records its message and appends the
epoch of its key to the sender's recorded epochs. -/
theorem sckaTSendTailR_support_ok (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : Co) (lk : Bool) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendTailR C P so r lk d).support, y.1.isAbort = false →
      y.2.1.st = Function.update d.st P so.2.2.2 ∧
      y.2.1.msgs = Function.update d.msgs P (d.msgs P ++ [(so.2.1, so.2.2.1)]) ∧
      ∀ Q, (y.2.1.keys Q).map Prod.fst =
        (d.keys Q).map Prod.fst ++ (if Q = P then (so.1.map Prod.fst).toList else []) := by
  intro y hy hab
  rcases so with ⟨_ | ⟨t, I⟩, m, ts, s'⟩ <;>
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
    simp_all [CvRet.isAbort, update_append_map_fst]

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co] in
/-- The hybrid key of a send output keeps the epoch of its key. -/
theorem sckaHybKey_support_map_fst (i : ℕ) (so : Option (ℕ × Key) × Msg × ℕ × St) :
    ∀ y ∈ (sckaHybKey (Key := Key) i so).support, y.1.map Prod.fst = so.1.map Prod.fst := by
  intro y hy
  rcases so with ⟨_ | ⟨t, I⟩, rest⟩
  · simp_all [sckaHybKey]
  · simp only [sckaHybKey] at hy
    split_ifs at hy
    · rw [PMF.support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      rfl
    · simp_all

/-- A relabelled send that does not abort leaves the cells, or moves the sender by a send of the
scheme, records its message and appends the epoch of its key to the sender's recorded
epochs. -/
theorem sckaTSendHybR_support_ok (i : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendHybR C i P leak d).support, y.1.isAbort = false →
      (y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs ∧ y.2.1.keys = d.keys) ∨
      ∃ c ∈ C.coins.support,
        y.2.1.st = Function.update d.st P (C.send P (d.st P) c).2.2.2 ∧
        y.2.1.msgs = Function.update d.msgs P
          (d.msgs P ++ [((C.send P (d.st P) c).2.1, (C.send P (d.st P) c).2.2.1)]) ∧
        ∀ Q, (y.2.1.keys Q).map Prod.fst = (d.keys Q).map Prod.fst ++
          (if Q = P then ((C.send P (d.st P) c).1.map Prod.fst).toList else []) := by
  intro y hy hab
  simp only [sckaTSendHybR, sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
  obtain ⟨c, hc, so, hso, hy⟩ := hy
  have h2 := sckaHybKey_support_snd i _ so hso
  have h1 := sckaHybKey_support_map_fst i _ so hso
  split_ifs at hy
  · obtain ⟨e1, e2, e3⟩ := sckaTSendTailR_support_ok C P so c true _ y hy hab
    right
    refine ⟨c, hc, ?_, ?_, fun Q => ?_⟩
    · rw [e1, h2]
    · rw [e2, h2]
    · rw [e3 Q, h1]
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨e1, e2, e3⟩ := sckaTSendTailR_support_ok C P so c false d y hy hab
    right
    refine ⟨c, hc, ?_, ?_, fun Q => ?_⟩
    · rw [e1, h2]
    · rw [e2, h2]
    · rw [e3 Q, h1]

/-- A relabelled receive that does not abort leaves the cells, or moves the receiver by a
receive of a recorded message of the peer and appends the epoch of its key to the receiver's
recorded epochs. -/
theorem sckaTRecvCopy_support_ok (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTRecvCopy C P n d).support, y.1.isAbort = false → y.2.1 = d ∨
      ∃ ρ ts, msgAt (d.msgs P.other) n = some (ρ, ts) ∧
        y.2.1.st = Function.update d.st P (C.recv P (d.st P) ρ).2.2 ∧ y.2.1.msgs = d.msgs ∧
        ∀ Q, (y.2.1.keys Q).map Prod.fst = (d.keys Q).map Prod.fst ++
          (if Q = P then ((C.recv P (d.st P) ρ).1.map Prod.fst).toList else []) := by
  intro y hy hab
  unfold sckaTRecvCopy at hy
  rcases hm : msgAt (d.msgs P.other) n with _ | ⟨ρ, ts⟩ <;> rw [hm] at hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inl rfl
  · right
    refine ⟨ρ, ts, rfl, ?_⟩
    rcases hro : C.recv P (d.st P) ρ with ⟨_ | ⟨t, I⟩, tr, s'⟩ <;>
      simp only [hro, sckaTRecord, sckaTViol] at hy <;> split_ifs at hy <;>
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
      simp_all [CvRet.isAbort, update_append_map_fst]

/-- A challenge that writes its key leaves the states, the messages and the recorded epochs. -/
theorem sckaTChallW_support (t : ℕ) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTChallW C t d).support, y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs ∧
      ∀ Q, (y.2.1.keys Q).map Prod.fst = (d.keys Q).map Prod.fst := by
  intro y hy
  unfold sckaTChallW at hy
  split_ifs at hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl, fun _ => rfl⟩
  · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨u, -, rfl⟩ := hy
    exact ⟨rfl, rfl, fun Q => writeKeys_map_fst t u (d.keys Q)⟩
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-- A corruption leaves the states, the messages and the recorded keys. -/
theorem sckaTCorr_support_cells (P : SCKAParty) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTCorr C P d).support, y.2.1.st = d.st ∧ y.2.1.msgs = d.msgs ∧
      y.2.1.keys = d.keys := by
  intro y hy
  simp only [sckaTCorr] at hy
  split_ifs at hy <;>
  simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy <;>
  subst hy <;> exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- Setting one value from `false` to `true` adds one to the number of `true` values. -/
theorem card_filter_update_true {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Bool) (i : ι)
    (hi : v i = false) :
    (Finset.univ.filter fun j => Function.update v i true j = true).card =
      (Finset.univ.filter fun j => v j = true).card + 1 := by
  rw [← Finset.card_insert_of_notMem (a := i) (s := Finset.univ.filter fun j => v j = true)
    (by simp [hi])]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij]

/-- The number of instances of `Receive-P` called. -/
def sckaRecvCount
    (u : (o : (sckaIface IK St Msg Key Co q).Orc) → (sckaIface IK St Msg Key Co q).Idx o → Bool)
    (P : SCKAParty) : ℕ :=
  @Finset.card _ (@Finset.filter _ (fun j => u (.recv P) j = true) (fun _ => inferInstance)
    (@Finset.univ _ ((sckaIface IK St Msg Key Co q).fin (.recv P))))

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- At most `q` instances of `Receive-P` are called. -/
theorem sckaRecvCount_le
    (u : (o : (sckaIface IK St Msg Key Co q).Orc) → (sckaIface IK St Msg Key Co q).Idx o → Bool)
    (P : SCKAParty) : sckaRecvCount q u P ≤ q :=
  (Finset.card_filter_le _ _).trans (le_of_eq
    ((@Finset.card_univ _ ((sckaIface IK St Msg Key Co q).fin (.recv P))).trans
      (Fintype.card_fin q)))

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- Calling an instance of another oracle leaves the number of called instances of
`Receive-Q`. -/
theorem sckaRecvCount_update_ne
    (u : (o : (sckaIface IK St Msg Key Co q).Orc) → (sckaIface IK St Msg Key Co q).Idx o → Bool)
    (o : (sckaIface IK St Msg Key Co q).Orc) (i : (sckaIface IK St Msg Key Co q).Idx o)
    (Q : SCKAParty) (h : (SckaOrc.recv Q : (sckaIface IK St Msg Key Co q).Orc) ≠ o) :
    sckaRecvCount q (Function.update u o (Function.update (u o) i true)) Q =
      sckaRecvCount q u Q := by
  unfold sckaRecvCount
  erw [Function.update_of_ne h]

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] in
/-- Calling an instance of `Receive-P` not called before adds one called instance. -/
theorem sckaRecvCount_update_self
    (u : (o : (sckaIface IK St Msg Key Co q).Orc) → (sckaIface IK St Msg Key Co q).Idx o → Bool)
    (P : SCKAParty) (i : (sckaIface IK St Msg Key Co q).Idx (.recv P))
    (hi : u (.recv P) i = false) :
    sckaRecvCount q (Function.update u (.recv P)
      (@Function.update _ _ ((sckaIface IK St Msg Key Co q).decIdx (.recv P)) (u (.recv P)) i
        true)) P = sckaRecvCount q u P + 1 := by
  unfold sckaRecvCount
  erw [Function.update_self]
  exact @card_filter_update_true _ ((sckaIface IK St Msg Key Co q).fin (.recv P))
    ((sckaIface IK St Msg Key Co q).decIdx (.recv P)) _ _ hi

/-- **The challenge that writes its key and the relabelled hybrid `N`** accept every adversary
with the same probability, real or ideal, along an invariant whose states that have not
stopped record epochs below `N` only and never let a receive record an epoch first. -/
theorem sckaTKeyedW_accept (N : ℕ) (ideal : Bool) (V : SckaTSt IK St Msg Key Co q → Prop)
    (hV0 : V (sckaTKeyedW C q N).init)
    (hVinv : ∀ s a, V s → ∀ x ∈ ((sckaTKeyedW C q N).oracle () s a).support, V x.2)
    (hgood : ∀ s, V s → s.stopped = false →
      (∀ P, ∀ t ∈ (s.data.keys P).map Prod.fst, t < N) ∧
      ∀ P n ρ ts t I, msgAt (s.data.msgs P.other) n = some (ρ, ts) →
        (C.recv P (s.data.st P) ρ).1 = some (t, I) → (s.data.keys P).lookup t = none →
        (s.data.keys P.other).lookup t = none → False)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) :
    (sckaTKeyedW C q N).accept B = (sckaTKeyedHybR C q N ideal).accept B := by
  refine KeyedGame.accept_eq_of_kernel (sckaTKeyedW C q N) (sckaTKeyedHybR C q N ideal)
    (fun _ => ()) (by simp only [sckaTKeyedW, sckaTKeyedHybR, sckaTKeyedHybRc, PMF.pure_map])
    (sckaTFillDist q N ideal) V ?_ hV0 ?_ (fun _ => hVinv) B
  · have h : ∀ κ : Fin N → Key, ({ (sckaTKeyedW C q N).init with
        data := (sckaTKeyedW C q N).init.data.fill N
          (if ideal then ∅ else (sckaTKeyedW C q N).init.data.chal) κ } :
          SckaTSt IK St Msg Key Co q) = (sckaTKeyedHybR C q N ideal).init := fun _ => rfl
    simp only [sckaTFillDist, h]
    exact PMF.map_const _ _
  · intro k (s : SckaTSt IK St Msg Key Co q) a hs
    obtain ⟨o, i, x⟩ := a
    by_cases hb : (s.stopped || s.used o i || !s.avail q o) = true
    · simp only [sckaTFillDist, PMF.bind_map, sckaTKeyedW, sckaTKeyedHybR, sckaTKeyedHybRc,
        Function.comp_def, SckaTSt.avail_data, hb, ite_true, PMF.pure_bind, PMF.map_comp]
      simp [PMF.map, Function.comp_def]
    · have hst : s.stopped = false := by simp_all
      obtain ⟨h1, h2⟩ := hgood s hs hst
      have hB := sckaTBodyHybR_fill C N ideal o x s.data h1 h2
      simp only [sckaTBodyHybR] at hB
      simp only [sckaTFillDist, PMF.bind_map, sckaTKeyedW, sckaTKeyedHybR, sckaTKeyedHybRc,
        Function.comp_def, SckaTSt.avail_data, hb, Bool.false_eq_true, ite_false]
      rw [← PMF.map_bind, hB]
      simp only [PMF.map_bind, PMF.map_comp]
      rfl

end Lazy

section BraidEpoch

open BraidState

variable {KC EC DK ES SS W Ch Key : Type}
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

/-- A receive of the Braid raises the epoch by at most one. -/
theorem braidRecvAt_ep_le (s : BraidState DK ES W Ch) (e' : ℕ) (b : BraidBody Ch) :
    ep (braidRecvAt K E kdf s e' b).2 ≤ ep s + 1 := by
  rcases b with _ | ⟨kd, i, c⟩ <;> cases s <;> (try cases kd) <;> simp only [braidRecvAt] <;>
    (try split_ifs) <;> (try simp only [ct1Step, ackStep, ct2Step, hdrStep, ekStep]) <;>
    (try split_ifs) <;> simp [ep]

/-- The peer of a key generator decoding the second ciphertext of epoch `t` has output the key
of epoch `t`. -/
theorem braidPairOr_ec_nk {κ : ℕ → Key} {t : ℕ} {dk : DK} {ekv ct1 : W} {k : ℕ}
    {dec : List (ℕ × Ch)} {b : BraidState DK ES W Ch}
    (h : BraidPairOr K E kdf κ (.ekSentCt1Received t dk ekv ct1 k dec) b) : nk b = t := by
  rcases h with h | h <;> cases h <;> rfl

end BraidEpoch

section Secure

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES]
  [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key] [Fintype Key]
  [Nonempty Key] [Fintype SS] [Nonempty SS]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (q : ℕ)

open BraidState in
/-- The invariant of the Braid hybrid with the challenge that writes its key: the game has
stopped, or the initialisation has not been called and the cells are the initial ones, or the
cells are those of a Braid run, each party has recorded the epochs `1, …, nk` of its state, and
the epoch of each party exceeds its number of called receives by at most one. -/
def BraidBoundInv (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) :
    Prop :=
  s.stopped = true ∨ (s.used .init () = false ∧ s.data = sckaData0) ∨
    (s.used .init () = true ∧ BraidShape K E kdf s.data.st s.data.msgs ∧
      (∀ P, (s.data.keys P).map Prod.fst = List.range' 1 (nk (s.data.st P))) ∧
      ∀ P, ep (s.data.st P) ≤ 1 + sckaRecvCount q s.used P)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
open BraidState in
/-- Under `BraidBoundInv`, a state that has not stopped records epochs below the epoch bound only,
and a receive records the key of an epoch that the peer has recorded. -/
theorem braidBoundInv_good
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (hV : BraidBoundInv K E kdf q s) (hst : s.stopped = false) :
    (∀ P, ∀ t ∈ (s.data.keys P).map Prod.fst, t < braidEpochBound q) ∧
    ∀ P n ρ ts t I, msgAt (s.data.msgs P.other) n = some (ρ, ts) →
      ((mlkemBraid K E kdf).recv P (s.data.st P) ρ).1 = some (t, I) →
      (s.data.keys P).lookup t = none → (s.data.keys P.other).lookup t = none → False := by
  rcases hV with h | ⟨-, hd⟩ | ⟨-, hsh, hks, hep⟩
  · simp [h] at hst
  · rw [hd]
    refine ⟨fun P t ht => by simp [sckaData0] at ht, fun P n ρ ts t I hm => ?_⟩
    cases n <;> simp [sckaData0, msgAt] at hm
  · refine ⟨fun P t ht => ?_, fun P n ρ ts t I hm hro _ hB => ?_⟩
    · rw [hks P, List.mem_range'_1] at ht
      have h1 := nk_le (s.data.st P)
      have h2 := hep P
      have h3 := sckaRecvCount_le q s.used P
      unfold braidEpochBound
      omega
    · obtain ⟨hpos, ⟨κ, hpair⟩, -⟩ := hsh
      obtain ⟨dk, ekv, ct1, k, dec, hst'⟩ :=
        braidRecvAt_key_ec E K kdf (s.data.st P) ρ.epoch ρ.body hro
      have hp := pairOr_party hpair P
      rw [hst'] at hp
      have hnk := braidPairOr_ec_nk K E kdf hp
      have h0 := hpos P
      rw [hst'] at h0
      simp only [ep] at h0
      have hmem : t ∈ (s.data.keys P.other).map Prod.fst := by
        rw [hks, hnk, List.mem_range'_1]
        omega
      have := lookup_isSome_eq_mem (s.data.keys P.other) t
      rw [hB] at this
      simp_all

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
open BraidState in
/-- **`BraidBoundInv` is kept** by every call of the Braid hybrid with the challenge that writes
its key; correctness of the incremental KEM is not used. -/
theorem braidBoundInv_pres
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (hV : BraidBoundInv K E kdf q s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    ∀ x ∈ ((sckaTKeyedW (mlkemBraid K E kdf) q (braidEpochBound q)).oracle () s a).support,
      BraidBoundInv K E kdf q x.2 := by
  intro y hy
  obtain ⟨o, i, x⟩ := a
  by_cases hb : (s.stopped || s.used o i || !s.avail q o) = true
  · simp only [sckaTKeyedW, hb, ite_true, PMF.support_pure] at hy
    subst hy
    exact hV
  simp only [sckaTKeyedW, hb, Bool.false_eq_true, ite_false] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  cases hab : z.1.isAbort
  swap
  · exact Or.inl (by simp)
  have hst : s.stopped = false := by simp_all
  have hiu : s.used o i = false := by simp_all
  rcases hV with h | ⟨hu, hd⟩ | ⟨hu, hsh, hks, hep⟩
  · simp [h] at hst
  · rcases o with _ | P | P | _ | P
    · simp only [sckaTBodyW, sckaTInit, hd, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      refine Or.inr (Or.inr ⟨?_, ⟨fun P => ?_, ⟨fun _ => default, Or.inl .ku⟩,
        fun P m hm => ?_⟩, fun P => ?_, fun P => ?_⟩)
      · cases i
        exact rfl
      · cases P <;> simp [mlkemBraid, ep]
      · simp [sckaData0] at hm
      · cases P <;> simp [sckaData0, mlkemBraid, nk]
      · cases P <;> simp [mlkemBraid, ep]
    all_goals exact (hb (by simp [SckaTSt.avail, hu])).elim
  have hU : Function.update s.used o (Function.update (s.used o) i true) SckaOrc.init () =
      true := by
    rcases o with _ | P | P | _ | P
    · exact (hb (by cases i; simp [hu])).elim
    all_goals exact (sckaTSt_used_update_init q s _ (by intro h; cases h) _).trans hu
  refine Or.inr (Or.inr ⟨hU, ?_⟩)
  dsimp only
  obtain ⟨hpos, ⟨κ, hpair⟩, hmsg⟩ := hsh
  rcases o with _ | P | P | _ | P
  · exact (hb (by cases i; simp [hu])).elim
  · have hcnt := fun Q => sckaRecvCount_update_ne q s.used _ i Q
      (fun h => SckaOrc.noConfusion h)
    rcases sckaTSendHybR_support_ok (mlkemBraid K E kdf) _ P x s.data z hz hab with
      ⟨e1, e2, e3⟩ | ⟨c, -, e1, e2, e3⟩
    · rw [e1, e2, e3]
      refine ⟨⟨hpos, ⟨κ, hpair⟩, hmsg⟩, hks, fun Q => ?_⟩
      erw [hcnt Q]
      exact hep Q
    have hkst := braidSend_nk K E kdf (hpos P) c
    refine ⟨?_, fun Q => ?_, fun Q => ?_⟩
    · rw [e1, e2]
      exact braidShape_send K E kdf ⟨hpos, ⟨κ, hpair⟩, hmsg⟩ P c (Or.inr rfl)
    · rw [e3 Q, e1]
      by_cases hQ : Q = P
      · subst hQ
        rw [Function.update_self, ite_eq_left_of_eq_true _ _ (eq_self Q), hks Q]
        change _ = List.range' 1 (nk (braidSend K E kdf (s.data.st Q) c).2.2.2)
        change _ ++ ((braidSend K E kdf (s.data.st Q) c).1.map Prod.fst).toList = _
        rcases ho : (braidSend K E kdf (s.data.st Q) c).1 with _ | ⟨t, I⟩
        · have h2 := hkst.1 ho
          simp [h2]
        · obtain ⟨h1, h2⟩ := hkst.2 t I ho
          simp only [Option.map_some, Option.toList_some, h2, h1, List.range'_1_concat]
          rw [Nat.add_comm]
      · rw [Function.update_of_ne hQ, ite_eq_right_of_eq_false _ _ (eq_false hQ),
          List.append_nil, hks Q]
    · erw [e1, hcnt Q]
      by_cases hQ : Q = P
      · subst hQ
        rw [Function.update_self]
        exact (braidSend_ep (K := K) (E := E) (kdf := kdf) (s.data.st Q) c).trans_le (hep Q)
      · rw [Function.update_of_ne hQ]
        exact hep Q
  · have hcntP := sckaRecvCount_update_self q s.used P i hiu
    have hcntQ := fun Q (hQ : Q ≠ P) => sckaRecvCount_update_ne q s.used _ i Q
      (fun h => hQ (SckaOrc.recv.inj h))
    rcases sckaTRecvCopy_support_ok (mlkemBraid K E kdf) P x s.data z hz hab with
      he | ⟨ρ, ts, hm, e1, e2, e3⟩
    · rw [he]
      refine ⟨⟨hpos, ⟨κ, hpair⟩, hmsg⟩, hks, fun Q => (hep Q).trans ?_⟩
      by_cases hQ : Q = P
      · subst hQ
        erw [hcntP]
        omega
      · erw [hcntQ Q hQ]
    have hmok := hmsg P.other _ (msgAt_mem_of_eq_some hm)
    rw [party_other_other] at hmok
    obtain ⟨e', body⟩ := ρ
    obtain ⟨⟨κ', -, hkst⟩, -, -, -, -⟩ := braidRecv_step (hpos P) (pairOr_party hpair P) hmok
    refine ⟨?_, fun Q => ?_, fun Q => ?_⟩
    · rw [e1, e2]
      exact braidShape_recv K E kdf ⟨hpos, ⟨κ, hpair⟩, hmsg⟩ P hm
    · rw [e3 Q, e1]
      by_cases hQ : Q = P
      · subst hQ
        rw [Function.update_self, ite_eq_left_of_eq_true _ _ (eq_self Q), hks Q]
        change _ = List.range' 1 (nk (braidRecvAt K E kdf (s.data.st Q) e' body).2)
        change _ ++ ((braidRecvAt K E kdf (s.data.st Q) e' body).1.map Prod.fst).toList = _
        rcases ho : (braidRecvAt K E kdf (s.data.st Q) e' body).1 with _ | ⟨t, I⟩
        · rw [ho] at hkst
          obtain ⟨-, h2⟩ := hkst
          simp [h2]
        · rw [ho] at hkst
          obtain ⟨h1, h2, -⟩ := hkst
          simp only [Option.map_some, Option.toList_some, h2, h1, List.range'_1_concat]
          rw [Nat.add_comm]
      · rw [Function.update_of_ne hQ, ite_eq_right_of_eq_false _ _ (eq_false hQ),
          List.append_nil, hks Q]
    · rw [e1]
      by_cases hQ : Q = P
      · subst hQ
        erw [Function.update_self, hcntP]
        have h1 := braidRecvAt_ep_le K E kdf (s.data.st Q) e' body
        have h2 := hep Q
        change ep (braidRecvAt K E kdf (s.data.st Q) e' body).2 ≤ _
        omega
      · rw [Function.update_of_ne hQ]
        erw [hcntQ Q hQ]
        exact hep Q
  · obtain ⟨e1, e2, e3⟩ := sckaTChallW_support (mlkemBraid K E kdf) x s.data z hz
    rw [e1, e2]
    exact ⟨⟨hpos, ⟨κ, hpair⟩, hmsg⟩, fun Q => (e3 Q).trans (hks Q), fun Q => by
      erw [sckaRecvCount_update_ne q s.used _ i Q (fun h => SckaOrc.noConfusion h)]
      exact hep Q⟩
  · obtain ⟨e1, e2, e3⟩ := sckaTCorr_support_cells (mlkemBraid K E kdf) P s.data z hz
    rw [e1, e2, e3]
    exact ⟨⟨hpos, ⟨κ, hpair⟩, hmsg⟩, hks, fun Q => by
      erw [sckaRecvCount_update_ne q s.used _ i Q (fun h => SckaOrc.noConfusion h)]
      exact hep Q⟩

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The hybrid at the epoch bound, without correctness.** When the keys of all epochs below
the epoch bound are uniform, the real and the ideal relabelled hybrids accept every adversary
with the same probability, whether or not decapsulation is correct. -/
theorem sckaTKeyedHybR_bound_accept_free
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (sckaTKeyedHybR (mlkemBraid K E kdf) q (braidEpochBound q) false).accept B =
      (sckaTKeyedHybR (mlkemBraid K E kdf) q (braidEpochBound q) true).accept B := by
  have hW := fun ideal => sckaTKeyedW_accept (mlkemBraid K E kdf) q (braidEpochBound q) ideal
    (BraidBoundInv K E kdf q) (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (fun s a hV => braidBoundInv_pres K E kdf q s hV a)
    (fun s hV hst => braidBoundInv_good K E kdf q s hV hst) B
  rw [← hW false, ← hW true]

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The hybrid at the epoch bound.** When the keys of all epochs below the epoch bound are
uniform, the real and the ideal relabelled hybrids accept every adversary with the same
probability; `sckaTKeyedHybR_bound_accept_free` without the unused hypotheses on the
incremental KEM. -/
theorem sckaTKeyedHybR_bound_accept (_hs : K.SplitLaw) (_hc : K.Correct)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (sckaTKeyedHybR (mlkemBraid K E kdf) q (braidEpochBound q) false).accept B =
      (sckaTKeyedHybR (mlkemBraid K E kdf) q (braidEpochBound q) true).accept B :=
  sckaTKeyedHybR_bound_accept_free K E kdf q B

end Secure

end CatCrypt.Crypto.Messaging

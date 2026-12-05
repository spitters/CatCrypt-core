/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidHyb
public import CatCryptCore.Crypto.OracleRunMapBad

/-!
# Exposure of an epoch: identical until its challenge

Two stateful oracles that agree, read through maps of their states to a common space, at the
outcomes that are not bad, from states with equal images that are not bad, and whose bad states
stay bad, give runs of every adversary that agree at every outcome whose final image is not
bad (`OracleAdv.run_map_eq_off_bad`). The relabelled hybrids `j` and `j + 1` of the typed SCKA game are such a pair, with the map
that forgets the recorded keys of epoch `j` and the bad event "epoch `j` is challenged"; since
no exposed epoch is challenged, they give every output the same probability together with the
exposure of epoch `j`.

* `eraseKeys`, `lookup_eraseKeys`, `eraseKeys_record`, `eraseKeys_update` — recorded keys with
  the key of an epoch forgotten; `keysPrefix_eq_epochs`, `lookup_beq_none_eq_epochs` — the
  assertions on recorded keys depend only on the recorded epochs; `keysRecordOk_getD` —
  recording the peer's key of the epoch passes the consistency assertion.
* `SckaData.erase`, `sckaTResErase` — typed cells and results with the keys of an epoch
  forgotten.
* `sckaTSendTailR`, `sckaTSendHybR`, `sckaTBodyHybR`, `sckaTKeyedHybR` — the relabelled
  hybrid `i`: the keys that sends output at the epochs below `i` are uniform, and sends and
  receives record the peer's key of the epoch when the peer has one; `sckaTSendHybRc`,
  `sckaTBodyHybRc`, `sckaTKeyedHybRc` — the same with the coins of a send drawn from a
  distribution that reads the party, the leak flag and the cells.
* `sckaTSendTailR_erase`, `sckaTSendHybR_erase`, `sckaTRecvCopy_erase`, `sckaTInit_erase`,
  `sckaTCorr_erase`, `sckaTChall_erase` — each body depends only on the erased cells (the
  challenge at the outcomes whose epoch is not challenged).
* `sckaTSendHybR_succ`, `sckaTBodyHybR_succ`, `sckaTKeyedHybR_step` — the hybrids `j` and
  `j + 1` agree after erasing epoch `j`.
* `sckaTBodyHybR_chal_mono`, `sckaTKeyedHybR_chal_mono` — `Challenged` only grows;
  `sckaTBodyHybR_disj`, `sckaTKeyedHybR_run_disj` — `Exposed` and `Challenged` stay
  disjoint.
* `sckaTKeyedHybR_run_eq` — identical until the challenge of epoch `j`;
  `sckaTKeyedHybR_run_exposed`, `sckaTKeyedHybR_exposed` — the exposure lemma.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Erase

variable {Key : Type} [Inhabited Key]

/-- Recorded keys with the key of epoch `j` forgotten. -/
def eraseKeys (j : ℕ) (l : List (ℕ × Key)) : List (ℕ × Key) :=
  l.map fun x => (x.1, if x.1 = j then default else x.2)

/-- The lookup in erased keys: the lookup with the key of epoch `j` forgotten. -/
theorem lookup_eraseKeys (j t : ℕ) (l : List (ℕ × Key)) :
    (eraseKeys j l).lookup t = (l.lookup t).map fun I => if t = j then default else I := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨u, I⟩ := x
    simp only [eraseKeys, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases h : t = u
    · subst h
      simp
    · grind

/-- Erasing keys commutes with appending. -/
theorem eraseKeys_append (j : ℕ) (l l' : List (ℕ × Key)) :
    eraseKeys j (l ++ l') = eraseKeys j l ++ eraseKeys j l' := List.map_append

/-- Erased keys hold the same epochs. -/
theorem keysPrefix_eraseKeys (j n : ℕ) (l : List (ℕ × Key)) :
    keysPrefix (eraseKeys j l) n = keysPrefix l n := by
  simp only [keysPrefix, lookup_eraseKeys, Option.isSome_map]

omit [Inhabited Key] in
/-- Recording the peer's key of the epoch, when the peer has one, passes the consistency
assertion: only uniqueness of the epoch is checked. -/
theorem keysRecordOk_getD [DecidableEq Key] (own peer : List (ℕ × Key)) (t : ℕ) (I : Key) :
    keysRecordOk own peer t ((peer.lookup t).getD I) = (own.lookup t == none) := by
  unfold keysRecordOk
  cases peer.lookup t <;> simp

/-- Uniqueness of the epoch holds in erased keys exactly when it holds in the keys. -/
theorem lookup_eraseKeys_eq_none [DecidableEq Key] (j t : ℕ) (l : List (ℕ × Key)) :
    ((eraseKeys j l).lookup t == none) = (l.lookup t == none) := by
  rw [lookup_eraseKeys]
  cases l.lookup t <;> rfl

/-- Erasing twice is erasing once. -/
theorem eraseKeys_eraseKeys (j : ℕ) (l : List (ℕ × Key)) :
    eraseKeys j (eraseKeys j l) = eraseKeys j l := by
  simp only [eraseKeys, List.map_map]
  congr 1
  funext x
  simp only [Function.comp]
  split_ifs <;> rfl

/-- Recording the peer's key of the epoch in erased keys: the result depends only on the
erased keys. -/
theorem eraseKeys_record (j t : ℕ) (own peer : List (ℕ × Key)) (I : Key) :
    eraseKeys j (own ++ [(t, (peer.lookup t).getD I)]) =
      eraseKeys j (eraseKeys j own ++ [(t, ((eraseKeys j peer).lookup t).getD I)]) := by
  rw [eraseKeys_append, eraseKeys_append, eraseKeys_eraseKeys, lookup_eraseKeys]
  congr 1
  simp only [eraseKeys, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
    true_and, and_true]
  by_cases h : t = j
  · simp [h]
  · cases peer.lookup t <;> simp [h]

omit [Inhabited Key] in
/-- A lookup succeeds exactly at the recorded epochs. -/
theorem lookup_isSome_eq_mem (l : List (ℕ × Key)) (t : ℕ) :
    (l.lookup t).isSome = decide (t ∈ l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨u, I⟩ := x
    by_cases h : t = u
    · subst h
      simp
    · simp only [List.lookup_cons, List.map_cons, List.mem_cons, h, false_or]
      grind

omit [Inhabited Key] in
/-- **Known prefix depends only on the recorded epochs.** -/
theorem keysPrefix_eq_epochs (l : List (ℕ × Key)) (n : ℕ) :
    keysPrefix l n = (List.range' 1 n).all fun t => decide (t ∈ l.map Prod.fst) := by
  simp only [keysPrefix, lookup_isSome_eq_mem]

omit [Inhabited Key] in
/-- Uniqueness of an epoch depends only on the recorded epochs. -/
theorem lookup_beq_none_eq_epochs [DecidableEq Key] (l : List (ℕ × Key)) (t : ℕ) :
    (l.lookup t == none) = !decide (t ∈ l.map Prod.fst) := by
  rw [← lookup_isSome_eq_mem]
  cases l.lookup t <;> rfl

/-- Erasing keys keeps the recorded epochs. -/
@[simp] theorem eraseKeys_map_fst (j : ℕ) (l : List (ℕ × Key)) :
    (eraseKeys j l).map Prod.fst = l.map Prod.fst := by
  simp [eraseKeys, Function.comp_def]

/-- **Erasure commutes with an update** of the recorded keys of a party. -/
theorem eraseKeys_update {P : Type} [DecidableEq P] (j : ℕ) (ks : P → List (ℕ × Key)) (p : P)
    (l : List (ℕ × Key)) :
    (fun q => eraseKeys j (Function.update ks p l q)) =
      Function.update (fun q => eraseKeys j (ks q)) p (eraseKeys j l) := by
  funext q
  by_cases h : q = p
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The key of epoch `j` is forgotten: a recorded key of epoch `j` erases to the default. -/
theorem eraseKeys_single_self (j : ℕ) (I : Key) :
    eraseKeys j [(j, I)] = [(j, default)] := by
  simp [eraseKeys]

end Erase

section Relabel

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- Typed cells with the recorded keys of epoch `j` forgotten. -/
def SckaData.erase (j : ℕ) (d : SckaData St Msg Key) : SckaData St Msg Key :=
  { d with keys := fun P => eraseKeys j (d.keys P) }

/-- A typed result with the recorded keys of epoch `j` forgotten. -/
def sckaTResErase (j : ℕ) (x : SckaTRes C) : SckaTRes C := (x.1, x.2.1.erase j, x.2.2)

/-- The end of `Send-P` recording the peer's key of the epoch when the peer has one. -/
noncomputable def sckaTSendTailR (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : Co) (leak : Bool) (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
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
    | some (t, I) => sckaTRecord C P t (((d₁.keys P.other).lookup t).getD I) d₁ rest
    | none => rest d₁
  else sckaTViol C d

/-- **The end of a relabelled send depends only on the erased cells.** -/
theorem sckaTSendTailR_erase (j : ℕ) (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : Co) (leak : Bool) (d : SckaData St Msg Key) :
    (sckaTSendTailR C P so r leak d).map (sckaTResErase C j) =
      (sckaTSendTailR C P so r leak (d.erase j)).map (sckaTResErase C j) := by
  rcases so with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩ <;>
  simp only [sckaTSendTailR, sckaTRecord, sckaTViol, SckaData.erase, keysRecordOk_getD,
    lookup_beq_none_eq_epochs, keysPrefix_eq_epochs, eraseKeys_map_fst, List.map_append,
    List.map_cons, List.map_nil, Function.update_self] <;>
  split_ifs <;>
  simp only [PMF.pure_map, sckaTResErase, SckaData.erase, eraseKeys_update,
    eraseKeys_eraseKeys, eraseKeys_record]

omit [DecidableEq St] [Inhabited St] [DecidableEq Msg] [Inhabited Msg] [DecidableEq Key]
  [Fintype Key] [Nonempty Key] in
/-- Erasing twice is erasing once. -/
@[simp] theorem SckaData.erase_erase (j : ℕ) (d : SckaData St Msg Key) :
    (d.erase j).erase j = d.erase j := by
  simp only [SckaData.erase, eraseKeys_eraseKeys]

/-- **The key of epoch `j` of a relabelled send is forgotten**: the erased end of the send does
not depend on it. -/
theorem sckaTSendTailR_key_self (j : ℕ) (P : SCKAParty) (m : Msg) (ts : ℕ) (s' : St) (r : Co)
    (leak : Bool) (d : SckaData St Msg Key) (I I' : Key) :
    (sckaTSendTailR C P (some (j, I), m, ts, s') r leak d).map (sckaTResErase C j) =
      (sckaTSendTailR C P (some (j, I'), m, ts, s') r leak d).map (sckaTResErase C j) := by
  simp only [sckaTSendTailR, sckaTRecord, sckaTViol, keysRecordOk_getD,
    lookup_beq_none_eq_epochs, keysPrefix_eq_epochs, List.map_append, List.map_cons,
    List.map_nil, Function.update_self]
  split_ifs <;>
  simp only [PMF.pure_map, sckaTResErase, SckaData.erase, eraseKeys_update, eraseKeys_append,
    eraseKeys_single_self, Option.isSome_some, Option.map_some, Option.getD_some]

/-- `Send-P(rleak)` of the relabelled hybrid `i` with the coins of the send drawn from
`cn P leak d`: the key a send outputs at an epoch below `i` is uniform, and a send records the
peer's key of the epoch when the peer has one. -/
noncomputable def sckaTSendHybRc (cn : SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (i : ℕ) (P : SCKAParty) (leak : Bool) (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  (cn P leak d).bind fun r =>
    (sckaHybKey i (C.send P (d.st P) r)).bind fun so =>
      if leak then
        if (C.vuln so.2.2.2 \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P so r true
            { d with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) }
        else sckaTYield C d
      else sckaTSendTailR C P so r false d

/-- `Send-P(rleak)` of the relabelled hybrid `i`: the coins of the send are drawn from the
coin distribution of the scheme. -/
noncomputable def sckaTSendHybR (i : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  sckaTSendHybRc C (fun _ _ _ => C.coins) i P leak d

/-- The step of a relabelled hybrid send after its output: the erased result depends only on the
erased cells. -/
theorem sckaTSendHybR_step_erase (j : ℕ) (P : SCKAParty) (leak : Bool) (r : Co)
    (so : Option (ℕ × Key) × Msg × ℕ × St) (d : SckaData St Msg Key) :
    (if leak then
        if (C.vuln so.2.2.2 \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P so r true
            { d with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) }
        else sckaTYield C d
      else sckaTSendTailR C P so r false d).map (sckaTResErase C j) =
    (if leak then
        if (C.vuln so.2.2.2 \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P so r true
            { d.erase j with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) }
        else sckaTYield C (d.erase j)
      else sckaTSendTailR C P so r false (d.erase j)).map (sckaTResErase C j) := by
  cases leak
  · exact sckaTSendTailR_erase C j P so r false d
  · by_cases hc : C.vuln so.2.2.2 \ C.vuln (d.st P) ∩ d.chal = ∅
    · simp only [ite_true, hc]
      exact sckaTSendTailR_erase C j P so r true
        { d with exposed := d.exposed ∪ (C.vuln so.2.2.2 \ C.vuln (d.st P)) }
    · simp only [ite_true, hc, ite_false, sckaTYield, PMF.pure_map, sckaTResErase,
        SckaData.erase_erase]

/-- **A relabelled hybrid send depends only on the erased cells.** -/
theorem sckaTSendHybR_erase (i j : ℕ) (P : SCKAParty) (leak : Bool) (d : SckaData St Msg Key) :
    (sckaTSendHybR C i P leak d).map (sckaTResErase C j) =
      (sckaTSendHybR C i P leak (d.erase j)).map (sckaTResErase C j) := by
  simp only [sckaTSendHybR, sckaTSendHybRc, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  refine congrArg _ (funext fun so => ?_)
  exact sckaTSendHybR_step_erase C j P leak r so d

/-- The step of a relabelled hybrid send after an output of epoch `j`: the erased result does
not depend on the key. -/
theorem sckaTSendHybR_step_key_self (j : ℕ) (P : SCKAParty) (leak : Bool) (r : Co) (m : Msg)
    (ts : ℕ) (s' : St) (d : SckaData St Msg Key) (I I' : Key) :
    (if leak then
        if (C.vuln s' \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P (some (j, I), m, ts, s') r true
            { d with exposed := d.exposed ∪ (C.vuln s' \ C.vuln (d.st P)) }
        else sckaTYield C d
      else sckaTSendTailR C P (some (j, I), m, ts, s') r false d).map (sckaTResErase C j) =
    (if leak then
        if (C.vuln s' \ C.vuln (d.st P)) ∩ d.chal = ∅ then
          sckaTSendTailR C P (some (j, I'), m, ts, s') r true
            { d with exposed := d.exposed ∪ (C.vuln s' \ C.vuln (d.st P)) }
        else sckaTYield C d
      else sckaTSendTailR C P (some (j, I'), m, ts, s') r false d).map (sckaTResErase C j) := by
  cases leak
  · exact sckaTSendTailR_key_self C j P m ts s' r false d I I'
  · by_cases hc : C.vuln s' \ C.vuln (d.st P) ∩ d.chal = ∅
    · simp only [ite_true, hc]
      exact sckaTSendTailR_key_self C j P m ts s' r true _ I I'
    · simp only [ite_true, hc, ite_false]

/-- **Neighbouring relabelled hybrid sends agree after erasing epoch `j`**: the hybrids `j` and
`j + 1` differ only in the key of epoch `j`, which the erasure forgets. -/
theorem sckaTSendHybR_succ (j : ℕ) (P : SCKAParty) (leak : Bool) (d : SckaData St Msg Key) :
    (sckaTSendHybR C j P leak d).map (sckaTResErase C j) =
      (sckaTSendHybR C (j + 1) P leak d).map (sckaTResErase C j) := by
  simp only [sckaTSendHybR, sckaTSendHybRc, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  rcases C.send P (d.st P) r with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩
  · simp only [sckaHybKey]
  · rcases lt_trichotomy t j with h | rfl | h
    · simp only [sckaHybKey, h, ite_true, show t < j + 1 by omega]
    · simp only [sckaHybKey, lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, PMF.pure_bind,
        PMF.bind_map]
      symm
      rw [← PMF.bind_const (PMF.uniformFintype Key) (PMF.map (sckaTResErase C t) _)]
      refine congrArg _ (funext fun u => ?_)
      exact sckaTSendHybR_step_key_self C t P leak r m ts s' d u I
    · simp only [sckaHybKey, show ¬ t < j by omega, show ¬ t < j + 1 by omega, ite_false]

/-- **The relabelled receive depends only on the erased cells.** -/
theorem sckaTRecvCopy_erase (j : ℕ) (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    (sckaTRecvCopy C P n d).map (sckaTResErase C j) =
      (sckaTRecvCopy C P n (d.erase j)).map (sckaTResErase C j) := by
  unfold sckaTRecvCopy
  change _ = PMF.map _ (match msgAt (d.msgs P.other) n with
    | none => sckaTYield C (d.erase j)
    | some (ρ, ts) => _)
  cases msgAt (d.msgs P.other) n with
  | none => simp only [sckaTYield, PMF.pure_map, sckaTResErase, SckaData.erase_erase]
  | some p =>
    obtain ⟨ρ, ts⟩ := p
    dsimp only
    rcases hro : C.recv P (d.st P) ρ with ⟨o, tr, s'⟩
    rcases o with _ | ⟨t, I⟩ <;>
    simp only [hro, sckaTRecord, sckaTViol, SckaData.erase, keysRecordOk_getD,
      lookup_beq_none_eq_epochs, keysPrefix_eq_epochs, eraseKeys_map_fst, List.map_append,
      List.map_cons, List.map_nil, Function.update_self] <;>
    split_ifs <;>
    (try simp only [PMF.pure_map, sckaTResErase, SckaData.erase, eraseKeys_update,
      eraseKeys_eraseKeys, eraseKeys_record])

/-- The initialisation depends only on the erased cells. -/
theorem sckaTInit_erase (j : ℕ) (d : SckaData St Msg Key) :
    (sckaTInit C d).map (sckaTResErase C j) =
      (sckaTInit C (d.erase j)).map (sckaTResErase C j) := by
  simp only [sckaTInit, PMF.map_bind, PMF.pure_map, sckaTResErase, SckaData.erase,
    eraseKeys_eraseKeys]

/-- The corruption depends only on the erased cells. -/
theorem sckaTCorr_erase (j : ℕ) (P : SCKAParty) (d : SckaData St Msg Key) :
    (sckaTCorr C P d).map (sckaTResErase C j) =
      (sckaTCorr C P (d.erase j)).map (sckaTResErase C j) := by
  by_cases hc : C.vuln (d.st P) ∩ d.chal = ∅
  · simp only [sckaTCorr, SckaData.erase, hc, ite_true, PMF.pure_map, sckaTResErase,
      eraseKeys_eraseKeys]
  · simp only [sckaTCorr, SckaData.erase, hc, ite_false, sckaTYield, PMF.pure_map,
      sckaTResErase, eraseKeys_eraseKeys]

/-- A distribution none of whose outcomes maps to `w` gives `w` the probability zero. -/
theorem pmf_map_apply_eq_zero {X Y : Type} (p : PMF X) (g : X → Y) (w : Y)
    (h : ∀ x ∈ p.support, g x ≠ w) : p.map g w = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨x, hx, rfl⟩
  exact h x hx rfl

/-- Every answer of a challenge at the epoch `t` marks `t` challenged. -/
theorem sckaTChallOut_support_chal (ideal : Bool) (t : ℕ) (I : Key) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTChallOut C ideal t I d).support, y.2.1.chal = insert t d.chal := by
  intro y hy
  unfold sckaTChallOut at hy
  split_ifs at hy
  · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl

/-- **The challenge depends only on the erased cells**, at the outcomes whose epoch `j` is not
challenged: the key of epoch `j` is read only by the challenge of epoch `j`, which marks `j`
challenged. -/
theorem sckaTChall_erase (ideal : Bool) (j t : ℕ) (d : SckaData St Msg Key)
    (r : CvRet (List (Val (sckaSig C)))) (u : SckaData St Msg Key) (ev : List Unit)
    (hu : j ∉ u.chal) :
    (sckaTChall C ideal t d).map (sckaTResErase C j) (r, u, ev) =
      (sckaTChall C ideal t (d.erase j)).map (sckaTResErase C j) (r, u, ev) := by
  have hout : ∀ I (d' : SckaData St Msg Key), (sckaTChallOut C ideal t I d').map
      (sckaTResErase C j) = (sckaTChallOut C ideal t I (d'.erase j)).map (sckaTResErase C j) := by
    intro I d'
    cases ideal <;>
    simp only [sckaTChallOut, Bool.false_eq_true, ite_true, ite_false, PMF.map_bind,
      PMF.pure_map, sckaTResErase, SckaData.erase, eraseKeys_eraseKeys]
  have hzero : ∀ I (d' : SckaData St Msg Key), t = j →
      (sckaTChallOut C ideal t I d').map (sckaTResErase C j) (r, u, ev) = 0 := by
    intro I d' htj
    refine pmf_map_apply_eq_zero _ _ _ fun y hy he => hu ?_
    have := sckaTChallOut_support_chal C ideal t I d' y hy
    simp only [sckaTResErase, Prod.mk.injEq] at he
    rw [← he.2.1, ← htj]
    simp [SckaData.erase, this]
  unfold sckaTChall
  by_cases hx : t ∈ d.exposed ∨ t ∈ d.chal
  · have hx' : t ∈ (d.erase j).exposed ∨ t ∈ (d.erase j).chal := hx
    rw [ite_eq_left hx, ite_eq_left hx']
    simp only [sckaTYield, PMF.pure_map, sckaTResErase, SckaData.erase_erase]
  · have hx' : ¬(t ∈ (d.erase j).exposed ∨ t ∈ (d.erase j).chal) := hx
    rw [ite_eq_right hx, ite_eq_right hx']
    simp only [SckaData.erase, lookup_eraseKeys]
    by_cases htj : t = j
    · cases hA : (d.keys .A).lookup t <;> cases hB : (d.keys .B).lookup t <;>
        simp only [Option.map_none, Option.map_some]
      · simp only [sckaTYield, PMF.pure_map, sckaTResErase, SckaData.erase,
          eraseKeys_eraseKeys]
      all_goals rw [hzero _ _ htj, hzero _ _ htj]
    · simp only [htj, ite_false, Option.map_id']
      cases (d.keys .A).lookup t <;> cases (d.keys .B).lookup t
      · simp only [sckaTYield, PMF.pure_map, sckaTResErase, SckaData.erase,
          eraseKeys_eraseKeys]
      all_goals exact congrFun (congrArg DFunLike.coe (hout _ d)) _

/-- The bodies of the relabelled hybrid `i` with the coins of sends drawn from `cn`: sends with
the keys below `i` uniform recording the peer's key, relabelled receives. -/
noncomputable def sckaTBodyHybRc (cn : SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (i : ℕ) (ideal : Bool) : (o : SckaOrc) → sckaArg o → SckaData St Msg Key → PMF (SckaTRes C)
  | .init, _ => sckaTInit C
  | .send P, b => sckaTSendHybRc C cn i P b
  | .recv P, n => sckaTRecvCopy C P n
  | .chall, t => sckaTChall C ideal t
  | .corr P, _ => sckaTCorr C P

/-- The bodies of the relabelled hybrid `i`: sends with the keys below `i` uniform recording the
peer's key, relabelled receives. -/
noncomputable def sckaTBodyHybR (i : ℕ) (ideal : Bool) : (o : SckaOrc) → sckaArg o →
    SckaData St Msg Key → PMF (SckaTRes C) :=
  sckaTBodyHybRc C (fun _ _ _ => C.coins) i ideal

/-- **Neighbouring relabelled hybrid bodies agree after erasing epoch `j`**, from cells with
equal erasures, at the outcomes whose epoch `j` is not challenged. -/
theorem sckaTBodyHybR_succ (j : ℕ) (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d₁ d₂ : SckaData St Msg Key) (hd : d₁.erase j = d₂.erase j)
    (w : SckaTRes C) (hw : j ∉ w.2.1.chal) :
    (sckaTBodyHybR C j ideal o x d₁).map (sckaTResErase C j) w =
      (sckaTBodyHybR C (j + 1) ideal o x d₂).map (sckaTResErase C j) w := by
  rcases w with ⟨r, u, ev⟩
  rcases o with _ | P | P | _ | P
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    rw [sckaTInit_erase, hd, ← sckaTInit_erase]
  · change (sckaTSendHybR C j P x d₁).map (sckaTResErase C j) _ =
      (sckaTSendHybR C (j + 1) P x d₂).map (sckaTResErase C j) _
    grind [sckaTSendHybR_erase, sckaTSendHybR_succ]
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    grind [sckaTRecvCopy_erase]
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    rw [sckaTChall_erase C ideal j x d₁ r u ev hw, hd,
      ← sckaTChall_erase C ideal j x d₂ r u ev hw]
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    rw [sckaTCorr_erase, hd, ← sckaTCorr_erase]

/-- The end of a relabelled send leaves `Challenged`. -/
theorem sckaTSendTailR_chal (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St) (r : Co)
    (leak : Bool) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendTailR C P so r leak d).support, y.2.1.chal = d.chal := by
  intro y hy
  rcases so with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩ <;>
  simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy <;>
  split_ifs at hy <;>
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;>
  subst hy <;> rfl

/-- The relabelled receive leaves `Challenged`. -/
theorem sckaTRecvCopy_chal (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTRecvCopy C P n d).support, y.2.1.chal = d.chal := by
  intro y
  unfold sckaTRecvCopy
  cases msgAt (d.msgs P.other) n with
  | none =>
    intro hy
    simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  | some p =>
    obtain ⟨ρ, ts⟩ := p
    dsimp only
    rcases C.recv P (d.st P) ρ with ⟨o, tr, s'⟩
    intro hy
    rcases o with _ | ⟨t, I⟩ <;>
    simp only [sckaTRecord, sckaTViol] at hy <;>
    split_ifs at hy <;>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;>
    subst hy <;> rfl

/-- A challenge only adds to `Challenged`. -/
theorem sckaTChall_chal_mono (ideal : Bool) (t : ℕ) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTChall C ideal t d).support, d.chal ⊆ y.2.1.chal := by
  intro y hy
  unfold sckaTChall at hy
  split_ifs at hy
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact subset_rfl
  · revert hy
    rcases (d.keys .A).lookup t with _ | I <;> rcases (d.keys .B).lookup t with _ | I' <;>
      intro hy
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact subset_rfl
    all_goals
      rw [sckaTChallOut_support_chal C ideal t _ d y hy]
      exact Finset.subset_insert _ _

/-- **`Challenged` only grows** in the relabelled hybrid bodies. -/
theorem sckaTBodyHybR_chal_mono (i : ℕ) (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTBodyHybR C i ideal o x d).support, d.chal ⊆ y.2.1.chal := by
  intro y hy
  rcases o with _ | P | P | _ | P
  · simp only [sckaTBodyHybR, sckaTBodyHybRc, sckaTInit, PMF.support_bind, PMF.support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact subset_rfl
  · simp only [sckaTBodyHybR, sckaTBodyHybRc, sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, so, -, hy⟩ := hy
    split_ifs at hy
    · rw [sckaTSendTailR_chal C P so r true _ y hy]
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact subset_rfl
    · rw [sckaTSendTailR_chal C P so r false _ y hy]
  · rw [sckaTRecvCopy_chal C P x d y hy]
  · exact sckaTChall_chal_mono C ideal x d y hy
  · simp only [sckaTBodyHybR, sckaTBodyHybRc, sckaTCorr] at hy
    split_ifs at hy <;>
    simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy <;>
    subst hy <;> exact subset_rfl

variable (q : ℕ)

/-- **The relabelled hybrid `i` with the coins of sends drawn from `cn`** of the typed SCKA
game: the keys that sends output at the epochs below `i` are uniform, and sends and receives
record the peer's key of the epoch when the peer has one. -/
noncomputable def sckaTKeyedHybRc (cn : SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (i : ℕ) (ideal : Bool) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) where
  Key := Unit
  State := SckaTSt IK St Msg Key Co q
  keyDist := PMF.pure ()
  oracle _ s a :=
    if s.stopped || s.used a.1 a.2.1 || !s.avail q a.1 then PMF.pure ((none, []), s)
    else (sckaTBodyHybRc C cn i ideal a.1 a.2.2 s.data).map fun x =>
      ((some ⟨a.1, x.1⟩, x.2.2),
        { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
          stopped := s.stopped || x.1.isAbort
          data := x.2.1 })
  init := ⟨fun _ _ => false, false, sckaData0⟩

/-- **The relabelled hybrid `i`** of the typed SCKA game: the keys that sends output at the
epochs below `i` are uniform, and sends and receives record the peer's key of the epoch when the
peer has one. -/
noncomputable def sckaTKeyedHybR (i : ℕ) (ideal : Bool) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) :=
  sckaTKeyedHybRc C q (fun _ _ _ => C.coins) i ideal

/-- A typed state with the recorded keys of epoch `j` forgotten. -/
def SckaTSt.erase (j : ℕ) (s : SckaTSt IK St Msg Key Co q) : SckaTSt IK St Msg Key Co q :=
  { s with data := s.data.erase j }

/-- **One call of neighbouring relabelled hybrids.** From states with equal erasures, the calls
of the hybrids `j` and `j + 1`, read through the erasure, agree at every outcome whose epoch `j`
is not challenged. -/
theorem sckaTKeyedHybR_step (j : ℕ) (ideal : Bool) (s₁ s₂ : SckaTSt IK St Msg Key Co q)
    (hs : s₁.erase q j = s₂.erase q j) (a : CvCall (sckaIface IK St Msg Key Co q))
    (out : CvOut (sckaIface IK St Msg Key Co q)) (u : SckaTSt IK St Msg Key Co q)
    (hu : j ∉ u.data.chal) :
    ((sckaTKeyedHybR C q j ideal).oracle () s₁ a).map (Prod.map id (SckaTSt.erase q j))
        (out, u) =
      ((sckaTKeyedHybR C q (j + 1) ideal).oracle () s₂ a).map (Prod.map id (SckaTSt.erase q j))
        (out, u) := by
  obtain ⟨o, i, x⟩ := a
  have hu₁ : s₁.used = s₂.used := by
    have := congrArg SckaTSt.used hs
    exact this
  have hst : s₁.stopped = s₂.stopped := by
    have := congrArg SckaTSt.stopped hs
    exact this
  have hd : s₁.data.erase j = s₂.data.erase j := congrArg SckaTSt.data hs
  have hav : s₁.avail q o = s₂.avail q o := by
    cases o <;> simp [SckaTSt.avail, hu₁]
  simp only [sckaTKeyedHybR, sckaTKeyedHybRc]
  by_cases hb : (s₁.stopped || s₁.used o i || !s₁.avail q o) = true
  · have hb' : (s₂.stopped || s₂.used o i || !s₂.avail q o) = true := by
      rw [← hst, ← hu₁, ← hav]
      exact hb
    rw [ite_eq_left hb, ite_eq_left hb', PMF.pure_map, PMF.pure_map]
    simp only [Prod.map, id, hs]
  · have hb' : ¬(s₂.stopped || s₂.used o i || !s₂.avail q o) = true := by
      rw [← hst, ← hu₁, ← hav]
      exact hb
    rw [ite_eq_right hb, ite_eq_right hb', PMF.map_comp, PMF.map_comp]
    let Q : SckaTRes C → CvOut (sckaIface IK St Msg Key Co q) × SckaTSt IK St Msg Key Co q :=
      fun y => ((some ⟨o, y.1⟩, y.2.2),
        { used := Function.update s₁.used o (Function.update (s₁.used o) i true)
          stopped := s₁.stopped || y.1.isAbort
          data := y.2.1 })
    have h₁ : (Prod.map id (SckaTSt.erase q j) ∘ fun y : SckaTRes C =>
        ((some ⟨o, y.1⟩, y.2.2),
          ({ used := Function.update s₁.used o (Function.update (s₁.used o) i true)
             stopped := s₁.stopped || y.1.isAbort
             data := y.2.1 } : SckaTSt IK St Msg Key Co q))) = Q ∘ sckaTResErase C j := rfl
    have h₂ : (Prod.map id (SckaTSt.erase q j) ∘ fun y : SckaTRes C =>
        ((some ⟨o, y.1⟩, y.2.2),
          ({ used := Function.update s₂.used o (Function.update (s₂.used o) i true)
             stopped := s₂.stopped || y.1.isAbort
             data := y.2.1 } : SckaTSt IK St Msg Key Co q))) = Q ∘ sckaTResErase C j := by
      funext y
      simp only [Q, hu₁, hst]
      rfl
    erw [h₁, h₂]
    rw [← PMF.map_comp, ← PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun w => ?_
    split_ifs with hw
    · have hwu : u.data = w.2.1 := by
        simp only [Q, Prod.mk.injEq] at hw
        rw [hw.2]
      exact sckaTBodyHybR_succ C j ideal o x s₁.data s₂.data hd w (hwu ▸ hu)
    · rfl

/-- **`Challenged` only grows** along the calls of a relabelled hybrid. -/
theorem sckaTKeyedHybR_chal_mono (i : ℕ) (ideal : Bool) (s : SckaTSt IK St Msg Key Co q)
    (a : CvCall (sckaIface IK St Msg Key Co q)) :
    ∀ z ∈ ((sckaTKeyedHybR C q i ideal).oracle () s a).support, s.data.chal ⊆ z.2.data.chal := by
  intro z hz
  obtain ⟨o, k, x⟩ := a
  simp only [sckaTKeyedHybR, sckaTKeyedHybRc] at hz
  split_ifs at hz
  · rw [PMF.support_pure] at hz
    have hz' : z = ((none, []), s) := hz
    subst hz'
    exact subset_rfl
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact sckaTBodyHybR_chal_mono C i ideal o x s.data y hy

/-- **Identical until `Chall j`.** The hybrids `j` and `j + 1`, read through the erasure of the
keys of epoch `j`, give every adversary the same distribution of its output and final state at
every final state whose epoch `j` is not challenged. -/
theorem sckaTKeyedHybR_run_eq (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) (b : Bool) (u : SckaTSt IK St Msg Key Co q) (hu : j ∉ u.data.chal) :
    (OracleAdv.run ((sckaTKeyedHybR C q j ideal).oracle ()) B
        (sckaTKeyedHybR C q j ideal).init).map (Prod.map id (SckaTSt.erase q j)) (b, u) =
      (OracleAdv.run ((sckaTKeyedHybR C q (j + 1) ideal).oracle ()) B
        (sckaTKeyedHybR C q (j + 1) ideal).init).map (Prod.map id (SckaTSt.erase q j)) (b, u) := by
  have hmono : ∀ (i : ℕ) (s : SckaTSt IK St Msg Key Co q) a,
      decide (j ∈ (s.erase q j).data.chal) = true →
      ∀ z ∈ ((sckaTKeyedHybR C q i ideal).oracle () s a).support,
        decide (j ∈ (z.2.erase q j).data.chal) = true := by
    intro i s a hs z hz
    simp only [SckaTSt.erase, SckaData.erase] at hs ⊢
    exact decide_eq_true (sckaTKeyedHybR_chal_mono C q i ideal s a z hz (of_decide_eq_true hs))
  refine OracleAdv.run_map_eq_off_bad ((sckaTKeyedHybR C q j ideal).oracle ())
    ((sckaTKeyedHybR C q (j + 1) ideal).oracle ()) (SckaTSt.erase q j) (SckaTSt.erase q j)
    (fun s => decide (j ∈ s.data.chal)) (hmono j) (hmono (j + 1)) ?_ B _ _ rfl b u ?_
  · intro s₁ s₂ a hs _ r w hw
    exact sckaTKeyedHybR_step C q j ideal s₁ s₂ hs a r w (by simpa using hw)
  · simpa using hu

/-- The end of a relabelled send leaves `Exposed` and `Challenged`. -/
theorem sckaTSendTailR_exch (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St) (r : Co)
    (leak : Bool) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendTailR C P so r leak d).support,
      y.2.1.exposed = d.exposed ∧ y.2.1.chal = d.chal := by
  intro y hy
  rcases so with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩ <;>
  simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy <;>
  split_ifs at hy <;>
  simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;>
  subst hy <;> exact ⟨rfl, rfl⟩

/-- The relabelled receive leaves `Exposed` and `Challenged`. -/
theorem sckaTRecvCopy_exch (P : SCKAParty) (n : ℕ) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTRecvCopy C P n d).support, y.2.1.exposed = d.exposed ∧ y.2.1.chal = d.chal := by
  intro y
  unfold sckaTRecvCopy
  cases msgAt (d.msgs P.other) n with
  | none =>
    intro hy
    simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨ρ, ts⟩ := p
    dsimp only
    rcases C.recv P (d.st P) ρ with ⟨o, tr, s'⟩
    intro hy
    rcases o with _ | ⟨t, I⟩ <;>
    simp only [sckaTRecord, sckaTViol] at hy <;>
    split_ifs at hy <;>
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;>
    subst hy <;> exact ⟨rfl, rfl⟩

/-- A challenge keeps `Exposed` and `Challenged` disjoint. -/
theorem sckaTChall_disj (ideal : Bool) (t : ℕ) (d : SckaData St Msg Key)
    (hd : d.exposed ∩ d.chal = ∅) :
    ∀ y ∈ (sckaTChall C ideal t d).support, y.2.1.exposed ∩ y.2.1.chal = ∅ := by
  intro y hy
  simp only [sckaTChall] at hy
  split_ifs at hy with hx
  · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hd
  · have hout : ∀ I, ∀ y ∈ (sckaTChallOut C ideal t I d).support,
        y.2.1.exposed ∩ y.2.1.chal = ∅ := by
      intro I y hy
      have hex : y.2.1.exposed = d.exposed := by
        unfold sckaTChallOut at hy
        split_ifs at hy
        · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hy
          obtain ⟨_, _, rfl⟩ := hy
          rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rfl
      rw [sckaTChallOut_support_chal C ideal t I d y hy, hex,
        Finset.inter_insert_of_notMem (fun h => hx (Or.inl h)), hd]
    revert hy
    rcases (d.keys .A).lookup t with _ | I <;> rcases (d.keys .B).lookup t with _ | I' <;>
      intro hy
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hd
    all_goals exact hout _ y hy

/-- **No exposed epoch is challenged**: the relabelled hybrid bodies keep `Exposed` and
`Challenged` disjoint. -/
theorem sckaTBodyHybR_disj (i : ℕ) (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData St Msg Key) (hd : d.exposed ∩ d.chal = ∅) :
    ∀ y ∈ (sckaTBodyHybR C i ideal o x d).support, y.2.1.exposed ∩ y.2.1.chal = ∅ := by
  intro y hy
  rcases o with _ | P | P | _ | P
  · simp only [sckaTBodyHybR, sckaTBodyHybRc, sckaTInit, PMF.support_bind, PMF.support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact hd
  · simp only [sckaTBodyHybR, sckaTBodyHybRc, sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, so, -, hy⟩ := hy
    split_ifs at hy with hl hc
    · obtain ⟨he, hc'⟩ := sckaTSendTailR_exch C P so r true _ y hy
      rw [he, hc']
      rw [Finset.union_inter_distrib_right, hd, hc, Finset.empty_union]
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hd
    · obtain ⟨he, hc'⟩ := sckaTSendTailR_exch C P so r false _ y hy
      rw [he, hc']
      exact hd
  · obtain ⟨he, hc'⟩ := sckaTRecvCopy_exch C P x d y hy
    rw [he, hc']
    exact hd
  · exact sckaTChall_disj C ideal x d hd y hy
  · simp only [sckaTBodyHybR, sckaTBodyHybRc, sckaTCorr] at hy
    split_ifs at hy with hc
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      change (d.exposed ∪ C.vuln (d.st P)) ∩ d.chal = ∅
      rw [Finset.union_inter_distrib_right, hd, hc, Finset.empty_union]
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hd

/-- Every state reached by a relabelled hybrid has disjoint `Exposed` and `Challenged`. -/
theorem sckaTKeyedHybR_run_disj (i : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) :
    ∀ z ∈ (OracleAdv.run ((sckaTKeyedHybR C q i ideal).oracle ()) B
      (sckaTKeyedHybR C q i ideal).init).support, z.2.data.exposed ∩ z.2.data.chal = ∅ := by
  refine OracleAdv.run_support_inv _ (fun s : SckaTSt IK St Msg Key Co q =>
    s.data.exposed ∩ s.data.chal = ∅) ?_ B _ (Finset.empty_inter _)
  intro s a z hs hz
  obtain ⟨o, k, x⟩ := a
  simp only [sckaTKeyedHybR, sckaTKeyedHybRc] at hz
  split_ifs at hz
  · rw [PMF.support_pure] at hz
    have hz' : z = ((none, []), s) := hz
    subst hz'
    exact hs
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact sckaTBodyHybR_disj C i ideal o x s.data hs y hy

/-- **The exposure lemma, pointwise.** At every final state whose epoch `j` is exposed, the
hybrids `j` and `j + 1`, read through the erasure of the keys of epoch `j`, give every adversary
the same probability. -/
theorem sckaTKeyedHybR_run_exposed (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) (b : Bool) (u : SckaTSt IK St Msg Key Co q) (hu : j ∈ u.data.exposed) :
    (OracleAdv.run ((sckaTKeyedHybR C q j ideal).oracle ()) B
        (sckaTKeyedHybR C q j ideal).init).map (Prod.map id (SckaTSt.erase q j)) (b, u) =
      (OracleAdv.run ((sckaTKeyedHybR C q (j + 1) ideal).oracle ()) B
        (sckaTKeyedHybR C q (j + 1) ideal).init).map (Prod.map id (SckaTSt.erase q j)) (b, u) := by
  by_cases hc : j ∈ u.data.chal
  · have hzero : ∀ i, (OracleAdv.run ((sckaTKeyedHybR C q i ideal).oracle ()) B
        (sckaTKeyedHybR C q i ideal).init).map (Prod.map id (SckaTSt.erase q j)) (b, u) = 0 := by
      intro i
      refine pmf_map_apply_eq_zero _ _ _ fun z hz he => ?_
      have hd := sckaTKeyedHybR_run_disj C q i ideal B z hz
      simp only [Prod.map, id, Prod.mk.injEq] at he
      have hex : j ∈ z.2.data.exposed := by rw [← he.2] at hu; exact hu
      have hch : j ∈ z.2.data.chal := by rw [← he.2] at hc; exact hc
      have : j ∈ z.2.data.exposed ∩ z.2.data.chal := Finset.mem_inter.2 ⟨hex, hch⟩
      rw [hd] at this
      exact Finset.notMem_empty _ this
    rw [hzero, hzero]
  · exact sckaTKeyedHybR_run_eq C q j ideal B b u hc

/-- **The exposure lemma.** The hybrids `j` and `j + 1` give every adversary the same
probability of each output together with the exposure of epoch `j`. -/
theorem sckaTKeyedHybR_exposed (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) (b : Bool) :
    (OracleAdv.run ((sckaTKeyedHybR C q j ideal).oracle ()) B
        (sckaTKeyedHybR C q j ideal).init).map (fun z => (z.1, decide (j ∈ z.2.data.exposed)))
        (b, true) =
      (OracleAdv.run ((sckaTKeyedHybR C q (j + 1) ideal).oracle ()) B
        (sckaTKeyedHybR C q (j + 1) ideal).init).map
          (fun z => (z.1, decide (j ∈ z.2.data.exposed))) (b, true) := by
  have hg : (fun z : Bool × SckaTSt IK St Msg Key Co q => (z.1, decide (j ∈ z.2.data.exposed))) =
      (fun w : Bool × SckaTSt IK St Msg Key Co q => (w.1, decide (j ∈ w.2.data.exposed))) ∘
        Prod.map id (SckaTSt.erase q j) := rfl
  erw [hg, ← PMF.map_comp, ← PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun w => ?_
  split_ifs with hw
  · simp only [Prod.mk.injEq] at hw
    obtain ⟨hb, he⟩ := hw
    have hex : j ∈ w.2.data.exposed := of_decide_eq_true he.symm
    rcases w with ⟨b', u⟩
    exact sckaTKeyedHybR_run_exposed C q j ideal B b' u hex
  · rfl

end Relabel

end CatCrypt.Crypto.Messaging

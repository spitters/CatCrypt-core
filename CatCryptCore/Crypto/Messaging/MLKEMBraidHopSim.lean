/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidHop
public import CatCryptCore.Crypto.Messaging.IncrKEMCPA
public import CatCryptCore.Crypto.OracleAdversaryEager

/-!
# The single-epoch hop of the ML-KEM Braid

The relabelled hybrids `j` and `j + 1` of the typed Braid game differ in the key of epoch `j`.
Off the exposure of epoch `j`, the hybrid `j` is the Braid simulator of epoch `j` on a real
split CPA view, and the hybrid `j + 1` is the simulator on an ideal view with a uniform epoch
key; the ideal view with the key `kdf u j` sits between them.

## Main results

* `IncrKEM.progView`, `braidSim` — the incremental KEM programmed with a view of epoch `j`, and
  the Braid simulator whose states of epoch `j` run it.
* `braidRed`, `braidKdfRed` — the CPA reduction and the KDF reduction of epoch `j`: the
  adversary against the Braid simulator, outputting `true` when it does and epoch `j` is not
  exposed.
* `braidHyb_eager_kg`, `braidHyb_eager_enc`, `braidHyb_eager` — the coins of the key generation
  and of the first encapsulation of epoch `j` drawn before the run, through the coin-parametric
  hybrid `sckaTKeyedHybRc` and the eager-sampling lemma `OracleAdv.run_eager`.
* `sckaTKeyedHybR_ideal_accept` — the ideal relabelled hybrids do not depend on the index.
* `eraseSec`, `braidSimF`, `braidSend_progFull_erase`, `braidRecv_progFull_erase1`,
  `sckaTSendTailR_eraseSec`, `sckaTRecvCopy_eraseSec`, `sckaTChall_eraseSec`,
  `sckaTCorr_eraseSec` — the Braid programmed at epoch `j` reads the secrets of epoch `j` only
  through outcomes that expose epoch `j`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Coins

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]
  (C : SCKADef IK St Msg Key Co) (q : ℕ)

/-- The party and the leak flag of a send call, `none` for the other oracles. -/
def sckaSendOf : (o : SckaOrc) → sckaArg o → Option (SCKAParty × Bool)
  | .send P, b => some (P, b)
  | _, _ => none

/-- Two coin distributions that agree at the send of a call give the same oracle call of the
relabelled hybrid. -/
theorem sckaTKeyedHybRc_oracle_congr (cn cn' : SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (i : ℕ) (ideal : Bool) (s : SckaTSt IK St Msg Key Co q)
    (a : CvCall (sckaIface IK St Msg Key Co q))
    (h : (s.stopped || s.used a.1 a.2.1 || !s.avail q a.1) = false →
      ∀ P leak, sckaSendOf a.1 a.2.2 = some (P, leak) →
        cn P leak s.data = cn' P leak s.data) :
    (sckaTKeyedHybRc C q cn i ideal).oracle () s a =
      (sckaTKeyedHybRc C q cn' i ideal).oracle () s a := by
  obtain ⟨o, k, x⟩ := a
  simp only [sckaTKeyedHybRc]
  split_ifs with hb
  · rfl
  · rcases o with _ | P | P | _ | P
    all_goals try rfl
    simp only [sckaTBodyHybRc, sckaTSendHybRc, h (Bool.eq_false_of_ne_true hb) P x rfl]

/-- The end of a send aborts or moves the sender to the next state of the send output. -/
theorem sckaTSendTailR_support_abort (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : Co) (leak : Bool) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendTailR C P so r leak d).support,
      y.1.isAbort = true ∨ y.2.1.st P = so.2.2.2 := by
  intro y hy
  rcases so with ⟨_ | ⟨t, I⟩, m, ts, s'⟩
  all_goals
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy
    split_ifs at hy <;> simp_all [CvRet.isAbort]

/-- Coins drawn at a send from a mixture give the mixture of the oracle calls. -/
theorem sckaTKeyedHybRc_oracle_bind {X : Type} (ν : PMF X)
    (cn : SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (cn' : X → SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (i : ℕ) (ideal : Bool) (s : SckaTSt IK St Msg Key Co q)
    (a : CvCall (sckaIface IK St Msg Key Co q))
    (h : ∀ P leak, sckaSendOf a.1 a.2.2 = some (P, leak) →
      cn P leak s.data = ν.bind fun x => cn' x P leak s.data) :
    (sckaTKeyedHybRc C q cn i ideal).oracle () s a =
      ν.bind fun x => (sckaTKeyedHybRc C q (cn' x) i ideal).oracle () s a := by
  obtain ⟨o, k, x⟩ := a
  simp only [sckaTKeyedHybRc]
  split_ifs
  · rw [PMF.bind_const]
  · rcases o with _ | P | P | _ | P
    · exact (PMF.bind_const _ _).symm
    · simp only [sckaTBodyHybRc, sckaTSendHybRc, h P x rfl, PMF.bind_bind, PMF.map_bind]
    all_goals exact (PMF.bind_const _ _).symm

omit [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co] in
/-- The hybrid key of a send output keeps its message and next state. -/
theorem sckaHybKey_support_snd (i : ℕ) (so : Option (ℕ × Key) × Msg × ℕ × St) :
    ∀ y ∈ (sckaHybKey (Key := Key) i so).support, y.2 = so.2 := by
  intro y hy
  rcases so with ⟨_ | ⟨t, I⟩, rest⟩
  · simp_all [sckaHybKey]
  · simp only [sckaHybKey] at hy
    split_ifs at hy
    · rw [PMF.support_map] at hy
      obtain ⟨u, -, rfl⟩ := hy
      rfl
    · simp_all

/-- The end of a send leaves the state of every party unchanged, except the state of the
sender, which becomes the next state of the send output. -/
theorem sckaTSendTailR_support_st (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : Co) (leak : Bool) (d : SckaData St Msg Key) :
    ∀ y ∈ (sckaTSendTailR C P so r leak d).support, ∀ Q,
      y.2.1.st Q = d.st Q ∨ (Q = P ∧ y.2.1.st Q = so.2.2.2) := by
  intro y hy Q
  rcases so with ⟨_ | ⟨t, I⟩, m, ts, s'⟩
  all_goals
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] at hy
    split_ifs at hy <;> simp_all [Function.update_apply] <;> grind

/-- A call other than the initialisation leaves the state of every party unchanged or moves it
by one send or one receive of the scheme. -/
theorem sckaTBodyHybRc_support_st (cn : SCKAParty → Bool → SckaData St Msg Key → PMF Co)
    (i : ℕ) (ideal : Bool) (o : SckaOrc) (x : sckaArg o) (d : SckaData St Msg Key)
    (ho : o ≠ .init) :
    ∀ y ∈ (sckaTBodyHybRc C cn i ideal o x d).support, ∀ Q, y.2.1.st Q = d.st Q ∨
      (∃ r, y.2.1.st Q = (C.send Q (d.st Q) r).2.2.2) ∨
      (∃ m, y.2.1.st Q = (C.recv Q (d.st Q) m).2.2) := by
  intro y hy Q
  rcases o with _ | P | P | _ | P
  · exact absurd rfl ho
  · simp only [sckaTBodyHybRc, sckaTSendHybRc, PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, so, hso, hy⟩ := hy
    have h2 := sckaHybKey_support_snd i _ so hso
    split_ifs at hy
    · rcases sckaTSendTailR_support_st C P so r true _ y hy Q with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨r, by rw [h, h2]⟩)
    · simp_all [sckaTYield]
    · rcases sckaTSendTailR_support_st C P so r false _ y hy Q with h | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨r, by rw [h, h2]⟩)
  · simp only [sckaTBodyHybRc, sckaTRecvCopy] at hy
    have key : y.2.1.st = d.st ∨
        ∃ ρ, y.2.1.st = Function.update d.st P (C.recv P (d.st P) ρ).2.2 := by
      rcases hm : msgAt (d.msgs P.other) x with _ | ⟨ρ, ts⟩ <;> simp only [hm] at hy
      · simp_all [sckaTYield]
      · right
        refine ⟨ρ, ?_⟩
        split at hy
        · split at hy
          · simp only [sckaTRecord] at hy
            split at hy
            · split at hy
              all_goals
                simp only [sckaTViol, PMF.support_pure, Set.mem_singleton_iff] at hy
                subst hy
                rfl
            · simp only [sckaTViol, PMF.support_pure, Set.mem_singleton_iff] at hy
              subst hy
              rfl
          · split at hy
            all_goals
              simp only [sckaTViol, PMF.support_pure, Set.mem_singleton_iff] at hy
              subst hy
              rfl
        · simp only [sckaTViol, PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          rfl
    rcases key with h | ⟨ρ, h⟩
    · exact Or.inl (by rw [h])
    · by_cases hQ : Q = P
      · subst hQ
        exact Or.inr (Or.inr ⟨ρ, by rw [h, Function.update_self]⟩)
      · exact Or.inl (by rw [h, Function.update_of_ne hQ])
  · left
    have hc : ∀ I, ∀ y ∈ (sckaTChallOut C ideal x I d).support, y.2.1.st = d.st := by
      intro I y hy
      unfold sckaTChallOut at hy
      split_ifs at hy
      · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff] at hy
        obtain ⟨_, _, rfl⟩ := hy
        rfl
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
    simp only [sckaTBodyHybRc, sckaTChall] at hy
    split at hy
    · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
    · split at hy
      · rw [hc _ y hy]
      · rw [hc _ y hy]
      · simp only [sckaTYield, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
  · simp only [sckaTBodyHybRc, sckaTCorr, sckaTYield] at hy
    left
    split_ifs at hy <;> simp_all

/-- The ideal challenge depends only on the cells with the keys of epoch `j` forgotten. -/
theorem sckaTChall_erase_ideal (j t : ℕ) (d : SckaData St Msg Key) :
    (sckaTChall C true t d).map (sckaTResErase C j) =
      (sckaTChall C true t (d.erase j)).map (sckaTResErase C j) := by
  have hI : ∀ I (d' : SckaData St Msg Key),
      sckaTChallOut C true t I d' = sckaTChallOut C true t default d' := by
    intro I d'
    simp only [sckaTChallOut, ite_true]
  have hout : ∀ (d' : SckaData St Msg Key), (sckaTChallOut C true t default d').map
      (sckaTResErase C j) =
        (sckaTChallOut C true t default (d'.erase j)).map (sckaTResErase C j) := by
    intro d'
    simp only [sckaTChallOut, ite_true, PMF.map_bind, PMF.pure_map, sckaTResErase,
      SckaData.erase, eraseKeys_eraseKeys]
  unfold sckaTChall
  by_cases hx : t ∈ d.exposed ∨ t ∈ d.chal
  · have hx' : t ∈ (d.erase j).exposed ∨ t ∈ (d.erase j).chal := hx
    rw [ite_eq_left hx, ite_eq_left hx']
    simp only [sckaTYield, PMF.pure_map, sckaTResErase, SckaData.erase_erase]
  · have hx' : ¬(t ∈ (d.erase j).exposed ∨ t ∈ (d.erase j).chal) := hx
    rw [ite_eq_right hx, ite_eq_right hx']
    simp only [SckaData.erase, lookup_eraseKeys]
    cases (d.keys .A).lookup t <;> cases (d.keys .B).lookup t <;>
      simp only [Option.map_none, Option.map_some, hI]
    · simp only [sckaTYield, PMF.pure_map, sckaTResErase, SckaData.erase,
        eraseKeys_eraseKeys]
    all_goals exact hout d

/-- **Neighbouring ideal hybrid bodies agree after erasing epoch `j`**, from cells with equal
erasures. -/
theorem sckaTBodyHybR_succ_ideal (j : ℕ) (o : SckaOrc) (x : sckaArg o)
    (d₁ d₂ : SckaData St Msg Key) (hd : d₁.erase j = d₂.erase j) :
    (sckaTBodyHybR C j true o x d₁).map (sckaTResErase C j) =
      (sckaTBodyHybR C (j + 1) true o x d₂).map (sckaTResErase C j) := by
  rcases o with _ | P | P | _ | P
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    rw [sckaTInit_erase, hd, ← sckaTInit_erase]
  · change (sckaTSendHybR C j P x d₁).map (sckaTResErase C j) =
      (sckaTSendHybR C (j + 1) P x d₂).map (sckaTResErase C j)
    grind [sckaTSendHybR_erase, sckaTSendHybR_succ]
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    grind [sckaTRecvCopy_erase]
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    grind [sckaTChall_erase_ideal]
  · simp only [sckaTBodyHybR, sckaTBodyHybRc]
    rw [sckaTCorr_erase, hd, ← sckaTCorr_erase]

/-- **One call of neighbouring ideal hybrids.** From states with equal erasures, the calls of
the ideal hybrids `j` and `j + 1` agree after erasing the keys of epoch `j`. -/
theorem sckaTKeyedHybR_step_ideal (j : ℕ) (s₁ s₂ : SckaTSt IK St Msg Key Co q)
    (hs : s₁.erase q j = s₂.erase q j) (a : CvCall (sckaIface IK St Msg Key Co q)) :
    ((sckaTKeyedHybR C q j true).oracle () s₁ a).map (Prod.map id (SckaTSt.erase q j)) =
      ((sckaTKeyedHybR C q (j + 1) true).oracle () s₂ a).map
        (Prod.map id (SckaTSt.erase q j)) := by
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
    rw [← PMF.map_comp, ← PMF.map_comp]
    exact congrArg (PMF.map Q) (sckaTBodyHybR_succ_ideal C j o x s₁.data s₂.data hd)

/-- **Neighbouring ideal hybrids.** The ideal hybrids `j` and `j + 1` accept every adversary
with the same probability. -/
theorem sckaTKeyedHybR_ideal_accept_succ (j : ℕ)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) :
    (sckaTKeyedHybR C q j true).accept B = (sckaTKeyedHybR C q (j + 1) true).accept B := by
  have hrun : ∀ (b : Bool) (u : SckaTSt IK St Msg Key Co q),
      (OracleAdv.run ((sckaTKeyedHybR C q j true).oracle ()) B
          (sckaTKeyedHybR C q j true).init).map (Prod.map id (SckaTSt.erase q j)) (b, u) =
        (OracleAdv.run ((sckaTKeyedHybR C q (j + 1) true).oracle ()) B
          (sckaTKeyedHybR C q (j + 1) true).init).map (Prod.map id (SckaTSt.erase q j))
            (b, u) := by
    intro b u
    refine OracleAdv.run_map_eq_off_bad ((sckaTKeyedHybR C q j true).oracle ())
      ((sckaTKeyedHybR C q (j + 1) true).oracle ()) (SckaTSt.erase q j) (SckaTSt.erase q j)
      (fun _ => false) (fun _ _ h => absurd h Bool.false_ne_true)
      (fun _ _ h => absurd h Bool.false_ne_true) ?_ B (sckaTKeyedHybR C q j true).init
      (sckaTKeyedHybR C q (j + 1) true).init rfl b u ?_
    · intro s₁ s₂ a hs _ r w _
      exact congrFun (congrArg DFunLike.coe (sckaTKeyedHybR_step_ideal C q j s₁ s₂ hs a)) (r, w)
    · rfl
  have hmap := PMF.ext fun z : Bool × SckaTSt IK St Msg Key Co q => hrun z.1 z.2
  unfold KeyedGame.accept
  change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHybR C q j true).oracle k) B
        (sckaTKeyedHybR C q j true).init).map Prod.fst) true =
    ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHybR C q (j + 1) true).oracle k) B
        (sckaTKeyedHybR C q (j + 1) true).init).map Prod.fst) true
  rw [PMF.pure_bind, PMF.pure_bind]
  have hf : (Prod.fst : Bool × SckaTSt IK St Msg Key Co q → Bool) =
      Prod.fst ∘ Prod.map id (SckaTSt.erase q j) := rfl
  erw [hf, ← PMF.map_comp, ← PMF.map_comp, hmap]
  simp only [PMF.map_comp]
  erw [PMF.map_comp]
  rfl

/-- **The ideal hybrids.** The ideal relabelled hybrids `0` and `n` accept every adversary with
the same probability: the ideal challenge does not read the recorded keys. -/
theorem sckaTKeyedHybR_ideal_accept (n : ℕ)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q))
      Bool) :
    (sckaTKeyedHybR C q 0 true).accept B = (sckaTKeyedHybR C q n true).accept B := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ih, sckaTKeyedHybR_ideal_accept_succ]

end Coins

section Hop

open BraidState

/-- The view of epoch `j` that the hop reads: the header, the first ciphertext and the epoch
key, then the encapsulation-key vector and the second ciphertext. -/
abbrev BraidView (W Key : Type) := (W × W × Key) × (W × W)

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [Inhabited DK] [DecidableEq ES] [Inhabited ES]
  [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key] [Fintype Key]
  [Nonempty Key] [Fintype SS] [Nonempty SS]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

/-- **The incremental KEM programmed with a view and secrets.** Key generation outputs the
decapsulation key `dk` with the header and the vector of `v`; encapsulation outputs the
ciphertexts and the key of `v` with the encapsulation state `es`. Its shared secrets are keys. -/
def IncrKEM.progFull (v : BraidView W Key) (dk : DK) (es : ES) : IncrKEM KC EC DK ES Key W where
  kgCoins := K.kgCoins
  encCoins := K.encCoins
  keyGen _ := (dk, v.1.1, v.2.1)
  encaps _ _ _ := (v.1.2.1, v.2.2, v.1.2.2)
  encaps1 _ _ := (v.1.2.1, es, v.1.2.2)
  encaps2 _ _ := v.2.2
  decaps _ _ _ := v.1.2.2

/-- **The incremental KEM programmed with a view.** `progFull` with a dummy decapsulation key and
a dummy encapsulation state. -/
def IncrKEM.progView (v : BraidView W Key) : IncrKEM KC EC DK ES Key W :=
  K.progFull v default default

/-- The ML-KEM Braid whose states of epoch `j` run the incremental KEM programmed with the
view `v` and the secrets `dk` and `es`. -/
noncomputable def braidSimF (j : ℕ) (v : BraidView W Key) (dk : DK) (es : ES) :
    SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) :=
  { mlkemBraid K E kdf with
    send := fun _ s r => if s.ep = j then braidSend (K.progFull v dk es) E (fun k _ => k) s r
      else braidSend K E kdf s r
    recv := fun _ s m => if s.ep = j then braidRecv (K.progFull v dk es) E (fun k _ => k) s m
      else braidRecv K E kdf s m }

/-- **The Braid simulator of epoch `j`.** The ML-KEM Braid whose states of epoch `j` run the
incremental KEM programmed with the view `v`, the key of epoch `j` being the key of `v`. -/
noncomputable def braidSim (j : ℕ) (v : BraidView W Key) :
    SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) :=
  braidSimF K E kdf j v default default

/-- The epoch key of a split CPA view: `kdf` at epoch `j` applied to the shared secret. -/
def viewKdf (j : ℕ) (x : (W × W × SS) × (W × W)) : BraidView W Key :=
  ((x.1.1, x.1.2.1, kdf x.1.2.2 j), x.2)

/-- The view of epoch `j` with the epoch key replaced by `k`. -/
def viewSetKey (x : BraidView W Key) (k : Key) : BraidView W Key := ((x.1.1, x.1.2.1, k), x.2)

variable (q : ℕ)

/-- The probability that the adversary `B` outputs `true` and epoch `j` is not exposed, in the
hybrid `j` of the Braid simulator with the view `v`. -/
noncomputable def braidSimDist (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool)
    (v : BraidView W Key) : PMF Bool :=
  (OracleAdv.run ((sckaTKeyedHybR (braidSim K E kdf j v) q j ideal).oracle ()) B
      (sckaTKeyedHybR (braidSim K E kdf j v) q j ideal).init).map
    fun z => z.1 && !decide (j ∈ z.2.data.exposed)

/-- **The CPA reduction of epoch `j`.** On a split CPA view, the adversary `B` against the
Braid simulator of epoch `j` with that view and the epoch key derived by `kdf`; it outputs
`true` when `B` does and epoch `j` is not exposed. -/
noncomputable def braidRed (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool)
    (x : (W × W × SS) × (W × W)) : SPComp Bool :=
  liftPMF (braidSimDist K E kdf q j ideal B (viewKdf kdf j x))

/-- **The KDF reduction of epoch `j`.** On a key `k`, the adversary `B` against the Braid
simulator of epoch `j` on an ideal split CPA view with the epoch key `k`. -/
noncomputable def braidKdfRed (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool)
    (k : Key) : SPComp Bool :=
  (K.splitCPAIdeal).bind fun x => liftPMF (braidSimDist K E kdf q j ideal B
    (viewSetKey (viewKdf kdf j x) k))

/-- The probability that `B` outputs `true` and epoch `j` is not exposed in the relabelled
hybrid `i` of the Braid. -/
noncomputable def braidHybDist (i j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    PMF Bool :=
  (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle ()) B
      (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init).map
    fun z => z.1 && !decide (j ∈ z.2.data.exposed)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The real split CPA game draws its view from a probability mass function. -/
theorem splitCPAReal_eq_liftPMF :
    K.splitCPAReal = liftPMF (K.kgCoins.bind fun rk => K.encCoins.map fun r =>
      (((K.keyGen rk).2.1, (K.encaps1 (K.keyGen rk).2.1 r).1,
          (K.encaps1 (K.keyGen rk).2.1 r).2.2),
        ((K.keyGen rk).2.2,
          K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2))) := by
  simp only [IncrKEM.splitCPAReal, SPComp.monad_bind_eq, SPComp.monad_pure_eq,
    liftPMF_bind_pure, liftPMF_bind_liftPMF]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] in
/-- The ideal split CPA game draws its view from a probability mass function. -/
theorem splitCPAIdeal_eq_liftPMF :
    K.splitCPAIdeal = liftPMF (K.kgCoins.bind fun rk => K.encCoins.bind fun r =>
      (PMF.uniformFintype SS).map fun k' =>
        (((K.keyGen rk).2.1, (K.encaps1 (K.keyGen rk).2.1 r).1, k'),
          ((K.keyGen rk).2.2,
            K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2))) := by
  simp only [IncrKEM.splitCPAIdeal, SPComp.monad_bind_eq, SPComp.monad_pure_eq,
    sample_eq_liftPMF, liftPMF_bind_pure, liftPMF_bind_liftPMF]

/-- A distribution on outputs and states splits the probability of the output `true` by the
value of a predicate on the final state. -/
theorem pmf_map_fst_split {S : Type} (μ : PMF (Bool × S)) (f : S → Bool) :
    μ.map Prod.fst true = μ.map (fun z => (z.1, f z.2)) (true, true) +
      μ.map (fun z => z.1 && !f z.2) true := by
  simp only [PMF.map_apply]
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun z => ?_
  rcases z with ⟨_ | _, s⟩ <;> cases f s <;> simp

/-- Adding the same term to both sides does not increase the absolute difference. -/
theorem absDiff_add_left_le (x a c : ℝ≥0∞) : absDiff (x + a) (x + c) ≤ absDiff a c := by
  have h : ∀ a c : ℝ≥0∞, x + a - (x + c) ≤ a - c := fun a c => tsub_le_iff_right.2 (by
    calc x + a ≤ x + (a - c + c) := by gcongr; exact le_tsub_add
      _ = a - c + (x + c) := by ring)
  exact sup_le_sup (h a c) (h c a)

/-! ### The key generation of epoch `j` drawn first -/

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- A Braid state before the key generation of epoch `j`: an epoch below `j`, or the start of
epoch `j` as key generator or as encapsulator. -/
def preKG (j : ℕ) : BraidState DK ES W Ch → Bool
  | .keysUnsampled e => decide (e ≤ j)
  | .noHeaderReceived e _ => decide (e ≤ j)
  | .keysSampled e .. => decide (e < j)
  | .headerSent e .. => decide (e < j)
  | .ct1Received e .. => decide (e < j)
  | .ekSentCt1Received e .. => decide (e < j)
  | .headerReceived e .. => decide (e < j)
  | .ct1Sampled e .. => decide (e < j)
  | .ct1Acknowledged e .. => decide (e < j)
  | .ekReceivedCt1Sampled e .. => decide (e < j)
  | .ct2Sampled e .. => decide (e < j)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A send of the Braid never moves a state back before the key generation of epoch `j`. -/
theorem preKG_braidSend (j : ℕ) (s : BraidState DK ES W Ch) (r : KC × EC)
    (h : preKG DK ES W Ch j (braidSend K E kdf s r).2.2.2 = true) :
    preKG DK ES W Ch j s = true := by
  cases s <;> simp only [braidSend, preKG, decide_eq_true_eq] at h ⊢ <;> omega

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A receive of the Braid never moves a state back before the key generation of epoch `j`. -/
theorem preKG_braidRecv (j : ℕ) (s : BraidState DK ES W Ch) (m : BraidMsg Ch)
    (h : preKG DK ES W Ch j (braidRecv K E kdf s m).2.2 = true) :
    preKG DK ES W Ch j s = true := by
  rcases m with ⟨e', _ | ⟨kd, i, c⟩⟩
  · cases s <;> simp only [braidRecv, braidRecvAt] at h ⊢ <;> (try split_ifs at h) <;>
      simp only [preKG, decide_eq_true_eq] at h ⊢ <;> omega
  · cases s <;> cases kd <;>
      simp only [braidRecv, braidRecvAt, ct1Step, ackStep, ct2Step, hdrStep, ekStep] at h ⊢ <;>
      (try split_ifs at h) <;>
      simp only [preKG, decide_eq_true_eq] at h ⊢ <;> omega

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- Both parties are before the key generation of epoch `j`. -/
def preKGD (j : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : Bool :=
  preKG DK ES W Ch j (d.st .A) && preKG DK ES W Ch j (d.st .B)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- The send of `P` with leak flag `leak` is the key generation of epoch `j` that does not
yield, before the key generation of epoch `j` at both parties. -/
def trigKG (j : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : Bool :=
  (match d.st P with
    | .keysUnsampled e => decide (e = j)
    | _ => false) && preKGD DK ES W Ch j d && !(leak && decide (j ∈ d.chal))

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A send that triggers the key generation of epoch `j` starts from `keysUnsampled j`, before
the key generation at both parties, and does not yield. -/
theorem trigKG_spec {j : ℕ} {P : SCKAParty} {leak : Bool}
    {d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key}
    (h : trigKG DK ES W Ch j P leak d = true) :
    d.st P = .keysUnsampled j ∧ preKGD DK ES W Ch j d = true ∧ ¬(leak = true ∧ j ∈ d.chal) := by
  unfold trigKG at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h
    grind
  · simp at h

/-- The coins of the Braid with the key-generation coins `rk` at the key generation of
epoch `j`. -/
noncomputable def cnKG (j : ℕ) (rk : KC) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : PMF (KC × EC) :=
  if trigKG DK ES W Ch j P leak d then K.encCoins.map (rk, ·) else (mlkemBraid K E kdf).coins

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The key generation of epoch `j` drawn first.** From a state before the key generation of
epoch `j`, a run of the relabelled hybrid `i` of the Braid is the run with the coins `cnKG j rk`
for key-generation coins `rk` drawn before the run. -/
theorem braidHyb_eager_kg (i j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (hs : s.stopped = false)
    (hpre : s.used .init () = true → preKGD DK ES W Ch j s.data = true) :
    OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle ()) B s =
      K.kgCoins.bind fun rk => OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKG K E kdf j rk) i ideal).oracle ()) B s := by
  let U : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q → Prop := fun s =>
    s.stopped = false ∧ (s.used .init () = true → preKGD DK ES W Ch j s.data = true)
  let use : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q →
      CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) → Prop :=
    fun s a => (s.stopped || s.used a.1 a.2.1 || !s.avail q a.1) = false ∧
      ∃ P leak, sckaSendOf a.1 a.2.2 = some (P, leak) ∧ trigKG DK ES W Ch j P leak s.data = true
  refine OracleAdv.run_eager K.kgCoins _ _ U use ?hno ?huse ?hnext ?hpers ?hnu B s ⟨hs, hpre⟩
  case hno =>
    intro x s a hu
    refine (sckaTKeyedHybRc_oracle_congr _ q _ _ i ideal s a fun hb P leak hP => ?_)
    have ht : trigKG DK ES W Ch j P leak s.data = false :=
      Bool.eq_false_of_ne_true fun ht => hu ⟨hb, P, leak, hP, ht⟩
    simp only [cnKG, ht, Bool.false_eq_true, ite_false]
  case huse =>
    intro s a _ ⟨_, P, leak, hP, ht⟩
    refine sckaTKeyedHybRc_oracle_bind _ q K.kgCoins _ _ i ideal s a fun P' leak' hP' => ?_
    rw [hP] at hP'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hP')
    simp only [cnKG, ht, ite_true]
    rfl
  case hnext =>
    rintro x s ⟨o, k, b⟩ - ⟨hb, P, leak, hP, ht⟩ y hy ⟨hys, hpre'⟩
    rcases o with _ | P' | P' | _ | P' <;>
      simp only [sckaSendOf, reduceCtorEq, Option.some.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨hst, -, hleak⟩ := trigKG_spec ht
    simp only [sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false, PMF.support_map,
      Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [Bool.or_eq_false_iff] at hys hb
    have hused : s.used .init () = true := by simpa [SckaTSt.avail] using hb.2
    have hpz := hpre' (by dsimp only; erw [Function.update_of_ne (by grind)]; exact hused)
    have hpP : preKG DK ES W Ch j (z.2.1.st P) = true := by
      cases P <;> simp_all [preKGD]
    simp only [sckaTBodyHybRc, sckaTSendHybRc, PMF.mem_support_bind_iff] at hz
    obtain ⟨r, -, so, hso, hz⟩ := hz
    have h2 := sckaHybKey_support_snd i _ so hso
    have hso2 : preKG DK ES W Ch j so.2.2.2 = false := by
      rw [h2]
      simp [mlkemBraid, hst, braidSend, preKG]
    have hvu : (mlkemBraid K E kdf).vuln so.2.2.2 \ (mlkemBraid K E kdf).vuln (s.data.st P) =
        {j} := by
      rw [h2]
      simp [mlkemBraid, hst, braidSend, vuln]
    have htail : ∀ lk d', ∀ w ∈ (sckaTSendTailR (mlkemBraid K E kdf) P so r lk d').support,
        w = z → False := by
      intro lk d' w hw hwz
      subst hwz
      rcases sckaTSendTailR_support_abort _ P so r lk d' w hw with h | h
      · simp_all
      · rw [h] at hpP
        simp_all
    split_ifs at hz with hl hc
    · exact htail _ _ z hz rfl
    · rw [hvu] at hc
      simp_all [Finset.singleton_inter_of_notMem]
    · exact htail _ _ z hz rfl
  case hpers =>
    rintro s ⟨o, k, b⟩ hU y hy ⟨hys, hpre'⟩
    apply hU
    change y ∈ ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (fun _ _ _ => (mlkemBraid K E kdf).coins)
      i ideal).oracle () s ⟨o, k, b⟩).support at hy
    simp only [sckaTKeyedHybRc] at hy
    split_ifs at hy with hb
    · simp only [PMF.support_pure] at hy
      subst hy
      exact ⟨hys, hpre'⟩
    · simp only [PMF.support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp only [Bool.or_eq_false_iff] at hys
      refine ⟨hys.1, fun hu0 => ?_⟩
      have ho : o ≠ .init := by
        rintro rfl
        apply hb
        simp only [Bool.or_eq_true]
        exact Or.inl (Or.inr hu0)
      have hz' : preKGD DK ES W Ch j z.2.1 = true :=
        hpre' (by dsimp only; erw [Function.update_of_ne (fun h => ho h.symm)]; exact hu0)
      have hst := sckaTBodyHybRc_support_st (mlkemBraid K E kdf) _ i ideal o b s.data ho z hz
      have key : ∀ Q, preKG DK ES W Ch j (z.2.1.st Q) = true →
          preKG DK ES W Ch j (s.data.st Q) = true := by
        intro Q hQ
        rcases hst Q with h | ⟨r, h⟩ | ⟨m, h⟩
        · rwa [h] at hQ
        · rw [h] at hQ
          exact preKG_braidSend K E kdf j _ r hQ
        · rw [h] at hQ
          exact preKG_braidRecv K E kdf j _ m hQ
      simp only [preKGD, Bool.and_eq_true] at hz' ⊢
      exact ⟨key _ hz'.1, key _ hz'.2⟩
  case hnu =>
    rintro s a hU ⟨hb, P, leak, hP, ht⟩
    grind [= preKGD, = sckaSendOf, = trigKG]

/-! ### The first encapsulation of epoch `j` drawn first -/

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- A Braid state before the first encapsulation of epoch `j`: an epoch below `j`, or epoch
`j` before `encaps1` and before the first ciphertext reaches the key generator. -/
def preENC (j : ℕ) : BraidState DK ES W Ch → Bool
  | .keysUnsampled e => decide (e ≤ j)
  | .keysSampled e .. => decide (e ≤ j)
  | .headerSent e .. => decide (e ≤ j)
  | .ct1Received e .. => decide (e < j)
  | .ekSentCt1Received e .. => decide (e < j)
  | .noHeaderReceived e _ => decide (e ≤ j)
  | .headerReceived e .. => decide (e ≤ j)
  | .ct1Sampled e .. => decide (e < j)
  | .ct1Acknowledged e .. => decide (e < j)
  | .ekReceivedCt1Sampled e .. => decide (e < j)
  | .ct2Sampled e .. => decide (e < j)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A send of the Braid never moves a state back before the first encapsulation of
epoch `j`. -/
theorem preENC_braidSend (j : ℕ) (s : BraidState DK ES W Ch) (r : KC × EC)
    (h : preENC DK ES W Ch j (braidSend K E kdf s r).2.2.2 = true) :
    preENC DK ES W Ch j s = true := by
  cases s <;> simp only [braidSend, preENC, decide_eq_true_eq] at h ⊢ <;> omega

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A receive of the Braid never moves a state back before the first encapsulation of
epoch `j`. -/
theorem preENC_braidRecv (j : ℕ) (s : BraidState DK ES W Ch) (m : BraidMsg Ch)
    (h : preENC DK ES W Ch j (braidRecv K E kdf s m).2.2 = true) :
    preENC DK ES W Ch j s = true := by
  rcases m with ⟨e', _ | ⟨kd, i, c⟩⟩
  · cases s <;> simp only [braidRecv, braidRecvAt] at h ⊢ <;> (try split_ifs at h) <;>
      simp only [preENC, decide_eq_true_eq] at h ⊢ <;> omega
  · cases s <;> cases kd <;>
      simp only [braidRecv, braidRecvAt, ct1Step, ackStep, ct2Step, hdrStep, ekStep] at h ⊢ <;>
      (try split_ifs at h) <;>
      simp only [preENC, decide_eq_true_eq] at h ⊢ <;> omega

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- Both parties are before the first encapsulation of epoch `j`. -/
def preENCD (j : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : Bool :=
  preENC DK ES W Ch j (d.st .A) && preENC DK ES W Ch j (d.st .B)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- The send of `P` with leak flag `leak` is the first encapsulation of epoch `j` that does not
yield, before the first encapsulation of epoch `j` at both parties. -/
def trigENC (j : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : Bool :=
  (match d.st P with
    | .headerReceived e _ => decide (e = j)
    | _ => false) && preENCD DK ES W Ch j d && !(leak && decide (j ∈ d.chal))

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- A send that triggers the first encapsulation of epoch `j` starts from `headerReceived j`,
before the first encapsulation at both parties, and does not yield. -/
theorem trigENC_spec {j : ℕ} {P : SCKAParty} {leak : Bool}
    {d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key}
    (h : trigENC DK ES W Ch j P leak d = true) :
    (∃ hdr, d.st P = .headerReceived j hdr) ∧ preENCD DK ES W Ch j d = true ∧
      ¬(leak = true ∧ j ∈ d.chal) := by
  unfold trigENC at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h
    grind
  · simp at h

/-- The coins of the Braid with the key-generation coins `rk` at the key generation of
epoch `j` and the encapsulation coins `r` at the first encapsulation of epoch `j`. -/
noncomputable def cnKE (j : ℕ) (rk : KC) (r : EC) (P : SCKAParty) (leak : Bool)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) : PMF (KC × EC) :=
  if trigKG DK ES W Ch j P leak d then K.encCoins.map (rk, ·)
  else if trigENC DK ES W Ch j P leak d then K.kgCoins.map (·, r)
  else (mlkemBraid K E kdf).coins

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The first encapsulation of epoch `j` drawn first.** From a state before the first
encapsulation of epoch `j`, a run with the coins `cnKG j rk` is the run with the coins
`cnKE j rk r` for encapsulation coins `r` drawn before the run. -/
theorem braidHyb_eager_enc (i j : ℕ) (ideal : Bool) (rk : KC)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (hs : s.stopped = false)
    (hpre : s.used .init () = true → preENCD DK ES W Ch j s.data = true) :
    OracleAdv.run ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKG K E kdf j rk) i ideal).oracle ())
        B s =
      K.encCoins.bind fun r => OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) i ideal).oracle ()) B s := by
  let U : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q → Prop := fun s =>
    s.stopped = false ∧ (s.used .init () = true → preENCD DK ES W Ch j s.data = true)
  let use : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q →
      CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) → Prop :=
    fun s a => (s.stopped || s.used a.1 a.2.1 || !s.avail q a.1) = false ∧
      ∃ P leak, sckaSendOf a.1 a.2.2 = some (P, leak) ∧ trigENC DK ES W Ch j P leak s.data = true
  refine OracleAdv.run_eager K.encCoins _ _ U use ?hno ?huse ?hnext ?hpers ?hnu B s ⟨hs, hpre⟩
  case hno =>
    intro x s a hu
    refine (sckaTKeyedHybRc_oracle_congr _ q _ _ i ideal s a fun hb P leak hP => ?_)
    have ht : trigENC DK ES W Ch j P leak s.data = false :=
      Bool.eq_false_of_ne_true fun ht => hu ⟨hb, P, leak, hP, ht⟩
    simp only [cnKE, cnKG, ht, Bool.false_eq_true, ite_false]
  case huse =>
    intro s a _ ⟨_, P, leak, hP, ht⟩
    refine sckaTKeyedHybRc_oracle_bind _ q K.encCoins _ _ i ideal s a fun P' leak' hP' => ?_
    rw [hP] at hP'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hP')
    obtain ⟨⟨hdr, hst⟩, -, -⟩ := trigENC_spec ht
    have hk : trigKG DK ES W Ch j P leak s.data = false := by
      simp [trigKG, hst]
    simp only [cnKE, cnKG, hk, ht, Bool.false_eq_true, ite_false, ite_true]
    simp only [mlkemBraid, PMF.map]
    exact PMF.bind_comm _ _ _
  case hnext =>
    rintro x s ⟨o, k, b⟩ - ⟨hb, P, leak, hP, ht⟩ y hy ⟨hys, hpre'⟩
    rcases o with _ | P' | P' | _ | P' <;>
      simp only [sckaSendOf, reduceCtorEq, Option.some.injEq] at hP
    obtain ⟨rfl, rfl⟩ := hP
    obtain ⟨⟨hdr, hst⟩, -, hleak⟩ := trigENC_spec ht
    simp only [sckaTKeyedHybRc, hb, Bool.false_eq_true, ite_false, PMF.support_map,
      Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simp only [Bool.or_eq_false_iff] at hys hb
    have hused : s.used .init () = true := by simpa [SckaTSt.avail] using hb.2
    have hpz := hpre' (by dsimp only; erw [Function.update_of_ne (by grind)]; exact hused)
    have hpP : preENC DK ES W Ch j (z.2.1.st P) = true := by
      cases P <;> simp_all [preENCD]
    simp only [sckaTBodyHybRc, sckaTSendHybRc, PMF.mem_support_bind_iff] at hz
    obtain ⟨r, -, so, hso, hz⟩ := hz
    have h2 := sckaHybKey_support_snd i _ so hso
    have hso2 : preENC DK ES W Ch j so.2.2.2 = false := by
      rw [h2]
      simp [mlkemBraid, hst, braidSend, preENC]
    have hvu : (mlkemBraid K E kdf).vuln so.2.2.2 \ (mlkemBraid K E kdf).vuln (s.data.st P) =
        {j} := by
      rw [h2]
      simp [mlkemBraid, hst, braidSend, vuln]
    have htail : ∀ lk d', ∀ w ∈ (sckaTSendTailR (mlkemBraid K E kdf) P so r lk d').support,
        w = z → False := by
      intro lk d' w hw hwz
      subst hwz
      rcases sckaTSendTailR_support_abort _ P so r lk d' w hw with h | h
      · simp_all
      · rw [h] at hpP
        simp_all
    split_ifs at hz with hl hc
    · exact htail _ _ z hz rfl
    · rw [hvu] at hc
      simp_all [Finset.singleton_inter_of_notMem]
    · exact htail _ _ z hz rfl
  case hpers =>
    rintro s ⟨o, k, b⟩ hU y hy ⟨hys, hpre'⟩
    apply hU
    simp only [sckaTKeyedHybRc] at hy
    split_ifs at hy with hb
    · simp only [PMF.support_pure] at hy
      subst hy
      exact ⟨hys, hpre'⟩
    · simp only [PMF.support_map] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      simp only [Bool.or_eq_false_iff] at hys
      refine ⟨hys.1, fun hu0 => ?_⟩
      have ho : o ≠ .init := by
        rintro rfl
        apply hb
        simp only [Bool.or_eq_true]
        exact Or.inl (Or.inr hu0)
      have hz' : preENCD DK ES W Ch j z.2.1 = true :=
        hpre' (by dsimp only; erw [Function.update_of_ne (fun h => ho h.symm)]; exact hu0)
      have hst := sckaTBodyHybRc_support_st (mlkemBraid K E kdf) _ i ideal o b s.data ho z hz
      have key : ∀ Q, preENC DK ES W Ch j (z.2.1.st Q) = true →
          preENC DK ES W Ch j (s.data.st Q) = true := by
        intro Q hQ
        rcases hst Q with h | ⟨r, h⟩ | ⟨m, h⟩
        · rwa [h] at hQ
        · rw [h] at hQ
          exact preENC_braidSend K E kdf j _ r hQ
        · rw [h] at hQ
          exact preENC_braidRecv K E kdf j _ m hQ
      simp only [preENCD, Bool.and_eq_true] at hz' ⊢
      exact ⟨key _ hz'.1, key _ hz'.2⟩
  case hnu =>
    rintro s a hU ⟨hb, P, leak, hP, ht⟩
    grind [= preENCD, = sckaSendOf, = trigENC]

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- **The coins of epoch `j` drawn first.** A run of the relabelled hybrid `i` of the Braid
from its initial state is the run with the coins `cnKE j rk r` for key-generation coins `rk`
and encapsulation coins `r` drawn before the run. -/
theorem braidHyb_eager (i j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).oracle ()) B
        (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init =
      K.kgCoins.bind fun rk => K.encCoins.bind fun r => OracleAdv.run
        ((sckaTKeyedHybRc (mlkemBraid K E kdf) q (cnKE K E kdf j rk r) i ideal).oracle ()) B
        (sckaTKeyedHybR (mlkemBraid K E kdf) q i ideal).init := by
  exact (braidHyb_eager_kg K E kdf q i j ideal B _ rfl
    (fun h => absurd h Bool.false_ne_true)).trans (congrArg _ (funext fun rk =>
      braidHyb_eager_enc K E kdf q i j ideal rk B _ rfl (fun h => absurd h Bool.false_ne_true)))

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The split CPA view of key-generation coins `rk` and encapsulation coins `r`. -/
def cpaView (rk : KC) (r : EC) : (W × W × SS) × (W × W) :=
  (((K.keyGen rk).2.1, (K.encaps1 (K.keyGen rk).2.1 r).1, (K.encaps1 (K.keyGen rk).2.1 r).2.2),
    ((K.keyGen rk).2.2, K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2))

/-! ### The secrets of epoch `j` erased -/

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- A Braid state with the decapsulation key and the encapsulation state of epoch `j`
replaced by defaults. -/
def eraseSec (j : ℕ) : BraidState DK ES W Ch → BraidState DK ES W Ch
  | .keysSampled e dk h ekv k => .keysSampled e (if e = j then default else dk) h ekv k
  | .headerSent e dk ekv k dec => .headerSent e (if e = j then default else dk) ekv k dec
  | .ct1Received e dk ekv ct1 k => .ct1Received e (if e = j then default else dk) ekv ct1 k
  | .ekSentCt1Received e dk ekv ct1 k dec =>
    .ekSentCt1Received e (if e = j then default else dk) ekv ct1 k dec
  | .ct1Sampled e ct1 es k dec => .ct1Sampled e ct1 (if e = j then default else es) k dec
  | .ct1Acknowledged e es dec => .ct1Acknowledged e (if e = j then default else es) dec
  | .ekReceivedCt1Sampled e ct1 es k ekv =>
    .ekReceivedCt1Sampled e ct1 (if e = j then default else es) k ekv
  | s => s

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The erasure keeps the epoch. -/
theorem ep_eraseSec (j : ℕ) (s : BraidState DK ES W Ch) : ep (eraseSec DK ES W Ch j s) = ep s := by
  cases s <;> rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The erasure keeps the vulnerable epochs. -/
theorem vuln_eraseSec (j : ℕ) (s : BraidState DK ES W Ch) :
    vuln (eraseSec DK ES W Ch j s) = vuln s := by
  cases s <;> rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The erasure is the identity off epoch `j`. -/
theorem eraseSec_of_ne (j : ℕ) (s : BraidState DK ES W Ch) (h : ep s ≠ j) :
    eraseSec DK ES W Ch j s = s := by
  cases s <;> simp_all [eraseSec, ep]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Erasing twice is erasing once. -/
theorem eraseSec_eraseSec (j : ℕ) (s : BraidState DK ES W Ch) :
    eraseSec DK ES W Ch j (eraseSec DK ES W Ch j s) = eraseSec DK ES W Ch j s := by
  cases s <;> simp only [eraseSec] <;> split_ifs <;> rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- **A send of the programmed Braid of epoch `j` does not read the secrets.** From states with
equal erasures, the sends of the Braid programmed with any secrets agree after erasure, on any
coins. -/
theorem braidSend_progFull_erase (j : ℕ) (v : BraidView W Key) (dk dk' : DK) (es es' : ES)
    (s s' : BraidState DK ES W Ch) (hs : eraseSec DK ES W Ch j s = eraseSec DK ES W Ch j s')
    (hj : ep s = j) (c c' : KC × EC) :
    (fun so => (so.1, so.2.1, so.2.2.1, eraseSec DK ES W Ch j so.2.2.2))
        (braidSend (K.progFull v dk es) E (fun k _ => k) s c) =
      (fun so => (so.1, so.2.1, so.2.2.1, eraseSec DK ES W Ch j so.2.2.2))
        (braidSend (K.progFull v dk' es') E (fun k _ => k) s' c') := by
  cases s <;> cases s' <;> simp_all [eraseSec, braidSend, IncrKEM.progFull, ep]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- **A receive of the programmed Braid of epoch `j` does not read the secrets.** -/
theorem braidRecv_progFull_erase1 (j : ℕ) (v : BraidView W Key) (dk : DK) (es : ES)
    (s : BraidState DK ES W Ch) (hj : ep s = j) (m : BraidMsg Ch) :
    (fun ro => (ro.1, ro.2.1, eraseSec DK ES W Ch j ro.2.2))
        (braidRecv (K.progFull v dk es) E (fun k _ => k) s m) =
      (fun ro => (ro.1, ro.2.1, eraseSec DK ES W Ch j ro.2.2))
        (braidRecv (K.progFull v default default) E (fun k _ => k)
          (eraseSec DK ES W Ch j s) m) := by
  rcases m with ⟨e', _ | ⟨kd, i, c⟩⟩
  · cases s <;> simp only [ep] at hj <;> subst hj <;>
      simp [eraseSec, braidRecv, braidRecvAt]
  · cases s <;> simp only [ep] at hj <;> subst hj <;> cases kd <;>
      simp only [eraseSec, braidRecv, braidRecvAt, ite_true, ct1Step, ackStep, ct2Step, hdrStep,
        ekStep, IncrKEM.progFull] <;> split_ifs <;> simp

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
variable (DK ES W Ch) in
/-- Typed cells with the secrets of epoch `j` erased in both states. -/
def eraseSecD (j : ℕ) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key :=
  { d with st := fun P => eraseSec DK ES W Ch j (d.st P) }

omit [Fintype SS] [Nonempty SS] in
/-- **The end of a send reads the secrets of epoch `j` only through the erased cells.** -/
theorem sckaTSendTailR_eraseSec (j : ℕ)
    (C C' : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (so so' : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch)
    (hso : (so.1, so.2.1, so.2.2.1, eraseSec DK ES W Ch j so.2.2.2) =
      (so'.1, so'.2.1, so'.2.2.1, eraseSec DK ES W Ch j so'.2.2.2))
    (r : KC × EC) (leak : Bool) (d d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : eraseSecD DK ES W Ch j d = eraseSecD DK ES W Ch j d') :
    (sckaTSendTailR C P so r leak d).map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) =
      (sckaTSendTailR C' P so' r leak d').map
        (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) := by
  rcases so with ⟨o, m, ts, s₁⟩
  rcases so' with ⟨o', m', ts', s₁'⟩
  simp only [Prod.mk.injEq] at hso
  obtain ⟨rfl, rfl, rfl, hs⟩ := hso
  rcases d with ⟨st, tc, ks, ms, ex, ch⟩
  rcases d' with ⟨st', tc', ks', ms', ex', ch'⟩
  simp only [eraseSecD, SckaData.mk.injEq] at hd
  obtain ⟨hst, rfl, rfl, rfl, rfl, rfl⟩ := hd
  have key : (fun Q => eraseSec DK ES W Ch j (if Q = P then s₁ else st Q)) =
      fun Q => eraseSec DK ES W Ch j (if Q = P then s₁' else st' Q) := by
    funext Q
    split_ifs
    · exact hs
    · exact congrFun hst Q
  rcases o with _ | ⟨t, I⟩ <;>
    simp only [sckaTSendTailR, sckaTRecord, sckaTViol] <;> split_ifs <;>
    simp only [PMF.pure_map, eraseSecD, Function.update_apply] <;>
    first
      | rw [hst]
      | rw [key]
  all_goals rfl

omit [Fintype SS] [Nonempty SS] in
/-- **A relabelled receive reads the secrets of epoch `j` only through the erased cells**, when
the receives of the two schemes agree after erasure. -/
theorem sckaTRecvCopy_eraseSec (j : ℕ)
    (C C' : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (n : ℕ) (d d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : eraseSecD DK ES W Ch j d = eraseSecD DK ES W Ch j d')
    (hr : ∀ ρ, (fun ro => (ro.1, ro.2.1, eraseSec DK ES W Ch j ro.2.2)) (C.recv P (d.st P) ρ) =
      (fun ro => (ro.1, ro.2.1, eraseSec DK ES W Ch j ro.2.2)) (C'.recv P (d'.st P) ρ)) :
    (sckaTRecvCopy C P n d).map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) =
      (sckaTRecvCopy C' P n d').map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) := by
  rcases d with ⟨st, tc, ks, ms, ex, ch⟩
  rcases d' with ⟨st', tc', ks', ms', ex', ch'⟩
  simp only [eraseSecD, SckaData.mk.injEq] at hd
  obtain ⟨hst, rfl, rfl, rfl, rfl, rfl⟩ := hd
  simp only [sckaTRecvCopy]
  dsimp only at hr ⊢
  rcases msgAt (ms P.other) n with _ | ⟨ρ, ts⟩
  · simp only [sckaTYield, PMF.pure_map, eraseSecD, hst]
    rfl
  · have h := hr ρ
    obtain ⟨⟨o, t, s₁⟩, hro⟩ : ∃ ro, C.recv P (st P) ρ = ro := ⟨_, rfl⟩
    obtain ⟨⟨o', t', s₁'⟩, hro'⟩ : ∃ ro, C'.recv P (st' P) ρ = ro := ⟨_, rfl⟩
    rw [hro, hro'] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    simp only [hro, hro']
    have key : (fun Q => eraseSec DK ES W Ch j (Function.update st P s₁ Q)) =
        fun Q => eraseSec DK ES W Ch j (Function.update st' P s₁' Q) := by
      funext Q
      simp only [Function.update_apply]
      split_ifs
      · exact h3
      · exact congrFun hst Q
    rcases o with _ | ⟨u, I⟩ <;>
      simp only [sckaTRecord, sckaTViol] <;> split_ifs <;>
      simp only [PMF.pure_map, eraseSecD] <;> rw [key] <;> rfl

omit [Fintype SS] [Nonempty SS] in
/-- The challenge reads no state. -/
theorem sckaTChall_eraseSec (j : ℕ)
    (C C' : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (ideal : Bool)
    (t : ℕ) (d d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : eraseSecD DK ES W Ch j d = eraseSecD DK ES W Ch j d') :
    (sckaTChall C ideal t d).map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) =
      (sckaTChall C' ideal t d').map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) := by
  rcases d with ⟨st, tc, ks, ms, ex, ch⟩
  rcases d' with ⟨st', tc', ks', ms', ex', ch'⟩
  simp only [eraseSecD, SckaData.mk.injEq] at hd
  obtain ⟨hst, rfl, rfl, rfl, rfl, rfl⟩ := hd
  simp only [sckaTChall]
  split_ifs
  · simp only [sckaTYield, PMF.pure_map, eraseSecD, hst]
    rfl
  · cases (ks .A).lookup t <;> cases (ks .B).lookup t <;>
      simp only [sckaTChallOut, sckaTYield, PMF.pure_map, eraseSecD, hst]
    · rfl
    all_goals split_ifs <;> simp only [PMF.map_bind, PMF.pure_map, hst] <;> rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- The erasure is the identity on a state where epoch `j` is not vulnerable. -/
theorem eraseSec_of_notMem_vuln (j : ℕ) (s : BraidState DK ES W Ch) (h : j ∉ vuln s) :
    eraseSec DK ES W Ch j s = s := by
  cases s <;> simp_all [eraseSec, vuln, eq_comm]

omit [Fintype SS] [Nonempty SS] in
/-- A corruption reads the secrets of epoch `j` only when it exposes epoch `j`. -/
theorem sckaTCorr_eraseSec (j : ℕ)
    (C C' : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC))
    (hv : C.vuln = vuln) (hv' : C'.vuln = vuln) (P : SCKAParty)
    (d d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hd : eraseSecD DK ES W Ch j d = eraseSecD DK ES W Ch j d') (w : SckaTRes C)
    (hw : j ∉ w.2.1.exposed) :
    (sckaTCorr C P d).map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) w =
      (sckaTCorr C' P d').map (fun x => (x.1, eraseSecD DK ES W Ch j x.2.1, x.2.2)) w := by
  rcases d with ⟨st, tc, ks, ms, ex, ch⟩
  rcases d' with ⟨st', tc', ks', ms', ex', ch'⟩
  simp only [eraseSecD, SckaData.mk.injEq] at hd
  obtain ⟨hst, rfl, rfl, rfl, rfl, rfl⟩ := hd
  have hP : eraseSec DK ES W Ch j (st P) = eraseSec DK ES W Ch j (st' P) := congrFun hst P
  have hvv : vuln (st P) = vuln (st' P) := by
    rw [← vuln_eraseSec j (st P), hP, vuln_eraseSec]
  simp only [sckaTCorr, hv, hv', ← hvv]
  by_cases hj : j ∈ vuln (st P)
  · split_ifs
    · simp only [PMF.pure_map, PMF.pure_apply, eraseSecD]
      (open CatCryptGrind in grind +suggestions)
    · simp only [sckaTYield, PMF.pure_map, eraseSecD, hst]
      rfl
  · have he : st P = st' P := by
      rw [← eraseSec_of_notMem_vuln j (st P) hj, hP,
        eraseSec_of_notMem_vuln j (st' P) (hvv ▸ hj)]
    split_ifs <;> simp only [sckaTYield, PMF.pure_map, he, eraseSecD, hst] <;> rfl

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [Inhabited DK] [DecidableEq ES] [Inhabited ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype SS] [Nonempty SS] in
/-- A continuation of the hybrid key reads only the key output and the rest of its send
output. -/
theorem sckaHybKey_bind_congr {β : Type} (i : ℕ)
    (so so' : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch) (h1 : so.1 = so'.1)
    (F F' : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch → PMF β)
    (hF : ∀ o, F (o, so.2) = F' (o, so'.2)) :
    (sckaHybKey i so).bind F = (sckaHybKey i so').bind F' := by
  rcases so with ⟨o, rest⟩
  rcases so' with ⟨o', rest'⟩
  simp only at h1
  subst h1
  rcases o with _ | ⟨t, I⟩
  · simp only [sckaHybKey, PMF.pure_bind]
    exact hF none
  · simp only [sckaHybKey]
    split_ifs
    · simp only [PMF.bind_map, Function.comp_def]
      exact congrArg _ (funext fun u => hF (some (t, u)))
    · simp only [PMF.pure_bind]
      exact hF _

omit [Inhabited DK] [Inhabited ES] [Fintype SS] [Nonempty SS] in
/-- The end of a send without leakage does not read its coins. -/
theorem sckaTSendTailR_coins_false
    (C : SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC)) (P : SCKAParty)
    (so : Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch) (c c' : KC × EC)
    (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    sckaTSendTailR C P so c false d = sckaTSendTailR C P so c' false d := by
  simp only [sckaTSendTailR, Bool.false_eq_true, ite_false]

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype SS] [Nonempty SS] in
/-- Erased cells with equal erasures stay equal after a change of `Exposed`. -/
theorem eraseSecD_with_exposed (j : ℕ) (d d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (X : Finset ℕ) (h : eraseSecD DK ES W Ch j d = eraseSecD DK ES W Ch j d') :
    eraseSecD DK ES W Ch j { d with exposed := X } =
      eraseSecD DK ES W Ch j { d' with exposed := X } := by
  rcases d
  rcases d'
  simp_all [eraseSecD]

/-- The ideal CPA game through the reduction is the KDF game on the key `kdf u j` for a
uniform shared secret `u`. -/
theorem braidRed_ideal_eq (j : ℕ) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    prTrue (K.splitCPAIdeal.bind (braidRed K E kdf q j ideal B)) Heap.empty =
      prTrue ((liftPMF ((PMF.uniformFintype SS).map fun u => kdf u j)).bind
        (braidKdfRed K E kdf q j ideal B)) Heap.empty := by
  unfold braidRed braidKdfRed
  simp only [splitCPAIdeal_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF]
  generalize braidSimDist K E kdf q j ideal B = F
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, viewKdf, viewSetKey,
    PMF.bind_const]
  rw [PMF.bind_comm (PMF.uniformFintype SS)]
  refine congrArg (fun f => PMF.bind _ f true) (funext fun a => ?_)
  rw [PMF.bind_comm]

end Hop

end CatCrypt.Crypto.Messaging

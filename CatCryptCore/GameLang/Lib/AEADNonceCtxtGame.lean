/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.OracleIntCtxt
public import CatCryptCore.Crypto.HPKE.BaseCCA
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag

/-!
# The ciphertext-integrity games of a nonce-based AEAD

The keyed games of one key of a nonce-based AEAD `E` (`OTAEAD`) with a corruption oracle. The
adversary encrypts at a nonce `n` with associated data `ad` (a repeated nonce is refused),
decrypts, and corrupts the key. On the ideal side a decryption before corruption answers the
logged message of the ciphertext, and `none` at an unlogged ciphertext. Both sides agree until a
decryption before corruption that succeeds at an unlogged ciphertext. The reduction `ctxtRed`
forwards the encryptions at unused nonces and the decryptions to the INT-CTXT game of the
encryption scheme `ctxtSEnc E`, and the advantage between the games is at most its INT-CTXT
advantage (`ctxt_adv_le`), under correctness of `E`.

## Main results

* `CtxtQ`, `CtxtA`, `CtxtSt`, `ctxtDecAns`, `ctxtOracle`, `ctxtGame` — the queries, the answers,
  the state, the answer of a decryption, the oracle and the keyed games.
* `ctxtSEnc`, `ctxtForward`, `ctxtRed` — the encryption scheme, the forwarding and the reduction.
* `ctxt_adv_le` — the advantage between the games is at most the INT-CTXT advantage of the
  reduction.
* `ctxtDecAns_corrupted` — after corruption the ideal decryption is the decryption.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AEAD.NonceCtxt

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA
open CatCrypt.Crypto.Constructions.ECBCPRF (toOuterMeasure_flag_eq toOuterMeasure_le_add_flag)
open scoped ENNReal

/-- The queries of the games: an encryption at a nonce with associated data, a decryption, and
the corruption of the key. -/
inductive CtxtQ (Nn AD M CT : Type)
  /-- `enc(n, ad, m)`. -/
  | enc (n : Nn) (ad : AD) (m : M)
  /-- `dec(n, ad, c)`. -/
  | dec (n : Nn) (ad : AD) (c : CT)
  /-- `corrupt()`. -/
  | corrupt

/-- The answers of the games: a ciphertext (`none` at a repeated nonce), a decryption, and the
key. -/
inductive CtxtA (K M CT : Type)
  /-- A ciphertext. -/
  | ct (c : Option CT)
  /-- A decryption. -/
  | msg (m : Option M)
  /-- The key. -/
  | key (k : K)

/-- The state of the games: the log of the encryptions with their answers, and the corruption
flag. -/
abbrev CtxtSt (Nn AD M CT : Type) := List (((Nn × AD) × CT) × M) × Bool

variable {K Nn AD M CT : Type} [DecidableEq Nn] [DecidableEq AD] [DecidableEq CT]

/-- Whether the nonce `n` occurs in the log. -/
def nonceUsed (log : List (((Nn × AD) × CT) × M)) (n : Nn) : Bool :=
  decide (n ∈ log.map fun e => e.1.1.1)

/-- The answer of a decryption: the decryption, except on the ideal side before corruption, where
it is the logged message of the ciphertext. -/
def ctxtDecAns (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) (k : K) (s : CtxtSt Nn AD M CT)
    (n : Nn) (ad : AD) (c : CT) : Option M :=
  if ideal && !s.2 then s.1.lookup ((n, ad), c) else E.dec k (n, ad) c

/-- The oracle of the games at the key `k`. -/
noncomputable def ctxtOracle (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) (k : K)
    (s : CtxtSt Nn AD M CT) : CtxtQ Nn AD M CT → PMF (CtxtA K M CT × CtxtSt Nn AD M CT)
  | .enc n ad m => PMF.pure (if nonceUsed s.1 n then (.ct none, s) else
      (.ct (some (E.enc k (n, ad) m)), (((n, ad), E.enc k (n, ad) m), m) :: s.1, s.2))
  | .dec n ad c => PMF.pure (.msg (ctxtDecAns E ideal k s n ad c), s)
  | .corrupt => PMF.pure (.key k, (s.1, true))

/-- **The keyed games**: a uniform key, the empty log and the flag cleared. -/
noncomputable def ctxtGame [Fintype K] [Nonempty K] (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) :
    KeyedGame (CtxtQ Nn AD M CT) (CtxtA K M CT) where
  Key := K
  State := CtxtSt Nn AD M CT
  keyDist := PMF.uniformFintype K
  oracle := ctxtOracle E ideal
  init := ([], false)

/-- The encryption scheme of the INT-CTXT game: the nonce and the associated data are the
header, and a ciphertext carries its header. -/
def ctxtSEnc (E : OTAEAD K (Nn × AD) M CT) :
    SEncScheme K Unit ((Nn × AD) × M) ((Nn × AD) × CT) where
  enc k _ x := (x.1, E.enc k x.1 x.2)
  dec k x := (E.dec k x.1 x.2).map fun m => (x.1, m)

/-- The forwarding of an adversary of the games to the INT-CTXT game, with the list of the
nonces used: an encryption at a used nonce is answered `none`, the other encryptions and the
decryptions are forwarded, and a corruption stops with `false`. -/
def ctxtForward : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool → List Nn →
    OracleAdv (IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × CT))
      (IcAns ((Nn × AD) × M) ((Nn × AD) × CT)) Bool
  | .ret b, _ => .ret b
  | .rand p f, ns => .rand p fun x => ctxtForward (f x) ns
  | .query (.enc n ad m) f, ns =>
    if n ∈ ns then ctxtForward (f (.ct none)) ns
    else .query (.enc () () ((n, ad), m)) fun
      | .inl c => ctxtForward (f (.ct (some c.2))) (n :: ns)
      | .inr _ => .ret false
  | .query (.dec n ad c) f, ns => .query (.dec () ((n, ad), c)) fun
      | .inr r => ctxtForward (f (.msg (r.map Prod.snd))) ns
      | .inl _ => .ret false
  | .query .corrupt _, _ => .ret false

/-- **The reduction**: the forwarding of `B` from the empty list of nonces. -/
def ctxtRed (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    OracleAdv (IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × CT))
      (IcAns ((Nn × AD) × M) ((Nn × AD) × CT)) Bool :=
  ctxtForward B []

section UpToBad

open Classical in
/-- The bad event of a query: a decryption before corruption whose real answer differs from the
logged message. -/
noncomputable def ctxtBad (E : OTAEAD K (Nn × AD) M CT) (k : K) (s : CtxtSt Nn AD M CT) :
    CtxtQ Nn AD M CT → Bool
  | .dec n ad c => !s.2 && decide (s.1.lookup ((n, ad), c) ≠ E.dec k (n, ad) c)
  | _ => false

/-- The oracle of the games with a flag set at the bad event. -/
noncomputable def ctxtFlagOracle (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) (k : K)
    (s : CtxtSt Nn AD M CT × Bool) (d : CtxtQ Nn AD M CT) :
    PMF (CtxtA K M CT × (CtxtSt Nn AD M CT × Bool)) :=
  (ctxtOracle E ideal k s.1 d).map fun x => (x.1, (x.2, s.2 || ctxtBad E k s.1 d))

variable (E : OTAEAD K (Nn × AD) M CT)

/-- Without the bad event, the real and the ideal oracles agree. -/
theorem ctxtOracle_eq_of_bad_false (k : K) (t : CtxtSt Nn AD M CT) (d : CtxtQ Nn AD M CT)
    (h : ctxtBad E k t d = false) : ctxtOracle E false k t d = ctxtOracle E true k t d := by
  cases d with
  | dec n ad c =>
    obtain ⟨l, b⟩ := t
    cases b <;> simp_all [ctxtBad, ctxtOracle, ctxtDecAns]
  | _ => rfl

/-- The flag stays set. -/
theorem ctxtFlagOracle_true_false (ideal : Bool) (k : K) (t : CtxtSt Nn AD M CT)
    (d : CtxtQ Nn AD M CT) (a : CtxtA K M CT) (t' : CtxtSt Nn AD M CT) :
    ctxtFlagOracle E ideal k (t, true) d (a, (t', false)) = 0 := by
  simp [ctxtFlagOracle, PMF.map_apply]

/-- The flagged real and ideal oracles agree on every transition that leaves the flag clear. -/
theorem ctxtFlagOracle_false_eq (k : K) (s : CtxtSt Nn AD M CT × Bool) (d : CtxtQ Nn AD M CT)
    (a : CtxtA K M CT) (t' : CtxtSt Nn AD M CT) :
    ctxtFlagOracle E false k s d (a, (t', false)) =
      ctxtFlagOracle E true k s d (a, (t', false)) := by
  by_cases hb : (s.2 || ctxtBad E k s.1 d) = true
  · simp [ctxtFlagOracle, PMF.map_apply, hb]
  · have hb' : ctxtBad E k s.1 d = false := by grind
    simp only [ctxtFlagOracle, ctxtOracle_eq_of_bad_false E k s.1 d hb']

/-- A game accepts as the flagged oracle accepts. -/
theorem accept_ctxtGame [Fintype K] [Nonempty K] (ideal : Bool)
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    (ctxtGame E ideal).accept B =
      (((PMF.uniformFintype K).bind fun k =>
        OracleAdv.run (ctxtFlagOracle E ideal k) B (([], false), false)).map Prod.fst) true := by
  simp only [KeyedGame.accept, ctxtGame, PMF.map_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun k => ?_))
  rw [← OracleAdv.run_map_state (ctxtFlagOracle E ideal k) (ctxtOracle E ideal k) Prod.fst ?_ B
    (([], false), false), PMF.map_comp]
  · rfl
  · intro s d
    rw [ctxtFlagOracle, PMF.map_comp]
    exact (congrArg (fun g => PMF.map g _) (funext fun x => rfl)).trans (PMF.map_id _)

/-- **The games agree until the bad event.** -/
theorem ctxt_adv_le_bad [Fintype K] [Nonempty K]
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    KeyedGame.advantage (ctxtGame E false) (ctxtGame E true) B ≤
      (((PMF.uniformFintype K).bind fun k =>
        OracleAdv.run (ctxtFlagOracle E false k) B (([], false), false)).map
          fun z => z.2.2) true := by
  rw [KeyedGame.advantage, accept_ctxtGame, accept_ctxtGame]
  set p₁ := (PMF.uniformFintype K).bind fun k =>
    OracleAdv.run (ctxtFlagOracle E false k) B (([], false), false)
  set p₂ := (PMF.uniformFintype K).bind fun k =>
    OracleAdv.run (ctxtFlagOracle E true k) B (([], false), false)
  have h : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := by
    intro a t
    simp only [p₁, p₂, PMF.bind_apply]
    refine tsum_congr fun k => congrArg _ ?_
    exact OracleAdv.run_apply_flag_false_eq _ _
      (ctxtFlagOracle_true_false E false k) (ctxtFlagOracle_true_false E true k)
      (ctxtFlagOracle_false_eq E k) B _ a t
  have e : ∀ p : PMF (Bool × (CtxtSt Nn AD M CT × Bool)),
      p.map Prod.fst true = p.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := fun p => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hF : p₁.map (fun x => x.2.2) true = p₁.toOuterMeasure {x | x.2.2 = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [e, e, hF]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · rw [toOuterMeasure_flag_eq p₁ p₂ h]
    exact toOuterMeasure_le_add_flag p₁ p₂ h _
  · exact toOuterMeasure_le_add_flag p₂ p₁ (fun a t => (h a t).symm) _

/-- After corruption the flag is never set. -/
theorem ctxtFlag_corrupted (ideal : Bool) (k : K)
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool)
    (log : List (((Nn × AD) × CT) × M)) :
    ((OracleAdv.run (ctxtFlagOracle E ideal k) B ((log, true), false)).map
      fun z => z.2.2) true = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨z, hz, hzt⟩
  have := OracleAdv.run_support_inv (ctxtFlagOracle E ideal k)
    (fun s => s.1.2 = true ∧ s.2 = false) ?_ B ((log, true), false) ⟨rfl, rfl⟩ z hz
  · grind
  · rintro ⟨⟨l, c⟩, b⟩ d x ⟨hc, hb⟩ hx
    simp only at hc hb
    subst hc hb
    cases d <;> simp_all [ctxtFlagOracle, ctxtOracle, ctxtBad]
    grind

/-- The INT-CTXT oracle of the single key `k`. -/
noncomputable abbrev ctxtIc (k : K) :=
  icOracle (ctxtSEnc E) (fun _ : Unit => k) (fun _ : Unit => ())

omit [DecidableEq Nn] [DecidableEq AD] [DecidableEq CT] in
/-- Once the flag of the INT-CTXT oracle is set it stays set. -/
theorem ctxtIc_flag_true (k : K)
    (B : OracleAdv (IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × CT))
      (IcAns ((Nn × AD) × M) ((Nn × AD) × CT)) Bool)
    (L : List (Unit × ((Nn × AD) × CT))) :
    ((OracleAdv.run (ctxtIc E k) B (L, true)).map fun z => z.2.2) true = 1 := by
  have hinv := OracleAdv.run_support_inv (ctxtIc E k) (fun s => s.2 = true) ?_ B (L, true) rfl
  · rw [PMF.apply_eq_one_iff]
    ext b
    rw [PMF.support_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hinv z hz
    · rintro rfl
      obtain ⟨z, hz⟩ := (OracleAdv.run (ctxtIc E k) B (L, true)).support_nonempty
      exact ⟨z, hz, hinv z hz⟩
  · rintro ⟨l, c⟩ d x hc hx
    simp only at hc
    subst hc
    cases d <;> simp_all [ctxtIc, icOracle, icStep]

/-- At a decryption whose real answer differs from the logged message, the ciphertext is not
among the encryptions of the INT-CTXT log and decrypts. -/
theorem ctxt_lookup_key (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m) (k : K)
    (log : List (((Nn × AD) × CT) × M)) (hinv : ∀ e ∈ log, e.1.2 = E.enc k e.1.1 e.2)
    (n : Nn) (ad : AD) (c : CT) (h : log.lookup ((n, ad), c) ≠ E.dec k (n, ad) c) :
    (((), ((n, ad), c)) ∉ log.map (fun e => ((), e.1))) ∧ (E.dec k (n, ad) c).isSome = true := by
  rcases hl : log.lookup ((n, ad), c) with _ | m
  · have hl' := List.lookup_eq_none_iff.mp hl
    refine ⟨?_, ?_⟩
    · simp only [List.mem_map, not_exists, not_and]
      intro p hp hpe
      have := hl' p hp
      simp_all
    · cases hd : E.dec k (n, ad) c with
      | none => exact absurd (hl.trans hd.symm) h
      | some _ => rfl
  · obtain ⟨l₁, l₂, hlog, -⟩ := List.lookup_eq_some_iff.mp hl
    have he := hinv (((n, ad), c), m) (by simp [hlog])
    exact absurd (by rw [hl]; simp only at he; rw [he, hc]) h

/-- **The bad event is a forgery.** -/
theorem ctxt_bad_le_forgery (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m) (k : K) :
    ∀ (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool)
      (log : List (((Nn × AD) × CT) × M)) (b : Bool),
      (∀ e ∈ log, e.1.2 = E.enc k e.1.1 e.2) →
      ((OracleAdv.run (ctxtFlagOracle E false k) B ((log, false), false)).map
          fun z => z.2.2) true ≤
        ((OracleAdv.run (ctxtIc E k) (ctxtForward B (log.map fun e => e.1.1.1))
          (log.map (fun e => ((), e.1)), b)).map fun z => z.2.2) true := by
  intro B
  induction B with
  | ret a => intro log b _; simp [PMF.pure_map]
  | rand p f ih =>
    intro log b hinv
    simp only [ctxtForward, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact tsum_le_tsum fun x => by gcongr; exact ih x log b hinv
  | query d f ih =>
    intro log b hinv
    cases d with
    | enc n ad m =>
      by_cases hn : n ∈ log.map (fun e => e.1.1.1)
      · simp only [ctxtForward, hn, ite_true, OracleAdv.run_query, ctxtFlagOracle, ctxtOracle,
          ctxtBad, nonceUsed, decide_true, PMF.pure_map, PMF.pure_bind, Bool.or_false]
        exact ih _ log b hinv
      · simp only [ctxtForward, hn, ite_false, OracleAdv.run_query, ctxtFlagOracle, ctxtOracle,
          ctxtBad, nonceUsed, decide_false, PMF.pure_map, PMF.pure_bind, Bool.or_false, ctxtIc,
          icOracle, icStep, ctxtSEnc, Bool.false_eq_true]
        refine ih _ ((((n, ad), E.enc k (n, ad) m), m) :: log) b ?_
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rfl
        · exact hinv e he
    | dec n ad c =>
      by_cases hbad : log.lookup ((n, ad), c) = E.dec k (n, ad) c
      · simp only [ctxtForward, OracleAdv.run_query, ctxtFlagOracle, ctxtOracle, ctxtBad,
          ctxtDecAns, ctxtIc, icOracle, icStep, ctxtSEnc, PMF.pure_map, PMF.pure_bind,
          Bool.or_false, hbad, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true,
          Option.map_map, Function.comp_def, Option.map_id']
        exact ih _ log _ hinv
      · obtain ⟨h1, h2⟩ := ctxt_lookup_key E hc k log hinv n ad c hbad
        refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
        simp only [ctxtForward, OracleAdv.run_query, ctxtIc, icOracle, icStep, ctxtSEnc,
          PMF.pure_bind, Option.isSome_map, h1, h2, not_false_eq_true, decide_true,
          Bool.and_self, Bool.or_true]
        exact (ctxtIc_flag_true E k _ _).symm
    | corrupt =>
      simp only [ctxtForward, OracleAdv.run_query, ctxtFlagOracle, ctxtOracle, ctxtBad,
        PMF.pure_map, PMF.pure_bind, Bool.or_false]
      rw [ctxtFlag_corrupted]
      exact bot_le

end UpToBad

/-- **The ciphertext-integrity bound.** For every adversary `B`, the advantage between the games
is at most the INT-CTXT advantage of the reduction. -/
theorem ctxt_adv_le [Fintype K] [Nonempty K] (E : OTAEAD K (Nn × AD) M CT)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    KeyedGame.advantage (ctxtGame E false) (ctxtGame E true) B ≤
      IntCtxt_Advantage (ctxtSEnc E) (ctxtRed B) := by
  refine (ctxt_adv_le_bad E B).trans ?_
  have hρ : PMF.uniformFintype (Unit → Unit) = PMF.pure (fun _ => ()) := by
    ext f
    simp [PMF.uniformFintype_apply, PMF.pure_apply, Subsingleton.elim f (fun _ => ())]
  have hκ : PMF.uniformFintype (Unit → K) = (PMF.uniformFintype K).map (fun k _ => k) :=
    (PMF.uniformFintype_map_equiv (Equiv.funUnique Unit K).symm).symm
  unfold IntCtxt_Advantage
  rw [hκ, hρ, PMF.bind_map]
  simp only [PMF.pure_bind]
  rw [PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun k => by
    gcongr
    exact ctxt_bad_le_forgery E hc k B [] false (by simp)

/-- After corruption the ideal decryption is the decryption. -/
theorem ctxtDecAns_corrupted (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) (k : K)
    (log : List (((Nn × AD) × CT) × M)) (n : Nn) (ad : AD) (c : CT) :
    ctxtDecAns E ideal k (log, true) n ad c = E.dec k (n, ad) c := by
  simp [ctxtDecAns]

end CatCrypt.Crypto.AEAD.NonceCtxt

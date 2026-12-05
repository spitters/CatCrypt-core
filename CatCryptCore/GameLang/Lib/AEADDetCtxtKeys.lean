/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADNonceCtxt
public import CatCryptCore.GameLang.Lib.MultiKey
/-!
# INT-CTXT of a deterministic AEAD over a key table

The ciphertext-integrity games of a deterministic AEAD `E : OTAEAD K (Nn × AD) M CT` without the
refusal of a repeated nonce. An encryption at a repeated `(n, ad, m)` returns the same ciphertext
and logs it again; the ideal decryption is the lookup in the log, as in `ctxtGame`
(`AEADNonceCtxtGame.lean`). The single-key games `ctxtDetGame` agree until a decryption before
corruption that succeeds at an unlogged ciphertext, which is a forgery of the INT-CTXT game of
`ctxtSEnc E` (`ctxtDet_adv_le`).

Over a table of `n` keys, the key of the slot `j` is `at(vk, j)` with the table in the key
variable `0`, the logs of the slots are in the cell `0` and the corruption flags of the slots in
the cell `1`:

```
aeadDetCtxtReal:   enc(j, n, a, m) := cell 0 := add(cell 0, j, at(vk, j), n, a, m);
                                      return seal(at(vk, j), n, a, m)
                   dec(j, n, a, c) := dec(at(vk, j), n, a, c)
                   corrupt(j)      := cell 1 := setCor(cell 1, j); return at(vk, j)
aeadDetCtxtIdeal:  the same, except
                   dec(j, n, a, c) := cdec(cell 1, cell 0, j, at(vk, j), n, a, c)
```

The replication of each one-shot game accepts every safe adversary as the eager sessions of
`ctxtDetGame` (`accept_aeadDetCtxt_of_safeQ`), hence as the multi-instance pair, and the session
hybrid `advantage_inst_le` bounds the advantage by the sum over the slots of the INT-CTXT
advantages of the reductions `aeadDetCtxtKeyRed` (`aeadDetCtxt_adv`).

## Main results

* `ctxtDetOracle`, `ctxtDetGame`, `ctxtDetRed` — the single-key games and the reduction.
* `ctxtDet_adv_le` — the advantage between the single-key games is at most the INT-CTXT
  advantage of the reduction.
* `AeadDetCtxtSyms`, `aeadDetCtxtBody`, `aeadDetCtxtOneShot` — the signature, the bodies and the
  one-shot games over a key table.
* `aeadDetCtxtRelabel`, `aeadDetCtxtKeyRed` — the relabelled adversary and the reduction at a slot.
* `accept_aeadDetCtxt_of_safeQ`, `aeadDetCtxt_adv` — the replications as the eager sessions, and
  the bound by the sum over the slots.
* `aeadDetCtxtKeysLib`, `aeadDetCtxtKeysLibTyped` — the equivalences of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AEAD.NonceCtxt

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA
open CatCrypt.Crypto.Constructions.ECBCPRF (toOuterMeasure_flag_eq toOuterMeasure_le_add_flag)
open scoped ENNReal

variable {K Nn AD M CT : Type} [DecidableEq Nn] [DecidableEq AD] [DecidableEq CT]

/-- **The oracle of the deterministic games** at the key `k`: every encryption is answered and
logged, a decryption is answered by `ctxtDecAns`, and the corruption sets the flag. -/
noncomputable def ctxtDetOracle (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) (k : K)
    (s : CtxtSt Nn AD M CT) : CtxtQ Nn AD M CT → PMF (CtxtA K M CT × CtxtSt Nn AD M CT)
  | .enc n ad m => PMF.pure (.ct (some (E.enc k (n, ad) m)),
      (((n, ad), E.enc k (n, ad) m), m) :: s.1, s.2)
  | .dec n ad c => PMF.pure (.msg (ctxtDecAns E ideal k s n ad c), s)
  | .corrupt => PMF.pure (.key k, (s.1, true))

/-- **The deterministic keyed games**: a uniform key, the empty log and the flag cleared. -/
noncomputable def ctxtDetGame [Fintype K] [Nonempty K] (E : OTAEAD K (Nn × AD) M CT)
    (ideal : Bool) : KeyedGame (CtxtQ Nn AD M CT) (CtxtA K M CT) where
  Key := K
  State := CtxtSt Nn AD M CT
  keyDist := PMF.uniformFintype K
  oracle := ctxtDetOracle E ideal
  init := ([], false)

/-- **The reduction of the deterministic games**: every encryption and decryption is forwarded to
the INT-CTXT game of `ctxtSEnc E`, and a corruption stops with `false`. -/
def ctxtDetRed : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool →
    OracleAdv (IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × CT))
      (IcAns ((Nn × AD) × M) ((Nn × AD) × CT)) Bool
  | .ret b => .ret b
  | .rand p f => .rand p fun x => ctxtDetRed (f x)
  | .query (.enc n ad m) f => .query (.enc () () ((n, ad), m)) fun
      | .inl c => ctxtDetRed (f (.ct (some c.2)))
      | .inr _ => .ret false
  | .query (.dec n ad c) f => .query (.dec () ((n, ad), c)) fun
      | .inr r => ctxtDetRed (f (.msg (r.map Prod.snd)))
      | .inl _ => .ret false
  | .query .corrupt _ => .ret false

section UpToBad

/-- The oracle of the deterministic games with a flag set at the bad event `ctxtBad`. -/
noncomputable def ctxtDetFlagOracle (E : OTAEAD K (Nn × AD) M CT) (ideal : Bool) (k : K)
    (s : CtxtSt Nn AD M CT × Bool) (d : CtxtQ Nn AD M CT) :
    PMF (CtxtA K M CT × (CtxtSt Nn AD M CT × Bool)) :=
  (ctxtDetOracle E ideal k s.1 d).map fun x => (x.1, (x.2, s.2 || ctxtBad E k s.1 d))

variable (E : OTAEAD K (Nn × AD) M CT)

/-- Without the bad event, the real and the ideal deterministic oracles agree. -/
theorem ctxtDetOracle_eq_of_bad_false (k : K) (t : CtxtSt Nn AD M CT) (d : CtxtQ Nn AD M CT)
    (h : ctxtBad E k t d = false) : ctxtDetOracle E false k t d = ctxtDetOracle E true k t d := by
  cases d with
  | dec n ad c =>
    obtain ⟨l, b⟩ := t
    cases b <;> simp_all [ctxtBad, ctxtDetOracle, ctxtDecAns]
  | _ => rfl

/-- The flag of the deterministic flagged oracle stays set. -/
theorem ctxtDetFlagOracle_true_false (ideal : Bool) (k : K) (t : CtxtSt Nn AD M CT)
    (d : CtxtQ Nn AD M CT) (a : CtxtA K M CT) (t' : CtxtSt Nn AD M CT) :
    ctxtDetFlagOracle E ideal k (t, true) d (a, (t', false)) = 0 := by
  simp [ctxtDetFlagOracle, PMF.map_apply]

/-- The flagged real and ideal deterministic oracles agree on every transition that leaves the
flag clear. -/
theorem ctxtDetFlagOracle_false_eq (k : K) (s : CtxtSt Nn AD M CT × Bool)
    (d : CtxtQ Nn AD M CT) (a : CtxtA K M CT) (t' : CtxtSt Nn AD M CT) :
    ctxtDetFlagOracle E false k s d (a, (t', false)) =
      ctxtDetFlagOracle E true k s d (a, (t', false)) := by
  by_cases hb : (s.2 || ctxtBad E k s.1 d) = true
  · simp [ctxtDetFlagOracle, PMF.map_apply, hb]
  · have hb' : ctxtBad E k s.1 d = false := by grind
    simp only [ctxtDetFlagOracle, ctxtDetOracle_eq_of_bad_false E k s.1 d hb']

/-- A deterministic game accepts as the flagged oracle accepts. -/
theorem accept_ctxtDetGame [Fintype K] [Nonempty K] (ideal : Bool)
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    (ctxtDetGame E ideal).accept B =
      (((PMF.uniformFintype K).bind fun k =>
        OracleAdv.run (ctxtDetFlagOracle E ideal k) B (([], false), false)).map Prod.fst) true := by
  simp only [KeyedGame.accept, ctxtDetGame, PMF.map_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun k => ?_))
  rw [← OracleAdv.run_map_state (ctxtDetFlagOracle E ideal k) (ctxtDetOracle E ideal k) Prod.fst
    ?_ B (([], false), false), PMF.map_comp]
  · rfl
  · intro s d
    rw [ctxtDetFlagOracle, PMF.map_comp]
    exact (congrArg (fun g => PMF.map g _) (funext fun x => rfl)).trans (PMF.map_id _)

/-- **The deterministic games agree until the bad event.** -/
theorem ctxtDet_adv_le_bad [Fintype K] [Nonempty K]
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    KeyedGame.advantage (ctxtDetGame E false) (ctxtDetGame E true) B ≤
      (((PMF.uniformFintype K).bind fun k =>
        OracleAdv.run (ctxtDetFlagOracle E false k) B (([], false), false)).map
          fun z => z.2.2) true := by
  rw [KeyedGame.advantage, accept_ctxtDetGame, accept_ctxtDetGame]
  set p₁ := (PMF.uniformFintype K).bind fun k =>
    OracleAdv.run (ctxtDetFlagOracle E false k) B (([], false), false)
  set p₂ := (PMF.uniformFintype K).bind fun k =>
    OracleAdv.run (ctxtDetFlagOracle E true k) B (([], false), false)
  have h : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := by
    intro a t
    simp only [p₁, p₂, PMF.bind_apply]
    refine tsum_congr fun k => congrArg _ ?_
    exact OracleAdv.run_apply_flag_false_eq _ _
      (ctxtDetFlagOracle_true_false E false k) (ctxtDetFlagOracle_true_false E true k)
      (ctxtDetFlagOracle_false_eq E k) B _ a t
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

/-- After corruption the flag of the deterministic flagged oracle is never set. -/
theorem ctxtDetFlag_corrupted (ideal : Bool) (k : K)
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool)
    (log : List (((Nn × AD) × CT) × M)) :
    ((OracleAdv.run (ctxtDetFlagOracle E ideal k) B ((log, true), false)).map
      fun z => z.2.2) true = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨z, hz, hzt⟩
  have := OracleAdv.run_support_inv (ctxtDetFlagOracle E ideal k)
    (fun s => s.1.2 = true ∧ s.2 = false) ?_ B ((log, true), false) ⟨rfl, rfl⟩ z hz
  · grind
  · rintro ⟨⟨l, c⟩, b⟩ d x ⟨hc, hb⟩ hx
    simp only at hc hb
    subst hc hb
    cases d <;> simp_all [ctxtDetFlagOracle, ctxtDetOracle, ctxtBad]

/-- **The bad event of the deterministic games is a forgery.** -/
theorem ctxtDet_bad_le_forgery (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m) (k : K) :
    ∀ (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool)
      (log : List (((Nn × AD) × CT) × M)) (b : Bool),
      (∀ e ∈ log, e.1.2 = E.enc k e.1.1 e.2) →
      ((OracleAdv.run (ctxtDetFlagOracle E false k) B ((log, false), false)).map
          fun z => z.2.2) true ≤
        ((OracleAdv.run (ctxtIc E k) (ctxtDetRed B)
          (log.map (fun e => ((), e.1)), b)).map fun z => z.2.2) true := by
  intro B
  induction B with
  | ret a => intro log b _; simp [PMF.pure_map]
  | rand p f ih =>
    intro log b hinv
    simp only [ctxtDetRed, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact tsum_le_tsum fun x => by gcongr; exact ih x log b hinv
  | query d f ih =>
    intro log b hinv
    cases d with
    | enc n ad m =>
      simp only [ctxtDetRed, OracleAdv.run_query, ctxtDetFlagOracle, ctxtDetOracle,
        ctxtBad, PMF.pure_map, PMF.pure_bind, Bool.or_false, ctxtIc, icOracle, icStep, ctxtSEnc]
      refine ih _ ((((n, ad), E.enc k (n, ad) m), m) :: log) b ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hinv e he
    | dec n ad c =>
      by_cases hbad : log.lookup ((n, ad), c) = E.dec k (n, ad) c
      · simp only [ctxtDetRed, OracleAdv.run_query, ctxtDetFlagOracle, ctxtDetOracle, ctxtBad,
          ctxtDecAns, ctxtIc, icOracle, icStep, ctxtSEnc, PMF.pure_map, PMF.pure_bind,
          Bool.or_false, hbad, ne_eq, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true,
          Option.map_map, Function.comp_def, Option.map_id']
        exact ih _ log _ hinv
      · obtain ⟨h1, h2⟩ := ctxt_lookup_key E hc k log hinv n ad c hbad
        refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
        simp only [ctxtDetRed, OracleAdv.run_query, ctxtIc, icOracle, icStep, ctxtSEnc,
          PMF.pure_bind, Option.isSome_map, h1, h2, not_false_eq_true, decide_true,
          Bool.and_self, Bool.or_true]
        exact (ctxtIc_flag_true E k _ _).symm
    | corrupt =>
      simp only [ctxtDetRed, OracleAdv.run_query, ctxtDetFlagOracle, ctxtDetOracle, ctxtBad,
        PMF.pure_map, PMF.pure_bind, Bool.or_false]
      rw [ctxtDetFlag_corrupted]
      exact bot_le

end UpToBad

/-- **The ciphertext-integrity bound of a deterministic AEAD.** For every adversary `B`, the
advantage between the deterministic games is at most the INT-CTXT advantage of the reduction
`ctxtDetRed`. -/
theorem ctxtDet_adv_le [Fintype K] [Nonempty K] (E : OTAEAD K (Nn × AD) M CT)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (B : OracleAdv (CtxtQ Nn AD M CT) (CtxtA K M CT) Bool) :
    KeyedGame.advantage (ctxtDetGame E false) (ctxtDetGame E true) B ≤
      IntCtxt_Advantage (ctxtSEnc E) (ctxtDetRed B) := by
  refine (ctxtDet_adv_le_bad E B).trans ?_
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
    exact ctxtDet_bad_le_forgery E hc k B [] false (by simp)

end CatCrypt.Crypto.AEAD.NonceCtxt

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open scoped ENNReal

/-- **The signature of the deterministic ciphertext-integrity games over a key table** of a
deterministic AEAD `E` with `n` keys: the types of key tables, slots, nonces, associated data,
messages, ciphertexts, keys, answers, tables of logs and tables of corruption flags with their
decodings and the encodings of answers and keys; the symbols `at(kT, j)`, `seal(k, n, a, m)`,
`dec(k, n, a, c)`, the conditional decryption `cdec(f, l, j, k, n, a, c)`, the log operations
`add(l, j, k, n, a, m)` and `empty()`, and the flag operations `setCor(f, j)` and `noCor()`, with
their interpretations; `Ok` is the admission of values at types. -/
structure AeadDetCtxtSyms (S : CvSig) {K Nn AD M CT : Type} [Fintype K] [Nonempty K]
    [DecidableEq Nn] [DecidableEq AD] [DecidableEq CT] (E : OTAEAD K (Nn × AD) M CT) (n : ℕ)
    (Ok : Val S → S.Ty → Prop := fun _ _ => True) where
  /-- The type of key tables. -/
  tabTy : S.Ty
  /-- The type of slots. -/
  slotTy : S.Ty
  /-- The type of nonces. -/
  nTy : S.Ty
  /-- The type of associated data. -/
  adTy : S.Ty
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of ciphertexts. -/
  cTy : S.Ty
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The type of the answer of an encryption. -/
  ctResTy : S.Ty
  /-- The type of the answer of a decryption. -/
  msgResTy : S.Ty
  /-- The type of tables of logs. -/
  logTy : S.Ty
  /-- The type of tables of corruption flags. -/
  flagTy : S.Ty
  /-- The key table of a value. -/
  tabOf : Val S → Fin n → K
  /-- The slot of a value. -/
  slotOf : Val S → Fin n
  /-- The nonce of a value. -/
  nOf : Val S → Nn
  /-- The associated data of a value. -/
  adOf : Val S → AD
  /-- The message of a value. -/
  mOf : Val S → M
  /-- The ciphertext of a value. -/
  cOf : Val S → CT
  /-- The table of logs of a value. -/
  logOf : Val S → Fin n → List (((Nn × AD) × CT) × M)
  /-- The table of corruption flags of a value. -/
  flagOf : Val S → Fin n → Bool
  /-- The encoding of the answer of an encryption. -/
  ctVal : Option CT → Val S
  /-- The encoding of the answer of a decryption. -/
  msgVal : Option M → Val S
  /-- The encoding of keys. -/
  keyVal : K → Val S
  /-- The key of a table at a slot. -/
  atFn : S.Fn
  /-- Encryption under a key. -/
  sealFn : S.Fn
  /-- Decryption under a key. -/
  decFn : S.Fn
  /-- The conditional decryption at a slot. -/
  cdecFn : S.Fn
  /-- The table of logs with an encryption appended at a slot. -/
  addFn : S.Fn
  /-- The table of empty logs. -/
  emptyFn : S.Fn
  /-- The table of flags with the flag of a slot set. -/
  setCorFn : S.Fn
  /-- The table with no flag set. -/
  noCorFn : S.Fn
  /-- Key tables are drawn uniformly. -/
  dist_tab :
    (S.dist tabTy).map (fun v => tabOf ⟨tabTy, v⟩) = PMF.uniformFintype (Fin n → K)
  /-- `at(kT, j)` is the key of the decoded table at the decoded slot. -/
  interp_at : ∀ v j, Ok v tabTy → Ok j slotTy →
    S.interp atFn [v, j] = keyVal (tabOf v (slotOf j))
  /-- `seal(k, n, a, m)` is the encryption of the decoded message. -/
  interp_seal : ∀ k x a m, Ok x nTy → Ok a adTy → Ok m mTy →
    S.interp sealFn [keyVal k, x, a, m] = ctVal (some (E.enc k (nOf x, adOf a) (mOf m)))
  /-- `dec(k, n, a, c)` is the decryption of the decoded ciphertext. -/
  interp_dec : ∀ k x a c, Ok x nTy → Ok a adTy → Ok c cTy →
    S.interp decFn [keyVal k, x, a, c] = msgVal (E.dec k (nOf x, adOf a) (cOf c))
  /-- `cdec(f, l, j, k, n, a, c)` is the ideal decryption from the log and the flag of the
  slot. -/
  interp_cdec : ∀ f l j k x a c, Ok f flagTy → Ok l logTy → Ok j slotTy → Ok x nTy →
    Ok a adTy → Ok c cTy → S.interp cdecFn [f, l, j, keyVal k, x, a, c] =
      msgVal (ctxtDecAns E true k (logOf l (slotOf j), flagOf f (slotOf j)) (nOf x) (adOf a)
        (cOf c))
  /-- `add(l, j, k, n, a, m)` appends the encryption of the decoded message to the log of the
  slot. -/
  logOf_add : ∀ l j k x a m, Ok l logTy → Ok j slotTy → Ok x nTy → Ok a adTy → Ok m mTy →
    logOf (S.interp addFn [l, j, keyVal k, x, a, m]) = Function.update (logOf l) (slotOf j)
      ((((nOf x, adOf a), E.enc k (nOf x, adOf a) (mOf m)), mOf m) :: logOf l (slotOf j))
  /-- The table of empty logs. -/
  logOf_empty : logOf (S.interp emptyFn []) = fun _ => []
  /-- `setCor(f, j)` sets the flag of the slot. -/
  flagOf_setCor : ∀ f j, Ok f flagTy → Ok j slotTy →
    flagOf (S.interp setCorFn [f, j]) = Function.update (flagOf f) (slotOf j) true
  /-- The table with no flag set. -/
  flagOf_noCor : flagOf (S.interp noCorFn []) = fun _ => false
  /-- Values are admitted at their own type. -/
  ok_val : ∀ t v, Ok ⟨t, v⟩ t
  /-- Encodings of encryption answers are admitted. -/
  ok_ctVal : ∀ c, Ok (ctVal c) ctResTy
  /-- Encodings of decryption answers are admitted. -/
  ok_msgVal : ∀ m, Ok (msgVal m) msgResTy
  /-- Encodings of keys are admitted. -/
  ok_keyVal : ∀ k, Ok (keyVal k) kTy
  /-- The extended table of logs is admitted. -/
  ok_add : ∀ l j k x a m, Ok l logTy → Ok j slotTy → Ok x nTy → Ok a adTy → Ok m mTy →
    Ok (S.interp addFn [l, j, keyVal k, x, a, m]) logTy
  /-- The table of empty logs is admitted. -/
  ok_empty : Ok (S.interp emptyFn []) logTy
  /-- The table of flags with a flag set is admitted. -/
  ok_setCor : ∀ f j, Ok f flagTy → Ok j slotTy → Ok (S.interp setCorFn [f, j]) flagTy
  /-- The table with no flag set is admitted. -/
  ok_noCor : Ok (S.interp noCorFn []) flagTy

variable {S : CvSig} {K Nn AD M CT : Type} [Fintype K] [Nonempty K] [DecidableEq Nn]
  [DecidableEq AD] [DecidableEq CT] {E : OTAEAD K (Nn × AD) M CT} {n : ℕ}
  {Ok : Val S → S.Ty → Prop} (Y : AeadDetCtxtSyms S E n Ok)

/-- The argument types of the operations over a key table. -/
def aeadDetCtxtArgTy : AeadCtxtOp → List S.Ty
  | .enc => [Y.slotTy, Y.nTy, Y.adTy, Y.mTy]
  | .dec => [Y.slotTy, Y.nTy, Y.adTy, Y.cTy]
  | .corrupt => [Y.slotTy]

/-- The result types of the operations over a key table. -/
def aeadDetCtxtResTy : AeadCtxtOp → List S.Ty
  | .enc => [Y.ctResTy]
  | .dec => [Y.msgResTy]
  | .corrupt => [Y.kTy]

/-- The argument declarations of the operations: `1` to `4` for `enc`, `5` to `8` for `dec`, `9`
for `corrupt`. -/
def aeadDetCtxtArgs : AeadCtxtOp → List (Var × S.Ty)
  | .enc => [(1, Y.slotTy), (2, Y.nTy), (3, Y.adTy), (4, Y.mTy)]
  | .dec => [(5, Y.slotTy), (6, Y.nTy), (7, Y.adTy), (8, Y.cTy)]
  | .corrupt => [(9, Y.slotTy)]

/-- The term `at(vk, j)` of the key of the table in the key variable `0` at the slot argument
`j`. -/
def aeadDetKeyAt (j : Var) : Exp S := .app Y.atFn [.var 0 [], aeadCtxtArg j]

/-- **The bodies of the deterministic ciphertext-integrity games over a key table.** `enc` appends
to the log of its slot in the cell `0` and returns the ciphertext; `dec` returns the decryption on
the real side and the conditional decryption from the tables of flags and logs of the cells `1`
and `0` on the ideal side (`ideal`); `corrupt` sets the flag of its slot and returns its key. -/
def aeadDetCtxtBody (ideal : Bool) : AeadCtxtOp → Body S (ImpSig.empty S)
  | .enc =>
    .setCell 0 (.app Y.addFn [.cell 0, aeadCtxtArg 1, aeadDetKeyAt Y 1, aeadCtxtArg 2,
        aeadCtxtArg 3, aeadCtxtArg 4])
      (.ret [.app Y.sealFn [aeadDetKeyAt Y 1, aeadCtxtArg 2, aeadCtxtArg 3, aeadCtxtArg 4]] 0)
  | .dec => if ideal then
        .ret [.app Y.cdecFn [.cell 1, .cell 0, aeadCtxtArg 5, aeadDetKeyAt Y 5, aeadCtxtArg 6,
          aeadCtxtArg 7, aeadCtxtArg 8]] 0
      else .ret [.app Y.decFn [aeadDetKeyAt Y 5, aeadCtxtArg 6, aeadCtxtArg 7, aeadCtxtArg 8]] 0
  | .corrupt => .setCell 1 (.app Y.setCorFn [.cell 1, aeadCtxtArg 9]) (.ret [aeadDetKeyAt Y 9] 0)

/-- The one-shot oracle set over the operations `ops`: a declaration per operation. -/
def aeadDetCtxtOSet (ideal : Bool) :
    List AeadCtxtOp → OSet S (ImpSig.empty S) (slotIface S AeadCtxtOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (aeadDetCtxtArgs Y o) (aeadDetCtxtBody Y ideal o))
      (aeadDetCtxtOSet ideal os)

/-- **The one-shot deterministic ciphertext-integrity games over a key table**: the key table
`0`, the table of logs in the cell `0`, initially `empty()`, the table of flags in the cell `1`,
initially `noCor()`, and the oracle set over all operations. -/
def aeadDetCtxtOneShot (ideal : Bool) : Game S (slotIface S AeadCtxtOp fun _ => 1) where
  init := [(0, Y.tabTy)]
  cells := [(0, Y.logTy, .app Y.emptyFn []), (1, Y.flagTy, .app Y.noCorFn [])]
  oracles := aeadDetCtxtOSet Y ideal aeadCtxtOps
  sites := []

/-- The query of the eager sessions asked by an operation on argument values. -/
def aeadDetCtxtDec : AeadCtxtOp × List (Val S) → Fin n × CtxtQ Nn AD M CT
  | (.enc, vs) => (Y.slotOf (vs.getD 0 S.dfltVal), .enc (Y.nOf (vs.getD 1 S.dfltVal))
      (Y.adOf (vs.getD 2 S.dfltVal)) (Y.mOf (vs.getD 3 S.dfltVal)))
  | (.dec, vs) => (Y.slotOf (vs.getD 0 S.dfltVal), .dec (Y.nOf (vs.getD 1 S.dfltVal))
      (Y.adOf (vs.getD 2 S.dfltVal)) (Y.cOf (vs.getD 3 S.dfltVal)))
  | (.corrupt, vs) => (Y.slotOf (vs.getD 0 S.dfltVal), .corrupt)

/-- The answer of the eager sessions as a list of values. -/
def aeadDetCtxtEncA : CtxtA K M CT → List (Val S)
  | .ct c => [Y.ctVal c]
  | .msg m => [Y.msgVal m]
  | .key k => [Y.keyVal k]

/-- **The relabelled adversary** of the eager sessions: each call is asked as its query
`aeadDetCtxtDec` and each answer is read as its encoding. -/
def aeadDetCtxtRelabel (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (Fin n × CtxtQ Nn AD M CT) (CtxtA K M CT) Bool :=
  OracleAdv.mapQueryAnswer (aeadDetCtxtDec Y) (aeadDetCtxtEncA Y) B

/-- **The reduction to INT-CTXT at the slot `j`**: the reduction `ctxtDetRed` of the session
reduction at `j` of the relabelled adversary. -/
noncomputable def aeadDetCtxtKeyRed (j : ℕ)
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × CT))
      (IcAns ((Nn × AD) × M) ((Nn × AD) × CT)) Bool :=
  ctxtDetRed (KeyedGame.sessReduction (ctxtDetGame E false) (ctxtDetGame E true) j
    (embedQ (aeadDetCtxtRelabel Y B)))

/-- The admission of the queries: the argument values have their types. -/
def aeadDetCtxtQOk (e : AeadCtxtOp × List (Val S)) : Prop :=
  ∀ p ∈ (aeadDetCtxtArgTy Y e.1).zipIdx, Ok (e.2.getD p.2 S.dfltVal) p.1

/-- The admission of the answers: the result values have their types. -/
def aeadDetCtxtAOk (e : AeadCtxtOp × List (Val S)) (r : List (Val S)) : Prop :=
  List.Forall₂ Ok r (aeadDetCtxtResTy Y e.1)

/-- The replications of the one-shot games are side packages. -/
theorem aeadDetCtxt_reuse_sideB (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) : ((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).SideB = true := by
  cases ideal <;> rfl

/-- The replications of the one-shot games pass the side conditions. -/
theorem aeadDetCtxt_reuse_sideOk (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) :
    ((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideOk nq = true := by
  cases ideal <;>
    simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, aeadDetCtxtOneShot, aeadDetCtxtOSet, aeadCtxtOps,
      aeadDetCtxtBody, aeadDetCtxtArgs, aeadDetKeyAt, aeadCtxtArg, OSet.sideOk, OSet.sideDecls,
      Body.idxCur, Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList,
      Exp.idxCur, Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The declarations of the replications. -/
theorem aeadDetCtxt_sideDecl (ideal : Bool) (q : AeadCtxtOp → ℕ) (nq : AeadCtxtOp → ParamId)
    (o : AeadCtxtOp) :
    ((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).oracles.sideDecl? o =
      some (0, nq o, aeadDetCtxtArgs Y o, aeadDetCtxtBody Y ideal o) := by
  cases o <;> rfl

/-- The key table of a key of the games. -/
def aeadDetCtxtTab (k : TKey S [(0, Y.tabTy)]) : Fin n → K := Y.tabOf ⟨Y.tabTy, k.1⟩

/-- The states of the slots of a state of the reusable reading: at each slot, the log of the cell
`0` and the flag of the cell `1`. -/
def aeadDetCtxtSt (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) :
    Fin n → CtxtSt Nn AD M CT :=
  fun i => (Y.logOf (σ.1 0) i, Y.flagOf (σ.1 1) i)

/-- The key tables of the games are independent uniform keys. -/
theorem tkeyDist_aeadDetCtxt_map :
    (tkeyDist [(0, Y.tabTy)]).map (aeadDetCtxtTab Y) = PMF.piFin fun _ => PMF.uniformFintype K := by
  rw [piFin_uniform, ← Y.dist_tab]
  simp only [tkeyDist, PMF.map_bind]
  exact (congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _))).trans
    (PMF.bind_pure_comp _ _)

/-- The initial state of the reusable reading has the empty logs and no flag set. -/
theorem aeadDetCtxtSt_init (ideal : Bool) (q : AeadCtxtOp → ℕ) (nq : AeadCtxtOp → ParamId) :
    aeadDetCtxtSt Y (((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).initMem.tbl) = fun _ => ([], false) := by
  funext i
  simp [aeadDetCtxtSt, Pkg.initMem, Pkg.reuse, aeadDetCtxtOneShot, Exp.eval, Exp.evalList,
    Y.logOf_empty, Y.flagOf_noCor]

/-- Writing a slot's own log and flag back leaves the states of the slots unchanged. -/
theorem aeadDetCtxtSt_update_self (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (j : Fin n) :
    Function.update (aeadDetCtxtSt Y σ) j (Y.logOf (σ.1 0) j, Y.flagOf (σ.1 1) j) =
      aeadDetCtxtSt Y σ :=
  Function.update_eq_self j _

/-- Appending to the log of the cell `0` extends the log of one slot. -/
theorem aeadDetCtxtSt_add (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (j : Val S) (k : K) (x a m : Val S) (hl : Ok (σ.1 0) Y.logTy) (hj : Ok j Y.slotTy)
    (hx : Ok x Y.nTy) (ha : Ok a Y.adTy) (hm : Ok m Y.mTy) :
    aeadDetCtxtSt Y (Function.update σ.1 0 (S.interp Y.addFn [σ.1 0, j, Y.keyVal k, x, a, m]),
        σ.2) =
      Function.update (aeadDetCtxtSt Y σ) (Y.slotOf j)
        (((((Y.nOf x, Y.adOf a), E.enc k (Y.nOf x, Y.adOf a) (Y.mOf m)), Y.mOf m) ::
          Y.logOf (σ.1 0) (Y.slotOf j)), Y.flagOf (σ.1 1) (Y.slotOf j)) := by
  funext i
  by_cases hi : i = Y.slotOf j
  · subst hi
    simp [aeadDetCtxtSt, Y.logOf_add _ _ _ _ _ _ hl hj hx ha hm]
  · simp [aeadDetCtxtSt, Y.logOf_add _ _ _ _ _ _ hl hj hx ha hm, hi]

/-- Setting the flag in the cell `1` sets the flag of one slot. -/
theorem aeadDetCtxtSt_setCor (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (j : Val S) (hf : Ok (σ.1 1) Y.flagTy) (hj : Ok j Y.slotTy) :
    aeadDetCtxtSt Y (Function.update σ.1 1 (S.interp Y.setCorFn [σ.1 1, j]), σ.2) =
      Function.update (aeadDetCtxtSt Y σ) (Y.slotOf j) (Y.logOf (σ.1 0) (Y.slotOf j), true) := by
  funext i
  by_cases hi : i = Y.slotOf j
  · subst hi
    simp [aeadDetCtxtSt, Y.flagOf_setCor _ _ hf hj]
  · simp [aeadDetCtxtSt, Y.flagOf_setCor _ _ hf hj, hi]

set_option linter.flexible false in
/-- `aeadDetCtxtSide_oracle` at an `enc` query. -/
theorem aeadDetCtxtSide_oracle_enc (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S [(0, Y.tabTy)]) (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (vs : List (Val S)) (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy)
    (hq : aeadDetCtxtQOk Y ⟨.enc, vs⟩) :
    ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ
        ⟨.enc, vs⟩).map
        (Prod.map id (aeadDetCtxtSt Y)) =
      ((eagerSess (ctxtDetGame E ideal) n).oracle (aeadDetCtxtTab (K := K) Y k)
        (aeadDetCtxtSt Y σ) (aeadDetCtxtDec Y ⟨.enc, vs⟩)).map
          (fun x => (aeadDetCtxtEncA Y x.1, x.2)) ∧
    ∀ z : List (Val S) × ((CellId → Val S) × (S.TblName → List (List (Val S)))),
      z ∈ ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ
        ⟨.enc, vs⟩).support →
      aeadDetCtxtAOk Y ⟨.enc, vs⟩ z.1 ∧ Ok (z.2.1 0) Y.logTy ∧
        Ok (z.2.1 1) Y.flagTy := by
  rw [Pkg.sideKeyed_oracle ρ dflt (Pkg.reuse q 0 nq (aeadDetCtxtOneShot Y ideal)) k σ
    ⟨AeadCtxtOp.enc, vs⟩
    (aeadDetCtxt_sideDecl Y ideal q nq .enc)]
  have hk : Ok ⟨Y.tabTy, k.1⟩ Y.tabTy := Y.ok_val _ _
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩ <;>
    · have h0 := hq (Y.slotTy, 0) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      have h1 := hq (Y.nTy, 1) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      have h2 := hq (Y.adTy, 2) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      have h3 := hq (Y.mTy, 3) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
      simp [aeadDetCtxtBody, ctxtDetOracle, ctxtDetGame, aeadDetCtxtDec, aeadDetCtxtEncA,
        aeadDetCtxtArgs, aeadCtxtArg, aeadDetKeyAt, Exp.evalList, Exp.eval, Mem.env, Mem.write,
        Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, aeadDetCtxtOneShot, TKey.toList, Mem.empty,
        PMF.pure_map, aeadDetCtxtTab, aeadDetCtxtSt, retOf, IdxEnv.get, Y.interp_at,
        Y.interp_seal, h0, h1, h2, h3, hk, aeadDetCtxtAOk,
        aeadDetCtxtResTy]
      refine ⟨?_, ?_⟩
      · rw [aeadDetCtxtSt_add Y σ _ _ _ _ _ hl h0 h1 h2 h3]
      · intro a c b h
        erw [PMF.mem_support_pure_iff] at h
        cases h
        exact ⟨.cons (Y.ok_ctVal _) .nil, by simpa using Y.ok_add _ _ _ _ _ _ hl h0 h1 h2 h3,
          by simpa using hf⟩

set_option linter.flexible false in
/-- `aeadDetCtxtSide_oracle` at a `dec` query. -/
theorem aeadDetCtxtSide_oracle_dec (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S [(0, Y.tabTy)]) (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (vs : List (Val S)) (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy)
    (hq : aeadDetCtxtQOk Y ⟨.dec, vs⟩) :
    ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ
        ⟨.dec, vs⟩).map
        (Prod.map id (aeadDetCtxtSt Y)) =
      ((eagerSess (ctxtDetGame E ideal) n).oracle (aeadDetCtxtTab (K := K) Y k)
        (aeadDetCtxtSt Y σ) (aeadDetCtxtDec Y ⟨.dec, vs⟩)).map
          (fun x => (aeadDetCtxtEncA Y x.1, x.2)) ∧
    ∀ z : List (Val S) × ((CellId → Val S) × (S.TblName → List (List (Val S)))),
      z ∈ ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ
        ⟨.dec, vs⟩).support →
      aeadDetCtxtAOk Y ⟨.dec, vs⟩ z.1 ∧ Ok (z.2.1 0) Y.logTy ∧
        Ok (z.2.1 1) Y.flagTy := by
  rw [Pkg.sideKeyed_oracle ρ dflt (Pkg.reuse q 0 nq (aeadDetCtxtOneShot Y ideal)) k σ
    ⟨AeadCtxtOp.dec, vs⟩
    (aeadDetCtxt_sideDecl Y ideal q nq .dec)]
  have hk : Ok ⟨Y.tabTy, k.1⟩ Y.tabTy := Y.ok_val _ _
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩ <;>
    · have h0 := hq (Y.slotTy, 0) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      have h1 := hq (Y.nTy, 1) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      have h2 := hq (Y.adTy, 2) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      have h3 := hq (Y.cTy, 3) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      simp only [List.getD_nil, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3
      cases ideal <;>
      · simp [aeadDetCtxtBody, ctxtDetOracle, ctxtDetGame, aeadDetCtxtDec, aeadDetCtxtEncA,
          aeadDetCtxtArgs, aeadCtxtArg, aeadDetKeyAt, Exp.evalList, Exp.eval, Mem.env,
          Mem.write, Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, aeadDetCtxtOneShot,
          TKey.toList, Mem.empty, PMF.pure_map, aeadDetCtxtTab, aeadDetCtxtSt, retOf,
          IdxEnv.get, Y.interp_at, Y.interp_dec, Y.interp_cdec, h0, h1, h2, h3, hk,
          hl, hf, aeadDetCtxtAOk, aeadDetCtxtResTy, aeadDetCtxtSt_update_self,
          ctxtDecAns]
        intro a c b h
        erw [PMF.mem_support_pure_iff] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨.cons (Y.ok_msgVal _) .nil, hl, hf⟩

set_option linter.flexible false in
/-- `aeadDetCtxtSide_oracle` at a `corrupt` query. -/
theorem aeadDetCtxtSide_oracle_corrupt (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S [(0, Y.tabTy)]) (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (vs : List (Val S)) (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy)
    (hq : aeadDetCtxtQOk Y ⟨.corrupt, vs⟩) :
    ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ
        ⟨.corrupt, vs⟩).map
        (Prod.map id (aeadDetCtxtSt Y)) =
      ((eagerSess (ctxtDetGame E ideal) n).oracle (aeadDetCtxtTab (K := K) Y k)
        (aeadDetCtxtSt Y σ) (aeadDetCtxtDec Y ⟨.corrupt, vs⟩)).map
          (fun x => (aeadDetCtxtEncA Y x.1, x.2)) ∧
    ∀ z : List (Val S) × ((CellId → Val S) × (S.TblName → List (List (Val S)))),
      z ∈ ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ
        ⟨.corrupt, vs⟩).support →
      aeadDetCtxtAOk Y ⟨.corrupt, vs⟩ z.1 ∧ Ok (z.2.1 0) Y.logTy ∧
        Ok (z.2.1 1) Y.flagTy := by
  rw [Pkg.sideKeyed_oracle ρ dflt (Pkg.reuse q 0 nq (aeadDetCtxtOneShot Y ideal)) k σ
    ⟨AeadCtxtOp.corrupt, vs⟩
    (aeadDetCtxt_sideDecl Y ideal q nq .corrupt)]
  have hk : Ok ⟨Y.tabTy, k.1⟩ Y.tabTy := Y.ok_val _ _
  rcases vs with _ | ⟨v0, vs⟩ <;>
    · have h0 := hq (Y.slotTy, 0) (by simp [aeadDetCtxtArgTy, List.zipIdx])
      simp only [List.getD_nil, List.getD_cons_zero] at h0
      simp [aeadDetCtxtBody, ctxtDetOracle, ctxtDetGame, aeadDetCtxtDec, aeadDetCtxtEncA,
        aeadDetCtxtArgs, aeadCtxtArg, aeadDetKeyAt, Exp.evalList, Exp.eval, Mem.env, Mem.write,
        Pkg.sideMem, Pkg.keyMem, keyBinds, Pkg.reuse, aeadDetCtxtOneShot, TKey.toList, Mem.empty,
        PMF.pure_map, aeadDetCtxtTab, aeadDetCtxtSt, retOf, IdxEnv.get, Y.interp_at,
        aeadDetCtxtSt_setCor Y σ _ hf h0, h0, hk, aeadDetCtxtAOk, aeadDetCtxtResTy]
      intro a c b h
      erw [PMF.mem_support_pure_iff] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨.cons (Y.ok_keyVal _) .nil, by simpa using hl, by simpa using Y.ok_setCor _ _ hf h0⟩

set_option linter.flexible false in
/-- **A call of the reusable reading is a call of the eager sessions.** At a state whose cells
are admitted and an admitted query, the call of the reusable reading of a replication, with the
state read as the states of the slots, is the call of the eager sessions of `ctxtDetGame` at the
decoded key table, states and query, with the answer encoded; the answer is admitted and the
cells stay admitted. -/
theorem aeadDetCtxtSide_oracle (ideal : Bool) (q : AeadCtxtOp → ℕ)
    (nq : AeadCtxtOp → ParamId) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S [(0, Y.tabTy)]) (σ : (CellId → Val S) × (S.TblName → List (List (Val S))))
    (e : AeadCtxtOp × List (Val S)) (hl : Ok (σ.1 0) Y.logTy) (hf : Ok (σ.1 1) Y.flagTy)
    (hq : aeadDetCtxtQOk Y e) :
    ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e).map
        (Prod.map id (aeadDetCtxtSt Y)) =
      ((eagerSess (ctxtDetGame E ideal) n).oracle (aeadDetCtxtTab (K := K) Y k)
        (aeadDetCtxtSt Y σ) (aeadDetCtxtDec Y e)).map (fun x => (aeadDetCtxtEncA Y x.1, x.2)) ∧
    ∀ z : List (Val S) × ((CellId → Val S) × (S.TblName → List (List (Val S)))),
      z ∈ ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k σ e).support →
      aeadDetCtxtAOk Y e z.1 ∧ Ok (z.2.1 0) Y.logTy ∧ Ok (z.2.1 1) Y.flagTy := by
  obtain ⟨o, vs⟩ := e
  cases o
  · exact aeadDetCtxtSide_oracle_enc Y ideal q nq ρ dflt k σ vs hl hf hq
  · exact aeadDetCtxtSide_oracle_dec Y ideal q nq ρ dflt k σ vs hl hf hq
  · exact aeadDetCtxtSide_oracle_corrupt Y ideal q nq ρ dflt k σ vs hl hf hq

/-- **The reusable reading is the eager sessions, for a safe adversary.** -/
theorem accept_aeadDetCtxt_of_safeQ (ideal : Bool) {q : AeadCtxtOp → ℕ}
    {nq : AeadCtxtOp → ParamId} {ρ : ParamVal} (hρ : ∀ o, ρ (nq o) = q o)
    (dflt : List (Val S))
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (aeadDetCtxtQOk Y) (aeadDetCtxtAOk Y) fun _ => True) :
    (((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).repl ρ dflt).accept B =
      (eagerSess (ctxtDetGame E ideal) n).accept (aeadDetCtxtRelabel Y B) := by
  rw [Pkg.accept_repl_sideKeyed ρ _ nq (aeadDetCtxt_reuse_sideOk Y ideal q nq)
    (aeadDetCtxt_reuse_sideB Y ideal q nq) hρ (fun o => by rw [aeadDetCtxt_sideDecl]; rfl)
    dflt B hB]
  unfold KeyedGame.accept
  change ((tkeyDist [(0, Y.tabTy)]).bind fun k => (OracleAdv.run
      ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k) B
      (((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).initMem.cell,
        ((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).initMem.tbl)).map Prod.fst) true =
    ((PMF.piFin fun _ => PMF.uniformFintype K).bind fun r => (OracleAdv.run
      ((eagerSess (ctxtDetGame E ideal) n).oracle r)
      (aeadDetCtxtRelabel Y B) (fun _ => ([], false))).map Prod.fst) true
  rw [← tkeyDist_aeadDetCtxt_map Y, PMF.bind_map]
  congr 2
  funext k
  erw [Function.comp_apply, aeadDetCtxtRelabel, OracleAdv.run_mapQueryAnswer,
    ← aeadDetCtxtSt_init Y ideal q nq]
  have h := OracleAdv.run_map_state_budget_of_safeQ Prod.fst
    ((((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).sideKeyed ρ dflt).oracle k)
    (fun s d => ((eagerSess (ctxtDetGame E ideal) n).oracle (aeadDetCtxtTab (K := K) Y k) s
      (aeadDetCtxtDec Y d)).map fun x => (aeadDetCtxtEncA Y x.1, x.2))
    (aeadDetCtxtSt Y)
    (fun _ σ => Ok (σ.1 0) Y.logTy ∧ Ok (σ.1 1) Y.flagTy) ?hstep ?hpres B q
    (((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).initMem.cell,
      ((aeadDetCtxtOneShot Y ideal).reuse q 0 nq).initMem.tbl) hB hT
    (by simpa [Pkg.initMem, Pkg.reuse, aeadDetCtxtOneShot, Exp.eval, Exp.evalList] using
      And.intro Y.ok_empty Y.ok_noCor)
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r σ e ⟨hl, hf⟩ _ hq
    exact (aeadDetCtxtSide_oracle Y ideal q nq ρ dflt k σ e hl hf hq).1
  case hpres =>
    rintro r σ e ⟨hl, hf⟩ _ hq z hz
    exact (aeadDetCtxtSide_oracle Y ideal q nq ρ dflt k σ e hl hf hq).2 z hz

/-- **The advantage of the deterministic ciphertext-integrity games over a key table.** At a grade
equal to the replication parameters, the advantage of a safe adversary within the grade between
the replications of the real and the ideal one-shot games is at most the sum over the slots `j < n`
of the INT-CTXT advantages of the reductions `aeadDetCtxtKeyRed`. -/
theorem aeadDetCtxt_adv (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (q : AeadCtxtOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o)
    (dflt : List (Val S)) (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q)
    (hT : B.SafeQ (aeadDetCtxtQOk Y) (aeadDetCtxtAOk Y) fun _ => True) :
    KeyedGame.advantage (((aeadDetCtxtOneShot Y false).reuse q 0 nq).repl ρ dflt)
      (((aeadDetCtxtOneShot Y true).reuse q 0 nq).repl ρ dflt) B ≤
        ∑ j ∈ Finset.range n, IntCtxt_Advantage (ctxtSEnc E) (aeadDetCtxtKeyRed Y j B) := by
  have h := advantage_inst_le (ctxtDetGame E false) (ctxtDetGame E true) n
    (aeadDetCtxtRelabel Y B)
  rw [KeyedGame.advantage, accept_instL_eq, accept_instR_eq] at h
  rw [KeyedGame.advantage, accept_aeadDetCtxt_of_safeQ Y false hρ dflt B hB hT,
    accept_aeadDetCtxt_of_safeQ Y true hρ dflt B hB hT]
  exact h.trans (Finset.sum_le_sum fun j _ => ctxtDet_adv_le E hc _)

/-- At the default admission every adversary is safe. -/
theorem aeadDetCtxt_safeQ_every (Y : AeadDetCtxtSyms S E n)
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool) :
    B.SafeQ (aeadDetCtxtQOk Y) (aeadDetCtxtAOk Y) fun _ => True :=
  OracleAdv.SafeQ.of_forall (fun _ _ _ => trivial) (fun _ => trivial) B

/-- **The deterministic ciphertext-integrity equivalence of the library over a key table**: the
replications of the real and the ideal one-shot games with the distinct replication parameters
`nq`, and the bound the sum over the slots of the INT-CTXT advantages of the reductions
`aeadDetCtxtKeyRed`, at every grade. -/
noncomputable def aeadDetCtxtKeysLib (Y : AeadDetCtxtSyms S E n)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (aeadDetCtxtArgTy Y) (aeadDetCtxtResTy Y) (aeadDetCtxtOneShot Y false)
    (aeadDetCtxtOneShot Y true) 0 nq hnq dflt (fun q => aeadDetCtxt_reuse_sideB Y false q nq)
    (fun o => by rw [aeadDetCtxt_sideDecl]; rfl) (fun q => aeadDetCtxt_reuse_sideB Y true q nq)
    (fun o => by rw [aeadDetCtxt_sideDecl]; rfl)
    (fun _ B => ∑ j ∈ Finset.range n, IntCtxt_Advantage (ctxtSEnc E) (aeadDetCtxtKeyRed Y j B))
    (fun _ => monotone_const)
    (fun q _ hρ B hB => aeadDetCtxt_adv Y hc nq q _ hρ dflt B hB (aeadDetCtxt_safeQ_every Y B))

/-- A query whose values have the argument types of its operation is admitted. -/
theorem aeadDetCtxtQOk_of_typed (Y : AeadDetCtxtSyms S E n fun v t => v.1 = t)
    (e : AeadCtxtOp × List (Val S)) (he : e.2.map Sigma.fst = aeadDetCtxtArgTy Y e.1) :
    aeadDetCtxtQOk Y e := by
  rcases e with ⟨o, vs⟩
  cases o <;> rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, vs⟩⟩⟩⟩ <;>
    simp_all [aeadDetCtxtQOk, aeadDetCtxtArgTy]

/-- Admitted answers have the result types of their operation. -/
theorem aeadDetCtxtAOk_typed (Y : AeadDetCtxtSyms S E n fun v t => v.1 = t)
    (e : AeadCtxtOp × List (Val S)) (r : List (Val S)) (hr : aeadDetCtxtAOk Y e r) :
    r.map Sigma.fst = aeadDetCtxtResTy Y e.1 := by
  unfold aeadDetCtxtAOk at hr
  generalize aeadDetCtxtResTy Y e.1 = ts at hr ⊢
  induction hr with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h, ih]

/-- Typed adversaries are safe at the admission of values by their types. -/
theorem aeadDetCtxt_safeQ_of_typed (Y : AeadDetCtxtSyms S E n fun v t => v.1 = t)
    (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (aeadDetCtxtArgTy Y) (aeadDetCtxtResTy Y) B) :
    B.SafeQ (aeadDetCtxtQOk Y) (aeadDetCtxtAOk Y) fun _ => True :=
  OracleAdv.SafeQ.imp (fun e he => aeadDetCtxtQOk_of_typed Y e he)
    (fun e r hr => aeadDetCtxtAOk_typed Y e r hr) hB

/-- **The deterministic ciphertext-integrity equivalence over a key table against typed
adversaries**: the equivalence `aeadDetCtxtKeysLib` with the bound `typedBound`, at the admission
of values by their types. -/
noncomputable def aeadDetCtxtKeysLibTyped (Y : AeadDetCtxtSyms S E n fun v t => v.1 = t)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (aeadDetCtxtArgTy Y) (aeadDetCtxtResTy Y) (aeadDetCtxtOneShot Y false)
    (aeadDetCtxtOneShot Y true) 0 nq hnq dflt (fun q => aeadDetCtxt_reuse_sideB Y false q nq)
    (fun o => by rw [aeadDetCtxt_sideDecl]; rfl) (fun q => aeadDetCtxt_reuse_sideB Y true q nq)
    (fun o => by rw [aeadDetCtxt_sideDecl]; rfl)
    (typedBound (aeadDetCtxtArgTy Y) (aeadDetCtxtResTy Y)
      fun _ B => ∑ j ∈ Finset.range n, IntCtxt_Advantage (ctxtSEnc E) (aeadDetCtxtKeyRed Y j B))
    (typedBound_mono _ _ fun _ => monotone_const)
    (fun q _ hρ B hB => adv_le_typedBound _ B fun hT =>
      aeadDetCtxt_adv Y hc nq q _ hρ dflt B hB (aeadDetCtxt_safeQ_of_typed Y B hT))

end CatCrypt.GameLang.Lib

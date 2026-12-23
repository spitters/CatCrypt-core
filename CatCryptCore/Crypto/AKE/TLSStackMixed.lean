/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSStackShared
public import CatCryptCore.Crypto.PrBadFel
public import CatCryptCore.Crypto.Messaging.SignalStackShared
public import CatCryptCore.Crypto.AKE.TLSSquareGDH

/-!
# The mixed-context probability of the TLS simulator

The TLS simulator `tlsSimProt A` over the key functionality `F_AKEImpK` with uniform keys
reaches a mixed context (`Mixed`: a completed and a compromised session of one context with one
key) with probability at most `n * (n + 1) / |Sec|` after `n` activations.

The argument is an invariant on the first components of the keys (`KeySep`). The first
component of a completed key is neither a value of the key-derivation table at a `cap` input
(`capL`) nor `default`; the first component of a compromised key is such a value or `default`.
The invariant excludes a mixed context. A step breaks it only when

* a fresh `cap` value of the table hits the first component of a completed key: at most
  `k` completed sessions after `k` activations (each has a notice), probability at most
  `k / |Sec|`, and
* a fresh key of the functionality has its first component among the at most `k + 1` `cap`
  values of the table or `default`, probability at most `(k + 2) / |Sec|`.

A step draws at most one `cap` value (`keysK` derives one, a `kdf` query at most one) and adds
at most one notice. The bound per activation `k` is `(2 * k + 2) / |Sec|`, and
`∑ k < n, (2 * k + 2) = n * (n + 1)`. The constant `n * n / |Sec|` is not reached by this
count, since one activation can draw both a `cap` value and a fresh key.

## Main definitions

- `capL`: the values of the key-derivation table at `cap` inputs.
- `KeySep`: the invariant on the first components of completed and compromised keys.

## Main results

- `not_mixed_of_keySep`: the invariant excludes a mixed context.
- `simO_keySep_le`: one step breaks the invariant with probability at most the count above.
- `tls_mixed_prBad_le`: the probability of a mixed context is at most `n * (n + 1) / |Sec|`.
- `tls_stack_ucRealizes_FSCN₁_num`: `tls_stack_ucRealizes_FSCN₁` with this number in place of
  the mixed-context probability.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCChanSMTLSMixedBound

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareGDH (simO simO_core fStepD fAdvD RecNoticed fStepD_frame
  uniform_list_le uniform_tkey simInit_eq)
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt PureNF)
open CatCrypt.Crypto.Messaging.SignalStackShared (Mixed mixedB mixedB_eq_true)
open scoped ENNReal

/-! ## The invariant -/

section Inv

variable {Tr W Sec : Type}

/-- The values of the key-derivation table `ro` at `cap` inputs. -/
def capL (ro : List (TInp Tr W × Sec)) : List Sec :=
  (ro.filter fun p => decide (p.1.lbl = .cap)).map Prod.snd

/-- The `cap` values of a table with one more entry. -/
theorem capL_cons (i : TInp Tr W) (v : Sec) (ro : List (TInp Tr W × Sec)) :
    capL ((i, v) :: ro) = if i.lbl = .cap then v :: capL ro else capL ro := by
  by_cases hi : i.lbl = .cap <;> simp [capL, hi]

/-- A value recorded at a `cap` input is a `cap` value. -/
theorem mem_capL_of_lookup [DecidableEq Tr] [DecidableEq W] {ro : List (TInp Tr W × Sec)}
    {i : TInp Tr W} {v : Sec} (h : ro.lookup i = some v) (hi : i.lbl = .cap) : v ∈ capL ro := by
  induction ro with
  | nil => simp at h
  | cons p ro ih =>
    obtain ⟨j, w⟩ := p
    rw [capL_cons]
    by_cases hij : i = j
    · subst hij
      simp [List.lookup] at h
      simp [hi, h]
    · have h' : ro.lookup i = some v := by grind
      split_ifs
      · exact List.mem_cons_of_mem _ (ih h')
      · exact ih h'

variable [Inhabited Sec]

/-- A record is separated by the list `L` of values: the first component of a completed key is
not in `L` and not `default`, that of a compromised key is in `L` or `default`. -/
def RecOK (L : List Sec) (r : Rec (TKey Sec)) : Prop :=
  (r.status = .completed → ∀ k, r.key = some k → k.1 ∉ L ∧ k.1 ≠ default) ∧
    (r.status = .compromised → ∀ k, r.key = some k → k.1 ∈ L ∨ k.1 = default)

/-- **The invariant**: every record of the functionality is separated by `L`. -/
def KeySep (L : List Sec) (f : St (TKey Sec)) : Prop :=
  ∀ x r, f.recs x = some r → RecOK L r

/-- The invariant excludes a mixed context. -/
theorem not_mixed_of_keySep {L : List Sec} {f : St (TKey Sec)} (h : KeySep L f) : ¬ Mixed f := by
  rintro ⟨x, y, rx, ry, k, hx, hy, hcx, hcy, -, hkx, hky⟩
  have h1 := (h x rx hx).1 hcx k hkx
  have h2 := (h y ry hy).2 hcy k hky
  grind

/-- The first components of the completed keys of the noticed sessions. -/
def compL (f : St (TKey Sec)) : List Sec :=
  f.notices.filterMap fun n => match f.recs (n.sid, n.pid) with
    | some r => if r.status = .completed then r.key.map Prod.fst else none
    | none => none

omit [Inhabited Sec] in
/-- The completed keys of a state whose records are noticed are in `compL`. -/
theorem mem_compL {f : St (TKey Sec)} (hN : RecNoticed f) {x : Inst} {r : Rec (TKey Sec)}
    {k : TKey Sec} (hx : f.recs x = some r) (hc : r.status = .completed) (hk : r.key = some k) :
    k.1 ∈ compL f := by
  obtain ⟨n, hn, h1, h2⟩ := hN x (by simp [hx])
  refine List.mem_filterMap.mpr ⟨n, hn, ?_⟩
  have : (n.sid, n.pid) = x := by grind
  simp [this, hx, hc, hk]

omit [Inhabited Sec] in
/-- An element of `compL` is the first component of a completed key. -/
theorem exists_of_mem_compL {f : St (TKey Sec)} {v : Sec} (hv : v ∈ compL f) :
    ∃ x r k, f.recs x = some r ∧ r.status = .completed ∧ r.key = some k ∧ k.1 = v := by
  obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp hv
  split at hn
  · rename_i r hr
    split_ifs at hn with hc
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hn
    exact ⟨_, r, k, hr, hc, hk, rfl⟩
  · simp at hn

/-- A proposal of the simulator is separated: the key of a `newKey` event has its first
component in `L` or equal to `default`. -/
def PropOK (L : List Sec) : FEv (TKey Sec) → Prop
  | .inr (.newKey _ _ k) => k.1 ∈ L ∨ k.1 = default
  | .inr (.newKeyUnlinked _ _ k) => k.1 ∈ L ∨ k.1 = default
  | _ => True

/-- The invariant at `L` is kept by a record separated by `L`. -/
theorem keySep_setRec {L : List Sec} {f : St (TKey Sec)} (h : KeySep L f) (x : Inst)
    {r : Rec (TKey Sec)} (hr : RecOK L r) : KeySep L (setRec f x r) := by
  intro y q hy
  by_cases hyx : y = x
  · subst hyx
    simp [setRec] at hy
    grind
  · exact h y q (by simpa [setRec, hyx] using hy)

/-- `impersonate` keeps the invariant. -/
theorem keySep_impStep {L : List Sec} {f : St (TKey Sec)} (h : KeySep L f) (x : Inst) :
    KeySep L (impStep f x) := by
  unfold impStep
  split
  · split_ifs with hc
    · refine keySep_setRec h x ⟨fun hs => by simp at hs, fun _ k hk => ?_⟩
      simp only at hk
      simp [hk] at hc
    · exact h
  · exact h

/-- `newKey` keeps the invariant for a separated proposal and a separated fresh key. -/
theorem keySep_newKeyStep {L : List Sec} {f : St (TKey Sec)} (h : KeySep L f) (x : Inst)
    {k kf : TKey Sec} (hk : k.1 ∈ L ∨ k.1 = default) (hkf : kf.1 ∉ L) (hkd : kf.1 ≠ default) :
    KeySep L (newKeyStep f x k kf) := by
  unfold newKeyStep
  split
  · split_ifs with hn hE
    · refine keySep_setRec h x ⟨fun hs => by simp at hs, fun _ k' hk' => ?_⟩
      dsimp only at hk'
      obtain rfl := Option.some_injective _ hk'
      simp only [newKeyVal, hE, ↓reduceIte]
      exact hk
    · refine keySep_setRec h x ⟨fun _ k' hk' => ?_, fun hs => by simp at hs⟩
      dsimp only at hk'
      obtain rfl := Option.some_injective _ hk'
      unfold newKeyVal
      simp only [hE, ↓reduceIte]
      split
      · rename_i p hp
        split_ifs with hP
        · cases hpk : p.key with
          | none => simp [hkf, hkd]
          | some kp => simpa using (h _ p hp).1 hP.2.2 kp hpk
        · exact ⟨hkf, hkd⟩
      · exact ⟨hkf, hkd⟩
    · exact h
  · exact h

/-- `newKeyUnlinked` keeps the invariant for a separated proposal and a separated fresh key. -/
theorem keySep_newKeyFreshStep {L : List Sec} {f : St (TKey Sec)} (h : KeySep L f) (x : Inst)
    {k kf : TKey Sec} (hk : k.1 ∈ L ∨ k.1 = default) (hkf : kf.1 ∉ L) (hkd : kf.1 ≠ default) :
    KeySep L (newKeyFreshStep f x k kf) := by
  unfold newKeyFreshStep
  split
  · split_ifs with hn hE
    · refine keySep_setRec h x ⟨fun hs => by simp at hs, fun _ k' hk' => ?_⟩
      dsimp only at hk'
      obtain rfl := Option.some_injective _ hk'
      exact hk
    · refine keySep_setRec h x ⟨fun _ k' hk' => ?_, fun hs => by simp at hs⟩
      dsimp only at hk'
      obtain rfl := Option.some_injective _ hk'
      exact ⟨hkf, hkd⟩
    · exact h
  · exact h

/-- **A step of the functionality keeps the invariant** for a separated proposal and a fresh
key whose first component is neither in `L` nor `default`. -/
theorem keySep_fStepD {L : List Sec} {f : St (TKey Sec)} (g : FEv (TKey Sec)) (kf : TKey Sec)
    (h : KeySep L f) (hg : PropOK L g) (hkf : kf.1 ∉ L) (hkd : kf.1 ≠ default) :
    KeySep L (fStepD f g kf).1 := by
  rcases g with hg' | a
  · cases hg' with
    | newSession sid pid peer role =>
      simp only [fStepD, honStep, addSession]
      split_ifs
      · exact h
      · intro y q hy
        by_cases hyx : y = (sid, pid)
        · subst hyx
          simp only [Function.update_self, Option.some.injEq] at hy
          subst hy
          exact ⟨fun hs => by simp at hs, fun hs => by simp at hs⟩
        · simp only [ne_eq, hyx, not_false_eq_true, Function.update_of_ne] at hy
          exact h y q hy
    | getKey sid pid => exact h
  · cases a with
    | idle => exact h
    | poll =>
      have hr : (pollStep f).1.recs = f.recs := by unfold pollStep; split <;> rfl
      intro y q hy
      exact h y q (by simpa [fStepD, fAdvD, hr] using hy)
    | corrupt pid => exact h
    | impersonate sid pid =>
      simp only [fStepD, fAdvD, impStepOf]
      split
      · split_ifs
        · exact keySep_impStep h _
        · exact h
      · exact h
    | newKey sid pid k => exact keySep_newKeyStep h _ hg hkf hkd
    | newKeyUnlinked sid pid k => exact keySep_newKeyFreshStep h _ hg hkf hkd

end Inv

/-! ## Steps that draw at most one `cap` value -/

section CapStep

variable {Tr W Sec : Type} [Fintype Sec] [Nonempty Sec]

/-- The distribution `μ` draws at most one `cap` value over the list `L`: every outcome has the
list `L` or one value in front of it, and the new value lies in a list `B` disjoint from `L`
with probability at most `|B| / |Sec|`. -/
def CapStep {α : Type} (μ : PMF α) (g : α → List Sec) (L : List Sec) : Prop :=
  (∀ a ∈ μ.support, g a = L ∨ ∃ v, g a = v :: L) ∧
    ∀ B : List Sec, (∀ v ∈ B, v ∉ L) →
      μ.toOuterMeasure {a | ∃ v ∈ B, v ∈ g a} ≤ B.length * (Fintype.card Sec : ℝ≥0∞)⁻¹

omit [Nonempty Sec] in
/-- A distribution whose outcomes keep `L` is a `CapStep`. -/
theorem capStep_of_eq {α : Type} {μ : PMF α} {g : α → List Sec} {L : List Sec}
    (h : ∀ a ∈ μ.support, g a = L) : CapStep μ g L := by
  refine ⟨fun a ha => Or.inl (h a ha), fun B hB => ?_⟩
  have : μ.toOuterMeasure {a | ∃ v ∈ B, v ∈ g a} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro a ha ⟨v, hv, hva⟩
    rw [h a ha] at hva
    exact hB v hv hva
  rw [this]
  exact zero_le

omit [Nonempty Sec] in
/-- A bind whose continuations are `CapStep`s is a `CapStep`. -/
theorem capStep_bind {α β : Type} {μ : PMF α} {f : α → PMF β} {g : β → List Sec}
    {L : List Sec} (h : ∀ a ∈ μ.support, CapStep (f a) g L) : CapStep (μ.bind f) g L := by
  refine ⟨fun b hb => ?_, fun B hB => ?_⟩
  · obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
    exact (h a ha).1 b hb
  · rw [PMF.toOuterMeasure_bind_apply]
    calc _ ≤ ∑' a, μ a * (B.length * (Fintype.card Sec : ℝ≥0∞)⁻¹) := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : a ∈ μ.support
          · gcongr
            exact (h a ha).2 B hB
          · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul, zero_mul]
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Nonempty Sec] in
/-- A `CapStep` followed by continuations that keep its list is a `CapStep`. -/
theorem capStep_bind_after {α β : Type} {μ : PMF α} {f : α → PMF β} {g₀ : α → List Sec}
    {g : β → List Sec} {L : List Sec} (h : CapStep μ g₀ L)
    (hf : ∀ a ∈ μ.support, ∀ b ∈ (f a).support, g b = g₀ a) : CapStep (μ.bind f) g L := by
  refine ⟨fun b hb => ?_, fun B hB => ?_⟩
  · obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hb
    rw [hf a ha b hb]
    exact h.1 a ha
  · rw [PMF.toOuterMeasure_bind_apply]
    refine le_trans ?_ (h.2 B hB)
    rw [PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun a => ?_
    by_cases ha : a ∈ μ.support
    · by_cases hs : a ∈ {a | ∃ v ∈ B, v ∈ g₀ a}
      · rw [Set.indicator_of_mem hs]
        calc μ a * _ ≤ μ a * 1 := by
              gcongr
              rw [PMF.toOuterMeasure_apply]
              exact (tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans
                (le_of_eq (f a).tsum_coe)
          _ = μ a := mul_one _
      · rw [Set.indicator_of_notMem hs]
        have : (f a).toOuterMeasure {b | ∃ v ∈ B, v ∈ g b} = 0 := by
          rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
          rintro b hb ⟨v, hv, hvb⟩
          rw [hf a ha b hb] at hvb
          exact hs ⟨v, hv, hvb⟩
        rw [this, mul_zero]
    · rw [(PMF.apply_eq_zero_iff μ a).mpr ha, zero_mul]
      exact zero_le

omit [Nonempty Sec] in
/-- The image of a `CapStep`. -/
theorem capStep_map {α β : Type} {μ : PMF α} (f : α → β) {g : β → List Sec} {L : List Sec}
    (h : CapStep μ (fun a => g (f a)) L) : CapStep (μ.map f) g L := by
  refine ⟨fun b hb => ?_, fun B hB => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    exact h.1 a ha
  · rw [PMF.toOuterMeasure_map_apply]
    exact h.2 B hB

variable [DecidableEq Tr] [DecidableEq W]

/-- A lookup of the table at an input that is not `cap` keeps its `cap` values. -/
theorem capL_roAt_of_ne {ro : List (TInp Tr W × Sec)} {i : TInp Tr W} (hi : i.lbl ≠ .cap) :
    ∀ q ∈ (roAt ro i).support, capL q.2 = capL ro := by
  intro q hq
  unfold roAt at hq
  split at hq
  · simp at hq
    simp [hq]
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    simp [capL, hi]

/-- A lookup of the table draws at most one `cap` value. -/
theorem capStep_roAt (ro : List (TInp Tr W × Sec)) (i : TInp Tr W) :
    CapStep (roAt ro i) (fun q => capL q.2) (capL ro) := by
  unfold roAt
  split
  · exact capStep_of_eq (fun q hq => by simp at hq; simp [hq])
  · refine capStep_map _ ⟨fun v _ => ?_, fun B hB => ?_⟩
    · by_cases hi : i.lbl = .cap
      · exact Or.inr ⟨v, by simp [capL_cons, hi]⟩
      · exact Or.inl (by simp [capL_cons, hi])
    · refine le_trans (MeasureTheory.measure_mono ?_)
        (uniform_list_le (fun a => {a}) (fun _ => Set.subsingleton_singleton) B)
      rintro v ⟨w, hw, hwv⟩
      refine ⟨w, hw, ?_⟩
      by_cases hi : i.lbl = .cap
      · simp only [capL_cons, hi, ↓reduceIte, List.mem_cons] at hwv
        rcases hwv with rfl | hwv
        · rfl
        · exact absurd hwv (hB w hw)
      · simp only [capL_cons, hi, ↓reduceIte] at hwv
        exact absurd hwv (hB w hw)

/-- The answer of a lookup of the table at a `cap` input is a `cap` value of the new table. -/
theorem mem_capL_roAt {ro : List (TInp Tr W × Sec)} {i : TInp Tr W} (hi : i.lbl = .cap) :
    ∀ q ∈ (roAt ro i).support, q.1 ∈ capL q.2 := by
  intro q hq
  unfold roAt at hq
  split at hq
  · rename_i v hl
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    exact mem_capL_of_lookup hl hi
  · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    simp [capL_cons, hi]

end CapStep

/-! ## The steps of the simulator -/

section Sim

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

omit [Fintype S] [Nonempty S] [DecidableEq Sec] [Inhabited Sec] in
/-- The key of `keysK` has its first component among the `cap` values of the new table, and
`keysK` draws at most one `cap` value. -/
theorem capStep_keysK (ro : List (TInp Tr W × Sec)) (x : Inst) (tSF : Tr) (Z : W) (cf : Sec) :
    CapStep (keysK lazyKDF A ro x tSF Z cf) (fun k => capL k.2) (capL ro) ∧
      ∀ k ∈ (keysK lazyKDF A ro x tSF Z cf).support, k.1.1 ∈ capL k.2 := by
  unfold keysK
  have hc : CapStep (lazyKDF.derive ro x ⟨.cap, tSF, Z⟩) (fun a => capL a.2) (capL ro) :=
    capStep_roAt ro _
  refine ⟨capStep_bind_after hc ?_, fun k hk => ?_⟩
  · intro a _ k hk
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨b, hb, c, hc, d, hd, rfl⟩ := hk
    change capL d.2 = capL a.2
    rw [capL_roAt_of_ne (by simp) d hd, capL_roAt_of_ne (by simp) c hc,
      capL_roAt_of_ne (by simp) b hb]
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := hk
    change a.1 ∈ capL d.2
    rw [capL_roAt_of_ne (by simp) d hd, capL_roAt_of_ne (by simp) c hc,
      capL_roAt_of_ne (by simp) b hb]
    exact mem_capL_roAt rfl a ha

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The draw of a signing key keeps the key-derivation state. -/
theorem ltAt_ro {T : Type} (s : TRStT S W Tr VK SK Sec T) (pid : PartyId) :
    ∀ l ∈ (ltAt A s pid).support, l.2.ro = s.ro := by
  intro l hl
  unfold ltAt at hl
  split at hl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    rfl
  · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl
    rfl

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- `hello` keeps the key-derivation state. -/
theorem helloStep_ro {T : Type} (s : TRStT S W Tr VK SK Sec T) (x : Inst) :
    ∀ q ∈ (helloStep A s x).support, q.2.ro = s.ro := by
  intro q hq
  unfold helloStep at hq
  repeat' split at hq
  all_goals first
    | (simp only [PMF.support_pure, Set.mem_singleton_iff] at hq; subst hq; rfl)
    | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq; rfl)

omit [DecidableEq Sec] [Inhabited Sec] in
/-- The server step keeps the `cap` values of the table. -/
theorem capL_srvRecvK (s : TRSt S W Tr VK SK Sec) (x : Inst) (X : W) :
    ∀ q ∈ (srvRecvK lazyKDF A s x X).support, capL q.2.ro = capL s.ro := by
  intro q hq
  unfold srvRecvK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
      obtain ⟨l, hl, y, -, σ, -, sf, hsf, cf, hcf, rfl⟩ := hq
      change capL cf.2 = _
      rw [capL_roAt_of_ne (by simp) cf hcf, capL_roAt_of_ne (by simp) sf hsf, ltAt_ro A s _ l hl]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rfl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl

omit [Fintype S] [Nonempty S] [Inhabited Sec] in
/-- The client check keeps the `cap` values of the table. -/
theorem capL_cliCheckK (s : TRSt S W Tr VK SK Sec) (x : Inst) (Y : W) (σ : Sig) (sf : Sec) :
    ∀ q ∈ (cliCheckK lazyKDF A true s x Y σ sf).support, capL q.2.ro = capL s.ro := by
  intro q hq
  unfold cliCheckK at hq
  split at hq
  · split_ifs at hq
    · simp only [PMF.mem_support_bind_iff] at hq
      obtain ⟨l, hl, sv, hsv, hq⟩ := hq
      split_ifs at hq
      · obtain ⟨cf, hcf, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        change capL cf.2 = _
        rw [capL_roAt_of_ne (by simp) cf hcf, capL_roAt_of_ne (by simp) sv hsv,
          ltAt_ro A s _ l hl]
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        change capL sv.2 = _
        rw [capL_roAt_of_ne (by simp) sv hsv, ltAt_ro A s _ l hl]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rfl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
    subst hq
    rfl

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- The delivery of a key draws at most one `cap` value and proposes a separated key. -/
theorem capStep_deliver (rs : TRSt S W Tr VK SK Sec) (inp : Inst → Option (TInp Tr W))
    (x : Inst) (tSF : Tr) (Z : W) (cf : Sec) (o : TOut W VK SK Sig Sec) :
    CapStep (deliver A rs inp x tSF Z cf o) (fun q => capL q.1.1.ro) (capL rs.ro) ∧
      ∀ q ∈ (deliver A rs inp x tSF Z cf o).support, ∀ g, q.2 = .inl g →
        PropOK (capL q.1.1.ro) g := by
  unfold deliver
  split
  · split_ifs
    · obtain ⟨hk1, hk2⟩ := capStep_keysK A rs.ro x tSF Z cf
      refine ⟨capStep_map _ hk1, fun q hq g hg => ?_⟩
      obtain ⟨k, hk, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      simp only [Sum.inl.injEq] at hg
      subst hg
      exact Or.inl (hk2 k hk)
    all_goals
      refine ⟨capStep_of_eq fun q hq => ?_, fun q hq g hg => ?_⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        rfl
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
        subst hq
        simp only [Sum.inl.injEq] at hg
        subst hg
        exact Or.inr rfl
  · refine ⟨capStep_of_eq fun q hq => ?_, fun q hq g hg => ?_⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rfl
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      cases hg

/-- **A step of the simulator draws at most one `cap` value and proposes separated keys.** -/
theorem capStep_simCore (s : TSimSt S W Tr VK SK Sig Sec) (e : TOEv W Tr Sig Sec) :
    CapStep (simCore A s e) (fun q => capL q.1.1.ro) (capL s.1.ro) ∧
      ∀ q ∈ (simCore A s e).support, ∀ g, q.2 = .inl g → PropOK (capL q.1.1.ro) g := by
  rcases e with h | ev
  · refine ⟨capStep_map _ (capStep_of_eq fun p hp => ?_), fun q hq g hg => ?_⟩
    · cases h with
      | newSession sid pid peer role =>
        simp only [realHonK] at hp
        split_ifs at hp
        · obtain ⟨_, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
          simp only [lazyKDF, PMF.support_pure, Set.mem_singleton_iff] at ht
          subst ht
          rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
          subst hp
          rfl
      | getKey sid pid =>
        simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        rfl
    · obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      simp only [Sum.inl.injEq] at hg
      subst hg
      trivial
  · cases ev with
    | corrupt pid =>
      simp only [simCore]
      split_ifs
      · refine ⟨capStep_of_eq fun q hq => ?_, fun q hq g hg => ?_⟩
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          cases hg
      · refine ⟨capStep_map _ (capStep_of_eq fun p hp => ?_), fun q hq g hg => ?_⟩
        · unfold corruptK at hp
          split_ifs at hp
          obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
          exact congrArg capL (ltAt_ro A _ _ l hl)
        · obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
          simp only [Sum.inl.injEq] at hg
          subst hg
          trivial
    | srvRecv sid pid X =>
      simp only [simCore, simSrvRecv]
      refine ⟨capStep_map _ (capStep_of_eq fun p hp => ?_), fun q hq g hg => ?_⟩
      · split_ifs
        · exact capL_srvRecvK A _ _ _ p hp
        · exact capL_srvRecvK A _ _ _ p hp
      · obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        split_ifs at hg
        simp only [Sum.inl.injEq] at hg
        subst hg
        trivial
    | cliRecv sid pid Y σ sf =>
      simp only [simCore]
      refine ⟨capStep_bind fun c hc => ?_, fun q hq g hg => ?_⟩
      · have hc' := capL_cliCheckK A _ _ _ _ _ c hc
        split
        · rw [← hc']
          exact (capStep_deliver A _ _ _ _ _ _ _).1
        · exact capStep_of_eq fun q hq => by
            simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
            subst hq
            exact hc'
      · obtain ⟨c, -, hq⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
        split at hq
        · exact (capStep_deliver A _ _ _ _ _ _ _).2 q hq g hg
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          cases hg
    | srvFin sid pid cfin =>
      simp only [simCore]
      split
      · exact capStep_deliver A _ _ _ _ _ _ _
      · refine ⟨capStep_of_eq fun q hq => ?_, fun q hq g hg => ?_⟩
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
          subst hq
          cases hg
    | kdf i =>
      simp only [simCore, realAdvK]
      refine ⟨capStep_map _ (capStep_map _ (capStep_roAt _ i)), fun q hq g hg => ?_⟩
      obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      cases hg
    | pub pid =>
      simp only [simCore, realAdvK]
      refine ⟨capStep_map _ (capStep_map _ (capStep_of_eq fun l hl => ?_)), fun q hq g hg => ?_⟩
      · exact congrArg capL (ltAt_ro A _ _ l hl)
      · obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        cases hg
    | hello sid pid =>
      simp only [simCore, realAdvK]
      refine ⟨capStep_map _ (capStep_of_eq fun p hp => ?_), fun q hq g hg => ?_⟩
      · exact congrArg capL (helloStep_ro A _ _ p hp)
      · obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        cases hg
    | idle | poll =>
      simp only [simCore, realAdvK]
      refine ⟨capStep_map _ (capStep_of_eq fun p hp => ?_), fun q hq g hg => ?_⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        rfl
      · obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        cases hg

omit [DecidableEq Sec] [Inhabited Sec] in
/-- The first component of a uniform key is uniform. -/
theorem uniform_tkey_fst_le (M : List Sec) :
    (PMF.uniformFintype (TKey Sec)).toOuterMeasure {k | k.1 ∈ M} ≤
      M.length * (Fintype.card Sec : ℝ≥0∞)⁻¹ := by
  have hm : (PMF.uniformFintype (TKey Sec)).map Prod.fst = PMF.uniformFintype Sec := by
    have hc : ∀ a : Sec, PMF.map (fun _ : Sec => a) (PMF.uniformFintype Sec) = PMF.pure a :=
      fun a => PMF.map_const _ _
    rw [uniform_tkey]
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const, hc, PMF.bind_pure]
  have h := uniform_list_le (S := Sec) (fun a => {a}) (fun _ => Set.subsingleton_singleton) M
  rw [← hm, PMF.toOuterMeasure_map_apply] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext k
  simp

/-- **One step of the simulated world keeps the counters and the noticed records.** -/
theorem simO_support (t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (hN : RecNoticed t.2) :
    ∀ x ∈ (simO A t e).support, RecNoticed x.2.2 ∧
      x.2.2.notices.length ≤ t.2.notices.length + 1 ∧
      (capL x.2.1.1.ro).length ≤ (capL t.1.1.ro).length + 1 := by
  intro x hx
  rw [simO_core] at hx
  obtain ⟨q, hq, hx⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  have hlen : (capL q.1.1.ro).length ≤ (capL t.1.1.ro).length + 1 := by
    rcases (capStep_simCore A t.1 e).1.1 q hq with h | ⟨v, h⟩ <;> simp [h]
  obtain ⟨s', g | o⟩ := q
  · obtain ⟨kf, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    obtain ⟨h1, h2⟩ := fStepD_frame t.2 g kf hN
    exact ⟨h2, h1, hlen⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hN, by grind, hlen⟩

/-- **One step of the simulated world breaks the invariant with probability at most
`(|compL| + |capL| + 2) / |Sec|`.** -/
theorem simO_keySep_le (t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec))
    (e : TOEv W Tr Sig Sec) (hN : RecNoticed t.2) (hs : KeySep (capL t.1.1.ro) t.2) :
    (simO A t e).toOuterMeasure {x | ¬ KeySep (capL x.2.1.1.ro) x.2.2} ≤
      (((compL t.2).length + (capL t.1.1.ro).length + 2 : ℕ) : ℝ≥0∞) *
        (Fintype.card Sec : ℝ≥0∞)⁻¹ := by
  obtain ⟨hC, hP⟩ := capStep_simCore A t.1 e
  have hdis : ∀ v ∈ compL t.2, v ∉ capL t.1.1.ro := fun v hv => by
    obtain ⟨x, r, k, hx, hc, hk, rfl⟩ := exists_of_mem_compL hv
    exact ((hs x r hx).1 hc k hk).1
  have hE := hC.2 (compL t.2) hdis
  set E := {q : TSimSt S W Tr VK SK Sig Sec × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) |
    ∃ v ∈ compL t.2, v ∈ capL q.1.1.ro} with hEdef
  set K : ℝ≥0∞ := (((capL t.1.1.ro).length + 2 : ℕ) : ℝ≥0∞) * (Fintype.card Sec : ℝ≥0∞)⁻¹
  rw [simO_core, PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum
    (g := fun q => E.indicator (simCore A t.1 e) q + simCore A t.1 e q * K)
    fun q => ?_).trans ?_
  · dsimp only
    by_cases hq : q ∈ (simCore A t.1 e).support
    swap
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hq, zero_mul]
      exact zero_le
    by_cases hqE : q ∈ E
    · rw [Set.indicator_of_mem hqE]
      refine le_trans ?_ le_self_add
      calc _ ≤ simCore A t.1 e q * 1 := by
            gcongr
            rw [PMF.toOuterMeasure_apply]
            exact (tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans
              (le_of_eq (PMF.tsum_coe _))
        _ = _ := mul_one _
    rw [Set.indicator_of_notMem hqE, zero_add]
    gcongr
    have hsub : ∀ w ∈ capL t.1.1.ro, w ∈ capL q.1.1.ro := fun w hw => by
      rcases hC.1 q hq with h | ⟨v, h⟩ <;> simp [h, hw]
    have hlen : (capL q.1.1.ro).length ≤ (capL t.1.1.ro).length + 1 := by
      rcases hC.1 q hq with h | ⟨v, h⟩ <;> simp [h]
    have hs' : KeySep (capL q.1.1.ro) t.2 := fun x r hx => by
      refine ⟨fun hc k hk => ⟨fun hm => hqE ⟨k.1, mem_compL hN hx hc hk, hm⟩,
        ((hs x r hx).1 hc k hk).2⟩, fun hc k hk => ?_⟩
      rcases (hs x r hx).2 hc k hk with h | h
      · exact Or.inl (hsub _ h)
      · exact Or.inr h
    obtain ⟨s', g | o⟩ := q
    · rw [PMF.toOuterMeasure_map_apply]
      refine (MeasureTheory.measure_mono ?_).trans
        ((uniform_tkey_fst_le (default :: capL s'.1.ro)).trans ?_)
      · intro kf hkf
        by_contra hn
        simp only [Set.mem_ofPred_eq, List.mem_cons, not_or] at hn
        exact hkf (keySep_fStepD g kf hs' (hP _ hq g rfl) hn.2 hn.1)
      · simp only [List.length_cons, K]
        gcongr ?_ * _
        dsimp only at hlen
        exact_mod_cast (by omega : (capL s'.1.ro).length + 1 ≤ (capL t.1.1.ro).length + 2)
    · have : (PMF.pure (Sum.inr o, ((s', t.2) : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
          : PMF (TOOut W VK SK Sig Sec × _)).toOuterMeasure
          {x | ¬ KeySep (capL x.2.1.1.ro) x.2.2} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_pure, Set.disjoint_singleton_left]
        exact fun hn => hn hs'
      simp only [this]
      exact zero_le
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ← PMF.toOuterMeasure_apply]
  refine (add_le_add hE le_rfl).trans (le_of_eq ?_)
  simp only [K]
  rw [← add_mul]
  congr 1
  push_cast
  ring

end Sim

/-! ## The bound -/

section Bound

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]

/-- The flag of a broken invariant. -/
noncomputable def sepB (u : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) : Bool :=
  @decide (¬ KeySep (capL u.1.1.ro) u.2) (Classical.propDecidable _)

/-- A step of the simulated world as the system of the statement accepts a flag with the
probability of the event under `simO`. -/
theorem prTrue_step_eq (A : TLSAlg S W Tr VK SK Sig Sec)
    (t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (b : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec) → Bool) (h : Heap) :
    prTrue (SPComp.bind (((tlsSimProt A).withSub
        (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)).step t e)
        fun p => SPComp.pure (b p.1)) h =
      (simO A t e).toOuterMeasure {x | b x.2 = true} := by
  have hP := simWorld_pureNF A t e
  have heq : ((tlsSimProt A).withSub
      (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)).step t e = liftPMF hP.pmf :=
    hP.eq_liftPMF
  rw [heq]
  change prTrue (SPComp.map (fun p => b p.1) (liftPMF hP.pmf)) h = _
  rw [map_liftPMF, prTrue_liftPMF_toOuterMeasure, PMF.toOuterMeasure_map_apply]
  change _ = (hP.pmf.map Prod.swap).toOuterMeasure _
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- An outcome of a step of the system of the statement is in the support of `simO`. -/
theorem mem_simO_of_isOutcome (A : TLSAlg S W Tr VK SK Sig Sec)
    (t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (p : (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) × TOOut W VK SK Sig Sec)
    (hp : IsOutcome (((tlsSimProt A).withSub
        (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)).step t e) p) :
    (p.2, p.1) ∈ (simO A t e).support := by
  have hP := simWorld_pureNF A t e
  have heq : ((tlsSimProt A).withSub
      (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)).step t e = liftPMF hP.pmf :=
    hP.eq_liftPMF
  rw [heq] at hp
  change (p.2, p.1) ∈ (hP.pmf.map Prod.swap).support
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨p, AKE.X3DHSquarePrekey.mem_support_of_isOutcome_liftPMF' hp, rfl⟩

/-- `∑ k < n, (2 * k + 2) = n * (n + 1)`. -/
theorem sum_range_two_mul_add_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 2) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **The mixed-context probability of the TLS simulator.** For every environment `Z` with `n`
activations, the run of `Z` against the TLS simulator over `F_AKEImpK` with uniform keys and
the impersonation predicate `srvImp` reaches a mixed context with probability at most
`n * (n + 1) / |Sec|`. -/
theorem tls_mixed_prBad_le (A : TLSAlg S W Tr VK SK Sig Sec) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    prBad ((tlsSimProt A).withSub (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true))
        (fun u => mixedB u.2) Z ≤
      Z.input.rounds * (Z.input.rounds + 1) * (Fintype.card Sec : ℝ≥0∞)⁻¹ := by
  have h0 : ((tlsSimProt A).withSub
      (F_AKEImpK (fun _ => SPComp.sample (TKey Sec)) srvImp true)).init =
      ((tInitK lazyKDF, fun _ => none, none), initSt) := simInit_eq A
  refine (prBad_mono _ (bad' := sepB) (fun u hu => by
    have hm := mixedB_eq_true.mp hu
    simp only [sepB, decide_eq_true_eq]
    exact fun hs => not_mixed_of_keySep hs hm) Z).trans ?_
  let c : ℝ≥0∞ := (Fintype.card Sec : ℝ≥0∞)⁻¹
  let ε : ℕ → ℝ≥0∞ := fun k => ((2 * k + 2 : ℕ) : ℝ≥0∞) * c
  have hb := prBad_le_of_step_potential _ sepB Z
    (fun k u => RecNoticed u.2 ∧ u.2.notices.length ≤ k ∧ (capL u.1.1.ro).length ≤ k)
    (fun k _ _ => ε k) (fun k _ => ∑ i ∈ Finset.Ico k Z.input.rounds, ε i)
    (by rw [h0]; exact ⟨fun y hy => by simp [initSt] at hy, by simp [initSt],
      by simp [tInitK, lazyKDF, capL]⟩)
    (by
      rw [h0]
      simp only [sepB, decide_eq_false_iff_not, not_not]
      intro x r hx
      simp [initSt] at hx)
    (fun k t e p _ hI _ hp _ => by
      obtain ⟨h1, h2, h3⟩ := simO_support A t e hI.1 _ (mem_simO_of_isOutcome A t e p hp)
      dsimp only at h1 h2 h3
      exact ⟨h1, by omega, by omega⟩)
    (fun k t e h _ hI hgood => by
      rw [prTrue_step_eq]
      have hs : KeySep (capL t.1.1.ro) t.2 := by simpa [sepB] using hgood
      have hset : {x : TOOut W VK SK Sig Sec × (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) |
          sepB x.2 = true} = {x | ¬ KeySep (capL x.2.1.1.ro) x.2.2} := by
        ext x
        simp [sepB]
      rw [hset]
      refine (simO_keySep_le A t e hI.1 hs).trans ?_
      have hc : (compL t.2).length ≤ k := (List.length_filterMap_le _ _).trans hI.2.1
      have := hI.2.2
      simp only [ε, c]
      gcongr
      omega)
    (fun k _ _ hkR _ _ => Finset.single_le_sum (f := ε) (fun _ _ => bot_le)
      (Finset.mem_Ico.2 ⟨le_rfl, hkR⟩))
    (fun k _ _ _ hkR _ _ _ _ => (Finset.sum_eq_sum_Ico_succ_bot hkR ε).ge)
  refine hb.trans (le_of_eq ?_)
  rw [← Finset.range_eq_Ico]
  simp only [ε]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_range_two_mul_add_two]
  push_cast
  ring

end Bound

/-! ## The TLS stack with the number -/

section Stack

open CatCrypt.Crypto.UCChanSMTLS CatCrypt.Crypto.UCChanStack CatCrypt.Crypto.UCChanSM
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.AKE.TLSStack
open CatCrypt.Crypto.AKE.TLSSquareSigned (tlsSigBound)
open CatCrypt.Crypto.AKE.TLSSquareGDH
open CatCrypt.Crypto.AKE.RecordView CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

variable {S W Tr VK SK Sig Sec : Type} [Field S] [Fintype S] [SampleableType W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]
  (G : DHGroup S W) (Sg : PSigScheme Tr VK SK Sig) (trs : TrOps Tr W VK Sig Sec)

/-- **The bound of the TLS stack with one transcript per context, with the mixed-context
probability bounded**: `tlsBound₁` with `n * (n + 1) / |Sec|` in place of the probability that
the run of the sharing layer over the TLS simulator reaches a mixed context, `n` the number of
activations of `Z`. -/
noncomputable def tlsBound₁Num (P : Finset PartyId) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  let realV := recRealView D tk nce hd L Sch
  let idealV := recIdealView (Pt := Pt) (Ct := Ct) L Sch
  let Zk := (shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec) realV
    fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).reduceEnv Z
  let Z₁ := (linkMemoImp (K := TKey Sec) (V := V) srvImp (KeySplit.trivial (TKey Sec))).reduceEnv
    ((simSCOver (V := V) (tlsSimProt (tlsDHAlg G Sg trs)) tlsFwd).reduceEnv (.inr .idle) Z)
  tlsSigBound (tlsDHAlg G Sg trs) P
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk) +
    tlsGdhBound G Sg trs Zk.input.rounds
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Zk) +
    tlsCollBound S Zk.input.rounds +
    (Z.input.rounds * (Fintype.card (TKey Sec) : ℝ≥0∞)⁻¹ +
      Z.input.rounds * (Z.input.rounds + 1) * (Fintype.card Sec : ℝ≥0∞)⁻¹) +
    ∑ i ∈ Finset.range Z₁.input.rounds,
      recBound D tk nce hd L Sch (cdUnitDist
        (hopRedImp (KeySplit.trivial (TKey Sec)) srvImp realV (fun _ => idealV) i Z₁))

/-- `tlsBound₁` is at most `tlsBound₁Num`. -/
theorem tlsBound₁_le_num (P : Finset PartyId) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (ζ : Type)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (HOut V ⊕ TOut W VK SK Sig Sec)) ζ) :
    tlsBound₁ G Sg trs P D tk nce hd L Sch ζ Z ≤ tlsBound₁Num G Sg trs P D tk nce hd L Sch ζ Z := by
  simp only [tlsBound₁, tlsBound₁Num]
  gcongr
  have h1 := tls_mixed_prBad_le (tlsDHAlg G Sg trs)
    ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
      (recRealView D tk nce hd L Sch)
      fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).reduceEnv Z)
  rw [prBad_reduceEnv] at h1
  exact h1

/-- **The TLS stack with one transcript per context realizes the transcript functionality with
a notice log behind the TLS simulator on the adversary port** (genuine UC), with the bound
`tlsBound₁Num`: `tls_stack_ucRealizes_FSCN₁` with the mixed-context probability bounded by
`n * (n + 1) / |Sec|`. -/
theorem tls_stack_ucRealizes_FSCN₁_num (hT : TrInj trs) (P : Finset PartyId)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    UCRealizes scHonView
      ((shareLayer (AE := TEv W Tr Sig Sec) (R := TOut W VK SK Sig Sec)
        (recRealView D tk nce hd L Sch)
        fun k => ((recViews_pureNF D tk nce hd L Sch).1 k).2).withSub
        (tlsRealOf (tlsDHAlg G Sg trs)))
      (F_SCN₁Imp srvImp (recRealView D tk nce hd L Sch) (recIdealView L Sch))
      (tlsSimA (tlsDHAlg G Sg trs)) (tlsSimA (tlsDHAlg G Sg trs)).opaque_eqView
      (tlsBound₁Num G Sg trs P D tk nce hd L Sch) := by
  have h := tls_stack_ucRealizes_FSCN₁ G Sg trs hT P D tk nce hd L hn Sch
  unfold UCRealizes RealizesSimPure RealizesSim Realizes at h ⊢
  exact ⟨h.1, fun ζ => (h.2 ζ).mono fun Z => tlsBound₁_le_num G Sg trs P D tk nce hd L Sch ζ Z⟩

end Stack

end CatCrypt.Crypto.UCChanSMTLSMixedBound

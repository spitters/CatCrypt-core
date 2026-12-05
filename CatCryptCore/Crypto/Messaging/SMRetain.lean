/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMScheme

/-!
# Secure-messaging schemes with retained snapshots of older epochs

The module has no counterpart in ACD19 (Alwen, Coretti and Dodis, EUROCRYPT 2019): it is a
proof-internal construction on schemes.

`M.retain K π` is the scheme `M` whose parties keep, for a projection `π` of the corruption
answers, the snapshot `π (M.expose x)` of the state `x` after each opening of an epoch. An
opening pushes a snapshot, a receive trims the snapshots to the newest `K - 1`, and a corruption
returns the answer of `M`, the snapshots and whether the last epoch step of the party was an
opening.

## Why the snapshots suffice

Messages are not delivered in the game of `SMScheme`, so the receiving chain key of a party is
the initial key of its epoch until the party receives the next epoch, and the state after an
opening has the key of the epoch received last. With `π` the projection of a state to its
receiving chain, the keys of the newest `K` received epochs are the snapshots when the last epoch
step was an opening, and the current key followed by the snapshots otherwise.

## The reduction

`A.retainRed K π ΔFS ΔPCS` asks for a corruption right after each opening, which does not change
the game state, and caches the snapshot of the answer, or `default` on a refusal. Two openings
of a party are two epochs apart, so a snapshot kept at counter `e` is of an opening at a counter
`c` with `e ≤ c + 2 * (K - 1)`. If `ΔFS₀ + 2 * (K - 1) ≤ ΔFS`, a corruption that the gate at
`ΔFS` allows is allowed by the gate at `ΔFS₀`, and so were the corruptions after the openings of
all kept snapshots: the cached snapshots are then those of the scheme.

## Main definitions

* `SMRetainSt`, `SMRetainLeak`, `SMScheme.retain`: the states, the corruption answers and the
  scheme with retained snapshots
* `smRetainImpl`, `SMSchemeAdv.retainRed`: the reduction to the corruption game over `M`

## Main results

* `smCorruptGame_retain`, `SMScheme.retain_corruptAdvantage_eq`: the corruption game and
  advantage of `M.retain K π` at `ΔFS` are those of `M` at `ΔFS₀` and the reduction
* `SMSchemeAdv.retainRed_play_isQueryBound`: the reduction asks at most twice the queries
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions

/-! ## The scheme with retained snapshots -/

/-- The state of a party with retained snapshots of older epochs. -/
structure SMRetainSt (St X : Type) where
  /-- The state in the base scheme. -/
  base : St
  /-- The retained snapshots, newest first. -/
  old : List X
  /-- The last epoch step was an opening. -/
  opened : Bool

/-- The answer to a corruption of a party with retained snapshots of older epochs. -/
structure SMRetainLeak (Leak X : Type) where
  /-- The answer to the corruption in the base scheme. -/
  cur : Leak
  /-- The retained snapshots, newest first. -/
  old : List X
  /-- The last epoch step was an opening. -/
  opened : Bool

variable {St Pub Rand W Ct Leak X : Type}

/-- **The scheme with retained snapshots.** An opening pushes the projection `π` of the answer
that a corruption of the new state gets, a receive trims the snapshots to the newest `K - 1`,
and a corruption returns the snapshots with the answer of `M`. -/
noncomputable def SMScheme.retain (M : SMScheme St Pub Rand W Ct Leak) (K : ℕ) (π : Leak → X) :
    SMScheme (SMRetainSt St X) Pub Rand W Ct (SMRetainLeak Leak X) where
  init := SPComp.bind M.init fun i => SPComp.pure (i.1, ⟨i.2.1, [], false⟩, ⟨i.2.2, [], false⟩)
  ratchet x r :=
    (⟨(M.ratchet x.base r).1, π (M.expose (M.ratchet x.base r).1) :: x.old, true⟩,
      (M.ratchet x.base r).2)
  recv x T := ⟨M.recv x.base T, x.old.take (K - 1), false⟩
  send x m := (M.send x.base m).map fun y => (⟨y.1, x.old, x.opened⟩, y.2)
  expose x := ⟨M.expose x.base, x.old, x.opened⟩
  idealCt := M.idealCt

/-! ## The reduction -/

/-- The snapshot of a corruption answer: the projection `π` of the answer, or `default` on a
refusal. -/
def SMSchemeAns.snapshot [Inhabited X] (π : Leak → X) : SMSchemeAns Pub Ct Leak → X
  | .state σ => π σ
  | _ => default

/-- An answer of the base game completed with the cache `c` of snapshots and opening flag. -/
def SMSchemeAns.withRetained (c : List X × Bool) :
    SMSchemeAns Pub Ct Leak → SMSchemeAns Pub Ct (SMRetainLeak Leak X) :=
  SMSchemeAns.map id id fun σ => ⟨σ, c.1, c.2⟩

/-- The step of the reduction from the state `s`, which has the epoch counters of both parties
and, as the state of a party, its cached snapshots and opening flag: an opening is followed by a
corruption, whose snapshot is cached, and a corruption is asked when the gate at `ΔFS` allows
it. -/
def smRetainImpl [Inhabited X] (K : ℕ) (π : Leak → X) (ΔFS ΔPCS t : ℕ)
    (s : CKAGameSt (List X × Bool) Unit) :
    SMQuery W → OracleAdv (SMQuery W) (SMSchemeAns Pub Ct Leak)
      (SMSchemeAns Pub Ct (SMRetainLeak Leak X) × CKAGameSt (List X × Bool) Unit)
  | .ratchet p => .query (.ratchet p) fun
    | .msg T => .query (.corrupt p) fun b =>
        .ret (.msg T, s.sent p (b.snapshot π :: (s.st p).1, true) ())
    | _ => .ret (.none, s)
  | .recv p => .query (.recv p) fun _ =>
      .ret (.none, if s.canRecv p then s.recvd p ((s.st p).1.take (K - 1), false) else s)
  | .send p m => .query (.send p m) fun a => .ret (a.withRetained (s.st p), s)
  | .chall p m => .query (.chall p m) fun a => .ret (a.withRetained (s.st p), s)
  | .corrupt p =>
    if ckaAllowCorr ΔFS ΔPCS t s p then
      .query (.corrupt p) fun a => .ret (a.withRetained (s.st p), s)
    else .ret (.none, s)

/-- **The reduction.** An adversary against `M.retain K π` with the delays `ΔFS` and `ΔPCS` as
an adversary against `M`: it answers each query by `smRetainImpl`, from empty caches and zero
counters. -/
def SMSchemeAdv.retainRed [Inhabited X] (K : ℕ) (π : Leak → X) (ΔFS ΔPCS : ℕ)
    (A : SMSchemeAdv Pub W Ct (SMRetainLeak Leak X)) : SMSchemeAdv Pub W Ct Leak where
  tStar := A.tStar
  play t T := (OracleAdv.simulate (smRetainImpl K π ΔFS ΔPCS t) (A.play t T)
    (CKAGameSt.init () ([], false) ([], false))).bind fun x => .ret x.1

/-- **The query bound of the reduction**: an adversary with at most `q` queries gives a
reduction with at most `2 * q` queries. -/
theorem SMSchemeAdv.retainRed_play_isQueryBound [Inhabited X] {K : ℕ} {π : Leak → X}
    {ΔFS ΔPCS : ℕ} {A : SMSchemeAdv Pub W Ct (SMRetainLeak Leak X)} {q : ℕ}
    (hA : ∀ t T, (A.play t T).IsQueryBound q) (t : ℕ) (T : Pub) :
    ((A.retainRed K π ΔFS ΔPCS).play t T).IsQueryBound (2 * q) := by
  have himpl : ∀ s d, (smRetainImpl (Pub := Pub) (W := W) (Ct := Ct) K π ΔFS ΔPCS t s
      d).IsQueryBound 2 := by
    intro s d
    cases d with
    | ratchet p => intro a; cases a <;> simp [OracleAdv.IsQueryBound]
    | corrupt p => simp only [smRetainImpl]; split <;> simp [OracleAdv.IsQueryBound]
    | _ => simp [smRetainImpl, OracleAdv.IsQueryBound]
  rw [Nat.mul_comm]
  exact OracleAdv.isQueryBound_bind (n := 0)
    (OracleAdv.isQueryBound_simulate_mul himpl (hA t T) _) fun _ => trivial

/-! ## The cached snapshots -/

/-- Zero when the party `p` is the sender of the epoch `e`, one otherwise: at the counter `e`,
the number of epochs since the last opening of `p`. -/
def smRetainClosed (p : CKAParty) (e : ℕ) : ℕ := if ckaSender e = p then 0 else 1

/-- The relation of the cached snapshots `cached` of party `p` to the snapshots `real` of the
scheme, at the counter `e` of `p` and the maximum `m` of both counters. The opening of the
snapshot at index `i` has the counter `e - smRetainClosed p e - 2 * i`, so `fs` says that the
newest `n` snapshots are equal when the gate at `ΔFS₀` allowed the corruptions after their
openings by forward secrecy. -/
structure SMRetainSync (K ΔFS₀ ΔPCS t : ℕ) (p : CKAParty) (e m : ℕ) (real cached : List X) :
    Prop where
  /-- At most `K` snapshots, and one fewer after a receive. -/
  len : real.length + smRetainClosed p e ≤ K
  /-- The cache has one entry for each snapshot. -/
  length_eq : cached.length = real.length
  /-- The cache is exact while the challenge epoch is at least `ΔPCS` ahead. -/
  pcs : m + ΔPCS ≤ t → cached = real
  /-- The newest snapshots of openings at least `ΔFS₀` past the challenge epoch are exact. -/
  fs : ∀ n, t + ΔFS₀ + 2 * n + smRetainClosed p e ≤ e + 2 → cached.take n = real.take n

namespace SMRetainSync

variable {K ΔFS₀ ΔFS ΔPCS t e m m' : ℕ} {p : CKAParty} {real cached : List X}

/-- The empty cache at the counter zero. -/
theorem init (hK : 1 ≤ K) : SMRetainSync K ΔFS₀ ΔPCS t p 0 m ([] : List X) [] :=
  ⟨by grind [smRetainClosed], rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- A step of the peer keeps the relation. -/
theorem mono (h : SMRetainSync K ΔFS₀ ΔPCS t p e m real cached) (hm : m ≤ m') :
    SMRetainSync K ΔFS₀ ΔPCS t p e m' real cached :=
  ⟨h.len, h.length_eq, fun hp => h.pcs (by omega), h.fs⟩

/-- An opening keeps the relation when its snapshot is exact wherever the gate at `ΔFS₀` allows
the corruption after it. -/
theorem sent (h : SMRetainSync K ΔFS₀ ΔPCS t p e m real cached)
    (hp : ckaSender (e + 1) = p) (hm : m ≤ m') {a b : X}
    (hab : m' + ΔPCS ≤ t ∨ t + ΔFS₀ ≤ e + 1 → b = a) :
    SMRetainSync K ΔFS₀ ΔPCS t p (e + 1) m' (a :: real) (b :: cached) := by
  have h0 : smRetainClosed p (e + 1) = 0 := by grind [smRetainClosed]
  have h1 : smRetainClosed p e = 1 := by grind [smRetainClosed, ckaSender_ne_succ]
  obtain ⟨hlen, heq, hpcs, hfs⟩ := h
  refine ⟨by grind, by grind, fun ht => ?_, fun n hn => ?_⟩
  · rw [hab (Or.inl ht), hpcs (by omega)]
  · cases n with
    | zero => simp
    | succ n =>
      rw [List.take_succ_cons, List.take_succ_cons, hab (Or.inr (by omega)), hfs n (by omega)]

/-- A receive keeps the relation on the snapshots trimmed to the newest `K - 1`. -/
theorem recvd (h : SMRetainSync K ΔFS₀ ΔPCS t p e m real cached)
    (hK : 1 ≤ K) (hp : ckaSender e = p) (hm : m ≤ m') :
    SMRetainSync K ΔFS₀ ΔPCS t p (e + 1) m' (real.take (K - 1)) (cached.take (K - 1)) := by
  have h0 : smRetainClosed p e = 0 := by grind [smRetainClosed]
  have h1 : smRetainClosed p (e + 1) = 1 := by grind [smRetainClosed, ckaSender_ne_succ]
  obtain ⟨hlen, heq, hpcs, hfs⟩ := h
  refine ⟨by grind, by grind, fun ht => ?_, fun n hn => ?_⟩
  · rw [hpcs (by omega)]
  · rw [List.take_take, List.take_take]
    exact hfs _ (by omega)

/-- The cache is exact where the gate at `ΔFS` allows the corruption. -/
theorem eq_of_allow (h : SMRetainSync K ΔFS₀ ΔPCS t p e m real cached)
    (hΔ : ΔFS₀ + 2 * (K - 1) ≤ ΔFS) (ha : m + ΔPCS ≤ t ∨ t + ΔFS ≤ e) : cached = real := by
  rcases ha with ha | ha
  · exact h.pcs ha
  · have hc : smRetainClosed p e ≤ 1 := by grind [smRetainClosed]
    have hlen := h.len
    have := h.fs real.length (by omega)
    rwa [List.take_of_length_le h.length_eq.le, List.take_length] at this

end SMRetainSync

/-! ## The game state of the scheme with retained snapshots -/

/-- The game state over the scheme with retained snapshots from a game state `σ` over the base
scheme, the snapshots `real` of both parties and the opening flags of the state `s` of the
reduction. -/
def SMRetainSt.join (real : CKAParty → List X) (s : CKAGameSt (List X × Bool) Unit)
    (σ : SMSchemeSt St Pub) : SMSchemeSt (SMRetainSt St X) Pub :=
  ⟨⟨fun p => ⟨σ.ck.st p, real p, (s.st p).2⟩, σ.ck.t, σ.ck.msg⟩, σ.done⟩

/-- An opening commutes with the join. -/
theorem SMRetainSt.join_sent (real : CKAParty → List X) (s : CKAGameSt (List X × Bool) Unit)
    (σ : SMSchemeSt St Pub) (p : CKAParty) (x : St) (T : Pub) (l l' : List X) (o : Bool) :
    SMRetainSt.join (Function.update real p l) (s.sent p (l', o) ()) ⟨σ.ck.sent p x T, σ.done⟩ =
      ⟨(SMRetainSt.join real s σ).ck.sent p ⟨x, l, o⟩ T, σ.done⟩ := by
  simp only [SMRetainSt.join, CKAGameSt.sent, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq, and_true]
  grind

/-- A receive commutes with the join. -/
theorem SMRetainSt.join_recvd (real : CKAParty → List X) (s : CKAGameSt (List X × Bool) Unit)
    (σ : SMSchemeSt St Pub) (p : CKAParty) (x : St) (l l' : List X) (o : Bool) :
    SMRetainSt.join (Function.update real p l) (s.recvd p (l', o)) ⟨σ.ck.recvd p x, σ.done⟩ =
      ⟨(SMRetainSt.join real s σ).ck.recvd p ⟨x, l, o⟩, σ.done⟩ := by
  simp only [SMRetainSt.join, CKAGameSt.recvd, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq, and_true]
  grind

/-- A send commutes with the join. -/
theorem SMRetainSt.join_upd (real : CKAParty → List X) (s : CKAGameSt (List X × Bool) Unit)
    (σ : SMSchemeSt St Pub) (p : CKAParty) (x : St) (d : Bool) :
    SMRetainSt.join real s (σ.upd p x d) =
      (SMRetainSt.join real s σ).upd p ⟨x, real p, (s.st p).2⟩ d := by
  simp only [SMRetainSt.join, SMSchemeSt.upd, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq, and_true]
  grind

/-- The invariant of the reduction: its counters are those of the game, the counters are
reachable, and the caches of both parties are related to the snapshots `real` of the scheme. -/
structure SMRetainInv (K ΔFS₀ ΔPCS t : ℕ) (real : CKAParty → List X)
    (s : CKAGameSt (List X × Bool) Unit) (σ : CKAGameSt St Pub) : Prop where
  /-- The counters of the reduction. -/
  count : s.t = σ.t
  /-- The counters are reachable. -/
  reach : ckaReach σ
  /-- The caches of the parties. -/
  sync : ∀ p, SMRetainSync K ΔFS₀ ΔPCS t p (σ.t p) (max (σ.t .A) (σ.t .B)) (real p) (s.st p).1

namespace SMRetainInv

variable {K ΔFS₀ ΔPCS t : ℕ} {real : CKAParty → List X} {s : CKAGameSt (List X × Bool) Unit}
  {σ : CKAGameSt St Pub} {p : CKAParty}

/-- An opening keeps the invariant. -/
theorem sent (h : SMRetainInv K ΔFS₀ ΔPCS t real s σ) (hc : σ.canSend p = true) (x : St)
    (T : Pub) {a b : X}
    (hab : ckaAllowCorr ΔFS₀ ΔPCS t (σ.sent p x T) p = true → b = a) :
    SMRetainInv K ΔFS₀ ΔPCS t (Function.update real p (a :: real p))
      (s.sent p (b :: (s.st p).1, true) ()) (σ.sent p x T) := by
  obtain ⟨hcount, hreach, hsync⟩ := h
  refine ⟨by simp [CKAGameSt.sent, hcount], ckaReach_sent hc x T, fun r => ?_⟩
  have hm : max (σ.t .A) (σ.t .B) ≤ max ((σ.sent p x T).t .A) ((σ.sent p x T).t .B) := by
    cases p <;> simp <;> omega
  by_cases hr : r = p
  · subst hr
    have hp : ckaSender (σ.t r + 1) = r := by
      grind only [CKAGameSt.canSend_iff, CKAGameSt.t_eq_of_eq]
    simpa using (hsync r).sent hp hm (a := a) (b := b)
      fun ha => hab (by simpa [ckaAllowCorr] using ha)
  · simpa [hr] using (hsync r).mono hm

/-- A receive keeps the invariant. -/
theorem recvd (h : SMRetainInv K ΔFS₀ ΔPCS t real s σ) (hK : 1 ≤ K) (hc : σ.canRecv p = true)
    (x : St) :
    SMRetainInv K ΔFS₀ ΔPCS t (Function.update real p ((real p).take (K - 1)))
      (s.recvd p ((s.st p).1.take (K - 1), false)) (σ.recvd p x) := by
  obtain ⟨hcount, hreach, hsync⟩ := h
  refine ⟨by simp [CKAGameSt.recvd, hcount], ckaReach_recvd hc x, fun r => ?_⟩
  have hm : max (σ.t .A) (σ.t .B) ≤ max ((σ.recvd p x).t .A) ((σ.recvd p x).t .B) := by
    cases p <;> simp <;> omega
  by_cases hr : r = p
  · subst hr
    have hp : ckaSender (σ.t r) = r := by
      obtain ⟨h1, h2⟩ := ckaReach_recv hreach hc
      rw [h1, ckaSender_succ] at h2
      simpa using congrArg CKAParty.other h2
    simpa using (hsync r).recvd hK hp hm
  · simpa [hr] using (hsync r).mono hm

end SMRetainInv

/-- The relation of the game states over the scheme with retained snapshots to the joint states
of the reduction and the base game. -/
def SMRetainRel (K ΔFS₀ ΔPCS t : ℕ) (w : SMSchemeSt (SMRetainSt St X) Pub)
    (x : CKAGameSt (List X × Bool) Unit × SMSchemeSt St Pub) : Prop :=
  ∃ real, w = SMRetainSt.join real x.1 x.2 ∧ SMRetainInv K ΔFS₀ ΔPCS t real x.1 x.2.ck

/-! ## The game -/

section Game

variable [Fintype Rand] [Nonempty Rand] [Inhabited X]

/-- **The step of the reduction.** From related states, each call of the oracle over
`M.retain K π` at `ΔFS` is coupled with the call of the reduction against the oracle over `M` at
`ΔFS₀`, with the same answer. -/
theorem smRetain_step (M : SMScheme St Pub Rand W Ct Leak) {K : ℕ} (hK : 1 ≤ K) (π : Leak → X)
    {ΔFS₀ ΔFS ΔPCS : ℕ} (hΔ : ΔFS₀ + 2 * (K - 1) ≤ ΔFS) (t : ℕ) (ideal : Bool)
    (w : SMSchemeSt (SMRetainSt St X) Pub)
    (x : CKAGameSt (List X × Bool) Unit × SMSchemeSt St Pub) (d : SMQuery W)
    (hx : SMRetainRel K ΔFS₀ ΔPCS t w x) :
    ∃ ν : PMF ((SMSchemeAns Pub Ct (SMRetainLeak Leak X) ×
        (CKAGameSt (List X × Bool) Unit × SMSchemeSt St Pub)) ×
          SMSchemeSt (SMRetainSt St X) Pub),
      ν.map Prod.fst = OracleAdv.simOracle (smRetainImpl K π ΔFS ΔPCS t)
        (smSchemeOracle M ΔFS₀ ΔPCS t ideal) x d ∧
      ν.map (fun z => (id z.1.1, z.2)) =
        smSchemeOracle (M.retain K π) ΔFS ΔPCS t ideal w d ∧
      ∀ z ∈ ν.support, SMRetainRel K ΔFS₀ ΔPCS t z.2 z.1.2 := by
  obtain ⟨s, σ⟩ := x
  obtain ⟨real, rfl, hinv⟩ := hx
  dsimp only at hinv ⊢
  have hsame : SMRetainRel K ΔFS₀ ΔPCS t (SMRetainSt.join real s σ) (s, σ) := ⟨real, rfl, hinv⟩
  cases d with
  | ratchet p =>
    by_cases hc : σ.ck.canSend p = true
    · have hc' : (SMRetainSt.join real s σ).ck.canSend p = true := hc
      obtain ⟨ν, h1, h2, h3⟩ := coupling_bind id (SMRetainRel K ΔFS₀ ΔPCS t)
        (PMF.uniformFintype Rand)
        (fun r =>
          let y := M.ratchet (σ.ck.st p) r
          let b : SMSchemeAns Pub Ct Leak :=
            if ckaAllowCorr ΔFS₀ ΔPCS t (σ.ck.sent p y.1 y.2) p then .state (M.expose y.1)
            else .none
          ((SMSchemeAns.msg y.2 : SMSchemeAns Pub Ct (SMRetainLeak Leak X)),
            (s.sent p (b.snapshot π :: (s.st p).1, true) (),
              (⟨σ.ck.sent p y.1 y.2, σ.done⟩ : SMSchemeSt St Pub))))
        (fun r =>
          let y := M.ratchet (σ.ck.st p) r;
          ⟨(SMRetainSt.join real s σ).ck.sent p
            ⟨y.1, π (M.expose y.1) :: real p, true⟩ y.2, σ.done⟩)
        (fun r => ⟨_, (SMRetainSt.join_sent ..).symm,
          hinv.sent hc _ _ fun ha => by simp [ha, SMSchemeAns.snapshot]⟩)
      refine ⟨ν, h1.trans ?_, h2.trans ?_, h3⟩
      · simp [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, hc, PMF.map_bind, PMF.pure_map]
      · simp only [smSchemeOracle, hc', ite_true]
        rfl
    · have hc' : ¬(SMRetainSt.join real s σ).ck.canSend p = true := hc
      simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, hc, hc', PMF.pure_map]
        using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame
  | recv p =>
    have hs : s.canRecv p = σ.ck.canRecv p := by simp only [CKAGameSt.canRecv, hinv.count]
    by_cases hc : σ.ck.canRecv p = true
    · have hc' : (SMRetainSt.join real s σ).ck.canRecv p = true := hc
      obtain ⟨ν, h1, h2, h3⟩ := coupling_pure id (SMRetainRel K ΔFS₀ ΔPCS t)
        (SMSchemeAns.none : SMSchemeAns Pub Ct (SMRetainLeak Leak X))
        (s.recvd p ((s.st p).1.take (K - 1), false),
          (⟨σ.ck.recvd p (M.recv (σ.ck.st p) σ.ck.msg), σ.done⟩ : SMSchemeSt St Pub))
        ⟨(SMRetainSt.join real s σ).ck.recvd p
          ⟨M.recv (σ.ck.st p) σ.ck.msg, (real p).take (K - 1), false⟩, σ.done⟩
        ⟨_, (SMRetainSt.join_recvd ..).symm, hinv.recvd hK hc _⟩
      refine ⟨ν, h1.trans ?_, h2.trans ?_, h3⟩
      · simp [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, hs, hc, PMF.pure_map]
      · simp only [smSchemeOracle, hc', ite_true]
        rfl
    · have hc' : ¬(SMRetainSt.join real s σ).ck.canRecv p = true := hc
      simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, hs, hc, hc', PMF.pure_map]
        using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame
  | send p m =>
    cases hm : M.send (σ.ck.st p) m with
    | none =>
      simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, SMScheme.retain,
        SMRetainSt.join, SMSchemeAns.withRetained, SMSchemeAns.map, hm, PMF.pure_map]
        using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame
    | some y =>
      by_cases hc : (ckaSender (σ.ck.t p) == p) = true
      · obtain ⟨ν, h1, h2, h3⟩ := coupling_pure id (SMRetainRel K ΔFS₀ ΔPCS t)
          (SMSchemeAns.ct y.2 : SMSchemeAns Pub Ct (SMRetainLeak Leak X))
          (s, σ.upd p y.1 σ.done) _ ⟨real, rfl, ⟨hinv.count, hinv.reach, hinv.sync⟩⟩
        refine ⟨ν, h1.trans ?_, h2.trans ?_, h3⟩
        · simp [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, SMSchemeAns.withRetained,
            SMSchemeAns.map, hm, hc, PMF.pure_map]
        · rw [SMRetainSt.join_upd]
          simp [smSchemeOracle, SMScheme.retain, SMRetainSt.join, hm, hc]
      · simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, SMRetainSt.join,
          SMSchemeAns.withRetained, SMSchemeAns.map, hm, hc, PMF.pure_map]
          using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame
  | chall p m =>
    cases hm : M.send (σ.ck.st p) m with
    | none =>
      simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, SMScheme.retain,
        SMRetainSt.join, SMSchemeAns.withRetained, SMSchemeAns.map, hm, PMF.pure_map]
        using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame
    | some y =>
      by_cases hc : (!σ.done && (ckaSender (σ.ck.t p) == p) && (σ.ck.t p == t)) = true
      · have hc' : (!(SMRetainSt.join real s σ).done &&
            (ckaSender ((SMRetainSt.join real s σ).ck.t p) == p) &&
            ((SMRetainSt.join real s σ).ck.t p == t)) = true := hc
        obtain ⟨ν, h1, h2, h3⟩ := coupling_bind id (SMRetainRel K ΔFS₀ ΔPCS t)
          (if ideal then M.idealCt else PMF.pure y.2)
          (fun c => ((SMSchemeAns.ct c : SMSchemeAns Pub Ct (SMRetainLeak Leak X)),
            (s, σ.upd p y.1 true)))
          _ fun _ => ⟨real, rfl, ⟨hinv.count, hinv.reach, hinv.sync⟩⟩
        refine ⟨ν, h1.trans ?_, h2.trans ?_, h3⟩
        · simp only [OracleAdv.simOracle, smRetainImpl, OracleAdv.run_query, OracleAdv.run_ret,
            smSchemeOracle, hm, hc, ite_true, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
            PMF.pure_map, SMSchemeAns.withRetained, SMSchemeAns.map, id_eq]
        · simp only [smSchemeOracle, hc', ite_true, SMRetainSt.join_upd]
          simp [SMScheme.retain, SMRetainSt.join, hm]
      · have hc' : ¬(!(SMRetainSt.join real s σ).done &&
            (ckaSender ((SMRetainSt.join real s σ).ck.t p) == p) &&
            ((SMRetainSt.join real s σ).ck.t p == t)) = true := hc
        simpa only [OracleAdv.simOracle, smRetainImpl, OracleAdv.run_query, OracleAdv.run_ret,
          smSchemeOracle, hc, hc', Bool.false_eq_true, ite_false, PMF.pure_bind, PMF.pure_map,
          SMSchemeAns.withRetained, SMSchemeAns.map, id_eq]
          using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame
  | corrupt p =>
    have hs : ckaAllowCorr ΔFS ΔPCS t s p = ckaAllowCorr ΔFS ΔPCS t σ.ck p := by
      simp only [ckaAllowCorr, hinv.count]
    have hj : ckaAllowCorr ΔFS ΔPCS t (SMRetainSt.join real s σ).ck p =
        ckaAllowCorr ΔFS ΔPCS t σ.ck p := rfl
    by_cases hc : ckaAllowCorr ΔFS ΔPCS t σ.ck p = true
    · have hc₀ : ckaAllowCorr ΔFS₀ ΔPCS t σ.ck p = true := by grind [ckaAllowCorr]
      have hold : (s.st p).1 = real p :=
        (hinv.sync p).eq_of_allow hΔ (by simpa [ckaAllowCorr] using hc)
      simp only [smSchemeOracle, hj]
      simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, SMScheme.retain, hs, hc, hc₀,
        hold, SMRetainSt.join, SMSchemeAns.withRetained, SMSchemeAns.map, PMF.pure_map]
        using coupling_pure id _
          (SMSchemeAns.state ⟨M.expose (σ.ck.st p), real p, (s.st p).2⟩ :
            SMSchemeAns Pub Ct (SMRetainLeak Leak X)) (s, σ) _ hsame
    · simpa [OracleAdv.simOracle, smRetainImpl, smSchemeOracle, hs, hj, hc, PMF.pure_map]
        using coupling_pure id _ SMSchemeAns.none (s, σ) _ hsame

/-- **The corruption game over `M.retain K π` is the game over `M` at the reduction**, in each
challenge mode. -/
theorem smCorruptGame_retain (M : SMScheme St Pub Rand W Ct Leak) {K : ℕ} (hK : 1 ≤ K)
    (π : Leak → X) {ΔFS₀ ΔFS ΔPCS : ℕ} (hΔ : ΔFS₀ + 2 * (K - 1) ≤ ΔFS) (ideal : Bool)
    (A : SMSchemeAdv Pub W Ct (SMRetainLeak Leak X)) :
    smCorruptGame (M.retain K π) ΔFS ΔPCS ideal A =
      smCorruptGame M ΔFS₀ ΔPCS ideal (A.retainRed K π ΔFS ΔPCS) := by
  simp only [smCorruptGame, SMScheme.retain, SMSchemeAdv.retainRed, SPComp.bind_assoc,
    SPComp.pure_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i => congrArg _ ?_))
  rw [OracleAdv.run_simulate_fst]
  have hinit : SMRetainRel K ΔFS₀ ΔPCS t
      (SMSchemeSt.init (i.1, (⟨i.2.1, [], false⟩ : SMRetainSt St X), ⟨i.2.2, [], false⟩))
      (CKAGameSt.init () ([], false) ([], false), SMSchemeSt.init i) := by
    refine ⟨fun _ => [], ?_, rfl, ckaReach_init _ _ _, fun p => ?_⟩
    · simp only [SMRetainSt.join, SMSchemeSt.init, CKAGameSt.init, SMSchemeSt.mk.injEq,
        CKAGameSt.mk.injEq, and_true]
      grind
    · cases p <;> exact SMRetainSync.init hK
  have h := OracleAdv.run_map_fst_mapQueryAnswer_of_coupling _ _ id _
    (smRetain_step M hK π hΔ t ideal) (A.play t i.1) _ _ hinit
  refine h.trans ?_
  rw [OracleAdv.run_mapQueryAnswer]
  congr 2
  funext s d
  exact PMF.map_id _

/-- **The corruption advantage against `M.retain K π`** at the forward-secrecy delay `ΔFS` is
the advantage of the reduction against `M` at every delay `ΔFS₀` with
`ΔFS₀ + 2 * (K - 1) ≤ ΔFS`. -/
theorem SMScheme.retain_corruptAdvantage_eq (M : SMScheme St Pub Rand W Ct Leak)
    {K : ℕ} (hK : 1 ≤ K) (π : Leak → X) {ΔFS₀ ΔFS ΔPCS : ℕ} (hΔ : ΔFS₀ + 2 * (K - 1) ≤ ΔFS)
    (A : SMSchemeAdv Pub W Ct (SMRetainLeak Leak X)) :
    (M.retain K π).corruptAdvantage ΔFS ΔPCS A =
      M.corruptAdvantage ΔFS₀ ΔPCS (A.retainRed K π ΔFS ΔPCS) := by
  simp only [SMScheme.corruptAdvantage, smCorruptGame_retain M hK π hΔ]

end Game

end CatCrypt.Crypto.Messaging

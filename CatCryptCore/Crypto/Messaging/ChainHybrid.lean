/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SaltedAEADOneTime
public import CatCryptCore.Crypto.UCOracleGamePotential

/-!
# The left-or-right hybrid over a symmetric chain with salted message keys

The module is a proof step with no numbered counterpart in ACD19; the symmetric chain it
analyses is the FS-AEAD chain of Figure 6 of Alwen, Coretti and Dodis (EUROCRYPT 2019).

A symmetric chain runs the generator `G : PRGDef Sd (Mk × Sd)` from a uniform seed: the send at
the position `i` takes `(mk_i, seed_{i+1}) = G seed_i` and encrypts by the AEAD `D₀` under the
message key `mix mk_i s` at a salt `s` that the adversary chooses with the message. The game
`chainGame` gives the adversary sends, left-or-right challenges, the current seed (after which
challenges are refused), the stored key `mk_i` of every sent position that is no challenge, and
decryptions under `mix mk_i s` at every position and salt except the salt of a challenge at its
own position. The selector `sel` says which challenges encrypt their right message; the game at
`b` has the constant selector `b`, and the hybrid `n` (`chainSel n`) encrypts the right message
at the positions below `n`. The salts form one type: values that the application treats as one
salt (for libsignal, the absent salt, the empty salt and 32 zero bytes) are one element of it.

The hybrids `n` and `n + 1` differ only at a challenge at the position `j = n`, and the bound of
that hop has three reductions per selector. `chainFSRed` plays the FS-AEAD game with corruption
of `FSAEADCorrupt` at the AEAD `keyAEAD`, whose ciphertext is its key: it asks the chain for the
keys of the positions below `j`, asks the key of `j` as the challenge, reads the next seed by a
corruption, and runs the rest of the chain itself, so that it asks at most `j + 1` encryptions.
With a uniform challenge the key of `j` is uniform; `chainPRFRed` then asks the left dual PRF of
`mix`, keyed by that key, at each salt where the key is used, once per salt; and with a random
function `chainOneTimeRed` asks the challenge as the one encryption of the one-time game of `D₀`
and answers the decryptions at the other salts of `j` with keys of its own.

## Main definitions

* `ChainQuery`, `ChainAns`, `ChainSt`, `chainStep`, `chainGame`, `ChainLR_Advantage` — the
  game
* `chainSel`, `chainCost` — the hybrid selectors and the cost of a query (`1` for a send or a
  challenge)
* `keyAEAD`, `chainFSImpl`, `chainFSRed` — the reduction to FS-AEAD with corruption
* `chainPRFImpl`, `chainPRFRed` — the reduction to the left dual PRF of `mix`
* `chainOneTimeImpl`, `chainOneTimeRed` — the reduction to the one-time game of `D₀`
* `chainHopBound` — the bound of the hop at the position `j` for one selector

## Main results

* `chainPRFRed_isQueryBound` — `chainPRFRed` asks at most as many PRF queries as the adversary
  asks challenges and decryptions at `j`
* `chainFSRed_isQueryBoundBy` — `chainFSRed` asks at most `j + 1` encryptions and challenges
* `chainGame_advantage_hop_le` — two selectors that differ only at `j` give games at most
  `chainHopBound` of each apart
* `chainLR_advantage_le` — for an adversary with at most `q` sends and challenges, the
  left-or-right advantage is at most the sum over `j < q` of the hop bounds of the hybrids `j`
  and `j + 1`: the PRG advantages at the positions `i ≤ j`, the left dual-PRF advantage of `mix`
  and the one-time advantage of `D₀`, each at an explicit reduction
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## The game -/

/-- The queries of the chain game. -/
inductive ChainQuery (W AD Sl Ct : Type) where
  /-- Encrypt `m` with associated data `ad` at the salt `s` under the next key. -/
  | send (m : W) (s : Sl) (ad : AD)
  /-- As `send`, with the left message `m₀` or the right message `m₁`. -/
  | chall (m₀ m₁ : W) (s : Sl) (ad : AD)
  /-- Reveal the current seed. -/
  | corrupt
  /-- Reveal the stored key of the position `i`. -/
  | reveal (i : ℕ)
  /-- Decrypt `c` with associated data `ad` under the key of the position `i` at the salt `s`. -/
  | dec (i : ℕ) (s : Sl) (c : Ct) (ad : AD)

/-- The answers of the chain game. -/
inductive ChainAns (Sd Mk W Ct : Type) where
  /-- A refused query. -/
  | none
  /-- A ciphertext. -/
  | ct (c : Ct)
  /-- The current seed. -/
  | seed (s : Sd)
  /-- A stored key. -/
  | key (k : Mk)
  /-- The result of a decryption. -/
  | pt (m : Option W)

/-- The state of the chain game: the current seed, the next position, the stored keys, the
challenge salts by position, and the corruption flag. -/
structure ChainSt (Sd Mk Sl : Type) where
  /-- The current seed. -/
  cur : Sd
  /-- The next position. -/
  pos : ℕ
  /-- The stored key of each sent position. -/
  keys : ℕ → Option Mk
  /-- The salt of the challenge at each position. -/
  chal : ℕ → Option Sl
  /-- The current seed has been revealed. -/
  corr : Bool

variable {Sd Mk Sl W Ct AD Kt : Type}

/-- The initial state at the seed `sd`. -/
def chainInit (sd : Sd) : ChainSt Sd Mk Sl := ⟨sd, 0, fun _ => none, fun _ => none, false⟩

/-- The state after a send: the next seed of `G`, the key `k` stored and the challenge salt `c`
recorded at the current position. -/
def chainNext (G : PRGDef Sd (Mk × Sd)) (σ : ChainSt Sd Mk Sl) (k : Option Mk) (c : Option Sl) :
    ChainSt Sd Mk Sl :=
  ⟨(G.stretch σ.cur).2, σ.pos + 1, Function.update σ.keys σ.pos k,
    Function.update σ.chal σ.pos c, σ.corr⟩

/-- The answers of `reveal` and `dec` from the stored keys and the challenge salts: a key is
revealed when its position is no challenge, and a decryption is refused at the salt of a
challenge at its position. -/
def chainLook [SampleableType W] [DecidableEq Sl] (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt)
    (keys : ℕ → Option Mk) (chal : ℕ → Option Sl) :
    ChainQuery W AD Sl Ct → ChainAns Sd Mk W Ct
  | .reveal i =>
    match keys i, chal i with
    | some k, none => .key k
    | _, _ => .none
  | .dec i s c ad =>
    match keys i with
    | some k => if chal i = some s then .none else .pt (D₀.decrypt (mix k s) c ad)
    | none => .none
  | _ => .none

/-- One step of the chain game with the selector `sel`: the challenge at the position `i`
encrypts `m₁` if `sel i`, and is refused after a corruption. -/
def chainStep [SampleableType W] [DecidableEq Sl] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (sel : ℕ → Bool) (σ : ChainSt Sd Mk Sl) :
    ChainQuery W AD Sl Ct → ChainAns Sd Mk W Ct × ChainSt Sd Mk Sl
  | .send m s ad =>
    (.ct (D₀.encrypt (mix (G.stretch σ.cur).1 s) m ad),
      chainNext G σ (some (G.stretch σ.cur).1) none)
  | .chall m₀ m₁ s ad =>
    if σ.corr then (.none, σ) else
      (.ct (D₀.encrypt (mix (G.stretch σ.cur).1 s) (if sel σ.pos then m₁ else m₀) ad),
        chainNext G σ (some (G.stretch σ.cur).1) (some s))
  | .corrupt => (.seed σ.cur, { σ with corr := true })
  | .reveal i => (chainLook mix D₀ σ.keys σ.chal (.reveal i), σ)
  | .dec i s c ad => (chainLook mix D₀ σ.keys σ.chal (.dec i s c ad), σ)

/-- The oracle of the chain game. -/
noncomputable def chainOracle [SampleableType W] [DecidableEq Sl] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (sel : ℕ → Bool) (σ : ChainSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) : PMF (ChainAns Sd Mk W Ct × ChainSt Sd Mk Sl) :=
  PMF.pure (chainStep G mix D₀ sel σ d)

/-- The chain game with the selector `sel`: a uniform seed and the run against `chainOracle`. -/
noncomputable def chainGame [SampleableType W] [DecidableEq Sl] [Fintype Sd] [Nonempty Sd]
    (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype Sd).bind fun sd =>
    (OracleAdv.run (chainOracle G mix D₀ sel) A (chainInit sd)).map Prod.fst)

/-- **The left-or-right advantage** of `A` against the chain. -/
noncomputable def ChainLR_Advantage [SampleableType W] [DecidableEq Sl] [Fintype Sd]
    [Nonempty Sd] (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) : ℝ≥0∞ :=
  Advantage (chainGame G mix D₀ (fun _ => false) A) (chainGame G mix D₀ (fun _ => true) A)

/-- The selector of the hybrid `n`: the challenges below the position `n` encrypt their right
message. -/
def chainSel (n : ℕ) : ℕ → Bool := fun i => decide (i < n)

/-- The cost of a query: `1` for a send or a challenge, `0` otherwise. -/
def chainCost : ChainQuery W AD Sl Ct → ℕ
  | .send .. => 1
  | .chall .. => 1
  | _ => 0

/-! ## Lemmas on the steps -/

section Steps

variable [SampleableType W] [DecidableEq Sl]

/-- The selector enters a step only at a challenge before a corruption, at its position. -/
theorem chainStep_sel_congr (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) {sel sel' : ℕ → Bool} (σ : ChainSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) (h : σ.corr = true ∨ sel σ.pos = sel' σ.pos) :
    chainStep G mix D₀ sel σ d = chainStep G mix D₀ sel' σ d := by
  cases d <;> simp only [chainStep]
  rcases h with h | h <;> simp [h]

/-- A step advances the position by at most the cost of the query. -/
theorem chainStep_pos (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt)
    (sel : ℕ → Bool) (σ : ChainSt Sd Mk Sl) (d : ChainQuery W AD Sl Ct) :
    σ.pos ≤ (chainStep G mix D₀ sel σ d).2.pos ∧
      (chainStep G mix D₀ sel σ d).2.pos ≤ σ.pos + chainCost d := by
  cases d <;> simp only [chainStep, chainNext, chainCost] <;> (try split_ifs) <;> simp

/-- **Runs with selectors that agree on the positions ahead.** For an adversary with sends and
challenges of total cost at most `n`, selectors that agree on the `n` positions from the current
one give the same run. -/
theorem run_chainOracle_congr (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (sel sel' : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) (n : ℕ)
    (σ : ChainSt Sd Mk Sl) (hA : A.IsQueryBoundBy chainCost n)
    (h : ∀ i, σ.pos ≤ i → i < σ.pos + n → sel i = sel' i) :
    OracleAdv.run (chainOracle G mix D₀ sel) A σ =
      OracleAdv.run (chainOracle G mix D₀ sel') A σ := by
  induction A generalizing n σ with
  | ret a => rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    exact congrArg _ (funext fun b => ih b n σ (hA b) h)
  | query d k ih =>
    obtain ⟨hc, hk⟩ := hA
    have heq : chainStep G mix D₀ sel σ d = chainStep G mix D₀ sel' σ d := by
      cases d with
      | chall m₀ m₁ s ad =>
        refine chainStep_sel_congr G mix D₀ σ _ (Or.inr (h σ.pos le_rfl ?_))
        simp only [chainCost] at hc
        omega
      | _ => rfl
    simp only [OracleAdv.run_query, chainOracle, heq, PMF.pure_bind]
    have hp := chainStep_pos G mix D₀ sel' σ d
    exact ih _ (n - chainCost d) _ (hk _) fun i h1 h2 => h i (by omega) (by omega)

end Steps

/-! ## The reduction to FS-AEAD with corruption -/

/-- `Unit` as the message and data type of `keyAEAD`. -/
local instance chainUnitSampleable : SampleableType Unit := {}

/-- The AEAD whose ciphertext is its key. Its FS-AEAD game with corruption hands out the keys
of the chain, and the challenge key or a uniform key. -/
def keyAEAD (Mk : Type) [SampleableType Mk] : AEADDef Unit Mk Unit Mk :=
  ⟨fun k _ _ => k, fun _ _ _ => none⟩

/-- The state of `chainFSRed`: while the FS-AEAD game holds the chain, the next position, the
stored keys and the challenge salts; afterwards a state of the chain game. -/
inductive ChainFSSt (Sd Mk Sl : Type) where
  /-- The FS-AEAD game holds the current seed. -/
  | fs (pos : ℕ) (keys : ℕ → Option Mk) (chal : ℕ → Option Sl)
  /-- The reduction holds the whole state. -/
  | loc (σ : ChainSt Sd Mk Sl)

/-- After the step at the position `p` with the answer `a`: at `p = j` the next seed is read by
a corruption and the reduction continues alone. -/
def chainFSNext (j p : ℕ) (a : ChainAns Sd Mk W Ct) (ks : ℕ → Option Mk)
    (ch : ℕ → Option Sl) :
    OracleAdv (FSQuery Unit Unit) (FSAns Sd Mk) (ChainAns Sd Mk W Ct × ChainFSSt Sd Mk Sl) :=
  if p = j then
    .query .corrupt fun r => match r with
      | .state sd => .ret (a, .loc ⟨sd, p + 1, ks, ch, false⟩)
      | _ => .ret (a, .fs (p + 1) ks ch)
  else .ret (a, .fs (p + 1) ks ch)

/-- A query of the chain game while the FS-AEAD game holds the chain at the position `p`: a send
asks the key, a challenge at `j` asks the challenge, a corruption asks the seed. -/
def chainFSStep [SampleableType W] [DecidableEq Sl] (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool) (p : ℕ) (ks : ℕ → Option Mk)
    (ch : ℕ → Option Sl) : ChainQuery W AD Sl Ct →
      OracleAdv (FSQuery Unit Unit) (FSAns Sd Mk) (ChainAns Sd Mk W Ct × ChainFSSt Sd Mk Sl)
  | .send m s ad => .query (.enc ((), ())) fun r => match r with
    | .ct mk => chainFSNext j p (.ct (D₀.encrypt (mix mk s) m ad))
        (Function.update ks p (some mk)) (Function.update ch p none)
    | _ => .ret (.none, .fs (p + 1) ks ch)
  | .chall m₀ m₁ s ad =>
    .query (if p = j then .chall ((), ()) else .enc ((), ())) fun r => match r with
    | .ct mk => chainFSNext j p (.ct (D₀.encrypt (mix mk s) (if sel p then m₁ else m₀) ad))
        (Function.update ks p (some mk)) (Function.update ch p (some s))
    | _ => .ret (.none, .fs (p + 1) ks ch)
  | .corrupt => .query .corrupt fun r => match r with
    | .state sd => .ret (.seed sd, .loc ⟨sd, p, ks, ch, true⟩)
    | _ => .ret (.none, .fs p ks ch)
  | .reveal i => .ret (chainLook mix D₀ ks ch (.reveal i), .fs p ks ch)
  | .dec i s c ad => .ret (chainLook mix D₀ ks ch (.dec i s c ad), .fs p ks ch)

/-- The simulator of `chainFSRed`. -/
def chainFSImpl [SampleableType W] [DecidableEq Sl] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool) :
    ChainFSSt Sd Mk Sl → ChainQuery W AD Sl Ct →
      OracleAdv (FSQuery Unit Unit) (FSAns Sd Mk) (ChainAns Sd Mk W Ct × ChainFSSt Sd Mk Sl)
  | .loc σ, d => .ret ((chainStep G mix D₀ sel σ d).1, .loc (chainStep G mix D₀ sel σ d).2)
  | .fs p ks ch, d =>
    if j < p then .ret (.none, .fs p ks ch) else chainFSStep mix D₀ j sel p ks ch d

/-- **The reduction to FS-AEAD with corruption at `keyAEAD`** for the hop at the position `j`
and the selector `sel`. -/
def chainFSRed [SampleableType W] [DecidableEq Sl] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    OracleAdv (FSQuery Unit Unit) (FSAns Sd Mk) Bool :=
  (OracleAdv.simulate (chainFSImpl G mix D₀ j sel) A
    (.fs 0 (fun _ => none) (fun _ => none))).bind fun x => .ret x.1

/-- The potential of `chainFSRed`: the encryptions it may still ask. -/
def chainFSPot (j : ℕ) : ChainFSSt Sd Mk Sl → ℕ
  | .fs p _ _ => j + 1 - p
  | .loc _ => 0

/-- A simulator whose program from the state `s` costs at most `Φ s` less the potential of the
next state gives a simulated adversary of cost at most `Φ s`. -/
theorem simulate_isQueryBoundBy_of_pot {S D D' R R' α : Type}
    (impl : S → D → OracleAdv D' R' (R × S)) (cost : D' → ℕ) (Φ : S → ℕ)
    (h : ∀ s d, (impl s d).IsQueryBoundByRet cost (fun x => Φ x.2) (Φ s))
    (A : OracleAdv D R α) (s : S) : (OracleAdv.simulate impl A s).IsQueryBoundBy cost (Φ s) := by
  induction A generalizing s with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b s
  | query d k ih => exact OracleAdv.isQueryBoundBy_bind_ret (h s d) fun x => ih x.1 x.2

section FS

variable [SampleableType W] [DecidableEq Sl] [SampleableType Mk]

omit [SampleableType W] [DecidableEq Sl] [SampleableType Mk] in
/-- The potential bound of `chainFSNext`. -/
theorem chainFSNext_pot (j p : ℕ) (hp : p ≤ j) (a : ChainAns Sd Mk W Ct) (ks : ℕ → Option Mk)
    (ch : ℕ → Option Sl) :
    (chainFSNext j p a ks ch).IsQueryBoundByRet fsCost (fun x => chainFSPot j x.2) (j - p) := by
  unfold chainFSNext
  split_ifs with h
  · refine ⟨by simp [fsCost], fun r => ?_⟩
    cases r <;> simp [OracleAdv.IsQueryBoundByRet, chainFSPot, fsCost]
  · simp only [OracleAdv.IsQueryBoundByRet, chainFSPot]
    omega

omit [SampleableType Mk] in
/-- The potential bound of a step of `chainFSRed`. -/
theorem chainFSImpl_pot (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool) (β : ChainFSSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) :
    (chainFSImpl G mix D₀ j sel β d).IsQueryBoundByRet fsCost (fun x => chainFSPot j x.2)
      (chainFSPot j β) := by
  cases β with
  | loc σ => simp [chainFSImpl, OracleAdv.IsQueryBoundByRet, chainFSPot]
  | fs p ks ch =>
    simp only [chainFSImpl]
    split_ifs with hp
    · simp [OracleAdv.IsQueryBoundByRet, chainFSPot]
    · have hpj : p ≤ j := by omega
      cases d with
      | send m s ad =>
        refine ⟨by simp [fsCost, chainFSPot]; omega, fun r => ?_⟩
        cases r with
        | ct mk =>
          simpa [fsCost, chainFSPot, show j + 1 - p - 1 = j - p by omega] using
            chainFSNext_pot j p hpj (W := W) (Ct := Ct) _ _ _
        | _ => simp only [OracleAdv.IsQueryBoundByRet, chainFSPot, fsCost]; omega
      | chall m₀ m₁ s ad =>
        have hc : fsCost (if p = j then FSQuery.chall ((), ()) else FSQuery.enc ((), ())) = 1 :=
          by split_ifs <;> rfl
        refine ⟨by simp only [chainFSPot, hc]; omega, fun r => ?_⟩
        rw [hc]
        cases r with
        | ct mk =>
          simpa [chainFSPot, show j + 1 - p - 1 = j - p by omega] using
            chainFSNext_pot j p hpj (W := W) (Ct := Ct) _ _ _
        | _ => simp only [OracleAdv.IsQueryBoundByRet, chainFSPot]; omega
      | corrupt =>
        refine ⟨by simp [fsCost], fun r => ?_⟩
        cases r <;> simp [OracleAdv.IsQueryBoundByRet, chainFSPot, fsCost]
      | reveal i => simp [chainFSStep, OracleAdv.IsQueryBoundByRet, chainFSPot]
      | dec i s c ad => simp [chainFSStep, OracleAdv.IsQueryBoundByRet, chainFSPot]

omit [SampleableType Mk] in
/-- **`chainFSRed` asks at most `j + 1` encryptions and challenges.** -/
theorem chainFSRed_isQueryBoundBy (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    (chainFSRed G mix D₀ j sel A).IsQueryBoundBy fsCost (j + 1) := by
  have h := simulate_isQueryBoundBy_of_pot _ fsCost (chainFSPot j)
    (chainFSImpl_pot G mix D₀ j sel) A (.fs 0 (fun _ => none) (fun _ => none))
  have h2 := OracleAdv.isQueryBoundBy_bind (b := 0) h
    (f := fun x => (OracleAdv.ret x.1 : OracleAdv (FSQuery Unit Unit) (FSAns Sd Mk) Bool))
    fun _ => trivial
  simpa [chainFSRed, chainFSPot] using h2

/-- The state of the chain game that a state of `chainFSRed` and a state of the FS-AEAD game
stand for. -/
def chainFSView : ChainFSSt Sd Mk Sl × FSSt Sd → ChainSt Sd Mk Sl
  | (.fs p ks ch, h) => ⟨h.cur, p, ks, ch, false⟩
  | (.loc σ, _) => σ

/-- While the FS-AEAD game holds the chain, the position is at most `j` and the FS-AEAD game
has neither a challenge nor a corruption. -/
def chainFSInv (j : ℕ) : ChainFSSt Sd Mk Sl × FSSt Sd → Prop
  | (.fs p _ _, h) => p ≤ j ∧ h.done = false ∧ h.corr = false
  | (.loc _, _) => True

/-- **The real FS-AEAD game of `chainFSRed` is the chain game** with the same selector. -/
theorem fsGame_chainFSRed_real (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) [Fintype Sd] [Nonempty Sd] (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    fsaead_corrupt_game G (keyAEAD Mk) false (chainFSRed G mix D₀ j sel A) =
      chainGame G mix D₀ sel A := by
  unfold fsaead_corrupt_game chainGame
  congr 1
  refine congrArg _ (funext fun sd => ?_)
  rw [chainFSRed, OracleAdv.run_simulate_fst]
  refine OracleAdv.run_map_fst_of_map_state_inv _ _ chainFSView (chainFSInv j) ?_ ?_ A
    (.fs 0 (fun _ => none) (fun _ => none), ⟨sd, sd, false, false⟩) ⟨Nat.zero_le _, rfl, rfl⟩
  · rintro ⟨β, h⟩ d hinv x hx
    cases β with
    | loc σ =>
      simp only [OracleAdv.simOracle, chainFSImpl, OracleAdv.run_ret, PMF.support_map,
        PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hx
      subst hx
      trivial
    | fs p ks ch =>
      obtain ⟨hp, hd, hc⟩ := hinv
      by_cases hpj : p = j
      · subst hpj
        cases d <;> simp only [OracleAdv.simOracle, chainFSImpl, lt_self_iff_false, ↓reduceIte,
          chainFSStep, chainFSNext, OracleAdv.run_query, fsOracle, hd, Bool.not_false, hc,
          Bool.and_self, challCt, Bool.false_eq_true, PMF.pure_bind, OracleAdv.run_ret,
          PMF.support_map, PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hx <;>
          subst hx <;> simp [chainFSInv, hd, hc]
      · cases d <;> simp only [OracleAdv.simOracle, chainFSImpl, show ¬ j < p by omega,
          ↓reduceIte, chainFSStep, chainFSNext, hpj, OracleAdv.run_query, fsOracle, hd, hc,
          PMF.pure_bind, OracleAdv.run_ret, PMF.support_map, PMF.support_pure,
          Set.image_singleton, Set.mem_singleton_iff] at hx <;> subst hx <;>
          simp [chainFSInv, hd, hc] <;> omega
  · rintro ⟨β, h⟩ d hinv
    cases β with
    | loc σ =>
      simp [OracleAdv.simOracle, chainFSImpl, chainOracle, chainFSView, PMF.pure_map]
    | fs p ks ch =>
      obtain ⟨hp, hd, hc⟩ := hinv
      by_cases hpj : p = j
      · subst hpj
        cases d <;> simp [OracleAdv.simOracle, chainFSImpl, chainFSStep, chainFSNext, fsOracle,
          challCt, keyAEAD, hd, hc, chainOracle, chainStep, chainNext, chainFSView,
          PMF.pure_map]
        rfl
      · cases d <;> simp [OracleAdv.simOracle, chainFSImpl, chainFSStep, chainFSNext, fsOracle,
          keyAEAD, hd, hc, hpj, show ¬ j < p by omega, chainOracle, chainStep,
          chainNext, chainFSView, PMF.pure_map]
        rfl

/-- The FS-AEAD oracle of `keyAEAD` whose challenge answers the fixed key `K`. -/
noncomputable def fsFixedChallOracle (G : PRGDef Sd (Mk × Sd)) (K : Mk) (h : FSSt Sd) :
    FSQuery Unit Unit → PMF (FSAns Sd Mk × FSSt Sd)
  | .chall _ =>
    if !h.done && !h.corr then
      PMF.pure (.ct K, { h with cur := (G.stretch h.cur).2, done := true })
    else PMF.pure (.none, h)
  | d => fsOracle G (keyAEAD Mk) false h d

/-- **The uniform challenge drawn in advance.** A run against the ideal FS-AEAD oracle of
`keyAEAD` is a uniform key `K` followed by the run against `fsFixedChallOracle G K`. -/
theorem run_fsOracle_ideal_eq_bind (G : PRGDef Sd (Mk × Sd))
    (B : OracleAdv (FSQuery Unit Unit) (FSAns Sd Mk) Bool) (h : FSSt Sd) :
    OracleAdv.run (fsOracle G (keyAEAD Mk) true) B h =
      (PMF.uniformFintype Mk).bind fun K => OracleAdv.run (fsFixedChallOracle G K) B h := by
  refine OracleAdv.run_eq_bind_eager _ _ _
    (fun h d => match d with
      | .chall _ => !h.done && !h.corr
      | _ => false) ?_ ?_ (fun h => h.done = true) ?_ ?_ ?_ B h
  · intro s d hc
    cases d with
    | chall m =>
      simp only at hc
      simp [fsOracle, fsFixedChallOracle, hc, challCt]
    | _ => simp at hc
  · intro v s d hc
    cases d with
    | chall m =>
      simp only at hc
      simp [fsOracle, fsFixedChallOracle, hc]
    | _ => rfl
  · intro v s d hc x hx
    cases d with
    | chall m =>
      simp only at hc
      simp [fsFixedChallOracle, hc] at hx
      simp [hx]
    | _ => simp at hc
  · intro s d hs x hx
    cases d <;> simp only [fsOracle, PMF.support_pure, Set.mem_singleton_iff, Bool.and_eq_true,
      Bool.not_eq_eq_eq_not, Bool.not_true, PMF.mem_support_iff, ne_eq] at hx
    · rw [hx]; exact hs
    · split_ifs at hx
      · simp at hx
        grind
      · simp only [PMF.pure_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx
        rw [hx]; exact hs
    · rw [hx]; exact hs
  · intro s d hs
    cases d <;> simp [hs]

end FS

/-! ## The reduction to the left dual PRF of `mix` -/

section PRF

variable [SampleableType W] [DecidableEq Sl]

/-- The simulator of `chainPRFRed`: the chain from a seed of its own, the key of the challenge at
`j` at each salt from the PRF oracle. -/
def chainPRFImpl (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt)
    (j : ℕ) (sel : ℕ → Bool) (σ : ChainSt Sd Mk Sl) :
    ChainQuery W AD Sl Ct → OracleAdv Sl Kt (ChainAns Sd Mk W Ct × ChainSt Sd Mk Sl)
  | .chall m₀ m₁ s ad =>
    if σ.corr = false ∧ σ.pos = j then
      .query s fun k =>
        .ret (.ct (D₀.encrypt k (if sel σ.pos then m₁ else m₀) ad), chainNext G σ none (some s))
    else .ret (chainStep G mix D₀ sel σ (.chall m₀ m₁ s ad))
  | .dec i s c ad =>
    if i = j ∧ (σ.chal j).isSome then
      if σ.chal j = some s then .ret (.none, σ)
      else .query s fun k => .ret (.pt (D₀.decrypt k c ad), σ)
    else .ret (chainStep G mix D₀ sel σ (.dec i s c ad))
  | .send m s ad => .ret (chainStep G mix D₀ sel σ (.send m s ad))
  | .corrupt => .ret (chainStep G mix D₀ sel σ .corrupt)
  | .reveal i => .ret (chainStep G mix D₀ sel σ (.reveal i))

/-- **The reduction to the left dual PRF of `mix`** for the hop at the position `j` and the
selector `sel`: it asks the PRF oracle once at each salt where the key of the challenge at `j`
is used. -/
noncomputable def chainPRFRed [Fintype Sd] [Nonempty Sd] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) : OracleAdv Sl Kt Bool :=
  .rand (PMF.uniformFintype Sd) fun sd =>
    (OracleAdv.simulate (chainPRFImpl G mix D₀ j sel) A (chainInit sd)).bind fun x => .ret x.1

/-- The state with the key of the position `j` dropped once `j` holds a challenge. -/
def chainErase (j : ℕ) (τ : ChainSt Sd Mk Sl) : ChainSt Sd Mk Sl :=
  if (τ.chal j).isSome then { τ with keys := Function.update τ.keys j none } else τ

omit [SampleableType W] [DecidableEq Sl] in
/-- `chainErase` keeps the corruption flag. -/
@[simp] theorem chainErase_corr (j : ℕ) (τ : ChainSt Sd Mk Sl) :
    (chainErase j τ).corr = τ.corr := by
  unfold chainErase; split <;> rfl

omit [SampleableType W] [DecidableEq Sl] in
/-- `chainErase` keeps the position. -/
@[simp] theorem chainErase_pos (j : ℕ) (τ : ChainSt Sd Mk Sl) :
    (chainErase j τ).pos = τ.pos := by
  unfold chainErase; split <;> rfl

omit [SampleableType W] [DecidableEq Sl] in
/-- `chainErase` keeps the challenge salts. -/
@[simp] theorem chainErase_chal (j : ℕ) (τ : ChainSt Sd Mk Sl) :
    (chainErase j τ).chal = τ.chal := by
  unfold chainErase; split <;> rfl

/-- The invariant of a state with the key of the challenge at `j` taken from outside: the key is
stored at `j`, the position `j` is passed or the seed is revealed, and no challenge lies ahead. -/
def ChainKeyInv (j : ℕ) (K : Mk) (τ : ChainSt Sd Mk Sl) : Prop :=
  ((τ.chal j).isSome → τ.keys j = some K) ∧ (τ.corr = true ∨ j < τ.pos) ∧
    (τ.pos ≤ j → τ.chal j = none)

/-- Off the uses of the key of `j`, a step commutes with `chainErase j`. -/
theorem chainStep_erase (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (K : Mk) (sel : ℕ → Bool) (τ : ChainSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) (hτ : ChainKeyInv j K τ)
    (hd : ∀ s c ad, (τ.chal j).isSome → d ≠ .dec j s c ad) :
    chainStep G mix D₀ sel (chainErase j τ) d =
      ((chainStep G mix D₀ sel τ d).1, chainErase j (chainStep G mix D₀ sel τ d).2) := by
  obtain ⟨h1, h2, h3⟩ := hτ
  by_cases hj : (τ.chal j).isSome
  · have hp' : j ≠ τ.pos := fun h => by simp_all
    obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.1 hj
    have hK := h1 hj
    cases d with
    | dec i s c ad =>
      have hi : i ≠ j := fun h => hd s c ad hj (by rw [h])
      simp [chainErase, hs₀, chainStep, chainLook, Function.update_of_ne hi]
    | send m s ad =>
      simp [chainErase, hs₀, chainStep, chainNext, Function.update_of_ne hp',
        Function.update_comm hp']
    | chall m₀ m₁ s ad =>
      by_cases hc : τ.corr = true
      · simp [chainErase, hs₀, hc, chainStep]
      · simp [chainErase, hs₀, hc, chainStep, chainNext, Function.update_of_ne hp',
          Function.update_comm hp']
    | corrupt => simp [chainErase, hs₀, chainStep]
    | reveal i =>
      by_cases hi : i = j
      · subst hi
        simp [chainErase, hs₀, hK, chainStep, chainLook]
      · simp [chainErase, hs₀, chainStep, chainLook, Function.update_of_ne hi]
  · have hn : τ.chal j = none := Option.not_isSome_iff_eq_none.1 hj
    have hc : (chainStep G mix D₀ sel τ d).2.chal j = none := by
      cases d with
      | send m s ad =>
        by_cases hpj : j = τ.pos
        · simp [chainStep, chainNext, hpj]
        · simp [chainStep, chainNext, Function.update_of_ne hpj, hn]
      | chall m₀ m₁ s ad =>
        by_cases hco : τ.corr = true
        · simp [chainStep, hco, hn]
        · have hpj : j ≠ τ.pos := by
            rcases h2 with h | h
            · exact absurd h hco
            · omega
          simp [chainStep, chainNext, hco, Function.update_of_ne hpj, hn]
      | corrupt => simpa [chainStep] using hn
      | reveal i => simpa [chainStep] using hn
      | dec i s c ad => simpa [chainStep] using hn
    simp [chainErase, hn, hc]

/-- A step keeps `ChainKeyInv`. -/
theorem chainStep_keyInv (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (K : Mk) (sel : ℕ → Bool) (τ : ChainSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) (hτ : ChainKeyInv j K τ) :
    ChainKeyInv j K (chainStep G mix D₀ sel τ d).2 := by
  obtain ⟨h1, h2, h3⟩ := hτ
  have hsend : ∀ (k : Option Mk) (c : Option Sl), (j = τ.pos → c = none) →
      ChainKeyInv j K (chainNext G τ k c) := by
    intro k c hcn
    by_cases hpj : j = τ.pos
    · have hco : τ.corr = true := by
        rcases h2 with h | h
        · exact h
        · omega
      refine ⟨fun h => ?_, Or.inl hco, fun h => ?_⟩
      · simp [chainNext, hpj, hcn hpj] at h
      · simp only [chainNext] at h
        omega
    · refine ⟨fun h => ?_, ?_, fun h => ?_⟩
      · simp only [chainNext, Function.update_of_ne hpj] at h ⊢
        exact h1 h
      · rcases h2 with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [chainNext]; omega)
      · simp only [chainNext, Function.update_of_ne hpj] at h ⊢
        exact h3 (by omega)
  cases d with
  | send m s ad => exact hsend _ _ fun _ => rfl
  | chall m₀ m₁ s ad =>
    by_cases hco : τ.corr = true
    · simp only [chainStep, hco, ite_true]
      exact ⟨h1, h2, h3⟩
    · simp only [chainStep, hco, Bool.false_eq_true, ite_false]
      refine hsend _ _ fun h => ?_
      rcases h2 with h' | h'
      · exact absurd h' hco
      · omega
  | corrupt => exact ⟨h1, Or.inl rfl, h3⟩
  | reveal i => exact ⟨h1, h2, h3⟩
  | dec i s c ad => exact ⟨h1, h2, h3⟩

/-- The state of `chainPRFRed` that a state of `chainFSRed` and a state of the FS-AEAD game
stand for. -/
def chainKeyView (j : ℕ) : ChainFSSt Sd Mk Sl × FSSt Sd → ChainSt Sd Mk Sl
  | (.fs p ks ch, h) => ⟨h.cur, p, ks, ch, false⟩
  | (.loc τ, _) => chainErase j τ

/-- The invariant of `chainFSRed` against `fsFixedChallOracle G K`. -/
def ChainFSKeyInv (j : ℕ) (K : Mk) : ChainFSSt Sd Mk Sl × FSSt Sd → Prop
  | (.fs p _ ch, h) => p ≤ j ∧ h.done = false ∧ h.corr = false ∧ ∀ i, p ≤ i → ch i = none
  | (.loc τ, _) => ChainKeyInv j K τ

/-- **The FS-AEAD game with the challenge key `K` is the real PRF game of `chainPRFRed` at
`K`**, for each seed. -/
theorem run_fsFixedChallOracle_chainFSRed [SampleableType Mk] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool) (K : Mk)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) (sd : Sd) :
    (OracleAdv.run (fsFixedChallOracle G K) (chainFSRed G mix D₀ j sel A)
        ⟨sd, sd, false, false⟩).map Prod.fst =
      (OracleAdv.run (keyedOracle mix K)
        ((OracleAdv.simulate (chainPRFImpl G mix D₀ j sel) A (chainInit sd)).bind
          fun x => .ret x.1) ()).map Prod.fst := by
  rw [chainFSRed, OracleAdv.run_simulate_fst, OracleAdv.run_simulate_fst]
  refine OracleAdv.run_map_fst_of_map_state_inv _ _ (fun x => (chainKeyView j x, ()))
    (ChainFSKeyInv j K) ?_ ?_ A (.fs 0 (fun _ => none) (fun _ => none), ⟨sd, sd, false, false⟩)
    ⟨Nat.zero_le _, rfl, rfl, fun _ _ => rfl⟩
  · rintro ⟨β, h⟩ d hinv x hx
    cases β with
    | loc τ =>
      simp only [OracleAdv.simOracle, chainFSImpl, OracleAdv.run_ret, PMF.pure_map,
        PMF.mem_support_pure_iff] at hx
      subst hx
      exact chainStep_keyInv G mix D₀ j K sel τ d hinv
    | fs p ks ch =>
      obtain ⟨hp, hd, hc, hch⟩ := hinv
      by_cases hpj : p = j
      · subst hpj
        cases d <;> simp only [OracleAdv.simOracle, chainFSImpl, lt_self_iff_false, ↓reduceIte,
          chainFSStep, chainFSNext, OracleAdv.run_query, fsFixedChallOracle, fsOracle, hd,
          Bool.not_false, hc, Bool.and_self, PMF.pure_bind, OracleAdv.run_ret, PMF.support_map,
          PMF.support_pure, Set.image_singleton, Set.mem_singleton_iff] at hx <;> subst hx <;>
          simp_all [ChainFSKeyInv, ChainKeyInv]
      · cases d <;> simp only [OracleAdv.simOracle, chainFSImpl, show ¬ j < p by omega,
          ↓reduceIte, chainFSStep, chainFSNext, hpj, OracleAdv.run_query, fsFixedChallOracle, fsOracle,
          hd, hc, PMF.pure_bind, OracleAdv.run_ret, PMF.support_map, PMF.support_pure,
          Set.image_singleton, Set.mem_singleton_iff] at hx <;> subst hx <;>
          simp [ChainFSKeyInv, ChainKeyInv, hd, hc] <;>
          grind [Function.update_apply]
  · rintro ⟨β, h⟩ d hinv
    cases β with
    | loc τ =>
      obtain ⟨h1, h2, h3⟩ := hinv
      simp only [OracleAdv.simOracle, chainFSImpl, OracleAdv.run_ret, PMF.pure_map, chainKeyView]
      by_cases hint : ∃ s c ad, d = .dec j s c ad ∧ (τ.chal j).isSome
      · obtain ⟨s, c, ad, rfl, hj⟩ := hint
        obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.1 hj
        have hk := h1 hj
        by_cases hs : s₀ = s
        · subst hs
          simp [chainPRFImpl, chainErase, hs₀, chainStep, chainLook, hk, PMF.pure_map]
        · simp [chainPRFImpl, chainErase, hs₀, chainStep, chainLook, hk, keyedOracle, hs,
            PMF.pure_map]
      · have he := chainStep_erase G mix D₀ j K sel τ d ⟨h1, h2, h3⟩
          (fun s c ad hj hd => hint ⟨s, c, ad, hd, hj⟩)
        have hret : chainPRFImpl G mix D₀ j sel (chainErase j τ) d =
            .ret (chainStep G mix D₀ sel (chainErase j τ) d) := by
          cases d with
          | chall m₀ m₁ s ad =>
            have hn : ¬ ((chainErase j τ).corr = false ∧ (chainErase j τ).pos = j) := by
              rw [chainErase_corr, chainErase_pos]
              rintro ⟨hc, hp⟩
              rcases h2 with h | h
              · simp_all
              · omega
            simp only [chainPRFImpl, hn, ite_false]
          | dec i s c ad =>
            have hn : ¬ (i = j ∧ ((chainErase j τ).chal j).isSome) := by
              rw [chainErase_chal]
              rintro ⟨rfl, hj⟩
              exact hint ⟨s, c, ad, rfl, hj⟩
            simp only [chainPRFImpl, hn, ite_false]
          | send m s ad => rfl
          | corrupt => rfl
          | reveal i => rfl
        rw [hret, he]
        simp [PMF.pure_map]
    | fs p ks ch =>
      obtain ⟨hp, hd, hc, hch⟩ := hinv
      by_cases hpj : p = j
      · subst hpj
        cases d <;> simp [OracleAdv.simOracle, chainFSImpl, chainFSStep, chainFSNext,
          fsFixedChallOracle, fsOracle, keyAEAD, hd, hc, chainPRFImpl, keyedOracle, chainStep, chainNext,
          chainKeyView, chainErase, chainLook, hch p le_rfl, PMF.pure_map] <;> rfl
      · cases d <;> simp [OracleAdv.simOracle, chainFSImpl, chainFSStep, chainFSNext,
          fsFixedChallOracle, fsOracle, keyAEAD, hd, hc, hpj, show ¬ j < p by omega, chainPRFImpl,
          chainStep, chainNext, chainKeyView, chainErase, chainLook, hch j hp, PMF.pure_map] <;>
          rfl

/-- **The ideal FS-AEAD game of `chainFSRed` is the real PRF game of `chainPRFRed`.** -/
theorem fsGame_chainFSRed_ideal [SampleableType Mk] [Fintype Sd] [Nonempty Sd]
    (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ)
    (sel : ℕ → Bool) (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    fsaead_corrupt_game G (keyAEAD Mk) true (chainFSRed G mix D₀ j sel A) =
      realGame mix (chainPRFRed G mix D₀ j sel A) := by
  unfold fsaead_corrupt_game realGame chainPRFRed
  congr 1
  simp only [run_fsOracle_ideal_eq_bind, PMF.map_bind, run_fsFixedChallOracle_chainFSRed,
    OracleAdv.run_rand]
  rw [PMF.bind_comm]

/-- The salt of the challenge at `j` survives a step other than that challenge, from a state
without a challenge ahead. -/
theorem chainStep_chal_j (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool) (σ : ChainSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) (hpj : σ.pos ≤ j → σ.chal j = none)
    (hd : ∀ m₀ m₁ s ad, d = .chall m₀ m₁ s ad → ¬ (σ.corr = false ∧ σ.pos = j)) :
    (chainStep G mix D₀ sel σ d).2.chal j = σ.chal j := by
  cases d with
  | send m s ad =>
    by_cases h : j = σ.pos
    · subst h
      simp [chainStep, chainNext, hpj le_rfl]
    · simp [chainStep, chainNext, Function.update_of_ne h]
  | chall m₀ m₁ s ad =>
    have h := hd m₀ m₁ s ad rfl
    by_cases hc : σ.corr = true
    · simp [chainStep, hc]
    · have hne : j ≠ σ.pos := fun e => h ⟨by simpa using hc, e.symm⟩
      simp [chainStep, hc, chainNext, Function.update_of_ne hne]
  | corrupt => rfl
  | reveal i => rfl
  | dec i s c ad => rfl

/-- The cost of a query for `chainPRFRed` at the position `j`: `1` for a challenge and for a
decryption at `j`, `0` otherwise. -/
def chainPRFCost (j : ℕ) : ChainQuery W AD Sl Ct → ℕ
  | .chall .. => 1
  | .dec i .. => if i = j then 1 else 0
  | _ => 0

/-- A step of `chainPRFRed` asks the PRF oracle at most the cost of its query. -/
theorem chainPRFImpl_isQueryBound (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool) (σ : ChainSt Sd Mk Sl)
    (d : ChainQuery W AD Sl Ct) :
    (chainPRFImpl G mix D₀ j sel σ d).IsQueryBound (chainPRFCost j d) := by
  cases d with
  | chall m₀ m₁ s ad =>
    simp only [chainPRFImpl, chainPRFCost]
    split
    · exact fun _ => trivial
    · trivial
  | dec i s c ad =>
    simp only [chainPRFImpl, chainPRFCost]
    split_ifs with h1 h2 <;> grind [OracleAdv.IsQueryBound]
  | send m s ad => trivial
  | corrupt => trivial
  | reveal i => trivial

/-- **`chainPRFRed` asks at most `q` PRF queries** for an adversary with at most `q` challenges
and decryptions at the position `j`. -/
theorem chainPRFRed_isQueryBound [Fintype Sd] [Nonempty Sd] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) {q : ℕ}
    (hA : A.IsQueryBoundBy (chainPRFCost j) q) :
    (chainPRFRed G mix D₀ j sel A).IsQueryBound q := fun sd => by
  have h := OracleAdv.isQueryBound_bind (n := 0)
    (OracleAdv.isQueryBound_simulate _ _ (chainPRFImpl_isQueryBound G mix D₀ j sel) hA
      (chainInit sd))
    (f := fun x => (OracleAdv.ret x.1 : OracleAdv Sl Kt Bool)) fun _ => trivial
  simpa using h

end PRF

/-! ## The reduction to the one-time game of `D₀` -/

section OneTimeRed

variable [SampleableType W] [DecidableEq Sl] [SampleableType Ct] [SampleableType Kt]

/-- The table of salted keys of the position `j` without the entry at the challenge salt. -/
def chainFilt (j : ℕ) (σ : ChainSt Sd Mk Sl) (t : List (Sl × Kt)) : List (Sl × Kt) :=
  t.filter fun e => decide (σ.chal j ≠ some e.1)

/-- The simulator of `chainOneTimeRed`: the chain from a seed of its own, the challenge at `j` as
the query of the one-time game, and the keys of `j` at the other salts from a random function of
its own. -/
noncomputable def chainOneTimeImpl (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (x : ChainSt Sd Mk Sl × List (Sl × Kt)) : ChainQuery W AD Sl Ct →
      OracleAdv (W × AD) (Option Ct)
        (ChainAns Sd Mk W Ct × (ChainSt Sd Mk Sl × List (Sl × Kt)))
  | .chall m₀ m₁ s ad =>
    if x.1.corr = false ∧ x.1.pos = j then
      .query ((if sel x.1.pos then m₁ else m₀), ad) fun a => match a with
        | some c => .ret (.ct c, (chainNext G x.1 none (some s), x.2))
        | none => .ret (.none, x)
    else
      .ret ((chainStep G mix D₀ sel x.1 (.chall m₀ m₁ s ad)).1,
        ((chainStep G mix D₀ sel x.1 (.chall m₀ m₁ s ad)).2, x.2))
  | .dec i s c ad =>
    if i = j ∧ (x.1.chal j).isSome then
      if x.1.chal j = some s then .ret (.none, x)
      else .rand (rfOracle x.2 s) fun y => .ret (.pt (D₀.decrypt y.1 c ad), (x.1, y.2))
    else
      .ret ((chainStep G mix D₀ sel x.1 (.dec i s c ad)).1,
        ((chainStep G mix D₀ sel x.1 (.dec i s c ad)).2, x.2))
  | .send m s ad =>
    .ret ((chainStep G mix D₀ sel x.1 (.send m s ad)).1,
      ((chainStep G mix D₀ sel x.1 (.send m s ad)).2, x.2))
  | .corrupt =>
    .ret ((chainStep G mix D₀ sel x.1 .corrupt).1, ((chainStep G mix D₀ sel x.1 .corrupt).2, x.2))
  | .reveal i =>
    .ret ((chainStep G mix D₀ sel x.1 (.reveal i)).1,
      ((chainStep G mix D₀ sel x.1 (.reveal i)).2, x.2))

/-- **The reduction to the one-time game of `D₀`** for the hop at the position `j` and the
selector `sel`: it asks the challenge at `j` as its one encryption. -/
noncomputable def chainOneTimeRed [Fintype Sd] [Nonempty Sd] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    OracleAdv (W × AD) (Option Ct) Bool :=
  .rand (PMF.uniformFintype Sd) fun sd =>
    (OracleAdv.simulate (chainOneTimeImpl G mix D₀ j sel) A (chainInit sd, [])).bind
      fun x => .ret x.1

omit [SampleableType W] [SampleableType Ct] [SampleableType Kt] in
/-- A lookup at `s` ignores a filter that drops only entries at other keys. -/
theorem chainLookup_filter (p : Sl × Kt → Bool) (s : Sl) (hp : ∀ e, p e = false → e.1 ≠ s)
    (t : List (Sl × Kt)) : (t.filter p).lookup s = t.lookup s := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    rw [List.filter_cons]
    cases hpe : p (k, v)
    · have hk : (s == k) = false := beq_eq_false_iff_ne.2 fun h => hp _ hpe h.symm
      simp only [Bool.false_eq_true, ite_false, ih, List.lookup, hk]
    · simp only [ite_true, List.lookup, ih]

omit [SampleableType W] [SampleableType Ct] in
/-- The random function commutes with dropping the entries at another salt. -/
theorem rfOracle_filter (c : Option Sl) (s : Sl) (hs : c ≠ some s) (t : List (Sl × Kt)) :
    rfOracle (t.filter fun e => decide (c ≠ some e.1)) s =
      (rfOracle t s).map fun y => (y.1, y.2.filter fun e => decide (c ≠ some e.1)) := by
  unfold rfOracle
  have hp : ∀ e : Sl × Kt, decide (c ≠ some e.1) = false → e.1 ≠ s := fun e he h => by
    simp only [decide_eq_false_iff_not, not_not] at he
    exact hs (he.trans (by rw [h]))
  rw [chainLookup_filter _ s hp t]
  cases t.lookup s <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def, hs]

/-- The state of `chainOneTimeRed` and of the one-time oracle that a state of `chainPRFRed` and
of the random function stand for: the entry at the challenge salt leaves the table, and the
one-time oracle has answered once the challenge at `j` is taken. -/
def chainOTView (j : ℕ) (x : ChainSt Sd Mk Sl × List (Sl × Kt)) :
    (ChainSt Sd Mk Sl × List (Sl × Kt)) × Bool :=
  ((x.1, chainFilt j x.1 x.2), (x.1.chal j).isSome)

/-- Before the challenge at `j` the table of the random function is empty, and no challenge lies
ahead of the position. -/
def ChainOTInv (j : ℕ) (x : ChainSt Sd Mk Sl × List (Sl × Kt)) : Prop :=
  (x.1.pos ≤ j → x.1.chal j = none) ∧ (x.1.chal j = none → x.2 = [])

/-- **The random-function game of `chainPRFRed` is the real one-time game of
`chainOneTimeRed`.** -/
theorem rfGame_chainPRFRed [Fintype Sd] [Nonempty Sd] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    rfGame (chainPRFRed G mix D₀ j sel A) =
      liftPMF (oneTimeRun D₀ false (chainOneTimeRed G mix D₀ j sel A)) := by
  unfold rfGame oneTimeRun chainPRFRed chainOneTimeRed
  simp only [OracleAdv.run_rand, PMF.map_bind]
  congr 1
  refine congrArg _ (funext fun sd => ?_)
  rw [OracleAdv.run_simulate_fst, OracleAdv.run_simulate_fst]
  refine OracleAdv.run_map_fst_of_map_state_inv _ _ (chainOTView j) (ChainOTInv j) ?_ ?_ A
    (chainInit sd, []) ⟨fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨σ, t⟩ d ⟨h1, h2⟩ x hx
    dsimp only at h1 h2
    have hloc : (∀ m₀ m₁ s ad, d = .chall m₀ m₁ s ad → ¬ (σ.corr = false ∧ σ.pos = j)) →
        x = ((chainStep G mix D₀ sel σ d).1, ((chainStep G mix D₀ sel σ d).2, t)) →
          ChainOTInv j x.2 := by
      rintro hd rfl
      have hc := chainStep_chal_j G mix D₀ j sel σ d h1 hd
      have hp := (chainStep_pos G mix D₀ sel σ d).1
      refine ⟨fun h => ?_, fun h => h2 ?_⟩
      · dsimp only at h ⊢
        exact hc.trans (h1 (by omega))
      · dsimp only at h
        rw [← hc]
        exact h
    cases d with
    | chall m₀ m₁ s ad =>
      by_cases hcj : σ.corr = false ∧ σ.pos = j
      · have ht : t = [] := h2 (h1 (by omega))
        subst ht
        obtain ⟨hc, rfl⟩ := hcj
        simp only [OracleAdv.simOracle, chainPRFImpl, hc, and_self, ↓reduceIte,
          OracleAdv.run_query, rfOracle, List.lookup_nil, OracleAdv.run_ret, PMF.bind_map,
          PMF.support_map, PMF.support_bind, PMF.support_uniformFintype, Set.top_eq_univ,
          Set.mem_univ, Function.comp_apply, PMF.support_pure, Set.iUnion_true,
          Set.iUnion_singleton_eq_range, Set.mem_image, Set.mem_range, exists_exists_eq_and] at hx
        obtain ⟨r, rfl⟩ := hx
        exact ⟨fun h => by simp [chainNext] at h, fun h => by simp [chainNext] at h⟩
      · simp only [OracleAdv.simOracle, chainPRFImpl, hcj, ite_false, OracleAdv.run_ret,
          PMF.pure_map, PMF.mem_support_pure_iff] at hx
        exact hloc (fun _ _ _ _ he => by cases he; exact hcj) hx
    | dec i s c ad =>
      by_cases hi : i = j ∧ (σ.chal j).isSome
      · have hn : σ.chal j ≠ none := Option.isSome_iff_ne_none.1 hi.2
        have hσ : x.2.1 = σ := by
          by_cases hs : σ.chal j = some s
          · simp only [OracleAdv.simOracle, chainPRFImpl, hi, hs, Option.isSome_some, and_self,
              ↓reduceIte, OracleAdv.run_ret, PMF.support_map, PMF.support_pure,
              Set.image_singleton, Set.mem_singleton_iff] at hx
            rw [hx]
          · simp [OracleAdv.simOracle, chainPRFImpl, hi, hs] at hx
            grind
        exact ⟨fun h => by rw [hσ] at h ⊢; exact h1 h, fun h => absurd (hσ ▸ h) hn⟩
      · simp only [OracleAdv.simOracle, chainPRFImpl, hi, ite_false, OracleAdv.run_ret,
          PMF.pure_map, PMF.mem_support_pure_iff] at hx
        exact hloc (fun _ _ _ _ he => by cases he) hx
    | send m s ad =>
      simp only [OracleAdv.simOracle, chainPRFImpl, OracleAdv.run_ret, PMF.pure_map,
        PMF.mem_support_pure_iff] at hx
      exact hloc (fun _ _ _ _ he => by cases he) hx
    | corrupt =>
      simp only [OracleAdv.simOracle, chainPRFImpl, OracleAdv.run_ret, PMF.pure_map,
        PMF.mem_support_pure_iff] at hx
      exact hloc (fun _ _ _ _ he => by cases he) hx
    | reveal i =>
      simp only [OracleAdv.simOracle, chainPRFImpl, OracleAdv.run_ret, PMF.pure_map,
        PMF.mem_support_pure_iff] at hx
      exact hloc (fun _ _ _ _ he => by cases he) hx
  · rintro ⟨σ, t⟩ d ⟨h1, h2⟩
    dsimp only at h1 h2
    have hloc := fun hd => chainStep_chal_j G mix D₀ j sel σ d h1 hd
    cases d with
    | chall m₀ m₁ s ad =>
      by_cases hcj : σ.corr = false ∧ σ.pos = j
      · have ht : t = [] := h2 (h1 (by omega))
        have hn : σ.chal j = none := h1 (by omega)
        subst ht
        obtain ⟨hc, rfl⟩ := hcj
        simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, hc, rfOracle, oneTimeOracle,
          oneTimeEnc, challCt, chainOTView, chainFilt, chainNext, hn, PMF.map_comp,
          Function.comp_def]
        grind only [PMF.map_bind, PMF.bind_congr_support, PMF.pure_map, = Function.update.eq_1,
          = List.filter_cons, = Option.isSome_some, = List.filter_nil]
      · have hc := hloc fun _ _ _ _ he => by cases he; exact hcj
        simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, hcj, chainOTView, chainFilt,
          hc, PMF.pure_map]
    | dec i s c ad =>
      by_cases hi : i = j ∧ (σ.chal j).isSome
      · obtain ⟨rfl, hj⟩ := hi
        obtain ⟨s₀, hs₀⟩ := Option.isSome_iff_exists.1 hj
        by_cases hs : s₀ = s
        · subst hs
          simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, hs₀, chainOTView, PMF.pure_map]
        · have hne : σ.chal i ≠ some s := by rw [hs₀]; simpa using hs
          have hf : (t.filter fun e => decide ¬s₀ = e.1) =
              t.filter fun e => decide (σ.chal i ≠ some e.1) := by
            simp [hs₀]
          simp only [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, hs₀,
            Option.some.injEq, hs, ite_false, chainOTView, chainFilt]
          simp only [ne_eq, hs₀, Option.some.injEq, Option.isSome_some, and_self, ite_true, hf,
            rfOracle_filter _ s hne, OracleAdv.run_query, OracleAdv.run_rand, OracleAdv.run_ret]
          simp [PMF.map_bind, PMF.bind_map, PMF.pure_map, hs₀, Function.comp_def, chainOTView,
            chainFilt]
      · have hc := hloc fun _ _ _ _ he => by cases he
        simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, hi, chainOTView, chainFilt,
          hc, PMF.pure_map]
    | send m s ad =>
      have hc := hloc fun _ _ _ _ he => by cases he
      simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, chainOTView, chainFilt, hc,
        PMF.pure_map]
    | corrupt =>
      have hc := hloc fun _ _ _ _ he => by cases he
      simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, chainOTView, chainFilt, hc,
        PMF.pure_map]
    | reveal i =>
      have hc := hloc fun _ _ _ _ he => by cases he
      simp [OracleAdv.simOracle, chainPRFImpl, chainOneTimeImpl, chainOTView, chainFilt, hc,
        PMF.pure_map]

/-- **The ideal one-time game of `chainOneTimeRed` does not see the challenge at `j`**: selectors
that agree off `j` give the same game. -/
theorem oneTimeRun_chainOneTimeRed_ideal [Fintype Sd] [Nonempty Sd] (G : PRGDef Sd (Mk × Sd))
    (mix : Mk → Sl → Kt) (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel sel' : ℕ → Bool)
    (hs : ∀ i, i ≠ j → sel i = sel' i)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    oneTimeRun D₀ true (chainOneTimeRed G mix D₀ j sel A) =
      oneTimeRun D₀ true (chainOneTimeRed G mix D₀ j sel' A) := by
  have he : ∀ (m m' : W) (ad : AD) (b : Bool),
      oneTimeOracle (oneTimeEnc D₀ true) b (m, ad) =
        oneTimeOracle (oneTimeEnc D₀ true) b (m', ad) := by
    intro m m' ad b
    cases b <;> simp [oneTimeOracle, oneTimeEnc, challCt]
  have hO : OracleAdv.simOracle (chainOneTimeImpl G mix D₀ j sel)
      (oneTimeOracle (oneTimeEnc D₀ true)) = OracleAdv.simOracle
        (chainOneTimeImpl G mix D₀ j sel') (oneTimeOracle (oneTimeEnc D₀ true)) := by
    funext x d
    obtain ⟨⟨σ, t⟩, b⟩ := x
    cases d with
    | chall m₀ m₁ s ad =>
      by_cases hcj : σ.corr = false ∧ σ.pos = j
      · simp only [OracleAdv.simOracle, chainOneTimeImpl, hcj, and_self, ite_true,
          OracleAdv.run_query]
        rw [he _ (if sel' j then m₁ else m₀)]
      · have hst : chainStep G mix D₀ sel σ (.chall m₀ m₁ s ad) =
            chainStep G mix D₀ sel' σ (.chall m₀ m₁ s ad) := by
          refine chainStep_sel_congr G mix D₀ σ _ ?_
          by_cases hc : σ.corr = true
          · exact Or.inl hc
          · exact Or.inr (hs _ fun h => hcj ⟨by simpa using hc, h⟩)
        simp only [OracleAdv.simOracle, chainOneTimeImpl, hcj, ite_false, hst]
    | send m s ad => rfl
    | corrupt => rfl
    | reveal i => rfl
    | dec i s c ad => rfl
  unfold oneTimeRun chainOneTimeRed
  simp only [OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun sd => ?_)
  simp only [OracleAdv.run_simulate_fst, hO]

end OneTimeRed

/-! ## The bound -/

section Bound

/-- The mean of the zero bound is zero. -/
theorem oneTimeMean_zero {W' Ct' AD' : Type} (A : OracleAdv (W' × AD') (Option Ct') Bool) :
    oneTimeMean (fun _ _ => 0) A = 0 := by
  induction A with
  | ret a => rfl
  | rand p k ih => simp [oneTimeMean, ih]
  | query m k _ => rfl

/-- The one-time advantage against `keyAEAD` is zero: its ciphertext is a uniform key. -/
theorem keyAEAD_oneTime_advantage_eq_zero [SampleableType Mk]
    (B : OracleAdv (Unit × Unit) (Option Mk) Bool) :
    AEAD_OneTime_Advantage (keyAEAD Mk) B = 0 := by
  have h : ∀ (m : Unit × Unit) (C : AEAD_Adversary Mk),
      AEAD_Advantage (keyAEAD Mk) m.1 m.2 C ≤ 0 := fun m C => by
    simp [AEAD_Advantage, AEAD_Game_Real, AEAD_Game_Ideal, keyAEAD]
  exact le_antisymm ((AEAD_OneTime_Advantage_le _ h B).trans (oneTimeMean_zero B).le) bot_le

variable [SampleableType W] [DecidableEq Sl] [SampleableType Ct] [SampleableType Kt]
  [SampleableType Mk] [Fintype Sd] [Nonempty Sd]

/-- **The bound of the hop at the position `j` for the selector `sel`**: the PRG advantages of
the FS-AEAD reductions of `chainFSRed` at the positions `i ≤ j`, for the real and the uniform
challenge, the left dual-PRF advantage of `mix` against `chainPRFRed`, and the one-time
advantage of `D₀` against `chainOneTimeRed`. -/
noncomputable def chainHopBound (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (j + 1),
      PRG_Advantage G (fsCorrPRGRed G (keyAEAD Mk) false i (chainFSRed G mix D₀ j sel A)) +
    ∑ i ∈ Finset.range (j + 1),
      PRG_Advantage G (fsCorrPRGRed G (keyAEAD Mk) true i (chainFSRed G mix D₀ j sel A)) +
    DualPRF_Left_Advantage mix (chainPRFRed G mix D₀ j sel A) +
    AEAD_OneTime_Advantage D₀ (chainOneTimeRed G mix D₀ j sel A)

/-- One side of the hop at `j`: the chain game with the selector `sel` is at most
`chainHopBound` from the ideal one-time game of `chainOneTimeRed`. -/
theorem chainGame_advantage_oneTimeIdeal_le (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel : ℕ → Bool)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    Advantage (chainGame G mix D₀ sel A)
        (liftPMF (oneTimeRun D₀ true (chainOneTimeRed G mix D₀ j sel A))) ≤
      chainHopBound G mix D₀ j sel A := by
  have hFS : FSAEAD_Corrupt_Advantage G (keyAEAD Mk) (chainFSRed G mix D₀ j sel A) ≤
      ∑ i ∈ Finset.range (j + 1),
          PRG_Advantage G (fsCorrPRGRed G (keyAEAD Mk) false i (chainFSRed G mix D₀ j sel A)) +
        ∑ i ∈ Finset.range (j + 1),
          PRG_Advantage G (fsCorrPRGRed G (keyAEAD Mk) true i (chainFSRed G mix D₀ j sel A)) := by
    have h := fsaead_corrupt_advantage_le_oneTime G (keyAEAD Mk) (j + 1)
      (chainFSRed G mix D₀ j sel A) (chainFSRed_isQueryBoundBy G mix D₀ j sel A)
    rwa [keyAEAD_oneTime_advantage_eq_zero, add_zero] at h
  have hOT := advantage_oneTimeRun_le D₀ (chainOneTimeRed G mix D₀ j sel A)
  unfold FSAEAD_Corrupt_Advantage at hFS
  rw [fsGame_chainFSRed_real, fsGame_chainFSRed_ideal] at hFS
  rw [← rfGame_chainPRFRed] at hOT
  unfold chainHopBound DualPRF_Left_Advantage PRF_q_Advantage
  calc Advantage (chainGame G mix D₀ sel A)
        (liftPMF (oneTimeRun D₀ true (chainOneTimeRed G mix D₀ j sel A)))
      ≤ Advantage (chainGame G mix D₀ sel A) (realGame mix (chainPRFRed G mix D₀ j sel A)) +
        (Advantage (realGame mix (chainPRFRed G mix D₀ j sel A))
            (rfGame (chainPRFRed G mix D₀ j sel A)) +
          Advantage (rfGame (chainPRFRed G mix D₀ j sel A))
            (liftPMF (oneTimeRun D₀ true (chainOneTimeRed G mix D₀ j sel A)))) :=
        (advantage_triangle _ _ _).trans (add_le_add le_rfl (advantage_triangle _ _ _))
    _ ≤ _ := by
      rw [← add_assoc]
      gcongr

/-- **The hop at `j`.** Two selectors that differ only at `j` give chain games at most the sum
of their hop bounds apart. -/
theorem chainGame_advantage_hop_le (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (j : ℕ) (sel sel' : ℕ → Bool) (hs : ∀ i, i ≠ j → sel i = sel' i)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool) :
    Advantage (chainGame G mix D₀ sel A) (chainGame G mix D₀ sel' A) ≤
      chainHopBound G mix D₀ j sel A + chainHopBound G mix D₀ j sel' A := by
  have h1 := chainGame_advantage_oneTimeIdeal_le G mix D₀ j sel A
  have h2 := chainGame_advantage_oneTimeIdeal_le G mix D₀ j sel' A
  rw [← oneTimeRun_chainOneTimeRed_ideal G mix D₀ j sel sel' hs A, Advantage_sym] at h2
  exact (advantage_triangle _ _ _).trans (add_le_add h1 h2)

/-- **The left-or-right hybrid over the chain.** For every adversary `A` with at most `q` sends
and challenges, the left-or-right advantage against the chain is at most the sum over the
positions `j < q` of the hop bounds of the hybrids `j` and `j + 1`: the PRG advantages of the
FS-AEAD reductions at the positions `i ≤ j`, the left dual-PRF advantage of `mix` keyed by the key
of `j`, and the one-time advantage of `D₀`, each at an explicit reduction. -/
theorem chainLR_advantage_le (G : PRGDef Sd (Mk × Sd)) (mix : Mk → Sl → Kt)
    (D₀ : AEADDef W Ct AD Kt) (q : ℕ)
    (A : OracleAdv (ChainQuery W AD Sl Ct) (ChainAns Sd Mk W Ct) Bool)
    (hA : A.IsQueryBoundBy chainCost q) :
    ChainLR_Advantage G mix D₀ A ≤
      ∑ j ∈ Finset.range q, (chainHopBound G mix D₀ j (chainSel j) A +
        chainHopBound G mix D₀ j (chainSel (j + 1)) A) := by
  have h0 : (fun _ : ℕ => false) = chainSel 0 := by
    funext i
    simp [chainSel]
  have hq : chainGame G mix D₀ (fun _ => true) A = chainGame G mix D₀ (chainSel q) A := by
    unfold chainGame
    congr 1
    refine congrArg _ (funext fun sd => ?_)
    rw [run_chainOracle_congr G mix D₀ (fun _ => true) (chainSel q) A q _ hA fun i _ h => by
      simp only [chainInit, zero_add] at h
      simp [chainSel, h]]
  unfold ChainLR_Advantage
  rw [h0, hq]
  refine (HybridArgument.advantage_hybrid_dep_bool
    (fun n => chainGame G mix D₀ (chainSel n) A) q).trans ?_
  exact Finset.sum_le_sum fun j _ => chainGame_advantage_hop_le G mix D₀ j _ _
    (fun i hi => by simp only [chainSel]; grind) A

end Bound

end CatCrypt.Crypto.Messaging

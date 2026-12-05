/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ACD19.Definitions
public import CatCryptCore.Crypto.Assumptions.OWF

/-!
# The constructions of Alwen, Coretti and Dodis for secure messaging

The FS-AEAD scheme of Figure 6 over an AEAD scheme and a PRG, with the functions `FS-Stop` and
`FS-Max` of §4.2.1, and the secure-messaging scheme of Figure 8 over a CKA scheme, an FS-AEAD
scheme with these two functions and a PRF-PRNG. The numbering is that of the authors' copy of
27 March 2019.

The word `error` of both figures returns the state before the call, the index of the ciphertext
(in Figure 8 also its epoch) and the message `⊥`. This is Definition 7 (A) and (B) for rejected
ciphertexts, which the figures leave open.

## Repairs

* R10 (Figure 6, `skip`): the printed `D[u] ← K` stores all skipped keys at the index `u`. The
  key is stored at its own index `D[i_B] ← K`, as in Figure 9.
* R11 (Figure 6, `FS-Rcv`): as printed, an index `i ≤ i_B` without a stored key is decrypted
  under the next key of the chain and `i_B ← i` moves the counter back. After a corruption of the
  sender this accepts a second ciphertext at a used index. Such an index is rejected.
* R12 (§4.2.1, `FS-Max`): the text prints that the session is erased "as soon as `ℓ` messages
  have been received" and gives no rule for an index above `ℓ`. A session that accepts one
  keeps a closed epoch open to the keys of a corrupted chain. After `FS-Max(v, ℓ)` these indices
  are rejected and their stored keys are removed.

## Main definitions

* `FSAEADMemScheme`: Definition 14 with `FS-Stop` and `FS-Max`
* `ChainState`, `chainFS`: Figure 6
* `RatchetHeader`, `RatchetState`, `ratchetSM`, `ratchetTI`: Figure 8 and its function from
  ciphertexts to epochs and indices
* `FSAEADScheme.CorrespondsTo`: the index of `FS-Rcv` is a function of the ciphertext
* `SMScheme.RejectKeepsState`: Definition 7 (A)

## Main results

* `chainFS_correspondsTo`, `chainFS_reject`: the index is in the ciphertext, and a rejection
  keeps the state
* `chainFS_immediate_decryption`, `chainFS_out_of_order`: honest delivery decrypts, also ahead of
  and after later messages
* `ratchetSM_correspondsTo`, `ratchetSM_rejectKeepsState`, `ratchetSM_accept`: Definition 7
  (B), (A), and (D) with (E)
* `ratchetSM_rcv_send_epoch`, `ratchetSM_rcv_send_session`, `ratchetSM_first_delivery`: honest
  delivery decrypts, at the first message of an epoch and within a session

## References

* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019; authors' copy of 27 March 2019,
  <https://cims.nyu.edu/~dodis/ps/signal.pdf>
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging.ACD19

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Assumptions

/-- **Definition 14 with the memory management of §4.2.1**: an FS-AEAD scheme with the functions
`FS-Stop`, for the sender, and `FS-Max`, for the receiver. The erasure by `FS-Stop` is the
removal of the state by the caller. The paper gives no formal requirement on the two
functions, and the game of Figure 5 does not use them. -/
structure FSAEADMemScheme (K V AD M E : Type) extends FSAEADScheme K V AD M E where
  /-- `FS-Stop(v)`: the number of messages of the session. -/
  fsStop : V → ℕ
  /-- `FS-Max(v, ℓ)`: the state that remembers `ℓ` as the number of messages of the session. -/
  fsMax : V → ℕ → V

/-- The index that `FS-Rcv` returns is the function `idx` of the ciphertext, also on
rejection. -/
def FSAEADScheme.CorrespondsTo {K V AD M E : Type} (FS : FSAEADScheme K V AD M E)
    (idx : E → ℕ) : Prop :=
  ∀ v a e, (FS.fsRcv v a e).2.1 = idx e

/-- **Definition 7 (A)**: whenever `Rcv` outputs `m = ⊥`, the state is unchanged. -/
def SMScheme.RejectKeepsState {K S M C R : Type} (SM : SMScheme K S M C R) : Prop :=
  ∀ s c, ∀ x ∈ (SM.rcv s c).support, x.2.2.2 = none → x.1 = s

/-! ## FS-AEAD from an AEAD scheme and a PRG (Figure 6) -/

/-- A state of the scheme of Figure 6. -/
inductive ChainState (W Kt : Type)
  /-- The variables `(w, i_A)` of the sender. -/
  | sender (w : W) (i : ℕ)
  /-- The variables `(w, i_B, D)` of the receiver and the value `ℓ` that `FS-Max` stored. -/
  | receiver (w : W) (i : ℕ) (D : List (ℕ × Kt)) (max : Option ℕ)
  /-- A session that has been erased from memory. -/
  | erased

section Chain

variable {W Kt AD M Ct : Type}

/-- The next state `w` of the chain of the PRG `G : W → W × K`. -/
def chainNext (G : PRGDef W (W × Kt)) (w : W) : W := (G.stretch w).1

/-- **`skip`** of Figure 6 over `n` indices from the state `w` at the counter `i`: the new state
and the dictionary.

Repair R10: the key is stored at its own index, where the figure prints `D[u] ← K`. -/
def chainSkip (G : PRGDef W (W × Kt)) : ℕ → W → ℕ → List (ℕ × Kt) → W × List (ℕ × Kt)
  | 0, w, _, D => (w, D)
  | n + 1, w, i, D => chainSkip G n (chainNext G w) (i + 1) ((i + 1, (G.stretch w).2) :: D)

/-- The lines of `FS-Rcv` of Figure 6 up to the decryption: the key of the index `j`, with the
values of `w`, `i_B` and `D` after an acceptance.

Repair R11: an index `j ≤ i_B` without a stored key has no key. -/
def chainKeyAt (G : PRGDef W (W × Kt)) (w : W) (i : ℕ) (D : List (ℕ × Kt)) (j : ℕ) :
    Option (Kt × W × ℕ × List (ℕ × Kt)) :=
  match D.lookup j with
  | some K => some (K, w, i, D.filter fun x => x.1 != j)
  | none =>
    if i < j then
      let sk := chainSkip G (j - i - 1) w i D
      some ((G.stretch sk.1).2, chainNext G sk.1, j, sk.2)
    else none

/-- The receiver state with the erasure of §4.2.1: erased if `ℓ` is stored, the counter has
reached `ℓ` and no skipped key is left. -/
def chainSettle (w : W) (i : ℕ) (D : List (ℕ × Kt)) (max : Option ℕ) : ChainState W Kt :=
  if max.elim false (fun ℓ => decide (ℓ ≤ i)) && D.isEmpty then .erased
  else .receiver w i D max

/-- **`FS-Rcv`** of Figure 6.

Repair R12: an index above the stored `ℓ` is rejected. -/
def chainRcv [SampleableType M] (AE : AEADDef M Ct (ℕ × AD) Kt) (G : PRGDef W (W × Kt))
    (v : ChainState W Kt) (a : AD) (e : ℕ × Ct) : ChainState W Kt × ℕ × Option M :=
  match v with
  | .receiver w i D max =>
    if max.elim true (fun ℓ => decide (e.1 ≤ ℓ)) then
      match chainKeyAt G w i D e.1 with
      | none => (v, e.1, none)
      | some (K, w', i', D') =>
        match AE.decrypt K e.2 (e.1, a) with
        | none => (v, e.1, none)
        | some m => (chainSettle w' i' D' max, e.1, some m)
    else (v, e.1, none)
  | _ => (v, e.1, none)

/-- **`FS-Send`** of Figure 6. The function is total: on a state that is no sender state, where
the figure does not define it, it returns the default ciphertext. -/
def chainSend [SampleableType M] [Inhabited Ct] (AE : AEADDef M Ct (ℕ × AD) Kt)
    (G : PRGDef W (W × Kt)) (v : ChainState W Kt) (a : AD) (m : M) :
    ChainState W Kt × ℕ × Ct :=
  match v with
  | .sender w i =>
    (.sender (chainNext G w) (i + 1), i + 1, AE.encrypt (G.stretch w).2 m (i + 1, a))
  | _ => (v, default)

/-- **The FS-AEAD scheme of Figure 6** with `FS-Stop` and `FS-Max` of §4.2.1. `FS-Max` removes
the stored keys above `ℓ` (Repair R12). -/
def chainFS [SampleableType M] [Inhabited Ct] (AE : AEADDef M Ct (ℕ × AD) Kt)
    (G : PRGDef W (W × Kt)) : FSAEADMemScheme W (ChainState W Kt) AD M (ℕ × Ct) where
  fsInitS k := .sender k 0
  fsInitR k := .receiver k 0 [] none
  fsSend := chainSend AE G
  fsRcv := chainRcv AE G
  fsStop
    | .sender _ i => i
    | _ => 0
  fsMax
    | .receiver w i D _, ℓ => chainSettle w i (D.filter fun x => decide (x.1 ≤ ℓ)) (some ℓ)
    | v, _ => v

variable [SampleableType M] [Inhabited Ct] (AE : AEADDef M Ct (ℕ × AD) Kt)
  (G : PRGDef W (W × Kt))

/-- The index that the scheme of Figure 6 returns is the first component of the ciphertext. -/
theorem chainFS_correspondsTo : (chainFS AE G).CorrespondsTo Prod.fst := by
  intro v a e
  simp only [chainFS, chainRcv]
  grind

/-- A ciphertext that the scheme of Figure 6 rejects leaves the state unchanged. -/
theorem chainFS_reject (v : ChainState W Kt) (a : AD) (e : ℕ × Ct)
    (h : ((chainFS AE G).fsRcv v a e).2.2 = none) : ((chainFS AE G).fsRcv v a e).1 = v := by
  simp only [chainFS, chainRcv] at h ⊢
  grind

omit [SampleableType M] [Inhabited Ct] in
/-- The state after `n` skipped indices is the `n`-th state of the chain. -/
theorem chainSkip_fst (n : ℕ) (w : W) (i : ℕ) (D : List (ℕ × Kt)) :
    (chainSkip G n w i D).1 = (chainNext G)^[n] w := by
  induction n generalizing w i D with
  | zero => rfl
  | succ n ih => simp [chainSkip, ih]

omit [SampleableType M] [Inhabited Ct] in
/-- Skipping does not change the dictionary outside the skipped indices. -/
theorem chainSkip_lookup_of_not_mem (n : ℕ) (w : W) (i : ℕ) (D : List (ℕ × Kt)) (j : ℕ)
    (hj : j ≤ i ∨ i + n < j) : (chainSkip G n w i D).2.lookup j = D.lookup j := by
  induction n generalizing w i D with
  | zero => rfl
  | succ n ih => grind [chainSkip]

omit [SampleableType M] [Inhabited Ct] in
/-- Skipping stores the key of each skipped index at that index. -/
theorem chainSkip_lookup (n : ℕ) (w : W) (i : ℕ) (D : List (ℕ × Kt)) (j : ℕ) (hj : j < n) :
    (chainSkip G n w i D).2.lookup (i + j + 1) =
      some (G.stretch ((chainNext G)^[j] w)).2 := by
  induction n generalizing w i D j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [chainSkip]
      rw [chainSkip_lookup_of_not_mem G n _ _ _ _ (by omega)]
      simp
    | succ j => grind [chainSkip, Function.iterate_succ_apply]

/-- After the messages `ams`, the sender has advanced its chain and its counter by their
number. -/
theorem chainFS_send_foldl (ams : List (AD × M)) (w : W) (i : ℕ) :
    ams.foldl (fun v x => ((chainFS AE G).fsSend v x.1 x.2).1) (.sender w i) =
      .sender ((chainNext G)^[ams.length] w) (i + ams.length) := by
  induction ams generalizing w i with
  | nil => rfl
  | cons x xs ih => simp [chainFS, chainSend] at ih ⊢; grind

/-- **Honest delivery decrypts** (immediate decryption): for a correct AEAD scheme, the fresh
receiver decrypts the ciphertext that follows any list `ams` of undelivered messages, at its
index. -/
theorem chainFS_immediate_decryption
    (hAE : ∀ K m h, AE.decrypt K (AE.encrypt K m h) h = some m)
    (k : W) (ams : List (AD × M)) (a : AD) (m : M) :
    let FS := chainFS AE G
    let v := ams.foldl (fun v x => (FS.fsSend v x.1 x.2).1) (FS.fsInitS k)
    (FS.fsRcv (FS.fsInitR k) a (FS.fsSend v a m).2).2 = (ams.length + 1, some m) := by
  intro FS v
  have hv : v = .sender ((chainNext G)^[ams.length] k) ams.length := by
    simpa [v, FS, chainFS] using chainFS_send_foldl AE G ams k 0
  simp [FS, hv, chainFS, chainSend, chainRcv, chainKeyAt, chainSkip_fst, hAE]

/-- **Honest delivery decrypts out of order**: after the receiver has accepted the ciphertext
that follows the messages `pre ++ (a, m) :: mid`, it decrypts the ciphertext of `(a, m)`. -/
theorem chainFS_out_of_order
    (hAE : ∀ K m h, AE.decrypt K (AE.encrypt K m h) h = some m)
    (k : W) (pre mid : List (AD × M)) (a a' : AD) (m m' : M) :
    let FS := chainFS AE G
    let after := fun l : List (AD × M) =>
      l.foldl (fun v x => (FS.fsSend v x.1 x.2).1) (FS.fsInitS k)
    let late := (FS.fsSend (after pre) a m).2
    let vB := (FS.fsRcv (FS.fsInitR k) a'
      (FS.fsSend (after (pre ++ (a, m) :: mid)) a' m').2).1
    (FS.fsRcv vB a late).2 = (pre.length + 1, some m) := by
  intro FS after late vB
  have hafter : ∀ l, after l = .sender ((chainNext G)^[l.length] k) l.length := fun l => by
    simpa [after, FS, chainFS] using chainFS_send_foldl AE G l k 0
  have hkey := chainSkip_lookup G (pre.length + (mid.length + 1)) k 0 [] pre.length (by omega)
  simp only [Nat.zero_add] at hkey
  simp [vB, late, FS, hafter, chainFS, chainSend, chainRcv, chainKeyAt, chainSkip_fst,
    chainSettle, hkey, hAE]

end Chain

/-! ## The secure-messaging scheme (Figure 8) -/

/-- The header `h = (t, T, ℓ)` of Figure 8. The message `T` is `none` for `λ`, which it is in
epoch `0`. -/
structure RatchetHeader (Msg : Type) where
  /-- The epoch `t`. -/
  t : ℕ
  /-- The CKA message `T` of the epoch. -/
  T : Option Msg
  /-- The number `ℓ` of messages of the previous sending epoch. -/
  l : ℕ
  deriving DecidableEq

/-- The state of a party in the scheme of Figure 8. -/
structure RatchetState (V Sig St Msg : Type) where
  /-- The field `id`. -/
  id : Party
  /-- The state `σ_root` of the root PRF-PRNG. -/
  σroot : Sig
  /-- The dictionary `v` of the FS-AEAD sessions, `none` for `λ`. -/
  v : ℕ → Option V
  /-- The CKA state `γ`. -/
  γ : St
  /-- The CKA message `T_cur`, `none` for `λ`. -/
  Tcur : Option Msg
  /-- The number `ℓ_prv`. -/
  lPrv : ℕ
  /-- The epoch counter `t_cur`. -/
  tcur : ℕ

/-- The other party has a receiving value at `t + 1` exactly if the party has one at `t`. -/
theorem Party.receivingValue_other_succ (P : Party) (t : ℕ) :
    P.other.receivingValue (t + 1) = P.receivingValue t := by
  cases P <;> simp [Party.other, Party.receivingValue] <;> omega

section Ratchet

variable {KP KC KF V Sig St Msg Inp R M E : Type}

/-- The initialization of Figure 8 for the party `P`, at the value `lam` of the input `λ` of the
first `P-Up`. -/
def ratchetInit (CKA : CKAScheme KC St Msg Inp R)
    (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
    (lam : Inp) (P : Party) (k : KP × KC) : RatchetState V Sig St Msg :=
  let up := PP.pUp (PP.pInit k.1) lam
  { id := P
    σroot := up.1
    v := Function.update (fun _ => none) 0
      (some (match P with | .A => FS.fsInitR up.2 | .B => FS.fsInitS up.2))
    γ := match P with | .A => CKA.ckaInitA k.2 | .B => CKA.ckaInitB k.2
    Tcur := none
    lPrv := 0
    tcur := 0 }

/-- The lines of `Send` of Figure 8 that start an epoch, with the coins `r` of `CKA-S`.

Reading: in epoch `0` the session `v[t_cur - 1]` is `λ`, for which `FS-Stop` gives `0`. -/
def ratchetStart (CKA : CKAScheme KC St Msg Inp R)
    (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
    (s : RatchetState V Sig St Msg) (r : R) : RatchetState V Sig St Msg :=
  let prev := if s.tcur = 0 then none else s.v (s.tcur - 1)
  let stopped := if s.tcur = 0 then s.v else Function.update s.v (s.tcur - 1) none
  let out := CKA.ckaS s.γ r
  let up := PP.pUp s.σroot out.2.2
  { s with
    lPrv := prev.elim 0 FS.fsStop
    tcur := s.tcur + 1
    γ := out.1
    Tcur := some out.2.1
    σroot := up.1
    v := Function.update stopped (s.tcur + 1) (some (FS.fsInitS up.2)) }

/-- **`Send`** of Figure 8. The function is total: in a state without a sending session, where
the figure does not define it, the ciphertext has the default second component. -/
def ratchetSend [Inhabited E] (CKA : CKAScheme KC St Msg Inp R)
    (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
    (s : RatchetState V Sig St Msg) (m : M) (r : R) :
    RatchetState V Sig St Msg × RatchetHeader Msg × E :=
  let s' := if s.id.receivingValue s.tcur then ratchetStart CKA FS PP s r else s
  let h : RatchetHeader Msg := ⟨s'.tcur, s'.Tcur, s'.lPrv⟩
  match s'.v s'.tcur with
  | some v =>
    let out := FS.fsSend v h m
    ({ s' with v := Function.update s'.v s'.tcur (some out.1) }, h, out.2)
  | none => (s', h, default)

/-- The lines of `Rcv` of Figure 8 that start the epoch `t_cur + 1` with the CKA message `T`
and the number `ℓ`. -/
def ratchetAdvance (CKA : CKAScheme KC St Msg Inp R)
    (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
    (s : RatchetState V Sig St Msg) (T : Msg) (l : ℕ) : RatchetState V Sig St Msg :=
  let t := s.tcur + 1
  let closed := if 2 ≤ t then
      Function.update s.v (t - 2) ((s.v (t - 2)).map fun v => FS.fsMax v l)
    else s.v
  let out := CKA.ckaR s.γ T
  let up := PP.pUp s.σroot out.2
  { s with
    tcur := t
    γ := out.1
    σroot := up.1
    v := Function.update closed t (some (FS.fsInitR up.2)) }

/-- **`Rcv`** of Figure 8, with the index function `idx` of the FS-AEAD ciphertexts for
rejected ciphertexts.

Reading: a new epoch whose header has `T = λ` is rejected, as `CKA-R` is not defined on `λ`. -/
def ratchetRcv (CKA : CKAScheme KC St Msg Inp R)
    (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
    (idx : E → ℕ) (s : RatchetState V Sig St Msg) (c : RatchetHeader Msg × E) :
    RatchetState V Sig St Msg × ℕ × ℕ × Option M :=
  let reject := (s, c.1.t, idx c.2, none)
  if s.id.receivingValue c.1.t ∧ c.1.t ≤ s.tcur + 1 then
    match (if c.1.t = s.tcur + 1 then c.1.T.map fun T => ratchetAdvance CKA FS PP s T c.1.l
      else some s) with
    | none => reject
    | some s' =>
      match s'.v c.1.t with
      | none => reject
      | some v =>
        match FS.fsRcv v c.1 c.2 with
        | (_, _, none) => reject
        | (v', i, some m) =>
          ({ s' with v := Function.update s'.v c.1.t (some v') }, c.1.t, i, some m)
  else reject

/-- The function `c ↦ (t, i)` of the scheme of Figure 8 (Definition 7 (B), footnote 6). -/
def ratchetTI (idx : E → ℕ) (c : RatchetHeader Msg × E) : ℕ × ℕ := (c.1.t, idx c.2)

/-- **The secure-messaging scheme of Figure 8** from a CKA scheme, an FS-AEAD scheme with
`FS-Stop` and `FS-Max` and the index function `idx`, and a PRF-PRNG at the input `lam` for `λ`.
The keys of the CKA scheme are the inputs of the PRF-PRNG, and the outputs of the PRF-PRNG are
the keys of the FS-AEAD scheme. -/
noncomputable def ratchetSM [Inhabited E] (CKA : CKAScheme KC St Msg Inp R)
    (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
    (idx : E → ℕ) (lam : Inp) :
    SMScheme (KP × KC) (RatchetState V Sig St Msg) M (RatchetHeader Msg × E) R where
  initA k := PMF.pure (ratchetInit CKA FS PP lam .A k)
  initB k := PMF.pure (ratchetInit CKA FS PP lam .B k)
  send := ratchetSend CKA FS PP
  rcv s c := PMF.pure (ratchetRcv CKA FS PP idx s c)

variable [Inhabited E] (CKA : CKAScheme KC St Msg Inp R)
  (FS : FSAEADMemScheme KF V (RatchetHeader Msg) M E) (PP : PRFPRNGScheme KP Sig Inp KF)
  (idx : E → ℕ) (lam : Inp)

/-- **Definition 7 (B) for Figure 8**: the epoch and the index are the function `ratchetTI` of
the ciphertext, also on rejection. -/
theorem ratchetSM_correspondsTo (hFS : FS.CorrespondsTo idx) :
    (ratchetSM CKA FS PP idx lam).CorrespondsTo (ratchetTI idx) := by
  intro s c x hx
  simp only [ratchetSM, PMF.mem_support_pure_iff] at hx
  grind [ratchetRcv, ratchetTI, FSAEADScheme.CorrespondsTo]

/-- **Definition 7 (A) for Figure 8**: a rejection leaves the state unchanged. -/
theorem ratchetSM_rejectKeepsState : (ratchetSM CKA FS PP idx lam).RejectKeepsState := by
  intro s c x hx h
  simp only [ratchetSM, PMF.mem_support_pure_iff] at hx
  grind [ratchetRcv]

/-- **Definition 7 (D) and (E) for Figure 8**: an accepted ciphertext belongs to an epoch in
which the party receives and which is at most one above its counter. -/
theorem ratchetSM_accept (s : RatchetState V Sig St Msg) (c : RatchetHeader Msg × E)
    (x : RatchetState V Sig St Msg × ℕ × ℕ × Option M)
    (hx : x ∈ ((ratchetSM CKA FS PP idx lam).rcv s c).support) (hm : x.2.2.2.isSome) :
    s.id.receivingValue x.2.1 = true ∧ x.2.1 ≤ s.tcur + 1 := by
  simp only [ratchetSM, PMF.mem_support_pure_iff] at hx
  grind [ratchetRcv]

/-- **Honest delivery decrypts at the first message of an epoch**: let the two parties have
equal epoch counters and root states, let the CKA keys of the two parties agree at the coins
`r`, and let the FS-AEAD scheme decrypt a first message. Then the receiver outputs the epoch,
the index `1` and the message, and the counters and root states are again equal. -/
theorem ratchetSM_rcv_send_epoch (s s' : RatchetState V Sig St Msg) (m : M) (r : R)
    (hturn : s.id.receivingValue s.tcur = true) (hid : s'.id = s.id.other)
    (ht : s'.tcur = s.tcur) (hσ : s'.σroot = s.σroot)
    (hCKA : (CKA.ckaR s'.γ (CKA.ckaS s.γ r).2.1).2 = (CKA.ckaS s.γ r).2.2)
    (hFS : ∀ k h m, (FS.fsRcv (FS.fsInitR k) h (FS.fsSend (FS.fsInitS k) h m).2).2 = (1, some m)) :
    let out := ratchetSend CKA FS PP s m r
    let res := ratchetRcv CKA FS PP idx s' out.2
    res.2 = (s.tcur + 1, 1, some m) ∧ res.1.tcur = out.1.tcur ∧ res.1.σroot = out.1.σroot := by
  have hrecv := Party.receivingValue_other_succ s.id s.tcur
  simp only [ratchetSend, ratchetStart, ratchetRcv, ratchetAdvance, hturn, hid, ht, hσ]
  grind

/-- **Honest delivery decrypts within a session**: if the sender is in its sending epoch, the
receiver has reached this epoch, and their two sessions of this epoch decrypt the message, then
`Rcv` outputs the epoch, the index and the message. -/
theorem ratchetSM_rcv_send_session (s s' : RatchetState V Sig St Msg) (m : M) (r : R)
    (vS vR : V) (i : ℕ) (hturn : s.id.receivingValue s.tcur = false)
    (hrecv : s'.id.receivingValue s.tcur = true) (ht : s.tcur ≤ s'.tcur)
    (hvS : s.v s.tcur = some vS) (hvR : s'.v s.tcur = some vR)
    (hFS : ∀ h, (FS.fsRcv vR h (FS.fsSend vS h m).2).2 = (i, some m)) :
    (ratchetRcv CKA FS PP idx s' (ratchetSend CKA FS PP s m r).2).2 = (s.tcur, i, some m) := by
  simp [ratchetSend, ratchetRcv, hturn, hrecv, hvS]
  grind

/-- **Honest delivery decrypts from `init`**: for every key, the first message of either party
is decrypted by the other one, that of `A` in epoch `1` and that of `B` in epoch `0`. -/
theorem ratchetSM_first_delivery (k : KP × KC) (m : M) (r : R)
    (hCKA : (CKA.ckaR (CKA.ckaInitB k.2) (CKA.ckaS (CKA.ckaInitA k.2) r).2.1).2 =
      (CKA.ckaS (CKA.ckaInitA k.2) r).2.2)
    (hFS : ∀ k h m, (FS.fsRcv (FS.fsInitR k) h (FS.fsSend (FS.fsInitS k) h m).2).2 = (1, some m)) :
    let sA := ratchetInit CKA FS PP lam .A k
    let sB := ratchetInit CKA FS PP lam .B k
    (ratchetRcv CKA FS PP idx sB (ratchetSend CKA FS PP sA m r).2).2 = (1, 1, some m) ∧
      (ratchetRcv CKA FS PP idx sA (ratchetSend CKA FS PP sB m r).2).2 = (0, 1, some m) := by
  intro sA sB
  constructor
  · exact (ratchetSM_rcv_send_epoch CKA FS PP idx sA sB m r rfl rfl rfl rfl hCKA hFS).1
  · exact ratchetSM_rcv_send_session CKA FS PP idx sB sA m r _ _ 1 rfl rfl le_rfl rfl rfl
      (fun h => hFS _ h m)

end Ratchet

end CatCrypt.Crypto.Messaging.ACD19

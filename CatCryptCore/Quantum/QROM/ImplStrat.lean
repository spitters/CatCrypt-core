/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratMapOut
public import CatCryptCore.Quantum.QROM.SigGameStratDec
public import CatCryptCore.Crypto.FiatShamirROM.Impl

/-!
# The quantum EUF-CMA game of an implementation of a Fiat–Shamir protocol

An implementation `J : G.Impl W` of a Fiat–Shamir protocol `G`, with signature words read in a
type `Wf` through `ι : Wf → W` and `r : W → Option Wf`, is a signature scheme `implSig`: the
keys of `protoSig G`, the signer `J.signC` on the encoded key pair with its output read in
`Wf`, and the verifier `J.verifyC` on the word of the signature.

A strategy against `implSig` becomes a strategy against `protoSig G` (`implStrat`): the
answers of the signer are encoded before the strategy observes them, and the forgery is decoded
by the `J.nDec` reads of the decoder, as counted reads of `decStrat`. The advantage of the
strategy against the implementation is at most the advantage of the strategy built from it
against the protocol (`Impl.qEUFCMAStrat_le`), and the same holds for the built strategy
restricted to its finite invariant (`Impl.qEUFCMAStrat_le_restrict`).

## Main definitions

* `implSig` — the signature scheme of an implementation
* `encAns` — the answer of the game of the implementation from an answer of the protocol
* `implStrat`, `implForge` — the strategy and the forgery against the protocol
* `implStratR` — the strategy against the protocol on its finite invariant
* `implPost`, `implTest` — the acceptance measurement and the test of the decoded forgery

## Main results

* `viewAcc_coinSys_bind_enc` — the challenger at an encoded signer as the challenger at the
  signer, with the outputs mapped
* `prForgeStrat_implSig_le` — the transfer at a key pair and an oracle
* `Impl.qEUFCMAStrat_le` — the transfer of the strategy advantage
* `Impl.qEUFCMAStrat_le_restrict` — the transfer at the restricted strategy
* `implStratR_finite`, `implStratR_rounds_le` — the restricted strategy has a finite control
  state and at most `Tq + J.nDec` activations
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

section Impl

variable {G : Protocol} {W Wf : Type} (J : G.Impl W) (ι : Wf → W) (r : W → Option Wf)

/-- The signature scheme of an implementation: the keys of `protoSig G`, the signer `J.signC`
on the encoded key pair with its output read in `Wf` by `r`, and the verifier `J.verifyC` on
the word `ι s` of the signature `s`. -/
def implSig : QROMSigV G.Msg G.Stmt (G.Stmt × G.Wit) Wf G.Key G.Ch where
  Coins := G.Rand
  keygen := (protoSig G).keygen
  sign H xw μ ρ := (J.signC H (J.encStmt xw.1) (J.encWit xw.2) μ (J.encRand ρ)).bind r
  verify H x μ s := J.verifyC H (J.encStmt x) μ (ι s)

/-- The answer of the game of the implementation from the answer `x` of the game of the
protocol: the encoded signature read in `Wf`. -/
def encAns {a aW : ℕ} (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW) (x : Fin a) :
    Fin aW :=
  eAW ((eA.symm x).bind fun σ => (J.encSig σ).bind r)

/-- The strategy against the protocol built from the strategy `Zw` against the implementation:
at the statement `x`, the strategy at the word of `x` with the answers encoded by `encAns`,
followed by the `J.nDec` counted reads of the decoder at the forgery measured by `forgeW`. -/
def implStrat {m n w c a aW : ℕ} [NeZero n] [NeZero w] {ζ : Type} (eX : G.Key ≃ Fin m)
    (eY : G.Ch ≃ Fin n) (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (x : G.Stmt) :
    QStrat (DecSt ζ (G.Msg × Wf) n) (QROMEvent c) (QROMOut a) (m * n * w) :=
  decStrat (stratMapOut (outMap (encAns J r eA eAW)) (Zw (J.encStmt x))) (forgeW (J.encStmt x))
    (fun f l => eX (J.dkey x f.1 (ι f.2) (l.map eY.symm))) J.nDec

/-- The forgery against the protocol: the forgery of the word decoded at the values read; with
no read, the forgery is measured first and decoded at no value. -/
def implForge {m n w : ℕ} {ζ : Type} (eY : G.Ch ≃ Fin n)
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (x : G.Stmt) :
    DecSt ζ (G.Msg × Wf) n → CPComp (m * n * w) (G.Msg × G.Sig)
  | .run z _ => CPComp.qbind (forgeW (J.encStmt x) z) fun f =>
      CPComp.qpure (f.1, J.dsig x f.1 (ι f.2) [])
  | .read _ f acc _ => CPComp.qpure (f.1, J.dsig x f.1 (ι f.2) (acc.map eY.symm))

/-- Unfolding lemma of `implStrat`: the strategy built from `Zw` has the activations of `Zw`
and the reads of the decoder. -/
theorem implStrat_rounds {m n w c a aW : ℕ} [NeZero n] [NeZero w] {ζ : Type}
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eA : Option G.Sig ≃ Fin a)
    (eAW : Option Wf ≃ Fin aW) (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (x : G.Stmt) :
    (implStrat J ι r eX eY eA eAW Zw forgeW x).rounds =
      (Zw (J.encStmt x)).rounds + J.nDec := by
  rfl

end Impl

section Coin

variable {m n w c a a' T : ℕ} [NeZero n] {Msg β β' Co ζ : Type} [Fintype Co] [Nonempty Co]

/-- **The challenger at an encoded signer.** An environment accepts against the challenger with
fresh coins at the signer `out` followed by the encoding `enc` as the environment with its
outputs mapped by the encoding of the answers accepts against the challenger at `out`. -/
theorem viewAcc_coinSys_bind_enc (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (eA' : Option β' ≃ Fin a') (out : Msg → Co → Option β)
    (enc : β → Option β') (k : ℕ) (Z : QStrat ζ (QROMEvent c) (QROMOut a') (m * n * w))
    (ρ : DensityMatrix (m * n * w)) (post : ζ → CPComp (m * n * w) Bool) :
    viewAcc (coinSys (w := w) H eQ eA' (fun μ ω => (out μ ω).bind enc) k) ⟨Z, ρ, post⟩ =
      viewAcc (coinSys (w := w) H eQ eA out k)
        ⟨stratMapOut (outMap fun x => eA' ((eA.symm x).bind enc)) Z, ρ, post⟩ := by
  unfold viewAcc
  rw [qview_eq_cloop _ _ (fun _ _ => rfl), qview_eq_cloop _ _ (fun _ _ => rfl)]
  have hc := cloop_mapOut (coinStep (w := w) H eQ eA out)
    (coinStep (w := w) H eQ eA' (fun μ ω => (out μ ω).bind enc))
    (recMap fun x => eA' ((eA.symm x).bind enc)) (outMap fun x => eA' ((eA.symm x).bind enc))
    (fun t e => coinStep_bind_enc H eQ eA eA' out enc t e) Z Z.rounds Z.init ((fun _ => none), k)
  have h0 : (coinSys (w := w) H eQ eA' (fun μ ω => (out μ ω).bind enc) k).init =
      recMap (fun x => eA' ((eA.symm x).bind enc)) ((fun _ => none), k) := rfl
  dsimp only
  rw [h0, hc]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  rfl

end Coin

section Transfer

variable {G : Protocol} {W Wf ζ : Type} {m n w c a aW T : ℕ} [NeZero n] [NeZero w]
  (J : G.Impl W) (ι : Wf → W) (r : W → Option Wf)

/-- The acceptance measurement of the forger of the implementation in the game of the protocol:
the forgery measured by `forgeW`, decoded at the values of the hash at the points of the
decoder, and the winning test of `protoSig G` against the log. -/
def implPost (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c)
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (x : G.Stmt) (H : Fin m → Fin n) :
    ζ × List (Fin c) → CPComp (m * n * w) Bool := fun s =>
  CPComp.qbind (forgeW (J.encStmt x) s.1) fun f => CPComp.qpure (forgeWins (protoSig G) eX eY eQ
    x H (f.1, J.dsig x f.1 (ι f.2) (G.readVals (hashOf eX eY H) (J.dkey x f.1 (ι f.2)) J.nDec []))
    s.2)

omit [NeZero n] [NeZero w] in
/-- At a key pair of the support of the generator, the signer of `implSig` is the signer of
`protoSig G` followed by the encoding of signatures read in `Wf`. -/
theorem implSig_sign_eq (Hf : G.Key → G.Ch) (xw : G.Stmt × G.Wit)
    (hxw : xw ∈ G.gen.support) : (implSig J ι r).sign Hf xw = fun μ ω =>
      ((protoSig G).sign Hf xw μ ω).bind fun σ => (J.encSig σ).bind r := by
  funext μ ω
  change (J.signC Hf (J.encStmt xw.1) (J.encWit xw.2) μ (J.encRand ω)).bind r =
    (G.signFn Hf xw.1 xw.2 μ ω).bind _
  rw [J.sign_enc Hf xw.1 xw.2 μ ω hxw, Option.bind_assoc]

omit [NeZero w] in
/-- The game of the implementation with the acceptance measurement `implPost` is the game of
the protocol against the strategy with its answers encoded by `encAns`. -/
theorem viewAcc_freshSys_implSig (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Z : QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (post : ζ × List (Fin c) → CPComp (m * n * w) Bool) (k : ℕ) (xw : G.Stmt × G.Wit)
    (hxw : xw ∈ G.gen.support) (H : Fin m → Fin n) :
    viewAcc (freshSys (w := w) H (implSig J ι r) eX eY eQ eAW xw k) ⟨loggedStrat Z, ρ, post⟩ =
      viewAcc (freshSys (w := w) H (protoSig G) eX eY eQ eA xw k)
        ⟨loggedStrat (stratMapOut (outMap (encAns J r eA eAW)) Z), ρ, post⟩ := by
  unfold freshSys
  rw [implSig_sign_eq J ι r _ xw hxw]
  exact viewAcc_coinSys_bind_enc _ _ _ _ _ _ _ _ _ _

/-- The winning test of the logged forgery of the word `g` at the values `acc` read: the test
of `protoSig G` at the forgery decoded at `acc`, against the log. -/
def implTest (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eQ : G.Msg × Fin T ≃ Fin c) (x : G.Stmt)
    (H : Fin m → Fin n) : (G.Msg × Wf) × List (Fin c) → List (Fin n) → Bool := fun g acc =>
  forgeWins (protoSig G) eX eY eQ x H (g.1.1, J.dsig x g.1.1 (ι g.1.2) (acc.map eY.symm)) g.2

/-- The game of the protocol against the built strategy is the game against the counted reads of
the logged strategy, with the outcome carrying the log. -/
theorem prForgeStrat_implStrat_eq_dec (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (ρ : G.Stmt → DensityMatrix (m * n * w)) (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf))
    (k : ℕ) (ks : G.Stmt × (G.Stmt × G.Wit)) (H : Fin m → Fin n) :
    prForgeStrat (protoSig G) eX eY eQ eA (implStrat J ι r eX eY eA eAW Zw forgeW) ρ
        (implForge J ι eY forgeW) k ks H =
      viewAcc (freshSys (w := w) H (protoSig G) eX eY eQ eA ks.2 k)
        ⟨decStrat (loggedStrat (stratMapOut (outMap (encAns J r eA eAW)) (Zw (J.encStmt ks.1))))
          (fun s => CPComp.qbind (forgeW (J.encStmt ks.1) s.1) fun g => CPComp.qpure (g, s.2))
          (fun g l => eX (J.dkey ks.1 g.1.1 (ι g.1.2) (l.map eY.symm))) J.nDec, ρ ks.1,
          decPost (fun s => CPComp.qbind (forgeW (J.encStmt ks.1) s.1) fun g =>
            CPComp.qpure (g, s.2)) (implTest J ι eX eY eQ ks.1 H)⟩ := by
  unfold prForgeStrat forgeAcc implStrat
  refine viewAcc_logged_decStrat _ _ _ _ _ _ _ _ fun s => ?_
  rcases s with ⟨⟨z, j⟩ | ⟨z, f, acc, i⟩, l⟩ <;>
    simp [implForge, decPost, logDec, implTest, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- The counted reads of the decoder in the game of the protocol are the values of the hash at
the points of the decoder. -/
theorem viewAcc_decStrat_implTest (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (k : ℕ) (x : G.Stmt)
    (xw : G.Stmt × G.Wit) (H : Fin m → Fin n) :
    viewAcc (freshSys (w := w) H (protoSig G) eX eY eQ eA xw k)
        ⟨decStrat (loggedStrat Z)
          (fun s => CPComp.qbind (forgeW (J.encStmt x) s.1) fun g => CPComp.qpure (g, s.2))
          (fun g l => eX (J.dkey x g.1.1 (ι g.1.2) (l.map eY.symm))) J.nDec, ρ,
          decPost (fun s => CPComp.qbind (forgeW (J.encStmt x) s.1) fun g =>
            CPComp.qpure (g, s.2)) (implTest J ι eX eY eQ x H)⟩ =
      viewAcc (freshSys (w := w) H (protoSig G) eX eY eQ eA xw k)
        ⟨loggedStrat Z, ρ, implPost J ι eX eY eQ forgeW x H⟩ := by
  rw [viewAcc_decStrat _ (coinStep (w := w) H eQ eA ((protoSig G).sign (hashOf eX eY H) xw))
    (fun _ _ => rfl) H (fun _ => rfl)]
  unfold implPost
  simp [implTest, CPComp.qbind_assoc, CPComp.qpure_qbind, readVals_hashOf]

omit [NeZero w] in
/-- The game of the implementation is at most the game with the acceptance measurement
`implPost`: a word that the verifier of the implementation accepts decodes to a signature that
the verifier of the protocol accepts. -/
theorem prForgeStrat_implSig_le_post (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (ρw : W → DensityMatrix (m * n * w)) (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf))
    (k : ℕ) (ks : G.Stmt × (G.Stmt × G.Wit)) (H : Fin m → Fin n) :
    prForgeStrat (implSig J ι r) eX eY eQ eAW (fun x => Zw (J.encStmt x))
        (fun x => ρw (J.encStmt x)) (fun x => forgeW (J.encStmt x)) k ks H ≤
      viewAcc (freshSys (w := w) H (implSig J ι r) eX eY eQ eAW ks.2 k)
        ⟨loggedStrat (Zw (J.encStmt ks.1)), ρw (J.encStmt ks.1),
          implPost J ι eX eY eQ forgeW ks.1 H⟩ := by
  unfold prForgeStrat forgeAcc viewAcc implPost
  refine prTrue_qbind_mono _ _ _ (fun p M hM => ?_) _
  refine trace_re_qbind_true_mono _ _ _ (fun f M' hM' => trace_re_qpure_mono _ _ (fun hw => ?_)
    M' hM') M hM
  simp only [forgeWins, implSig, Bool.and_eq_true] at hw ⊢
  exact ⟨J.verify_dec _ _ _ _ hw.1, hw.2⟩

/-- **The transfer at a key pair and an oracle.** At a key pair whose secret key lies in the
support of the generator, a strategy against the implementation wins with at most the
probability with which the strategy built from it wins against the protocol. -/
theorem prForgeStrat_implSig_le (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (ρw : W → DensityMatrix (m * n * w)) (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf))
    (k : ℕ) (ks : G.Stmt × (G.Stmt × G.Wit)) (hks : ks.2 ∈ G.gen.support) (H : Fin m → Fin n) :
    prForgeStrat (implSig J ι r) eX eY eQ eAW (fun x => Zw (J.encStmt x))
        (fun x => ρw (J.encStmt x)) (fun x => forgeW (J.encStmt x)) k ks H ≤
      prForgeStrat (protoSig G) eX eY eQ eA (implStrat J ι r eX eY eA eAW Zw forgeW)
        (fun x => ρw (J.encStmt x)) (implForge J ι eY forgeW) k ks H :=
  (prForgeStrat_implSig_le_post J ι r eX eY eQ eAW Zw ρw forgeW k ks H).trans
    ((viewAcc_freshSys_implSig J ι r eX eY eQ eA eAW (Zw (J.encStmt ks.1)) (ρw (J.encStmt ks.1))
      (implPost J ι eX eY eQ forgeW ks.1 H) k ks.2 hks H).trans
      ((prForgeStrat_implStrat_eq_dec J ι r eX eY eQ eA eAW Zw (fun x => ρw (J.encStmt x)) forgeW
        k ks H).trans (viewAcc_decStrat_implTest J ι eX eY eQ eA
          (stratMapOut (outMap (encAns J r eA eAW)) (Zw (J.encStmt ks.1)))
          (ρw (J.encStmt ks.1)) forgeW k ks.1 ks.2 H)).symm).le

/-- **Transfer.** The strategy advantage against the implementation, played at strategies of the
word of the statement, is at most the strategy advantage against the protocol of the strategy
`implStrat` with the forgery `implForge`. -/
theorem Impl.qEUFCMAStrat_le (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (ρw : W → DensityMatrix (m * n * w)) (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf))
    (k : ℕ) :
    qEUFCMAStrat (implSig J ι r) eX eY eQ eAW (fun x => Zw (J.encStmt x))
        (fun x => ρw (J.encStmt x)) (fun x => forgeW (J.encStmt x)) k ≤
      qEUFCMAStrat (protoSig G) eX eY eQ eA (implStrat J ι r eX eY eA eAW Zw forgeW)
        (fun x => ρw (J.encStmt x)) (implForge J ι eY forgeW) k := by
  unfold qEUFCMAStrat
  refine tsum_le_tsum fun ks => ?_
  by_cases hks : ks.2 ∈ G.gen.support
  · exact mul_le_mul' le_rfl (Finset.sum_le_sum fun H _ => mul_le_mul' le_rfl
      (prForgeStrat_implSig_le J ι r eX eY eQ eA eAW Zw ρw forgeW k ks hks H))
  · have h0 : (implSig J ι r).keygen ks = 0 := by
      rw [PMF.apply_eq_zero_iff]
      grind [implSig, protoSig, PMF.support_map]
    simp [h0]

/-- The strategy `implStrat` on its control states with at most `Tq` activations of the
strategy left and at most `J.nDec` reads, when the strategy against the implementation has at
most `Tq` activations. -/
def implStratR (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) (eA : Option G.Sig ≃ Fin a)
    (eAW : Option Wf ≃ Fin aW) (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (Tq : ℕ) (hq : ∀ y, (Zw y).rounds ≤ Tq)
    (x : G.Stmt) :
    QStrat {st : DecSt ζ (G.Msg × Wf) n // decInv Tq J.nDec st} (QROMEvent c) (QROMOut a)
      (m * n * w) :=
  stratRestrict (implStrat J ι r eX eY eA eAW Zw forgeW x) (decInv Tq J.nDec)
    (decInv_init _ _ _ J.nDec (hq (J.encStmt x)))

omit [NeZero n] in
/-- The control states of `implStratR` form a finite type when the states of the strategy, the
messages and the signature words do. -/
theorem implStratR_finite [Finite ζ] [Finite G.Msg] [Finite Wf] (Tq : ℕ) :
    Finite {st : DecSt ζ (G.Msg × Wf) n // decInv Tq J.nDec st} :=
  (decInv_finite Tq J.nDec).to_subtype

/-- The restricted strategy has at most `Tq + J.nDec` activations. -/
theorem implStratR_rounds_le (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf)) (Tq : ℕ) (hq : ∀ y, (Zw y).rounds ≤ Tq)
    (x : G.Stmt) : (implStratR J ι r eX eY eA eAW Zw forgeW Tq hq x).rounds ≤ Tq + J.nDec :=
  Nat.add_le_add_right (hq (J.encStmt x)) _

/-- **Transfer to a strategy with a finite control state.** The strategy advantage against the
implementation is at most the strategy advantage against the protocol of the restricted strategy
`implStratR`, whose control states form a finite type (`implStratR_finite`) and whose number
of activations is at most `Tq + J.nDec` (`implStratR_rounds_le`). -/
theorem Impl.qEUFCMAStrat_le_restrict (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (eAW : Option Wf ≃ Fin aW)
    (Zw : W → QStrat ζ (QROMEvent c) (QROMOut aW) (m * n * w))
    (ρw : W → DensityMatrix (m * n * w)) (forgeW : W → ζ → CPComp (m * n * w) (G.Msg × Wf))
    (k Tq : ℕ) (hq : ∀ y, (Zw y).rounds ≤ Tq) :
    qEUFCMAStrat (implSig J ι r) eX eY eQ eAW (fun x => Zw (J.encStmt x))
        (fun x => ρw (J.encStmt x)) (fun x => forgeW (J.encStmt x)) k ≤
      qEUFCMAStrat (protoSig G) eX eY eQ eA (implStratR J ι r eX eY eA eAW Zw forgeW Tq hq)
        (fun x => ρw (J.encStmt x)) (fun x z => implForge J ι eY forgeW x z.1) k :=
  (Impl.qEUFCMAStrat_le J ι r eX eY eQ eA eAW Zw ρw forgeW k).trans
    (qEUFCMAStrat_restrict (protoSig G) eX eY eQ eA _ _ _ k (decInv Tq J.nDec)
      (fun x => decInv_init _ _ _ J.nDec (hq (J.encStmt x)))
      (fun _ z p hz hp => decNext_branch_inv _ _ _ Tq J.nDec z p hz hp)
      (fun _ z o z' hz hp => decObs_branch_inv _ Tq J.nDec z o z' hz hp)).le

omit [NeZero n] [NeZero w] in
/-- Test of `encAns`: with signatures read as themselves, the answers are not changed. -/
example {a : ℕ} (r' : W → Option G.Sig) (h : ∀ σ, (J.encSig σ).bind r' = some σ)
    (eA : Option G.Sig ≃ Fin a) (x : Fin a) : encAns J r' eA eA x = x := by
  simp [encAns, h]

end Transfer

end CatCrypt.Quantum.QROM

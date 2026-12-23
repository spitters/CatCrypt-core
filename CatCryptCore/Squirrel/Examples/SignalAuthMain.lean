/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalAuthCorr
public import CatCryptCore.Squirrel.Examples.SignalGdh
public import CatCryptCore.Squirrel.Examples.SignalIntCtxt
public import CatCryptCore.Squirrel.State.ValBirthday
public import CatCryptCore.Squirrel.Examples.SignalMkQry
public import CatCryptCore.Squirrel.Examples.SignalAuthCore

/-!
# Signal's authentication at the random oracle

The four correspondences of Signal (`SignalAuth.sigAuthS`: Bob authenticates Alice, Alice
authenticates Bob, and the messages of each block in both directions) hold at the cells of
`signalRO`, Signal with its key derivations at the random oracle, at the group instance, except
with a bound made of reduction advantages and statistical terms:

* the EUF-CMA advantages of the signature reductions `eufSigRedS` of the signed prekeys, from
  the rewriting of Alice's copy of Bob's signed prekey (`signalRO_auth_of_repl`);
* the gap Diffie-Hellman advantages of `gdhRedS` at the spot of every pair (`signalReplRO_cdh`),
  which also bound the revealing queries of the secrecy rule (`signalReplRO_reveal`);
* the statistical terms of the secrecy rule (`signalReplRO_secret`), of the distinct values of
  the table (`signalReplRO_tblDistinct`), of the distinct associated data of the pairs and of the
  distinct Diffie-Hellman values of the pairs (`SqHoldsHS.of_val`);
* the INT-CTXT advantages of the reductions `intCtxtRoRed` at every message-key site
  (`signalReplRO_intCtxt`).

The INT-CTXT rule takes its query condition with its own error, so the errors of secrecy and of
the gap Diffie-Hellman condition enter once more at every message-key site.

The deterministic steps are conditions on the reachable histories, all three proved at the
group instance with `dh (g^x) y = dh (g^y) x` and at least four sites per block: the revealing
inputs are Diffie-Hellman values (`SigRevealDH`, proved as `sigRevealDH` in
`Examples/SignalProtect.lean`), no hash query outputs a message key (`SigQry`, proved as
`sigQry` in `Examples/SignalMkQry.lean`), and the conditions `SigCore` at every entry give the
correspondences (`SigAuthCore`, proved as `sigAuthCore` from the receipts of
`Examples/SignalAuthCore.lean`). So `signalRO_auth` takes no deterministic hypothesis.

At an executed receipt, the INT-CTXT formula of the message-key site of its key puts the
decrypted ciphertext in the record of the oracle, whose pairs come from executed sending blocks
under the same message key; in the table with distinct values, the two derivations of that key
from the `x3dh` entries of the two session keys have the same steps and base, so the sending
block is the one the receipt expects and the session keys are equal; equal session keys have
equal `x3dh` keys, which give the pair by the distinct values `g^(ikA[i]·spk[i])` (Bob's first
Diffie-Hellman value is that of the pair by his check of Alice's identity key at block 1) and the
variant by the shape of the label.

Both `SigQry` and the core read the gap Diffie-Hellman formula. Without it, the adversary can
query the key of the X3DH site of a session before the session does, and the session key is
then an answer of the adversary. The core also reads that distinct pairs have distinct associated
data `(pk(ikA[i]), pk(ikB[i]))` and distinct Diffie-Hellman values `g^(ikA[i]·spk[i])`. Without
the first, two pairs whose names have the same values cannot be told apart, and a session can
accept the messages of the other pair. Without the second, the first Diffie-Hellman component of
Bob's X3DH key for pair `i` can equal that of Alice's for pair `i'`, and an adversary that picks
Bob's other two components to match Alice's gives Bob Alice's session key: Bob then accepts
Alice's messages of pair `i'` while no Alice of pair `i` ran, at a history at which every other
condition of `SigCore` holds.

## Main results

* `SignalAuth.sigMkSites` — the message-key sites of Signal.
* `SignalAuth.sigAdVal`, `SignalAuth.sigAdDistinct` — the associated data of a pair at a
  valuation, and the condition that distinct pairs have distinct associated data.
* `SignalAuth.sigDhDistinct`, `SignalAuth.valFailFrac_sigDhDistinct_le` — the condition that
  distinct pairs have distinct Diffie-Hellman values, which fails at a fraction at most
  `n² / |V|` of the valuations when `x ↦ dh (g^s) x` is injective (`dh_gpow_injective`).
* `SignalAuth.valFailFrac_sigAdDistinct_le` — with `gpow` injective, two pairs have the same
  associated data at a fraction at most `n² / |V|` of the valuations.
* `SignalAuth.SigCore`, `SignalAuth.SigAuthCore` — the conditions at an entry and the
  deterministic condition of the core.
* `SignalAuth.SigBobCore`, `SignalAuth.SigAliceCore`, `SignalAuth.SigMsgBCore`,
  `SignalAuth.SigMsgACore`, `SignalAuth.sigAuthCore_of` — the core at the executed receipts of
  the four correspondences before the switch, and the core from them.
* `SignalAuth.sigCore_parts`, `SignalAuth.sigBobCore`, `SignalAuth.sigAliceCore`,
  `SignalAuth.sigMsgBCore`, `SignalAuth.sigMsgACore`, `SignalAuth.sigAuthCore` — the four
  correspondences at the core, and the core.
* `SignalAuth.signalReplRO_auth` — the correspondences at the rewritten cut at the oracle.
* `SignalAuth.signalRO_auth` — **Signal's authentication at the random oracle**, at the group
  instance, with the bound of EUF-CMA, gap Diffie-Hellman, INT-CTXT and statistical terms.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open SignalFlow SignalRO
open scoped ENNReal

section Core

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

local instance : Fintype (sActs n m).Act := (sActs n m).actFin

/-- The message-key sites of Signal: the actions and sites of `sigMk`. -/
def sigMkSites : Finset ((sActs n m).Act × Fin K) :=
  @Finset.filter _ (fun p => sigMk n m p.1 p.2 = true) (fun _ => instDecidableEqBool _ _)
    (@Finset.univ _ (instFintypeProd _ _))

/-- The associated data `(pk(ikA[i]), pk(ikB[i]))` of the pair `i` at the valuation `ν`. -/
noncomputable def sigAdVal (ν : NameVal (roNames n m V K q)) (i : Fin n) :
    SqMsg (roFun n m V K q D I H) :=
  STm.eval ν (.bool false) (Empty.elim : Empty → SqMsg (roFun n m V K q D I H))
    (.pair (.fn SFn.pk (.name (.inl SSym.ikA) i)) (.fn SFn.pk (.name (.inl SSym.ikB) i)) :
      STm (roNames n m V K q) (roFun n m V K q D I H) Empty)

open Classical in
/-- **Distinct associated data**: distinct pairs have distinct associated data at `ν`. -/
noncomputable def sigAdDistinct (ν : NameVal (roNames n m V K q)) : Bool :=
  decide (Function.Injective (sigAdVal n m V K q D I H ν))

open Classical in
/-- **Distinct Diffie-Hellman values**: distinct pairs have distinct values
`g^(ikA[i]·spk[i])` of their spots at `ν`. -/
noncomputable def sigDhDistinct (ν : NameVal (roNames n m V K q)) : Bool :=
  decide (Function.Injective fun i => (sigGdh n m V K q D I H i).dhVal ν)

end Core

section Group

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))
  (pm : SPay n (G ⊕ L))

local instance : Fintype (sActs n m).Act := (sActs n m).actFin

/-- The function symbols of Signal at the group instance. -/
local notation "GI" => grpI (fun _ x => x) gpow

/-- The hash symbols of Signal at the group instance. -/
local notation "GH" => grpH (fun _ x => x) dh ekey prf aux

/-- Signal's rewritten cut at the oracle at the group instance. -/
local notation "GRO" => signalReplRO n m V K q (G ⊕ L) GI GH pm

/-- The rewritten cut of Signal before the oracle at the group instance. -/
local notation "GP" => SqProtoS.replaceOut (SqProtoS.cut (signalSqR n m V K q (G ⊕ L) GI GH pm)
  (sigPh n m V (G ⊕ L) pm)) (sigOld n m V K q (G ⊕ L) GI GH pm) (sigNew n m V K q (G ⊕ L) GI GH pm)

/-- The oracle of Signal at the group instance. -/
local notation "GRd" => sigRO n m V K q (G ⊕ L) GI GH

/-- The spot of pair `i` at the group instance. -/
local notation "GSp" => sigGdh n m V K q (G ⊕ L) GI GH

omit [SampleableType G] in
/-- **The birthday bound of the associated data.** With `gpow` injective, two pairs have the
same associated data only if their identity keys `ikA` have the same value, at a fraction at most
`n² / |V|` of the valuations (`valFailFrac_inj_le`). -/
theorem valFailFrac_sigAdDistinct_le (hg : Function.Injective gpow) :
    valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) ≤
      ((n * n : ℕ) : ℝ≥0∞) / Fintype.card V := by
  refine (valFailFrac_mono fun ν h => ?_).trans
    ((valFailFrac_inj_le (N := roNames n m V K q) (.inl SSym.ikA)).trans (le_of_eq ?_))
  · simp only [sigAdDistinct, decide_eq_true_eq] at h ⊢
    intro i i' hii
    simp only [sigAdVal, STm.eval, grpI, Msg.pair.injEq, Msg.dat.injEq, Sum.inl.injEq] at hii
    exact h (hg hii.1)
  · have h1 : Fintype.card ((roNames n m V K q).Idx (.inl SSym.ikA)) = n :=
      Fintype.card_fin n
    have h2 : Fintype.card ((roNames n m V K q).Val (.inl SSym.ikA)) = Fintype.card V := by
      convert rfl
    rw [h1, h2]

omit [Fintype V] [Nonempty V] [Inhabited G] in
/-- At the hypotheses of `signalRO_auth` and with `gpow` injective, `x ↦ dh (g^s) x` is
injective: `dh (g^s) x = dh (g^x) s = cdh (g^x) (g^s)`, injective in `g^x`. -/
theorem dh_gpow_injective (Gd : GapDHDef G) (hg : Function.Injective gpow)
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') (s : V) :
    Function.Injective (dh (gpow s)) := fun x x' h => by
  rw [hdh s x, hdh s x', hcdh (gpow x) s, hcdh (gpow x') s] at h
  exact hg (hinj s _ _ h)

omit [SampleableType G] in
/-- **The birthday bound of the Diffie-Hellman values.** When `x ↦ dh (g^s) x` is injective for
every `s`, two pairs have the same Diffie-Hellman value `dh (g^(spk[i])) (ikA[i])` only at a
fraction at most `n² / |V|` of the valuations (`valFailFrac_inj_of_set_le` at the names `ikA`):
the value of pair `i` is injective in `ikA[i]` and reads no name of another pair. -/
theorem valFailFrac_sigDhDistinct_le (hd : ∀ s, Function.Injective (dh (gpow s))) :
    valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH) ≤
      ((n * n : ℕ) : ℝ≥0∞) / Fintype.card V := by
  have hv : ∀ (ν : NameVal (roNames n m V K q)) (i : Fin n), (GSp i).dhVal ν =
      .dat (.inl (dh (gpow (ν (.inl SSym.spk) i)) (ν (.inl SSym.ikA) i))) := fun _ _ => rfl
  have hs : ∀ (ν : NameVal (roNames n m V K q)) (i i' : Fin n) (w : V),
      ν.set (.inl SSym.ikA) i w (.inl SSym.spk) i' = ν (.inl SSym.spk) i' :=
    fun ν i i' w => NameVal.set_apply_of_ne ν _ _ _ _ _ fun h => by cases h
  have ha : ∀ (ν : NameVal (roNames n m V K q)) (i : Fin n) (w : V),
      ν.set (.inl SSym.ikA) i w (.inl SSym.ikA) i = w :=
    fun ν i w => NameVal.set_apply_self ν _ _ _
  have hb : ∀ (ν : NameVal (roNames n m V K q)) (i i' : Fin n) (w : V), i' ≠ i →
      ν.set (.inl SSym.ikA) i w (.inl SSym.ikA) i' = ν (.inl SSym.ikA) i' :=
    fun ν i i' w hne => NameVal.set_apply_of_ne ν _ _ _ _ _ fun h =>
      hne (eq_of_heq (Sigma.mk.inj h).2)
  have h := valFailFrac_inj_of_set_le (N := roNames n m V K q) (.inl SSym.ikA)
    (fun i : Fin n => (i : (roNames n m V K q).Idx (.inl SSym.ikA)))
    (fun i ν => (GSp i).dhVal ν) (fun i ν w w' hw => by
      have e := (hv (ν.set (.inl SSym.ikA) i w) i).symm.trans
        (hw.trans (hv (ν.set (.inl SSym.ikA) i w') i))
      rw [hs, hs, ha, ha] at e
      exact hd _ (Sum.inl_injective (Msg.dat.inj e))) (fun i i' hii ν w => by
      refine (hv (ν.set (.inl SSym.ikA) i w) i').trans ?_
      rw [hs, hb ν i i' w (Ne.symm hii)]
      exact (hv ν i').symm)
  rw [Fintype.card_fin] at h
  exact h

/-- The conditions of the core at an entry: no hit of a secret answer (`secFml`), the gap
Diffie-Hellman formula at every pair (`cdhFml`), distinct values in the table of the oracle
(`tblDistinctFml`), distinct associated data of the pairs (`sigAdDistinct`), distinct
Diffie-Hellman values of the spots of the pairs (`sigDhDistinct`), and at every message-key site
every successful decryption under its message key at a ciphertext of an earlier encryption under
it (`roFml`). -/
def SigCore (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q (G ⊕ L) GI GH))) : Prop :=
  (GP).secFml (GRd cap) (sigSec n m K) ν pre x = true ∧
    (∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν pre x = true) ∧
    (GRO cap).tblDistinctFml
      (signalFlow n m V (G ⊕ L) (synI n m V (G ⊕ L)) (synH n m V (G ⊕ L)) pm).cellsP.roTbl
      ν pre x = true ∧
    sigAdDistinct n m V K q (G ⊕ L) GI GH ν = true ∧
    sigDhDistinct n m V K q (G ⊕ L) GI GH ν = true ∧
    ∀ p ∈ sigMkSites n m K, (GP).roFml (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2)
      ν pre x = true

/-- **The core of the correspondences.** After a reachable history of the rewritten cut of
Signal at the oracle at every entry of which `SigCore` holds, the four correspondences hold at
the cells of the rewritten cut. -/
def SigAuthCore (cap : ℕ) : Prop :=
  ∀ ν pre x, (GRO cap).Reach ν (x :: pre) →
    (∀ y ∈ x :: pre, SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) →
    sigAuthAt n m V K q (G ⊕ L) GI GH pm (GRO cap) ν pre x = true

/-- **Bob authenticates Alice at the core.** After a reachable history of the rewritten cut at
the oracle with `SigCore` at every entry and no switch, an executed block 2 of Bob's session
`(i, j)` of variant `o` follows an executed block 1 of an Alice session `(i, j')` of variant `o`
with the session key of Bob's record. -/
def SigBobCore (cap : ℕ) : Prop :=
  ∀ ν pre x (o : Bool) (i : Fin n) (j : Fin m), (GRO cap).Reach ν (x :: pre) →
    (∀ y ∈ x :: pre, SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) →
    sigInst n m q x = some (.bob o, 2, (i, j)) → x.exec = true →
    sigSwitched n m V K q (G ⊕ L) GI GH pm pre = false →
    ∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.alice o, 1, (i, j')) ∧
      recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.alice o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.bob o) (i, j)

/-- **Alice authenticates Bob at the core.** An executed block 4 of Alice's session `(i, j)` of
variant `o` follows an executed block 2 of a Bob session `(i, j')` of variant `o` with the session
key of Alice's record. -/
def SigAliceCore (cap : ℕ) : Prop :=
  ∀ ν pre x (o : Bool) (i : Fin n) (j : Fin m), (GRO cap).Reach ν (x :: pre) →
    (∀ y ∈ x :: pre, SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) →
    sigInst n m q x = some (.alice o, 4, (i, j)) → x.exec = true →
    sigSwitched n m V K q (G ⊕ L) GI GH pm pre = false →
    ∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.bob o, 2, (i, j')) ∧
      recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.bob o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.alice o) (i, j)

/-- **The messages to Bob at the core.** An executed receipt `b` of Bob's session `(i, j)` of
variant `o` follows an executed sending block `b'` (`sigSender`) of an Alice session `(i, j')` of
variant `o` whose output carries the ciphertext Bob decrypted, with the session key of Bob's
record. -/
def SigMsgBCore (cap : ℕ) : Prop :=
  ∀ ν pre x (o : Bool) (b b' : ℕ) (i : Fin n) (j : Fin m), (GRO cap).Reach ν (x :: pre) →
    (∀ y ∈ x :: pre, SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) →
    sigInst n m q x = some (.bob o, b, (i, j)) → sigSender b = some b' → x.exec = true →
    sigSwitched n m V K q (G ⊕ L) GI GH pm pre = false →
    ∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.alice o, b', (i, j')) ∧
      sigCipher Msg.snd (.alice o) b' y.out = sigCipher Msg.snd (.bob o) b x.inp ∧
      recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.alice o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.bob o) (i, j)

/-- **The messages to Alice at the core.** An executed block 4 of Alice's session `(i, j)` of
variant `o` follows an executed block 5 of a Bob session `(i, j')` of variant `o` whose output
carries the ciphertext Alice decrypted, with the session key of Alice's record. -/
def SigMsgACore (cap : ℕ) : Prop :=
  ∀ ν pre x (o : Bool) (i : Fin n) (j : Fin m), (GRO cap).Reach ν (x :: pre) →
    (∀ y ∈ x :: pre, SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) →
    sigInst n m q x = some (.alice o, 4, (i, j)) → x.exec = true →
    sigSwitched n m V K q (G ⊕ L) GI GH pm pre = false →
    ∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.bob o, 5, (i, j')) ∧
      sigCipher Msg.snd (.bob o) 5 y.out = sigCipher Msg.snd (.alice o) 4 x.inp ∧
      recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.bob o) (i, j') =
        recKey n m V K q (G ⊕ L) GI GH pm ((GRO cap).cellVal ν ((GRO cap).storeOf ν pre))
          (.alice o) (i, j)

omit [SampleableType G] in
/-- **The core from its four correspondences.** The executed receipts of the four
correspondences before the switch are the only entries at which `sigAuthAt` reads the history;
at every other entry it holds. -/
theorem sigAuthCore_of (cap : ℕ) (hB : SigBobCore n m V K q gpow dh ekey prf aux pm cap)
    (hA : SigAliceCore n m V K q gpow dh ekey prf aux pm cap)
    (hMB : SigMsgBCore n m V K q gpow dh ekey prf aux pm cap)
    (hMA : SigMsgACore n m V K q gpow dh ekey prf aux pm cap) :
    SigAuthCore n m V K q gpow dh ekey prf aux pm cap := by
  intro ν pre x hR hC
  simp only [sigAuthAt, sigAuthS, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · unfold bobAuthS
    split
    · rename_i o i j hx
      rw [Bool.or_eq_true]
      cases he : x.exec <;> cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre <;>
        simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, true_or]
      exact Or.inr (@decide_eq_true _ (Classical.propDecidable _)
        (hB ν pre x o i j hR hC hx he hs))
    · rfl
  · unfold aliceAuthS
    split
    · rename_i o i j hx
      rw [Bool.or_eq_true]
      cases he : x.exec <;> cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre <;>
        simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, true_or]
      exact Or.inr (@decide_eq_true _ (Classical.propDecidable _)
        (hA ν pre x o i j hR hC hx he hs))
    · rfl
  · unfold msgAuthBS
    split
    · rename_i o b i j hx
      split
      · rename_i b' hb
        rw [Bool.or_eq_true]
        cases he : x.exec <;> cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre <;>
          simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, true_or]
        exact Or.inr (@decide_eq_true _ (Classical.propDecidable _)
          (hMB ν pre x o b b' i j hR hC hx hb he hs))
      · rfl
    · rfl
  · unfold msgAuthAS
    split
    · rename_i o i j hx
      rw [Bool.or_eq_true]
      cases he : x.exec <;> cases hs : sigSwitched n m V K q (G ⊕ L) GI GH pm pre <;>
        simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, true_or]
      exact Or.inr (@decide_eq_true _ (Classical.propDecidable _)
        (hMA ν pre x o i j hR hC hx he hs))
    · rfl

omit [SampleableType G] in
/-- The conditions `SigCore` at every entry of a history read as the hypotheses of the receipts
of `SignalAuthCore`: secrecy and the gap Diffie-Hellman formula at every entry, distinct values
of the table after the newest entry, distinct values `g^(ab)` of the pairs, and the INT-CTXT
formula of every message-key site at the newest entry. -/
theorem sigCore_parts (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q (G ⊕ L) GI GH)))
    (hC : ∀ y ∈ x :: pre,
      SigCore n m V K q gpow dh ekey prf aux pm cap ν (histBefore (x :: pre) y) y) :
    (∀ y ∈ x :: pre, (GP).secFml (GRd cap) (sigSec n m K) ν (histBefore (x :: pre) y) y = true) ∧
    (∀ y ∈ x :: pre, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore (x :: pre) y) y = true) ∧
    ((sigTbl n m V K q (G ⊕ L) GI GH pm cap ν (x :: pre)).map Prod.snd).Nodup ∧
    Function.Injective (fun i => (GSp i).dhVal ν) ∧
    ∀ (b : (sActs n m).Act) (j' : Fin K), sigMk n m b j' = true →
      (GP).roFml (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap b j') ν pre x = true := by
  have hx := hC x List.mem_cons_self
  rw [histBefore_cons_self] at hx
  obtain ⟨-, -, htd, -, hdd, hmk⟩ := hx
  refine ⟨fun y hy => (hC y hy).1, fun y hy => (hC y hy).2.1, ?_, ?_,
    fun b j' hm => hmk (b, j') ?_⟩
  · simpa [SqProtoS.tblDistinctFml] using htd
  · simpa [sigDhDistinct] using hdd
  · simp [sigMkSites, hm]

omit [SampleableType G] in
/-- **Bob authenticates Alice at the core**, with at least four sites per block and
`dh (g^x) y = dh (g^y) x` (`sig_bob_core`). -/
theorem sigBobCore (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigBobCore n m V K q gpow dh ekey prf aux pm cap := by
  intro ν pre x o i j hR hC hx he _
  obtain ⟨hsec, hcdh, hnd, hdhi, hfml⟩ :=
    sigCore_parts n m V K q gpow dh ekey prf aux pm cap ν pre x hC
  obtain ⟨act, ix, inp, ex, out⟩ := x
  rcases act with ⟨r, ⟨k, hk⟩⟩ | u
  · simp only [sigInst, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only at he
    subst he
    obtain ⟨j', inpA, outA, hmem, hkey⟩ := sig_bob_core n m V K q gpow dh ekey prf aux pm cap hK hdh
      ν pre o hk i j inp out hR hsec hcdh hnd hdhi hfml
    exact ⟨_, hmem, rfl, j', rfl, hkey⟩
  · simp [sigInst] at hx

omit [SampleableType G] in
/-- **Alice authenticates Bob at the core**, with at least four sites per block and
`dh (g^x) y = dh (g^y) x` (`sig_alice_core`). -/
theorem sigAliceCore (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigAliceCore n m V K q gpow dh ekey prf aux pm cap := by
  intro ν pre x o i j hR hC hx he _
  obtain ⟨hsec, hcdh, hnd, hdhi, hfml⟩ :=
    sigCore_parts n m V K q gpow dh ekey prf aux pm cap ν pre x hC
  obtain ⟨act, ix, inp, ex, out⟩ := x
  rcases act with ⟨r, ⟨k, hk⟩⟩ | u
  · simp only [sigInst, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only at he
    subst he
    obtain ⟨j', -, -, -, -, ⟨inp₂, out₂, h2m⟩, hkey⟩ := sig_alice_core n m V K q gpow dh ekey prf
      aux pm cap hK hdh ν pre o hk i j inp out hR hsec hcdh hnd hdhi hfml
    exact ⟨_, h2m, rfl, j', rfl, hkey⟩
  · simp [sigInst] at hx

omit [SampleableType G] in
/-- **The messages to Alice at the core**, with at least four sites per block and
`dh (g^x) y = dh (g^y) x` (`sig_alice_core`). -/
theorem sigMsgACore (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigMsgACore n m V K q gpow dh ekey prf aux pm cap := by
  intro ν pre x o i j hR hC hx he _
  obtain ⟨hsec, hcdh, hnd, hdhi, hfml⟩ :=
    sigCore_parts n m V K q gpow dh ekey prf aux pm cap ν pre x hC
  obtain ⟨act, ix, inp, ex, out⟩ := x
  rcases act with ⟨r, ⟨k, hk⟩⟩ | u
  · simp only [sigInst, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    simp only at he
    subst he
    obtain ⟨j', inpZ, outZ, hz, hcz, -, hkey⟩ := sig_alice_core n m V K q gpow dh ekey prf aux pm cap
      hK hdh ν pre o hk i j inp out hR hsec hcdh hnd hdhi hfml
    exact ⟨_, hz, rfl, j', rfl, hcz, hkey⟩
  · simp [sigInst] at hx

omit [SampleableType G] in
/-- **The messages to Bob at the core**, with at least four sites per block and
`dh (g^x) y = dh (g^y) x` (`sig_msgB_core`). -/
theorem sigMsgBCore (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigMsgBCore n m V K q gpow dh ekey prf aux pm cap := by
  intro ν pre x o b b' i j hR hC hx hs he _
  obtain ⟨hsec, hcdh, hnd, hdhi, hfml⟩ :=
    sigCore_parts n m V K q gpow dh ekey prf aux pm cap ν pre x hC
  obtain ⟨act, ix, inp, ex, out⟩ := x
  rcases act with ⟨r, ⟨k, hk⟩⟩ | u
  · simp only [sigInst, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, hk2⟩ := hx
    obtain ⟨hkb, rfl⟩ := Prod.mk.inj hk2
    subst hkb
    simp only at he
    subst he
    obtain ⟨hb', j', inpZ, outZ, hz, hcz, hkey⟩ := sig_msgB_core n m V K q gpow dh ekey prf aux pm
      cap hK hdh ν pre o k b' hk hs i j inp out hR hsec hcdh hnd hdhi hfml
    exact ⟨_, hz, rfl, j', rfl, hcz, hkey⟩
  · simp [sigInst] at hx

omit [SampleableType G] in
/-- **The core of the correspondences holds** at the group instance with at least four sites
per block and `dh (g^x) y = dh (g^y) x`. -/
theorem sigAuthCore (cap : ℕ) (hK : 4 ≤ K) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    SigAuthCore n m V K q gpow dh ekey prf aux pm cap :=
  sigAuthCore_of n m V K q gpow dh ekey prf aux pm cap
    (sigBobCore n m V K q gpow dh ekey prf aux pm cap hK hdh)
    (sigAliceCore n m V K q gpow dh ekey prf aux pm cap hK hdh)
    (sigMsgBCore n m V K q gpow dh ekey prf aux pm cap hK hdh)
    (sigMsgACore n m V K q gpow dh ekey prf aux pm cap hK hdh)

/-- **The correspondences at the rewritten cut at the oracle.** At the group instance, under the
hypotheses of the gap Diffie-Hellman condition (`signalReplRO_cdh`) and with at least four sites
per block, the four correspondences hold at the cells of `signalReplRO`, except with the error of
secrecy (the gap Diffie-Hellman advantages and the statistical terms of `signalReplRO_secret`),
the gap Diffie-Hellman advantages, the statistical terms of distinct table values, of distinct
associated data and of distinct Diffie-Hellman values, and for every message-key site the errors
of secrecy and of the gap Diffie-Hellman condition and the INT-CTXT advantage of `intCtxtRoRed`
at the site. The deterministic core holds (`sigAuthCore`). -/
theorem signalReplRO_auth (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (GRO cap) (sigAuthAt n m V K q (G ⊕ L) GI GH pm (GRO cap)) fun _ Z =>
      ((((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
          (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
            (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
          ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
        ∑ j, (((0 + 1) * Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
          Fintype.card ((roNames n m V K q).Val (Function.uncurry (GRd cap).ans j))) +
        valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) +
        valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH)) +
      ∑ p ∈ sigMkSites n m K,
        (((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
             (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
           (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
             (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
           ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
             (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
         IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
           ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z)) := by
  have hg := signalReplRO_cdh n m V K q gpow dh ekey prf aux pm cap Gd priv hkey hcdh hdh hinj
  have hsg := (signalReplRO_secret n m V K q (G ⊕ L) GI GH pm cap hK
    (signalReplRO_reveal n m V K q gpow dh ekey prf aux pm cap Gd priv hkey hcdh hdh hinj
      (sigRevealDH n m V K q gpow dh ekey prf aux pm cap hK hdh))).and hg
  have hd := signalReplRO_tblDistinct n m V K q (G ⊕ L) GI GH pm cap hK
  have hv := SqHoldsHS.of_val (GRO cap) (sigAdDistinct n m V K q (G ⊕ L) GI GH)
  have hw := SqHoldsHS.of_val (GRO cap) (sigDhDistinct n m V K q (G ⊕ L) GI GH)
  have hi : ∀ p ∈ sigMkSites n m K, SqHoldsHS (GRO cap)
      ((GP).roFml (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2)) fun _ Z =>
        ((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
          (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
            (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
          ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
            (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
        IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
          ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z) :=
    fun p hp => signalReplRO_intCtxt n m V K q (G ⊕ L) GI GH pm cap p.1 p.2
      (Finset.mem_filter.1 hp).2 (hsg.weaken_hist fun ν pre x hR hall =>
        sigQry n m V K q gpow dh ekey prf aux pm cap hK hdh p.1 p.2 (Finset.mem_filter.1 hp).2 ν pre
          x hR fun y hy => by
          have h := hall y hy
          simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_univ, true_implies] at h
          exact h)
  refine ((((hsg.and hd).and hv).and hw).and (SqHoldsHS.forall _ hi)).weaken_hist
    fun ν pre x hR hall =>
      sigAuthCore n m V K q gpow dh ekey prf aux pm cap hK hdh ν pre x hR fun y hy => ?_
  have h := hall y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.mem_univ, true_implies] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

open Classical in
/-- **Signal's authentication at the random oracle.** At the group instance, with uniform
exponents `V`, `dh s y = cdh s (g^y)`, `dh (g^x) y = dh (g^y) x`, `cdh · (g^y)` injective and
at least four sites per block, the four correspondences of Signal hold at the cells of
`signalRO`, except with the sum of
* the EUF-CMA advantages of the signature reductions `eufSigRedS` of the signed prekeys,
* the error of secrecy: the gap Diffie-Hellman advantages of `gdhRedS` at the spot of every pair
  and the statistical terms `q(1+K)qK/|V| + (qK)²/|V|` of the secrecy rule,
* the gap Diffie-Hellman advantages of `gdhRedS` at the spot of every pair,
* the statistical term `Σ_j q²/|Val_j|` of distinct values in the table of the oracle,
* the fraction `valFailFrac` of the valuations at which two pairs have the same associated data,
  at most `n² / |V|` when `gpow` is injective (`valFailFrac_sigAdDistinct_le`),
* the fraction `valFailFrac` of the valuations at which two pairs have the same Diffie-Hellman
  value, at most `n² / |V|` when `gpow` is injective (`valFailFrac_sigDhDistinct_le`,
  `dh_gpow_injective`),
* for every message-key site, the errors of secrecy and of the gap Diffie-Hellman condition and
  the INT-CTXT advantage of `intCtxtRoRed` at the site,

where `q` is the number of rounds of the environment. -/
theorem signalRO_auth (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (signalRO n m V K q (G ⊕ L) GI GH pm cap)
      (sigAuthAt n m V K q (G ⊕ L) GI GH pm (signalRO n m V K q (G ⊕ L) GI GH pm cap)) fun _ Z =>
        (∑ i₀ : Fin n, Signatures.eufcmaAdvantage
          (sgSpot n m V K q (G ⊕ L) GI GH).sch.toSigScheme
          (Signatures.toEUFAdversary ((signalCutRO n m V K q (G ⊕ L) GI GH pm cap).eufSigRedS
            (sgSpot n m V K q (G ⊕ L) GI GH) i₀ Z))) +
        (((((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
             (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
               (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
             ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
           ∑ j, ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
             Fintype.card ((roNames n m V K q).Val (Function.uncurry (GRd cap).ans j))) +
           valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) +
           valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH)) +
         ∑ p ∈ sigMkSites n m K,
           (((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
              (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
                (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
              ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
            IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
              ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z))) := by
  intro ζ Z
  refine (signalRO_auth_of_repl n m V K q (G ⊕ L) GI GH pm cap
    (signalReplRO_auth n m V K q gpow dh ekey prf aux pm cap hK Gd priv hkey hcdh hdh hinj) ζ Z).trans
    (le_of_eq ?_)
  simp only [zero_add, one_mul]

end Group

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

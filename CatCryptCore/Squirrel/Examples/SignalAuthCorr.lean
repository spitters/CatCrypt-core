/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalAuth
public import CatCryptCore.Squirrel.State.HistTransfer
public import CatCryptCore.Squirrel.State.HoldsTransfer
public import CatCryptCore.Squirrel.Examples.SignalReplSecret

/-!
# Signal authentication at the random oracle: back to `signalRO`

The correspondences of Signal are formulas over histories, which do not read the valuation of the
names, so they transfer along equivalences of protocols (`SqHoldsHS.of_equiv`). The cut of
`signalRO` at the leak's block of phase 1 is the oracle at the cut of Signal
(`SqProtoS.indist_withRO_cut`, bound `0`), which is equivalent to its rewrite `signalReplRO`, in
which Alice reads Bob's signed prekey, with the EUF-CMA bound of Bob's signatures
(`SignalAuth.signalCutRO_indist_repl`). A formula over histories that holds after the switch of
the leak therefore holds in `signalRO` with its bound in `signalReplRO` and the EUF-CMA bound at
the environment that rebuilds the history (`SqHoldsHS.of_cut` at `signalRO`).

A formula that reads the valuation of the names, such as a correspondence between the values of
cells, does not transfer along an equivalence. It transfers along the two steps that relate the
stores (`SqHoldsHS.of_holds_rel`): the cut of `signalRO` has the cell values of the cut of
`signalCutRO` at every history, and `signalCutRO` has the stores of `signalReplRO`. A formula of
`signalReplRO` that implies a formula of `signalRO` at those stores holds in `signalRO` with the
EUF-CMA bound added.

## Main results

* `SignalAuth.sigPhase_eq_roPh` — the phases of the instances of `signalRO` are those of the
  flow, phase 0 at the hash queries.
* `SignalAuth.signalRO_cut_indist_repl` — the cut of `signalRO` and `signalReplRO` are
  equivalent with the EUF-CMA bound of Bob's signatures.
* `SignalAuth.signalRO_holds_of_repl` — a formula over histories, true after the switch, holds in
  `signalRO` with its bound in `signalReplRO` plus the EUF-CMA bound.
* `SqProtoS.holds_withRO_cut` — a formula transfers from the oracle of the cut to the cut at the
  oracle, with bound `0` added.
* `SignalAuth.signalCutRO_holds_of_repl` — a formula of `signalReplRO` transfers to `signalCutRO`
  along the equality of the stores, with the EUF-CMA bound added.
* `SignalAuth.signalRO_cut_holds_of_cutRO` — a formula of `signalCutRO` transfers to the cut of
  `signalRO` along the equality of the values of the cells.
* `SignalAuth.signalRO_holds_of_replS` — a formula of `signalReplRO` that implies a formula of
  `signalRO` through the two relations, and that holds after the switch, holds in `signalRO`
  with the EUF-CMA bound added.
* `SignalAuth.bobAuthS`, `aliceAuthS`, `msgAuthBS`, `msgAuthAS`, `sigAuthS`, `sigAuthAt` — the four
  correspondences of Signal over histories and the records of the sessions: an executed receipt
  of a session before the switch follows an executed block of a session of the peer of the same
  pair and variant whose record holds the same session key, and, for the messages, whose output
  carries the ciphertext received. They replace the event correspondences of the flow
  (`SignalFlow.bobAuth` and the others), whose event terms close the variables to `false` and are
  read at the syntactic interpretation, and which therefore have no statement at `signalRO`.
* `SignalAuth.sigAuthS_of_switched`, `SignalAuth.signalRO_storeOf_cut`,
  `SignalAuth.signalRO_auth_of_repl` — the correspondences hold after the switch; before it the
  cut of `signalRO` has its stores; the correspondences transfer from `signalReplRO` to
  `signalRO`, read at its own cells, with the EUF-CMA bound.
* `STm.roize_count_of_secTy`, `SqProtoS.roUpds_count_of_updsTy`,
  `SqProtoS.ROKeyOnly.roThread_count_le` — a typed instance has at most `nsite` sites.
* `SignalAuth.signalReplRO_tableLazy` — the table of `signalReplRO` is lazily sampled with the
  answer symbols of the actions and sites.
* `SqProtoS.TableLazyM.tblDistinct_ruleS`, `SignalAuth.signalReplRO_tblDistinct` — the values of
  a table lazily sampled with finitely many answer symbols are distinct, except with the sum of
  their birthday bounds; at `signalReplRO`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The phases of the instances of `signalRO` are those of the flow, phase 0 at the hash
queries. -/
theorem sigPhase_eq_roPh : sigPhase n m V q D pm = SqProtoS.roPh (sigPh n m V D pm) := by
  funext a i
  rcases a with a | u <;> rfl

open Signatures EUFCheck Classical in
/-- **The cut of `signalRO` and the rewrite.** The cut of `signalRO` at the leak's block of
phase 1 and `signalReplRO`, in which Alice's block 1 reads Bob's signed prekey, are equivalent
with the sum over `i` of the EUF-CMA advantage of `eufSigRedS`. -/
theorem signalRO_cut_indist_repl (cap : ℕ) :
    Indist ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).sysS
      (signalReplRO n m V K q D I H pm cap).sysS fun _ Z =>
        0 + ∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
          (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
            (sgSpot n m V K q D I H) i₀ Z)) := by
  rw [sigPhase_eq_roPh]
  exact (SqProtoS.indist_withRO_cut (signalSqR n m V K q D I H pm) (sigRO n m V K q D I H cap)
    (sigPh n m V D pm)).trans (signalCutRO_indist_repl n m V K q D I H pm cap)

open Signatures EUFCheck Classical in
/-- **Back to `signalRO`.** A formula over histories that holds after the switch of the leak and
holds in `signalReplRO` with error `δ` holds in `signalRO` with error `δ` plus the sum over `i` of
the EUF-CMA advantage of `eufSigRedS` at the environment that rebuilds the history. -/
theorem signalRO_holds_of_repl (cap : ℕ)
    (φ : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → Bool)
    {δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hφ : ∀ h x, sigSwitched n m V K q D I H pm h = true → φ h x = true)
    (hQ : SqHoldsHS (signalReplRO n m V K q D I H pm cap) (fun _ => φ) δ) :
    SqHoldsHS (signalRO n m V K q D I H pm cap) (fun _ => φ) fun ζ Z => δ ζ Z +
      (0 + ∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
        (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS (sgSpot n m V K q D I H) i₀
          (histEnv (signalRO n m V K q D I H pm cap).dep φ Z)))) :=
  signalRO_holds_of_cut n m V K q D I H pm cap (fun _ => φ) _ (fun _ h x hs => hφ h x hs)
    (SqHoldsHS.of_equiv (P := (signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm))
      (Q := signalReplRO n m V K q D I H pm cap) rfl φ hQ
      (signalRO_cut_indist_repl n m V K q D I H pm cap))

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

open Classical in
/-- **A formula transfers from the oracle of the cut to the cut at the oracle.** The cut at the
oracle of `P` at the phases `roPh ph` and the oracle of the cut of `P` at `ph` have cells of the
same values at every history. A formula `φ'` that holds in the oracle of the cut with error `δ'`
and implies `φ` at the histories with these cell values holds in the cut at the oracle with error
`0 + δ'`. -/
theorem SqProtoS.holds_withRO_cut (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (ph : (a : A.Act) → A.Ix a → Bool)
    (φ φ' : NameVal N → SqHist F (A.withRO q) → Entry (A.withRO q) (SqMsg F) → Bool)
    {δ' : SqBound F (A.withRO q)}
    (hφ : ∀ ν pre x,
      ((P.withRO d).cut (roPh ph)).cellVal ν (((P.withRO d).cut (roPh ph)).storeOf ν pre) =
        ((P.cut ph).withRO d).cellVal ν (((P.cut ph).withRO d).storeOf ν pre) →
      φ' ν pre x = true → φ ν pre x = true)
    (hQ : SqHoldsHS ((P.cut ph).withRO d) φ' δ') :
    SqHoldsHS ((P.withRO d).cut (roPh ph)) φ fun ζ Z => 0 + δ' ζ Z := by
  have hinit : ((P.withRO d).cut (roPh ph)).init = ((P.cut ph).withRO d).init := by
    funext r
    rcases r with ⟨c | w, x⟩ <;> rfl
  refine SqHoldsHS.of_holds_rel (P := (P.withRO d).cut (roPh ph)) (Q := (P.cut ph).withRO d)
    (fun ν w w' => ((P.withRO d).cut (roPh ph)).cellVal ν w = ((P.cut ph).withRO d).cellVal ν w')
    (fun _ _ _ => true) rfl
    (fun ν => by funext r; simp only [SqProtoS.cellVal, hinit, SqProtoS.storeOf])
    (fun ν h e _ hR => ?_)
    (SqHoldsHS.of_inv _ _ (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial)
      fun ν t _ => by simp [locBadH])
    φ φ' hφ hQ
  rcases hph : roPh ph e.act e.ix
  · obtain ⟨hc, ho, hu⟩ := SqProtoS.withRO_cut_terms P d ph e.act e.ix hph
    refine ⟨?_, fun _ => ⟨?_, SqProtoS.cellVal_updStore_congr ν _ _ e.act e.ix e.inp hinit hu hR⟩⟩
    · unfold SqProtoS.condVal
      rw [hR, hc]
    · unfold SqProtoS.outVal
      rw [hR, ho]
  · obtain ⟨hc, hc'⟩ := SqProtoS.withRO_cut_cond_true P d ph e.act e.ix hph
    have hp : ((P.withRO d).cut (roPh ph)).condVal ν
        (((P.withRO d).cut (roPh ph)).storeOf ν h) e.act e.ix e.inp = false := by
      unfold SqProtoS.condVal
      rw [hc]
      rfl
    have hq : ((P.cut ph).withRO d).condVal ν (((P.cut ph).withRO d).storeOf ν h) e.act e.ix
        e.inp = false := by
      unfold SqProtoS.condVal
      rw [hc']
      rfl
    exact ⟨hp.trans hq.symm, fun ht => absurd (hp.symm.trans ht) Bool.false_ne_true⟩

end CatCrypt.Crypto.SquirrelLogic

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

open Signatures EUFCheck Classical in
/-- **A formula of the rewrite transfers to the cut of Signal.** The cut of `signalRO` at the
oracle and `signalReplRO` have the same stores at the histories where Alice's copy of the signed
prekey is checked. A formula `φ'` that holds in `signalReplRO` with error `δ'` and implies `φ` at
the histories whose stores agree holds in `signalCutRO` with error `δ'` plus the sum over `i` of
the EUF-CMA advantage of `eufSigRedS`. -/
theorem signalCutRO_holds_of_repl (cap : ℕ)
    (φ φ' : NameVal (roNames n m V K q) → SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → Bool)
    {δ' : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hφ : ∀ ν pre x, (signalCutRO n m V K q D I H pm cap).storeOf ν pre =
      (signalReplRO n m V K q D I H pm cap).storeOf ν pre → φ' ν pre x = true → φ ν pre x = true)
    (hQ : SqHoldsHS (signalReplRO n m V K q D I H pm cap) φ' δ') :
    SqHoldsHS (signalCutRO n m V K q D I H pm cap) φ fun ζ Z =>
      (∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
        (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
          (sgSpot n m V K q D I H) i₀ Z))) + δ' ζ Z := by
  refine SqHoldsHS.of_holds_rel (P := signalCutRO n m V K q D I H pm cap)
    (Q := signalReplRO n m V K q D I H pm cap) (fun _ w w' => w = w')
    (sigPkFml n m V K q D I H pm cap) rfl (fun _ => rfl) ?_ (signalCutRO_pk n m V K q D I H pm cap)
    φ φ' hφ hQ
  rintro ν h ⟨a | u, x, inp⟩ hψ hR
  · simp only [sigPkFml, decide_eq_true_eq] at hψ
    rw [← hR]
    refine ⟨rfl, fun hc => ?_⟩
    obtain ⟨-, e2, e3, e4⟩ := SqProtoS.roThread_replaceOut _ (sigRO n m V K q D I H cap)
      (sigOld n m V K q D I H pm) (sigNew n m V K q D I H pm) a x
      (sigOld_siteFree n m V K q D I H pm cap a x) (sigNew_siteFree n m V K q D I H pm cap a x) ν inp _
      (hψ hc)
    refine ⟨e2, ?_⟩
    refine SqProtoS.updStore_congr (P := signalCutRO n m V K q D I H pm cap)
      (Q := signalReplRO n m V K q D I H pm cap) ν _ (Sum.inl a) x inp rfl fun r => ?_
    rcases r with ⟨c | w, y⟩
    · exact e3 ⟨c, y⟩
    · exact congrArg some e4
  · rw [← hR]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- **A formula of the cut of Signal transfers to the cut of `signalRO`.** The cut of `signalRO`
at the leak's block of phase 1 and `signalCutRO` have cells of the same values at every history.
A formula `φ'` that holds in `signalCutRO` with error `δ'` and implies `φ` at the histories with
these cell values holds in the cut of `signalRO` with error `0 + δ'`. -/
theorem signalRO_cut_holds_of_cutRO (cap : ℕ)
    (φ φ' : NameVal (roNames n m V K q) → SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → Bool)
    {δ' : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hφ : ∀ ν pre x,
      ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).cellVal ν
        (((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).storeOf ν pre) =
        (signalCutRO n m V K q D I H pm cap).cellVal ν
          ((signalCutRO n m V K q D I H pm cap).storeOf ν pre) →
      φ' ν pre x = true → φ ν pre x = true)
    (hQ : SqHoldsHS (signalCutRO n m V K q D I H pm cap) φ' δ') :
    SqHoldsHS ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)) φ fun ζ Z =>
      0 + δ' ζ Z := by
  rw [sigPhase_eq_roPh] at hφ ⊢
  exact SqProtoS.holds_withRO_cut (signalSqR n m V K q D I H pm) (sigRO n m V K q D I H cap)
    (sigPh n m V D pm) φ φ' hφ hQ

open Signatures EUFCheck Classical in
/-- **A formula of the rewrite transfers back to `signalRO`.** A formula `φ₂` that holds in
`signalReplRO` with error `δ`, implies `φ₁` at the histories where the stores of `signalCutRO` and
`signalReplRO` agree, and `φ₁` implies `φ₀` at the histories where the cells of the cut of
`signalRO` and of `signalCutRO` have the same values, and `φ₀` holds after the switch of the leak,
holds in `signalRO` with error `δ` plus the sum over `i` of the EUF-CMA advantage of `eufSigRedS`
at the environment. -/
theorem signalRO_holds_of_replS (cap : ℕ)
    (φ₀ φ₁ φ₂ : NameVal (roNames n m V K q) →
      SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → Bool)
    {δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hsw : ∀ ν h x, sigSwitched n m V K q D I H pm h = true → φ₀ ν h x = true)
    (h01 : ∀ ν pre x,
      ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).cellVal ν
        (((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).storeOf ν pre) =
        (signalCutRO n m V K q D I H pm cap).cellVal ν
          ((signalCutRO n m V K q D I H pm cap).storeOf ν pre) →
      φ₁ ν pre x = true → φ₀ ν pre x = true)
    (h12 : ∀ ν pre x, (signalCutRO n m V K q D I H pm cap).storeOf ν pre =
      (signalReplRO n m V K q D I H pm cap).storeOf ν pre → φ₂ ν pre x = true → φ₁ ν pre x = true)
    (hQ : SqHoldsHS (signalReplRO n m V K q D I H pm cap) φ₂ δ) :
    SqHoldsHS (signalRO n m V K q D I H pm cap) φ₀ fun ζ Z =>
      0 + ((∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
        (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
          (sgSpot n m V K q D I H) i₀ Z))) + δ ζ Z) :=
  signalRO_holds_of_cut n m V K q D I H pm cap φ₀ _ hsw
    (signalRO_cut_holds_of_cutRO n m V K q D I H pm cap φ₀ φ₁ h01
      (signalCutRO_holds_of_repl n m V K q D I H pm cap φ₁ φ₂ h12 hQ))

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-! ## The correspondences over histories and record cells -/

/-- The role, the number of the block and the session of a protocol entry; `none` at a hash
query. -/
def sigInst {M : Type} : Entry ((sActs n m).withRO q) M → Option (SRole × ℕ × (Fin n × Fin m))
  | ⟨.inl a, x, _, _, _⟩ => some (a.1, a.2.val, x)
  | ⟨.inr _, _, _, _, _⟩ => none

/-- The session key of the session `x` of role `r`: the first component of the record of its
block 1, read through the cell values `cv`. -/
def recKey (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H)) (r : SRole) (x : Fin n × Fin m) :
    SqMsg (roFun n m V K q D I H) :=
  (cv (CellSig.embRef ⟨.inl (.inl r), (x, ⟨1, by
    rcases r with o | o | _ <;>
      first
      | exact (by decide : 1 < 6)
      | exact (by decide : 1 < 7)
      | exact (by decide : 1 < 2)⟩)⟩)).fst

open Classical in
/-- **Bob authenticates Alice**, over histories and record cells. An executed block 2 of Bob's
session `(i, j)` of variant `o` before the switch follows an executed block 1 of an Alice session
`(i, j')` of variant `o` whose record holds the session key of Bob's record. The cell values `cv`
are those of the store after the history. -/
noncomputable def bobAuthS
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  match sigInst n m q x with
  | some (.bob o, 2, (i, j)) => !(x.exec && !sigSwitched n m V K q D I H pm pre) ||
      @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.alice o, 1, (i, j')) ∧
        recKey n m V K q D I H pm cv (.alice o) (i, j') = recKey n m V K q D I H pm cv (.bob o) (i, j))
          (Classical.propDecidable _)
  | _ => true

open Classical in
/-- **Alice authenticates Bob**, over histories and record cells. An executed block 4 of Alice's
session `(i, j)` of variant `o`, her receipt of Bob's message, before the switch follows an executed
block 2 of a Bob session `(i, j')` of variant `o` whose record holds the session key of Alice's
record. -/
noncomputable def aliceAuthS
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  match sigInst n m q x with
  | some (.alice o, 4, (i, j)) => !(x.exec && !sigSwitched n m V K q D I H pm pre) ||
      @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.bob o, 2, (i, j')) ∧
        recKey n m V K q D I H pm cv (.bob o) (i, j') = recKey n m V K q D I H pm cv (.alice o) (i, j))
          (Classical.propDecidable _)
  | _ => true

/-- The block of Alice's session that sends the message Bob's block `b` receives: block 2 for
block 3, block 3 for block 4, block 5 for block 6. -/
def sigSender : ℕ → Option ℕ
  | 3 => some 2
  | 4 => some 3
  | 6 => some 5
  | _ => none

/-- The ciphertext of an input or an output of a block of Signal: the second component at Alice's
block 4, Alice's block 5, Bob's block 5 and Bob's block 6, the whole message elsewhere. -/
def sigCipher {M : Type} (snd : M → M) : SRole → ℕ → M → M
  | .alice _, 4, c => snd c
  | .alice _, 5, c => snd c
  | .bob _, 5, c => snd c
  | .bob _, 6, c => snd c
  | _, _, c => c

open Classical in
/-- **Authenticity of the messages to Bob**, over histories and record cells. An executed receipt
of Bob's session `(i, j)` of variant `o` (block 3, 4 or 6) before the switch follows an executed
sending block of an Alice session `(i, j')` of variant `o` (block 2, 3 or 5) whose output carries
the ciphertext Bob decrypted and whose record holds the session key of Bob's record. -/
noncomputable def msgAuthBS
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  match sigInst n m q x with
  | some (.bob o, b, (i, j)) => match sigSender b with
    | some b' => !(x.exec && !sigSwitched n m V K q D I H pm pre) ||
        @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.alice o, b', (i, j')) ∧
          sigCipher Msg.snd (.alice o) b' y.out = sigCipher Msg.snd (.bob o) b x.inp ∧
          recKey n m V K q D I H pm cv (.alice o) (i, j') = recKey n m V K q D I H pm cv (.bob o) (i, j))
          (Classical.propDecidable _)
    | none => true
  | _ => true

open Classical in
/-- **Authenticity of the messages to Alice**, over histories and record cells. An executed
receipt of Alice's session `(i, j)` of variant `o` (block 4) before the switch follows an executed
block 5 of a Bob session `(i, j')` of variant `o` whose output carries the ciphertext Alice
decrypted and whose record holds the session key of Alice's record. -/
noncomputable def msgAuthAS
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  match sigInst n m q x with
  | some (.alice o, 4, (i, j)) => !(x.exec && !sigSwitched n m V K q D I H pm pre) ||
      @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.bob o, 5, (i, j')) ∧
        sigCipher Msg.snd (.bob o) 5 y.out = sigCipher Msg.snd (.alice o) 4 x.inp ∧
        recKey n m V K q D I H pm cv (.bob o) (i, j') = recKey n m V K q D I H pm cv (.alice o) (i, j))
          (Classical.propDecidable _)
  | _ => true

/-- **The authentication of Signal** at the cell values `cv`: the four correspondences. -/
noncomputable def sigAuthS
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  bobAuthS n m V K q D I H pm cv pre x && aliceAuthS n m V K q D I H pm cv pre x &&
    msgAuthBS n m V K q D I H pm cv pre x && msgAuthAS n m V K q D I H pm cv pre x

/-- After the switch of the leak the four correspondences hold. -/
theorem sigAuthS_of_switched
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (hs : sigSwitched n m V K q D I H pm pre = true) : sigAuthS n m V K q D I H pm cv pre x = true := by
  simp only [sigAuthS, bobAuthS, aliceAuthS, msgAuthBS, msgAuthAS, hs, Bool.not_true,
    Bool.and_false, Bool.not_false, Bool.true_or]
  repeat' split
  all_goals rfl

/-- The correspondences at a protocol `P` at the random oracle: read at the cell values of the
store of `P` after the history. -/
noncomputable def sigAuthAt
    (P : SqProtoS (roNames n m V K q) (roFun n m V K q D I H) ((sActs n m).withRO q)
      (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  sigAuthS n m V K q D I H pm (P.cellVal ν (P.storeOf ν pre)) pre x

/-- **The cut has the stores of `signalRO` before the switch.** At a reachable history of
`signalRO` without an executed switch block, no instance of the leak's block of phase 1 has
executed, so the cut of `signalRO` at that block has the store of `signalRO`. -/
theorem signalRO_storeOf_cut (cap : ℕ) (ν : NameVal (roNames n m V K q)) :
    ∀ pre, (signalRO n m V K q D I H pm cap).Reach ν pre →
      sigSwitched n m V K q D I H pm pre = false →
      ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).storeOf ν pre =
        (signalRO n m V K q D I H pm cap).storeOf ν pre := by
  intro pre
  induction pre with
  | nil => intro _ _; rfl
  | cons x pre ih =>
    intro hR hs
    obtain ⟨hR', hE, hx⟩ := hR.cons_inv x pre rfl
    have hs' : sigSwitched n m V K q D I H pm pre = false := by
      simp only [sigSwitched, FlowDescP.roSwitched, List.any_cons, Bool.or_eq_false_iff] at hs ⊢
      exact hs.2
    have ih' := ih hR' hs'
    have hcv : ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).cellVal ν
        (((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).storeOf ν pre) =
        (signalRO n m V K q D I H pm cap).cellVal ν
          ((signalRO n m V K q D I H pm cap).storeOf ν pre) := by
      rw [ih']
      rfl
    cases hex : x.exec
    · simp only [SqProtoS.storeOf, hex]
      exact ih'
    · have hp : sigPhase n m V q D pm x.act x.ix = false := by
        cases hph : sigPhase n m V q D pm x.act x.ix
        · rfl
        · have hstep : ((signalRO n m V K q D I H pm cap).stepKS ν
              (pre, (signalRO n m V K q D I H pm cap).storeOf ν pre)
                ⟨x.act, x.ix, x.inp⟩).2.1 = true := by
            have := congrArg Entry.exec hx
            simp only [SqProtoS.stepEntry] at this
            simp only [SqProtoS.stepKS, hE, ite_true]
            rw [← this, hex]
          have := (signalFlow n m V D (synI n m V D) (synH n m V D) pm).roExec_phase
            (sigMap n m V K q D I H) (sigRO n m V K q D I H cap) ν pre ⟨x.act, x.ix, x.inp⟩
            hstep hph
          rw [show sigSwitched n m V K q D I H pm pre =
            (signalFlow n m V D (synI n m V D) (synH n m V D) pm).roSwitched q pre from rfl,
            this] at hs'
          exact absurd hs' (by decide)
      simp only [SqProtoS.storeOf, hex, ite_true]
      funext r
      have hu : ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).upd x.act x.ix r =
          (signalRO n m V K q D I H pm cap).upd x.act x.ix r := by
        simp only [SqProtoS.cut, hp, Bool.cond_false]
      unfold SqProtoS.updStore
      rw [hu, hcv, ih']

open Signatures EUFCheck Classical in
/-- **The correspondences back to `signalRO`.** If the four correspondences, read at the cells of
`signalReplRO`, hold in `signalReplRO` with error `δ`, they hold in `signalRO`, read at its cells,
with error `δ` plus the sum over `i` of the EUF-CMA advantage of `eufSigRedS` against Bob's
signatures. -/
theorem signalRO_auth_of_repl (cap : ℕ)
    {δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hQ : SqHoldsHS (signalReplRO n m V K q D I H pm cap)
      (sigAuthAt n m V K q D I H pm (signalReplRO n m V K q D I H pm cap)) δ) :
    SqHoldsHS (signalRO n m V K q D I H pm cap)
      (sigAuthAt n m V K q D I H pm (signalRO n m V K q D I H pm cap))
      fun ζ Z => 0 + ((∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
        (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
          (sgSpot n m V K q D I H) i₀ Z))) + δ ζ Z) := by
  have hcut := signalRO_holds_of_replS n m V K q D I H pm cap
    (sigAuthAt n m V K q D I H pm ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)))
    (sigAuthAt n m V K q D I H pm (signalCutRO n m V K q D I H pm cap)) _
    (fun ν h x hs => sigAuthS_of_switched n m V K q D I H pm _ h x hs)
    (fun ν pre x he h1 => by simpa only [sigAuthAt, he] using h1)
    (fun ν pre x he h2 => by
      have hc : (signalCutRO n m V K q D I H pm cap).cellVal ν
          ((signalCutRO n m V K q D I H pm cap).storeOf ν pre) =
          (signalReplRO n m V K q D I H pm cap).cellVal ν
            ((signalReplRO n m V K q D I H pm cap).storeOf ν pre) := by
        rw [he]
        rfl
      simpa only [sigAuthAt, hc] using h2)
    hQ
  refine hcut.weaken_reach fun ν pre x hR h => ?_
  cases hs : sigSwitched n m V K q D I H pm pre
  · have hst := signalRO_storeOf_cut n m V K q D I H pm cap ν pre (hR.cons_inv x pre rfl).1 hs
    have hc : ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).cellVal ν
        (((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)).storeOf ν pre) =
        (signalRO n m V K q D I H pm cap).cellVal ν
          ((signalRO n m V K q D I H pm cap).storeOf ν pre) := by
      rw [hst]
      rfl
    simpa only [sigAuthAt, hc] using h
  · exact sigAuthS_of_switched n m V K q D I H pm _ pre x hs

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

namespace CatCrypt.Crypto.SquirrelLogic

/-! ## The number of sites of a typed instance -/

namespace STm

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ} {V : Type}

/-- **The sites of a typed term.** The thread of a term typed by `secTy` from the site number `j`,
its variables renamed, ends at the site number of its type. -/
theorem roize_count_of_secTy {W : Type} (d : ROSpot N F A q) (b : A.Act ⊕ Unit)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : V → SecTy) (σ : V → W) (site : ℕ → STm N F W) (t : STm N F V) :
    ∀ (st : ℕ × STm N F W) (τ : SecTy) (j' : ℕ), t.secTy d b sec kc labs Γ st.1 = some (τ, j') →
      ((t.bind fun x => .var (σ x)).roize d site st).2.1 = j' := by
  induction t with
  | fn f t ih =>
    intro st τ j' h
    simp only [secTy, Option.bind_eq_some_iff] at h
    obtain ⟨⟨τ₀, j₀⟩, h1, h2⟩ := h
    simp only at h2
    split_ifs at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, rfl⟩ := h2
    exact ih st τ₀ j₀ h1
  | hash h t k iht ihk =>
    intro st τ j' hty
    simp only [secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, hr⟩ := hty
    have a1 := iht st τ₁ j₁ h1
    have a2 := ihk ((t.bind fun x => .var (σ x)).roize d site st).2 τ₂ j₂ (by rw [a1]; exact h2)
    simp only at hr
    simp only [bind]
    by_cases hro : d.isRO h = true
    · rw [roize_hash_ro d site h _ _ st hro]
      simp only [hro, ite_true] at hr
      split_ifs at hr <;>
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        simp only [a2]
    · have hro' : d.isRO h = false := by simpa using hro
      simp only [hro', Bool.false_eq_true, ite_false] at hr
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨-, rfl⟩ := hr
      simp only [roize, hro', Bool.false_eq_true, ite_false]
      exact a2
  | pair t u iht ihu =>
    intro st τ j' hty
    simp only [secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have a1 := iht st τ₁ j₁ h1
    exact ihu _ τ₂ _ (by rw [a1]; exact h2)
  | fst t ih =>
    intro st τ j' hty
    simp only [secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ih st τ₁ j₁ h1
  | snd t ih =>
    intro st τ j' hty
    simp only [secTy, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ih st τ₁ j₁ h1
  | ite c t e ihc iht ihe =>
    intro st τ j' hty
    simp only [secTy, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, ⟨τ₃, j₃⟩, h3, σ', -, hr⟩ := hty
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have a1 := ihc st τ₁ j₁ h1
    have a2 := iht _ τ₂ j₂ (by rw [a1]; exact h2)
    exact ihe _ τ₃ _ (by rw [a2]; exact h3)
  | eq t u iht ihu =>
    intro st τ j' hty
    simp only [secTy, Option.bind_eq_some_iff] at hty
    obtain ⟨⟨τ₁, j₁⟩, h1, ⟨τ₂, j₂⟩, h2, hr⟩ := hty
    split_ifs at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have a1 := iht st τ₁ j₁ h1
    exact ihu _ τ₂ _ (by rw [a1]; exact h2)
  | var x =>
    intro st τ j' hty
    simp only [secTy, Option.some.injEq, Prod.mk.injEq] at hty
    exact hty.2 ▸ rfl
  | _ =>
    intro st τ j' hty
    simp only [secTy, Option.some.injEq, Prod.mk.injEq] at hty
    exact hty.2 ▸ rfl

end STm

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

/-- The threaded updates of an instance typed by `updsTy` end at the site number of their type. -/
theorem roUpds_count_of_updsTy (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool) (labs : F.Hs → List LabShape)
    (Γ : CRef C → SecTy) (a : A.Act) (i : A.Ix a) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) (j' : ℕ),
      P.updsTy d sec kc labs Γ a i L st.1 = some j' → (P.roUpds d a i L st).2.1 = j' := by
  intro L
  induction L with
  | nil =>
    intro st j' h
    simp only [updsTy, Option.some.injEq] at h
    rw [roUpds_nil]
    exact h
  | cons r rs ih =>
    intro st j' h
    simp only [updsTy] at h
    cases hu : P.upd a i r with
    | none =>
      rw [hu] at h
      rw [roUpds_cons, hu]
      exact ih st j' h
    | some u =>
      rw [hu] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨τ, j₁⟩, h1, h2⟩ := h
      split_ifs at h2
      have c1 := STm.roize_count_of_secTy d (.inl a) sec kc labs Γ CellSig.embRef
        (d.siteAns (.inl ⟨a, i⟩)) u st τ j₁ h1
      have c1' : ((liftC u).roize d (d.siteAns (.inl ⟨a, i⟩)) st).2.1 = j₁ := c1
      rw [roUpds_cons, hu]
      exact ih _ j' (by rw [c1']; exact h2)

/-- **The sites of a typed instance.** An instance of a protocol whose secret answers are used
only as keys has at most `nsite` sites. -/
theorem ROKeyOnly.roThread_count_le {P : SqProtoS N F A C} {d : ROSpot N F A q}
    {sec kc : (A.Act ⊕ Unit) → Fin d.nsite → Bool} {labs : F.Hs → List LabShape}
    {Γ : CRef C → SecTy} (hP : P.ROKeyOnly d sec kc labs Γ) (a : A.Act) (i : A.Ix a) :
    (P.roThread d a i).2.1 ≤ d.nsite := by
  obtain ⟨τc, jc, jo, j', hc, ho, hu, hj'⟩ := hP.instTy_spec a i
  have c1 := STm.roize_count_of_secTy d (.inl a) sec kc labs Γ CellSig.embRef
    (d.siteAns (.inl ⟨a, i⟩)) (P.cond a i) (0, .var C.roTbl) τc jc hc
  have c2 := STm.roize_count_of_secTy d (.inl a) sec kc labs Γ CellSig.embRef
    (d.siteAns (.inl ⟨a, i⟩)) (P.out a i) _ .clean jo (by rw [c1]; exact ho)
  have c3 := roUpds_count_of_updsTy P d sec kc labs Γ a i _ _ j' (by rw [c2]; exact hu)
  rw [roThread_eq]
  exact c3 ▸ hj'

end SqProtoS

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

open CatCrypt.Crypto.UCTransparent Classical in
open scoped ENNReal in
/-- **Distinct values of a table with several answer symbols.** The values of a table lazily
sampled with finitely many answer symbols are pairwise distinct after every executed instance,
except with the sum over the symbols of the birthday bound `q²/|V_s|` of their answers. -/
theorem TableLazyM.tblDistinct_ruleS {P : SqProtoS N F A C} {tbl : CRef C} {ι : Type}
    [Fintype ι] {s : ι → N.Sym} {ans : (j : ι) → (a : A.Act) → A.Ix a → Option (N.Idx (s j))}
    (hP : P.TableLazyM tbl s ans) :
    SqHoldsHS P (P.tblDistinctFml tbl) fun _ Z =>
      ∑ j, (((0 + 1) * Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
        Fintype.card (N.Val (s j)) := by
  have hall := SqHoldsHS.forall (P := P) Finset.univ
    fun j _ => lazyAnswers_ruleS P (hP.lazy j) (fun _ _ => []) 0 (by simp)
  intro ζ Z
  refine le_trans (prBad_mono _ ?_ Z) (hall ζ Z)
  intro c hb
  generalize P.absS c = st at hb ⊢
  rcases st with ⟨_ | ν, Hh, w⟩
  · simp [locBadH] at hb
  · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb ⊢
    obtain ⟨x, hx, hd⟩ := hb
    by_contra hcon
    have hg : ∀ j, locBadH (lazyFml (s j) (ans j) fun _ _ => []) (some ν, x :: histBefore Hh x) =
        false := by
      intro j
      refine locBadH_lazy_suffix _ Hh x hx (List.any_eq_false.mpr fun z hz => ?_)
      have hz' : (decide (∀ j ∈ Finset.univ, lazyFml (s j) (ans j) (fun _ _ => []) ν
          (histBefore Hh z) z = true)) = true := by
        by_contra h'
        exact hcon ⟨z, hz, by simpa using h'⟩
      simp only [decide_eq_true_eq] at hz'
      simp [hz' j (Finset.mem_univ j)]
    have hdist := hP.distinct_of_good ν (x :: histBefore Hh x) hg
    have := List.any_eq_false.mp hdist x List.mem_cons_self
    rw [histBefore_cons_self] at this
    simp_all

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open SignalFlow SignalRO
open scoped ENNReal

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-! ## Distinct answers in the table -/


/-- The table of `signalReplRO` is lazily sampled with the answer symbols of the actions and
sites. -/
theorem signalReplRO_tableLazy (cap : ℕ) (hK : 4 ≤ K) :
    (signalReplRO n m V K q D I H pm cap).TableLazyM
      (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.roTbl
      (Function.uncurry (sigRO n m V K q D I H cap).ans) (sigRO n m V K q D I H cap).roAns :=
  SqProtoS.withRO_tableLazy _ _ (signalRepl_roKeyOnly n m V K q D I H pm cap hK).ansFree
    (by simp only [sigRO]; omega)
    fun a i => (signalRepl_roKeyOnly n m V K q D I H pm cap hK).roThread_count_le a i

/-- The actions of Signal are finite. -/
local instance : Fintype (sActs n m).Act := (sActs n m).actFin

/-- **Distinct values in the table of `signalReplRO`.** The values of the oracle table are
pairwise distinct after every executed instance, except with the birthday bound of the answers:
`q²/|V|` for each of the answer symbols. -/
theorem signalReplRO_tblDistinct (cap : ℕ) (hK : 4 ≤ K) :
    SqHoldsHS (signalReplRO n m V K q D I H pm cap)
      ((signalReplRO n m V K q D I H pm cap).tblDistinctFml
        (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.roTbl) fun _ Z =>
      ∑ j, (((0 + 1) * Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
        Fintype.card ((roNames n m V K q).Val
          (Function.uncurry (sigRO n m V K q D I H cap).ans j)) :=
  (signalReplRO_tableLazy n m V K q D I H pm cap hK).tblDistinct_ruleS

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

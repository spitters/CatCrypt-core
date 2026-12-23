/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalReplSecret
public import CatCryptCore.Squirrel.State.GdhROSep

/-!
# Signal authentication at the random oracle: the gap Diffie-Hellman position condition

The gap Diffie-Hellman rule `gdh_ruleS` applies at Signal's rewritten cut at the random oracle
`signalReplRO`, in which Alice's block 1 reads Bob's signed prekey `pk(spk[i])`, at the spot of
pair `i`: the exponents `ikA[i]` and `spk[i]`, with `g^(ab) = dhE(pk(spk[i]), ikA[i])`, Alice's
first Diffie-Hellman value. Before the oracle, every instance is pre-typed (`STm.gdhTyRO`): the
exponent names occur only in public keys, in Diffie-Hellman values and in the arguments of the
key derivations, and every output and update is clean. The pre-types are computed on the blocks
of the flow and carried to the protocol along its compilation (`FlowDescP.toSqSP_gdhTyRO_of_blk`,
`FlowDescP.toSqSP_gdhTyRO_upd_of_blk`), the inclusion of the names (`sigMap_gdhTyRO`) and, at
Alice's block 1, the rewrite (`sig_replace_alice`, through `STm.replace_mapSig` and
`STm.replace_bind_var`). At the group instance the algebraic hypotheses of the rule follow from
`dh s y = cdh s (g^y)` and `dh (g^x) y = dh (g^y) x` (`sig_gdh_hyps`).

## Main results

* `STm.bind_var_inj`, `STm.replace_bind_var`, `STm.replace_mapSig` — renamings and maps of
  signatures injective on terms commute with the replacement of their images.
* `FlowDescP.toSqSP_gdhTyRO_of_blk`, `FlowDescP.recTm_gdhTyRO`,
  `FlowDescP.toSqSP_gdhTyRO_upd_of_blk` — the pre-types of the protocol of a flow from those of its
  blocks.
* `SignalAuth.sigGdh`, `SignalAuth.sigGdhF` — the spot of pair `i` at the oracle and in the flow.
* `SignalAuth.sig_guard_gdhTyRO`, `sig_out_gdhTyRO`, `sig_keep_gdhTyRO`, `sig_alice_keep_gdhTyRO`
  — the pre-types of the blocks of Signal; Alice's record of block 1 after the rewrite.
* `SignalAuth.signalRepl_gdhSepRO`, `SignalAuth.signalReplRO_gdhSep` — the pre-typing of the
  rewritten cut and the position condition `GdhSep` of `signalReplRO` at the spot of every pair.
* `SignalAuth.sigEnc`, `SignalAuth.sig_gdh_hyps` — the encoding of group elements and the group
  hypotheses of `gdh_ruleS` at the group instance.
* `SqHoldsHS.weaken_hist` — weakening of a local formula at the reachable histories whose
  entries all satisfy a formula that holds.
* `SignalAuth.signalReplRO_cdh` — `gdh_ruleS` at the spot of every pair, united over the pairs:
  no hash query, executed or not, has `g^(ab)` of a pair as its first Diffie-Hellman component.
* `SignalAuth.SigRevealDH`, `SignalAuth.signalReplRO_reveal` — the revealing inputs of the
  symbolic table after a history without violation, and the bound on the hash queries that
  reveal a secret answer (`revealFml`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

namespace STm

variable {N : NameSig} {F : FunSig N} {V : Type}

/-- A renaming of the variables along an injective map is injective on terms. -/
theorem bind_var_inj {W : Type} (f : V → W) (hf : Function.Injective f) :
    ∀ t u : STm N F V, (t.bind fun x => .var (f x)) = (u.bind fun x => .var (f x)) → t = u := by
  intro t
  induction t with
  | var x => intro u h; cases u <;> simp_all [bind, hf.eq_iff]
  | fn g t ih =>
    intro u h; cases u with
    | fn g' t' => simp only [bind, fn.injEq] at h; exact h.1 ▸ ih t' h.2 ▸ rfl
    | _ => simp [bind] at h
  | hash g t k iht ihk =>
    intro u h; cases u with
    | hash g' t' k' =>
      simp only [bind, hash.injEq] at h
      rw [h.1, iht t' h.2.1, ihk k' h.2.2]
    | _ => simp [bind] at h
  | pair t k iht ihk =>
    intro u h; cases u with
    | pair t' k' => simp only [bind, pair.injEq] at h; rw [iht t' h.1, ihk k' h.2]
    | _ => simp [bind] at h
  | fst t ih =>
    intro u h; cases u with
    | fst t' => simp only [bind, fst.injEq] at h; rw [ih t' h]
    | _ => simp [bind] at h
  | snd t ih =>
    intro u h; cases u with
    | snd t' => simp only [bind, snd.injEq] at h; rw [ih t' h]
    | _ => simp [bind] at h
  | ite c t e ihc iht ihe =>
    intro u h; cases u with
    | ite c' t' e' =>
      simp only [bind, ite.injEq] at h
      rw [ihc c' h.1, iht t' h.2.1, ihe e' h.2.2]
    | _ => simp [bind] at h
  | eq t k iht ihk =>
    intro u h; cases u with
    | eq t' k' => simp only [bind, eq.injEq] at h; rw [iht t' h.1, ihk k' h.2]
    | _ => simp [bind] at h
  | _ => intro u h; cases u <;> simp_all [bind]

/-- **A replacement along an injective renaming of the variables.** Renaming commutes with the
replacement of renamed terms. -/
theorem replace_bind_var {W : Type} (f : V → W) (hf : Function.Injective f)
    (old new t : STm N F V) :
    STm.replace (old.bind fun x => .var (f x)) (new.bind fun x => .var (f x))
        (t.bind fun x => .var (f x)) = (STm.replace old new t).bind fun x => .var (f x) := by
  have hinj := bind_var_inj (N := N) (F := F) f hf
  induction t <;> simp only [STm.bind, STm.replace] <;> split_ifs with h1 h2 h2 <;>
    first
    | rfl
    | exact (h2 (hinj _ _ h1)).elim
    | exact (h1 (by rw [← h2]; rfl)).elim
    | simp only [bind] at *; simp only [*]

/-- **A replacement along a map of signatures injective on terms.** The map commutes with the
replacement of mapped terms. -/
theorem replace_mapSig {N' : NameSig} {F' : FunSig N'} (σ : SqSigMap N F N' F')
    (hσ : ∀ t u : STm N F V, t.mapSig σ = u.mapSig σ → t = u) (old new t : STm N F V) :
    STm.replace (old.mapSig σ) (new.mapSig σ) (t.mapSig σ) = (STm.replace old new t).mapSig σ := by
  induction t <;> simp only [STm.mapSig, STm.replace] <;> split_ifs with h1 h2 h2 <;>
    first
    | rfl
    | exact (h2 (hσ _ _ h1)).elim
    | exact (h1 (by rw [← h2]; rfl)).elim
    | simp only [mapSig] at *; simp only [*]

end STm

namespace FlowDescP

variable {N : NameSig} {F : FunSig N} {A : ActSig}
  (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)] [DecidableEq F.Fn]

/-- **Pre-types of an instance of the protocol of a flow with phases.** The condition of `(a, i)`
in `P.toSqSP` is pre-typed and its output is clean, with every cell clean, when the guard and the
key of the `get` of its block are pre-typed and its output and failure output are clean. -/
theorem toSqSP_gdhTyRO_of_blk (isRO : F.Hs → Bool) (d : GdhSpot N F) (a : A.Act) (i : A.Ix a)
    (hg : ∃ τ, (P.T.D.blkAt a i).guard.gdhTyRO isRO d (fun _ => .clean) = some τ)
    (hget : ∀ tb k, P.T.getAt a i = some (tb, k) →
      ∃ τ, k.gdhTyRO isRO d (fun _ => .clean) = some τ)
    (ho : (P.T.D.blkAt a i).out.gdhTyRO isRO d (fun _ => .clean) = some .clean)
    (hf : ∀ t, (P.T.D.blkAt a i).onFail = some t →
      t.gdhTyRO isRO d (fun _ => .clean) = some .clean) :
    (∃ τ, (P.toSqSP.cond a i).gdhTyRO isRO d (fun _ => .clean) = some τ) ∧
      (P.toSqSP.out a i).gdhTyRO isRO d (fun _ => .clean) = some .clean := by
  have hsub : ∀ t : STm N F (Fin (P.T.D.pos a).val),
      (t.bind (P.T.subT a i)).gdhTyRO isRO d (fun _ => .clean) =
        t.gdhTyRO isRO d (fun _ => .clean) := fun t => by
    unfold FlowDescT.subT
    exact STm.gdhTyRO_bind_var isRO d _ _ t
  have hemb : ∀ t : STm N F (CRef P.T.cellsT),
      (t.bind fun r => .var (P.emb r)).gdhTyRO isRO d (fun _ => .clean) =
        t.gdhTyRO isRO d (fun _ => .clean) := fun t =>
    STm.gdhTyRO_bind_var isRO d _ _ t
  obtain ⟨τ, hτ⟩ := hg
  have hcB : ∃ σ, (P.T.condB a i).gdhTyRO isRO d (fun _ => .clean) = some σ := by
    unfold FlowDescT.condB FlowDescT.getOK
    cases hga : P.T.getAt a i with
    | none => exact ⟨.clean, by simp [STm.gdhTyRO, hsub, hτ, GdhTy.join_clean_clean]⟩
    | some p =>
      obtain ⟨tb, k⟩ := p
      obtain ⟨σ, hσ⟩ := hget tb k hga
      have := STm.gdhTyRO_tblFound_clean isRO d _ P.T.cap (.var (P.T.cellT tb))
        (k.bind (P.T.subT a i)) σ rfl (by rw [hsub]; exact hσ)
      exact ⟨.clean, by simp [STm.gdhTyRO, hsub, hτ, this, GdhTy.join_clean_clean]⟩
  obtain ⟨σ, hσ⟩ := hcB
  have hph : (P.phTest a i).gdhTyRO isRO d (fun _ => .clean) = some .clean := by
    unfold phTest
    cases P.phaseAt a i <;> rfl
  refine ⟨?_, ?_⟩
  · simp only [toSqSP_cond, STm.gdhTyRO, hemb, hph, FlowDescT.toSqST_cond]
    cases P.T.D.ok a <;> simp [STm.gdhTyRO, hσ]
  · simp only [toSqSP_out, hemb, FlowDescT.toSqST_out]
    cases P.T.D.ok a
    · cases hfa : (P.T.D.blkAt a i).onFail with
      | none => rfl
      | some t => simp [hsub, hf t hfa]
    · simp [hsub, ho]

/-- The recorded term of `(a, i)` is clean when the key of the `get` of its block is pre-typed and
its recorded term is clean. -/
theorem recTm_gdhTyRO (isRO : F.Hs → Bool) (d : GdhSpot N F) (a : A.Act) (i : A.Ix a)
    (hget : ∀ tb k, P.T.getAt a i = some (tb, k) →
      ∃ τ, k.gdhTyRO isRO d (fun _ => .clean) = some τ)
    (hk : ∀ t, P.T.keepAt a i = some t → t.gdhTyRO isRO d (fun _ => .clean) = some .clean) :
    (P.T.recTm a i).gdhTyRO isRO d (fun _ => .clean) = some .clean := by
  have hsub : ∀ t : STm N F (Fin (P.T.D.pos a).val),
      (t.bind (P.T.subT a i)).gdhTyRO isRO d (fun _ => .clean) =
        t.gdhTyRO isRO d (fun _ => .clean) := fun t => by
    unfold FlowDescT.subT
    exact STm.gdhTyRO_bind_var isRO d _ _ t
  unfold FlowDescT.recTm
  cases hga : P.T.getAt a i with
  | none =>
    cases hka : P.T.keepAt a i with
    | none => rfl
    | some t => simp [hsub, hk t hka]
  | some p =>
    obtain ⟨tb, k⟩ := p
    obtain ⟨σ, hσ⟩ := hget tb k hga
    exact STm.gdhTyRO_tblVal_clean isRO d _ _ _ _ σ rfl (by rw [hsub]; exact hσ)

/-- **Pre-types of the updates of an instance of the protocol of a flow with phases.** The updates
of `(a, i)` in `P.toSqSP` at the cells other than the record of its block are clean when the key
and value of the `insert` of its block are clean, and the update of the record is its recorded
term. -/
theorem toSqSP_gdhTyRO_upd_of_blk (isRO : F.Hs → Bool) (d : GdhSpot N F) (a : A.Act)
    (i : A.Ix a)
    (hins : ∀ tb k v, P.T.insAt a i = some (tb, k, v) →
      k.gdhTyRO isRO d (fun _ => .clean) = some .clean ∧
        v.gdhTyRO isRO d (fun _ => .clean) = some .clean) :
    ∀ r t, P.toSqSP.upd a i r = some t →
      (r = P.emb (P.T.cellB (P.T.D.role a) (P.T.D.sess a i) (P.T.D.pos a)) ∧
        t = (P.T.recTm a i).bind fun r => .var (P.emb r)) ∨
      t.gdhTyRO isRO d (fun _ => .clean) = some .clean := by
  have hsub : ∀ t : STm N F (Fin (P.T.D.pos a).val),
      (t.bind (P.T.subT a i)).gdhTyRO isRO d (fun _ => .clean) =
        t.gdhTyRO isRO d (fun _ => .clean) := fun t => by
    unfold FlowDescT.subT
    exact STm.gdhTyRO_bind_var isRO d _ _ t
  have hemb : ∀ t : STm N F (CRef P.T.cellsT),
      (t.bind fun r => .var (P.emb r)).gdhTyRO isRO d (fun _ => .clean) =
        t.gdhTyRO isRO d (fun _ => .clean) := fun t =>
    STm.gdhTyRO_bind_var isRO d _ _ t
  intro r t ht
  rcases r with ⟨c | u, x⟩
  · simp only [toSqSP_upd, updP, Option.map_eq_some_iff] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    simp only [FlowDescT.toSqST_upd] at ht'
    split_ifs at ht' with h1 h2
    · cases ht'
      exact Or.inl ⟨congrArg P.emb h2, rfl⟩
    · right
      rw [hemb]
      unfold FlowDescT.insUpd at ht'
      split at ht'
      · simp at ht'
      · rename_i tb k v hia
        split_ifs at ht'
        cases ht'
        obtain ⟨hk1, hv1⟩ := hins tb k v hia
        exact STm.gdhTyRO_tblIns_clean isRO d _ _ _ _ (by rw [hsub]; exact hk1)
          (by rw [hsub]; exact hv1) rfl
  · right
    simp only [toSqSP_upd, updP, phUpd] at ht
    split_ifs at ht
    cases ht
    rfl

end FlowDescP

end CatCrypt.Crypto.SquirrelLogic

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open SignalFlow SignalRO

/-- Equality of the function symbols of Signal, by cases. -/
instance SFn.decEq : DecidableEq SFn := fun a b => match a, b with
  | .pk, .pk => isTrue rfl

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The flow of Signal at the syntactic interpretations. -/
local notation "SFl" => signalFlow n m V D (synI n m V D) (synH n m V D) pm

/-- The Diffie-Hellman symbols of Signal. -/
def sigHexp : SHs → Bool
  | .dhE => true
  | .dhD => true
  | _ => false

/-- **The gap Diffie-Hellman spot of pair `i`**: Alice's identity key `ikA[i]` and Bob's signed
prekey `spk[i]`, the public key `pk`, the Diffie-Hellman symbols `dhE`, `dhD`, and `dhE` as the
symbol of `g^(ab)`. -/
def sigGdh (i : Fin n) : GdhSpot (roNames n m V K q) (roFun n m V K q D I H) where
  a := .inl SSym.ikA
  b := .inl SSym.spk
  ia := i
  ib := i
  ne h := by cases h
  fexp := SFn.pk
  hexp := sigHexp
  hdh := .dhE
  hexp_hdh := rfl

/-- The replaced cut of Signal, before the oracle. -/
noncomputable abbrev signalRepl :
    SqProtoS (roNames n m V K q) (roFun n m V K q D I H) (sActs n m)
      (SFl).cellsP :=
  ((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut (sigOld n m V K q D I H pm)
    (sigNew n m V K q D I H pm)

/-- The oracle symbols of Signal, the key derivations. -/
def sigIsRO : SHs → Bool
  | .kdf _ => true
  | _ => false

/-- The spot of pair `i` in the flow. -/
def sigGdhF (i : Fin n) :
    GdhSpot (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) where
  a := SSym.ikA
  b := SSym.spk
  ia := i
  ib := i
  ne h := by cases h
  fexp := SFn.pk
  hexp := sigHexp
  hdh := .dhE
  hexp_hdh := rfl

/-- The guards of the blocks of Signal are pre-typed at the spot of every pair. -/
theorem sig_guard_gdhTyRO (i : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ∃ τ, ((SFl).T.D.blkAt a x).guard.gdhTyRO
      sigIsRO (sigGdhF n m V D i) (fun _ => .clean) = some τ := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i', j⟩ := x
  rcases eq_or_ne i' i with rfl | hi
  · rcases r with o | o | _
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, Block.guard, aliceBlk, payPT, payAD, adChk, verT, pkT, sgBT, decT, encT, mk1T, mk2T, mk3T,
            mk4T, mkT, nxT, ckT, rkT, d1AT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.conj, Check.tm,
            STm.gdhTyRO, GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB,
            GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy]
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, Block.guard, bobBlk, payPT, payAD, adChk, pkT, sgBT, spkT, opkT, signT, decT, encT, mk1T,
            mk2T, mk3T, mk4T, mkT, nxT, ckT, rkT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.conj,
            Check.tm, STm.gdhTyRO, GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB,
            GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy]
    · fin_cases b <;> simp [FlowDesc.blkAt, Block.guard, leakBlk, STm.conj, STm.gdhTyRO, sigGdhF]
  · rcases r with o | o | _
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, Block.guard, aliceBlk, payPT, payAD, adChk, verT, pkT, sgBT, decT, encT, mk1T, mk2T, mk3T,
            mk4T, mkT, nxT, ckT, rkT, d1AT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.conj, Check.tm,
            STm.gdhTyRO, GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB,
            GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy, hi]
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, Block.guard, bobBlk, payPT, payAD, adChk, pkT, sgBT, spkT, opkT, signT, decT, encT, mk1T,
            mk2T, mk3T, mk4T, mkT, nxT, ckT, rkT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.conj,
            Check.tm, STm.gdhTyRO, GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB,
            GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy, hi]
    · fin_cases b <;> simp [FlowDesc.blkAt, Block.guard, leakBlk, STm.conj, STm.gdhTyRO, sigGdhF]

/-- The outputs of the blocks of Signal outside the leak's block of phase 1 are clean at the spot
of every pair. -/
theorem sig_out_gdhTyRO (i : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (hp : (SFl).phaseAt a x = false) :
    ((SFl).T.D.blkAt a x).out.gdhTyRO
      sigIsRO (sigGdhF n m V D i) (fun _ => .clean) = some .clean := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i', j⟩ := x
  rcases eq_or_ne i' i with rfl | hi
  · rcases r with o | o | _
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, aliceBlk, payPT, payAD, adChk, verT, pkT, sgBT, decT, encT, mk1T, mk2T, mk3T, mk4T, mkT,
            nxT, ckT, rkT, d1AT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.gdhTyRO, GdhSpot.own,
            sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB, GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy]
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, bobBlk, payPT, payAD, adChk, pkT, sgBT, spkT, opkT, signT, decT, encT, mk1T, mk2T, mk3T,
            mk4T, mkT, nxT, ckT, rkT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.gdhTyRO,
            GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB, GdhTy.mkPr,
            GdhTy.fstTy, GdhTy.sndTy]
    · fin_cases b
      · simp [FlowDesc.blkAt, leakBlk, STm.gdhTyRO, sigGdhF]
      · simp [FlowDescP.phaseAt] at hp
  · rcases r with o | o | _
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, aliceBlk, payPT, payAD, adChk, verT, pkT, sgBT, decT, encT, mk1T, mk2T, mk3T, mk4T, mkT,
            nxT, ckT, rkT, d1AT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.gdhTyRO, GdhSpot.own,
            sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB, GdhTy.mkPr, GdhTy.fstTy,
            GdhTy.sndTy, hi]
    · cases pm <;> cases o <;> fin_cases b <;>
        simp [FlowDesc.blkAt, bobBlk, payPT, payAD, adChk, pkT, sgBT, spkT, opkT, signT, decT, encT, mk1T, mk2T, mk3T,
            mk4T, mkT, nxT, ckT, rkT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, STm.gdhTyRO,
            GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB, GdhTy.mkPr,
            GdhTy.fstTy, GdhTy.sndTy, hi]
    · fin_cases b
      · simp [FlowDesc.blkAt, leakBlk, STm.gdhTyRO, sigGdhF]
      · simp [FlowDescP.phaseAt] at hp

/-- Every block of Signal has no failure output. -/
theorem sig_onFail (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ((SFl).T.D.blkAt a x).onFail = none := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _
  · cases pm <;> cases o <;> fin_cases b <;> rfl
  · cases pm <;> cases o <;> fin_cases b <;> rfl
  · fin_cases b <;> rfl

/-- The key of the `get` of a block of Signal is pre-typed at the spot of every pair. -/
theorem sig_get_gdhTyRO (i : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) (tb : Unit)
    (k : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) _)
    (hk : (SFl).T.getAt a x = some (tb, k)) :
    ∃ τ, k.gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) = some τ := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _
  · cases o
    · simp [FlowDescT.getAt] at hk
    · simp only [FlowDescT.getAt] at hk
      split_ifs at hk
      cases hk
      exact ⟨.clean, by simp [STm.gdhTyRO, GdhSpot.own, sigGdhF, STm.isName, pkT, ikBT]⟩
  · cases o <;> simp [FlowDescT.getAt] at hk
  · simp [FlowDescT.getAt] at hk

/-- The key and value of the `insert` of a block of Signal are clean at the spot of every pair. -/
theorem sig_ins_gdhTyRO (i : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) (tb : Unit)
    (k v : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) _)
    (hk : (SFl).T.insAt a x = some (tb, k, v)) :
    k.gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) = some .clean ∧
      v.gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) = some .clean := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _
  · cases o <;> simp [FlowDescT.insAt] at hk
  · cases o
    · simp [FlowDescT.insAt] at hk
    · simp only [FlowDescT.insAt] at hk
      split_ifs at hk
      cases hk
      exact ⟨by simp [STm.gdhTyRO, GdhSpot.own, sigGdhF, STm.isName, pkT, ikBT],
          by simp [STm.gdhTyRO, GdhSpot.own, sigGdhF, STm.isName, pkT, opkT]⟩
  · simp [FlowDescT.insAt] at hk

/-- The recorded terms of the blocks of Signal other than Alice's block 1 are clean at the spot of
every pair. -/
theorem sig_keep_gdhTyRO (i : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (ha : ∀ o, a ≠ ⟨.alice o, aliceVerBlk o⟩)
    (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) _)
    (ht : (SFl).T.keepAt a x = some t) :
    t.gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) = some .clean := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i', j⟩ := x
  rcases r with o | o | _
  · have hb : b.val ≠ 1 := fun hb => ha o (by rw [show b = aliceVerBlk o from Fin.ext hb])
    cases pm <;> cases o <;> fin_cases b <;> first | exact absurd rfl hb | cases ht
  · rcases eq_or_ne i' i with rfl | hi
    · cases pm <;> cases o <;> fin_cases b <;> cases ht <;>
        simp [pkT, spkT, opkT, dhDT, ikBT, ephT, skBT, x3dhT, STm.gdhTyRO, GdhSpot.own, sigGdhF,
            sigIsRO, sigHexp, STm.isName, STm.isExpB, GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy]
    · cases pm <;> cases o <;> fin_cases b <;> cases ht <;>
        simp [pkT, spkT, opkT, dhDT, ikBT, ephT, skBT, x3dhT, STm.gdhTyRO, GdhSpot.own, sigGdhF,
            sigIsRO, sigHexp, STm.isName, STm.isExpB, GdhTy.mkPr, GdhTy.fstTy, GdhTy.sndTy, hi]
  · fin_cases b <;> cases ht

/-- The inclusion of the names of the flow is injective on terms. -/
theorem sigMap_inj {W : Type} :
    ∀ t u : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) W,
      t.mapSig (sigMap n m V K q D I H) = u.mapSig (sigMap n m V K q D I H) → t = u := by
  intro t
  induction t with
  | name s y =>
    intro u h; cases u with
    | name s' y' => cases h; rfl
    | _ => simp [STm.mapSig] at h
  | fn g t ih =>
    intro u h; cases u with
    | fn g' t' =>
      simp only [STm.mapSig, STm.fn.injEq] at h
      cases g; cases g'
      rw [ih _ h.2]
    | _ => simp [STm.mapSig] at h
  | hash g t k iht ihk =>
    intro u h; cases u with
    | hash g' t' k' =>
      simp only [STm.mapSig, STm.hash.injEq, sigMap, id] at h
      obtain ⟨rfl, h2, h3⟩ := h
      rw [iht _ h2, ihk _ h3]
    | _ => simp [STm.mapSig] at h
  | pair t k iht ihk =>
    intro u h; cases u with
    | pair t' k' => simp only [STm.mapSig, STm.pair.injEq] at h; rw [iht t' h.1, ihk k' h.2]
    | _ => simp [STm.mapSig] at h
  | fst t ih =>
    intro u h; cases u with
    | fst t' => simp only [STm.mapSig, STm.fst.injEq] at h; rw [ih t' h]
    | _ => simp [STm.mapSig] at h
  | snd t ih =>
    intro u h; cases u with
    | snd t' => simp only [STm.mapSig, STm.snd.injEq] at h; rw [ih t' h]
    | _ => simp [STm.mapSig] at h
  | ite c t e ihc iht ihe =>
    intro u h; cases u with
    | ite c' t' e' =>
      simp only [STm.mapSig, STm.ite.injEq] at h
      rw [ihc c' h.1, iht t' h.2.1, ihe e' h.2.2]
    | _ => simp [STm.mapSig] at h
  | eq t k iht ihk =>
    intro u h; cases u with
    | eq t' k' => simp only [STm.mapSig, STm.eq.injEq] at h; rw [iht t' h.1, ihk k' h.2]
    | _ => simp [STm.mapSig] at h
  | _ => intro u h; cases u <;> simp_all [STm.mapSig, sigMap]

/-- The pre-type of a term of the flow along the inclusion of its names is its pre-type in the
flow. -/
theorem sigMap_gdhTyRO (cap : ℕ) (i : Fin n) {W : Type} (Γ : W → GdhTy)
    (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) W) :
    (t.mapSig (sigMap n m V K q D I H)).gdhTyRO (sigRO n m V K q D I H cap).isRO
        (sigGdh n m V K q D I H i) Γ = t.gdhTyRO sigIsRO (sigGdhF n m V D i) Γ :=
  STm.gdhTyRO_mapSig _ _ _ _ _ Γ (fun h => by cases h <;> rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    (fun _ _ => ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩)
    (fun _ _ => ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩) t

/-- The cells of the flow are cells of the flow with phases injectively. -/
theorem sig_emb_injective : Function.Injective (SFl).emb := by
  rintro ⟨c, x⟩ ⟨c', x'⟩ h
  cases h
  rfl

/-- The variables of a block of the flow are its earlier cells injectively. -/
theorem sig_subT_injective (a : (sActs n m).Act) (x : Fin n × Fin m) :
    Function.Injective fun k : Fin ((SFl).T.D.pos a).val =>
      (SFl).T.cellB ((SFl).T.D.role a) ((SFl).T.D.sess a x) ⟨k.val, k.isLt.trans ((SFl).T.D.pos
          a).isLt⟩ :=
          by
  intro k k' h
  have h' := congrArg (fun r : CRef (SFl).T.cellsT =>
    match r with
    | ⟨.inl _, y⟩ => (y.2 : ℕ)
    | ⟨.inr _, _⟩ => 0) h
  exact Fin.ext h'

/-- **The rewrite at Alice's block 1 is the rewrite in the flow.** At Alice's block 1 the
replacement of the first component of the input by Bob's signed prekey commutes with the
substitution of the variables, the inclusion of the cells and the inclusion of the names. -/
theorem sig_replace_alice (o : Bool) (x : Fin n × Fin m)
    (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
      (Fin ((SFl).T.D.pos ⟨.alice o,
          aliceVerBlk o⟩).val)) :
    STm.replace (sigOld n m V K q D I H pm ⟨.alice o, aliceVerBlk o⟩ x)
        (sigNew n m V K q D I H pm ⟨.alice o, aliceVerBlk o⟩ x)
        (((t.bind ((SFl).T.subT ⟨.alice o,
            aliceVerBlk o⟩ x)).bind fun r =>
          .var ((SFl).emb r)).mapSig (sigMap n m V K q D I H)) =
      (((STm.replace (.fst .input) (pkT (spkT x.1)) t).bind
        ((SFl).T.subT ⟨.alice o,
            aliceVerBlk o⟩ x)).bind fun r =>
          .var ((SFl).emb r)).mapSig (sigMap n m V K q D I H) := by
  have h1 : sigOld n m V K q D I H pm ⟨.alice o, aliceVerBlk o⟩ x =
      ((((STm.fst STm.input : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
        (Fin ((SFl).T.D.pos ⟨.alice o,
            aliceVerBlk o⟩).val)).bind
          ((SFl).T.subT ⟨.alice o,
              aliceVerBlk o⟩ x)).bind fun r =>
            .var ((SFl).emb r)).mapSig (sigMap n m V K q D I H)) := by
    cases o <;> rfl
  have h2 : sigNew n m V K q D I H pm ⟨.alice o, aliceVerBlk o⟩ x =
      ((((pkT (spkT x.1) : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
        (Fin ((SFl).T.D.pos ⟨.alice o,
            aliceVerBlk o⟩).val)).bind
          ((SFl).T.subT ⟨.alice o,
              aliceVerBlk o⟩ x)).bind fun r =>
            .var ((SFl).emb r)).mapSig (sigMap n m V K q D I H)) := by
    cases o <;> rfl
  rw [h1, h2, STm.replace_mapSig _ (sigMap_inj n m V K q D I H),
    STm.replace_bind_var _ (sig_emb_injective n m V D pm)]
  unfold FlowDescT.subT
  rw [STm.replace_bind_var _ (sig_subT_injective n m V D pm _ x)]

/-- Alice's block 1 updates no cell other than its record. -/
theorem sig_upd_alice_other (o : Bool) (x : Fin n × Fin m) (r : CRef (SFl).cellsP)
    (hr : r ≠ sigRec n m V D pm ⟨.alice o, aliceVerBlk o⟩ x) :
    (signalSqR n m V K q D I H pm).upd ⟨.alice o, aliceVerBlk o⟩ x r = none := by
  obtain ⟨⟨c | t⟩ | t, y⟩ := r
  · have hne : ¬ (⟨.inl c, y⟩ : CRef (SFl).T.cellsT) =
        (SFl).T.cellB (SRole.alice o) x (aliceVerBlk o) := fun h =>
      hr (congrArg (SFl).emb h)
    simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescT.toSqST, ↓reduceIte, hne, Option.map_eq_none_iff]
    unfold FlowDescT.insUpd FlowDescT.insAt
    cases o <;> rfl
  · simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescT.toSqST, Option.map_eq_none_iff]
    have hne : ¬ (⟨.inr t, y⟩ : CRef (SFl).T.cellsT) =
        (SFl).T.cellB (SRole.alice o) x (aliceVerBlk o) := fun h =>
      Sum.inr_ne_inl (congrArg Sigma.fst h)
    simp only [hne, ↓reduceIte]
    unfold FlowDescT.insUpd FlowDescT.insAt
    cases o <;> rfl
  · simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescP.phUpd, Option.map_eq_none_iff]
    cases o <;> rfl

/-- The output of Alice's block 1 with Bob's signed prekey for the first component of the input
is clean at the spot of every pair. -/
theorem sig_alice_out_gdhTyRO (i : Fin n) (o : Bool) (x : Fin n × Fin m) :
    (STm.replace (.fst .input) (pkT (spkT x.1))
      ((SFl).T.D.blkAt ⟨.alice o,
          aliceVerBlk o⟩ x).out).gdhTyRO sigIsRO (sigGdhF n m V D i)
        (fun _ => .clean) = some .clean := by
  obtain ⟨i', j⟩ := x
  rcases eq_or_ne i' i with rfl | hi
  · cases o <;> simp [FlowDesc.blkAt, STm.replace, aliceBlk, aliceVerBlk, verT, pkT, sgBT, dhT,
      ikAT, ikBT, ephT, skAT, x3dhT, spkT, STm.gdhTyRO, GdhSpot.own, sigGdhF, STm.isName,
      GdhTy.mkPr]
  · cases o <;> simp [FlowDesc.blkAt, STm.replace, aliceBlk, aliceVerBlk, verT, pkT, sgBT, dhT,
      ikAT, ikBT, ephT, skAT, x3dhT, spkT, STm.gdhTyRO, GdhSpot.own, sigGdhF, STm.isName,
      GdhTy.mkPr, hi]

/-- **Alice's record of block 1 with Bob's signed prekey.** The record of Alice's block 1 with
`pk(spk[i])` for the first component of the input is clean at the spot of every pair: its
Diffie-Hellman value `dhE(pk(spk[i]), ikA[i])` is the value `g^(ab)` of the spot, which occurs only
in the label of the `x3dh` site. -/
theorem sig_alice_keep_gdhTyRO (i : Fin n) (o : Bool) (x : Fin n × Fin m)
    (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) _)
    (ht : (SFl).T.keepAt ⟨.alice o,
        aliceVerBlk o⟩ x = some t) :
    (STm.replace (.fst .input) (pkT (spkT x.1)) t).gdhTyRO sigIsRO (sigGdhF n m V D i)
      (fun _ => .clean) = some .clean := by
  obtain ⟨i', j⟩ := x
  rcases eq_or_ne i' i with rfl | hi
  · cases o <;> cases ht <;> simp [STm.replace, aliceVerBlk, pkT, dhT, ikAT, ikBT, ephT, skAT,
      x3dhT, spkT, STm.gdhTyRO, GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB,
      GdhTy.mkPr]
  · cases o <;> cases ht <;> simp [STm.replace, aliceVerBlk, pkT, dhT, ikAT, ikBT, ephT, skAT,
      x3dhT, spkT, STm.gdhTyRO, GdhSpot.own, sigGdhF, sigIsRO, sigHexp, STm.isName, STm.isExpB,
      GdhTy.mkPr, hi]

/-- The instances of Signal: Alice's block 1, at which the rewrite reads Bob's signed prekey, and
the others, at which it is the identity. -/
theorem sigOld_cases (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigOld n m V K q D I H pm a x = .input ∧ sigNew n m V K q D I H pm a x = .input ∧
      ∀ o, a ≠ ⟨.alice o, aliceVerBlk o⟩) ∨ ∃ o, a = ⟨.alice o, aliceVerBlk o⟩ := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _
  · by_cases hb : b.val = 1
    · exact Or.inr ⟨o, by rw [show b = aliceVerBlk o from Fin.ext hb]⟩
    · refine Or.inl ⟨by simp [sigOld, hb], by simp [sigNew, hb], fun o' h => ?_⟩
      cases h
      exact hb rfl
  · exact Or.inl ⟨rfl, rfl, fun o' h => by cases h⟩
  · exact Or.inl ⟨rfl, rfl, fun o' h => by cases h⟩

/-- **The pre-typing of Signal's rewritten cut at the spot of pair `i`.** In the cut of Signal at
the leak's block of phase 1, with Alice's copy of Bob's signed prekey rewritten to `pk(spk[i])`,
the exponent names `ikA[i]`, `spk[i]` occur only in public keys, in Diffie-Hellman values and in
the arguments of the key derivations: the conditions are pre-typed and the outputs and updates are
clean. -/
theorem signalRepl_gdhSepRO (cap : ℕ) (i : Fin n) :
    (signalRepl n m V K q D I H pm).GdhSepRO (sigRO n m V K q D I H cap)
      (sigGdh n m V K q D I H i) := by
  have hemb : ∀ t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
      (CRef (SFl).T.cellsT),
      (t.bind fun r => .var ((SFl).emb r)).gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) =
        t.gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) := fun t =>
    STm.gdhTyRO_bind_var _ _ _ _ t
  have hsub : ∀ (a : (sActs n m).Act) (x : Fin n × Fin m)
      (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
        (Fin ((SFl).T.D.pos a).val)),
      (t.bind ((SFl).T.subT a x)).gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) =
        t.gdhTyRO sigIsRO (sigGdhF n m V D i) (fun _ => .clean) := fun a x t => by
    unfold FlowDescT.subT
    exact STm.gdhTyRO_bind_var _ _ _ _ t
  have hblk := fun (a : (sActs n m).Act) (x : Fin n × Fin m)
      (hp : (SFl).phaseAt a x = false) =>
    (SFl).toSqSP_gdhTyRO_of_blk sigIsRO (sigGdhF n m V D i) a x
      (sig_guard_gdhTyRO n m V D pm i a x) (fun tb k h => sig_get_gdhTyRO n m V D pm i a x tb k h)
      (sig_out_gdhTyRO n m V D pm i a x hp) (by rw [sig_onFail]; intro t ht; cases ht)
  refine ⟨fun r => ⟨rfl, rfl⟩, fun b j y => ?_, ?_, ?_, ?_⟩
  · exact GdhSpot.own_eq_false_of_ne _ _ _ Sum.inr_ne_inl Sum.inr_ne_inl
  · intro a x
    change ∃ τ, (bif sigPh n m V D pm a x then STm.bool false
      else (signalSqR n m V K q D I H pm).cond a x).gdhTyRO _ _ _ = some τ
    cases hp : sigPh n m V D pm a x
    · rw [Bool.cond_false, show (signalSqR n m V K q D I H pm).cond a x =
        ((SFl).toSqSP.cond a x).mapSig (sigMap n m V K q D I H) from rfl, sigMap_gdhTyRO]
      exact (hblk a x hp).1
    · exact ⟨.clean, rfl⟩
  · intro a x
    change (STm.replace (sigOld n m V K q D I H pm a x) (sigNew n m V K q D I H pm a x)
      (bif sigPh n m V D pm a x then STm.bool false
        else (signalSqR n m V K q D I H pm).out a x)).gdhTyRO _ _ _ = some .clean
    rcases sigOld_cases n m V K q D I H pm a x with ⟨h1, h2, -⟩ | ⟨o, rfl⟩
    · rw [h1, h2, STm.replace_self]
      cases hp : sigPh n m V D pm a x
      · rw [Bool.cond_false, show (signalSqR n m V K q D I H pm).out a x =
          ((SFl).toSqSP.out a x).mapSig (sigMap n m V K q D I H) from rfl, sigMap_gdhTyRO]
        exact (hblk a x hp).2
      · rfl
    · rw [show sigPh n m V D pm ⟨.alice o, aliceVerBlk o⟩ x = false from rfl, Bool.cond_false,
        show (signalSqR n m V K q D I H pm).out ⟨.alice o, aliceVerBlk o⟩ x =
          (((((SFl).T.D.blkAt ⟨.alice o,
              aliceVerBlk o⟩ x).out.bind
            ((SFl).T.subT ⟨.alice o,
                aliceVerBlk o⟩ x)).bind fun r =>
              .var ((SFl).emb r)).mapSig (sigMap n m V K q D I H)) from rfl,
        sig_replace_alice, sigMap_gdhTyRO, hemb, hsub]
      exact sig_alice_out_gdhTyRO n m V D pm i o x
  · intro a x r u hu
    change Option.map (STm.replace (sigOld n m V K q D I H pm a x) (sigNew n m V K q D I H pm a x))
      (bif sigPh n m V D pm a x then none else (signalSqR n m V K q D I H pm).upd a x r) = some u at hu
    rcases sigOld_cases n m V K q D I H pm a x with ⟨h1, h2, ha⟩ | ⟨o, rfl⟩
    · rw [h1, h2] at hu
      cases hp : sigPh n m V D pm a x
      · rw [hp, Bool.cond_false] at hu
        obtain ⟨u₁, hu₁, rfl⟩ := Option.map_eq_some_iff.mp hu
        rw [STm.replace_self]
        obtain ⟨u₂, hu₂, rfl⟩ := Option.map_eq_some_iff.mp hu₁
        rw [sigMap_gdhTyRO]
        rcases (SFl).toSqSP_gdhTyRO_upd_of_blk sigIsRO (sigGdhF n m V D i) a x
            (fun tb k v h => sig_ins_gdhTyRO n m V D pm i a x tb k v h) r u₂ hu₂ with
          ⟨-, rfl⟩ | hc
        · rw [hemb]
          exact (SFl).recTm_gdhTyRO sigIsRO (sigGdhF n m V D i) a x
            (fun tb k h => sig_get_gdhTyRO n m V D pm i a x tb k h)
            (fun t ht => sig_keep_gdhTyRO n m V D pm i a x ha t ht)
        · exact hc
      · rw [hp] at hu
        cases hu
    · rw [show sigPh n m V D pm ⟨.alice o, aliceVerBlk o⟩ x = false from rfl, Bool.cond_false] at hu
      by_cases hr : r = sigRec n m V D pm ⟨.alice o, aliceVerBlk o⟩ x
      · subst hr
        rw [sig_upd_rec_eq] at hu
        simp only [Option.map_some, Option.some.injEq] at hu
        subst hu
        obtain ⟨t, ht⟩ : ∃ t,
            (SFl).T.keepAt ⟨.alice o,
            aliceVerBlk o⟩ x = some t := by
          cases o <;> exact ⟨_, rfl⟩
        have hrec : (SFl).T.recTm ⟨.alice o,
            aliceVerBlk o⟩ x =
            t.bind ((SFl).T.subT ⟨.alice o,
                aliceVerBlk o⟩ x) := by
          unfold FlowDescT.recTm
          rw [show (SFl).T.getAt ⟨.alice o,
              aliceVerBlk o⟩ x = none by cases o <;> rfl, ht]
          rfl
        rw [hrec, sig_replace_alice, sigMap_gdhTyRO, hemb, hsub]
        exact sig_alice_keep_gdhTyRO n m V D pm i o x t ht
      · rw [sig_upd_alice_other n m V K q D I H pm o x r hr] at hu
        cases hu

/-- **The position condition of pair `i` at Signal's rewritten cut at the random oracle.** -/
theorem signalReplRO_gdhSep (cap : ℕ) (i : Fin n) :
    (signalReplRO n m V K q D I H pm cap).GdhSep (sigGdh n m V K q D I H i)
      (SFl).cellsP.roTbl :=
  SqProtoS.gdhSep_withRO _ _ _ (signalRepl_gdhSepRO n m V K q D I H pm cap i)

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions (GapDHDef)
open SignalFlow SignalRO

/-! ## The group hypotheses of the rule -/

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))
  (pm : SPay n (G ⊕ L))

/-- The encoding of group elements as data of Signal at a group, and their decoding. -/
def sigEnc : GdhEnc (roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
    (grpH (fun _ x => x) dh ekey prf aux)) G := ⟨Sum.inl, grpOf⟩

/-- **The group hypotheses of the gap Diffie-Hellman rule at Signal.** At the group instance, with
`dh s y = cdh s (g^y)` and `dh (g^x) y = dh (g^y) x`, the public key of the exponent `x` is the
encoding of `g^x`, each Diffie-Hellman value `h(m, y)` is the encoding of `cdh (dec m) (g^y)`,
and `h(g^y, x)` is the encoding of `cdh (g^x) (g^y)`. -/
theorem sig_gdh_hyps (Gd : GapDHDef G) (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y))
    (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x) :
    (∀ x : V, (roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
        (grpH (fun _ x => x) dh ekey prf aux)).fn SFn.pk (.name (.inl SSym.ikA) x) =
        .dat ((sigEnc n m V K q gpow dh ekey prf aux).enc (gpow x))) ∧
    (∀ y : V, (roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
        (grpH (fun _ x => x) dh ekey prf aux)).fn SFn.pk (.name (.inl SSym.spk) y) =
        .dat ((sigEnc n m V K q gpow dh ekey prf aux).enc (gpow y))) ∧
    (∀ h, sigHexp h = true → ∀ (m' : SqMsg (roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
        (grpH (fun _ x => x) dh ekey prf aux))) (y : V),
      (roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
        (grpH (fun _ x => x) dh ekey prf aux)).hash h m' (.name (.inl SSym.spk) y) =
        .dat ((sigEnc n m V K q gpow dh ekey prf aux).enc
          (Gd.cdh ((sigEnc n m V K q gpow dh ekey prf aux).dec m') (gpow y)))) ∧
    (∀ h, sigHexp h = true → ∀ x y : V,
      (roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
        (grpH (fun _ x => x) dh ekey prf aux)).hash h
        ((roFun n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
          (grpH (fun _ x => x) dh ekey prf aux)).fn SFn.pk (.name (.inl SSym.spk) y))
        (.name (.inl SSym.ikA) x) =
        .dat ((sigEnc n m V K q gpow dh ekey prf aux).enc (Gd.cdh (gpow x) (gpow y)))) ∧
    Function.Injective (sigEnc n m V K q gpow dh ekey prf aux).enc := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun h hh m' y => ?_, fun h hh x y => ?_, Sum.inl_injective⟩
  · cases h <;> simp [sigHexp] at hh <;> simp [grpH, sigEnc, hcdh]
  · cases h <;> simp [sigHexp] at hh <;> simp [grpH, grpI, grpOf, sigEnc, ← hcdh, hdh]

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

/-! ## Weakening at the reachable histories without an earlier violation -/

section Weaken

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {M : Type}

/-- An entry older than `x` is an entry of the history. -/
theorem mem_of_mem_histBefore {h : Hist A M} {x y : Entry A M} (hy : y ∈ histBefore h x) :
    y ∈ h := by
  unfold histBefore at hy
  exact (List.dropWhile_suffix _).subset (List.mem_of_mem_tail hy)

/-- In a history without repeated entries, the history before an entry `y` older than `x` is the
history before `y` in the history before `x`. -/
theorem histBefore_histBefore {h : Hist A M} (hnd : h.Nodup) {x y : Entry A M}
    (hy : y ∈ histBefore h x) : histBefore h y = histBefore (histBefore h x) y := by
  induction h with
  | nil => simp [histBefore] at hy
  | cons z h ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxz : x = z
    · subst hxz
      rw [histBefore_cons_self] at hy ⊢
      exact histBefore_cons_of_ne h fun hyx => hnd.1 (hyx ▸ hy)
    · rw [histBefore_cons_of_ne h hxz] at hy ⊢
      rw [histBefore_cons_of_ne h fun hyz : y = z => hnd.1 (by
        rw [← hyz]; exact mem_of_mem_histBefore hy)]
      exact ih hnd.2 hy

/-- The instances of a reachable history are pairwise distinct. -/
theorem SqProtoS.Reach.nodup {P : SqProtoS N F A C} {ν : NameVal N} {h : SqHist F A}
    (hR : P.Reach ν h) : (h.map Entry.key).Nodup := by
  induction hR with
  | nil => exact List.nodup_nil
  | step e _ ih => exact SqProtoS.nodup_stepKS P ν _ e ih

open Classical in
/-- **Weakening at the reachable histories without an earlier violation.** If `φ` holds in `P`
with error `δ` and implies `ψ` at every entry `x` whose history `x :: pre` is reachable and
satisfies `φ` at each of its entries, then `ψ` holds with error `δ`. -/
theorem SqHoldsHS.weaken_hist {P : SqProtoS N F A C}
    {φ ψ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ : SqBound F A}
    (h : SqHoldsHS P φ δ)
    (hφ : ∀ ν pre x, P.Reach ν (x :: pre) →
      (∀ y ∈ x :: pre, φ ν (histBefore (x :: pre) y) y = true) → ψ ν pre x = true) :
    SqHoldsHS P ψ δ := by
  set χ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool :=
    fun ν pre x => decide (P.Reach ν (x :: pre)) with hχ
  have hR : SqHoldsHS P χ fun ζ Z => ∑ j ∈ (∅ : Finset Unit), δ ζ Z :=
    (SqHoldsHS.forall (P := P) ∅ (φ := fun _ => φ) (δ := fun _ => δ) (by simp)).weaken_reach
      fun ν pre x hr _ => by simp [hχ, hr]
  intro ζ Z
  have hle := (prBad_mono P.sysS (bad := fun c => locBadH ψ ((P.absS c).1, (P.absS c).2.1))
    (bad' := fun c => locBadH φ ((P.absS c).1, (P.absS c).2.1) ||
      locBadH χ ((P.absS c).1, (P.absS c).2.1)) ?_ Z).trans
    (prBad_or_le P.sysS _ _ Z)
  · simpa using hle.trans (add_le_add (h ζ Z) (hR ζ Z))
  · intro c
    generalize P.absS c = st
    rintro hb
    rcases st with ⟨_ | ν, H, w⟩
    · simp [locBadH] at hb
    · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.or_eq_true] at hb ⊢
      obtain ⟨x, hx, hψ⟩ := hb
      by_cases hr : P.Reach ν H
      · have hnd : H.Nodup := hr.nodup.of_map _
        have key : ∀ y ∈ x :: histBefore H x, y ∈ H ∧
            histBefore (x :: histBefore H x) y = histBefore H y := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            exact ⟨hx, histBefore_cons_self _ _⟩
          · have hy' : y ∈ histBefore H x := (List.mem_cons.mp hy).resolve_left hyx
            exact ⟨mem_of_mem_histBefore hy', by
              rw [histBefore_cons_of_ne _ hyx, histBefore_histBefore hnd hy']⟩
        by_cases hex : ∃ y ∈ H, φ ν (histBefore H y) y = false
        · exact Or.inl hex
        · have hall : ∀ y ∈ x :: histBefore H x,
              φ ν (histBefore (x :: histBefore H x) y) y = true := by
            intro y hy
            obtain ⟨hyH, he⟩ := key y hy
            rw [he]
            cases hφy : φ ν (histBefore H y) y
            · exact absurd ⟨y, hyH, hφy⟩ hex
            · rfl
          rw [hφ ν _ x (hr.cons_histBefore x hx) hall] at hψ
          exact absurd hψ.symm Bool.false_ne_true
      · cases H with
        | nil => simp at hx
        | cons z H' => exact Or.inr ⟨z, List.mem_cons_self .., by simp [hχ, hr]⟩

end Weaken

end CatCrypt.Crypto.SquirrelLogic

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open SignalFlow SignalRO

/-! ## The gap Diffie-Hellman condition at the spot of every pair -/

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))
  (pm : SPay n (G ⊕ L))

/-- The hash queries of the adversary among the instances of Signal at the oracle. -/
def sigAdv : (a : ((sActs n m).withRO q).Act) → ((sActs n m).withRO q).Ix a → Bool :=
  fun a _ => a matches .inr _

/-- The first Diffie-Hellman value `DH1` of a key `⟨tag, ⟨⟨DH1, rest⟩, DH3⟩⟩` of the `x3dh`
site. -/
def sigSel {N : NameSig} {F : FunSig N} (inp : SqMsg F) : SqMsg F := inp.snd.fst.fst

/-- Signal's rewritten cut at the oracle at the group instance. -/
local notation "GRO" => signalReplRO n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
  (grpH (fun _ x => x) dh ekey prf aux) pm

/-- The spot of pair `i` at the group instance. -/
local notation "GSp" => sigGdh n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
  (grpH (fun _ x => x) dh ekey prf aux)

/-- **The gap Diffie-Hellman condition at Signal's rewritten cut.** At the group instance, with
uniform exponents `V`, `dh s y = cdh s (g^y)`, `dh (g^x) y = dh (g^y) x` and `cdh · (g^y)`
injective, no hash query, executed or not, has the value `g^(ab) = dhE(pk(spk[i]), ikA[i])` of a
pair `i` as its first Diffie-Hellman component, except with the sum over the pairs of the gap
Diffie-Hellman advantage of `gdhRedS` at the spot of the pair. -/
theorem signalReplRO_cdh (cap : ℕ) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (GRO cap)
      (fun ν pre x => decide (∀ i ∈ (Finset.univ : Finset (Fin n)),
        (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν pre x = true))
      fun _ Z => ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
        (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) := by
  obtain ⟨hga, hgb, hB, hA, henc⟩ := sig_gdh_hyps n m V K q gpow dh ekey prf aux Gd hcdh hdh
  have hi : ∀ i, SqHoldsHS (GRO cap)
      ((GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false)) fun _ Z =>
        GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i) (sigEnc n m V K q gpow dh ekey prf aux)
          (sigAdv n m q) sigSel Z) := fun i =>
    gdh_ruleS _ _ _ (signalReplRO_gdhSep n m V K q _ _ _ pm cap i) Gd _ (Equiv.refl V)
      (Equiv.refl V) priv gpow hkey hga hgb hB hA henc hinj _ _ _
  convert SqHoldsHS.forall Finset.univ fun i (_ : i ∈ Finset.univ) => hi i

/-- The rewritten cut of Signal before the oracle at the group instance. -/
local notation "GP" => SqProtoS.replaceOut (SqProtoS.cut (signalSqR n m V K q (G ⊕ L)
  (grpI (fun _ x => x) gpow) (grpH (fun _ x => x) dh ekey prf aux) pm) (sigPh n m V (G ⊕ L) pm))
  (sigOld n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow) (grpH (fun _ x => x) dh ekey prf aux) pm)
  (sigNew n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow) (grpH (fun _ x => x) dh ekey prf aux) pm)

/-- The oracle of Signal at the group instance. -/
local notation "GRd" => sigRO n m V K q (G ⊕ L) (grpI (fun _ x => x) gpow)
  (grpH (fun _ x => x) dh ekey prf aux)

/-- **The revealing inputs of Signal's rewritten cut.** After a reachable history of
`signalReplRO` in which no hash query has the value `g^(ab)` of a pair as its first
Diffie-Hellman component, an input of a hash query that is the key of an entry of the symbolic
table with a secret value (`revealFml` false) has the value `g^(ab)` of some pair as its first
Diffie-Hellman component. -/
def SigRevealDH (cap : ℕ) : Prop :=
  ∀ ν pre, (GRO cap).Reach ν pre →
    (∀ y ∈ pre, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel (fun _ => false) ν
      (histBefore pre y) y = true) →
    ∀ (k : Fin q) inp ex out,
      (GP).revealFml (GRd cap) (sigSec n m K) ν pre ⟨.inr (), k, inp, ex, out⟩ = false →
      ∃ i, sigSel inp = (GSp i).dhVal ν

/-- **No hash query of Signal's rewritten cut reveals a secret answer** (`revealFml`), except
with the sum over the pairs of the gap Diffie-Hellman advantage of `gdhRedS`, when the revealing
inputs after a history without violation are those of `SigRevealDH`: a hash query at such an
input has the value `g^(ab)` of a pair as its first Diffie-Hellman component, which
`signalReplRO_cdh` bounds. -/
theorem signalReplRO_reveal (cap : ℕ) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s')
    (hT : SigRevealDH n m V K q gpow dh ekey prf aux pm cap) :
    SqHoldsHS (GRO cap) ((GP).revealFml (GRd cap) (sigSec n m K))
      fun _ Z => ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
        (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) := by
  refine (signalReplRO_cdh n m V K q gpow dh ekey prf aux pm cap Gd priv hkey hcdh hdh
    hinj).weaken_hist fun ν pre x hR hall => ?_
  obtain ⟨a | u, k, inp, ex, out⟩ := x
  · simp [SqProtoS.revealFml]
  · cases u
    have hx := hall _ List.mem_cons_self
    rw [histBefore_cons_self] at hx
    have hnd := hR.nodup
    have hpre : ∀ y ∈ pre, ∀ i, (GRO cap).cdhFml (GSp i) (sigAdv n m q) sigSel
        (fun _ => false) ν (histBefore pre y) y = true := by
      intro y hy i
      have hyx : y ≠ ⟨.inr (), k, inp, ex, out⟩ := fun h => by
        rw [List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.mpr ⟨y, hy, by rw [h]⟩)
      have hy' := hall y (List.mem_cons_of_mem _ hy)
      rw [histBefore_cons_of_ne _ hyx] at hy'
      exact of_decide_eq_true hy' i (Finset.mem_univ i)
    cases hrev : (GP).revealFml (GRd cap) (sigSec n m K) ν pre ⟨.inr (), k, inp, ex, out⟩
    · obtain ⟨i, hi⟩ := hT ν pre (hR.cons_inv _ pre rfl).1 hpre k inp ex out hrev
      have hc := of_decide_eq_true hx i (Finset.mem_univ i)
      simp [SqProtoS.cdhFml, sigAdv, hi] at hc
    · rfl

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

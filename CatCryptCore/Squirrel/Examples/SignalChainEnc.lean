/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalChain
public import CatCryptCore.Squirrel.Examples.SignalIntCtxt
public import CatCryptCore.Squirrel.State.IntCtxtTrace
public import CatCryptCore.Squirrel.Examples.SignalAuthCorr

/-!
# The record of the INT-CTXT oracle at Signal's sending blocks

Every ciphertext in the record of the INT-CTXT oracle of a message-key site, along a reachable
history of Signal's rewritten cut at the oracle, is the ciphertext of an executed sending block
(Alice's blocks 2, 3, 5 or Bob's block 5) whose message key is the name of the key symbol under
the index of the record (`sig_rec_ic`).

The record grows only at an executed instance whose output asks an encryption query
(`SqProtoS.recRo_cons_of_not_exec`, `SqProtoS.recRo_cons_of_encFree`). The terms of Signal other
than the outputs of the sending blocks have no encryption, and the threading of the sites keeps
them so (`SqProtoS.encFree_withRO_inl`, `SqProtoS.encFree_withRO_inr`). At a sending block, the
pair added to the record is the ciphertext of the output under the real value of the message
key, a name of the key symbol (`SqProtoS.recRo_cons_send`).

## Main results

* `SignalAuth.sigEncMk` — the message key of the output of a sending block.
* `SqProtoS.recRo_cons_of_not_exec` — an instance that the replay does not execute keeps the
  record.
* `SqProtoS.encFree_withRO_inl`, `SqProtoS.encFree_withRO_inr` — the instances at the oracle of
  instances without encryption, and the hash queries, have no encryption.
* `SqProtoS.recRo_cons_send` — the pair added by a sending instance is its ciphertext under the
  real value of its message key.
* `SignalAuth.sig_repl_cond_encFree`, `SignalAuth.sig_repl_out_encFree`,
  `SignalAuth.sig_repl_upd_encFree`, `SignalAuth.sig_send_out` — the terms of the rewritten cut.
* `SignalAuth.sig_rec_ic` — the record holds only ciphertexts of executed sending blocks under
  their message keys.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

namespace SymMsg

variable {D : Type}

/-- A symbolic message with the index `y` of the key symbol `k` is the symbolic name `k[y]`. -/
theorem eq_name_of_keyIdx {k : N.Sym} {m : SymMsg N D} {y : N.Idx k}
    (h : keyIdx k m = some y) : m = .name k (.inr y) := by
  rcases m with ⟨s, v | v⟩ | _ | _ | _ | _ <;> simp only [keyIdx, reduceCtorEq] at h
  by_cases hs : s = k
  · subst hs
    simp only [dite_true, Option.some.injEq] at h
    rw [h]
  · simp [hs] at h

end SymMsg

namespace STm

variable {V : Type} [DecidableEq F.Hs]

/-- A term without hash subterms has no encryption of the spot. -/
theorem encFree_of_hashSubs_nil (a : AdSpot N F) (t : STm N F V) (ht : t.hashSubs = []) :
    t.encFree a = true := by
  induction t <;> simp_all [hashSubs, encFree]

/-- Replacing a subterm by a term without encryption of the spot keeps a term without one. -/
theorem encFree_replace (a : AdSpot N F) (old new : STm N F V) (hnew : new.encFree a = true) :
    ∀ t : STm N F V, t.encFree a = true → (replace old new t).encFree a = true := by
  intro t
  induction t <;> intro ht <;> simp only [replace] <;> split_ifs <;> simp_all [encFree]

end STm

namespace SqProtoS

/-- A term lifted to the cells with the table has an encryption of the spot exactly when the
term has one. -/
theorem encFree_liftC [DecidableEq F.Hs] (a : AdSpot N F) (t : STm N F (CRef C)) :
    (liftC t).encFree a = t.encFree a := by
  unfold liftC
  induction t <;> simp_all [STm.bind, STm.encFree]

/-- A term lifted to the cells with the table has an encryption or a decryption of the spot
exactly when the term has one. -/
theorem adFree_liftC [DecidableEq F.Hs] (a : AdSpot N F) (t : STm N F (CRef C)) :
    (liftC t).adFree a = t.adFree a := by
  unfold liftC
  induction t <;> simp_all [STm.bind, STm.adFree]

/-- An answer name of a site has no encryption and no decryption of the spot. -/
theorem adFree_siteAns [DecidableEq F.Hs] (d : ROSpot N F A q) (a : AdSpot N F) {V : Type}
    (x : ((b : A.Act) × A.Ix b) ⊕ Fin q) (j : ℕ) : (d.siteAns (V := V) x j).adFree a = true := by
  unfold ROSpot.siteAns
  split <;> rfl

/-- **No encryption through the updates.** When the updates of `(az, iz)` in `P` and the table
term before them have no encryption of the spot, the threaded updates and the final table term
have none. -/
theorem encFree_roUpds [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F)
    (htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F (CRef C.withTbl))).encFree a = true)
    (az : A.Act) (iz : A.Ix az) (hu : ∀ r u, P.upd az iz r = some u → u.encFree a = true) :
    ∀ (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)), st.2.encFree a = true →
      (∀ r t, (P.roUpds d az iz L st).1 r = some t → t.encFree a = true) ∧
      (P.roUpds d az iz L st).2.2.encFree a = true := by
  have hs : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨az, iz⟩) j).encFree a = true :=
    fun j => STm.encFree_of_adFree a _ (adFree_siteAns d a _ j)
  intro L
  induction L with
  | nil =>
    intro st hst
    exact ⟨fun r t ht => by simp [roUpds_nil] at ht, by simpa [roUpds_nil] using hst⟩
  | cons r rs ih =>
    intro st hst
    cases hur : P.upd az iz r with
    | none => simpa [roUpds_cons, hur] using ih st hst
    | some u =>
      obtain ⟨h1, h2⟩ := STm.encFree_roize d a _ hs htag (liftC u) st
        (by rw [encFree_liftC]; exact hu r u hur) hst
      obtain ⟨h3, h4⟩ := ih _ h2
      simp only [roUpds_cons, hur]
      refine ⟨fun r' t ht => ?_, h4⟩
      by_cases hr : r' = r
      · simp only [hr, ite_true, Option.some.injEq] at ht
        subst ht
        exact h1
      · simp only [hr, ite_false] at ht
        exact h3 r' t ht

/-- **No encryption in the thread of an instance.** When the condition and the updates of
`(az, iz)` in `P` have no encryption of the spot and the output keeps a table term without one,
the condition and the updates of `(az, iz)` in `P.withRO d` have none. -/
theorem encFree_withRO_thread [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F)
    (htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F (CRef C.withTbl))).encFree a = true)
    (az : A.Act) (iz : A.Ix az) (hc : (P.cond az iz).encFree a = true)
    (hot : ∀ st : ℕ × STm N F (CRef C.withTbl), st.2.encFree a = true →
      ((liftC (P.out az iz)).roize d (d.siteAns (.inl ⟨az, iz⟩)) st).2.2.encFree a = true)
    (hu : ∀ r u, P.upd az iz r = some u → u.encFree a = true) :
    ((P.withRO d).cond (.inl az) iz).encFree a = true ∧
      ∀ r u, (P.withRO d).upd (.inl az) iz r = some u → u.encFree a = true := by
  have hs : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨az, iz⟩) j).encFree a = true :=
    fun j => STm.encFree_of_adFree a _ (adFree_siteAns d a _ j)
  obtain ⟨c1, c2⟩ := STm.encFree_roize d a _ hs htag (liftC (P.cond az iz)) (0, .var C.roTbl)
    (by rw [encFree_liftC]; exact hc) rfl
  obtain ⟨u1, u2⟩ := encFree_roUpds P d a htag az iz hu (Finset.univ : Finset (CRef C)).toList
    ((liftC (P.out az iz)).roize d (d.siteAns (.inl ⟨az, iz⟩))
      ((liftC (P.cond az iz)).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).2).2
    (hot _ c2)
  refine ⟨c1, fun r u hr => ?_⟩
  rcases r with ⟨c | v, x⟩
  · exact u1 ⟨c, x⟩ u hr
  · obtain rfl : (P.roThread d az iz).2.2 = u := Option.some.inj hr
    exact u2

/-- **No encryption at an instance of `P` at the oracle.** When the condition, the output and the
updates of `(az, iz)` in `P` have no encryption of the spot, nor do those of `(az, iz)` in
`P.withRO d`. -/
theorem encFree_withRO_inl [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F)
    (htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F (CRef C.withTbl))).encFree a = true)
    (az : A.Act) (iz : A.Ix az) (hc : (P.cond az iz).encFree a = true)
    (ho : (P.out az iz).encFree a = true)
    (hu : ∀ r u, P.upd az iz r = some u → u.encFree a = true) :
    ((P.withRO d).cond (.inl az) iz).encFree a = true ∧
      ((P.withRO d).out (.inl az) iz).encFree a = true ∧
      ∀ r u, (P.withRO d).upd (.inl az) iz r = some u → u.encFree a = true := by
  have hs : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨az, iz⟩) j).encFree a = true :=
    fun j => STm.encFree_of_adFree a _ (adFree_siteAns d a _ j)
  have hoL : (liftC (P.out az iz)).encFree a = true := by rw [encFree_liftC]; exact ho
  obtain ⟨h1, h2⟩ := encFree_withRO_thread P d a htag az iz hc
    (fun st hst => (STm.encFree_roize d a _ hs htag _ st hoL hst).2) hu
  obtain ⟨-, c2⟩ := STm.encFree_roize d a _ hs htag (liftC (P.cond az iz)) (0, .var C.roTbl)
    (by rw [encFree_liftC]; exact hc) rfl
  exact ⟨h1, (STm.encFree_roize d a _ hs htag _ _ hoL c2).1, h2⟩

/-- **No encryption at a hash query.** The condition, the output and the updates of a hash query
of `P.withRO d` have no encryption of the spot. -/
theorem encFree_withRO_inr [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (u : Unit) (k : Fin q) :
    ((P.withRO d).cond (.inr u) k).encFree a = true ∧
      ((P.withRO d).out (.inr u) k).encFree a = true ∧
      ∀ r t, (P.withRO d).upd (.inr u) k r = some t → t.encFree a = true := by
  have hq : (roQuery (C := C) d k).encFree a = true :=
    STm.encFree_tblUpsert a d.cap _ _ _ rfl rfl
      (STm.encFree_of_adFree a _ (adFree_siteAns d a _ 0))
  refine ⟨rfl, STm.encFree_tblVal a _ _ _ hq rfl, fun r t ht => ?_⟩
  rcases r with ⟨c | v, x⟩
  · cases ht
  · obtain rfl : roQuery d k = t := Option.some.inj ht
    exact hq

/-- The conditions of `P.withRO d` have no encryption of the spot when those of `P` have none. -/
theorem encFree_withRO_cond [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F)
    (htag : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F (CRef C.withTbl))).encFree a = true)
    (hc : ∀ az iz, (P.cond az iz).encFree a = true) :
    ∀ b i, ((P.withRO d).cond b i).encFree a = true
  | .inl az, iz =>
    (STm.encFree_roize d a _ (fun j => STm.encFree_of_adFree a _ (adFree_siteAns d a _ j)) htag
      (liftC (P.cond az iz)) (0, .var C.roTbl) (by rw [encFree_liftC]; exact hc az iz) rfl).1
  | .inr _, _ => rfl

open Classical in
/-- **The record after an instance that the replay does not execute.** If the condition of the
instance of `x` in `P.withRO d` has no encryption of the spot and its replay at the symbolic store
does not execute it, the list of ciphertexts of the record after `x` is that before it. -/
theorem recRo_cons_of_not_exec [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (hP : P.AnsFree d) (hks : KSites d a mk)
    (ν : NameVal N) (x : Entry (A.withRO q) (SqMsg F)) (h : SqHist F (A.withRO q))
    (hc : ((P.withRO d).cond x.act x.ix).encFree a = true)
    (hx : (histExec h && (P.symProto d a ν).condVal (a.symVal ν) (P.symStoreK d a ν h) x.act x.ix
      (SymMsg.lift x.inp)) = false) :
    (P.recRo d a ν (x :: h)).1 = (P.recRo d a ν h).1 := by
  have key : ∃ r fl, runDet (icStep a.sch (ν a.k) fun _ => ())
      (P.stepO d a (a.hide ν) (h, P.symStoreK d a ν h) ⟨x.act, x.ix, x.inp⟩)
        ((P.recRo d a ν h).1, (P.recRo d a ν h).2) = some (r, ((P.recRo d a ν h).1, fl)) := by
    unfold stepO
    split
    · obtain ⟨fl₁, h₁⟩ := STm.runDet_evalO_encFree a (ν a.k) (a.symVal (a.hide ν))
        (SymMsg.lift x.inp) (P.symCell d (a.hide ν) (P.symStoreK d a ν h)) _ hc
        (P.recRo d a ν h).1 (P.recRo d a ν h).2
      simp only [runDet_bind, h₁, Option.bind_some]
      have hX : ((((P.withRO d).cond x.act x.ix).mapSig (SqSigMap.symbK a (ν a.k))).eval
          (a.symVal (a.hide ν)) (SymMsg.lift x.inp)
          (P.symCell d (a.hide ν) (P.symStoreK d a ν h))).isTrue =
          (P.symProto d a ν).condVal (a.symVal ν) (P.symStoreK d a ν h) x.act x.ix
            (SymMsg.lift x.inp) := by
        rw [symVal_hide, symCell_hide P d a mk hP hks ν]
        rfl
      simp only [hX, hx, Bool.false_eq_true, ↓reduceIte, runDet]
      exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨r, fl, hr⟩ := key
  rw [Prod.mk.eta] at hr
  simp [recRo, hr]

open Classical in
/-- **The record after a sending instance.** Let the condition of `(az, iz)` in `P` have no site
and no encryption of the spot, its updates no encryption, and its output be `enc(PT, MK)` or
`⟨PK, enc(PT, MK)⟩` with `PK` and `PT` without site, and `PK`, `PT` and `MK` without encryption
and decryption. Every entry of the record after an entry of `(az, iz)` is in the record before it
or is the ciphertext `enc(PT, k[y])` of the real value of `PT` under a name `k[y]` of the key
symbol, which is the real value of the message key read by the sites of `MK` on the table. -/
theorem recRo_cons_send [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (a : AdSpot N F) (mk : A.Act → ℕ → Bool) (labs : F.Hs → List LabShape)
    (hP : P.MkTyped d a mk labs) (htag : d.TagConst) (hks : KSites d a mk)
    (htagA : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F (CRef C.withTbl))).adFree a = true)
    (hro : d.isRO a.henc = false) (ν : NameVal N) (h : SqHist F (A.withRO q)) (az : A.Act)
    (iz : A.Ix az) (inp out : SqMsg F) (ex : Bool) (l : List (SqMsg F × SqMsg F))
    (hl : (P.withRO d).cellVal ν ((P.withRO d).storeOf ν h) C.roTbl = tblMsg l)
    (PK PT MK : STm N F (CRef C)) (pr : Bool) (hc : (P.cond az iz).siteFree d = true)
    (hcE : (P.cond az iz).encFree a = true)
    (hu : ∀ r u, P.upd az iz r = some u → u.encFree a = true)
    (ho : P.out az iz = bif pr then .pair PK (.hash a.henc PT MK) else .hash a.henc PT MK)
    (hPK : PK.siteFree d = true) (hPT : PT.siteFree d = true) (hPKa : PK.adFree a = true)
    (hPTa : PT.adFree a = true) (hMKa : MK.adFree a = true) :
    ∀ e ∈ (P.recRo d a ν (⟨.inl az, iz, inp, ex, out⟩ :: h)).1, e ∈ (P.recRo d a ν h).1 ∨
      ∃ y, ((liftC MK).roEval d (d.siteAns (.inl ⟨az, iz⟩)) ν inp
          ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (0, l)).1 = .name a.k (ν a.k y) ∧
        e = (y, F.hash a.henc ((liftC PT).eval ν inp
          ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h))) (.name a.k (ν a.k y))) := by
  have hsA : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨az, iz⟩) j).adFree a = true :=
    fun j => adFree_siteAns d a _ j
  have hsE : ∀ j, (d.siteAns (V := CRef C.withTbl) (.inl ⟨az, iz⟩) j).encFree a = true :=
    fun j => STm.encFree_of_adFree a _ (hsA j)
  have htagE : ∀ h, ((d.tag h).bind (Empty.elim : Empty → STm N F (CRef C.withTbl))).encFree a =
      true := fun h => STm.encFree_of_adFree a _ (htagA h)
  have hT0 : ∀ t : STm N F (CRef C), t.siteFree d = true → ∀ st,
      (liftC t).roize d (d.siteAns (.inl ⟨az, iz⟩)) st = (liftC t, st) := fun t ht st =>
    STm.roize_of_siteFree d _ _ (by rw [siteFree_liftC]; exact ht) st
  have hMK' : ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1.adFree a =
      true := (STm.adFree_roize d a _ hsA htagA (liftC MK) (0, .var C.roTbl)
        (by rw [adFree_liftC]; exact hMKa) rfl).1
  have hout : (P.withRO d).out (.inl az) iz = bif pr then
      .pair (liftC PK) (.hash a.henc (liftC PT)
        ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1)
      else .hash a.henc (liftC PT)
        ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1 := by
    change ((liftC (P.out az iz)).roize d (d.siteAns (.inl ⟨az, iz⟩))
      ((liftC (P.cond az iz)).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).2).1 = _
    rw [hT0 _ hc, ho]
    cases pr
    · simp only [Bool.cond_false, liftC_hash, STm.roize, hro, Bool.false_eq_true, ↓reduceIte,
        hT0 _ hPT]
    · simp only [Bool.cond_true, liftC_pair, liftC_hash, STm.roize, hro, Bool.false_eq_true,
        ↓reduceIte, hT0 _ hPT, hT0 _ hPK]
  have hot : ∀ st : ℕ × STm N F (CRef C.withTbl), st.2.encFree a = true →
      ((liftC (P.out az iz)).roize d (d.siteAns (.inl ⟨az, iz⟩)) st).2.2.encFree a = true := by
    intro st hst
    have ePT : (liftC PT).encFree a = true := by
      rw [encFree_liftC]; exact STm.encFree_of_adFree a _ hPTa
    have eMK : (liftC MK).encFree a = true := by
      rw [encFree_liftC]; exact STm.encFree_of_adFree a _ hMKa
    have ePK : (liftC PK).encFree a = true := by
      rw [encFree_liftC]; exact STm.encFree_of_adFree a _ hPKa
    rw [ho]
    cases pr
    · simp only [Bool.cond_false, liftC_hash, STm.roize, hro, Bool.false_eq_true, ↓reduceIte]
      exact (STm.encFree_roize d a _ hsE htagE _ _ eMK
        (STm.encFree_roize d a _ hsE htagE _ st ePT hst).2).2
    · simp only [Bool.cond_true, liftC_pair, liftC_hash, STm.roize, hro, Bool.false_eq_true,
        ↓reduceIte]
      exact (STm.encFree_roize d a _ hsE htagE _ _ eMK (STm.encFree_roize d a _ hsE htagE _ _
        ePT (STm.encFree_roize d a _ hsE htagE _ st ePK hst).2).2).2
  obtain ⟨hcW, huW⟩ := encFree_withRO_thread P d a htagE az iz hcE hot hu
  have hrec : ∀ e ∈ (P.recRo d a ν (⟨.inl az, iz, inp, ex, out⟩ :: h)).1,
      e ∈ (P.recRo d a ν h).1 ∨ ∃ y, SymMsg.keyIdx a.k (P.stepVal d a ν h
        ⟨.inl az, iz, inp, ex, out⟩
          ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1) = some y ∧
        e = (y, a.sch.enc (ν a.k y) () (SymMsg.lower (P.stepVal d a ν h
          ⟨.inl az, iz, inp, ex, out⟩ (liftC PT)))) := by
    cases pr
    · exact recRo_cons_enc P d a ν _ h _ _ hcW huW hout (by rw [adFree_liftC]; exact hPTa) hMK'
    · exact recRo_cons_pair_enc P d a ν _ h _ _ _ hcW huW hout
        (by rw [adFree_liftC]; exact hPKa) (by rw [adFree_liftC]; exact hPTa) hMK'
  obtain ⟨h1, h2⟩ := storeOf_symStoreK P d a mk labs hP htag hks ν h
  have hcv := cellVal_sim P d a mk hP.ansFree hks ν _ _ h1
  have hsv : ∀ t, P.stepVal d a ν h ⟨.inl az, iz, inp, ex, out⟩ t = STm.evalSym a ν inp
      ((P.symProto d a ν).cellVal (a.symVal ν) (P.symStoreK d a ν h)) t := by
    intro t
    simp only [stepVal, symCell_hide P d a mk hP.ansFree hks ν]
    rfl
  obtain ⟨l₀, hl₀, hinv⟩ := h2.2
  have hT : TblSim d a mk labs ν inp
      ((P.symProto d a ν).cellVal (a.symVal ν) (P.symStoreK d a ν h)) (.var C.roTbl) :=
    ⟨⟨l₀, hl₀, hinv⟩, rfl⟩
  have hocc : ∀ b j y, PT.occurs (d.ans b j) y = false ∧ MK.occurs (d.ans b j) y = false := by
    intro b j y
    have := hP.ansFree.out az iz b j y
    rw [ho] at this
    cases pr <;> simp_all [STm.occurs]
  obtain ⟨τ, nm, hty⟩ : ∃ τ nm, MK.mkTy d a mk labs az 0 = some (τ, nm) := by
    have ht := hP.typed az iz
    simp only [instMkTy, STm.mkTy_of_siteFree d a mk labs az _ hc 0, Option.bind_some,
      Bool.false_eq_true, ↓reduceIte, ho] at ht
    cases pr
    · simp only [Bool.cond_false, STm.mkTy, STm.mkTy_of_siteFree d a mk labs az _ hPT 0,
        Option.bind_some] at ht
      cases hm : MK.mkTy d a mk labs az 0 with
      | none => simp [hm] at ht
      | some r => exact ⟨r.1, r.2, rfl⟩
    · simp only [Bool.cond_true, STm.mkTy, STm.mkTy_of_siteFree d a mk labs az _ hPK 0,
        STm.mkTy_of_siteFree d a mk labs az _ hPT 0, Option.bind_some] at ht
      cases hm : MK.mkTy d a mk labs az 0 with
      | none => simp [hm] at ht
      | some r => exact ⟨r.1, r.2, rfl⟩
  obtain ⟨-, -, VM⟩ := roize_sim d a mk labs htag hks ν az iz inp _ h2.1 MK (0, .var C.roTbl)
    τ nm (occurs_key_eq_false hks MK fun b j y => (hocc b j y).2) hty hT
  have VP : ValSim a ν inp ((P.symProto d a ν).cellVal (a.symVal ν) (P.symStoreK d a ν h)) false
      (liftC PT) := by
    have := (roize_sim d a mk labs htag hks ν az iz inp _ h2.1 PT (0, .var C.roTbl) false 0
      (occurs_key_eq_false hks PT fun b j y => (hocc b j y).1)
      (STm.mkTy_of_siteFree d a mk labs az PT hPT 0) hT).2.2
    rwa [hT0 _ hPT] at this
  have hMKr : ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1.eval ν inp
      ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) =
      ((liftC MK).roEval d (d.siteAns (.inl ⟨az, iz⟩)) ν inp
        ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (0, l)).1 :=
    (STm.eval_roize d _ ν inp ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (liftC MK)
      (0, .var C.roTbl) l hl).1
  have hpt : SymMsg.lower (P.stepVal d a ν h ⟨.inl az, iz, inp, ex, out⟩ (liftC PT)) =
      (liftC PT).eval ν inp ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) := by
    rw [hsv, ← SymMsg.real_of_clean ν (VP.2.2 rfl), ← VP.1, hcv]
  intro e he
  rcases hrec e he with h0 | ⟨y, hy, rfl⟩
  · exact Or.inl h0
  · refine Or.inr ⟨y, ?_, ?_⟩
    · calc ((liftC MK).roEval d (d.siteAns (.inl ⟨az, iz⟩)) ν inp
            ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) (0, l)).1
          = ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1.eval ν inp
            ((P.withRO d).cellVal ν ((P.withRO d).storeOf ν h)) := hMKr.symm
        _ = SymMsg.real ν (STm.evalSym a ν inp
            ((P.symProto d a ν).cellVal (a.symVal ν) (P.symStoreK d a ν h))
            ((liftC MK).roize d (d.siteAns (.inl ⟨az, iz⟩)) (0, .var C.roTbl)).1) := by
          rw [hcv]; exact VM.1
        _ = SymMsg.real ν (.name a.k (.inr y)) := by rw [← hsv, SymMsg.eq_name_of_keyIdx hy]
        _ = .name a.k (ν a.k y) := rfl
    · rw [hpt]
      rfl

end SqProtoS

namespace Examples.SignalAuth

open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The flow of Signal at the syntactic interpretations. -/
local notation "SFl" => signalFlow n m V D (synI n m V D) (synH n m V D) pm

/-- The message key of the output of a sending block of Signal: `sigMsgKey1` at Alice's block 2,
`sigMsgKey2` at her block 3, `sigMsgKey4` at her block 5, `sigMsgKey3` at Bob's block 5. -/
def sigEncMk : (a : (sActs n m).Act) → Fin n × Fin m → SigTm n m V K q D I H pm
  | ⟨.alice o, b⟩, x =>
    if b.val = 2 then
      sigMsgKey1 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)
    else if b.val = 3 then
      sigMsgKey2 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)
    else if b.val = 5 then
      sigMsgKey4 n m V K q D I H pm (sigSK n m V K q D I H pm (.alice o) x) (sigD1A n m V K q D I H pm o x)
        (.hash SHs.dhD (.fst (.var (sigCell n m V D pm (.alice o) x ⟨4, by cases o <;> decide⟩)))
          (.fst (.snd (sigR1 n m V K q D I H pm (.alice o) x))))
        (.hash SHs.dhE (.fst (.var (sigCell n m V D pm (.alice o) x ⟨4, by cases o <;> decide⟩)))
          (sigEph n m V K q D I H pm o .ra2 x))
    else .bool false
  | ⟨.bob o, b⟩, x =>
    if b.val = 5 then
      sigMsgKey3 n m V K q D I H pm (sigSK n m V K q D I H pm (.bob o) x) (sigD1B n m V K q D I H pm o x)
        (.hash SHs.dhE (.snd (.snd (.snd (sigR1 n m V K q D I H pm (.bob o) x))))
          (sigEph n m V K q D I H pm o .rb1 x))
    else .bool false
  | ⟨.leak, _⟩, _ => .bool false

/-- The tags of Signal's oracle have no encryption and no decryption of the spot of a site. -/
theorem sig_tag_adFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (h : SHs) :
    (((sigRO n m V K q D I H cap).tag h).bind (Empty.elim : Empty →
      STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP.withTbl))).adFree
        (sigAd n m V K q D I H cap b' j') = true := by
  cases h with
  | kdf f => cases f <;> rfl
  | _ => rfl

/-- The conditions of Signal have no encryption of the spot of a site. -/
theorem sig_cond_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).cond a x).encFree (sigAd n m V K q D I H cap b' j') = true := by
  obtain ⟨i, jj⟩ := x
  obtain ⟨r, bl⟩ := a
  cases r with
  | alice o =>
    cases o
    · cases pm <;> fin_cases bl <;> rfl
    · by_cases hb : bl = aliceGetBlk true
      · subst hb
        exact STm.encFree_of_hashSubs_nil _ _ (sig_get_cond_hashSubs n m V K q D I H pm i jj)
      · cases pm <;> fin_cases bl <;> first | exact absurd rfl hb | rfl
  | bob o => cases pm <;> cases o <;> fin_cases bl <;> rfl
  | leak => fin_cases bl <;> rfl

/-- The outputs of Signal outside the sending blocks have no encryption of the spot of a site. -/
theorem sig_out_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (ha : sigEncBlk a.1 a.2.val = false) :
    ((signalSqR n m V K q D I H pm).out a x).encFree (sigAd n m V K q D I H cap b' j') = true := by
  obtain ⟨i, jj⟩ := x
  obtain ⟨r, bl⟩ := a
  cases r with
  | alice o => cases pm <;> cases o <;> fin_cases bl <;> first | rfl | exact absurd ha (by decide)
  | bob o => cases pm <;> cases o <;> fin_cases bl <;> first | rfl | exact absurd ha (by decide)
  | leak => fin_cases bl <;> rfl

/-- The updates of Signal have no encryption of the spot of a site. -/
theorem sig_upd_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (r : CRef (SFl).cellsP)
    (u : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (hu : (signalSqR n m V K q D I H pm).upd a x r = some u) :
    u.encFree (sigAd n m V K q D I H cap b' j') = true := by
  by_cases hr : r = sigRec n m V D pm a x
  · subst hr
    rw [sig_upd_rec_eq] at hu
    obtain rfl := Option.some.inj hu
    obtain ⟨i, jj⟩ := x
    obtain ⟨ro, bl⟩ := a
    cases ro with
    | alice o =>
      cases o
      · cases pm <;> fin_cases bl <;> rfl
      · by_cases hb : bl = aliceGetBlk true
        · subst hb
          exact STm.encFree_of_hashSubs_nil _ _ (sig_get_rec_hashSubs n m V K q D I H pm i jj)
        · cases pm <;> fin_cases bl <;> first | exact absurd rfl hb | rfl
    | bob o => cases pm <;> cases o <;> fin_cases bl <;> rfl
    | leak => fin_cases bl <;> rfl
  · obtain ⟨⟨c | t⟩ | t, y⟩ := r
    · exact absurd (sig_upd_rec_cell n m V K q D I H pm a x c y u hu) hr
    · have hne : ¬ (⟨.inr t, y⟩ : CRef (SFl).T.cellsT) = (SFl).T.cellB a.1 x a.2 := fun h =>
        Sum.inr_ne_inl (congrArg Sigma.fst h)
      simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
        FlowDescT.toSqST, ↓reduceIte, hne] at hu
      unfold FlowDescT.insUpd FlowDescT.insAt at hu
      obtain ⟨r, bl⟩ := a
      cases r with
      | alice o => simp at hu
      | leak => simp at hu
      | bob o =>
        cases o
        · simp at hu
        · by_cases hb : bl.val = 0
          · obtain ⟨⟩ := t
            obtain ⟨⟩ := y
            simp only [hb, ↓reduceIte, FlowDescT.cellT, Option.map_some, Option.some.injEq] at hu
            obtain ⟨_, rfl, rfl⟩ := hu
            simp [STm.encFree, STm.mapSig, STm.bind, STm.tblIns, pkT, ikBT, opkT, sigMap,
              FlowDescP.emb]
          · simp [hb] at hu
    · simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
        FlowDescP.phUpd] at hu
      split_ifs at hu
      · simp only [Option.map_some, Option.some.injEq] at hu
        subst hu
        rfl
      · simp at hu

/-- The replacement of Signal has no encryption of the spot of a site. -/
theorem sigNew_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) :
    (sigNew n m V K q D I H pm a x).encFree (sigAd n m V K q D I H cap b' j') = true := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigNew] <;> (try split) <;> rfl

/-- The conditions of the rewritten cut have no encryption of the spot of a site. -/
theorem sig_repl_cond_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K)
    (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ((signalRepl n m V K q D I H pm).cond a x).encFree (sigAd n m V K q D I H cap b' j') = true := by
  rw [sigRepl_cond]
  cases sigPh n m V D pm a x
  · exact sig_cond_encFree n m V K q D I H pm cap b' j' a x
  · rfl

/-- The outputs of the rewritten cut outside the sending blocks have no encryption of the spot of
a site. -/
theorem sig_repl_out_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K)
    (a : (sActs n m).Act) (x : Fin n × Fin m) (ha : sigEncBlk a.1 a.2.val = false) :
    ((signalRepl n m V K q D I H pm).out a x).encFree (sigAd n m V K q D I H cap b' j') = true := by
  rw [sigRepl_out]
  refine STm.encFree_replace _ _ _ (sigNew_encFree n m V K q D I H pm cap b' j' a x) _ ?_
  cases sigPh n m V D pm a x
  · exact sig_out_encFree n m V K q D I H pm cap b' j' a x ha
  · rfl

/-- The updates of the rewritten cut have no encryption of the spot of a site. -/
theorem sig_repl_upd_encFree (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K)
    (a : (sActs n m).Act) (x : Fin n × Fin m) (r : CRef (SFl).cellsP)
    (u : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef (SFl).cellsP))
    (hu : (signalRepl n m V K q D I H pm).upd a x r = some u) :
    u.encFree (sigAd n m V K q D I H cap b' j') = true := by
  rw [sigRepl_upd] at hu
  cases hph : sigPh n m V D pm a x
  · rw [hph] at hu
    simp only [Bool.cond_false, Option.map_eq_some_iff] at hu
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    exact STm.encFree_replace _ _ _ (sigNew_encFree n m V K q D I H pm cap b' j' a x) _
      (sig_upd_encFree n m V K q D I H pm cap b' j' a x r u₀ hu₀)
  · rw [hph] at hu
    simp at hu

/-- **The sending blocks of the rewritten cut.** The output of a sending block is `enc(PT, MK)`
or `⟨PK, enc(PT, MK)⟩` with the message key `MK = sigEncMk`, `PK` and `PT` without site, `PK`,
`PT` and `MK` without encryption and decryption of the spot of a site; its condition has no site,
and its ciphertext is the output or its second component. -/
theorem sig_send_out (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) (ha : sigEncBlk a.1 a.2.val = true) :
    ∃ (PK PT : SigTm n m V K q D I H pm) (pr : Bool),
      (signalRepl n m V K q D I H pm).out a x = (bif pr then
        .pair PK (.hash SHs.enc PT (sigEncMk n m V K q D I H pm a x))
        else .hash SHs.enc PT (sigEncMk n m V K q D I H pm a x)) ∧
      ((signalRepl n m V K q D I H pm).cond a x).siteFree (sigRO n m V K q D I H cap) = true ∧
      PK.siteFree (sigRO n m V K q D I H cap) = true ∧
      PT.siteFree (sigRO n m V K q D I H cap) = true ∧
      PK.adFree (sigAd n m V K q D I H cap b' j') = true ∧
      PT.adFree (sigAd n m V K q D I H cap b' j') = true ∧
      (sigEncMk n m V K q D I H pm a x).adFree (sigAd n m V K q D I H cap b' j') = true ∧
      ∀ c : SqMsg (roFun n m V K q D I H), sigCipher Msg.snd a.1 a.2.val c =
        bif pr then c.snd else c := by
  obtain ⟨r, b⟩ := a
  have hl : r ≠ .leak := by
    rintro rfl
    simp [sigEncBlk] at ha
  have h2 : 2 ≤ b.val := sigEncBlk_ge ha
  have h1 : sigOld n m V K q D I H pm ⟨r, b⟩ x = .input := by
    rcases r with o | o | _
    · simp only [sigOld]
      split
      · omega
      · rfl
    · rfl
    · rfl
  rw [sig_repl_out_ne n m V K q D I H pm _ x hl h1, sig_repl_cond_ne_leak n m V K q D I H pm _ x hl]
  rcases r with o | o | _
  · cases pm <;> cases o <;> fin_cases b <;> first
      | exact absurd ha (by decide)
      | exact ⟨.bool false, _, false, sig_alice2_out_eq n m V K q D I H _ _ x, rfl, rfl, rfl, rfl,
          rfl, rfl, fun _ => rfl⟩
      | exact ⟨.bool false, _, false, sig_alice3_out_eq n m V K q D I H _ _ x, rfl, rfl, rfl, rfl,
          rfl, rfl, fun _ => rfl⟩
      | exact ⟨_, _, true, sig_alice5_out_eq n m V K q D I H _ _ x, rfl, rfl, rfl, rfl, rfl, rfl,
          fun _ => rfl⟩
  · cases pm <;> cases o <;> fin_cases b <;> first
      | exact absurd ha (by decide)
      | exact ⟨_, _, true, sig_bob5_out_eq n m V K q D I H _ _ x, rfl, rfl, rfl, rfl, rfl, rfl,
          fun _ => rfl⟩
  · exact absurd rfl hl

variable {n m V K q D I H pm} in
/-- **The ciphertexts of the record.** Along a reachable history of the rewritten cut at the
oracle, every pair `(y, c)` in the record of the INT-CTXT oracle of the message-key site
`(b', j')` is the ciphertext `c` of an executed sending block of the history, whose message key,
read at the history before it, is the name `k[y]` of the key symbol `k` of the site. -/
theorem sig_rec_ic (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (hmk : sigMk n m b' j' = true)
    (ν : NameVal (roNames n m V K q)) :
    ∀ pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q),
      (signalReplRO n m V K q D I H pm cap).Reach ν pre →
      ∀ y c, (y, c) ∈ ((signalRepl n m V K q D I H pm).recRo (sigRO n m V K q D I H cap)
          (sigAd n m V K q D I H cap b' j') ν pre).1 →
        ∃ (az : (sActs n m).Act) (iz : Fin n × Fin m) (inpz outz : SqMsg (roFun n m V K q D I H)),
          (⟨.inl az, iz, inpz, true, outz⟩ : Entry ((sActs n m).withRO q)
            (SqMsg (roFun n m V K q D I H))) ∈ pre ∧ sigEncBlk az.1 az.2.val = true ∧
          (sigRV n m V K q D I H pm cap ν (histBefore pre ⟨.inl az, iz, inpz, true, outz⟩) az iz inpz
              (sigEncMk n m V K q D I H pm az iz)).1 =
            .name ((sigRO n m V K q D I H cap).ans (.inl b') j')
              (ν ((sigRO n m V K q D I H cap).ans (.inl b') j') y) ∧
          sigCipher Msg.snd az.1 az.2.val outz = c := by
  have hP := signalRepl_mkTyped n m V K q D I H pm cap b' j'
  have htag := sigRO_tagConst n m V K q D I H cap
  have hks : SqProtoS.KSites (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j')
      (sigMk n m) := SqProtoS.kSites_of_ans _ _ _ b' j' rfl hmk
  have htagA := sig_tag_adFree n m V K q D I H pm cap b' j'
  have htagE := fun h => STm.encFree_of_adFree _ _ (htagA h)
  have hcE := SqProtoS.encFree_withRO_cond _ _ _ htagE
    (sig_repl_cond_encFree n m V K q D I H pm cap b' j')
  intro pre
  induction pre with
  | nil =>
    intro _ y c hm
    simp [SqProtoS.recRo] at hm
  | cons z h ih =>
    intro hR y c hm
    obtain ⟨hRh, hEn, hz⟩ := hR.cons_inv z h rfl
    have hex := (congrArg Entry.exec hz).symm
    simp only [SqProtoS.stepEntry] at hex
    have key : (y, c) ∈ ((signalRepl n m V K q D I H pm).recRo (sigRO n m V K q D I H cap)
          (sigAd n m V K q D I H cap b' j') ν h).1 ∨
        ∃ (az : (sActs n m).Act) (iz : Fin n × Fin m)
          (inpz outz : SqMsg (roFun n m V K q D I H)),
          z = ⟨.inl az, iz, inpz, true, outz⟩ ∧ sigEncBlk az.1 az.2.val = true ∧
          (sigRV n m V K q D I H pm cap ν h az iz inpz (sigEncMk n m V K q D I H pm az iz)).1 =
            .name ((sigRO n m V K q D I H cap).ans (.inl b') j')
              (ν ((sigRO n m V K q D I H cap).ans (.inl b') j') y) ∧
          sigCipher Msg.snd az.1 az.2.val outz = c := by
      by_cases hx : z.exec = true
      · obtain ⟨act, ix, inp, ex, out⟩ := z
        simp only at hx
        subst hx
        rcases act with az | u
        · by_cases hs : sigEncBlk az.1 az.2.val = true
          · obtain ⟨PK, PT, pr, ho, hcs, hPKs, hPTs, hPKa, hPTa, hMKa, hcip⟩ :=
              sig_send_out n m V K q D I H pm cap b' j' az ix hs
            rcases SqProtoS.recRo_cons_send _ _ _ (sigMk n m) sigMkLabs hP htag hks htagA rfl ν h
                az ix inp out true _ (sigCV_tbl n m V K q D I H pm cap ν h) PK PT _ pr hcs
                (sig_repl_cond_encFree n m V K q D I H pm cap b' j' az ix)
                (sig_repl_upd_encFree n m V K q D I H pm cap b' j' az ix) ho hPKs hPTs hPKa hPTa
                hMKa (y, c) hm with h0 | ⟨y', hy', he⟩
            · exact Or.inl h0
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
              refine Or.inr ⟨az, ix, inp, out, rfl, hs, hy', ?_⟩
              rw [hcip, (sig_enc_step cap ν h az ix inp out PK PT _ pr hcs ho hPKs hPTs hR).1]
              exact congrArg (H SHs.enc ((SqProtoS.liftC PT).eval ν inp
                (sigCV n m V K q D I H pm cap ν h))) hy'
          · left
            obtain ⟨h1, h2, h3⟩ := SqProtoS.encFree_withRO_inl _ _ _ htagE az ix
              (sig_repl_cond_encFree n m V K q D I H pm cap b' j' az ix)
              (sig_repl_out_encFree n m V K q D I H pm cap b' j' az ix (by simpa using hs))
              (sig_repl_upd_encFree n m V K q D I H pm cap b' j' az ix)
            rw [SqProtoS.recRo_cons_of_encFree _ _ _ ν _ h h1 h2 h3] at hm
            exact hm
        · left
          obtain ⟨h1, h2, h3⟩ := SqProtoS.encFree_withRO_inr (signalRepl n m V K q D I H pm)
            (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j') u ix
          rw [SqProtoS.recRo_cons_of_encFree _ _ _ ν _ h h1 h2 h3] at hm
          exact hm
      · left
        rw [SqProtoS.recRo_cons_of_not_exec _ _ _ (sigMk n m) hP.ansFree hks ν z h (hcE _ _)
          (by rw [← (SqProtoS.vals_sim _ _ _ _ _ hP htag hks ν h z.act z.ix z.inp).1, hex]
              simpa using hx)] at hm
        exact hm
    rcases key with hm' | ⟨az, iz, inpz, outz, rfl, hb, hk, hc⟩
    · obtain ⟨az, iz, inpz, outz, hmem, hb, hk, hc⟩ := ih hRh y c hm'
      have hne : (⟨.inl az, iz, inpz, true, outz⟩ : Entry ((sActs n m).withRO q)
          (SqMsg (roFun n m V K q D I H))) ≠ z := by
        rintro rfl
        exact hEn.1 (List.mem_map_of_mem hmem)
      refine ⟨az, iz, inpz, outz, List.mem_cons_of_mem _ hmem, hb, ?_, hc⟩
      rwa [histBefore_cons_of_ne h hne]
    · exact ⟨az, iz, inpz, outz, List.mem_cons_self, hb, by rwa [histBefore_cons_self], hc⟩

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

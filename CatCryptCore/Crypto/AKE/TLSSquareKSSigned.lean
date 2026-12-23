/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKS

/-!
# The handshake over the key-schedule functionality up to forgery of CertificateVerify

Infrastructure for the edge from the real handshake over the key-schedule functionality to its
filtered variant, in the form of the existing signed square: the gap is bounded by the
EUF-CMA advantage of a forger against the signature scheme.

The activation programs of `TLSSquareKS` are trees (`HProg`), which allows the key-schedule
handlers to be analysed without running them. This file proves, at the level of trees:

* `simRed_oracle_reduction`: simulating the oracle reduction of a protocol is its reduction;
* `hsStep_nat`: naturality of a step in the signing key of a party `p`, when the event neither
  triggers key generation nor signs at `p`;
* `hsStep_trig`: when the event triggers key generation of `p` and `p` has no key, the step
  begins with the key generation, so the key of `p` may be drawn first;
* `kCliRecv_agr`: the real and the filtered client handler agree on every output away from the
  forgery event `CliBad`;
* `kSrvRecv_grows`, `kCliRecv_grows`, `kSrvFin_grows`, `kHello_grows`, `kAdv_grows`: every
  leaf state extends the input state in the sense of `Grows` (peers, roles, corruption, log and
  key pairs persist);
* `hsStep_noSign`: outside `SignAt` the program has no signing node at `p`;

and, at the level of the oracle game, `gameKS_oracle` (the oracle of the keyed game is the run
of the tree against the key-schedule oracle) and `fexe`, the interpreter that answers the
signing nodes of party `p` by a signing oracle, with its marginal and no-sign lemmas.

The remaining sections define the forgers `tlsForgeRedKS A π p` and the bound `tlsSigBoundKS`,
and prove the flag chain: a forbidden acceptance at `p` is a forgery (`flag_le_forgeKS`), the
key pair of `p` may be drawn lazily (`flag_lazyKS`), the forgeries are bounded by the EUF-CMA
advantage (`flag_le_eufcmaKS`), the forbidden acceptances happen at servers of the finite set
(`realBad_flag_leK`), and the union bound. The result is `advantage_real_filtKS`: the gap of the
real and the filtered game is at most `tlsSigBoundKS A π P B`, and the edge
`tlsKS_ideal_realizes_filt`, the edge of `TLSSquareKS` with the bound `sigGapKS` replaced by
`tlsSigBoundKS`. The forger answers the server step in the order of the reordered program
`kSrvRecvR`, which draws the signature after the key-schedule queries (`run_kSrvRecv_hoist`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKSSigned

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Par)
open CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto.AKE.X3DHSquareSigned (stopRed run_flagWhen_le_of_inv_on run_flagWhen_false
  run_flagWhen_union_le run_map_obs_eq_bind_run_set_of_trigger)
open CatCrypt.Crypto.AKE.X3DHSquareGDH (toOuterMeasure_le_one)
open CatCrypt.Crypto.AKE.TLSSquareSigned (SrvIn SrvNamesIn)
open scoped ENNReal

section Bridge

theorem reduce_simRed {τ E O Q A ζ : Type} (P : OProt τ E O Q A) (Z : Strat ζ E O)
    (dist : ζ → SPComp Bool) (n : ℕ) (z : ζ) (t : τ) (h : Heap) :
    (OracleAdv.simulate P.impl (OProt.oracle.reduce Z dist n z () h) t).bind
        (fun x => OracleAdv.ret x.1) = P.reduce Z dist n z t h := by
  induction n generalizing z t h with
  | zero =>
    simp only [OProt.reduce, OracleAdv.simulate, OracleAdv.bind]
    congr 1
    funext o
    rcases o with _ | ⟨b, _⟩ <;> rfl
  | succ n ih =>
    simp only [OProt.reduce, OracleAdv.simulate, OracleAdv.bind]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [OProt.oracle, OProt.impl, OracleAdv.bind, OracleAdv.simulate,
        OracleAdv.bind_assoc]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact ih z₂ p.1 h₂

/-- The reduction of `Z` against a protocol is the reduction of the oracle reduction of `Z`
through the protocol. -/
theorem simRed_oracle_reduction {τ E O Q A ζ : Type} (P : OProt τ E O Q A)
    (Z : Env (Strat ζ E O) ζ) :
    P.simRed (OProt.oracle.reduction Z) = P.reduction Z :=
  reduce_simRed P Z.input Z.dist Z.input.rounds Z.input.init P.init Z.heap

end Bridge

section Tree

variable {W Tr Hs VK SK Sig Sec α β γ : Type}

namespace HProg

@[simp] theorem bind_ret_left (a : α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.ret a).bind f = f a := rfl

@[simp] theorem bind_ask (q : KQ W Tr Hs Sec) (k : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.ask q k).bind f = .ask q fun a => (k a).bind f := rfl

@[simp] theorem bind_keygen (pid : PartyId) (k : VK × SK → HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.keygen pid k).bind f = .keygen pid fun l => (k l).bind f := rfl

@[simp] theorem bind_sign (pid : PartyId) (sk : SK) (t : Tr)
    (k : Sig → HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.sign pid sk t k).bind f = .sign pid sk t fun s => (k s).bind f := rfl

@[simp] theorem bind_fin (h : KHd W Tr) (key : Sec) (hon : Bool) (t : Tr)
    (k : Sec → HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (HProg.fin h key hon t k).bind f = .fin h key hon t fun v => (k v).bind f := rfl

theorem bind_assoc (P : HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β)
    (g : β → HProg W Tr Hs VK SK Sig Sec γ) :
    (P.bind f).bind g = P.bind fun a => (f a).bind g := by
  induction P with
  | ret a => rfl
  | ask q k ih => simp only [bind_ask, ih]
  | keygen pid k ih => simp only [bind_keygen, ih]
  | sign pid sk t k ih => simp only [bind_sign, ih]
  | fin h key hon t k ih => simp only [bind_fin, ih]

end HProg

end Tree

section Defs

variable {W Tr Hs VK SK Sig Sec : Type}

/-- The state with the key pair `v` of the party `p`. -/
def modLt (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    KRSt W Tr VK SK Sec :=
  { s with lt := Function.update s.lt p v }

/-- The server session `x` answers a `srvRecv`. -/
def SrvGate (s : KRSt W Tr VK SK Sec) (x : Inst) : Prop :=
  ∃ r, s.st.recs x = some r ∧ r.role = .responder ∧ r.key = none ∧ s.srv x = none

/-- The client session `x`, with peer `q`, checks a `cliRecv`. -/
def CliGate (s : KRSt W Tr VK SK Sec) (x : Inst) (q : PartyId) : Prop :=
  ∃ r xs, s.st.recs x = some r ∧ s.eph x = some xs ∧ r.role = .initiator ∧ r.key = none ∧
    r.peer = q

/-- The events at which a step from `s` reads the key pair of `p`. -/
def TrigAt (p : PartyId) (s : KRSt W Tr VK SK Sec) : TOEv W Tr Sig Sec → Prop
  | .inr (.pub q) => q = p
  | .inr (.corrupt q) => q = p ∧ kPending s p = false
  | .inr (.srvRecv sid q _) => q = p ∧ SrvGate s (sid, q)
  | .inr (.cliRecv sid pid _ _ _) => CliGate s (sid, pid) p
  | _ => False

/-- The events at which a step from `s` reads the signing key of `p`. -/
def SignAt (p : PartyId) (s : KRSt W Tr VK SK Sec) : TOEv W Tr Sig Sec → Prop
  | .inr (.corrupt q) => q = p ∧ kPending s p = false
  | .inr (.srvRecv sid q _) => q = p ∧ SrvGate s (sid, q)
  | _ => False

end Defs

section NatTree

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- The state of a program result with the key pair of `p` set to `v`. -/
def mapSt {β : Type} (p : PartyId) (v : Option (VK × SK)) (r : KRSt W Tr VK SK Sec × β) :
    KRSt W Tr VK SK Sec × β := (modLt p v r.1, r.2)

theorem ltProg_bind {α β : Type} (s : KRSt W Tr VK SK Sec) (q : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (ltProg s q k).bind g = ltProg s q fun l s₁ => (k l s₁).bind g := by
  unfold ltProg
  split <;> rfl

theorem askHdl_bind {α β : Type} (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (askHdl q fail k).bind g = askHdl q (fail.bind g) fun h => (k h).bind g := by
  unfold askHdl
  simp only [HProg.bind_ask]
  congr 1 with a
  split <;> rfl

theorem askKey_bind {α β : Type} (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (askKey q fail k).bind g = askKey q (fail.bind g) fun v b => (k v b).bind g := by
  unfold askKey
  simp only [HProg.bind_ask]
  congr 1 with a
  split <;> rfl

theorem askShare_bind {α β : Type} (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : W → HProg W Tr Hs VK SK Sig Sec α) (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (askShare fail k).bind g = askShare (fail.bind g) fun X => (k X).bind g := by
  unfold askShare
  simp only [HProg.bind_ask]
  congr 1 with a
  split <;> rfl

theorem hsSecrets_bind {α β : Type} (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (hsSecrets a0 sh t1 fail k).bind g = hsSecrets a0 sh t1 (fail.bind g) fun hk => (k hk).bind g := by
  simp only [hsSecrets, askHdl_bind, askKey_bind]

theorem appKeys_bind {α β : Type} (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (appKeys a0 hHS tSF tCF fail k).bind g =
      appKeys a0 hHS tSF tCF (fail.bind g) fun v => (k v).bind g := by
  simp only [appKeys, askHdl_bind, askKey_bind]

theorem ltProg_modLt_ne {α : Type} (s : KRSt W Tr VK SK Sec) (p q : PartyId) (hq : q ≠ p)
    (v : Option (VK × SK)) (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α) :
    ltProg (modLt p v s) q k = ltProg s q fun l s₁ => k l (modLt p v s₁) := by
  unfold ltProg
  simp only [modLt, Function.update_of_ne hq]
  split
  · rfl
  · congr 1
    funext l
    congr 1
    simp only [modLt, KRSt.mk.injEq, and_true, true_and]
    exact Function.update_comm hq.symm _ _ _


@[simp] theorem modLt_st (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).st = s.st := rfl
@[simp] theorem modLt_eph (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).eph = s.eph := rfl
@[simp] theorem modLt_srv (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).srv = s.srv := rfl
@[simp] theorem modLt_log (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).log = s.log := rfl
@[simp] theorem modLt_cnt (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).cnt = s.cnt := rfl
@[simp] theorem modLt_done (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).done = s.done := rfl
@[simp] theorem modLt_lt (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec) :
    (modLt p v s).lt = Function.update s.lt p v := rfl
@[simp] theorem kPending_modLt (p : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec)
    (q : PartyId) : kPending (modLt p v s) q = kPending s q := rfl

/-- The key pair of `p` in `s` and `v` have the same verification key. -/
def Same (p : PartyId) (s : KRSt W Tr VK SK Sec) (v : Option (VK × SK)) : Prop :=
  ∃ kp kp', s.lt p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1

theorem hsStep_inl_nat (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId)
    (v : Option (VK × SK)) (h : HEv) :
    hsStep (Hs := Hs) A a0 f (modLt p v s) (.inl h) =
      (hsStep (Hs := Hs) A a0 f s (.inl h)).bind fun r => .ret (modLt p v r.1, r.2) := by
  cases h with
  | newSession sid pid peer role =>
    simp only [hsStep, kHon, modLt, HProg.bind_ret_left]
    by_cases hc : (s.st.recs (sid, pid)).isNone = true <;> simp [hc]
  | getKey sid pid => rfl

theorem kHello_nat (s : KRSt W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK)) (x : Inst) :
    kHello (Hs := Hs) (Sig := Sig) (modLt p v s) x =
      (kHello (Hs := Hs) (Sig := Sig) s x).bind fun r => .ret (modLt p v r.1, r.2) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · simp [modLt, hr]
  · simp only [modLt, hr]
    split_ifs
    · rcases he : s.eph x with _ | e
      · simp only [he, askShare_bind]
        congr 1
      · simp only [he]
        rfl
    · rfl

theorem kSrvFin_nat (s : KRSt W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK)) (x : Inst)
    (cfin : Sec) :
    kSrvFin (Hs := Hs) A a0 (modLt p v s) x cfin =
      (kSrvFin (Hs := Hs) A a0 s x cfin).bind fun r => .ret (modLt p v r.1, r.2) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · simp [modLt, hr]
  · simp only [modLt, hr]
    rcases hs : s.srv x with _ | q
    · simp [hs]
    · simp only [hs]
      split_ifs
      · simp only [appKeys_bind, HProg.bind_ret_left]
        rfl
      · rfl

theorem kSrvRecv_nat (s : KRSt W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK)) (x : Inst)
    (X : W) (hq : x.2 ≠ p ∨ ¬ SrvGate s x) :
    kSrvRecv (Hs := Hs) A a0 (modLt p v s) x X =
      (kSrvRecv (Hs := Hs) A a0 s x X).bind fun r => .ret (modLt p v r.1, r.2) := by
  unfold kSrvRecv
  simp only [modLt_st, modLt_srv]
  rcases hr : s.st.recs x with _ | r
  · simp
  · simp only
    by_cases hg : r.role = .responder ∧ r.key.isNone = true ∧ (s.srv x).isNone = true
    · have hq' : x.2 ≠ p := hq.resolve_right fun h =>
        h ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2⟩
      simp only [hg, and_self, ↓reduceIte]
      rw [ltProg_modLt_ne _ _ _ hq', ltProg_bind]
      congr 1
      funext l s₁
      simp only [modLt_cnt, askShare_bind, HProg.bind_sign, hsSecrets_bind, HProg.bind_fin,
        HProg.bind_ret_left]
      rfl
    · simp only [hg, ↓reduceIte]
      rfl

theorem bind_ite {α β : Type} (c : Prop) [Decidable c] (P Q : HProg W Tr Hs VK SK Sig Sec α)
    (g : α → HProg W Tr Hs VK SK Sig Sec β) :
    (if c then P else Q).bind g = if c then P.bind g else Q.bind g := by
  split_ifs <;> rfl

theorem ltProg_of_some {α : Type} (s : KRSt W Tr VK SK Sec) (q : PartyId) (l : VK × SK)
    (h : s.lt q = some l)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α) :
    ltProg s q k = k l s := by
  simp [ltProg, h]

theorem kCliRecv_nat (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK))
    (x : Inst) (Y : W) (sg : Sig) (sf : Sec) (hC : ¬ CliGate s x p ∨ Same p s v) :
    kCliRecv (Hs := Hs) A a0 f (modLt p v s) x Y sg sf =
      (kCliRecv (Hs := Hs) A a0 f s x Y sg sf).bind fun r => .ret (modLt p v r.1, r.2) := by
  unfold kCliRecv
  simp only [modLt_st, modLt_eph]
  rcases hr : s.st.recs x with _ | r
  · simp
  · rcases he : s.eph x with _ | pe
    · simp
    · simp only
      by_cases hg : r.role = .initiator ∧ r.key.isNone = true
      · simp only [hg, and_self, ↓reduceIte]
        by_cases hp : r.peer = p
        · have hS : Same p s v := hC.resolve_left (fun h =>
            h ⟨r, pe, hr, he, hg.1, by simpa using hg.2, hp⟩)
          obtain ⟨⟨pk, sk⟩, ⟨pk', sk'⟩, h1, h2, h3⟩ := hS
          simp only at h3
          subst h3 hp
          rw [ltProg_of_some (modLt r.peer v s) r.peer (pk, sk') (by simp [h2]), ltProg_bind,
            ltProg_of_some s r.peer (pk, sk) h1]
          simp only [hsSecrets_bind, HProg.bind_fin, HProg.bind_ret_left, appKeys_bind, bind_ite]
          rfl
        · rw [ltProg_modLt_ne _ _ _ hp, ltProg_bind]
          congr 1
          funext l s₁
          simp only [hsSecrets_bind, HProg.bind_fin, HProg.bind_ret_left, appKeys_bind, bind_ite]
          rfl
      · simp only [hg, ↓reduceIte]
        rfl

theorem kAdv_nat (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK))
    (e : TEv W Tr Sig Sec) (hC : ¬ TrigAt p s (.inr e) ∨ (Same p s v ∧ ¬ SignAt p s (.inr e))) :
    kAdv (Hs := Hs) A a0 f (modLt p v s) e =
      (kAdv (Hs := Hs) A a0 f s e).bind fun r => .ret (modLt p v r.1, r.2) := by
  cases e with
  | idle => rfl
  | poll => rfl
  | kdf z => rfl
  | pub q =>
    simp only [kAdv]
    by_cases hq : q = p
    · subst hq
      have hS : Same q s v := hC.elim (fun h => absurd rfl h) (fun h => h.1)
      obtain ⟨⟨pk, sk⟩, ⟨pk', sk'⟩, h1, h2, h3⟩ := hS
      simp only at h3
      subst h3
      rw [ltProg_of_some (modLt q v s) q (pk, sk') (by simp [h2]), ltProg_bind,
        ltProg_of_some s q (pk, sk) h1]
      rfl
    · rw [ltProg_modLt_ne _ _ _ hq, ltProg_bind]
      rfl
  | corrupt q =>
    simp only [kAdv, kPending_modLt]
    by_cases hP : kPending s q = true
    · simp only [hP, ↓reduceIte]
      rfl
    · simp only [hP, ↓reduceIte, Bool.false_eq_true]
      have hq : q ≠ p := by
        rintro rfl
        have hP' : kPending s q = false := by simpa using hP
        rcases hC with h | ⟨-, h⟩
        · exact h ⟨rfl, hP'⟩
        · exact h ⟨rfl, hP'⟩
      rw [ltProg_modLt_ne _ _ _ hq, ltProg_bind]
      rfl
  | hello sid pid =>
    simp only [kAdv]
    exact kHello_nat (Hs := Hs) (Sig := Sig) s p v (sid, pid)
  | srvRecv sid pid X =>
    simp only [kAdv]
    refine kSrvRecv_nat A a0 s p v (sid, pid) X ?_
    by_cases hq : pid = p
    · right
      rintro hg
      rcases hC with h | ⟨-, h⟩
      · exact h ⟨hq, hg⟩
      · exact h ⟨hq, hg⟩
    · exact Or.inl hq
  | cliRecv sid pid Y sg sf =>
    simp only [kAdv]
    refine kCliRecv_nat A a0 f s p v (sid, pid) Y sg sf ?_
    exact hC.imp_right And.left
  | srvFin sid pid cfin =>
    simp only [kAdv]
    exact kSrvFin_nat A a0 s p v (sid, pid) cfin

theorem hsStep_nat (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId) (v : Option (VK × SK))
    (e : TOEv W Tr Sig Sec) (hC : ¬ TrigAt p s e ∨ (Same p s v ∧ ¬ SignAt p s e)) :
    hsStep (Hs := Hs) A a0 f (modLt p v s) e =
      (hsStep (Hs := Hs) A a0 f s e).bind fun r => .ret (modLt p v r.1, r.2) := by
  rcases e with h | e
  · exact hsStep_inl_nat A a0 f s p v h
  · simp only [hsStep]
    rw [kAdv_nat A a0 f s p v e hC, HProg.bind_assoc, HProg.bind_assoc]
    simp only [HProg.bind_ret_left]

theorem ltProg_of_none {α : Type} (s : KRSt W Tr VK SK Sec) (q : PartyId) (hk : s.lt q = none)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α) :
    ltProg s q k = .keygen q fun l => k l (modLt q (some l) s) := by
  simp [ltProg, hk, modLt]

theorem kSrvRecv_trig (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) (hk : s.lt x.2 = none)
    (hg : SrvGate s x) :
    kSrvRecv (Hs := Hs) A a0 s x X =
      .keygen x.2 fun l => kSrvRecv (Hs := Hs) A a0 (modLt x.2 (some l) s) x X := by
  obtain ⟨r, hr, h1, h2, h3⟩ := hg
  have hg' : r.role = .responder ∧ r.key.isNone = true ∧ (s.srv x).isNone = true :=
    ⟨h1, by simp [h2], by simp [h3]⟩
  conv_lhs => unfold kSrvRecv
  simp only [hr, hg', and_self, ↓reduceIte]
  rw [ltProg_of_none _ _ hk]
  congr 1
  funext l
  conv_rhs => unfold kSrvRecv
  simp only [modLt_st, modLt_srv, hr, hg', and_self, ↓reduceIte]
  rw [ltProg_of_some (modLt x.2 (some l) s) x.2 l (by simp)]
  rfl

theorem kCliRecv_trig (f : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig)
    (sf : Sec) (q : PartyId) (hk : s.lt q = none) (hg : CliGate s x q) :
    kCliRecv (Hs := Hs) A a0 f s x Y sg sf =
      .keygen q fun l => kCliRecv (Hs := Hs) A a0 f (modLt q (some l) s) x Y sg sf := by
  obtain ⟨r, pe, hr, he, h1, h2, h3⟩ := hg
  have hg' : r.role = .initiator ∧ r.key.isNone = true := ⟨h1, by simp [h2]⟩
  conv_lhs => unfold kCliRecv
  simp only [hr, he, hg', and_self, ↓reduceIte]
  subst h3
  rw [ltProg_of_none _ _ hk]
  congr 1
  funext l
  conv_rhs => unfold kCliRecv
  simp only [modLt_st, modLt_eph, hr, he, hg', and_self, ↓reduceIte]
  rw [ltProg_of_some (modLt r.peer (some l) s) r.peer l (by simp)]
  rfl

theorem kAdv_trig (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId) (e : TEv W Tr Sig Sec)
    (hk : s.lt p = none) (hT : TrigAt p s (.inr e)) :
    kAdv (Hs := Hs) A a0 f s e =
      .keygen p fun l => kAdv (Hs := Hs) A a0 f (modLt p (some l) s) e := by
  cases e with
  | pub q =>
    obtain rfl : q = p := hT
    simp only [kAdv]
    rw [ltProg_of_none _ _ hk]
    congr 1
    funext l
    rw [ltProg_of_some (modLt q (some l) s) q l (by simp)]
  | corrupt q =>
    obtain ⟨rfl, hP⟩ := hT
    simp only [kAdv, kPending_modLt, hP, Bool.false_eq_true, ↓reduceIte]
    rw [ltProg_of_none _ _ hk]
    congr 1
    funext l
    rw [ltProg_of_some (modLt q (some l) s) q l (by simp)]
  | srvRecv sid pid X =>
    obtain ⟨rfl, hg⟩ := hT
    exact kSrvRecv_trig A a0 s (sid, pid) X hk hg
  | cliRecv sid pid Y sg sf =>
    exact kCliRecv_trig A a0 f s (sid, pid) Y sg sf p hk hT
  | _ => exact hT.elim

theorem hsStep_trig (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId) (e : TOEv W Tr Sig Sec)
    (hk : s.lt p = none) (hT : TrigAt p s e) :
    hsStep (Hs := Hs) A a0 f s e =
      .keygen p fun l => hsStep (Hs := Hs) A a0 f (modLt p (some l) s) e := by
  rcases e with h | e
  · exact hT.elim
  · simp only [hsStep]
    rw [kAdv_trig A a0 f s p e hk hT]
    rfl

end NatTree

section Sem

variable {W Tr Hs VK SK Sig Sec α β : Type} (A : KSAlg W Tr VK SK Sig Sec) {S : Type}
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

theorem toAdv_bind (P : HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (P.bind f).toAdv A = (P.toAdv A).bind fun a => (f a).toAdv A := by
  induction P with
  | ret a => rfl
  | ask q k ih => simp only [HProg.bind_ask, HProg.toAdv, OracleAdv.bind, ih]
  | keygen pid k ih => simp only [HProg.bind_keygen, HProg.toAdv, OracleAdv.bind, ih]
  | sign pid sk t k ih => simp only [HProg.bind_sign, HProg.toAdv, OracleAdv.bind, ih]
  | fin h key hon t k ih => simp only [HProg.bind_fin, HProg.toAdv, ih]

theorem run_toAdv_bind (P : HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) (g : S) :
    OracleAdv.run O ((P.bind f).toAdv A) g =
      (OracleAdv.run O (P.toAdv A) g).bind fun r => OracleAdv.run O ((f r.1).toAdv A) r.2 := by
  rw [toAdv_bind, OracleAdv.run_bind]

/-- Every value that the program returns satisfies `φ`, and every signing node satisfies `ψ` at
its party and signing key. -/
def AllOK (φ : α → Prop) (ψ : PartyId → SK → Prop) : HProg W Tr Hs VK SK Sig Sec α → Prop
  | .ret a => φ a
  | .ask _ k => ∀ a, AllOK φ ψ (k a)
  | .keygen _ k => ∀ l, AllOK φ ψ (k l)
  | .sign pid sk _ k => ψ pid sk ∧ ∀ s, AllOK φ ψ (k s)
  | .fin _ _ _ _ k => ∀ v, AllOK φ ψ (k v)

/-- Every value that the program returns satisfies `φ`. -/
abbrev AllRet (φ : α → Prop) : HProg W Tr Hs VK SK Sig Sec α → Prop :=
  AllOK φ fun _ _ => True

/-- The signing nodes of the program satisfy `ψ` at their party and signing key. -/
abbrev AllSign (ψ : PartyId → SK → Prop) : HProg W Tr Hs VK SK Sig Sec α → Prop :=
  AllOK (fun _ => True) ψ

theorem support_run_toAdv (φ : α → Prop) (P : HProg W Tr Hs VK SK Sig Sec α)
    (hP : AllRet φ P) (g : S) : ∀ z ∈ (OracleAdv.run O (P.toAdv A) g).support, φ z.1 := by
  induction P generalizing g with
  | ret a =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hP
  | ask q k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    exact ih r.1 (hP r.1) r.2 z hz
  | keygen pid k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact ih l (hP l) g z hz
  | sign pid sk t k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact ih l (hP.2 l) g z hz
  | fin h key hon t k ih =>
    intro z hz
    exact ih _ (hP _) g z hz

end Sem

section Agr

variable {W Tr Hs VK SK Sig Sec α β : Type} (A : KSAlg W Tr VK SK Sig Sec) {S : Type}
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

/-- The two programs reach the outcome `y` with the same probability from every oracle state. -/
def AgrAt (y : α × S) (P₁ P₂ : HProg W Tr Hs VK SK Sig Sec α) : Prop :=
  ∀ g, OracleAdv.run O (P₁.toAdv A) g y = OracleAdv.run O (P₂.toAdv A) g y

theorem agrAt_ask {y : α × S} (q : KQ W Tr Hs Sec) {k k' : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ a, AgrAt A O y (k a) (k' a)) : AgrAt A O y (.ask q k) (.ask q k') := by
  intro g
  simp only [HProg.toAdv, OracleAdv.run_query, PMF.bind_apply]
  refine tsum_congr fun r => ?_
  rw [h r.1 r.2]

theorem agrAt_keygen {y : α × S} (pid : PartyId) {k k' : VK × SK → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ l, AgrAt A O y (k l) (k' l)) : AgrAt A O y (.keygen pid k) (.keygen pid k') := by
  intro g
  simp only [HProg.toAdv, OracleAdv.run_rand, PMF.bind_apply]
  refine tsum_congr fun l => ?_
  rw [h l g]

theorem agrAt_fin {y : α × S} (hd : KHd W Tr) (key : Sec) (hon : Bool) (t : Tr)
    {k k' : Sec → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ v, AgrAt A O y (k v) (k' v)) : AgrAt A O y (.fin hd key hon t k) (.fin hd key hon t k') :=
  fun g => h _ g

theorem agrAt_askHdl {y : α × S} (q : KQ W Tr Hs Sec) {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α} (hf : AgrAt A O y fail fail')
    (h : ∀ d, AgrAt A O y (k d) (k' d)) : AgrAt A O y (askHdl q fail k) (askHdl q fail' k') := by
  unfold askHdl
  refine agrAt_ask A O q fun a => ?_
  split
  exacts [h _, hf]

theorem agrAt_askKey {y : α × S} (q : KQ W Tr Hs Sec) {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α} (hf : AgrAt A O y fail fail')
    (h : ∀ v b, AgrAt A O y (k v b) (k' v b)) :
    AgrAt A O y (askKey q fail k) (askKey q fail' k') := by
  unfold askKey
  refine agrAt_ask A O q fun a => ?_
  split
  exacts [h _ _, hf]

theorem agrAt_hsSecrets {y : α × S} (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α} (hf : AgrAt A O y fail fail')
    (h : ∀ hk, AgrAt A O y (k hk) (k' hk)) :
    AgrAt A O y (hsSecrets a0 sh t1 fail k) (hsSecrets a0 sh t1 fail' k') := by
  unfold hsSecrets
  refine agrAt_askHdl A O _ hf fun _ => agrAt_askHdl A O _ hf fun _ => agrAt_askHdl A O _ hf
    fun _ => agrAt_askHdl A O _ hf fun _ => agrAt_askHdl A O _ hf fun _ =>
    agrAt_askKey A O _ hf fun _ _ => agrAt_askKey A O _ hf fun _ _ => h _

theorem agrAt_ltProg {y : α × S} (s : KRSt W Tr VK SK Sec) (q : PartyId)
    {k k' : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ l s₁, s₁.lt q = some l → s₁.st = s.st → s₁.log = s.log →
      AgrAt A O y (k l s₁) (k' l s₁)) :
    AgrAt A O y (ltProg s q k) (ltProg s q k') := by
  unfold ltProg
  split
  · rename_i l hl
    exact h l s hl rfl rfl
  · rename_i hl
    refine agrAt_keygen A O q fun l => h l _ ?_ rfl rfl
    simp

theorem allOK_askHdl (φ : α → Prop) (ψ : PartyId → SK → Prop) (q : KQ W Tr Hs Sec)
    {fail : HProg W Tr Hs VK SK Sig Sec α}
    {k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α} (hf : AllOK φ ψ fail)
    (h : ∀ d, AllOK φ ψ (k d)) : AllOK φ ψ (askHdl q fail k) := by
  unfold askHdl
  intro a
  dsimp only
  split
  exacts [h _, hf]

theorem allOK_askKey (φ : α → Prop) (ψ : PartyId → SK → Prop) (q : KQ W Tr Hs Sec)
    {fail : HProg W Tr Hs VK SK Sig Sec α}
    {k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α} (hf : AllOK φ ψ fail)
    (h : ∀ v b, AllOK φ ψ (k v b)) : AllOK φ ψ (askKey q fail k) := by
  unfold askKey
  intro a
  dsimp only
  split
  exacts [h _ _, hf]

theorem allOK_askShare (φ : α → Prop) (ψ : PartyId → SK → Prop)
    {fail : HProg W Tr Hs VK SK Sig Sec α}
    {k : W → HProg W Tr Hs VK SK Sig Sec α} (hf : AllOK φ ψ fail)
    (h : ∀ X, AllOK φ ψ (k X)) : AllOK φ ψ (askShare fail k) := by
  unfold askShare
  intro a
  dsimp only
  split
  exacts [h _, hf]

theorem allOK_hsSecrets (φ : α → Prop) (ψ : PartyId → SK → Prop) (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    {fail : HProg W Tr Hs VK SK Sig Sec α}
    {k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α} (hf : AllOK φ ψ fail)
    (h : ∀ hk, AllOK φ ψ (k hk)) : AllOK φ ψ (hsSecrets a0 sh t1 fail k) := by
  unfold hsSecrets
  exact allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf
    fun _ => allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf fun _ =>
    allOK_askKey φ ψ _ hf fun _ _ => allOK_askKey φ ψ _ hf fun _ _ => h _

theorem allOK_appKeys (φ : α → Prop) (ψ : PartyId → SK → Prop) (a0 : Tr) (hHS : KHd W Tr)
    (tSF tCF : Tr)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α}
    (hf : AllOK φ ψ fail) (h : ∀ v, AllOK φ ψ (k v)) :
    AllOK φ ψ (appKeys a0 hHS tSF tCF fail k) := by
  unfold appKeys
  exact allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf
    fun _ => allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf fun _ => allOK_askHdl φ ψ _ hf
    fun _ => allOK_askKey φ ψ _ hf fun _ _ => allOK_askKey φ ψ _ hf fun _ _ =>
    allOK_askKey φ ψ _ hf fun _ _ => allOK_askKey φ ψ _ hf fun _ _ => h _

theorem allOK_ltProg (φ : α → Prop) (ψ : PartyId → SK → Prop) (s : KRSt W Tr VK SK Sec)
    (q : PartyId) {k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ l s₁, s₁.lt q = some l → s₁.st = s.st → s₁.log = s.log → s₁.srv = s.srv →
      s₁.eph = s.eph → s₁.cnt = s.cnt → s₁.done = s.done → (∀ r, s.lt r ≠ none → s₁.lt r = s.lt r) →
      AllOK φ ψ (k l s₁)) :
    AllOK φ ψ (ltProg s q k) := by
  unfold ltProg
  split
  · rename_i l hl
    exact h l s hl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
  · rename_i hl
    refine fun l => h l _ (by simp) rfl rfl rfl rfl rfl rfl ?_
    intro r hr
    by_cases hrq : r = q
    · subst hrq
      exact absurd hl hr
    · simp [Function.update_of_ne hrq]

theorem run_eq_zero_of_allRet (φ : α → Prop) (P : HProg W Tr Hs VK SK Sig Sec α)
    (hP : AllRet φ P) (y : α × S) (hy : ¬ φ y.1) (g : S) :
    OracleAdv.run O (P.toAdv A) g y = 0 := by
  by_contra hne
  exact hy (support_run_toAdv A O φ P hP g y ((PMF.mem_support_iff _ _).mpr hne))

theorem allOK_bind {α β : Type} (φ : α → Prop) (φ' : β → Prop) (ψ : PartyId → SK → Prop)
    (P : HProg W Tr Hs VK SK Sig Sec α) (f : α → HProg W Tr Hs VK SK Sig Sec β)
    (hP : AllOK φ ψ P) (hf : ∀ a, φ a → AllOK φ' ψ (f a)) : AllOK φ' ψ (P.bind f) := by
  induction P with
  | ret a => exact hf a hP
  | ask q k ih => exact fun a => ih a (hP a)
  | keygen pid k ih => exact fun l => ih l (hP l)
  | sign pid sk t k ih => exact ⟨hP.1, fun s => ih s (hP.2 s)⟩
  | fin h key hon t k ih => exact fun v => ih v (hP v)

end Agr

section CliAgr

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr) {S : Type}
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

/-- The result of `cliRecv` at the client session `x` whose key pair of the peer `q` verifies
the signature on a transcript that `q` did not sign, while `q` is not corrupt. -/
def CliBad (s : KRSt W Tr VK SK Sec) (q : PartyId) (t : VK → Tr) (sg : Sig)
    (r : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) : Prop :=
  ∃ kp, r.1.lt q = some kp ∧ A.sig.verify kp.1 (t kp.1) sg = true ∧
    s.st.corrupt q = false ∧ t kp.1 ∉ s.log q

theorem kCliRecv_agr (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig) (sf : Sec)
    (y : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × S)
    (hy : ∀ r pe, s.st.recs x = some r → s.eph x = some pe →
      ¬ CliBad A s r.peer (fun vk => A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) vk) sg y.1) :
    AgrAt A O y (kCliRecv (Hs := Hs) A a0 false s x Y sg sf)
      (kCliRecv (Hs := Hs) A a0 true s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact fun _ => rfl
  rcases he : s.eph x with _ | pe
  · exact fun _ => rfl
  simp only
  by_cases hg : r.role = .initiator ∧ r.key.isNone = true
  swap
  · simp only [hg, ↓reduceIte]
    exact fun _ => rfl
  simp only [hg, and_self, ↓reduceIte]
  refine agrAt_ltProg A O s r.peer fun l s₁ hl hst hlog => ?_
  refine agrAt_hsSecrets A O _ _ _ (fun _ => rfl) fun hk => agrAt_fin A O _ _ _ _ fun sv => ?_
  by_cases hc2 : A.sig.verify l.1 (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1) sg = true ∧
      sf = sv ∧ (!true || s₁.st.corrupt r.peer ||
        decide (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1 ∈ s₁.log r.peer)) = true
  · have hc1 : A.sig.verify l.1 (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1) sg = true ∧
        sf = sv ∧ (!false || s₁.st.corrupt r.peer ||
          decide (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1 ∈ s₁.log r.peer)) = true :=
      ⟨hc2.1, hc2.2.1, by simp⟩
    rw [if_pos hc1, if_pos hc2]
    exact fun _ => rfl
  by_cases hc1 : A.sig.verify l.1 (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1) sg = true ∧
      sf = sv ∧ (!false || s₁.st.corrupt r.peer ||
        decide (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1 ∈ s₁.log r.peer)) = true
  · rw [if_pos hc1, if_neg hc2]
    have hcorr : s.st.corrupt r.peer = false := by
      rw [← hst]
      cases hcc : s₁.st.corrupt r.peer
      · rfl
      · exact absurd ⟨hc1.1, hc1.2.1, by simp [hcc]⟩ hc2
    have hmem : A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) l.1 ∉ s.log r.peer := by
      intro hm
      rw [← hlog] at hm
      exact hc2 ⟨hc1.1, hc1.2.1, by simp [hm]⟩
    have hbad : CliBad A s r.peer (fun vk => A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) vk) sg
        (s₁, TOut.cliFin none) := ⟨l, hl, hc1.1, hcorr, hmem⟩
    intro g
    rw [run_eq_zero_of_allRet A O _ _ ?hT y (hy r pe hr he) g,
      run_eq_zero_of_allRet A O _ _ ?hE y (hy r pe hr he) g]
    case hT => exact fun cf => allOK_appKeys _ _ a0 _ _ _ hbad fun k => ⟨l, hl, hc1.1, hcorr, hmem⟩
    case hE => exact hbad
  · rw [if_neg hc1, if_neg hc2]
    exact fun _ => rfl

end CliAgr

section Game

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The joint state of the handshake and the key-schedule game. -/
abbrev GSt (VK SK : Type) (π : Par (ℕ × W) Unit W W Tr Hs Sec) : Type :=
  KRSt W Tr VK SK Sec × (gksIdeal (tlsInst π)).State

/-- The oracle of the handshake over the key-schedule game with the key `key`. -/
noncomputable def Ost (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TOEv W Tr Sig Sec) : PMF (TOOut W VK SK Sig Sec × GSt VK SK π) :=
  (OracleAdv.run ((gksIdeal (tlsInst π)).oracle key)
    ((hsStep (Hs := Hs) A π.F.a0 f σ.1 e).toAdv A) σ.2).map fun x => (x.1.2, (x.1.1, x.2))

theorem gameKS_oracle (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TOEv W Tr Sig Sec) :
    (gameKS A π f).oracle key σ e = Ost A π f key σ e := by
  simp only [gameKS, KeyedGame.over, OracleAdv.simOracle, OProt.impl, hsKS, HProg.oprot, Ost,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.bind_map, PMF.map_bind, PMF.pure_map]
  rfl

end Game

section Fexe

variable {W Tr Hs VK SK Sig Sec α β : Type} [DecidableEq Tr]
  (A : KSAlg W Tr VK SK Sig Sec) {S : Type} (p : PartyId)
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

/-- **The run of an activation program inside the forger of `p`**: the key-schedule queries are
answered by the oracle `O` from the state `g`, a signature under the key of `p` is a query to
the signing oracle, and every other signature is sampled. -/
noncomputable def fexe : HProg W Tr Hs VK SK Sig Sec α → S →
    OracleAdv Tr Sig (α × S)
  | .ret a, g => .ret (a, g)
  | .ask q k, g => .rand (O g q) fun r => fexe (k r.1) r.2
  | .keygen _ k, g => .rand A.sig.keyDist fun l => fexe (k l) g
  | .sign pid sk t k, g =>
    if pid = p then .query t fun σ => fexe (k σ) g
    else .rand (A.sig.sign sk t) fun σ => fexe (k σ) g
  | .fin _ key _ t k, g => fexe (k (A.fin key t)) g

theorem fexe_marginal (sk : SK) (P : HProg W Tr Hs VK SK Sig Sec α)
    (hP : AllSign (fun pid k => pid = p → k = sk) P) (g : S) (L : List (Tr × Sig)) :
    (OracleAdv.run (signOracle A.sig sk) (fexe A p O P g) L).map Prod.fst =
      OracleAdv.run O (P.toAdv A) g := by
  induction P generalizing g L with
  | ret a =>
    simp only [fexe, HProg.toAdv, OracleAdv.run_ret, PMF.pure_map]
  | ask q k ih =>
    simp only [fexe, HProg.toAdv, OracleAdv.run_rand, OracleAdv.run_query, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (hP r.1) r.2 L)
  | keygen pid k ih =>
    simp only [fexe, HProg.toAdv, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun l => ih l (hP l) g L)
  | sign pid sk' t k ih =>
    by_cases hp : pid = p
    · subst hp
      have hk : sk' = sk := hP.1 rfl
      subst hk
      simp only [fexe, HProg.toAdv, ↓reduceIte, OracleAdv.run_query, OracleAdv.run_rand,
        signOracle, PMF.bind_map, PMF.map_bind, Function.comp_def]
      exact congrArg _ (funext fun σ => ih σ (hP.2 σ) g _)
    · simp only [fexe, HProg.toAdv, hp, ↓reduceIte, OracleAdv.run_rand, PMF.map_bind]
      exact congrArg _ (funext fun σ => ih σ (hP.2 σ) g L)
  | fin h key hon t k ih =>
    exact ih _ (hP _) g L

theorem fexe_noSign (sk : SK) (P : HProg W Tr Hs VK SK Sig Sec α)
    (hP : AllSign (fun pid _ => pid ≠ p) P) (g : S) (L : List (Tr × Sig)) :
    OracleAdv.run (signOracle A.sig sk) (fexe A p O P g) L =
      (OracleAdv.run O (P.toAdv A) g).map fun x => (x, L) := by
  induction P generalizing g L with
  | ret a =>
    simp only [fexe, HProg.toAdv, OracleAdv.run_ret, PMF.pure_map]
  | ask q k ih =>
    simp only [fexe, HProg.toAdv, OracleAdv.run_rand, OracleAdv.run_query, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (hP r.1) r.2 L)
  | keygen pid k ih =>
    simp only [fexe, HProg.toAdv, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun l => ih l (hP l) g L)
  | sign pid sk' t k ih =>
    have hp : pid ≠ p := hP.1
    simp only [fexe, HProg.toAdv, hp, ↓reduceIte, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun σ => ih σ (hP.2 σ) g L)
  | fin h key hon t k ih =>
    exact ih _ (hP _) g L

end Fexe

section Grows

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- The state `s'` extends `s`: every record of `s'` has the peer and role of a record of `s`,
and the corrupt parties, the signed transcripts and the key pairs of `s` persist. -/
def Grows (s s' : KRSt W Tr VK SK Sec) : Prop :=
  (∀ y r', s'.st.recs y = some r' → ∃ r, s.st.recs y = some r ∧ r.peer = r'.peer ∧
      r.role = r'.role) ∧
    (∀ q, s.st.corrupt q = true → s'.st.corrupt q = true) ∧
    (∀ q m, m ∈ s.log q → m ∈ s'.log q) ∧ (∀ q v, s.lt q = some v → s'.lt q = some v)

theorem Grows.refl' (s : KRSt W Tr VK SK Sec) : Grows s s :=
  ⟨fun _ r h => ⟨r, h, rfl, rfl⟩, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Grows.trans' {s₁ s₂ s₃ : KRSt W Tr VK SK Sec} (h₁ : Grows s₁ s₂) (h₂ : Grows s₂ s₃) :
    Grows s₁ s₃ := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := h₂
  refine ⟨fun y r' h => ?_, fun q h => b₂ q (b₁ q h), fun q m h => c₂ q m (c₁ q m h),
    fun q v h => d₂ q v (d₁ q v h)⟩
  obtain ⟨r, hr, hp, hro⟩ := a₂ y r' h
  obtain ⟨r₀, hr₀, hp₀, hro₀⟩ := a₁ y r hr
  exact ⟨r₀, hr₀, hp₀.trans hp, hro₀.trans hro⟩

theorem grows_of_fields {s s' : KRSt W Tr VK SK Sec} (h₁ : s'.st.recs = s.st.recs)
    (h₂ : s'.st.corrupt = s.st.corrupt) (h₃ : s'.lt = s.lt)
    (h₄ : ∀ q m, m ∈ s.log q → m ∈ s'.log q) : Grows s s' :=
  ⟨fun y r' h => ⟨r', by rw [← h₁]; exact h, rfl, rfl⟩, fun q h => by rw [h₂]; exact h, h₄,
    fun q v h => by rw [h₃]; exact h⟩

theorem grows_of_ltProg {s s₁ : KRSt W Tr VK SK Sec} (h₁ : s₁.st = s.st) (h₂ : s₁.log = s.log)
    (h₃ : ∀ r, s.lt r ≠ none → s₁.lt r = s.lt r) : Grows s s₁ :=
  ⟨fun y r' h => ⟨r', by rw [← h₁]; exact h, rfl, rfl⟩, fun q h => by rw [h₁]; exact h,
    fun q m h => by rw [h₂]; exact h,
    fun q v h => by rw [h₃ q (by simp [h])]; exact h⟩

theorem grows_kSetKey (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr)
    (t : Tr) : Grows s (kSetKey s x k h t) := by
  refine ⟨fun y r' hy => ?_, fun q hq => ?_, fun _ _ hm => hm, fun _ _ hv => hv⟩
  · simp only [kSetKey] at hy
    split at hy
    · rename_i r hr
      simp only [setRec] at hy
      by_cases hyx : y = x
      · subst hyx
        simp only [Function.update_self, Option.some.injEq] at hy
        subst hy
        exact ⟨r, hr, rfl, rfl⟩
      · rw [Function.update_of_ne hyx] at hy
        exact ⟨r', hy, rfl, rfl⟩
    · exact ⟨r', hy, rfl, rfl⟩
  · simp only [kSetKey]
    split
    · simpa [setRec] using hq
    · exact hq

theorem grows_corrupt (s : KRSt W Tr VK SK Sec) (q : PartyId) :
    Grows s { s with st := corruptStep s.st q } := by
  refine ⟨fun y r' hy => ⟨r', hy, rfl, rfl⟩, fun p hp => ?_, fun _ _ hm => hm, fun _ _ hv => hv⟩
  simp only [corruptStep]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [Function.update_of_ne hpq]; exact hp

end Grows

section Leaves

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem grows_log_update (s : KRSt W Tr VK SK Sec) (c : Tr) (z : PartyId) :
    ∀ q m, m ∈ s.log q → m ∈ (Function.update s.log z (c :: s.log z)) q := by
  intro q m hm
  by_cases hq : q = z
  · subst hq
    simp [hm]
  · rw [Function.update_of_ne hq]
    exact hm

theorem kSrvRecv_grows (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    AllRet (fun r => Grows s r.1) (kSrvRecv (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact Grows.refl' s
  · simp only
    split_ifs with hg
    · refine allOK_ltProg _ _ s x.2 fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      have hg1 : Grows s s₁ := grows_of_ltProg hst hlog hlt
      refine allOK_askShare _ _ hg1 fun Y => ⟨trivial, fun sg => ?_⟩
      refine allOK_hsSecrets _ _ _ _ _ (Grows.trans' hg1 (grows_of_fields rfl rfl rfl
        fun q m hm => hm)) fun hk => ?_
      intro sf cf
      exact Grows.trans' hg1 (grows_of_fields rfl rfl rfl (grows_log_update s₁ _ x.2))
    · exact Grows.refl' s

theorem kCliRecv_grows (f : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig)
    (sf : Sec) :
    AllRet (fun r => Grows s r.1) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact Grows.refl' s
  rcases he : s.eph x with _ | pe
  · exact Grows.refl' s
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s r.peer fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    have hg1 : Grows s s₁ := grows_of_ltProg hst hlog hlt
    refine allOK_hsSecrets _ _ _ _ _ hg1 fun hk => ?_
    intro sv
    beta_reduce
    split_ifs
    · intro cf
      exact allOK_appKeys _ _ _ _ _ _ hg1 fun k => Grows.trans' hg1 (grows_kSetKey s₁ x k _ _)
    · exact hg1
  · exact Grows.refl' s

theorem kSrvFin_grows (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    AllRet (fun r => Grows s r.1) (kSrvFin (Hs := Hs) A a0 s x cfin) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact Grows.refl' s
  rcases hs : s.srv x with _ | q
  · exact Grows.refl' s
  simp only
  split_ifs
  · exact allOK_appKeys _ _ _ _ _ _ (Grows.refl' s) fun k => grows_kSetKey s x k _ _
  · exact Grows.refl' s

theorem kHello_grows (s : KRSt W Tr VK SK Sec) (x : Inst) :
    AllRet (fun r => Grows s r.1) (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact Grows.refl' s
  simp only
  split_ifs
  · rcases he : s.eph x with _ | e
    · exact allOK_askShare _ _ (Grows.refl' s) fun X =>
        grows_of_fields rfl rfl rfl fun _ _ hm => hm
    · exact Grows.refl' s
  · exact Grows.refl' s

theorem kAdv_grows (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    AllRet (fun r => Grows s r.1) (kAdv (Hs := Hs) A a0 f s e) := by
  cases e with
  | idle => exact Grows.refl' s
  | poll =>
    exact grows_of_fields (by unfold pollStep; split <;> rfl) (by unfold pollStep; split <;> rfl)
      rfl fun _ _ hm => hm
  | kdf z => exact Grows.refl' s
  | pub q =>
    simp only [kAdv]
    refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    exact grows_of_ltProg hst hlog hlt
  | corrupt q =>
    simp only [kAdv]
    split_ifs
    · exact Grows.refl' s
    · refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      exact Grows.trans' (grows_of_ltProg hst hlog hlt) (grows_corrupt s₁ q)
  | hello sid pid => exact kHello_grows (Hs := Hs) (Sig := Sig) s (sid, pid)
  | srvRecv sid pid X => exact kSrvRecv_grows A a0 s (sid, pid) X
  | cliRecv sid pid Y sg sf => exact kCliRecv_grows A a0 f s (sid, pid) Y sg sf
  | srvFin sid pid cfin => exact kSrvFin_grows A a0 s (sid, pid) cfin

end Leaves

section NoSign

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem kCliRecv_allSign (ψ : PartyId → SK → Prop) (f : Bool) (s : KRSt W Tr VK SK Sec)
    (x : Inst) (Y : W) (sg : Sig) (sf : Sec) :
    AllSign ψ (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · trivial
  rcases he : s.eph x with _ | pe
  · trivial
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s r.peer fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    refine allOK_hsSecrets _ _ _ _ _ trivial fun hk => ?_
    intro sv
    beta_reduce
    split_ifs
    · intro cf
      exact allOK_appKeys _ _ _ _ _ _ trivial fun k => trivial
    · trivial
  · trivial

theorem kSrvFin_allSign (ψ : PartyId → SK → Prop) (s : KRSt W Tr VK SK Sec) (x : Inst)
    (cfin : Sec) : AllSign ψ (kSrvFin (Hs := Hs) A a0 s x cfin) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · trivial
  rcases hs : s.srv x with _ | q
  · trivial
  simp only
  split_ifs
  · exact allOK_appKeys _ _ _ _ _ _ trivial fun k => trivial
  · trivial

theorem kHello_allSign (ψ : PartyId → SK → Prop) (s : KRSt W Tr VK SK Sec) (x : Inst) :
    AllSign ψ (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · trivial
  simp only
  split_ifs
  · rcases he : s.eph x with _ | e
    · exact allOK_askShare _ _ trivial fun X => trivial
    · trivial
  · trivial

theorem kSrvRecv_noSign (p : PartyId) (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W)
    (hq : x.2 ≠ p ∨ ¬ SrvGate s x) :
    AllSign (fun pid _ => pid ≠ p) (kSrvRecv (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · trivial
  simp only
  split_ifs with hg
  · have hq' : x.2 ≠ p := hq.resolve_right fun h =>
      h ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2⟩
    refine allOK_ltProg _ _ s x.2 fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    refine allOK_askShare _ _ trivial fun Y => ⟨hq', fun sg => ?_⟩
    exact allOK_hsSecrets _ _ _ _ _ trivial fun hk => fun sf cf => trivial
  · trivial

theorem kAdv_noSign (p : PartyId) (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec)
    (hS : ¬ SignAt p s (.inr e)) :
    AllSign (fun pid _ => pid ≠ p) (kAdv (Hs := Hs) A a0 f s e) := by
  cases e with
  | idle => trivial
  | poll => trivial
  | kdf z => trivial
  | pub q =>
    simp only [kAdv]
    refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    trivial
  | corrupt q =>
    simp only [kAdv]
    split_ifs
    · trivial
    · refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      trivial
  | hello sid pid => exact kHello_allSign (Hs := Hs) (Sig := Sig) _ s (sid, pid)
  | srvRecv sid pid X =>
    refine kSrvRecv_noSign A a0 p s (sid, pid) X ?_
    by_cases hq : pid = p
    · exact Or.inr fun hg => hS ⟨hq, hg⟩
    · exact Or.inl hq
  | cliRecv sid pid Y sg sf => exact kCliRecv_allSign A a0 _ f s (sid, pid) Y sg sf
  | srvFin sid pid cfin => exact kSrvFin_allSign A a0 _ s (sid, pid) cfin

theorem hsStep_noSign (p : PartyId) (f : Bool) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) (hS : ¬ SignAt p s e) :
    AllSign (fun pid _ => pid ≠ p) (hsStep (Hs := Hs) A a0 f s e) := by
  rcases e with h | e
  · cases h <;> trivial
  · simp only [hsStep]
    exact allOK_bind _ _ _ _ _ (kAdv_noSign (Hs := Hs) A a0 p f s e hS) fun _ _ => trivial

end NoSign


section OstLift

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

@[simp] theorem modLt_modLt {W Tr VK SK Sec : Type} (p : PartyId) (v v' : Option (VK × SK))
    (s : KRSt W Tr VK SK Sec) : modLt p v (modLt p v' s) = modLt p v s := by
  simp [modLt]

/-- The joint state with the key pair of `p` set to `v`. -/
def modLtG (p : PartyId) (v : Option (VK × SK)) (σ : GSt VK SK π) : GSt VK SK π :=
  (modLt p v σ.1, σ.2)

@[simp] theorem modLtG_fst (p : PartyId) (v : Option (VK × SK)) (σ : GSt VK SK π) :
    (modLtG π p v σ).1 = modLt p v σ.1 := rfl
@[simp] theorem modLtG_snd (p : PartyId) (v : Option (VK × SK)) (σ : GSt VK SK π) :
    (modLtG π p v σ).2 = σ.2 := rfl

/-- **Naturality of the step of the game in the signing key of `p`.** -/
theorem Ost_nat (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π) (p : PartyId)
    (v : Option (VK × SK)) (e : TOEv W Tr Sig Sec)
    (hC : ¬ TrigAt p σ.1 e ∨ (Same p σ.1 v ∧ ¬ SignAt p σ.1 e)) :
    Ost A π f key (modLtG π p v σ) e =
      (Ost A π f key σ e).map fun x => (x.1, modLtG π p v x.2) := by
  unfold Ost
  rw [modLtG_fst, hsStep_nat A π.F.a0 f σ.1 p v e hC, run_toAdv_bind, PMF.map_bind]
  simp only [HProg.toAdv, OracleAdv.run_ret, PMF.pure_map, modLtG_snd]
  rw [PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-- **The trigger step of the game**: when the event triggers the key generation of `p`, the key
pair of `p` can be drawn first. -/
theorem Ost_trig (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π) (p : PartyId)
    (e : TOEv W Tr Sig Sec) (hk : σ.1.lt p = none) (hT : TrigAt p σ.1 e) :
    Ost A π f key σ e =
      A.sig.keyDist.bind fun l => Ost A π f key (modLtG π p (some l) σ) e := by
  unfold Ost
  rw [hsStep_trig A π.F.a0 f σ.1 p e hk hT]
  simp only [HProg.toAdv, OracleAdv.run_rand, PMF.map_bind, modLtG_fst]
  rfl

end OstLift


section RealFilt

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The transition at which the real and the filtered handshake differ, at a server `q`**: a
client session whose peer is the uncorrupt `q` accepts a CertificateVerify signature that
verifies under the key pair of `q` on a transcript that `q` did not sign. -/
def BadAtK (q : PartyId) (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × GSt VK SK π) : Prop :=
  ∃ sid pid Y sg sf r xs kp, e = .inr (.cliRecv sid pid Y sg sf) ∧
    σ.1.st.recs (sid, pid) = some r ∧ σ.1.eph (sid, pid) = some xs ∧ r.role = .initiator ∧
    r.key = none ∧ r.peer = q ∧ x.2.1.lt q = some kp ∧
    A.sig.verify kp.1 (A.trCert (A.tr1 sid pid q xs.2 Y) kp.1) sg = true ∧
    σ.1.st.corrupt q = false ∧ A.trCert (A.tr1 sid pid q xs.2 Y) kp.1 ∉ σ.1.log q

/-- A forbidden acceptance at some server. -/
def RealBadK (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × GSt VK SK π) : Prop :=
  ∃ q, BadAtK A π q σ e x

theorem map_apply_congr {α β : Type} (μ₁ μ₂ : PMF α) (φ : α → β) (x : β)
    (h : ∀ r, φ r = x → μ₁ r = μ₂ r) : μ₁.map φ x = μ₂.map φ x := by
  simp only [PMF.map_apply]
  refine tsum_congr fun r => ?_
  split_ifs with hr
  · exact h r hr.symm
  · rfl

theorem Ost_inr (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TEv W Tr Sig Sec) :
    Ost A π f key σ (.inr e) =
      (OracleAdv.run ((gksIdeal (tlsInst π)).oracle key)
        ((kAdv (Hs := Hs) A π.F.a0 f σ.1 e).toAdv A) σ.2).map
          fun r => ((Sum.inr r.1.2 : TOOut W VK SK Sig Sec), (r.1.1, r.2)) := by
  unfold Ost
  simp only [hsStep]
  rw [run_toAdv_bind, PMF.map_bind]
  simp only [HProg.toAdv, OracleAdv.run_ret, PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- **The real and the filtered handshake over the key-schedule game agree off the forbidden
acceptances.** -/
theorem real_eq_filtK (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TOEv W Tr Sig Sec) (x : TOOut W VK SK Sig Sec × GSt VK SK π)
    (hx : ¬ RealBadK A π σ e x) :
    Ost A π false key σ e x = Ost A π true key σ e x := by
  rcases e with h | e
  · rfl
  rw [Ost_inr, Ost_inr]
  cases e with
  | cliRecv sid pid Y sg sf =>
    by_cases hg : ∃ r pe, σ.1.st.recs (sid, pid) = some r ∧ σ.1.eph (sid, pid) = some pe ∧
        r.role = .initiator ∧ r.key = none
    · obtain ⟨r0, pe0, hr0, he0, hro, hk0⟩ := hg
      refine map_apply_congr _ _ _ _ fun r hr => ?_
      simp only [kAdv]
      refine kCliRecv_agr A π.F.a0 _ σ.1 (sid, pid) Y sg sf r (fun rr pe hr1 he1 hbad => hx ?_) σ.2
      rw [hr0] at hr1
      rw [he0] at he1
      cases hr1
      cases he1
      obtain ⟨kp, hkp, h2, h3, h4⟩ := hbad
      have hx1 : r.1.1 = x.2.1 := congrArg (fun z => z.2.1) hr
      refine ⟨r0.peer, sid, pid, Y, sg, sf, r0, pe0, kp, rfl, hr0, he0, hro, hk0, rfl, ?_, h2, h3, h4⟩
      rw [← hx1]
      exact hkp
    · have hk : kCliRecv (Hs := Hs) A π.F.a0 false σ.1 (sid, pid) Y sg sf =
          kCliRecv (Hs := Hs) A π.F.a0 true σ.1 (sid, pid) Y sg sf := by
        unfold kCliRecv
        rcases hr : σ.1.st.recs (sid, pid) with _ | r
        · rfl
        rcases he : σ.1.eph (sid, pid) with _ | pe
        · rfl
        simp only
        have hng : ¬ (r.role = .initiator ∧ r.key.isNone = true) := fun h =>
          hg ⟨r, pe, hr, he, h.1, by simpa using h.2⟩
        simp only [hng, ↓reduceIte]
      simp only [kAdv, hk]
  | _ => rfl

end RealFilt


section Hoist

variable {W Tr Hs VK SK Sig Sec α β : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) {S : Type}
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

theorem agrAt_askShare {y : α × S} {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : W → HProg W Tr Hs VK SK Sig Sec α} (hf : AgrAt A O y fail fail')
    (h : ∀ X, AgrAt A O y (k X) (k' X)) : AgrAt A O y (askShare fail k) (askShare fail' k') := by
  unfold askShare
  refine agrAt_ask A O _ fun a => ?_
  split
  exacts [h _, hf]

/-- A draw from `D` before an `askHdl` commutes with the query, when the failure branch does not
depend on the draw. -/
theorem hoist_askHdl (D : PMF β) (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (F : β → KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) (G : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α)
    (h : ∀ hd g, D.bind (fun b => OracleAdv.run O ((F b hd).toAdv A) g) =
      OracleAdv.run O ((G hd).toAdv A) g) (g : S) :
    D.bind (fun b => OracleAdv.run O ((askHdl q fail (F b)).toAdv A) g) =
      OracleAdv.run O ((askHdl q fail G).toAdv A) g := by
  unfold askHdl
  simp only [HProg.toAdv, OracleAdv.run_query]
  rw [PMF.bind_comm]
  congr 1
  funext r
  split
  · exact h _ _
  · simp [PMF.bind_const]

theorem hoist_askKey (D : PMF β) (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (F : β → Sec → Bool → HProg W Tr Hs VK SK Sig Sec α)
    (G : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α)
    (h : ∀ v hn g, D.bind (fun b => OracleAdv.run O ((F b v hn).toAdv A) g) =
      OracleAdv.run O ((G v hn).toAdv A) g) (g : S) :
    D.bind (fun b => OracleAdv.run O ((askKey q fail (F b)).toAdv A) g) =
      OracleAdv.run O ((askKey q fail G).toAdv A) g := by
  unfold askKey
  simp only [HProg.toAdv, OracleAdv.run_query]
  rw [PMF.bind_comm]
  congr 1
  funext r
  split
  · exact h _ _ _
  · simp [PMF.bind_const]

theorem hoist_hsSecrets (D : PMF β) (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (F : β → HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    (G : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    (h : ∀ hk g, D.bind (fun b => OracleAdv.run O ((F b hk).toAdv A) g) =
      OracleAdv.run O ((G hk).toAdv A) g) (g : S) :
    D.bind (fun b => OracleAdv.run O ((hsSecrets a0 sh t1 fail (F b)).toAdv A) g) =
      OracleAdv.run O ((hsSecrets a0 sh t1 fail G).toAdv A) g := by
  unfold hsSecrets
  refine hoist_askHdl A O D _ _ _ _ (fun _ => ?_) g
  iterate 4 refine hoist_askHdl A O D _ _ _ _ (fun _ => ?_)
  iterate 2 refine hoist_askKey A O D _ _ _ _ (fun _ _ => ?_)
  exact fun g => h _ g

end Hoist


section Reorder

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- `srvRecv` with the signature drawn after the handshake secrets: the program of `kSrvRecv`
with the signing node after `hsSecrets`, so that a server session that fails to derive the
secrets does not sign. -/
def kSrvRecvR (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.srv x).isNone then
      ltProg s x.2 fun l s₁ =>
        askShare (.ret (s₁, .srvMsg none)) fun Y =>
          hsSecrets a0 (s₁.cnt, X) (A.tr1 x.1 r.peer x.2 X Y)
            (.ret ({ s₁ with cnt := s₁.cnt + 1 }, .srvMsg none)) fun hk =>
            .sign x.2 l.2 (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) fun sg =>
              .fin hk.hS hk.sht hk.honS
                (A.trCV (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) sg) fun sf =>
                .fin hk.hC hk.cht hk.honC
                  (A.trSF (A.trCV (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) sg) sf) fun cf =>
                  .ret ({ s₁ with
                      cnt := s₁.cnt + 1
                      srv := Function.update s₁.srv x (some
                        (A.trSF (A.trCV (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) sg) sf,
                          hk.hs, cf))
                      log := Function.update s₁.log x.2
                        (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1 :: s₁.log x.2) },
                    .srvMsg (some (Y, l.1, sg, sf)))
    else .ret (s, .srvMsg none)
  | none => .ret (s, .srvMsg none)

/-- The activation of the handshake with `kSrvRecvR` at `srvRecv`. -/
def hsStepR (filt : Bool) (s : KRSt W Tr VK SK Sec) :
    TOEv W Tr Sig Sec →
      HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec)
  | .inr (.srvRecv sid pid X) =>
    (kSrvRecvR (Hs := Hs) A a0 s (sid, pid) X).bind fun p => .ret (p.1, .inr p.2)
  | e => hsStep A a0 filt s e

variable {S : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

theorem kSrvRecv_hoist (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W)
    (y : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × S) :
    AgrAt A O y (kSrvRecv (Hs := Hs) A a0 s x X) (kSrvRecvR (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv kSrvRecvR
  rcases hr : s.st.recs x with _ | r
  · exact fun _ => rfl
  simp only
  split_ifs with hg
  · refine agrAt_ltProg A O s x.2 fun l s₁ hl hst hlog => ?_
    refine agrAt_askShare A O (fun _ => rfl) fun Y => ?_
    intro g
    simp only [HProg.toAdv, OracleAdv.run_rand]
    refine congrArg (fun μ => μ y) (hoist_hsSecrets A O _ _ _ _ _ _ _ ?_ g)
    intro hk g'
    simp only [HProg.toAdv, OracleAdv.run_rand]
  · exact fun _ => rfl

theorem run_kSrvRecv_hoist (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) (g : S) :
    OracleAdv.run O ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A) g =
      OracleAdv.run O ((kSrvRecvR (Hs := Hs) A a0 s x X).toAdv A) g :=
  PMF.ext fun y => kSrvRecv_hoist A a0 O s x X y g

theorem run_hsStepR (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) (g : S) :
    OracleAdv.run O ((hsStepR (Hs := Hs) A a0 f s e).toAdv A) g =
      OracleAdv.run O ((hsStep (Hs := Hs) A a0 f s e).toAdv A) g := by
  rcases e with h | e
  · rfl
  cases e with
  | srvRecv sid pid X =>
    simp only [hsStepR, hsStep, kAdv, run_toAdv_bind]
    rw [run_kSrvRecv_hoist A a0 O]
  | _ => rfl

end Reorder


section Joint

variable {W Tr Hs VK SK Sig Sec α γ : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) {S : Type} (p : PartyId)
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S)) (sk : SK)
  (Φ : α → γ) (J : α → List (Tr × Sig) → List (Tr × Sig))

/-- **The forger program and the real program agree jointly with the signing log**: the run of
`Pf` in the forger of `p`, against the signing oracle of `sk` from the log `L`, has the law of
the run of `Pr` against `O`, with the log extended as `J` of the result, up to `Φ` of the
result. -/
def FJoint (Pf Pr : HProg W Tr Hs VK SK Sig Sec α) : Prop :=
  ∀ (g : S) (L : List (Tr × Sig)),
    (OracleAdv.run (signOracle A.sig sk) (fexe A p O Pf g) L).map
        (fun z => (Φ z.1.1, z.1.2, z.2)) =
      (OracleAdv.run O (Pr.toAdv A) g).map (fun z => (Φ z.1, z.2, J z.1 L))

theorem fjoint_ret (a a' : α) (hΦ : Φ a = Φ a') (hJ : ∀ L, J a' L = L) :
    FJoint A p O sk Φ J (.ret a : HProg W Tr Hs VK SK Sig Sec α) (.ret a') := by
  intro g L
  simp only [fexe, HProg.toAdv, OracleAdv.run_ret, PMF.pure_map, hΦ, hJ]

theorem fjoint_ask (q : KQ W Tr Hs Sec) {k k' : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ a, FJoint A p O sk Φ J (k a) (k' a)) :
    FJoint A p O sk Φ J (.ask q k) (.ask q k') := by
  intro g L
  simp only [fexe, HProg.toAdv, OracleAdv.run_rand, OracleAdv.run_query, PMF.map_bind]
  congr 1
  funext r
  exact h _ _ _

theorem fjoint_askHdl (q : KQ W Tr Hs Sec) {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α} (hf : FJoint A p O sk Φ J fail fail')
    (h : ∀ d, FJoint A p O sk Φ J (k d) (k' d)) :
    FJoint A p O sk Φ J (askHdl q fail k) (askHdl q fail' k') := by
  unfold askHdl
  refine fjoint_ask A p O sk Φ J q fun a => ?_
  split
  exacts [h _, hf]

theorem fjoint_askKey (q : KQ W Tr Hs Sec) {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α} (hf : FJoint A p O sk Φ J fail fail')
    (h : ∀ v b, FJoint A p O sk Φ J (k v b) (k' v b)) :
    FJoint A p O sk Φ J (askKey q fail k) (askKey q fail' k') := by
  unfold askKey
  refine fjoint_ask A p O sk Φ J q fun a => ?_
  split
  exacts [h _ _, hf]

theorem fjoint_askShare {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : W → HProg W Tr Hs VK SK Sig Sec α} (hf : FJoint A p O sk Φ J fail fail')
    (h : ∀ X, FJoint A p O sk Φ J (k X) (k' X)) :
    FJoint A p O sk Φ J (askShare fail k) (askShare fail' k') := by
  unfold askShare
  refine fjoint_ask A p O sk Φ J _ fun a => ?_
  split
  exacts [h _, hf]

theorem fjoint_hsSecrets (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    {fail fail' : HProg W Tr Hs VK SK Sig Sec α}
    {k k' : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α}
    (hf : FJoint A p O sk Φ J fail fail')
    (h : ∀ hk, FJoint A p O sk Φ J (k hk) (k' hk)) :
    FJoint A p O sk Φ J (hsSecrets a0 sh t1 fail k) (hsSecrets a0 sh t1 fail' k') := by
  unfold hsSecrets
  exact fjoint_askHdl A p O sk Φ J _ hf fun _ => fjoint_askHdl A p O sk Φ J _ hf fun _ =>
    fjoint_askHdl A p O sk Φ J _ hf fun _ => fjoint_askHdl A p O sk Φ J _ hf fun _ =>
    fjoint_askHdl A p O sk Φ J _ hf fun _ => fjoint_askKey A p O sk Φ J _ hf fun _ _ =>
    fjoint_askKey A p O sk Φ J _ hf fun _ _ => h _

/-- The signing node of `p` followed by deterministic Finished values and a result: the forger
queries the signing oracle, the real program samples a signature. -/
theorem fjoint_signLeaf (skf : SK) (t : Tr) {kf kr : Sig → HProg W Tr Hs VK SK Sig Sec α}
    (hleaf : ∀ σ, ∃ aF aR, (∀ g, fexe A p O (kf σ) g = .ret (aF, g)) ∧
      (kr σ).toAdv A = .ret aR ∧ Φ aF = Φ aR ∧ ∀ L, J aR L = L ++ [(t, σ)]) :
    FJoint A p O sk Φ J (.sign p skf t kf) (.sign p sk t kr) := by
  choose aF aR hf hr hΦ hJ using hleaf
  intro g L
  simp only [fexe, HProg.toAdv, ↓reduceIte, OracleAdv.run_query, OracleAdv.run_rand, signOracle,
    PMF.bind_map, PMF.map_bind, Function.comp_def, hf, hr, OracleAdv.run_ret, PMF.pure_map, hΦ, hJ]

end Joint


section ForgeJoint

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr) {S : Type} (p : PartyId)
  (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))

/-- The signing log of the forger of `p` with the key `pk` after a `srvRecv` of a server session
of `p` that answers its flight: the signed transcript and signature are appended to `L`. -/
def logNextK (pk : VK) (s : KRSt W Tr VK SK Sec) (L : List (Tr × Sig)) :
    TOEv W Tr Sig Sec → TOOut W VK SK Sig Sec → List (Tr × Sig)
  | .inr (.srvRecv sid q X), .inr (.srvMsg (some (Y, _, σ, _))) =>
    match s.st.recs (sid, q) with
    | some r =>
      if q = p ∧ r.role = .responder ∧ r.key.isNone = true ∧ (s.srv (sid, q)).isNone = true then
        L ++ [(A.trCert (A.tr1 sid r.peer p X Y) pk, σ)]
      else L
    | none => L
  | _, _ => L

theorem kSrvRecvR_joint (pk : VK) (sk skd : SK) (s : KRSt W Tr VK SK Sec) (sid : SessionId)
    (X : W) (hg : SrvGate s (sid, p)) :
    FJoint A p O sk (fun a : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec => (modLt p none a.1, a.2))
      (fun a L => logNextK A p pk s L (.inr (.srvRecv sid p X)) (.inr a.2))
      (kSrvRecvR (Hs := Hs) A a0 (modLt p (some (pk, skd)) s) (sid, p) X)
      (kSrvRecvR (Hs := Hs) A a0 (modLt p (some (pk, sk)) s) (sid, p) X) := by
  obtain ⟨r, hr, h1, h2, h3⟩ := hg
  have hg' : r.role = .responder ∧ r.key.isNone = true ∧ (s.srv (sid, p)).isNone = true :=
    ⟨h1, by simp [h2], by simp [h3]⟩
  unfold kSrvRecvR
  simp only [modLt_st, modLt_srv, hr, hg', and_self, ↓reduceIte]
  rw [ltProg_of_some (modLt p (some (pk, skd)) s) p (pk, skd) (by simp),
    ltProg_of_some (modLt p (some (pk, sk)) s) p (pk, sk) (by simp)]
  refine fjoint_askShare A p O sk _ _ (fjoint_ret A p O sk _ _ _ _ ?_ ?_) fun Y => ?_
  · simp [modLt]
  · intro L
    simp [logNextK]
  refine fjoint_hsSecrets A p O sk _ _ _ _ _ (fjoint_ret A p O sk _ _ _ _ ?_ ?_) fun hk => ?_
  · simp [modLt]
  · intro L
    simp [logNextK]
  refine fjoint_signLeaf A p O sk _ _ _ _ fun σ => ⟨_, _, fun g => rfl, rfl, ?_, fun L => ?_⟩
  · simp [modLt]
  · simp [logNextK, hr, hg']

end ForgeJoint


section ForgerLemmas

variable {W Tr Hs VK SK Sig Sec α β : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem fexe_bind_ret {S : Type} (p : PartyId)
    (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S)) (w : α → β)
    (P : HProg W Tr Hs VK SK Sig Sec α) (g : S) :
    fexe A p O (P.bind fun a => .ret (w a)) g = (fexe A p O P g).bind fun z => .ret (w z.1, z.2) := by
  induction P generalizing g with
  | ret a => simp [HProg.bind, fexe, OracleAdv.bind]
  | ask q k ih =>
    simp only [HProg.bind_ask, fexe, OracleAdv.bind]
    congr 1
    funext r
    exact ih _ _
  | keygen pid k ih =>
    simp only [HProg.bind_keygen, fexe, OracleAdv.bind]
    congr 1
    funext l
    exact ih _ _
  | sign pid sk t k ih =>
    by_cases hp : pid = p <;>
    · simp only [HProg.bind_sign, fexe, hp, ↓reduceIte, OracleAdv.bind]
      congr 1 with σ
      exact ih _ _
  | fin h key hon t k ih =>
    simp only [HProg.bind_fin, fexe]
    exact ih _ _

theorem signAt_modLt (p q : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) : SignAt p (modLt q v s) e ↔ SignAt p s e := by
  rcases e with h | e
  · rfl
  cases e <;> simp [SignAt, SrvGate]

theorem kSrvRecvR_noSign (p : PartyId) (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W)
    (hq : x.2 ≠ p ∨ ¬ SrvGate s x) :
    AllSign (fun pid _ => pid ≠ p) (kSrvRecvR (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecvR
  rcases hr : s.st.recs x with _ | r
  · trivial
  simp only
  split_ifs with hg
  · have hq' : x.2 ≠ p := hq.resolve_right fun h =>
      h ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2⟩
    refine allOK_ltProg _ _ s x.2 fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    refine allOK_askShare _ _ trivial fun Y => ?_
    exact allOK_hsSecrets _ _ _ _ _ trivial fun hk => ⟨hq', fun sg sf cf => trivial⟩
  · trivial

theorem hsStepR_noSign (p : PartyId) (f : Bool) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) (hS : ¬ SignAt p s e) :
    AllSign (fun pid _ => pid ≠ p) (hsStepR (Hs := Hs) A a0 f s e) := by
  rcases e with h | e
  · exact hsStep_noSign (Hs := Hs) A a0 p f s (.inl h) hS
  cases e with
  | srvRecv sid pid X =>
    simp only [hsStepR]
    refine allOK_bind _ _ _ _ _ (kSrvRecvR_noSign A a0 p s (sid, pid) X ?_) fun _ _ => trivial
    by_cases hq : pid = p
    · exact Or.inr fun hg => hS ⟨hq, hg⟩
    · exact Or.inl hq
  | _ => exact hsStep_noSign (Hs := Hs) A a0 p f s _ hS

end ForgerLemmas


section Forger

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A signing key of the scheme of `A`: the key generation at some coins. -/
noncomputable def skDummyK : SK := (A.sig.keygen (Classical.arbitrary A.sig.KR)).2

/-- **A step of the filtered handshake over the key-schedule game simulated by the forger of
`p`** with the challenge key `pk`, against the game with key `key`: the program of the step runs
with the key pair `(pk, skDummyK A)` in place for `p`, a signature of `p` is a query to the
signing oracle, and the key pair of `p` is removed from the state afterwards. -/
noncomputable def forgeStepKS (p : PartyId) (pk : VK) (key : (gksIdeal (tlsInst π)).Key)
    (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec) :
    OracleAdv Tr Sig (TOOut W VK SK Sig Sec × GSt VK SK π) :=
  (fexe A p ((gksIdeal (tlsInst π)).oracle key)
    (hsStepR (Hs := Hs) A π.F.a0 true (modLt p (some (pk, skDummyK A)) σ.1) e) σ.2).bind
    fun r => .ret (r.1.2, (modLt p none r.1.1, r.2))

/-- The forgery found at a step: a transcript and a CertificateVerify signature that verifies
under `pk`, delivered to a client session with peer `p`, `p` not corrupt, on a transcript that
`p` did not sign. -/
noncomputable def forgeryAtK (p : PartyId) (pk : VK) (s : KRSt W Tr VK SK Sec) :
    TOEv W Tr Sig Sec → Option (Tr × Sig)
  | .inr (.cliRecv sid pid Y sg _) =>
    match s.st.recs (sid, pid), s.eph (sid, pid) with
    | some r, some xs =>
      if r.role = .initiator ∧ r.key = none ∧ r.peer = p ∧
          A.sig.verify pk (A.trCert (A.tr1 sid pid p xs.2 Y) pk) sg = true ∧
          s.st.corrupt p = false ∧ A.trCert (A.tr1 sid pid p xs.2 Y) pk ∉ s.log p then
        some (A.trCert (A.tr1 sid pid p xs.2 Y) pk, sg)
      else none
    | _, _ => none
  | _ => none

/-- **The loop of the forger** of `p` with the challenge key `pk` against the game with key
`key`: it runs the oracle adversary `B` against the simulated filtered world and stops at the
first forgery; without a forgery it asks the signing oracle at `m₀` and outputs the answer. -/
noncomputable def forgeLoopKS (p : PartyId) (pk : VK) (key : (gksIdeal (tlsInst π)).Key)
    (m₀ : Tr) :
    OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool → GSt VK SK π →
      OracleAdv Tr Sig (Tr × Sig) :=
  stopRed (forgeStepKS A π p pk key) (fun t e => forgeryAtK A p pk t.1 e)
    (.query m₀ fun σ => .ret (m₀, σ))

/-- **The forger of the server `p`** against the signature scheme of `A`, for the oracle
adversary `B` of the handshake: it samples the key of the key-schedule game and runs
`forgeLoopKS` from the initial state. -/
noncomputable def tlsForgeRedKS (p : PartyId)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) (vk : VK) :
    OracleAdv Tr Sig (Tr × Sig) :=
  .rand (gksIdeal (tlsInst π)).keyDist fun key =>
    forgeLoopKS A π p vk key π.F.a0 B (kInit, (gksIdeal (tlsInst π)).init)

open Classical in
/-- **The bound of the signatures** at the oracle adversary `B` and the finite set of servers
`P`: the sum over `P` of the EUF-CMA advantages of the forgers, when `B` names only servers of
`P`, and `⊤` otherwise. -/
noncomputable def tlsSigBoundKS (P : Finset PartyId)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) : ℝ≥0∞ :=
  if SrvNamesIn P B then
    ∑ p ∈ P, eufcmaAdvantage A.sig.toSigScheme (toEUFAdversary (tlsForgeRedKS A π p B))
  else ⊤

theorem logNextK_of_not_signAt (p : PartyId) (pk : VK) (s : KRSt W Tr VK SK Sec)
    (L : List (Tr × Sig)) (e : TOEv W Tr Sig Sec) (o : TOOut W VK SK Sig Sec)
    (hS : ¬ SignAt p s e) : logNextK A p pk s L e o = L := by
  unfold logNextK
  split
  · rename_i sid q X Y _ σ _ _
    split
    · rename_i r hr
      split_ifs with hc
      · obtain ⟨rfl, hg⟩ := hc
        exact absurd ⟨rfl, r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2⟩ hS
      · rfl
    · rfl
  · rfl

/-- **The forger simulates the filtered game, one step.** -/
theorem run_forgeStepKS (p : PartyId) (pk : VK) (sk : SK)
    (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec)
    (L : List (Tr × Sig)) (he : ¬ (e = .inr (.corrupt p) ∧ kPending σ.1 p = false)) :
    OracleAdv.run (signOracle A.sig sk) (forgeStepKS A π p pk key σ e) L =
      (Ost A π true key (modLtG π p (some (pk, sk)) σ) e).map fun x =>
        ((x.1, modLtG π p none x.2), logNextK A p pk σ.1 L e x.1) := by
  unfold forgeStepKS
  rw [OracleAdv.run_bind]
  by_cases hS : SignAt p σ.1 e
  · rcases e with h | e
    · exact hS.elim
    cases e with
    | corrupt q =>
      obtain ⟨hq, hP⟩ := hS
      subst q
      exact absurd ⟨rfl, hP⟩ he
    | srvRecv sid q X =>
      obtain ⟨hq, hg⟩ := hS
      subst q
      have hJ := kSrvRecvR_joint A π.F.a0 p ((gksIdeal (tlsInst π)).oracle key) pk sk (skDummyK A) σ.1 sid X hg
      simp only [hsStepR]
      rw [fexe_bind_ret A p _ (fun a : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec =>
        (a.1, (Sum.inr a.2 : TOOut W VK SK Sig Sec)))]
      simp only [OracleAdv.run_bind, OracleAdv.run_ret, PMF.bind_bind, PMF.pure_bind]
      have h2 := hJ σ.2 L
      refine (PMF.bind_pure_comp (fun a : ((KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) ×
          (gksIdeal (tlsInst π)).State) × List (Tr × Sig) =>
          (((Sum.inr a.1.1.2 : TOOut W VK SK Sig Sec), (modLt p none a.1.1.1, a.1.2)), a.2))
        _).trans ?_
      have h3 : (OracleAdv.run (signOracle A.sig sk)
          (fexe A p ((gksIdeal (tlsInst π)).oracle key)
            (kSrvRecvR A π.F.a0 (modLt p (some (pk, skDummyK A)) σ.1) (sid, p) X) σ.2) L).map
          (fun a => ((Sum.inr a.1.1.2, (modLt p none a.1.1.1, a.1.2)), a.2)) =
          ((OracleAdv.run (signOracle A.sig sk)
            (fexe A p ((gksIdeal (tlsInst π)).oracle key)
              (kSrvRecvR A π.F.a0 (modLt p (some (pk, skDummyK A)) σ.1) (sid, p) X) σ.2) L).map
            (fun z => ((modLt p none z.1.1.1, z.1.1.2), z.1.2, z.2))).map
            (fun w => (((Sum.inr w.1.2 : TOOut W VK SK Sig Sec), (w.1.1, w.2.1)), w.2.2)) := by
        rw [PMF.map_comp]
        rfl
      rw [h3, h2, PMF.map_comp, Ost_inr]
      simp only [kAdv, modLtG_fst, modLtG_snd]
      rw [run_kSrvRecv_hoist A π.F.a0, PMF.map_comp]
      rfl
    | _ => exact hS.elim
  · have hnS : ¬ SignAt p (modLt p (some (pk, skDummyK A)) σ.1) e := fun h =>
      hS ((signAt_modLt p p _ σ.1 e).mp h)
    rw [fexe_noSign A p _ sk _ (hsStepR_noSign A π.F.a0 p true _ e hnS), PMF.bind_map]
    have hm : modLtG π p (some (pk, sk)) σ =
        modLtG π p (some (pk, sk)) (modLtG π p (some (pk, skDummyK A)) σ) := by
      simp [modLtG, modLt]
    have hC : ¬ TrigAt p (modLtG π p (some (pk, skDummyK A)) σ).1 e ∨
        (Same p (modLtG π p (some (pk, skDummyK A)) σ).1 (some (pk, sk)) ∧
          ¬ SignAt p (modLtG π p (some (pk, skDummyK A)) σ).1 e) :=
      Or.inr ⟨⟨(pk, skDummyK A), (pk, sk), by simp [modLtG, modLt], rfl, rfl⟩, hnS⟩
    rw [hm, Ost_nat A π true key (modLtG π p (some (pk, skDummyK A)) σ) p (some (pk, sk)) e hC,
      PMF.map_comp]
    simp only [logNextK_of_not_signAt A p pk _ L e _ hS]
    unfold Ost
    rw [← run_hsStepR A π.F.a0 _ true _ e, PMF.map_comp]
    simp only [OracleAdv.run_ret, Function.comp_def, modLtG, modLt_modLt]
    exact PMF.bind_pure_comp _ _

end Forger


section OstSupport

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem modLt_eq_self (p : PartyId) (v : VK × SK) (s : KRSt W Tr VK SK Sec)
    (h : s.lt p = some v) : modLt p (some v) s = s := by
  simp only [modLt, ← h, Function.update_eq_self]

@[simp] theorem modLt_lt_self (p : PartyId) (v : VK × SK) (s : KRSt W Tr VK SK Sec) :
    (modLt p (some v) s).lt p = some v := by
  simp [modLt]

theorem Ost_inl (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π) (h : HEv) :
    Ost A π f key σ (.inl h) =
      PMF.pure ((Sum.inl (kHon σ.1 h).1 : TOOut W VK SK Sig Sec), ((kHon σ.1 h).2, σ.2)) := by
  simp [Ost, hsStep, HProg.toAdv, OracleAdv.run_ret, PMF.pure_map]

theorem kHon_keep (s : KRSt W Tr VK SK Sec) (h : HEv) :
    (kHon s h).2.lt = s.lt ∧ (kHon s h).2.log = s.log ∧
      ∀ q, s.st.corrupt q = true → (kHon s h).2.st.corrupt q = true := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split_ifs
    · refine ⟨rfl, rfl, fun q hq => ?_⟩
      simp only [addSession]
      split_ifs <;> exact hq
    · exact ⟨rfl, rfl, fun q hq => hq⟩
  | getKey sid pid => exact ⟨rfl, rfl, fun q hq => hq⟩

theorem Ost_grows (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TEv W Tr Sig Sec) (x : TOOut W VK SK Sig Sec × GSt VK SK π)
    (hx : x ∈ (Ost A π f key σ (.inr e)).support) : Grows σ.1 x.2.1 := by
  rw [Ost_inr, PMF.support_map] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  exact support_run_toAdv A _ (fun r => Grows σ.1 r.1) _
    (kAdv_grows (Hs := Hs) A π.F.a0 f σ.1 e) σ.2 r hr

/-- A step keeps the key pairs, the corruptions and the signed transcripts. -/
theorem Ost_keep (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TOEv W Tr Sig Sec) (x : TOOut W VK SK Sig Sec × GSt VK SK π)
    (hx : x ∈ (Ost A π f key σ e).support) :
    (∀ q v, σ.1.lt q = some v → x.2.1.lt q = some v) ∧
      (∀ q, σ.1.st.corrupt q = true → x.2.1.st.corrupt q = true) ∧
      (∀ q m, m ∈ σ.1.log q → m ∈ x.2.1.log q) := by
  rcases e with h | e
  · rw [Ost_inl, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    obtain ⟨h1, h2, h3⟩ := kHon_keep σ.1 h
    exact ⟨fun q v hv => by simpa [h1] using hv, h3, fun q m hm => by simpa [h2] using hm⟩
  · obtain ⟨-, h2, h3, h4⟩ := Ost_grows A π f key σ e x hx
    exact ⟨h4, h2, h3⟩

end OstSupport


section ForgeryLemmas

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Hs] in
theorem forgeryAtK_some (p : PartyId) (pk : VK) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) (f : Tr × Sig) (h : forgeryAtK A p pk s e = some f) :
    ∃ sid pid Y sg sf, e = .inr (.cliRecv sid pid Y sg sf) ∧ f.2 = sg ∧
      A.sig.verify pk f.1 f.2 = true ∧ f.1 ∉ s.log p := by
  rcases e with h' | a
  · simp [forgeryAtK] at h
  cases a with
  | cliRecv sid pid Y sg sf =>
    simp only [forgeryAtK] at h
    split at h
    · split_ifs at h with hc
      cases h
      exact ⟨sid, pid, Y, sg, sf, rfl, rfl, hc.2.2.2.1, hc.2.2.2.2.2⟩
    · cases h
  | _ => simp [forgeryAtK] at h

/-- A forbidden acceptance at `p` from a state with the key pair `(pk, sk)` of `p` is a forgery
found by the forger. -/
theorem forgeryAtK_of_badAt (p : PartyId) (pk : VK) (sk : SK)
    (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × GSt VK SK π)
    (hx : x ∈ (Ost A π true key (modLtG π p (some (pk, sk)) σ) e).support)
    (h : BadAtK A π p (modLtG π p (some (pk, sk)) σ) e x) : forgeryAtK A p pk σ.1 e ≠ none := by
  obtain ⟨sid, pid, Y, sg, sf, r, xs, kp, rfl, hr, he, hro, hk, hpe, hlt, hv, hc, hn⟩ := h
  have hkp : kp = (pk, sk) := by
    have := (Ost_keep A π true key _ _ x hx).1 p (pk, sk) (by simp [modLtG])
    rw [hlt] at this
    exact Option.some.inj this
  subst hkp hpe
  simp only [modLtG_fst, modLt_st, modLt_eph, modLt_log] at hr he hc hn
  simp [forgeryAtK, hr, he, hro, hk, hv, hc, hn]

end ForgeryLemmas


section LogMem

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A server session of `p` that answers its flight has the transcript that it signed in the log
of `p`. -/
theorem kSrvRecv_log (p : PartyId) (pk : VK) (sk' : SK) (s : KRSt W Tr VK SK Sec)
    (hs : s.lt p = some (pk, sk')) (sid : SessionId) (X : W) (r0 : Rec (TKey Sec))
    (hr0 : s.st.recs (sid, p) = some r0) :
    AllRet (fun r : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec =>
      ∀ Y vk sg sf, r.2 = .srvMsg (some (Y, vk, sg, sf)) →
        vk = pk ∧ A.trCert (A.tr1 sid r0.peer p X Y) pk ∈ r.1.log p)
      (kSrvRecv (Hs := Hs) A π.F.a0 s (sid, p) X) := by
  unfold kSrvRecv
  simp only [hr0]
  split_ifs with hg
  · refine allOK_ltProg _ _ s p fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    have hl' : l = (pk, sk') := by
      have h1 := hlt p (by simp [hs])
      rw [hs, hl] at h1
      exact Option.some.inj h1
    subst hl'
    refine allOK_askShare _ _ (fun Y vk sg sf h => by cases h) fun Y => ⟨trivial, fun sg => ?_⟩
    refine allOK_hsSecrets _ _ _ _ _ (fun Y vk sg sf h => by cases h) fun hk => ?_
    intro sf cf Y' vk sg' sf' h
    simp only [TOut.srvMsg.injEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    simp
  · intro Y vk sg sf h
    cases h

/-- **The signing log of the forger stays inside the log of `p`.** -/
theorem logNextK_mem (p : PartyId) (pk : VK) (sk : SK) (key : (gksIdeal (tlsInst π)).Key)
    (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec) (L : List (Tr × Sig))
    (hL : ∀ y ∈ L, y.1 ∈ σ.1.log p) (x : TOOut W VK SK Sig Sec × GSt VK SK π)
    (hx : x ∈ (Ost A π true key (modLtG π p (some (pk, sk)) σ) e).support) :
    ∀ y ∈ logNextK A p pk σ.1 L e x.1, y.1 ∈ x.2.1.log p := by
  have hkeep : ∀ y ∈ L, y.1 ∈ x.2.1.log p := fun y hy =>
    (Ost_keep A π true key _ e x hx).2.2 p _ (hL y hy)
  intro y hy
  rcases e with h | e
  · simp only [logNextK] at hy
    exact hkeep y hy
  · rw [Ost_inr, PMF.support_map] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    cases e with
    | srvRecv sid q X =>
      unfold logNextK at hy
      obtain ⟨⟨s', o⟩, g'⟩ := r
      simp only at hy ⊢
      cases o with
      | srvMsg m =>
        cases m with
        | none => simp only at hy; exact hkeep y hy
        | some t =>
          obtain ⟨Y, vk, sg, sf⟩ := t
          simp only at hy
          rcases hrec : σ.1.st.recs (sid, q) with _ | r0
          · simp only [hrec] at hy; exact hkeep y hy
          simp only [hrec] at hy
          split_ifs at hy with hc
          · obtain ⟨hqp, hrole, hkey, hsrv⟩ := hc
            subst q
            rcases List.mem_append.mp hy with hy | hy
            · exact hkeep y hy
            · rw [List.mem_singleton] at hy
              subst hy
              simp only [kAdv, modLtG_fst, modLtG_snd] at hr
              exact (support_run_toAdv A _ _ _ (kSrvRecv_log A π p pk sk _ (by simp) sid X r0
                (by simpa using hrec)) _ _ hr Y vk sg sf rfl).2
          · exact hkeep y hy
      | _ => simp only at hy; exact hkeep y hy
    | _ =>
      simp only [logNextK] at hy
      exact hkeep y hy

end LogMem



section FlagChain

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem kAdv_corrupt_corrupt (f : Bool) (s : KRSt W Tr VK SK Sec) (p : PartyId)
    (hP : kPending s p = false) :
    AllRet (fun r : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec => r.1.st.corrupt p = true)
      (kAdv (Hs := Hs) A π.F.a0 f s (.corrupt p)) := by
  simp only [kAdv, hP, Bool.false_eq_true, ↓reduceIte]
  refine allOK_ltProg _ _ s p fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
  simp [AllOK, corruptStep]

open Classical in
/-- **After the corruption of `p` no forbidden acceptance at `p` happens.** -/
theorem flag_zero_of_corruptK (p : PartyId) (key : (gksIdeal (tlsInst π)).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) (σ : GSt VK SK π)
    (hs : σ.1.st.corrupt p = true) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
        (σ, false)).toOuterMeasure {y | y.2.2 = true} = 0 := by
  refine le_antisymm ?_ zero_le
  refine (OracleAdv.run_flagWhen_le_of_inv (Ost A π true key) (BadAtK A π p) (fun _ _ _ => False)
    (fun t => t.1.st.corrupt p = true) (fun t d ht x hx => Or.inr ⟨?_, ?_⟩) B σ hs).trans
      (run_flagWhen_false (Ost A π true key) B σ).le
  · rintro ⟨sid, pid, Y, sg, sf, r, xs, kp, -, -, -, -, -, -, -, -, hc, -⟩
    rw [ht] at hc
    cases hc
  · exact (Ost_keep A π true key t d x hx).2.1 p ht

end FlagChain


section FlagForge

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

open Classical in
/-- **The forger simulates the filtered game.** From a state with the signing log `L` of
transcripts all signed by `p`, the probability that the filtered game with the key pair
`(pk, sk)` in place for `p` makes a forbidden acceptance at `p` is at most the probability that
the loop of the forger, run against the signing oracle of `sk` from `L`, outputs a fresh message
with a signature that verifies under `pk`. -/
theorem flag_le_forgeKS (p : PartyId) (pk : VK) (sk : SK) (key : (gksIdeal (tlsInst π)).Key)
    (m₀ : Tr) (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool)
    (σ : GSt VK SK π) (L : List (Tr × Sig)) (hL : ∀ y ∈ L, y.1 ∈ σ.1.log p) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
        (modLtG π p (some (pk, sk)) σ, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (signOracle A.sig sk) (forgeLoopKS A π p pk key m₀ B σ) L).toOuterMeasure
        {x | (A.sig.verify pk x.1.1 x.1.2 && !(x.2.map Prod.fst).contains x.1.1) = true} := by
  induction B generalizing σ L with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    simp
  | rand μ k ih =>
    rw [OracleAdv.run_rand, forgeLoopKS, stopRed, ← forgeLoopKS, OracleAdv.run_rand,
      PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b σ L hL) _
  | query e k ih =>
    by_cases hc : e = .inr (.corrupt p) ∧ kPending σ.1 p = false
    · obtain ⟨rfl, hP⟩ := hc
      refine le_of_eq_of_le ?_ zero_le
      rw [OracleAdv.run_query, PMF.toOuterMeasure_bind_apply]
      refine ENNReal.tsum_eq_zero.mpr fun x => ?_
      by_cases hx : x ∈ (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)
        (modLtG π p (some (pk, sk)) σ, false) (.inr (.corrupt p))).support
      · simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have hb : ¬ BadAtK A π p (modLtG π p (some (pk, sk)) σ) (.inr (.corrupt p)) y := by
          rintro ⟨sid, pid, Y, sg, sf, r, xs, kp, h, -⟩
          cases h
        have hcor : y.2.1.st.corrupt p = true := by
          rw [Ost_inr, PMF.support_map] at hy
          obtain ⟨r, hr, rfl⟩ := hy
          exact support_run_toAdv A _ _ _ (kAdv_corrupt_corrupt A π true _ p (by simpa using hP))
            _ r hr
        simp only [hb, decide_false, Bool.or_false]
        rw [flag_zero_of_corruptK A π p key (k y.1) y.2 hcor, mul_zero]
      · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hx, zero_mul]
    rw [OracleAdv.run_query, forgeLoopKS, stopRed, ← forgeLoopKS, OracleAdv.run_bind,
      run_forgeStepKS A π p pk sk key σ e L hc, PMF.bind_map]
    rcases hf : forgeryAtK A p pk σ.1 e with _ | f
    · simp only [OracleAdv.flagWhen, PMF.bind_map]
      rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine ENNReal.tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ (Ost A π true key (modLtG π p (some (pk, sk)) σ) e).support
      · refine mul_le_mul_right ?_ _
        have hb : ¬ BadAtK A π p (modLtG π p (some (pk, sk)) σ) e x := fun h =>
          forgeryAtK_of_badAt A π p pk sk key σ e x hx h hf
        have hxk := (Ost_keep A π true key _ e x hx).1 p (pk, sk) (by simp [modLtG])
        have hx2 : modLtG π p (some (pk, sk)) (modLtG π p none x.2) = x.2 := by
          simp only [modLtG, modLt_modLt]
          rw [modLt_eq_self p (pk, sk) _ hxk]
        have := ih x.1 (modLtG π p none x.2) (logNextK A p pk σ.1 L e x.1)
          (logNextK_mem A π p pk sk key σ e L hL x hx)
        rw [hx2] at this
        simpa [hb] using this
      · rw [PMF.apply_eq_zero_iff _ _ |>.mpr hx, zero_mul, zero_mul]
    · obtain ⟨sid, pid, Y, sg, sf, rfl, -, hv, hs⟩ := forgeryAtK_some A p pk σ.1 _ f hf
      have hnot : ∀ σ', (f.1, σ') ∉ L := fun σ' h => hs (hL (f.1, σ') h)
      refine (toOuterMeasure_le_one _ _).trans (le_of_eq ?_)
      rw [eq_comm, PMF.toOuterMeasure_apply_eq_one_iff]
      intro y hy
      simp only [PMF.mem_support_bind_iff, OracleAdv.run_ret] at hy
      obtain ⟨x, -, hy⟩ := hy
      simp only [Function.comp_apply, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      simp [logNextK, hv, hnot]

end FlagForge


section FlagLazy

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem modLt_none_self (p : PartyId) (s : KRSt W Tr VK SK Sec) (h : s.lt p = none) :
    modLt p none s = s := by
  simp only [modLt, ← h, Function.update_eq_self]

theorem badAtK_modLtG (q p : PartyId) (v : Option (VK × SK)) (σ : GSt VK SK π)
    (e : TOEv W Tr Sig Sec) (x : TOOut W VK SK Sig Sec × GSt VK SK π) :
    BadAtK A π q (modLtG π p v σ) e x ↔ BadAtK A π q σ e x := by
  simp [BadAtK, modLtG, modLt]

theorem trigAt_modLt (p q : PartyId) (v : Option (VK × SK)) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) : TrigAt p (modLt q v s) e ↔ TrigAt p s e := by
  rcases e with h | e
  · rfl
  cases e <;> simp [TrigAt, SrvGate, CliGate]

theorem trigAt_of_badAtK (p : PartyId) (σ : GSt VK SK π) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × GSt VK SK π) (h : BadAtK A π p σ e x) : TrigAt p σ.1 e := by
  obtain ⟨sid, pid, Y, sg, sf, r, xs, kp, rfl, hr, he, hro, hk, hpe, -⟩ := h
  exact ⟨r, xs, hr, he, hro, by simp [hk], hpe⟩

/-- Away from the trigger events a step keeps the key pair of `p` absent. -/
theorem Ost_lt_none (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (p : PartyId) (e : TOEv W Tr Sig Sec) (hk : σ.1.lt p = none) (hT : ¬ TrigAt p σ.1 e)
    (x : TOOut W VK SK Sig Sec × GSt VK SK π) (hx : x ∈ (Ost A π f key σ e).support) :
    x.2.1.lt p = none := by
  have hσ : modLtG π p none σ = σ := by
    simp only [modLtG, modLt_none_self p σ.1 hk]
  have h := Ost_nat A π f key σ p none e (Or.inl hT)
  rw [hσ] at h
  rw [h, PMF.support_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp [modLtG, modLt]

open Classical in
/-- **The key pair of `p` drawn at the start.** The probability that the filtered game makes a
forbidden acceptance at `p` is the average over the key pair of `p` of that probability from the
state with the key pair in place. -/
theorem flag_lazyKS (p : PartyId) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (hσ : σ.1.lt p = none)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
        (σ, false)).toOuterMeasure {y | y.2.2 = true} =
      ∑' kr, PMF.uniformFintype A.sig.KR kr *
        (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
          (modLtG π p (some (A.sig.keygen kr)) σ, false)).toOuterMeasure {y | y.2.2 = true} := by
  have h := run_map_obs_eq_bind_run_set_of_trigger A.sig.keyDist
    (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key))
    (fun kp (s : GSt VK SK π × Bool) => (modLtG π p (some kp) s.1, s.2))
    Prod.snd (fun _ _ => rfl) (fun s => s.1.1.lt p = none) (fun s d => TrigAt p s.1.1 d)
    (fun s d hs hcs => by
      simp only [OracleAdv.flagWhen]
      rw [Ost_trig A π true key s.1 p d hs hcs, PMF.map_bind]
      congr 1)
    (fun k s d hs hcs => by
      simp only [OracleAdv.flagWhen]
      rw [Ost_nat A π true key s.1 p _ d (Or.inl hcs), PMF.map_comp, PMF.map_comp]
      congr 1
      funext x
      have h1 : ¬ BadAtK A π p s.1 d x := fun h => hcs (trigAt_of_badAtK A π p _ _ _ h)
      have h2 : ¬ BadAtK A π p (modLtG π p (some k) s.1) d (x.1, modLtG π p (some k) x.2) :=
        fun h => hcs ((trigAt_modLt p p (some k) s.1.1 d).mp (trigAt_of_badAtK A π p _ _ _ h))
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, h1, decide_false,
        Bool.or_false]
      simp only [Prod.map, id_eq] at h2 ⊢
      simp [h2])
    (fun s d hs hcs x hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact Ost_lt_none A π true key s.1 p d hs hcs y hy)
    B (σ, false) hσ
  have hm : ∀ s, (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
      s).toOuterMeasure {y | y.2.2 = true} =
      ((OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B s).map
        fun y => (y.1, y.2.2)).toOuterMeasure {z | z.2 = true} := fun s => by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hm, h, PSigScheme.keyDist, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun kr => ?_
  rw [Function.comp_apply, hm]

end FlagLazy


section FlagEuf

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

open Classical in
/-- **A forbidden acceptance at `p` is a forgery, at a fixed key of the key-schedule game.** -/
theorem flag_le_forgerKS_key (p : PartyId) (key : (gksIdeal (tlsInst π)).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
        ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} ≤
      ∑' kr, PMF.uniformFintype A.sig.KR kr *
        (OracleAdv.run (signOracle A.sig (A.sig.keygen kr).2)
          (forgeLoopKS A π p (A.sig.keygen kr).1 key π.F.a0 B
            (kInit, (gksIdeal (tlsInst π)).init)) []).toOuterMeasure
          {x | (A.sig.verify (A.sig.keygen kr).1 x.1.1 x.1.2 &&
            !(x.2.map Prod.fst).contains x.1.1) = true} := by
  rw [flag_lazyKS A π p key _ rfl B]
  refine ENNReal.tsum_le_tsum fun kr => mul_le_mul_right ?_ _
  exact flag_le_forgeKS A π p _ _ key _ B _ [] (by simp)

open Classical in
/-- **A forbidden acceptance at `p` is a forgery.** The probability, over the key of the
key-schedule game, that the filtered game makes a forbidden acceptance at `p` is at most the
EUF-CMA advantage of the forger of `p`. -/
theorem flag_le_eufcmaKS (p : PartyId)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    ∑' key, (gksIdeal (tlsInst π)).keyDist key *
      (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
        ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} ≤
      eufcmaAdvantage A.sig.toSigScheme (toEUFAdversary (tlsForgeRedKS A π p B)) := by
  rw [eufcmaAdvantage_toEUFAdversary, eufDist, PMF.bind_apply]
  calc _ ≤ ∑' key, (gksIdeal (tlsInst π)).keyDist key *
        ∑' kr, PMF.uniformFintype A.sig.KR kr *
          (OracleAdv.run (signOracle A.sig (A.sig.keygen kr).2)
            (forgeLoopKS A π p (A.sig.keygen kr).1 key π.F.a0 B
              (kInit, (gksIdeal (tlsInst π)).init)) []).toOuterMeasure
            {x | (A.sig.verify (A.sig.keygen kr).1 x.1.1 x.1.2 &&
              !(x.2.map Prod.fst).contains x.1.1) = true} :=
        ENNReal.tsum_le_tsum fun key => mul_le_mul_right (flag_le_forgerKS_key A π p key B) _
    _ = ∑' kr, PMF.uniformFintype A.sig.KR kr *
        ∑' key, (gksIdeal (tlsInst π)).keyDist key *
          (OracleAdv.run (signOracle A.sig (A.sig.keygen kr).2)
            (forgeLoopKS A π p (A.sig.keygen kr).1 key π.F.a0 B
              (kInit, (gksIdeal (tlsInst π)).init)) []).toOuterMeasure
            {x | (A.sig.verify (A.sig.keygen kr).1 x.1.1 x.1.2 &&
              !(x.2.map Prod.fst).contains x.1.1) = true} := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun kr => tsum_congr fun key => ?_
        ring
    _ = _ := by
        refine tsum_congr fun kr => ?_
        congr 1
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        simp only [tlsForgeRedKS, OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
        rfl

end FlagEuf


section Union

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

open Classical in
/-- **The forbidden acceptances happen at servers of `P`** when the adversary names only servers
of `P`. -/
theorem realBad_flag_leK (P : Finset PartyId) (key : (gksIdeal (tlsInst π)).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) (hB : SrvNamesIn P B) :
    (OracleAdv.run (OracleAdv.flagWhen (RealBadK A π) (Ost A π true key)) B
        ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (OracleAdv.flagWhen (fun s d x => ∃ q ∈ P, BadAtK A π q s d x)
        (Ost A π true key)) B
        ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} := by
  refine run_flagWhen_le_of_inv_on (Ost A π true key) (SrvIn P)
    (fun t : GSt VK SK π => ∀ y r, t.1.st.recs y = some r → r.role = .initiator → r.peer ∈ P)
    (RealBadK A π) (fun s d x => ∃ q ∈ P, BadAtK A π q s d x) ?_ B hB _ ?_ |>.trans_eq ?_
  rotate_left 2
  · congr
  · intro s d hs hd x hx
    by_cases hb : ∃ q ∈ P, BadAtK A π q s d x
    · exact Or.inl hb
    refine Or.inr ⟨fun ⟨q, hq⟩ => hb ⟨q, ?_, hq⟩, ?_⟩
    · obtain ⟨sid, pid, Y, sg, sf, r, xs, kp, -, hr, -, hro, -, hpe, -⟩ := hq
      exact hpe ▸ hs _ _ hr hro
    intro y r' hy hro
    rcases d with h | e
    · rw [Ost_inl, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      cases h with
      | newSession sid pid peer role =>
        simp only [kHon] at hy
        split_ifs at hy with hn
        · simp only [addSession] at hy
          split_ifs at hy with hsm
          · exact hs y r' hy hro
          · by_cases hyx : y = (sid, pid)
            · subst hyx
              simp only [Function.update_self, Option.some.injEq] at hy
              subst hy
              cases role
              · exact hd
              · cases hro
            · grind
        · exact hs y r' hy hro
      | getKey sid pid =>
        simp only [kHon] at hy
        exact hs y r' hy hro
    · obtain ⟨r, hr, hp, hrr⟩ := (Ost_grows A π true key s e x hx).1 y r' hy
      rw [← hp]
      exact hs y r hr (hrr ▸ hro)
  · intro y r h
    simp [kInit, initSt] at h

end Union


section Main

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The gap of two weighted sums is at most the weighted sum of the gaps. -/
theorem absDiff_tsum_mul_le_ks {ι : Type} (w a b : ι → ℝ≥0∞) :
    absDiff (∑' i, w i * a i) (∑' i, w i * b i) ≤ ∑' i, w i * absDiff (a i) (b i) := by
  have key : ∀ u v : ι → ℝ≥0∞,
      ∑' i, w i * u i - ∑' i, w i * v i ≤ ∑' i, w i * absDiff (u i) (v i) := by
    intro u v
    rw [tsub_le_iff_right, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    exact le_tsub_add.trans (add_le_add (le_sup_left : u i - v i ≤ absDiff (u i) (v i)) le_rfl)
  refine max_le (key a b) ((key b a).trans_eq (tsum_congr fun i => ?_))
  rw [absDiff_comm]

/-- The distance of the real and the filtered handshake is the advantage of the oracle reduction
between the two games of the handshake over the key-schedule functionality. -/
theorem sigGapKS_eq {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    sigGapKS A π Z = KeyedGame.advantage (gameKS A π false) (gameKS A π true)
      (OProt.oracle.reduction Z) := by
  unfold KeyedGame.advantage gameKS
  rw [KeyedGame.accept_over, KeyedGame.accept_over, simRed_oracle_reduction,
    simRed_oracle_reduction]
  rfl

theorem accept_gameKS (f : Bool) (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (gameKS A π f).accept B = ∑' key : (gksIdeal (tlsInst π)).Key,
      (gksIdeal (tlsInst π)).keyDist key *
        ((OracleAdv.run (Ost A π f key) B (kInit, (gksIdeal (tlsInst π)).init)).map Prod.fst)
          true := by
  unfold KeyedGame.accept
  rw [PMF.bind_apply]
  refine tsum_congr fun key => ?_
  have e : (gameKS A π f).oracle key = Ost A π f key :=
    funext fun σ => funext fun e => gameKS_oracle A π f key σ e
  change (gksIdeal (tlsInst π)).keyDist key *
    ((OracleAdv.run ((gameKS A π f).oracle key) B (gameKS A π f).init).map Prod.fst) true = _
  rw [e]
  rfl

open Classical in
theorem gap_le_flags (P : Finset PartyId) (key : (gksIdeal (tlsInst π)).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) (hN : SrvNamesIn P B) :
    absDiff ((OracleAdv.run (Ost A π false key) B
        (kInit, (gksIdeal (tlsInst π)).init)).map Prod.fst true)
      ((OracleAdv.run (Ost A π true key) B
        (kInit, (gksIdeal (tlsInst π)).init)).map Prod.fst true) ≤
    ∑ p ∈ P, (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
      ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} := by
  have h := OracleAdv.run_gap_le_flagWhen (RealBadK A π) (Ost A π false key)
    (Ost A π true key) (fun s d x hx => real_eq_filtK A π key s d x hx) B
    (kInit, (gksIdeal (tlsInst π)).init) {true}
  rw [OracleGameUpToBad.map_fst_apply_true, OracleGameUpToBad.map_fst_apply_true]
  exact h.trans ((realBad_flag_leK A π P key B hN).trans
    (run_flagWhen_union_le (Ost A π true key) (fun q => BadAtK A π q) P B _))

open Classical in
/-- **The real and the filtered game agree up to forgery.** For every oracle adversary `B` and
every finite set of servers `P`, the advantage of `B` between the real and the filtered
handshake over the key-schedule functionality is at most `tlsSigBoundKS A π P B`. -/
theorem advantage_real_filtKS (P : Finset PartyId)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    KeyedGame.advantage (gameKS A π false) (gameKS A π true) B ≤ tlsSigBoundKS A π P B := by
  unfold tlsSigBoundKS
  split_ifs with hN
  swap
  · exact le_top
  unfold KeyedGame.advantage
  rw [accept_gameKS, accept_gameKS]
  refine (absDiff_tsum_mul_le_ks _ _ _).trans ?_
  calc _ ≤ ∑' key, (gksIdeal (tlsInst π)).keyDist key *
        ∑ p ∈ P, (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
          ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} :=
        ENNReal.tsum_le_tsum fun key =>
          mul_le_mul_right (gap_le_flags A π P key B hN) _
    _ = ∑ p ∈ P, ∑' key, (gksIdeal (tlsInst π)).keyDist key *
        (OracleAdv.run (OracleAdv.flagWhen (BadAtK A π p) (Ost A π true key)) B
          ((kInit, (gksIdeal (tlsInst π)).init), false)).toOuterMeasure {y | y.2.2 = true} := by
        simp only [Finset.mul_sum]
        exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ _ := Finset.sum_le_sum fun p _ => flag_le_eufcmaKS A π p B

/-- **The signature edge of the key-schedule square.** The handshake over the key-schedule
functionality realizes the filtered handshake with bound `tlsSigBoundKS` at the oracle
reduction of the environment. -/
theorem tlsKS_ideal_realizes_filt (P : Finset PartyId) :
    Realizes (tlsIdealKS A π) (tlsFiltKS A π)
      fun _ Z => tlsSigBoundKS A π P (OProt.oracle.reduction Z) := by
  refine fun a Z => (TLSSquareKS.tlsKS_ideal_realizes_filt A π a Z).trans ?_
  show sigGapKS A π Z ≤ _
  rw [sigGapKS_eq]
  exact advantage_real_filtKS A π P _

end Main

end CatCrypt.Crypto.AKE.TLSSquareKSSigned

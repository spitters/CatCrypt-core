/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKS

/-!
# The query bound of the TLS 1.3 handshake over the key schedule

An activation of `hsKS` asks the key schedule at most `hsFuel + 1 = 17` queries: seven for the
handshake secrets and ten for the key of the session, both in `cliRecv`. The bound gives the
queries of the reduction of an environment, and of its hop reductions through the layer of every
name and the adversary's interface, so that the horizontal direction at the bound of Theorem 4.5
holds without a hypothesis on the queries.

## Main results

* `HProg.toAdv_bind`, `askHdl_isQueryBound`, `askKey_isQueryBound`, `hsSecrets_isQueryBound`,
  `appKeys_isQueryBound` — the queries of the programs of the handshake.
* `hsStep_isQueryBound`, `hsKS_step_isQueryBound` — an activation asks at most `hsFuel + 1`
  queries.
* `hsKS_reduction_isQueryBound` — the reduction of `Z` against `hsKS` asks at most
  `Z.input.rounds * (hsFuel + 1)` queries.
* `layer_step_isQueryBound`, `outL_step_isQueryBound`, `hopRed_isQueryBound` — a query is
  answered by at most four queries of the layer and one of the interface.
* `hsKS_hopRed_isQueryBound` — the hop reductions of the reduction of `Z` ask at most
  `Z.input.rounds * (hsFuel + 1) * 4` queries.
* `tlsKS_realizes_ideal_t45_rounds`, `tls_ks_t45_out_hsKS` — `tlsKS_realizes_ideal_t45` and
  `tls_ks_t45_out` at `hsKS`, at the bound `tlsT45BoundP` of that query count.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par SrcReps sodhSource)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

/-! ## The queries of the programs of the handshake -/

section Programs

variable {W Tr Hs VK SK Sig Sec α : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- The oracle program of an activation program after a sequencing. -/
theorem HProg.toAdv_bind {β : Type} (p : HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (p.bind f).toAdv A = (p.toAdv A).bind fun a => (f a).toAdv A := by
  induction p with
  | ret a => rfl
  | ask q k ih => simp only [HProg.bind, HProg.toAdv, OracleAdv.bind, ih]
  | keygen pid k ih => simp only [HProg.bind, HProg.toAdv, OracleAdv.bind, ih]
  | sign pid sk t k ih => simp only [HProg.bind, HProg.toAdv, OracleAdv.bind, ih]
  | fin h key hon t k ih => simp only [HProg.bind, HProg.toAdv, ih]

theorem ret_isQueryBound (a : α) (n : ℕ) :
    ((HProg.ret a : HProg W Tr Hs VK SK Sig Sec α).toAdv A).IsQueryBound n := trivial

theorem keygen_isQueryBound (pid : PartyId) (k : VK × SK → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (h : ∀ l, ((k l).toAdv A).IsQueryBound n) :
    ((HProg.keygen pid k).toAdv A).IsQueryBound n := fun l => h l

theorem sign_isQueryBound (pid : PartyId) (sk : SK) (t : Tr)
    (k : Sig → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ} (h : ∀ s, ((k s).toAdv A).IsQueryBound n) :
    ((HProg.sign pid sk t k).toAdv A).IsQueryBound n := fun s => h s

theorem fin_isQueryBound (hd : KHd W Tr) (key : Sec) (hon : Bool) (t : Tr)
    (k : Sec → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (h : ((k (A.fin key t)).toAdv A).IsQueryBound n) :
    ((HProg.fin hd key hon t k).toAdv A).IsQueryBound n := h

theorem ask_isQueryBound (q : KQ W Tr Hs Sec) (k : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (h : ∀ a, ((k a).toAdv A).IsQueryBound n) :
    ((HProg.ask q k).toAdv A).IsQueryBound (n + 1) := fun a => h a

theorem askHdl_isQueryBound (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (hf : (fail.toAdv A).IsQueryBound n) (hk : ∀ h, ((k h).toAdv A).IsQueryBound n) :
    ((askHdl q fail k).toAdv A).IsQueryBound (n + 1) := by
  refine ask_isQueryBound A q _ fun a => ?_
  split
  exacts [hk _, hf]

theorem askKey_isQueryBound (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (hf : (fail.toAdv A).IsQueryBound n) (hk : ∀ v b, ((k v b).toAdv A).IsQueryBound n) :
    ((askKey q fail k).toAdv A).IsQueryBound (n + 1) := by
  refine ask_isQueryBound A q _ fun a => ?_
  split
  exacts [hk _ _, hf]

theorem askShare_isQueryBound (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : W → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (hf : (fail.toAdv A).IsQueryBound n) (hk : ∀ X, ((k X).toAdv A).IsQueryBound n) :
    ((askShare fail k).toAdv A).IsQueryBound (n + 1) := by
  refine ask_isQueryBound A _ _ fun a => ?_
  split
  exacts [hk _, hf]

/-- **The derivation of the handshake secrets** asks seven queries. -/
theorem hsSecrets_isQueryBound (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (hf : (fail.toAdv A).IsQueryBound n) (hk : ∀ hs, ((k hs).toAdv A).IsQueryBound n) :
    ((hsSecrets a0 sh t1 fail k).toAdv A).IsQueryBound (n + 7) := by
  unfold hsSecrets
  iterate 5 refine askHdl_isQueryBound A _ _ _ (hf.mono (by omega)) fun _ => ?_
  iterate 2 refine askKey_isQueryBound A _ _ _ (hf.mono (by omega)) fun _ _ => ?_
  exact (hk _).mono (by omega)

/-- **The derivation of the key of a session** asks ten queries. -/
theorem appKeys_isQueryBound (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (hf : (fail.toAdv A).IsQueryBound n) (hk : ∀ s, ((k s).toAdv A).IsQueryBound n) :
    ((appKeys a0 hHS tSF tCF fail k).toAdv A).IsQueryBound (n + 10) := by
  unfold appKeys
  iterate 6 refine askHdl_isQueryBound A _ _ _ (hf.mono (by omega)) fun _ => ?_
  iterate 4 refine askKey_isQueryBound A _ _ _ (hf.mono (by omega)) fun _ _ => ?_
  exact (hk _).mono (by omega)

end Programs

/-! ## The queries of an activation -/

section Activation

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem ltProg_isQueryBound (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec
      (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec)) {n : ℕ}
    (h : ∀ l s', ((k l s').toAdv A).IsQueryBound n) :
    ((ltProg s pid k).toAdv A).IsQueryBound n := by
  unfold ltProg
  split
  · exact h _ _
  · exact keygen_isQueryBound A _ _ fun l => h _ _

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHello_isQueryBound (s : KRSt W Tr VK SK Sec) (x : Inst) :
    ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A).IsQueryBound 1 := by
  unfold kHello
  split
  · split
    · split
      · trivial
      · exact askShare_isQueryBound A _ _ (n := 0) trivial fun _ => trivial
    · trivial
  · trivial

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSrvRecv_isQueryBound (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A).IsQueryBound 8 := by
  unfold kSrvRecv
  split
  · split
    · refine ltProg_isQueryBound A _ _ _ fun l s₁ => ?_
      refine askShare_isQueryBound A _ _ (n := 7) trivial fun Y => ?_
      refine sign_isQueryBound A _ _ _ _ fun sg => ?_
      refine hsSecrets_isQueryBound A _ _ _ _ _ (n := 0) trivial fun hk => ?_
      exact fin_isQueryBound A _ _ _ _ _ (fin_isQueryBound A _ _ _ _ _ trivial)
    · trivial
  · trivial

theorem kCliRecv_isQueryBound (filt : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W)
    (sg : Sig) (sf : Sec) :
    ((kCliRecv (Hs := Hs) A a0 filt s x Y sg sf).toAdv A).IsQueryBound 17 := by
  unfold kCliRecv
  split
  · split
    · refine ltProg_isQueryBound A _ _ _ fun l s₁ => ?_
      refine hsSecrets_isQueryBound A _ _ _ _ _ (n := 10) trivial fun hk => ?_
      refine fin_isQueryBound A _ _ _ _ _ ?_
      split
      · refine fin_isQueryBound A _ _ _ _ _ ?_
        exact appKeys_isQueryBound A _ _ _ _ _ _ (n := 0) trivial fun _ => trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq Tr] in
theorem kSrvFin_isQueryBound (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    ((kSrvFin (Hs := Hs) (Sig := Sig) A a0 s x cfin).toAdv A).IsQueryBound 10 := by
  unfold kSrvFin
  split
  · split
    · exact appKeys_isQueryBound A _ _ _ _ _ _ (n := 0) trivial fun _ => trivial
    · trivial
  · trivial

/-- **An activation of the adversary port** asks at most seventeen queries. -/
theorem kAdv_isQueryBound (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    ((kAdv (Hs := Hs) A a0 filt s e).toAdv A).IsQueryBound 17 := by
  cases e with
  | idle => trivial
  | poll => trivial
  | pub pid =>
    simp only [kAdv]
    exact ltProg_isQueryBound A _ _ _ fun _ _ => trivial
  | corrupt pid =>
    simp only [kAdv]
    split
    · trivial
    · exact ltProg_isQueryBound A _ _ _ fun _ _ => trivial
  | hello sid pid => exact (kHello_isQueryBound A s _).mono (by omega)
  | srvRecv sid pid X => exact (kSrvRecv_isQueryBound A a0 s _ X).mono (by omega)
  | cliRecv sid pid Y sg sf => exact kCliRecv_isQueryBound A a0 filt s _ Y sg sf
  | srvFin sid pid cfin => exact (kSrvFin_isQueryBound A a0 s _ cfin).mono (by omega)
  | kdf _ => trivial

/-- **An activation of the handshake** asks at most seventeen queries. -/
theorem hsStep_isQueryBound (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) :
    ((hsStep (Hs := Hs) A a0 filt s e).toAdv A).IsQueryBound 17 := by
  cases e with
  | inl h => trivial
  | inr e =>
    unfold hsStep
    rw [HProg.toAdv_bind]
    have h := OracleAdv.isQueryBound_bind (kAdv_isQueryBound (Hs := Hs) A a0 filt s e) (n := 0)
      (f := fun p => ((HProg.ret (p.1, Sum.inr p.2) :
        HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec)).toAdv A))
      fun _ => trivial
    simpa using h

/-- **An activation of `hsKS` asks at most `hsFuel + 1 = 17` queries**: seven for the handshake
secrets and ten for the key of the session, in `cliRecv`. -/
theorem hsKS_step_isQueryBound (filt : Bool) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) :
    ((hsKS (Hs := Hs) A a0 filt).step s e).IsQueryBound (hsFuel + 1) :=
  hsStep_isQueryBound A a0 filt s e

end Activation

/-! ## The queries of the layer and of the adversary's interface -/

section Layer

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
  (I : KDInst N L SH SQ SA W A Hs Sec)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem fwd_isQueryBound (q : HQ N L SH SQ W A Hs Sec) :
    (fwd (SA := SA) q).IsQueryBound 1 := fun _ => trivial

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem refuse_isQueryBound (n : ℕ) :
    (refuse : Pg N L SH SQ SA W A Hs Sec).IsQueryBound n := trivial

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem hasK_isQueryBound (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) {n : ℕ}
    (hk : k.IsQueryBound n) : (hasK h k).IsQueryBound (n + 1) := by
  refine fun a => ?_
  dsimp only
  split
  exacts [hk, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem getK_isQueryBound (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) {n : ℕ}
    (hk : ∀ s b, (k s b).IsQueryBound n) : (getK h k).IsQueryBound (n + 1) := by
  refine fun a => ?_
  dsimp only
  split
  exacts [hk _ _, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem evalK_isQueryBound (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) {n : ℕ}
    (hk : ∀ s b, (k s b).IsQueryBound n) : (evalK h x k).IsQueryBound (n + 1) := by
  refine fun a => ?_
  dsimp only
  split
  exacts [hk _ _, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem digK_isQueryBound (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec) {n : ℕ}
    (hk : ∀ d, (k d).IsQueryBound n) : (digK a k).IsQueryBound (n + 1) := by
  refine fun a => ?_
  dsimp only
  split
  exacts [hk _, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem setK_isQueryBound (h : GH N SH A) (hon : Bool) (v : Sec) :
    (setK (SQ := SQ) (SA := SA) (L := L) (W := W) (Hs := Hs) h hon v).IsQueryBound 1 :=
  fwd_isQueryBound _

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **The extract step** asks at most three queries. -/
theorem doXtr_isQueryBound (n : N) (h₁ h₂ : GH N SH A) :
    (doXtr I n h₁ h₂).IsQueryBound 4 := by
  unfold doXtr
  split <;> (try split) <;> (try split) <;>
    first
    | exact refuse_isQueryBound _
    | exact evalK_isQueryBound _ _ _ (n := 3) fun _ _ => (setK_isQueryBound _ _ _).mono (by omega)
    | exact getK_isQueryBound _ _ (n := 3) fun _ _ => fun a => by
        dsimp only
        split
        · exact (setK_isQueryBound _ _ _).mono (by omega)
        · exact refuse_isQueryBound _

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **The expand step** asks at most four queries. -/
theorem doXpd_isQueryBound (n : N) (h : GH N SH A) (a : A) :
    (doXpd I n h a).IsQueryBound 4 := by
  unfold doXpd
  split <;> (try split) <;>
    first
    | exact refuse_isQueryBound _
    | exact hasK_isQueryBound _ _ (n := 3) (digK_isQueryBound _ _ (n := 2) fun _ => by
        first
        | exact evalK_isQueryBound _ _ _ (n := 1) fun _ _ => setK_isQueryBound _ _ _
        | (split
           · exact evalK_isQueryBound _ _ _ (n := 1) fun _ _ => setK_isQueryBound _ _ _
           · exact refuse_isQueryBound _))

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **A query to the layer** of any set of names asks at most four queries. -/
theorem layer_step_isQueryBound (S : N → Bool) (q : HQ N L SH SQ W A Hs Sec) :
    ((layer I S).step () q).IsQueryBound 4 := by
  obtain ⟨d, x⟩ := q
  unfold layer
  dsimp only
  split
  · split
    · exact doXtr_isQueryBound I _ _ _
    · exact (fwd_isQueryBound _).mono (by omega)
  · split
    · exact doXpd_isQueryBound I _ _ _
    · exact (fwd_isQueryBound _).mono (by omega)
  · split
    · exact refuse_isQueryBound _
    · exact (fwd_isQueryBound _).mono (by omega)
  · exact (fwd_isQueryBound _).mono (by omega)

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **A query to the adversary's interface** asks at most one query. -/
theorem outL_step_isQueryBound (q : HQ N L SH SQ W A Hs Sec) :
    ((outL I).step () q).IsQueryBound 1 := by
  obtain ⟨d, x⟩ := q
  unfold outL
  dsimp only
  split <;> (try split) <;>
    first
    | exact refuse_isQueryBound _
    | exact fwd_isQueryBound _


/-! ## The queries of the reduction and of the hop reductions -/

section Reduction

/-- **The reduction through a protocol** asks at most the queries of the adversary times the
queries of one activation of the protocol. -/
theorem OProt.simRed_isQueryBound {υ Q R Q' R' : Type} (P : OProt υ Q R Q' R') {c : ℕ}
    (hP : ∀ u q, (P.step u q).IsQueryBound c) {B : OracleAdv Q R Bool} {n : ℕ}
    (hB : B.IsQueryBound n) : (P.simRed B).IsQueryBound (n * c) := by
  have h := OracleAdv.isQueryBound_simulate_mul (impl := P.impl) (c := c)
    (fun u q => OracleAdv.isQueryBound_bind (hP u q) (n := 0)
      (f := fun p : υ × R => (OracleAdv.ret (p.2, p.1) : OracleAdv Q' R' (R × υ)))
      fun _ => trivial) hB P.init
  simpa [OProt.simRed] using OracleAdv.isQueryBound_bind h (n := 0)
    (f := fun x => OracleAdv.ret x.1) fun _ => trivial

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **The hop reduction** of an adversary of at most `n` queries asks at most `4 n` queries:
the interface of the adversary asks one query for a query, and the layer of every name at most
four. -/
theorem hopRed_isQueryBound (C : N → Bool)
    {B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool} {n : ℕ}
    (hB : B.IsQueryBound n) : (hopRed I C B).IsQueryBound (n * 4) := by
  have h := OProt.simRed_isQueryBound (layer I fun n => !C n) (c := 4)
    (fun _ q => layer_step_isQueryBound I _ q) (OProt.simRed_isQueryBound (outL I) (c := 1)
      (fun _ q => outL_step_isQueryBound I q) hB)
  rwa [Nat.mul_one] at h

end Reduction

end Layer

/-! ## The queries of the reduction of an environment -/

section Environment

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- **The reduction of `Z` against `hsKS`** asks at most `hsFuel + 1` queries for each of the
rounds of `Z`. -/
theorem hsKS_reduction_isQueryBound {ζ : Type} (filt : Bool)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    ((hsKS (Hs := Hs) A a0 filt).reduction Z).IsQueryBound (Z.input.rounds * (hsFuel + 1)) :=
  OProt.isQueryBound_reduce _ Z.input Z.dist (hsKS_step_isQueryBound A a0 filt)
    Z.input.rounds Z.input.init _ Z.heap

end Environment

/-! ## The horizontal direction at the bound of Theorem 4.5 -/

section Corners

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)
  [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs]

omit [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs] in
/-- **The hop reductions of the reduction of `Z` against `hsKS`** at the stopped adversaries
`advI i` ask at most `4 * (hsFuel + 1)` queries for each of the rounds of `Z`. -/
theorem hsKS_hopRed_isQueryBound {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) (i : Bool) :
    (hopRed (tlsInst π) noN (advI i ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z))).IsQueryBound
      (Z.input.rounds * (hsFuel + 1) * 4) :=
  hopRed_isQueryBound _ _
    (TLS.KeySchedule.isQueryBound_stopAt _ _ _ _ (hsKS_reduction_isQueryBound A π.F.a0 false Z))

/-- **The handshake over the real key schedule realizes the handshake over the key-schedule
functionality at the bound of Theorem 4.5 of BDEFKK**, without a hypothesis on the queries: the
hop reductions of the reduction of `Z` ask at most `Z.input.rounds * (hsFuel + 1) * 4`
queries. -/
theorem tlsKS_realizes_ideal_t45_rounds (rp : SrcReps π.src π.F.xhs)
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true) :
    Realizes (tlsRealKS A π) (tlsIdealKS A π)
      fun _ Z => tlsT45BoundP π rp (Z.input.rounds * (hsFuel + 1) * 4)
        ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) :=
  tlsKS_realizes_ideal_t45 A π rp hOx (fun _ Z => Z.input.rounds * (hsFuel + 1) * 4)
    fun _ Z i => hsKS_hopRed_isQueryBound A π Z i

/-- **`tls_ks_t45_out` at `hsKS`**: the advantage of the reduction of `Z` against the handshake
between the real and the ideal key-schedule game is at most `tlsT45BoundP` at the query bound
of the hop reductions. -/
theorem tls_ks_t45_out_hsKS (rp : SrcReps π.src π.F.xhs)
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    KeyedGame.advantage (gks (tlsInst π) (cfgReal (tlsInst π))) (gksIdeal (tlsInst π))
        ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) ≤
      tlsT45BoundP π rp (Z.input.rounds * (hsFuel + 1) * 4)
        ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) :=
  tls_ks_t45_out π rp hOx _ _ (hsKS_hopRed_isQueryBound A π Z)

end Corners

end CatCrypt.Crypto.AKE.TLSSquareKS

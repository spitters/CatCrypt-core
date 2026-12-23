/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKS
public import CatCryptCore.Crypto.KeySchedule.OutputGame

/-!
# The registrations of the handshake in the adversary of the indexed sum

The adversary of the indexed sum (`isumAdv`) is the adversary of the game through the adversary's
interface, the layer of every name and the latch. The collision term of the key-schedule hybrid
is charged by the registrations at a name (`advantage_gksIdeal_split_le_hit_reg`). This module
bounds the registrations of `isumAdv` at a name by the queries of the adversary that lead to a
registration at that name, and bounds those queries for the reduction of an environment against
the handshake over the key schedule.

## Main results

* `regAt`, `regW` — the charge of a registration at a name, and of the queries that lead to it.
* `layer_step_isQueryBoundBy`, `outL_step_isQueryBoundBy`, `latchProt_step_isQueryBoundBy` — a
  query of `regW a` is answered by at most that many registrations at `a` in each of the three
  protocols of `isumAdv`.
* `isumAdv_isQueryBoundBy` — `isumAdv I Y` makes at most `m` registrations at `a` when `Y`
  asks at most `m` queries of `regW a`.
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

/-! ## The registrations of the reduction through the layer, the interface and the latch -/

section Registrations

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
  (I : KDInst N L SH SQ SA W A Hs Sec)

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **The registration charge at the name `a`**: one for the registration of a key at `a`, and
zero for every other query. -/
def regAt (a : N) (d : HQ N L SH SQ W A Hs Sec) : ℕ :=
  if d.1 = .key a then regCost d.2 else 0

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **The queries that lead to a registration at the name `a`**: the registration of a key at
`a`, and the extract and expand steps of `a`, which the layer answers by one registration. -/
def regW (a : N) : HQ N L SH SQ W A Hs Sec → ℕ
  | ⟨.key n, .set _ _ _⟩ => if n = a then 1 else 0
  | ⟨.key n, .xtr _ _⟩ => if n = a then 1 else 0
  | ⟨.key n, .xpd _ _⟩ => if n = a then 1 else 0
  | _ => 0

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
theorem regAt_le_regW (a : N) (q : HQ N L SH SQ W A Hs Sec) : regAt a q ≤ regW a q := by
  obtain ⟨d, x⟩ := q
  cases d <;> cases x <;> simp [regAt, regW, regCost]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem fwd_isQueryBoundBy (c : HQ N L SH SQ W A Hs Sec → ℕ) (q : HQ N L SH SQ W A Hs Sec) :
    (fwd (SA := SA) q).IsQueryBoundBy c (c q) := ⟨le_rfl, fun _ => trivial⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem refuse_isQueryBoundBy (c : HQ N L SH SQ W A Hs Sec → ℕ) (n : ℕ) :
    (refuse : Pg N L SH SQ SA W A Hs Sec).IsQueryBoundBy c n := trivial

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem hasK_isQueryBoundBy {c : HQ N L SH SQ W A Hs Sec → ℕ} (h : GH N SH A)
    (k : Pg N L SH SQ SA W A Hs Sec) {n : ℕ} (hc : c ⟨.key h.name, .has h⟩ = 0)
    (hk : k.IsQueryBoundBy c n) : (hasK h k).IsQueryBoundBy c n := by
  refine ⟨by simp [hc], fun a => ?_⟩
  simp only [hc, Nat.sub_zero]
  split
  exacts [hk, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem getK_isQueryBoundBy {c : HQ N L SH SQ W A Hs Sec → ℕ} (h : GH N SH A)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) {n : ℕ} (hc : c ⟨.key h.name, .get h⟩ = 0)
    (hk : ∀ s b, (k s b).IsQueryBoundBy c n) : (getK h k).IsQueryBoundBy c n := by
  refine ⟨by simp [hc], fun a => ?_⟩
  simp only [hc, Nat.sub_zero]
  split
  exacts [hk _ _, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem evalK_isQueryBoundBy {c : HQ N L SH SQ W A Hs Sec → ℕ} (h : GH N SH A)
    (x : DIn L W Hs) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) {n : ℕ}
    (hc : c ⟨.key h.name, .eval h x⟩ = 0) (hk : ∀ s b, (k s b).IsQueryBoundBy c n) :
    (evalK h x k).IsQueryBoundBy c n := by
  refine ⟨by simp [hc], fun a => ?_⟩
  simp only [hc, Nat.sub_zero]
  split
  exacts [hk _ _, trivial]

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem digK_isQueryBoundBy {c : HQ N L SH SQ W A Hs Sec → ℕ} (a : A)
    (k : Hs → Pg N L SH SQ SA W A Hs Sec) {n : ℕ} (hc : c ⟨.hash, .hash a⟩ = 0)
    (hk : ∀ d, (k d).IsQueryBoundBy c n) : (digK a k).IsQueryBoundBy c n := by
  refine ⟨by simp [hc], fun x => ?_⟩
  simp only [hc, Nat.sub_zero]
  split
  exacts [hk _, trivial]

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **The registration of a key** at `h` is one registration at the name of `h`. -/
theorem setK_isQueryBoundBy (a : N) (h : GH N SH A) (hon : Bool) (v : Sec) :
    (setK (SQ := SQ) (SA := SA) (L := L) (W := W) (Hs := Hs) h hon v).IsQueryBoundBy
      (regAt a) (if h.name = a then 1 else 0) := by
  have e : regAt (L := L) (SH := SH) (SQ := SQ) (W := W) (A := A) (Hs := Hs) (Sec := Sec) a
      ⟨.key h.name, .set h hon v⟩ = if h.name = a then 1 else 0 := by
    simp [regAt, regCost]
  rw [← e]
  exact fwd_isQueryBoundBy _ _

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
theorem setK_isQueryBoundBy_le (a : N) (h : GH N SH A) (hon : Bool) (v : Sec) {b : ℕ}
    (hb : (if h.name = a then 1 else 0) ≤ b) :
    (setK (SQ := SQ) (SA := SA) (L := L) (W := W) (Hs := Hs) h hon v).IsQueryBoundBy
      (regAt a) b :=
  (setK_isQueryBoundBy a h hon v).mono hb

end Registrations

section Layer

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
  (I : KDInst N L SH SQ SA W A Hs Sec)

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **The extract step of `n`** makes at most one registration, at `n`. -/
theorem doXtr_isQueryBoundBy_le (a n : N) (h₁ h₂ : GH N SH A) {b : ℕ}
    (hb : (if n = a then 1 else 0) ≤ b) : (doXtr I n h₁ h₂).IsQueryBoundBy (regAt a) b := by
  unfold doXtr
  split <;> (try split) <;> (try split) <;>
    first
    | exact refuse_isQueryBoundBy _ _
    | exact evalK_isQueryBoundBy _ _ _ (by simp [regAt, regCost]) fun _ _ =>
        setK_isQueryBoundBy_le a _ _ _ hb
    | exact getK_isQueryBoundBy _ _ (by simp [regAt, regCost]) fun _ _ =>
        ⟨Nat.zero_le _, fun x => by
          rw [show regAt a (⟨.src _, .srcXtr _ _⟩ : HQ N L SH SQ W A Hs Sec) = 0 by
            simp [regAt], Nat.sub_zero]
          dsimp only
          split
          · exact setK_isQueryBoundBy_le a _ _ _ hb
          · exact refuse_isQueryBoundBy _ _⟩

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **The expand step of `n`** makes at most one registration, at `n`. -/
theorem doXpd_isQueryBoundBy_le (a n : N) (h : GH N SH A) (x : A) {b : ℕ}
    (hb : (if n = a then 1 else 0) ≤ b) : (doXpd I n h x).IsQueryBoundBy (regAt a) b := by
  unfold doXpd
  split <;> (try split) <;>
    first
    | exact refuse_isQueryBoundBy _ _
    | exact hasK_isQueryBoundBy _ _ (by simp [regAt, regCost])
        (digK_isQueryBoundBy _ _ (by simp [regAt]) fun _ => by
          first
          | exact evalK_isQueryBoundBy _ _ _ (by simp [regAt, regCost]) fun _ _ =>
              setK_isQueryBoundBy_le a _ _ _ hb
          | (split
             · exact evalK_isQueryBoundBy _ _ _ (by simp [regAt, regCost]) fun _ _ =>
                 setK_isQueryBoundBy_le a _ _ _ hb
             · exact refuse_isQueryBoundBy _ _))

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **A query to the layer** of any set of names makes at most as many registrations at `a` as
the query `regW a` charges. -/
theorem layer_step_isQueryBoundBy (S : N → Bool) (a : N) (q : HQ N L SH SQ W A Hs Sec) :
    ((layer I S).step () q).IsQueryBoundBy (regAt a) (regW a q) := by
  obtain ⟨d, x⟩ := q
  unfold layer
  dsimp only
  split
  · split
    · exact doXtr_isQueryBoundBy_le I _ _ _ _ (by simp [regW]; grind)
    · exact (fwd_isQueryBoundBy _ _).mono (regAt_le_regW _ _)
  · split
    · exact doXpd_isQueryBoundBy_le I _ _ _ _ (by simp [regW]; grind)
    · exact (fwd_isQueryBoundBy _ _).mono (regAt_le_regW _ _)
  · split
    · exact refuse_isQueryBoundBy _ _
    · exact (fwd_isQueryBoundBy _ _).mono (regAt_le_regW _ _)
  · exact (fwd_isQueryBoundBy _ _).mono (regAt_le_regW _ _)

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- **A query to the adversary's interface** is forwarded or refused. -/
theorem outL_step_isQueryBoundBy (c : HQ N L SH SQ W A Hs Sec → ℕ)
    (q : HQ N L SH SQ W A Hs Sec) : ((outL I).step () q).IsQueryBoundBy c (c q) := by
  obtain ⟨d, x⟩ := q
  unfold outL
  dsimp only
  split <;> (try split) <;>
    first
    | exact refuse_isQueryBoundBy _ _
    | exact fwd_isQueryBoundBy _ _

/-- **A query to the latch** is forwarded or answered by the end of the game. -/
theorem latchProt_step_isQueryBoundBy {Q R : Type} (w : R → Option Bool) (dead : Bool → R)
    (c : Q → ℕ) (u : Option Bool) (q : Q) :
    ((latchProt w dead).step u q).IsQueryBoundBy c (c q) := by
  cases u
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **The registrations of the adversary of the indexed sum.** If `Y` asks at most `m` queries
of the charge `regW a`, then `isumAdv I Y` makes at most `m` registrations at `a`. -/
theorem isumAdv_isQueryBoundBy (a : N)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) {m : ℕ}
    (hY : Y.IsQueryBoundBy (regW a) m) :
    (isumAdv I Y).IsQueryBoundBy (fun d => if d.1 = .key a then regCost d.2 else 0) m := by
  have h1 := OProt.simRed_isQueryBoundBy (outL I) (c := regW a) (c' := regW a) (k := 1)
    (fun _ q => by rw [Nat.one_mul]; exact outL_step_isQueryBoundBy I _ q) hY
  have h2 := OProt.simRed_isQueryBoundBy (layer I allN) (c := regW a) (c' := regAt a) (k := 1)
    (fun _ q => by rw [Nat.one_mul]; exact layer_step_isQueryBoundBy I _ a q) h1
  have h3 := OProt.simRed_isQueryBoundBy (latchProt endA deadA) (c := regAt a) (c' := regAt a)
    (k := 1) (fun u q => by rw [Nat.one_mul]; exact latchProt_step_isQueryBoundBy _ _ _ u q) h2
  rw [Nat.one_mul, Nat.one_mul, Nat.one_mul] at h3
  exact h3

end Layer

/-! ## The registrations of the reduction of an environment against the handshake -/

section Reduce

/-- **Cost of `reduce`.** If every activation of `P` has cost at most `m` under `c`, `reduce`
with `n` remaining activations has cost at most `n * m`. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.OProt.isQueryBoundBy_reduce {τ E O Q A ζ : Type}
    (P : OProt τ E O Q A) (Z : Strat ζ E O) (dist : ζ → SPComp Bool) {c : Q → ℕ} {m : ℕ}
    (hP : ∀ t e, (P.step t e).IsQueryBoundBy c m) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (h : Heap), (P.reduce Z dist n z t h).IsQueryBoundBy c (n * m) := by
  intro n
  induction n with
  | zero => intro z t h o; rcases o with _ | _ <;> trivial
  | succ n ih =>
    intro z t h o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · trivial
    · have hb := OracleAdv.isQueryBoundBy_bind (hP t e) (f := fun p =>
        OracleAdv.rand (Z.obs z₁ p.2 h₁) fun o' => match o' with
          | none => .ret false
          | some (z₂, h₂) => P.reduce Z dist n z₂ p.1 h₂) (b := n * m) fun p o' => by
        rcases o' with _ | ⟨z₂, h₂⟩
        · trivial
        · exact ih z₂ p.1 h₂
      rwa [Nat.add_comm, ← Nat.succ_mul] at hb

/-- A stopped adversary has at most the cost of the adversary. -/
theorem stopAt_isQueryBoundBy {D R : Type} (Wn : R → Bool) (i : Bool) (B : OracleAdv D R Bool)
    (c : D → ℕ) (n : ℕ) (hB : B.IsQueryBoundBy c n) :
    (TLS.KeySchedule.stopAt Wn i B).IsQueryBoundBy c n := by
  induction B generalizing n with
  | ret b => trivial
  | rand p k ih => exact fun b => ih b n (hB b)
  | query d k ih =>
    refine ⟨hB.1, fun a => ?_⟩
    dsimp only [TLS.KeySchedule.stopAt]
    split
    · trivial
    · exact ih a _ (hB.2 a)

end Reduce

/-! ## The registrations of the programs of the handshake -/

section Programs

variable {W Tr Hs VK SK Sig Sec α : Type} (A : KSAlg W Tr VK SK Sig Sec)

private theorem toAdv_bind_cost {β : Type} (p : HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) :
    (p.bind f).toAdv A = (p.toAdv A).bind fun a => (f a).toAdv A := by
  induction p with
  | ret a => rfl
  | ask q k ih => simp only [HProg.bind, HProg.toAdv, OracleAdv.bind, ih]
  | keygen pid k ih => simp only [HProg.bind, HProg.toAdv, OracleAdv.bind, ih]
  | sign pid sk t k ih => simp only [HProg.bind, HProg.toAdv, OracleAdv.bind, ih]
  | fin h key hon t k ih => simp only [HProg.bind, HProg.toAdv, ih]

theorem ask_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ} (q : KQ W Tr Hs Sec)
    (k : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α) {T r e : ℕ} (hq : c q ≤ e)
    (hT : r + e ≤ T) (h : ∀ a, ((k a).toAdv A).IsQueryBoundBy c r) :
    ((HProg.ask q k).toAdv A).IsQueryBoundBy c T :=
  ⟨by omega, fun a => (h a).mono (by omega)⟩

theorem askHdl_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ} (q : KQ W Tr Hs Sec)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α)
    {T r e : ℕ} (hq : c q ≤ e) (hT : r + e ≤ T) (hf : (fail.toAdv A).IsQueryBoundBy c r)
    (hk : ∀ h, ((k h).toAdv A).IsQueryBoundBy c r) :
    ((askHdl q fail k).toAdv A).IsQueryBoundBy c T := by
  refine ask_isQueryBoundBy A q _ hq hT fun a => ?_
  split
  exacts [hk _, hf]

theorem askKey_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ} (q : KQ W Tr Hs Sec)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α)
    {T r e : ℕ} (hq : c q ≤ e) (hT : r + e ≤ T) (hf : (fail.toAdv A).IsQueryBoundBy c r)
    (hk : ∀ v b, ((k v b).toAdv A).IsQueryBoundBy c r) :
    ((askKey q fail k).toAdv A).IsQueryBoundBy c T := by
  refine ask_isQueryBoundBy A q _ hq hT fun a => ?_
  split
  exacts [hk _ _, hf]

theorem askShare_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ}
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : W → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (hc : c ⟨.src .KEM, .srcOwn ()⟩ = 0) (hf : (fail.toAdv A).IsQueryBoundBy c n)
    (hk : ∀ X, ((k X).toAdv A).IsQueryBoundBy c n) :
    ((askShare fail k).toAdv A).IsQueryBoundBy c n := by
  refine ask_isQueryBoundBy A _ _ (r := n) (e := 0) (le_of_eq hc) (by omega) fun a => ?_
  split
  exacts [hk _, hf]

theorem keygen_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ} (pid : PartyId)
    (k : VK × SK → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (h : ∀ l, ((k l).toAdv A).IsQueryBoundBy c n) :
    ((HProg.keygen pid k).toAdv A).IsQueryBoundBy c n := fun l => h l

theorem sign_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ} (pid : PartyId) (sk : SK) (t : Tr)
    (k : Sig → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (h : ∀ s, ((k s).toAdv A).IsQueryBoundBy c n) :
    ((HProg.sign pid sk t k).toAdv A).IsQueryBoundBy c n := fun s => h s

theorem fin_isQueryBoundBy {c : KQ W Tr Hs Sec → ℕ} (hd : KHd W Tr) (key : Sec) (hon : Bool)
    (t : Tr) (k : Sec → HProg W Tr Hs VK SK Sig Sec α) {n : ℕ}
    (h : ((k (A.fin key t)).toAdv A).IsQueryBoundBy c n) :
    ((HProg.fin hd key hon t k).toAdv A).IsQueryBoundBy c n := h

end Programs

/-! ## The registrations of an activation of the handshake -/

section Activation

/-- The charge of the name `n` at the name `a`: one at `a` and zero elsewhere. -/
def nc (a n : KSName) : ℕ := if n = a then 1 else 0

/-- **The registrations at `a` of the derivation of the handshake secrets**: the extract and
expand steps at the names `ES`, `ESalt`, `HS`, `CHT` and `SHT`. -/
def hsC (a : KSName) : ℕ := nc a .ES + nc a .ESalt + nc a .HS + nc a .CHT + nc a .SHT

/-- **The registrations at `a` of the derivation of the key of a session**: the extract and
expand steps at the names `HSalt`, `AS`, `CAT`, `SAT`, `EAM` and `RM`. -/
def appC (a : KSName) : ℕ := nc a .HSalt + nc a .AS + nc a .CAT + nc a .SAT + nc a .EAM + nc a .RM

/-- **A name is charged by at most one step of the handshake**: the names of the two derivations
are distinct. -/
theorem hsC_add_appC_le (a : KSName) : hsC a + appC a ≤ 1 := by
  cases a <;> decide

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr) (a : KSName)

omit [DecidableEq Tr] [DecidableEq Sec] in
/-- **The derivation of the handshake secrets** makes the registrations of `hsC a`. -/
theorem hsSecrets_isQueryBoundBy {α : Type} (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n T : ℕ} (hT : n + hsC a ≤ T) (hf : (fail.toAdv A).IsQueryBoundBy (regW a) n)
    (hk : ∀ hs, ((k hs).toAdv A).IsQueryBoundBy (regW a) n) :
    ((hsSecrets a0 sh t1 fail k).toAdv A).IsQueryBoundBy (regW a) T := by
  unfold hsSecrets
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .ES)
    (r := n + (nc a .ESalt + nc a .HS + nc a .CHT + nc a .SHT)) (by simp [regW, nc])
    (by unfold hsC at hT; omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .ESalt)
    (r := n + (nc a .HS + nc a .CHT + nc a .SHT)) (by simp [regW, nc])
    (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .HS)
    (r := n + (nc a .CHT + nc a .SHT)) (by simp [regW, nc])
    (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .CHT)
    (r := n + nc a .SHT) (by simp [regW, nc])
    (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .SHT) (r := n) (by simp [regW, nc])
    (by omega) hf fun _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [regW]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [regW]) (by omega) hf
    fun _ _ => ?_
  exact hk _

omit [DecidableEq Tr] [DecidableEq Sec] in
/-- **The derivation of the key of a session** makes the registrations of `appC a`. -/
theorem appKeys_isQueryBoundBy {α : Type} (hHS : KHd W Tr) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n T : ℕ} (hT : n + appC a ≤ T) (hf : (fail.toAdv A).IsQueryBoundBy (regW a) n)
    (hk : ∀ s, ((k s).toAdv A).IsQueryBoundBy (regW a) n) :
    ((appKeys a0 hHS tSF tCF fail k).toAdv A).IsQueryBoundBy (regW a) T := by
  unfold appKeys
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .HSalt)
    (r := n + (nc a .AS + nc a .CAT + nc a .SAT + nc a .EAM + nc a .RM)) (by simp [regW, nc])
    (by unfold appC at hT; omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .AS)
    (r := n + (nc a .CAT + nc a .SAT + nc a .EAM + nc a .RM)) (by simp [regW, nc])
    (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .CAT)
    (r := n + (nc a .SAT + nc a .EAM + nc a .RM)) (by simp [regW, nc])
    (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .SAT)
    (r := n + (nc a .EAM + nc a .RM)) (by simp [regW, nc])
    (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .EAM) (r := n + nc a .RM)
    (by simp [regW, nc]) (by omega) (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := nc a .RM) (r := n) (by simp [regW, nc])
    (by omega) hf fun _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [regW]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [regW]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [regW]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [regW]) (by omega) hf
    fun _ _ => ?_
  exact hk _

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem ltProg_isQueryBoundBy (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec
      (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec)) {n : ℕ}
    (h : ∀ l s', ((k l s').toAdv A).IsQueryBoundBy (regW a) n) :
    ((ltProg s pid k).toAdv A).IsQueryBoundBy (regW a) n := by
  unfold ltProg
  split
  · exact h _ _
  · exact keygen_isQueryBoundBy A _ _ fun l => h _ _

end Activation

section Activation2

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr) (a : KSName)

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHello_isQueryBoundBy (s : KRSt W Tr VK SK Sec) (x : Inst) :
    ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A).IsQueryBoundBy (regW a) 0 := by
  unfold kHello
  split
  · split
    · split
      · trivial
      · exact askShare_isQueryBoundBy A _ _ (n := 0) (by simp [regW]) trivial fun _ => trivial
    · trivial
  · trivial

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSrvRecv_isQueryBoundBy (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A).IsQueryBoundBy (regW a) (hsC a) := by
  unfold kSrvRecv
  split
  · split
    · refine ltProg_isQueryBoundBy A a _ _ _ fun l s₁ => ?_
      refine askShare_isQueryBoundBy A _ _ (n := hsC a) (by simp [regW]) trivial fun Y => ?_
      refine sign_isQueryBoundBy A _ _ _ _ fun sg => ?_
      refine hsSecrets_isQueryBoundBy A a0 a _ _ _ _ (n := 0) (by omega) trivial fun hk => ?_
      exact fin_isQueryBoundBy A _ _ _ _ _ (fin_isQueryBoundBy A _ _ _ _ _ trivial)
    · trivial
  · trivial

theorem kCliRecv_isQueryBoundBy (filt : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W)
    (sg : Sig) (sf : Sec) :
    ((kCliRecv (Hs := Hs) A a0 filt s x Y sg sf).toAdv A).IsQueryBoundBy (regW a)
      (hsC a + appC a) := by
  unfold kCliRecv
  split
  · split
    · refine ltProg_isQueryBoundBy A a _ _ _ fun l s₁ => ?_
      refine hsSecrets_isQueryBoundBy A a0 a _ _ _ _ (n := appC a) (by omega) trivial fun hk => ?_
      refine fin_isQueryBoundBy A _ _ _ _ _ ?_
      split
      · refine fin_isQueryBoundBy A _ _ _ _ _ ?_
        exact appKeys_isQueryBoundBy A a0 a _ _ _ _ _ (n := 0) (by omega) trivial fun _ => trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq Tr] in
theorem kSrvFin_isQueryBoundBy (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    ((kSrvFin (Hs := Hs) (Sig := Sig) A a0 s x cfin).toAdv A).IsQueryBoundBy (regW a)
      (appC a) := by
  unfold kSrvFin
  split
  · split
    · exact appKeys_isQueryBoundBy A a0 a _ _ _ _ _ (n := 0) (by omega) trivial fun _ => trivial
    · trivial
  · trivial

/-- **An activation of the adversary port** makes the registrations of `hsC a + appC a`. -/
theorem kAdv_isQueryBoundBy (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    ((kAdv (Hs := Hs) A a0 filt s e).toAdv A).IsQueryBoundBy (regW a) (hsC a + appC a) := by
  cases e with
  | idle => trivial
  | poll => trivial
  | pub pid =>
    simp only [kAdv]
    exact ltProg_isQueryBoundBy A a _ _ _ fun _ _ => trivial
  | corrupt pid =>
    simp only [kAdv]
    split
    · trivial
    · exact ltProg_isQueryBoundBy A a _ _ _ fun _ _ => trivial
  | hello sid pid => exact (kHello_isQueryBoundBy A a s _).mono (by omega)
  | srvRecv sid pid X => exact (kSrvRecv_isQueryBoundBy A a0 a s _ X).mono (by omega)
  | cliRecv sid pid Y sg sf => exact kCliRecv_isQueryBoundBy A a0 a filt s _ Y sg sf
  | srvFin sid pid cfin => exact (kSrvFin_isQueryBoundBy A a0 a s _ cfin).mono (by omega)
  | kdf _ => trivial

/-- **An activation of the handshake** makes at most one registration at `a`. -/
theorem hsStep_isQueryBoundBy (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) :
    ((hsStep (Hs := Hs) A a0 filt s e).toAdv A).IsQueryBoundBy (regW a) 1 := by
  cases e with
  | inl h => trivial
  | inr e =>
    unfold hsStep
    rw [toAdv_bind_cost]
    have h := OracleAdv.isQueryBoundBy_bind (kAdv_isQueryBoundBy (Hs := Hs) A a0 a filt s e)
      (b := 0) (f := fun p => ((HProg.ret (p.1, Sum.inr p.2) :
        HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec)).toAdv A))
      fun _ => trivial
    simpa using h.mono (by have := hsC_add_appC_le a; omega)

end Activation2

section Handshake

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr) (a : KSName)

/-- **An activation of `hsKS`** makes at most one registration at `a`, in the charge
`regW a`. -/
theorem hsKS_step_isQueryBoundBy (filt : Bool) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) :
    ((hsKS (Hs := Hs) A a0 filt).step s e).IsQueryBoundBy (regW a) 1 :=
  hsStep_isQueryBoundBy A a0 a filt s e

/-- **The reduction of `Z` against `hsKS`** asks at most `Z.input.rounds` queries of the
charge `regW a`: one for each round. -/
theorem hsKS_reduction_isQueryBoundBy {ζ : Type} (filt : Bool)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    ((hsKS (Hs := Hs) A a0 filt).reduction Z).IsQueryBoundBy (regW a) Z.input.rounds := by
  have h := OProt.isQueryBoundBy_reduce (hsKS (Hs := Hs) A a0 filt) Z.input Z.dist (m := 1)
    (fun t e => hsKS_step_isQueryBoundBy A a0 a filt t e) Z.input.rounds Z.input.init
    (hsKS (Hs := Hs) A a0 filt).init Z.heap
  rwa [Nat.mul_one] at h

/-- **The registrations of the adversary of the indexed sum for the handshake**: for the reduction
of `Z` against `hsKS`, `isumAdv` makes at most `Z.input.rounds` registrations at `a`. -/
theorem hsKS_isumAdv_isQueryBoundBy [DecidableEq W] {ζ : Type}
    (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (filt : Bool)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    (isumAdv I ((hsKS (Hs := Hs) A a0 filt).reduction Z)).IsQueryBoundBy
      (fun d => if d.1 = .key a then regCost d.2 else 0) Z.input.rounds :=
  isumAdv_isQueryBoundBy I a _ (hsKS_reduction_isQueryBoundBy A a0 a filt Z)

/-- **The same for the reduction stopped at a win** (`advI`). -/
theorem hsKS_isumAdv_advI_isQueryBoundBy [DecidableEq W] {ζ : Type}
    (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (filt : Bool) (i : Bool)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    (isumAdv I (advI i ((hsKS (Hs := Hs) A a0 filt).reduction Z))).IsQueryBoundBy
      (fun d => if d.1 = .key a then regCost d.2 else 0) Z.input.rounds :=
  isumAdv_isQueryBoundBy I a _ (stopAt_isQueryBoundBy _ _ _ _ _
    (hsKS_reduction_isQueryBoundBy A a0 a filt Z))

end Handshake

/-- **The collision terms fit under `(6r)²`.** With `r` registrations at each of at most four
names, `2 k (r + 1)² ≤ 36 r²` for `r ≥ 1`. -/
theorem collision_terms_fit (r k : ℕ) (hr : 1 ≤ r) (hk : k ≤ 4) :
    2 * k * (r + 1) ^ 2 ≤ 36 * r ^ 2 := by
  have h : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  calc 2 * k * (r + 1) ^ 2 ≤ 2 * 4 * (4 * r ^ 2) := by gcongr
    _ ≤ 36 * r ^ 2 := by omega

section Split

open CatCrypt.Crypto.CryptoVerifLogic (collProb)

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec] [DecidableEq W]
  [DecidableEq Hs] (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- **The key-schedule hybrid at the handshake, with the registrations counted.** For the
reduction of `Z` against `hsKS`, the distance of `gksIdeal` to the split game at the names of
`todo` is at most the hit term plus `2 * ∑ (rounds + 1)² * collProb`. -/
theorem hsKS_advantage_gksIdeal_split_le {ζ : Type}
    (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (filt : Bool)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ)
    (todo : List KSName) (hnd : todo.Nodup) (hout : ∀ a ∈ todo, I.G.out a = true)
    (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true) :
    KeyedGame.advantage (gksIdeal I) (gksSplit I todo) ((hsKS (Hs := Hs) A a0 filt).reduction Z) ≤
      hitProbI I ((hsKS (Hs := Hs) A a0 filt).reduction Z) +
        2 * (todo.map fun _ => ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum :=
  advantage_gksIdeal_split_le_hit_reg I _ (fun _ => Z.input.rounds) todo hnd hout hI
    fun a _ => hsKS_isumAdv_isQueryBoundBy A a0 a I filt Z

end Split

end CatCrypt.Crypto.AKE.TLSSquareKS

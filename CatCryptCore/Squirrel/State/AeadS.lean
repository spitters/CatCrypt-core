/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.CryptoSBudget
public import CatCryptCore.Squirrel.CryptoRule.Games.AEAD

/-!
# The AEAD real-or-random equivalence over protocols with cells

The `crypto` rule for protocols with cells (`crypto_ruleS`) at the real-or-random equivalence
`aeadEquiv` of a deterministic authenticated encryption with associated data. A protocol in
which the key name `k[ik]` occurs only in the encryption `henc(⟨m, a⟩, k[ik])` of the constant
message `m` with the constant associated data `a`, and the ciphertext name `c[ic]` does not
occur, is equivalent to the protocol with every such encryption replaced by the uniform
ciphertext `femb(c[ic])`. The bound is the single-sample AEAD advantage
(`AEAD_Advantage`) of `aeadChalRed` of the reduction of the environment against `aeadSimS`.

The sides of `aeadEquiv` are replicated slot packages over the raw interface `aeadRawIface`
that answer at most `q` challenge queries. At `q` the budget of `aeadSimS`, the raw form of the
simulator deduces the protocols against both sides by the criterion with a budget
`SimProtoS.deduces_of_projS_budget`, and the rule is `crypto_ruleS_toRaw` at those sides; the
encryption may occur in any condition, output or update, any number of times.

## Main results

* `STm.aeadSub` — a term with every encryption `henc(⟨m, a⟩, k[ik])` replaced by a term `T`.
* `aeadTm`, `STm.AeadSep` — a term over cells as a simulator term in which the encryption is the
  challenge call, and the condition under which it samples no name of the game.
* `aeadSimS`, `SqProtoS.aeadAt`, `SqProtoS.AeadSepAt` — the simulator, the protocol with the
  uniform ciphertext, and the separation condition.
* `aeadSimS_deducesS` — the bi-deduction of the raw form of `aeadSimS` against the side `real`
  of the AEAD equivalence at a call bound of at least its budget.
* `aead_ruleS` — the rule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.Assumptions
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ## Terms with the encryption replaced -/

open Classical in
/-- The term with every encryption `henc(⟨m, a⟩, k[ik])` of the spot replaced by `T`. -/
noncomputable def STm.aeadSub {V : Type} (d : AEADSpot N F) (m a : F.D) :
    STm N F V → STm N F V → STm N F V
  | .name s i, _ => .name s i
  | .cst c, _ => .cst c
  | .bool b, _ => .bool b
  | .fn f t, T => .fn f (STm.aeadSub d m a t T)
  | .hash h t u, T =>
    if STm.hash h t u = d.realT m a then T
    else .hash h (STm.aeadSub d m a t T) (STm.aeadSub d m a u T)
  | .pair t u, T => .pair (STm.aeadSub d m a t T) (STm.aeadSub d m a u T)
  | .fst t, T => .fst (STm.aeadSub d m a t T)
  | .snd t, T => .snd (STm.aeadSub d m a t T)
  | .ite c t e, T =>
    .ite (STm.aeadSub d m a c T) (STm.aeadSub d m a t T) (STm.aeadSub d m a e T)
  | .eq t u, T => .eq (STm.aeadSub d m a t T) (STm.aeadSub d m a u T)
  | .input, _ => .input
  | .var r, _ => .var r

/-- Replacing the encryption by itself leaves a term. -/
theorem STm.aeadSub_realT {V : Type} (d : AEADSpot N F) (m a : F.D) (t : STm N F V) :
    t.aeadSub d m a (d.realT m a) = t := by
  induction t with
  | hash h t u iht ihu =>
    unfold STm.aeadSub
    split_ifs with he
    · exact he.symm
    · rw [iht, ihu]
  | _ => simp_all [STm.aeadSub]

/-- The separation condition of a term at the names `own` of the game: a name of `own` occurs
only in the encryption `henc(⟨m, a⟩, k[ik])`. -/
def STm.AeadSep {V : Type} (d : AEADSpot N F) (m a : F.D)
    (own : (s : N.Sym) → N.Idx s → Bool) : STm N F V → Prop
  | .name s i => own s i = false
  | .cst _ => True
  | .bool _ => True
  | .fn _ t => STm.AeadSep d m a own t
  | .hash h t u => STm.hash h t u = d.realT m a ∨
      (STm.AeadSep d m a own t ∧ STm.AeadSep d m a own u)
  | .pair t u => STm.AeadSep d m a own t ∧ STm.AeadSep d m a own u
  | .fst t => STm.AeadSep d m a own t
  | .snd t => STm.AeadSep d m a own t
  | .ite c t e => STm.AeadSep d m a own c ∧ STm.AeadSep d m a own t ∧ STm.AeadSep d m a own e
  | .eq t u => STm.AeadSep d m a own t ∧ STm.AeadSep d m a own u
  | .input => True
  | .var _ => True

/-! ## Simulator terms -/

section Tm

variable (d : AEADSpot N F) (m a : F.D) {W : Type} (ctMsg : W → SqMsg F) {A : ActSig}
  {C : CellSig}

open Classical in
/-- A term over the cells `C` as a simulator term of the AEAD interface: the encryption
`henc(⟨m, a⟩, k[ik])` is the challenge call, and every cell is its slot. -/
noncomputable def aeadTm : STm N F (CRef C) → DTm (aeadIface (N := N) ctMsg) A
  | .name s i => .name s i
  | .cst c => .cst c
  | .bool b => .bool b
  | .fn f t => .fn f (aeadTm t)
  | .hash h t u =>
    if STm.hash h t u = d.realT m a then .call AEADOrc.chal () Fin.elim0
    else .hash h (aeadTm t) (aeadTm u)
  | .pair t u => .pair (aeadTm t) (aeadTm u)
  | .fst t => .fst (aeadTm t)
  | .snd t => .snd (aeadTm t)
  | .ite c t e => .ite (aeadTm c) (aeadTm t) (aeadTm e)
  | .eq t u => .eq (aeadTm t) (aeadTm u)
  | .input => .input
  | .var r => SimProtoS.cell C r

/-- The raw form of `aeadTm` has no `prev` node. -/
theorem prevFree_aeadTm (t : STm N F (CRef C)) :
    ((aeadTm (A := A) d m a ctMsg t).toRaw SqExt.none).PrevFree := by
  induction t with
  | hash h t u iht ihu =>
    unfold aeadTm
    split_ifs
    · exact fun j => j.elim0
    · exact ⟨iht, ihu⟩
  | _ => simp_all [aeadTm, DTm.toRaw, DTm.PrevFree, SimProtoS.cell]

/-- The protocol term of the raw form of `aeadTm t`, against a raw side whose challenge template
is `T`, is `t` with the encryption replaced by `T`. -/
theorem proj_aeadTm (S : EquivSide (aeadRawIface (N := N) (F := F))) (T : STm N F (CRef C))
    (hT : ∀ ρ : Fin 0 → STm N F (CRef C), (S.tmpl AEADOrc.chal ()).bind ρ = T)
    (t : STm N F (CRef C)) :
    ((aeadTm (A := A) d m a ctMsg t).toRaw SqExt.none).proj S (C.refs.map STm.var) =
      t.aeadSub d m a T := by
  induction t with
  | var r => exact SimProtoS.proj_cell S r
  | hash h t u iht ihu =>
    unfold aeadTm STm.aeadSub
    split_ifs
    · exact hT _
    · simp [DTm.toRaw, DTm.proj, iht, ihu]
  | _ => simp_all [aeadTm, DTm.toRaw, DTm.proj, STm.aeadSub]

/-- The raw form of `aeadTm t` samples no name a raw side owns when `t` is separated at the
side's names. -/
theorem simNames_aeadTm (S : EquivSide (aeadRawIface (N := N) (F := F))) (t : STm N F (CRef C))
    (ht : t.AeadSep d m a S.lens.owns) :
    ((aeadTm (A := A) d m a ctMsg t).toRaw SqExt.none).SimNames S := by
  induction t with
  | hash h t u iht ihu =>
    unfold aeadTm
    split_ifs with he
    · exact fun j => j.elim0
    · simp only [STm.AeadSep, he, false_or] at ht
      exact ⟨iht ht.1, ihu ht.2⟩
  | _ => simp_all [aeadTm, DTm.toRaw, DTm.SimNames, STm.AeadSep, SimProtoS.cell]

end Tm

/-! ## The simulator and the rule -/

section Rule

variable (d : AEADSpot N F) (m a : F.D) {W : Type} (ctMsg : W → SqMsg F) {A : ActSig}
  {C : CellSig}

/-- **The simulator of the AEAD rule over cells.** The terms of `P` through `aeadTm`. -/
noncomputable def aeadSimS (P : SqProtoS N F A C) : SimProtoS (aeadIface (N := N) ctMsg) A C where
  init := P.init
  cond b i := aeadTm d m a ctMsg (P.cond b i)
  out b i := aeadTm d m a ctMsg (P.out b i)
  upd b i r := (P.upd b i r).map (aeadTm d m a ctMsg)
  dep := P.dep

/-- The protocol `P` with every encryption `henc(⟨m, a⟩, k[ik])` replaced by the uniform
ciphertext `femb(c[ic])`. -/
noncomputable def SqProtoS.aeadAt (P : SqProtoS N F A C) : SqProtoS N F A C where
  init := P.init
  cond b i := (P.cond b i).aeadSub d m a d.idealT
  out b i := (P.out b i).aeadSub d m a d.idealT
  upd b i r := (P.upd b i r).map fun t => t.aeadSub d m a d.idealT
  dep := P.dep

/-- **The separation condition of the AEAD rule over cells** at the names `own`: the initial
terms read no name of `own`, and the conditions, outputs and updates are separated. -/
def SqProtoS.AeadSepAt (P : SqProtoS N F A C) (own : (s : N.Sym) → N.Idx s → Bool) : Prop :=
  (∀ r s j, (P.init r).occurs s j = true → own s j = false) ∧
    (∀ b i, (P.cond b i).AeadSep d m a own ∧ (P.out b i).AeadSep d m a own) ∧
    (∀ b i r t, P.upd b i r = some t → t.AeadSep d m a own)

/-- **Bi-deduction at the AEAD equivalence over cells.** At a call bound `q` of at least the
budget of `aeadSimS`, the raw form of `aeadSimS` deduces, against the side `real` of the AEAD
equivalence, every protocol `Q` whose terms are those of `P` with the encryption replaced by the
template of the side. -/
theorem aeadSimS_deducesS (real : Bool) (q : ℕ) (P Q : SqProtoS N F A C)
    (hq : (aeadSimS d m a ctMsg P).budget ≤ q)
    (hsep : P.AeadSepAt d m a (aeadSide (N := N) (F := F) d m a real q).lens.owns)
    (hQi : Q.init = P.init) (hQd : Q.dep = P.dep)
    (hQc : ∀ b i, Q.cond b i =
      (P.cond b i).aeadSub d m a (if real then d.realT m a else d.idealT))
    (hQo : ∀ b i, Q.out b i =
      (P.out b i).aeadSub d m a (if real then d.realT m a else d.idealT))
    (hQu : ∀ b i r, Q.upd b i r =
      (P.upd b i r).map fun t => t.aeadSub d m a (if real then d.realT m a else d.idealT)) :
    ∃ Inv σ, ((aeadSimS d m a ctMsg P).toRaw SqExt.none).DeducesS
      (aeadSide (N := N) (F := F) d m a real q) Q Inv σ := by
  obtain ⟨hinitN, hct, hut⟩ := hsep
  have hT : ∀ ρ : Fin 0 → STm N F (CRef C),
      ((aeadSide (N := N) (F := F) d m a real q).tmpl AEADOrc.chal ()).bind ρ =
        if real then d.realT m a else d.idealT := by
    intro ρ
    cases real <;> simp [aeadSide, EquivSide.ofTmpl, aeadSpec, aeadTmpl, AEADSpot.realT,
      AEADSpot.idealT, STm.bind]
  refine ⟨_, _, SimProtoS.deduces_of_projS_budget (aeadSpec d m a real q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) _ Q (fun _ _ => True)
    (fun _ => (SimProtoS.budget_toRaw _ _).trans_le hq) ?_ ?_ hQi.symm ?_ ?_ ?_ hQd.symm ?_
    (by rw [hQi]; exact hinitN) (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun ν h e _ _ => SimProtoS.stepPrePS_of_forall _ _ _ (fun _ _ _ _ _ => ⟨trivial, rfl⟩)
      ν h _ e _)⟩
  · intro o ix ν inp ρ
    cases real <;> rfl
  · intro b i
    refine ⟨prevFree_aeadTm d m a ctMsg _, prevFree_aeadTm d m a ctMsg _, fun r t ht => ?_⟩
    simp only [aeadSimS, SimProtoS.toRaw, Option.map_map, Option.map_eq_some_iff] at ht
    obtain ⟨u, -, rfl⟩ := ht
    exact prevFree_aeadTm d m a ctMsg u
  · intro b i
    rw [hQc]
    exact proj_aeadTm d m a ctMsg _ _ hT _
  · intro b i
    rw [hQo]
    exact proj_aeadTm d m a ctMsg _ _ hT _
  · intro b i r
    rw [hQu]
    cases hu : P.upd b i r with
    | none => simp [aeadSimS, SimProtoS.toRaw, hu]
    | some t =>
      simp only [aeadSimS, SimProtoS.toRaw, hu, Option.map_some]
      exact congrArg some (proj_aeadTm d m a ctMsg _ _ hT t)
  · intro b i
    refine ⟨simNames_aeadTm d m a ctMsg _ _ (hct b i).1,
      simNames_aeadTm d m a ctMsg _ _ (hct b i).2, fun r t ht => ?_⟩
    simp only [aeadSimS, SimProtoS.toRaw, Option.map_map, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact simNames_aeadTm d m a ctMsg _ u (hut b i r u hu)

variable {K Ct AD : Type} [SampleableType K] [SampleableType Ct]
  (D : AEADDef K Ct AD) (pt : K) (ad : AD) (ek : K ≃ N.Val d.k) (ec : Ct ≃ N.Val d.c)
  (ctMsgC : Ct → SqMsg F)
  (henc : ∀ κ, F.hash d.henc (.pair (.dat m) (.dat a)) (.name d.k (ek κ)) =
    ctMsgC (D.encrypt κ pt ad))
  (hemb : ∀ w, F.fn d.femb (.name d.c (ec w)) = ctMsgC w)

include henc hemb in
/-- **The AEAD rule over cells.** A protocol in which the key name `k[ik]` occurs only in the
encryption `henc(⟨m, a⟩, k[ik])` and the ciphertext name `c[ic]` does not occur is equivalent to
the protocol with the uniform ciphertext `femb(c[ic])` in place of every such encryption, with
bound at the environment `Z` the AEAD advantage of `aeadChalRed` of the reduction of `Z` against
`aeadSimS`. The rule is the `crypto` rule at the sides of the AEAD equivalence at the call bound
of the budget of `aeadSimS`. -/
theorem aead_ruleS (P : SqProtoS N F A C)
    (hsepL : P.AeadSepAt d m a (NameLens.name d.k d.ik ek).owns)
    (hsepR : P.AeadSepAt d m a (NameLens.name d.c d.ic ec).owns) :
    Indist P.sysS (P.aeadAt d m a).sysS fun _ Z =>
      AEAD_Advantage D pt ad (aeadChalRed ((aeadSimS d m a ctMsgC P).oprot.reduction Z)) := by
  have hoL : (aeadSide (N := N) (F := F) d m a true (aeadSimS d m a ctMsgC P).budget).lens.owns =
      (NameLens.name d.k d.ik ek).owns := by
    funext s j
    by_cases hs : (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.k, d.ik⟩ <;>
      simp [aeadSide, EquivSide.ofTmpl, SlotSpec.lens, nameLens, aeadSpec, NameLens.name, hs]
  have hoR : (aeadSide (N := N) (F := F) d m a false (aeadSimS d m a ctMsgC P).budget).lens.owns =
      (NameLens.name d.c d.ic ec).owns := by
    funext s j
    by_cases hs : (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.c, d.ic⟩ <;>
      simp [aeadSide, EquivSide.ofTmpl, SlotSpec.lens, nameLens, aeadSpec, NameLens.name, hs]
  obtain ⟨_, _, hL⟩ := aeadSimS_deducesS d m a ctMsgC true (aeadSimS d m a ctMsgC P).budget P P
    le_rfl (hoL ▸ hsepL) rfl rfl (fun _ _ => (STm.aeadSub_realT d m a _).symm)
    (fun _ _ => (STm.aeadSub_realT d m a _).symm)
    (fun _ _ _ => by cases P.upd _ _ _ <;> simp [STm.aeadSub_realT])
  obtain ⟨_, _, hR⟩ := aeadSimS_deducesS d m a ctMsgC false (aeadSimS d m a ctMsgC P).budget P
    (P.aeadAt d m a) le_rfl (hoR ▸ hsepR) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl)
  refine crypto_ruleS_toRaw SqExt.none (aeadSide d m a true (aeadSimS d m a ctMsgC P).budget)
    (aeadSide d m a false (aeadSimS d m a ctMsgC P).budget) P (P.aeadAt d m a)
    (aeadSimS d m a ctMsgC P) hL hR (fun B => AEAD_Advantage D pt ad (aeadChalRed B))
    fun B hB => ?_
  have h := aeadEquiv_adv d D pt ad m a ek ec ctMsgC henc hemb
    (aeadSimS d m a ctMsgC P).budget B
  rw [OracleAdv.cap_eq_of_isQueryBound [] hB (fun _ => le_rfl)] at h
  have hf : (aeadIface (N := N) ctMsgC).rawDec SqExt.none = fun _ => AEADOrc.chal :=
    funext fun x => by rcases x with ⟨⟨⟨⟩, _⟩, _⟩; rfl
  rw [GameIface.subst_rawImpl, hf]
  exact h

end Rule

end CatCrypt.Crypto.SquirrelLogic

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.CryptoSBudget
public import CatCryptCore.Squirrel.CryptoRule.Games.ODH

/-!
# The PRF-ODH equivalence over protocols with cells

The `crypto` rule for protocols with cells (`crypto_ruleS`) at the snPRF-ODH equivalence
`odhEquiv`. A protocol assigns to one cell `r₀`, at one action instance `(a₀, i₀)`, the key
`prf(g^(ab), ℓ)`, written `hprf(ℓ, hexp(g^b, a))`; elsewhere the exponents `a`, `b` occur only
in the public values `g^a`, `g^b`, and the label `ℓ` is a term of the same kind, so that it may
hold further Diffie-Hellman values `hexp(g^a, x)`, `hexp(g^b, y)` of exponents the simulator
samples. That protocol is equivalent to the protocol that assigns the fresh key `femb(c)`, with
bound the snPRF-ODH advantage of `snPrfOdhRed` of the reduction of the environment.

The sides of `odhEquiv` are replicated slot packages over the raw interface whose cells hold the
challenge label and the `ODHu` flag. The raw form of the simulator calls `gu` and `gv`, which
write no cell, and the challenge once, at the instance `(a₀, i₀)`; before that instance the
replayed state holds the initial cells, so the challenge condition holds. The deduction is the
criterion with a budget `SimProtoS.deduces_of_projS_budget` at a call bound of the budget of the
simulator.

## Main results

* `odhTm`, `STm.OdhSep` — a term over cells as a simulator term whose public values `g^a`,
  `g^b` are the calls `gu`, `gv`, and the condition under which it samples no name of the game.
* `SimProtoS.reduction_toRaw_enc` — the reduction against a simulator with cells is the
  reduction against its raw form with the answers encoded by any encoding that reads as the
  interface reads.
* `odhSimS`, `SqProtoS.odhAt` — the simulator and the protocol with the fresh key at the spot.
* `odhSimS_deducesS` — the bi-deduction of the raw form of `odhSimS` against either side of
  `odhEquiv` at a call bound of at least its budget.
* `odh_ruleS` — the rule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ## Raw answers read through the interface -/

section RawRead

variable (X : SqExt N F) {A : ActSig} {C : CellSig} {I : GameIface N F}

/-- A simulator with cells over a raw interface is its own raw form. -/
theorem SimProtoS.toRaw_raw {Orc : Type} {ar : Orc → ℕ} {Ix : Orc → Type}
    (D : SimProtoS (GameIface.raw X Orc ar Ix) A C) : D.toRaw X = D := by
  cases D with
  | mk init cond out upd dep =>
    simp only [SimProtoS.toRaw, DTm.toRaw_raw]
    congr
    funext a i r
    cases upd a i r <;> simp [DTm.toRaw_raw]

/-- **The reduction against `D` with the answers encoded by `enc`.** If the raw answer `enc a` of
every answer reads as `a`, the reduction against a simulator with cells is the reduction against
its raw form with the raw queries decoded and the answers encoded by `enc`. -/
theorem SimProtoS.reduction_toRaw_enc (D : SimProtoS I A C) (enc : I.A → (I.toRaw X).A)
    (henc : ∀ a, ansMsg X (enc a) = I.read a) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    D.oprot.reduction Z =
      OracleAdv.mapQueryAnswer (I.rawDec X) enc ((D.toRaw X).oprot.reduction Z) := by
  have hn := SimProtoS.oprot_toRaw X (D.toRaw X)
  rw [SimProtoS.toRaw_raw] at hn
  have hr : (D.toRaw X).oprot.reduction Z = OracleAdv.mapQueryAnswer
      ((I.toRaw X).rawDec X) ((I.toRaw X).rawEnc X) ((D.toRaw X).oprot.reduction Z) := by
    conv_lhs => rw [← hn]
    rw [OProt.reduction_mapQA, OracleAdv.mapQueryAnswer_eq_subst]
  rw [SimProtoS.reduction_toRaw X D Z, GameIface.subst_rawImpl, hr,
    OracleAdv.mapQueryAnswer_mapQueryAnswer, OracleAdv.mapQueryAnswer_mapQueryAnswer]
  congr 1
  funext a
  simp only [Function.comp_apply, GameIface.rawEnc, henc]
  rfl

end RawRead

/-! ## Terms over cells with the public values as calls -/

section Tm

variable {K : Type} (d : OdhSpot N F) (kMsg : K → SqMsg F) {A : ActSig} {C : CellSig}

open Classical in
/-- A term over the cells `C` as a simulator term of the PRF-ODH interface: the public values
`fexp(a[ia])` and `fexp(b[ib])` are the calls `gu` and `gv`, and every cell is its slot. -/
noncomputable def odhTm : STm N F (CRef C) → DTm (odhIface (N := N) kMsg) A
  | .name s i => .name s i
  | .cst c => .cst c
  | .bool b => .bool b
  | .fn f t =>
    if f = d.fexp ∧ t = .name d.a d.ia then .call OdhOrc.gu () Fin.elim0
    else if f = d.fexp ∧ t = .name d.b d.ib then .call OdhOrc.gv () Fin.elim0
    else .fn f (odhTm t)
  | .hash h t u => .hash h (odhTm t) (odhTm u)
  | .pair t u => .pair (odhTm t) (odhTm u)
  | .fst t => .fst (odhTm t)
  | .snd t => .snd (odhTm t)
  | .ite c t e => .ite (odhTm c) (odhTm t) (odhTm e)
  | .eq t u => .eq (odhTm t) (odhTm u)
  | .input => .input
  | .var r => SimProtoS.cell C r

/-- The separation condition of a term at the names `own` of the game: a name of `own` occurs
only in the public values `fexp(a[ia])`, `fexp(b[ib])`. -/
def STm.OdhSep (own : (s : N.Sym) → N.Idx s → Bool) {V : Type} : STm N F V → Prop
  | .name s i => own s i = false
  | .cst _ => True
  | .bool _ => True
  | .fn f t => (f = d.fexp ∧ t = .name d.a d.ia) ∨ (f = d.fexp ∧ t = .name d.b d.ib) ∨
      STm.OdhSep own t
  | .hash _ t u => STm.OdhSep own t ∧ STm.OdhSep own u
  | .pair t u => STm.OdhSep own t ∧ STm.OdhSep own u
  | .fst t => STm.OdhSep own t
  | .snd t => STm.OdhSep own t
  | .ite c t e => STm.OdhSep own c ∧ STm.OdhSep own t ∧ STm.OdhSep own e
  | .eq t u => STm.OdhSep own t ∧ STm.OdhSep own u
  | .input => True
  | .var _ => True

/-- The raw form of `odhTm` has no `prev` node. -/
theorem prevFree_odhTm (t : STm N F (CRef C)) :
    ((odhTm (A := A) d kMsg t).toRaw SqExt.none).PrevFree := by
  induction t with
  | fn f t ih =>
    unfold odhTm
    split_ifs <;> simp_all [DTm.toRaw, DTm.PrevFree]
  | _ => simp_all [odhTm, DTm.toRaw, DTm.PrevFree, SimProtoS.cell]

/-- The protocol term of the raw form of `odhTm t`, against a raw side whose templates of `gu`
and `gv` are the public values, is `t`. -/
theorem proj_odhTm (S : EquivSide (odhRawIface (N := N) (F := F)))
    (hgu : S.tmpl OdhOrc.gu () = d.gaT) (hgv : S.tmpl OdhOrc.gv () = d.gbT)
    (t : STm N F (CRef C)) :
    ((odhTm (A := A) d kMsg t).toRaw SqExt.none).proj S (C.refs.map STm.var) = t := by
  induction t with
  | var r => exact SimProtoS.proj_cell S r
  | fn f t ih =>
    unfold odhTm
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      simp [DTm.toRaw, DTm.proj, hgu, OdhSpot.gaT, STm.bind]
    · obtain ⟨rfl, rfl⟩ := h2
      simp [DTm.toRaw, DTm.proj, hgv, OdhSpot.gbT, STm.bind]
    · simp [DTm.toRaw, DTm.proj, ih]
  | _ => simp_all [odhTm, DTm.toRaw, DTm.proj]

/-- The raw form of `odhTm t` samples no name a raw side owns when `t` is separated at the
side's names. -/
theorem simNames_odhTm (S : EquivSide (odhRawIface (N := N) (F := F))) (t : STm N F (CRef C))
    (ht : t.OdhSep d S.lens.owns) : ((odhTm (A := A) d kMsg t).toRaw SqExt.none).SimNames S := by
  induction t with
  | fn f t ih =>
    unfold odhTm
    split_ifs with h1 h2
    · exact fun j => j.elim0
    · exact fun j => j.elim0
    · simp only [STm.OdhSep] at ht
      simp only [DTm.toRaw, DTm.SimNames]
      exact ih (by tauto)
  | _ => simp_all [odhTm, DTm.toRaw, DTm.SimNames, STm.OdhSep, SimProtoS.cell]

end Tm

/-! ## The simulator and the rule -/

section Rule

variable {X K : Type} [Fintype X] [Nonempty X] [SampleableType K]
  (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)
  (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : K ≃ N.Val d.c)
  (pub : X → SqMsg F) (odh : X → SqMsg F → SqMsg F → K) (kMsg : K → SqMsg F)
  (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = pub x)
  (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = pub y)
  (hO : ∀ x S m, F.hash d.hprf m (F.hash d.hexp S (.name d.a (ea x))) = kMsg (odh x S m))
  (hC : ∀ r, F.fn d.femb (.name d.c (ec r)) = kMsg r)
  {A : ActSig} {C : CellSig}

open Classical in
/-- **The simulator of the PRF-ODH rule over cells.** The terms of `P` through `odhTm`, except
the update of the cell `r₀` at the instance `(a₀, i₀)`, which is the challenge at the label
`ℓ`. -/
noncomputable def odhSimS (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C)
    (ℓ : STm N F (CRef C)) : SimProtoS (odhIface (N := N) kMsg) A C where
  init := P.init
  cond a i := odhTm d kMsg (P.cond a i)
  out a i := odhTm d kMsg (P.out a i)
  upd a i r :=
    if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀ then
      some (.call OdhOrc.chal () ![odhTm d kMsg ℓ])
    else (P.upd a i r).map (odhTm d kMsg)
  dep := P.dep

open Classical in
/-- The protocol `P` with the fresh key `femb(c[ic])` assigned to the cell `r₀` at the instance
`(a₀, i₀)`. -/
noncomputable def SqProtoS.odhAt (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (r₀ : CRef C) : SqProtoS N F A C where
  init := P.init
  cond := P.cond
  out := P.out
  upd a i r :=
    if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀ then
      some (.fn d.femb (.name d.c d.ic))
    else P.upd a i r
  dep := P.dep

open Classical in
/-- **The separation condition of the PRF-ODH rule over cells** at the names `own`: the initial
terms read no name of `own`, and the conditions, the outputs, the updates other than that of `r₀`
at `(a₀, i₀)`, and the label `ℓ` are separated. -/
def SqProtoS.OdhSepAt (P : SqProtoS N F A C) (own : (s : N.Sym) → N.Idx s → Bool)
    (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) : Prop :=
  (∀ r s j, (P.init r).occurs s j = true → own s j = false) ∧
    (∀ a i, (P.cond a i).OdhSep d own ∧ (P.out a i).OdhSep d own) ∧
    (∀ a i r t, P.upd a i r = some t →
      ¬((⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀) → t.OdhSep d own) ∧
    ℓ.OdhSep d own

omit [Fintype X] [Nonempty X] [SampleableType K] in
/-- The names a side of `odhEquiv` owns are those of the lens of the exponents and the key. -/
theorem odhSide_owns (real : Bool) (q : ℕ) :
    (odhSide d hab hca hcb real q).lens.owns =
      (d.toDH.lensR d.c d.ic hab hca hcb ea eb ec).owns := by
  funext s j
  simp only [odhSide, EquivSide.ofTmpl, SlotSpec.lens, nameLens, odhSpec, OdhSpot.names,
    OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL, NameLens.prod, NameLens.name, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_assoc, Bool.decide_or]
  congr

omit [SampleableType K] in
/-- The raw forms of the terms of `odhTm` meet the user precondition of a side of `odhEquiv` at
every state and keep its cells. -/
theorem pre_post_odhTm (real : Bool) (q : ℕ) (t : STm N F (CRef C)) (ν : NameVal N)
    (h : SqHist F A) (inp : SqMsg F) (env : List (SqMsg F))
    (s : (odhSide d hab hca hcb real q).game.State) :
    ((odhTm (A := A) d kMsg t).toRaw SqExt.none).PreP (odhSide d hab hca hcb real q)
        ((odhSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)) ν h inp env s ∧
      (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
          (((odhTm (A := A) d kMsg t).toRaw SqExt.none).post
            (odhSide d hab hca hcb real q) ν h inp env s) =
        (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s := by
  induction t generalizing s with
  | fn f t ih =>
    unfold odhTm
    split_ifs
    · exact ⟨⟨trivial, trivial, rfl⟩,
        odhSpec_cellsOf_next_pub d hab hca hcb real q _ s .gu (.inl rfl) _⟩
    · exact ⟨⟨trivial, trivial, rfl⟩,
        odhSpec_cellsOf_next_pub d hab hca hcb real q _ s .gv (.inr rfl) _⟩
    · simp only [DTm.toRaw, DTm.PreP, DTm.post]
      exact ih s
  | hash g t u iht ihu =>
    simp only [odhTm, DTm.toRaw, DTm.PreP, DTm.post]
    exact ⟨⟨(iht s).1, (ihu _).1⟩, (ihu _).2.trans (iht s).2⟩
  | pair t u iht ihu =>
    simp only [odhTm, DTm.toRaw, DTm.PreP, DTm.post]
    exact ⟨⟨(iht s).1, (ihu _).1⟩, (ihu _).2.trans (iht s).2⟩
  | eq t u iht ihu =>
    simp only [odhTm, DTm.toRaw, DTm.PreP, DTm.post]
    exact ⟨⟨(iht s).1, (ihu _).1⟩, (ihu _).2.trans (iht s).2⟩
  | ite c t e ihc iht ihe =>
    simp only [odhTm, DTm.toRaw, DTm.PreP, DTm.post]
    refine ⟨⟨(ihc s).1, ?_⟩, ?_⟩
    · split
      · exact (iht _).1
      · exact (ihe _).1
    · split
      · exact (iht _).2.trans (ihc s).2
      · exact (ihe _).2.trans (ihc s).2
  | fst t ih =>
    simp only [odhTm, DTm.toRaw, DTm.PreP, DTm.post]
    exact ih s
  | snd t ih =>
    simp only [odhTm, DTm.toRaw, DTm.PreP, DTm.post]
    exact ih s
  | _ => simp_all [odhTm, DTm.toRaw, DTm.PreP, DTm.post, SimProtoS.cell]

/-- The challenge condition holds at a call from a state whose label cell holds `false`. -/
theorem odhSpec_cond_chal (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (n : ℕ)
    (args : Fin 1 → SqMsg F)
    (hs : (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (.bool false)) :
    ((odhSpec d hab hca hcb real q).cond .chal ()).eval
      (((odhSpec d hab hca hcb real q).callMem ((odhSpec d hab hca hcb real q).lens.get ν)
        s.2.st.1 n (o := .chal) args).env [(0, n)]) = (sqSig N F).boolVal true := by
  have hc := (odhSpec d hab hca hcb real q).callMem_cell
    ((odhSpec d hab hca hcb real q).lens.get ν) s.2.st.1 n (o := .chal) args
  change s.2.st.1.mem.cell 0 = _ at hs
  change (odhEqE (.cell 0) (odhBoolE false)).eval _ = (msgVal (.bool true) : GameLang.Val _)
  simp [GameLang.Exp.eval, GameLang.Exp.evalList, GameLang.Mem.env, hc, hs, sqInterp]

omit [SampleableType K] in
open Classical in
/-- The raw updates of the simulator meet the user precondition from a state whose label cell
holds `false` when the challenge update of `r₀` at `(a₀, i₀)` is among them, and they keep the
cells when it is not. -/
theorem updPre_odhSimS (real : Bool) (q : ℕ) (P : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (env : List (SqMsg F)) :
    ∀ rs : List (CRef C), rs.Nodup →
      ∀ s : (odhSide d hab hca hcb real q).game.State,
        (((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) →
          (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
            msgVal (.bool false)) →
        ((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).UpdPreP
            (odhSide d hab hca hcb real q)
            ((odhSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)) ν h e env rs s ∧
          (¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) →
            (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
                (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).updPost
                  (odhSide d hab hca hcb real q) ν h e env rs s) =
              (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s)
  | [], _, s, _ => ⟨trivial, fun _ => rfl⟩
  | r :: rs, hnd, s, hs => by
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := updPre_odhSimS real q P a₀ i₀ r₀ ℓ ν h e env rs hnd'
    simp only [SimProtoS.UpdPreP, SimProtoS.updPost]
    by_cases hsp : (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀
    · have hu : ((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).upd e.act e.ix r =
          some ((DTm.call OdhOrc.chal () ![odhTm d kMsg ℓ]).toRaw SqExt.none) := by
        simp only [SimProtoS.toRaw, odhSimS, hsp, and_self, ite_true, Option.map_some]
      obtain ⟨hsp1, rfl⟩ := hsp
      rw [hu]
      have hpp := pre_post_odhTm d hab hca hcb kMsg real q ℓ ν h e.inp env s
      have hs0 := hs ⟨hsp1, List.mem_cons_self⟩
      refine ⟨⟨⟨⟨hpp.1, trivial⟩, trivial, odhSpec_cond_chal d hab hca hcb real q ν _ _ _
        ((congrFun hpp.2 0).trans hs0)⟩, (ih _ fun H => absurd H.2 hr).1⟩,
        fun H => absurd ⟨hsp1, List.mem_cons_self⟩ H⟩
    · have hu : ((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).upd e.act e.ix r =
          ((P.upd e.act e.ix r).map (odhTm d kMsg)).map (DTm.toRaw SqExt.none) := by
        simp only [SimProtoS.toRaw, odhSimS, hsp, ite_false]
      rw [hu]
      have hs' : ((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) →
          (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
            msgVal (.bool false) :=
        fun H => hs ⟨H.1, List.mem_cons_of_mem _ H.2⟩
      have hn : ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ r :: rs) →
          ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) :=
        fun H H' => H ⟨H'.1, List.mem_cons_of_mem _ H'.2⟩
      cases P.upd e.act e.ix r with
      | none => exact ⟨(ih s hs').1, fun H => (ih s hs').2 (hn H)⟩
      | some t =>
        have hpp := pre_post_odhTm d hab hca hcb kMsg real q t ν h e.inp env s
        simp only [Option.map_some]
        refine ⟨⟨hpp.1, (ih _ fun H => (congrFun hpp.2 0).trans (hs' H)).1⟩, fun H => ?_⟩
        exact ((ih _ fun H' => (congrFun hpp.2 0).trans (hs' H')).2 (hn H)).trans hpp.2

omit [SampleableType K] in
open Classical in
/-- Before the instance `(a₀, i₀)`, the replayed state of the raw form of the simulator holds
the initial cells. -/
theorem replayS_odhSimS (real : Bool) (q : ℕ) (P : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) (ν : NameVal N)
    (store : SqHist F A → SqStore F C) :
    ∀ h : SqHist F A, (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key →
      (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
          (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).replayS
            (odhSide d hab hca hcb real q) ν store h) =
        ((odhSpec d hab hca hcb real q).pkg (fun _ => 0)).initMem.cell
  | [], _ => rfl
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := replayS_odhSimS real q P a₀ i₀ r₀ ℓ ν store h hx.2
    have hne : ¬((⟨x.act, x.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧
        r₀ ∈ (C.refs : List (CRef C))) := fun H => hx.1 (by simp [Entry.key, H.1])
    rw [SimProtoS.replayS]
    unfold SimProtoS.stepPostS
    have hc := (pre_post_odhTm d hab hca hcb kMsg real q (P.cond x.act x.ix) ν h x.inp
      (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).env ν (store h))
      (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).replayS
        (odhSide d hab hca hcb real q) ν store h)).2
    split_ifs
    · exact ((updPre_odhSimS d hab hca hcb kMsg real q P a₀ i₀ r₀ ℓ ν h
        ⟨x.act, x.ix, x.inp⟩ (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).env ν (store h))
        C.refs C.nodup_refs _ (fun H => absurd H hne)).2 hne).trans
        (((pre_post_odhTm d hab hca hcb kMsg real q (P.out x.act x.ix) ν h x.inp
          (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).env ν (store h)) _).2).trans
          (hc.trans ih))
    · exact hc.trans ih

omit [SampleableType K] in
open Classical in
/-- **Bi-deduction at the PRF-ODH equivalence over cells.** At a call bound `q` of at least the
budget of `odhSimS`, the raw form of `odhSimS` deduces, against the side `real` of `odhEquiv`,
every protocol `Q` with the terms of `P` except at the update of `r₀` at `(a₀, i₀)`, which is the
challenge template of the side at the label `ℓ`. -/
theorem odhSimS_deducesS (real : Bool) (q : ℕ) (P Q : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C))
    (hq : (odhSimS d kMsg P a₀ i₀ r₀ ℓ).budget ≤ q)
    (hsep : P.OdhSepAt d (odhSide d hab hca hcb real q).lens.owns a₀ i₀ r₀ ℓ)
    (hQi : Q.init = P.init) (hQc : Q.cond = P.cond) (hQo : Q.out = P.out) (hQd : Q.dep = P.dep)
    (hQu : ∀ a i r, Q.upd a i r =
      if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀ then
        some ((d.tmpl real OdhOrc.chal).bind ![ℓ])
      else P.upd a i r) :
    ∃ Inv σ, ((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).DeducesS
      (odhSide d hab hca hcb real q) Q Inv σ := by
  obtain ⟨hinitN, hct, hut, hℓ⟩ := hsep
  refine ⟨_, _, SimProtoS.deduces_of_projS_budget (odhSpec d hab hca hcb real q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) _ Q (fun _ _ => True)
    (fun _ => (SimProtoS.budget_toRaw _ _).trans_le hq) ?_ ?_ hQi.symm ?_ ?_ ?_ hQd.symm ?_
    (by rw [hQi]; exact hinitN) (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    refine ⟨prevFree_odhTm d kMsg _, prevFree_odhTm d kMsg _, fun r t ht => ?_⟩
    simp only [SimProtoS.toRaw, odhSimS] at ht
    split_ifs at ht
    · cases ht
      intro j
      fin_cases j
      exact prevFree_odhTm d kMsg ℓ
    · simp only [Option.map_map, Option.map_eq_some_iff] at ht
      obtain ⟨u, -, rfl⟩ := ht
      exact prevFree_odhTm d kMsg u
  · intro a i
    rw [hQc]
    exact proj_odhTm d kMsg _ rfl rfl _
  · intro a i
    rw [hQo]
    exact proj_odhTm d kMsg _ rfl rfl _
  · intro a i r
    rw [hQu]
    simp only [SimProtoS.toRaw, odhSimS]
    split_ifs
    · simp only [Option.map_some, DTm.toRaw, DTm.proj, Option.some.injEq]
      congr 1
      funext j
      fin_cases j
      exact proj_odhTm d kMsg _ rfl rfl ℓ
    · cases P.upd a i r with
      | none => rfl
      | some t => exact congrArg some (proj_odhTm d kMsg _ rfl rfl t)
  · intro a i
    refine ⟨simNames_odhTm d kMsg _ _ (hct a i).1, simNames_odhTm d kMsg _ _ (hct a i).2,
      fun r t ht => ?_⟩
    simp only [SimProtoS.toRaw, odhSimS] at ht
    split_ifs at ht with hsp
    · cases ht
      intro j
      fin_cases j
      exact simNames_odhTm d kMsg _ ℓ hℓ
    · simp only [Option.map_map, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact simNames_odhTm d kMsg _ u (hut a i r u hu hsp)
  · intro ν h e _ hen
    have hpp := fun (t : STm N F (CRef C)) s =>
      pre_post_odhTm d hab hca hcb kMsg real q t ν h e.inp
        (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).env ν (Q.storeOf ν h)) s
    refine ⟨(hpp _ _).1, fun _ => ⟨(hpp _ _).1, ?_⟩⟩
    refine (updPre_odhSimS d hab hca hcb kMsg real q P a₀ i₀ r₀ ℓ ν h e _ C.refs C.nodup_refs
      _ fun H => ?_).1
    have hnot : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key := H.1 ▸ hen.1
    have hr := replayS_odhSimS d hab hca hcb kMsg real q P a₀ i₀ r₀ ℓ ν (Q.storeOf ν) h hnot
    exact (congrFun (((hpp (P.out e.act e.ix) _).2).trans
      (((hpp (P.cond e.act e.ix) _).2).trans hr)) 0).trans rfl

include hab hca hcb ea eb ec hA hB hO hC in
open Classical in
/-- **The PRF-ODH rule over cells.** A protocol that assigns `prf(g^(ab), ℓ)` to the cell `r₀`
at the instance `(a₀, i₀)`, and is separated elsewhere, is equivalent to the protocol that
assigns the fresh key `femb(c[ic])` there, with bound at the environment `Z` the snPRF-ODH
advantage of `snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem odh_ruleS (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C)
    (ℓ : STm N F (CRef C)) (hℓ : P.upd a₀ i₀ r₀ = some (d.prfT d.gbT ℓ))
    (hsep : P.OdhSepAt d (d.toDH.lensR d.c d.ic hab hca hcb ea eb ec).owns a₀ i₀ r₀ ℓ) :
    Indist P.sysS (P.odhAt d a₀ i₀ r₀).sysS fun _ Z =>
      snPrfOdhAdvantage pub odh
        (fun pu pv => snPrfOdhRed pu pv ((odhSimS d kMsg P a₀ i₀ r₀ ℓ).oprot.reduction Z)) := by
  have hsep' : ∀ real, P.OdhSepAt d
      (odhSide d hab hca hcb real (odhSimS d kMsg P a₀ i₀ r₀ ℓ).budget).lens.owns a₀ i₀ r₀ ℓ :=
    fun real => (odhSide_owns d hab hca hcb ea eb ec real _).symm ▸ hsep
  obtain ⟨_, _, hL⟩ := odhSimS_deducesS d hab hca hcb kMsg true _ P P a₀ i₀ r₀ ℓ le_rfl
    (hsep' true) rfl rfl rfl rfl fun a i r => by
      split_ifs with hsp
      · obtain ⟨hsp1, rfl⟩ := hsp
        cases hsp1
        rw [hℓ]
        rfl
      · rfl
  obtain ⟨_, _, hR⟩ := odhSimS_deducesS d hab hca hcb kMsg false _ P (P.odhAt d a₀ i₀ r₀) a₀ i₀
    r₀ ℓ le_rfl (hsep' false) rfl rfl rfl rfl fun _ _ _ => rfl
  have h := crypto_ruleS (odhEquiv d hab hca hcb (odhSimS d kMsg P a₀ i₀ r₀ ℓ).budget) P
    (P.odhAt d a₀ i₀ r₀) _ hL hR
  have hc : ∀ (o : OdhOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((odhRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (⟨o, ix⟩ : (_ : OdhOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      ((⟨o, ix⟩ : (_ : OdhOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => le_of_eq ((odhEquiv_adv d hab hca hcb ea eb ec pub odh kMsg
    hA hB hO hC _ _
    (((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).isQueryBoundBy_reduction_zero _ hc Z)
    (by simpa using ((odhSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw
      SqExt.none).isQueryBound_reduction_budget Z)).trans ?_)
  dsimp only
  rw [SimProtoS.reduction_toRaw_enc SqExt.none (odhSimS d kMsg P a₀ i₀ r₀ ℓ) (odhEnc kMsg)
    (ansMsg_odhEnc kMsg) Z]

end Rule

end CatCrypt.Crypto.SquirrelLogic

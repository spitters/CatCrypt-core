/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.SideState
public import CatCryptCore.Squirrel.CryptoRule.SideRaw
public import CatCryptCore.Squirrel.CryptoRule.Games.PRF
public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.ForMathlib.PMFUniformBind

/-!
# The one-time-pad equivalence

The equivalence `xor[j](m) := m ⊕ n[j]` of Squirrel's `xor` rule over a finite group of pads:
on the left the call at the offset `j` returns the message `m` plus the pad `n[j]`, on the
right it returns the pad `n[j]`; every offset is used once and `m` is the encoding of a group
element. Each side is the replicated package of a slot specification over the raw interface: one
slot per offset, and one cell per offset, the flag `offNum j` of the used offset. Against every
adversary whose queries are calls within the call bound, the two sides accept as the real and the
ideal one-time-pad game with queries decoded and answers encoded, and the advantage of the
equivalence is `0`.

## Main results

* `xorOracle`, `xorGame` — the one-time-pad game, real (`m + n[j]`) or ideal (`n[j]`), with the
  state of the used offsets.
* `accept_xorGame` — the two games accept with the same probability.
* `xorExt`, `xorRealE`, `eval_xorRealE` — the extension of the Squirrel signature by the
  decoding of a message to a group element, and the real answer `hxor(decX(x), n[j])` over it,
  which evaluates to the answer of the real game at every message.
* `xorRet`, `xorSpec`, `xorSide`, `xorEquiv` — the returned terms, the slot specification of each
  side with its flag cells, the sides `EquivSide.ofTmpl` and the equivalence.
* `xorUsed`, `XorFlags`, `xorSpec_preU_iff`, `xorSpec_used_next` — the used offsets read off the
  flag cells: the user precondition is the precondition of the game at the used offsets, and a
  call moves the used offsets as the game does.
* `accept_xorSide`, `xorEquiv_adv` — the sides accept as the one-time-pad games, and the
  advantage of the equivalence is `0` against every adversary whose queries are calls.
* `xorProto_xor` — the rule at a protocol that pads two constants with two pads.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## The one-time-pad game -/

section Game

variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X] [Nonempty X] [AddGroup X]

/-- The oracle of the one-time-pad game at the pads `κ` and the used offsets `U`: a query
`(j, x)` at an unused offset returns `x + κ j` (`real`) or `κ j` and marks `j` used; at a used
offset it returns `none`. -/
noncomputable def xorOracle (real : Bool) (κ : J → X) (U : J → Bool) (q : J × X) :
    PMF (Option X × (J → Bool)) :=
  if U q.1 then PMF.pure (none, U)
  else PMF.pure (some (if real then q.2 + κ q.1 else κ q.1), Function.update U q.1 true)

/-- **The one-time-pad game**: uniform pads for every offset, no offset used. -/
noncomputable def xorGame (real : Bool) : KeyedGame (J × X) (Option X) where
  Key := J → X
  State := J → Bool
  keyDist := PMF.uniformFintype (J → X)
  oracle := xorOracle real
  init := fun _ => false

omit [Fintype J] [Fintype X] [Nonempty X] in
/-- A run from used offsets `U` does not read the pad of a used offset. -/
theorem run_xorOracle_update (real : Bool) (κ : J → X) (j : J) (a : X)
    (B : OracleAdv (J × X) (Option X) Bool) :
    ∀ U : J → Bool, U j = true →
      OracleAdv.run (xorOracle real (Function.update κ j a)) B U =
        OracleAdv.run (xorOracle real κ) B U := by
  induction B with
  | ret x => intro U _; rfl
  | rand p k ih => intro U hU; simp only [OracleAdv.run_rand, ih _ U hU]
  | query q k ih =>
    intro U hU
    by_cases hq : U q.1 = true
    · simp only [OracleAdv.run_query, xorOracle, hq, ite_true, PMF.pure_bind, ih _ U hU]
    · have hne : q.1 ≠ j := fun h => hq (h ▸ hU)
      simp only [OracleAdv.run_query, xorOracle, hq, Bool.false_eq_true, ite_false,
        PMF.pure_bind, Function.update_of_ne hne]
      exact ih _ _ (by simp [Function.update_apply, hU])

/-- The run of the game from the used offsets `U` averaged over the pads, with the answer of
the offset `j` resampled. -/
theorem bind_run_xorOracle_query (real : Bool) (U : J → Bool) (q : J × X) (hq : U q.1 = false)
    (k : Option X → OracleAdv (J × X) (Option X) Bool) :
    (PMF.uniformFintype (J → X)).bind (fun κ =>
        OracleAdv.run (xorOracle real κ) (.query q k) U) =
      (PMF.uniformFintype X).bind fun a => (PMF.uniformFintype (J → X)).bind fun κ =>
        OracleAdv.run (xorOracle real κ) (k (some a)) (Function.update U q.1 true) := by
  have hU : Function.update U q.1 true q.1 = true := by simp
  conv_lhs => rw [← Constructions.ECBCPRF.uniform_bind_update q.1]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  simp only [OracleAdv.run_query, xorOracle, hq, Bool.false_eq_true, ite_false, PMF.pure_bind,
    Function.update_self, run_xorOracle_update real _ q.1 _ _ _ hU]
  rw [PMF.bind_comm]
  cases real
  · rfl
  · simp only [ite_true]
    exact bind_uniform_add q.2 fun a => (PMF.uniformFintype (J → X)).bind fun κ =>
      OracleAdv.run (xorOracle true κ) (k (some a)) (Function.update U q.1 true)

/-- **The one-time pad.** From any used offsets, the real and the ideal game, averaged over the
pads, have the same runs. -/
theorem bind_run_xorOracle (B : OracleAdv (J × X) (Option X) Bool) :
    ∀ U : J → Bool,
      (PMF.uniformFintype (J → X)).bind (fun κ => OracleAdv.run (xorOracle true κ) B U) =
        (PMF.uniformFintype (J → X)).bind fun κ => OracleAdv.run (xorOracle false κ) B U := by
  induction B with
  | ret x => intro U; rfl
  | rand p k ih =>
    intro U
    simp only [OracleAdv.run_rand]
    rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformFintype (J → X))]
    simp only [ih]
  | query q k ih =>
    intro U
    by_cases hq : U q.1 = true
    · simp only [OracleAdv.run_query, xorOracle, hq, ite_true, PMF.pure_bind, ih _ U]
    · simp only [Bool.not_eq_true] at hq
      rw [bind_run_xorOracle_query true U q hq, bind_run_xorOracle_query false U q hq]
      simp only [ih]

/-- The real and the ideal one-time-pad games accept with the same probability. -/
theorem accept_xorGame (B : OracleAdv (J × X) (Option X) Bool) :
    (xorGame (J := J) true).accept B = (xorGame false).accept B := by
  simp only [KeyedGame.accept, xorGame, ← PMF.map_bind, bind_run_xorOracle B]

end Game

/-! ## The equivalence -/

variable {N : NameSig} {F : FunSig N}

/-- The message an answer of the one-time-pad game stands for: a group element read through
`ι`, a refusal as `false`. -/
def xorRead {X : Type} (ι : X → F.D) : Option X → SqMsg F
  | some x => .dat (ι x)
  | none => .bool false

/-- The query interface of `xor` for the pad symbol `n`: one oracle of one argument at the
offsets `N.Idx n`, whose argument is read as a group element through `dec`. -/
abbrev xorIface (n : N.Sym) (dec : SqMsg F → N.Val n) (ι : N.Val n → F.D) : GameIface N F where
  Orc := Unit
  arity _ := 1
  Ix _ := N.Idx n
  Q := N.Idx n × N.Val n
  A := Option (N.Val n)
  query _ j args := (j, dec (args 0))
  read := xorRead ι

section Side

open CatCrypt.GameLang

variable (n : N.Sym) [AddGroup (N.Val n)] (hxor : F.Hs) (femb : F.Fn) (dec : SqMsg F → N.Val n)
  (ι : N.Val n → F.D) (hdec : ∀ x, dec (.dat (ι x)) = x)
  (hX : ∀ x v, F.hash hxor (.dat (ι x)) (.name n v) = .dat (ι (x + v)))
  (hE : ∀ v, F.fn femb (.name n v) = .dat (ι v))

/-- The templates of `xor`: `hxor(m, n[j])` on the real side, `femb(n[j])` on the ideal side. -/
def xorTmpl (real : Bool) (j : N.Idx n) : STm N F (Fin 1) :=
  if real then .hash hxor (.var 0) (.name n j) else .fn femb (.name n j)

/-- The extension of the Squirrel signature by the decoding of a message to the encoding of the
group element it stands for, `decX(m) = ι (dec m)`: no extra type code, one extra function
symbol of one message argument. -/
def xorExt : SqExt N F where
  Ty := Empty
  Car _ := Unit
  Fn := Unit
  dom _ := [.msg]
  interp _
    | [a] => .dat (ι (dec (asMsg a)))
    | _ => .empty

/-- The real answer of `xor` as an expression over `xorExt`: `hxor(decX(x), nameMsg(k))` at the
argument expression `x` and the key expression `k`. -/
def xorRealE (x k : Exp (sqSigX N F (xorExt n dec ι))) : Exp (sqSigX N F (xorExt n dec ι)) :=
  .app (SqFn.hash hxor) [.app (SqFn.ext ()) [x], .app (SqFn.nameMsg n) [k]]

include hX in
/-- **The real answer expression of `xor`.** At an argument `m` and a pad `v` it evaluates to
the read of the answer `dec m + v` of the real one-time-pad game, at every message `m`. -/
theorem eval_xorRealE (e : ExpEnv (sqSigX N F (xorExt n dec ι)))
    (x k : Exp (sqSigX N F (xorExt n dec ι))) (m : SqMsg F) (v : N.Val n)
    (hx : x.eval e = msgVal m)
    (hk : k.eval e = (⟨SqTy.name n, v⟩ : Val (sqSigX N F (xorExt n dec ι)))) :
    (xorRealE n hxor dec ι x k).eval e = msgVal (xorRead ι (some (dec m + v))) := by
  simp only [xorRealE, Exp.eval, Exp.evalList, sqSig_interp, hx, hk]
  exact congrArg msgVal (hX (dec m) v)

/-! ### The slot specification of a side -/

/-- **The returned term of `xor`** at the offset `j`: `hxor(decX(x), n[j])` on the real side and
`femb(n[j])` on the ideal side, with the argument `x` at the variable after the names of `n` and
the name `n[j]` at the variable `offNum j`. -/
noncomputable def xorRet (real : Bool) (j : N.Idx n) : Exp (sqSigX N F (xorExt n dec ι)) :=
  if real then xorRealE n hxor dec ι (.var (prfNames n).length [.idx 0]) (.var (offNum j) [])
  else .app (SqFn.fn femb) [.app (SqFn.nameMsg n) [.var (offNum j) []]]

include hX hE in
/-- At a memory holding the pad `v` at `offNum j` and the message `m` at the argument variable,
the returned term evaluates to the read of the answer of the one-time-pad game, `m + v` (real)
or `v` (ideal), at every message `m`. -/
theorem eval_xorRet (real : Bool) (j : N.Idx n) (v : N.Val n) (m : SqMsg F)
    (M : Mem (sqSigX N F (xorExt n dec ι))) (c : ℕ)
    (hn : M.arr (offNum j) [] = some ⟨SqTy.name n, v⟩)
    (ha : M.arr (prfNames n).length [c] = some (msgVal m)) :
    (xorRet n hxor femb dec ι real j).eval (M.env [(0, c)]) =
      msgVal (xorRead ι (some (if real then dec m + v else v))) := by
  cases real
  · simp only [xorRet, Bool.false_eq_true, ↓reduceIte, Exp.eval, Exp.evalList, Mem.env,
      List.map_nil, hn, Option.getD_some, sqSig_interp]
    exact congrArg msgVal (hE v)
  · exact eval_xorRealE n hxor dec ι hX _ _ _ m v
      (by simp only [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, List.map_cons, List.map_nil,
        List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some,
        CvSig.valIdx_idxVal, ha])
      (by simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, hn, Option.getD_some])

/-- **The slot specification of the side `real`** of `xor` at the call bound `q`: the names of
`n`, one slot of one argument at each offset `j`, answered at most `q` times, and one cell per
offset, the flag `offNum j`, initially `false`. A call at `j` answers while its flag is `false`,
sets the flag, and returns `xorRet real j`, which computes the template at every argument that
encodes a group element. -/
noncomputable def xorSpec (real : Bool) (q : ℕ) :
    SlotSpec (xorExt n dec ι) Unit (fun _ => 1) (fun _ => N.Idx n) where
  names := prfNames n
  names_nodup := prfNames_nodup n
  ops := List.ofFn fun i => ⟨(), (Fintype.equivFin (N.Idx n)).symm i⟩
  mem_ops op := List.mem_ofFn.2 ⟨Fintype.equivFin _ op.2, by simp⟩
  q _ := q
  cells := List.ofFn fun i : Fin (Fintype.card (N.Idx n)) =>
    ((i : ℕ), SqTy.msg, .app (SqFn.bool false) [])
  cond _ j := .app SqFn.eq [.cell (offNum j), .app (SqFn.bool false) []]
  writes _ j := [(offNum j, .app (SqFn.bool true) [])]
  ret _ j := xorRet n hxor femb dec ι real j
  tmpl _ j := xorTmpl n hxor femb real j
  argOk _ _ args := ∃ x, args 0 = .dat (ι x)
  ret_eval := by
    rintro ⟨⟩ j ν args M c ⟨x, hx⟩ hn ha
    have h2 := hn ⟨Fintype.equivFin _ j, by simp⟩
    rw [prfNames_get] at h2
    have h1 := ha 0
    simp only [Fin.val_zero, Nat.add_zero] at h1
    rw [eval_xorRet n hxor femb dec ι hX hE real j _ (args 0) M c h2 h1, hx]
    cases real <;> simp [xorTmpl, xorRead, STm.eval, hdec, hX, hE, hx]

/-- **The side `real`** of the one-time-pad equivalence at the call bound `q`: the replication
of the package of `xorSpec real q`, each slot parameter at `q`. -/
noncomputable def xorSide (real : Bool) (q : ℕ) :
    EquivSide ((xorIface n dec ι).toRaw (xorExt n dec ι)) :=
  EquivSide.ofTmpl (xorSpec n hxor femb dec ι hdec hX hE real q) (fun _ => q) (fun _ => 0)
    fun _ => le_rfl

/-- **The one-time-pad equivalence** (`xor`) at the call bound `q`: the padded message on the
left and the pad on the right, on the raw form of the interface `xorIface`. -/
noncomputable def xorEquiv (q : ℕ) : GameEquiv N F where
  I := (xorIface n dec ι).toRaw (xorExt n dec ι)
  L := xorSide n hxor femb dec ι hdec hX hE true q
  R := xorSide n hxor femb dec ι hdec hX hE false q

/-! ### The used offsets in the flag cells -/

/-- The used offsets of a cell map: the offset `j` is used when its flag holds `true`. -/
noncomputable def xorUsed (c : CellId → Val (sqSigX N F (xorExt n dec ι))) (j : N.Idx n) :
    Bool :=
  decide (c (offNum j) = msgVal (.bool true))

/-- The flags of a cell map hold Booleans. -/
def XorFlags (c : CellId → Val (sqSigX N F (xorExt n dec ι))) : Prop :=
  ∀ j : N.Idx n, c (offNum j) = msgVal (.bool false) ∨ c (offNum j) = msgVal (.bool true)

omit [AddGroup (N.Val n)] in
/-- The flags `false` and `true` differ. -/
theorem msgVal_bool_false_ne :
    (msgVal (.bool false) : Val (sqSigX N F (xorExt n dec ι))) ≠ msgVal (.bool true) := by
  intro h
  have h' : (Msg.bool false : SqMsg F) = .bool true := congrArg asMsg h
  simp at h'

omit [AddGroup (N.Val n)] in
/-- Under Boolean flags, the flag of `j` holds the message `false` exactly when `j` is
unused. -/
theorem asMsg_eq_false_iff_xorUsed (c : CellId → Val (sqSigX N F (xorExt n dec ι)))
    (hJ : XorFlags n dec ι c) (j : N.Idx n) :
    asMsg (c (offNum j)) = .bool false ↔ xorUsed n dec ι c j = false := by
  unfold xorUsed
  rcases hJ j with h | h <;> rw [h]
  · exact ⟨fun _ => decide_eq_false (msgVal_bool_false_ne n dec ι), fun _ => rfl⟩
  · refine ⟨fun h' => ?_, fun h' => ?_⟩
    · have h'' : (Msg.bool true : SqMsg F) = .bool false := h'
      simp at h''
    · rw [decide_eq_true rfl] at h'
      grind

/-- The condition of the slot `j` holds exactly when the flag of `j` holds the message
`false`. -/
theorem xorSpec_cond_eval (real : Bool) (q : ℕ) (j : N.Idx n)
    (M : Mem (sqSigX N F (xorExt n dec ι))) (ι' : IdxEnv) :
    ((xorSpec n hxor femb dec ι hdec hX hE real q).cond () j).eval (M.env ι') =
        (sqSigX N F (xorExt n dec ι)).boolVal true ↔
      asMsg (M.cell (offNum j)) = .bool false := by
  classical
  change msgVal (.bool (decide (asMsg (M.cell (offNum j)) = .bool false))) =
    msgVal (.bool true) ↔ asMsg (M.cell (offNum j)) = .bool false
  constructor
  · intro h
    by_contra hne
    rw [decide_eq_false hne] at h
    have h' : (Msg.bool false : SqMsg F) = .bool true := congrArg asMsg h
    simp at h'
  · intro h
    rw [decide_eq_true h]

/-- The initial flags hold `false`. -/
theorem xorSpec_initMem_cell (real : Bool) (q : ℕ) (nq : ((_ : Unit) × N.Idx n) → ParamId)
    (j : N.Idx n) :
    ((xorSpec n hxor femb dec ι hdec hX hE real q).pkg nq).initMem.cell (offNum j) =
      msgVal (.bool false) := by
  simp only [Pkg.initMem, SlotSpec.pkg]
  split
  · rename_i ctm hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some hf)
    rfl
  · rename_i hf
    exact absurd (List.find?_eq_none.1 hf _ (List.mem_ofFn.2 ⟨Fintype.equivFin _ j, rfl⟩))
      (by simp)

variable (ρ : ParamVal) (nq : ((_ : Unit) × N.Idx n) → ParamId)

open Classical in
/-- **The cells after a call** at the offset `j`: the flag of `j` set when the call is within the
bound and the flag holds `false`, the cells kept otherwise. -/
theorem xorSpec_cellsOf_next (real : Bool) (q : ℕ)
    (k : TKey (sqSigX N F (xorExt n dec ι)) (nameKeys (xorExt n dec ι) 0 (prfNames n)))
    (s : (xorSpec n hxor femb dec ι hdec hX hE real q).St ρ nq) (j : N.Idx n)
    (args : Fin 1 → SqMsg F) :
    (xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq
        ((xorSpec n hxor femb dec ι hdec hX hE real q).next ρ nq k s () j args) =
      if s.1 ⟨(), j⟩ < q ∧
          asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s (offNum j)) =
            .bool false then
        Function.update ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s)
          (offNum j) (msgVal (.bool true))
      else (xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s := by
  have hcell := (xorSpec n hxor femb dec ι hdec hX hE real q).callMem_cell k s.2.st.1
    (s.1 ⟨(), j⟩) (o := ()) args
  have hc := xorSpec_cond_eval n hxor femb dec ι hdec hX hE real q j
    ((xorSpec n hxor femb dec ι hdec hX hE real q).callMem k s.2.st.1 (s.1 ⟨(), j⟩)
      (o := ()) args) [(0, s.1 ⟨(), j⟩)]
  rw [hcell] at hc
  by_cases hlt : s.1 ⟨(), j⟩ < q
  · by_cases ha : asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s
        (offNum j)) = .bool false
    · rw [(xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf_next_of_cond ρ nq k s () j args
        hlt (hc.2 ha), ite_eq_left ⟨hlt, ha⟩]
      exact congrArg (Function.update · (offNum j) (msgVal (.bool true))) hcell
    · rw [(xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf_next_of_cond_ne ρ nq k s () j
        args (mt hc.1 ha), ite_eq_right (fun h => ha h.2)]
  · rw [ite_eq_right (fun h => hlt h.1)]
    have hlt' : ¬ s.1 ⟨(), j⟩ < (xorSpec n hxor femb dec ι hdec hX hE real q).q () := hlt
    simp only [SlotSpec.next, hlt', ↓reduceDIte]

open Classical in
/-- **The answer of a call** at the offset `j` with the key of `ν`: the read of the answer of the
one-time-pad game at the pads `ν n` when the flag of `j` holds `false`, no value otherwise. -/
theorem xorSpec_callAns (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (xorSpec n hxor femb dec ι hdec hX hE real q).St ρ nq) (j : N.Idx n)
    (args : Fin 1 → SqMsg F)
    (hR : (xorSpec n hxor femb dec ι hdec hX hE real q).Reach ρ nq
      ((xorSpec n hxor femb dec ι hdec hX hE real q).lens.get ν) s) :
    (xorSpec n hxor femb dec ι hdec hX hE real q).callAns ρ nq
        ((xorSpec n hxor femb dec ι hdec hX hE real q).lens.get ν) s () j args =
      if asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s (offNum j)) =
          .bool false then
        [msgVal (xorRead ι (some (if real then dec (args 0) + ν n j else ν n j)))]
      else [] := by
  have hcell := (xorSpec n hxor femb dec ι hdec hX hE real q).callMem_cell
    ((xorSpec n hxor femb dec ι hdec hX hE real q).lens.get ν) s.2.st.1 (s.1 ⟨(), j⟩) (o := ())
    args
  have hc := xorSpec_cond_eval n hxor femb dec ι hdec hX hE real q j
    ((xorSpec n hxor femb dec ι hdec hX hE real q).callMem
      ((xorSpec n hxor femb dec ι hdec hX hE real q).lens.get ν) s.2.st.1 (s.1 ⟨(), j⟩)
      (o := ()) args) [(0, s.1 ⟨(), j⟩)]
  rw [hcell] at hc
  unfold SlotSpec.callAns SlotSpec.bodyVals
  by_cases ha : asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s
      (offNum j)) = .bool false
  · rw [ite_eq_left (hc.2 ha), ite_eq_left ha]
    have h2 := (xorSpec n hxor femb dec ι hdec hX hE real q).keyMem_arr ν
      ⟨Fintype.equivFin _ j, by simp [xorSpec]⟩
    erw [prfNames_get] at h2
    refine congrArg (fun v => [v]) (eval_xorRet n hxor femb dec ι hX hE real j (ν n j) (args 0)
      _ _ ?_ ?_)
    · rw [SlotSpec.writeMem_arr]
      exact ((xorSpec n hxor femb dec ι hdec hX hE real q).callMem_key _ _ _ args _).trans
        ((hR.2.2.2 _).trans h2)
    · rw [SlotSpec.writeMem_arr]
      exact (xorSpec n hxor femb dec ι hdec hX hE real q).callMem_arg _ _ _ args 0
  · rw [ite_eq_right (mt hc.1 ha), ite_eq_right ha]

/-- **The user precondition is the precondition of the game**: under Boolean flags, a call at
`j` meets `preU` exactly when `j` is unused and its argument encodes a group element. -/
theorem xorSpec_preU_iff (real : Bool) (q : ℕ)
    (k : TKey (sqSigX N F (xorExt n dec ι)) (nameKeys (xorExt n dec ι) 0 (prfNames n)))
    (s : (xorSpec n hxor femb dec ι hdec hX hE real q).St ρ nq) (j : N.Idx n)
    (args : Fin 1 → SqMsg F)
    (hJ : XorFlags n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s)) :
    (xorSpec n hxor femb dec ι hdec hX hE real q).preU ρ nq k s () j args ↔
      xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s) j = false ∧
        ∃ x, args 0 = .dat (ι x) := by
  have hcell := (xorSpec n hxor femb dec ι hdec hX hE real q).callMem_cell k s.2.st.1
    (s.1 ⟨(), j⟩) (o := ()) args
  have hc := xorSpec_cond_eval n hxor femb dec ι hdec hX hE real q j
    ((xorSpec n hxor femb dec ι hdec hX hE real q).callMem k s.2.st.1 (s.1 ⟨(), j⟩)
      (o := ()) args) [(0, s.1 ⟨(), j⟩)]
  rw [hcell] at hc
  have hu := asMsg_eq_false_iff_xorUsed n dec ι _ hJ j
  unfold SlotSpec.preU
  rw [hc]
  exact ⟨fun h => ⟨hu.1 h.2, h.1⟩, fun h => ⟨h.2, hu.2 h.1⟩⟩

/-- **A call moves the used offsets as the game does**: under Boolean flags and within the
bound, a call at an unused offset `j` marks `j` used and a call at a used offset keeps the used
offsets; the flags stay Boolean. -/
theorem xorSpec_used_next (real : Bool) (q : ℕ)
    (k : TKey (sqSigX N F (xorExt n dec ι)) (nameKeys (xorExt n dec ι) 0 (prfNames n)))
    (s : (xorSpec n hxor femb dec ι hdec hX hE real q).St ρ nq) (j : N.Idx n)
    (args : Fin 1 → SqMsg F) (hlt : s.1 ⟨(), j⟩ < q)
    (hJ : XorFlags n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s)) :
    xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq
        ((xorSpec n hxor femb dec ι hdec hX hE real q).next ρ nq k s () j args)) =
      (if xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s) j then
        xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s)
      else Function.update
        (xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s)) j true) ∧
    XorFlags n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq
        ((xorSpec n hxor femb dec ι hdec hX hE real q).next ρ nq k s () j args)) := by
  rw [xorSpec_cellsOf_next n hxor femb dec ι hdec hX hE ρ nq real q k s j args]
  have hu := asMsg_eq_false_iff_xorUsed n dec ι _ hJ j
  have hoff : ∀ j' : N.Idx n, j' ≠ j → offNum j' ≠ offNum j := fun j' hj h =>
    hj ((Fintype.equivFin _).injective (Fin.ext h))
  by_cases hU : xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf ρ nq s) j
  · have ha : ¬ (s.1 ⟨(), j⟩ < q ∧ asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf
        ρ nq s (offNum j)) = .bool false) := fun h => by
      rw [hu.1 h.2] at hU
      exact absurd hU Bool.false_ne_true
    rw [ite_eq_right ha, ite_eq_left hU]
    exact ⟨rfl, hJ⟩
  · have ha : s.1 ⟨(), j⟩ < q ∧ asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf
        ρ nq s (offNum j)) = .bool false := ⟨hlt, hu.2 (by simpa using hU)⟩
    rw [ite_eq_left ha, ite_eq_right hU]
    refine ⟨funext fun j' => ?_, fun j' => ?_⟩
    · by_cases hj : j' = j
      · subst hj
        simp [xorUsed]
      · simp only [xorUsed, Function.update_of_ne (hoff j' hj), Function.update_of_ne hj]
    · by_cases hj : j' = j
      · subst hj
        exact Or.inr (Function.update_self _ _ _)
      · rw [Function.update_of_ne (hoff j' hj)]
        exact hJ j'

/-! ### The sides as the one-time-pad games -/

/-- The answers of the one-time-pad game as answers of the raw interface: a group element as the
one value of its message, a refusal as no value. -/
def xorEnc : Option (N.Val n) → List (Val (sqSigX N F (xorExt n dec ι)))
  | some x => [msgVal (.dat (ι x))]
  | none => []

/-- **The side `real` accepts as the game `xorGame real`**: against every adversary whose queries
are calls within `q` calls per offset, as the game accepts the adversary with its raw queries
decoded (`GameIface.rawDec`) and its answers encoded by `xorEnc`. -/
theorem accept_xorSide (real : Bool) (q : ℕ)
    (B : OracleAdv ((xorIface n dec ι).toRaw (xorExt n dec ι)).Q
      ((xorIface n dec ι).toRaw (xorExt n dec ι)).A Bool)
    (hB : B.IsSlotBound (wfSlot (xorExt n dec ι) fun _ : Unit => 1) (wfBudget fun _ => q)) :
    (xorSide n hxor femb dec ι hdec hX hE real q).game.accept B =
      (xorGame real).accept (OracleAdv.mapQueryAnswer
        ((xorIface n dec ι).rawDec (xorExt n dec ι)) (xorEnc n dec ι) B) := by
  refine (xorSpec n hxor femb dec ι hdec hX hE real q).accept_repl_stateMap (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) (xorGame real) (prfKey _ n hxor q) (prfKey_dist _ n hxor q)
    _ _ (fun _ c => xorUsed n dec ι c) (fun _ c => XorFlags n dec ι c) ?_ ?_ B hB
  · intro k
    refine ⟨fun j => Or.inl (xorSpec_initMem_cell n hxor femb dec ι hdec hX hE real q _ j),
      funext fun j => ?_⟩
    change decide (_ = _) = false
    rw [xorSpec_initMem_cell n hxor femb dec ι hdec hX hE real q _ j]
    exact decide_eq_false (msgVal_bool_false_ne n dec ι)
  · intro k s o j args hR hJ hlt
    obtain ⟨ν, rfl⟩ : ∃ ν, (xorSpec n hxor femb dec ι hdec hX hE real q).lens.get ν = k :=
      ⟨(xorSpec n hxor femb dec ι hdec hX hE real q).lens.set (fun _ _ => Classical.arbitrary _) k,
        (xorSpec n hxor femb dec ι hdec hX hE real q).lens.get_set _ _⟩
    cases o
    have hkey : prfKey _ n hxor q ((xorSpec n hxor femb dec ι hdec hX hE real q).lens.get ν) =
        ν n := prfKey_get _ n hxor q ν
    have hq : (xorIface n dec ι).rawDec (xorExt n dec ι)
        (⟨(), j⟩, SlotSpec.argVals (xorExt n dec ι) args) = (j, dec (args 0)) :=
      GameIface.rawDec_query (xorExt n dec ι) (xorIface n dec ι) () j args
    obtain ⟨hn, hJ'⟩ := xorSpec_used_next n hxor femb dec ι hdec hX hE _ _ real q _ s j args
      hlt hJ
    refine ⟨?_, hJ'⟩
    change PMF.map (Prod.map (xorEnc n dec ι) (id : (N.Idx n → Bool) → N.Idx n → Bool))
        (xorOracle real (prfKey _ n hxor q ((xorSpec n hxor femb dec ι hdec hX hE real q).lens.get
          ν)) (xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf
            (fun _ => q) (fun _ => 0) s))
          ((xorIface n dec ι).rawDec (xorExt n dec ι)
            (⟨(), j⟩, SlotSpec.argVals (xorExt n dec ι) args))) = _
    rw [hkey, hq, xorSpec_callAns n hxor femb dec ι hdec hX hE _ _ real q ν s j args hR, hn]
    have hu := asMsg_eq_false_iff_xorUsed n dec ι _ hJ j
    by_cases hU : xorUsed n dec ι ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf
        (fun _ => q) (fun _ => 0) s) j
    · have ha : ¬ asMsg ((xorSpec n hxor femb dec ι hdec hX hE real q).cellsOf (fun _ => q)
          (fun _ => 0) s (offNum j)) = .bool false := fun h => by
        rw [hu.1 h] at hU
        exact absurd hU Bool.false_ne_true
      rw [ite_eq_right ha, ite_eq_left hU]
      simp only [xorOracle, hU, ↓reduceIte]
      exact PMF.pure_map _ _
    · rw [ite_eq_left (hu.2 (by simpa using hU)), ite_eq_right hU]
      simp only [xorOracle, hU, Bool.false_eq_true, ↓reduceIte]
      exact PMF.pure_map _ _

/-- **The advantage of the one-time-pad equivalence is `0`** against every adversary whose
queries are calls and that asks at most `q` queries. -/
theorem xorEquiv_adv (q : ℕ)
    (B : OracleAdv ((xorIface n dec ι).toRaw (xorExt n dec ι)).Q
      ((xorIface n dec ι).toRaw (xorExt n dec ι)).A Bool)
    (hwf : B.IsQueryBoundBy
      (fun x => if wfSlot (xorExt n dec ι) (fun _ : Unit => 1) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (xorEquiv n hxor femb dec ι hdec hX hE q).adv B = 0 := by
  have hB : B.IsSlotBound (wfSlot (xorExt n dec ι) fun _ : Unit => 1) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((xorSide n hxor femb dec ι hdec hX hE true q).game.accept B)
    ((xorSide n hxor femb dec ι hdec hX hE false q).game.accept B) = 0
  rw [accept_xorSide n hxor femb dec ι hdec hX hE true q B hB,
    accept_xorSide n hxor femb dec ι hdec hX hE false q B hB, accept_xorGame]
  exact absDiff_self _

/-! ## The rule at a protocol with two pads -/

/-- The protocol of two actions: action `a` outputs the constant `ι (x a)` padded with
`n[j a]` (`real = true`) or the pad `n[j a]` (`real = false`). -/
def xorProto (j : Bool → N.Idx n) (x : Bool → N.Val n) (real : Bool) :
    SqProto N F ⟨Bool, fun _ => Unit⟩ where
  cond _ _ := .bool true
  out a _ := (xorTmpl n hxor femb real (j a)).bind fun _ => .cst (ι (x a))
  dep _ _ _ _ := false

/-- The simulator of `xorProto`: action `a` calls `xor` at the offset `j a` on its constant. -/
def xorProtoSim (j : Bool → N.Idx n) (x : Bool → N.Val n) :
    SimProto (xorIface n dec ι) ⟨Bool, fun _ => Unit⟩ where
  cond _ _ := .bool true
  out a _ := .call () (j a) fun _ => .cst (ι (x a))
  dep _ _ _ _ := false

omit [AddGroup (N.Val n)] in
/-- The simulator of `xorProto` asks two queries. -/
theorem xorProtoSim_budget (j : Bool → N.Idx n) (x : Bool → N.Val n) :
    (xorProtoSim n dec ι j x).budget = 2 := by
  rfl

/-- Before the action `a`, the flag of the offset `j a` holds `false` in the replayed state of
the raw form of `xorProtoSim`, when the two offsets differ. -/
theorem xorProtoSim_replay (j : Bool → N.Idx n) (hj : j true ≠ j false) (x : Bool → N.Val n)
    (real : Bool) (ν : NameVal N) (a : Bool) :
    ∀ h : SqHist F ⟨Bool, fun _ => Unit⟩,
      (⟨a, ()⟩ : (_ : Bool) × Unit) ∉ h.map Entry.key →
      (xorSpec n hxor femb dec ι hdec hX hE real 2).cellsOf (fun _ => 2) (fun _ => 0)
          (((xorProtoSim n dec ι j x).toRaw (xorExt n dec ι)).replay
            (xorSide n hxor femb dec ι hdec hX hE real 2) ν h) (offNum (j a)) =
        msgVal (.bool false)
  | [], _ => xorSpec_initMem_cell n hxor femb dec ι hdec hX hE real 2 _ (j a)
  | e :: h, he => by
    simp only [List.map_cons, List.mem_cons, not_or] at he
    have ha : e.act ≠ a := fun h' => he.1 (by simp [Entry.key, h'])
    have hne : j e.act ≠ j a := by
      revert ha
      generalize e.act = b
      cases a <;> cases b <;> simp [hj, Ne.symm hj]
    have ih := xorProtoSim_replay j hj x real ν a h he.2
    have hcells : ∀ k s (i : N.Idx n) args, i ≠ j a →
        (xorSpec n hxor femb dec ι hdec hX hE real 2).cellsOf (fun _ => 2) (fun _ => 0)
          ((xorSpec n hxor femb dec ι hdec hX hE real 2).next (fun _ => 2) (fun _ => 0) k s ()
            i args) (offNum (j a)) =
        (xorSpec n hxor femb dec ι hdec hX hE real 2).cellsOf (fun _ => 2) (fun _ => 0) s
          (offNum (j a)) := by
      intro k s i args hi
      rw [xorSpec_cellsOf_next n hxor femb dec ι hdec hX hE _ _ real 2 k s i args]
      split
      · exact Function.update_of_ne (fun h' => hi ((Fintype.equivFin _).injective
          (Fin.ext h'.symm))) _ _
      · rfl
    rw [SimProto.replay]
    unfold SimProto.stepPost
    split
    · simp only [SimProto.toRaw, DTm.toRaw, xorProtoSim, DTm.post, DTm.postSeq]
      exact (hcells _ _ (j e.act) _ hne).trans ih
    · exact ih

/-- The raw form of the simulator of `xorProto` deduces the protocol of side `real` against the
side `real` at the call bound `2`. -/
theorem xorProtoSim_deduces (j : Bool → N.Idx n) (hj : j true ≠ j false) (x : Bool → N.Val n)
    (real : Bool) :
    ∃ Inv, ((xorProtoSim n dec ι j x).toRaw (xorExt n dec ι)).Deduces
      (xorSide n hxor femb dec ι hdec hX hE real 2) (xorProto n hxor femb ι j x real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (xorSpec n hxor femb dec ι hdec hX hE real 2)
    (fun _ => 2) (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True) ?_ ?_ ?_ ?_ ?_ rfl ?_
    (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro o
    rw [SimProto.budget_toRaw, xorProtoSim_budget]
    exact le_rfl
  · intro o ix ν inp ρ
    cases real <;> rfl
  · intro a i
    exact ⟨trivial, fun _ => trivial⟩
  · intro a i
    rfl
  · intro a i
    cases real <;> rfl
  · intro a i
    exact ⟨trivial, fun _ => trivial⟩
  · intro ν h e _ hen
    rcases e with ⟨a, ⟨⟩, inp⟩
    have hr := xorProtoSim_replay n hxor femb dec ι hdec hX hE j hj x real ν a h hen.1
    refine ⟨trivial, fun _ => ⟨⟨trivial, trivial⟩, ⟨x a, rfl⟩, ?_⟩⟩
    exact (xorSpec_cond_eval n hxor femb dec ι hdec hX hE real 2 (j a) _ _).2
      ((congrArg (fun c => asMsg (c (offNum (j a))))
        ((xorSpec n hxor femb dec ι hdec hX hE real 2).callMem_cell _ _ _ _)).trans
        (congrArg asMsg hr))

include dec hdec hX hE in
/-- **The rule at `xorProto`.** The protocol that pads two constants with two distinct pads is
equivalent to the protocol that outputs the pads, with bound the advantage of the reduction of
the environment between the sides of `xorEquiv`, which is `0` (`xorEquiv_adv`). -/
theorem xorProto_xor (j : Bool → N.Idx n) (hj : j true ≠ j false) (x : Bool → N.Val n) :
    Indist (xorProto n hxor femb ι j x true).sys (xorProto n hxor femb ι j x false).sys
      fun _ _ => 0 := by
  obtain ⟨_, hL⟩ := xorProtoSim_deduces n hxor femb dec ι hdec hX hE j hj x true
  obtain ⟨_, hR⟩ := xorProtoSim_deduces n hxor femb dec ι hdec hX hE j hj x false
  have hc : ∀ (o : Unit) (ix : N.Idx n) (ms : Fin 1 → SqMsg F),
      (fun y => if wfSlot (xorExt n dec ι) (fun _ : Unit => 1) y = none then 1 else 0)
        (((xorIface n dec ι).toRaw (xorExt n dec ι)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (xorExt n dec ι) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × N.Idx n) ms
    change (if wfSlot (xorExt n dec ι) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × N.Idx n), SlotSpec.argVals (xorExt n dec ι) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (crypto_rule (xorEquiv n hxor femb dec ι hdec hX hE 2) _ _ _ hL hR ζ)
    fun Z => le_of_eq ?_
  have hq := ((xorProtoSim n dec ι j x).toRaw (xorExt n dec ι)).isQueryBound_reduction_budget Z
  rw [SimProto.budget_toRaw, xorProtoSim_budget] at hq
  exact xorEquiv_adv n hxor femb dec ι hdec hX hE 2 _
    (((xorProtoSim n dec ι j x).toRaw (xorExt n dec ι)).isQueryBoundBy_reduction_zero _ hc Z) hq

end Side

end CatCrypt.Crypto.SquirrelLogic

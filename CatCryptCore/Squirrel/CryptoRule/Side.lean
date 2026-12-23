/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Equiv
public import CatCryptCore.Squirrel.GameLang.Sig
public import CatCryptCore.GameLang.CryptoPkg

/-!
# Sides of equivalences as replicated side packages

A side of a Squirrel equivalence is a package of the game language over the signature
`sqSigX N F X`, replicated by the numbering protocol (`Pkg.repl`). Its interface is the raw
interface `GameIface.raw`: a query is a slot `⟨o, ix⟩` (an oracle and an offset) with its argument
values, an answer is a list of values. A slot specification (`SlotSpec`) gives the names the side
draws at its first call, the call bound of each oracle, and for each slot a condition, cell writes
and a returned term computing the slot's template; its package has one declaration per slot,
replicated by the call index. The side `EquivSide.ofTmpl` has the replication of that package as
its game; its precondition (`SlotSpec.pre`) and next state (`SlotSpec.next`) read the key, and its
coherence is proved once (`SlotSpec.oracle_eq`): a call within the bound, from a state holding the
key, with the condition true, is the point mass at the template's value and the next state.
`EquivSide.ofPkg` is the side of a package whose oracle computes no template.

## Main results

* `ansMsg`, `GameIface.raw` — the message of an answer, and the raw interface.
* `nameKeys`, `nameLens`, `tkeyDist_nameKeys_eq_map` — the names of a side as initial draws, the
  lens of their values, and the distribution of the key as that of the names of a uniform
  valuation.
* `SlotSpec`, `SlotSpec.pkg`, `SlotSpec.pre`, `SlotSpec.next` — slot specifications, their
  packages over the slot interface, and the precondition and next state of a call.
* `SlotSpec.oracle_eq` — one call of the replicated package under the precondition.
* `EquivSide.ofTmpl`, `EquivSide.ofPkg` — the sides of a slot specification and of a package.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N}

/-- The message of a list of values of `sqSigX N F X`: the message of its first value, the empty
message for the empty list. -/
def ansMsg (X : SqExt N F) : List (Val (sqSigX N F X)) → SqMsg F
  | v :: _ => asMsg (E := X.Ty) (C := X.Car) v
  | [] => .empty

/-- Unfolding lemma of `ansMsg` at a list headed by a message. -/
@[simp] theorem ansMsg_msgVal (X : SqExt N F) (m : SqMsg F) (l : List (Val (sqSigX N F X))) :
    ansMsg X (msgVal m :: l) = m := rfl

/-- **The raw interface** over the oracles `Orc` with arities `arity` and offsets `Ix`: a query is
the slot `⟨o, ix⟩` with the list of argument values of `sqSigX N F X`, an answer is a list of
values, and an answer reads as the message of its first value. -/
abbrev GameIface.raw (X : SqExt N F) (Orc : Type) (arity : Orc → ℕ) (Ix : Orc → Type) :
    GameIface N F where
  Orc := Orc
  arity := arity
  Ix := Ix
  Q := ((o : Orc) × Ix o) × List (Val (sqSigX N F X))
  A := List (Val (sqSigX N F X))
  query o ix args := (⟨o, ix⟩, List.ofFn fun j => msgVal (args j))
  read := ansMsg X

/-! ### The names of a side as initial draws -/

section NameKeys

variable (X : SqExt N F)

/-- The initial draws of the names `l`, at the variables from `p` on: the name `⟨s, i⟩` at
position `j` is the draw of the variable `p + j` of type `name s`. -/
def nameKeys : ℕ → List ((s : N.Sym) × N.Idx s) → List (Var × (sqSigX N F X).Ty)
  | _, [] => []
  | p, n :: l => (p, SqTy.name n.1) :: nameKeys (p + 1) l

/-- The typed key of the names `l` at a valuation: the value of each name. -/
def nameKeyGet : (p : ℕ) → (l : List ((s : N.Sym) × N.Idx s)) → NameVal N →
    TKey (sqSigX N F X) (nameKeys X p l)
  | _, [], _ => ()
  | p, n :: l, ν => (show TKey (sqSigX N F X) ((p, SqTy.name n.1) :: nameKeys X (p + 1) l) from
      (ν n.1 n.2, nameKeyGet (p + 1) l ν))

/-- The valuation with the names `l` set to the values of a typed key. -/
def nameKeySet : (p : ℕ) → (l : List ((s : N.Sym) × N.Idx s)) → NameVal N →
    TKey (sqSigX N F X) (nameKeys X p l) → NameVal N
  | _, [], ν, _ => ν
  | p, n :: l, ν, κ =>
    let ν' := nameKeySet (p + 1) l ν κ.2
    Function.update ν' n.1 (Function.update (ν' n.1) n.2 κ.1)

omit X in
/-- A valuation with the name `n` set to `v` reads the other names as before. -/
theorem nameVal_update_ne (ν : NameVal N) (n m : (s : N.Sym) × N.Idx s) (v : N.Val n.1)
    (h : m ≠ n) : Function.update ν n.1 (Function.update (ν n.1) n.2 v) m.1 m.2 = ν m.1 m.2 := by
  obtain ⟨s, i⟩ := m
  obtain ⟨t, j⟩ := n
  by_cases hs : s = t
  · subst hs
    have hi : i ≠ j := fun e => h (by rw [e])
    simp [Function.update_of_ne hi]
  · simp [Function.update_of_ne hs]

/-- Setting the names `l` leaves every other name. -/
theorem nameKeySet_other : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (ν : NameVal N)
    (κ : TKey (sqSigX N F X) (nameKeys X p l)) (s : N.Sym) (i : N.Idx s), ⟨s, i⟩ ∉ l →
      nameKeySet X p l ν κ s i = ν s i
  | _, [], _, _, _, _, _ => rfl
  | p, n :: l, ν, κ, s, i, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [nameKeySet]
    exact (nameVal_update_ne _ n ⟨s, i⟩ _ h.1).trans (nameKeySet_other (p + 1) l ν κ.2 s i h.2)

/-- The value of a name of `l` after setting the names `l` does not depend on the valuation. -/
theorem nameKeySet_mem : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (ν μ : NameVal N)
    (κ : TKey (sqSigX N F X) (nameKeys X p l)) (s : N.Sym) (i : N.Idx s), ⟨s, i⟩ ∈ l →
      nameKeySet X p l ν κ s i = nameKeySet X p l μ κ s i
  | _, [], _, _, _, _, _, h => by simp at h
  | p, n :: l, ν, μ, κ, s, i, h => by
    simp only [nameKeySet]
    by_cases hn : (⟨s, i⟩ : (s : N.Sym) × N.Idx s) = n
    · subst hn
      simp only [Function.update_self]
      grind
    · have hl : ⟨s, i⟩ ∈ l := by simpa [hn] using h
      exact (nameVal_update_ne _ n ⟨s, i⟩ κ.1 hn).trans
        ((nameKeySet_mem (p + 1) l ν μ κ.2 s i hl).trans
          (nameVal_update_ne _ n ⟨s, i⟩ κ.1 hn).symm)

/-- Reading the names `l` of a valuation in which other names changed. -/
theorem nameKeyGet_congr : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (ν ν' : NameVal N),
    (∀ n ∈ l, ν n.1 n.2 = ν' n.1 n.2) → nameKeyGet X p l ν = nameKeyGet X p l ν'
  | _, [], _, _, _ => rfl
  | p, n :: l, ν, ν', h => by
    have ih := nameKeyGet_congr (p + 1) l ν ν' fun m hm => h m (by simp [hm])
    simp only [nameKeyGet, h n (by simp), ih]
    rfl

/-- Reading the names after setting them gives the key. -/
theorem nameKeyGet_set : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)), l.Nodup →
    ∀ (ν : NameVal N) (κ : TKey (sqSigX N F X) (nameKeys X p l)),
      nameKeyGet X p l (nameKeySet X p l ν κ) = κ
  | _, [], _, _, _ => rfl
  | p, n :: l, hl, ν, κ => by
    obtain ⟨hn, hl⟩ := List.nodup_cons.1 hl
    have hrest : nameKeyGet X (p + 1) l (nameKeySet X p (n :: l) ν κ) = κ.2 := by
      rw [← nameKeyGet_set (p + 1) l hl ν κ.2]
      refine nameKeyGet_congr X (p + 1) l _ _ fun m hm => ?_
      exact nameVal_update_ne _ n m κ.1 fun e => hn (e ▸ hm)
    change (_, nameKeyGet X (p + 1) l (nameKeySet X p (n :: l) ν κ)) = κ
    rw [hrest]
    simp only [nameKeySet, Function.update_self]
    exact Prod.ext (Function.update_self _ _ _) rfl

/-- Setting the names to their values changes nothing. -/
theorem nameKeySet_get : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (ν : NameVal N),
    nameKeySet X p l ν (nameKeyGet X p l ν) = ν
  | _, [], _ => rfl
  | p, n :: l, ν => by
    have ih := nameKeySet_get (p + 1) l ν
    change Function.update (nameKeySet X (p + 1) l ν (nameKeyGet X (p + 1) l ν)) n.1
      (Function.update (nameKeySet X (p + 1) l ν (nameKeyGet X (p + 1) l ν) n.1) n.2
        (ν n.1 n.2)) = ν
    rw [ih]
    simp

/-- The second setting of the names wins. -/
theorem nameKeySet_set (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (ν : NameVal N)
    (κ κ' : TKey (sqSigX N F X) (nameKeys X p l)) :
    nameKeySet X p l (nameKeySet X p l ν κ) κ' = nameKeySet X p l ν κ' := by
  funext s i
  by_cases h : (⟨s, i⟩ : (s : N.Sym) × N.Idx s) ∈ l
  · exact nameKeySet_mem X p l _ _ κ' s i h
  · rw [nameKeySet_other X p l _ κ' s i h, nameKeySet_other X p l _ κ s i h,
      nameKeySet_other X p l _ κ' s i h]

/-- **The lens of the names `l`**, without repetition: the typed key of their values. -/
def nameLens (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (hl : l.Nodup) :
    NameLens N (TKey (sqSigX N F X) (nameKeys X p l)) where
  get := nameKeyGet X p l
  set := nameKeySet X p l
  owns s i := decide (⟨s, i⟩ ∈ l)
  get_set := nameKeyGet_set X p l hl
  set_get := nameKeySet_get X p l
  set_set := nameKeySet_set X p l
  set_other ν κ s i h := nameKeySet_other X p l ν κ s i (by simpa using h)

/-- The typed keys of names are finite. -/
instance nameKeysFintype : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)),
    Fintype (TKey (sqSigX N F X) (nameKeys X p l))
  | _, [] => inferInstanceAs (Fintype Unit)
  | p, n :: l =>
    haveI := nameKeysFintype (p + 1) l
    inferInstanceAs (Fintype (N.Val n.1 × TKey (sqSigX N F X) (nameKeys X (p + 1) l)))

/-- The typed keys of names are drawn uniformly. -/
theorem tkeyDist_nameKeys : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)),
    tkeyDist (nameKeys X p l) = PMF.uniformFintype (TKey (sqSigX N F X) (nameKeys X p l))
  | _, [] => by
    change PMF.pure () = PMF.uniformFintype Unit
    ext x
    simp [PMF.uniformFintype_apply]
  | p, n :: l => by
    have ih := tkeyDist_nameKeys (p + 1) l
    change (PMF.uniformFintype (N.Val n.1)).bind
        (fun v => (tkeyDist (nameKeys X (p + 1) l)).map fun k => (v, k)) =
      PMF.uniformFintype (N.Val n.1 × TKey (sqSigX N F X) (nameKeys X (p + 1) l))
    rw [ih, PMF.uniform_prod_eq_bind]

/-- **The key of the names of a uniform valuation is drawn as the initial draws.** -/
theorem tkeyDist_nameKeys_eq_map (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (hl : l.Nodup) :
    tkeyDist (nameKeys X p l) = (nameDist N).map (nameLens X p l hl).get := by
  rw [NameLens.map_get_nameDist, tkeyDist_nameKeys]

end NameKeys

/-! ### Slot specifications and their packages -/

/-- **A slot specification**: one side of an equivalence in the fragment of side packages over
the raw interface. The names `names` are the keys, drawn at the first call; the slot `⟨o, ix⟩`
answers at most `q o` calls; a call writes its arguments at the variables from
`names.length` on, and, when `cond` holds, writes the cells `writes` and returns `ret`, which
computes the template `tmpl` at the arguments satisfying `argOk` (`ret_eval`); otherwise it
returns no value. The cells and their initial values are `cells`. -/
structure SlotSpec (X : SqExt N F) (Orc : Type) (arity : Orc → ℕ) (Ix : Orc → Type) where
  /-- The names drawn by the side, without repetition. -/
  names : List ((s : N.Sym) × N.Idx s)
  /-- The names are distinct. -/
  names_nodup : names.Nodup
  /-- The slots. -/
  ops : List ((o : Orc) × Ix o)
  /-- Every slot is listed. -/
  mem_ops : ∀ op, op ∈ ops
  /-- The call bound of each oracle. -/
  q : Orc → ℕ
  /-- The cells with their types and initial values. -/
  cells : List (CellId × (sqSigX N F X).Ty × Exp (sqSigX N F X))
  /-- The condition under which a call answers. -/
  cond : (o : Orc) → Ix o → Exp (sqSigX N F X)
  /-- The cell writes of an answered call. -/
  writes : (o : Orc) → Ix o → List (CellId × Exp (sqSigX N F X))
  /-- The returned term of an answered call. -/
  ret : (o : Orc) → Ix o → Exp (sqSigX N F X)
  /-- The template of each slot. -/
  tmpl : (o : Orc) → Ix o → STm N F (Fin (arity o))
  /-- The arguments at which the returned term computes the template. -/
  argOk : (o : Orc) → Ix o → (Fin (arity o) → SqMsg F) → Prop
  /-- At a memory holding the names at the empty index list and the arguments at the call
  index, the returned term computes the template. -/
  ret_eval : ∀ (o : Orc) (ix : Ix o) (ν : NameVal N) (args : Fin (arity o) → SqMsg F)
    (M : Mem (sqSigX N F X)) (n : ℕ), argOk o ix args →
    (∀ j : Fin names.length, M.arr j [] =
      some ⟨SqTy.name (names.get j).1, ν (names.get j).1 (names.get j).2⟩) →
    (∀ j : Fin (arity o), M.arr (names.length + j) [n] = some (msgVal (args j))) →
    (ret o ix).eval (M.env [(0, n)]) = msgVal ((tmpl o ix).eval ν .empty args)

namespace SlotSpec

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  (T : SlotSpec X Orc arity Ix)

/-- The argument declarations of an oracle: the variables from `names.length` on, of type
`msg`. -/
def argDecl (o : Orc) : List (Var × (sqSigX N F X).Ty) :=
  List.ofFn fun j : Fin (arity o) => (T.names.length + j, SqTy.msg)

/-- The argument values of a call. -/
def argVals (X : SqExt N F) {o : Orc} (args : Fin (arity o) → SqMsg F) :
    List (Val (sqSigX N F X)) :=
  List.ofFn fun j => msgVal (args j)

/-- The cell writes `ws`, then the body `k`. -/
noncomputable def setCells :
    List (CellId × Exp (sqSigX N F X)) → Body (sqSigX N F X) (ImpSig.empty _) →
      Body (sqSigX N F X) (ImpSig.empty _)
  | [], k => k
  | w :: ws, k => .setCell w.1 w.2 (setCells ws k)

/-- The body of a slot: when the condition holds, the cell writes and the return of the returned
term; otherwise the return of no value. -/
noncomputable def body (o : Orc) (ix : Ix o) : Body (sqSigX N F X) (ImpSig.empty _) :=
  .ite (T.cond o ix) (setCells (T.writes o ix) (.ret [T.ret o ix] 0)) (.ret [] 0)

/-- The lens of the names of a slot specification. -/
def lens : NameLens N (TKey (sqSigX N F X) (nameKeys X 0 T.names)) :=
  nameLens X 0 T.names T.names_nodup

/-- The memory holding the key `k` at the empty index list. -/
noncomputable def keyMem (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) :
    Mem (sqSigX N F X) :=
  (Mem.empty _).write [] (keyBinds (nameKeys X 0 T.names) k.toList)

/-- The memory of a call at the index `n`: the state with the key `k` fixed and the arguments
written at `[n]`. -/
noncomputable def callMem (k : TKey (sqSigX N F X) (nameKeys X 0 T.names))
    (st : DenSt (sqSigX N F X)) (n : ℕ) {o : Orc} (args : Fin (arity o) → SqMsg F) :
    Mem (sqSigX N F X) :=
  (st.fixKey (nameKeys X 0 T.names) k.toList).mem.write [n]
    (((T.argDecl o).map Prod.fst).zip (argVals X args))

/-- The deterministic run of cell writes and a `return`: the return at the memory after the
writes, whose arrays are those before. -/
theorem detRun_setCells (ρ : ParamVal) (ι : IdxEnv) (ms : List (Exp (sqSigX N F X))) (n : Site) :
    ∀ (ws : List (CellId × Exp (sqSigX N F X))) (M : Mem (sqSigX N F X))
      (ev : List ((sqSigX N F X).EvName × List (Val (sqSigX N F X)))),
      ∃ M' : Mem (sqSigX N F X), M'.arr = M.arr ∧
        (setCells ws (.ret ms n)).detRun ρ ι (M, ev) =
          some ((.ret (ms.map fun m => m.eval (M'.env ι)), some n), (M', ev))
  | [], M, ev => ⟨M, rfl, Body.detRun_ret ρ ι ms n (M, ev)⟩
  | w :: ws, M, ev => by
    obtain ⟨M', hM', h⟩ := detRun_setCells ρ ι ms n ws
      { M with cell := Function.update M.cell w.1 (w.2.eval (M.env ι)) } ev
    exact ⟨M', hM', (Body.detRun_setCell ρ ι w.1 w.2 _ (M, ev)).trans h⟩

/-- The deterministic run of the body of a slot when its condition holds. -/
theorem detRun_body (ρ : ParamVal) (o : Orc) (ix : Ix o) (ι : IdxEnv) (M : Mem (sqSigX N F X))
    (ev : List ((sqSigX N F X).EvName × List (Val (sqSigX N F X))))
    (hc : (T.cond o ix).eval (M.env ι) = (sqSigX N F X).boolVal true) :
    ∃ M' : Mem (sqSigX N F X), M'.arr = M.arr ∧
      (T.body o ix).detRun ρ ι (M, ev) =
        some ((.ret [(T.ret o ix).eval (M'.env ι)], some 0), (M', ev)) := by
  obtain ⟨M', hM', h⟩ := detRun_setCells ρ ι [T.ret o ix] 0 (T.writes o ix) M ev
  refine ⟨M', hM', ?_⟩
  simp only [body, Body.detRun_ite, hc, ↓reduceIte, h]
  rfl

/-- The variables of the draws of names from `p` on are at least `p`. -/
theorem nameKeys_fst_ge : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s)) (x : Var),
    x ∈ (nameKeys X p l).map Prod.fst → p ≤ x
  | _, [], x, h => by simp [nameKeys] at h
  | p, n :: l, x, h => by
    simp only [nameKeys, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · have := nameKeys_fst_ge (p + 1) l x h
      omega

/-- The names written at the empty index list from the variable `p` on. -/
theorem write_nameKeys_arr (ν : NameVal N) : ∀ (p : ℕ) (l : List ((s : N.Sym) × N.Idx s))
    (m : Mem (sqSigX N F X)) (j : Fin l.length),
    (m.write [] (keyBinds (nameKeys X p l) (nameKeyGet X p l ν).toList)).arr (p + j) [] =
      some ⟨SqTy.name (l.get j).1, ν (l.get j).1 (l.get j).2⟩
  | _, [], _, j => j.elim0
  | p, n :: l, m, ⟨0, _⟩ => by
    have hk : keyBinds (nameKeys X p (n :: l)) (nameKeyGet X p (n :: l) ν).toList =
        (p, ⟨SqTy.name n.1, ν n.1 n.2⟩) ::
          keyBinds (nameKeys X (p + 1) l) (nameKeyGet X (p + 1) l ν).toList := rfl
    change (m.write [] _).arr (p + 0) [] = some ⟨SqTy.name n.1, ν n.1 n.2⟩
    rw [Nat.add_zero, hk, Mem.write, Mem.write_arr_eq_of_not_mem]
    · simp
    · intro hm
      obtain ⟨b, hb, hbp⟩ := List.mem_map.1 hm
      have := nameKeys_fst_ge (X := X) (p + 1) l b.1 (List.of_mem_zip hb).1
      grind
  | p, n :: l, m, ⟨j + 1, hj⟩ => by
    have hk : keyBinds (nameKeys X p (n :: l)) (nameKeyGet X p (n :: l) ν).toList =
        (p, ⟨SqTy.name n.1, ν n.1 n.2⟩) ::
          keyBinds (nameKeys X (p + 1) l) (nameKeyGet X (p + 1) l ν).toList := rfl
    let v : Val (sqSigX N F X) := ⟨SqTy.name n.1, ν n.1 n.2⟩
    let m1 : Mem (sqSigX N F X) :=
      { m with arr := Function.update m.arr p (Function.update (m.arr p) [] (some v)) }
    have ih := write_nameKeys_arr ν (p + 1) l m1 ⟨j, by simpa using hj⟩
    change (m.write [] _).arr (p + (j + 1)) [] = _
    rw [hk, Mem.write, show p + (j + 1) = p + 1 + j by omega]
    exact ih

/-- The key memory at the key of `ν` holds the names. -/
theorem keyMem_arr (ν : NameVal N) (j : Fin T.names.length) :
    (T.keyMem (T.lens.get ν)).arr j [] =
      some ⟨SqTy.name (T.names.get j).1, ν (T.names.get j).1 (T.names.get j).2⟩ := by
  have h := write_nameKeys_arr (X := X) ν 0 T.names (Mem.empty _) j
  rw [Nat.zero_add] at h
  exact h

/-- The memory of a call holds the arguments at the call index. -/
theorem callMem_arg (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (st : DenSt (sqSigX N F X))
    (n : ℕ) {o : Orc} (args : Fin (arity o) → SqMsg F) (j : Fin (arity o)) :
    (T.callMem k st n args).arr (T.names.length + j) [n] = some (msgVal (args j)) := by
  have hbs : ((T.argDecl o).map Prod.fst).zip (argVals X args) =
      List.ofFn fun i : Fin (arity o) => (T.names.length + (i : ℕ), msgVal (X := X) (args i)) := by
    simp only [argDecl, argVals, List.map_ofFn, Function.comp_def]
    apply List.ext_getElem <;> simp
  unfold callMem
  rw [hbs]
  refine Mem.write_arr_of_forall_eq [n] _ _ _ _ ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, rfl⟩ ?_
  intro b hb hb1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
  have : i = j := Fin.ext (by simp at hb1; omega)
  subst this
  rfl

/-- The memory of a call reads the arrays at the empty index list as the state with the key
fixed. -/
theorem callMem_key (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (st : DenSt (sqSigX N F X))
    (n : ℕ) {o : Orc} (args : Fin (arity o) → SqMsg F) (y : Var) :
    (T.callMem k st n args).arr y [] =
      (st.fixKey (nameKeys X 0 T.names) k.toList).mem.arr y [] :=
  Mem.write_arr_of_ne y [n] [] (by simp) _ _

variable [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]

/-- The grade of the slot interface: the call bound of the oracle of a slot. -/
abbrev grade : (o : Orc) × Ix o → ℕ := fun op => T.q op.1

/-- The oracle set of the slots `l`: each a declaration under the call index `0`, bounded by the
parameter `nq op`. -/
noncomputable def oset (nq : ((o : Orc) × Ix o) → ParamId) :
    List ((o : Orc) × Ix o) →
      OSet (sqSigX N F X) (ImpSig.empty _) (slotIface (sqSigX N F X) ((o : Orc) × Ix o) T.grade)
  | [] => .nil
  | op :: l => .par (.repl 0 (nq op) (.decl op (T.argDecl op.1) (T.body op.1 op.2))) (oset nq l)

/-- **The package of a slot specification** over the slot interface at its grade. -/
noncomputable def pkg (nq : ((o : Orc) × Ix o) → ParamId) :
    Game (sqSigX N F X) (slotIface (sqSigX N F X) ((o : Orc) × Ix o) T.grade) where
  init := nameKeys X 0 T.names
  cells := T.cells
  oracles := T.oset nq T.ops
  sites := []

variable (ρ : ParamVal) (nq : ((o : Orc) × Ix o) → ParamId)

/-- The states of the replicated package of a slot specification. -/
abbrev St : Type := ((T.pkg nq).repl ρ []).State

/-- **The precondition of a call** with the key `k` from the state `s`: the call is within the
bound of its oracle and answered by its instance, the memory holds the key, the arguments are
admitted and the condition of the slot holds. -/
def pre (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) (o : Orc) (ix : Ix o)
    (args : Fin (arity o) → SqMsg F) : Prop :=
  ∃ h : s.1 ⟨o, ix⟩ < T.q o,
    s.2.stopped = false ∧ s.2.used ⟨o, ix⟩ ⟨s.1 ⟨o, ix⟩, h⟩ = false ∧
    s.2.st.1.avail none [] = some [] ∧
    (∀ y, (s.2.st.1.fixKey (nameKeys X 0 T.names) k.toList).mem.arr y [] =
      (T.keyMem k).arr y []) ∧
    T.argOk o ix args ∧
    (T.cond o ix).eval ((T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args).env [(0, s.1 ⟨o, ix⟩)]) =
      (sqSigX N F X).boolVal true

/-- **The state after a call** with the key `k` from the state `s`: the count of the slot
incremented and the configuration after the deterministic run of its body. -/
noncomputable def next (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F) : T.St ρ nq :=
  if h : s.1 ⟨o, ix⟩ < T.q o then
    match (T.body o ix).detRun ρ [(0, s.1 ⟨o, ix⟩)]
        (T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args, []) with
    | some r => (Function.update s.1 ⟨o, ix⟩ (s.1 ⟨o, ix⟩ + 1),
        ((T.pkg nq).ansOf ρ (slotEnc _ _ T.grade) s.2 ⟨⟨o, ix⟩, ⟨s.1 ⟨o, ix⟩, h⟩, argVals X args⟩
          (s.2.st.1.fixKey (nameKeys X 0 T.names) k.toList) [(0, s.1 ⟨o, ix⟩)] (r, ())).1)
    | none => s
  else s

/-- The instance of a slot of the oracle set at a call index below its bound. -/
theorem oset_inst? (ι : IdxEnv) (op : (o : Orc) × Ix o) (v : ℕ) (hv : v < ρ (nq op)) :
    ∀ l : List ((o : Orc) × Ix o), op ∈ l →
      (T.oset nq l).inst? ρ ι op [v] =
        some (ι ++ [(0, v)], T.argDecl op.1, T.body op.1 op.2)
  | [], h => by simp at h
  | op' :: l, h => by
    by_cases ho : op' = op
    · subst ho
      simp [oset, OSet.inst?, hv]
    · have h' : op ∈ l := by grind
      simp [oset, OSet.inst?, ho, oset_inst? ι op v hv l h']

/-- The guard of a slot of the oracle set at a call index below its bound is empty. -/
theorem oset_guard? (ι : IdxEnv) (op : (o : Orc) × Ix o) (v : ℕ) (hv : v < ρ (nq op)) :
    ∀ l : List ((o : Orc) × Ix o), op ∈ l →
      (T.oset nq l).guard? ρ ι op [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | op' :: l, h => by
    by_cases ho : op' = op
    · subst ho
      simp [oset, OSet.guard?, hv]
    · have h' : op ∈ l := by grind
      simp [oset, OSet.guard?, ho, oset_guard? ι op v hv l h']

/-- The instance of a slot of the package, when the initial oracle set is available. -/
theorem pkg_inst? (av : AvailMap) (hav : av none [] = some []) (op : (o : Orc) × Ix o) (v : ℕ)
    (hv : v < ρ (nq op)) :
    (T.pkg nq).inst? ρ av op [v] = some ([(0, v)], T.argDecl op.1, T.body op.1 op.2) := by
  simp [Pkg.inst?, Pkg.siteList, pkg, Pkg.oset?, hav,
    T.oset_inst? ρ nq [] op v hv T.ops (T.mem_ops op)]

/-- The guard of a slot of the package holds. -/
theorem pkg_guardOk (m : Mem (sqSigX N F X)) (av : AvailMap) (hav : av none [] = some [])
    (op : (o : Orc) × Ix o) (v : ℕ) (hv : v < ρ (nq op)) (vs : List (Val (sqSigX N F X))) :
    (T.pkg nq).guardOk ρ m av op [v] vs = true := by
  simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, pkg, Pkg.oset?, hav,
    T.oset_guard? ρ nq [] op v hv T.ops (T.mem_ops op), Mem.guardHolds]

/-- **One call of the replicated package of a slot specification.** Under `pre` at the key of
`ν`, the call answers the template at `ν` and moves to `next`. -/
theorem oracle_eq (hρ : ∀ op, T.q op.1 ≤ ρ (nq op)) (ν : NameVal N) (s : T.St ρ nq) (o : Orc)
    (ix : Ix o) (args : Fin (arity o) → SqMsg F) (hpre : T.pre ρ nq (T.lens.get ν) s o ix args) :
    (((T.pkg nq).repl ρ []).oracle (T.lens.get ν) s (⟨o, ix⟩, argVals X args)).map
        (fun p => (ansMsg X p.1, p.2)) =
      PMF.pure ((T.tmpl o ix).eval ν .empty args, T.next ρ nq (T.lens.get ν) s o ix args) := by
  obtain ⟨cnt, c⟩ := s
  obtain ⟨h, hst, hused, hav, hkey, hok, hcond⟩ := hpre
  dsimp only at h hst hused hav hkey hcond
  let op : (o : Orc) × Ix o := ⟨o, ix⟩
  let k := T.lens.get ν
  let a : CvCall (slotIface (sqSigX N F X) ((o : Orc) × Ix o) T.grade) :=
    ⟨op, ⟨cnt op, h⟩, argVals X args⟩
  have hv : cnt op < ρ (nq op) := lt_of_lt_of_le h (hρ op)
  have hi := T.pkg_inst? ρ nq c.st.1.avail hav op (cnt op) hv
  have hb : ((T.pkg nq).game ρ (slotEnc _ _ T.grade)).blocked c a = false := by
    have hg := T.pkg_guardOk ρ nq c.st.1.mem c.st.1.avail hav op (cnt op) hv (argVals X args)
    simpa [CvGame.blocked, Pkg.den, hst, a, hi, hg, slotEnc] using hused
  have hgr : cnt op < T.grade op := h
  have hrepl : ((T.pkg nq).repl ρ []).oracle k (cnt, c) (op, argVals X args) =
      (((T.pkg nq).keyedGame ρ (slotEnc _ _ T.grade)).oracle k c a).map fun z =>
        (numDecode [] z.1, (Function.update cnt op (cnt op + 1), z.2)) := by
    simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number, hgr,
      ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  obtain ⟨M', hM', hdet⟩ := T.detRun_body ρ o ix [(0, cnt ⟨o, ix⟩)]
    (T.callMem (T.lens.get ν) c.st.1 (cnt ⟨o, ix⟩) args) [] hcond
  have hrun := Body.run_lower_of_detRun ρ (noOracle Unit) [(0, cnt ⟨o, ix⟩)] (T.body o ix) _ _ ()
    hdet
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  unfold runL
  erw [hrun]
  erw [PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · have hret : (T.ret o ix).eval (M'.env [(0, cnt ⟨o, ix⟩)]) =
        msgVal ((T.tmpl o ix).eval ν .empty args) := by
      refine T.ret_eval o ix ν args M' (cnt ⟨o, ix⟩) hok (fun j => ?_) (fun j => ?_)
      · rw [hM']
        exact (T.callMem_key _ _ _ args j).trans ((hkey j).trans (T.keyMem_arr ν j))
      · rw [hM']
        exact T.callMem_arg _ _ _ args j
    simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode, CvRet.map, hret,
      slotEnc, ansMsg_msgVal]
  · grind only [pkg, next, = Prod.snd_swap]

end SlotSpec

section Sides

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]

/-- **The side of a slot specification**: the replication of its package with the parameters
`nq` at `ρ`, which admits the grade (`hρ`), the lens of its names, its templates, and the
precondition and next state of `SlotSpec.pre` and `SlotSpec.next`. The coherence is
`SlotSpec.oracle_eq`. -/
noncomputable def EquivSide.ofTmpl (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (hρ : ∀ op, T.q op.1 ≤ ρ (nq op)) :
    EquivSide (GameIface.raw X Orc arity Ix) where
  game := (T.pkg nq).repl ρ []
  lens := T.lens
  key_eq := tkeyDist_nameKeys_eq_map X 0 T.names T.names_nodup
  tmpl := T.tmpl
  pre := T.pre ρ nq
  next := T.next ρ nq
  coh ν s o ix args h := T.oracle_eq ρ nq hρ ν s o ix args h

/-- **The side of a package whose oracle computes no template**: the replication of the package
`L` over the slot interface of the raw interface at the grade `q`, with the lens `lens` of its
initial draws and the templates `tmpl`; no call satisfies the precondition. -/
noncomputable def EquivSide.ofPkg {q : ((o : Orc) × Ix o) → ℕ}
    (L : Game (sqSigX N F X) (slotIface (sqSigX N F X) ((o : Orc) × Ix o) q)) (ρ : ParamVal)
    (lens : NameLens N (TKey (sqSigX N F X) L.init))
    (key_eq : tkeyDist L.init = (nameDist N).map lens.get)
    (tmpl : (o : Orc) → Ix o → STm N F (Fin (arity o))) :
    EquivSide (GameIface.raw X Orc arity Ix) where
  game := L.repl ρ []
  lens := lens
  key_eq := key_eq
  tmpl := tmpl
  pre _ _ _ _ _ := False
  next _ s _ _ _ := s
  coh _ _ _ _ _ h := h.elim

end Sides

end CatCrypt.Crypto.SquirrelLogic

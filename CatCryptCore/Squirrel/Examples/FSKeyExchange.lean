/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPhase
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.State.CryptoS

/-!
# Forward secrecy of a Diffie-Hellman exchange with a leaked long-term key

A flow description with phases (`FlowDescP`): the session role sends `g^a` with the tag
`mac(g^a, k)` under the long-term key `k`, sends `g^b` and outputs the session key, all in
phase 0; the leak role has a switch block, which starts phase 1, and a block of phase 1 that
outputs `k`, as the ProVerif model of Bertie leaks the signing keys after the handshakes (here
against a classical attacker). The protocol with cells of the flow whose session key is
`g^(ab)` and that of the flow whose session key is a fresh group element `c` are equivalent,
through the `crypto` rule for protocols with cells (`crypto_ruleS`) at the DDH equivalence,
with bound the DDH advantage of a reduction. The ProVerif file `fsPv` is the biprocess of the
two flows, with `phase 1;` before the leak.

## Main results

* `simTm`, `proj_simTm`, `prevFree_simTm`, `simNames_simTm` — a term over cells as a simulator
  term with the cells as slots, its protocol term, and the side conditions of
  `SimProtoS.deduces_of_projS`.
* `Examples.FS.fsFlow`, `Examples.FS.fsProto` — the flow with phases and its protocol with
  cells.
* `Examples.FS.fsSim`, `Examples.FS.fsSim_deducesS` — the simulator, which calls the DDH
  oracles at `g^a`, `g^b`, `g^(ab)`, and its bi-deduction of the protocol against a side of the
  DDH equivalence.
* `Examples.FS.fsProto_ddh` — **forward secrecy**: with the long-term key leaked in phase 1, the
  protocol with the real session key and the protocol with the random session key are
  equivalent, with bound the DDH advantage of `ddhOfOracle` of the reduction of the environment.
* `Examples.FS.fsPv` — the ProVerif biprocess.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N}

/-! ## Terms over cells as simulator terms -/

/-- A term over the cells `C` as a simulator term: every cell is its slot. -/
noncomputable def simTm {I : GameIface N F} {A : ActSig} {C : CellSig} :
    STm N F (CRef C) → DTm I A
  | .name s i => .name s i
  | .cst d => .cst d
  | .bool b => .bool b
  | .fn f t => .fn f (simTm t)
  | .hash h t k => .hash h (simTm t) (simTm k)
  | .pair t u => .pair (simTm t) (simTm u)
  | .fst t => .fst (simTm t)
  | .snd t => .snd (simTm t)
  | .ite c t e => .ite (simTm c) (simTm t) (simTm e)
  | .eq t u => .eq (simTm t) (simTm u)
  | .input => .input
  | .var r => SimProtoS.cell C r

section SimTm

variable {I : GameIface N F} {A : ActSig} {C : CellSig}

/-- A term over cells has no `prev` node as a simulator term. -/
theorem prevFree_simTm (t : STm N F (CRef C)) : (simTm (I := I) (A := A) t).PrevFree := by
  induction t <;> simp_all [simTm, DTm.PrevFree, SimProtoS.cell]

/-- The protocol term of a term over cells, with the cells as slots, is the term. -/
theorem proj_simTm (S : EquivSide I) (t : STm N F (CRef C)) :
    (simTm (I := I) (A := A) t).proj S (C.refs.map STm.var) = t := by
  induction t with
  | var r => exact SimProtoS.proj_cell S r
  | _ => simp_all [simTm, DTm.proj]

/-- A term over cells samples no name the side owns when none of its names is owned. -/
theorem simNames_simTm (S : EquivSide I) (t : STm N F (CRef C))
    (h : ∀ s y, t.occurs s y = true → S.lens.owns s y = false) :
    (simTm (I := I) (A := A) t).SimNames S := by
  induction t with
  | name s y => exact h s y (by simp [STm.occurs])
  | _ => simp_all [simTm, DTm.SimNames, STm.occurs, SimProtoS.cell]

end SimTm

namespace Examples

namespace FS

/-! ## Names, functions and the flow -/

/-- Name symbols: the two exponents, the group element of the random key and the long-term
key. -/
inductive FSSym
  | a
  | b
  | c
  | k
  deriving DecidableEq

/-- The four name symbols. -/
instance FSSym.fintype : Fintype FSSym :=
  ⟨{.a, .b, .c, .k}, fun x => by cases x <;> simp⟩

/-- Value types of the names: exponents `X`, a group element `W`, a long-term key `L`. -/
abbrev fsVal (X W L : Type) : FSSym → Type
  | .a => X
  | .b => X
  | .c => W
  | .k => L

variable {X W L : Type} [Fintype X] [Nonempty X] [SampleableType W] [Fintype L] [Nonempty L]

/-- The value types are finite. -/
instance fsVal.fintype (s : FSSym) : Fintype (fsVal X W L s) := by
  cases s <;> infer_instance

/-- The value types are nonempty. -/
instance fsVal.nonempty (s : FSSym) : Nonempty (fsVal X W L s) := by
  cases s <;> infer_instance

variable (X W L) in
/-- The names of the exchange: one name of each symbol. -/
abbrev fsNames : NameSig where
  Sym := FSSym
  Idx _ := Unit
  Val := fsVal X W L

/-- The function signature over the group `W`: the function symbol maps `a[x]`, `b[x]` to
`pub x` and `c[w]` to `w`; the hash symbol `false` maps `(a[x], b[y])` to
`ecdh (priv x) (pub y)` and the hash symbol `true` maps `(g, k[l])` to `mac g l`. -/
abbrev fsFun (priv pub : X → W) (ecdh : W → W → W) (mac : W → L → W) :
    FunSig (fsNames X W L) where
  D := W
  Fn := Unit
  Hs := Bool
  fn _ m := match m with
    | .name FSSym.a x => .dat (pub x)
    | .name FSSym.b y => .dat (pub y)
    | .name FSSym.c w => .dat w
    | _ => .empty
  hash h m k := if h then (match m, k with
      | .dat g, .name FSSym.k l => .dat (mac g l)
      | _, _ => .empty)
    else match m, k with
      | .name FSSym.a x, .name FSSym.b y => .dat (ecdh (priv x) (pub y))
      | _, _ => .empty

/-- Actions: send `g^a` with its tag, send `g^b`, output the key, switch, leak. -/
inductive FSAct
  | sA
  | sB
  | key
  | sw
  | leak
  deriving DecidableEq

/-- The five actions. -/
instance FSAct.fintype : Fintype FSAct :=
  ⟨{.sA, .sB, .key, .sw, .leak}, fun x => by cases x <;> simp⟩

/-- The action signature, one instance of each action. -/
abbrev fsActs : ActSig where
  Act := FSAct
  Ix _ := Unit

/-- Roles: the session and the leak. -/
inductive FSRole
  | S
  | L
  deriving DecidableEq

/-- The two roles. -/
instance FSRole.fintype : Fintype FSRole :=
  ⟨{.S, .L}, fun x => by cases x <;> simp⟩

/-- The number of blocks of a role. -/
def fsLen : FSRole → ℕ
  | .S => 3
  | .L => 2

/-- The role of an action. -/
def fsRole : FSAct → FSRole
  | .sA | .sB | .key => .S
  | .sw | .leak => .L

/-- The block of an action. -/
def fsPos : (a : FSAct) → Fin (fsLen (fsRole a))
  | .sA => ⟨0, by decide⟩
  | .sB => ⟨1, by decide⟩
  | .key => ⟨2, by decide⟩
  | .sw => ⟨0, by decide⟩
  | .leak => ⟨1, by decide⟩

variable (priv pub : X → W) (ecdh : W → W → W) (mac : W → L → W)

/-- The output of block `n` of role `r`: `(g^a, mac(g^a, k))`, `g^b` and the session key, which
is `g^(ab)` when `real` and `c` otherwise; the switch outputs `true` and the leak outputs `k`. -/
def fsOut (real : Bool) {V : Type} :
    FSRole → ℕ → STm (fsNames X W L) (fsFun priv pub ecdh mac) V
  | .S, 0 => .pair (.fn () (.name FSSym.a ()))
      (.hash true (.fn () (.name FSSym.a ())) (.name FSSym.k ()))
  | .S, 1 => .fn () (.name FSSym.b ())
  | .S, _ => if real then .hash false (.name FSSym.a ()) (.name FSSym.b ())
      else .fn () (.name FSSym.c ())
  | .L, 0 => .bool true
  | .L, _ => .name FSSym.k ()

/-- The flow description: no checks, no events, the outputs `fsOut`. -/
abbrev fsDesc (real : Bool) : FlowDesc (fsNames X W L) (fsFun priv pub ecdh mac) fsActs where
  Role := FSRole
  Sess _ := Unit
  len := fsLen
  Evt := Empty
  blk r _ b := ⟨[], none, fsOut priv pub ecdh mac real r b.val, none⟩
  role := fsRole
  pos := fsPos
  ok _ := true
  sess _ _ := ()

/-- **The flow with phases.** No tables; the blocks of the session are of phase 0, the switch
block of the leak role is of phase 0 and the leak block of phase 1. -/
abbrev fsFlow (real : Bool) : FlowDescP (fsNames X W L) (fsFun priv pub ecdh mac) fsActs where
  T :=
    { D := fsDesc priv pub ecdh mac real
      Tbl := Empty
      cap := 0
      ins _ _ _ := none
      get _ _ _ := none }
  phase r _ b := match r with
    | .S => false
    | .L => b.val == 1
  switch r _ b := match r with
    | .S => false
    | .L => b.val == 0

/-- The protocol with cells of the flow. -/
noncomputable abbrev fsProto (real : Bool) :
    SqProtoS (fsNames X W L) (fsFun priv pub ecdh mac) fsActs
      (fsFlow priv pub ecdh mac true).cellsP :=
  (fsFlow priv pub ecdh mac real).toSqSP

/-! ## The simulator and the rule -/

/-- The Diffie-Hellman shapes: exponentiation, the hash symbol `false`, the names `a[()]`,
`b[()]`. -/
def fsSpot : DHSpot (fsNames X W L) (fsFun priv pub ecdh mac) :=
  ⟨(), false, FSSym.a, (), FSSym.b, ()⟩

/-- **The simulator.** The conditions and updates of the protocol with the cells as slots; the
outputs call the DDH oracles at `g^a`, `g^b`, `g^(ab)` and sample the long-term key. -/
noncomputable def fsSim :
    SimProtoS (ddhIface (N := fsNames X W L) (F := fsFun priv pub ecdh mac) id) fsActs
      (fsFlow priv pub ecdh mac true).cellsP where
  init _ := .bool false
  cond a i := simTm ((fsProto priv pub ecdh mac true).cond a i)
  out a _ := match a with
    | .sA => .pair (.call .ga () Fin.elim0)
        (.hash true (.call .ga () Fin.elim0) (.name FSSym.k ()))
    | .sB => .call .gb () Fin.elim0
    | .key => .call .gab () Fin.elim0
    | .sw => .bool true
    | .leak => .name FSSym.k ()
  upd a i c := ((fsProto priv pub ecdh mac true).upd a i c).map simTm
  dep := (fsProto priv pub ecdh mac true).dep

/-- **The simulator deduces the protocol** against a side of the DDH interface with one game
state, whose calls always answer, whose templates do not read the input, at which the outputs
of the simulator project to those of the protocol, and which does not own the long-term key. -/
theorem fsSim_deducesS (real : Bool)
    (S : EquivSide (ddhIface (N := fsNames X W L) (F := fsFun priv pub ecdh mac) id))
    [Subsingleton S.game.State] (hS : ∀ k s o ix args, S.pre k s o ix args)
    (hT : DTm.TmplInputFree S)
    (ho : ∀ a i, ((fsSim priv pub ecdh mac).out a i).proj S
      ((fsFlow priv pub ecdh mac true).cellsP.refs.map STm.var) =
        (fsProto priv pub ecdh mac real).out a i)
    (hk : S.lens.owns FSSym.k () = false) :
    (fsSim priv pub ecdh mac).DeducesS S (fsProto priv pub ecdh mac real) (fun _ _ => True)
      fun _ _ => S.game.init := by
  refine SimProtoS.deduces_of_projS S _ _ hS hT ?_ rfl ?_ ho ?_ rfl ?_ ?_
  · intro a i
    refine ⟨prevFree_simTm _, ?_, fun r d hd => ?_⟩
    · cases a <;> simp [fsSim, DTm.PrevFree]
    · simp only [fsSim, Option.map_eq_some_iff] at hd
      obtain ⟨t, -, rfl⟩ := hd
      exact prevFree_simTm t
  · intro a i
    change DTm.proj S _ (simTm ((fsProto priv pub ecdh mac true).cond a i)) = _
    rw [proj_simTm]
    cases real <;> cases a <;> rfl
  · intro a i r
    have he : (fsProto priv pub ecdh mac true).upd a i r =
        (fsProto priv pub ecdh mac real).upd a i r := by
      cases real <;> rcases r with ⟨(c | u), x⟩ <;> first | rfl | (cases a <;> rfl)
    simp only [fsSim, Option.map_map]
    rw [← he]
    cases (fsProto priv pub ecdh mac true).upd a i r <;> simp [proj_simTm]
  · intro a i
    refine ⟨simNames_simTm S _ fun s y hy => ?_, ?_, fun r d hd => ?_⟩
    · cases a <;> exact absurd hy Bool.false_ne_true
    · cases a <;> simp [fsSim, DTm.SimNames, hk]
    · simp only [fsSim, Option.map_eq_some_iff] at hd
      obtain ⟨t, ht, rfl⟩ := hd
      refine simNames_simTm S t fun s y hy => ?_
      rcases r with ⟨(c | u), x⟩ <;>
        simp [FlowDescP.toSqSP_upd, FlowDescP.updP, FlowDescT.toSqST_upd, FlowDescT.recTm,
          FlowDescT.getAt, FlowDescT.keepAt, FlowDescT.insUpd, FlowDescT.insAt,
          FlowDescP.phUpd] at ht <;>
        grind [STm.occurs, STm.bind]
  · intro r s j h
    exact absurd h Bool.false_ne_true

/-- The DDH equivalence at the shapes of the exchange, with the random key `c[()]`. -/
noncomputable abbrev fsEquiv : GameEquiv (fsNames X W L) (fsFun priv pub ecdh mac) :=
  ddhEquiv (fsSpot priv pub ecdh mac) () FSSym.c () (by simp [fsSpot]) (by simp [fsSpot])
    (by simp [fsSpot]) id priv pub ecdh (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)

/-- **Forward secrecy of the phase-0 session key.** With the long-term key `k` leaked by the
block of phase 1, the protocol whose session key is `g^(ab)` and the protocol whose session key
is the random group element `c` are equivalent, with bound at the environment `Z` the DDH
advantage, against the Diffie-Hellman definition of `X`, `priv`, `pub`, `ecdh`, of
`ddhOfOracle` of the reduction of `Z` against the simulator `fsSim`. -/
theorem fsProto_ddh :
    Indist (fsProto priv pub ecdh mac true).sysS (fsProto priv pub ecdh mac false).sysS
      fun _ Z =>
      CatCrypt.Crypto.Assumptions.DDH_Advantage (expDDH X priv pub ecdh)
        (ddhOfOracle ((fsSim priv pub ecdh mac).oprot.reduction Z)) := by
  have : Subsingleton (fsEquiv priv pub ecdh mac).L.game.State :=
    inferInstanceAs (Subsingleton Unit)
  have : Subsingleton (fsEquiv priv pub ecdh mac).R.game.State :=
    inferInstanceAs (Subsingleton Unit)
  have hL := fsSim_deducesS priv pub ecdh mac true (fsEquiv priv pub ecdh mac).L
    (fun _ _ _ _ _ => trivial) (fun o _ _ _ _ => by cases o <;> rfl)
    (fun a _ => by cases a <;> rfl) rfl
  have hR := fsSim_deducesS priv pub ecdh mac false (fsEquiv priv pub ecdh mac).R
    (fun _ _ _ _ _ => trivial) (fun o _ _ _ _ => by cases o <;> rfl)
    (fun a _ => by cases a <;> rfl) rfl
  have h := crypto_ruleS (fsEquiv priv pub ecdh mac) _ _ _ hL hR
  intro ζ
  exact DistC.mono (h ζ) fun Z => le_of_eq (ddhEquiv_adv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-! ## The ProVerif biprocess -/

/-- The ProVerif layout of the exchange: the function symbols `g/1`, `dh/2`, `mac/2`, the
session role creating `a`, `b` and the random key `r`, and both roles inside the identity of the
long-term key `k`. -/
def fsCtx : SapicCtx (fsDesc priv pub ecdh mac true) where
  theory := "FSKeyExchange"
  functions := ["g/1", "dh/2", "mac/2"]
  syms :=
    { name := fun s => match s with
        | .a => "a"
        | .b => "b"
        | .c => "r"
        | .k => "k"
      fn := fun _ => "g"
      hash := fun h => if h then "mac" else "dh"
      cst := fun _ => "d" }
  evt e := nomatch e
  roles := [.S, .L]
  rep _ := ()
  fresh r := match r with
    | .S => ["a", "b", "r"]
    | .L => []
  table := some ("ltk", "k")
  inIdent _ := true
  lemmas := []

/-- **The ProVerif biprocess of the exchange**: the flow with the real session key, with
`phase 1;` before the leak of `k` and `choice[dh(a, b), g(r)]` at the session key. -/
def fsPv : String :=
  (fsFlow priv pub ecdh mac true).toPvP (fsCtx priv pub ecdh mac) fun r s b =>
    ((fsFlow priv pub ecdh mac false).T.D.blk r s b).out

end FS

end Examples

end CatCrypt.Crypto.SquirrelLogic

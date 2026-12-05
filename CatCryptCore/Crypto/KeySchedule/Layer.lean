/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Hub

/-!
# The layer, the game and the hop table of a key-derivation graph

The layer of a key-derivation graph performs the extract and expand steps of BDEFKK (ePrint
2021/467) Figs. 12 and 16 by evaluation queries at the key package of the keying parent, so the
keys of a parent stay inside its package. The key-schedule game is the hub under the layer of
every name and the adversary's interface; the modular game of a set of names is the hub under
the layer of those names. The hops of the proof are generated from the order of the instance.

## Main definitions

* `layer`, `outL`, `gks`, `modG`, `hopRed`, `hopTerm` — the layer, the adversary's interface,
  the game, the modular game of a set of names, the reduction of a hop and its term.
* `Hop`, `seqOf`, `namesOf`, `firstHops`, `secondHops` — the hop table generated from the order
  of the names.
* `cfgReal`, `cfgD`, `cfgResalt`, `cfgIdeal` — the configurations of the proof.

## Main results

* `gks_accept_split`, `hop_eq` — a hop of the game is a hop of a modular game (BDEFKK
  Lemmas C.2 and C.3).
* `chain_le` — a chain of configurations is bounded by the sum of its hop terms.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}

/-! ## The layer -/

/-- A program of the layer on one query. -/
abbrev Pg (N L SH SQ SA W A Hs Sec : Type) : Type 1 :=
  OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (Unit × HA N SH SA A Hs Sec)

/-- The refused query. -/
def refuse : Pg N L SH SQ SA W A Hs Sec := .ret ((), ⟨.hash, .refuse⟩)

/-- The forwarded query. -/
def fwd (q : HQ N L SH SQ W A Hs Sec) : Pg N L SH SQ SA W A Hs Sec :=
  .query q fun a => .ret ((), a)

/-- Continue when a key is registered at `h`; any other answer ends the program. -/
def hasK (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) : Pg N L SH SQ SA W A Hs Sec :=
  .query ⟨.key h.name, .has h⟩ fun a =>
    match a.2 with
    | .hdl _ => k
    | _ => .ret ((), a)

/-- Read the key at `h` and continue; any other answer ends the program. -/
def getK (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) :
    Pg N L SH SQ SA W A Hs Sec :=
  .query ⟨.key h.name, .get h⟩ fun a =>
    match a.2 with
    | .key s hon => k s hon
    | _ => .ret ((), a)

/-- Evaluate under the key at `h` at the input `x` and continue; any other answer ends the
program. -/
def evalK (h : GH N SH A) (x : DIn L W Hs) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) :
    Pg N L SH SQ SA W A Hs Sec :=
  .query ⟨.key h.name, .eval h x⟩ fun a =>
    match a.2 with
    | .key s hon => k s hon
    | _ => .ret ((), a)

/-- Hash the arguments `a` and continue; any other answer ends the program. -/
def digK (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec) : Pg N L SH SQ SA W A Hs Sec :=
  .query ⟨.hash, .hash a⟩ fun x =>
    match x.2 with
    | .dig d => k d
    | _ => .ret ((), x)

/-- Register the key `v` at `h`. -/
def setK (h : GH N SH A) (hon : Bool) (v : Sec) : Pg N L SH SQ SA W A Hs Sec :=
  fwd ⟨.key h.name, .set h hon v⟩

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

/-- **The extract step of the name `n`** (BDEFKK Fig. 12, `Xtr`), by the kind of `n`: an
evaluation under the keying parent with the other parent at its constant handle, or the
extract of the source at the value of the salt, registered at the representative. -/
def doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (h₁ h₂ : GH N SH A) :
    Pg N L SH SQ SA W A Hs Sec :=
  match I.G.kind n with
  | .xtr s i .ikm =>
    if h₁ = .const s ∧ h₂.name = i then
      evalK h₂ .xtr fun v hon => setK (.xtr n h₁ h₂) hon v
    else refuse
  | .xtr s i .salt =>
    if h₁.name = s ∧ h₂ = .const i then
      evalK h₁ .xtr fun v hon => setK (.xtr n h₁ h₂) hon v
    else refuse
  | .xtr s i .src =>
    match h₂ with
    | .src m sh =>
      if h₁.name = s ∧ m = i then
        getK h₁ fun salt hon₁ => .query ⟨.src i, .srcXtr sh salt⟩ fun a =>
          match a.2 with
          | .srcX (some v) => setK (.xtr n h₁ (.src i v.1)) (hon₁ || v.2.2) v.2.1
          | _ => refuse
      else refuse
    | _ => refuse
  | _ => refuse

/-- **The expand step of the name `n` with its check** (BDEFKK Figs. 12 and 16, `Xpd`,
`Check`): an evaluation under the parent at the label of `n` and the digest of the arguments,
or at the digest alone for a message authentication code. -/
def doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (h : GH N SH A) (a : A) :
    Pg N L SH SQ SA W A Hs Sec :=
  match I.G.kind n with
  | .xpd p =>
    if h.name = p ∧ I.chk n h a = true then
      hasK h (digK a fun d =>
        match I.G.lab n with
        | some l => evalK h (.xpd l d) fun v hon => setK (.xpd n h a) hon v
        | none => refuse)
    else refuse
  | .mac p =>
    if h.name = p ∧ I.chk n h a = true then
      hasK h (digK a fun d => evalK h (.mac d) fun v hon => setK (.xpd n h a) hon v)
    else refuse
  | _ => refuse

/-- **The layer of the names `S`**: it performs the extract and expand steps of the names in
`S`, refuses a direct `SET` of a derived name in `S`, and forwards every other query. -/
def layer (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool) :
    OProt Unit (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec) where
  init := ()
  step _ q :=
    match q with
    | ⟨.key n, .xtr h₁ h₂⟩ => if S n then doXtr I n h₁ h₂ else fwd q
    | ⟨.key n, .xpd h a⟩ => if S n then doXpd I n h a else fwd q
    | ⟨.key n, .set _ _ _⟩ => if S n && I.G.derived n then refuse else fwd q
    | _ => fwd q

/-- **The adversary's interface** (BDEFKK Fig. 11): `SET` of a key of a base name, `GET` of an
output key, the extract and expand steps, and the own queries of a source. An evaluation, a
presence test, a hash and the extract of a source are refused. -/
def outL (I : KDInst N L SH SQ SA W A Hs Sec) :
    OProt Unit (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec) where
  init := ()
  step _ q :=
    match q with
    | ⟨.key n, .set (.base m _) _ _⟩ => if m = n ∧ I.G.kind n = .base then fwd q else refuse
    | ⟨.key n, .get h⟩ => if h.name = n ∧ I.G.out n = true then fwd q else refuse
    | ⟨.key _, .xtr _ _⟩ => fwd q
    | ⟨.key _, .xpd _ _⟩ => fwd q
    | ⟨.src n, .srcOwn _⟩ => if I.G.kind n = .source then fwd q else refuse
    | _ => refuse

/-! ## Programs that the layer of `C` forwards -/

section Fwds

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]

/-- A program every query of which the layer of the names `C` forwards. -/
def Fwds (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool) {α : Type} :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α → Prop
  | .ret _ => True
  | .rand _ k => ∀ x, Fwds I C (k x)
  | .query q k => (layer I C).step () q = fwd q ∧ ∀ a, Fwds I C (k a)

/-- Simulating a forwarded program through the layer of `C` is the program itself. -/
theorem simulate_layer_of_fwds (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool) {α : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) (hP : Fwds I C P) :
    OracleAdv.simulate (layer I C).impl P () = P.bind fun x => .ret (x, ()) := by
  induction P with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.simulate, OracleAdv.bind, ih _ (hP _)]
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hP
    simp only [OracleAdv.simulate, OProt.impl, hq, fwd, OracleAdv.bind, ih _ (hk _)]

/-- A key query whose answer is a key is forwarded when its continuation is. -/
theorem fwds_keyQ (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool)
    (q : HQ N L SH SQ W A Hs Sec) (hq : (layer I C).step () q = fwd q)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ s hon, Fwds I C (k s hon)) :
    Fwds I C (.query q fun a =>
      match a.2 with
      | .key s hon => k s hon
      | _ => .ret ((), a) : Pg N L SH SQ SA W A Hs Sec) := by
  refine ⟨hq, fun a => ?_⟩
  dsimp only
  split
  · exact hk _ _
  · trivial

/-- A `SET` of a name outside `C` is forwarded. -/
theorem fwds_setK (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool) (h : GH N SH A)
    (hon : Bool) (v : Sec) (hc : C h.name = false) :
    Fwds I C (setK h hon v : Pg N L SH SQ SA W A Hs Sec) :=
  ⟨by simp [layer, hc], fun _ => trivial⟩

/-- The extract step of a name outside `C` is forwarded. -/
theorem fwds_doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool) (n : N)
    (h₁ h₂ : GH N SH A) (hn : C n = false) : Fwds I C (doXtr I n h₁ h₂) := by
  unfold doXtr
  split
  · split
    · exact fwds_keyQ I C _ rfl _ fun _ _ => fwds_setK I C _ _ _ hn
    · trivial
  · split
    · exact fwds_keyQ I C _ rfl _ fun _ _ => fwds_setK I C _ _ _ hn
    · trivial
  · split
    · split
      · refine fwds_keyQ I C _ rfl _ fun _ _ => ⟨rfl, fun a => ?_⟩
        dsimp only
        split
        · exact fwds_setK I C _ _ _ hn
        · trivial
      · trivial
    · trivial
  · trivial

/-- The expand step of a name outside `C` is forwarded. -/
theorem fwds_doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool) (n : N)
    (h : GH N SH A) (a : A) (hn : C n = false) : Fwds I C (doXpd I n h a) := by
  unfold doXpd
  split
  · split
    · refine ⟨rfl, fun x => ?_⟩
      dsimp only
      split
      · refine ⟨rfl, fun y => ?_⟩
        dsimp only
        split
        · split
          · exact fwds_keyQ I C _ rfl _ fun _ _ => fwds_setK I C _ _ _ hn
          · trivial
        · trivial
      · trivial
    · trivial
  · split
    · refine ⟨rfl, fun x => ?_⟩
      dsimp only
      split
      · refine ⟨rfl, fun y => ?_⟩
        dsimp only
        split
        · exact fwds_keyQ I C _ rfl _ fun _ _ => fwds_setK I C _ _ _ hn
        · trivial
      · trivial
    · trivial
  · trivial

/-- A program with a unit first output component is unchanged by resetting it. -/
theorem bind_unit_fst {Q R β : Type} (P : OracleAdv Q R (Unit × β)) :
    (P.bind fun x => .ret ((), x.2)) = P := by
  induction P with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.bind, ih]
  | query q k ih => simp only [OracleAdv.bind, ih]

/-- Simulating the forwarded query `q` through the layer of `C` runs the step of the layer. -/
theorem simulate_layer_fwd (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool)
    (q : HQ N L SH SQ W A Hs Sec) :
    OracleAdv.simulate (layer I C).impl (fwd q) () =
      ((layer I C).step () q).bind fun x => .ret (((), x.2), ()) := by
  simp only [fwd, OracleAdv.simulate, OProt.impl, OracleAdv.bind_assoc, OracleAdv.bind]

/-- The split of a step that the layer of `Cᶜ` performs and the layer of `C` forwards. -/
theorem layer_step_split_outer (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool)
    (q : HQ N L SH SQ W A Hs Sec) (P : Pg N L SH SQ SA W A Hs Sec)
    (h₀ : (layer I allN).step () q = P) (h₁ : (layer I fun n => !C n).step () q = P)
    (hP : Fwds I C P) :
    (layer I allN).step () q =
      (((layer I fun n => !C n).link (layer I C)).step ((), ()) q).bind
        fun x => .ret ((), x.2) := by
  rw [OProt.link_step, h₀, h₁, simulate_layer_of_fwds I C P hP]
  simp only [OracleAdv.bind_assoc, OracleAdv.bind_ret, bind_unit_fst]

/-- The split of a step that the layer of `Cᶜ` forwards to the layer of `C`. -/
theorem layer_step_split_inner (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool)
    (q : HQ N L SH SQ W A Hs Sec) (P : Pg N L SH SQ SA W A Hs Sec)
    (h₀ : (layer I allN).step () q = P) (h₁ : (layer I fun n => !C n).step () q = fwd q)
    (h₂ : (layer I C).step () q = P) :
    (layer I allN).step () q =
      (((layer I fun n => !C n).link (layer I C)).step ((), ()) q).bind
        fun x => .ret ((), x.2) := by
  rw [OProt.link_step, h₀, h₁, simulate_layer_fwd, h₂]
  simp only [OracleAdv.bind_assoc, OracleAdv.bind_ret, bind_unit_fst]

/-- **The step of the layer of every name** is the step of the layer of `Cᶜ` linked above the
layer of `C`. -/
theorem layer_step_split (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool) (u : Unit × Unit)
    (q : HQ N L SH SQ W A Hs Sec) :
    (layer I allN).step () q =
      (((layer I fun n => !C n).link (layer I C)).step u q).bind
        fun x => .ret ((), x.2) := by
  obtain ⟨⟨⟩, ⟨⟩⟩ := u
  rcases q with ⟨_ | n | n, c⟩ <;>
    try exact layer_step_split_inner I C _ _ rfl rfl rfl
  cases c with
  | set h hon k =>
    cases hd : I.G.derived n
    · exact layer_step_split_inner I C _ (fwd ⟨.key n, .set h hon k⟩) (by simp [layer, hd])
        (by simp [layer, hd])
        (by simp [layer, hd])
    · cases hc : C n
      · exact layer_step_split_outer I C _ refuse (by simp [layer, allN, hd])
          (by simp [layer, hc, hd]) trivial
      · exact layer_step_split_inner I C _ refuse (by simp [layer, allN, hd])
          (by simp [layer, hc]) (by simp [layer, hc, hd])
  | xtr h₁ h₂ =>
    cases hc : C n
    · exact layer_step_split_outer I C _ (doXtr I n h₁ h₂) (by simp [layer, allN])
        (by simp [layer, hc]) (fwds_doXtr I C n h₁ h₂ hc)
    · exact layer_step_split_inner I C _ (doXtr I n h₁ h₂) (by simp [layer, allN])
        (by simp [layer, hc]) (by simp [layer, hc])
  | xpd h a =>
    cases hc : C n
    · exact layer_step_split_outer I C _ (doXpd I n h a) (by simp [layer, allN])
        (by simp [layer, hc]) (fwds_doXpd I C n h a hc)
    · exact layer_step_split_inner I C _ (doXpd I n h a) (by simp [layer, allN])
        (by simp [layer, hc]) (by simp [layer, hc])
  | _ => exact layer_step_split_inner I C _ _ rfl rfl rfl

end Fwds

variable [Fintype N]

/-- **The key-schedule game** at the configuration `g` (BDEFKK Fig. 11). -/
noncomputable def gks (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  ((hub I g).over (layer I allN)).over (outL I)

/-- **The modular game of the names `C`** at the configuration `g` (BDEFKK Fig. 24). -/
noncomputable def modG (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (C : N → Bool) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  (hub I g).over (layer I C)

/-- **The reduction of a hop at the names `C`** (BDEFKK Figs. 32, 34, `R^main`). -/
def hopRed (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool :=
  (layer I fun n => !C n).simRed ((outL I).simRed B)

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **The layer of every name is the layer of `Cᶜ` linked above the layer of `C`**, as an
equation of the reductions through them. -/
theorem layer_simRed_split (I : KDInst N L SH SQ SA W A Hs Sec) (C : N → Bool)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (layer I allN).simRed X = (layer I C).simRed ((layer I fun n => !C n).simRed X) := by
  rw [← OProt.simRed_link]
  unfold OProt.simRed
  change (OracleAdv.simulate (layer I allN).impl X ((fun _ : Unit × Unit => ()) ((), ()))).bind
    _ = _
  rw [OProt.simulate_impl_map ((layer I fun n => !C n).link (layer I C)) (layer I allN)
    (fun _ => ()) (fun u q => layer_step_split I C u q) X ((), ())]
  simp only [OracleAdv.bind_assoc, OracleAdv.bind]

/-- **The key-schedule game at the names `C`** accepts `B` as the modular game of `C` accepts
`hopRed I C B` (BDEFKK Lemmas C.2 and C.3). -/
theorem gks_accept_split (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (C : N → Bool)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gks I g).accept B = (modG I g C).accept (hopRed I C B) := by
  unfold gks modG hopRed
  rw [KeyedGame.accept_over, KeyedGame.accept_over, KeyedGame.accept_over,
    layer_simRed_split I C]

/-- **A hop as a modular game.** -/
theorem hop_eq (I : KDInst N L SH SQ SA W A Hs Sec) (g g' : Cfg N) (C : N → Bool)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks I g) (gks I g') B =
      KeyedGame.advantage (modG I g C) (modG I g' C) (hopRed I C B) := by
  simp only [KeyedGame.advantage, gks_accept_split I _ C]

/-- The term of the hop `i` of a chain of configurations `seq` with names `C i`. -/
noncomputable def hopTerm (I : KDInst N L SH SQ SA W A Hs Sec) (seq : ℕ → Cfg N)
    (C : ℕ → N → Bool) (i : ℕ)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  KeyedGame.advantage (modG I (seq i) (C i)) (modG I (seq (i + 1)) (C i)) (hopRed I (C i) B)

/-- **A chain of configurations** is bounded by the sum of its hop terms. -/
theorem chain_le (I : KDInst N L SH SQ SA W A Hs Sec) (seq : ℕ → Cfg N) (C : ℕ → N → Bool)
    (n : ℕ) (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gks I (seq 0)) (gks I (seq n)) B ≤
      ∑ i ∈ Finset.range n, hopTerm I seq C i B := by
  refine (KeyedGame.advantage_hybrid (fun i => gks I (seq i)) B n).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => hop_eq I _ _ (C i) B

/-! ## The hop table -/

/-- **A hop of the proof**: the collision-free hash, a pattern at a set of names, an ideal
source, the pseudorandomness node of a keying parent, and the idealisation of a name extracted
by a source. -/
inductive Hop (N : Type) where
  /-- The hash aborts at a collision. -/
  | hash
  /-- The pattern `p` at the names of `S`. -/
  | pat (S : N → Bool) (p : Pat)
  /-- The source `n` is ideal. -/
  | src (n : N)
  /-- The children of `p` are idealised. -/
  | prf (p : N)
  /-- The name `n`, extracted by a source, is idealised. -/
  | dprf (n : N)

/-- The configuration after a hop. -/
def Hop.apply (G : KDGraph N L) : Hop N → Cfg N → Cfg N
  | .hash, g => { g with c := true }
  | .pat S p, g => g.pat S p
  | .src n, g => g.srcI n
  | .prf p, g => g.idl (G.chld p)
  | .dprf n, g => g.idl (isN n)

/-- The names of the modular game of a hop. -/
def Hop.names (G : KDGraph N L) : Hop N → N → Bool
  | .prf p => G.chld p
  | .dprf n => isN n
  | _ => noN

/-- The chain of configurations of a list of hops from `g₀`. -/
def seqOf (G : KDGraph N L) (hs : List (Hop N)) (g₀ : Cfg N) : ℕ → Cfg N
  | 0 => g₀
  | i + 1 => (hs[i]?).elim (seqOf G hs g₀ i) fun h => h.apply G (seqOf G hs g₀ i)

/-- The names of the modular games of a list of hops. -/
def namesOf (G : KDGraph N L) (hs : List (Hop N)) (i : ℕ) : N → Bool :=
  (hs[i]?).elim noN fun h => h.names G

/-- The salts of the names extracted by a source. -/
def KDInst.saltB (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) : Bool :=
  I.order.any fun m =>
    match I.G.kind m with
    | .xtr s _ .src => decide (s = n)
    | _ => false

/-- **The real configuration**: honest keys of base names are sampled, dishonest ones are
unique, and no other name has a pattern. -/
def cfgReal (I : KDInst N L SH SQ SA W A Hs Sec) : Cfg N where
  I n := match I.G.kind n with | .base => true | _ => false
  E _ := false
  P n := match I.G.kind n with | .base => .D | _ => .Z
  c := false
  s _ := false

/-- **The hops of the first chain** (BDEFKK Lemmas D.2, D.3): the collision-free hash, pattern
`D` at the extracted names, pattern `D` at the expanded names. -/
def firstHops (I : KDInst N L SH SQ SA W A Hs Sec) : List (Hop N) :=
  [.hash, .pat I.G.isXtr .D, .pat I.G.isXpd .D]

/-- **The hops of the second chain**, generated from the order (BDEFKK Lemmas D.5 to D.7): the
sources, then for each keying name its idealisation when a source extracts it and the
pseudorandomness node of its children, then pattern `D` at the salts of the sources and
pattern `F` at the output names. -/
def secondHops (I : KDInst N L SH SQ SA W A Hs Sec) : List (Hop N) :=
  I.srcs.map .src ++
    I.order.flatMap (fun p => (if I.G.srcKeyed p then [.dprf p] else []) ++ [.prf p]) ++
    [.pat I.saltB .D, .pat I.G.out .F]

/-- The game `Gcore^D`. -/
def cfgD (I : KDInst N L SH SQ SA W A Hs Sec) : Cfg N :=
  seqOf I.G (firstHops I) (cfgReal I) (firstHops I).length

/-- The game `Gcore^Resalt`: pattern `R` at the salts of the sources. -/
def cfgResalt (I : KDInst N L SH SQ SA W A Hs Sec) : Cfg N := (cfgD I).pat I.saltB .R

/-- The last configuration. -/
def cfgIdeal (I : KDInst N L SH SQ SA W A Hs Sec) : Cfg N :=
  seqOf I.G (secondHops I) (cfgResalt I) (secondHops I).length

end CatCrypt.Crypto.KeySchedule

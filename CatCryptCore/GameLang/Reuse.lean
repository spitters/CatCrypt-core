/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.LinkLaws

/-!
# Replication of one-shot games against reusable oracles

A CryptoVerif instance answers once (`CvGame.blocked`), and the game language keeps that
semantics. An SSProve package or a Squirrel side is reusable: each of its oracles answers every
call. Reusability is a derived form. `OSet.reuse q i nq` replicates every declaration `o(x̃) :=
b` of an oracle set by the parameter `nq o` of its oracle at the call index `i`, so that the
grade `q o` bounds the calls of `o`; `Pkg.reuse` does so for a package. The bodies are written
for a replicated oracle: they read their arguments and temporaries at the call index `i` and the
draws of the first activation at the empty index list, as the bodies of a side package do
(`Pkg.sideOk`).

The index of a call of the replication is the number of earlier calls of its oracle: the call
counter is the state of the numbering protocol `OProt.number`, kept beside the configuration of
the package (`Pkg.repl`), and every query of a reduction through it is at a fresh index
(`OProt.number_fresh`).

The reusable reading is defined once, as the side game `Pkg.sideKeyed` of the replication: a
keyed game whose key is the draws of the first activation and whose state is the cells and the
tables, and which answers every call of an oracle by running the body of its declaration. The
replication has `q o` instances of `o`, so its system answers the calls of `o` beyond the `q o`-th
with the default answer without a query; the cut protocol `OProt.cut` does the same in front of
the reading. The two are trace equivalent (`Pkg.realizes_reuse`), and the reading answers every
call of an adversary within the grade (`Pkg.accept_reuse`, `KeyedGame.accept_over_cut`).

## Main results

* `OProt.cut`, `OProt.simulate_cut`, `OProt.simRed_cut` — the cut protocol, which forwards the
  first `q s` queries of each slot `s` and answers the others with a default, and its reduction,
  the cut `OracleAdv.cap` of the adversary.
* `KeyedGame.accept_over_cut` — a keyed game through the cut accepts the cut adversary.
* `OSet.reuse`, `Pkg.reuse`, `Pkg.reuse_mapOrc` — replication of the declarations of an oracle
  set and of a package by the parameters of their oracles; the replication at every grade is the
  one at grade `0` with its interface renamed.
* `Pkg.accept_reuse` — the replication accepts every adversary as the reusable reading accepts
  its cut at the grade.
* `Pkg.realizes_reuse_sys`, `Pkg.realizes_reuse` — every protocol over the replication realizes
  the protocol over the reusable reading at distance `0`; the numbering protocol over the keyed
  game of the denotation of `P.reuse` realizes the reusable reading of `P` at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent.OProt

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

variable {Q A σ : Type} [DecidableEq σ]

/-- **The cut protocol.** The state counts the queries of each slot; a query whose slot has had
fewer than `q` of its slot queries is forwarded and counted, the others are answered `d` without
a query. -/
def cut (slot : Q → σ) (q : σ → ℕ) (d : A) : OProt (σ → ℕ) Q A Q A where
  init _ := 0
  step cnt x :=
    if cnt (slot x) < q (slot x) then
      .query x fun a => .ret (Function.update cnt (slot x) (cnt (slot x) + 1), a)
    else .ret (cnt, d)

/-- The simulator of the cut on a query: the forwarded query with the count incremented, or the
default answer. -/
theorem simulate_cut_query {α : Type} (slot : Q → σ) (q : σ → ℕ) (d : A) (cnt : σ → ℕ) (x : Q)
    (k : A → OracleAdv Q A α) :
    OracleAdv.simulate (cut slot q d).impl (.query x k) cnt =
      if cnt (slot x) < q (slot x) then
        .query x fun a => OracleAdv.simulate (cut slot q d).impl (k a)
          (Function.update cnt (slot x) (cnt (slot x) + 1))
      else OracleAdv.simulate (cut slot q d).impl (k d) cnt := by
  simp only [OracleAdv.simulate, impl, cut]
  split <;> rfl

/-- **The simulation through the cut is the cut.** From the counts `cnt`, the simulation of `B`
through the cut, with the final count dropped, is the cut of `B` at the remaining budget
`q - cnt`. -/
theorem simulate_cut {α : Type} (slot : Q → σ) (q : σ → ℕ) (d : A) (B : OracleAdv Q A α) :
    ∀ (cnt r : σ → ℕ), (∀ s, r s = q s - cnt s) →
      (OracleAdv.simulate (cut slot q d).impl B cnt).bind (fun x => .ret x.1) =
        B.cap r slot d := by
  induction B with
  | ret a => intro cnt r _; rfl
  | rand p k ih =>
    intro cnt r hr
    simp only [OracleAdv.simulate, OracleAdv.bind, OracleAdv.cap, ih _ cnt r hr]
  | query x k ih =>
    intro cnt r hr
    rw [simulate_cut_query]
    by_cases h : cnt (slot x) < q (slot x)
    · have hpos : 0 < r (slot x) := by rw [hr]; omega
      simp only [h, ↓reduceIte, OracleAdv.bind, OracleAdv.cap, hpos]
      congr 1
      funext a
      refine ih a _ _ fun s => ?_
      by_cases hs : s = slot x
      · subst hs
        simp only [Function.update_self, hr]
        omega
      · simp only [Function.update_of_ne hs, hr]
    · have hz : ¬ 0 < r (slot x) := by rw [hr]; omega
      simp only [h, ↓reduceIte, OracleAdv.cap, hz]
      exact ih d cnt r hr

/-- **The reduction through the cut is the cut** at the full budget `q`. -/
theorem simRed_cut (slot : Q → σ) (q : σ → ℕ) (d : A) (B : OracleAdv Q A Bool) :
    (cut slot q d).simRed B = B.cap q slot d :=
  simulate_cut slot q d B _ q fun s => by simp [cut]

end CatCrypt.Crypto.UCTransparent.OProt

namespace CatCrypt.Crypto.UCTransparent.KeyedGame

variable {Q A σ : Type} [DecidableEq σ]

/-- A keyed game seen through the cut accepts `B` as the keyed game accepts the cut of `B`; an
adversary within the budget is its own cut (`OracleAdv.cap_eq_of_isSlotBound`). -/
theorem accept_over_cut (K : KeyedGame Q A) (slot : Q → σ) (q : σ → ℕ) (d : A)
    (B : OracleAdv Q A Bool) :
    (K.over (OProt.cut slot q d)).accept B = K.accept (B.cap q slot d) := by
  rw [accept_over, OProt.simRed_cut]

end CatCrypt.Crypto.UCTransparent.KeyedGame

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {J : CvIface}

/-! ## Replication of the declarations -/

/-- **Replication of the declarations of an oracle set.** Every declaration `o(x̃) [g] := b` is
replicated `foreach i <= nq o`, over the slot interface at the grade `q`; parallel compositions
and replications are kept. -/
def OSet.reuse (q : J.Orc → ℕ) (i : RepIdx) (nq : J.Orc → ParamId) :
    OSet S Imp J → OSet S Imp (slotIface S J.Orc q)
  | .nil => .nil
  | .par Q₁ Q₂ => .par (Q₁.reuse q i nq) (Q₂.reuse q i nq)
  | .repl i' n Q => .repl i' n (Q.reuse q i nq)
  | .decl o xs b g => .repl i (nq o) (.decl o xs b g)

/-- **Replication of a package**: its oracle sets with every declaration replicated by the
parameter of its oracle at the call index `i` (`OSet.reuse`), over the slot interface at the
grade `q`. -/
def Pkg.reuse (q : J.Orc → ℕ) (i : RepIdx) (nq : J.Orc → ParamId) (P : Pkg S Imp J) :
    Pkg S Imp (slotIface S J.Orc q) where
  init := P.init
  cells := P.cells
  oracles := P.oracles.reuse q i nq
  sites := P.sites.map fun e => (e.1, e.2.reuse q i nq)

/-- The replication of an oracle set at a grade is the replication at the grade `0` with its
interface renamed. -/
theorem OSet.reuse_mapOrc (q : J.Orc → ℕ) (i : RepIdx) (nq : J.Orc → ParamId) :
    ∀ Q : OSet S Imp J, Q.reuse q i nq =
      (Q.reuse 0 i nq).mapOrc (I := slotIface S J.Orc 0) (J := slotIface S J.Orc q) id
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.reuse, OSet.mapOrc, ← OSet.reuse_mapOrc q i nq Q₁,
      ← OSet.reuse_mapOrc q i nq Q₂]
  | .repl i' n Q => by simp only [OSet.reuse, OSet.mapOrc, ← OSet.reuse_mapOrc q i nq Q]
  | .decl o xs b g => rfl

/-- **The replication of a package at every grade is the one at grade `0`** with its interface
renamed: the shape `CvEquiv` asks of its sides. -/
theorem Pkg.reuse_mapOrc (q : J.Orc → ℕ) (i : RepIdx) (nq : J.Orc → ParamId)
    (P : Pkg S Imp J) :
    P.reuse q i nq = (P.reuse 0 i nq).mapOrc (I := slotIface S J.Orc 0)
      (J := slotIface S J.Orc q) id := by
  simp only [Pkg.reuse, Pkg.mapOrc, List.map_map, Function.comp_def,
    ← OSet.reuse_mapOrc q i nq]

/-! ## The replication and the reusable reading -/

section Reading

variable (ρ : ParamVal) (dflt : List (Val S)) (q : J.Orc → ℕ) (i : RepIdx)
  (nq : J.Orc → ParamId) (P : Game S J)

/-- **The replication accepts as the reusable reading of the cut.** Under the side conditions
of `P.reuse` and with the grade `q o = ρ (nq o)`, the replication of `P` accepts every adversary
`B` as the reusable reading of `P` (the side game of the replication, `Pkg.sideKeyed`) accepts
the cut of `B` at the grade: within the grade every call is answered by the reading. -/
theorem Pkg.accept_reuse (hside : (P.reuse q i nq).sideOk nq = true)
    (hL : (P.reuse q i nq).SideB = true) (hρ : ∀ o, ρ (nq o) = q o)
    (hdecl : ∀ o, ((P.reuse q i nq).oracles.sideDecl? o).isSome = true)
    (B : OracleAdv (J.Orc × List (Val S)) (List (Val S)) Bool) :
    ((P.reuse q i nq).repl ρ dflt).accept B =
      ((P.reuse q i nq).sideKeyed ρ dflt).accept (B.cap q Prod.fst dflt) := by
  rw [← Pkg.accept_repl_sideKeyed ρ _ nq hside hL hρ hdecl dflt _
    (OracleAdv.isSlotBound_cap Prod.fst dflt B q)]
  simp only [Pkg.repl, KeyedGame.accept_over, OProt.simRed_number_cap]

/-- **Every protocol over the replication realizes the protocol over the reusable reading** seen
through the cut at the grade, at distance `0`. -/
theorem Pkg.realizes_reuse_sys (hside : (P.reuse q i nq).sideOk nq = true)
    (hL : (P.reuse q i nq).SideB = true) (hρ : ∀ o, ρ (nq o) = q o)
    (hdecl : ∀ o, ((P.reuse q i nq).oracles.sideDecl? o).isSome = true)
    {τ E O : Type} (R : OProt τ E O (J.Orc × List (Val S)) (List (Val S))) :
    Realizes (R.sys ((P.reuse q i nq).repl ρ dflt))
      (R.sys (((P.reuse q i nq).sideKeyed ρ dflt).over (OProt.cut Prod.fst q dflt)))
      fun _ _ => 0 := fun ζ =>
  (Realizes.ofOracleGame R _ _ ζ).mono fun Z => le_of_eq (by
    simp [KeyedGame.advantage, Pkg.accept_reuse ρ dflt q i nq P hside hL hρ hdecl,
      KeyedGame.accept_over_cut, absDiff_self])

/-- **The replication realizes the reusable reading.** The numbering protocol over the keyed game
of the denotation of `P.reuse` (the call counter supplies the index of each call) realizes the
reusable reading of `P` seen through the cut at the grade, at distance `0`. -/
theorem Pkg.realizes_reuse (hside : (P.reuse q i nq).sideOk nq = true)
    (hL : (P.reuse q i nq).SideB = true) (hρ : ∀ o, ρ (nq o) = q o)
    (hdecl : ∀ o, ((P.reuse q i nq).oracles.sideDecl? o).isSome = true) :
    Realizes ((OProt.number q dflt).sys ((P.reuse q i nq).keyedGame ρ (slotEnc S J.Orc q)))
      (OProt.oracle.sys (((P.reuse q i nq).sideKeyed ρ dflt).over (OProt.cut Prod.fst q dflt)))
      fun _ _ => 0 := by
  have h₁ := Sys.traceEq_iff_realizes_zero.mp fun hs =>
    (OProt.link_oracle_left (OProt.number (S := S) q dflt)
      ((P.reuse q i nq).keyedGame ρ (slotEnc S J.Orc q)) hs).symm
  have h₂ := OProt.link_realizes OProt.oracle (OProt.number (S := S) q dflt)
    ((P.reuse q i nq).keyedGame ρ (slotEnc S J.Orc q))
  have h₃ := Pkg.realizes_reuse_sys ρ dflt q i nq P hside hL hρ hdecl OProt.oracle
  exact ((h₁.trans h₂).trans h₃).mono fun _ _ => by simp

end Reading

end CatCrypt.GameLang

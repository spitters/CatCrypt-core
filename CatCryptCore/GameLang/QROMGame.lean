/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.QuantumHybrid
public import CatCryptCore.Quantum.QuantumPackagePoly
public import CatCryptCore.Quantum.QROM.KEMGameCP

/-!
# GameLang games with a quantum-accessible random oracle

A quantum adversary queries a random oracle `H : Fin m → Fin n` in superposition: the standard
oracle unitary `oracleU m n w H` of `Quantum/QROM/SemiClassicalOracle.lean` acts on its query
register. In the quantum packages of `Quantum/QuantumPackage.lean` the registers of two linked
packages are disjoint, so the package that applies the oracle unitary owns the memory it acts
on. The quantum random-oracle package `roQPkg` owns the whole memory `Fin (m * n * w)` and
exports the instruments of the memory, the query of the random oracle, and the classical calls
of the package it imports, forwarded; it fetches the oracle table once, by a classical call. An
adversary package owns no register: it is a classical program that applies instruments to the
memory and queries the oracle and the classical game, which covers every adaptive sequence of
instruments with classical outcomes.

A GameLang game with a quantum random oracle (`qroGame`) is `roQPkg` linked with the embedded
GameLang game of `GameLang/QuantumEmbed.lean`. The game of an adversary against it is the game
of the adversary linked with `roQPkg` against the embedded game (`qroGame_play`), so the passes
transferred to quantum adversaries in `GameLang/QuantumEmbed.lean` and
`GameLang/QuantumHybrid.lean` hold for it (`qroGame_swap`, `qroGame_mapBody_lower`).

The IND-CCA experiment of the FO KEM with bit `b` is the GameLang game `foGame b`: the first
activation draws the key pair, the rejection seed, the challenge message, the fake key and the
two oracle tables, and the oracles `chal`, `decaps` and `tbl` return the challenge, the
decapsulation with the challenge excluded, and the merged oracle table, by the function symbols
of `foSig`, which interpret the FO encapsulation and decapsulation of
`Quantum/QROM/KEMQuantumGame.lean`. Its embedded game has the same game against every quantum
adversary package as the reference context `foRef b`, which draws the game input from
`kemPMF` at the first call (`foGame_play_eq_ref`). A multi-round quantum IND-CCA adversary
`KEMQAdv` is the adversary package `kemAdvQPkg`, and the QROM IND-CCA experiment `qINDCCAGame`
of `Quantum/QROM/KEMGameCP.lean` is its game against the GameLang game with a quantum random
oracle of `foGame b` (`qINDCCAGame_eq_play`), with distinguishing advantage
`qINDCCAAdvantage` (`qGameAdvBound_foQROGame`).

## Main definitions

* `QROQ`, `qroIface` — the queries and the interface of a quantum memory with a random oracle.
* `roQPkg` — the quantum random-oracle package.
* `qroGame` — a GameLang game with a quantum-accessible random oracle.
* `foSig`, `foI`, `foEnc`, `foGame` — the signature, the interface, the encodings and the FO KEM
  IND-CCA experiment as a GameLang game.
* `foRef`, `foRefQ` — the reference context of the experiment and its embedded protocol.
* `chainCP`, `roundCP`, `mrCP` — the segments, rounds and multi-round run of an adversary as
  completely positive instruments.
* `segProg`, `roundProg`, `mrProg`, `advProg`, `kemAdvQPkg` — a quantum IND-CCA adversary as a
  quantum package.
* `foQROGame` — the QROM IND-CCA game of the FO KEM as a GameLang game with a quantum random
  oracle.

## Main results

* `roQPkg_sem_instU`, `roQPkg_sem_ro_some`, `roQPkg_sem_ro_none`, `roQPkg_sem_inr` — the
  semantics of the random-oracle package.
* `qroGame_play`, `qroGame_swap`, `qroGame_mapBody_lower` — the semantics of a GameLang game
  with a quantum random oracle, and the passes against adversaries with quantum oracle access.
* `kemPMF_bind` — the game input is drawn component by component.
* `foBody_run`, `foGame_step_run`, `foGame_play_eq_ref` — the FO KEM game is its reference
  context against every quantum adversary package.
* `toQComp_chainCP`, `toQComp_roundCP`, `toQComp_mrCP`, `cpRunMR_eq` — the multi-round run as
  a bind of instruments.
* `run_segProg`, `run_roundProg`, `run_mrProg`, `run_advProg` — the run of the adversary package
  against the random oracle and the reference context.
* `qINDCCAGame_eq_play` — the QROM IND-CCA experiment is the game of the adversary package
  against the GameLang game with a quantum random oracle.
* `qGameAdvBound_foQROGame` — its distinguishing advantage is `qINDCCAAdvantage`.

## References

* [Boneh, Dagdelen, Fischlin, Lehmann, Schaffner, Zhandry, Random Oracles in a Quantum World,
  ASIACRYPT 2011]
* [Hofheinz, Hövelmanns, Kiltz, A Modular Analysis of the Fujisaki–Okamoto Transformation,
  TCC 2017]
* [Blanchet, A Computationally Sound Mechanized Prover for Security Protocols, IEEE TDSC 2008]

Search words: GameLang, quantum random oracle, QROM, quantum package, superposition query,
Fujisaki-Okamoto, FO transform, IND-CCA, KEM, CryptoVerif, quantum SSP, embedding.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang.QROMGame

open CatCrypt.GameLang
open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Quantum.QuantumPackage CatCrypt.Quantum.QuantumPackage.QProg
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open CatCrypt.Quantum.QROM CatCrypt.Quantum.QROM.KEMGameCP
open CatCrypt.Crypto.PKE.Games (Scheme)
open scoped ENNReal

/-! ## The quantum memory with a random oracle -/

section QRO

variable {D : ℕ}

/-- The queries of a quantum memory with a random oracle: an instrument on the memory with a
`Unit`, a `Bool` or a `Fin j` outcome, and a query of the random oracle. -/
inductive QROQ (D : ℕ) : Type where
  /-- An instrument with a `Unit` outcome. -/
  | instU (C : CPComp D Unit)
  /-- An instrument with a `Bool` outcome. -/
  | instB (C : CPComp D Bool)
  /-- An instrument with a `Fin j` outcome. -/
  | instF (j : ℕ) (C : CPComp D (Fin j))
  /-- A query of the random oracle in superposition. -/
  | ro

/-- The answer types of the queries of a quantum memory with a random oracle. -/
@[reducible] def QROQ.Ans : QROQ D → Type
  | .instU _ => Unit
  | .instB _ => Bool
  | .instF j _ => Fin j
  | .ro => Unit

/-- The answer types of the queries of a quantum memory with a random oracle and of the
classical queries `E` with answers `O`. -/
@[reducible] def QROSumAns (O : Type) {E : Type} : QROQ D ⊕ E → Type
  | .inl q => QROQ.Ans q
  | .inr _ => O

/-- The interface of a quantum memory with a random oracle beside the classical queries `E`
with answers `O`. -/
abbrev qroIface (D : ℕ) (E O : Type) : QIface where
  Q := QROQ D ⊕ E
  A := QROSumAns O

end QRO

section RO

/-- The run of a stateful computation given as a function is its application (an unfolding lemma
of `StateT.run`). -/
theorem stRun_fun {σ α : Type} {m : Type → Type 1} (f : σ → m (α × σ)) (s : σ) :
    StateT.run (show StateT σ m α from f) s = f s :=
  rfl

/-- The register of the whole memory, with the identity lifting. -/
@[reducible] def memReg (D : ℕ) : QReg D where
  dim := D
  lift _ C := C

variable (mm n w : ℕ) [NeZero n] {E O : Type}

/-- **The quantum random-oracle package.** It owns the whole memory `Fin (mm * n * w)`, keeps
the oracle table `H : Fin mm → Fin n` once fetched, and exports the instruments of the
memory, the query of the random oracle, which applies the standard oracle unitary
`oracleU mm n w H` of `Quantum/QROM/SemiClassicalOracle.lean` to the memory, and the classical
queries `E` of the package it imports, forwarded. At the first query of the oracle the table is
fetched by the classical query `tq`, decoded by `dec`. -/
@[reducible] def roQPkg (tq : E) (dec : O → Option (Fin mm → Fin n)) :
    QPkg (mm * n * w) (QIface.oneShot E O)
      (qroIface (mm * n * w) E O) where
  S := Option (Fin mm → Fin n)
  init := none
  regs := {memReg (mm * n * w)}
  regs_disjoint := Set.pairwise_singleton _ _
  oracle
    | .inl (.instU C) => fun s => .op ⟨memReg _, Set.mem_singleton _⟩ C fun u => .ret (u, s)
    | .inl (.instB C) => fun s => .op ⟨memReg _, Set.mem_singleton _⟩ C fun u => .ret (u, s)
    | .inl (.instF _ C) => fun s => .op ⟨memReg _, Set.mem_singleton _⟩ C fun u => .ret (u, s)
    | .inl .ro => fun s =>
      match s with
      | some H => .op ⟨memReg _, Set.mem_singleton _⟩ (CPComp.unitary (oracleU mm n w H))
          fun _ => .ret ((), some H)
      | none => .call tq fun o =>
        match dec o with
        | some H => .op ⟨memReg _, Set.mem_singleton _⟩ (CPComp.unitary (oracleU mm n w H))
            fun _ => .ret ((), some H)
        | none => .ret ((), none)
    | .inr e => fun s => .call e fun o => .ret (o, s)

variable {T : Type} (impl : QImpl (mm * n * w) T (QIface.oneShot E O)) (tq : E)
  (dec : O → Option (Fin mm → Fin n))

/-- **The semantics of the instruments of the random-oracle package**: the instrument on the
memory, with the states unchanged. -/
theorem roQPkg_sem_instU (C : CPComp (mm * n * w) Unit) (s : Option (Fin mm → Fin n)) (t : T) :
    ((roQPkg mm n w tq dec).sem impl (.inl (.instU C))).run (s, t) =
      (fun u => (u, (s, t))) <$> C := by
  rw [QPkg.sem_run]
  simp only [roQPkg, stRun_fun, run_op, run_ret, StateT.run_lift, StateT.run_map, bind_pure_comp,
    Functor.map_map]

/-- The semantics of an instrument with a `Bool` outcome of the random-oracle package. -/
theorem roQPkg_sem_instB (C : CPComp (mm * n * w) Bool) (s : Option (Fin mm → Fin n)) (t : T) :
    ((roQPkg mm n w tq dec).sem impl (.inl (.instB C))).run (s, t) =
      (fun u => (u, (s, t))) <$> C := by
  rw [QPkg.sem_run]
  simp only [roQPkg, stRun_fun, run_op, run_ret, StateT.run_lift, StateT.run_map, bind_pure_comp,
    Functor.map_map]

/-- The semantics of an instrument with a `Fin j` outcome of the random-oracle package. -/
theorem roQPkg_sem_instF (j : ℕ) (C : CPComp (mm * n * w) (Fin j))
    (s : Option (Fin mm → Fin n)) (t : T) :
    ((roQPkg mm n w tq dec).sem impl (.inl (.instF j C))).run (s, t) =
      (fun u => (u, (s, t))) <$> C := by
  rw [QPkg.sem_run]
  simp only [roQPkg, stRun_fun, run_op, run_ret, StateT.run_lift, StateT.run_map, bind_pure_comp,
    Functor.map_map]

/-- **The semantics of a query of the random oracle with the table fetched**: the standard
oracle unitary of the table. -/
theorem roQPkg_sem_ro_some (H : Fin mm → Fin n) (t : T) :
    ((roQPkg mm n w tq dec).sem impl (.inl .ro)).run (some H, t) =
      (fun u => (u, (some H, t))) <$> CPComp.unitary (oracleU mm n w H) := by
  rw [QPkg.sem_run]
  simp only [roQPkg, stRun_fun, run_op, run_ret, StateT.run_lift, StateT.run_map, bind_pure_comp,
    Functor.map_map]

/-- **The semantics of the first query of the random oracle**: the table is fetched by the
classical query `tq`, then the standard oracle unitary of the table is applied. -/
theorem roQPkg_sem_ro_none (t : T) :
    ((roQPkg mm n w tq dec).sem impl (.inl .ro)).run (none, t) =
      (impl tq).run t >>= fun p =>
        match dec p.1 with
        | some H => (fun u => (u, (some H, p.2))) <$> CPComp.unitary (oracleU mm n w H)
        | none => pure ((), (none, p.2)) := by
  rw [QPkg.sem_run]
  simp only [roQPkg, stRun_fun, run_call, StateT.run_bind, map_bind]
  refine congrArg _ (funext fun p => ?_)
  rcases dec p.1 with _ | H
  · simp only [run_ret, StateT.run_pure, map_pure]
  · simp only [run_op, run_ret, StateT.run_lift, StateT.run_map, bind_pure_comp,
      Functor.map_map]

/-- **The semantics of a forwarded classical query** of the random-oracle package. -/
theorem roQPkg_sem_inr (e : E) (s : Option (Fin mm → Fin n)) (t : T) :
    ((roQPkg mm n w tq dec).sem impl (.inr e)).run (s, t) =
      (fun p => (p.1, (s, p.2))) <$> (impl e).run t := by
  rw [QPkg.sem_run]
  simp only [roQPkg, stRun_fun, run_call, run_ret, StateT.run_map, bind_pure_comp,
    Functor.map_map]

end RO

/-! ## GameLang games with a quantum random oracle -/

section QROGen

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I) (mm n w : ℕ) [NeZero n]
  (tq : CvCall I) (dec : CvOut I → Option (Fin mm → Fin n))

/-- **A GameLang game with a quantum-accessible random oracle**: the quantum random-oracle
package `roQPkg`, whose table is fetched by the call `tq` of the game, linked with the embedded
GameLang game `G.toQGame`. -/
def qroGame (G : Game S I) :
    QPkg (mm * n * w) QIface.empty (qroIface (mm * n * w) (CvCall I) (CvOut I)) :=
  (roQPkg mm n w tq dec).link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)

variable {hon : Type} (Ad : QPkg (mm * n * w) (qroIface (mm * n * w) (CvCall I) (CvOut I))
  (QIface.main hon)) (hAP : RegsDisjoint Ad.regs (roQPkg mm n w tq dec).regs)

/-- **The semantics of a GameLang game with a quantum random oracle**: the game of an adversary
package against it is the game of the adversary linked with the random-oracle package against
the embedded GameLang game. -/
theorem qroGame_play (G : Game S I) (hA : RegsDisjoint Ad.regs (qroGame ρ enc mm n w tq dec G).regs)
    (x : hon) :
    (Ad.link (qroGame ρ enc mm n w tq dec G) hA).play x =
      ((Ad.link (roQPkg mm n w tq dec) hAP).link (G.toQGame ρ enc)
        (regsDisjoint_coinRegs_right _)).play x :=
  QPkg.play_link_assoc _ _ _ hAP (regsDisjoint_coinRegs_right _) (regsDisjoint_coinRegs_right _)
    hA x

include hAP in
/-- **`swap` in a GameLang game with a quantum random oracle.** A game and the game `swap p`
returns have the same game against every adversary package with quantum access to the random
oracle. -/
theorem qroGame_swap {G G' : Game S I} (p : Path) (h : swap p G = some G')
    (hA : RegsDisjoint Ad.regs (qroGame ρ enc mm n w tq dec G).regs)
    (hA' : RegsDisjoint Ad.regs (qroGame ρ enc mm n w tq dec G').regs) (x : hon) :
    (Ad.link (qroGame ρ enc mm n w tq dec G) hA).play x =
      (Ad.link (qroGame ρ enc mm n w tq dec G') hA').play x := by
  rw [qroGame_play ρ enc mm n w tq dec Ad hAP G hA, qroGame_play ρ enc mm n w tq dec Ad hAP G' hA']
  exact swap_quantum ρ enc p h _ x

include hAP in
/-- **Equal lowerings on an invariant in a GameLang game with a quantum random oracle**: the
quantum form of `Pkg.indist_mapBody_lower`, against every adversary package with quantum
access to the random oracle. -/
theorem qroGame_mapBody_lower (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι)
    (hA : RegsDisjoint Ad.regs (qroGame ρ enc mm n w tq dec G).regs)
    (hA' : RegsDisjoint Ad.regs (qroGame ρ enc mm n w tq dec (G.mapBody T)).regs) (x : hon) :
    (Ad.link (qroGame ρ enc mm n w tq dec G) hA).play x =
      (Ad.link (qroGame ρ enc mm n w tq dec (G.mapBody T)) hA').play x := by
  rw [qroGame_play ρ enc mm n w tq dec Ad hAP G hA,
    qroGame_play ρ enc mm n w tq dec Ad hAP _ hA']
  exact Pkg.toQGame_play_mapBody_lower ρ enc G T Inv h0 hkeep hlow _ x

end QROGen

/-! ## The FO KEM experiment as a GameLang game -/

/-- The uniform distribution on a nonempty finite type. -/
def unifPMF (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _))

section MemWrite

variable {S : CvSig}

/-- A write of one binding defines its variable at its indices and leaves the other arrays. -/
theorem arr_write_pair (m : Mem S) (ĩ w : List ℕ) (x y : Var) (v : Val S) :
    (m.write ĩ [(x, v)]).arr y w = if y = x ∧ w = ĩ then some v else m.arr y w := by
  simp only [Mem.write]
  by_cases hy : y = x <;> by_cases hw : w = ĩ <;> simp [hy, hw]

/-- The values of an appended list of terms are the appended values. -/
theorem evalList_append (e : ExpEnv S) (l l' : List (Exp S)) :
    Exp.evalList e (l ++ l') = Exp.evalList e l ++ Exp.evalList e l' := by
  simp only [Exp.evalList_eq_map, List.map_append]

/-- The run of a draw of a program of a game: the bind of the distribution (an unfolding
lemma of `OracleAdv.run` at the oracle of a game). -/
theorem run_noOracle_rand {α γ : Type} (p : PMF γ)
    (k : γ → OracleAdv (ImpSig.empty S).Q (ImpSig.empty S).A α) :
    OracleAdv.run (noOracle Unit) (.rand p k) () =
      p.bind fun v => OracleAdv.run (noOracle Unit) (k v) () :=
  rfl

/-- The run of a returned value of a program of a game (an unfolding lemma of `OracleAdv.run`
at the oracle of a game). -/
theorem run_noOracle_ret {α : Type} (x : α) :
    OracleAdv.run (noOracle Unit) (.ret x : OracleAdv (ImpSig.empty S).Q (ImpSig.empty S).A α) () =
      PMF.pure (x, ()) :=
  rfl

/-- The run of six draws followed by a returned value of a program of a game: six binds (an
unfolding lemma of `OracleAdv.run` at the oracle of a game). -/
theorem run_noOracle_rand6 {T₀ T₁ T₂ T₃ T₄ T₅ β : Type} (d₀ : PMF T₀) (d₁ : PMF T₁)
    (d₂ : PMF T₂) (d₃ : PMF T₃) (d₄ : PMF T₄) (d₅ : PMF T₅)
    (G : T₀ → T₁ → T₂ → T₃ → T₄ → T₅ → β) :
    OracleAdv.run (noOracle Unit) (.rand d₀ fun v₀ => .rand d₁ fun v₁ => .rand d₂ fun v₂ =>
        .rand d₃ fun v₃ => .rand d₄ fun v₄ => .rand d₅ fun v₅ => .ret (G v₀ v₁ v₂ v₃ v₄ v₅) :
        OracleAdv (ImpSig.empty S).Q (ImpSig.empty S).A β) () =
      d₀.bind fun v₀ => d₁.bind fun v₁ => d₂.bind fun v₂ => d₃.bind fun v₃ => d₄.bind fun v₄ =>
        d₅.bind fun v₅ => PMF.pure (G v₀ v₁ v₂ v₃ v₄ v₅, ()) :=
  rfl

/-- A write of no binding leaves the memory. -/
theorem write_nil (m : Mem S) (ĩ : List ℕ) : m.write ĩ [] = m :=
  rfl

end MemWrite

/-- The uniform distribution gives every element the weight `1 / card α`. -/
@[simp] theorem unifPMF_apply (α : Type) [Fintype α] [Nonempty α] (x : α) :
    unifPMF α x = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

/-- The type codes of the FO KEM game: the key pair, the rejection seed, the message, the key,
the two oracle tables, the public key, the ciphertext, the encoded ciphertext and key, the merged
table, Booleans and replication indices. -/
inductive FoTy : Type where
  | kp | z | msg | key | tg | tj | pk | ct | cin | cout | tbl | bool | idx
  deriving DecidableEq

/-- The carriers of the type codes of the FO KEM game. -/
@[reducible] def foCar (PK SK M C K Z : Type) (m₁ m₂ n c a : ℕ) : FoTy → Type
  | .kp => PK × SK
  | .z => Z
  | .msg => M
  | .key => K
  | .tg => Fin m₁ → Fin n
  | .tj => Fin m₂ → Fin n
  | .pk => PK
  | .ct => C
  | .cin => Fin c
  | .cout => Fin a
  | .tbl => Fin (m₁ + m₂) → Fin n
  | .bool => Bool
  | .idx => ℕ

/-- The function symbols of the FO KEM game: the public key, the challenge ciphertext, the
challenge key at a bit, the decapsulation answer and the merged oracle table, each read from the
values drawn at the first activation. -/
inductive FoFn : Type where
  | pk | chal | key (b : Bool) | dec | tbl
  deriving DecidableEq

/-- The oracles of the FO KEM game: the challenge, the decapsulation and the oracle table. -/
inductive FoOrc : Type where
  | chal | decaps | tbl
  deriving DecidableEq

section Sig

variable {m₁ m₂ n k c a : ℕ} {PK SK M C R K Hash Z : Type} [Fintype PK] [Fintype SK]
  [Fintype M] [Nonempty M] [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [Nonempty R]
  [DecidableEq C] (P : Scheme PK SK M C R) (hpk : PK → Hash) (eG : (M × Hash) ≃ Fin m₁)
  (eJ : (Z × C) ≃ Fin m₂) (eKR : (K × R) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a)
  [NeZero n]

local notation "FC" => foCar PK SK M C K Z m₁ m₂ n c a

omit [Fintype PK] [Fintype SK] [Fintype M] [Fintype Z] [Fintype K] [DecidableEq C] in
include P eC eKa in
/-- Every carrier of the FO KEM game is inhabited. -/
theorem foCar_nonempty (t : FoTy) : Nonempty (FC t) := by
  have hkp : Nonempty (PK × SK) := Nonempty.intro (PMF.support_nonempty P.keygen).some
  have hC : Nonempty C := Nonempty.intro (P.enc (Classical.choice hkp).1
    (Classical.arbitrary M) (Classical.arbitrary R))
  cases t
  · exact hkp
  · exact inferInstanceAs (Nonempty Z)
  · exact inferInstanceAs (Nonempty M)
  · exact inferInstanceAs (Nonempty K)
  · exact Nonempty.intro fun _ => 0
  · exact Nonempty.intro fun _ => 0
  · exact Nonempty.intro (Classical.choice hkp).1
  · exact hC
  · exact Nonempty.intro (eC (Classical.choice hC))
  · exact Nonempty.intro (eKa (Classical.arbitrary K))
  · exact Nonempty.intro fun _ => 0
  · exact Nonempty.intro false
  · exact Nonempty.intro (0 : ℕ)

/-- The default element of a carrier of the FO KEM game. -/
def foDefault (t : FoTy) : FC t := Classical.choice (foCar_nonempty P eC eKa t)

/-- A value of the FO KEM game read at the type code `t`: its carrier element when it has the
type code `t`, the default element otherwise. -/
def valAs (t : FoTy) (v : (t' : FoTy) × FC t') : FC t :=
  if h : v.1 = t then h ▸ v.2 else foDefault P eC eKa t

omit [Fintype PK] [Fintype SK] [Fintype M] [Fintype Z] [Fintype K] [DecidableEq C] in
/-- A value read at its own type code is its carrier element. -/
@[simp] theorem valAs_mk (t : FoTy) (x : FC t) : valAs P eC eKa t ⟨t, x⟩ = x := by
  simp [valAs]

/-- The default value of the FO KEM game, read from a missing entry of a list of values. -/
def foDflt : (t' : FoTy) × FC t' := ⟨.bool, false⟩

/-- The game input `((pk, sk), z, m*, K_fake, G, J)` of `KEMQuantumGame` read from the first
six values of a list. -/
def inpOf (vs : List ((t' : FoTy) × FC t')) : KEMInput PK SK Z M K m₁ m₂ n :=
  (valAs P eC eKa .kp (vs.getD 0 foDflt), valAs P eC eKa .z (vs.getD 1 foDflt),
    valAs P eC eKa .msg (vs.getD 2 foDflt), valAs P eC eKa .key (vs.getD 3 foDflt),
    valAs P eC eKa .tg (vs.getD 4 foDflt), valAs P eC eKa .tj (vs.getD 5 foDflt))

/-- The draws of the FO KEM game: the key pair under `keygen`, the seed, the message, the fake
key and the two oracle tables uniform. -/
def foDist (t : FoTy) : PMF (FC t) :=
  match t with
  | .kp => P.keygen
  | .z => unifPMF Z
  | .msg => unifPMF M
  | .key => unifPMF K
  | .tg => unifPMF (Fin m₁ → Fin n)
  | .tj => unifPMF (Fin m₂ → Fin n)
  | t => PMF.pure (foDefault P eC eKa t)

/-- The interpretation of the function symbols of the FO KEM game: the components of the FO
encapsulation and decapsulation of `KEMQuantumGame` at the input read from the arguments. -/
def foInterp (f : FoFn) (vs : List ((t' : FoTy) × FC t')) : (t' : FoTy) × FC t' :=
  match f with
  | .pk => ⟨.pk, (inpOf P eC eKa vs).1.1⟩
  | .chal => ⟨.ct, kemChal P hpk eG eKR (inpOf P eC eKa vs)⟩
  | .key bit => ⟨.key, (kemKey hpk eG eKR (inpOf P eC eKa vs) bit : K)⟩
  | .dec => ⟨.cout, kemDecaps P hpk eG eJ eKR eC eKa (inpOf P eC eKa vs)
      (valAs P eC eKa .cin (vs.getD 6 foDflt))⟩
  | .tbl => ⟨.tbl, kemOracle (inpOf P eC eKa vs)⟩

/-- **The signature of the FO KEM game.** -/
@[reducible] def foSig : CvSig where
  Ty := FoTy
  Car := FC
  decCar := fun _ => Classical.decEq _
  inhCar := fun t => Inhabited.mk (foDefault P eC eKa t)
  dist := foDist P eC eKa
  Fn := FoFn
  dom
    | .dec => [.kp, .z, .msg, .key, .tg, .tj, .cin]
    | _ => [.kp, .z, .msg, .key, .tg, .tj]
  cod
    | .pk => .pk
    | .chal => .ct
    | .key _ => .key
    | .dec => .cout
    | .tbl => .tbl
  interp := foInterp P hpk eG eJ eKR eC eKa
  boolTy := .bool
  ofBool := id
  idxTy := .idx
  ofIdx := id
  toIdx := id
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

end Sig

/-- The replication indices of the oracles of the FO KEM game: `k + 1` decapsulation
instances, one challenge and one table instance. -/
@[reducible] def FoOrc.Idx (k : ℕ) : FoOrc → Type
  | .decaps => Fin (k + 1)
  | _ => Unit

/-- The arguments of the oracles of the FO KEM game: the encoded ciphertext of a
decapsulation. -/
@[reducible] def FoOrc.Arg (c : ℕ) : FoOrc → Type
  | .decaps => Fin c
  | _ => Unit

/-- The results of the oracles of the FO KEM game: the public key, the challenge ciphertext and
the challenge key; the encoded key of a decapsulation; the merged oracle table. -/
@[reducible] def FoOrc.Res (PK C K : Type) (m₁ m₂ n a : ℕ) : FoOrc → Type
  | .chal => PK × C × K
  | .decaps => Fin a
  | .tbl => Fin (m₁ + m₂) → Fin n

/-- **The interface of the FO KEM game.** -/
@[reducible] def foI (PK C K : Type) (m₁ m₂ n k c a : ℕ) : CvIface where
  Orc := FoOrc
  Idx := FoOrc.Idx k
  fin
    | .chal => inferInstanceAs (Fintype Unit)
    | .decaps => inferInstanceAs (Fintype (Fin (k + 1)))
    | .tbl => inferInstanceAs (Fintype Unit)
  decOrc := inferInstance
  decIdx
    | .chal => inferInstanceAs (DecidableEq Unit)
    | .decaps => inferInstanceAs (DecidableEq (Fin (k + 1)))
    | .tbl => inferInstanceAs (DecidableEq Unit)
  Arg := FoOrc.Arg c
  Res := FoOrc.Res PK C K m₁ m₂ n a
  Ev := Empty
  decEv := inferInstance

section Game

variable {m₁ m₂ n : ℕ} (k : ℕ) {c a : ℕ} {PK SK M C R K Hash Z : Type} [Fintype PK] [Fintype SK]
  [Fintype M] [Nonempty M] [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [Nonempty R]
  [DecidableEq C] (P : Scheme PK SK M C R) (hpk : PK → Hash) (eG : (M × Hash) ≃ Fin m₁)
  (eJ : (Z × C) ≃ Fin m₂) (eKR : (K × R) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a)
  [NeZero n]

local notation "FI" => foI PK C K m₁ m₂ n k c a

local notation "FD" =>
  foDist (m₁ := m₁) (m₂ := m₂) (n := n) (c := c) (a := a) (Z := Z) P eC eKa

/-- **The encodings of the FO KEM game**: the decapsulation instance `j` at the index list
`[j]`, the encoded ciphertext as a value of type `cin`, and the results read from the returned
values. -/
def foEnc : ExportEnc (foSig P hpk eG eJ eKR eC eKa) FI where
  idx
    | .decaps, j => [j.val]
    | .chal, _ => []
    | .tbl, _ => []
  arg
    | .decaps, y => [⟨FoTy.cin, y⟩]
    | .chal, _ => []
    | .tbl, _ => []
  res
    | .chal, vs => ((valAs P eC eKa .pk (vs.getD 0 foDflt) : PK),
        (valAs P eC eKa .ct (vs.getD 1 foDflt) : C), (valAs P eC eKa .key (vs.getD 2 foDflt) : K))
    | .decaps, vs => (valAs P eC eKa .cout (vs.getD 0 foDflt) : Fin a)
    | .tbl, vs => (valAs P eC eKa .tbl (vs.getD 0 foDflt) : Fin (m₁ + m₂) → Fin n)
  ev e _ := e.elim

/-- The reads of the six values drawn at the first activation. -/
def foX : List (Exp (foSig P hpk eG eJ eKR eC eKa)) :=
  [.var 0 [], .var 1 [], .var 2 [], .var 3 [], .var 4 [], .var 5 []]

/-- The argument variables of the oracles of the FO KEM game: the variable `6` of type `cin`
for the decapsulation. -/
def foArgs : FoOrc → List (Var × FoTy)
  | .decaps => [(6, .cin)]
  | _ => []

/-- The returned terms of the oracles of the FO KEM game. -/
def foRet (b : Bool) : FoOrc → List (Exp (foSig P hpk eG eJ eKR eC eKa))
  | .chal => [.app FoFn.pk (foX P hpk eG eJ eKR eC eKa),
      .app FoFn.chal (foX P hpk eG eJ eKR eC eKa), .app (FoFn.key b) (foX P hpk eG eJ eKR eC eKa)]
  | .decaps => [.app FoFn.dec (foX P hpk eG eJ eKR eC eKa ++ [.var 6 [.idx 0]])]
  | .tbl => [.app FoFn.tbl (foX P hpk eG eJ eKR eC eKa)]

/-- The parameter valuation of the FO KEM game: `k + 1` decapsulation instances. -/
def foρ : ParamVal := fun _ => k + 1

/-- **The IND-CCA experiment of the FO KEM with bit `b` as a GameLang game.** The first
activation draws the key pair, the rejection seed, the challenge message, the fake key and the
two oracle tables; `chal()` returns the public key, the challenge ciphertext and the challenge
key at the bit `b`; `decaps[i](y)`, replicated, returns the decapsulation of `y` with the
challenge excluded; `tbl()` returns the merged oracle table. -/
def foGame (b : Bool) : Game (foSig P hpk eG eJ eKR eC eKa) FI where
  init := [(0, .kp), (1, .z), (2, .msg), (3, .key), (4, .tg), (5, .tj)]
  cells := []
  oracles := .par
    (.decl FoOrc.chal (foArgs .chal) (.ret (foRet P hpk eG eJ eKR eC eKa b .chal) 1))
    (.par
      (.repl 0 0
        (.decl FoOrc.decaps (foArgs .decaps) (.ret (foRet P hpk eG eJ eKR eC eKa b .decaps) 1)))
      (.decl FoOrc.tbl (foArgs .tbl) (.ret (foRet P hpk eG eJ eKR eC eKa b .tbl) 1)))
  sites := []

/-- The index environment of an instance of the FO KEM game: the replication index `0` bound
to `j` for the decapsulation instance `j`. -/
def foIdxEnv : (o : FoOrc) → FoOrc.Idx k o → IdxEnv
  | .decaps, j => [(0, j.val)]
  | .chal, _ => []
  | .tbl, _ => []

omit [Fintype PK] [Fintype SK] in
/-- **The instances of the FO KEM game**: while the initial oracle set is available at the empty
indices, the instance of each call is its declaration. -/
theorem foGame_inst? (b : Bool) (av : AvailMap) (hav : av none [] = some []) (o : FoOrc)
    (i : FoOrc.Idx k o) :
    (foGame k P hpk eG eJ eKR eC eKa b).inst? (foρ k) av o
        ((foEnc k P hpk eG eJ eKR eC eKa).idx o i) =
      some (foIdxEnv k o i, foArgs o, .ret (foRet P hpk eG eJ eKR eC eKa b o) 1) := by
  cases o
  · simp [Pkg.inst?, Pkg.siteList, foGame, foEnc, Pkg.oset?, OSet.inst?, hav, foIdxEnv]
  · simp [Pkg.inst?, Pkg.siteList, foGame, foEnc, Pkg.oset?, OSet.inst?, hav, foρ, foIdxEnv,
      i.isLt]
  · simp [Pkg.inst?, Pkg.siteList, foGame, foEnc, Pkg.oset?, OSet.inst?, hav, foIdxEnv]

/-- The distribution of the game input of `KEMQuantumGame`, with weight `kemSample`. -/
def kemPMF : PMF (KEMInput PK SK Z M K m₁ m₂ n) :=
  PMF.ofFintype (kemSample P) (kemSample_sum P eKR)

/-- The answers of the FO KEM experiment with bit `b` at the game input `i`. -/
def foAns (b : Bool) (i : KEMInput PK SK Z M K m₁ m₂ n) : (o : FoOrc) → FoOrc.Arg c o →
    FoOrc.Res PK C K m₁ m₂ n a o
  | .chal, _ => (i.1.1, kemChal P hpk eG eKR i, kemKey hpk eG eKR i b)
  | .decaps, y => kemDecaps P hpk eG eJ eKR eC eKa i y
  | .tbl, _ => kemOracle i

/-- **The reference context of the FO KEM experiment**: the game input is drawn from `kemPMF` at
the first activation, and every call is answered by `foAns`. -/
@[reducible] def foRef (b : Bool) : CvCtx FI Empty Empty where
  State := Option (KEMInput PK SK Z M K m₁ m₂ n)
  init := none
  avail _ _ _ := true
  body s o _ x :=
    match s with
    | some i => .ret (some i, .ret (foAns P hpk eG eJ eKR eC eKa b i o x), [])
    | none => .rand (kemPMF P eKR) fun i =>
        .ret (some i, .ret (foAns P hpk eG eJ eKR eC eKa b i o x), [])

omit [DecidableEq C] in
/-- **The game input is drawn component by component**: `kemPMF` is the product of the key
generation, the uniform seed, message and fake key, and the two uniform oracle tables. -/
theorem kemPMF_bind {β : Type} (f : KEMInput PK SK Z M K m₁ m₂ n → PMF β) :
    (kemPMF P eKR).bind f =
      P.keygen.bind fun kp => (unifPMF Z).bind fun z => (unifPMF M).bind fun msg =>
        (unifPMF K).bind fun kf => (unifPMF (Fin m₁ → Fin n)).bind fun g =>
          (unifPMF (Fin m₂ → Fin n)).bind fun j => f (kp, z, msg, kf, g, j) := by
  ext x
  simp only [PMF.bind_apply, tsum_fintype, kemPMF, PMF.ofFintype_apply, kemSample,
    unifPMF_apply, Fintype.sum_prod_type, Finset.mul_sum, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, mul_assoc]

/-- The game input held by a state of the denotation of the FO KEM game: none before the first
activation, then the input read from the six values drawn. -/
def foDecode (st : DenSt (foSig P hpk eG eJ eKR eC eKa)) :
    Option (KEMInput PK SK Z M K m₁ m₂ n) :=
  if st.started then
    some (inpOf P eC eKa (Exp.evalList (st.mem.env []) (foX P hpk eG eJ eKR eC eKa)))
  else none

variable (b : Bool)

/-- The configuration of the reference context at a configuration of the FO KEM game. -/
def foConf (cf : CvConf ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
      (foEnc k P hpk eG eJ eKR eC eKa)).skel) :
    CvConf (foRef k P hpk eG eJ eKR eC eKa b).skel :=
  ⟨foDecode P hpk eG eJ eKR eC eKa cf.st, cf.used, cf.log, cf.stopped⟩

/-- The memory after the writes of the arguments of a call of the FO KEM game. -/
def foArgMem (m : Mem (foSig P hpk eG eJ eKR eC eKa)) (o : FoOrc) (i : FoOrc.Idx k o)
    (x : FoOrc.Arg c o) : Mem (foSig P hpk eG eJ eKR eC eKa) :=
  m.write (foIdxEnv k o i).vals
    (((foArgs o).map Prod.fst).zip ((foEnc k P hpk eG eJ eKR eC eKa).arg o x))

omit [Fintype PK] [Fintype SK] in
/-- **A call of the FO KEM game after the first activation** writes its arguments and returns
the values of its returned terms. -/
theorem foBody_started (st : DenSt (foSig P hpk eG eJ eKR eC eKa))
    (hst : st.avail none [] = some []) (hs : st.started = true) (o : FoOrc)
    (i : FoOrc.Idx k o) (x : FoOrc.Arg c o) :
    ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k) (foEnc k P hpk eG eJ eKR eC eKa)).body
        st o i x =
      .ret (st.after (foIdxEnv k o i) (some 1) (foArgMem k P hpk eG eJ eKR eC eKa st.mem o i x),
        .ret ((foEnc k P hpk eG eJ eKR eC eKa).res o (Exp.evalList
          ((foArgMem k P hpk eG eJ eKR eC eKa st.mem o i x).env (foIdxEnv k o i))
          (foRet P hpk eG eJ eKR eC eKa b o))), []) := by
  simp only [Pkg.den]
  rw [foGame_inst? k P hpk eG eJ eKR eC eKa b st.avail hst o i]
  simp only [Pkg.callProg, hs]
  rfl

/-- The memory after the draws of the first activation of the FO KEM game, at the values of the
game input `inp`. -/
def foInitMem (m : Mem (foSig P hpk eG eJ eKR eC eKa)) (inp : KEMInput PK SK Z M K m₁ m₂ n) :
    Mem (foSig P hpk eG eJ eKR eC eKa) :=
  (((((m.write [] [(0, ⟨FoTy.kp, inp.1⟩)]).write [] [(1, ⟨FoTy.z, inp.2.1⟩)]).write []
    [(2, ⟨FoTy.msg, inp.2.2.1⟩)]).write [] [(3, ⟨FoTy.key, inp.2.2.2.1⟩)]).write []
    [(4, ⟨FoTy.tg, inp.2.2.2.2.1⟩)]).write [] [(5, ⟨FoTy.tj, inp.2.2.2.2.2⟩)]

omit [Fintype PK] [Fintype SK] in
/-- **The first activation of the FO KEM game** draws the six values of the game input, writes
them and the arguments, and returns the values of the returned terms. -/
theorem foBody_init (st : DenSt (foSig P hpk eG eJ eKR eC eKa))
    (hst : st.avail none [] = some []) (hs : st.started = false) (o : FoOrc)
    (i : FoOrc.Idx k o) (x : FoOrc.Arg c o) :
    ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k) (foEnc k P hpk eG eJ eKR eC eKa)).body
        st o i x =
      .rand (FD .kp) fun v₀ => .rand (FD .z) fun v₁ => .rand (FD .msg) fun v₂ =>
        .rand (FD .key) fun v₃ => .rand (FD .tg) fun v₄ => .rand (FD .tj) fun v₅ =>
        .ret (st.after (foIdxEnv k o i) (some 1) (foArgMem k P hpk eG eJ eKR eC eKa
            (foInitMem P hpk eG eJ eKR eC eKa st.mem (v₀, v₁, v₂, v₃, v₄, v₅)) o i x),
          .ret ((foEnc k P hpk eG eJ eKR eC eKa).res o (Exp.evalList
            ((foArgMem k P hpk eG eJ eKR eC eKa
              (foInitMem P hpk eG eJ eKR eC eKa st.mem (v₀, v₁, v₂, v₃, v₄, v₅)) o i x).env
              (foIdxEnv k o i))
            (foRet P hpk eG eJ eKR eC eKa b o))), []) := by
  simp only [Pkg.den]
  rw [foGame_inst? k P hpk eG eJ eKR eC eKa b st.avail hst o i]
  simp only [Pkg.callProg, hs, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The six values at the empty indices of the arrays `0` to `5` of a memory. -/
def foRead (m : Mem (foSig P hpk eG eJ eKR eC eKa)) : List (Val (foSig P hpk eG eJ eKR eC eKa)) :=
  [(m.arr 0 []).getD (foSig P hpk eG eJ eKR eC eKa).dfltVal,
    (m.arr 1 []).getD (foSig P hpk eG eJ eKR eC eKa).dfltVal,
    (m.arr 2 []).getD (foSig P hpk eG eJ eKR eC eKa).dfltVal,
    (m.arr 3 []).getD (foSig P hpk eG eJ eKR eC eKa).dfltVal,
    (m.arr 4 []).getD (foSig P hpk eG eJ eKR eC eKa).dfltVal,
    (m.arr 5 []).getD (foSig P hpk eG eJ eKR eC eKa).dfltVal]

/-- The game input as the six values of the FO KEM game. -/
def foVals (inp : KEMInput PK SK Z M K m₁ m₂ n) : List (Val (foSig P hpk eG eJ eKR eC eKa)) :=
  [⟨FoTy.kp, inp.1⟩, ⟨FoTy.z, inp.2.1⟩, ⟨FoTy.msg, inp.2.2.1⟩, ⟨FoTy.key, inp.2.2.2.1⟩,
    ⟨FoTy.tg, inp.2.2.2.2.1⟩, ⟨FoTy.tj, inp.2.2.2.2.2⟩]

omit [Fintype PK] [Fintype SK] in
/-- The reads of the six values evaluate to the values at the empty indices (an unfolding lemma
of `Exp.evalList` at `foX`). -/
theorem foX_eval (m : Mem (foSig P hpk eG eJ eKR eC eKa)) (ι : IdxEnv) :
    Exp.evalList (m.env ι) (foX P hpk eG eJ eKR eC eKa) = foRead P hpk eG eJ eKR eC eKa m :=
  rfl

omit [Fintype PK] [Fintype SK] in
/-- The game input is read back from its six values (an unfolding lemma of `inpOf` at
`foVals`). -/
theorem inpOf_foVals (inp : KEMInput PK SK Z M K m₁ m₂ n) :
    inpOf P eC eKa (foVals P hpk eG eJ eKR eC eKa inp) = inp :=
  rfl

omit [Fintype PK] [Fintype SK] in
/-- The writes of the arguments of a call leave the six values. -/
theorem foRead_argMem (m : Mem (foSig P hpk eG eJ eKR eC eKa)) (o : FoOrc)
    (i : FoOrc.Idx k o) (x : FoOrc.Arg c o) :
    foRead P hpk eG eJ eKR eC eKa (foArgMem k P hpk eG eJ eKR eC eKa m o i x) =
      foRead P hpk eG eJ eKR eC eKa m := by
  cases o <;> simp [foRead, foArgMem, foEnc, foArgs, foIdxEnv, arr_write_pair, write_nil]

omit [Fintype PK] [Fintype SK] in
/-- The draws of the first activation are the six values. -/
theorem foRead_initMem (m : Mem (foSig P hpk eG eJ eKR eC eKa))
    (inp : KEMInput PK SK Z M K m₁ m₂ n) :
    foRead P hpk eG eJ eKR eC eKa (foInitMem P hpk eG eJ eKR eC eKa m inp) =
      foVals P hpk eG eJ eKR eC eKa inp := by
  simp [foRead, foInitMem, arr_write_pair, foVals]

omit [Fintype PK] [Fintype SK] in
/-- **The results of the FO KEM game are the answers of the experiment** at the game input read
from the memory. -/
theorem foRes_eval (m : Mem (foSig P hpk eG eJ eKR eC eKa)) (o : FoOrc) (i : FoOrc.Idx k o)
    (x : FoOrc.Arg c o) :
    (foEnc k P hpk eG eJ eKR eC eKa).res o (Exp.evalList
        ((foArgMem k P hpk eG eJ eKR eC eKa m o i x).env (foIdxEnv k o i))
        (foRet P hpk eG eJ eKR eC eKa b o)) =
      foAns P hpk eG eJ eKR eC eKa b (inpOf P eC eKa (foRead P hpk eG eJ eKR eC eKa m)) o x := by
  have h := foRead_argMem k P hpk eG eJ eKR eC eKa m o i x
  cases o
  · simp only [foRet, Exp.evalList, Exp.eval, foX_eval, h]
    rfl
  · simp only [foRet, Exp.evalList, Exp.eval, evalList_append, foX_eval, h]
    simp [foArgMem, foEnc, foArgs, foIdxEnv, arr_write_pair, Mem.env,
      IdxEnv.get, IdxEnv.vals]
    rfl
  · simp only [foRet, Exp.evalList, Exp.eval, foX_eval, h]
    rfl

/-- **The bodies of the FO KEM game are those of the reference context**: at a state whose
initial oracle set is available at the empty indices, the probability mass function of the
body of each instance, with the state decoded, is that of the reference context. -/
theorem foBody_run (st : DenSt (foSig P hpk eG eJ eKR eC eKa))
    (hst : st.avail none [] = some []) (o : FoOrc) (i : FoOrc.Idx k o) (x : FoOrc.Arg c o) :
    (OracleAdv.run (noOracle Unit) (((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
        (foEnc k P hpk eG eJ eKR eC eKa)).body st o i x) ()).map
        (fun y => (foDecode P hpk eG eJ eKR eC eKa y.1.1, y.1.2)) =
      (OracleAdv.run (noOracle Unit)
        ((foRef k P hpk eG eJ eKR eC eKa b).body (foDecode P hpk eG eJ eKR eC eKa st) o i x)
        ()).map Prod.fst := by
  cases hs : st.started
  · rw [foBody_init k P hpk eG eJ eKR eC eKa b st hst hs]
    rw [show foDecode P hpk eG eJ eKR eC eKa st = none by simp [foDecode, hs], run_noOracle_rand6]
    change _ = PMF.map Prod.fst ((kemPMF P eKR).bind fun inp =>
      PMF.pure ((some inp, CvRet.ret (foAns P hpk eG eJ eKR eC eKa b inp o x), []), ()))
    simp only [PMF.map_bind, PMF.pure_map, kemPMF_bind, foDecode, DenSt.after, ite_true,
      foX_eval, foRead_argMem, foRead_initMem, inpOf_foVals, foRes_eval]
    rfl
  · rw [foBody_started k P hpk eG eJ eKR eC eKa b st hst hs]
    erw [run_noOracle_ret]
    simp only [foRef, OracleAdv.run_ret, PMF.pure_map, foDecode, hs, DenSt.after, ite_true,
      foX_eval, foRead_argMem, foRes_eval]

omit [Fintype PK] [Fintype SK] in
/-- **Every instance of the FO KEM game is available** while the initial oracle set is available
at the empty indices. -/
theorem foGame_avail (st : DenSt (foSig P hpk eG eJ eKR eC eKa))
    (hst : st.avail none [] = some []) (o : FoOrc) (i : FoOrc.Idx k o) :
    ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k) (foEnc k P hpk eG eJ eKR eC eKa)).avail
      st o i = true := by
  change ((foGame k P hpk eG eJ eKR eC eKa b).inst? (foρ k) st.avail o
      ((foEnc k P hpk eG eJ eKR eC eKa).idx o i)).isSome = true
  rw [foGame_inst? k P hpk eG eJ eKR eC eKa b st.avail hst o i]
  rfl

omit [Fintype PK] [Fintype SK] in
/-- **Every call of the FO KEM game passes its argument check** while the initial oracle set is
available at the empty indices. -/
theorem foGame_acc (st : DenSt (foSig P hpk eG eJ eKR eC eKa))
    (hst : st.avail none [] = some []) (o : FoOrc) (i : FoOrc.Idx k o) (x : FoOrc.Arg c o) :
    ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k) (foEnc k P hpk eG eJ eKR eC eKa)).acc
      st o i x = true := by
  change (foGame k P hpk eG eJ eKR eC eKa b).guardOk (foρ k) st.mem st.avail o
      ((foEnc k P hpk eG eJ eKR eC eKa).idx o i) ((foEnc k P hpk eG eJ eKR eC eKa).arg o x) = true
  cases o
  · simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, foGame, foEnc, Pkg.oset?, OSet.guard?, hst,
      Mem.guardHolds]
  · simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, foGame, foEnc, Pkg.oset?, OSet.guard?, hst,
      Mem.guardHolds, foρ, i.isLt]
  · simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, foGame, foEnc, Pkg.oset?, OSet.guard?, hst,
      Mem.guardHolds]

end Game

section Keep

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The initial oracle set stays available at the empty indices**: the calls of a game keep
the availability of the initial oracle set at the empty index list. -/
theorem Pkg.initAvailNil_keep (G : Game S I) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (x : I.Arg o) (r : DenSt S × CvRet (I.Res o) × List I.Ev)
    (hst : st.avail none [] = some []) (hr : ((G.den ρ enc).body st o i x).Returns r) :
    r.1.avail none [] = some [] := by
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hst
  · obtain ⟨⟨out, s'⟩, -, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    rcases hs : out.2 with _ | s0 <;> simp_all [DenSt.after]

end Keep

section Transfer

variable {m₁ m₂ n : ℕ} (k : ℕ) {c a : ℕ} {PK SK M C R K Hash Z : Type} [Fintype PK] [Fintype SK]
  [Fintype M] [Nonempty M] [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [Nonempty R]
  [DecidableEq C] (P : Scheme PK SK M C R) (hpk : PK → Hash) (eG : (M × Hash) ≃ Fin m₁)
  (eJ : (Z × C) ≃ Fin m₂) (eKR : (K × R) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a)
  [NeZero n] (b : Bool)

local notation "FI" => foI PK C K m₁ m₂ n k c a

/-- **The steps of the FO KEM game are those of the reference context**: at a configuration
whose initial oracle set is available at the empty indices, the probability mass function of a
step, with the configuration mapped by `foConf`, is that of the reference context. -/
theorem foGame_step_run (cf : CvConf ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
      (foEnc k P hpk eG eJ eKR eC eKa)).skel) (e : CvCall FI)
    (hcf : cf.st.avail none [] = some []) :
    (OracleAdv.run (noOracle Unit) ((foRef k P hpk eG eJ eKR eC eKa b).prot.step
        (foConf k P hpk eG eJ eKR eC eKa b cf) e) ()).map Prod.fst =
      (OracleAdv.run (noOracle Unit) (((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
        (foEnc k P hpk eG eJ eKR eC eKa)).prot.step cf e) ()).map
        fun x => (foConf k P hpk eG eJ eKR eC eKa b x.1.1, x.1.2) := by
  have hb : (foRef k P hpk eG eJ eKR eC eKa b).skel.blocked
      (foConf k P hpk eG eJ eKR eC eKa b cf) e =
      ((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
        (foEnc k P hpk eG eJ eKR eC eKa)).skel.blocked cf e := by
    change (cf.stopped || cf.used e.1 e.2.1 || !true || !true) =
      (cf.stopped || cf.used e.1 e.2.1 || !((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
        (foEnc k P hpk eG eJ eKR eC eKa)).avail cf.st e.1 e.2.1 ||
        !((foGame k P hpk eG eJ eKR eC eKa b).den (foρ k)
          (foEnc k P hpk eG eJ eKR eC eKa)).acc cf.st e.1 e.2.1 e.2.2)
    rw [foGame_avail k P hpk eG eJ eKR eC eKa b cf.st hcf,
      foGame_acc k P hpk eG eJ eKR eC eKa b cf.st hcf]
  unfold CvCtx.prot
  dsimp only
  rw [hb]
  split
  · erw [OracleAdv.run_ret, OracleAdv.run_ret]
    simp only [PMF.pure_map]
  · erw [run_bind_ret, run_bind_ret]
    rw [PMF.map_comp, PMF.map_comp]
    have hd := foBody_run k P hpk eG eJ eKR eC eKa b cf.st hcf e.1 e.2.1 e.2.2
    have hk := congrArg (PMF.map fun z =>
      (foRef k P hpk eG eJ eKR eC eKa b).skel.ans (foConf k P hpk eG eJ eKR eC eKa b cf) e z) hd
    rw [PMF.map_comp, PMF.map_comp] at hk
    exact hk.symm

/-- **The FO KEM game against quantum adversaries is its reference context**: every quantum
adversary package has the same game against the embedded FO KEM game and against the embedded
protocol of the reference context. -/
theorem foGame_play_eq_ref {D : ℕ} {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall FI) (CvOut FI)) (QIface.main hon)) (x : hon) :
    (Ad.link ((foGame k P hpk eG eJ eKR eC eKa b).toQGame (foρ k)
        (foEnc k P hpk eG eJ eKR eC eKa)) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link (protQPkg (foRef k P hpk eG eJ eKR eC eKa b).prot QIface.empty
        fun q => isEmptyElim q) (regsDisjoint_coinRegs_right _)).play x :=
  protQPkg_play_eq_of_run_on _ _ (foConf k P hpk eG eJ eKR eC eKa b)
    (fun cf => cf.st.avail none [] = some []) rfl rfl
    (fun cf e r hcf hr => prot_returns_keep (foρ k) (foEnc k P hpk eG eJ eKR eC eKa) _
      (fun st => st.avail none [] = some [])
      (fun st o i x r hst hr => Pkg.initAvailNil_keep (foρ k) _ _ st o i x r hst hr) cf e r hcf hr)
    (noOracle Unit) (fun cf e hcf => foGame_step_run k P hpk eG eJ eKR eC eKa b cf e hcf) _ Ad x

/-- The embedded protocol of the reference context of the FO KEM experiment. -/
abbrev foRefQ (D : ℕ) : QPkg D QIface.empty (QIface.oneShot (CvCall FI) (CvOut FI)) :=
  protQPkg (foRef k P hpk eG eJ eKR eC eKa b).prot QIface.empty fun q => isEmptyElim q

omit [NeZero n] in
/-- **The quantum semantics of the reference context** is the classical lift of its steps. -/
theorem foRefQ_sem_run {D : ℕ} (e : CvCall FI)
    (cf : CvConf (foRef k P hpk eG eJ eKR eC eKa b).skel) :
    ((foRefQ k P hpk eG eJ eKR eC eKa b D).sem emptyImpl e).run (cf, ()) =
      (fun x => (x.2, (x.1, ()))) <$> pmfLift ((OracleAdv.run (noOracle Unit)
        ((foRef k P hpk eG eJ eKR eC eKa b).prot.step cf e) ()).map Prod.fst) := by
  erw [protQPkg_sem_run, interpAdv_of_isEmpty _ _ (noOracle Unit) ()]
  simp only [liftStHom_app, pmfHom_app, StateT.run_lift, bind_pure_comp, Functor.map_map]

omit [NeZero n] in
/-- **A call of the reference context after the first activation** is answered by `foAns` at
the game input of the state, when the instance is unused and the game has not aborted. -/
theorem foRef_step_some (cf : CvConf (foRef k P hpk eG eJ eKR eC eKa b).skel)
    (inp : KEMInput PK SK Z M K m₁ m₂ n) (hst : cf.st = some inp) (hstop : cf.stopped = false)
    (e : CvCall FI) (hu : cf.used e.1 e.2.1 = false) :
    (OracleAdv.run (noOracle Unit) ((foRef k P hpk eG eJ eKR eC eKa b).prot.step cf e) ()).map
        Prod.fst =
      PMF.pure ((foRef k P hpk eG eJ eKR eC eKa b).skel.ans cf e
        (some inp, .ret (foAns P hpk eG eJ eKR eC eKa b inp e.1 e.2.2), [])) := by
  have hb : (foRef k P hpk eG eJ eKR eC eKa b).skel.blocked cf e = false := by
    simp [CvGame.blocked, hstop, hu]
  simp only [CvCtx.prot, hb, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret]
  simp only [foRef, hst, OracleAdv.run_ret, PMF.pure_map]

omit [NeZero n] in
/-- **The first call of the reference context** draws the game input from `kemPMF`. -/
theorem foRef_step_init (e : CvCall FI) :
    (OracleAdv.run (noOracle Unit) ((foRef k P hpk eG eJ eKR eC eKa b).prot.step
        (foRef k P hpk eG eJ eKR eC eKa b).prot.init e) ()).map Prod.fst =
      (kemPMF P eKR).bind fun inp => PMF.pure ((foRef k P hpk eG eJ eKR eC eKa b).skel.ans
        (foRef k P hpk eG eJ eKR eC eKa b).prot.init e
        (some inp, .ret (foAns P hpk eG eJ eKR eC eKa b inp e.1 e.2.2), [])) := by
  rw [show (foRef k P hpk eG eJ eKR eC eKa b).prot.step (foRef k P hpk eG eJ eKR eC eKa b).prot.init
      e = .rand (kemPMF P eKR) fun inp => .ret ((foRef k P hpk eG eJ eKR eC eKa b).skel.ans
        (foRef k P hpk eG eJ eKR eC eKa b).prot.init e
        (some inp, .ret (foAns P hpk eG eJ eKR eC eKa b inp e.1 e.2.2), [])) from rfl]
  simp only [OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]

end Transfer

/-! ## The multi-round run as completely positive instruments -/

/-- The projective measurement of a decapsulation round, as measurement operators. -/
def roundMeas {d c a : ℕ} (Rd : ClassicalRound d c a) :
    Measurement.MeasurementOps d (Fin c) where
  op := Rd.P
  completeness := by simp only [Rd.P_conjTranspose, Rd.P_mul_self, Rd.P_sum]

/-- The final measurement of a multi-round adversary, as a completely positive instrument. -/
def finalCP {m n w q k c a : ℕ} (B : QAdvMR m n w q k c a) : CPComp (m * n * w) Bool :=
  CPComp.mk' B.measure (measProj_branch_isCPMap _ _ _)

section Chain

open scoped Matrix

variable {m n w q c a : ℕ} [NeZero n]

/-- `U₀ ; O_H ; U₁ ; … ; O_H ; U_q₀` as a completely positive instrument. -/
def chainCP (H : Fin m → Fin n) :
    (q₀ : ℕ) → (Fin (q₀ + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ) →
      CPComp (m * n * w) Unit
  | 0, U => CPComp.unitary (U 0)
  | q₀ + 1, U => CPComp.unitary (U 0) >>= fun _ =>
      CPComp.unitary (oracleU m n w H) >>= fun _ => chainCP H q₀ (Fin.tail U)

/-- The instrument of `chainCP` is `oracleChain` with the standard oracle. -/
theorem toQComp_chainCP (H : Fin m → Fin n) :
    ∀ (q₀ : ℕ) (U : Fin (q₀ + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ),
      (chainCP H q₀ U).toQComp = oracleChain (oracleQ m n w H) q₀ U
  | 0, U => CPComp.toQComp_unitary _
  | q₀ + 1, U => by
    simp only [chainCP, CPComp.toQComp_bind, CPComp.toQComp_unitary, toQComp_chainCP H q₀]
    rfl

/-- A decapsulation round with the classical function `f`, as a completely positive
instrument: the projective measurement, then the answer unitary. -/
def roundCP (Rd : ClassicalRound (m * n * w) c a) (f : Fin c → Fin a) :
    CPComp (m * n * w) Unit :=
  CPComp.measureOps (roundMeas Rd) >>= fun y => CPComp.unitary (Rd.ans (f y))

omit [NeZero n] in
/-- The instrument of `roundCP` is `roundU`. -/
theorem toQComp_roundCP (Rd : ClassicalRound (m * n * w) c a) (f : Fin c → Fin a) :
    (roundCP Rd f).toQComp = roundU Rd f := by
  refine QComp.ext fun u => LinearMap.ext fun ρ => ?_
  rw [roundCP, CPComp.toQComp_bind]
  erw [qbind_branch_apply]
  rw [roundU_branch, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [CPComp.toQComp_unitary, CPComp.toQComp_measureOps]
  change _ * (Rd.P y * ρ * (Rd.P y)ᴴ) * _ = _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The segments and rounds of a multi-round adversary as a completely positive instrument. -/
def mrCP (H : Fin m → Fin n) (f : Fin c → Fin a) : (kk q₀ : ℕ) →
    (Fin (q₀ + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ) →
    (Fin kk → Fin (q + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ) →
    (Fin kk → ClassicalRound (m * n * w) c a) → CPComp (m * n * w) Unit
  | 0, q₀, head, _, _ => chainCP H q₀ head
  | kk + 1, q₀, head, tail, Rs => chainCP H q₀ head >>= fun _ => roundCP (Rs 0) f >>= fun _ =>
      mrCP H f kk q (tail 0) (Fin.tail tail) (Fin.tail Rs)

/-- The instrument of `mrCP` is `mrChain` with the standard oracle. -/
theorem toQComp_mrCP (H : Fin m → Fin n) (f : Fin c → Fin a) :
    ∀ (kk q₀ : ℕ) (head : Fin (q₀ + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ)
      (tail : Fin kk → Fin (q + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ)
      (Rs : Fin kk → ClassicalRound (m * n * w) c a),
      (mrCP H f kk q₀ head tail Rs).toQComp = mrChain (oracleQ m n w H) f kk q₀ head tail Rs
  | 0, q₀, head, _, _ => toQComp_chainCP H q₀ head
  | kk + 1, q₀, head, tail, Rs => by
    simp only [mrCP, CPComp.toQComp_bind, toQComp_chainCP, toQComp_roundCP, toQComp_mrCP H f kk]
    rfl

/-- **The multi-round run is the bind of `mrCP` and the final measurement.** -/
theorem cpRunMR_eq {k : ℕ} (B : QAdvMR m n w q k c a) (H : Fin m → Fin n) (f : Fin c → Fin a) :
    cpRunMR B H f = mrCP H f k q (B.seg 0) (Fin.tail B.seg) B.rounds >>= fun _ => finalCP B :=
  CPComp.ext (by
    rw [toQComp_cpRunMR, CPComp.toQComp_bind, toQComp_mrCP]
    simp only [finalCP]
    rfl)

end Chain

/-! ## The quantum IND-CCA adversary as a quantum package -/

section Adversary

variable {m₁ m₂ n w q k c a : ℕ} {PK SK M C R K Hash Z : Type}

local notation "FI" => foI PK C K m₁ m₂ n k c a

local notation "DD" => (m₁ + m₂) * n * (2 * w)

/-- The interface of the adversary of the FO KEM game: the quantum memory with the random
oracle, and the classical oracles of the FO KEM game. -/
abbrev foAdvIface (PK C K : Type) (m₁ m₂ n w k c a : ℕ) : QIface :=
  qroIface ((m₁ + m₂) * n * (2 * w)) (CvCall (foI PK C K m₁ m₂ n k c a))
    (CvOut (foI PK C K m₁ m₂ n k c a))

local notation "AJ" => foAdvIface PK C K m₁ m₂ n w k c a

/-- The challenge call of the FO KEM game. -/
def chalCall : CvCall FI := ⟨FoOrc.chal, (), ()⟩

/-- The table call of the FO KEM game. -/
def tblCall : CvCall FI := ⟨FoOrc.tbl, (), ()⟩

/-- The decapsulation call of the FO KEM game at the instance `j` on the encoded ciphertext
`y`. -/
def decCall (j : ℕ) (y : Fin c) : CvCall FI := ⟨FoOrc.decaps, Fin.ofNat (k + 1) j, y⟩

/-- The challenge read from an answer of the FO KEM game. -/
def decChal : CvOut FI → Option (PK × C × K)
  | (some ⟨FoOrc.chal, CvRet.ret r⟩, _) => some r
  | _ => none

/-- The oracle table read from an answer of the FO KEM game. -/
def decTbl : CvOut FI → Option (Fin (m₁ + m₂) → Fin n)
  | (some ⟨FoOrc.tbl, CvRet.ret H⟩, _) => some H
  | _ => none

/-- The encoded key read from an answer of the FO KEM game, a fixed key otherwise. -/
def decDec [Nonempty K] (eKa : K ≃ Fin a) : CvOut FI → Fin a
  | (some ⟨FoOrc.decaps, CvRet.ret v⟩, _) => v
  | _ => eKa (Classical.arbitrary K)

/-- A segment of the adversary: its unitaries, each but the last followed by a query of the
random oracle. -/
def segProg : (q₀ : ℕ) → (Fin (q₀ + 1) → Matrix.unitaryGroup (Fin DD) ℂ) →
    QProg DD (∅ : Set (QReg DD)) AJ Unit
  | 0, U => .call (.inl (.instU (CPComp.unitary (U 0)))) fun _ => .ret ()
  | q₀ + 1, U => .call (.inl (.instU (CPComp.unitary (U 0)))) fun _ =>
      .call (.inl .ro) fun _ => segProg q₀ (Fin.tail U)

/-- A decapsulation round of the adversary at the instance `j`: measure the ciphertext, query
the decapsulation oracle, and apply the answer unitary. -/
def roundProg [Nonempty K] (eKa : K ≃ Fin a) (j : ℕ) (Rd : ClassicalRound DD c a) :
    QProg DD (∅ : Set (QReg DD)) AJ Unit :=
  .call (.inl (.instF c (CPComp.measureOps (roundMeas Rd)))) fun y =>
    .call (.inr (decCall (k := k) (m₁ := m₁) (m₂ := m₂) (n := n) (PK := PK) (C := C) (K := K) j y))
      fun o => .call (.inl (.instU (CPComp.unitary (Rd.ans (decDec eKa o))))) fun _ => .ret ()

/-- The segments and rounds of a multi-round adversary, the rounds at the instances from
`j` on. -/
def mrProg [Nonempty K] (eKa : K ≃ Fin a) : (kk q₀ j : ℕ) →
    (Fin (q₀ + 1) → Matrix.unitaryGroup (Fin DD) ℂ) →
    (Fin kk → Fin (q + 1) → Matrix.unitaryGroup (Fin DD) ℂ) →
    (Fin kk → ClassicalRound DD c a) → QProg DD (∅ : Set (QReg DD)) AJ Unit
  | 0, q₀, _, head, _, _ => segProg q₀ head
  | kk + 1, q₀, j, head, tail, Rs => segProg q₀ head >>= fun _ =>
      roundProg (k := k) eKa j (Rs 0) >>= fun _ =>
        mrProg eKa kk q (j + 1) (tail 0) (Fin.tail tail) (Fin.tail Rs)

/-- **The program of a quantum IND-CCA adversary against the FO KEM game**: ask the
challenge, prepare the initial state of the adversary at the challenge, run its segments and
decapsulation rounds, and measure its output bit. -/
def advProg [Nonempty K] (eKa : K ≃ Fin a) (A : KEMQAdv m₁ m₂ n w q k c a PK C K) :
    QProg DD (∅ : Set (QReg DD)) AJ Bool :=
  .call (.inr chalCall) fun o =>
    match decChal o with
    | none => .ret false
    | some (pk, cs, key) =>
      .call (.inl (.instU (CPComp.prep (A.run pk cs key).init))) fun _ =>
        mrProg (q := q) eKa k q 0 ((A.run pk cs key).seg 0) (Fin.tail (A.run pk cs key).seg)
            (A.run pk cs key).rounds >>= fun _ =>
          .call (.inl (.instB (finalCP (A.run pk cs key)))) .ret

/-- **A quantum IND-CCA adversary against the FO KEM game as a quantum package**: it owns no
register, and its game runs `advProg`, whose instruments act on the quantum memory of the random
oracle package. -/
def kemAdvQPkg [Nonempty K] (eKa : K ≃ Fin a) (A : KEMQAdv m₁ m₂ n w q k c a PK C K) :
    QPkg DD AJ (QIface.main Unit) where
  S := Unit
  init := ()
  regs := ∅
  regs_disjoint := Set.pairwise_empty _
  oracle _ := fun s => (fun r => (r, s)) <$> advProg eKa A

end Adversary

section QROGame

variable {m₁ m₂ n w k c a : ℕ} {PK SK M C R K Hash Z : Type} [Fintype PK] [Fintype SK]
  [Fintype M] [Nonempty M] [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [Nonempty R]
  [DecidableEq C] (P : Scheme PK SK M C R) (hpk : PK → Hash) (eG : (M × Hash) ≃ Fin m₁)
  (eJ : (Z × C) ≃ Fin m₂) (eKR : (K × R) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a)
  [NeZero n] (b : Bool)

/-- **The QROM IND-CCA game of the FO KEM with bit `b`**: the quantum random-oracle package on
the memory `Fin ((m₁ + m₂) * n * (2 * w))`, linked with the embedded GameLang FO KEM game, whose
table query provides the oracle table. -/
def foQROGame :
    QPkg ((m₁ + m₂) * n * (2 * w)) QIface.empty (foAdvIface PK C K m₁ m₂ n w k c a) :=
  qroGame (foρ k) (foEnc k P hpk eG eJ eKR eC eKa) (m₁ + m₂) n (2 * w)
    (tblCall (k := k) (c := c) (a := a) (PK := PK) (C := C) (K := K)) decTbl
    (foGame k P hpk eG eJ eKR eC eKa b)

end QROGame

/-! ## The run of the adversary against the random oracle and the reference context -/

section Run

variable {m₁ m₂ n w q k c a : ℕ} {PK SK M C R K Hash Z : Type} [Fintype PK] [Fintype SK]
  [Fintype M] [Nonempty M] [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [Nonempty R]
  [DecidableEq C] (P : Scheme PK SK M C R) (hpk : PK → Hash) (eG : (M × Hash) ≃ Fin m₁)
  (eJ : (Z × C) ≃ Fin m₂) (eKR : (K × R) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a)
  [NeZero n] (b : Bool)

/-- The states of the random-oracle package over the reference context. -/
abbrev RunSt (PK SK M C R K Hash Z : Type) [Fintype PK] [Fintype SK] [Fintype M] [Nonempty M]
    [Fintype Z] [Nonempty Z] [Fintype K] [Nonempty K] [Nonempty R] [DecidableEq C]
    (P : Scheme PK SK M C R) (hpk : PK → Hash) (eG : (M × Hash) ≃ Fin m₁)
    (eJ : (Z × C) ≃ Fin m₂) (eKR : (K × R) ≃ Fin n) (eC : C ≃ Fin c) (eKa : K ≃ Fin a)
    (k : ℕ) (b : Bool) : Type :=
  Option (Fin (m₁ + m₂) → Fin n) × (CvConf (foRef k P hpk eG eJ eKR eC eKa b).skel × Unit)

/-- The implementation of the interface of the adversary by the random-oracle package over
the reference context. -/
abbrev runImpl (w k : ℕ) :
    QImpl ((m₁ + m₂) * n * (2 * w)) (RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b)
      (foAdvIface PK C K m₁ m₂ n w k c a) :=
  (roQPkg (m₁ + m₂) n (2 * w) (tblCall (k := k) (c := c) (a := a) (PK := PK) (C := C) (K := K))
    decTbl).sem ((foRefQ k P hpk eG eJ eKR eC eKa b _).sem emptyImpl)

local notation "AJq" => foAdvIface PK C K m₁ m₂ n w k c a

local notation "RSq" => RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b

local notation "TBq" =>
  tblCall (m₁ := m₁) (m₂ := m₂) (n := n) (k := k) (c := c) (a := a) (PK := PK) (C := C) (K := K)

local notation "DTq" =>
  decTbl (m₁ := m₁) (m₂ := m₂) (n := n) (k := k) (c := c) (a := a) (PK := PK) (C := C) (K := K)

local notation "CHq" =>
  chalCall (m₁ := m₁) (m₂ := m₂) (n := n) (k := k) (c := c) (a := a) (PK := PK) (C := C) (K := K)

/-- The invariant of the run of the adversary from the decapsulation instance `j` on: the game
input is drawn and is `inp`, the game has not aborted, the table instance is unused until the
table is fetched, a fetched table is the merged oracle of `inp`, and the decapsulation instances
from `j` on are unused. -/
def RunInv (k : ℕ) (inp : KEMInput PK SK Z M K m₁ m₂ n) (j : ℕ)
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b) : Prop :=
  s.2.1.st = some inp ∧ s.2.1.stopped = false ∧ (s.1 = none → s.2.1.used FoOrc.tbl () = false) ∧
    (∀ H, s.1 = some H → H = kemOracle inp) ∧
    ∀ j' : Fin (k + 1), j ≤ j'.val → s.2.1.used FoOrc.decaps j' = false

/-- **A query of the random oracle in the run** applies the standard oracle unitary of the merged
oracle of the game input, and keeps the invariant. -/
theorem runImpl_ro (inp : KEMInput PK SK Z M K m₁ m₂ n) (j : ℕ)
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b)
    (hs : RunInv P hpk eG eJ eKR eC eKa b k inp j s) :
    ∃ s', RunInv P hpk eG eJ eKR eC eKa b k inp j s' ∧
      ((runImpl P hpk eG eJ eKR eC eKa b w k) (.inl .ro)).run s =
        ((fun u => (u, s')) <$> CPComp.unitary (oracleU (m₁ + m₂) n (2 * w) (kemOracle inp)) :
          CPComp _ (Unit × RSq)) := by
  obtain ⟨cache, cf, u⟩ := s
  obtain ⟨hst, hstop, htbl, hH, hdec⟩ := hs
  cases cache with
  | some H =>
    obtain rfl := hH H rfl
    exact ⟨(some (kemOracle inp), cf, u),
      ⟨hst, hstop, (fun h => absurd h (Option.some_ne_none _)), hH, hdec⟩,
      roQPkg_sem_ro_some _ _ _ _ _ _ _ _⟩
  | none =>
    dsimp only at hst hstop htbl hdec
    refine ⟨(some (kemOracle inp), ((foRef k P hpk eG eJ eKR eC eKa b).skel.ans cf
      (tblCall (k := k) (c := c) (a := a) (PK := PK) (C := C) (K := K))
      (some inp, .ret (foAns P hpk eG eJ eKR eC eKa b inp FoOrc.tbl ()), [])).1, ()),
      ⟨rfl, ?_, fun h => absurd h (Option.some_ne_none _), fun H h => (Option.some.inj h).symm,
        fun j' hj' => ?_⟩, ?_⟩
    · simp [CvGame.ans, CvGame.next, hstop, CvRet.isAbort]
    · simp [CvGame.ans, CvGame.next, tblCall, hdec j' hj']
    · rw [roQPkg_sem_ro_none, foRefQ_sem_run,
        foRef_step_some k P hpk eG eJ eKR eC eKa b cf inp hst hstop _ (htbl rfl), pmfLift_pure,
        map_pure, pure_bind]
      rfl

/-- An instrument with a `Unit` outcome in the run is the instrument, with the state unchanged. -/
theorem runImpl_instU (Cm : CPComp ((m₁ + m₂) * n * (2 * w)) Unit)
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b) :
    ((runImpl P hpk eG eJ eKR eC eKa b w k) (.inl (.instU Cm))).run s =
      (fun u => (u, s)) <$> Cm :=
  roQPkg_sem_instU _ _ _ _ _ _ _ s.1 s.2

/-- An instrument with a `Bool` outcome in the run is the instrument, with the state unchanged. -/
theorem runImpl_instB (Cm : CPComp ((m₁ + m₂) * n * (2 * w)) Bool)
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b) :
    ((runImpl P hpk eG eJ eKR eC eKa b w k) (.inl (.instB Cm))).run s =
      (fun u => (u, s)) <$> Cm :=
  roQPkg_sem_instB _ _ _ _ _ _ _ s.1 s.2

/-- An instrument with a `Fin j` outcome in the run is the instrument, with the state
unchanged. -/
theorem runImpl_instF (j : ℕ) (Cm : CPComp ((m₁ + m₂) * n * (2 * w)) (Fin j))
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b) :
    ((runImpl P hpk eG eJ eKR eC eKa b w k) (.inl (.instF j Cm))).run s =
      (fun u => (u, s)) <$> Cm :=
  roQPkg_sem_instF _ _ _ _ _ _ _ _ s.1 s.2

/-- **A decapsulation query in the run** at the unused instance `j` is answered by
`kemDecaps` at the game input, and marks the instance used. -/
theorem runImpl_dec (inp : KEMInput PK SK Z M K m₁ m₂ n) (j : ℕ) (hj : j < k + 1)
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b)
    (hs : RunInv P hpk eG eJ eKR eC eKa b k inp j s) :
    ∃ s', RunInv P hpk eG eJ eKR eC eKa b k inp (j + 1) s' ∧ ∀ y : Fin c,
      ((runImpl P hpk eG eJ eKR eC eKa b w k) (.inr (decCall j y))).run s =
        (pure ((some ⟨FoOrc.decaps, CvRet.ret (kemDecaps P hpk eG eJ eKR eC eKa inp y)⟩, []), s') :
          CPComp _ (CvOut (foI PK C K m₁ m₂ n k c a) × RSq)) := by
  obtain ⟨cache, cf, u⟩ := s
  obtain ⟨hst, hstop, htbl, hH, hdec⟩ := hs
  dsimp only at hst hstop htbl hH hdec
  have hval : (Fin.ofNat (k + 1) j).val = j := Nat.mod_eq_of_lt hj
  refine ⟨(cache, ⟨some inp, Function.update cf.used FoOrc.decaps
      (Function.update (cf.used FoOrc.decaps) (Fin.ofNat (k + 1) j) true), cf.log ++ [],
      cf.stopped || false⟩, ()), ⟨rfl, by simp [hstop], fun h => ?_, hH, fun j' hj' => ?_⟩,
      fun y => ?_⟩
  · simp [htbl h]
  · have hne : j' ≠ Fin.ofNat (k + 1) j := fun h => by
      rw [h, hval] at hj'
      omega
    simp only [Function.update_self]
    rw [Function.update_of_ne hne]
    exact hdec j' (by omega)
  · rw [roQPkg_sem_inr, foRefQ_sem_run,
      foRef_step_some k P hpk eG eJ eKR eC eKa b cf inp hst hstop _
        (hdec _ (by simp [decCall, Nat.mod_eq_of_lt hj])), pmfLift_pure, map_pure, map_pure]
    rfl

/-- **A segment of the adversary in the run** is `chainCP` with the merged oracle of the game
input, and keeps the invariant. -/
theorem run_segProg (inp : KEMInput PK SK Z M K m₁ m₂ n) (j : ℕ) :
    ∀ (q₀ : ℕ) (U : Fin (q₀ + 1) → Matrix.unitaryGroup (Fin ((m₁ + m₂) * n * (2 * w))) ℂ)
      (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b),
      RunInv P hpk eG eJ eKR eC eKa b k inp j s →
      ∃ s', RunInv P hpk eG eJ eKR eC eKa b k inp j s' ∧
        (QuantumPackage.run (segProg q₀ U) (runImpl P hpk eG eJ eKR eC eKa b w k)).run s =
          (fun u => (u, s')) <$> chainCP (kemOracle inp) q₀ U
  | 0, U, s, hs => ⟨s, hs, by
      simp only [segProg, chainCP, run_call, run_ret]
      rw [StateT.run_bind, runImpl_instU, bind_map_left]
      simp only [StateT.run_pure, bind_pure_comp]⟩
  | q₀ + 1, U, s, hs => by
    obtain ⟨s₁, hs₁, h₁⟩ := runImpl_ro (w := w) P hpk eG eJ eKR eC eKa b inp j s hs
    obtain ⟨s₂, hs₂, h₂⟩ := run_segProg inp j q₀ (Fin.tail U) s₁ hs₁
    refine ⟨s₂, hs₂, ?_⟩
    simp only [segProg, chainCP, run_call]
    rw [StateT.run_bind, runImpl_instU, bind_map_left]
    simp only [StateT.run_bind]
    rw [h₁]
    simp only [bind_map_left]
    rw [h₂]
    simp only [map_bind]

/-- **A decapsulation round of the adversary in the run** is `roundCP` with the decapsulation
of the game input, and moves the invariant to the next instance. -/
theorem run_roundProg (inp : KEMInput PK SK Z M K m₁ m₂ n) (j : ℕ) (hj : j < k + 1)
    (Rd : ClassicalRound ((m₁ + m₂) * n * (2 * w)) c a)
    (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b)
    (hs : RunInv P hpk eG eJ eKR eC eKa b k inp j s) :
    ∃ s', RunInv P hpk eG eJ eKR eC eKa b k inp (j + 1) s' ∧
      (QuantumPackage.run (roundProg (k := k) (PK := PK) (C := C) eKa j Rd)
          (runImpl P hpk eG eJ eKR eC eKa b w k)).run s =
        (fun u => (u, s')) <$> roundCP Rd (kemDecaps P hpk eG eJ eKR eC eKa inp) := by
  obtain ⟨s₁, hs₁, h₁⟩ := runImpl_dec (w := w) P hpk eG eJ eKR eC eKa b inp j hj s hs
  refine ⟨s₁, hs₁, ?_⟩
  simp only [roundProg, roundCP, run_call, run_ret]
  rw [StateT.run_bind, runImpl_instF, bind_map_left, map_bind]
  refine congrArg (CPComp.measureOps (roundMeas Rd) >>= ·) (funext fun y => ?_)
  dsimp only
  rw [StateT.run_bind, h₁ y, pure_bind]
  dsimp only
  rw [StateT.run_bind, runImpl_instU, bind_map_left]
  simp only [StateT.run_pure, bind_pure_comp]
  rfl

/-- **The segments and rounds of the adversary in the run** are `mrCP` with the merged oracle
and the decapsulation of the game input. -/
theorem run_mrProg (inp : KEMInput PK SK Z M K m₁ m₂ n) :
    ∀ (kk q₀ j : ℕ) (head : Fin (q₀ + 1) → Matrix.unitaryGroup (Fin ((m₁ + m₂) * n * (2 * w))) ℂ)
      (tail : Fin kk → Fin (q + 1) → Matrix.unitaryGroup (Fin ((m₁ + m₂) * n * (2 * w))) ℂ)
      (Rs : Fin kk → ClassicalRound ((m₁ + m₂) * n * (2 * w)) c a)
      (s : RunSt PK SK M C R K Hash Z P hpk eG eJ eKR eC eKa k b),
      RunInv P hpk eG eJ eKR eC eKa b k inp j s → j + kk ≤ k + 1 →
      ∃ s', RunInv P hpk eG eJ eKR eC eKa b k inp (j + kk) s' ∧
        (QuantumPackage.run (mrProg (k := k) (PK := PK) (C := C) eKa kk q₀ j head tail Rs)
            (runImpl P hpk eG eJ eKR eC eKa b w k)).run s =
          (fun u => (u, s')) <$>
            mrCP (kemOracle inp) (kemDecaps P hpk eG eJ eKR eC eKa inp) kk q₀ head tail Rs
  | 0, q₀, j, head, _, _, s, hs, _ => run_segProg P hpk eG eJ eKR eC eKa b inp j q₀ head s hs
  | kk + 1, q₀, j, head, tail, Rs, s, hs, hk => by
    obtain ⟨s₁, hs₁, h₁⟩ := run_segProg P hpk eG eJ eKR eC eKa b inp j q₀ head s hs
    obtain ⟨s₂, hs₂, h₂⟩ :=
      run_roundProg P hpk eG eJ eKR eC eKa b inp j (by omega) (Rs 0) s₁ hs₁
    obtain ⟨s₃, hs₃, h₃⟩ :=
      run_mrProg inp kk q (j + 1) (tail 0) (Fin.tail tail) (Fin.tail Rs) s₂ hs₂ (by omega)
    refine ⟨s₃, by rwa [show j + (kk + 1) = j + 1 + kk by omega], ?_⟩
    simp only [mrProg, run_bind, StateT.run_bind, h₁, h₂, h₃, bind_map_left, mrCP, map_bind]

omit [DecidableEq C] [NeZero n] in
/-- The classical lift of the input distribution is the draw from `kemDist` (an unfolding lemma
of `pmfLift`). -/
theorem pmfLift_kemPMF :
    (pmfLift (kemPMF P eKR) : CPComp ((m₁ + m₂) * n * (2 * w)) _) =
      CPComp.sample (kemDist (Z := Z) (M := M) (K := K) (m₁ := m₁) (m₂ := m₂) P eKR) :=
  rfl

/-- **The run of the adversary program against the random oracle and the reference context**
is the QROM IND-CCA experiment `qINDCCAGame`. -/
theorem run_advProg (A : KEMQAdv m₁ m₂ n w q k c a PK C K) :
    Prod.fst <$> (QuantumPackage.run (advProg eKa A) (runImpl P hpk eG eJ eKR eC eKa b w k)).run
        (none, ((foRef k P hpk eG eJ eKR eC eKa b).prot.init, ())) =
      qINDCCAGame P hpk eG eJ eKR eC eKa A b := by
  simp only [advProg, run_call]
  rw [StateT.run_bind, roQPkg_sem_inr, foRefQ_sem_run, foRef_step_init, pmfLift_bind]
  simp only [pmfLift_pure, map_bind, map_pure, bind_assoc, pure_bind]
  rw [pmfLift_kemPMF, qINDCCAGame]
  refine congrArg (CPComp.sample (kemDist P eKR) >>= ·) (funext fun inp => ?_)
  have hdc : decChal ((foRef k P hpk eG eJ eKR eC eKa b).skel.ans
      (foRef k P hpk eG eJ eKR eC eKa b).prot.init CHq
      (some inp, .ret (foAns P hpk eG eJ eKR eC eKa b inp (CHq).fst (CHq).snd.2), [])).2 =
      some (inp.1.1, kemChal P hpk eG eKR inp, kemKey hpk eG eKR inp b) := rfl
  simp only [hdc]
  have hinv : RunInv P hpk eG eJ eKR eC eKa b k inp 0
      (none, ((foRef k P hpk eG eJ eKR eC eKa b).skel.ans
        (foRef k P hpk eG eJ eKR eC eKa b).prot.init CHq
        (some inp, .ret (foAns P hpk eG eJ eKR eC eKa b inp (CHq).fst (CHq).snd.2),
          [])).1, ()) :=
    ⟨rfl, rfl, fun _ => rfl, fun H h => by simp at h, fun j' _ => rfl⟩
  obtain ⟨s₂, -, h₂⟩ := run_mrProg (w := w) P hpk eG eJ eKR eC eKa b inp k q 0
    ((kemAdvAt P hpk eG eKR A inp b).seg 0) (Fin.tail (kemAdvAt P hpk eG eKR A inp b).seg)
    (kemAdvAt P hpk eG eKR A inp b).rounds _ hinv (by omega)
  rw [cpRunMR_eq, run_call, StateT.run_bind, runImpl_instU, bind_map_left, map_bind]
  refine congrArg (CPComp.prep (kemAdvAt P hpk eG eKR A inp b).init >>= ·) (funext fun _ => ?_)
  dsimp only
  erw [run_bind, StateT.run_bind, h₂, bind_map_left, map_bind]
  refine congrArg (_ >>= ·) (funext fun _ => ?_)
  dsimp only
  rw [run_call, StateT.run_bind, runImpl_instB, bind_map_left]
  simp only [run_ret, StateT.run_pure, bind_pure_comp, Functor.map_map]
  exact id_map _

/-- **The QROM IND-CCA experiment of the FO KEM is a GameLang game with a quantum random
oracle.** For every quantum IND-CCA adversary `A`, the experiment `qINDCCAGame` of
`Quantum/QROM/KEMGameCP.lean` with bit `b` is the game of the adversary package of `A` linked with
the quantum random-oracle package linked with the embedded GameLang FO KEM game `foGame b`. -/
theorem qINDCCAGame_eq_play (A : KEMQAdv m₁ m₂ n w q k c a PK C K) :
    qINDCCAGame P hpk eG eJ eKR eC eKa A b =
      ((kemAdvQPkg eKa A).link (foQROGame (w := w) P hpk eG eJ eKR eC eKa b)
        (fun r hr => (Set.notMem_empty r hr).elim)).play () := by
  have hAP : RegsDisjoint (kemAdvQPkg eKa A).regs
      (roQPkg (m₁ + m₂) n (2 * w) TBq DTq).regs := fun r hr => (Set.notMem_empty r hr).elim
  rw [foQROGame, qroGame, QPkg.play_link_assoc _ _ _ hAP (regsDisjoint_coinRegs_right _)
      (regsDisjoint_coinRegs_right _) (fun r hr => (Set.notMem_empty r hr).elim),
    foGame_play_eq_ref, play_link_eq _ _ (regsDisjoint_coinRegs_right _)]
  have e := QPkg.sem_link (kemAdvQPkg eKa A)
    (roQPkg (m₁ + m₂) n (2 * w) TBq DTq) hAP
    ((foRefQ k P hpk eG eJ eKR eC eKa b _).sem emptyImpl) ()
    ((), (none, ((foRef k P hpk eG eJ eKR eC eKa b).prot.init, ())))
  dsimp only at e
  erw [e, QPkg.sem_run]
  rw [← run_advProg P hpk eG eJ eKR eC eKa b A]
  simp only [kemAdvQPkg, stRun_fun, run_map, StateT.run_map, Functor.map_map]
  rfl

/-- **The advantage of the GameLang QROM IND-CCA game is `qINDCCAAdvantage`**: the games of the
adversary package of `A` against the GameLang games with a quantum random oracle at the two bits
have distinguishing advantage at most `qINDCCAAdvantage` of `Quantum/QROM/KEMQuantumGame.lean`
on every input state. -/
theorem qGameAdvBound_foQROGame (A : KEMQAdv m₁ m₂ n w q k c a PK C K) :
    QGameAdvBound
      (fun _ : Unit => ((kemAdvQPkg eKa A).link (foQROGame (w := w) P hpk eG eJ eKR eC eKa true)
        (fun r hr => (Set.notMem_empty r hr).elim)).play ())
      (fun _ : Unit => ((kemAdvQPkg eKa A).link (foQROGame (w := w) P hpk eG eJ eKR eC eKa false)
        (fun r hr => (Set.notMem_empty r hr).elim)).play ())
      (qINDCCAAdvantage P hpk eG eJ eKR eC eKa A) := by
  have h := qGameAdvBound_qINDCCAGame P hpk eG eJ eKR eC eKa A
  rwa [qINDCCAGame_eq_play P hpk eG eJ eKR eC eKa true A,
    qINDCCAGame_eq_play P hpk eG eJ eKR eC eKa false A] at h

end Run

end CatCrypt.GameLang.QROMGame

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.TeleportCorrect
public import CatCryptCore.Quantum.BB84Prep

/-!
# BB84 sifting rounds as a quantum choreography

One round of BB84 written as a quantum choreography over Alice and Bob: Alice draws a bit and a
basis, Bob draws a basis (fair coins); Alice prepares the bit in her basis on the qubit `q`
(the computational basis, or the Hadamard basis) and sends `q` to Bob (qubit communication),
who measures it in his basis; the two announce their bases by classical messages and each
computes the sifting flag, `1` when the bases agree. The choreography is well owned, its
projection at Bob is computed, and the projection theorem and its quantum UC form are
instantiated.

The sanity theorem is stated over the centralised semantics: at every outcome where Alice's
sifting flag is set and her bit differs from Bob's measured bit, the branch of the run is zero
(`BB84.bb84_sifted_agree`). The proof composes the placed Kraus operators of the measurement and
the preparation (`placeK_mul`): in equal bases `θ`, `|i⟩⟨i| B_θ · B_θ |x⟩⟨c| = 0` for `i ≠ x`,
since the basis change `B_θ` is self-inverse.

## Main definitions

* `BB84.bb84`: one sifting round.
* `BB84.coin`, `BB84.prep`, `BB84.meas`, `BB84.sift`: its operations.

## Main results

* `BB84.bb84_wellOwned`: linear ownership.
* `BB84.bb84_proj_bob`: Bob's projection.
* `BB84.bb84_stepEq`, `BB84.bb84_emulatesΩ`: the projection theorem and its quantum UC form.
* `BB84.bb84_sifted_agree`: on matching bases the sifted bits agree.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC Matrix
open scoped Kronecker

namespace BB84

/-- The parties of BB84. -/
inductive Party where
  /-- The sender. -/
  | alice
  /-- The receiver. -/
  | bob
  deriving DecidableEq

/-- The qubit sent in one round. -/
inductive Qubit where
  /-- The qubit of the round. -/
  | q
  deriving DecidableEq

/-- The qubit of a round forms a finite type. -/
instance : Fintype Qubit :=
  ⟨{.q}, fun x => by cases x; simp⟩

/-- The variables of the stores. -/
inductive Var where
  /-- The bit: Alice's raw bit, Bob's measured bit. -/
  | bit
  /-- The party's own basis. -/
  | basis
  /-- The basis announced by the other party. -/
  | other
  /-- The sifting flag: `1` when the two bases agree. -/
  | keep
  /-- The outcome of the preparation. -/
  | aux
  deriving DecidableEq

/-- The Kraus operators `|i⟩⟨i| B_θ` of the measurement in basis `θ`. -/
noncomputable def measK (θ : ℕ) (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun y z => if y = i then basisM θ i z else 0

/-- The measurement operators satisfy the completeness relation. -/
theorem measK_complete (θ : ℕ) : ∑ i, (measK θ i)ᴴ * measK θ i = 1 := by
  have h := basisM_mul_self θ
  conv at h => lhs; lhs; rw [← conjTranspose_basisM θ]
  rw [← h]
  ext z z'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, measK, of_apply]
  simp [Fin.sum_univ_two]

/-- Measuring in the basis of the preparation returns the prepared bit. -/
theorem measK_mul_prepK (θ x : ℕ) (i c : Fin 2) (h : i ≠ bitOf x) :
    measK θ i * prepK x θ c = 0 := by
  have hb := congrFun (congrFun (basisM_mul_self θ) i) (bitOf x)
  rw [Matrix.one_apply_ne h, Matrix.mul_apply] at hb
  ext y z
  simp only [Matrix.mul_apply, measK, prepK, of_apply, Matrix.zero_apply, ite_mul, zero_mul, mul_ite,
    mul_zero]
  split_ifs <;> simp [hb]

/-- The Kraus operators `amp • 1` of a fair coin satisfy the completeness relation. -/
theorem coin_complete {A : Type} [Fintype A] [DecidableEq A] :
    ∑ _i : Fin 2, (amp • (1 : Matrix A A ℂ))ᴴ * (amp • (1 : Matrix A A ℂ)) = 1 := by
  simp only [conjTranspose_smul, conjTranspose_one, star_amp, smul_mul_smul_comm,
    Matrix.one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, amp_mul_amp]
  rw [two_smul, ← add_smul]
  norm_num

/-- A fair coin with outcomes `0` and `1`, leaving the register unchanged. -/
noncomputable def coin {A : Type} [Fintype A] [DecidableEq A] : SubInstrument A A ℕ :=
  (SubInstrument.ofKraus (fun _ : Fin 2 => amp • (1 : Matrix A A ℂ)) coin_complete).map Fin.val

/-- Alice's preparation of the bit `x` in the basis `θ` on the qubit `q`. -/
noncomputable def prep (x θ : ℕ) :
    SubInstrument (FReg ({.q} : Finset Qubit)) (FReg ({.q} : Finset Qubit)) ℕ :=
  relabel (oneEquiv Qubit.q).symm
    ((SubInstrument.ofKraus (prepK x θ) (prepK_complete x θ)).map fun _ => 0)

/-- Bob's measurement of the qubit `q` in the basis `θ`. -/
noncomputable def meas (θ : ℕ) :
    SubInstrument (FReg ({.q} : Finset Qubit)) (FReg ({.q} : Finset Qubit)) ℕ :=
  relabel (oneEquiv Qubit.q).symm
    ((SubInstrument.ofKraus (measK θ) (measK_complete θ)).map Fin.val)

/-- Sifting: the flag `1` when the party's basis equals the announced one, else `0`. -/
noncomputable def sift (σ : Var → ℕ) :
    SubInstrument (FReg (∅ : Finset Qubit)) (FReg (∅ : Finset Qubit)) ℕ :=
  SubInstrument.pure (if σ .basis = σ .other then 1 else 0)

/-- **One BB84 sifting round as a quantum choreography.** Alice draws a bit and a basis, Bob
draws a basis; Alice prepares the bit in her basis on `q` and sends `q` to Bob, who measures it
in his basis; the two announce their bases by classical messages and each computes the
sifting flag. -/
noncomputable def bb84 : QChoreo Party Qubit Var :=
  [.op .alice ∅ (fun _ => coin) .bit,
   .op .alice ∅ (fun _ => coin) .basis,
   .op .bob ∅ (fun _ => coin) .basis,
   .op .alice {.q} (fun σ => prep (σ .bit) (σ .basis)) .aux,
   .qcomm .alice .bob {.q},
   .op .bob {.q} (fun σ => meas (σ .basis)) .bit,
   .comm .alice .bob .basis .other,
   .comm .bob .alice .basis .other,
   .op .alice ∅ sift .keep,
   .op .bob ∅ sift .keep]

/-- The BB84 round is well owned when Alice owns the qubit at the start. -/
theorem bb84_wellOwned : WellOwned (fun _ => Party.alice) bb84 :=
  checkOwn_sound (by decide)

/-- The nonzero branches of a placed coin are at `0` and `1`. -/
theorem coin_branch (n : ℕ) (hn : n ∉ ({0, 1} : Finset ℕ)) :
    (placeOn ∅ (coin (A := FReg (∅ : Finset Qubit)))).branch n = 0 := by
  refine placeOn_branch_zero _ _ _ ?_
  rw [coin, branch_map_fintype]
  refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => absurd ?_ hn
  fin_cases i <;> simp_all

/-- The branches of the placed preparation. -/
theorem prep_branch (x θ u : ℕ) :
    (placeOn {Qubit.q} (prep x θ)).branch u = if u = 0 then
      ∑ c, MatrixMap.conj (placeK {Qubit.q} ((prepK x θ c).submatrix (oneEquiv Qubit.q)
        (oneEquiv Qubit.q))) else 0 := by
  have hq : (prep x θ).branch u = if u = 0 then ∑ c, MatrixMap.conj ((prepK x θ c).submatrix
      (oneEquiv Qubit.q) (oneEquiv Qubit.q)) else 0 := by
    rw [prep, relabel_branch, branch_map_fintype]
    by_cases hu : u = 0
    · subst hu
      simp only [↓reduceIte, DSubInstrument.branch_ofKraus_apply, reindexMap_sum,
        reindexMap_conj, Equiv.symm_symm]
    · simp only [hu, ↓reduceIte, Ne.symm hu, Finset.sum_const_zero, reindexMap_zero]
  split_ifs with hu
  · exact placeOn_branch_conj _ _ _ _ _ (by rw [hq]; simp [hu])
  · exact placeOn_branch_zero _ _ _ (by rw [hq]; simp [hu])

/-- The branches of the placed measurement. -/
theorem meas_branch (θ b : ℕ) :
    (placeOn {Qubit.q} (meas θ)).branch b =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => i.val = b),
        MatrixMap.conj (placeK {Qubit.q} ((measK θ i).submatrix (oneEquiv Qubit.q)
          (oneEquiv Qubit.q))) := by
  refine placeOn_branch_conj _ _ _ _ _ ?_
  rw [meas, relabel_branch, branch_map_fintype, ← Finset.sum_filter, reindexMap_sum]
  simp only [DSubInstrument.branch_ofKraus_apply, reindexMap_conj, Equiv.symm_symm]

/-- **Sifted bits agree.** In the centralised semantics of a BB84 round, an outcome at which
Alice's sifting flag is set (the two bases agree) and Alice's bit differs from Bob's measured
bit has the zero branch: it occurs with probability `0` from every state. -/
theorem bb84_sifted_agree (σs : Party → Var → ℕ) (ctl : Party) (r : (Party → Var → ℕ) × Party)
    (hkeep : r.1 .alice .keep = 1) (hne : r.1 .alice .bit ≠ r.1 .bob .bit) :
    (run bb84 σs ctl).branch r = 0 := by
  simp only [bb84, run, sift, placeOn_pure, SubInstrument.pure_bind]
  refine branch_bind_eq_zero _ _ {0, 1} coin_branch _ fun a ha => ?_
  refine branch_bind_eq_zero _ _ {0, 1} coin_branch _ fun ta hta => ?_
  refine branch_bind_eq_zero _ _ {0, 1} coin_branch _ fun tb htb => ?_
  simp only [Function.update_apply, reduceCtorEq, ↓reduceIte]
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply_of_forall_notMem _ _
    (s := {0}) fun u hu => by rw [prep_branch]; simp [Finset.notMem_singleton.mp hu]]
  rw [Finset.sum_singleton, prep_branch]
  simp only [↓reduceIte]
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply_of_forall_notMem _ _
    (s := {0, 1}) fun b hb => by
      rw [meas_branch]
      refine Finset.sum_eq_zero fun i hi => absurd ?_ hb
      rw [← (Finset.mem_filter.mp hi).2]
      fin_cases i <;> simp]
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun b hb => pure_branch_apply_eq_zero _ _ _ fun hr => ?_
  subst hr
  simp only [Function.update_apply, reduceCtorEq, ↓reduceIte] at hkeep hne
  have hθ : ta = tb := by by_contra h; simp [h] at hkeep
  subst hθ
  rw [meas_branch, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [← LinearMap.comp_apply, ← MatrixMap.conj_mul, placeK_mul, submatrix_mul_equiv,
    measK_mul_prepK]
  · simp [placeK]
  have hib := (Finset.mem_filter.mp hi).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  intro h
  rw [h] at hib
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [bitOf]

/-- **The projection theorem for BB84.** The network of the projections of Alice and Bob is
step-equivalent to the centralised BB84 round. -/
theorem bb84_stepEq (σs₀ : Party → Var → ℕ) :
    QRSys.StepEq (⟨_, centralSys bb84 σs₀ .alice⟩ : QRSys.Obj (QReg Qubit) Unit (Var → ℕ))
      ⟨_, projNet bb84 σs₀ .alice⟩ :=
  projNet_stepEq bb84 σs₀ .alice

open QOpenTheory Interaction Interaction.Open in
/-- **Quantum UC form for BB84.** The projected network emulates the centralised BB84 round at
distance `0` against every quantum test. -/
theorem bb84_emulatesΩ (σs₀ : Party → Var → ℕ) {Δ : PortBoundary}
    (eout : (Var → ℕ) → Interaction.Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, projNet bb84 σs₀ .alice⟩ :
        QRSys.Obj (QReg Qubit) Unit (Var → ℕ)).mapPorts (fun _ => ()) eout))
      (qOpenOfSys ((⟨_, centralSys bb84 σs₀ .alice⟩ :
        QRSys.Obj (QReg Qubit) Unit (Var → ℕ)).mapPorts (fun _ => ()) eout)) :=
  projNet_emulatesΩ bb84 σs₀ .alice eout

/-- Bob's projection: he waits for the token, draws his basis and hands control back; he
receives the qubit and measures it in his basis; he receives Alice's basis, sends his own, and
after the token computes his sifting flag and emits his store. -/
theorem bb84_proj_bob (σ : Var → ℕ) :
    proj .bob bb84 σ .alice =
      .recv fun _ => .opN (placeOn ∅ coin) fun n =>
        .send (.inr (.alice, .tok)) (recvQ (.opN (placeOn {Qubit.q} (meas n)) fun m =>
          .send (.inr (.alice, .tok)) (.recv fun pay =>
            .send (.inr (.alice, .val n)) (.recv fun _ =>
              .opN (placeOn ∅ (sift (Function.update (Function.update
                (Function.update σ .basis n) .bit m) .other pay.valOf))) fun k =>
                .send (.inl (Function.update (Function.update (Function.update
                  (Function.update σ .basis n) .bit m) .other pay.valOf) .keep k))
                  (.ret ()))))) := by
  simp [bb84, proj_cons, proj_nil, transfer, Instr.passTok, projAct, QAct.actor, recvQ]

end BB84

end CatCrypt.Crypto.Choreography.Quantum

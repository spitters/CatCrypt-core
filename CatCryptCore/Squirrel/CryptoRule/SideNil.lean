/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Budget
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# Argument-free slot specifications

A slot specification whose oracles take no argument reads no argument value, so a call of its
replicated package answers the same at every argument list of the raw query. When its slots are
admitted at no argument and their condition holds at every environment, every call within the
call bound of its oracle answers the template of its slot at the names of the key, and the side
is a keyed game of constant answers: its replication accepts every adversary as a keyed game
whose oracle answers `ans κ q` at its key `κ` accepts the cut of the adversary at the call
bounds, with its queries read as slots and its answers encoded as one message.

## Main results

* `SlotSpec.next_fst` — a call under the precondition increments the counter of its slot.
* `SlotSpec.repl_oracle_nil` — one call of the replicated package of an argument-free slot
  specification at any argument list.
* `SlotSpec.accept_repl_nil` — the replication accepts as a keyed game of constant answers.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N} {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ}
  {Ix : Orc → Type} [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]

namespace SlotSpec

/-- **A call under the precondition increments the counter of its slot.** -/
theorem next_fst (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (k : TKey (sqSigX N F X) (nameKeys X 0 T.names))
    (s : T.St ρ nq) (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F)
    (hpre : T.pre ρ nq k s o ix args) :
    (T.next ρ nq k s o ix args).1 = Function.update s.1 ⟨o, ix⟩ (s.1 ⟨o, ix⟩ + 1) := by
  obtain ⟨h, -, -, -, -, -, hcond⟩ := hpre
  obtain ⟨M', -, hdet⟩ := T.detRun_body ρ o ix [(0, s.1 ⟨o, ix⟩)]
    (T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args) [] hcond
  simp only [next, h, ↓reduceDIte, hdet]

variable (T : SlotSpec X Orc (fun _ => 0) Ix) (ρ : ParamVal)
  (nq : ((o : Orc) × Ix o) → ParamId)

/-- **One call of an argument-free slot package.** Under `pre` at the key of `ν`, a call of the
slot `⟨o, ix⟩` at any argument list answers the one-element list of the template at `ν` and moves
to `next`. -/
theorem repl_oracle_nil (hρ : ∀ op, T.q op.1 ≤ ρ (nq op)) (ν : NameVal N) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (vs : List (Val (sqSigX N F X)))
    (hpre : T.pre ρ nq (T.lens.get ν) s o ix Fin.elim0) :
    ((T.pkg nq).repl ρ []).oracle (T.lens.get ν) s (⟨o, ix⟩, vs) =
      PMF.pure ([msgVal ((T.tmpl o ix).eval ν .empty Fin.elim0)],
        T.next ρ nq (T.lens.get ν) s o ix Fin.elim0) := by
  obtain ⟨cnt, c⟩ := s
  have hpre' := hpre
  obtain ⟨h, hst, hused, hav, hkey, hok, hcond⟩ := hpre
  dsimp only at h hst hused hav hkey hcond
  let op : (o : Orc) × Ix o := ⟨o, ix⟩
  let k := T.lens.get ν
  let a : CvCall (slotIface (sqSigX N F X) ((o : Orc) × Ix o) T.grade) :=
    ⟨op, ⟨cnt op, h⟩, vs⟩
  have hv : cnt op < ρ (nq op) := lt_of_lt_of_le h (hρ op)
  have hi := T.pkg_inst? ρ nq c.st.1.avail hav op (cnt op) hv
  have hb : ((T.pkg nq).game ρ (slotEnc _ _ T.grade)).blocked c a = false := by
    have hg := T.pkg_guardOk ρ nq c.st.1.mem c.st.1.avail hav op (cnt op) hv
    simpa [CvGame.blocked, Pkg.den, hst, a, hi, hg, slotEnc] using hused
  have hgr : cnt op < T.grade op := h
  have hrepl : ((T.pkg nq).repl ρ []).oracle k (cnt, c) (op, vs) =
      (((T.pkg nq).keyedGame ρ (slotEnc _ _ T.grade)).oracle k c a).map fun z =>
        (numDecode [] z.1, (Function.update cnt op (cnt op + 1), z.2)) := by
    simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number, hgr,
      ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  obtain ⟨M', hM', hdet⟩ := T.detRun_body ρ o ix [(0, cnt ⟨o, ix⟩)]
    (T.callMem (T.lens.get ν) c.st.1 (cnt ⟨o, ix⟩) Fin.elim0) [] hcond
  have hrun := Body.run_lower_of_detRun ρ (noOracle Unit) [(0, cnt ⟨o, ix⟩)] (T.body o ix) _ _ ()
    hdet
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  unfold runL
  erw [hrun]
  erw [PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · have hret : (T.ret o ix).eval (M'.env [(0, cnt ⟨o, ix⟩)]) =
        msgVal ((T.tmpl o ix).eval ν .empty Fin.elim0) := by
      refine T.ret_eval o ix ν Fin.elim0 M' (cnt ⟨o, ix⟩) hok (fun j => ?_) (fun j => j.elim0)
      rw [hM']
      exact (T.callMem_key _ _ _ Fin.elim0 j).trans ((hkey j).trans (T.keyMem_arr ν j))
    simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode, CvRet.map, hret,
      slotEnc]
  · simp only [next, h, ↓reduceDIte, hdet]
    rfl

/-- **The replication within the call bounds as a keyed game of constant answers.** Let the
slots be admitted at no argument with a condition true at every environment, let `κ` send the
typed keys to the keys of `K'` with the key distribution of `K'` the image of the initial draws,
and let the oracle of `K'` answer `ans κ q` at the key `κ` and keep its state. If the answer of
the slot `op` read through `encA` is the template of the slot at every valuation, the replication
accepts every adversary within the call bounds as `K'` accepts the adversary with its queries
read by `decQ` and its answers encoded as one message. -/
theorem accept_repl_nil_of_isSlotBound (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (hok : ∀ o ix, T.argOk o ix Fin.elim0)
    (hcond : ∀ o ix e, (T.cond o ix).eval e = (sqSigX N F X).boolVal true)
    {Q' A' : Type} (K' : KeyedGame Q' A') (ans : K'.Key → Q' → A')
    (horc : ∀ κ s q, K'.oracle κ s q = PMF.pure (ans κ q, s))
    (κ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → K'.Key)
    (hκ : K'.keyDist = (tkeyDist (nameKeys X 0 T.names)).map κ)
    (decQ : ((o : Orc) × Ix o) → Q') (encA : A' → SqMsg F)
    (hans : ∀ ν o ix, encA (ans (κ (T.lens.get ν)) (decQ ⟨o, ix⟩)) =
      (T.tmpl o ix).eval ν .empty Fin.elim0)
    (B : OracleAdv (((o : Orc) × Ix o) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool)
    (hB : B.IsSlotBound Prod.fst T.grade) :
    ((T.pkg nq).repl ρ []).accept B =
      K'.accept (OracleAdv.mapQueryAnswer (fun x => decQ x.1) (fun a => [msgVal (encA a)]) B) := by
  unfold KeyedGame.accept
  rw [hκ, PMF.bind_map]
  congr 2
  funext k
  obtain ⟨ν, rfl⟩ : ∃ ν, T.lens.get ν = k :=
    ⟨T.lens.set (fun _ _ => Classical.arbitrary _) k, T.lens.get_set _ _⟩
  change _ = PMF.map Prod.fst (OracleAdv.run (K'.oracle (κ (T.lens.get ν)))
    (OracleAdv.mapQueryAnswer (fun x => decQ x.1) (fun a => [msgVal (encA a)]) B) K'.init)
  rw [OracleAdv.run_mapQueryAnswer]
  have hpre : ∀ (r : ((o : Orc) × Ix o) → ℕ) (s : T.St ρ nq) (o : Orc) (ix : Ix o),
      ((∀ op, s.1 op + r op ≤ T.q op.1) ∧ T.Reach ρ nq (T.lens.get ν) s) → 0 < r ⟨o, ix⟩ →
        T.pre ρ nq (T.lens.get ν) s o ix Fin.elim0 := by
    intro r s o ix hs hpos
    have := hs.1 ⟨o, ix⟩
    exact T.pre_of_preU ρ nq _ s o ix Fin.elim0 hs.2 (by simp only at this; omega)
      ⟨hok o ix, hcond _ _ _⟩
  have h := OracleAdv.run_map_state_budget Prod.fst (((T.pkg nq).repl ρ []).oracle (T.lens.get ν))
    (fun t d => (K'.oracle (κ (T.lens.get ν)) t (decQ d.1)).map
      fun x => ([msgVal (encA x.1)], x.2))
    (fun _ => K'.init)
    (fun r s => (∀ op, s.1 op + r op ≤ T.q op.1) ∧ T.Reach ρ nq (T.lens.get ν) s)
    ?hstep ?hpres B T.grade ((T.pkg nq).repl ρ []).init hB
    ⟨fun op => by change 0 + T.q op.1 ≤ T.q op.1; omega, T.reach_init ρ nq _⟩
  · rw [← h, PMF.map_comp]
    rfl
  case hstep =>
    rintro r s ⟨⟨o, ix⟩, vs⟩ hs hpos
    rw [T.repl_oracle_nil ρ nq hρ ν s o ix vs (hpre r s o ix hs hpos), horc]
    simp only [PMF.pure_map, Prod.map, id, hans]
  case hpres =>
    rintro r s ⟨⟨o, ix⟩, vs⟩ hs hpos z hz
    have hp := hpre r s o ix hs hpos
    rw [T.repl_oracle_nil ρ nq hρ ν s o ix vs hp, PMF.support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun op => ?_, T.reach_next ρ nq _ s o ix Fin.elim0 hp hs.2⟩
    rw [T.next_fst ρ nq _ s o ix Fin.elim0 hp]
    have h1 := hs.1 op
    by_cases hop : op = ⟨o, ix⟩
    · subst hop
      simp only [Function.update_self] at h1 hpos ⊢
      omega
    · simp only [Function.update_of_ne hop]
      omega

/-- **The replication as a keyed game of constant answers.** Under the hypotheses of
`accept_repl_nil_of_isSlotBound`, the replication accepts every adversary as `K'` accepts the cut
of the adversary at the call bounds, with its queries read by `decQ` and its answers encoded as
one message. -/
theorem accept_repl_nil (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (hok : ∀ o ix, T.argOk o ix Fin.elim0)
    (hcond : ∀ o ix e, (T.cond o ix).eval e = (sqSigX N F X).boolVal true)
    {Q' A' : Type} (K' : KeyedGame Q' A') (ans : K'.Key → Q' → A')
    (horc : ∀ κ s q, K'.oracle κ s q = PMF.pure (ans κ q, s))
    (κ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → K'.Key)
    (hκ : K'.keyDist = (tkeyDist (nameKeys X 0 T.names)).map κ)
    (decQ : ((o : Orc) × Ix o) → Q') (encA : A' → SqMsg F)
    (hans : ∀ ν o ix, encA (ans (κ (T.lens.get ν)) (decQ ⟨o, ix⟩)) =
      (T.tmpl o ix).eval ν .empty Fin.elim0)
    (B : OracleAdv (((o : Orc) × Ix o) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool) :
    ((T.pkg nq).repl ρ []).accept B =
      K'.accept (OracleAdv.mapQueryAnswer (fun x => decQ x.1) (fun a => [msgVal (encA a)])
        (B.cap T.grade Prod.fst [])) := by
  rw [← T.accept_repl_nil_of_isSlotBound ρ nq hρ hok hcond K' ans horc κ hκ decQ encA hans _
    (OracleAdv.isSlotBound_cap Prod.fst [] B T.grade)]
  simp only [Pkg.repl, KeyedGame.accept_over, OProt.simRed_number_cap]

end SlotSpec

end CatCrypt.Crypto.SquirrelLogic

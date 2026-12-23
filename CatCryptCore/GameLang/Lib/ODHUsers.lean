/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.ODH
public import CatCryptCore.GameLang.Lib.MultiKey

/-!
# The PRF-ODH game of the library with many users

CryptoVerif's multi-key `prf_odh` has many users, each with its own Diffie-Hellman exponents and
its own challenge. A user is the replication of the one-shot snPRF-ODH game of `Lib/ODH.lean`
(`odhUser`: the one-shot game `odhGame1` replicated by `Pkg.reuse` at the grade of its slot
specification, read as a keyed game); `n` users are the multi-instance games `instL` (every user
real) and `instR` (every user ideal) of `Lib/MultiKey.lean`, whose query `(u, x)` is the call `x`
of the user `u`, the draws of a user made at its first call.

The hybrid over the users (`advantage_inst_le`) bounds the advantage between the two by the sum
over the users `u < n` of the advantages between one real and one ideal user against the session
reduction `odhUserRed u`, which runs the users other than `u` itself (those below `u` ideal, the
others real) and forwards the calls of `u`. That reduction keeps the well-formedness and the call
bound of the adversary (`isQueryBoundBy_sessReduction`, `isQueryBound_sessReduction`), so the
one-shot bound of the library (`odh_adv`) applies to each summand: the advantage with `n` users is
at most the sum over the users of the snPRF-ODH advantage of the explicit reduction
`snPrfOdhRed pu pv (odhRed kMsg (odhUserRed u B))` (`odhUsers_adv_le`), at most `n` times the
largest of them.

## Main results

* `isQueryBoundBy_sessReduction` — a session reduction asks its queries at the costs of the
  queries of the adversary to its session.
* `odhUser` — one user: the replication of the one-shot game of a bit.
* `odhUserRed` — the reduction to the user `u`.
* `odhUsers_adv_le` — the advantage with `n` users is at most the sum over the users of the
  snPRF-ODH advantages of the reductions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open scoped ENNReal

/-- **A session reduction asks its queries at the costs of the session's queries.** If the
adversary's queries to its sessions cost at most `n` in total, at the cost `cost` of the query to
the session, the reduction to the session `j` asks queries of total cost at most `n`: it forwards
the queries to `j` and answers the others itself. -/
theorem isQueryBoundBy_sessReduction {Q A : Type} (G₀ G₁ : KeyedGame Q A) (j : ℕ) (cost : Q → ℕ)
    {B : OracleAdv (ℕ × Q) A Bool} {n : ℕ} (hB : B.IsQueryBoundBy (fun d => cost d.2) n) :
    (KeyedGame.sessReduction G₀ G₁ j B).IsQueryBoundBy cost n := by
  have h := OracleAdv.isQueryBoundBy_simulate (KeyedGame.sessImpl (KeyedGame.hybOrc G₀ G₁ j) j)
    (fun d => cost d.2) cost ?_ hB (fun _ => (none, none))
  · simp only [KeyedGame.sessReduction, KeyedGame.sessRed]
    exact OracleAdv.isQueryBoundBy_bind (b := 0) (f := fun x => OracleAdv.ret x.1) h
      fun _ => trivial
  · intro s d
    simp only [KeyedGame.sessImpl]
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ => trivial

variable {N : NameSig} {F : FunSig N} {K X : Type} [Fintype X] [Nonempty X] [SampleableType K]
  (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)

/-- **One user of the PRF-ODH game of the bit `real`** at the call bound `q`: the replication of
the one-shot game `odhGame1` at the grade of its slot specification, as a keyed game. -/
noncomputable def odhUser (real : Bool) (q : ℕ) :
    KeyedGame (odhRawIface (N := N) (F := F)).Q (odhRawIface (N := N) (F := F)).A :=
  ((odhGame1 d hab hca hcb real q).reuse (odhSpec d hab hca hcb real q).grade 0
    fun _ => 0).repl (fun _ => q) []

/-- **The reduction to the user `u`**: the session reduction of the hybrid over the users, which
runs the users below `u` ideal and the users above `u` real, and forwards the calls of `u`. -/
noncomputable def odhUserRed (q n u : ℕ)
    (B : OracleAdv (Fin n × (odhRawIface (N := N) (F := F)).Q) (odhRawIface (N := N) (F := F)).A
      Bool) :
    OracleAdv (odhRawIface (N := N) (F := F)).Q (odhRawIface (N := N) (F := F)).A Bool :=
  KeyedGame.sessReduction (odhUser d hab hca hcb true q) (odhUser d hab hca hcb false q) u
    (embedQ B)

open Classical in
/-- **The advantage of the PRF-ODH game with `n` users.** Against every adversary whose queries
to the users are calls and that asks at most `q` queries, the advantage between `n` real users
and `n` ideal users is at most the sum over the users `u < n` of the snPRF-ODH advantage of `pub`
and `odh` against the reduction `snPrfOdhRed` of `odhRed` of the reduction `odhUserRed u` to the
user `u`. -/
theorem odhUsers_adv_le (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : K ≃ N.Val d.c)
    (pub : X → SqMsg F) (odh : X → SqMsg F → SqMsg F → K) (kMsg : K → SqMsg F)
    (hA : ∀ x, F.fn d.fexp (Msg.name d.a (ea x)) = pub x)
    (hB : ∀ y, F.fn d.fexp (Msg.name d.b (eb y)) = pub y)
    (hAB : ∀ x S m, F.hash d.hprf m (F.hash d.hexp S (Msg.name d.a (ea x))) = kMsg (odh x S m))
    (hC : ∀ r, F.fn d.femb (Msg.name d.c (ec r)) = kMsg r) (q n : ℕ)
    (B : OracleAdv (Fin n × (odhRawIface (N := N) (F := F)).Q) (odhRawIface (N := N) (F := F)).A
      Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (Ix := fun _ => Unit) x.2 = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    KeyedGame.advantage (instL (odhUser d hab hca hcb true q) (odhUser d hab hca hcb false q) n)
      (instR (odhUser d hab hca hcb true q) (odhUser d hab hca hcb false q) n) B ≤
      ∑ u ∈ Finset.range n, snPrfOdhAdvantage pub odh fun pu pv =>
        snPrfOdhRed pu pv (odhRed kMsg (odhUserRed d hab hca hcb q n u B)) := by
  refine (advantage_inst_le _ _ n B).trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
  have hwf' := isQueryBoundBy_sessReduction (odhUser d hab hca hcb true q)
    (odhUser d hab hca hcb false q) u
    (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity (Ix := fun _ => Unit) x = none
      then 1 else 0) (B := embedQ B)
    (OracleAdv.isQueryBoundBy_mapQuery
      (fun e : Fin n × (odhRawIface (N := N) (F := F)).Q => (e.1.val, e.2)) (fun _ => le_rfl) hwf)
  exact odh_adv d hab hca hcb ea eb ec pub odh kMsg hA hB hAB hC q _ hwf'
    (isQueryBound_sessReduction _ _ u (isQueryBound_embedQ hq))

end CatCrypt.GameLang.Lib

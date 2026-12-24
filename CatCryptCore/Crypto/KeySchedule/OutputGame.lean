/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Modular
public import CatCryptCore.Crypto.KeySchedule.Output
public import CatCryptCore.Crypto.KeySchedule.OutputFresh
public import CatCryptCore.Crypto.OracleGameUpToBad

/-!
# The honest keys at the output names of the ideal key-schedule game

In the ideal key-schedule game `gksIdeal I = (outPkg I).over (ksSim I)` every query to an
output name reaches `outPkg I`, the indexed sum of the key packages of the output names at pattern
`F`. This file states what `outPkg I` does with honest and dishonest keys, step by step, in the
form that a protocol over the ideal game can use.

## Independence of the honest keys

* `keyStep_set_honest_new`, `keyStep_set_honest_F`, `outPkg_set_honest`,
  `outPkg_set_honest_irrel`: a registration of an honest key at a handle without a key stores a
  draw from `I.u`. The key carried by the query and the states of the other names do not enter.
* `keyStep_set_honest_F_mass`: a value `v` that the log does not hold is stored with probability
  `u v`. A draw whose value is logged aborts (pattern `F`) and keeps the state, so the stored key
  is a draw of `u` conditioned on the unlogged values and not a draw of `u`; this is the exact
  form of independence. A later registration is tested against the stored key, so the stored key
  is not independent of the later behaviour of the game; `outPkg_hit_abort` is that dependence.
* `keyStep_tab_stable`, `outPkg_tab_stable`: a registered handle is never written again.
* `keyStep_set_ans`, `doXpd_setsIn`, `doXtr_setsIn`: the answer of a registration names the
  registered handle, and the expand and extract steps of the layer register only at the handles
  `GH.xpd n h a` and `GH.xtr n h₁ h₂'` of their derivation. Equal handles at an output name are
  therefore equal derivation data (parent handle and arguments), and distinct handles carry
  independent draws.

## Support invariant of the game state

* `HubAns`: the contract of a hub oracle (open latch, recorded handles, digested arguments,
  collision-freedom of the hash) and `HubAns.Inv`, the invariant of the hub state: the hash is
  collision-free when the configuration requires it, and every recorded handle is supported, that
  is, a derived handle `GH.xpd n h a` has a registered parent `h` and a digested `a`, a derived
  handle `GH.xtr n h₁ h₂` has a registered parent of its kind, and both satisfy the statically
  checked conditions of the key schedule (kind, parent name, `chk`, label, constant or source
  arguments).
* `ksOracle_inv`, `ksOracle_run_inv`: every step, and every run of an adversary, preserves
  `HubAns.Inv` and only grows the tables and the digested arguments.
* `ksOracle_xpd`, `ksOracle_xtr`: an answer that is a handle is the symbolic handle of the
  derivation, and its entry is recorded.
* `ksOracle_xpd_read`, `ksOracle_xtr_read_ikm`, `ksOracle_xtr_read_salt`,
  `ksOracle_xtr_read_src`, `ksOracle_get`: at an open latch, a derivation whose handle is
  recorded answers that handle again, and a read of a recorded handle at an output name answers a
  key; no abort of the hash, the pattern or `chk` occurs. The first derivation of a handle can abort
  (a hash collision or pattern `F`), so the open latch is a hypothesis of these lemmas and not part
  of the invariant. The source case assumes that the source answers one representative.
* `ksOracle_get_orc`, `gksSplit_get_key`, `gksIdeal_get_key`: a read of a recorded handle at an output
  name, at an open latch, answers the key that the table of the name holds at the handle and leaves
  the table unchanged. `gksSplit_get_repeat`, `gksIdeal_get_repeat`: two consecutive reads of one
  recorded handle answer the same key. The two reads are consecutive; a table value that survives
  intervening queries is `keyStep_tab_stable` at the key package and is not part of the invariant.
* `ksOracle_mono`, `kpOrc_tab_stable`, `hubOrc_tab_stable`, `gksSplit_persist`: an entry of the table
  of a name survives every query, with no condition on the state or the query. `gksSplit_get_recorded`:
  a `GET` that answers a key finds that key recorded at its handle, before and after, with no latch
  and no recorded-handle condition.
* `ksOracle_xtr_nsrc`, `gksSplit_xtr_nsrc`, `gksIdeal_xtr_nsrc`, `gksSplit_xtr_const`,
  `gksIdeal_xtr_const`: at an extract name that is not a source, an answer that is a handle is
  the handle of the query, `GH.xtr n h₁ h₂`; at a name of kind `xtr s' i .salt` with the constant
  input `.const i` it is `GH.xtr n h₁ (.const i)`. No open latch is needed.
* `hubAns`, `isum_step_facts`, `isum_key_ans`, `isum_hash_ans`, `hubAns_init`: the contract for
  the hub of `gksOf I (compF I g sp)` and the invariant of its initial state.
* `gksSplit_init`, `gksSplit_run_inv`, `gksSplit_xpd`, `gksSplit_xtr`, `gksSplit_xpd_read`,
  `gksSplit_xtr_read_ikm`, `gksSplit_xtr_read_salt`, `gksSplit_xtr_read_src`, `gksSplit_get`: the
  statements for `gksSplit I ns`.
* `HubAns.comap`, `idealOrc_sim`, `hubAnsIdeal`, `hubAnsIdeal_init`: the contract for the hub of
  `gksIdeal I`, whose oracle is `hubSim I` over the package of the output keys. A step of that
  oracle is, through the merge `idealPhi` of the state of the output package and the state of the
  sum over the other names, a step of the hub of `gksOf I (compF I (cfgIdeal I) (fun _ => false))`,
  so the contract of that hub holds at the merged states and no clause changes.
* `gksIdeal_oracle_eq`, `gksIdeal_mem`, `IdealInv`, `gksIdeal_init`, `gksIdeal_step_inv`,
  `gksIdeal_run_inv`, `gksIdeal_xpd`, `gksIdeal_xtr`, `gksIdeal_xpd_read`,
  `gksIdeal_xtr_read_ikm`, `gksIdeal_xtr_read_salt`, `gksIdeal_xtr_read_src`, `gksIdeal_get`,
  `hubAnsIdeal_rc_out`, `hubAnsIdeal_rc_inner`: the statements for `gksIdeal I`, in the form of the
  statements for `gksSplit I ns`. The entry of a handle is read in the table of the output package
  at an output name and in the table of the sum over the other names elsewhere.

## The hit event and the relabelling of honest keys

* `hitBadI`, `outPkgHit`: the hit event of `outPkg I`, generic in the instance, with a sticky
  flag. For `tlsInst π` it is the event of the vertical direction of the handshake square.
* `outPkg_hit_abort`: a hit ends the game.
* `relabelKP`, `keyStep_set_dishonest_relabel`, `keyStep_get_relabel`: relabelling the honest
  keys of a state by `τ` commutes with a read, and with a dishonest registration at a handle
  without a key unless the value is logged with honest entries only in the state or in its
  relabelling. The first exception is the hit event.

## The run-level comparison with the split key package

* `hitK`, `hitProbKP`: the hit of a key package, and the probability that the flagged run of
  `keyStep u f dom true evl .F` sets its flag. `hitBadI_key` identifies `hitBadI` at an output
  name with `hitK` of the key package of the name.
* `keyStep_D_F_agree`: the key package at pattern `D` and at pattern `F` give every outcome
  that is not a hit and not a collision of a sampled honest key (`drawK`) the same mass.
* `run_drawK_le`: the collisions of sampled honest keys set their flag with probability at most
  `(q + 1)² · collProb u id`.
* `keyPkg_split_hit_le`: for every adversary with at most `q` queries, the key package at `F`
  and the split key package at `F` differ by at most `hitProbKP u f dom z evl Z + freshBound u q`.
  The hit term replaces the phase condition of `keyPkg_split_le` (no read of an honest key before
  the last registration); the collision terms are those of the registrations of honest keys.
* `advantage_gksOf_split_hit_le`, `gksIdeal_fresh_hit_le`: the lift to the game over a family of
  components and to `gksIdeal I` through `KeyedGame.accept_over` and
  `KeyedGame.advantage_isum_update`. The hit term is that of the reduction `freshRed` of the
  adversary to the key package of the replaced name, run against the key package of that name.

## The hit term as the hit of the ideal game

* `hitProbI`: the probability that the flag of `outPkgHit I` is set in the run of an adversary of
  `gksIdeal I` against the package of the output keys under `ksSim I`.
* `hitProbI_eq`: `hitProbI` as the flag of a run of `outPkgHit I` against the reduction through
  the adversary's interface, the layer of every name and `hubSim`.
* `hitProbKP_freshRed_le`, `gksIdeal_fresh_hitI_le`: the hit term of `gksIdeal_fresh_hit_le` is at
  most `hitProbI`. The flag of the key package of the replaced name is carried through the
  indexed sum, the split at the output names and the latch of the binary sum by the run-level
  forms of `LinkSum` and `LinkLatch`.

## The hybrid over the output names

* `inList`, `gksSplit`: the predicate of the names of a list, and the key-schedule game with the
  key packages of those output names replaced by split key packages.
* `advantage_gksSplit_step_le`, `hybBound`, `advantage_gksSplit_le`,
  `advantage_gksIdeal_split_le`, `gksSplit_singleton`: the replacement of the names of a list one
  at a time, with the earlier names split. A step costs the hit term of `freshRed` run against
  the key package of its name in the game with the earlier names split, plus `freshBound` at a
  bound of the queries of that reduction. The hit terms of the later steps are terms of the
  hybrid games and not of `gksIdeal I`. For a list with one name the hybrid is `gksFresh`.
* `accept_keyPkg`, `accept_splitPkg`, `advantage_keyPkg_split_D`, `compM`,
  `advantage_compM_split_D`, `advantage_compM_split_D_list`: at pattern `D` the replacement of
  the key packages by split key packages, over any list of names and for every adversary, does
  not change the acceptance. No hit term and no collision term enters.
* `advantage_splitPkg_D_F_le`, `advantage_compM_split_DF_list`: the return of the split key
  packages from `D` to `F`, one name at a time, costs `(q a + 1) ^ 2 * collProb I.u id` for the
  name `a` and no hit term.
* `advantage_gksIdeal_split_of_FD`: the two stages joined. The ideal game and the game with the
  names of a list split are at distance at most `BFD` plus the sum over the names of
  `(q a + 1) ^ 2 * collProb I.u id`, where `BFD` bounds the distance between the ideal game and
  the unsplit game with those names at pattern `D`.

## The distance to the unsplit game and the registration bound

* `regCost`, `run_support_count_le_cost`, `OracleAdv.run_flag_le_sum_of_cost`,
  `OracleAdv.run_flagWhen_le_sum_of_cost`: a flag bound along a count charged by the cost of the
  calls, for an adversary with `IsQueryBoundBy cost n`.
* `run_drawK_le_reg`, `bad_split_le_reg`, `advantage_splitPkg_D_F_le_reg`: the statements of
  `run_drawK_le`, `bad_split_le` and `advantage_splitPkg_D_F_le` for an adversary with at most `r`
  registrations, with the bound `(r + 1)² · collProb u id`. The log grows at registrations only
  (`keyStep_log`), and a query that is not a registration makes no collision of a sampled honest
  key (`keyStep_drawK_le_cost`).
* `isumOracle_apply_congr`, `isumOracle_D_F_agree`: the indexed sums of `compPat` at pattern `D`
  on a list of output names and at the last configuration agree off a hit and a collision of a
  sampled honest key at a name of the list (`hitIn`, `drawAny`). The state type of `compPat` is
  that of `comp` at every name, which `compM` does not have; `compM_ptOf_nil_eq` identifies the
  components of the unsplit game at `D` with `compPat`.
* `hitIn_flag_le`: the flag of `hitIn` in the run of the indexed sum under the reduction of the
  adversary (`isumAdv`) is set with probability at most `hitProbI`.
* `drawAt_flag_le`, `drawAny_flag_le`: the flag of the collisions at a name is set with
  probability at most `(r + 1)² · collProb I.u id` for an adversary of cost at most `r` at the
  name. The flag depends on the answer of the step, so the bound is a count of the log of the
  name along the run of the indexed sum and does not pass through `run_isum_flag_run`.
* `advantage_ideal_D_le`: the distance `hFD` of `advantage_gksIdeal_split_of_FD` is at most
  `hitProbI I Y + ∑ a ∈ todo, (r a + 1) ^ 2 * collProb I.u id`.
* `isumSim_isQueryBoundBy`, `freshRed_isQueryBoundBy`: a bound on the adversary of the indexed
  sum at a name is a bound on the reduction to the key package of the name.
* `advantage_compM_split_DF_list_gen`, `advantage_gksIdeal_split_of_FD_gen`: the two stages with
  a bound per name as a hypothesis.
* `advantage_gksIdeal_split_le_hit`, `advantage_gksIdeal_split_le_hit_reg`: the ideal game and the
  game with the names of a list split are at distance at most
  `hitProbI I Y + 2 * ∑ a ∈ todo, (q a + 1) ^ 2 * collProb I.u id`, where `q a` counts the queries
  of the reduction at `a` and, in the second form, its registrations.

## Open statements

1. The reading of the hit term of the TLS bound as `hitProbI` at `tlsInst π` needs
   `hitBadKS π = hitBadI (tlsInst π)`, which is stated outside this module.
2. Partner correspondence at the handshake: with `TrInj A.toTrOps`, two completed sessions `x ≠ y`
   with equal transcript up to server Finished in `done` are the client and the server of one
   protocol session with mutual peers; no share-collision term is needed, because the transcript
   contains the session identifier, both party identifiers and both shares. This is
   `trOf_partner` of the handshake square at the transcript algebra of the key-schedule
   algorithms, together with the invariant that every entry of `done` has the transcript form of
   the handler that wrote it. The converse, partners that complete have equal `done`, needs the
   source to answer one representative handle for the two source handles of the client and the
   server.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct map_le_map_fun)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

section Step

/-- An honest registration at a new handle of a key package that samples honest keys draws the
registered key from `u`, whatever key the query carries. -/
theorem keyStep_set_honest_new (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (k : Sec) (ht : σ.tab h = none) :
    keyStep (SQ := SQ) (SA := SA) u f dom true evl pat σ (.set h true k) =
      u.map fun k' => regK pat σ h true k' := by
  simp [keyStep, ht]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- The registration of a key whose value is not logged stores and logs it. -/
theorem regK_fresh (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) (hk : logHonP σ.log k = none) :
    regK (SA := SA) pat σ h hon k = (.hdl h, { σ with
      tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] }) := by
  unfold regK
  rw [hk]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- The registration of a key whose value is logged, at the pattern `F`, aborts and keeps the
state. -/
theorem regK_F_logged (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec)
    (hk : logHonP σ.log k ≠ none) : regK (SA := SA) .F σ h hon k = (.abort, σ) := by
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · exact absurd hl hk
  · simp [patAct]

/-- **An honest registration at a new handle of an output name**: the registered key is a draw
from `u`, the key carried by the query is ignored, and the draw is tested against the log
(pattern `F`): a draw whose value is logged aborts and keeps the state, any other draw is stored
and logged. -/
theorem keyStep_set_honest_F (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (k : Sec) (ht : σ.tab h = none) :
    keyStep (SQ := SQ) (SA := SA) u f dom true evl .F σ (.set h true k) =
      u.map fun k' => if logHonP σ.log k' = none then (.hdl h, { σ with
        tab := Function.update σ.tab h (some (k', true)), log := σ.log ++ [(h, k', true)] })
        else (.abort, σ) := by
  rw [keyStep_set_honest_new u f dom evl .F σ h k ht]
  refine congrArg (PMF.map · u) (funext fun k' => ?_)
  by_cases hk : logHonP σ.log k' = none
  · simp only [hk, ↓reduceIte]
    exact regK_fresh _ σ h true k' hk
  · simp only [hk, ↓reduceIte]
    exact regK_F_logged σ h true k' hk

/-- **The stored honest key is uniform**: a key `v` whose value is not logged is stored at the
new handle with probability `u v`. -/
theorem keyStep_set_honest_F_mass (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (k v : Sec) (ht : σ.tab h = none) (hv : logHonP σ.log v = none) :
    keyStep (SQ := SQ) (SA := SA) u f dom true evl .F σ (.set h true k)
      (.hdl h, { σ with
        tab := Function.update σ.tab h (some (v, true)), log := σ.log ++ [(h, v, true)] }) =
      u v := by
  rw [keyStep_set_honest_F u f dom evl σ h k ht, PMF.map_apply, tsum_eq_single v]
  · simp [hv]
  · intro x hx
    simp only [ite_eq_right_iff]
    intro heq
    exfalso
    split_ifs at heq with hc
    · simp only [Prod.mk.injEq, true_and, KPSt.mk.injEq] at heq
      obtain ⟨-, hl, -⟩ := heq
      simp only [List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, and_true,
        true_and] at hl
      exact hx hl.symm
    · simp at heq

end Step

section Stable

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- A registration keeps the entry of a handle that has one. -/
theorem regK_tab_stable (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h h' : GH N SH A) (hon : Bool)
    (k : Sec) (x : Sec × Bool) (hx : σ.tab h = some x) (hn : σ.tab h' = none) :
    (regK (SA := SA) pat σ h' hon k).2.tab h = some x := by
  have hne : h ≠ h' := fun e => by subst e; simp [hx] at hn
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · simpa [Function.update_of_ne hne] using hx
  · simp only
    rcases hp : patAct pat hon hon' with _ | w
    · simpa [Function.update_of_ne hne] using hx
    · exact hx

/-- **A handle is written once**: a step of a key package keeps the entry of a handle that has
one, so the key at a registered handle never changes. -/
theorem keyStep_tab_stable (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (x : Sec × Bool)
    (hx : σ.tab h = some x) (q : CQ N L SH SQ W A Hs Sec) :
    ∀ r ∈ (keyStep (SA := SA) u f dom ideal evl pat σ q).support, r.2.tab h = some x := by
  intro r hr
  cases q with
  | set h' hon k =>
    simp only [keyStep] at hr
    split at hr
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact hx
    · rename_i hn
      rw [PMF.support_map] at hr
      obtain ⟨k', -, rfl⟩ := hr
      exact regK_tab_stable pat σ h h' hon k' x hx hn
  | get h' =>
    simp only [keyStep] at hr
    split at hr <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hx)
  | has h' =>
    simp only [keyStep] at hr
    split at hr <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hx)
  | eval h' y =>
    simp only [keyStep] at hr
    repeat' split at hr
    all_goals
      first
      | (rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hx)
      | (rw [PMF.support_map] at hr
         obtain ⟨v, -, rfl⟩ := hr
         exact hx)
  | _ =>
    simp only [keyStep] at hr
    rw [PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hx

end Stable

section OutPkg

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- An output name has pattern `F` at the last configuration. -/
theorem cfgIdeal_P_of_out [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec) (n : N)
    (hout : I.G.out n = true) : (cfgIdeal I).P n = .F := by
  set hs₁ := I.srcs.map Hop.src ++
    I.order.flatMap (fun p => (if I.G.srcKeyed p then [Hop.dprf p] else []) ++ [Hop.prf p])
    with hhs₁
  have hsec : secondHops I = hs₁ ++ [Hop.pat I.saltB .D, Hop.pat I.G.out .F] := rfl
  unfold cfgIdeal
  rw [hsec, List.length_append, seqOf_append,
    (rfl : ([Hop.pat I.saltB .D, Hop.pat I.G.out .F] : List (Hop N)).length = 0 + 1 + 1)]
  simp [seqOf, Hop.apply, Cfg.pat, hout]

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **A step of the package of the output keys at the name `n`** is a step of the key package
of `n` at the last configuration, with the states of the other names unchanged. -/
theorem outPkg_oracle_key (n : N) (hn : outIx I (.key n)) (s : (outPkg I).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    (outPkg I).oracle () s ⟨⟨.key n, hn⟩, q⟩ =
      (keyStep (SA := SA) I.u (I.f n) (I.G.dom n) ((cfgIdeal I).I n) ((cfgIdeal I).E n)
        ((cfgIdeal I).P n) (s ⟨.key n, hn⟩).2 q).map fun r =>
        (⟨⟨.key n, hn⟩, r.1⟩, Function.update s ⟨.key n, hn⟩ (some (), r.2)) := by
  change (lazyStep (comp I (cfgIdeal I) (.key n)) (s ⟨.key n, hn⟩) q).map _ = _
  have hk : ∀ o : Option Unit, o.elim (PMF.pure ()) PMF.pure = PMF.pure () := by
    rintro (_ | ⟨⟩) <;> rfl
  simp only [lazyStep, comp, keyPkg, hk, PMF.pure_bind, PMF.map_comp, Function.comp_def]

/-- **An honest registration at the package of the output keys** (statement of independence): at
a handle without a key the registered key is a draw from `u`, tested against the log of the name
(pattern `F`), whatever key the query carries and whatever the states of the other names are.
The new state of the name is the state after the registration, and a collision of the draw
aborts and keeps the state. -/
theorem outPkg_set_honest (n : N) (hn : outIx I (.key n)) (hI : (cfgIdeal I).I n = true)
    (hP : (cfgIdeal I).P n = .F) (s : (outPkg I).State) (h : GH N SH A) (k : Sec)
    (ht : (s ⟨.key n, hn⟩).2.tab h = none) :
    (outPkg I).oracle () s ⟨⟨.key n, hn⟩, .set h true k⟩ =
      I.u.map fun k' =>
        (⟨⟨.key n, hn⟩, (regK (SA := SA) .F (s ⟨.key n, hn⟩).2 h true k').1⟩,
          Function.update s ⟨.key n, hn⟩
            (some (), (regK (SA := SA) .F (s ⟨.key n, hn⟩).2 h true k').2)) := by
  rw [outPkg_oracle_key, hI, hP, keyStep_set_honest_new I.u (I.f n) (I.G.dom n) _ _ _ h k ht,
    PMF.map_comp]
  rfl

/-- The registration of an honest key at a new handle does not read the key that the query
carries. -/
theorem outPkg_set_honest_irrel (n : N) (hn : outIx I (.key n)) (hI : (cfgIdeal I).I n = true)
    (s : (outPkg I).State) (h : GH N SH A) (k k' : Sec)
    (ht : (s ⟨.key n, hn⟩).2.tab h = none) :
    (outPkg I).oracle () s ⟨⟨.key n, hn⟩, .set h true k⟩ =
      (outPkg I).oracle () s ⟨⟨.key n, hn⟩, .set h true k'⟩ := by
  rw [outPkg_oracle_key, outPkg_oracle_key, hI,
    keyStep_set_honest_new I.u (I.f n) (I.G.dom n) _ _ _ h k ht,
    keyStep_set_honest_new I.u (I.f n) (I.G.dom n) _ _ _ h k' ht]

/-- **The hit event of the package of the output keys** (generic in the instance): the query
registers a dishonest key at a handle that has none, and the log of that name holds the value
with honest entries only. In the ideal game the log pattern of an output name is `F`, so such a
registration aborts. -/
noncomputable def hitBadI : (outPkg I).State → OQ I → Bool
  | s, ⟨⟨.key n, hn⟩, .set h false k⟩ =>
    let σ : KPSt N L SH W A Hs Sec := (s ⟨.key n, hn⟩).2
    (σ.tab h).isNone && decide (logHonP σ.log k = some true)
  | _, _ => false

/-- The package of the output keys with a sticky flag that a step sets when `hitBadI` holds of
the query and the state before it. -/
noncomputable def outPkgHit : KeyedGame (OQ I) (OA I) where
  Key := (outPkg I).Key
  State := (outPkg I).State × Bool
  keyDist := (outPkg I).keyDist
  oracle k s d := ((outPkg I).oracle k s.1 d).map fun x => (x.1, (x.2, s.2 || hitBadI I s.1 d))
  init := ((outPkg I).init, false)

/-- **A hit ends the game**: a dishonest registration at a handle without a key, whose value is
logged with honest entries only, is answered by `abort` and keeps the state of the name. -/
theorem outPkg_hit_abort (n : N) (hn : outIx I (.key n)) (hP : (cfgIdeal I).P n = .F)
    (s : (outPkg I).State) (h : GH N SH A) (k : Sec)
    (ht : (s ⟨.key n, hn⟩).2.tab h = none)
    (hk : logHonP (s ⟨.key n, hn⟩).2.log k = some true) :
    (outPkg I).oracle () s ⟨⟨.key n, hn⟩, .set h false k⟩ =
      PMF.pure (⟨⟨.key n, hn⟩, .abort⟩,
        Function.update s ⟨.key n, hn⟩ (some (), (s ⟨.key n, hn⟩).2)) := by
  rw [outPkg_oracle_key, hP]
  simp only [keyStep, ht, Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
  have e : regK (SA := SA) .F (s ⟨.key n, hn⟩).2 h false k = (.abort, (s ⟨.key n, hn⟩).2) :=
    regK_F_logged _ _ _ _ (by simp [hk])
  rw [e]

end OutPkg

section Relabel

/-- **The state of a key package with its honest keys relabelled** by `τ`: the honest entries of
the table and of the log carry `τ` of their key, the dishonest entries and the table of
evaluations are unchanged. -/
def relabelKP (τ : Sec → Sec) (σ : KPSt N L SH W A Hs Sec) : KPSt N L SH W A Hs Sec :=
  { σ with
    tab := fun h => (σ.tab h).map fun x => if x.2 then (τ x.1, true) else x
    log := σ.log.map fun e => if e.2.2 then (e.1, τ e.2.1, true) else e }

/-- The answer to a read with the honest key relabelled. -/
def relabelAns (τ : Sec → Sec) : CA N SH SA A Hs Sec → CA N SH SA A Hs Sec
  | .key k hon => .key (if hon then τ k else k) hon
  | a => a

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] [DecidableEq Hs] in
/-- The dishonest entries of a log are unchanged by relabelling the honest ones. -/
theorem any_dis_relabel (τ : Sec → Sec) (l : List (GH N SH A × Sec × Bool)) (k : Sec) :
    (l.map fun e => if e.2.2 then (e.1, τ e.2.1, true) else e).any
      (fun e => decide (e.2.1 = k) && !e.2.2) = l.any (fun e => decide (e.2.1 = k) && !e.2.2) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.any_cons, ih]
    rcases e with ⟨_, _, _ | _⟩ <;> simp

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] [DecidableEq Hs] in
/-- **The test of the log against a value that is not an honest key**: when neither the log nor
its relabelling holds the value with honest entries only, they give the same answer. -/
theorem logHonP_relabel_eq (τ : Sec → Sec) (l : List (GH N SH A × Sec × Bool)) (k : Sec)
    (h₁ : logHonP l k ≠ some true)
    (h₂ : logHonP (l.map fun e => if e.2.2 then (e.1, τ e.2.1, true) else e) k ≠ some true) :
    logHonP (l.map fun e => if e.2.2 then (e.1, τ e.2.1, true) else e) k = logHonP l k := by
  unfold logHonP at *
  rw [any_dis_relabel]
  by_cases hd : l.any (fun e => decide (e.2.1 = k) && !e.2.2) = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
    generalize (l.any fun e => decide (e.2.1 = k)) = a at h₁ ⊢
    generalize ((l.map fun e => if e.2.2 then (e.1, τ e.2.1, true) else e).any
      fun e => decide (e.2.1 = k)) = b at h₂ ⊢
    cases a <;> cases b <;> simp_all

/-- Relabelling the honest keys commutes with the registration of a dishonest key. -/
theorem relabelKP_put_dishonest (τ : Sec → Sec) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (d : Sec) :
    relabelKP τ { σ with
      tab := Function.update σ.tab h (some (d, false)), log := σ.log ++ [(h, d, false)] } =
    { relabelKP τ σ with
      tab := Function.update (relabelKP τ σ).tab h (some (d, false)),
      log := (relabelKP τ σ).log ++ [(h, d, false)] } := by
  simp only [relabelKP, KPSt.mk.injEq, and_true, List.map_append, List.map_cons, List.map_nil,
    Bool.false_eq_true, ↓reduceIte, and_true]
  funext h'
  by_cases e : h' = h
  · subst e
    simp
  · simp [Function.update_of_ne e]

/-- **Relabelling the honest keys leaves a dishonest registration unchanged, except at a value
that is an honest key.** A dishonest registration at a handle without a key, whose value `d` is
not logged with honest entries only in the state, nor in the state with its honest keys
relabelled, is the same step on both states: the step from the relabelled state is the
relabelling of the step from the state. The exceptions are the values with
`logHonP σ.log d = some true` (the hit event of `hitBadI`) and the relabelled keys. -/
theorem keyStep_set_dishonest_relabel (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (τ : Sec → Sec) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (d : Sec) (ht : σ.tab h = none) (h₁ : logHonP σ.log d ≠ some true)
    (h₂ : logHonP (relabelKP τ σ).log d ≠ some true) :
    keyStep (SQ := SQ) (SA := SA) u f dom true evl .F (relabelKP τ σ) (.set h false d) =
      (keyStep (SQ := SQ) (SA := SA) u f dom true evl .F σ (.set h false d)).map
        (Prod.map id (relabelKP τ)) := by
  have ht' : (relabelKP τ σ).tab h = none := by simp [relabelKP, ht]
  have hl : logHonP (relabelKP τ σ).log d = logHonP σ.log d := logHonP_relabel_eq τ σ.log d h₁ h₂
  simp only [keyStep, ht, ht', Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
  congr 1
  by_cases hn : logHonP σ.log d = none
  · rw [regK_fresh _ _ _ _ _ (by rw [hl]; exact hn), regK_fresh _ _ _ _ _ hn]
    exact congrArg (Prod.mk _) (relabelKP_put_dishonest τ σ h d).symm
  · rw [regK_F_logged _ _ _ _ (by rw [hl]; exact hn), regK_F_logged _ _ _ _ hn]
    rfl

/-- **A read of an honest key from the relabelled state** answers the relabelled key and keeps
the state. -/
theorem keyStep_get_relabel (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (ideal evl : Bool) (pat : Pat) (τ : Sec → Sec)
    (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) :
    keyStep (SQ := SQ) (SA := SA) u f dom ideal evl pat (relabelKP τ σ) (.get h) =
      (keyStep (SQ := SQ) (SA := SA) u f dom ideal evl pat σ (.get h)).map
        fun r => (relabelAns τ r.1, relabelKP τ r.2) := by
  rcases ht : σ.tab h with _ | ⟨k, hon⟩
  · simp [keyStep, relabelKP, ht, relabelAns, PMF.pure_map]
  · cases hon <;> simp [keyStep, relabelKP, ht, relabelAns, PMF.pure_map]

end Relabel

section Stable

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **A handle of an output name is written once in the package of the output keys**: a step of
any query keeps the entry of a handle that has one, so the key at a registered handle never
changes and a read of it always answers the same key. -/
theorem outPkg_tab_stable (n : N) (hn : outIx I (.key n)) (s : (outPkg I).State)
    (h : GH N SH A) (x : Sec × Bool) (hx : (s ⟨.key n, hn⟩).2.tab h = some x) (d : OQ I) :
    ∀ z ∈ ((outPkg I).oracle () s d).support, (z.2 ⟨.key n, hn⟩).2.tab h = some x := by
  obtain ⟨⟨i, hi⟩, q⟩ := d
  intro z hz
  obtain ⟨n', hni, -⟩ := id hi
  subst hni
  rw [outPkg_oracle_key] at hz
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  dsimp only
  by_cases e : n = n'
  · subst e
    have e2 : Function.update s (⟨.key n, hi⟩ : {j : Ix N // outIx I j}) (some (), r.2)
        ⟨.key n, hn⟩ = (some (), r.2) := Function.update_self _ _ _
    rw [e2]
    exact keyStep_tab_stable _ _ _ _ _ _ _ h x hx q r hr
  · have e' : (⟨.key n, hn⟩ : {j : Ix N // outIx I j}) ≠ ⟨.key n', hi⟩ := fun c => e (by
      simpa using congrArg (fun j => j.1) c)
    have e3 : Function.update s (⟨.key n', hi⟩ : {j : Ix N // outIx I j}) (some (), r.2)
        ⟨.key n, hn⟩ = s ⟨.key n, hn⟩ := Function.update_of_ne e' _ _
    rw [e3]
    exact hx

end Stable

section Shape

variable {α : Type}

/-- **A program that registers keys only at handles of `S`**: every `SET` that it asks is at a
handle of `S`. -/
def SetsIn (S : GH N SH A → Prop) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α → Prop
  | .ret _ => True
  | .rand _ k => ∀ x, SetsIn S (k x)
  | .query q k => (∀ h hon v, q.2 = .set h hon v → S h) ∧ ∀ a, SetsIn S (k a)

variable (S : GH N SH A → Prop)

theorem setsIn_refuse : SetsIn (L := L) (SQ := SQ) (W := W) (Hs := Hs) (SA := SA) S
    (refuse : Pg N L SH SQ SA W A Hs Sec) := trivial

theorem setsIn_hasK (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) (hk : SetsIn S k) :
    SetsIn S (hasK h k) := by
  unfold hasK
  simp only [SetsIn]
  refine ⟨fun h' hon v hq => (by cases hq), fun a => ?_⟩
  split
  · exact hk
  · trivial

theorem setsIn_evalK (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ s hon, SetsIn S (k s hon)) :
    SetsIn S (evalK h x k) := by
  unfold evalK
  simp only [SetsIn]
  refine ⟨fun h' hon v hq => (by cases hq), fun a => ?_⟩
  split
  · exact hk _ _
  · trivial

theorem setsIn_digK (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ d, SetsIn S (k d)) :
    SetsIn S (digK a k) := by
  unfold digK
  simp only [SetsIn]
  refine ⟨fun h' hon v hq => (by cases hq), fun x => ?_⟩
  split
  · exact hk _
  · trivial

theorem setsIn_getK (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ s hon, SetsIn S (k s hon)) : SetsIn S (getK h k) := by
  unfold getK
  simp only [SetsIn]
  refine ⟨fun h' hon v hq => (by cases hq), fun a => ?_⟩
  split
  · exact hk _ _
  · trivial

theorem setsIn_setK (h : GH N SH A) (hon : Bool) (v : Sec) (hS : S h) :
    SetsIn S (setK h hon v : Pg N L SH SQ SA W A Hs Sec) := by
  unfold setK fwd
  simp only [SetsIn]
  refine ⟨fun h' hon' v' hq => ?_, fun a => trivial⟩
  cases hq
  exact hS

end Shape

section Layer

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The expand step registers its key at the handle of its derivation**: the only registration
that `doXpd` asks is at `GH.xpd n h a`, the handle of the name, the parent handle and the
arguments. -/
theorem doXpd_setsIn (n : N) (h : GH N SH A) (a : A) :
    SetsIn (L := L) (SQ := SQ) (W := W) (Hs := Hs) (SA := SA) (fun g => g = GH.xpd n h a)
      (doXpd I n h a) := by
  unfold doXpd
  split
  · split
    · refine setsIn_hasK _ _ _ (setsIn_digK _ _ _ fun d => ?_)
      split
      · exact setsIn_evalK _ _ _ _ fun v hon => setsIn_setK _ _ _ _ rfl
      · exact setsIn_refuse _
    · exact setsIn_refuse _
  · split
    · exact setsIn_hasK _ _ _ (setsIn_digK _ _ _ fun d =>
        setsIn_evalK _ _ _ _ fun v hon => setsIn_setK _ _ _ _ rfl)
    · exact setsIn_refuse _
  · exact setsIn_refuse _

/-- **The extract step registers its key at a handle of its derivation**: the only registration
that `doXtr` asks is at a handle `GH.xtr n h₁ h₂'` with the salt handle `h₁` of the query. At a
source name `h₂'` is the handle of the representative that the source answers. -/
theorem doXtr_setsIn (n : N) (h₁ h₂ : GH N SH A) :
    SetsIn (L := L) (SQ := SQ) (W := W) (Hs := Hs) (SA := SA)
      (fun g => ∃ h₂', g = GH.xtr n h₁ h₂') (doXtr I n h₁ h₂) := by
  unfold doXtr
  split
  · split
    · exact setsIn_evalK _ _ _ _ fun v hon => setsIn_setK _ _ _ _ ⟨_, rfl⟩
    · exact setsIn_refuse _
  · split
    · exact setsIn_evalK _ _ _ _ fun v hon => setsIn_setK _ _ _ _ ⟨_, rfl⟩
    · exact setsIn_refuse _
  · split
    · split
      · refine setsIn_getK _ _ _ fun salt hon₁ => ?_
        simp only [SetsIn]
        refine ⟨fun h' hon v hq => (by cases hq), fun a => ?_⟩
        split
        · exact setsIn_setK _ _ _ _ ⟨_, rfl⟩
        · exact setsIn_refuse _
      · exact setsIn_refuse _
    · exact setsIn_refuse _
  · exact setsIn_refuse _

end Layer

/-- **A registration answers the handle that it registers**: the only handle that the answer of a
`SET` can name is the handle of the query. -/
theorem keyStep_set_ans (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) :
    ∀ r ∈ (keyStep (SQ := SQ) (SA := SA) u f dom ideal evl pat σ (.set h hon k)).support,
      ∀ h', r.1 = .hdl h' → h' = h := by
  intro r hr h' hh
  simp only [keyStep] at hr
  split at hr
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simpa using hh.symm
  · rw [PMF.support_map] at hr
    obtain ⟨k', -, rfl⟩ := hr
    unfold regK at hh
    dsimp only at hh
    split at hh
    · simpa using hh.symm
    · split at hh
      · simpa using hh.symm
      · split at hh <;> simp at hh

section Hit

/-- **The hit event of a key package**: the query registers a dishonest key at a handle that
has none, and the log holds the value with honest entries only. At pattern `F` such a
registration aborts, and at pattern `D` it logs two keys with one value. -/
def hitK (σ : KPSt N L SH W A Hs Sec) : CQ N L SH SQ W A Hs Sec → Bool
  | .set h false k => (σ.tab h).isNone && decide (logHonP σ.log k = some true)
  | _ => false

/-- The query registers an honest key at a handle that has none. -/
def freeHon (σ : KPSt N L SH W A Hs Sec) : CQ N L SH SQ W A Hs Sec → Bool
  | .set h true _ => (σ.tab h).isNone
  | _ => false

/-- The answer is `abort`. -/
def isAbort : CA N SH SA A Hs Sec → Bool
  | .abort => true
  | _ => false

/-- **The collision of a sampled honest key**: the query registers an honest key at a handle that
has none, and the step aborts or leaves a log with two keys with one value of which one is
honest. -/
def drawK (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (x : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) : Bool :=
  freeHon σ q && (isAbort x.1 || dupH x.2.log)

/-- **The probability of a hit** in the run of the key package at pattern `F` that samples honest
keys: the probability that the flagged run sets the flag of a dishonest registration at a handle
without a key whose value is logged with honest entries only. -/
noncomputable def hitProbKP (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen
    (fun (s : KPSt N L SH W A Hs Sec) (d : CQ N L SH SQ W A Hs Sec)
      (_ : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) => hitK s d = true)
    (keyStep (SA := SA) u f dom true evl .F)) Z (kpInit z, false)).toOuterMeasure
      {y | y.2.2 = true}

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- An honest registration at pattern `D` and at pattern `F` are the same step, or the step at
`F` aborts and the step at `D` logs two keys with one value. -/
theorem regK_hon_cases (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (k : Sec) :
    regK (SA := SA) .D σ h true k = regK .F σ h true k ∨
      (isAbort (regK (SA := SA) .F σ h true k).1 = true ∧
        dupH (regK (SA := SA) .D σ h true k).2.log = true) := by
  by_cases hl : logHonP σ.log k = none
  · exact Or.inl (by rw [regK_fresh _ _ _ _ _ hl, regK_fresh _ _ _ _ _ hl])
  · right
    refine ⟨by rw [regK_F_logged σ h true k hl]; rfl, ?_⟩
    obtain ⟨hon', hh⟩ : ∃ hon', logHonP σ.log k = some hon' := by
      cases e : logHonP σ.log k
      · exact absurd e hl
      · exact ⟨_, rfl⟩
    obtain ⟨e, he, hk, -⟩ := logHonP_some σ.log k hon' hh
    unfold regK
    rw [hh]
    cases hon' <;>
    · simp only [patAct, Bool.not_true, Bool.false_and, Bool.and_self, Bool.false_eq_true,
        ↓reduceIte]
      rw [dupH_append]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨e, he, by simp, hk⟩

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- A dishonest registration of a value that is not logged with honest entries only is the same
step at pattern `D` and at pattern `F`. -/
theorem regK_dis_agree (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (k : Sec)
    (hk : logHonP σ.log k ≠ some true) :
    regK (SA := SA) .D σ h false k = regK .F σ h false k := by
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · rfl
  · cases hon'
    · simp [patAct]
    · exact absurd hl hk

/-- **Patterns `D` and `F` are one step off the bad transitions**: a step that is not a hit and
not a collision of a sampled honest key has the same mass at pattern `D` and at pattern `F`. -/
theorem keyStep_D_F_agree (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (x : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hx : ¬ (hitK σ q = true ∨ drawK σ q x = true)) :
    keyStep u f dom true evl .D σ q x = keyStep u f dom true evl .F σ q x := by
  cases q with
  | set h hon k =>
    simp only [keyStep]
    rcases ht : σ.tab h with _ | y
    · cases hon
      · have hk : logHonP σ.log k ≠ some true := by
          intro hk
          exact hx (Or.inl (by simp [hitK, ht, hk]))
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, PMF.pure_map,
          regK_dis_agree (SA := SA) σ h k hk]
      · simp only [Bool.and_self, ↓reduceIte]
        have hfree : freeHon σ (CQ.set (SQ := SQ) h true k) = true := by simp [freeHon, ht]
        have hP : ¬ (isAbort x.1 = true ∨ dupH x.2.log = true) := fun hc =>
          hx (Or.inr (by simp [drawK, hfree, hc]))
        refine le_antisymm ?_ ?_
        · refine map_le_map_fun u _ _ (fun y => ¬ (isAbort y.1 = true ∨ dupH y.2.log = true))
            (fun k' hk' => ?_) x hP
          rcases regK_hon_cases (SA := SA) σ h k' with e | e
          · exact e.symm
          · exact absurd (Or.inr e.2) hk'
        · refine map_le_map_fun u _ _ (fun y => ¬ (isAbort y.1 = true ∨ dupH y.2.log = true))
            (fun k' hk' => ?_) x hP
          rcases regK_hon_cases (SA := SA) σ h k' with e | e
          · exact e
          · exact absurd (Or.inl e.1) hk'
    · rfl
  | _ => simp [keyStep]

end Hit

section HitRun

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A key with the value `k` is not in a log that does not report `k`. -/
theorem logHonP_none_ne (l : List (GH N SH A × Sec × Bool)) (k : Sec) (h : logHonP l k = none)
    (e : GH N SH A × Sec × Bool) (he : e ∈ l) : e.2.1 ≠ k := by
  intro hk
  unfold logHonP at h
  split_ifs at h with h1 h2
  exact h2 (List.any_eq_true.2 ⟨e, he, by simp [hk]⟩)

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- **Pattern `F` keeps a log free of two keys with one value** of which one is honest. -/
theorem regK_F_dupH (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec)
    (hσ : dupH σ.log = false) : dupH (regK (SA := SA) .F σ h hon k).2.log = false := by
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · simp only
    rw [dupH_append, hσ, Bool.false_or, Bool.eq_false_iff]
    intro hc
    obtain ⟨e', he', hk⟩ := List.any_eq_true.1 hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact logHonP_none_ne σ.log k hl e' he' hk.2
  · simp [patAct, hσ]

/-- A step of the key package at pattern `F` that samples honest keys keeps a log free of two
keys with one value of which one is honest. -/
theorem keyStep_F_dupH (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hσ : dupH σ.log = false) :
    ∀ y ∈ (keyStep (SA := SA) u f dom true evl .F σ q).support, dupH y.2.log = false := by
  intro y hy
  rcases keyStep_log (SA := SA) u f dom true evl .F σ q y hy with e | ⟨h, hon, k, k', hq, ht, -, e⟩
  · rw [e]
    exact hσ
  · subst hq
    simp only [keyStep, ht] at hy
    obtain ⟨k'', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    exact regK_F_dupH σ h hon k'' hσ

/-- **A sampled honest key collides with a logged key** with probability at most the length of
the log times the collision probability of the sampler. -/
theorem keyStep_drawK_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hσ : dupH σ.log = false) :
    (keyStep (SA := SA) u f dom true evl .F σ q).toOuterMeasure
        {x | drawK (SA := SA) σ q x = true} ≤
      σ.log.length * collProb u id := by
  by_cases hq : ∃ h k, q = .set h true k ∧ σ.tab h = none
  · obtain ⟨h, k, rfl, ht⟩ := hq
    simp only [keyStep, ht, Bool.and_self, ↓reduceIte, PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure_mono _ ?_).trans
      ((toOuterMeasure_mem_list_le u (σ.log.map fun e => e.2.1)).trans (by simp))
    rintro k' ⟨hk', -⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hk'
    by_contra hn
    have hl : logHonP σ.log k' = none := by
      by_contra hne
      obtain ⟨hon', hh⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨e, he, hek, -⟩ := logHonP_some σ.log k' hon' hh
      exact hn (List.mem_map.2 ⟨e, he, hek⟩)
    have hd := regK_F_dupH (SA := SA) σ h true k' hσ
    rw [regK_fresh _ _ _ _ _ hl] at hk' hd
    simp [drawK, isAbort, hd] at hk'
  · have hfree : ∀ x, drawK (SA := SA) σ q x = false := by
      intro x
      have : freeHon σ q = false := by
        cases q with
        | set h hon k =>
          cases hon
          · rfl
          · change (σ.tab h).isNone = false
            cases hh : σ.tab h with
            | none => exact absurd hh fun e => hq ⟨h, k, rfl, e⟩
            | some _ => rfl
        | _ => rfl
      simp [drawK, this]
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_]
    · exact zero_le
    rw [Set.disjoint_left]
    intro z _ hd
    simp only [Set.mem_ofPred_eq] at hd
    rw [hfree z] at hd
    exact Bool.false_ne_true hd

/-- **The collisions of sampled honest keys** set their flag in the run of the key package at
pattern `F` with probability at most `(q + 1)² · collProb u id` after `q` queries. -/
theorem run_drawK_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : Z.IsQueryBound q) :
    (OracleAdv.run (OracleAdv.flagWhen
      (fun (s : KPSt N L SH W A Hs Sec) (d : CQ N L SH SQ W A Hs Sec)
        (x : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) => drawK s d x = true)
      (keyStep (SA := SA) u f dom true evl .F)) Z (kpInit z, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  have h0 : (kpInit (L := L) (W := W) (Hs := Hs) z).log.length ≤ 1 := by
    cases z <;> simp [kpInit]
  have hd0 : dupH (kpInit (L := L) (W := W) (Hs := Hs) z).log = false := by
    cases z <;> simp [kpInit, dupH]
  refine (OracleAdv.run_flagWhen_le_sum_of_inv (keyStep (SA := SA) u f dom true evl .F)
    (fun s d x => drawK s d x = true) (fun σ => dupH σ.log = false) (fun σ => σ.log.length) 1
    (fun m => (m : ℝ≥0∞) * collProb u id) (fun a b h => by dsimp only; gcongr)
    (fun s d hs x hx => ⟨keyStep_F_dupH u f dom evl s d hs x hx, ?_⟩)
    (fun s d hs => keyStep_drawK_le u f dom evl s d hs) Z q hq (kpInit z) hd0).trans ?_
  · rcases keyStep_log (SA := SA) u f dom true evl .F s d x hx with e | ⟨_, _, _, _, _, _, _, e⟩
    · simp [e]
    · simp [e]
  · calc ∑ i ∈ Finset.range q,
          ((((kpInit (L := L) (W := W) (Hs := Hs) z).log.length + i * 1 : ℕ) : ℝ≥0∞) *
            collProb u id)
        ≤ ∑ _i ∈ Finset.range q, (((q : ℝ≥0∞) + 1) * collProb u id) :=
          Finset.sum_le_sum fun i hi => by
            have := Finset.mem_range.mp hi
            have h1 : ((((kpInit (L := L) (W := W) (Hs := Hs) z).log.length + i * 1 : ℕ) :
                ℝ≥0∞)) ≤ (q : ℝ≥0∞) + 1 := by
              exact_mod_cast (by omega : (kpInit (L := L) (W := W) (Hs := Hs) z).log.length +
                i * 1 ≤ q + 1)
            gcongr
      _ = (q : ℝ≥0∞) * (((q : ℝ≥0∞) + 1) * collProb u id) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((q : ℝ≥0∞) + 1) * (((q : ℝ≥0∞) + 1) * collProb u id) := by
          gcongr
          exact le_self_add
      _ = ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := by ring

/-- The acceptance of a run as the measure of the output event. -/
theorem accept_eq_outer {S R Q : Type} (O : S → Q → PMF (R × S)) (Z : OracleAdv Q R Bool) (s : S) :
    ((OracleAdv.run O Z s).map Prod.fst) true =
      (OracleAdv.run O Z s).toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- **The ideal key package against the split key package, for every adversary.** With
`hitProbKP` the probability that the flagged run of the key package at pattern `F` sets the flag
of a hit, the acceptances differ by at most `hitProbKP + freshBound u q` for an adversary that
asks at most `q` queries. The hit term replaces the phase condition of `keyPkg_split_le`. The
proof passes through pattern `D`: the
key package at `D` and at `F` differ by the hit and by the collisions of sampled honest keys
(`(q + 1)² · collProb u id`), the key package and the split key package at `D` accept alike, and
the split key package at `D` and at `F` differ by `(q + 1)² · collProb u id`. -/
theorem keyPkg_split_hit_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : Z.IsQueryBound q) :
    KeyedGame.advantage (keyPkg u f dom z true evl .F) (splitPkg u u f dom z evl .F) Z ≤
      hitProbKP u f dom z evl Z + freshBound u q := by
  have h1 := OracleAdv.run_gap_le_flagWhen
    (fun (s : KPSt N L SH W A Hs Sec) (d : CQ N L SH SQ W A Hs Sec)
      (x : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) => hitK s d = true ∨ drawK s d x = true)
    (keyStep (SA := SA) u f dom true evl .D) (keyStep u f dom true evl .F)
    (fun s d x hx => keyStep_D_F_agree u f dom evl s d x hx) Z (kpInit z) {true}
  have h1' : absDiff (((OracleAdv.run (keyStep (SA := SA) u f dom true evl .D) Z
        (kpInit z)).map Prod.fst) true)
      (((OracleAdv.run (keyStep (SA := SA) u f dom true evl .F) Z (kpInit z)).map Prod.fst)
        true) ≤ hitProbKP u f dom z evl Z + ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
    rw [accept_eq_outer, accept_eq_outer]
    exact le_trans h1 ((OracleAdv.run_flagWhen_or_le (keyStep (SA := SA) u f dom true evl .F)
      (fun s d _ => hitK s d = true) (fun s d x => drawK s d x = true) Z (kpInit z)).trans
      (add_le_add le_rfl (run_drawK_le u f dom z evl Z q hq)))
  have h2 := accept_absDiff_le_bad (splitStep (SA := SA) u u f dom evl .D)
    (splitStep u u f dom evl .F) (fun σ => dupH σ.log)
    (splitStep_dupH_mono u u f dom evl .D)
    (fun σ d y _ hy => splitStep_D_le_F u u f dom evl σ d y hy) Z (kpInit z)
  have h3 := accept_keyStep_eq_split u f dom evl Z (kpInit z)
  have h5 := bad_split_le u f dom evl Z q hq z
  have ha₁ : (keyPkg (SQ := SQ) (SA := SA) u f dom z true evl .F).accept Z =
      ((OracleAdv.run (keyStep u f dom true evl .F) Z (kpInit z)).map Prod.fst) true := by
    change ((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (keyStep u f dom true evl .F) Z (kpInit z)).map Prod.fst) true = _
    rw [PMF.pure_bind]
  have ha₂ : (splitPkg (SQ := SQ) (SA := SA) u u f dom z evl .F).accept Z =
      ((OracleAdv.run (splitStep u u f dom evl .F) Z (kpInit z)).map Prod.fst) true := by
    change ((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (splitStep u u f dom evl .F) Z (kpInit z)).map Prod.fst) true = _
    rw [PMF.pure_bind]
  unfold KeyedGame.advantage freshBound
  rw [ha₁, ha₂]
  refine (absDiff_triangle _
    (((OracleAdv.run (keyStep u f dom true evl .D) Z (kpInit z)).map Prod.fst) true) _).trans ?_
  have hB : absDiff
      (((OracleAdv.run (keyStep (SA := SA) u f dom true evl .D) Z (kpInit z)).map Prod.fst) true)
      (((OracleAdv.run (splitStep (SA := SA) u u f dom evl .F) Z (kpInit z)).map Prod.fst) true) ≤
      ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
    rw [h3]
    exact h2.trans h5
  rw [absDiff_comm] at h1'
  calc _ ≤ (hitProbKP u f dom z evl Z + ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id) +
        ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := add_le_add h1' hB
    _ = _ := by ring

end HitRun

section Registrations

/-- **The cost of a query for a registration bound**: one for the registration of a key and zero
for the other queries. The log of a key package grows only at registrations. -/
def regCost : CQ N L SH SQ W A Hs Sec → ℕ
  | .set _ _ _ => 1
  | _ => 0

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem regCost_le_one (q : CQ N L SH SQ W A Hs Sec) : regCost q ≤ 1 := by
  cases q <;> simp [regCost]

/-- **A counter that a call raises by at most the cost of the call** is raised by at most
the bound of the cost in a run. -/
theorem run_support_count_le_cost {S Q R β : Type} (O : S → Q → PMF (R × S)) (c : S → ℕ)
    (cost : Q → ℕ) (hO : ∀ σ d, ∀ x ∈ (O σ d).support, c x.2 ≤ c σ + cost d)
    (Z : OracleAdv Q R β) (n : ℕ) (hZ : Z.IsQueryBoundBy cost n) (σ : S) :
    ∀ x ∈ (OracleAdv.run O Z σ).support, c x.2 ≤ c σ + n := by
  induction Z generalizing n σ with
  | ret a =>
    intro x hx
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact Nat.le_add_right _ _
  | rand p k ih =>
    intro x hx
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact ih b n (hZ b) σ x hx
  | query d k ih =>
    intro x hx
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨hc, hk⟩ := hZ
    have h1 := ih y.1 (n - cost d) (hk y.1) y.2 x hx
    have h2 := hO σ d y hy
    omega

/-- **Flag probability of a run along a count charged by the cost of the calls.** Let a call of
cost at most one from an unflagged state satisfying `I` set the flag with probability at most
`cost d * c (len t)` for a monotone `c`, and let each of its unflagged successors satisfy `I`
and have `len` at most `len t + cost d`. An adversary whose total cost is at most `n` sets the
flag with probability at most `∑ i < n, c (len t + i)`. A call of cost zero sets no flag and
keeps `len`. -/
theorem _root_.CatCrypt.Crypto.OracleAdv.run_flag_le_sum_of_cost {D R σ α : Type}
    (O : σ × Bool → D → PMF (R × (σ × Bool))) (I : σ → Prop) (len : σ → ℕ) (c : ℕ → ℝ≥0∞)
    (hc : Monotone c) (cost : D → ℕ) (hcost : ∀ d, cost d ≤ 1)
    (hstep : ∀ t d, I t →
      (O (t, false) d).toOuterMeasure {x | x.2.2 = true} ≤ (cost d : ℝ≥0∞) * c (len t))
    (hlen : ∀ t d, I t → ∀ x ∈ (O (t, false) d).support, x.2.2 = false →
      I x.2.1 ∧ len x.2.1 ≤ len t + cost d)
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBoundBy cost n) (t : σ) (ht : I t) :
    (OracleAdv.run O A (t, false)).toOuterMeasure {x | x.2.2 = true} ≤
      ∑ i ∈ Finset.range n, c (len t + i) := by
  induction A generalizing n t with
  | ret a => simp [PMF.toOuterMeasure_pure_apply]
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (OracleAdv.run O (k b) (t, false)).toOuterMeasure _
        ≤ ∑' b, p b * ∑ i ∈ Finset.range n, c (len t + i) :=
          tsum_le_tsum fun b => by gcongr; exact ih b n (hA b) t ht
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    obtain ⟨hcd, hk⟩ := hA
    set T : ℝ≥0∞ := ∑ i ∈ Finset.range (n - cost d), c (len t + cost d + i) with hT
    rw [OracleAdv.run_query, PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ x : R × (σ × Bool), O (t, false) d x *
        (OracleAdv.run O (k x.1) x.2).toOuterMeasure {x | x.2.2 = true} ≤
        O (t, false) d x * ((if x.2.2 = true then 1 else 0) + T) := by
      intro x
      by_cases hx : x ∈ (O (t, false) d).support
      · gcongr
        obtain ⟨r, t', fl⟩ := x
        cases fl with
        | true =>
          exact ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))).trans
            (by simp)
        | false =>
          simp only [Bool.false_eq_true, ite_false, zero_add]
          obtain ⟨hI', hlen'⟩ := hlen t d ht _ hx rfl
          refine (ih r (n - cost d) (hk r) t' hI').trans (Finset.sum_le_sum fun i _ => hc ?_)
          simp only at hlen'
          omega
      · simp_all [zero_mul]
    calc ∑' x, O (t, false) d x * (OracleAdv.run O (k x.1) x.2).toOuterMeasure {x | x.2.2 = true}
        ≤ ∑' x, O (t, false) d x * ((if x.2.2 = true then 1 else 0) + T) :=
          tsum_le_tsum hterm
      _ = (O (t, false) d).toOuterMeasure {x | x.2.2 = true} + T := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_eq_tsum_ite]
      _ ≤ (cost d : ℝ≥0∞) * c (len t) + T := by gcongr; exact hstep t d ht
      _ ≤ ∑ i ∈ Finset.range n, c (len t + i) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hcost d) with h0 | h1
          · rw [hT, h0]
            simp
          · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            rw [hT, h1, Finset.sum_range_succ']
            simp only [Nat.cast_one, one_mul, Nat.add_sub_cancel, add_zero]
            rw [add_comm]
            refine add_le_add (Finset.sum_le_sum fun i _ => le_of_eq ?_) le_rfl
            congr 1
            omega

/-- **A bad flag along a count charged by the cost of the calls.** The form of
`run_flag_le_sum_of_cost` for `flagWhen bad O`: a call of cost at most one makes a bad
transition with probability at most `cost d * c (Ψ s)`, and reaches states satisfying `I` with `Ψ`
at most `Ψ s + cost d`. -/
theorem _root_.CatCrypt.Crypto.OracleAdv.run_flagWhen_le_sum_of_cost {D R σ α : Type}
    (O : σ → D → PMF (R × σ)) (bad : σ → D → R × σ → Prop) [∀ s d x, Decidable (bad s d x)]
    (I : σ → Prop) (Ψ : σ → ℕ) (c : ℕ → ℝ≥0∞) (hc : Monotone c) (cost : D → ℕ)
    (hcost : ∀ d, cost d ≤ 1)
    (hI : ∀ s d, I s → ∀ x ∈ (O s d).support, I x.2 ∧ Ψ x.2 ≤ Ψ s + cost d)
    (hbad : ∀ s d, I s → (O s d).toOuterMeasure {x | bad s d x} ≤ (cost d : ℝ≥0∞) * c (Ψ s))
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBoundBy cost n) (s : σ) (hs : I s) :
    (OracleAdv.run (OracleAdv.flagWhen bad O) A (s, false)).toOuterMeasure {y | y.2.2 = true} ≤
      ∑ i ∈ Finset.range n, c (Ψ s + i) := by
  refine OracleAdv.run_flag_le_sum_of_cost (OracleAdv.flagWhen bad O) I Ψ c hc cost hcost
    (fun t d ht => ?_) (fun t d ht x hx _ => ?_) A n hA s hs
  · rw [OracleAdv.flagWhen, PMF.toOuterMeasure_map_apply]
    refine (le_of_eq (congrArg _ ?_)).trans (hbad t d ht)
    ext x
    simp
  · simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
    obtain ⟨x₀, h₀, rfl⟩ := hx
    exact hI t d ht x₀ h₀

/-- **A sampled honest key collides with a logged key**, charged by registrations: a query that
is not a registration makes no collision, and a registration collides with probability at most
the length of the log times the collision probability of the sampler. -/
theorem keyStep_drawK_le_cost (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (hσ : dupH σ.log = false) :
    (keyStep (SA := SA) u f dom true evl .F σ q).toOuterMeasure
        {x | drawK (SA := SA) σ q x = true} ≤
      (regCost q : ℝ≥0∞) * (σ.log.length * collProb u id) := by
  by_cases hq : ∃ h hon k, q = .set h hon k
  · obtain ⟨h, hon, k, rfl⟩ := hq
    simpa [regCost] using keyStep_drawK_le (SA := SA) u f dom evl σ (.set h hon k) hσ
  · have hz : ∀ x, drawK (SA := SA) σ q x = false := by
      intro x
      cases q with
      | set h hon k => exact absurd ⟨h, hon, k, rfl⟩ hq
      | _ => simp [drawK, freeHon]
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_]
    · exact zero_le
    rw [Set.disjoint_left]
    intro y _ hd
    simp only [Set.mem_ofPred_eq] at hd
    rw [hz y] at hd
    exact Bool.false_ne_true hd

/-- **The collisions of sampled honest keys, counted by registrations.** In the run of the key
package at pattern `F` that samples honest keys, the collisions of sampled honest keys set their
flag with probability at most `(r + 1)² · collProb u id` for an adversary with at most `r`
registrations. The log grows at registrations only, so `r` registrations bound the length of the
log by `r + 1`. The queries that are not registrations cost nothing. -/
theorem run_drawK_le_reg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (r : ℕ)
    (hr : Z.IsQueryBoundBy regCost r) :
    (OracleAdv.run (OracleAdv.flagWhen
      (fun (s : KPSt N L SH W A Hs Sec) (d : CQ N L SH SQ W A Hs Sec)
        (x : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) => drawK s d x = true)
      (keyStep (SA := SA) u f dom true evl .F)) Z (kpInit z, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ ((r : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  have h0 : (kpInit (L := L) (W := W) (Hs := Hs) z).log.length ≤ 1 := by
    cases z <;> simp [kpInit]
  have hd0 : dupH (kpInit (L := L) (W := W) (Hs := Hs) z).log = false := by
    cases z <;> simp [kpInit, dupH]
  refine (OracleAdv.run_flagWhen_le_sum_of_cost (keyStep (SA := SA) u f dom true evl .F)
    (fun s d x => drawK s d x = true) (fun σ => dupH σ.log = false) (fun σ => σ.log.length)
    (fun m => (m : ℝ≥0∞) * collProb u id) (fun a b h => by dsimp only; gcongr) regCost
    regCost_le_one (fun s d hs x hx => ⟨keyStep_F_dupH u f dom evl s d hs x hx, ?_⟩)
    (fun s d hs => keyStep_drawK_le_cost u f dom evl s d hs) Z r hr (kpInit z) hd0).trans ?_
  · rcases keyStep_log (SA := SA) u f dom true evl .F s d x hx with e | ⟨_, _, _, _, hq, _, _, e⟩
    · simp [e]
    · subst hq
      simp [e, regCost]
  · calc ∑ i ∈ Finset.range r,
          ((((kpInit (L := L) (W := W) (Hs := Hs) z).log.length + i : ℕ) : ℝ≥0∞) *
            collProb u id)
        ≤ ∑ _i ∈ Finset.range r, (((r : ℝ≥0∞) + 1) * collProb u id) :=
          Finset.sum_le_sum fun i hi => by
            have := Finset.mem_range.mp hi
            have h1 : ((((kpInit (L := L) (W := W) (Hs := Hs) z).log.length + i : ℕ) :
                ℝ≥0∞)) ≤ (r : ℝ≥0∞) + 1 := by
              exact_mod_cast (by omega : (kpInit (L := L) (W := W) (Hs := Hs) z).log.length +
                i ≤ r + 1)
            gcongr
      _ = (r : ℝ≥0∞) * (((r : ℝ≥0∞) + 1) * collProb u id) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((r : ℝ≥0∞) + 1) * (((r : ℝ≥0∞) + 1) * collProb u id) := by
          gcongr
          exact le_self_add
      _ = ((r : ℝ≥0∞) + 1) ^ 2 * collProb u id := by ring

/-- **The log of the split key package at pattern `D` holds two keys with one value of which one
is honest with probability at most `(r + 1)² · collProb u id`** for an adversary with at most `r`
registrations. The statement of `bad_split_le` with the queries counted by registrations. -/
theorem bad_split_le_reg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (r : ℕ)
    (hr : Z.IsQueryBoundBy regCost r) (z : Option (GH N SH A × Sec)) :
    ((OracleAdv.run (splitStep u u f dom evl .D) Z (kpInit z)).map
        fun x => dupH x.2.log) true ≤ ((r : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  have hF := run_bind_fill (splitStep (SA := SA) u u f dom evl .D) (fillSt u)
    (fun σ d => splitStep_fill u f dom evl σ d) Z (kpInit z)
  rw [fillSt_kpInit, PMF.pure_bind] at hF
  have hlen := run_support_count_le_cost (splitStep (SA := SA) u u f dom evl .D)
    (fun σ => σ.log.length) regCost (fun σ d x hx => by
      obtain ⟨z', hz', hl⟩ := splitStep_log u u f dom evl .D σ d x hx
      rcases keyStep_log u f dom true evl .D σ d z' hz' with e | ⟨h', hon, k, k', hq, _, _, e⟩
      · simp only [hl, e]; omega
      · subst hq
        simp [hl, e, regCost]) Z r hr (kpInit z)
  have h0 : (kpInit (L := L) (W := W) (Hs := Hs) z).log.length ≤ 1 := by
    cases z <;> simp [kpInit]
  rw [hF, PMF.map_bind]
  refine bind_apply_le_of_support _ _ _ _ fun x hx => ?_
  simp only [fillSt, PMF.map_comp, Function.comp_def]
  refine (fillLog_dupH_le u x.2.log).trans ?_
  gcongr
  have := hlen x hx
  exact_mod_cast (show x.2.log.length ≤ r + 1 by omega)

end Registrations

section HitLift

variable [Fintype N]

/-- **The hit event of the output keys at a name is the hit event of its key package.** -/
theorem hitBadI_key (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (hn : outIx I (.key n))
    (s : (outPkg I).State) (q : CQ N L SH SQ W A Hs Sec) :
    hitBadI I s ⟨⟨.key n, hn⟩, q⟩ = hitK (s ⟨.key n, hn⟩).2 q := by
  cases q with
  | set h hon k => cases hon <;> simp [hitBadI, hitK]
  | _ => simp [hitBadI, hitK]

/-- **Replacing the key package of `n` by the split key package, over a family of components.**
Let the component of `n` in `K` be the key package with pattern `F` that samples honest keys.
For every adversary `Y` whose reduction to the key package of `n` asks at most `q` queries,
the game over `K` and the game over `K` with the split key package at `n` differ by at most
the probability of a hit in the run of the reduction against the key package, plus
`freshBound I.u q`. -/
theorem advantage_gksOf_split_hit_le (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) (n : N)
    (E : Bool)
    (hK : K (.key n) = keyPkg I.u (I.f n) (I.G.dom n) (I.zeroOf n) true E .F)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : (freshRed I K n Y).IsQueryBound q) :
    KeyedGame.advantage (gksOf I K)
      (gksOf I (Function.update K (.key n)
        (splitPkg I.u I.u (I.f n) (I.G.dom n) (I.zeroOf n) E .F))) Y ≤
      hitProbKP I.u (I.f n) (I.G.dom n) (I.zeroOf n) E (freshRed I K n Y) +
        freshBound I.u q := by
  have hk := keyPkg_split_hit_le I.u (I.f n) (I.G.dom n) (I.zeroOf n) E (freshRed I K n Y) q hq
  rw [← hK] at hk
  rw [advantage_gksOf]
  exact hk

/-- **The ideal key-schedule game against the game with the split key package at an output
name** (the run-level theorem of the key-schedule game). Let `n` be an output name whose honest
keys are sampled at the last configuration. For every adversary `Y` whose reduction to the key
package of `n` asks at most `q` queries,
```
advantage (gksIdeal I) (gksFresh I n) Y ≤
  hitProbKP I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n)
    (freshRed I (comp I (cfgIdeal I)) n Y) + freshBound I.u q,
```
with `freshBound I.u q = 2 * ((q + 1) ^ 2 * collProb I.u id)`. The terms are the probability of a
hit (a dishonest registration at a handle without a key whose value is logged with honest entries
only) in the run of the reduction against the key package of `n`, and the collisions of sampled
honest keys with logged keys: `(q + 1) ^ 2 * collProb I.u id` in the step from the key package at
pattern `F` to the key package at pattern `D`, and the same in the step from the split key
package at `D` to the split key package at `F`. No condition on the order of the queries enters,
and no name needs to be free of children. -/
theorem gksIdeal_fresh_hit_le (I : KDInst N L SH SQ SA W A Hs Sec) (n : N)
    (hout : I.G.out n = true) (hI : (cfgIdeal I).I n = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : (freshRed I (comp I (cfgIdeal I)) n Y).IsQueryBound q) :
    KeyedGame.advantage (gksIdeal I) (gksFresh I n) Y ≤
      hitProbKP I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n)
        (freshRed I (comp I (cfgIdeal I)) n Y) + freshBound I.u q := by
  have hP := cfgIdeal_P_out I n hout
  have hc : comp I (cfgIdeal I) (.key n) =
      keyPkg I.u (I.f n) (I.G.dom n) (I.zeroOf n) true ((cfgIdeal I).E n) .F := by
    change keyPkg _ _ _ _ _ _ _ = _
    rw [hI, hP]
  have hg : (gksIdeal I).accept Y = (gksOf I (comp I (cfgIdeal I))).accept Y :=
    (sim_accept_eq I Y).symm
  have h := advantage_gksOf_split_hit_le I (comp I (cfgIdeal I)) n ((cfgIdeal I).E n) hc Y q hq
  unfold KeyedGame.advantage at h ⊢
  rw [hg]
  exact h

end HitLift

section HitBridge

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The hit of the key package of `n` as a flag of the hub**: at a query of the name `n`, the hit
event `hitK` of the component of the hub at the last configuration, and no flag at any other
name. -/
def hitAtKey (n : N) : (j : Ix N) → (comp I (cfgIdeal I) j).State →
    CQ N L SH SQ W A Hs Sec → Bool
  | .key m, σ, q => decide (m = n) && hitK (σ : KPSt N L SH W A Hs Sec) q
  | _, _, _ => false

/-- **The hit probability of the ideal game**: the probability that the sticky flag of
`outPkgHit I` is set in the run of `Y` against the package of the output keys under the
simulator. -/
noncomputable def hitProbI
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  ((outPkgHit I).keyDist.bind fun k =>
    (OracleAdv.run (((outPkgHit I).over (ksSim I)).oracle k) Y
      ((outPkgHit I).over (ksSim I)).init).map fun x => x.2.2.2) true

/-- **The hit probability of the ideal game as a flagged run.** The flag of `outPkgHit I` in the run
of `Y` against the package of the output keys under the simulator is the flag of the run of
`outPkgHit I` against the reduction of `Y` through the adversary's interface, the layer of every
name and `hubSim`. -/
theorem hitProbI_eq (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    hitProbI I Y =
      ((OracleAdv.run ((outPkgHit I).oracle ())
        ((hubSim I).simRed ((layer I allN).simRed ((outL I).simRed Y)))
        (outPkgHit I).init).map (fun x => (x.1, x.2.2))).toOuterMeasure {y | y.2 = true} := by
  have hr := run_simRed_state (ksSim I) ((outPkgHit I).oracle ()) Y (outPkgHit I).init
  have hs : (ksSim I).simRed Y =
      (hubSim I).simRed ((layer I allN).simRed ((outL I).simRed Y)) := by
    unfold ksSim
    rw [OProt.simRed_link, OProt.simRed_link]
  rw [hs] at hr
  rw [hr, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  unfold hitProbI
  have hk : ∀ g : (outPkgHit I).Key → PMF Bool, (outPkgHit I).keyDist.bind g = g () :=
    fun g => PMF.pure_bind () g
  rw [hk, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- The flag `hitAtKey I n` is not set at a name other than the key package of `n`. -/
theorem hitAtKey_eq_false (n : N) (j : Ix N) (hj : j ≠ .key n)
    (σ : (comp I (cfgIdeal I) j).State) (q : CQ N L SH SQ W A Hs Sec) :
    hitAtKey I n j σ q = false := by
  cases j with
  | hash => rfl
  | src m => rfl
  | key m =>
    have : m ≠ n := fun e => hj (e ▸ rfl)
    simp [hitAtKey, this]

/-- The oracle of a flagged game is the oracle with the flag of the transitions `bad`. -/
theorem flagged_eq_flagWhen {Q₀ A₀ : Type} (G : KeyedGame Q₀ A₀) (bad : G.State → Q₀ → Bool)
    (k : G.Key) :
    (G.flagged bad).oracle k =
      OracleAdv.flagWhen (fun s d (_ : A₀ × G.State) => bad s d = true) (G.oracle k) := by
  funext st d
  simp [KeyedGame.flagged, OracleAdv.flagWhen]

/-- **The hit term of the fresh-key bound is at most the hit probability of the ideal game.**
Let `n` be an output name whose honest keys are sampled at the last configuration. The probability
that the flagged run of the key package of `n` sets its flag against the reduction `freshRed`
(`hitProbKP`) is at most the probability that `outPkgHit I` sets its flag in the run of `Y`
against the package of the output keys under the simulator. The run of the hub under the latch is
the run of `outPkgHit I` under `hubSim` through the split of the indexed sum at the output names
and the latch of the binary sum; the flag of the key package of `n` is set only if the flag
of `outPkgHit I` is, by `hitBadI_key`. -/
theorem hitProbKP_freshRed_le (n : N) (hout : I.G.out n = true) (hI : (cfgIdeal I).I n = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    hitProbKP I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n)
        (freshRed I (comp I (cfgIdeal I)) n Y) ≤ hitProbI I Y := by
  have hP := cfgIdeal_P_out I n hout
  have hn : outIx I (.key n) := ⟨n, rfl, hout⟩
  set X := (layer I allN).simRed ((outL I).simRed Y) with hX
  set B' := (latchProt endA deadA).simRed X with hB'
  -- the chain through the latch, the split and the simulator
  have h3 := run_latch_isum_split_flag (Qi := fun _ : Ix N => CQ N L SH SQ W A Hs Sec)
    (Ai := fun _ : Ix N => CA N SH SA A Hs Sec) (outIx I) (comp I (cfgIdeal I)) (hitBadI I) endA
    deadA (fun b => .inr ⟨⟨.hash, not_outIx_hash I⟩, if b then .win else .abort⟩) (fun _ => rfl) X
  have hz : ∀ j, j ≠ Ix.key n → ∀ σ q, hitAtKey I n j σ q = false :=
    fun j hj σ q => hitAtKey_eq_false I n j hj σ q
  have h1 : hitProbKP I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n)
        (freshRed I (comp I (cfgIdeal I)) n Y) =
      ((OracleAdv.run (((KeyedGame.isum (comp I (cfgIdeal I))).flagged
          fun s d => hitAtKey I n d.1 (s d.1).2 d.2).oracle ()) B'
          ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).map
            (fun x => (x.1, x.2.2))).toOuterMeasure {y | y.2 = true} := by
    rw [OracleAdv.run_isum_flag_run (comp I (cfgIdeal I)) (hitAtKey I n) (.key n) hz B']
    have hk : ∀ {β : Type} (g : (comp I (cfgIdeal I) (.key n)).Key → PMF β),
        (comp I (cfgIdeal I) (.key n)).keyDist.bind g = g () := fun g => PMF.pure_bind () g
    have hor : ((comp I (cfgIdeal I) (.key n)).flagged (hitAtKey I n (.key n))).oracle () =
        OracleAdv.flagWhen (fun (s : KPSt N L SH W A Hs Sec) d
          (_ : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) => hitK s d = true)
          (keyStep (SA := SA) I.u (I.f n) (I.G.dom n) true ((cfgIdeal I).E n) .F) := by
      funext st d
      change PMF.map _ (keyStep I.u (I.f n) (I.G.dom n) ((cfgIdeal I).I n) ((cfgIdeal I).E n)
        ((cfgIdeal I).P n) st.1 d) = _
      rw [hI, hP]
      simp [OracleAdv.flagWhen, hitAtKey]
      rfl
    rw [hk, PMF.toOuterMeasure_map_apply, hor]
    rfl
  have h2 : ((OracleAdv.run (((KeyedGame.isum (comp I (cfgIdeal I))).flagged
          fun s d => hitAtKey I n d.1 (s d.1).2 d.2).oracle ()) B'
          ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).map
            (fun x => (x.1, x.2.2))).toOuterMeasure {y | y.2 = true} ≤
      ((OracleAdv.run (((KeyedGame.isum (comp I (cfgIdeal I))).flagged
          (isumSplitBad (outIx I) (hitBadI I))).oracle ()) B'
          ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).map
            (fun x => (x.1, x.2.2))).toOuterMeasure {y | y.2 = true} := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply, flagged_eq_flagWhen,
      flagged_eq_flagWhen]
    refine OracleAdv.run_flagWhen_mono ((KeyedGame.isum (comp I (cfgIdeal I))).oracle ()) _ _
      (fun s d x h => ?_) B' (KeyedGame.isum (comp I (cfgIdeal I))).init
    obtain ⟨j, q⟩ := d
    by_cases hj : j = .key n
    · subst hj
      simp only [hitAtKey, decide_true, Bool.true_and] at h
      simp only [isumSplitBad, isumSplitQ, hn, dite_true]
      exact (hitBadI_key I n hn (fun j => s j.1) q).trans h
    · rw [hitAtKey_eq_false I n j hj] at h
      exact absurd h (by simp)
  rw [hitProbI_eq, h1]
  refine h2.trans (le_of_eq ?_)
  have h3' := congrArg (fun p => p.toOuterMeasure {y | y.2 = true}) h3
  simp only at h3'
  rw [h3']
  unfold hubSim
  rw [OProt.simRed_rename]
  rfl

/-- **The ideal key-schedule game against the game with the split key package at an output name,
with the hit term of the ideal game.** The bound of `gksIdeal_fresh_hit_le` with its hit term read
as `hitProbI I Y`, the probability of the flag of `outPkgHit I` in the run of `Y` against the
package of the output keys under the simulator. -/
theorem gksIdeal_fresh_hitI_le (n : N) (hout : I.G.out n = true) (hI : (cfgIdeal I).I n = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : (freshRed I (comp I (cfgIdeal I)) n Y).IsQueryBound q) :
    KeyedGame.advantage (gksIdeal I) (gksFresh I n) Y ≤ hitProbI I Y + freshBound I.u q :=
  (gksIdeal_fresh_hit_le I n hout hI Y q hq).trans
    (add_le_add_left (hitProbKP_freshRed_le I n hout hI Y) _)

end HitBridge

section Hybrid

/-- The predicate on names that holds exactly at the names of a list. -/
def inList (ns : List N) : N → Bool := fun n => decide (n ∈ ns)

/-- No name is in the empty list. -/
theorem inList_nil : inList ([] : List N) = fun _ => false := by
  funext n
  simp [inList]

/-- The names of `a :: ns` are those of `ns` and `a`. -/
theorem inList_cons (a : N) (ns : List N) :
    inList (a :: ns) = Function.update (inList ns) a true := by
  funext n
  by_cases h : n = a
  · subst h
    simp [inList]
  · simp [inList, h]

/-- The list of names has the same members in the reverse order. -/
theorem inList_reverse (ns : List N) : inList ns.reverse = inList ns := by
  funext n
  simp [inList]

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The key-schedule game with the split key packages at the names of a list**: the last
configuration, where the key package of each listed output name is replaced by the split key
package (the honest keys of its table are samples independent of the keys of its log). -/
noncomputable def gksSplit (ns : List N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  gksOf I (compF I (cfgIdeal I) (inList ns))

/-- The game with no split key package is the ideal game, for the acceptance. -/
theorem gksSplit_nil_accept (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gksIdeal I).accept Y = (gksSplit I []).accept Y := by
  unfold gksSplit
  rw [inList_nil, compF_false]
  exact (sim_accept_eq I Y).symm

/-- **One step of the hybrid**: with the names of `done` split, the replacement of the key
package of the output name `a` by its split key package changes the acceptance by at most the
hit term of the reduction `freshRed` at `a`, run against the key package of `a` in the game
with the names of `done` split, plus `freshBound I.u q`. -/
theorem advantage_gksSplit_step_le (done : List N) (a : N) (ha : a ∉ done)
    (hout : I.G.out a = true) (hI : (cfgIdeal I).I a = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : (freshRed I (compF I (cfgIdeal I) (inList done)) a Y).IsQueryBound q) :
    KeyedGame.advantage (gksSplit I done) (gksSplit I (a :: done)) Y ≤
      hitProbKP I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a)
        (freshRed I (compF I (cfgIdeal I) (inList done)) a Y) + freshBound I.u q := by
  have hP := cfgIdeal_P_out I a hout
  have hsp : inList done a = false := by simp [inList, ha]
  have hK : compF I (cfgIdeal I) (inList done) (.key a) =
      keyPkg I.u (I.f a) (I.G.dom a) (I.zeroOf a) true ((cfgIdeal I).E a) .F := by
    change kpF I (cfgIdeal I) (inList done a) a = _
    rw [hsp]
    unfold kpF keyPkg
    rw [hI, hP]
    rfl
  unfold gksSplit
  rw [inList_cons, compF_update]
  exact advantage_gksOf_split_hit_le I (compF I (cfgIdeal I) (inList done)) a
    ((cfgIdeal I).E a) hK Y q hq

/-- **The bound of the hybrid over a list of names**: for each name the hit term of its step and
`freshBound I.u (q a)`, with the names already treated split. -/
noncomputable def hybBound (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (q : N → ℕ) : List N → List N → ℝ≥0∞
  | _, [] => 0
  | done, a :: rest =>
    (hitProbKP I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a)
        (freshRed I (compF I (cfgIdeal I) (inList done)) a Y) + freshBound I.u (q a)) +
      hybBound Y q (a :: done) rest

/-- **The hybrid over a list of output names**, one name at a time with the earlier names
split. -/
theorem advantage_gksSplit_le
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : N → ℕ) :
    ∀ (todo done : List N), todo.Nodup → (∀ a ∈ todo, a ∉ done) →
      (∀ a ∈ todo, I.G.out a = true) → (∀ a ∈ todo, (cfgIdeal I).I a = true) →
      (∀ (sp : N → Bool) (a : N), a ∈ todo →
        (freshRed I (compF I (cfgIdeal I) sp) a Y).IsQueryBound (q a)) →
      KeyedGame.advantage (gksSplit I done) (gksSplit I (todo.reverse ++ done)) Y ≤
        hybBound I Y q done todo := by
  intro todo
  induction todo with
  | nil =>
    intro done _ _ _ _ _
    simp [KeyedGame.advantage, absDiff]
  | cons a rest ih =>
    intro done hnd hdis hout hI hq
    have hnd' := List.nodup_cons.1 hnd
    have h1 := advantage_gksSplit_step_le I done a (hdis a (by simp))
      (hout a (by simp)) (hI a (by simp)) Y (q a) (hq _ a (by simp))
    have h2 := ih (a :: done) hnd'.2 (fun b hb => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hnd'.1 (e ▸ hb), hdis b (by simp [hb])⟩)
      (fun b hb => hout b (by simp [hb])) (fun b hb => hI b (by simp [hb]))
      (fun sp b hb => hq sp b (by simp [hb]))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    have e : KeyedGame.advantage (gksSplit I done) (gksSplit I (rest.reverse ++ a :: done)) Y ≤
        KeyedGame.advantage (gksSplit I done) (gksSplit I (a :: done)) Y +
          KeyedGame.advantage (gksSplit I (a :: done)) (gksSplit I (rest.reverse ++ a :: done))
            Y := by
      unfold KeyedGame.advantage
      exact absDiff_triangle _ _ _
    refine e.trans ?_
    unfold hybBound
    exact add_le_add h1 h2


/-- **The ideal game against the game with the split key packages at the names of a list.**
For output names `todo` without repetition, each with the ideal pattern `F` at the last
configuration, and a bound `q a` of the queries of every reduction `freshRed` to the key package
of `a`, the acceptances of `gksIdeal I` and of the game with the key packages of `todo` split
differ by at most `hybBound I Y q [] todo`: the sum over the names, in the order of the list, of
the hit term of the step and `freshBound I.u (q a)`. -/
theorem advantage_gksIdeal_split_le
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : N → ℕ)
    (todo : List N) (hnd : todo.Nodup) (hout : ∀ a ∈ todo, I.G.out a = true)
    (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hq : ∀ (sp : N → Bool) (a : N), a ∈ todo →
      (freshRed I (compF I (cfgIdeal I) sp) a Y).IsQueryBound (q a)) :
    KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y ≤ hybBound I Y q [] todo := by
  have h := advantage_gksSplit_le I Y q todo [] hnd (fun a _ => List.not_mem_nil) hout hI hq
  rw [List.append_nil] at h
  have e : gksSplit I todo.reverse = gksSplit I todo := by
    unfold gksSplit
    rw [inList_reverse]
  rw [e] at h
  unfold KeyedGame.advantage at h ⊢
  rw [gksSplit_nil_accept I Y]
  exact h

/-- The game with the split key package at one name is `gksFresh`: the hybrid over a singleton
list is the replacement of `gksIdeal_fresh_hit_le`. -/
theorem gksSplit_singleton (a : N) : gksSplit I [a] = gksFresh I a := by
  unfold gksSplit gksFresh
  rw [inList_cons, inList_nil, compF_update, compF_false]

end Hybrid

section DMode

/-- The acceptance of a key package as the acceptance of its run. -/
theorem accept_keyPkg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (evl : Bool) (pat : Pat)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) :
    (keyPkg (SQ := SQ) (SA := SA) u f dom z true evl pat).accept Z =
      ((OracleAdv.run (keyStep (SA := SA) u f dom true evl pat) Z (kpInit z)).map Prod.fst)
        true := by
  change ((PMF.pure ()).bind fun _ =>
    (OracleAdv.run (keyStep u f dom true evl pat) Z (kpInit z)).map Prod.fst) true = _
  rw [PMF.pure_bind]

/-- The acceptance of a split key package as the acceptance of its run. -/
theorem accept_splitPkg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (evl : Bool) (pat : Pat)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) :
    (splitPkg (SQ := SQ) (SA := SA) u u f dom z evl pat).accept Z =
      ((OracleAdv.run (splitStep (SA := SA) u u f dom evl pat) Z (kpInit z)).map Prod.fst)
        true := by
  change ((PMF.pure ()).bind fun _ =>
    (OracleAdv.run (splitStep u u f dom evl pat) Z (kpInit z)).map Prod.fst) true = _
  rw [PMF.pure_bind]

/-- **At pattern `D` the key package and the split key package are not distinguished by any
adversary.** -/
theorem advantage_keyPkg_split_D (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (keyPkg (SQ := SQ) (SA := SA) u f dom z true evl .D)
      (splitPkg u u f dom z evl .D) Z = 0 := by
  unfold KeyedGame.advantage
  rw [accept_keyPkg, accept_splitPkg, accept_keyStep_eq_split]
  simp [absDiff]

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The components of the hub with key packages of the output names at chosen patterns.**
At an output name `n` with `pt n = some p` the component is the key package at pattern `p`,
or the split key package at pattern `p` when `sp n`. The other components are those of the
last configuration. -/
noncomputable def compM (pt : N → Option Pat) (sp : N → Bool) : Ix N →
    KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)
  | .hash => comp I (cfgIdeal I) .hash
  | .src n => comp I (cfgIdeal I) (.src n)
  | .key n =>
    match pt n with
    | none => comp I (cfgIdeal I) (.key n)
    | some p =>
      if I.G.out n = true then
        (if sp n = true then
          splitPkg I.u I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n) p
        else keyPkg I.u (I.f n) (I.G.dom n) (I.zeroOf n) true ((cfgIdeal I).E n) p)
      else comp I (cfgIdeal I) (.key n)

/-- One more split key package at the pattern of its name is the replacement of one
component. -/
theorem compM_update_sp (pt : N → Option Pat) (sp : N → Bool) (a : N) (p : Pat)
    (hp : pt a = some p) (hout : I.G.out a = true) :
    compM I pt (Function.update sp a true) = Function.update (compM I pt sp) (.key a)
      (splitPkg I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a) p) := by
  funext i
  rcases i with _ | n | n
  · simp [compM]
  · by_cases h : n = a
    · subst h
      simp [compM, hp, hout]
    · simp [compM, h]
  · simp [compM]

/-- A new pattern at a split name is the replacement of one component. -/
theorem compM_update_pt (pt : N → Option Pat) (sp : N → Bool) (a : N) (p' : Pat)
    (hsa : sp a = true) (hout : I.G.out a = true) :
    compM I (Function.update pt a (some p')) sp = Function.update (compM I pt sp) (.key a)
      (splitPkg I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a) p') := by
  funext i
  rcases i with _ | n | n
  · simp [compM]
  · by_cases h : n = a
    · subst h
      simp [compM, hout, hsa]
    · simp [compM, h]
  · simp [compM]

/-- The component at an output name without a split key package is the key package. -/
theorem compM_key_unsplit (pt : N → Option Pat) (sp : N → Bool) (a : N) (p : Pat)
    (hp : pt a = some p) (hsa : sp a = false) (hout : I.G.out a = true) :
    compM I pt sp (.key a) =
      keyPkg I.u (I.f a) (I.G.dom a) (I.zeroOf a) true ((cfgIdeal I).E a) p := by
  simp [compM, hp, hout, hsa]

/-- **Replacing a key package at pattern `D` by its split key package costs nothing.** The games
over `compM I pt` before and after the replacement at `a` have one acceptance, for every
adversary. -/
theorem advantage_compM_split_D (pt : N → Option Pat) (sp : N → Bool) (a : N)
    (hp : pt a = some .D) (hsa : sp a = false) (hout : I.G.out a = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gksOf I (compM I pt sp))
      (gksOf I (compM I pt (Function.update sp a true))) Y = 0 := by
  rw [compM_update_sp I pt sp a .D hp hout, advantage_gksOf,
    compM_key_unsplit I pt sp a .D hp hsa hout]
  exact advantage_keyPkg_split_D I.u (I.f a) (I.G.dom a) (I.zeroOf a) _ _

omit [Fintype N] in
/-- The split key package at pattern `D` and at pattern `F`: the acceptances differ by at most
the collisions of the sampled honest keys of the log. No hit term enters. -/
theorem advantage_splitPkg_D_F_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : Z.IsQueryBound q) :
    KeyedGame.advantage (splitPkg (SQ := SQ) (SA := SA) u u f dom z evl .D)
      (splitPkg u u f dom z evl .F) Z ≤ ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  unfold KeyedGame.advantage
  rw [accept_splitPkg, accept_splitPkg]
  exact (accept_absDiff_le_bad (splitStep (SA := SA) u u f dom evl .D)
    (splitStep u u f dom evl .F) (fun σ => dupH σ.log) (splitStep_dupH_mono u u f dom evl .D)
    (fun σ d y _ hy => splitStep_D_le_F u u f dom evl σ d y hy) Z (kpInit z)).trans
    (bad_split_le u f dom evl Z q hq z)

omit [Fintype N] in
/-- **The split key package at pattern `D` and at pattern `F`, counted by registrations**: the
acceptances differ by at most `(r + 1)² · collProb u id`. -/
theorem advantage_splitPkg_D_F_le_reg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (r : ℕ)
    (hr : Z.IsQueryBoundBy regCost r) :
    KeyedGame.advantage (splitPkg (SQ := SQ) (SA := SA) u u f dom z evl .D)
      (splitPkg u u f dom z evl .F) Z ≤ ((r : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  unfold KeyedGame.advantage
  rw [accept_splitPkg, accept_splitPkg]
  exact (accept_absDiff_le_bad (splitStep (SA := SA) u u f dom evl .D)
    (splitStep u u f dom evl .F) (fun σ => dupH σ.log) (splitStep_dupH_mono u u f dom evl .D)
    (fun σ d y _ hy => splitStep_D_le_F u u f dom evl σ d y hy) Z (kpInit z)).trans
    (bad_split_le_reg u f dom evl Z r hr z)

/-- The component at an output name with a split key package is the split key package. -/
theorem compM_key_split (pt : N → Option Pat) (sp : N → Bool) (a : N) (p : Pat)
    (hp : pt a = some p) (hsa : sp a = true) (hout : I.G.out a = true) :
    compM I pt sp (.key a) =
      splitPkg I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a) p := by
  simp [compM, hp, hout, hsa]

/-- **The hybrid at pattern `D` over a list of output names is exact**: with the key packages of
the names of `todo`, at pattern `D` in `pt`, split one at a time, the acceptance of the game
over `compM I pt` does not change. -/
theorem advantage_compM_split_D_list (pt : N → Option Pat)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    ∀ (todo done : List N), todo.Nodup → (∀ a ∈ todo, a ∉ done) →
      (∀ a ∈ todo, I.G.out a = true) → (∀ a ∈ todo, pt a = some .D) →
      KeyedGame.advantage (gksOf I (compM I pt (inList done)))
        (gksOf I (compM I pt (inList (todo.reverse ++ done)))) Y = 0 := by
  intro todo
  induction todo with
  | nil =>
    intro done _ _ _ _
    simp [KeyedGame.advantage, absDiff]
  | cons a rest ih =>
    intro done hnd hdis hout hpt
    have hnd' := List.nodup_cons.1 hnd
    have hsp : inList done a = false := by simp [inList, hdis a (by simp)]
    have h1 := advantage_compM_split_D I pt (inList done) a (hpt a (by simp)) hsp
      (hout a (by simp)) Y
    rw [← inList_cons] at h1
    have h2 := ih (a :: done) hnd'.2 (fun b hb => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hnd'.1 (e ▸ hb), hdis b (by simp [hb])⟩)
      (fun b hb => hout b (by simp [hb])) (fun b hb => hpt b (by simp [hb]))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    refine le_antisymm ?_ zero_le
    calc _ ≤ KeyedGame.advantage (gksOf I (compM I pt (inList done)))
          (gksOf I (compM I pt (inList (a :: done)))) Y +
          KeyedGame.advantage (gksOf I (compM I pt (inList (a :: done))))
            (gksOf I (compM I pt (inList (rest.reverse ++ a :: done)))) Y := by
          unfold KeyedGame.advantage
          exact absDiff_triangle _ _ _
      _ = 0 := by rw [h1, h2, add_zero]

/-- The patterns of the names of `todo`: `F` at the names of `fs`, `D` at the others, and no
change at a name outside `todo`. -/
def ptOf (todo fs : List N) : N → Option Pat := fun n =>
  if n ∈ todo then (if n ∈ fs then some .F else some .D) else none

omit [Fintype N] in
/-- One more name at pattern `F`. -/
theorem ptOf_cons (todo fs : List N) (a : N) (ha : a ∈ todo) :
    ptOf todo (a :: fs) = Function.update (ptOf todo fs) a (some .F) := by
  funext n
  by_cases h : n = a
  · subst h
    simp [ptOf, ha]
  · simp [ptOf, h]

/-- **From the split key packages at pattern `D` to those at pattern `F`, one name at a time**:
each step costs at most the collisions of the sampled honest keys of the log of its name. -/
theorem advantage_compM_split_DF_list (todo : List N)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : N → ℕ)
    (hq : ∀ (fs : List N) (a : N), a ∈ todo →
      (freshRed I (compM I (ptOf todo fs) (inList todo)) a Y).IsQueryBound (q a)) :
    ∀ (rest fs : List N), rest.Nodup → (∀ a ∈ rest, a ∉ fs) → (∀ a ∈ rest, a ∈ todo) →
      (∀ a ∈ rest, I.G.out a = true) →
      KeyedGame.advantage (gksOf I (compM I (ptOf todo fs) (inList todo)))
        (gksOf I (compM I (ptOf todo (rest.reverse ++ fs)) (inList todo))) Y ≤
        (rest.map fun a => ((q a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum := by
  intro rest
  induction rest with
  | nil =>
    intro fs _ _ _ _
    simp [KeyedGame.advantage, absDiff]
  | cons a rest ih =>
    intro fs hnd hdis hin hout
    have hnd' := List.nodup_cons.1 hnd
    have haT : a ∈ todo := hin a (by simp)
    have haf : a ∉ fs := hdis a (by simp)
    have hpa : ptOf todo fs a = some .D := by simp [ptOf, haT, haf]
    have hsa : inList todo a = true := by simp [inList, haT]
    have h1 : KeyedGame.advantage (gksOf I (compM I (ptOf todo fs) (inList todo)))
        (gksOf I (compM I (ptOf todo (a :: fs)) (inList todo))) Y ≤
        ((q a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id := by
      rw [ptOf_cons todo fs a haT, compM_update_pt I _ _ a .F hsa (hout a (by simp)),
        advantage_gksOf, compM_key_split I _ _ a .D hpa hsa (hout a (by simp))]
      exact advantage_splitPkg_D_F_le I.u (I.f a) (I.G.dom a) (I.zeroOf a) _ _ (q a)
        (hq fs a haT)
    have h2 := ih (a :: fs) hnd'.2 (fun b hb => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hnd'.1 (e ▸ hb), hdis b (by simp [hb])⟩)
      (fun b hb => hin b (by simp [hb])) (fun b hb => hout b (by simp [hb]))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons,
      List.sum_cons]
    refine le_trans ?_ (add_le_add h1 h2)
    unfold KeyedGame.advantage
    exact absDiff_triangle _ _ _


/-- The game over the components with the names of `todo` split at pattern `F` is the game
with the split key packages at the names of `todo`. -/
theorem compM_final (todo : List N) (hout : ∀ a ∈ todo, I.G.out a = true) :
    compM I (ptOf todo (todo.reverse ++ [])) (inList todo) =
      compF I (cfgIdeal I) (inList todo) := by
  funext i
  rcases i with _ | n | n
  · rfl
  · by_cases hn : n ∈ todo
    · have h1 : ptOf todo (todo.reverse ++ []) n = some .F := by simp [ptOf, hn]
      have h2 : inList todo n = true := by simp [inList, hn]
      simp only [compM, h1, hout n hn, h2, ite_true]
      change _ = kpF I (cfgIdeal I) (inList todo n) n
      rw [h2]
      rfl
    · have h1 : ptOf todo (todo.reverse ++ []) n = none := by simp [ptOf, hn]
      have h2 : inList todo n = false := by simp [inList, hn]
      simp only [compM, h1]
      change _ = kpF I (cfgIdeal I) (inList todo n) n
      rw [h2]
      rfl
  · rfl

/-- **The hybrid over a list of output names in two stages.** Let `hFD` bound the distance
between the ideal game and the game with the key packages of `todo` at pattern `D` by `BFD`.
Then the ideal game and the game with the key packages of `todo` split are at distance at most
`BFD` plus, for each name, the collision bound `(q a + 1) ^ 2 * collProb I.u id`: the
replacement by split key packages at pattern `D` is exact, and the return to pattern `F` of
the split key packages is paid by the collisions of the log. The hit event enters only through
`BFD`, which is a distance between two unsplit games. -/
theorem advantage_gksIdeal_split_of_FD
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : N → ℕ)
    (todo : List N) (hnd : todo.Nodup) (hout : ∀ a ∈ todo, I.G.out a = true)
    (hq : ∀ (fs : List N) (a : N), a ∈ todo →
      (freshRed I (compM I (ptOf todo fs) (inList todo)) a Y).IsQueryBound (q a))
    (BFD : ℝ≥0∞)
    (hFD : KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
      (gksOf I (compM I (ptOf todo []) (inList []))) Y ≤ BFD) :
    KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y ≤
      BFD + (todo.map fun a => ((q a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum := by
  have hD := advantage_compM_split_D_list I (ptOf todo []) Y todo [] hnd
    (fun a _ => List.not_mem_nil) hout (fun a ha => by simp [ptOf, ha])
  have hDF := advantage_compM_split_DF_list I todo Y q hq todo [] hnd
    (fun a _ => List.not_mem_nil) (fun a ha => ha) hout
  rw [List.append_nil] at hD
  have e1 : inList todo.reverse = inList todo := inList_reverse todo
  rw [e1] at hD
  have e2 : gksSplit I todo = gksOf I (compM I (ptOf todo (todo.reverse ++ [])) (inList todo)) := by
    unfold gksSplit
    rw [compM_final I todo hout]
  have hI : KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y =
      KeyedGame.advantage (gksOf I (comp I (cfgIdeal I))) (gksSplit I todo) Y := by
    unfold KeyedGame.advantage
    rw [← sim_accept_eq I Y]
    rfl
  rw [hI, e2]
  have t1 : KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
      (gksOf I (compM I (ptOf todo (todo.reverse ++ [])) (inList todo))) Y ≤
      KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
        (gksOf I (compM I (ptOf todo []) (inList []))) Y +
      (KeyedGame.advantage (gksOf I (compM I (ptOf todo []) (inList [])))
        (gksOf I (compM I (ptOf todo []) (inList todo))) Y +
      KeyedGame.advantage (gksOf I (compM I (ptOf todo []) (inList todo)))
        (gksOf I (compM I (ptOf todo (todo.reverse ++ [])) (inList todo))) Y) := by
    unfold KeyedGame.advantage
    refine (absDiff_triangle _ _ _).trans (add_le_add le_rfl ?_)
    exact absDiff_triangle _ _ _
  refine t1.trans ?_
  rw [hD, zero_add]
  exact add_le_add hFD hDF


end DMode

section DModeGap

/-- **Two indexed sums that differ in the oracles of their components agree on an outcome** when
each component step at the queried name agrees on the outcomes that give it. -/
theorem isumOracle_apply_congr {ι : Type} [DecidableEq ι] {Q₀ A₀ : Type}
    (G : ι → KeyedGame Q₀ A₀)
    (O₁ O₂ : (i : ι) → (G i).Key → (G i).State → Q₀ → PMF (A₀ × (G i).State))
    (s : isumState G) (d : Σ _ : ι, Q₀) (x : (Σ _ : ι, A₀) × isumState G)
    (h : ∀ (k : (G d.1).Key) (y : A₀ × (G d.1).State),
      x = (⟨d.1, y.1⟩, Function.update s d.1 (some k, y.2)) →
        O₁ d.1 k (s d.1).2 d.2 y = O₂ d.1 k (s d.1).2 d.2 y) :
    isumOracle (fun i => { G i with oracle := O₁ i }) s d x =
      isumOracle (fun i => { G i with oracle := O₂ i }) s d x := by
  unfold isumOracle
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun r => ?_
  by_cases hx : x = (⟨d.1, r.1⟩, Function.update s d.1 r.2)
  · simp only [hx, ↓reduceIte]
    unfold lazyStep
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun k => ?_
    congr 1
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun y => ?_
    by_cases hr : r = (y.1, (some k, y.2))
    · simp only [hr, ↓reduceIte]
      refine h k y ?_
      subst hr
      exact hx
    · simp only [hr, ↓reduceIte]
  · simp only [hx, ↓reduceIte]

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- The state of the key package of the name `a` in a state of the indexed sum of the components
at the last configuration. -/
def keySt (s : isumState (comp I (cfgIdeal I))) (a : N) : KPSt N L SH W A Hs Sec := (s (.key a)).2

/-- **The hit event of the names of a list**: the query registers a dishonest key at a handle
without a key, at a name of the list, and the log holds the value with honest entries only. -/
def hitIn (todo : List N) (s : isumState (comp I (cfgIdeal I)))
    (d : Σ _ : Ix N, CQ N L SH SQ W A Hs Sec) : Bool :=
  match d with
  | ⟨.key a, q⟩ => decide (a ∈ todo) && hitK (keySt I s a) q
  | _ => false

/-- **The collision of a sampled honest key at the name `a`** (`drawK` of its key package),
as a transition of the indexed sum. -/
def drawAt (a : N) (s : isumState (comp I (cfgIdeal I)))
    (d : Σ _ : Ix N, CQ N L SH SQ W A Hs Sec)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (comp I (cfgIdeal I))) : Bool :=
  decide (d.1 = .key a) && drawK (keySt I s a) d.2 (x.1.2, keySt I x.2 a)

/-- The collision of a sampled honest key at a name of the list. -/
def drawAny (todo : List N) (s : isumState (comp I (cfgIdeal I)))
    (d : Σ _ : Ix N, CQ N L SH SQ W A Hs Sec)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (comp I (cfgIdeal I))) : Bool :=
  todo.any fun a => drawAt I a s d x

/-- **The indexed sum with the key packages of a list of names at pattern `D` and the indexed sum
at the last configuration agree off a hit and a collision of a sampled honest key at a name of
the list.** The first is the sum of `compPat` at `D` on the list, the second the sum of `compPat`
at the patterns of the last configuration. -/
theorem isumOracle_D_F_agree (todo : List N) (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hP : ∀ a ∈ todo, (cfgIdeal I).P a = .F) (s : isumState (comp I (cfgIdeal I)))
    (d : Σ _ : Ix N, CQ N L SH SQ W A Hs Sec)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (comp I (cfgIdeal I)))
    (hx : ¬ (hitIn I todo s d = true ∨ drawAny I todo s d x = true)) :
    isumOracle (compPat I (cfgIdeal I) fun n => if n ∈ todo then .D else (cfgIdeal I).P n) s d x =
      isumOracle (compPat I (cfgIdeal I) (cfgIdeal I).P) s d x := by
  refine isumOracle_apply_congr (comp I (cfgIdeal I))
    (patOracle I (cfgIdeal I) fun n => if n ∈ todo then .D else (cfgIdeal I).P n)
    (patOracle I (cfgIdeal I) (cfgIdeal I).P) s d x ?_
  obtain ⟨j, q⟩ := d
  intro k y hy
  rcases j with _ | n | n
  · rfl
  · by_cases hn : n ∈ todo
    · have h1 : patOracle I (cfgIdeal I) (fun n => if n ∈ todo then .D else (cfgIdeal I).P n)
          (.key n) k (s (.key n)).2 q y =
          keyStep (SA := SA) I.u (I.f n) (I.G.dom n) true ((cfgIdeal I).E n) .D
            (s (.key n)).2 q y := by
        simp only [patOracle, hn, ↓reduceIte, hI n hn]
        rfl
      have h2 : patOracle I (cfgIdeal I) (cfgIdeal I).P (.key n) k (s (.key n)).2 q y =
          keyStep (SA := SA) I.u (I.f n) (I.G.dom n) true ((cfgIdeal I).E n) .F
            (s (.key n)).2 q y := by
        simp only [patOracle, hP n hn, hI n hn]
        rfl
      rw [h1, h2]
      refine keyStep_D_F_agree I.u (I.f n) (I.G.dom n) ((cfgIdeal I).E n) (s (.key n)).2 q y ?_
      have hxy : x = (⟨.key n, y.1⟩, Function.update s (.key n) (some k, y.2)) := hy
      intro hc
      apply hx
      rcases hc with hc | hc
      · left
        simp [hitIn, hn, keySt, hc]
      · right
        simp only [drawAny, List.any_eq_true]
        refine ⟨n, hn, ?_⟩
        subst hxy
        simp only [drawAt, keySt, Function.update_self, decide_true, Bool.true_and]
        exact hc
    · simp only [patOracle, hn, ↓reduceIte]
  · rfl

/-- **A step of the indexed sum at a key package** is a step of the key package at the last
configuration, with the states of the other names unchanged. -/
theorem isumOracle_key (a : N) (q : CQ N L SH SQ W A Hs Sec)
    (s : isumState (comp I (cfgIdeal I))) :
    isumOracle (comp I (cfgIdeal I)) s ⟨.key a, q⟩ =
      (keyStep (SA := SA) I.u (I.f a) (I.G.dom a) ((cfgIdeal I).I a) ((cfgIdeal I).E a)
        ((cfgIdeal I).P a) (s (.key a)).2 q).map fun r =>
        (⟨.key a, r.1⟩, Function.update s (.key a) (some (), r.2)) := by
  have hk : ∀ o : Option Unit, o.elim (PMF.pure ()) PMF.pure = PMF.pure () := by
    rintro (_ | ⟨⟩) <;> rfl
  unfold isumOracle
  simp only [lazyStep, comp, keyPkg, hk, PMF.pure_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- A step of the indexed sum changes the state of the name queried only. -/
theorem isumOracle_support_state (s : isumState (comp I (cfgIdeal I)))
    (d : Σ _ : Ix N, CQ N L SH SQ W A Hs Sec)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (comp I (cfgIdeal I)))
    (hx : x ∈ (isumOracle (comp I (cfgIdeal I)) s d).support) (j : Ix N) (hj : j ≠ d.1) :
    x.2 j = s j := by
  unfold isumOracle at hx
  rw [PMF.support_map] at hx
  obtain ⟨r, -, rfl⟩ := hx
  exact Function.update_of_ne hj _ _

omit [DecidableEq Sec] in
/-- **The sum of the first `r` collision terms**: a log of at most one entry at the start gives at
most `(r + 1)² · collProb u id`. -/
theorem sum_len_collProb_le (u : PMF Sec) (l₀ r : ℕ) (hl : l₀ ≤ 1) :
    ∑ i ∈ Finset.range r, ((l₀ + i : ℕ) : ℝ≥0∞) * collProb u id ≤
      ((r : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  calc ∑ i ∈ Finset.range r, ((l₀ + i : ℕ) : ℝ≥0∞) * collProb u id
      ≤ ∑ _i ∈ Finset.range r, (((r : ℝ≥0∞) + 1) * collProb u id) :=
        Finset.sum_le_sum fun i hi => by
          have := Finset.mem_range.mp hi
          have h1 : ((l₀ + i : ℕ) : ℝ≥0∞) ≤ (r : ℝ≥0∞) + 1 := by
            exact_mod_cast (by omega : l₀ + i ≤ r + 1)
          gcongr
    _ = (r : ℝ≥0∞) * (((r : ℝ≥0∞) + 1) * collProb u id) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((r : ℝ≥0∞) + 1) * (((r : ℝ≥0∞) + 1) * collProb u id) := by
        gcongr
        exact le_self_add
    _ = ((r : ℝ≥0∞) + 1) ^ 2 * collProb u id := by ring

/-- **The collisions of sampled honest keys at one name in the run of the indexed sum.** Let the
name `a` be sampled at the last configuration with pattern `F`, and let the adversary of the
indexed sum have cost at most `r`, where the cost is at most one per query and at least one at
the registrations at `a`. The flag of `drawAt a` is set with probability at most
`(r + 1)² · collProb I.u id`. With `cost = regCost` at `a` and zero elsewhere, `r` counts the
registrations at `a`; with cost one at `a` and zero elsewhere, it counts the queries at `a`. -/
theorem drawAt_flag_le (a : N) (hI : (cfgIdeal I).I a = true) (hP : (cfgIdeal I).P a = .F)
    (cost : (Σ _ : Ix N, CQ N L SH SQ W A Hs Sec) → ℕ) (hcost : ∀ d, cost d ≤ 1)
    (hreg : ∀ q, regCost q ≤ cost ⟨.key a, q⟩)
    (B : OracleAdv (Σ _ : Ix N, CQ N L SH SQ W A Hs Sec) (Σ _ : Ix N, CA N SH SA A Hs Sec) Bool)
    (r : ℕ) (hB : B.IsQueryBoundBy cost r) :
    (OracleAdv.run (OracleAdv.flagWhen (fun s d x => drawAt I a s d x = true)
      (isumOracle (comp I (cfgIdeal I)))) B
      ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
        ((r : ℝ≥0∞) + 1) ^ 2 * collProb I.u id := by
  have h0 : (keySt I (KeyedGame.isum (comp I (cfgIdeal I))).init a).log.length ≤ 1 := by
    change (kpInit (I.zeroOf a)).log.length ≤ 1
    cases I.zeroOf a <;> simp [kpInit]
  have hd0 : dupH (keySt I (KeyedGame.isum (comp I (cfgIdeal I))).init a).log = false := by
    change dupH (kpInit (I.zeroOf a)).log = false
    cases I.zeroOf a <;> simp [kpInit, dupH]
  refine (OracleAdv.run_flagWhen_le_sum_of_cost (isumOracle (comp I (cfgIdeal I)))
    (fun s d x => drawAt I a s d x = true) (fun s => dupH (keySt I s a).log = false)
    (fun s => (keySt I s a).log.length) (fun m => (m : ℝ≥0∞) * collProb I.u id)
    (fun a b h => by dsimp only; gcongr) cost hcost ?_ ?_ B r hB _ hd0).trans ?_
  · intro s d hs x hx
    obtain ⟨j, q⟩ := d
    by_cases hj : j = .key a
    · subst hj
      rw [isumOracle_key, PMF.support_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hI, hP] at hy
      refine ⟨?_, ?_⟩
      · simpa [keySt] using keyStep_F_dupH (SA := SA) I.u (I.f a) (I.G.dom a) ((cfgIdeal I).E a)
          (s (.key a)).2 q hs y hy
      · have hl := keyStep_log (SA := SA) I.u (I.f a) (I.G.dom a) true ((cfgIdeal I).E a) .F
          (s (.key a)).2 q y hy
        have := hreg q
        rcases hl with e | ⟨_, _, _, _, hq, _, _, e⟩
        · simp only [keySt, Function.update_self, e]
          omega
        · cases hq
          simp only [keySt, Function.update_self, e, List.length_append, List.length_singleton]
          simp only [regCost] at this
          omega
    · have := isumOracle_support_state I s ⟨j, q⟩ x hx (.key a) (fun e => hj e.symm)
      simp only [keySt, this]
      exact ⟨hs, Nat.le_add_right _ _⟩
  · intro s d hs
    obtain ⟨j, q⟩ := d
    by_cases hj : j = .key a
    · subst hj
      rw [isumOracle_key, PMF.toOuterMeasure_map_apply]
      rw [hI, hP]
      have hset : ((fun r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec =>
          ((⟨.key a, r.1⟩, Function.update s (.key a) (some (), r.2)) :
            (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (comp I (cfgIdeal I)))) ⁻¹'
          {x | drawAt I a s ⟨.key a, q⟩ x = true}) =
          {x | drawK (SA := SA) (keySt I s a) q x = true} := by
        ext r
        simp [drawAt, keySt]
      rw [hset]
      refine (keyStep_drawK_le_cost I.u (I.f a) (I.G.dom a) ((cfgIdeal I).E a) (keySt I s a) q
        hs).trans ?_
      gcongr
      exact hreg q
    · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_]
      · exact zero_le
      rw [Set.disjoint_left]
      intro y _ hd
      simp only [Set.mem_ofPred_eq, drawAt, Bool.and_eq_true, decide_eq_true_eq] at hd
      exact hj hd.1
  · exact (Finset.sum_le_sum fun i _ => le_rfl).trans (sum_len_collProb_le I.u _ r h0)

/-- A step of the indexed sum of the components of the last configuration is the step of the
sum of the same components at their own patterns. -/
theorem isumOracle_compPat_self (s : isumState (comp I (cfgIdeal I)))
    (d : Σ _ : Ix N, CQ N L SH SQ W A Hs Sec)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (comp I (cfgIdeal I))) :
    isumOracle (compPat I (cfgIdeal I) (cfgIdeal I).P) s d x =
      isumOracle (comp I (cfgIdeal I)) s d x := by
  refine isumOracle_apply_congr (comp I (cfgIdeal I))
    (patOracle I (cfgIdeal I) (cfgIdeal I).P) (fun i k σ q => (comp I (cfgIdeal I) i).oracle k σ q)
    s d x ?_
  obtain ⟨j, q⟩ := d
  intro k y _
  rcases j with _ | n | n <;> rfl

/-- **The hit flag of the names of a list is at most the hit term of the ideal game.** The flag
of `hitIn` in the run of the indexed sum at the last configuration under the reduction of `Y`
through the adversary's interface, the layer of every name and the latch is at most
`hitProbI I Y`. The hit of a name of the list is a hit of the output keys (`hitBadI_key`), and the
flagged run of the sum split at the output names is the flagged run of `outPkgHit I` under
`hubSim` (`run_latch_isum_split_flag`). -/
theorem hitIn_flag_le (todo : List N) (hout : ∀ a ∈ todo, I.G.out a = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (fun s d _ => hitIn I todo s d = true)
      (isumOracle (comp I (cfgIdeal I))))
      ((latchProt endA deadA).simRed ((layer I allN).simRed ((outL I).simRed Y)))
      ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
        hitProbI I Y := by
  set X := (layer I allN).simRed ((outL I).simRed Y) with hX
  have h3 := run_latch_isum_split_flag (Qi := fun _ : Ix N => CQ N L SH SQ W A Hs Sec)
    (Ai := fun _ : Ix N => CA N SH SA A Hs Sec) (outIx I) (comp I (cfgIdeal I)) (hitBadI I) endA
    deadA (fun b => .inr ⟨⟨.hash, not_outIx_hash I⟩, if b then .win else .abort⟩) (fun _ => rfl) X
  have h2 : (OracleAdv.run (OracleAdv.flagWhen (fun s d _ => hitIn I todo s d = true)
      (isumOracle (comp I (cfgIdeal I))))
      ((latchProt endA deadA).simRed X)
      ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
      ((OracleAdv.run (((KeyedGame.isum (comp I (cfgIdeal I))).flagged
          (isumSplitBad (outIx I) (hitBadI I))).oracle ()) ((latchProt endA deadA).simRed X)
          ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).map
            (fun x => (x.1, x.2.2))).toOuterMeasure {y | y.2 = true} := by
    rw [PMF.toOuterMeasure_map_apply, flagged_eq_flagWhen]
    refine OracleAdv.run_flagWhen_mono ((KeyedGame.isum (comp I (cfgIdeal I))).oracle ()) _ _
      (fun s d x h => ?_) _ (KeyedGame.isum (comp I (cfgIdeal I))).init
    obtain ⟨j, q⟩ := d
    cases j with
    | hash => simp [hitIn] at h
    | src m => simp [hitIn] at h
    | key n =>
      simp only [hitIn, Bool.and_eq_true, decide_eq_true_eq] at h
      have hn : outIx I (.key n) := ⟨n, rfl, hout n h.1⟩
      simp only [isumSplitBad, isumSplitQ, hn, dite_true]
      exact (hitBadI_key I n hn (fun j => s j.1) q).trans h.2
  refine h2.trans (le_of_eq ?_)
  rw [hitProbI_eq]
  have h3' := congrArg (fun p => p.toOuterMeasure {y | y.2 = true}) h3
  simp only at h3'
  rw [h3']
  unfold hubSim
  rw [OProt.simRed_rename]
  rfl

/-- **The union bound over a list of bad events** for flags: the flag of the event that some
`b a` holds, for `a` in the list, is set with at most the sum of the probabilities that the flags of
the `b a` are set. -/
theorem _root_.CatCrypt.Crypto.OracleAdv.run_flagWhen_any_le {D R σ α ι : Type}
    (O : σ → D → PMF (R × σ)) (b : ι → σ → D → R × σ → Bool) (todo : List ι)
    (A : OracleAdv D R α) (s : σ) :
    (OracleAdv.run (OracleAdv.flagWhen (fun s d x => todo.any (fun a => b a s d x) = true) O) A
        (s, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (todo.map fun a => (OracleAdv.run (OracleAdv.flagWhen (fun s d x => b a s d x = true) O) A
        (s, false)).toOuterMeasure {y | y.2.2 = true}).sum := by
  induction todo with
  | nil =>
    have := OracleAdv.run_flagWhen_le_sum_of_cost O
      (fun s d x => ([] : List ι).any (fun a => b a s d x) = true) (fun _ => True) (fun _ => 0)
      (fun _ => 0) monotone_const (fun _ => 0) (fun _ => Nat.zero_le _)
      (fun s d _ x _ => ⟨trivial, le_rfl⟩) (fun s d _ => by simp) A 0
      (OracleAdv.isQueryBoundBy_zero A 0) s trivial
    simpa using this
  | cons a rest ih =>
    refine (OracleAdv.run_flagWhen_mono O _
      (fun s d x => b a s d x = true ∨ rest.any (fun a => b a s d x) = true)
      (fun s d x h => by simpa using h) A s).trans ?_
    refine (OracleAdv.run_flagWhen_or_le O (fun s d x => b a s d x = true)
      (fun s d x => rest.any (fun a => b a s d x) = true) A s).trans ?_
    rw [List.map_cons, List.sum_cons]
    exact add_le_add le_rfl ih

/-- **The collisions of sampled honest keys at the names of a list in the run of the indexed
sum.** The flag of `drawAny` is set with probability at most the sum over the names of the list of
`(r a + 1)² · collProb I.u id`, where `r a` bounds the cost of the adversary at `a`. -/
theorem drawAny_flag_le (todo : List N) (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hP : ∀ a ∈ todo, (cfgIdeal I).P a = .F)
    (cost : N → (Σ _ : Ix N, CQ N L SH SQ W A Hs Sec) → ℕ) (hcost : ∀ a d, cost a d ≤ 1)
    (hreg : ∀ a q, regCost q ≤ cost a ⟨.key a, q⟩)
    (B : OracleAdv (Σ _ : Ix N, CQ N L SH SQ W A Hs Sec) (Σ _ : Ix N, CA N SH SA A Hs Sec) Bool)
    (r : N → ℕ) (hB : ∀ a ∈ todo, B.IsQueryBoundBy (cost a) (r a)) :
    (OracleAdv.run (OracleAdv.flagWhen (fun s d x => drawAny I todo s d x = true)
      (isumOracle (comp I (cfgIdeal I)))) B
      ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).toOuterMeasure {y | y.2.2 = true} ≤
        (todo.map fun a => ((r a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum := by
  refine (OracleAdv.run_flagWhen_any_le (isumOracle (comp I (cfgIdeal I)))
    (fun a s d x => drawAt I a s d x) todo B _).trans ?_
  refine List.sum_le_sum fun a ha => ?_
  exact drawAt_flag_le I a (hI a ha) (hP a ha) (cost a) (hcost a) (hreg a) B (r a) (hB a ha)

/-- **The adversary of the indexed sum**: the adversary of the game through the adversary's
interface, the layer of every name and the latch. -/
noncomputable def isumAdv (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool :=
  (latchProt endA deadA).simRed ((layer I allN).simRed ((outL I).simRed Y))

/-- **The components with the key packages of a list of output names at pattern `D`** are the
components of the last configuration at the patterns `D` on the list. -/
theorem compM_ptOf_nil_eq (todo : List N) (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hout : ∀ a ∈ todo, I.G.out a = true) :
    compM I (ptOf todo []) (inList []) =
      compPat I (cfgIdeal I) fun n => if n ∈ todo then .D else (cfgIdeal I).P n := by
  funext i
  rcases i with _ | n | n
  · rfl
  · by_cases hn : n ∈ todo
    · have h1 : ptOf todo [] n = some .D := by simp [ptOf, hn]
      have h2 : inList ([] : List N) n = false := by simp [inList]
      simp only [compM, h1, hout n hn, h2, ↓reduceIte, Bool.false_eq_true]
      simp only [compPat, patOracle, comp, keyPkg, hn, hI n hn, ↓reduceIte]
    · have h1 : ptOf todo [] n = none := by simp [ptOf, hn]
      simp only [compM, h1, compPat, patOracle, hn, ↓reduceIte]
      rfl
  · rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The acceptance of the game over a family of components is the acceptance of the indexed sum
of the family against the adversary of the indexed sum. -/
theorem accept_gksOf_isum
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (gksOf I K).accept Y =
      ((OracleAdv.run (isumOracle K) (isumAdv I Y) (KeyedGame.isum K).init).map Prod.fst) true := by
  unfold gksOf isumAdv
  simp only [KeyedGame.accept_over]
  change ((PMF.pure ()).bind fun _ => _) true = _
  rw [PMF.pure_bind]

/-- **The ideal key-schedule game against the unsplit game with the key packages of a list of
output names at pattern `D`.** For an adversary `Y` whose reduction to the indexed sum has cost
at most `r a` at each name `a` of the list (at least one per registration at `a` and at most one
per query),
```
advantage (gksOf I (comp I (cfgIdeal I))) (gksOf I (compM I (ptOf todo []) (inList []))) Y ≤
  hitProbI I Y + ∑ a ∈ todo, (r a + 1) ^ 2 * collProb I.u id.
```
The two games agree off a hit or a collision of a sampled honest key at a name of the list
(`isumOracle_D_F_agree`). The hit term is that of `hitProbI` (`hitIn_flag_le`) and the collision
term of a name is that of the registrations at the name (`drawAt_flag_le`). With the cost one
per query at `a` the term of a name is `(q a + 1)²` for `q a` queries at `a`, and with the cost
one per registration at `a` it is `(r a + 1)²` for `r a` registrations. -/
theorem advantage_ideal_D_le (todo : List N) (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hP : ∀ a ∈ todo, (cfgIdeal I).P a = .F) (hout : ∀ a ∈ todo, I.G.out a = true)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (cost : N → HQ N L SH SQ W A Hs Sec → ℕ) (hcost : ∀ a d, cost a d ≤ 1)
    (hreg : ∀ a q, regCost q ≤ cost a ⟨.key a, q⟩) (r : N → ℕ)
    (hB : ∀ a ∈ todo, (isumAdv I Y).IsQueryBoundBy (cost a) (r a)) :
    KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
      (gksOf I (compM I (ptOf todo []) (inList []))) Y ≤
      hitProbI I Y + (todo.map fun a => ((r a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum := by
  rw [compM_ptOf_nil_eq I todo hI hout]
  unfold KeyedGame.advantage
  rw [accept_gksOf_isum, accept_gksOf_isum]
  have h1 := OracleAdv.run_gap_le_flagWhen
    (fun s d x => hitIn I todo s d = true ∨ drawAny I todo s d x = true)
    (isumOracle (compPat I (cfgIdeal I) fun n => if n ∈ todo then .D else (cfgIdeal I).P n))
    (isumOracle (comp I (cfgIdeal I)))
    (fun s d x hx => (isumOracle_D_F_agree I todo hI hP s d x hx).trans
      (isumOracle_compPat_self I s d x)) (isumAdv I Y)
    (KeyedGame.isum (comp I (cfgIdeal I))).init {true}
  have h2 := OracleAdv.run_flagWhen_or_le (isumOracle (comp I (cfgIdeal I)))
    (fun s d _ => hitIn I todo s d = true) (fun s d x => drawAny I todo s d x = true)
    (isumAdv I Y) (KeyedGame.isum (comp I (cfgIdeal I))).init
  have h3 := hitIn_flag_le I todo hout Y
  have h4 := drawAny_flag_le I todo hI hP cost hcost hreg (isumAdv I Y) r hB
  rw [accept_eq_outer, accept_eq_outer, absDiff_comm]
  exact h1.trans (h2.trans (add_le_add h3 h4))

/-- **The reduction to one component asks no more than the adversary asks at that component.**
If the adversary of the indexed sum has cost at most `n` with the charge `c` at the queries of the
name `i` and zero elsewhere, the simulation of the other names asks at `i` with the cost at most
`n`. -/
theorem isumSim_isQueryBoundBy {ι : Type} [DecidableEq ι] {Q₀ A₀ α : Type} (i : ι)
    (L : (j : {j // j ≠ i}) → KeyedGame Q₀ A₀) (c : Q₀ → ℕ)
    (B : OracleAdv (Σ _ : ι, Q₀) (Σ _ : ι, A₀) α) :
    ∀ (n : ℕ) (r : isumState L), B.IsQueryBoundBy (fun d => if d.1 = i then c d.2 else 0) n →
      (isumSim i L B r).IsQueryBoundBy c n := by
  induction B with
  | ret a => intro n r _; trivial
  | rand p f ih =>
    intro n r h b
    exact ih b n r (h b)
  | query d f ih =>
    intro n r h
    obtain ⟨j, q⟩ := d
    by_cases hj : j = i
    · subst hj
      have hq : isumSim j L (OracleAdv.query ⟨j, q⟩ f) r =
          .query q fun a => isumSim j L (f ⟨j, a⟩) r := by
        simp [isumSim]
      rw [hq]
      simp only [OracleAdv.IsQueryBoundBy, ↓reduceIte] at h ⊢
      exact ⟨h.1, fun a => ih ⟨j, a⟩ _ r (h.2 _)⟩
    · have hq : isumSim i L (OracleAdv.query ⟨j, q⟩ f) r =
          .rand (lazyStep (L ⟨j, hj⟩) (r ⟨j, hj⟩) q) fun x =>
            isumSim i L (f ⟨j, x.1⟩) (Function.update r ⟨j, hj⟩ x.2) := by
        simp [isumSim, hj]
      rw [hq]
      simp only [OracleAdv.IsQueryBoundBy, hj, ↓reduceIte, Nat.sub_zero] at h ⊢
      exact fun x => ih ⟨j, x.1⟩ n _ (h.2 _)

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **The reduction to the key package of a name** (`freshRed`) asks no more than the adversary
of the indexed sum asks at that name, with any charge `c` of the queries. -/
theorem freshRed_isQueryBoundBy
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) (n : N)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (c : CQ N L SH SQ W A Hs Sec → ℕ) (m : ℕ)
    (hB : (isumAdv I Y).IsQueryBoundBy (fun d => if d.1 = .key n then c d.2 else 0) m) :
    (freshRed I K n Y).IsQueryBoundBy c m := by
  unfold freshRed isumRed
  exact isumSim_isQueryBoundBy (Ix.key n) (fun j : {j : Ix N // j ≠ Ix.key n} => K j.1) c
    (isumAdv I Y) m _ hB

/-- **The return from pattern `D` to pattern `F` over a list of names, with a bound `Bd a` for
each name.** Let the split key package of `a` at pattern `D` and at pattern `F` differ by at most
`Bd a` against the reduction `freshRed` of every game in the hybrid. Then the games over the
split key packages of the names of `rest` at `F` differ from those at `D` by at most the sum of
the bounds. This is `advantage_compM_split_DF_list` with the bound of a name as a hypothesis. -/
theorem advantage_compM_split_DF_list_gen (todo : List N)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (Bd : N → ℝ≥0∞)
    (hstep : ∀ (fs : List N) (a : N), a ∈ todo →
      KeyedGame.advantage
        (splitPkg (SQ := SQ) (SA := SA) I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a)
          ((cfgIdeal I).E a) .D)
        (splitPkg I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a) .F)
        (freshRed I (compM I (ptOf todo fs) (inList todo)) a Y) ≤ Bd a) :
    ∀ (rest fs : List N), rest.Nodup → (∀ a ∈ rest, a ∉ fs) → (∀ a ∈ rest, a ∈ todo) →
      (∀ a ∈ rest, I.G.out a = true) →
      KeyedGame.advantage (gksOf I (compM I (ptOf todo fs) (inList todo)))
        (gksOf I (compM I (ptOf todo (rest.reverse ++ fs)) (inList todo))) Y ≤
        (rest.map Bd).sum := by
  intro rest
  induction rest with
  | nil =>
    intro fs _ _ _ _
    simp [KeyedGame.advantage, absDiff]
  | cons a rest ih =>
    intro fs hnd hdis hin hout
    have hnd' := List.nodup_cons.1 hnd
    have haT : a ∈ todo := hin a (by simp)
    have haf : a ∉ fs := hdis a (by simp)
    have hpa : ptOf todo fs a = some .D := by simp [ptOf, haT, haf]
    have hsa : inList todo a = true := by simp [inList, haT]
    have h1 : KeyedGame.advantage (gksOf I (compM I (ptOf todo fs) (inList todo)))
        (gksOf I (compM I (ptOf todo (a :: fs)) (inList todo))) Y ≤ Bd a := by
      rw [ptOf_cons todo fs a haT, compM_update_pt I _ _ a .F hsa (hout a (by simp)),
        advantage_gksOf, compM_key_split I _ _ a .D hpa hsa (hout a (by simp))]
      exact hstep fs a haT
    have h2 := ih (a :: fs) hnd'.2 (fun b hb => by
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hnd'.1 (e ▸ hb), hdis b (by simp [hb])⟩)
      (fun b hb => hin b (by simp [hb])) (fun b hb => hout b (by simp [hb]))
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_cons,
      List.sum_cons]
    refine le_trans ?_ (add_le_add h1 h2)
    unfold KeyedGame.advantage
    exact absDiff_triangle _ _ _

/-- **The hybrid over a list of output names in two stages, with a bound for each name.** The
statement of `advantage_gksIdeal_split_of_FD` with the bound of the return from pattern `D` to
pattern `F` at each name as a hypothesis. -/
theorem advantage_gksIdeal_split_of_FD_gen
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (Bd : N → ℝ≥0∞)
    (todo : List N) (hnd : todo.Nodup) (hout : ∀ a ∈ todo, I.G.out a = true)
    (hstep : ∀ (fs : List N) (a : N), a ∈ todo →
      KeyedGame.advantage
        (splitPkg (SQ := SQ) (SA := SA) I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a)
          ((cfgIdeal I).E a) .D)
        (splitPkg I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a) ((cfgIdeal I).E a) .F)
        (freshRed I (compM I (ptOf todo fs) (inList todo)) a Y) ≤ Bd a)
    (BFD : ℝ≥0∞)
    (hFD : KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
      (gksOf I (compM I (ptOf todo []) (inList []))) Y ≤ BFD) :
    KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y ≤ BFD + (todo.map Bd).sum := by
  have hD := advantage_compM_split_D_list I (ptOf todo []) Y todo [] hnd
    (fun a _ => List.not_mem_nil) hout (fun a ha => by simp [ptOf, ha])
  have hDF := advantage_compM_split_DF_list_gen I todo Y Bd hstep todo [] hnd
    (fun a _ => List.not_mem_nil) (fun a ha => ha) hout
  rw [List.append_nil] at hD
  have e1 : inList todo.reverse = inList todo := inList_reverse todo
  rw [e1] at hD
  have e2 : gksSplit I todo =
      gksOf I (compM I (ptOf todo (todo.reverse ++ [])) (inList todo)) := by
    unfold gksSplit
    rw [compM_final I todo hout]
  have hI : KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y =
      KeyedGame.advantage (gksOf I (comp I (cfgIdeal I))) (gksSplit I todo) Y := by
    unfold KeyedGame.advantage
    rw [← sim_accept_eq I Y]
    rfl
  rw [hI, e2]
  have t1 : KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
      (gksOf I (compM I (ptOf todo (todo.reverse ++ [])) (inList todo))) Y ≤
      KeyedGame.advantage (gksOf I (comp I (cfgIdeal I)))
        (gksOf I (compM I (ptOf todo []) (inList []))) Y +
      (KeyedGame.advantage (gksOf I (compM I (ptOf todo []) (inList [])))
        (gksOf I (compM I (ptOf todo []) (inList todo))) Y +
      KeyedGame.advantage (gksOf I (compM I (ptOf todo []) (inList todo)))
        (gksOf I (compM I (ptOf todo (todo.reverse ++ [])) (inList todo))) Y) := by
    unfold KeyedGame.advantage
    refine (absDiff_triangle _ _ _).trans (add_le_add le_rfl ?_)
    exact absDiff_triangle _ _ _
  refine t1.trans ?_
  rw [hD, zero_add]
  exact add_le_add hFD hDF

/-- **The ideal key-schedule game against the game with the key packages of a list of output
names split.** For an adversary `Y` whose reduction to the indexed sum asks at most `q a` queries
at each name `a` of the list,
```
advantage (gksIdeal I) (gksSplit I todo) Y ≤
  hitProbI I Y + 2 * ∑ a ∈ todo, (q a + 1) ^ 2 * collProb I.u id.
```
The distance to the unsplit game at pattern `D` (`advantage_ideal_D_le`) costs the hit term and
one collision term per name, and the return of the split key packages from `D` to `F` costs a
second collision term per name. -/
theorem advantage_gksIdeal_split_le_hit
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (q : N → ℕ)
    (todo : List N) (hnd : todo.Nodup) (hout : ∀ a ∈ todo, I.G.out a = true)
    (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hB : ∀ a ∈ todo, (isumAdv I Y).IsQueryBoundBy
      (fun d => if d.1 = .key a then 1 else 0) (q a)) :
    KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y ≤
      hitProbI I Y +
        2 * (todo.map fun a => ((q a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum := by
  have hD := advantage_ideal_D_le I todo hI (fun a ha => cfgIdeal_P_out I a (hout a ha)) hout Y
    (fun a d => if d.1 = .key a then 1 else 0) (fun a d => by split_ifs <;> simp)
    (fun a q' => by simpa using regCost_le_one q') q hB
  have h := advantage_gksIdeal_split_of_FD_gen I Y
    (fun a => ((q a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id) todo hnd hout
    (fun fs a ha => advantage_splitPkg_D_F_le I.u (I.f a) (I.G.dom a) (I.zeroOf a) _ _ (q a)
      (OracleAdv.isQueryBound_iff_isQueryBoundBy_one.2
        (freshRed_isQueryBoundBy I _ a Y (fun _ => 1) (q a) (hB a ha)))) _ hD
  rw [two_mul, ← add_assoc]
  exact h

/-- **The same with the queries counted by registrations.** For an adversary `Y` whose
reduction to the indexed sum makes at most `r a` registrations at each name `a` of the list,
```
advantage (gksIdeal I) (gksSplit I todo) Y ≤
  hitProbI I Y + 2 * ∑ a ∈ todo, (r a + 1) ^ 2 * collProb I.u id.
```
The log of a key package grows at registrations only. -/
theorem advantage_gksIdeal_split_le_hit_reg
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) (r : N → ℕ)
    (todo : List N) (hnd : todo.Nodup) (hout : ∀ a ∈ todo, I.G.out a = true)
    (hI : ∀ a ∈ todo, (cfgIdeal I).I a = true)
    (hB : ∀ a ∈ todo, (isumAdv I Y).IsQueryBoundBy
      (fun d => if d.1 = .key a then regCost d.2 else 0) (r a)) :
    KeyedGame.advantage (gksIdeal I) (gksSplit I todo) Y ≤
      hitProbI I Y +
        2 * (todo.map fun a => ((r a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id).sum := by
  have hD := advantage_ideal_D_le I todo hI (fun a ha => cfgIdeal_P_out I a (hout a ha)) hout Y
    (fun a d => if d.1 = .key a then regCost d.2 else 0)
    (fun a d => by split_ifs <;> simp [regCost_le_one]) (fun a q' => by simp) r hB
  have h := advantage_gksIdeal_split_of_FD_gen I Y
    (fun a => ((r a : ℝ≥0∞) + 1) ^ 2 * collProb I.u id) todo hnd hout
    (fun fs a ha => advantage_splitPkg_D_F_le_reg I.u (I.f a) (I.G.dom a) (I.zeroOf a) _ _ (r a)
      (freshRed_isQueryBoundBy I _ a Y regCost (r a) (hB a ha))) _ hD
  rw [two_mul, ← add_assoc]
  exact h

end DModeGap


section AnsInv

/-- **The facts of one outcome of a step of a key package** at the state `σ` and the query `q`:
a handle with an entry keeps it; an entry that the step adds is at the handle of a `SET`; a
handle answer comes from a `SET` or a `HAS` of that handle and the table has its entry; a
presence test that answers a handle finds an entry; a key answer to a `GET` or an evaluation
finds an entry. -/
def KPRel (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) : Prop :=
  (∀ g, σ.tab g ≠ none → z.2.tab g ≠ none) ∧
  (∀ g, z.2.tab g ≠ none → σ.tab g ≠ none ∨ ∃ hon v, q = .set g hon v) ∧
  (∀ g, z.1 = .hdl g → (∃ hon v, q = .set g hon v) ∨ q = .has g) ∧
  (∀ g, z.1 = .hdl g → z.2.tab g ≠ none) ∧
  (∀ g g', q = .has g → z.1 = .hdl g' → σ.tab g ≠ none) ∧
  (∀ g k hon, q = .get g → z.1 = .key k hon → σ.tab g ≠ none) ∧
  (∀ g x k hon, q = .eval g x → z.1 = .key k hon → σ.tab g ≠ none)

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- A registration answers a handle, or aborts or wins and keeps the state. -/
theorem regK_outcome (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool)
    (k : Sec) :
    regK (SA := SA) pat σ h hon k = (.hdl h, { σ with
      tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] }) ∨
    regK (SA := SA) pat σ h hon k = (.abort, σ) ∨ regK (SA := SA) pat σ h hon k = (.win, σ) := by
  unfold regK
  rcases logHonP σ.log k with _ | hon'
  · exact Or.inl rfl
  · simp only
    rcases patAct pat hon hon' with _ | w
    · exact Or.inl rfl
    · cases w
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- A step of a key package satisfies `KPRel`. -/
theorem keyStep_kpRel (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) :
    ∀ z ∈ (keyStep (SA := SA) u f dom ideal evl pat σ q).support, KPRel σ q z := by
  intro z hz
  cases q with
  | set h hon k =>
    simp only [keyStep] at hz
    split at hz
    · rename_i x hx
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [KPRel]
      refine ⟨fun g hg => hg, fun g hg => Or.inl hg, ?_, ?_, ?_, ?_, ?_⟩
      · rintro g hg
        have : h = g := by cases hg; rfl
        exact Or.inl ⟨hon, k, by rw [this]⟩
      · rintro g hg
        have : h = g := by cases hg; rfl
        subst this
        simp [hx]
      all_goals simp
    · rename_i hx
      rw [PMF.support_map] at hz
      obtain ⟨k', -, rfl⟩ := hz
      rcases regK_outcome (SA := SA) pat σ h hon k' with e | e | e <;> (dsimp only; rw [e])
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro g hg
          by_cases hgh : g = h
          · subst hgh; simp
          · simpa [Function.update_of_ne hgh] using hg
        · intro g hg
          by_cases hgh : g = h
          · subst hgh; exact Or.inr ⟨hon, k, rfl⟩
          · exact Or.inl (by simpa [Function.update_of_ne hgh] using hg)
        · intro g hg
          have : h = g := by cases hg; rfl
          exact Or.inl ⟨hon, k, by rw [this]⟩
        · intro g hg
          have : h = g := by cases hg; rfl
          subst this
          simp
        all_goals simp
      all_goals (simp [KPRel]; try (intro g hg; exact Or.inl hg))
  | get h =>
    simp only [keyStep] at hz
    rcases hx : σ.tab h with _ | y
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [KPRel, hx]
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [KPRel, hx]
  | has h =>
    simp only [keyStep] at hz
    rcases hx : σ.tab h with _ | y
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [KPRel, hx]
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [KPRel, hx]
  | eval h x =>
    simp only [keyStep] at hz
    rcases hx : σ.tab h with _ | y
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [KPRel, hx]
    · simp only [hx] at hz
      repeat' split at hz
      all_goals
        first
        | (rw [PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz
           first
           | (simp [KPRel, hx]; done)
           | (simp [KPRel]; intro g x1 k; constructor <;> (intro hg _ _ _; subst hg; simp [hx])))
        | (rw [PMF.support_map] at hz; obtain ⟨v, -, rfl⟩ := hz; simp [KPRel, hx])
  | _ =>
    simp only [keyStep] at hz
    rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [KPRel]

/-- The answers of a step of a key package at a handle with an entry: a presence test and a
registration answer the handle, a read and an evaluation at an input of `dom` answer a key. -/
def KPAns (dom : DIn L W Hs → Bool)
    (Φ : KPSt N L SH W A Hs Sec → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)) : Prop :=
  (∀ σ g, σ.tab g ≠ none → ∀ z ∈ (Φ σ (.has g)).support, z.1 = .hdl g) ∧
  (∀ σ g hon v, σ.tab g ≠ none → ∀ z ∈ (Φ σ (.set g hon v)).support, z.1 = .hdl g) ∧
  (∀ σ g, σ.tab g ≠ none → ∀ z ∈ (Φ σ (.get g)).support, ∃ k hon, z.1 = .key k hon) ∧
  (∀ σ g x, σ.tab g ≠ none → dom x = true →
    ∀ z ∈ (Φ σ (.eval g x)).support, ∃ k hon, z.1 = .key k hon)

/-- **The contract of a step of a key package**: the facts of every outcome and the answers at a
handle with an entry. -/
def KPOK (dom : DIn L W Hs → Bool)
    (Φ : KPSt N L SH W A Hs Sec → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)) : Prop :=
  (∀ σ q, ∀ z ∈ (Φ σ q).support, KPRel (SA := SA) σ q z) ∧ KPAns (SA := SA) dom Φ

/-- **The key package steps satisfy the contract.** -/
theorem keyStep_kpOK (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat) :
    KPOK (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (A := A) (Hs := Hs) dom
      (keyStep (SA := SA) u f dom ideal evl pat) := by
  refine ⟨fun σ q z hz => keyStep_kpRel u f dom ideal evl pat σ q z hz, ?_, ?_, ?_, ?_⟩
  · intro σ g hg z hz
    simp only [keyStep] at hz
    rcases hx : σ.tab g with _ | y
    · exact absurd hx hg
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  · intro σ g hon v hg z hz
    simp only [keyStep] at hz
    rcases hx : σ.tab g with _ | y
    · exact absurd hx hg
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  · intro σ g hg z hz
    simp only [keyStep] at hz
    rcases hx : σ.tab g with _ | y
    · exact absurd hx hg
    · simp only [hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨_, _, rfl⟩
  · intro σ g x hg hd z hz
    simp only [keyStep] at hz
    rcases hx : σ.tab g with _ | y
    · exact absurd hx hg
    · simp only [hx, hd, ↓reduceIte] at hz
      repeat' split at hz
      all_goals
        first
        | (rw [PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨_, _, rfl⟩)
        | (rw [PMF.support_map] at hz; obtain ⟨v, -, rfl⟩ := hz; exact ⟨_, _, rfl⟩)

/-- The outcome `z` has the answer and the entries of `r`: it satisfies `KPRel` when `r` does. -/
theorem KPRel.transport {σ : KPSt N L SH W A Hs Sec} {q : CQ N L SH SQ W A Hs Sec}
    {r z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec} (hr : KPRel σ q r) (h1 : z.1 = r.1)
    (h2 : ∀ g, z.2.tab g ≠ none ↔ r.2.tab g ≠ none) : KPRel σ q z := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hr
  refine ⟨fun x hx => (h2 x).2 (a x hx), fun x hx => b x ((h2 x).1 hx), fun x hx => c x (h1 ▸ hx),
    fun x hx => (h2 x).2 (d x (h1 ▸ hx)), fun x y hq hz => e x y hq (h1 ▸ hz),
    fun x k hon hq hz => f x k hon hq (h1 ▸ hz), fun x y k hon hq hz => g x y k hon hq (h1 ▸ hz)⟩

/-- The table of the key package after `reTab` has the same handles with an entry. -/
theorem reTab_tab_ne (h : GH N SH A) (v : Sec) (σ : KPSt N L SH W A Hs Sec) (g : GH N SH A) :
    (reTab h v σ).tab g ≠ none ↔ σ.tab g ≠ none := by
  unfold reTab
  by_cases hg : g = h
  · subst hg
    simp only [Function.update_self]
    rcases σ.tab g with _ | x
    · simp
    · simp
  · simp [Function.update_of_ne hg]

/-- **The split key package steps satisfy the contract.** -/
theorem splitStep_kpOK (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (pat : Pat) :
    KPOK (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (A := A) (Hs := Hs) dom
      (splitStep (SA := SA) u₁ u₂ f dom evl pat) := by
  have hK := keyStep_kpOK (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (A := A)
    (Hs := Hs) u₁ f dom true evl pat
  have hns : ∀ (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec), (∀ h hon k, q ≠ .set h hon k) →
      splitStep (SA := SA) u₁ u₂ f dom evl pat σ q = keyStep u₁ f dom true evl pat σ q := by
    intro σ q hq
    cases q with
    | set h hon k => exact absurd rfl (hq h hon k)
    | _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ q z hz
    by_cases hq : ∀ h hon k, q ≠ .set h hon k
    · rw [hns σ q hq] at hz
      exact hK.1 σ q z hz
    · push Not at hq
      obtain ⟨h, hon, k, rfl⟩ := hq
      rcases hx : σ.tab h with _ | x
      · simp only [splitStep, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image, hx,
          Option.isNone_none, ↓reduceIte] at hz
        obtain ⟨v, -, r, hr, rfl⟩ := hz
        refine (hK.1 σ _ r hr).transport rfl fun g => ?_
        exact reTab_tab_ne h v r.2 g
      · rw [splitStep_set_some u₁ u₂ f dom evl pat σ h hon k x hx] at hz
        rw [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨fun g hg => hg, fun g hg => Or.inl hg, ?_, ?_, ?_, ?_, ?_⟩
        · rintro g hg
          have : h = g := by cases hg; rfl
          exact Or.inl ⟨hon, k, by rw [this]⟩
        · rintro g hg
          have : h = g := by cases hg; rfl
          subst this
          simp [hx]
        all_goals simp
  · intro σ g hg z hz
    rw [hns σ _ (by simp)] at hz
    exact hK.2.1 σ g hg z hz
  · intro σ g hon v hg z hz
    rcases hx : σ.tab g with _ | x
    · exact absurd hx hg
    · rw [splitStep_set_some u₁ u₂ f dom evl pat σ g hon v x hx] at hz
      rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
  · intro σ g hg z hz
    rw [hns σ _ (by simp)] at hz
    exact hK.2.2.2.1 σ g hg z hz
  · intro σ g x hg hd z hz
    rw [hns σ _ (by simp)] at hz
    exact hK.2.2.2.2 σ g x hg hd z hz

section Hub

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The contract of a hub oracle** (the oracle of the components under the end of the game).
`rc s g` says that the key table of the name of `g` has an entry at `g`, `hashed s a` that the
hash has digested `a`, `hfree s` that no two digested arguments of a collision-free hash have
one digest, and `live s` that the game has not ended. The fields state what a step does to the
tables, which answers carry a handle, and which answers a query at a recorded handle gets. -/
structure HubAns {S : Type}
    (orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)) where
  /-- The game has not ended. -/
  live : S → Prop
  /-- The table of the name of `g` has an entry at `g`. -/
  rc : S → GH N SH A → Prop
  /-- The hash has digested the argument. -/
  hashed : S → A → Prop
  /-- The digested arguments have no collision, when the hash aborts at one. -/
  hfree : S → Prop
  live_end : ∀ s q, ∀ y ∈ (orc s q).support, endA y.1 = none → live s ∧ live y.2
  mono_rc : ∀ s q, ∀ y ∈ (orc s q).support, ∀ g, rc s g → rc y.2 g
  mono_hashed : ∀ s q, ∀ y ∈ (orc s q).support, ∀ a, hashed s a → hashed y.2 a
  hfree_pres : ∀ s q, ∀ y ∈ (orc s q).support, hfree s → hfree y.2
  new_rc : ∀ s q, ∀ y ∈ (orc s q).support, ∀ g, rc y.2 g →
    rc s g ∨ ∃ hon v, q = ⟨.key g.name, .set g hon v⟩
  hdl_form : ∀ s q, ∀ y ∈ (orc s q).support, ∀ g, y.1.2 = .hdl g →
    (∃ hon v, q.2 = .set g hon v) ∨ q.2 = .has g
  has_ans : ∀ s g, live s → rc s g →
    ∀ y ∈ (orc s ⟨.key g.name, .has g⟩).support, y.1.2 = .hdl g
  has_rc : ∀ s g, ∀ y ∈ (orc s ⟨.key g.name, .has g⟩).support, y.1.2 = .hdl g → rc s g
  set_ans : ∀ s g hon v, live s → rc s g →
    ∀ y ∈ (orc s ⟨.key g.name, .set g hon v⟩).support, y.1.2 = .hdl g
  set_rc : ∀ s g hon v, ∀ y ∈ (orc s ⟨.key g.name, .set g hon v⟩).support,
    y.1.2 = .hdl g → rc y.2 g
  get_ans : ∀ s g, live s → rc s g →
    ∀ y ∈ (orc s ⟨.key g.name, .get g⟩).support, ∃ k hon, y.1.2 = .key k hon
  get_rc : ∀ s g, ∀ y ∈ (orc s ⟨.key g.name, .get g⟩).support, ∀ k hon,
    y.1.2 = .key k hon → rc s g
  eval_ans : ∀ s g x, I.G.dom g.name x = true → live s → rc s g →
    ∀ y ∈ (orc s ⟨.key g.name, .eval g x⟩).support, ∃ k hon, y.1.2 = .key k hon
  eval_rc : ∀ s g x, ∀ y ∈ (orc s ⟨.key g.name, .eval g x⟩).support, ∀ k hon,
    y.1.2 = .key k hon → rc s g
  hash_ans : ∀ s a, live s → hfree s → hashed s a →
    ∀ y ∈ (orc s ⟨.hash, .hash a⟩).support, ∃ d, y.1.2 = .dig d
  hash_dig : ∀ s a, ∀ y ∈ (orc s ⟨.hash, .hash a⟩).support, ∀ d, y.1.2 = .dig d →
    hashed y.2 a

/-- **The conditions that the layer checks before it registers a derived key at `g`**: the
expand step has the parent and the label of its name and passes the check; the extract step has
the parents of its kind. -/
def DerivOK : GH N SH A → Prop
  | .xpd n h a =>
    match I.G.kind n with
    | .xpd p => h.name = p ∧ I.chk n h a = true ∧ ∃ l, I.G.lab n = some l
    | .mac p => h.name = p ∧ I.chk n h a = true
    | _ => False
  | .xtr n h₁ h₂ =>
    match I.G.kind n with
    | .xtr s i .ikm => h₁ = .const s ∧ h₂.name = i
    | .xtr s i .salt => h₁.name = s ∧ h₂ = .const i
    | .xtr s i .src => h₁.name = s ∧ ∃ sh, h₂ = .src i sh
    | _ => False
  | _ => True

variable {I} {S : Type} {orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)}

/-- **A handle that the game records is supported**: a derived handle passes the checks of the
layer, the arguments of an expand step are digested and its parent has an entry, and a parent of
an extract step has an entry. -/
def HubAns.Sound (H : HubAns I orc) (s : S) : GH N SH A → Prop
  | .xpd n h a => DerivOK I (.xpd n h a) ∧ H.hashed s a ∧ H.rc s h
  | .xtr n h₁ h₂ => DerivOK I (.xtr n h₁ h₂) ∧
    (match I.G.kind n with
      | .xtr _ _ .ikm => H.rc s h₂
      | .xtr _ _ .salt => H.rc s h₁
      | .xtr _ _ .src => H.rc s h₁
      | _ => True)
  | _ => True

/-- **The invariant of the game state**: the hash is collision-free, and every recorded handle is
supported. -/
def HubAns.Inv (H : HubAns I orc) (s : S) : Prop :=
  H.hfree s ∧ ∀ g, H.rc s g → H.Sound s g

theorem HubAns.sound_mono (H : HubAns I orc) {s s' : S} (hr : ∀ g, H.rc s g → H.rc s' g)
    (hh : ∀ a, H.hashed s a → H.hashed s' a) {g : GH N SH A} (hg : H.Sound s g) :
    H.Sound s' g := by
  cases g with
  | xpd n h a => exact ⟨hg.1, hh _ hg.2.1, hr _ hg.2.2⟩
  | xtr n h₁ h₂ =>
    refine ⟨hg.1, ?_⟩
    have := hg.2
    generalize I.G.kind n = kd at this ⊢
    rcases kd with _ | _ | _ | ⟨s, i, x⟩ | p | p
    · trivial
    · trivial
    · trivial
    · cases x <;> exact hr _ this
    · trivial
    · trivial
  | _ => trivial

/-- A query that registers nothing unsupported keeps the invariant. -/
theorem HubAns.inv_step (H : HubAns I orc) {s : S} (hs : H.Inv s) (q : HQ N L SH SQ W A Hs Sec)
    (hq : ∀ g hon v, q = ⟨.key g.name, .set g hon v⟩ → H.Sound s g)
    {y : HA N SH SA A Hs Sec × S} (hy : y ∈ (orc s q).support) : H.Inv y.2 := by
  refine ⟨H.hfree_pres s q y hy hs.1, fun g hg => ?_⟩
  have hmono := H.mono_rc s q y hy
  have hmonoh := H.mono_hashed s q y hy
  rcases H.new_rc s q y hy g hg with h | ⟨hon, v, hq'⟩
  · exact H.sound_mono hmono hmonoh (hs.2 g h)
  · exact H.sound_mono hmono hmonoh (hq g hon v hq')

end Hub

section Prog

variable {S : Type} (orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S))

/-- **A run of `hasK`**: the presence test answers a handle and the run continues, or answers
otherwise and the run ends with that answer. -/
theorem mem_run_hasK (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) (s : S)
    {y : (Unit × HA N SH SA A Hs Sec) × S} (hy : y ∈ (OracleAdv.run orc (hasK h k) s).support) :
    ∃ y₁ ∈ (orc s ⟨.key h.name, .has h⟩).support,
      (∃ g', y₁.1.2 = .hdl g' ∧ y ∈ (OracleAdv.run orc k y₁.2).support) ∨
      ((∀ g', y₁.1.2 ≠ .hdl g') ∧ y = (((), y₁.1), y₁.2)) := by
  unfold hasK at hy
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
  obtain ⟨y₁, h1, hy⟩ := hy
  refine ⟨y₁, h1, ?_⟩
  rcases hh : y₁.1.2 with g' | ⟨k', hon⟩ | d | a' | r | _ | _ | _ <;> rw [hh] at hy
  · exact Or.inl ⟨g', rfl, hy⟩
  all_goals
    refine Or.inr ⟨fun g'' h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy

/-- **A run of `digK`**: the hash answers a digest and the run continues, or answers otherwise
and the run ends with that answer. -/
theorem mem_run_digK (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec) (s : S)
    {y : (Unit × HA N SH SA A Hs Sec) × S} (hy : y ∈ (OracleAdv.run orc (digK a k) s).support) :
    ∃ y₁ ∈ (orc s ⟨.hash, .hash a⟩).support,
      (∃ d, y₁.1.2 = .dig d ∧ y ∈ (OracleAdv.run orc (k d) y₁.2).support) ∨
      ((∀ d, y₁.1.2 ≠ .dig d) ∧ y = (((), y₁.1), y₁.2)) := by
  unfold digK at hy
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
  obtain ⟨y₁, h1, hy⟩ := hy
  refine ⟨y₁, h1, ?_⟩
  rcases hh : y₁.1.2 with g' | ⟨k', hon⟩ | d | a' | r | _ | _ | _ <;> rw [hh] at hy
  · refine Or.inr ⟨fun g'' h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy
  · refine Or.inr ⟨fun g'' h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy
  · exact Or.inl ⟨d, rfl, hy⟩
  all_goals
    refine Or.inr ⟨fun g'' h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy

/-- **A run of `getK`**: the read answers a key and the run continues, or answers otherwise and
the run ends with that answer. -/
theorem mem_run_getK (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (s : S)
    {y : (Unit × HA N SH SA A Hs Sec) × S} (hy : y ∈ (OracleAdv.run orc (getK h k) s).support) :
    ∃ y₁ ∈ (orc s ⟨.key h.name, .get h⟩).support,
      (∃ v hon, y₁.1.2 = .key v hon ∧ y ∈ (OracleAdv.run orc (k v hon) y₁.2).support) ∨
      ((∀ v hon, y₁.1.2 ≠ .key v hon) ∧ y = (((), y₁.1), y₁.2)) := by
  unfold getK at hy
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
  obtain ⟨y₁, h1, hy⟩ := hy
  refine ⟨y₁, h1, ?_⟩
  rcases hh : y₁.1.2 with g' | ⟨k', hon⟩ | d | a' | r | _ | _ | _ <;> rw [hh] at hy
  · refine Or.inr ⟨fun v hon h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy
  · exact Or.inl ⟨k', hon, rfl, hy⟩
  all_goals
    refine Or.inr ⟨fun v hon h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy

/-- **A run of `evalK`**: the evaluation answers a key and the run continues, or answers
otherwise and the run ends with that answer. -/
theorem mem_run_evalK (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) (s : S)
    {y : (Unit × HA N SH SA A Hs Sec) × S} (hy : y ∈ (OracleAdv.run orc (evalK h x k) s).support) :
    ∃ y₁ ∈ (orc s ⟨.key h.name, .eval h x⟩).support,
      (∃ v hon, y₁.1.2 = .key v hon ∧ y ∈ (OracleAdv.run orc (k v hon) y₁.2).support) ∨
      ((∀ v hon, y₁.1.2 ≠ .key v hon) ∧ y = (((), y₁.1), y₁.2)) := by
  unfold evalK at hy
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
  obtain ⟨y₁, h1, hy⟩ := hy
  refine ⟨y₁, h1, ?_⟩
  rcases hh : y₁.1.2 with g' | ⟨k', hon⟩ | d | a' | r | _ | _ | _ <;> rw [hh] at hy
  · refine Or.inr ⟨fun v hon h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy
  · exact Or.inl ⟨k', hon, rfl, hy⟩
  all_goals
    refine Or.inr ⟨fun v hon h => (by cases h), ?_⟩
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    exact hy

/-- **A run of `setK`** is the answer of the `SET` and its state. -/
theorem mem_run_setK (g : GH N SH A) (hon : Bool) (v : Sec) (s : S)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (setK g hon v : Pg N L SH SQ SA W A Hs Sec) s).support) :
    ∃ y₁ ∈ (orc s ⟨.key g.name, .set g hon v⟩).support, y = (((), y₁.1), y₁.2) := by
  unfold setK fwd at hy
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
  obtain ⟨y₁, h1, hy⟩ := hy
  refine ⟨y₁, h1, ?_⟩
  rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
  exact hy

end Prog

section LayerRun

variable [Fintype N] {I : KDInst N L SH SQ SA W A Hs Sec} {S : Type}
  {orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)} (H : HubAns I orc)

/-- The tables and the digests only grow. -/
def HubAns.Le (s s' : S) : Prop := (∀ g, H.rc s g → H.rc s' g) ∧ (∀ a, H.hashed s a → H.hashed s' a)

theorem HubAns.Le.refl (s : S) : H.Le s s := ⟨fun _ h => h, fun _ h => h⟩

theorem HubAns.Le.trans {s₁ s₂ s₃ : S} (h₁ : H.Le s₁ s₂) (h₂ : H.Le s₂ s₃) : H.Le s₁ s₃ :=
  ⟨fun g h => h₂.1 g (h₁.1 g h), fun a h => h₂.2 a (h₁.2 a h)⟩

theorem HubAns.le_of_mem {s : S} {q : HQ N L SH SQ W A Hs Sec} {y : HA N SH SA A Hs Sec × S}
    (hy : y ∈ (orc s q).support) : H.Le s y.2 :=
  ⟨H.mono_rc s q y hy, H.mono_hashed s q y hy⟩

/-- **What a run of a layer program that registers at `T` guarantees**: the invariant holds at
its end, the tables only grew, and an answer that is a handle is at `T` and recorded. -/
def HubAns.PostD (T : GH N SH A → Prop) (s : S) (y : (Unit × HA N SH SA A Hs Sec) × S) : Prop :=
  H.Inv y.2 ∧ H.Le s y.2 ∧ ∀ g, y.1.2.2 = .hdl g → T g ∧ H.rc y.2 g

variable {H}

/-- A query that is not a `SET` keeps the invariant. -/
theorem HubAns.step_nset {s : S} (hs : H.Inv s) {q : HQ N L SH SQ W A Hs Sec}
    (hq : ∀ g hon v, q ≠ ⟨.key g.name, .set g hon v⟩) {y : HA N SH SA A Hs Sec × S}
    (hy : y ∈ (orc s q).support) : H.Inv y.2 ∧ H.Le s y.2 :=
  ⟨H.inv_step hs q (fun g hon v e => absurd e (hq g hon v)) hy, H.le_of_mem hy⟩

/-- A presence test that answers a handle: the handle is the tested one and has an entry. -/
theorem HubAns.step_has {s : S} (hs : H.Inv s) {h : GH N SH A}
    {y : HA N SH SA A Hs Sec × S} (hy : y ∈ (orc s ⟨.key h.name, .has h⟩).support) {g' : GH N SH A}
    (hg : y.1.2 = .hdl g') : g' = h ∧ H.rc s h ∧ H.Inv y.2 ∧ H.Le s y.2 := by
  have hi := H.step_nset hs (q := ⟨.key h.name, .has h⟩) (by intros; simp) hy
  have := H.hdl_form s _ y hy g' hg
  simp only [reduceCtorEq, exists_false, false_or, CQ.has.injEq] at this
  subst this
  exact ⟨rfl, H.has_rc s _ y hy hg, hi⟩

theorem HubAns.step_dig {s : S} (hs : H.Inv s) {a : A} {y : HA N SH SA A Hs Sec × S}
    (hy : y ∈ (orc s ⟨.hash, .hash a⟩).support) {d : Hs} (hg : y.1.2 = .dig d) :
    H.hashed y.2 a ∧ H.Inv y.2 ∧ H.Le s y.2 :=
  ⟨H.hash_dig s a y hy d hg, H.step_nset hs (by intros; simp) hy⟩

theorem HubAns.step_get {s : S} (hs : H.Inv s) {h : GH N SH A} {y : HA N SH SA A Hs Sec × S}
    (hy : y ∈ (orc s ⟨.key h.name, .get h⟩).support) {v : Sec} {hon : Bool}
    (hg : y.1.2 = .key v hon) : H.rc s h ∧ H.Inv y.2 ∧ H.Le s y.2 :=
  ⟨H.get_rc s h y hy v hon hg, H.step_nset hs (by intros; simp) hy⟩

theorem HubAns.step_eval {s : S} (hs : H.Inv s) {h : GH N SH A} {x : DIn L W Hs}
    {y : HA N SH SA A Hs Sec × S} (hy : y ∈ (orc s ⟨.key h.name, .eval h x⟩).support)
    {v : Sec} {hon : Bool} (hg : y.1.2 = .key v hon) : H.rc s h ∧ H.Inv y.2 ∧ H.Le s y.2 :=
  ⟨H.eval_rc s h x y hy v hon hg, H.step_nset hs (by intros; simp) hy⟩

/-- A query that is not a `SET` or a presence test answers no handle. -/
theorem HubAns.step_nohdl (H : HubAns I orc) {s : S} {q : HQ N L SH SQ W A Hs Sec}
    (hq1 : ∀ g hon v, q.2 ≠ .set g hon v) (hq2 : ∀ g, q.2 ≠ .has g)
    {y : HA N SH SA A Hs Sec × S} (hy : y ∈ (orc s q).support) :
    ∀ g, y.1.2 ≠ .hdl g := by
  intro g hg
  rcases H.hdl_form s q y hy g hg with ⟨hon, v, e⟩ | e
  · exact hq1 g hon v e
  · exact hq2 g e

/-- **A `SET` of a supported handle**: the invariant holds afterwards, and an answer that is a
handle is the registered handle with an entry. -/
theorem HubAns.step_set {s : S} (hs : H.Inv s) {g : GH N SH A} (hg : H.Sound s g) {hon : Bool}
    {v : Sec} {y : HA N SH SA A Hs Sec × S}
    (hy : y ∈ (orc s ⟨.key g.name, .set g hon v⟩).support) :
    H.Inv y.2 ∧ H.Le s y.2 ∧ ∀ g', y.1.2 = .hdl g' → g' = g ∧ H.rc y.2 g' := by
  refine ⟨H.inv_step hs _ ?_ hy, H.le_of_mem hy, fun g' hg' => ?_⟩
  · intro g'' hon' v' e
    simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at e
    obtain ⟨-, rfl, -, -⟩ := e
    exact hg
  · have := H.hdl_form s _ y hy g' hg'
    simp only [CQ.set.injEq, reduceCtorEq, or_false] at this
    obtain ⟨hon', v', rfl, -, -⟩ := this
    exact ⟨rfl, H.set_rc s _ hon v y hy hg'⟩

end LayerRun

section LayerD

variable [Fintype N] {I : KDInst N L SH SQ SA W A Hs Sec} {S : Type}
  {orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)} {H : HubAns I orc}
  {T : GH N SH A → Prop}

theorem HubAns.PostD.of_le {s₀ s₁ : S} {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : H.PostD T s₁ y) (hle : H.Le s₀ s₁) : H.PostD T s₀ y :=
  ⟨hy.1, hle.trans H hy.2.1, hy.2.2⟩

/-- A program that ends at once keeps the invariant and answers no handle that is not recorded. -/
theorem HubAns.postD_exit {s : S} {y₁ : HA N SH SA A Hs Sec × S} (hi : H.Inv y₁.2)
    (hle : H.Le s y₁.2) (hn : ∀ g, y₁.1.2 ≠ .hdl g) : H.PostD T s (((), y₁.1), y₁.2) :=
  ⟨hi, hle, fun g hg => absurd hg (hn g)⟩

theorem HubAns.postD_refuse {s : S} (hs : H.Inv s) {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (refuse : Pg N L SH SQ SA W A Hs Sec) s).support) :
    H.PostD T s y := by
  rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
  subst hy
  exact ⟨hs, HubAns.Le.refl H s, fun g hg => by cases hg⟩

/-- A presence test followed by `k`. -/
theorem HubAns.postD_hasK {s : S} (hs : H.Inv s) (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ s₁, H.Inv s₁ → H.Le s s₁ → H.rc s₁ h → ∀ y ∈ (OracleAdv.run orc k s₁).support,
      H.PostD T s₁ y) {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (hasK h k) s).support) : H.PostD T s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_hasK orc h k s hy
  rcases hy1 with ⟨g', hg', hy2⟩ | ⟨hng, rfl⟩
  · obtain ⟨rfl, hrc, hi1, hle1⟩ := H.step_has hs h1 hg'
    exact (hk y₁.2 hi1 hle1 (hle1.1 _ hrc) y hy2).of_le hle1
  · exact H.postD_exit (H.step_nset hs (by intros; simp) h1).1 (H.step_nset hs (by intros; simp) h1).2 hng

/-- A digest followed by `k`. -/
theorem HubAns.postD_digK {s : S} (hs : H.Inv s) (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ d s₁, H.Inv s₁ → H.Le s s₁ → H.hashed s₁ a →
      ∀ y ∈ (OracleAdv.run orc (k d) s₁).support, H.PostD T s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (digK a k) s).support) : H.PostD T s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_digK orc a k s hy
  rcases hy1 with ⟨d, hd, hy2⟩ | ⟨hnd, rfl⟩
  · obtain ⟨hh, hi1, hle1⟩ := H.step_dig hs h1 hd
    exact (hk d y₁.2 hi1 hle1 hh y hy2).of_le hle1
  · exact H.postD_exit (H.step_nset hs (by intros; simp) h1).1 (H.step_nset hs (by intros; simp) h1).2
      (H.step_nohdl (by intros; simp) (by intros; simp) h1)

/-- A read followed by `k`. -/
theorem HubAns.postD_getK {s : S} (hs : H.Inv s) (h : GH N SH A)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ v hon s₁, H.Inv s₁ → H.Le s s₁ → H.rc s₁ h →
      ∀ y ∈ (OracleAdv.run orc (k v hon) s₁).support, H.PostD T s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (getK h k) s).support) : H.PostD T s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_getK orc h k s hy
  rcases hy1 with ⟨v, hon, hv, hy2⟩ | ⟨hnv, rfl⟩
  · obtain ⟨hrc, hi1, hle1⟩ := H.step_get hs h1 hv
    exact (hk v hon y₁.2 hi1 hle1 (hle1.1 _ hrc) y hy2).of_le hle1
  · exact H.postD_exit (H.step_nset hs (by intros; simp) h1).1 (H.step_nset hs (by intros; simp) h1).2
      (H.step_nohdl (by intros; simp) (by intros; simp) h1)

/-- An evaluation followed by `k`. -/
theorem HubAns.postD_evalK {s : S} (hs : H.Inv s) (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ v hon s₁, H.Inv s₁ → H.Le s s₁ → H.rc s₁ h →
      ∀ y ∈ (OracleAdv.run orc (k v hon) s₁).support, H.PostD T s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (evalK h x k) s).support) : H.PostD T s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_evalK orc h x k s hy
  rcases hy1 with ⟨v, hon, hv, hy2⟩ | ⟨hnv, rfl⟩
  · obtain ⟨hrc, hi1, hle1⟩ := H.step_eval hs h1 hv
    exact (hk v hon y₁.2 hi1 hle1 (hle1.1 _ hrc) y hy2).of_le hle1
  · exact H.postD_exit (H.step_nset hs (by intros; simp) h1).1 (H.step_nset hs (by intros; simp) h1).2
      (H.step_nohdl (by intros; simp) (by intros; simp) h1)

/-- A `SET` of a supported handle at the target. -/
theorem HubAns.postD_setK {s : S} (hs : H.Inv s) (g : GH N SH A) (hT : T g) (hg : H.Sound s g)
    (hon : Bool) (v : Sec) {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (setK g hon v : Pg N L SH SQ SA W A Hs Sec) s).support) :
    H.PostD T s y := by
  obtain ⟨y₁, h1, rfl⟩ := mem_run_setK orc g hon v s hy
  obtain ⟨hi, hle, hans⟩ := H.step_set hs hg h1
  exact ⟨hi, hle, fun g' hg' => by
    obtain ⟨rfl, hr⟩ := hans g' hg'
    exact ⟨hT, hr⟩⟩

/-- **The expand step registers only its own handle and records it supported**: the invariant
holds at the end of `doXpd`, the tables only grow, and an answer that is a handle is
`GH.xpd n h a` with an entry. -/
theorem HubAns.doXpd_post (n : N) (h : GH N SH A) (a : A) {s : S} (hs : H.Inv s)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXpd I n h a) s).support) :
    H.PostD (fun g => g = GH.xpd n h a) s y := by
  unfold doXpd at hy
  split at hy
  · rename_i p hk
    split at hy
    · rename_i hc
      refine H.postD_hasK hs h _ (fun s₁ hi₁ hle₁ hrc₁ => ?_) hy
      intro y hy
      refine H.postD_digK hi₁ a _ (fun d s₂ hi₂ hle₂ hh₂ => ?_) hy
      intro y hy
      split at hy
      · rename_i l hl
        refine H.postD_evalK hi₂ h _ _ (fun v hon s₃ hi₃ hle₃ hrc₃ => ?_) hy
        intro y hy
        refine H.postD_setK (T := fun g => g = GH.xpd n h a) hi₃ (GH.xpd n h a) rfl ⟨?_, hle₃.2 _ hh₂, hrc₃⟩ hon v hy
        simp only [DerivOK, hk]
        exact ⟨hc.1, hc.2, l, hl⟩
      · exact H.postD_refuse hi₂ hy
    · exact H.postD_refuse hs hy
  · rename_i p hk
    split at hy
    · rename_i hc
      refine H.postD_hasK hs h _ (fun s₁ hi₁ hle₁ hrc₁ => ?_) hy
      intro y hy
      refine H.postD_digK hi₁ a _ (fun d s₂ hi₂ hle₂ hh₂ => ?_) hy
      intro y hy
      refine H.postD_evalK hi₂ h _ _ (fun v hon s₃ hi₃ hle₃ hrc₃ => ?_) hy
      intro y hy
      refine H.postD_setK (T := fun g => g = GH.xpd n h a) hi₃ (GH.xpd n h a) rfl ⟨?_, hle₃.2 _ hh₂, hrc₃⟩ hon v hy
      simp only [DerivOK, hk]
      exact ⟨hc.1, hc.2⟩
    · exact H.postD_refuse hs hy
  · exact H.postD_refuse hs hy

/-- **The extract step registers only a handle of its derivation and records it supported**: the
invariant holds at the end of `doXtr`, the tables only grow, and an answer that is a handle is
`GH.xtr n h₁ h₂'` for some `h₂'`, with an entry. -/
theorem HubAns.doXtr_post (n : N) (h₁ h₂ : GH N SH A) {s : S} (hs : H.Inv s)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXtr I n h₁ h₂) s).support) :
    H.PostD (fun g => ∃ h₂', g = GH.xtr n h₁ h₂') s y := by
  unfold doXtr at hy
  split at hy
  · rename_i s' i hk
    split at hy
    · rename_i hc
      refine H.postD_evalK hs h₂ _ _ (fun v hon s₁ hi₁ hle₁ hrc₁ => ?_) hy
      intro y hy
      refine H.postD_setK (T := fun g => ∃ h₂', g = GH.xtr n h₁ h₂') hi₁ (GH.xtr n h₁ h₂)
        ⟨_, rfl⟩ ⟨?_, ?_⟩ hon v hy
      · simp only [DerivOK, hk]
        exact hc
      · simp only [hk]
        exact hrc₁
    · exact H.postD_refuse hs hy
  · rename_i s' i hk
    split at hy
    · rename_i hc
      refine H.postD_evalK hs h₁ _ _ (fun v hon s₁ hi₁ hle₁ hrc₁ => ?_) hy
      intro y hy
      refine H.postD_setK (T := fun g => ∃ h₂', g = GH.xtr n h₁ h₂') hi₁ (GH.xtr n h₁ h₂)
        ⟨_, rfl⟩ ⟨?_, ?_⟩ hon v hy
      · simp only [DerivOK, hk]
        exact hc
      · simp only [hk]
        exact hrc₁
    · exact H.postD_refuse hs hy
  · rename_i s' i hk
    split at hy
    · rename_i m sh
      split at hy
      · rename_i hc
        refine H.postD_getK hs h₁ _ (fun salt hon₁ s₁ hi₁ hle₁ hrc₁ => ?_) hy
        intro y hy
        rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
        obtain ⟨y₂, h2, hy2⟩ := hy
        have hn2 := H.step_nset hi₁ (q := ⟨.src i, .srcXtr sh salt⟩) (by intros; simp) h2
        refine (?_ : H.PostD _ y₂.2 y).of_le hn2.2
        split at hy2
        · rename_i v hv
          refine H.postD_setK (T := fun g => ∃ h₂', g = GH.xtr n h₁ h₂') hn2.1
            (GH.xtr n h₁ (.src i v.1)) ⟨_, rfl⟩ ⟨?_, ?_⟩ _ _ hy2
          · simp only [DerivOK, hk]
            exact ⟨hc.1, _, rfl⟩
          · simp only [hk]
            exact hn2.2.1 _ hrc₁
        · exact H.postD_refuse hn2.1 hy2
      · exact H.postD_refuse hs hy
    · exact H.postD_refuse hs hy
  · exact H.postD_refuse hs hy

/-- **A derivation at an extract name that is not a source registers the queried handle**: when
the kind of `n` is `xtr _ _ .ikm` or `xtr _ _ .salt`, an answer that is a handle is exactly
`GH.xtr n h₁ h₂`, with an entry. -/
theorem HubAns.doXtr_post_nsrc (n : N) (h₁ h₂ : GH N SH A)
    (hns : ∀ s' i, I.G.kind n ≠ .xtr s' i .src) {s : S} (hs : H.Inv s)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXtr I n h₁ h₂) s).support) :
    H.PostD (fun g => g = GH.xtr n h₁ h₂) s y := by
  unfold doXtr at hy
  split at hy
  · rename_i s' i hk
    split at hy
    · rename_i hc
      refine H.postD_evalK hs h₂ _ _ (fun v hon s₁ hi₁ hle₁ hrc₁ => ?_) hy
      intro y hy
      refine H.postD_setK (T := fun g => g = GH.xtr n h₁ h₂) hi₁ (GH.xtr n h₁ h₂)
        rfl ⟨?_, ?_⟩ hon v hy
      · simp only [DerivOK, hk]
        exact hc
      · simp only [hk]
        exact hrc₁
    · exact H.postD_refuse hs hy
  · rename_i s' i hk
    split at hy
    · rename_i hc
      refine H.postD_evalK hs h₁ _ _ (fun v hon s₁ hi₁ hle₁ hrc₁ => ?_) hy
      intro y hy
      refine H.postD_setK (T := fun g => g = GH.xtr n h₁ h₂) hi₁ (GH.xtr n h₁ h₂)
        rfl ⟨?_, ?_⟩ hon v hy
      · simp only [DerivOK, hk]
        exact hc
      · simp only [hk]
        exact hrc₁
    · exact H.postD_refuse hs hy
  · rename_i s' i hk
    exact absurd hk (hns s' i)
  · exact H.postD_refuse hs hy

end LayerD

section LayerR

variable [Fintype N] {I : KDInst N L SH SQ SA W A Hs Sec} {S : Type}
  {orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)} {H : HubAns I orc}

/-- **What a run of a layer program that re-derives a recorded handle `t` guarantees**: the
invariant holds at its end, the tables only grew, the game is live, and the answer is `t`. -/
def HubAns.PostR (t : GH N SH A) (s : S) (y : (Unit × HA N SH SA A Hs Sec) × S) : Prop :=
  H.Inv y.2 ∧ H.Le s y.2 ∧ H.live y.2 ∧ y.1.2.2 = .hdl t

theorem HubAns.PostR.of_le {t : GH N SH A} {s₀ s₁ : S} {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : H.PostR t s₁ y) (hle : H.Le s₀ s₁) : H.PostR t s₀ y :=
  ⟨hy.1, hle.trans H hy.2.1, hy.2.2⟩

theorem HubAns.endA_none {a : HA N SH SA A Hs Sec} (h : (∃ g, a.2 = .hdl g) ∨ (∃ k hon, a.2 = .key k hon) ∨ (∃ d, a.2 = .dig d)) :
    endA a = none := by
  rcases h with ⟨g, hg⟩ | ⟨k, hon, hg⟩ | ⟨d, hg⟩ <;> simp [endA, hg]

theorem HubAns.postR_hasK {t : GH N SH A} {s : S} (hs : H.Inv s) (hl : H.live s) {h : GH N SH A}
    (hrc : H.rc s h) (k : Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ s₁, H.Inv s₁ → H.Le s s₁ → H.live s₁ →
      ∀ y ∈ (OracleAdv.run orc k s₁).support, H.PostR t s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (hasK h k) s).support) : H.PostR t s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_hasK orc h k s hy
  have ha := H.has_ans s h hl hrc y₁ h1
  rcases hy1 with ⟨g', hg', hy2⟩ | ⟨hng, rfl⟩
  · obtain ⟨-, -, hi1, hle1⟩ := H.step_has hs h1 hg'
    have hlv := (H.live_end s _ y₁ h1 (HubAns.endA_none (Or.inl ⟨g', hg'⟩))).2
    exact (hk y₁.2 hi1 hle1 hlv y hy2).of_le hle1
  · exact absurd ha (hng h)

theorem HubAns.postR_digK {t : GH N SH A} {s : S} (hs : H.Inv s) (hl : H.live s) {a : A}
    (hh : H.hashed s a) (k : Hs → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ d s₁, H.Inv s₁ → H.Le s s₁ → H.live s₁ →
      ∀ y ∈ (OracleAdv.run orc (k d) s₁).support, H.PostR t s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (digK a k) s).support) : H.PostR t s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_digK orc a k s hy
  obtain ⟨d₀, hd₀⟩ := H.hash_ans s a hl hs.1 hh y₁ h1
  rcases hy1 with ⟨d, hd, hy2⟩ | ⟨hnd, rfl⟩
  · obtain ⟨-, hi1, hle1⟩ := H.step_dig hs h1 hd
    have hlv := (H.live_end s _ y₁ h1 (HubAns.endA_none (Or.inr (Or.inr ⟨d, hd⟩)))).2
    exact (hk d y₁.2 hi1 hle1 hlv y hy2).of_le hle1
  · exact absurd hd₀ (hnd d₀)

theorem HubAns.postR_evalK {t : GH N SH A} {s : S} (hs : H.Inv s) (hl : H.live s) {h : GH N SH A}
    {x : DIn L W Hs} (hd : I.G.dom h.name x = true) (hrc : H.rc s h)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ v hon s₁, H.Inv s₁ → H.Le s s₁ → H.live s₁ →
      ∀ y ∈ (OracleAdv.run orc (k v hon) s₁).support, H.PostR t s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (evalK h x k) s).support) : H.PostR t s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_evalK orc h x k s hy
  obtain ⟨v₀, hon₀, hv₀⟩ := H.eval_ans s h x hd hl hrc y₁ h1
  rcases hy1 with ⟨v, hon, hv, hy2⟩ | ⟨hnv, rfl⟩
  · obtain ⟨-, hi1, hle1⟩ := H.step_eval hs h1 hv
    have hlv := (H.live_end s _ y₁ h1 (HubAns.endA_none (Or.inr (Or.inl ⟨v, hon, hv⟩)))).2
    exact (hk v hon y₁.2 hi1 hle1 hlv y hy2).of_le hle1
  · exact absurd hv₀ (hnv v₀ hon₀)

theorem HubAns.postR_getK {t : GH N SH A} {s : S} (hs : H.Inv s) (hl : H.live s) {h : GH N SH A}
    (hrc : H.rc s h) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ v hon s₁, H.Inv s₁ → H.Le s s₁ → H.live s₁ →
      ∀ y ∈ (OracleAdv.run orc (k v hon) s₁).support, H.PostR t s₁ y)
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (getK h k) s).support) : H.PostR t s y := by
  obtain ⟨y₁, h1, hy1⟩ := mem_run_getK orc h k s hy
  obtain ⟨v₀, hon₀, hv₀⟩ := H.get_ans s h hl hrc y₁ h1
  rcases hy1 with ⟨v, hon, hv, hy2⟩ | ⟨hnv, rfl⟩
  · obtain ⟨-, hi1, hle1⟩ := H.step_get hs h1 hv
    have hlv := (H.live_end s _ y₁ h1 (HubAns.endA_none (Or.inr (Or.inl ⟨v, hon, hv⟩)))).2
    exact (hk v hon y₁.2 hi1 hle1 hlv y hy2).of_le hle1
  · exact absurd hv₀ (hnv v₀ hon₀)

theorem HubAns.postR_setK {s : S} (hs : H.Inv s) (hl : H.live s) {g : GH N SH A}
    (hrc : H.rc s g) (hon : Bool) (v : Sec) {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (setK g hon v : Pg N L SH SQ SA W A Hs Sec) s).support) :
    H.PostR g s y := by
  obtain ⟨y₁, h1, rfl⟩ := mem_run_setK orc g hon v s hy
  have ha := H.set_ans s g hon v hl hrc y₁ h1
  obtain ⟨hi, hle, -⟩ := H.step_set hs (hs.2 g hrc) h1
  exact ⟨hi, hle, (H.live_end s _ y₁ h1 (HubAns.endA_none (Or.inl ⟨g, ha⟩))).2, ha⟩

omit [DecidableEq SH] [DecidableEq Sec] [DecidableEq A] [DecidableEq Hs] [DecidableEq W] in
/-- The inputs used under the key of the parent of an expand name include its labelled
inputs. -/
theorem dom_xpd {n p : N} {l : L} (hk : I.G.kind n = .xpd p) (hl : I.G.lab n = some l) (d : Hs) :
    I.G.dom p (DIn.xpd l d : DIn L W Hs) = true := by
  simp only [KDGraph.dom, decide_eq_true_eq]
  exact ⟨n, by simp [KDGraph.keyName, hk], by simp [KDGraph.inK, hk, hl]⟩

omit [DecidableEq SH] [DecidableEq Sec] [DecidableEq A] [DecidableEq Hs] [DecidableEq W] in
/-- The inputs used under the key of the parent of a code name include its codes. -/
theorem dom_mac {n p : N} (hk : I.G.kind n = .mac p) (d : Hs) :
    I.G.dom p (DIn.mac d : DIn L W Hs) = true := by
  simp only [KDGraph.dom, decide_eq_true_eq]
  exact ⟨n, by simp [KDGraph.keyName, hk], by simp [KDGraph.inK, hk]⟩

omit [DecidableEq SH] [DecidableEq Sec] [DecidableEq A] [DecidableEq Hs] [DecidableEq W] in
/-- The inputs used under the key of the input key material of an extract name include the
extract input. -/
theorem dom_xtr_ikm {n s i : N} (hk : I.G.kind n = .xtr s i .ikm) :
    I.G.dom i (DIn.xtr : DIn L W Hs) = true := by
  simp only [KDGraph.dom, decide_eq_true_eq]
  exact ⟨n, by simp [KDGraph.keyName, hk], by simp [KDGraph.inK, hk]⟩

omit [DecidableEq SH] [DecidableEq Sec] [DecidableEq A] [DecidableEq Hs] [DecidableEq W] in
/-- The inputs used under the key of the salt of an extract name include the extract input. -/
theorem dom_xtr_salt {n s i : N} (hk : I.G.kind n = .xtr s i .salt) :
    I.G.dom s (DIn.xtr : DIn L W Hs) = true := by
  simp only [KDGraph.dom, decide_eq_true_eq]
  exact ⟨n, by simp [KDGraph.keyName, hk], by simp [KDGraph.inK, hk]⟩

/-- **A recorded expand handle is re-derived**: when the game is live and records
`GH.xpd n h a`, the expand step at `h` and `a` answers that handle, and the game stays live. -/
theorem HubAns.doXpd_read (n : N) (h : GH N SH A) (a : A) {s : S} (hs : H.Inv s)
    (hl : H.live s) (hrc : H.rc s (GH.xpd n h a)) {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXpd I n h a) s).support) :
    H.PostR (GH.xpd n h a) s y := by
  obtain ⟨hder, hha, hrh⟩ := hs.2 _ hrc
  unfold doXpd at hy
  split at hy
  · rename_i p hk
    simp only [DerivOK, hk] at hder
    obtain ⟨hn, hc, l, hl'⟩ := hder
    rw [ite_eq_left ⟨hn, hc⟩] at hy
    refine H.postR_hasK hs hl hrh _ (fun s₁ hi₁ hle₁ hl₁ => ?_) hy
    intro y hy
    refine H.postR_digK hi₁ hl₁ (hle₁.2 _ hha) _ (fun d s₂ hi₂ hle₂ hl₂ => ?_) hy
    intro y hy
    simp only [hl'] at hy
    refine H.postR_evalK hi₂ hl₂ (hn ▸ dom_xpd hk hl' d) (hle₂.1 _ (hle₁.1 _ hrh)) _
      (fun v hon s₃ hi₃ hle₃ hl₃ => ?_) hy
    intro y hy
    exact H.postR_setK hi₃ hl₃ (hle₃.1 _ (hle₂.1 _ (hle₁.1 _ hrc))) hon v hy
  · rename_i p hk
    simp only [DerivOK, hk] at hder
    obtain ⟨hn, hc⟩ := hder
    rw [ite_eq_left ⟨hn, hc⟩] at hy
    refine H.postR_hasK hs hl hrh _ (fun s₁ hi₁ hle₁ hl₁ => ?_) hy
    intro y hy
    refine H.postR_digK hi₁ hl₁ (hle₁.2 _ hha) _ (fun d s₂ hi₂ hle₂ hl₂ => ?_) hy
    intro y hy
    refine H.postR_evalK hi₂ hl₂ (hn ▸ dom_mac hk d) (hle₂.1 _ (hle₁.1 _ hrh)) _
      (fun v hon s₃ hi₃ hle₃ hl₃ => ?_) hy
    intro y hy
    exact H.postR_setK hi₃ hl₃ (hle₃.1 _ (hle₂.1 _ (hle₁.1 _ hrc))) hon v hy
  · rename_i hk1 hk2
    simp only [DerivOK] at hder

/-- **A recorded extract handle at an input key material is re-derived.** -/
theorem HubAns.doXtr_read_ikm {n s' i : N} (hk : I.G.kind n = .xtr s' i .ikm) (h₁ h₂ : GH N SH A)
    {s : S} (hs : H.Inv s) (hl : H.live s) (hrc : H.rc s (GH.xtr n h₁ h₂))
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXtr I n h₁ h₂) s).support) :
    H.PostR (GH.xtr n h₁ h₂) s y := by
  have hsound := hs.2 _ hrc
  simp only [HubAns.Sound, DerivOK, hk] at hsound
  obtain ⟨⟨hh1, hh2⟩, hrk⟩ := hsound
  unfold doXtr at hy
  simp only [hk] at hy
  rw [ite_eq_left ⟨hh1, hh2⟩] at hy
  refine H.postR_evalK hs hl (hh2 ▸ dom_xtr_ikm hk) hrk _ (fun v hon s₁ hi₁ hle₁ hl₁ => ?_) hy
  intro y hy
  exact H.postR_setK hi₁ hl₁ (hle₁.1 _ hrc) hon v hy

/-- **A recorded extract handle at a salt is re-derived.** -/
theorem HubAns.doXtr_read_salt {n s' i : N} (hk : I.G.kind n = .xtr s' i .salt) (h₁ h₂ : GH N SH A)
    {s : S} (hs : H.Inv s) (hl : H.live s) (hrc : H.rc s (GH.xtr n h₁ h₂))
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXtr I n h₁ h₂) s).support) :
    H.PostR (GH.xtr n h₁ h₂) s y := by
  have hsound := hs.2 _ hrc
  simp only [HubAns.Sound, DerivOK, hk] at hsound
  obtain ⟨⟨hh1, hh2⟩, hrk⟩ := hsound
  unfold doXtr at hy
  simp only [hk] at hy
  rw [ite_eq_left ⟨hh1, hh2⟩] at hy
  refine H.postR_evalK hs hl (hh1 ▸ dom_xtr_salt hk) hrk _ (fun v hon s₁ hi₁ hle₁ hl₁ => ?_) hy
  intro y hy
  exact H.postR_setK hi₁ hl₁ (hle₁.1 _ hrc) hon v hy

/-- **A recorded extract handle at a source is re-derived** when the source answers the same
representative: the recorded handle is `GH.xtr n h₁ (.src i rep)`, and the extract step at the
source handle `.src i sh` registers at the representative that the source answers. -/
theorem HubAns.doXtr_read_src {n s' i : N} (hk : I.G.kind n = .xtr s' i .src) (h₁ : GH N SH A)
    (sh rep : SH) {s : S} (hs : H.Inv s) (hl : H.live s)
    (hrc : H.rc s (GH.xtr n h₁ (.src i rep)))
    (hsrc : ∀ s', H.live s' → ∀ salt, ∀ y ∈ (orc s' ⟨.src i, .srcXtr sh salt⟩).support,
      ∃ v, y.1.2 = .srcX (some (rep, v)))
    {y : (Unit × HA N SH SA A Hs Sec) × S}
    (hy : y ∈ (OracleAdv.run orc (doXtr I n h₁ (.src i sh)) s).support) :
    H.PostR (GH.xtr n h₁ (.src i rep)) s y := by
  have hsound := hs.2 _ hrc
  simp only [HubAns.Sound, DerivOK, hk] at hsound
  obtain ⟨⟨hh1, -⟩, hrk⟩ := hsound
  unfold doXtr at hy
  simp only [hk] at hy
  rw [ite_eq_left ⟨hh1, trivial⟩] at hy
  refine H.postR_getK hs hl hrk _ (fun salt hon₁ s₁ hi₁ hle₁ hl₁ => ?_) hy
  intro y hy
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
  obtain ⟨y₂, h2, hy2⟩ := hy
  obtain ⟨v, hv⟩ := hsrc s₁ hl₁ salt y₂ h2
  have hn2 := H.step_nset hi₁ (q := ⟨.src i, .srcXtr sh salt⟩) (by intros; simp) h2
  have hl2 := (H.live_end s₁ _ y₂ h2 (by simp [endA, hv])).2
  rw [hv] at hy2
  exact (H.postR_setK hn2.1 hl2 (hn2.2.1 _ (hle₁.1 _ hrc)) _ _ hy2).of_le hn2.2

end LayerR

section Wrap

open CatCrypt.Crypto.UCTransparent in
/-- A step of a protocol against an oracle: the program of the protocol run against the oracle. -/
theorem mem_simOracle_impl {υ Q A Q' A' S : Type} (R : OProt υ Q A Q' A')
    (O : S → Q' → PMF (A' × S)) (p : υ × S) (q : Q) (z : A × (υ × S)) :
    z ∈ (OracleAdv.simOracle R.impl O p q).support ↔
      ∃ x ∈ (OracleAdv.run O (R.step p.1 q) p.2).support, z = (x.1.2, (x.1.1, x.2)) := by
  obtain ⟨u, s⟩ := p
  simp only [OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind, OracleAdv.run_ret,
    PMF.support_map, Set.mem_image, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-- A forwarded query is a query of the oracle. -/
theorem mem_run_fwd {S : Type} (O : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S))
    (q : HQ N L SH SQ W A Hs Sec) (s : S) (y : (Unit × HA N SH SA A Hs Sec) × S) :
    y ∈ (OracleAdv.run O (fwd q : Pg N L SH SQ SA W A Hs Sec) s).support ↔
      ∃ x ∈ (O s q).support, y = (((), x.1), x.2) := by
  unfold fwd
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff]
  simp only [OracleAdv.run_ret, PMF.mem_support_pure_iff]

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The oracle of the key-schedule game over a hub oracle**: the adversary's interface over the
layer of every name over the hub. -/
noncomputable abbrev ksOracle {S : Type}
    (orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)) :
    Unit × (Unit × S) → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × (Unit × (Unit × S))) :=
  OracleAdv.simOracle (outL I).impl (OracleAdv.simOracle (layer I allN).impl orc)

variable {I} {S : Type} {orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)}

/-- A query that the adversary's interface forwards reaches the layer, and its answer and
state are those of the layer program. -/
theorem ksOracle_fwd {q : HQ N L SH SQ W A Hs Sec} (hq : (outL I).step () q = fwd q)
    (st : Unit × (Unit × S)) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st q).support) :
    ∃ w ∈ (OracleAdv.run orc ((layer I allN).step () q) st.2.2).support,
      z.1 = w.1.2 ∧ z.2.2.2 = w.2 := by
  obtain ⟨u₁, u₂, s⟩ := st
  rw [mem_simOracle_impl, hq] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [mem_run_fwd] at hx
  obtain ⟨x', hx', rfl⟩ := hx
  rw [mem_simOracle_impl] at hx'
  obtain ⟨w, hw, rfl⟩ := hx'
  exact ⟨w, hw, rfl, rfl⟩

/-- A query that the adversary's interface refuses keeps the state. -/
theorem ksOracle_refuse {q : HQ N L SH SQ W A Hs Sec} (hq : (outL I).step () q = refuse)
    (st : Unit × (Unit × S)) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st q).support) : z.2.2.2 = st.2.2 := by
  obtain ⟨u₁, u₂, s⟩ := st
  rw [mem_simOracle_impl, hq] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
  subst hx
  rfl

/-- **The adversary's interface** refuses a query, or forwards it, and a forwarded `SET` is at a
base handle. -/
theorem outL_step_cases (q : HQ N L SH SQ W A Hs Sec) :
    (outL I).step () q = refuse ∨ ((outL I).step () q = fwd q ∧
      ∀ g hon v, q = ⟨.key g.name, .set g hon v⟩ → ∃ m j, g = .base m j) := by
  obtain ⟨i, c⟩ := q
  rcases i with _ | n | n <;>
    rcases c with ⟨h, hon, v⟩ | h | h | ⟨h, x⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | sq | ⟨sh, salt⟩
  all_goals first | exact Or.inl rfl | skip
  · -- key, set
    rcases h with n' | ⟨m, j⟩ | n' | n' | n' <;> first | exact Or.inl rfl | skip
    by_cases hc : m = n ∧ I.G.kind n = .base
    · refine Or.inr ⟨by simp [outL, hc], ?_⟩
      intro g hon' v' e
      simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at e
      obtain ⟨-, rfl, -, -⟩ := e
      exact ⟨_, _, rfl⟩
    · exact Or.inl (by simp [outL, hc])
  · -- key, get
    by_cases hc : h.name = n ∧ I.G.out n = true
    · exact Or.inr ⟨by simp [outL, hc], fun g hon v e => by simp at e⟩
    · exact Or.inl (by simp [outL, hc])
  · exact Or.inr ⟨rfl, fun g hon v e => by simp at e⟩
  · exact Or.inr ⟨rfl, fun g hon v e => by simp at e⟩
  · -- src, srcOwn
    by_cases hc : I.G.kind n = .source
    · exact Or.inr ⟨by simp [outL, hc], fun g hon v e => by simp at e⟩
    · exact Or.inl (by simp [outL, hc])

/-- A forwarded query keeps the invariant when a `SET` in it is at a base handle. -/
theorem HubAns.fwd_inv (H : HubAns I orc) {s : S} (hs : H.Inv s) {q : HQ N L SH SQ W A Hs Sec}
    (hset : ∀ g hon v, q = ⟨.key g.name, .set g hon v⟩ → ∃ m j, g = .base m j)
    {w : (Unit × HA N SH SA A Hs Sec) × S}
    (hw : w ∈ (OracleAdv.run orc (fwd q : Pg N L SH SQ SA W A Hs Sec) s).support) :
    H.Inv w.2 ∧ H.Le s w.2 := by
  rw [mem_run_fwd] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  refine ⟨H.inv_step hs q (fun g hon v e => ?_) hx, H.le_of_mem hx⟩
  obtain ⟨m, j, rfl⟩ := hset g hon v e
  trivial

/-- **A step of the layer of every name keeps the invariant**, for a query of which a `SET` is at
a base handle. -/
theorem HubAns.layer_inv (H : HubAns I orc) {s : S} (hs : H.Inv s) {q : HQ N L SH SQ W A Hs Sec}
    (hset : ∀ g hon v, q = ⟨.key g.name, .set g hon v⟩ → ∃ m j, g = .base m j)
    {w : (Unit × HA N SH SA A Hs Sec) × S}
    (hw : w ∈ (OracleAdv.run orc ((layer I allN).step () q) s).support) :
    H.Inv w.2 ∧ H.Le s w.2 := by
  obtain ⟨i, c⟩ := q
  rcases i with _ | n | n <;>
    rcases c with ⟨h, hon, v⟩ | h | h | ⟨h, x⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | sq | ⟨sh, salt⟩
  all_goals first
    | exact H.fwd_inv hs hset hw
    | skip
  · -- key, set
    by_cases hd : I.G.derived n = true
    · simp only [layer, allN, hd, Bool.and_self, ↓reduceIte] at hw
      have := H.postD_refuse (T := fun _ => True) hs hw
      exact ⟨this.1, this.2.1⟩
    · exact H.fwd_inv hs hset (by simpa [layer, allN, hd] using hw)
  · -- key, xtr
    simp only [layer, allN, ↓reduceIte] at hw
    have := H.doXtr_post n h₁ h₂ hs hw
    exact ⟨this.1, this.2.1⟩
  · simp only [layer, allN, ↓reduceIte] at hw
    have := H.doXpd_post n h a hs hw
    exact ⟨this.1, this.2.1⟩

/-- **The invariant is preserved by every query of the key-schedule game over a hub**, and the
tables only grow. -/
theorem ksOracle_inv (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    {q : HQ N L SH SQ W A Hs Sec} {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st q).support) : H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 := by
  rcases outL_step_cases (I := I) q with hq | ⟨hq, hset⟩
  · rw [ksOracle_refuse hq st hz]
    exact ⟨hs, HubAns.Le.refl H _⟩
  · obtain ⟨w, hw, -, hz2⟩ := ksOracle_fwd hq st hz
    rw [hz2]
    exact H.layer_inv hs hset hw

/-- **The invariant along a run**: every run of an adversary against the key-schedule game over a
hub, from a state that satisfies the invariant, ends in one that satisfies it, and its tables
contain those of the start. -/
theorem ksOracle_run_inv (H : HubAns I orc) {α : Type} (P : OracleAdv (HQ N L SH SQ W A Hs Sec)
    (HA N SH SA A Hs Sec) α) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    {y : α × (Unit × (Unit × S))} (hy : y ∈ (OracleAdv.run (ksOracle I orc) P st).support) :
    H.Inv y.2.2.2 ∧ H.Le st.2.2 y.2.2.2 := by
  have := OracleAdv.run_support_inv (ksOracle I orc)
    (fun st' => H.Inv st'.2.2 ∧ H.Le st.2.2 st'.2.2)
    (fun s' d x hs' hx => by
      obtain ⟨h1, h2⟩ := ksOracle_inv H hs'.1 hx
      exact ⟨h1, hs'.2.trans H h2⟩) P st ⟨hs, HubAns.Le.refl H _⟩ y hy
  exact this

/-- **A derivation at an expand name answers the handle of its derivation**: an answer that is
a handle is `GH.xpd n h a` and the table of `n` has an entry at it. -/
theorem ksOracle_xpd (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2) (n : N)
    (h : GH N SH A) (a : A) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xpd h a⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧
      ∀ g, z.1.2 = .hdl g → g = GH.xpd n h a ∧ H.rc z.2.2.2 g := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xpd h a⟩) rfl st hz
  have hl : (layer I allN).step () (⟨.key n, .xpd h a⟩ : HQ N L SH SQ W A Hs Sec) =
      doXpd I n h a := by simp [layer, allN]
  rw [hl] at hw
  obtain ⟨a1, a2, a3⟩ := H.doXpd_post n h a hs hw
  rw [h2]
  exact ⟨a1, a2, fun g hg => a3 g (h1 ▸ hg)⟩

/-- **A derivation at an extract name answers a handle of its derivation.** -/
theorem ksOracle_xtr (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2) (n : N)
    (h₁ h₂ : GH N SH A) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xtr h₁ h₂⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧
      ∀ g, z.1.2 = .hdl g → (∃ h₂', g = GH.xtr n h₁ h₂') ∧ H.rc z.2.2.2 g := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xtr h₁ h₂⟩) rfl st hz
  have hl : (layer I allN).step () (⟨.key n, .xtr h₁ h₂⟩ : HQ N L SH SQ W A Hs Sec) =
      doXtr I n h₁ h₂ := by simp [layer, allN]
  rw [hl] at hw
  obtain ⟨a1, a2, a3⟩ := H.doXtr_post n h₁ h₂ hs hw
  rw [h2]
  exact ⟨a1, a2, fun g hg => a3 g (h1 ▸ hg)⟩

/-- **A recorded expand handle is the answer of the derivation**: when the game is live and the
table of `n` has an entry at `GH.xpd n h a`, the derivation at `h` and `a` answers that handle
and the game stays live. -/
theorem ksOracle_xpd_read (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    (hl : H.live st.2.2) (n : N) (h : GH N SH A) (a : A) (hrc : H.rc st.2.2 (GH.xpd n h a))
    {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xpd h a⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧ H.live z.2.2.2 ∧ z.1.2 = .hdl (GH.xpd n h a) := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xpd h a⟩) rfl st hz
  have hl' : (layer I allN).step () (⟨.key n, .xpd h a⟩ : HQ N L SH SQ W A Hs Sec) =
      doXpd I n h a := by simp [layer, allN]
  rw [hl'] at hw
  obtain ⟨a1, a2, a3, a4⟩ := H.doXpd_read n h a hs hl hrc hw
  rw [h2, h1]
  exact ⟨a1, a2, a3, a4⟩

/-- **A recorded extract handle at an input key material is the answer of the derivation.** -/
theorem ksOracle_xtr_read_ikm (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    (hl : H.live st.2.2) {n s' i : N} (hk : I.G.kind n = .xtr s' i .ikm) (h₁ h₂ : GH N SH A)
    (hrc : H.rc st.2.2 (GH.xtr n h₁ h₂)) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xtr h₁ h₂⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧ H.live z.2.2.2 ∧ z.1.2 = .hdl (GH.xtr n h₁ h₂) := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xtr h₁ h₂⟩) rfl st hz
  have hl' : (layer I allN).step () (⟨.key n, .xtr h₁ h₂⟩ : HQ N L SH SQ W A Hs Sec) =
      doXtr I n h₁ h₂ := by simp [layer, allN]
  rw [hl'] at hw
  obtain ⟨a1, a2, a3, a4⟩ := H.doXtr_read_ikm hk h₁ h₂ hs hl hrc hw
  rw [h2, h1]
  exact ⟨a1, a2, a3, a4⟩

/-- **A recorded extract handle at a salt is the answer of the derivation.** -/
theorem ksOracle_xtr_read_salt (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    (hl : H.live st.2.2) {n s' i : N} (hk : I.G.kind n = .xtr s' i .salt) (h₁ h₂ : GH N SH A)
    (hrc : H.rc st.2.2 (GH.xtr n h₁ h₂)) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xtr h₁ h₂⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧ H.live z.2.2.2 ∧ z.1.2 = .hdl (GH.xtr n h₁ h₂) := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xtr h₁ h₂⟩) rfl st hz
  have hl' : (layer I allN).step () (⟨.key n, .xtr h₁ h₂⟩ : HQ N L SH SQ W A Hs Sec) =
      doXtr I n h₁ h₂ := by simp [layer, allN]
  rw [hl'] at hw
  obtain ⟨a1, a2, a3, a4⟩ := H.doXtr_read_salt hk h₁ h₂ hs hl hrc hw
  rw [h2, h1]
  exact ⟨a1, a2, a3, a4⟩

/-- **A recorded extract handle at a source is the answer of the derivation** when the source
answers the same representative at the live states. -/
theorem ksOracle_xtr_read_src (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    (hl : H.live st.2.2) {n s' i : N} (hk : I.G.kind n = .xtr s' i .src) (h₁ : GH N SH A)
    (sh rep : SH) (hrc : H.rc st.2.2 (GH.xtr n h₁ (.src i rep)))
    (hsrc : ∀ s', H.live s' → ∀ salt, ∀ y ∈ (orc s' ⟨.src i, .srcXtr sh salt⟩).support,
      ∃ v, y.1.2 = .srcX (some (rep, v)))
    {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xtr h₁ (.src i sh)⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧ H.live z.2.2.2 ∧
      z.1.2 = .hdl (GH.xtr n h₁ (.src i rep)) := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xtr h₁ (.src i sh)⟩) rfl st hz
  have hl' : (layer I allN).step () (⟨.key n, .xtr h₁ (.src i sh)⟩ : HQ N L SH SQ W A Hs Sec) =
      doXtr I n h₁ (.src i sh) := by simp [layer, allN]
  rw [hl'] at hw
  obtain ⟨a1, a2, a3, a4⟩ := H.doXtr_read_src hk h₁ sh rep hs hl hrc hsrc hw
  rw [h2, h1]
  exact ⟨a1, a2, a3, a4⟩

/-- **A read of a recorded key at an output name answers its key**: when the game is live, `n`
is an output name and the table of `n` has an entry at `g`, the `GET` answers a key and the game
stays live. -/
theorem ksOracle_get (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    (hl : H.live st.2.2) (n : N) (hout : I.G.out n = true) (g : GH N SH A) (hg : g.name = n)
    (hrc : H.rc st.2.2 g) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .get g⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧ H.live z.2.2.2 ∧ ∃ k hon, z.1.2 = .key k hon := by
  have hq : (outL I).step () (⟨.key n, .get g⟩ : HQ N L SH SQ W A Hs Sec) = fwd ⟨.key n, .get g⟩ := by
    simp [outL, hg, hout]
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd hq st hz
  have hl' : (layer I allN).step () (⟨.key n, .get g⟩ : HQ N L SH SQ W A Hs Sec) =
      fwd ⟨.key n, .get g⟩ := rfl
  rw [hl', mem_run_fwd] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  subst hg
  obtain ⟨k, hon, hk⟩ := H.get_ans _ g hl hrc x hx
  have := H.step_get hs hx hk
  rw [h2, h1]
  exact ⟨this.2.1, this.2.2, (H.live_end _ _ x hx (by simp [endA, hk])).2, k, hon, hk⟩

/-- **A derivation at an extract name that is not a source answers the queried handle**: for a
name of kind `xtr _ _ .ikm` or `xtr _ _ .salt`, an answer that is a handle is
`GH.xtr n h₁ h₂` and the table of `n` has an entry at it. -/
theorem ksOracle_xtr_nsrc (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2) (n : N)
    (hns : ∀ s' i, I.G.kind n ≠ .xtr s' i .src) (h₁ h₂ : GH N SH A)
    {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .xtr h₁ h₂⟩).support) :
    H.Inv z.2.2.2 ∧ H.Le st.2.2 z.2.2.2 ∧
      ∀ g, z.1.2 = .hdl g → g = GH.xtr n h₁ h₂ ∧ H.rc z.2.2.2 g := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := I) (q := ⟨.key n, .xtr h₁ h₂⟩) rfl st hz
  have hl : (layer I allN).step () (⟨.key n, .xtr h₁ h₂⟩ : HQ N L SH SQ W A Hs Sec) =
      doXtr I n h₁ h₂ := by simp [layer, allN]
  rw [hl] at hw
  obtain ⟨a1, a2, a3⟩ := H.doXtr_post_nsrc n h₁ h₂ hns hs hw
  rw [h2]
  exact ⟨a1, a2, fun g hg => a3 g (h1 ▸ hg)⟩

/-- **A read of a recorded key at an output name, as a step of the hub oracle**: the answer and
the state are those of a step of `orc`. -/
theorem ksOracle_get_orc (H : HubAns I orc) {st : Unit × (Unit × S)} (hs : H.Inv st.2.2)
    (hl : H.live st.2.2) (n : N) (hout : I.G.out n = true) (g : GH N SH A) (hg : g.name = n)
    (hrc : H.rc st.2.2 g) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .get g⟩).support) :
    ∃ x ∈ (orc st.2.2 ⟨.key n, .get g⟩).support, z.1 = x.1 ∧ z.2.2.2 = x.2 := by
  have hq : (outL I).step () (⟨.key n, .get g⟩ : HQ N L SH SQ W A Hs Sec) = fwd ⟨.key n, .get g⟩ := by
    simp [outL, hg, hout]
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd hq st hz
  have hl' : (layer I allN).step () (⟨.key n, .get g⟩ : HQ N L SH SQ W A Hs Sec) =
      fwd ⟨.key n, .get g⟩ := rfl
  rw [hl', mem_run_fwd] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  exact ⟨x, hx, h1, h2⟩

/-- **A predicate that every step of the hub oracle preserves is preserved by every query of the
key-schedule game over the hub**: a refused query keeps the state, and a forwarded query runs a
layer program over the hub oracle. -/
theorem ksOracle_mono (M : S → Prop)
    (hM : ∀ s q, M s → ∀ y ∈ (orc s q).support, M y.2) {st : Unit × (Unit × S)}
    (hs : M st.2.2) {q : HQ N L SH SQ W A Hs Sec}
    {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))} (hz : z ∈ (ksOracle I orc st q).support) :
    M z.2.2.2 := by
  rcases outL_step_cases (I := I) q with hq | ⟨hq, -⟩
  · rw [ksOracle_refuse hq st hz]
    exact hs
  · obtain ⟨w, hw, -, h2⟩ := ksOracle_fwd hq st hz
    rw [h2]
    exact OracleAdv.run_support_inv orc M (fun s d x hs' hx => hM s d hs' x hx) _ st.2.2 hs w hw

/-- A refused query is answered by the refusal. -/
theorem ksOracle_refuse_ans {q : HQ N L SH SQ W A Hs Sec} (hq : (outL I).step () q = refuse)
    (st : Unit × (Unit × S)) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st q).support) : z.1.2 = .refuse := by
  obtain ⟨u₁, u₂, s⟩ := st
  rw [mem_simOracle_impl, hq] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
  subst hx
  rfl

/-- A forwarded read is a step of the hub oracle. -/
theorem ksOracle_get_fwd {n : N} {g : GH N SH A}
    (hq : (outL I).step () (⟨.key n, .get g⟩ : HQ N L SH SQ W A Hs Sec) = fwd ⟨.key n, .get g⟩)
    (st : Unit × (Unit × S)) {z : HA N SH SA A Hs Sec × (Unit × (Unit × S))}
    (hz : z ∈ (ksOracle I orc st ⟨.key n, .get g⟩).support) :
    ∃ x ∈ (orc st.2.2 ⟨.key n, .get g⟩).support, z.1 = x.1 ∧ z.2.2.2 = x.2 := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd hq st hz
  have hl' : (layer I allN).step () (⟨.key n, .get g⟩ : HQ N L SH SQ W A Hs Sec) =
      fwd ⟨.key n, .get g⟩ := rfl
  rw [hl', mem_run_fwd] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  exact ⟨x, hx, h1, h2⟩

end Wrap

section Inst

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (sp : N → Bool)

/-- **The oracle of the hub over the components `compF I g sp`**: the latch over the indexed sum. -/
noncomputable abbrev hubOrc :
    Option Bool × isumState (compF I g sp) → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × (Option Bool × isumState (compF I g sp))) :=
  OracleAdv.simOracle (latchProt endA deadA).impl (isumOracle (compF I g sp))

/-- The state of the key package of `n` in a state of the indexed sum. -/
abbrev tabAt (s : isumState (compF I g sp)) (n : N) : KPSt N L SH W A Hs Sec := (s (.key n)).2

/-- The digested arguments in a state of the indexed sum. -/
abbrev hashAt (s : isumState (compF I g sp)) : List A := (s .hash).2

/-- The key-schedule game over the components `compF I g sp` runs the oracle of the hub. -/
theorem gksOf_oracle_eq : (gksOf I (compF I g sp)).oracle () = ksOracle I (hubOrc I g sp) := rfl

/-- The oracle of the key package of `n` among the components. -/
noncomputable abbrev kpOrc (n : N) (σ : KPSt N L SH W A Hs Sec) (c : CQ N L SH SQ W A Hs Sec) :
    PMF (CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) :=
  (compF I g sp (.key n)).oracle () σ c

/-- **The key package of a name satisfies the contract**, split or not. -/
theorem kpOrc_kpOK (n : N) :
    KPOK (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (A := A) (Hs := Hs)
      (I.G.dom n) (kpOrc I g sp n) := by
  cases hsp : sp n
  · have : kpOrc I g sp n = keyStep (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) := by
      funext σ c
      simp [kpOrc, compF, kpF, hsp]
    rw [this]
    exact keyStep_kpOK (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (A := A)
      (Hs := Hs) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n)
  · have : kpOrc I g sp n = splitStep (SA := SA) I.u I.u (I.f n) (I.G.dom n) (g.E n) Pat.F := by
      funext σ c
      simp [kpOrc, compF, kpF, hsp]
    rw [this]
    exact splitStep_kpOK (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W) (A := A)
      (Hs := Hs) I.u I.u (I.f n) (I.G.dom n) (g.E n) Pat.F

/-- A step of the indexed sum at a key package is a step of that key package. -/
theorem isum_key_step (s : isumState (compF I g sp)) (n : N) (c : CQ N L SH SQ W A Hs Sec)
    {x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (compF I g sp)}
    (hx : x ∈ (isumOracle (compF I g sp) s ⟨.key n, c⟩).support) :
    ∃ r ∈ (kpOrc I g sp n (tabAt I g sp s n) c).support, x.1 = ⟨.key n, r.1⟩ ∧
      x.2 = Function.update s (.key n) (some (), r.2) := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  cases k
  exact ⟨r, hr, rfl, rfl⟩

/-- **A step of the hash**: the digested arguments only grow, a collision-free list stays
collision-free, a digest records its argument, an argument that was digested and a
collision-free list give a digest, and the answer is no handle. -/
theorem hashOrc_facts (l : List A) (c : CQ N L SH SQ W A Hs Sec)
    {r : CA N SH SA A Hs Sec × List A}
    (hr : r ∈ ((compF I g sp .hash).oracle () l c).support) :
    (∀ x ∈ l, x ∈ r.2) ∧
    (g.c = true → (∀ a₁ ∈ l, ∀ a₂ ∈ l, I.th a₁ = I.th a₂ → a₁ = a₂) →
      ∀ a₁ ∈ r.2, ∀ a₂ ∈ r.2, I.th a₁ = I.th a₂ → a₁ = a₂) ∧
    (∀ a d, c = .hash a → r.1 = .dig d → a ∈ r.2) ∧
    (∀ a, c = .hash a → a ∈ l → (g.c = true → ∀ a₁ ∈ l, ∀ a₂ ∈ l, I.th a₁ = I.th a₂ → a₁ = a₂) →
      ∃ d, r.1 = .dig d) ∧
    (∀ h, r.1 ≠ .hdl h) := by
  simp only [compF, comp, hashPkg] at hr
  cases c with
  | hash a =>
    simp only at hr
    split at hr
    · rename_i hc
      have hr' := (PMF.mem_support_pure_iff _ _).mp hr
      subst hr'
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcg, a', ha', hne, hth⟩ := hc
      refine ⟨fun x hx => hx, fun _ h => h, by simp, fun a'' h'' hl hf => ?_, by simp⟩
      cases h''
      have := hf hcg a' ha' a hl hth
      exact absurd this hne
    · rename_i hc
      have hr' := (PMF.mem_support_pure_iff _ _).mp hr
      subst hr'
      refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun hcg hf => ?_, ?_, ?_, by simp⟩
      · intro a₁ h₁ a₂ h₂ he
        simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, not_and, not_exists] at hc
        rcases List.mem_cons.mp h₁ with rfl | h₁'
        · rcases List.mem_cons.mp h₂ with rfl | h₂'
          · rfl
          · by_contra hne
            exact hc hcg a₂ h₂' (fun e => hne e.symm) he.symm
        · rcases List.mem_cons.mp h₂ with rfl | h₂'
          · by_contra hne
            exact hc hcg a₁ h₁' hne he
          · exact hf a₁ h₁' a₂ h₂' he
      · intro a'' d h'' _
        cases h''
        simp
      · intro a'' h'' _ _
        cases h''
        exact ⟨_, rfl⟩
  | _ =>
    simp only at hr
    have hr' := (PMF.mem_support_pure_iff _ _).mp hr
    subst hr'
    refine ⟨fun x hx => hx, fun _ h => h, by simp, by simp, by simp⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- A source answers its own answer, the extract of the source or a refusal, never a handle. -/
theorem srcAdapt_noHdl {S' : Type} (O : S' → (SQ ⊕ SH × Sec) → PMF ((SA ⊕ Option (SH × Sec × Bool)) × S'))
    (s : S') (q : CQ N L SH SQ W A Hs Sec)
    {x : (Unit × CA N SH SA A Hs Sec) × S'}
    (hx : x ∈ (OracleAdv.run O ((srcAdapt (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA)
      (W := W) (A := A) (Hs := Hs) (Sec := Sec)).step () q) s).support) :
    ∀ h, x.1.2 ≠ CA.hdl h := by
  intro h
  cases q with
  | srcOwn sq =>
    simp only [srcAdapt] at hx
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, -, hx⟩ := hx
    rcases hy : y.1 with a' | r <;> rw [hy] at hx <;>
      (rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx; subst hx; simp)
  | srcXtr s' salt =>
    simp only [srcAdapt] at hx
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, -, hx⟩ := hx
    rcases hy : y.1 with a' | r <;> rw [hy] at hx <;>
      (rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx; subst hx; simp)
  | _ =>
    simp only [srcAdapt] at hx
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    simp

/-- A step of the indexed sum at a source changes the state of the source only and answers no
handle. -/
theorem isum_src_step (s : isumState (compF I g sp)) (m : N) (c : CQ N L SH SQ W A Hs Sec)
    {x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (compF I g sp)}
    (hx : x ∈ (isumOracle (compF I g sp) s ⟨.src m, c⟩).support) :
    ∃ v a, x.1 = ⟨.src m, a⟩ ∧ x.2 = Function.update s (.src m) v ∧ ∀ h, a ≠ CA.hdl h := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := N) (L := L) (SH := SH) (SQ := SQ) (SA := SA) (W := W)
      (A := A) (Hs := Hs) (Sec := Sec)) (((I.src m).game (g.s m)).oracle k) _ c r).mp hr
  subst hre
  exact ⟨_, x'.1.2, rfl, rfl, srcAdapt_noHdl _ _ _ hx'⟩

/-- A step of the indexed sum at the hash is a step of the hash. -/
theorem isum_hash_step (s : isumState (compF I g sp)) (c : CQ N L SH SQ W A Hs Sec)
    {x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (compF I g sp)}
    (hx : x ∈ (isumOracle (compF I g sp) s ⟨.hash, c⟩).support) :
    ∃ r ∈ ((compF I g sp .hash).oracle () (hashAt I g sp s) c).support,
      x.1 = ⟨.hash, r.1⟩ ∧ x.2 = Function.update s .hash (some (), r.2) := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  cases k
  exact ⟨r, hr, rfl, rfl⟩

/-- The key table of the name of `g'` has an entry at `g'`. -/
abbrev rcAt (s : isumState (compF I g sp)) (g' : GH N SH A) : Prop :=
  (tabAt I g sp s g'.name).tab g' ≠ none

/-- **The facts of a step of the indexed sum**: the tables and the digested arguments only grow,
a collision-free list stays so, a new entry is at the handle of a `SET`, and an answer that is a
handle comes from a `SET` or a presence test. -/
theorem isum_step_facts (s : isumState (compF I g sp)) (q : HQ N L SH SQ W A Hs Sec)
    {x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (compF I g sp)}
    (hx : x ∈ (isumOracle (compF I g sp) s q).support) :
    (∀ g', rcAt I g sp s g' → rcAt I g sp x.2 g') ∧
    (∀ a, a ∈ hashAt I g sp s → a ∈ hashAt I g sp x.2) ∧
    (g.c = true → (∀ a₁ ∈ hashAt I g sp s, ∀ a₂ ∈ hashAt I g sp s, I.th a₁ = I.th a₂ → a₁ = a₂) →
      ∀ a₁ ∈ hashAt I g sp x.2, ∀ a₂ ∈ hashAt I g sp x.2, I.th a₁ = I.th a₂ → a₁ = a₂) ∧
    (∀ g', rcAt I g sp x.2 g' → rcAt I g sp s g' ∨ ∃ hon v, q = ⟨.key g'.name, .set g' hon v⟩) ∧
    (∀ g', x.1.2 = .hdl g' → (∃ hon v, q.2 = .set g' hon v) ∨ q.2 = .has g') := by
  obtain ⟨j, c⟩ := q
  rcases j with _ | n | m
  · obtain ⟨r, hr, h1, h2⟩ := isum_hash_step I g sp s c hx
    obtain ⟨f1, f2, -, -, f5⟩ := hashOrc_facts I g sp _ c hr
    have ht : ∀ n', tabAt I g sp x.2 n' = tabAt I g sp s n' := fun n' => by
      rw [h2]
      simp [tabAt]
    have hh : hashAt I g sp x.2 = r.2 := by
      rw [h2]
      simp [hashAt] <;> rfl
    refine ⟨fun g' h => by simpa only [rcAt, ht] using h, fun a ha => by rw [hh]; exact f1 a ha,
      fun hc hf => by rw [hh]; exact f2 hc hf, fun g' h => Or.inl (by simpa only [rcAt, ht] using h),
      fun g' hg => ?_⟩
    rw [h1] at hg
    exact absurd hg (f5 g')
  · obtain ⟨r, hr, h1, h2⟩ := isum_key_step I g sp s n c hx
    obtain ⟨hrel, -⟩ := kpOrc_kpOK I g sp n
    obtain ⟨a1, a2, a3, a4, -⟩ := hrel _ c r hr
    have ht : ∀ n', tabAt I g sp x.2 n' = if n' = n then r.2 else tabAt I g sp s n' := fun n' => by
      rw [h2]
      by_cases hn : n' = n
      · subst hn
        simp [tabAt]
      · simp [tabAt, hn]
    have hh : hashAt I g sp x.2 = hashAt I g sp s := by
      rw [h2]
      simp [hashAt] <;> rfl
    refine ⟨fun g' h => ?_, fun a ha => by rw [hh]; exact ha, fun hc hf => by rw [hh]; exact hf, fun g' h => ?_, fun g' hg => ?_⟩
    · by_cases hn : g'.name = n
      · simp only [rcAt, ht, hn, ↓reduceIte]
        subst hn
        exact a1 g' h
      · simpa only [rcAt, ht, hn, ↓reduceIte] using h
    · by_cases hn : g'.name = n
      · simp only [rcAt, ht, hn, ↓reduceIte] at h
        subst hn
        rcases a2 g' h with h' | ⟨hon, v, hc⟩
        · exact Or.inl h'
        · exact Or.inr ⟨hon, v, by rw [hc]⟩
      · exact Or.inl (by simpa only [rcAt, ht, hn, ↓reduceIte] using h)
    · rw [h1] at hg
      exact a3 g' hg
  · obtain ⟨v, a, h1, h2, h3⟩ := isum_src_step I g sp s m c hx
    have ht : ∀ n', tabAt I g sp x.2 n' = tabAt I g sp s n' := fun n' => by
      rw [h2]
      simp [tabAt]
    have hh : hashAt I g sp x.2 = hashAt I g sp s := by
      rw [h2]
      simp [hashAt] <;> rfl
    refine ⟨fun g' h => by simpa only [rcAt, ht] using h, fun a ha => by rw [hh]; exact ha,
      fun hc hf => by rw [hh]; exact hf, fun g' h => Or.inl (by simpa only [rcAt, ht] using h),
      fun g' hg => ?_⟩
    rw [h1] at hg
    exact absurd hg (h3 g')

/-- The table of `n` after a step of the indexed sum at `n`. -/
theorem tabAt_key_step (s : isumState (compF I g sp)) (n : N) {r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec} :
    tabAt I g sp (Function.update s (.key n) (some (), r.2)) n = r.2 := by
  simp [tabAt]

/-- **The answers of a step of the indexed sum at the key package of `n`**: a presence test, a
registration, a read and an evaluation at a handle with an entry answer a handle or a key, the
answers that carry a handle or a key find the entry, and a registration that answers a handle
leaves an entry. -/
theorem isum_key_ans (s : isumState (compF I g sp)) (n : N) (g' : GH N SH A)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (compF I g sp)) :
    ((tabAt I g sp s n).tab g' ≠ none →
      x ∈ (isumOracle (compF I g sp) s ⟨.key n, .has g'⟩).support → x.1.2 = .hdl g') ∧
    (x ∈ (isumOracle (compF I g sp) s ⟨.key n, .has g'⟩).support → ∀ g'', x.1.2 = .hdl g'' →
      (tabAt I g sp s n).tab g' ≠ none) ∧
    (∀ hon v, (tabAt I g sp s n).tab g' ≠ none →
      x ∈ (isumOracle (compF I g sp) s ⟨.key n, .set g' hon v⟩).support → x.1.2 = .hdl g') ∧
    (∀ hon v, x ∈ (isumOracle (compF I g sp) s ⟨.key n, .set g' hon v⟩).support →
      x.1.2 = .hdl g' → (tabAt I g sp x.2 n).tab g' ≠ none) ∧
    ((tabAt I g sp s n).tab g' ≠ none →
      x ∈ (isumOracle (compF I g sp) s ⟨.key n, .get g'⟩).support → ∃ k hon, x.1.2 = .key k hon) ∧
    (x ∈ (isumOracle (compF I g sp) s ⟨.key n, .get g'⟩).support → ∀ k hon, x.1.2 = .key k hon →
      (tabAt I g sp s n).tab g' ≠ none) ∧
    (∀ y, I.G.dom n y = true → (tabAt I g sp s n).tab g' ≠ none →
      x ∈ (isumOracle (compF I g sp) s ⟨.key n, .eval g' y⟩).support → ∃ k hon, x.1.2 = .key k hon) ∧
    (∀ y, x ∈ (isumOracle (compF I g sp) s ⟨.key n, .eval g' y⟩).support → ∀ k hon,
      x.1.2 = .key k hon → (tabAt I g sp s n).tab g' ≠ none) := by
  obtain ⟨hrel, hhas, hset, hget, heval⟩ := kpOrc_kpOK I g sp n
  refine ⟨fun h hx => ?_, fun hx g'' hg => ?_, fun hon v h hx => ?_, fun hon v hx hg => ?_,
    fun h hx => ?_, fun hx k hon hg => ?_, fun y hd h hx => ?_, fun y hx k hon hg => ?_⟩
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1]
    exact hhas _ g' h r hr
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1] at hg
    exact (hrel _ _ r hr).2.2.2.2.1 g' g'' rfl hg
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1]
    exact hset _ g' hon v h r hr
  · obtain ⟨r, hr, h1, h2⟩ := isum_key_step I g sp s n _ hx
    rw [h1] at hg
    rw [h2, tabAt_key_step]
    exact (hrel _ _ r hr).2.2.2.1 g' hg
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1]
    exact hget _ g' h r hr
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1] at hg
    exact (hrel _ _ r hr).2.2.2.2.2.1 g' k hon rfl hg
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1]
    exact heval _ g' y h hd r hr
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step I g sp s n _ hx
    rw [h1] at hg
    exact (hrel _ _ r hr).2.2.2.2.2.2 g' y k hon rfl hg

/-- **The answers of a step of the indexed sum at the hash.** -/
theorem isum_hash_ans (s : isumState (compF I g sp)) (a : A)
    (x : (Σ _ : Ix N, CA N SH SA A Hs Sec) × isumState (compF I g sp)) :
    (a ∈ hashAt I g sp s →
      (g.c = true → ∀ a₁ ∈ hashAt I g sp s, ∀ a₂ ∈ hashAt I g sp s, I.th a₁ = I.th a₂ → a₁ = a₂) →
      x ∈ (isumOracle (compF I g sp) s ⟨.hash, .hash a⟩).support → ∃ d, x.1.2 = .dig d) ∧
    (x ∈ (isumOracle (compF I g sp) s ⟨.hash, .hash a⟩).support → ∀ d, x.1.2 = .dig d →
      a ∈ hashAt I g sp x.2) := by
  refine ⟨fun h hf hx => ?_, fun hx d hd => ?_⟩
  · obtain ⟨r, hr, h1, -⟩ := isum_hash_step I g sp s _ hx
    obtain ⟨-, -, -, f4, -⟩ := hashOrc_facts I g sp _ _ hr
    rw [h1]
    exact f4 a rfl h hf
  · obtain ⟨r, hr, h1, h2⟩ := isum_hash_step I g sp s _ hx
    obtain ⟨-, -, f3, -, -⟩ := hashOrc_facts I g sp _ _ hr
    rw [h1] at hd
    have hh : hashAt I g sp x.2 = r.2 := by
      rw [h2]
      simp [hashAt] <;> rfl
    rw [hh]
    exact f3 a d rfl hd

/-- **A step of the hub**: a live hub answers a step of the indexed sum and records the end of the
game, and an ended hub answers the end. -/
theorem hubOrc_cases (o : Option Bool) (s : isumState (compF I g sp)) (q : HQ N L SH SQ W A Hs Sec)
    (y : HA N SH SA A Hs Sec × (Option Bool × isumState (compF I g sp)))
    (hy : y ∈ (hubOrc I g sp (o, s) q).support) :
    (o = none ∧ ∃ x ∈ (isumOracle (compF I g sp) s q).support, y = (x.1, (endA x.1, x.2))) ∨
    (∃ b, o = some b ∧ y = (deadA b, (some b, s))) := by
  cases o with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold hubOrc at hy
    rw [simOracle_latch_none, PMF.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, rfl⟩
  | some b =>
    right
    refine ⟨b, rfl, ?_⟩
    unfold hubOrc at hy
    rw [simOracle_latch_some, PMF.mem_support_pure_iff] at hy
    exact hy

/-- **The contract of the hub over the components `compF I g sp`**: the invariant of the
game state holds for `gksSplit` and for `gks I g` at every configuration. -/
noncomputable def hubAns : HubAns I (hubOrc I g sp) where
  live s := s.1 = none
  rc s g' := rcAt I g sp s.2 g'
  hashed s a := a ∈ hashAt I g sp s.2
  hfree s := g.c = true → ∀ a₁ ∈ hashAt I g sp s.2, ∀ a₂ ∈ hashAt I g sp s.2,
    I.th a₁ = I.th a₂ → a₁ = a₂
  live_end := by
    rintro ⟨o, s⟩ q y hy he
    rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact ⟨rfl, he⟩
    · cases b <;> simp [endA, deadA] at he
  mono_rc := by
    rintro ⟨o, s⟩ q y hy g'
    rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_step_facts I g sp s q hx).1 g'
    · exact id
  mono_hashed := by
    rintro ⟨o, s⟩ q y hy a
    rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_step_facts I g sp s q hx).2.1 a
    · exact id
  hfree_pres := by
    rintro ⟨o, s⟩ q y hy hf
    rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact fun hc => (isum_step_facts I g sp s q hx).2.2.1 hc (hf hc)
    · exact hf
  new_rc := by
    rintro ⟨o, s⟩ q y hy g' hg
    rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_step_facts I g sp s q hx).2.2.2.1 g' hg
    · exact Or.inl hg
  hdl_form := by
    rintro ⟨o, s⟩ q y hy g' hg
    rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_step_facts I g sp s q hx).2.2.2.2 g' hg
    · cases b <;> simp [deadA] at hg
  has_ans := by
    rintro ⟨o, s⟩ g' hl hrc y hy
    obtain rfl : o = none := hl
    rcases hubOrc_cases I g sp none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
    · exact (isum_key_ans I g sp s g'.name g' x).1 hrc hx
    · cases hb
  has_rc := by
    rintro ⟨o, s⟩ g' y hy hg
    rcases hubOrc_cases I g sp o s _ y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.1 hx _ hg
    · cases b <;> simp [deadA] at hg
  set_ans := by
    rintro ⟨o, s⟩ g' hon v hl hrc y hy
    obtain rfl : o = none := hl
    rcases hubOrc_cases I g sp none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.2.1 hon v hrc hx
    · cases hb
  set_rc := by
    rintro ⟨o, s⟩ g' hon v y hy hg
    rcases hubOrc_cases I g sp o s _ y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.2.2.1 hon v hx hg
    · cases b <;> simp [deadA] at hg
  get_ans := by
    rintro ⟨o, s⟩ g' hl hrc y hy
    obtain rfl : o = none := hl
    rcases hubOrc_cases I g sp none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.2.2.2.1 hrc hx
    · cases hb
  get_rc := by
    rintro ⟨o, s⟩ g' y hy k hon hg
    rcases hubOrc_cases I g sp o s _ y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.2.2.2.2.1 hx k hon hg
    · cases b <;> simp [deadA] at hg
  eval_ans := by
    rintro ⟨o, s⟩ g' y' hd hl hrc y hy
    obtain rfl : o = none := hl
    rcases hubOrc_cases I g sp none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.2.2.2.2.2.1 y' hd hrc hx
    · cases hb
  eval_rc := by
    rintro ⟨o, s⟩ g' y' y hy k hon hg
    rcases hubOrc_cases I g sp o s _ y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_key_ans I g sp s g'.name g' x).2.2.2.2.2.2.2 y' hx k hon hg
    · cases b <;> simp [deadA] at hg
  hash_ans := by
    rintro ⟨o, s⟩ a hl hf hh y hy
    obtain rfl : o = none := hl
    rcases hubOrc_cases I g sp none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
    · exact (isum_hash_ans I g sp s a x).1 hh hf hx
    · cases hb
  hash_dig := by
    rintro ⟨o, s⟩ a y hy d hd
    rcases hubOrc_cases I g sp o s _ y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact (isum_hash_ans I g sp s a x).2 hx d hd
    · cases b <;> simp [deadA] at hd

/-- The initial state of the hub satisfies the invariant: the only entry is the constant handle of
a name, and no argument is digested. -/
theorem hubAns_init : (hubAns I g sp).Inv (none, fun i => (none, (compF I g sp i).init)) := by
  refine ⟨fun _ a₁ h₁ => ?_, fun g' hg => ?_⟩
  · exact absurd h₁ (by simp [hashAt, compF, comp, hashPkg])
  · change ((kpInit (I.zeroOf g'.name)).tab g' ≠ none) at hg
    by_cases hz : I.G.zeroH g'.name = true
    · have : I.zeroOf g'.name = some (.const g'.name, I.zero) := by simp [KDInst.zeroOf, hz]
      rw [this] at hg
      simp only [kpInit, Option.bind_some] at hg
      by_cases he : g' = .const g'.name
      · rw [he]
        simp [HubAns.Sound]
      · simp [he] at hg
    · have : I.zeroOf g'.name = none := by simp [KDInst.zeroOf, hz]
      rw [this] at hg
      simp [kpInit] at hg

/-- **Support invariant of the game state of `gksSplit`**: the collision-free hash and the support
of every recorded handle, for the state of the game. -/
abbrev SplitInv (ns : List N) (st : Unit × (Unit × (Option Bool × isumState (compF I (cfgIdeal I) (inList ns))))) :
    Prop :=
  (hubAns I (cfgIdeal I) (inList ns)).Inv st.2.2

/-- The initial state of `gksSplit` satisfies the invariant. -/
theorem gksSplit_init (ns : List N) :
    SplitInv I ns ((), (), (none, fun i => (none, (compF I (cfgIdeal I) (inList ns) i).init))) :=
  hubAns_init I _ _

/-- **Run-level preservation for `gksSplit`**: every run of an adversary from a state with the
invariant ends in a state with the invariant, with tables and digests grown. -/
theorem gksSplit_run_inv (ns : List N) {α : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) {st}
    (hs : SplitInv I ns st)
    {y : α × (Unit × (Unit × (Option Bool × isumState (compF I (cfgIdeal I) (inList ns)))))}
    (hy : y ∈ (OracleAdv.run ((gksSplit I ns).oracle ()) P st).support) :
    SplitInv I ns y.2 :=
  (ksOracle_run_inv (hubAns I (cfgIdeal I) (inList ns)) P hs hy).1

/-- **Derivation in `gksSplit`**: a handle answer to `XPD` is the symbolic handle of the
derivation, and its entry is recorded. -/
theorem gksSplit_xpd (ns : List N) {st} (hs : SplitInv I ns st) (n : N) (h : GH N SH A) (a : A)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xpd h a⟩).support) :
    SplitInv I ns z.2 ∧ ∀ g, z.1.2 = .hdl g → g = GH.xpd n h a :=
  by
  have r := ksOracle_xpd (hubAns I (cfgIdeal I) (inList ns)) hs n h a hz
  exact ⟨r.1, fun g hg => (r.2.2 g hg).1⟩

/-- **Derivation in `gksSplit`** for `XTR`. -/
theorem gksSplit_xtr (ns : List N) {st} (hs : SplitInv I ns st) (n : N) (h₁ h₂ : GH N SH A)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    SplitInv I ns z.2 ∧ ∀ g, z.1.2 = .hdl g → ∃ h₂', g = GH.xtr n h₁ h₂' :=
  by
  have r := ksOracle_xtr (hubAns I (cfgIdeal I) (inList ns)) hs n h₁ h₂ hz
  exact ⟨r.1, fun g hg => (r.2.2 g hg).1⟩

/-- **Read in `gksSplit`**: at an open latch, a recorded handle of `XPD` is answered again as the
same handle. -/
theorem gksSplit_xpd_read (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    (n : N) (h : GH N SH A) (a : A)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab (GH.xpd n h a) ≠ none)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xpd h a⟩).support) :
    SplitInv I ns z.2 ∧ z.2.2.2.1 = none ∧ z.1.2 = .hdl (GH.xpd n h a) :=
  by
  have r := ksOracle_xpd_read (hubAns I (cfgIdeal I) (inList ns)) hs hl n h a hrc hz
  exact ⟨r.1, r.2.2.1, r.2.2.2⟩

/-- **Read of an output key in `gksSplit`**: at an open latch, a recorded handle at an output
name is answered by its key. -/
theorem gksSplit_get (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    (n : N) (hout : I.G.out n = true) (g : GH N SH A) (hg : g.name = n)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab g ≠ none)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .get g⟩).support) :
    SplitInv I ns z.2 ∧ z.2.2.2.1 = none ∧ ∃ k hon, z.1.2 = .key k hon := by
  have r := ksOracle_get (hubAns I (cfgIdeal I) (inList ns)) hs hl n hout g hg
    (by subst hg; exact hrc) hz
  exact ⟨r.1, r.2.2.1, r.2.2.2⟩

/-- **Read of an input key material in `gksSplit`**: at an open latch, a recorded extract handle at
a name of kind `xtr s' i .ikm` is answered again as the same handle. -/
theorem gksSplit_xtr_read_ikm (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    {n s' i : N} (hk : I.G.kind n = .xtr s' i .ikm) (h₁ h₂ : GH N SH A)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab (GH.xtr n h₁ h₂) ≠ none)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    SplitInv I ns z.2 ∧ z.2.2.2.1 = none ∧ z.1.2 = .hdl (GH.xtr n h₁ h₂) := by
  have r := ksOracle_xtr_read_ikm (hubAns I (cfgIdeal I) (inList ns)) hs hl hk h₁ h₂ hrc hz
  exact ⟨r.1, r.2.2.1, r.2.2.2⟩

/-- **Read of a salt in `gksSplit`**: at an open latch, a recorded extract handle at a name of kind
`xtr s' i .salt` is answered again as the same handle. -/
theorem gksSplit_xtr_read_salt (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    {n s' i : N} (hk : I.G.kind n = .xtr s' i .salt) (h₁ h₂ : GH N SH A)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab (GH.xtr n h₁ h₂) ≠ none)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    SplitInv I ns z.2 ∧ z.2.2.2.1 = none ∧ z.1.2 = .hdl (GH.xtr n h₁ h₂) := by
  have r := ksOracle_xtr_read_salt (hubAns I (cfgIdeal I) (inList ns)) hs hl hk h₁ h₂ hrc hz
  exact ⟨r.1, r.2.2.1, r.2.2.2⟩

/-- **Read of a source in `gksSplit`**: at an open latch, a recorded extract handle at a name of kind
`xtr s' i .src` is answered again as the handle at the representative `rep` of the source, when
the source answers `rep` at every open state. -/
theorem gksSplit_xtr_read_src (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    {n s' i : N} (hk : I.G.kind n = .xtr s' i .src) (h₁ : GH N SH A) (sh rep : SH)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab (GH.xtr n h₁ (.src i rep)) ≠ none)
    (hsrc : ∀ s'' : Option Bool × isumState (compF I (cfgIdeal I) (inList ns)), s''.1 = none →
      ∀ salt, ∀ y ∈ (hubOrc I (cfgIdeal I) (inList ns) s'' ⟨.src i, .srcXtr sh salt⟩).support,
        ∃ v, y.1.2 = .srcX (some (rep, v)))
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xtr h₁ (.src i sh)⟩).support) :
    SplitInv I ns z.2 ∧ z.2.2.2.1 = none ∧ z.1.2 = .hdl (GH.xtr n h₁ (.src i rep)) := by
  have r := ksOracle_xtr_read_src (hubAns I (cfgIdeal I) (inList ns)) hs hl hk h₁ sh rep hrc hsrc hz
  exact ⟨r.1, r.2.2.1, r.2.2.2⟩

/-- A `GET` at a key package keeps the state and answers the entry of the handle. -/
theorem keyStep_get_spec (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) :
    ∀ r ∈ (keyStep (SQ := SQ) (SA := SA) u f dom ideal evl p σ (.get h)).support,
      r.2 = σ ∧ ∀ k hon, r.1 = .key k hon → σ.tab h = some (k, hon) := by
  intro r hr
  refine ⟨?_, fun k hon hv => keyStep_get_key u f dom ideal evl p σ h r hr k hon hv⟩
  simp only [keyStep] at hr
  split at hr <;> (rw [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl)

/-- A `GET` at the key package of `n`, split or not, keeps its state and answers the entry of the
handle. -/
theorem kpOrc_get (n : N) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) :
    ∀ r ∈ (kpOrc I g sp n σ (.get h)).support,
      r.2 = σ ∧ ∀ k hon, r.1 = .key k hon → σ.tab h = some (k, hon) := by
  cases hsp : sp n
  · have e : kpOrc I g sp n = keyStep (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) := by
      funext σ c
      simp [kpOrc, compF, kpF, hsp]
    rw [e]
    exact keyStep_get_spec (SQ := SQ) (SA := SA) _ _ _ _ _ _ σ h
  · have e : kpOrc I g sp n = splitStep (SA := SA) I.u I.u (I.f n) (I.G.dom n) (g.E n) Pat.F := by
      funext σ c
      simp [kpOrc, compF, kpF, hsp]
    rw [e]
    intro r hr
    have hr' : r ∈ (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) true (g.E n) Pat.F σ
        (.get h)).support := by
      first | exact hr | simpa only [splitStep] using hr
    exact keyStep_get_spec (SQ := SQ) (SA := SA) _ _ _ _ _ _ σ h r hr'

/-- **A `GET` of the hub oracle at an open latch** answers a key only if the table of `n` holds it
at the handle, and leaves the table of `n` unchanged. -/
theorem hubOrc_get (s : Option Bool × isumState (compF I g sp)) (hl : s.1 = none) (n : N)
    (h : GH N SH A) {y : HA N SH SA A Hs Sec × (Option Bool × isumState (compF I g sp))}
    (hy : y ∈ (hubOrc I g sp s ⟨.key n, .get h⟩).support) (k : Sec) (hon : Bool)
    (hk : y.1.2 = .key k hon) :
    (tabAt I g sp s.2 n).tab h = some (k, hon) ∧ tabAt I g sp y.2.2 n = tabAt I g sp s.2 n := by
  obtain ⟨o, s⟩ := s
  simp only at hl
  subst hl
  rcases hubOrc_cases I g sp none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
  · obtain ⟨r, hr, h1, h2⟩ := isum_key_step I g sp s n _ hx
    obtain ⟨e1, e2⟩ := kpOrc_get I g sp n _ h r hr
    have hk' : r.1 = .key k hon := by
      have h3 : x.1.2 = .key k hon := hk
      rw [h1] at h3
      exact h3
    refine ⟨e2 k hon hk', ?_⟩
    change tabAt I g sp x.2 n = tabAt I g sp s n
    rw [h2, tabAt_key_step]
    exact e1
  · cases hb

/-- **A repeated read answers the same key** in `gksSplit`: a read of a recorded handle at an output
name at an open latch answers the key that the table of the name holds at the handle, the table is
unchanged, and the invariant and the latch persist. -/
theorem gksSplit_get_key (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    (n : N) (hout : I.G.out n = true) (g : GH N SH A) (hg : g.name = n)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab g ≠ none)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .get g⟩).support) :
    SplitInv I ns z.2 ∧ z.2.2.2.1 = none ∧ ∃ k hon, z.1.2 = .key k hon ∧
      (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab g = some (k, hon) ∧
      (tabAt I (cfgIdeal I) (inList ns) z.2.2.2.2 n).tab g = some (k, hon) := by
  have hrc' : (hubAns I (cfgIdeal I) (inList ns)).rc st.2.2 g := by subst hg; exact hrc
  have r := ksOracle_get (hubAns I (cfgIdeal I) (inList ns)) hs hl n hout g hg hrc' hz
  obtain ⟨x, hx, h1, h2⟩ :=
    ksOracle_get_orc (hubAns I (cfgIdeal I) (inList ns)) hs hl n hout g hg hrc' hz
  obtain ⟨k, hon, hk⟩ := r.2.2.2
  obtain ⟨t1, t2⟩ := hubOrc_get I (cfgIdeal I) (inList ns) st.2.2 hl n g hx k hon
    (by rw [← h1]; exact hk)
  refine ⟨r.1, r.2.2.1, k, hon, hk, t1, ?_⟩
  rw [h2, t2]
  exact t1

/-- **A repeated `get` at a recorded handle answers the same key** in `gksSplit`: of two
consecutive reads of one handle at an output name, the second answers the key of the first. -/
theorem gksSplit_get_repeat (ns : List N) {st} (hs : SplitInv I ns st) (hl : st.2.2.1 = none)
    (n : N) (hout : I.G.out n = true) (g : GH N SH A) (hg : g.name = n)
    (hrc : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab g ≠ none)
    {z₁} (hz₁ : z₁ ∈ ((gksSplit I ns).oracle () st ⟨.key n, .get g⟩).support)
    {z₂} (hz₂ : z₂ ∈ ((gksSplit I ns).oracle () z₁.2 ⟨.key n, .get g⟩).support) :
    SplitInv I ns z₂.2 ∧ z₂.2.2.2.1 = none ∧ z₂.1.2 = z₁.1.2 := by
  obtain ⟨i₁, l₁, k, hon, e₁, -, t₁⟩ := gksSplit_get_key I ns hs hl n hout g hg hrc hz₁
  have hrc₁ : (tabAt I (cfgIdeal I) (inList ns) z₁.2.2.2.2 n).tab g ≠ none := by
    rw [t₁]
    exact Option.some_ne_none _
  obtain ⟨i₂, l₂, k', hon', e₂, t₂, -⟩ := gksSplit_get_key I ns i₁ l₁ n hout g hg hrc₁ hz₂
  rw [t₁] at t₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj t₂)
  exact ⟨i₂, l₂, by rw [e₁, e₂]⟩

/-- **A derivation at an extract name that is not a source** in `gksSplit`: an answer that is a
handle is `GH.xtr n h₁ h₂`, the handle of the query. -/
theorem gksSplit_xtr_nsrc (ns : List N) {st} (hs : SplitInv I ns st) (n : N)
    (hns : ∀ s' i, I.G.kind n ≠ .xtr s' i .src) (h₁ h₂ : GH N SH A)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    SplitInv I ns z.2 ∧ ∀ g, z.1.2 = .hdl g → g = GH.xtr n h₁ h₂ := by
  have r := ksOracle_xtr_nsrc (hubAns I (cfgIdeal I) (inList ns)) hs n hns h₁ h₂ hz
  exact ⟨r.1, fun g hg => (r.2.2 g hg).1⟩

/-- **The extract with the constant input in `gksSplit`**: at a name of kind `xtr s' i .salt`, an
answer to the extract at `h₁` and `.const i` that is a handle is `GH.xtr n h₁ (.const i)`. -/
theorem gksSplit_xtr_const (ns : List N) {st} (hs : SplitInv I ns st) {n s' i : N}
    (hk : I.G.kind n = .xtr s' i .salt) (h₁ : GH N SH A)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key n, .xtr h₁ (.const i)⟩).support) :
    SplitInv I ns z.2 ∧ ∀ g, z.1.2 = .hdl g → g = GH.xtr n h₁ (.const i) :=
  gksSplit_xtr_nsrc I ns hs n (fun s'' i'' h => by rw [hk] at h; cases h) h₁ _ hz

/-- A step of the key package of `n'`, split or not, keeps an entry of the table. -/
theorem kpOrc_tab_stable (n' : N) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (x : Sec × Bool)
    (hx : σ.tab h = some x) (c : CQ N L SH SQ W A Hs Sec) :
    ∀ r ∈ (kpOrc I g sp n' σ c).support, r.2.tab h = some x := by
  cases hsp : sp n'
  · have e : kpOrc I g sp n' = keyStep (SA := SA) I.u (I.f n') (I.G.dom n') (g.I n') (g.E n')
        (g.P n') := by
      funext σ c
      simp [kpOrc, hsp]
    rw [e]
    exact fun r hr => keyStep_tab_stable _ _ _ _ _ _ σ h x hx c r hr
  · have e : kpOrc I g sp n' = splitStep (SA := SA) I.u I.u (I.f n') (I.G.dom n') (g.E n')
        Pat.F := by
      funext σ c
      simp [kpOrc, hsp]
    rw [e]
    intro r hr
    cases c with
    | set h' hon k =>
      simp only [splitStep, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
      obtain ⟨v, -, r', hr', rfl⟩ := hr
      have hst := keyStep_tab_stable (SA := SA) I.u (I.f n') (I.G.dom n') true (g.E n') Pat.F σ h x
        hx (.set h' hon k) r' hr'
      dsimp only
      split_ifs with hc
      · by_cases hh : h = h'
        · subst hh
          simp [hx] at hc
        · simpa [reTab, Function.update_of_ne hh] using hst
      · exact hst
    | get h' => exact keyStep_tab_stable (SA := SA) I.u (I.f n') (I.G.dom n') true (g.E n') Pat.F σ h x hx _ r hr
    | has h' => exact keyStep_tab_stable (SA := SA) I.u (I.f n') (I.G.dom n') true (g.E n') Pat.F σ h x hx _ r hr
    | eval h' y => exact keyStep_tab_stable (SA := SA) I.u (I.f n') (I.G.dom n') true (g.E n') Pat.F σ h x hx _ r hr
    | _ =>
      simp only [splitStep] at hr
      exact keyStep_tab_stable (SA := SA) I.u (I.f n') (I.G.dom n') true (g.E n') Pat.F σ h x hx _ r hr

/-- **A recorded table entry survives every step of the hub oracle.** -/
theorem hubOrc_tab_stable (n : N) (h : GH N SH A) (x : Sec × Bool)
    (s : Option Bool × isumState (compF I g sp)) (hx : (tabAt I g sp s.2 n).tab h = some x)
    (q : HQ N L SH SQ W A Hs Sec) :
    ∀ y ∈ (hubOrc I g sp s q).support, (tabAt I g sp y.2.2 n).tab h = some x := by
  intro y hy
  obtain ⟨o, s⟩ := s
  rcases hubOrc_cases I g sp o s q y hy with ⟨rfl, x', hx', rfl⟩ | ⟨b, rfl, rfl⟩
  · obtain ⟨j, c⟩ := q
    rcases j with _ | n' | m
    · obtain ⟨r, hr, h1, h2⟩ := isum_hash_step I g sp s c hx'
      have ht : tabAt I g sp x'.2 n = tabAt I g sp s n := by
        rw [h2]
        simp [tabAt]
      change (tabAt I g sp x'.2 n).tab h = some x
      rw [ht]
      exact hx
    · obtain ⟨r, hr, h1, h2⟩ := isum_key_step I g sp s n' c hx'
      change (tabAt I g sp x'.2 n).tab h = some x
      by_cases hn : n = n'
      · subst hn
        rw [h2, tabAt_key_step]
        exact kpOrc_tab_stable I g sp n _ h x hx c r hr
      · have ht : tabAt I g sp x'.2 n = tabAt I g sp s n := by
          rw [h2]
          simp [tabAt, hn]
        rw [ht]
        exact hx
    · obtain ⟨v, a, h1, h2, h3⟩ := isum_src_step I g sp s m c hx'
      have ht : tabAt I g sp x'.2 n = tabAt I g sp s n := by
        rw [h2]
        simp [tabAt]
      change (tabAt I g sp x'.2 n).tab h = some x
      rw [ht]
      exact hx
  · exact hx

/-- **A `GET` of the hub oracle that answers a key**, at any latch: the table of `n` holds the key
at the handle and is unchanged. -/
theorem hubOrc_get_any (s : Option Bool × isumState (compF I g sp)) (n : N) (h : GH N SH A)
    {y : HA N SH SA A Hs Sec × (Option Bool × isumState (compF I g sp))}
    (hy : y ∈ (hubOrc I g sp s ⟨.key n, .get h⟩).support) (k : Sec) (hon : Bool)
    (hk : y.1.2 = .key k hon) :
    (tabAt I g sp s.2 n).tab h = some (k, hon) ∧ tabAt I g sp y.2.2 n = tabAt I g sp s.2 n := by
  obtain ⟨o, s⟩ := s
  rcases hubOrc_cases I g sp o s _ y hy with ⟨rfl, x, hx, rfl⟩ | ⟨b, rfl, rfl⟩
  · obtain ⟨r, hr, h1, h2⟩ := isum_key_step I g sp s n _ hx
    obtain ⟨e1, e2⟩ := kpOrc_get I g sp n _ h r hr
    have hk' : r.1 = .key k hon := by
      have h3 : x.1.2 = .key k hon := hk
      rw [h1] at h3
      exact h3
    refine ⟨e2 k hon hk', ?_⟩
    change tabAt I g sp x.2 n = tabAt I g sp s n
    rw [h2, tabAt_key_step]
    exact e1
  · cases b <;> simp [deadA] at hk

/-- **A recorded key stays recorded under every query** in `gksSplit`: an entry of the table of a
name survives every step of the game, with no condition on the state and no condition on the
query. The tables are written once (`keyStep_tab_stable`, and the split step rewrites only a
handle without an entry), and every query of the adversary acts on the tables through steps of the
hub oracle. -/
theorem gksSplit_persist (ns : List N) {st} (q : HQ N L SH SQ W A Hs Sec) (n : N) (h : GH N SH A)
    (x : Sec × Bool) (hx : (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 n).tab h = some x)
    {z} (hz : z ∈ ((gksSplit I ns).oracle () st q).support) :
    (tabAt I (cfgIdeal I) (inList ns) z.2.2.2.2 n).tab h = some x :=
  ksOracle_mono (I := I) (orc := hubOrc I (cfgIdeal I) (inList ns))
    (fun s => (tabAt I (cfgIdeal I) (inList ns) s.2 n).tab h = some x)
    (fun s q hs y hy => hubOrc_tab_stable I (cfgIdeal I) (inList ns) n h x s hs q y hy) hx hz

/-- **A read that answers a key leaves it recorded** in `gksSplit`, with no latch and no
recorded-handle condition: a `GET` at `g` that answers `.key k hon` finds the entry `(k, hon)`
at `g` in the table of its name, before and after. -/
theorem gksSplit_get_recorded (ns : List N) {st} (g : GH N SH A) {z}
    (hz : z ∈ ((gksSplit I ns).oracle () st ⟨.key g.name, .get g⟩).support) (k : Sec) (hon : Bool)
    (hk : z.1.2 = .key k hon) :
    (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 g.name).tab g = some (k, hon) ∧
      (tabAt I (cfgIdeal I) (inList ns) z.2.2.2.2 g.name).tab g = some (k, hon) := by
  rcases outL_step_cases (I := I) (⟨.key g.name, .get g⟩ : HQ N L SH SQ W A Hs Sec) with hq | ⟨hq, -⟩
  · have := ksOracle_refuse_ans hq st hz
    rw [this] at hk
    cases hk
  · obtain ⟨x, hx, h1, h2⟩ := ksOracle_get_fwd hq st hz
    obtain ⟨t1, t2⟩ := hubOrc_get_any I (cfgIdeal I) (inList ns) st.2.2 g.name g hx k hon
      (by rw [← h1]; exact hk)
    refine ⟨t1, ?_⟩
    rw [h2, t2]
    exact t1

end Inst

section IdealAns

open CatCrypt.Crypto.UCTransparent in
/-- Simulating through a renamed protocol is simulating through the protocol at the renamed query,
with the answer renamed. -/
theorem simOracle_rename_impl {τ E O E' O' Q' A' S : Type} (P : OProt τ E O Q' A') (f : E' → E)
    (g : O → O') (O₀ : S → Q' → PMF (A' × S)) (t : τ) (s : S) (e : E') :
    OracleAdv.simOracle (P.rename f g).impl O₀ (t, s) e =
      (OracleAdv.simOracle P.impl O₀ (t, s) (f e)).map fun x => (g x.1, x.2) := by
  simp only [OracleAdv.simOracle, OProt.impl, OProt.rename, OracleAdv.bind_assoc,
    OracleAdv.bind_ret, OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]

open CatCrypt.Crypto.UCTransparent in
/-- Simulating through a link is simulating through its two protocols in turn, up to the
reassociation of the states. -/
theorem simOracle_link_impl {τ υ E O Q A Q' A' S : Type} (P : OProt τ E O Q A)
    (R : OProt υ Q A Q' A') (O₀ : S → Q' → PMF (A' × S)) (t : τ) (u : υ) (s : S) (e : E) :
    OracleAdv.simOracle (P.link R).impl O₀ ((t, u), s) e =
      (OracleAdv.simOracle P.impl (OracleAdv.simOracle R.impl O₀) (t, (u, s)) e).map
        fun x => (x.1, ((x.2.1, x.2.2.1), x.2.2.2)) := by
  simp only [OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind, OracleAdv.run_ret,
    OracleAdv.run_simulate, PMF.bind_map, PMF.map_bind, OProt.link_step, PMF.pure_map]
  simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]

variable [Fintype N] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- The state of the ideal game's hub: the simulator of the hub over the output package (the key
of the sum over the other names, its state and the end of the game) and the state of the output
package. -/
abbrev IdealS : Type :=
  ((Option (innerSum I).Key × (innerSum I).State) × Option Bool) × (outPkg I).State

/-- **The oracle of the hub of the ideal game**: the simulator `hubSim I` over the package of the
output keys. -/
noncomputable abbrev idealOrc : IdealS I → HQ N L SH SQ W A Hs Sec →
    PMF (HA N SH SA A Hs Sec × IdealS I) :=
  OracleAdv.simOracle (hubSim I).impl ((outPkg I).oracle ())

/-- The state of a component of `comp` as the state of the same component of `compF` with no
split key package. -/
def toF (g : Cfg N) : (i : Ix N) → Option (comp I g i).Key × (comp I g i).State →
    Option (compF I g (fun _ => false) i).Key × (compF I g (fun _ => false) i).State
  | .hash, σ => σ
  | .src _, σ => σ
  | .key _, σ => σ

/-- The state of the indexed sum over the components of `compF` with no split key package that
has the states of the output package and of the sum over the other names. -/
def mergeSt (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (s₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) :
    isumState (compF I (cfgIdeal I) (fun _ => false)) :=
  fun i => toF I (cfgIdeal I) i (if h : outIx I i then s₁ ⟨i, h⟩ else s₂ ⟨i, h⟩)

/-- The hub state read from a state of the hub of the ideal game. -/
def idealPhi (s : IdealS I) : Option Bool × isumState (compF I (cfgIdeal I) (fun _ => false)) :=
  (s.1.2, mergeSt I s.2 s.1.1.2)

theorem mergeSt_out (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (s₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) (i : Ix N)
    (h : outIx I i) : mergeSt I s₁ s₂ i = toF I (cfgIdeal I) i (s₁ ⟨i, h⟩) := by
  simp [mergeSt, h]

theorem mergeSt_inner (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (s₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) (i : Ix N)
    (h : ¬outIx I i) : mergeSt I s₁ s₂ i = toF I (cfgIdeal I) i (s₂ ⟨i, h⟩) := by
  simp [mergeSt, h]

theorem mergeSt_update_out
    (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (s₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) (i : Ix N)
    (h : outIx I i) (v : Option (comp I (cfgIdeal I) i).Key × (comp I (cfgIdeal I) i).State) :
    mergeSt I (Function.update s₁ ⟨i, h⟩ v) s₂ =
      Function.update (mergeSt I s₁ s₂) i (toF I (cfgIdeal I) i v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [mergeSt_out I _ _ _ h]
    simp
  · by_cases hj' : outIx I j
    · rw [mergeSt_out I _ _ _ hj', Function.update_of_ne hj, mergeSt_out I _ _ _ hj']
      rw [Function.update_of_ne]
      intro e
      exact hj (congrArg Subtype.val e)
    · rw [mergeSt_inner I _ _ _ hj', Function.update_of_ne hj, mergeSt_inner I _ _ _ hj']

theorem mergeSt_update_inner
    (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (s₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) (i : Ix N)
    (h : ¬outIx I i) (v : Option (comp I (cfgIdeal I) i).Key × (comp I (cfgIdeal I) i).State) :
    mergeSt I s₁ (Function.update s₂ ⟨i, h⟩ v) =
      Function.update (mergeSt I s₁ s₂) i (toF I (cfgIdeal I) i v) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [mergeSt_inner I _ _ _ h]
    simp
  · by_cases hj' : outIx I j
    · rw [mergeSt_out I _ _ _ hj', Function.update_of_ne hj, mergeSt_out I _ _ _ hj']
    · rw [mergeSt_inner I _ _ _ hj', Function.update_of_ne hj, mergeSt_inner I _ _ _ hj']
      rw [Function.update_of_ne]
      intro e
      exact hj (congrArg Subtype.val e)

/-- A step of a component of `comp` is a step of the same component of `compF` with no split
key package. -/
theorem lazyStep_toF (i : Ix N)
    (σ : Option (comp I (cfgIdeal I) i).Key × (comp I (cfgIdeal I) i).State)
    (c : CQ N L SH SQ W A Hs Sec)
    {r : CA N SH SA A Hs Sec ×
      (Option (comp I (cfgIdeal I) i).Key × (comp I (cfgIdeal I) i).State)}
    (hr : r ∈ (lazyStep (comp I (cfgIdeal I) i) σ c).support) :
    (r.1, toF I (cfgIdeal I) i r.2) ∈
      (lazyStep (compF I (cfgIdeal I) (fun _ => false) i) (toF I (cfgIdeal I) i σ) c).support := by
  cases i <;> exact hr

theorem ideal_step_out
    (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (u₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) (i : Ix N)
    (h : outIx I i) (c : CQ N L SH SQ W A Hs Sec)
    {r : (Σ _ : {j : Ix N // outIx I j}, CA N SH SA A Hs Sec) ×
      isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1)}
    (hr : r ∈ (isumOracle (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1) s₁
      ⟨⟨i, h⟩, c⟩).support) :
    ∃ x ∈ (isumOracle (compF I (cfgIdeal I) (fun _ => false)) (mergeSt I s₁ u₂) ⟨i, c⟩).support,
      x.1 = ⟨i, r.1.2⟩ ∧ x.2 = mergeSt I r.2 u₂ ∧ r.1.1 = ⟨i, h⟩ := by
  unfold isumOracle at hr ⊢
  rw [PMF.support_map] at hr
  obtain ⟨σr, hσr, rfl⟩ := hr
  refine ⟨(⟨i, σr.1⟩, Function.update (mergeSt I s₁ u₂) i (toF I _ i σr.2)), ?_, rfl, ?_, rfl⟩
  · rw [PMF.support_map]
    refine ⟨(σr.1, toF I _ i σr.2), ?_, rfl⟩
    have := lazyStep_toF I i (s₁ ⟨i, h⟩) c hσr
    rwa [← mergeSt_out I s₁ u₂ i h] at this
  · exact (mergeSt_update_out I s₁ u₂ i h σr.2).symm

theorem ideal_step_inner
    (s₁ : isumState (fun j : {j : Ix N // outIx I j} => comp I (cfgIdeal I) j.1))
    (u₂ : isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)) (i : Ix N)
    (h : ¬outIx I i) (c : CQ N L SH SQ W A Hs Sec)
    {r : (Σ _ : {j : Ix N // ¬outIx I j}, CA N SH SA A Hs Sec) ×
      isumState (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1)}
    (hr : r ∈ (isumOracle (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1) u₂
      ⟨⟨i, h⟩, c⟩).support) :
    ∃ x ∈ (isumOracle (compF I (cfgIdeal I) (fun _ => false)) (mergeSt I s₁ u₂) ⟨i, c⟩).support,
      x.1 = ⟨i, r.1.2⟩ ∧ x.2 = mergeSt I s₁ r.2 ∧ r.1.1 = ⟨i, h⟩ := by
  unfold isumOracle at hr ⊢
  rw [PMF.support_map] at hr
  obtain ⟨σr, hσr, rfl⟩ := hr
  refine ⟨(⟨i, σr.1⟩, Function.update (mergeSt I s₁ u₂) i (toF I _ i σr.2)), ?_, rfl, ?_, rfl⟩
  · rw [PMF.support_map]
    refine ⟨(σr.1, toF I _ i σr.2), ?_, rfl⟩
    have := lazyStep_toF I i (u₂ ⟨i, h⟩) c hσr
    rwa [← mergeSt_inner I s₁ u₂ i h] at this
  · exact (mergeSt_update_inner I s₁ u₂ i h σr.2).symm

theorem lazyStep_inner_support (ko : Option (innerSum I).Key) (u₂ : (innerSum I).State)
    (q : Σ _ : {j : Ix N // ¬outIx I j}, CQ N L SH SQ W A Hs Sec)
    {r : (Σ _ : {j : Ix N // ¬outIx I j}, CA N SH SA A Hs Sec) ×
      (Option (innerSum I).Key × (innerSum I).State)}
    (hr : r ∈ (lazyStep (innerSum I) (ko, u₂) q).support) :
    ∃ x ∈ (isumOracle (fun j : {j : Ix N // ¬outIx I j} => comp I (cfgIdeal I) j.1) u₂ q).support,
      r.1 = x.1 ∧ r.2.2 = x.2 := by
  unfold lazyStep at hr
  rw [PMF.mem_support_bind_iff] at hr
  obtain ⟨k, -, hr⟩ := hr
  rw [PMF.support_map] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact ⟨x, hx, rfl, rfl⟩

/-- **The simulation of the hub of the ideal game by the hub**: a step of the simulator of the hub
over the output package is, through `idealPhi`, a step of the hub with no split key package. -/
theorem idealOrc_sim (s : IdealS I) (q : HQ N L SH SQ W A Hs Sec)
    {y : HA N SH SA A Hs Sec × IdealS I} (hy : y ∈ (idealOrc I s q).support) :
    ∃ y' ∈ (hubOrc I (cfgIdeal I) (fun _ => false) (idealPhi I s) q).support,
      y'.1 = y.1 ∧ y'.2 = idealPhi I y.2 := by
  obtain ⟨⟨⟨ko, u₂⟩, d⟩, s₁⟩ := s
  obtain ⟨i, c⟩ := q
  unfold idealOrc hubSim at hy
  rw [simOracle_rename_impl] at hy
  rw [PMF.support_map] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  cases d with
  | some b =>
    rw [simOracle_latchSumSim_some, PMF.mem_support_pure_iff] at hy₀
    subst hy₀
    refine ⟨(deadA b, (some b, mergeSt I s₁ u₂)), ?_, ?_, ?_⟩
    · unfold hubOrc
      change _ ∈ (OracleAdv.simOracle (latchProt endA deadA).impl _
        (some b, mergeSt I s₁ u₂) _).support
      rw [simOracle_latch_some, PMF.mem_support_pure_iff]
    · cases b <;> rfl
    · rfl
  | none =>
    by_cases h : outIx I i
    · have e : isumSplitQ (Q := fun _ : Ix N => CQ N L SH SQ W A Hs Sec) (outIx I) ⟨i, c⟩ =
          .inl ⟨⟨i, h⟩, c⟩ := by simp [isumSplitQ, h]
      rw [e, simOracle_latchSumSim_inl, PMF.support_map] at hy₀
      obtain ⟨r, hr, rfl⟩ := hy₀
      obtain ⟨x, hx, hx1, hx2, hx3⟩ := ideal_step_out I s₁ u₂ i h c hr
      obtain ⟨⟨j, a⟩, s'⟩ := r
      simp only at hx1 hx2 hx3
      subst hx3
      refine ⟨(x.1, (endA x.1, x.2)), ?_, ?_, ?_⟩
      · unfold hubOrc
        change _ ∈ (OracleAdv.simOracle (latchProt endA deadA).impl _
          (none, mergeSt I s₁ u₂) _).support
        rw [simOracle_latch_none, PMF.support_map]
        exact ⟨x, hx, rfl⟩
      · simp [hx1, isumJoinA]
      · simp [idealPhi, hx2, hx1, isumJoinA]
    · have e : isumSplitQ (Q := fun _ : Ix N => CQ N L SH SQ W A Hs Sec) (outIx I) ⟨i, c⟩ =
          .inr ⟨⟨i, h⟩, c⟩ := by simp [isumSplitQ, h]
      rw [e, simOracle_latchSumSim_inr, PMF.support_map] at hy₀
      obtain ⟨r, hr, rfl⟩ := hy₀
      obtain ⟨x₀, hx₀, h1, h2⟩ := lazyStep_inner_support I ko u₂ _ hr
      obtain ⟨x, hx, hx1, hx2, hx3⟩ := ideal_step_inner I s₁ u₂ i h c hx₀
      obtain ⟨⟨j, a⟩, s'⟩ := x₀
      simp only at hx1 hx2 hx3
      subst hx3
      refine ⟨(x.1, (endA x.1, x.2)), ?_, ?_, ?_⟩
      · unfold hubOrc
        change _ ∈ (OracleAdv.simOracle (latchProt endA deadA).impl _
          (none, mergeSt I s₁ u₂) _).support
        rw [simOracle_latch_none, PMF.support_map]
        exact ⟨x, hx, rfl⟩
      · simp [hx1, h1, isumJoinA]
      · simp [idealPhi, hx2, h2, hx1, h1, isumJoinA]

section Comap

variable {I} {S S' : Type} {orc : S → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × S)}

/-- **The contract of a hub oracle through a simulation**: when every step of `orc'` from `s` is
matched by a step of `orc` from `φ s` with the same answer and the state `φ` of the new state, the
contract of `orc` at the states `φ s` is a contract of `orc'`. -/
def HubAns.comap (H : HubAns I orc) (orc' : S' → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × S')) (φ : S' → S)
    (hsim : ∀ s q, ∀ y ∈ (orc' s q).support,
      ∃ y' ∈ (orc (φ s) q).support, y'.1 = y.1 ∧ y'.2 = φ y.2) : HubAns I orc' where
  live s := H.live (φ s)
  rc s g := H.rc (φ s) g
  hashed s a := H.hashed (φ s) a
  hfree s := H.hfree (φ s)
  live_end := by
    intro s q y hy he
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s q y hy
    simp only at h1 h2
    subst h1 h2
    exact H.live_end (φ s) q _ hy' he
  mono_rc := by
    intro s q y hy g hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s q y hy
    simp only at h1 h2
    subst h1 h2
    exact H.mono_rc (φ s) q _ hy' g hg
  mono_hashed := by
    intro s q y hy a ha
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s q y hy
    simp only at h1 h2
    subst h1 h2
    exact H.mono_hashed (φ s) q _ hy' a ha
  hfree_pres := by
    intro s q y hy hf
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s q y hy
    simp only at h1 h2
    subst h1 h2
    exact H.hfree_pres (φ s) q _ hy' hf
  new_rc := by
    intro s q y hy g hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s q y hy
    simp only at h1 h2
    subst h1 h2
    exact H.new_rc (φ s) q _ hy' g hg
  hdl_form := by
    intro s q y hy g hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s q y hy
    simp only at h1 h2
    subst h1 h2
    exact H.hdl_form (φ s) q _ hy' g hg
  has_ans := by
    intro s g hl hrc y hy
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.has_ans (φ s) g hl hrc _ hy'
  has_rc := by
    intro s g y hy hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.has_rc (φ s) g _ hy' hg
  set_ans := by
    intro s g hon v hl hrc y hy
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.set_ans (φ s) g hon v hl hrc _ hy'
  set_rc := by
    intro s g hon v y hy hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.set_rc (φ s) g hon v _ hy' hg
  get_ans := by
    intro s g hl hrc y hy
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.get_ans (φ s) g hl hrc _ hy'
  get_rc := by
    intro s g y hy k hon hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.get_rc (φ s) g _ hy' k hon hg
  eval_ans := by
    intro s g x hd hl hrc y hy
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.eval_ans (φ s) g x hd hl hrc _ hy'
  eval_rc := by
    intro s g x y hy k hon hg
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.eval_rc (φ s) g x _ hy' k hon hg
  hash_ans := by
    intro s a hl hf hh y hy
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.hash_ans (φ s) a hl hf hh _ hy'
  hash_dig := by
    intro s a y hy d hd
    obtain ⟨⟨a', s'⟩, hy', h1, h2⟩ := hsim s _ y hy
    simp only at h1 h2
    subst h1 h2
    exact H.hash_dig (φ s) a _ hy' d hd

omit [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] in
/-- The invariant of the contract through a simulation is the invariant at the image state. -/
theorem HubAns.comap_inv_iff (H : HubAns I orc) (orc' : S' → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × S')) (φ : S' → S)
    (hsim : ∀ s q, ∀ y ∈ (orc' s q).support,
      ∃ y' ∈ (orc (φ s) q).support, y'.1 = y.1 ∧ y'.2 = φ y.2) (s : S') :
    (H.comap orc' φ hsim).Inv s ↔ H.Inv (φ s) := by
  unfold HubAns.Inv
  refine and_congr Iff.rfl (forall_congr' fun g => imp_congr Iff.rfl ?_)
  cases g <;> exact Iff.rfl

end Comap

section IdealInst

variable (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The contract of the hub of the ideal game.** The simulator of the hub over the package of
the output keys satisfies `HubAns`: each of its steps is, through `idealPhi`, a step of the hub
with no split key package (`idealOrc_sim`), so the contract of that hub holds at the image
states. No clause of the contract changes. -/
noncomputable def hubAnsIdeal : HubAns I (idealOrc I) :=
  (hubAns I (cfgIdeal I) (fun _ => false)).comap (idealOrc I) (idealPhi I) (idealOrc_sim I)

/-- The initial state of the hub of the ideal game. -/
noncomputable def idealInit : IdealS I := (((none, (innerSum I).init), none), (outPkg I).init)

/-- The initial hub state of the ideal game is the initial state of the hub. -/
theorem idealPhi_init : idealPhi I (idealInit I) =
    (none, fun i => (none, (compF I (cfgIdeal I) (fun _ => false) i).init)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> (simp only [idealPhi, idealInit, mergeSt]; split <;> rfl)

/-- The initial state of the hub of the ideal game satisfies the invariant. -/
theorem hubAnsIdeal_init : (hubAnsIdeal I).Inv (idealInit I) := by
  unfold hubAnsIdeal
  rw [HubAns.comap_inv_iff, idealPhi_init]
  exact hubAns_init I _ _

/-- The state of the ideal game: the adversary's interface, the layer and the hub of the ideal
game, and the package of the output keys. -/
abbrev IdealGS : Type :=
  ((Unit × Unit) × ((Option (innerSum I).Key × (innerSum I).State) × Option Bool)) ×
    (outPkg I).State

/-- The state of the ideal game as the state of the key-schedule game over the hub oracle
`idealOrc I`. -/
def idealFlat (st : IdealGS I) : Unit × (Unit × IdealS I) :=
  (st.1.1.1, (st.1.1.2, (st.1.2, st.2)))

/-- **The oracle of the ideal game is the oracle of the key-schedule game over the hub oracle
`idealOrc I`**, up to the arrangement of the state. -/
theorem gksIdeal_oracle_eq (st : IdealGS I) (q : HQ N L SH SQ W A Hs Sec) :
    (gksIdeal I).oracle () st q = (ksOracle I (idealOrc I) (idealFlat I st) q).map
      fun z => (z.1, (((z.2.1, z.2.2.1), z.2.2.2.1), z.2.2.2.2)) := by
  obtain ⟨⟨⟨u₁, u₂⟩, h⟩, o⟩ := st
  change OracleAdv.simOracle ((outL I).link (layer I allN) |>.link (hubSim I)).impl
    ((outPkg I).oracle ()) _ q = _
  rw [simOracle_link_impl, simOracle_link_impl, PMF.map_comp]
  rfl

/-- A step of the ideal game is a step of the key-schedule game over `idealOrc I`. -/
theorem gksIdeal_mem {st : IdealGS I} {q : HQ N L SH SQ W A Hs Sec}
    {z : HA N SH SA A Hs Sec × IdealGS I} (hz : z ∈ ((gksIdeal I).oracle () st q).support) :
    ∃ z' ∈ (ksOracle I (idealOrc I) (idealFlat I st) q).support,
      z.1 = z'.1 ∧ z'.2.2.2 = (z.2.1.2, z.2.2) := by
  rw [gksIdeal_oracle_eq] at hz
  obtain ⟨z', hz', hzz⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  subst hzz
  exact ⟨z', hz', rfl, rfl⟩

/-- **The invariant of the state of the ideal game**: the contract `hubAnsIdeal` at the state of
the hub and of the output package. -/
abbrev IdealInv (st : IdealGS I) : Prop := (hubAnsIdeal I).Inv (st.1.2, st.2)

/-- The initial state of the ideal game satisfies the invariant. -/
theorem gksIdeal_init : IdealInv I (gksIdeal I).init := hubAnsIdeal_init I

/-- **Preservation for the ideal game**: a step from a state with the invariant ends in one. -/
theorem gksIdeal_step_inv {st : IdealGS I} (hs : IdealInv I st) {q : HQ N L SH SQ W A Hs Sec}
    {z : HA N SH SA A Hs Sec × IdealGS I} (hz : z ∈ ((gksIdeal I).oracle () st q).support) :
    IdealInv I z.2 := by
  obtain ⟨z', hz', -, h2⟩ := gksIdeal_mem I hz
  have r := (ksOracle_inv (hubAnsIdeal I) (st := idealFlat I st) hs hz').1
  rw [h2] at r
  exact r

/-- **Run-level preservation for the ideal game**: every run of an adversary from a state with the
invariant ends in a state with the invariant. -/
theorem gksIdeal_run_inv {α : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α) {st : IdealGS I}
    (hs : IdealInv I st) {y : α × IdealGS I}
    (hy : y ∈ (OracleAdv.run ((gksIdeal I).oracle ()) P st).support) : IdealInv I y.2 :=
  OracleAdv.run_support_inv ((gksIdeal I).oracle ()) (IdealInv I)
    (fun _ _ _ hs' hx => gksIdeal_step_inv I hs' hx) P st hs y hy

/-- **Derivation in the ideal game**: a handle answer to `XPD` is the symbolic handle of the
derivation. -/
theorem gksIdeal_xpd {st : IdealGS I} (hs : IdealInv I st) (n : N) (h : GH N SH A) (a : A)
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xpd h a⟩).support) :
    IdealInv I z.2 ∧ ∀ g, z.1.2 = .hdl g → g = GH.xpd n h a := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xpd (hubAnsIdeal I) (st := idealFlat I st) hs n h a hz'
  refine ⟨?_, fun g hg => (r.2.2 g (by rw [← h1]; exact hg)).1⟩
  have := r.1
  rw [h2] at this
  exact this

/-- **Derivation in the ideal game** for `XTR`. -/
theorem gksIdeal_xtr {st : IdealGS I} (hs : IdealInv I st) (n : N) (h₁ h₂ : GH N SH A)
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    IdealInv I z.2 ∧ ∀ g, z.1.2 = .hdl g → ∃ h₂', g = GH.xtr n h₁ h₂' := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xtr (hubAnsIdeal I) (st := idealFlat I st) hs n h₁ h₂ hz'
  refine ⟨?_, fun g hg => (r.2.2 g (by rw [← h1]; exact hg)).1⟩
  have := r.1
  rw [h2] at this
  exact this

/-- **Read of `XPD` in the ideal game**: at an open latch, a recorded handle is answered again as
the same handle. -/
theorem gksIdeal_xpd_read {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none) (n : N)
    (h : GH N SH A) (a : A) (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) (GH.xpd n h a))
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xpd h a⟩).support) :
    IdealInv I z.2 ∧ z.2.1.2.2 = none ∧ z.1.2 = .hdl (GH.xpd n h a) := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xpd_read (hubAnsIdeal I) (st := idealFlat I st) hs hl n h a hrc hz'
  have e1 := r.1
  have e2 : (hubAnsIdeal I).live z'.2.2.2 := r.2.2.1
  rw [h2] at e1 e2
  exact ⟨e1, e2, by rw [h1]; exact r.2.2.2⟩

/-- **Read of an input key material in the ideal game.** -/
theorem gksIdeal_xtr_read_ikm {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none)
    {n s' i : N} (hk : I.G.kind n = .xtr s' i .ikm) (h₁ h₂ : GH N SH A)
    (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) (GH.xtr n h₁ h₂))
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    IdealInv I z.2 ∧ z.2.1.2.2 = none ∧ z.1.2 = .hdl (GH.xtr n h₁ h₂) := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xtr_read_ikm (hubAnsIdeal I) (st := idealFlat I st) hs hl hk h₁ h₂ hrc hz'
  have e1 := r.1
  have e2 : (hubAnsIdeal I).live z'.2.2.2 := r.2.2.1
  rw [h2] at e1 e2
  exact ⟨e1, e2, by rw [h1]; exact r.2.2.2⟩

/-- **Read of a salt in the ideal game.** -/
theorem gksIdeal_xtr_read_salt {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none)
    {n s' i : N} (hk : I.G.kind n = .xtr s' i .salt) (h₁ h₂ : GH N SH A)
    (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) (GH.xtr n h₁ h₂))
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    IdealInv I z.2 ∧ z.2.1.2.2 = none ∧ z.1.2 = .hdl (GH.xtr n h₁ h₂) := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xtr_read_salt (hubAnsIdeal I) (st := idealFlat I st) hs hl hk h₁ h₂ hrc hz'
  have e1 := r.1
  have e2 : (hubAnsIdeal I).live z'.2.2.2 := r.2.2.1
  rw [h2] at e1 e2
  exact ⟨e1, e2, by rw [h1]; exact r.2.2.2⟩

/-- **Read of a source in the ideal game**, when the source answers the representative `rep` at
every open state. -/
theorem gksIdeal_xtr_read_src {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none)
    {n s' i : N} (hk : I.G.kind n = .xtr s' i .src) (h₁ : GH N SH A) (sh rep : SH)
    (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) (GH.xtr n h₁ (.src i rep)))
    (hsrc : ∀ s'' : IdealS I, s''.1.2 = none → ∀ salt,
      ∀ y ∈ (idealOrc I s'' ⟨.src i, .srcXtr sh salt⟩).support,
        ∃ v, y.1.2 = .srcX (some (rep, v)))
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xtr h₁ (.src i sh)⟩).support) :
    IdealInv I z.2 ∧ z.2.1.2.2 = none ∧ z.1.2 = .hdl (GH.xtr n h₁ (.src i rep)) := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xtr_read_src (hubAnsIdeal I) (st := idealFlat I st) hs hl hk h₁ sh rep hrc
    hsrc hz'
  have e1 := r.1
  have e2 : (hubAnsIdeal I).live z'.2.2.2 := r.2.2.1
  rw [h2] at e1 e2
  exact ⟨e1, e2, by rw [h1]; exact r.2.2.2⟩

/-- **Read of an output key in the ideal game**: at an open latch, a recorded handle at an output
name is answered by its key. -/
theorem gksIdeal_get {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none) (n : N)
    (hout : I.G.out n = true) (g : GH N SH A) (hg : g.name = n)
    (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) g)
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .get g⟩).support) :
    IdealInv I z.2 ∧ z.2.1.2.2 = none ∧ ∃ k hon, z.1.2 = .key k hon := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_get (hubAnsIdeal I) (st := idealFlat I st) hs hl n hout g hg hrc hz'
  have e1 := r.1
  have e2 : (hubAnsIdeal I).live z'.2.2.2 := r.2.2.1
  rw [h2] at e1 e2
  obtain ⟨k, hon, hk⟩ := r.2.2.2
  exact ⟨e1, e2, k, hon, by rw [h1]; exact hk⟩

/-- At an output name the entry of a handle in the contract is its entry in the table of the output
package. -/
theorem hubAnsIdeal_rc_out (s : IdealS I) (g : GH N SH A) (h : outIx I (.key g.name)) :
    (hubAnsIdeal I).rc s g ↔ ((s.2 ⟨.key g.name, h⟩).2).tab g ≠ none := by
  have e := mergeSt_out I s.2 s.1.1.2 (.key g.name) h
  exact Iff.of_eq (congrArg (fun x : Option Unit × KPSt N L SH W A Hs Sec => x.2.tab g ≠ none) e)

/-- At a name that is not an output the entry of a handle in the contract is its entry in the table
of the sum over the other names. -/
theorem hubAnsIdeal_rc_inner (s : IdealS I) (g : GH N SH A) (h : ¬outIx I (.key g.name)) :
    (hubAnsIdeal I).rc s g ↔ ((s.1.1.2 ⟨.key g.name, h⟩).2).tab g ≠ none := by
  have e := mergeSt_inner I s.2 s.1.1.2 (.key g.name) h
  exact Iff.of_eq (congrArg (fun x : Option Unit × KPSt N L SH W A Hs Sec => x.2.tab g ≠ none) e)

/-- The entry of a handle in the merged state at an output name is its entry in the state of the
output package. -/
theorem tabAt_idealPhi_out (s : IdealS I) (n : N) (hn : outIx I (.key n)) :
    tabAt I (cfgIdeal I) (fun _ => false) (idealPhi I s).2 n = (s.2 ⟨.key n, hn⟩).2 :=
  congrArg (fun x : Option Unit × KPSt N L SH W A Hs Sec => x.2)
    (mergeSt_out I s.2 s.1.1.2 (.key n) hn)

/-- **A derivation at an extract name that is not a source** in the ideal game: an answer that is
a handle is `GH.xtr n h₁ h₂`, the handle of the query. -/
theorem gksIdeal_xtr_nsrc {st : IdealGS I} (hs : IdealInv I st) (n : N)
    (hns : ∀ s' i, I.G.kind n ≠ .xtr s' i .src) (h₁ h₂ : GH N SH A)
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xtr h₁ h₂⟩).support) :
    IdealInv I z.2 ∧ ∀ g, z.1.2 = .hdl g → g = GH.xtr n h₁ h₂ := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_xtr_nsrc (hubAnsIdeal I) (st := idealFlat I st) hs n hns h₁ h₂ hz'
  refine ⟨?_, fun g hg => (r.2.2 g (by rw [← h1]; exact hg)).1⟩
  have := r.1
  rw [h2] at this
  exact this

/-- **The extract with the constant input in the ideal game**: at a name of kind
`xtr s' i .salt`, an answer to the extract at `h₁` and `.const i` that is a handle is
`GH.xtr n h₁ (.const i)`. -/
theorem gksIdeal_xtr_const {st : IdealGS I} (hs : IdealInv I st) {n s' i : N}
    (hk : I.G.kind n = .xtr s' i .salt) (h₁ : GH N SH A)
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .xtr h₁ (.const i)⟩).support) :
    IdealInv I z.2 ∧ ∀ g, z.1.2 = .hdl g → g = GH.xtr n h₁ (.const i) :=
  gksIdeal_xtr_nsrc I hs n (fun s'' i'' h => by rw [hk] at h; cases h) h₁ _ hz

/-- **A repeated read answers the same key** in the ideal game: a read of a recorded handle at an
output name at an open latch answers the key that the output package holds at the handle, and the
package is unchanged. -/
theorem gksIdeal_get_key {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none) (n : N)
    (hout : I.G.out n = true) (hn : outIx I (.key n)) (g : GH N SH A) (hg : g.name = n)
    (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) g)
    {z : HA N SH SA A Hs Sec × IdealGS I}
    (hz : z ∈ ((gksIdeal I).oracle () st ⟨.key n, .get g⟩).support) :
    IdealInv I z.2 ∧ z.2.1.2.2 = none ∧ ∃ k hon, z.1.2 = .key k hon ∧
      ((st.2 ⟨.key n, hn⟩).2).tab g = some (k, hon) ∧
      ((z.2.2 ⟨.key n, hn⟩).2).tab g = some (k, hon) := by
  obtain ⟨z', hz', h1, h2⟩ := gksIdeal_mem I hz
  have r := ksOracle_get (hubAnsIdeal I) (st := idealFlat I st) hs hl n hout g hg hrc hz'
  obtain ⟨x, hx, h3, h4⟩ :=
    ksOracle_get_orc (hubAnsIdeal I) (st := idealFlat I st) hs hl n hout g hg hrc hz'
  obtain ⟨y', hy', e1, e2⟩ := idealOrc_sim I (idealFlat I st).2.2 _ hx
  have e1' := r.1
  have e2' : (hubAnsIdeal I).live z'.2.2.2 := r.2.2.1
  rw [h2] at e1' e2'
  obtain ⟨k, hon, hk⟩ := r.2.2.2
  have hk' : y'.1.2 = .key k hon := by rw [e1, ← h3]; exact hk
  obtain ⟨t1, t2⟩ := hubOrc_get I (cfgIdeal I) (fun _ => false) (idealPhi I (idealFlat I st).2.2)
    hl n g hy' k hon hk'
  have hxz : x.2 = (z.2.1.2, z.2.2) := h4.symm.trans h2
  have f0 := tabAt_idealPhi_out I (idealFlat I st).2.2 n hn
  rw [f0] at t1
  have f : tabAt I (cfgIdeal I) (fun _ => false) (idealPhi I x.2).2 n = (z.2.2 ⟨.key n, hn⟩).2 := by
    rw [tabAt_idealPhi_out I x.2 n hn, hxz]
  rw [e2] at t2
  refine ⟨e1', e2', k, hon, by rw [h1, h3, ← e1]; exact hk', t1, ?_⟩
  rw [← f, t2, f0]
  exact t1

/-- **A repeated `get` at a recorded handle answers the same key** in the ideal game: of two
consecutive reads of one handle at an output name, the second answers the key of the first. -/
theorem gksIdeal_get_repeat {st : IdealGS I} (hs : IdealInv I st) (hl : st.1.2.2 = none)
    (g : GH N SH A) (hout : I.G.out g.name = true) (hn : outIx I (.key g.name))
    (hrc : (hubAnsIdeal I).rc (st.1.2, st.2) g)
    {z₁ : HA N SH SA A Hs Sec × IdealGS I}
    (hz₁ : z₁ ∈ ((gksIdeal I).oracle () st ⟨.key g.name, .get g⟩).support)
    {z₂ : HA N SH SA A Hs Sec × IdealGS I}
    (hz₂ : z₂ ∈ ((gksIdeal I).oracle () z₁.2 ⟨.key g.name, .get g⟩).support) :
    IdealInv I z₂.2 ∧ z₂.2.1.2.2 = none ∧ z₂.1.2 = z₁.1.2 := by
  obtain ⟨i₁, l₁, k, hon, e₁, -, t₁⟩ := gksIdeal_get_key I hs hl g.name hout hn g rfl hrc hz₁
  have hne : ((z₁.2.2 ⟨.key g.name, hn⟩).2).tab g ≠ none := by
    rw [t₁]
    exact Option.some_ne_none _
  have hrc₁ : (hubAnsIdeal I).rc (z₁.2.1.2, z₁.2.2) g := (hubAnsIdeal_rc_out I _ g hn).2 hne
  obtain ⟨i₂, l₂, k', hon', e₂, t₂, -⟩ :=
    gksIdeal_get_key I i₁ l₁ g.name hout hn g rfl hrc₁ hz₂
  rw [t₁] at t₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj t₂)
  exact ⟨i₂, l₂, by rw [e₁, e₂]⟩

end IdealInst

end IdealAns

end AnsInv

end CatCrypt.Crypto.KeySchedule

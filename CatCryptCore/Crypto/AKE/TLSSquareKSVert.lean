/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKSSigned
public import CatCryptCore.Crypto.AKE.TLSSquareKSCost

/-!
# The vertical edge of the key-schedule square: the simulated game as an oracle run

The distance `simGapKS` of the filtered handshake over the key-schedule functionality and the
simulated game of `TLSSquareKS`, written in the form that the bound of the signature edge uses.

* `simGapKS_eq`: the distance is the advantage of the oracle reduction of the environment
  between `gameKS A π true` and `simGameKS A π`.
* `fStepI_eq`, `simWorldP`, `simGameKS_oracle`: a step of the functionality
  `F_AKEImp (SPComp.sample (TKey Sec)) srvImp true` is the image of a uniform key under
  `fStepDI`; a step of the simulated world is the distribution `simWorldP` (the start of the
  simulator followed, when it calls the functionality, by a step of the functionality with a
  fresh uniform key); the oracle of `simGameKS` is its swap `simOrc`.
* `map_fst_run_lazy`, `simCoreKS_lazy`, `simWorldP_lazy`: a key that an oracle draws at its
  first use may be drawn first; the simulator's copy of the ideal key-schedule game draws its key
  at the first run of a program that queries it.
* `accept_simGameKS`: the acceptance probability of the simulated game is the average over the
  key of the copy of the run of `simOrc` from `putW π key (simInitW A π)`, as `accept_gameKS`
  states it for the filtered game.
* `simGapKS_le_keys`: the distance is at most the average over the key of `gksIdeal` and the key
  of the copy of the distance of the two runs at those keys.
* `eraseSt`, `hsStep_erase`, `Ost_erase`, `runKS_erase`: no handler of the handshake reads the
  status of a session, so an activation from the state with every status set to `fresh` is the
  activation from the state with the result state erased, for the filtered handshake over the
  ideal key-schedule game and for the copy of the simulator. The two runs of `simGapKS_le_keys`
  therefore agree on the state of the handshake up to the statuses that `impersonate` writes.

* `projW`, `margW`, `Oprod`: the oracle of the simulated world on the joint state of the
  handshake, the copy of the key-schedule game and the functionality, and its marginal on the
  answer and the erased state of the handshake and the game. `CSt` is the joint state, `OstC` the
  oracle of the filtered handshake over the copy, with `OstC_inr`, `OstC_inr_erase`, `OstC_inl`.
* `margW_of_core`, `margW_inr`, `margW_inl`, `margW_eq_Ost`, `Oprod_forget`: at every event
  but an honest `getKey`, the product oracle answers as `OstC` does from the erased state and
  leaves the same erased state. On the adversary port the simulator's decision (the call of the
  functionality, `impersonate`, `newKey`, `newKeyUnlinked`) never changes the answer, which is
  the output of the program run on the copy; on the honest port a new session is answered as
  `OstC` answers it.
* `margW_getKey`, `Oprod_getKey`: at an honest `getKey` the product oracle answers with the key
  of the session in the state of the functionality and `OstC` with the key of the session in the
  state of the handshake; the erased state is the same.
* `InvW`, `simOrc_inv`, `run_simOrc_Oprod`, `run_simOrc_Oprod_fst`: the copy keeps its key and has
  no stored output across an activation, so the run of the simulated world from the state with the
  copy at `key` is the run of the product oracle from the joint initial state.
* `keyGapKS`, `hGap_of_keyGap`, `tlsKS_filt_realizesSim_of_gap`, `tlsKS_ideal_realizesSim_of_gap`,
  `tlsKS_realizesSim_of_gap`: the three closed forms of the square at an arbitrary bound of
  `simGapKS`, and the premise `hGap` from a bound of the per-key average `keyGapKS`.

* `hitBadKS_eq_hitBadI`, `outPkgHitKS_eq`, `hitKS_eq_hitProbI`: the hit event of the vertical bound is
  `hitProbI (tlsInst π)` at the reduction of the environment against the handshake.
* `appKeyNames`, `appKeyNames_nodup`, `tlsInst_out_appKeyNames`, `tlsInst_cfgIdeal_I_appKeyNames`,
  `hsKS_advantage_gksIdeal_split_appKeys`: the side conditions of the key-schedule hybrid at the four
  application keys (CAT, SAT, EAM, RM), and the hybrid at the handshake with the registrations
  counted: hit term plus `8 * (rounds + 1) ^ 2 * collProb`.
* `keyGapKS_rounds_zero`, `simGapKS_rounds_zero`: both distances vanish when the environment runs
  no rounds, since the reduction of the environment against the oracle protocol asks no query.
* `simCoreProg`, `simWorldProt`, `simCoreKS_eq_run`, `Oprod_eq_run`, `Oprod_over_oracle`,
  `accept_simGameKS_over`, `simGapKS_eq_absDiff`: the simulated world as a protocol over the
  key-schedule interface, whose state is the state of the handshake copy and of the functionality.
  The oracle game of `ksCopy π` over it is the game of the simulated world, so `simGapKS` is the
  distance of the acceptance probability of `gksIdeal` against the reduction through the
  handshake and of `ksCopy π` against the reduction through the simulated world.
* `simCoreProg_isQueryBoundBy`, `simWorldProt_step_isQueryBoundBy`,
  `simWorldProt_reduction_isQueryBoundBy`, `simWorld_advantage_gksIdeal_split_appKeys`: an activation
  of the simulated world makes at most one registration at a name, the reduction of an environment
  at most `rounds`, and the hybrid at the four application keys has the same cost as for the
  handshake.
* `simGapKS_le_split_one`, `simGapKS_le_split_two`: the distance through the game with the four
  application keys split, replacing the handshake run only, or both runs.
* `SFForm`, `DoneInv`, `hsStep_doneInv`, `Ost_doneInv`, `runKS_doneInv`: the entries of `srv` and
  `done` of the handshake state have the transcript form of the handler that wrote them (the
  transcript up to server Finished of the session, its client and server, some shares, a
  Certificate, a CertificateVerify and a Finished); every activation program returns states
  with this property, and so does a step of the filtered handshake over the ideal key-schedule
  game and a step of the copy of the simulator.
* `appHdl`, `appHdl_inj`, `done_eq_partner`, `appHdl_eq_partner`: the handle of the key at CAT, SAT
  or EAM is a function of the `done` value and determines it; sessions with equal `done` values
  are one session or the two partners of one protocol session, from injective transcript
  operations alone.
* `findIdx_pub`, `sodh_rep_honest`, `sodh_rep_symm`, `sodh_rep_dup`: the representative that the
  salted source answers at the handle of a generated share and a generated peer share, its equality
  for the two partners, at the states of their two extracts, when the generated shares are
  pairwise distinct, and its difference when an exponent repeats.
* `StEq`, `OutEq`, `HRel`, `hsStep_rel`: an activation from two states that agree up to the key
  values stored at the sessions runs the same program up to the answers to the reads of the keys
  at CAT, SAT, EAM, RM, CHT and SHT, which differ in the key value only, with the Finished value
  as the only use of CHT and SHT; the key values at the four application-key names reach the
  state through `kSetKey` alone and the output through `getKey` alone. The relation `HRel strict`
  has a proposition `strict`; under it the answers to the reads of CHT and SHT are equal and the
  Finished values are computed under equal keys.
* `run_toAdv_rel`, `hsStep_run_rel`, `Ost_rel`: the lift of `hsStep_rel` at `strict = True` to
  runs. Against two oracles whose answers to a query are coupled for equality up to the values
  at a read of CAT, SAT, EAM or RM, and a relation of their states, the runs of two related
  programs are coupled for the relation of the results and of the final oracle states; for an
  activation of the handshake, the final states agree up to the stored keys and the outputs up
  to the key that `getKey` answers.
* `OstOver`, `OstOver_doneInv`, `run_OstOver_doneInv`, `run_OstOver_doneInv_init`, `OstOver_rel`:
  a step of the handshake over an arbitrary key-schedule game, and the invariant of `done` and the
  coupling of two steps for it; `Ost`, `Ost_doneInv`, `Ost_rel` are the instances at the ideal game.
* `run_support_inv`, `run_Ost_doneInv`, `run_Ost_doneInv_init`: the invariant of `done` holds at
  the end of every run of an environment against the handshake over the ideal key-schedule game.
* `impStepOf_recMono`, `simCoreKS_doneInv`, `simWorldP_doneInv`, `simOrc_doneInv`,
  `run_simOrc_doneInv`, `run_simOrc_doneInv_init`, `run_simOrc_doneInv_putW`: the invariant of
  `done` holds for the copy of the handshake at the end of every run of an environment against
  `simOrc`, from the initial state of the simulated world with or without the key of the copy
  put.

* `RecLink`, `Link`, `ImpShare`, `ImpClean`, `World`, `FreshImp`: the state of the
  functionality against the state of the copy of the simulator. `Link A s t` says that the corrupt
  parties agree, the records of the copy and of the functionality have equal peer and role, a keyless
  session has equal status and the copy never has the status `completed`, the copy has a `done`
  value exactly at the sessions that hold a key, every session has a notice, a session completed in
  the functionality whose peer session has no key has neither party corrupt, a compromised session
  has a corrupt party or a compromised copy, the `done` value of a client holds its share and that of a
  server is its `srv` entry, sessions of equal `done` value both completed in the functionality hold
  one key (`Link.partner`), and sessions of equal `done` value are compromised together
  (`Link.expo`). `Link.done_partner` is the linking criterion of `simDeliver`: equal `done` values
  give the two parties of one protocol session. `Link.key_of_compromised`: a compromised session of the
  functionality holds the key of the copy. `ImpClean` excludes client shares that an impersonated
  server answered; `World` is the conjunction of `DoneInv`, `Link` and `ImpClean`.
* `link_newSession`, `Link.tame`, `link_corrupt`, `link_imp`, `link_complete`, `link_deliver`,
  `impClean_*`, `world_simCoreKS`, `world_simWorldP`, `world_simOrc`, `run_simOrc_world`,
  `run_simOrc_world_putW`, `world_Oprod`, `run_Oprod_world_init`: `World` holds at the end of
  every flagged run of an environment against `simOrc` and against the product oracle `Oprod`
  that ends with the flag unset, from the initial state, under injective transcript operations.
  Every event but `hello` keeps `ImpClean`; a step keeps `World` when it is `FreshImp`, that is, no
  client share that the step generates is the share of an impersonated server. The flag is any
  predicate of a step whose complement implies `FreshImp`.
* `sodhOf`, `srcL`, `simCoreKS_srcL`, `simCoreKS_srv`, `simOrc_Psi`, `Psi`, `FinSrv`: the parameters
  with the source replaced by the salted Diffie-Hellman source of a group, the list of exponents
  that the source of the copy generated, and the count of shares at risk, the length of that list
  plus the number of server sessions that answered. A step of the core generates at most one
  exponent and answers at most one server session, so the count grows by at most two in a step
  of the simulated world.
* `ksCopy_srcOwn_cases`, `hello_fibre`, `runKS_hello_le`, `exists_imp_list`,
  `simOrc_toOuterMeasure_le`, `simCoreKS_eph`, `CollKS`, `collKS_step_le`, `run_simOrc_collKS_le`,
  `run_simOrc_world_collKS`: `CollKS` is the realised step in which a `hello` gives a session a share
  equal to the share of an impersonated server or of an exponent that the source already
  generated. A step is a collision with probability at most the count of shares at risk over
  `|S|`: the draw of the `hello` is the own query of the source, and the impersonated shares are
  one per answered server session by injectivity of the transcripts. A step that is not a
  `hello` is never a collision, a step outside the collision is `FreshImp`, and the flag of
  `CollKS` along a run of `n` queries from the initial state is set with probability at most
  `tlsCollBound`. `World` holds at the end of every such run that ends with the flag unset.

* `tabOf`, `TabKey`, `SplitFacts`, `splitFacts`, `KCtx`, `KeysAt`, `appKeys_post`: the key that the table of the copy of the
  split key-schedule game records at a handle, three facts about that game, and the ten queries of
  `appKeys`. `SplitFacts` holds a recorded key under every query (`persist`), says that a `get` that answers a
  key leaves it recorded at its handle (`get`), and says that the extract at `AS` with the input
  `const ZeroIKM` answers the handle with that input (`xtr`; `gksSplit_xtr` leaves the second argument
  unspecified). `splitFacts` proves the three facts for `ksCopy π` from the lemmas of the split game.
  `appKeys_post`: from a state with the support invariant, every outcome of the ten queries
  either ends in the failure branch or reaches the continuation with the keys at CAT, SAT and EAM
  recorded at `appHdl` of the completion data, the entries of the start recorded throughout.
* `AppTab`, `KeyTab`, `kSrvFin_keyTab`, `kCliRecv_keyTab`, `keyTab_simCoreKS`, `keyTab_simWorldP`,
  `keyTab_simOrc`, `run_simOrc_keyTab`, `run_simOrc_keyTab_init`, `run_simOrc_keyTab_putW`,
  `keyTab_Oprod`, `run_Oprod_keyTab_init`, `run_Oprod_world_keyTab_init`: the key of the copy at a
  session with a `done` value `d`, at CAT, SAT and EAM, is the key that the table of the copy records at
  `appHdl` of `d` (`AppTab`); `KeyTab` adds the support invariant of the state of the game. The relation
  is between the state of the handshake copy and the state of the game, so it is separate from
  `Link`. Under `SplitFacts`, which `splitFacts` proves, it holds at the end of every run of the simulated world from the
  initial state, with or without the key of the copy put, and of the product oracle; the forms from the initial state carry no hypothesis. It does not
  use `World`, injective transcript operations or `FreshImp`.

* `splitGapKS`, `eight_succ_sq_le`: the remainder `splitGapKS` of `simGapKS_le_split_one`, and
  for `rounds ≥ 1` the cost `8 * (rounds + 1) ^ 2 * collProb` of the replacement below the term
  `(6 * rounds) ^ 2 * collProb` of the vertical bound.

## The remainder

The copy of the simulator runs over the game with the four application keys split, so
`simGapKS_le_split_one` leaves the distance `splitGapKS` of the acceptance probability of that
game against the reduction through the split handshake and against the reduction through the
simulated world, at the cost `hitKS + 8 * (rounds + 1) ^ 2 * collProb` for the replacement of the
handshake run. The case `rounds = 0` is `simGapKS_rounds_zero`. `splitGapKS_le_tls`
(`TLSSquareKSCouple`) bounds the remainder by `tlsCollBound2`, twice `TLSSquareGDH.tlsCollBound`,
for the salted oracle Diffie-Hellman source, injective transcript operations and uniform table
values; `simGapKS_le_of_splitGap2` (`TLSSquareKSHit`) gives the bound `tlsKSVertBound2` of
`simGapKS`, and `tlsKS_realizesSim_sodh` (`TLSSquareKSCouple`) is the composite of the square.
The paragraphs below describe the coupling of that proof.

The split key package keeps the first key in the log, where the collision test of pattern `F`
reads it, and stores an independent second key in the table, which `get` answers. Both runs
share the game. A coupling of the two runs needs the identity on the first keys, the exchange of
the table key of the handshake run for the key of the functionality, and the correspondence of
partner sessions (equal handle in the key-schedule game, equal `done` value in the
functionality).

The direction from equal `done` values to partner sessions is `done_eq_partner`. The converse
needs, for two sessions with the same transcript, the same handle of the handshake secret; this
is `sodh_rep_symm` at the source, which assumes that the generated shares are pairwise
distinct. Its use needs the invariant of the joint state of the handshake and
the source (the count of generated shares is the length of the list of exponents, and the index
and share of each session are those of a generated exponent). The converse
also needs the two partners to hold the same signature, since the transcript up to server
Finished contains it. The handle of the key at RM contains the
transcript up to client Finished, which `done` does not record; `appHdl` covers CAT, SAT and EAM.

The invariant `Link` of the state of the functionality against the state of the copy holds along every
run of the simulated world under injective transcript operations until the flag `CollKS` is set.
The impersonation exclusion `ImpClean` is kept by every event but `hello`; the share that a
`hello` generates must differ from every share an impersonated server answered, and a step in
which it does not is a collision of the source with a share of the adversary, of probability at
most `tlsCollBound` along a run. The relation `AppTab` of the key of the copy at a session to the table of the copy at
`appHdl` of its `done` value concerns the state of the game and is not part of `Link`. It holds
along the same runs under the three facts of `SplitFacts` about `gksSplit`: a recorded key stays
recorded, a `get` that answers a key leaves it recorded at its handle, and the extract at `AS`
with the constant input answers the structural handle. `splitFacts` proves them. The key
at RM is outside `AppTab`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedTactic false

namespace CatCrypt.Crypto.AKE.TLSSquareKSVert

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Par KSName)
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.Crypto.AKE.TLSSquareKSSigned
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut subView)
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open scoped ENNReal

section Main

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The distance of the filtered handshake over the key-schedule functionality and the simulated
game is the advantage of the oracle reduction between the two oracle games. -/
theorem simGapKS_eq {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    simGapKS A π Z = KeyedGame.advantage (gameKS A π true) (simGameKS A π)
      (OProt.oracle.reduction Z) := by
  unfold KeyedGame.advantage gameKS simGapKS
  rw [KeyedGame.accept_over, simRed_oracle_reduction]

end Main

section SimOracle

open CatCrypt.Crypto.OracleGameUpToBad
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF)

/-- A step of the adversary port of `F_AKEImp` with the impersonation predicate `imp` and
unlinked deliveries, with the fresh key `kf`. -/
def advDI {K : Type} (imp : Rec K → Bool) (t : St K) (a : AEv K) (kf : K) : St K × AOut :=
  match a with
  | .idle => (t, .ack)
  | .poll => ((pollStep t).1, .notice (pollStep t).2)
  | .corrupt pid => (corruptStep t pid, .ack)
  | .impersonate sid pid => (impStepOf imp t (sid, pid), .ack)
  | .newKey sid pid k => (newKeyStep t (sid, pid) k kf, .ack)
  | .newKeyUnlinked sid pid k => (newKeyFreshStep t (sid, pid) k kf, .ack)

/-- A step of `F_AKEImp` with the impersonation predicate `imp` and unlinked deliveries, with
the fresh key `kf`. -/
def fStepDI {K : Type} (imp : Rec K → Bool) (t : St K) (g : FEv K) (kf : K) :
    St K × FOut K :=
  match g with
  | .inl h => ((honStep t h).1, .inl (honStep t h).2)
  | .inr a => ((advDI imp t a kf).1, .inr (advDI imp t a kf).2)

/-- A step of `F_AKEImp` with uniform keys is the lift of the image of a uniform key under
`fStepDI`. -/
theorem fStepI_eq {K : Type} [Fintype K] [Nonempty K] (imp : Rec K → Bool) (t : St K)
    (g : FEv K) :
    (F_AKEImp (SPComp.sample K) imp true).step t g =
      liftPMF ((PMF.uniformFintype K).map (fStepDI imp t g)) := by
  change _ = liftPMF ((PMF.uniformFintype K).map fun kf => fStepDI imp t g kf)
  rcases g with h | a
  · simp only [F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inl, honSys, liftPMF_pure,
      map_liftPMF, PMF.pure_map]
    exact congrArg liftPMF (PMF.map_const _ _).symm
  · simp only [F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inr, advSysImp]
    cases a <;>
      simp only [liftPMF_pure, sample_eq_liftPMF, map_liftPMF, PMF.pure_map, PMF.map_comp,
        ↓reduceIte] <;>
      first
      | exact congrArg liftPMF (PMF.map_const _ _).symm
      | rfl

end SimOracle

section SimWorldP

open CatCrypt.Crypto.OracleGameUpToBad
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF)

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A step of the simulated world as a distribution**: the start of the simulator, and, when
it calls the functionality, a step of the functionality with a uniform fresh key, answered to the
simulator. -/
noncomputable def simWorldP (t : KSimSt π VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    PMF ((KSimSt π VK SK Sig × St (TKey Sec)) × TOOut W VK SK Sig Sec) :=
  (simCoreKS A π t.1 e).bind fun r =>
    match r.2 with
    | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
        ((simResetKS π r.1, (fStepDI srvImp t.2 g kf).1),
          fwdOut .ack r.1.2.2 (fStepDI srvImp t.2 g kf).2)
    | .inr o => PMF.pure ((r.1, t.2), .inr o)

/-- **The oracle of the simulated game** is the swap of `simWorldP`. -/
theorem simGameKS_oracle (t : KSimSt π VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    (simGameKS A π).oracle () t e = (simWorldP A π t e).map Prod.swap := by
  have hstep : ((tlsSimKSProt A π).withSub
      (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)).step t e =
      liftPMF (withSubP
        (fun s e => (simCoreKS A π s e).map fun q => (q.1, liftDec q.2))
        (fun t g => (PMF.uniformFintype (TKey Sec)).map (fStepDI srvImp t g))
        (fun s o => PMF.pure (simResetKS π s, .inr (fwdOut .ack s.2.2 o)))
        (fun s o => PMF.pure (simResetKS π s, fwdOut .ack s.2.2 o)) 0 t e) :=
    withSub_step_eq_liftPMF _ _ _ _ _ _
      (fun s e => by
        simp only [tlsSimKSProt, simStartKS, map_liftPMF])
      (fStepI_eq srvImp) (fun _ _ => liftPMF_pure _) (fun _ _ => liftPMF_pure _) t e
  change ((simWorldKS_pureNF A π t e).pmf).map Prod.swap = _
  have h2 := liftPMF_injective ((simWorldKS_pureNF A π t e).eq_liftPMF.symm.trans hstep)
  rw [h2]
  congr 1
  unfold withSubP simWorldP
  simp only [PMF.bind_map, Function.comp_def]
  congr 1
  funext r
  rcases r with ⟨s, g | o⟩
  · simp only [liftDec, driveP, PMF.bind_map, PMF.pure_map, Function.comp_def]
    rw [PMF.map_bind]
    simp only [PMF.pure_map]
    rfl
  · simp [liftDec, driveP, PMF.pure_map]

end SimWorldP


section Lazy

/-- Two continuations that agree on the support of a distribution give equal binds. -/
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · have : p x = 0 := by simpa [PMF.mem_support_iff] using hx
    simp [this]

open CatCrypt.Crypto.OracleAdv in
/-- **A key drawn at its first use is a key drawn first.** Let the oracle `orc` act on states
with a key slot, `slot s = none` before the draw and `put k s` the state with the key `k`. If
every step from a state without a key either draws the key and continues as from the state with
it, or leaves the slot empty and commutes with `put k`, then the distribution of the output of
an adversary from a state without a key is the `D`-average of its output from the states with a
key. -/
theorem map_fst_run_lazy {Q R β σ K : Type} (D : PMF K) (slot : σ → Option K)
    (put : K → σ → σ) (orc : σ → Q → PMF (R × σ))
    (hstep : ∀ s q, slot s = none →
      orc s q = D.bind (fun k => orc (put k s) q) ∨
      ((∀ k, orc (put k s) q = (orc s q).map fun x => (x.1, put k x.2)) ∧
        ∀ x ∈ (orc s q).support, slot x.2 = none))
    (B : OracleAdv Q R β) :
    ∀ s, slot s = none →
      (OracleAdv.run orc B s).map Prod.fst =
        D.bind fun k => (OracleAdv.run orc B (put k s)).map Prod.fst := by
  induction B with
  | ret b =>
    intro s _
    simp only [OracleAdv.run_ret, PMF.pure_map, PMF.bind_const]
  | rand p k ih =>
    intro s hs
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm D p]
    congr 1
    funext x
    exact ih x s hs
  | query q k ih =>
    intro s hs
    simp only [OracleAdv.run_query, PMF.map_bind]
    rcases hstep s q hs with h | ⟨h1, h2⟩
    · rw [h, PMF.bind_bind]
    · have e1 : ∀ k', (orc (put k' s) q).bind
          (fun x => (OracleAdv.run orc (k x.1) x.2).map Prod.fst) =
          (orc s q).bind (fun x => (OracleAdv.run orc (k x.1) (put k' x.2)).map Prod.fst) := by
        intro k'
        rw [h1, PMF.bind_map]
        rfl
      simp only [e1]
      refine Eq.trans ?_ (PMF.bind_comm D (orc s q) _).symm
      exact bind_congr_supp _ _ _ fun x hx => ih x.1 x.2 (h2 x hx)

end Lazy

section LazySim

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The state of the simulator with the key `k` of its copy of the game. -/
def putS (k : (ksCopy π).Key) (s : KSimSt π VK SK Sig) : KSimSt π VK SK Sig :=
  (s.1, (some k, s.2.1.2), s.2.2)

omit [Fintype Sec] [Nonempty Sec] in
/-- The run of a program against a copy without a key draws the key first. -/
theorem runKS_none {α : Type} (g : (ksCopy π).State)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) :
    runKS π (none, g) P = (ksCopy π).keyDist.bind fun k => runKS π (some k, g) P :=
  rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- **A step of the simulator draws the key of its copy, or does not touch it.** -/
theorem simCoreKS_lazy (s : KSimSt π VK SK Sig) (hs : s.2.1.1 = none) (e : TOEv W Tr Sig Sec) :
    simCoreKS A π s e = (ksCopy π).keyDist.bind
        (fun k => simCoreKS A π (putS π k s) e) ∨
      ((∀ k, simCoreKS A π (putS π k s) e =
          (simCoreKS A π s e).map fun x => (putS π k x.1, x.2)) ∧
        ∀ x ∈ (simCoreKS A π s e).support, x.1.2.1.1 = none) := by
  obtain ⟨s0, ⟨ko, g⟩, o⟩ := s
  simp only at hs
  subst hs
  rcases e with h | e
  · right
    refine ⟨fun k => ?_, ?_⟩
    · simp [simCoreKS, putS, PMF.pure_map]
    · simp [simCoreKS]
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending s0 pid = true
      · right
        refine ⟨fun k => ?_, ?_⟩
        · simp [simCoreKS, putS, hp, PMF.pure_map]
        · simp [simCoreKS, hp]
      · left
        simp only [simCoreKS, putS, hp, Bool.false_eq_true, ↓reduceIte, runKS_none, PMF.map_bind]
    | _ =>
      left
      simp only [simCoreKS, putS, runKS_none, PMF.map_bind]
      all_goals rfl

end LazySim

section LazyWorld

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The step of the simulated world as an oracle on states with the answer first. -/
noncomputable def simOrc (t : KSimSt π VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    PMF (TOOut W VK SK Sig Sec × (KSimSt π VK SK Sig × St (TKey Sec))) :=
  (simWorldP A π t e).map Prod.swap

/-- The state of the simulated world with the key `k` of the copy. -/
def putW (k : (ksCopy π).Key) (t : KSimSt π VK SK Sig × St (TKey Sec)) :
    KSimSt π VK SK Sig × St (TKey Sec) := (putS π k t.1, t.2)

/-- **A step of the simulated world draws the key of the copy, or does not touch it.** -/
theorem simWorldP_lazy (t : KSimSt π VK SK Sig × St (TKey Sec)) (ht : t.1.2.1.1 = none)
    (e : TOEv W Tr Sig Sec) :
    simWorldP A π t e = (ksCopy π).keyDist.bind
        (fun k => simWorldP A π (putW π k t) e) ∨
      ((∀ k, simWorldP A π (putW π k t) e =
          (simWorldP A π t e).map fun x => ((putW π k x.1), x.2)) ∧
        ∀ x ∈ (simWorldP A π t e).support, x.1.1.2.1.1 = none) := by
  rcases simCoreKS_lazy A π t.1 ht e with h | ⟨h1, h2⟩
  · left
    simp only [simWorldP]
    rw [h, PMF.bind_bind]
    rfl
  · right
    refine ⟨fun k => ?_, fun x hx => ?_⟩
    · simp only [simWorldP, putW]
      rw [h1 k, PMF.bind_map, PMF.map_bind]
      congr 1
      funext r
      rcases r with ⟨s, g | o⟩
      · simp [putS, simResetKS, PMF.map_comp, Function.comp_def]
      · simp [putS, PMF.pure_map]
    · simp only [simWorldP, PMF.support_bind, Set.mem_iUnion] at hx
      obtain ⟨r, hr, hx⟩ := hx
      have := h2 r hr
      rcases r with ⟨s, g | o⟩
      · simp only [PMF.support_map, Set.mem_image] at hx
        obtain ⟨kf, -, rfl⟩ := hx
        simpa [simResetKS] using this
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        simpa using this

end LazyWorld

section Accept

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The initial state of the simulated world. -/
noncomputable def simInitW : KSimSt π VK SK Sig × St (TKey Sec) :=
  ((tlsSimKSProt (VK := VK) (SK := SK) (Sig := Sig) A π).init, initSt)

/-- **The simulated game as the run of the oracle `simOrc`.** -/
theorem accept_simGameKS_lazy (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (simGameKS A π).accept B =
      ((OracleAdv.run (simOrc A π) B (simInitW A π)).map Prod.fst) true := by
  unfold KeyedGame.accept
  have e : (simGameKS A π).oracle () = simOrc A π :=
    funext fun t => funext fun e => simGameKS_oracle A π t e
  change (PMF.pure ()).bind (fun k => (OracleAdv.run ((simGameKS A π).oracle k) B
    (simGameKS A π).init).map Prod.fst) true = _
  rw [PMF.pure_bind, e]
  rfl

/-- **The simulated game with the key of its copy drawn first.** The key of the copy of the
ideal key-schedule game is drawn before the first activation, as in `accept_gameKS`. -/
theorem accept_simGameKS (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (simGameKS A π).accept B = ((ksCopy π).keyDist.bind fun k =>
      (OracleAdv.run (simOrc A π) B (putW π k (simInitW A π))).map Prod.fst) true := by
  rw [accept_simGameKS_lazy]
  congr 1
  refine map_fst_run_lazy (ksCopy π).keyDist (fun t => t.1.2.1.1) (putW π)
    (simOrc A π) (fun t q ht => ?_) B _ rfl
  rcases simWorldP_lazy A π t ht q with h | ⟨h1, h2⟩
  · left
    simp only [simOrc]
    rw [h, PMF.map_bind]
  · right
    refine ⟨fun k => ?_, fun x hx => ?_⟩
    · simp only [simOrc]
      rw [h1 k, PMF.map_comp, PMF.map_comp]
      rfl
    · simp only [simOrc, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact h2 y hy

end Accept

section KeyGap

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **Two averages over independent keys.** The distance of the averages of `a` under `w` and of
`b` under `w'`, for weights of total mass one, is at most the average over both keys of the
distance of `a` and `b`. -/
theorem absDiff_tsum_tsum_le_ks {ι κ : Type} (w : ι → ℝ≥0∞) (w' : κ → ℝ≥0∞) (a : ι → ℝ≥0∞)
    (b : κ → ℝ≥0∞) (h : ∑' i, w i = 1) (h' : ∑' k, w' k = 1) :
    absDiff (∑' i, w i * a i) (∑' k, w' k * b k) ≤
      ∑' i, w i * ∑' k, w' k * absDiff (a i) (b k) := by
  have e1 : ∑' i, w i * a i = ∑' i, w i * ∑' k, w' k * a i := by
    refine tsum_congr fun i => ?_
    rw [ENNReal.tsum_mul_right, h', one_mul]
  have e2 : ∑' k, w' k * b k = ∑' i, w i * ∑' k, w' k * b k := by
    rw [ENNReal.tsum_mul_right, h, one_mul]
  rw [e1, e2]
  refine (absDiff_tsum_mul_le_ks _ _ _).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact mul_le_mul' le_rfl (absDiff_tsum_mul_le_ks w' (fun _ => a i) b)

/-- **The distance of the filtered handshake and the simulated game is at most the average over
the keys of the two key-schedule games of the distance of the two runs.** On the left of each
distance the filtered handshake over `gksIdeal` with the key `key`, on the right the simulator
with the functionality, whose copy `ksCopy π` of the key-schedule game has the key `key'`. -/
theorem simGapKS_le_keys {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    simGapKS A π Z ≤ ∑' key : (gksIdeal (tlsInst π)).Key, (gksIdeal (tlsInst π)).keyDist key *
      ∑' key' : (ksCopy π).Key, (ksCopy π).keyDist key' *
        absDiff ((OracleAdv.run (Ost A π true key) (OProt.oracle.reduction Z)
            (kInit, (gksIdeal (tlsInst π)).init)).map Prod.fst true)
          ((OracleAdv.run (simOrc A π) (OProt.oracle.reduction Z)
            (putW π key' (simInitW A π))).map Prod.fst true) := by
  rw [simGapKS_eq]
  unfold KeyedGame.advantage
  rw [accept_gameKS, accept_simGameKS]
  simp only [PMF.bind_apply]
  exact absDiff_tsum_tsum_le_ks _ _ _ _ (PMF.tsum_coe _) (PMF.tsum_coe _)

end KeyGap


section Erase

variable {W Tr Hs VK SK Sig Sec : Type}

/-- The record with the status `fresh`. -/
def eraseRec (r : Rec (TKey Sec)) : Rec (TKey Sec) := { r with status := .fresh }

/-- The state of the functionality with every session status set to `fresh`. -/
def eraseT (t : St (TKey Sec)) : St (TKey Sec) :=
  { t with recs := fun x => (t.recs x).map eraseRec }

/-- The state of the handshake with every session status set to `fresh`. -/
def eraseSt (s : KRSt W Tr VK SK Sec) : KRSt W Tr VK SK Sec :=
  { s with st := eraseT s.st }

theorem pollStep_eraseT (t : St (TKey Sec)) :
    pollStep (eraseT t) = (eraseT (pollStep t).1, (pollStep t).2) := by
  unfold pollStep
  rcases h : t.notices[t.cursor]? with _ | n <;> simp [h, eraseT]

theorem corruptStep_eraseT (t : St (TKey Sec)) (pid : PartyId) :
    corruptStep (eraseT t) pid = eraseT (corruptStep t pid) := rfl

theorem addSession_eraseT (t : St (TKey Sec)) (x : Inst) (peer : PartyId) (role : Role) :
    addSession (eraseT t) x peer role = eraseT (addSession t x peer role) := by
  unfold addSession eraseT
  by_cases h : (t.recs x).isSome = true
  · simp [h]
  · have h' : ¬ (Option.map eraseRec (t.recs x)).isSome = true := by simpa using h
    simp only [h, h', Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext y
    by_cases hy : y = x <;> simp [Function.update, hy, eraseRec]

@[simp] theorem eraseSt_recs (s : KRSt W Tr VK SK Sec) (x : Inst) :
    (eraseSt s).st.recs x = (s.st.recs x).map eraseRec := rfl
@[simp] theorem eraseSt_corrupt (s : KRSt W Tr VK SK Sec) : (eraseSt s).st.corrupt = s.st.corrupt :=
  rfl
@[simp] theorem eraseSt_notices (s : KRSt W Tr VK SK Sec) : (eraseSt s).st.notices = s.st.notices :=
  rfl
@[simp] theorem eraseSt_cursor (s : KRSt W Tr VK SK Sec) : (eraseSt s).st.cursor = s.st.cursor :=
  rfl
@[simp] theorem eraseSt_lt (s : KRSt W Tr VK SK Sec) : (eraseSt s).lt = s.lt := rfl
@[simp] theorem eraseSt_eph (s : KRSt W Tr VK SK Sec) : (eraseSt s).eph = s.eph := rfl
@[simp] theorem eraseSt_srv (s : KRSt W Tr VK SK Sec) : (eraseSt s).srv = s.srv := rfl
@[simp] theorem eraseSt_log (s : KRSt W Tr VK SK Sec) : (eraseSt s).log = s.log := rfl
@[simp] theorem eraseSt_cnt (s : KRSt W Tr VK SK Sec) : (eraseSt s).cnt = s.cnt := rfl
@[simp] theorem eraseSt_done (s : KRSt W Tr VK SK Sec) : (eraseSt s).done = s.done := rfl

theorem eraseSt_idem (s : KRSt W Tr VK SK Sec) : eraseSt (eraseSt s) = eraseSt s := by
  simp only [eraseSt, eraseT, KRSt.mk.injEq, St.mk.injEq, and_true, true_and]
  funext x
  cases s.st.recs x <;> rfl

theorem keyOf_erase (s : KRSt W Tr VK SK Sec) (x : Inst) :
    keyOf (eraseSt s).st x = keyOf s.st x := by
  unfold FAKE.keyOf
  rw [eraseSt_recs]
  cases s.st.recs x <;> rfl

theorem kPending_erase (s : KRSt W Tr VK SK Sec) (pid : PartyId) :
    kPending (eraseSt s) pid = kPending s pid := by
  unfold kPending
  simp only [eraseSt_recs, eraseSt_notices, keyOf_erase]
  congr 1
  funext n
  cases s.st.recs (n.sid, n.pid) <;> rfl

theorem kHon_erase (s : KRSt W Tr VK SK Sec) (h : HEv) :
    kHon (eraseSt s) h = ((kHon s h).1, eraseSt (kHon s h).2) := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon, eraseSt_recs]
    by_cases hc : (s.st.recs (sid, pid)).isNone = true
    · simp [hc, eraseSt, addSession_eraseT]
    · simp [hc]
  | getKey sid pid => simp [kHon, keyOf_erase]

theorem kSetKey_erase (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr)
    (t : Tr) : kSetKey (eraseSt s) x k h t = eraseSt (kSetKey s x k h t) := by
  cases hx : s.st.recs x with
  | none =>
    have h2 : (eraseT s.st).recs x = none := by simp [eraseT, hx]
    simp [kSetKey, eraseSt, h2, hx]
  | some r =>
    have h1 : (eraseSt s).st.recs x = some (eraseRec r) := by simp [hx]
    simp only [kSetKey, h1, hx, setRec]
    simp only [eraseSt, eraseT, KRSt.mk.injEq, St.mk.injEq, and_true, true_and]
    funext y
    by_cases hy : y = x
    · subst hy
      simp [Function.update, hx, eraseRec]
    · simp [Function.update, hy]

section Handlers

variable {Hs : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem ltProg_erase {β : Type} (s : KRSt W Tr VK SK Sec) (q : PartyId)
    (k k' : VK × SK → KRSt W Tr VK SK Sec →
      HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β))
    (h : ∀ l s₁, k l (eraseSt s₁) = (k' l s₁).bind fun r => .ret (eraseSt r.1, r.2)) :
    ltProg (eraseSt s) q k = (ltProg s q k').bind fun r => .ret (eraseSt r.1, r.2) := by
  unfold ltProg
  rw [eraseSt_lt]
  rcases hl : s.lt q with _ | l
  · simp only [HProg.bind_keygen]
    congr 1
    funext l
    exact h l { s with lt := Function.update s.lt q (some l) }
  · exact h l s

theorem kHello_erase (s : KRSt W Tr VK SK Sec) (x : Inst) :
    kHello (Hs := Hs) (Sig := Sig) (eraseSt s) x =
      (kHello (Hs := Hs) (Sig := Sig) s x).bind fun r => .ret (eraseSt r.1, r.2) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · simp [hr]
  · simp only [eraseSt_recs, hr, Option.map_some, eraseRec]
    split_ifs
    · rcases he : s.eph x with _ | e
      · simp only [eraseSt_eph, he, askShare_bind]
        congr 1
      · simp only [eraseSt_eph, he]
        rfl
    · rfl

theorem kSrvFin_erase (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    kSrvFin (Hs := Hs) A a0 (eraseSt s) x cfin =
      (kSrvFin (Hs := Hs) A a0 s x cfin).bind fun r => .ret (eraseSt r.1, r.2) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · simp [hr]
  · simp only [eraseSt_recs, hr, Option.map_some, eraseRec, eraseSt_srv]
    rcases hs : s.srv x with _ | q
    · simp [hs]
    · simp only [hs]
      split_ifs
      · simp only [appKeys_bind, HProg.bind_ret_left, kSetKey_erase]
      · rfl

theorem kSrvRecv_erase (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    kSrvRecv (Hs := Hs) A a0 (eraseSt s) x X =
      (kSrvRecv (Hs := Hs) A a0 s x X).bind fun r => .ret (eraseSt r.1, r.2) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · simp [hr]
  · simp only [eraseSt_recs, hr, Option.map_some, eraseRec, eraseSt_srv]
    by_cases hg : r.role = .responder ∧ r.key.isNone = true ∧ (s.srv x).isNone = true
    · simp only [hg, and_self, ↓reduceIte]
      refine ltProg_erase _ _ _ _ fun l s₁ => ?_
      simp only [askShare_bind, HProg.bind_sign, hsSecrets_bind, HProg.bind_fin,
        HProg.bind_ret_left]
      rfl
    · simp only [hg, ↓reduceIte]
      rfl

theorem kCliRecv_erase (f : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig)
    (sf : Sec) :
    kCliRecv (Hs := Hs) A a0 f (eraseSt s) x Y sg sf =
      (kCliRecv (Hs := Hs) A a0 f s x Y sg sf).bind fun r => .ret (eraseSt r.1, r.2) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · simp [hr]
  · rcases he : s.eph x with _ | pe
    · simp [hr, he]
    · simp only [eraseSt_recs, eraseSt_eph, hr, he, Option.map_some, eraseRec]
      by_cases hg : r.role = .initiator ∧ r.key.isNone = true
      · simp only [hg, and_self, ↓reduceIte]
        refine ltProg_erase _ _ _ _ fun l s₁ => ?_
        simp only [hsSecrets_bind, HProg.bind_fin, HProg.bind_ret_left, appKeys_bind, bind_ite,
          kSetKey_erase]
        rfl
      · simp only [hg, ↓reduceIte]
        rfl

theorem kAdv_erase (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    kAdv (Hs := Hs) A a0 f (eraseSt s) e =
      (kAdv (Hs := Hs) A a0 f s e).bind fun r => .ret (eraseSt r.1, r.2) := by
  cases e with
  | idle => rfl
  | poll =>
    simp only [kAdv, HProg.bind_ret_left, eraseSt, pollStep_eraseT]
  | kdf z => rfl
  | pub q =>
    simp only [kAdv]
    exact ltProg_erase _ _ _ _ fun l s₁ => rfl
  | corrupt q =>
    simp only [kAdv, kPending_erase]
    by_cases hP : kPending s q = true
    · simp only [hP, ↓reduceIte]
      rfl
    · simp only [hP, Bool.false_eq_true, ↓reduceIte]
      apply ltProg_erase
      intro l s₁
      rfl
  | hello sid pid => exact kHello_erase (Hs := Hs) (Sig := Sig) s (sid, pid)
  | srvRecv sid pid X => exact kSrvRecv_erase A a0 s (sid, pid) X
  | cliRecv sid pid Y sg sf => exact kCliRecv_erase A a0 f s (sid, pid) Y sg sf
  | srvFin sid pid cfin => exact kSrvFin_erase A a0 s (sid, pid) cfin

/-- **Naturality of the step in the status of the sessions.** The program of an activation from
the state with every status set to `fresh` is the program from the state, with the result state
erased; no handler reads a status. -/
theorem hsStep_erase (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) :
    hsStep (Hs := Hs) A a0 f (eraseSt s) e =
      (hsStep (Hs := Hs) A a0 f s e).bind fun r => .ret (eraseSt r.1, r.2) := by
  rcases e with h | e
  · simp only [hsStep, kHon_erase, HProg.bind_ret_left]
  · simp only [hsStep]
    rw [kAdv_erase A a0 f s e, HProg.bind_assoc, HProg.bind_assoc]
    simp only [HProg.bind_ret_left]

end Handlers

section Runs

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The run of a program with its result state erased is the erased run of the program. -/
theorem run_toAdv_erase {β S : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β)) (g : S) :
    OracleAdv.run O ((P.bind fun r => .ret (eraseSt r.1, r.2)).toAdv A) g =
      (OracleAdv.run O (P.toAdv A) g).map fun x => ((eraseSt x.1.1, x.1.2), x.2) := by
  rw [toAdv_bind, OracleAdv.run_bind]
  simp only [HProg.toAdv, OracleAdv.run_ret]
  rfl

/-- **The oracle of the filtered handshake commutes with erasing the statuses**: a step from
the erased state is the erased step. -/
theorem Ost_erase (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TOEv W Tr Sig Sec) :
    Ost A π f key (eraseSt σ.1, σ.2) e =
      (Ost A π f key σ e).map fun x => (x.1, (eraseSt x.2.1, x.2.2)) := by
  unfold Ost
  rw [hsStep_erase, run_toAdv_erase, PMF.map_comp, PMF.map_comp]
  rfl

/-- **A step of the copy of the simulator commutes with erasing the statuses.** -/
theorem runKS_erase {β : Type} (g : KGSt π)
    (P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β)) :
    runKS π g ((P.bind fun r => .ret (eraseSt r.1, r.2)).toAdv A) =
      (runKS π g (P.toAdv A)).map fun x => ((eraseSt x.1.1, x.1.2), x.2) := by
  unfold runKS
  rcases g with ⟨_ | k, g⟩
  · simp only [run_toAdv_erase, PMF.map_bind, PMF.map_comp]
    rfl
  · simp only [run_toAdv_erase, PMF.map_comp]
    rfl

end Runs

end Erase

section Prod

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A change of the status of the record of a session does not change the erased state. -/
theorem eraseT_setRec_status (t : St (TKey Sec)) (x : Inst) (r : Rec (TKey Sec)) (s : Status)
    (hr : t.recs x = some r) :
    eraseT (setRec t x { r with status := s }) = eraseT t := by
  unfold eraseT setRec
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy
    simp [Function.update, hr, eraseRec]
  · simp [Function.update, hy]

/-- **The impersonation of the functionality writes only a status.** -/
theorem eraseT_impStepOf (imp : Rec (TKey Sec) → Bool) (t : St (TKey Sec)) (x : Inst) :
    eraseT (impStepOf imp t x) = eraseT t := by
  unfold impStepOf
  rcases hr : t.recs x with _ | r
  · simp
  · by_cases h1 : imp r = true
    · simp only [h1, ↓reduceIte, impStep, hr]
      split_ifs
      · exact eraseT_setRec_status t x r _ hr
      · rfl
    · simp [h1]

/-- The joint state of the handshake and the key-schedule game of the copy. -/
abbrev CSt (VK SK : Type) (π : Par (ℕ × W) Unit W W Tr Hs Sec) : Type :=
  KRSt W Tr VK SK Sec × (ksCopy π).State

/-- The state of the handshake and the key-schedule game of a state of the simulated world, with
the statuses erased. -/
def projW (x : KSimSt π VK SK Sig × St (TKey Sec)) : CSt VK SK π :=
  (eraseSt x.1.1, x.1.2.1.2)

/-- The distribution of the answer and of the erased joint state after one activation of the
simulated world, from the state with the copy of the key-schedule game at `key`. -/
noncomputable def margW (e : TOEv W Tr Sig Sec) (key : (ksCopy π).Key)
    (s : KRSt W Tr VK SK Sec) (g : (ksCopy π).State) (t : St (TKey Sec)) :
    PMF (TOOut W VK SK Sig Sec × CSt VK SK π) :=
  (simOrc A π ((s, (some key, g), none), t) e).map fun x => (x.1, projW π x.2)
/-- The oracle of the handshake over the key-schedule game of the copy with the key `key`. -/
noncomputable def OstC (f : Bool) (key : (ksCopy π).Key) (σ : CSt VK SK π)
    (e : TOEv W Tr Sig Sec) : PMF (TOOut W VK SK Sig Sec × CSt VK SK π) :=
  (OracleAdv.run ((ksCopy π).oracle key)
    ((hsStep (Hs := Hs) A π.F.a0 f σ.1 e).toAdv A) σ.2).map fun x => (x.1.2, (x.1.1, x.2))

/-- A step of the handshake over the copy on the adversary port. -/
theorem OstC_inr (f : Bool) (key : (ksCopy π).Key) (σ : CSt VK SK π)
    (e : TEv W Tr Sig Sec) :
    OstC A π f key σ (.inr e) =
      (OracleAdv.run ((ksCopy π).oracle key)
        ((kAdv (Hs := Hs) A π.F.a0 f σ.1 e).toAdv A) σ.2).map fun x =>
          (.inr x.1.2, (x.1.1, x.2)) := by
  unfold OstC
  simp only [hsStep]
  rw [toAdv_bind, OracleAdv.run_bind]
  simp only [HProg.toAdv, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

theorem OstC_inr_erase (f : Bool) (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (e : TEv W Tr Sig Sec) :
    OstC A π f key (eraseSt s, g) (.inr e) =
      (OracleAdv.run ((ksCopy π).oracle key)
        ((kAdv (Hs := Hs) A π.F.a0 f s e).toAdv A) g).map fun x =>
          (.inr x.1.2, (eraseSt x.1.1, x.2)) := by
  rw [OstC_inr]
  simp only [kAdv_erase, run_toAdv_erase, PMF.map_comp]
  rfl

/-- A step of the handshake over the copy on the honest port. -/
theorem OstC_inl (f : Bool) (key : (ksCopy π).Key) (σ : CSt VK SK π) (h : HEv) :
    OstC A π f key σ (.inl h) = PMF.pure (Sum.inl (kHon σ.1 h).1, ((kHon σ.1 h).2, σ.2)) := by
  unfold OstC
  simp only [hsStep, HProg.toAdv, OracleAdv.run_ret, PMF.pure_map]


theorem Ost_inr (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (e : TEv W Tr Sig Sec) :
    Ost A π f key σ (.inr e) =
      (OracleAdv.run ((gksIdeal (tlsInst π)).oracle key)
        ((kAdv (Hs := Hs) A π.F.a0 f σ.1 e).toAdv A) σ.2).map fun x =>
          (.inr x.1.2, (x.1.1, x.2)) := by
  unfold Ost
  simp only [hsStep]
  rw [toAdv_bind, OracleAdv.run_bind]
  simp only [HProg.toAdv, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

/-- **A step of the simulated world on the adversary port, from its core.** If the start of the
simulator is the image of the run of an oracle program on the copy of the key-schedule game
under a map `F` that keeps the copy, the erased handshake state and the adversary output (as the
output of the call to the functionality, or as the stored output), then the answer and the erased
state are those of the run. -/
theorem margW_of_core (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (t : St (TKey Sec)) (e : TEv W Tr Sig Sec)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec)
      (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec))
    (F : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × KGSt π →
      KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
    (h : simCoreKS A π (s, (some key, g), none) (.inr e) = (runKS π (some key, g) P).map F)
    (hF : ∀ p, eraseSt (F p).1.1 = eraseSt p.1.1 ∧ (F p).1.2.1 = p.2 ∧
      (∀ q, (F p).2 = .inr q → q = p.1.2) ∧
      (∀ ev, (F p).2 = .inl ev → (F p).1.2.2 = some p.1.2)) :
    margW A π (.inr e) key s g t =
      (OracleAdv.run ((ksCopy π).oracle key) P g).map fun x =>
        (.inr x.1.2, (eraseSt x.1.1, x.2)) := by
  unfold margW simOrc simWorldP
  rw [h]
  simp only [runKS, PMF.map_comp, PMF.map_bind, PMF.bind_map, Function.comp_def]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext a
  have H := hF (a.1, some key, a.2)
  rcases hFa : F (a.1, some key, a.2) with ⟨⟨hs', ⟨ko, g'⟩, o'⟩, d⟩
  rw [hFa] at H
  obtain ⟨h1, h2, h3, h4⟩ := H
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  dsimp only at h1 h3 h4
  cases d with
  | inl ev =>
    have ho : o' = some a.1.2 := h4 ev rfl
    subst ho
    simp only [PMF.map_comp, Function.comp_def, simResetKS, fwdOut]
    convert PMF.map_const (PMF.uniformFintype (TKey Sec)) (Sum.inr a.1.2, eraseSt a.1.1, a.2)
      using 2
    funext kf
    simp [Prod.swap, projW, h1]
  | inr q =>
    have hq := h3 q rfl
    subst hq
    simp only [PMF.pure_map, Function.comp_apply, Prod.swap, projW, h1]

theorem Ost_inr_erase (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (s : KRSt W Tr VK SK Sec)
    (g : (gksIdeal (tlsInst π)).State) (e : TEv W Tr Sig Sec) :
    Ost A π f key (eraseSt s, g) (.inr e) =
      (OracleAdv.run ((gksIdeal (tlsInst π)).oracle key)
        ((kAdv (Hs := Hs) A π.F.a0 f s e).toAdv A) g).map fun x =>
          (.inr x.1.2, (eraseSt x.1.1, x.2)) := by
  rw [Ost_inr]
  simp only [kAdv_erase, run_toAdv_erase, PMF.map_comp]
  rfl

theorem simDeliver_fst (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec) :
    (simDeliver s₀ s₁ x o).1.1 = s₁ := by
  unfold simDeliver
  split
  · split_ifs <;> rfl
  · rfl

theorem simDeliver_inr (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o q : TOut W VK SK Sig Sec)
    (h : (simDeliver s₀ s₁ x o).2 = .inr q) : q = o := by
  unfold simDeliver at h
  split at h
  · split_ifs at h <;> simp_all
  · simp_all

theorem simDeliver_inl (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec)
    (ev : FEv (TKey Sec)) (h : (simDeliver s₀ s₁ x o).2 = .inl ev) :
    (simDeliver s₀ s₁ x o).1.2 = some o := by
  unfold simDeliver at h ⊢
  split at h
  · split at h
    · split_ifs at h ⊢ <;> simp_all
    · simp_all
  · simp_all

/-- **The simulated world agrees with the handshake on the adversary port**: from the state with
the copy at `key`, an activation answers as the filtered handshake over the key-schedule game
from the erased state, and leaves the same erased state. -/
theorem margW_inr (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (t : St (TKey Sec)) (e : TEv W Tr Sig Sec) :
    margW A π (.inr e) key s g t = OstC A π true key (eraseSt s, g) (.inr e) := by
  rw [OstC_inr_erase]
  cases e with
  | corrupt pid =>
    by_cases hp : kPending s pid = true
    · refine margW_of_core A π key s g t _ _ (fun p => ((p.1.1, p.2, none), .inr p.1.2))
        ?_ fun p => ⟨rfl, rfl, fun q hq => ?_, fun ev hev => ?_⟩
      · simp [simCoreKS, hp, kAdv, runKS, HProg.toAdv, PMF.pure_map]
      · exact (Sum.inr.inj hq).symm
      · cases hev
    · refine margW_of_core A π key s g t _ _
        (fun p => ((p.1.1, p.2, some p.1.2), .inl (.inr (.corrupt pid))))
        ?_ fun p => ⟨rfl, rfl, fun q hq => ?_, fun ev hev => rfl⟩
      · simp [simCoreKS, hp]
      · cases hq
  | srvRecv sid pid X =>
    refine margW_of_core A π key s g t _ _
      (fun p => if kImpersonated s (sid, pid) X && (p.1.1.srv (sid, pid)).isSome then
        (({ p.1.1 with st := impStepOf srvImp p.1.1.st (sid, pid) }, p.2, some p.1.2),
          .inl (.inr (.impersonate sid pid)))
        else ((p.1.1, p.2, none), .inr p.1.2))
      ?_ fun p => ?_
    · simp only [simCoreKS]
      rfl
    · split_ifs with hc
      · exact ⟨by simp only [eraseSt, eraseT_impStepOf], rfl, fun q hq => (by cases hq),
          fun ev _ => rfl⟩
      · exact ⟨rfl, rfl, fun q hq => (Sum.inr.inj hq).symm, fun ev hev => by cases hev⟩
  | cliRecv sid pid Y sg sf =>
    refine margW_of_core A π key s g t _ _
      (fun p => (((simDeliver s p.1.1 (sid, pid) p.1.2).1.1, p.2,
          (simDeliver s p.1.1 (sid, pid) p.1.2).1.2),
          (simDeliver s p.1.1 (sid, pid) p.1.2).2)) ?_ fun p => ?_
    · simp only [simCoreKS]
      rfl
    · exact ⟨by rw [simDeliver_fst], rfl, fun q hq => simDeliver_inr _ _ _ _ _ hq,
        fun ev hev => simDeliver_inl _ _ _ _ _ hev⟩
  | srvFin sid pid cfin =>
    refine margW_of_core A π key s g t _ _
      (fun p => (((simDeliver s p.1.1 (sid, pid) p.1.2).1.1, p.2,
          (simDeliver s p.1.1 (sid, pid) p.1.2).1.2),
          (simDeliver s p.1.1 (sid, pid) p.1.2).2)) ?_ fun p => ?_
    · simp only [simCoreKS]
      rfl
    · exact ⟨by rw [simDeliver_fst], rfl, fun q hq => simDeliver_inr _ _ _ _ _ hq,
        fun ev hev => simDeliver_inl _ _ _ _ _ hev⟩
  | _ =>
    exact margW_of_core A π key s g t _ _ (fun p => ((p.1.1, p.2, none), .inr p.1.2))
      (by simp only [simCoreKS]) fun p => ⟨rfl, rfl, fun q hq => (Sum.inr.inj hq).symm,
        fun ev hev => by cases hev⟩

/-- A step of the simulated world on the honest port: the answer is that of the functionality,
and the copy takes the step of the handshake. -/
theorem margW_inl (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (t : St (TKey Sec)) (h : HEv) :
    margW A π (.inl h) key s g t =
      PMF.pure (Sum.inl (honStep t h).2, (eraseSt (kHon s h).2, g)) := by
  unfold margW simOrc simWorldP
  simp only [simCoreKS, PMF.pure_bind, PMF.map_comp, Function.comp_def, simResetKS, fwdOut]
  convert PMF.map_const (PMF.uniformFintype (TKey Sec))
    (Sum.inl (honStep t h).2, (eraseSt (kHon s h).2, g)) using 2
  funext kf
  rfl

/-- A step of the handshake on the honest port. -/
theorem Ost_inl (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π) (h : HEv) :
    Ost A π f key σ (.inl h) = PMF.pure (Sum.inl (kHon σ.1 h).1, ((kHon σ.1 h).2, σ.2)) := by
  unfold Ost
  simp only [hsStep, HProg.toAdv, OracleAdv.run_ret, PMF.pure_map]

/-- **The product oracle agrees with the handshake at every event but `getKey`.** -/
theorem margW_eq_Ost (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (t : St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (he : ∀ sid pid, e ≠ .inl (.getKey sid pid)) :
    margW A π e key s g t = OstC A π true key (eraseSt s, g) e := by
  rcases e with h | e
  · cases h with
    | newSession sid pid peer role =>
      rw [margW_inl, OstC_inl, kHon_erase]
      simp only [honStep, kHon]
      split_ifs <;> rfl
    | getKey sid pid => exact absurd rfl (he sid pid)
  · exact margW_inr A π key s g t e

/-- **The honest `getKey`**: the product oracle answers with the key of the functionality, the
handshake with the key of the session; the erased state is the same. -/
theorem margW_getKey (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (t : St (TKey Sec)) (sid : SessionId) (pid : PartyId) :
    margW A π (.inl (.getKey sid pid)) key s g t =
      PMF.pure (Sum.inl (HOut.key (keyOf t (sid, pid))), (eraseSt s, g)) ∧
    OstC A π true key (eraseSt s, g) (.inl (.getKey sid pid)) =
      PMF.pure (Sum.inl (HOut.key (keyOf s.st (sid, pid))), (eraseSt s, g)) := by
  refine ⟨?_, ?_⟩
  · rw [margW_inl]
    simp [honStep, kHon]
  · rw [OstC_inl]
    simp [kHon, keyOf_erase]

/-- **The product oracle** of the handshake and the functionality: the oracle of the simulated
world on the state of the handshake, the copy of the key-schedule game and the state of the
functionality, with the key `key` of the copy given. -/
noncomputable def Oprod (key : (ksCopy π).Key)
    (x : CSt VK SK π × St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    PMF (TOOut W VK SK Sig Sec × (CSt VK SK π × St (TKey Sec))) :=
  (simOrc A π ((x.1.1, (some key, x.1.2), none), x.2) e).map fun y =>
    (y.1, ((y.2.1.1, y.2.1.2.1.2), y.2.2))

/-- **The product oracle forgets to the handshake at every event but `getKey`.** The answer and
the state of the handshake and of the game, with the statuses erased, are those of the filtered
handshake over the ideal key-schedule game from the erased state. -/
theorem Oprod_forget (key : (ksCopy π).Key) (x : CSt VK SK π × St (TKey Sec))
    (e : TOEv W Tr Sig Sec) (he : ∀ sid pid, e ≠ .inl (.getKey sid pid)) :
    (Oprod A π key x e).map (fun y => (y.1, (eraseSt y.2.1.1, y.2.1.2))) =
      OstC A π true key (eraseSt x.1.1, x.1.2) e := by
  rw [← margW_eq_Ost A π key x.1.1 x.1.2 x.2 e he]
  unfold Oprod margW
  rw [PMF.map_comp]
  rfl

/-- **At `getKey` the product oracle answers with the key of the functionality**, the handshake
with the key of the session; the state is unchanged up to the statuses. -/
theorem Oprod_getKey (key : (ksCopy π).Key) (x : CSt VK SK π × St (TKey Sec))
    (sid : SessionId) (pid : PartyId) :
    (Oprod A π key x (.inl (.getKey sid pid))).map (fun y => (y.1, (eraseSt y.2.1.1, y.2.1.2))) =
      PMF.pure (Sum.inl (HOut.key (keyOf x.2 (sid, pid))), (eraseSt x.1.1, x.1.2)) ∧
    OstC A π true key (eraseSt x.1.1, x.1.2) (.inl (.getKey sid pid)) =
      PMF.pure (Sum.inl (HOut.key (keyOf x.1.1.st (sid, pid))), (eraseSt x.1.1, x.1.2)) := by
  refine ⟨?_, (margW_getKey A π key x.1.1 x.1.2 x.2 sid pid).2⟩
  have := (margW_getKey A π key x.1.1 x.1.2 x.2 sid pid).1
  unfold Oprod
  rw [PMF.map_comp]
  exact this

theorem simDeliver_inr_none (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o q : TOut W VK SK Sig Sec)
    (h : (simDeliver s₀ s₁ x o).2 = .inr q) : (simDeliver s₀ s₁ x o).1.2 = none := by
  unfold simDeliver at h ⊢
  split at h
  · split_ifs at h ⊢ <;> simp_all
  · simp_all

theorem runKS_key {α : Type} (key : (ksCopy π).Key) (g : (ksCopy π).State)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) :
    ∀ x ∈ (runKS π (some key, g) P).support, x.2.1 = some key := by
  intro x hx
  simp only [runKS, PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, -, rfl⟩ := hx
  rfl

/-- **The copy keeps its key and the stored output is empty after a decision without a call.** -/
theorem simCoreKS_inv (key : (ksCopy π).Key) (s : KSimSt π VK SK Sig)
    (hs : s.2.1.1 = some key) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A π s e).support, r.1.2.1.1 = some key ∧
      ∀ q, r.2 = Sum.inr q → r.1.2.2 = none := by
  obtain ⟨s0, ⟨ko, g⟩, o⟩ := s
  simp only at hs
  subst hs
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨rfl, fun q hq => by cases hq⟩
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending s0 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨rfl, fun q _ => rfl⟩
      · simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp', rfl⟩ := hr
        exact ⟨runKS_key π key g _ p hp', fun q hq => by cases hq⟩
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      have hk := runKS_key π key g _ p hp'
      by_cases hc : (kImpersonated s0 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨hk, fun q hq => by cases hq⟩
      · simp only [hc, ↓reduceIte]
        exact ⟨hk, fun q _ => rfl⟩
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      exact ⟨runKS_key π key g _ p hp', fun q hq => simDeliver_inr_none _ _ _ _ _ hq⟩
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      exact ⟨runKS_key π key g _ p hp', fun q hq => simDeliver_inr_none _ _ _ _ _ hq⟩
    | _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      exact ⟨runKS_key π key g _ p hp', fun q _ => rfl⟩

/-- **The invariant of the product oracle**: the copy has the key `key` and no stored output. -/
def InvW (key : (ksCopy π).Key) (y : KSimSt π VK SK Sig × St (TKey Sec)) : Prop :=
  y.1.2.1.1 = some key ∧ y.1.2.2 = none

theorem simOrc_inv (key : (ksCopy π).Key) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (hy : InvW π key y) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simOrc A π y e).support, InvW π key z.2 := by
  intro z hz
  simp only [simOrc, simWorldP, PMF.support_map, PMF.support_bind, Set.mem_iUnion,
    Set.mem_image] at hz
  obtain ⟨w, ⟨r, hr, hw⟩, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := simCoreKS_inv A π key y.1 hy.1 e r hr
  rcases r with ⟨r1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hw
    obtain ⟨kf, -, rfl⟩ := hw
    exact ⟨h1, rfl⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨h1, h2 o rfl⟩

/-- **The run of the simulated world is the run of the product oracle.** -/
theorem run_simOrc_Oprod {β : Type} (key : (ksCopy π).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hy : InvW π key y) :
    (OracleAdv.run (simOrc A π) B y).map
        (Prod.map id fun z => ((z.1.1, z.1.2.1.2), z.2)) =
      OracleAdv.run (Oprod A π key) B ((y.1.1, y.1.2.1.2), y.2) := by
  refine OracleAdv.run_map_state_of_inv (simOrc A π) (Oprod A π key)
    (fun z => ((z.1.1, z.1.2.1.2), z.2)) (InvW π key)
    (fun s d hs => simOrc_inv A π key s hs d) (fun s d hs => ?_) B y hy
  obtain ⟨⟨s0, ⟨ko, g⟩, o⟩, t⟩ := s
  obtain ⟨h1, h2⟩ := hs
  simp only at h1 h2
  subst h1 h2
  rfl

/-- **The acceptance probability of the simulated world from the state with the copy at `key`
is that of the run of the product oracle** from the joint initial state. -/
theorem run_simOrc_Oprod_fst {β : Type} (key : (ksCopy π).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    (OracleAdv.run (simOrc A π) B (putW π key (simInitW A π))).map Prod.fst =
      (OracleAdv.run (Oprod A π key) B ((kInit, (ksCopy π).init), initSt)).map
        Prod.fst := by
  have h := run_simOrc_Oprod A π key B (putW π key (simInitW A π)) ⟨rfl, rfl⟩
  have h2 := congrArg (PMF.map Prod.fst) h
  simp only [PMF.map_comp, Function.comp_def, Prod.map] at h2
  exact h2

end Prod

section Closed

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The average over the key of the ideal key-schedule game and the key of the copy of the
distance of the two runs, the bound of `simGapKS_le_keys`. -/
noncomputable def keyGapKS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  ∑' key : (gksIdeal (tlsInst π)).Key, (gksIdeal (tlsInst π)).keyDist key *
    ∑' key' : (ksCopy π).Key, (ksCopy π).keyDist key' *
      absDiff ((OracleAdv.run (Ost A π true key) (OProt.oracle.reduction Z)
          (kInit, (gksIdeal (tlsInst π)).init)).map Prod.fst true)
        ((OracleAdv.run (simOrc A π) (OProt.oracle.reduction Z)
          (putW π key' (simInitW A π))).map Prod.fst true)

/-- **The filtered handshake over the key-schedule functionality realizes `F_AKEImp … srvImp`
behind `tlsSimKS` at any bound of the distance `simGapKS`.** -/
theorem tlsKS_filt_realizesSim_of_gap
    (G : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℝ≥0∞)
    (hG : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ G ζ Z) :
    RealizesSim (tlsFiltKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π) G :=
  fun ζ Z => (tlsKS_filt_realizesSim_oracleGame A π ζ Z).trans (hG ζ Z)

/-- **The handshake over the key-schedule functionality realizes `F_AKEImp … srvImp` behind
`tlsSimKS` at any bound of `simGapKS`**: the bound is `sigGapKS` plus the bound of the
distance. -/
theorem tlsKS_ideal_realizesSim_of_gap
    (G : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℝ≥0∞)
    (hG : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ G ζ Z) :
    RealizesSim (tlsIdealKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π) (fun ζ Z => sigGapKS A π Z + G ζ Z) :=
  Realizes.trans (tlsKS_ideal_realizes_filt A π) (tlsKS_filt_realizesSim_of_gap A π G hG)

/-- **The composite of the square at any bound of `simGapKS`.** -/
theorem tlsKS_realizesSim_of_gap
    (G : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℝ≥0∞)
    (hG : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ G ζ Z) :
    RealizesSim (tlsRealKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π)
      (fun ζ Z => ksBound (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) +
        (sigGapKS A π Z + G ζ Z)) :=
  Realizes.trans (tlsKS_realizes_ideal A π) (tlsKS_ideal_realizesSim_of_gap A π G hG)

/-- **The premise `hGap` from the per-key distances**: the distance `simGapKS` is at most
`keyGapKS`, so a bound of the per-key average by `tlsKSVertBound` is the premise of the three
closed forms of the square. -/
theorem hGap_of_keyGap {Sc : Type} [Fintype Sc]
    (h : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      keyGapKS A π Z ≤ tlsKSVertBound A π Sc Z) :
    ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ tlsKSVertBound A π Sc Z :=
  fun ζ Z => (simGapKS_le_keys A π Z).trans (h ζ Z)

end Closed

section HitId

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The hit predicate of the vertical bound is the hit predicate of the package of the output
keys** at the instance `tlsInst π`. -/
theorem hitBadKS_eq_hitBadI : hitBadKS π = hitBadI (tlsInst π) := by
  funext s d
  obtain ⟨⟨i, hi⟩, q⟩ := d
  rcases i with _ | n <;> rcases q with _ | _ | ⟨h, _ | _, k⟩ <;> try rfl
  all_goals cases ‹Bool›
  all_goals simp only [hitBadKS, hitBadI]

/-- The package of the output keys with the flag of `hitBadKS` is the one with the flag of
`hitBadI`. -/
theorem outPkgHitKS_eq : outPkgHitKS π = outPkgHit (tlsInst π) := by
  unfold outPkgHitKS outPkgHit
  rw [hitBadKS_eq_hitBadI]

/-- **The hit event of the vertical bound is the hit probability of the reduction of the
environment against the handshake**, as `hitProbI` of the key-schedule game of `tlsInst π`. -/
theorem hitKS_eq_hitProbI {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    hitKS A π Z = hitProbI (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z) := by
  unfold hitKS hitProbI outPkgHitKS outPkgHit
  rw [hitBadKS_eq_hitBadI]

/-- The four application-key names are distinct. -/
theorem appKeyNames_nodup : appKeyNames.Nodup := by
  decide

/-- **The application-key names are output names of `tlsInst π`** when the parameters
declare the six output names of the handshake. -/
theorem tlsInst_out_appKeyNames
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true) :
    ∀ a ∈ appKeyNames, (tlsInst π).G.out a = true := fun a ha =>
  hO a (by simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢; tauto)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- The honesty set of a chain of hops only grows. -/
theorem seqOf_I_mono' {N L : Type} [DecidableEq N] (G : KDGraph N L) (hs : List (Hop N))
    (g₀ : Cfg N) (n : N) (i j : ℕ) (hij : i ≤ j) (h : (seqOf G hs g₀ i).I n = true) :
    (seqOf G hs g₀ j).I n = true := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    simp only [seqOf]
    cases hx : hs[j]? with
    | none => exact ih
    | some x => cases x <;> simp_all [Hop.apply, Cfg.pat, Cfg.srcI, Cfg.idl]

/-- **The application-key names are idealised in the last configuration** of `tlsInst π`: the
expand step of the master secret `AS` idealises its four children. -/
theorem tlsInst_cfgIdeal_I_appKeyNames : ∀ a ∈ appKeyNames, (cfgIdeal (tlsInst π)).I a = true := by
  intro a ha
  have hmem : Hop.prf .AS ∈ secondHops (tlsInst π) := by
    simp only [secondHops, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map]
    refine Or.inl (Or.inr ⟨.AS, ?_, ?_⟩)
    · simp [tlsInst]
    · simp
  obtain ⟨i, hx⟩ := List.mem_iff_getElem?.1 hmem
  have hlt : i < (secondHops (tlsInst π)).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hx
    exact absurd hx (by simp)
  have hc : (tlsInst π).G.chld .AS a = true := by
    simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp [KDGraph.chld, KDGraph.keyParent, tlsInst, tlsGraph, tlsKind]
  have h1 : (seqOf (tlsInst π).G (secondHops (tlsInst π)) (cfgResalt (tlsInst π)) (i + 1)).I a
      = true := by
    simp only [seqOf, hx, Option.elim, Hop.apply, Cfg.idl, hc, Bool.or_true]
  exact seqOf_I_mono' _ _ _ a _ _ hlt h1

/-- **The key-schedule hybrid at the four application keys**: the distance of `gksIdeal` and the
game with the four names split, for the reduction of an environment against `hsKS`, is at most
the hit probability plus `8 * (rounds + 1) ^ 2 * collProb`. -/
theorem hsKS_advantage_gksIdeal_split_appKeys {ζ : Type}
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true) (filt : Bool)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    KeyedGame.advantage (gksIdeal (tlsInst π)) (gksSplit (tlsInst π) appKeyNames)
        ((hsKS (Hs := Hs) A π.F.a0 filt).reduction Z) ≤
      hitProbI (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 filt).reduction Z) +
        8 * ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb π.u id := by
  refine (hsKS_advantage_gksIdeal_split_le A π.F.a0 (tlsInst π) filt Z appKeyNames
    appKeyNames_nodup (tlsInst_out_appKeyNames π hO)
    (tlsInst_cfgIdeal_I_appKeyNames π)).trans (le_of_eq ?_)
  simp only [appKeyNames, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hu : (tlsInst π).u = π.u := rfl
  rw [hu]
  ring

/-- **The gap is zero when the environment runs no rounds.** The reduction of `Z` against the
oracle protocol asks no query, so both runs give the output of the distinguisher on the initial
state of `Z`. -/
theorem keyGapKS_rounds_zero {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) (h : Z.input.rounds = 0) :
    keyGapKS A π Z = 0 := by
  have hb : ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z
      ).IsQueryBound 0 := by
    have := OProt.isQueryBound_oracle_reduction (Q := TOEv W Tr Sig Sec)
      (A := TOOut W VK SK Sig Sec) Z
    rwa [h] at this
  unfold keyGapKS
  refine tsum_eq_zero_iff.2 fun key => ?_
  refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.2 fun key' => ?_)
  have e := OracleAdv.run_map_fst_of_isQueryBound_zero (Ost A π true key) (simOrc A π) hb
    (kInit, (gksIdeal (tlsInst π)).init) (putW π key' (simInitW A π))
  rw [e, absDiff_self, mul_zero]

/-- **The distance `simGapKS` is zero when the environment runs no rounds.** -/
theorem simGapKS_rounds_zero {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) (h : Z.input.rounds = 0) :
    simGapKS A π Z = 0 :=
  le_antisymm ((simGapKS_le_keys A π Z).trans (keyGapKS_rounds_zero A π Z h).le) bot_le

end HitId

section SimProt

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The decision of the simulator as a program over the key schedule.** The case split of
`simCoreKS`, with the run of each handler of the handshake against the private copy of the
key-schedule game replaced by the program of the handler: the copy is the oracle of the program,
not a component of the state. The result is the next state of the handshake copy with the stored
adversary output, and the call of the functionality or the adversary output. -/
noncomputable def simCoreProg (s : KRSt W Tr VK SK Sec) :
    TOEv W Tr Sig Sec →
      OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec)
        ((KRSt W Tr VK SK Sec × Option (TOut W VK SK Sig Sec)) ×
          (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
  | .inl h => .ret (((kHon s h).2, none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if kPending s pid then .ret ((s, none), .inr .ack) else
        ((kAdv A a0 true s (.corrupt pid)).toAdv A).bind fun p =>
          .ret ((p.1, some p.2), .inl (.inr (.corrupt pid)))
  | .inr (.srvRecv sid pid X) =>
      ((kSrvRecv A a0 s (sid, pid) X).toAdv A).bind fun p =>
        .ret (if kImpersonated s (sid, pid) X && (p.1.srv (sid, pid)).isSome then
          (({ p.1 with st := impStepOf srvImp p.1.st (sid, pid) }, some p.2),
            .inl (.inr (.impersonate sid pid)))
        else ((p.1, none), .inr p.2))
  | .inr (.cliRecv sid pid Y sg sf) =>
      ((kCliRecv A a0 true s (sid, pid) Y sg sf).toAdv A).bind fun p =>
        .ret (simDeliver s p.1 (sid, pid) p.2)
  | .inr (.srvFin sid pid cfin) =>
      ((kSrvFin A a0 s (sid, pid) cfin).toAdv A).bind fun p =>
        .ret (simDeliver s p.1 (sid, pid) p.2)
  | .inr e => ((kAdv A a0 true s e).toAdv A).bind fun p => .ret ((p.1, none), .inr p.2)

/-- **The simulated world as a protocol over the key-schedule interface.** The state is the
state of the handshake copy and the state of the functionality. An activation runs the decision
of the simulator as an oracle program and, when it calls the functionality, a step of the
functionality with a fresh uniform key, which is answered to the simulator. -/
noncomputable def simWorldProt :
    OProt (KRSt W Tr VK SK Sec × St (TKey Sec)) (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)
      (KQ W Tr Hs Sec) (KA W Tr Hs Sec) where
  init := (kInit, initSt)
  step t e := (simCoreProg A a0 t.1 e).bind fun r =>
    match r.2 with
    | .inl g => .rand (PMF.uniformFintype (TKey Sec)) fun kf =>
        .ret ((r.1.1, (fStepDI srvImp t.2 g kf).1),
          fwdOut .ack r.1.2 (fStepDI srvImp t.2 g kf).2)
    | .inr o => .ret ((r.1.1, t.2), .inr o)

/-- **The decision of the simulator is the run of its program against the copy.** -/
theorem simCoreKS_eq_run (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (o : Option (TOut W VK SK Sig Sec))
    (e : TOEv W Tr Sig Sec) :
    simCoreKS A π (s, (some key, g), o) e =
      (OracleAdv.run ((ksCopy π).oracle key) (simCoreProg A π.F.a0 s e) g).map
        fun x => ((x.1.1.1, (some key, x.2), x.1.1.2), x.1.2) := by
  rcases e with h | e
  · simp [simCoreKS, simCoreProg, PMF.pure_map]
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending s pid = true
      · simp [simCoreKS, simCoreProg, hp, PMF.pure_map]
      · simp [simCoreKS, simCoreProg, hp, runKS, OracleAdv.run_bind, PMF.map_comp,
          Function.comp_def] <;>
        (rw [PMF.map_bind]; simp only [PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm)
    | srvRecv sid pid X =>
      simp [simCoreKS, simCoreProg, runKS, OracleAdv.run_bind, PMF.map_comp, Function.comp_def] <;>
        (rw [PMF.map_bind]; simp only [PMF.pure_map]; rw [← PMF.bind_pure_comp]; congr 1
         funext x; simp only [Function.comp_apply]; split_ifs <;> rfl)
    | cliRecv sid pid Y sg sf =>
      simp [simCoreKS, simCoreProg, runKS, OracleAdv.run_bind, PMF.map_comp, Function.comp_def] <;>
        (rw [PMF.map_bind]; simp only [PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm)
    | srvFin sid pid cfin =>
      simp [simCoreKS, simCoreProg, runKS, OracleAdv.run_bind, PMF.map_comp, Function.comp_def] <;>
        (rw [PMF.map_bind]; simp only [PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm)
    | _ =>
      simp [simCoreKS, simCoreProg, runKS, OracleAdv.run_bind, PMF.map_comp, Function.comp_def] <;>
        (rw [PMF.map_bind]; simp only [PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm)

/-- **A step of the product oracle is the run of the protocol `simWorldProt` against the copy.**
The state of the product is the state of the handshake and of the copy, and the state of the
functionality; the state of the protocol is the state of the handshake and of the functionality. -/
theorem Oprod_eq_run (key : (ksCopy π).Key) (s : KRSt W Tr VK SK Sec)
    (g : (ksCopy π).State) (t : St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    Oprod A π key ((s, g), t) e =
      (OracleAdv.run ((ksCopy π).oracle key)
        ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).step (s, t) e) g).map
        fun y => (y.1.2, ((y.1.1.1, y.2), y.1.1.2)) := by
  unfold Oprod simOrc simWorldP
  rw [simCoreKS_eq_run A π key s g none e]
  simp only [simWorldProt, OracleAdv.run_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  congr 1
  funext x
  rcases hx : x.1.2 with g' | o
  · simp [OracleAdv.run_rand, PMF.map_comp, Function.comp_def] <;>
      (rw [PMF.map_bind]; simp only [PMF.pure_map]; exact (PMF.bind_pure_comp _ _).symm)
  · simp [PMF.pure_map]

/-- **The oracle of the game of the simulated world through the protocol `simWorldProt`** is the
product oracle, up to the grouping of the state. -/
theorem Oprod_over_oracle (key : (ksCopy π).Key) (x : CSt VK SK π × St (TKey Sec))
    (e : TOEv W Tr Sig Sec) :
    (Oprod A π key x e).map (Prod.map id fun x => ((x.1.1, x.2), x.1.2)) =
      ((ksCopy π).over (simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A
        π.F.a0)).oracle key ((x.1.1, x.2), x.1.2) e := by
  obtain ⟨⟨s, g⟩, t⟩ := x
  rw [Oprod_eq_run]
  simp only [KeyedGame.over, OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind,
    OracleAdv.run_ret, PMF.map_comp, PMF.map_bind, PMF.pure_map, Function.comp_def]
  rfl

/-- **The simulated game is the key-schedule game seen through the protocol `simWorldProt`**: the
acceptance probabilities are those of the oracle game of the simulator running with the
functionality and of `gksIdeal` over the protocol. -/
theorem accept_simGameKS_over (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (simGameKS A π).accept B =
      ((ksCopy π).over (simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A
        π.F.a0)).accept B := by
  rw [accept_simGameKS]
  unfold KeyedGame.accept
  refine congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _) (funext fun key => ?_))
  rw [run_simOrc_Oprod_fst]
  have h := OracleAdv.run_map_state (Oprod A π key)
    (((ksCopy π).over (simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A
      π.F.a0)).oracle key) (fun x => ((x.1.1, x.2), x.1.2))
    (fun x e => Oprod_over_oracle A π key x e) B ((kInit, (ksCopy π).init), initSt)
  have h2 := congrArg (PMF.map Prod.fst) h
  simp only [PMF.map_comp, Function.comp_def, Prod.map] at h2
  exact h2

/-- **The distance `simGapKS` is the distance of two adversaries of one game**: the acceptance
probability of `gksIdeal` against the reduction of `Z` through the handshake, and of the
copy `ksCopy π` against its reduction through the simulated world. -/
theorem simGapKS_eq_absDiff {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    simGapKS A π Z =
      absDiff ((gksIdeal (tlsInst π)).accept ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z))
        ((ksCopy π).accept
          ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z)) := by
  unfold simGapKS
  rw [accept_simGameKS_over, KeyedGame.accept_over, simRed_oracle_reduction]

end SimProt

section SimCost

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec) (a : KSName)

/-- **A decision of the simulated world makes at most one registration at `a`**, in the charge
`regW a`: the programs of the handlers are those of the handshake. -/
theorem simCoreProg_isQueryBoundBy (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec) :
    (simCoreProg (Hs := Hs) (Sig := Sig) A a0 s e).IsQueryBoundBy (regW a) 1 := by
  have h1 := hsC_add_appC_le a
  rcases e with h | e
  · trivial
  · cases e with
    | corrupt pid =>
      simp only [simCoreProg]
      split
      · trivial
      · refine OracleAdv.IsQueryBoundBy.mono (a := hsC a + appC a + 0) ?_ (by omega)
        exact OracleAdv.isQueryBoundBy_bind (kAdv_isQueryBoundBy (Hs := Hs) A a0 a true s
          (.corrupt pid)) fun _ => trivial
    | srvRecv sid pid X =>
      refine OracleAdv.IsQueryBoundBy.mono (a := hsC a + 0) ?_ (by omega)
      exact OracleAdv.isQueryBoundBy_bind (kSrvRecv_isQueryBoundBy (Hs := Hs) A a0 a s
        (sid, pid) X) fun _ => trivial
    | cliRecv sid pid Y sg sf =>
      refine OracleAdv.IsQueryBoundBy.mono (a := hsC a + appC a + 0) ?_ (by omega)
      exact OracleAdv.isQueryBoundBy_bind (kCliRecv_isQueryBoundBy (Hs := Hs) A a0 a true s
        (sid, pid) Y sg sf) fun _ => trivial
    | srvFin sid pid cfin =>
      refine OracleAdv.IsQueryBoundBy.mono (a := appC a + 0) ?_ (by omega)
      exact OracleAdv.isQueryBoundBy_bind (kSrvFin_isQueryBoundBy (Hs := Hs) A a0 a s
        (sid, pid) cfin) fun _ => trivial
    | _ =>
      refine OracleAdv.IsQueryBoundBy.mono (a := hsC a + appC a + 0) ?_ (by omega)
      exact OracleAdv.isQueryBoundBy_bind (kAdv_isQueryBoundBy (Hs := Hs) A a0 a true s _)
        fun _ => trivial

/-- **An activation of the simulated world makes at most one registration at `a`.** -/
theorem simWorldProt_step_isQueryBoundBy (t : KRSt W Tr VK SK Sec × St (TKey Sec))
    (e : TOEv W Tr Sig Sec) :
    ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A a0).step t e
      ).IsQueryBoundBy (regW a) 1 := by
  refine OracleAdv.IsQueryBoundBy.mono (a := 1 + 0) ?_ (by omega)
  refine OracleAdv.isQueryBoundBy_bind (simCoreProg_isQueryBoundBy A a0 a t.1 e) fun r => ?_
  rcases hr : r.2 with g | o
  · exact fun _ => trivial
  · trivial

/-- **The reduction of `Z` against the simulated world** asks at most `Z.input.rounds` queries
of the charge `regW a`. -/
theorem simWorldProt_reduction_isQueryBoundBy {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A a0).reduction Z
      ).IsQueryBoundBy (regW a) Z.input.rounds := by
  have h := OProt.isQueryBoundBy_reduce
    (simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A a0) Z.input Z.dist (m := 1)
    (fun t e => simWorldProt_step_isQueryBoundBy A a0 a t e) Z.input.rounds Z.input.init
    (simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A a0).init Z.heap
  rwa [Nat.mul_one] at h

/-- **The key-schedule hybrid at the four application keys for the simulated world**: the
distance of `gksIdeal` and the game with the four names split, for the reduction of an
environment through the simulated world, is at most its hit probability plus
`8 * (rounds + 1) ^ 2 * collProb`. -/
theorem simWorld_advantage_gksIdeal_split_appKeys {ζ : Type}
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    KeyedGame.advantage (gksIdeal (tlsInst π)) (gksSplit (tlsInst π) appKeyNames)
        ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z) ≤
      hitProbI (tlsInst π)
          ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z) +
        8 * ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb π.u id := by
  refine (advantage_gksIdeal_split_le_hit_reg (tlsInst π) _ (fun _ => Z.input.rounds)
    appKeyNames appKeyNames_nodup (tlsInst_out_appKeyNames π hO)
    (tlsInst_cfgIdeal_I_appKeyNames π) fun a _ =>
      isumAdv_isQueryBoundBy (tlsInst π) a _
        (simWorldProt_reduction_isQueryBoundBy A π.F.a0 a Z)).trans (le_of_eq ?_)
  simp only [appKeyNames, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hu : (tlsInst π).u = π.u := rfl
  rw [hu]
  ring

end SimCost

section Route

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The distance `simGapKS` through the split game with one replacement.** The handshake run
is replaced by its run over the game with the four application keys split, at the cost of its
hit term and `8 * (rounds + 1) ^ 2 * collProb`; what remains is the distance of the split
handshake run and the unsplit simulated world. -/
theorem simGapKS_le_split_one {ζ : Type}
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    simGapKS A π Z ≤
      (hitKS A π Z + 8 * ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb π.u id) +
        absDiff ((gksSplit (tlsInst π) appKeyNames).accept
            ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z))
          ((ksCopy π).accept
            ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z)) := by
  rw [simGapKS_eq_absDiff, hitKS_eq_hitProbI]
  refine (absDiff_triangle _ ((gksSplit (tlsInst π) appKeyNames).accept
    ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)) _).trans ?_
  have h := hsKS_advantage_gksIdeal_split_appKeys A π hO true Z
  unfold KeyedGame.advantage at h
  exact add_le_add h le_rfl

/-- **The distance `simGapKS` through the split game with two replacements**: the handshake run
and the simulated world are both replaced, at the cost of two hit terms and
`16 * (rounds + 1) ^ 2 * collProb`; what remains is the distance of two adversaries of the split
game. -/
theorem simGapKS_le_split_two {ζ : Type}
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    simGapKS A π Z ≤
      (hitKS A π Z + 8 * ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb π.u id) +
        (hitProbI (tlsInst π)
            ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z) +
          8 * ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb π.u id) +
        absDiff ((gksSplit (tlsInst π) appKeyNames).accept
            ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z))
          ((gksSplit (tlsInst π) appKeyNames).accept
            ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z)) := by
  refine (simGapKS_le_split_one A π hO Z).trans ?_
  exact add_le_add le_self_add le_rfl

end Route

section DoneInv

variable {W Tr Hs VK SK Sig Sec : Type} (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- The client and the server of the session `x` with record `r`, in this order. -/
def cliSrv (x : Inst) (r : Rec (TKey Sec)) : PartyId × PartyId :=
  if r.role = .initiator then (x.2, r.peer) else (r.peer, x.2)

/-- The transcript `t` is the transcript up to server Finished of the session `x`: ClientHello
and ServerHello of the session identifier of `x`, its client and its server, with some shares,
followed by a Certificate, a CertificateVerify and a Finished. -/
def SFForm (s : KRSt W Tr VK SK Sec) (x : Inst) (t : Tr) : Prop :=
  ∃ r, s.st.recs x = some r ∧ ∃ (X Y : W) (vk : VK) (sg : Sig) (sf : Sec),
    t = A.trSF (A.trCV (A.trCert (A.tr1 x.1 (cliSrv x r).1 (cliSrv x r).2 X Y) vk) sg) sf

/-- Every record of `s` has a record at the same session in `s'` with the same peer and role. -/
def RecMono (s s' : KRSt W Tr VK SK Sec) : Prop :=
  ∀ y r, s.st.recs y = some r →
    ∃ r', s'.st.recs y = some r' ∧ r'.peer = r.peer ∧ r'.role = r.role

theorem SFForm.mono {s s' : KRSt W Tr VK SK Sec} (h : RecMono s s') {x : Inst} {t : Tr}
    (hf : SFForm A s x t) : SFForm A s' x t := by
  obtain ⟨r, hr, X, Y, vk, sg, sf, rfl⟩ := hf
  obtain ⟨r', hr', hp, hro⟩ := h x r hr
  refine ⟨r', hr', X, Y, vk, sg, sf, ?_⟩
  simp only [cliSrv, hp, hro]

/-- **The invariant of `done`**: the transcript of a session that the server recorded as
answered, and the transcript at which a session completed, have the form of the transcript up to
server Finished of that session. -/
def DoneInv (s : KRSt W Tr VK SK Sec) : Prop :=
  (∀ x p, s.srv x = some p → SFForm A s x p.1) ∧ (∀ x d, s.done x = some d → SFForm A s x d.2)

theorem recMono_of_recs {s s' : KRSt W Tr VK SK Sec} (h : s'.st.recs = s.st.recs) :
    RecMono s s' := fun _ r hr => ⟨r, by rw [h]; exact hr, rfl, rfl⟩

theorem DoneInv.step {s s' : KRSt W Tr VK SK Sec} (hI : DoneInv A s) (hm : RecMono s s')
    (hsrv : ∀ x p, s'.srv x = some p → s.srv x = some p ∨ SFForm A s' x p.1)
    (hdone : ∀ x d, s'.done x = some d → s.done x = some d ∨ SFForm A s' x d.2) :
    DoneInv A s' :=
  ⟨fun x p hp => (hsrv x p hp).elim (fun h => SFForm.mono A hm (hI.1 x p h)) id,
    fun x d hd => (hdone x d hd).elim (fun h => SFForm.mono A hm (hI.2 x d h)) id⟩

theorem DoneInv.of_recs {s s' : KRSt W Tr VK SK Sec} (hI : DoneInv A s)
    (hrecs : s'.st.recs = s.st.recs) (hsrv : s'.srv = s.srv) (hdone : s'.done = s.done) :
    DoneInv A s' :=
  hI.step A (recMono_of_recs hrecs) (fun x p hp => Or.inl (by rw [← hsrv]; exact hp))
    (fun x d hd => Or.inl (by rw [← hdone]; exact hd))

theorem DoneInv.of_eq {s s' : KRSt W Tr VK SK Sec} (hI : DoneInv A s) (hst : s'.st = s.st)
    (hsrv : s'.srv = s.srv) (hdone : s'.done = s.done) : DoneInv A s' :=
  hI.of_recs A (by rw [hst]) hsrv hdone

theorem kSetKey_recMono (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr)
    (t : Tr) : RecMono s (kSetKey s x k h t) := by
  intro y r hy
  simp only [kSetKey]
  split
  · rename_i r0 hr0
    by_cases hyx : y = x
    · subst hyx
      rw [hr0] at hy
      obtain rfl := Option.some.inj hy
      exact ⟨{ r0 with key := some k }, by simp [setRec], rfl, rfl⟩
    · exact ⟨r, by simpa [setRec, Function.update_of_ne hyx] using hy, rfl, rfl⟩
  · exact ⟨r, hy, rfl, rfl⟩

end DoneInv

section DoneInvHandlers

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSetKey_done (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr)
    (t : Tr) : (kSetKey s x k h t).done = Function.update s.done x (some (h, t)) := rfl

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSrvRecv_doneInv (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) (x : Inst) (X : W) :
    AllRet (fun r => DoneInv A r.1) (kSrvRecv (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact hI
  · simp only
    split_ifs with hg
    · refine allOK_ltProg _ _ s x.2 fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      have hI₁ : DoneInv A s₁ := DoneInv.of_eq A hI hst hsrv hdone
      refine allOK_askShare _ _ hI₁ fun Y => ⟨trivial, fun sg => ?_⟩
      refine allOK_hsSecrets _ _ _ _ _ (DoneInv.of_eq A hI₁ rfl rfl rfl) fun hk => ?_
      intro sf cf
      refine DoneInv.step A hI₁ (recMono_of_recs rfl) (fun y p hp => ?_)
        (fun y d hd => Or.inl hd)
      by_cases hy : y = x
      · subst hy
        right
        simp only [Function.update_self, Option.some.injEq] at hp
        subst hp
        exact ⟨r, by rw [hst]; exact hr, X, Y, l.1, sg, sf, by simp [cliSrv, hg.1]⟩
      · left
        simpa [Function.update_of_ne hy] using hp
    · exact hI

theorem kCliRecv_doneInv (f : Bool) (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) (x : Inst)
    (Y : W) (sg : Sig) (sf : Sec) :
    AllRet (fun r => DoneInv A r.1) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact hI
  rcases he : s.eph x with _ | pe
  · exact hI
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s r.peer fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    have hI₁ : DoneInv A s₁ := DoneInv.of_eq A hI hst hsrv hdone
    refine allOK_hsSecrets _ _ _ _ _ hI₁ fun hk => ?_
    intro sv
    beta_reduce
    split_ifs
    · intro cf
      refine allOK_appKeys _ _ _ _ _ _ hI₁ fun k => ?_
      refine DoneInv.step A hI₁ (kSetKey_recMono _ _ _ _ _) (fun y p hp => Or.inl hp)
        (fun y d hd => ?_)
      rw [kSetKey_done] at hd
      by_cases hy : y = x
      · subst hy
        right
        simp only [Function.update_self, Option.some.injEq] at hd
        subst hd
        exact SFForm.mono A (kSetKey_recMono _ _ _ _ _)
          ⟨r, by rw [hst]; exact hr, pe.2, Y, l.1, sg, sf, by simp [cliSrv, hg.1]⟩
      · left
        simpa [Function.update_of_ne hy] using hd
    · exact hI₁
  · exact hI

omit [DecidableEq Tr] in
theorem kSrvFin_doneInv (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) (x : Inst) (cfin : Sec) :
    AllRet (fun r => DoneInv A r.1) (kSrvFin (Hs := Hs) A a0 s x cfin) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact hI
  rcases hs : s.srv x with _ | q
  · exact hI
  simp only
  split_ifs
  · refine allOK_appKeys _ _ _ _ _ _ hI fun k => ?_
    refine DoneInv.step A hI (kSetKey_recMono _ _ _ _ _) (fun y p hp => Or.inl hp)
      (fun y d hd => ?_)
    rw [kSetKey_done] at hd
    by_cases hy : y = x
    · subst hy
      right
      simp only [Function.update_self, Option.some.injEq] at hd
      subst hd
      exact SFForm.mono A (kSetKey_recMono _ _ _ _ _) (hI.1 _ q hs)
    · left
      simpa [Function.update_of_ne hy] using hd
  · exact hI

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHello_doneInv (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) (x : Inst) :
    AllRet (fun r => DoneInv A r.1) (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact hI
  simp only
  split_ifs
  · rcases he : s.eph x with _ | e
    · exact allOK_askShare _ _ hI fun X => DoneInv.of_eq A hI rfl rfl rfl
    · exact hI
  · exact hI

theorem kAdv_doneInv (f : Bool) (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s)
    (e : TEv W Tr Sig Sec) :
    AllRet (fun r => DoneInv A r.1) (kAdv (Hs := Hs) A a0 f s e) := by
  cases e with
  | idle => exact hI
  | poll =>
    exact DoneInv.of_recs A hI (by unfold pollStep; split <;> rfl) rfl rfl
  | kdf z => exact hI
  | pub q =>
    simp only [kAdv]
    refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    exact DoneInv.of_eq A hI hst hsrv hdone
  | corrupt q =>
    simp only [kAdv]
    split_ifs
    · exact hI
    · refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
      exact DoneInv.of_recs A hI (by simp [corruptStep, hst]) hsrv hdone
  | hello sid pid => exact kHello_doneInv A s hI (sid, pid)
  | srvRecv sid pid X => exact kSrvRecv_doneInv A a0 s hI (sid, pid) X
  | cliRecv sid pid Y sg sf => exact kCliRecv_doneInv A a0 f s hI (sid, pid) Y sg sf
  | srvFin sid pid cfin => exact kSrvFin_doneInv A a0 s hI (sid, pid) cfin

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHon_doneInv (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) (h : HEv) :
    DoneInv A (kHon s h).2 := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split_ifs with hc
    · refine hI.step A ?_ (fun x p hp => Or.inl hp) (fun x d hd => Or.inl hd)
      intro y r hy
      simp only [addSession]
      split_ifs with hs
      · exact ⟨r, hy, rfl, rfl⟩
      · by_cases hyx : y = (sid, pid)
        · subst hyx
          simp [hy] at hc
        · exact ⟨r, by simpa [Function.update_of_ne hyx] using hy, rfl, rfl⟩
    · exact hI
  | getKey sid pid => exact hI

/-- **The invariant of `done` over an activation of the handshake**: every state that an
activation program of the filtered or the real handshake returns from a state with the invariant
has it. -/
theorem hsStep_doneInv (f : Bool) (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s)
    (e : TOEv W Tr Sig Sec) :
    AllRet (fun r => DoneInv A r.1) (hsStep (Hs := Hs) A a0 f s e) := by
  rcases e with h | e
  · exact kHon_doneInv A s hI h
  · exact allOK_bind _ _ _ _ _ (kAdv_doneInv A a0 f s hI e) fun p hp => hp

end DoneInvHandlers

section DoneInvRuns

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] in
theorem kInit_doneInv : DoneInv A (kInit : KRSt W Tr VK SK Sec) :=
  ⟨fun x p h => by simp [kInit] at h, fun x d h => by simp [kInit] at h⟩

/-- **A step of the filtered or the real handshake over a key-schedule game `G` with the key
`key`**: the activation of the handshake at the event `e`, run against the oracle of `G` from the
state of the game. For `G = gksIdeal (tlsInst π)` this is `Ost`. -/
noncomputable def OstOver (a0 : Tr) (G : KeyedGame (KQ W Tr Hs Sec) (KA W Tr Hs Sec)) (f : Bool)
    (key : G.Key) (σ : KRSt W Tr VK SK Sec × G.State) (e : TOEv W Tr Sig Sec) :
    PMF (TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × G.State)) :=
  (OracleAdv.run (G.oracle key) ((hsStep (Hs := Hs) A a0 f σ.1 e).toAdv A) σ.2).map
    fun x => (x.1.2, (x.1.1, x.2))

omit [DecidableEq W] [DecidableEq Hs] in
/-- **The invariant of `done` over a step of the handshake over any key-schedule game**: the
state of every outcome of a step from a state with the invariant has it. The game enters through
its oracle only, and no property of the oracle is used. -/
theorem OstOver_doneInv (a0 : Tr) (G : KeyedGame (KQ W Tr Hs Sec) (KA W Tr Hs Sec)) (f : Bool)
    (key : G.Key) (σ : KRSt W Tr VK SK Sec × G.State) (hI : DoneInv A σ.1)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (OstOver A a0 G f key σ e).support, DoneInv A z.2.1 := by
  intro z hz
  unfold OstOver at hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact support_run_toAdv A (G.oracle key) _ _
    (hsStep_doneInv A a0 f σ.1 hI e) σ.2 y hy

/-- **The invariant of `done` over a step of the filtered handshake over the ideal key-schedule
game**: the state of every outcome of a step from a state with the invariant has it. -/
theorem Ost_doneInv (f : Bool) (key : (gksIdeal (tlsInst π)).Key) (σ : GSt VK SK π)
    (hI : DoneInv A σ.1) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (Ost A π f key σ e).support, DoneInv A z.2.1 :=
  OstOver_doneInv A π.F.a0 (gksIdeal (tlsInst π)) f key σ hI e

/-- **The invariant of `done` over a step of the copy of the simulator.** -/
theorem runKS_doneInv {β : Type} (g : KGSt π)
    (P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β))
    (hP : AllRet (fun r => DoneInv A r.1) P) :
    ∀ z ∈ (runKS π g (P.toAdv A)).support, DoneInv A z.1.1 := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    exact support_run_toAdv A ((ksCopy π).oracle k) _ _ hP g y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact support_run_toAdv A ((ksCopy π).oracle k) _ _ hP g y hy

/-- A property of the oracle state that every call keeps holds at the end of every run from a
state with the property. -/
theorem run_support_inv {S D R α : Type} (O : S → D → PMF (R × S)) (Inv : S → Prop)
    (hInv : ∀ s d, Inv s → ∀ x ∈ (O s d).support, Inv x.2) (B : OracleAdv D R α) (s : S)
    (hs : Inv s) : ∀ z ∈ (OracleAdv.run O B s).support, Inv z.2 := by
  induction B generalizing s with
  | ret a =>
    intro z hz
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs
  | rand p k ih =>
    intro z hz
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b s hs z hz
  | query d k ih =>
    intro z hz
    simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    exact ih r.1 r.2 (hInv s d hs r hr) z hz

omit [DecidableEq W] [DecidableEq Hs] in
/-- **The invariant of `done` over a run against the handshake over any key-schedule game**: in
every run of an environment against the filtered or the real handshake over `G`, from a state with
the invariant, the final state of the handshake has it. -/
theorem run_OstOver_doneInv {β : Type} (a0 : Tr)
    (G : KeyedGame (KQ W Tr Hs Sec) (KA W Tr Hs Sec)) (f : Bool) (key : G.Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β)
    (σ : KRSt W Tr VK SK Sec × G.State) (hI : DoneInv A σ.1) :
    ∀ z ∈ (OracleAdv.run (OstOver A a0 G f key) B σ).support, DoneInv A z.2.1 :=
  run_support_inv (OstOver A a0 G f key) (fun σ => DoneInv A σ.1)
    (fun s d hs x hx => OstOver_doneInv A a0 G f key s hs d x hx) B σ hI

omit [DecidableEq W] [DecidableEq Hs] in
/-- The same from the initial state of the handshake and of the game. -/
theorem run_OstOver_doneInv_init {β : Type} (a0 : Tr)
    (G : KeyedGame (KQ W Tr Hs Sec) (KA W Tr Hs Sec)) (f : Bool) (key : G.Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OstOver A a0 G f key) B
        ((kInit : KRSt W Tr VK SK Sec), G.init)).support, DoneInv A z.2.1 :=
  run_OstOver_doneInv A a0 G f key B _ (kInit_doneInv A)

/-- **The invariant of `done` over a run**: in every run of an environment against the filtered
or the real handshake over the ideal key-schedule game, from a state with the invariant, the
final state of the handshake has it. -/
theorem run_Ost_doneInv {β : Type} (f : Bool) (key : (gksIdeal (tlsInst π)).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) (σ : GSt VK SK π)
    (hI : DoneInv A σ.1) :
    ∀ z ∈ (OracleAdv.run (Ost A π f key) B σ).support, DoneInv A z.2.1 :=
  run_OstOver_doneInv A π.F.a0 (gksIdeal (tlsInst π)) f key B σ hI

/-- The same from the initial state of the handshake and of the key-schedule game. -/
theorem run_Ost_doneInv_init {β : Type} (f : Bool) (key : (gksIdeal (tlsInst π)).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (Ost A π f key) B (kInit, (gksIdeal (tlsInst π)).init)).support,
      DoneInv A z.2.1 :=
  run_OstOver_doneInv_init A π.F.a0 (gksIdeal (tlsInst π)) f key B

end DoneInvRuns

section DoneInvSim

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] [DecidableEq Tr]
  [DecidableEq Sec] in
/-- `impersonate` changes the status of a record only: every record keeps its peer and role. -/
theorem impStepOf_recMono (imp : Rec (TKey Sec) → Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) :
    RecMono s { s with st := impStepOf imp s.st x } := by
  intro y r hy
  have key : ∀ t : St (TKey Sec), t.recs y = some r →
      ∃ r', (impStep t x).recs y = some r' ∧ r'.peer = r.peer ∧ r'.role = r.role := by
    intro t ht
    unfold impStep
    cases hx : t.recs x with
    | none => exact ⟨r, ht, rfl, rfl⟩
    | some r0 =>
      dsimp only
      split_ifs
      · by_cases hyx : y = x
        · subst hyx
          rw [hx] at ht
          obtain rfl := Option.some.inj ht
          exact ⟨{ r0 with status := .compromised }, by simp [setRec], rfl, rfl⟩
        · exact ⟨r, by simpa [setRec, Function.update_of_ne hyx] using ht, rfl, rfl⟩
      · exact ⟨r, ht, rfl, rfl⟩
  change ∃ r', (impStepOf imp s.st x).recs y = some r' ∧ r'.peer = r.peer ∧ r'.role = r.role
  unfold impStepOf
  cases hx : s.st.recs x with
  | none => exact ⟨r, hy, rfl, rfl⟩
  | some r0 =>
    dsimp only
    split_ifs
    · exact key s.st hy
    · exact ⟨r, hy, rfl, rfl⟩

/-- **The invariant of `done` over the start of an activation of the simulator**: the copy of
the handshake state of every outcome of `simCoreKS` from a copy with the invariant has it. -/
theorem simCoreKS_doneInv (s : KSimSt π VK SK Sig) (hs : DoneInv A s.1) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A π s e).support, DoneInv A r.1.1 := by
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact kHon_doneInv A s.1 hs h
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending s.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact hs
      · simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp', rfl⟩ := hr
        exact runKS_doneInv A π s.2.1 _ (kAdv_doneInv A π.F.a0 true s.1 hs _) p hp'
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      have hI := runKS_doneInv A π s.2.1 _
        (kSrvRecv_doneInv A π.F.a0 s.1 hs (sid, pid) X) p hp'
      by_cases hc : (kImpersonated s.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = true
      · simp only [hc]
        exact hI.step A (impStepOf_recMono _ _ _) (fun x q hq => Or.inl hq)
          (fun x d hd => Or.inl hd)
      · simp only [hc]
        exact hI
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      simp only [simDeliver_fst]
      exact runKS_doneInv A π s.2.1 _
        (kCliRecv_doneInv A π.F.a0 true s.1 hs (sid, pid) Y sg sf) p hp'
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      simp only [simDeliver_fst]
      exact runKS_doneInv A π s.2.1 _
        (kSrvFin_doneInv A π.F.a0 s.1 hs (sid, pid) cfin) p hp'
    | _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp', rfl⟩ := hr
      exact runKS_doneInv A π s.2.1 _ (kAdv_doneInv A π.F.a0 true s.1 hs _) p hp'

/-- **The invariant of `done` over a step of the simulated world as a distribution.** -/
theorem simWorldP_doneInv (t : KSimSt π VK SK Sig × St (TKey Sec)) (ht : DoneInv A t.1.1)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simWorldP A π t e).support, DoneInv A z.1.1.1 := by
  intro z hz
  simp only [simWorldP, PMF.support_bind, Set.mem_iUnion] at hz
  obtain ⟨r, hr, hz⟩ := hz
  have hI := simCoreKS_doneInv A π t.1 ht e r hr
  rcases r with ⟨r1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨kf, -, rfl⟩ := hz
    exact hI
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hI

/-- **The invariant of `done` over a step of the oracle of the simulated world.** -/
theorem simOrc_doneInv (y : KSimSt π VK SK Sig × St (TKey Sec)) (hy : DoneInv A y.1.1)
    (e : TOEv W Tr Sig Sec) : ∀ z ∈ (simOrc A π y e).support, DoneInv A z.2.1.1 := by
  intro z hz
  simp only [simOrc, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact simWorldP_doneInv A π y hy e w hw

/-- **The invariant of `done` over a run of the simulated world**: in every run of an
environment against `simOrc` from a state whose copy of the handshake has the invariant, the
final copy has it. -/
theorem run_simOrc_doneInv {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hy : DoneInv A y.1.1) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B y).support, DoneInv A z.2.1.1 :=
  run_support_inv (simOrc A π) (fun y => DoneInv A y.1.1)
    (fun s d hs x hx => simOrc_doneInv A π s hs d x hx) B y hy

/-- The same from the initial state of the simulated world. -/
theorem run_simOrc_doneInv_init {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B (simInitW A π)).support, DoneInv A z.2.1.1 :=
  run_simOrc_doneInv A π B _ (kInit_doneInv A)

/-- The same from the initial state of the simulated world with the key `key` put in the copy,
the start of the run that `accept_simGameKS` averages over the key. -/
theorem run_simOrc_doneInv_putW {β : Type} (key : (ksCopy π).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B (putW π key (simInitW A π))).support,
      DoneInv A z.2.1.1 :=
  run_simOrc_doneInv A π B _ (kInit_doneInv A)

end DoneInvSim

section Partner

variable {W Tr Hs VK SK Sig Sec : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- **The handle of the key at the application-key name `n`** (CAT, SAT or EAM) of the session
that completed at the handle `d.1` of the handshake secret and the transcript `d.2` up to server
Finished: the handle of the expand step at the transcript from the master secret, which is the
extract from the handshake salt, the expansion of the handle of the handshake secret at `a0`. It
is the handle that `appKeys` receives when the key-schedule game answers each expand and extract
step with the handle of its registration. -/
def appHdl (a0 : Tr) (n : KSName) (d : KHd W Tr × Tr) : KHd W Tr :=
  .xpd n (.xtr .AS (.xpd .HSalt d.1 a0) (.const .ZeroIKM)) d.2

theorem appHdl_inj (a0 : Tr) (n : KSName) (d d' : KHd W Tr × Tr) :
    appHdl a0 n d = appHdl a0 n d' ↔ d = d' := by
  obtain ⟨h, t⟩ := d
  obtain ⟨h', t'⟩ := d'
  simp [appHdl]

/-- **Equal `done` values give partner sessions.** Two sessions of a state with the invariant of
`done` that completed at the same handle of the handshake secret and the same transcript are one
session, or they belong to the same protocol session and have the parties of each other as peers,
in the two roles. The transcript carries the session identifier, the client, the server and both
shares, which `TrInj` separates. -/
theorem done_eq_partner (hT : TLSSquareGDH.TrInj A.toTrOps) (s : KRSt W Tr VK SK Sec)
    (hI : DoneInv A s) {x y : Inst} {rx ry : Rec (TKey Sec)} (hx : s.st.recs x = some rx)
    (hy : s.st.recs y = some ry) {d : KHd W Tr × Tr} (hdx : s.done x = some d)
    (hdy : s.done y = some d) :
    x = y ∨ (y.1 = x.1 ∧ ry.peer = x.2 ∧ rx.peer = y.2 ∧ ry.role ≠ rx.role) := by
  obtain ⟨r1, hr1, X1, Y1, vk1, sg1, sf1, ht1⟩ := hI.2 x d hdx
  obtain ⟨r2, hr2, X2, Y2, vk2, sg2, sf2, ht2⟩ := hI.2 y d hdy
  rw [hx] at hr1
  rw [hy] at hr2
  obtain rfl := Option.some.inj hr1
  obtain rfl := Option.some.inj hr2
  obtain ⟨h1, -⟩ := hT.2.2.2.1 _ _ _ _ (ht1.symm.trans ht2)
  obtain ⟨h2, -⟩ := hT.2.2.1 _ _ _ _ h1
  obtain ⟨h3, -⟩ := hT.2.1 _ _ _ _ h2
  obtain ⟨hs, hc, hv, -, -⟩ := hT.1 _ _ _ _ _ _ _ _ _ _ h3
  by_cases hrx : rx.role = .initiator <;> by_cases hry : ry.role = .initiator <;>
    simp only [cliSrv, hrx, hry, ↓reduceIte] at hc hv
  · left; exact Prod.ext hs hc
  · right
    exact ⟨hs.symm, hc.symm, hv, by rw [hrx]; exact hry⟩
  · right
    exact ⟨hs.symm, hv.symm, hc, by rw [hry]; exact fun h => hrx h.symm⟩
  · left; exact Prod.ext hs hv

/-- **Equal handles of an application key give partner sessions**: the handle at CAT, SAT or EAM
determines the handle of the handshake secret and the transcript, so equal handles are equal
`done` values. -/
theorem appHdl_eq_partner (hT : TLSSquareGDH.TrInj A.toTrOps) (a0 : Tr) (n : KSName)
    (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) {x y : Inst} {rx ry : Rec (TKey Sec)}
    (hx : s.st.recs x = some rx) (hy : s.st.recs y = some ry) {dx dy : KHd W Tr × Tr}
    (hdx : s.done x = some dx) (hdy : s.done y = some dy)
    (h : appHdl a0 n dx = appHdl a0 n dy) :
    x = y ∨ (y.1 = x.1 ∧ ry.peer = x.2 ∧ rx.peer = y.2 ∧ ry.role ≠ rx.role) := by
  obtain rfl := (appHdl_inj a0 n dx dy).1 h
  exact done_eq_partner A hT s hI hx hy hdx hdy

end Partner

section SourceRep

open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt sortH)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

variable {Sc W Sec : Type} [Field Sc] [Fintype Sc] [DecidableEq W] [DecidableEq Sec]

omit [Fintype Sc] in
/-- In a list of generated exponents with pairwise distinct shares, the first exponent with the
share of the exponent at `j` is the one at `j`. -/
theorem findIdx_pub (G : DHGroup Sc W) {xs : List Sc} (hnd : (xs.map G.pub).Nodup) {j : ℕ}
    {e : Sc} (hj : xs[j]? = some e) :
    xs.findIdx? (fun y => decide (G.pub y = G.pub e)) = some j := by
  obtain ⟨hlt, hge⟩ := List.getElem?_eq_some_iff.1 hj
  refine List.findIdx?_eq_some_iff_getElem.2 ⟨hlt, by simp [hge], fun k hk => ?_⟩
  have hk' : k < xs.length := by omega
  intro hp
  have hp' : G.pub xs[k] = G.pub e := by simpa using hp
  have h1 : (xs.map G.pub)[k]'(by simpa using hk') = (xs.map G.pub)[j]'(by simpa using hlt) := by
    simp only [List.getElem_map, hge]
    exact hp'
  have := (hnd.getElem_inj_iff).1 h1
  omega

/-- The representative that the source answers, if it answers one. -/
def repOfAns {W Sec : Type} : W ⊕ Option ((ℕ × W) × Sec × Bool) → Option (ℕ × W)
  | .inr (some (r, _, _)) => some r
  | _ => none

theorem sodh_rep_honest (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhSt Sc W Sec) {a : ℕ} {Y : W} {e : Sc} {j : ℕ} (ha : σ.1[a]? = some e)
    (hf : σ.1.findIdx? (fun y => decide (G.pub y = Y)) = some j) (salt : Sec) :
    (sodhStep G xhs u b σ (.inr ((a, Y), salt))).map (fun p => repOfAns p.1) =
      PMF.pure (some (sortH G (a, Y) e j)) := by
  cases b
  · simp only [sodhStep, ha, hf, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
    rfl
  · unfold sodhStep
    simp only [ha, hf, ite_true]
    rcases σ.2.2 (sortH G (a, Y) e j, salt) with _ | v
    · simp only [PMF.map_comp, Function.comp_def]
      exact PMF.map_const _ _
    · simp only [PMF.pure_map]
      rfl

/-- **Equal Diffie–Hellman values of generated shares have the same representative.** The
extract at the handle `(i, g^{x_j})` of the share `i`, in a state of the salted source in which the
shares of the exponents `i` and `j` are distinct from the other generated shares, and the extract at
the handle `(j, g^{x_i})` of the share `j`, in a possibly different state with the same property,
are answered at the same representative, in the real and in the ideal game, for `i ≠ j`. The
representative is the sorted handle. -/
theorem sodh_rep_symm (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b b' : Bool)
    (σ σ' : SodhSt Sc W Sec) (hnd : (σ.1.map G.pub).Nodup) (hnd' : (σ'.1.map G.pub).Nodup)
    {i j : ℕ} {ei ej : Sc} (hi : σ.1[i]? = some ei) (hj : σ.1[j]? = some ej)
    (hi' : σ'.1[i]? = some ei) (hj' : σ'.1[j]? = some ej) (hij : i ≠ j) (salt salt' : Sec) :
    ∃ r : ℕ × W,
      (sodhStep G xhs u b σ (.inr ((i, G.pub ej), salt))).map (fun p => repOfAns p.1) =
        PMF.pure (some r) ∧
      (sodhStep G xhs u b' σ' (.inr ((j, G.pub ei), salt'))).map (fun p => repOfAns p.1) =
        PMF.pure (some r) := by
  have h1 := sodh_rep_honest G xhs u b σ hi (findIdx_pub G hnd hj) salt
  have h2 := sodh_rep_honest G xhs u b' σ' hj' (findIdx_pub G hnd' hi') salt'
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨(i, G.pub ej), ?_, ?_⟩
    · rw [h1]; simp [sortH, hlt.le]
    · rw [h2]; simp [sortH, hlt.not_ge]
  · refine ⟨(j, G.pub ei), ?_, ?_⟩
    · rw [h1]; simp [sortH, hgt.not_ge]
    · rw [h2]; simp [sortH, hgt.le]

/-- **Without distinct shares the representatives can differ.** If the exponent `j` repeats an
earlier exponent `j'` with `j' < i < j`, the first extract is answered at `(j', g^{x_i})` and the
second at `(i, g^{x_j})`. -/
theorem sodh_rep_dup (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhSt Sc W Sec) {i j j' : ℕ} {ei ej : Sc} (hi : σ.1[i]? = some ei)
    (hj : σ.1[j]? = some ej) (hjj : j' < i) (hij : i < j)
    (hf : σ.1.findIdx? (fun y => decide (G.pub y = G.pub ej)) = some j')
    (hf' : σ.1.findIdx? (fun y => decide (G.pub y = G.pub ei)) = some i) (salt salt' : Sec) :
    (sodhStep G xhs u b σ (.inr ((i, G.pub ej), salt))).map (fun p => repOfAns p.1) =
        PMF.pure (some (j', G.pub ei)) ∧
      (sodhStep G xhs u b σ (.inr ((j, G.pub ei), salt'))).map (fun p => repOfAns p.1) =
        PMF.pure (some (i, G.pub ej)) := by
  refine ⟨?_, ?_⟩
  · rw [sodh_rep_honest G xhs u b σ hi hf]
    simp [sortH, hjj.not_ge]
  · rw [sodh_rep_honest G xhs u b σ hj hf']
    simp [sortH, hij.not_ge]

end SourceRep

section Reading

variable {W Tr Hs VK SK Sig Sec : Type}

/-- The query `q` reads the value of the key at one of the four application-key names or at one
of the two handshake traffic secrets. -/
def isKeyGet : KQ W Tr Hs Sec → Prop
  | ⟨.key n, .get _⟩ => n ∈ appKeyNames ∨ n = .CHT ∨ n = .SHT
  | _ => False

/-- The query `q` reads the value of the key at one of the four application-key names. -/
def isAppGet : KQ W Tr Hs Sec → Prop
  | ⟨.key n, .get _⟩ => n ∈ appKeyNames
  | _ => False

theorem isAppGet.isKeyGet {q : KQ W Tr Hs Sec} (h : isAppGet q) : isKeyGet q := by
  obtain ⟨i, c⟩ := q
  cases i <;> cases c <;> first | exact h.elim | exact Or.inl h

/-- The answers `a` and `a'` to the query `q` are equal, or `q` reads the key at an
application-key name or a handshake traffic secret and the answers differ in the value of the
key only. Under `strict` the answers to a read of a handshake traffic secret are equal. -/
def AnsEq (strict : Prop) (q : KQ W Tr Hs Sec) (a a' : KA W Tr Hs Sec) : Prop :=
  a = a' ∨ (isKeyGet q ∧ (strict → isAppGet q) ∧ ∃ (n : KSName) (v v' : Sec) (hon : Bool),
    a = ⟨.key n, .key v hon⟩ ∧ a' = ⟨.key n, .key v' hon⟩)

/-- **Two activation programs that agree up to the values of the keys at the application-key
names and the traffic secrets**: they ask the same queries, generate and sign the same, compute
the Finished values at the same handle and transcript under keys that may differ and continue in
the same way from the Finished value, and continue with answers that agree in the sense of
`AnsEq strict`; the returned values are related by `R`. Under `strict` the Finished values
are computed under equal keys. -/
inductive HRel {α β : Type} (strict : Prop) (R : α → β → Prop) :
    HProg W Tr Hs VK SK Sig Sec α → HProg W Tr Hs VK SK Sig Sec β → Prop where
  | ret {a b} : R a b → HRel strict R (.ret a) (.ret b)
  | ask {q k k'} : (∀ a a', AnsEq strict q a a' → HRel strict R (k a) (k' a')) →
      HRel strict R (.ask q k) (.ask q k')
  | keygen {pid k k'} : (∀ l, HRel strict R (k l) (k' l)) →
      HRel strict R (.keygen pid k) (.keygen pid k')
  | sign {pid sk t k k'} : (∀ s, HRel strict R (k s) (k' s)) →
      HRel strict R (.sign pid sk t k) (.sign pid sk t k')
  | fin {h key key' hon t k k'} : (strict → key = key') → (∀ v, HRel strict R (k v) (k' v)) →
      HRel strict R (.fin h key hon t k) (.fin h key' hon t k')

theorem ansEq_eq {strict : Prop} {q : KQ W Tr Hs Sec} (hq : ¬ isKeyGet q)
    {a a' : KA W Tr Hs Sec} (h : AnsEq strict q a a') : a = a' := h.elim id fun h => absurd h.1 hq

/-- The records `r` and `r'` agree up to the value of the key. -/
def RecEq : Option (Rec (TKey Sec)) → Option (Rec (TKey Sec)) → Prop
  | none, none => True
  | some r, some r' =>
    r'.peer = r.peer ∧ r'.role = r.role ∧ r'.status = r.status ∧ r'.key.isSome = r.key.isSome
  | _, _ => False

/-- **The states agree up to the values of the keys of the sessions**: every field of the
handshake state is equal, and the records of the sessions are equal up to the value of the key,
which both have or both lack. -/
structure StEq (s s' : KRSt W Tr VK SK Sec) : Prop where
  lt : s'.lt = s.lt
  eph : s'.eph = s.eph
  srv : s'.srv = s.srv
  log : s'.log = s.log
  cnt : s'.cnt = s.cnt
  done : s'.done = s.done
  corrupt : s'.st.corrupt = s.st.corrupt
  notices : s'.st.notices = s.st.notices
  cursor : s'.st.cursor = s.st.cursor
  recs : ∀ x, RecEq (s.st.recs x) (s'.st.recs x)

/-- The outputs agree up to the value of a key that `getKey` answers. -/
def OutEq (o o' : TOOut W VK SK Sig Sec) : Prop :=
  o = o' ∨ ∃ k k' : Option (TKey Sec), k.isSome = k'.isSome ∧
    o = .inl (.key k) ∧ o' = .inl (.key k')

variable {α β : Type} {strict : Prop} {R : α → β → Prop}

theorem hrel_askHdl (q : KQ W Tr Hs Sec) (hq : ¬ isKeyGet q)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {fail' : HProg W Tr Hs VK SK Sig Sec β}
    {k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α}
    {k' : KHd W Tr → HProg W Tr Hs VK SK Sig Sec β} (hf : HRel strict R fail fail')
    (h : ∀ d, HRel strict R (k d) (k' d)) :
    HRel strict R (askHdl q fail k) (askHdl q fail' k') := by
  unfold askHdl
  refine .ask fun a a' ha => ?_
  obtain rfl := ansEq_eq hq ha
  split
  · exact h _
  · exact hf

/-- A read of the key at a handshake traffic secret: the continuations are related at the values
that the two answers carry, which are equal under `strict`. -/
theorem hrel_askKey_read (q : KQ W Tr Hs Sec) (_hq : isKeyGet q) (hna : ¬ isAppGet q)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {fail' : HProg W Tr Hs VK SK Sig Sec β}
    {k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α}
    {k' : Sec → Bool → HProg W Tr Hs VK SK Sig Sec β} (hf : HRel strict R fail fail')
    (h : ∀ v v' b, (strict → v = v') → HRel strict R (k v b) (k' v' b)) :
    HRel strict R (askKey q fail k) (askKey q fail' k') := by
  unfold askKey
  refine .ask fun a a' ha => ?_
  rcases ha with rfl | ⟨-, hs, n, v, v', hon, rfl, rfl⟩
  · split
    · exact h _ _ _ fun _ => rfl
    · exact hf
  · exact h v v' hon fun hS => absurd (hs hS) hna

/-- A read of the key at an application-key name: the continuations are related at all pairs of
values. -/
theorem hrel_askKey_app (q : KQ W Tr Hs Sec)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {fail' : HProg W Tr Hs VK SK Sig Sec β}
    {k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α}
    {k' : Sec → Bool → HProg W Tr Hs VK SK Sig Sec β} (hf : HRel strict R fail fail')
    (h : ∀ v v' b, HRel strict R (k v b) (k' v' b)) :
    HRel strict R (askKey q fail k) (askKey q fail' k') := by
  unfold askKey
  refine .ask fun a a' ha => ?_
  rcases ha with rfl | ⟨-, -, n, v, v', hon, rfl, rfl⟩
  · split
    · exact h _ _ _
    · exact hf
  · exact h v v' hon

theorem hrel_askShare {fail : HProg W Tr Hs VK SK Sig Sec α}
    {fail' : HProg W Tr Hs VK SK Sig Sec β} {k : W → HProg W Tr Hs VK SK Sig Sec α}
    {k' : W → HProg W Tr Hs VK SK Sig Sec β} (hf : HRel strict R fail fail')
    (h : ∀ X, HRel strict R (k X) (k' X)) :
    HRel strict R (askShare fail k) (askShare fail' k') := by
  unfold askShare
  refine .ask fun a a' ha => ?_
  obtain rfl := ansEq_eq (by simp [isKeyGet]) ha
  split
  · exact h _
  · exact hf

theorem hrel_hsSecrets (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {fail' : HProg W Tr Hs VK SK Sig Sec β}
    {k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α}
    {k' : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec β} (hf : HRel strict R fail fail')
    (h : ∀ hs hC hS honC honS cht cht' sht sht', (strict → cht = cht') → (strict → sht = sht') →
      HRel strict R (k ⟨hs, hC, cht, honC, hS, sht, honS⟩)
        (k' ⟨hs, hC, cht', honC, hS, sht', honS⟩)) :
    HRel strict R (hsSecrets a0 sh t1 fail k) (hsSecrets a0 sh t1 fail' k') := by
  unfold hsSecrets
  refine hrel_askHdl _ (by simp [isKeyGet]) hf fun _ => hrel_askHdl _ (by simp [isKeyGet]) hf
    fun _ => hrel_askHdl _ (by simp [isKeyGet]) hf fun _ =>
    hrel_askHdl _ (by simp [isKeyGet]) hf fun _ => hrel_askHdl _ (by simp [isKeyGet]) hf fun _ =>
    hrel_askKey_read _ (by simp [isKeyGet]) (by simp [isAppGet, appKeyNames]) hf
      fun cht cht' _ hc =>
    hrel_askKey_read _ (by simp [isKeyGet]) (by simp [isAppGet, appKeyNames]) hf
      fun sht sht' _ hs => h _ _ _ _ _ _ _ _ _ hc hs

theorem hrel_appKeys (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {fail' : HProg W Tr Hs VK SK Sig Sec β}
    {k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α}
    {k' : TKey Sec → HProg W Tr Hs VK SK Sig Sec β} (hf : HRel strict R fail fail')
    (h : ∀ v v', HRel strict R (k v) (k' v')) :
    HRel strict R (appKeys a0 hHS tSF tCF fail k) (appKeys a0 hHS tSF tCF fail' k') := by
  unfold appKeys
  refine hrel_askHdl _ (by simp [isKeyGet]) hf fun _ => hrel_askHdl _ (by simp [isKeyGet]) hf
    fun _ => hrel_askHdl _ (by simp [isKeyGet]) hf fun _ =>
    hrel_askHdl _ (by simp [isKeyGet]) hf fun _ => hrel_askHdl _ (by simp [isKeyGet]) hf fun _ =>
    hrel_askHdl _ (by simp [isKeyGet]) hf fun _ =>
    hrel_askKey_app _ hf fun _ _ _ =>
    hrel_askKey_app _ hf fun _ _ _ =>
    hrel_askKey_app _ hf fun _ _ _ =>
    hrel_askKey_app _ hf fun _ _ _ => h _ _

end Reading

section ReadingHandlers

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec] {strict : Prop}
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- Related results of an activation program: the states agree up to the keys and the outputs
are equal. -/
abbrev LR {β : Type} (r r' : KRSt W Tr VK SK Sec × β) : Prop := StEq r.1 r'.1 ∧ r.2 = r'.2

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem stEq_recs_none {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') {x : Inst}
    (h : s.st.recs x = none) : s'.st.recs x = none := by
  have := hs.recs x
  rw [h] at this
  cases h' : s'.st.recs x with
  | none => rfl
  | some r' => rw [h'] at this; exact this.elim

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem stEq_recs_some {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') {x : Inst}
    {r : Rec (TKey Sec)} (h : s.st.recs x = some r) :
    ∃ r', s'.st.recs x = some r' ∧ r'.peer = r.peer ∧ r'.role = r.role ∧
      r'.status = r.status ∧ r'.key.isSome = r.key.isSome := by
  have := hs.recs x
  rw [h] at this
  cases h' : s'.st.recs x with
  | none => rw [h'] at this; exact this.elim
  | some r' => rw [h'] at this; exact ⟨r', rfl, this⟩

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem stEq_keyOf {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (x : Inst) :
    (keyOf s'.st x).isSome = (keyOf s.st x).isSome := by
  unfold FAKE.keyOf
  cases h : s.st.recs x with
  | none => rw [stEq_recs_none hs h]
  | some r =>
    obtain ⟨r', h', -, -, -, hk⟩ := stEq_recs_some hs h
    simp [h', hk]

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem stEq_kPending {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (pid : PartyId) :
    kPending s' pid = kPending s pid := by
  unfold kPending
  rw [hs.notices]
  congr 1
  funext n
  cases h : s.st.recs (n.sid, n.pid) with
  | none => rw [stEq_recs_none hs h]
  | some r =>
    obtain ⟨r', h', hp, -, -, hk⟩ := stEq_recs_some hs h
    have hk2 := stEq_keyOf hs (n.sid, r.peer)
    simp only [h', hp, hk]
    have h3 : (FAKE.keyOf s'.st (n.sid, r.peer)).isNone =
        (FAKE.keyOf s.st (n.sid, r.peer)).isNone := by
      cases a : FAKE.keyOf s'.st (n.sid, r.peer) <;> cases b : FAKE.keyOf s.st (n.sid, r.peer) <;>
        simp_all
    rw [h3]

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem hrel_ltProg {α : Type} {R : α → α → Prop} {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s')
    (q : PartyId) {k k' : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α}
    (h : ∀ l s₁ s₁', StEq s₁ s₁' → HRel strict R (k l s₁) (k' l s₁')) :
    HRel strict R (ltProg s q k) (ltProg s' q k') := by
  unfold ltProg
  rw [hs.lt]
  cases hl : s.lt q with
  | some l => exact h l s s' hs
  | none =>
    refine .keygen fun l => h l _ _ ?_
    exact ⟨by simp, hs.eph, hs.srv, hs.log, hs.cnt, hs.done, hs.corrupt, hs.notices,
      hs.cursor, hs.recs⟩

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSetKey_stEq {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (x : Inst) (k k' : TKey Sec)
    (h : KHd W Tr) (t : Tr) : StEq (kSetKey s x k h t) (kSetKey s' x k' h t) := by
  refine ⟨hs.lt, hs.eph, hs.srv, hs.log, hs.cnt, by simp [kSetKey_done, hs.done], ?_, ?_, ?_, ?_⟩
  · simp only [kSetKey]
    cases hx : s.st.recs x with
    | none => rw [stEq_recs_none hs hx]; exact hs.corrupt
    | some r =>
      obtain ⟨r', hx', -⟩ := stEq_recs_some hs hx
      simp only [hx']
      exact hs.corrupt
  · simp only [kSetKey]
    cases hx : s.st.recs x with
    | none => rw [stEq_recs_none hs hx]; exact hs.notices
    | some r =>
      obtain ⟨r', hx', -⟩ := stEq_recs_some hs hx
      simp only [hx']
      exact hs.notices
  · simp only [kSetKey]
    cases hx : s.st.recs x with
    | none => rw [stEq_recs_none hs hx]; exact hs.cursor
    | some r =>
      obtain ⟨r', hx', -⟩ := stEq_recs_some hs hx
      simp only [hx']
      exact hs.cursor
  · intro y
    simp only [kSetKey]
    cases hx : s.st.recs x with
    | none => rw [stEq_recs_none hs hx]; exact hs.recs y
    | some r =>
      obtain ⟨r', hx', hp, hro, hst, -⟩ := stEq_recs_some hs hx
      simp only [hx', setRec]
      by_cases hy : y = x
      · subst hy
        simp [RecEq, hp, hro, hst]
      · simp only [Function.update_of_ne hy]
        exact hs.recs y

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHello_rel {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (x : Inst) :
    HRel strict LR (kHello (Hs := Hs) (Sig := Sig) s x) (kHello (Hs := Hs) (Sig := Sig) s' x) := by
  unfold kHello
  cases h : s.st.recs x with
  | none => rw [stEq_recs_none hs h]; exact .ret ⟨hs, rfl⟩
  | some r =>
    obtain ⟨r', h', -, hro, -⟩ := stEq_recs_some hs h
    simp only [h', hro]
    split_ifs
    · rw [hs.eph]
      cases he : s.eph x with
      | some p => exact .ret ⟨hs, rfl⟩
      | none =>
        refine hrel_askShare (.ret ⟨hs, rfl⟩) fun X => .ret ⟨⟨hs.lt, ?_, hs.srv, hs.log, ?_,
          hs.done, hs.corrupt, hs.notices, hs.cursor, hs.recs⟩, rfl⟩
        · simp [hs.cnt]
        · simp [hs.cnt]
    · exact .ret ⟨hs, rfl⟩

theorem isNone_eq_of_isSome_eq {γ : Type} {a b : Option γ} (h : a.isSome = b.isSome) :
    a.isNone = b.isNone := by
  cases a <;> cases b <;> simp_all

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSrvRecv_rel {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (x : Inst) (X : W) :
    HRel strict LR (kSrvRecv (Hs := Hs) A a0 s x X) (kSrvRecv (Hs := Hs) A a0 s' x X) := by
  unfold kSrvRecv
  cases h : s.st.recs x with
  | none => rw [stEq_recs_none hs h]; exact .ret ⟨hs, rfl⟩
  | some r =>
    obtain ⟨r', h', hp, hro, -, hk⟩ := stEq_recs_some hs h
    simp only [h']
    have hiff : (r'.role = .responder ∧ r'.key.isNone = true ∧ (s'.srv x).isNone = true) ↔
        (r.role = .responder ∧ r.key.isNone = true ∧ (s.srv x).isNone = true) := by
      rw [hro, hs.srv, isNone_eq_of_isSome_eq hk]
    by_cases hg : r.role = .responder ∧ r.key.isNone = true ∧ (s.srv x).isNone = true
    · simp only [hg, hiff.2 hg, and_self, ↓reduceIte, hp]
      refine hrel_ltProg hs x.2 fun l s₁ s₁' h1 => ?_
      have hc := h1.cnt
      simp only [hc]
      refine hrel_askShare (.ret ⟨h1, rfl⟩) fun Y => .sign fun sg => ?_
      refine hrel_hsSecrets _ _ _ (.ret ⟨⟨h1.lt, h1.eph, h1.srv, h1.log, by simp, h1.done,
        h1.corrupt, h1.notices, h1.cursor, h1.recs⟩, rfl⟩)
        fun hk hC hS honC honS cht cht' sht sht' hcc hss =>
        .fin hss fun sf => .fin hcc fun cf => ?_
      exact .ret ⟨⟨h1.lt, h1.eph, by simp [h1.srv], by simp [h1.log], by simp, h1.done,
        h1.corrupt, h1.notices, h1.cursor, h1.recs⟩, rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg),
        ite_eq_right_of_eq_false _ _ (eq_false fun h2 => hg (hiff.1 h2))]
      exact .ret ⟨hs, rfl⟩

theorem kCliRecv_rel (f : Bool) {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (x : Inst) (Y : W)
    (sg : Sig) (sf : Sec) :
    HRel strict LR (kCliRecv (Hs := Hs) A a0 f s x Y sg sf)
      (kCliRecv (Hs := Hs) A a0 f s' x Y sg sf) := by
  unfold kCliRecv
  rw [hs.eph]
  cases h : s.st.recs x with
  | none => rw [stEq_recs_none hs h]; cases s.eph x <;> exact .ret ⟨hs, rfl⟩
  | some r =>
    obtain ⟨r', h', hp, hro, -, hk⟩ := stEq_recs_some hs h
    cases he : s.eph x with
    | none => simp only [h']; exact .ret ⟨hs, rfl⟩
    | some pe =>
      simp only [h']
      have hiff : (r'.role = .initiator ∧ r'.key.isNone = true) ↔
          (r.role = .initiator ∧ r.key.isNone = true) := by
        rw [hro, isNone_eq_of_isSome_eq hk]
      by_cases hg : r.role = .initiator ∧ r.key.isNone = true
      · simp only [hg, hiff.2 hg, and_self, ↓reduceIte, hp]
        refine hrel_ltProg hs r.peer fun l s₁ s₁' h1 => ?_
        refine hrel_hsSecrets _ _ _ (.ret ⟨h1, rfl⟩)
          fun hk hC hS honC honS cht cht' sht sht' hcc hss => .fin hss fun sv => ?_
        simp only [h1.corrupt, h1.log]
        split_ifs
        · exact .fin hcc fun cf => hrel_appKeys _ _ _ _ (.ret ⟨h1, rfl⟩) fun k k' =>
            .ret ⟨kSetKey_stEq h1 x k k' _ _, rfl⟩
        · exact .ret ⟨h1, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg),
          ite_eq_right_of_eq_false _ _ (eq_false fun h2 => hg (hiff.1 h2))]
        exact .ret ⟨hs, rfl⟩

omit [DecidableEq Tr] in
theorem kSrvFin_rel {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (x : Inst) (cfin : Sec) :
    HRel strict LR (kSrvFin (Hs := Hs) A a0 s x cfin) (kSrvFin (Hs := Hs) A a0 s' x cfin) := by
  unfold kSrvFin
  rw [hs.srv]
  cases h : s.st.recs x with
  | none => rw [stEq_recs_none hs h]; cases s.srv x <;> exact .ret ⟨hs, rfl⟩
  | some r =>
    obtain ⟨r', h', hp, hro, -, hk⟩ := stEq_recs_some hs h
    cases hq : s.srv x with
    | none => simp only [h']; exact .ret ⟨hs, rfl⟩
    | some q =>
      simp only [h']
      have hiff : (r'.role = .responder ∧ r'.key.isNone = true ∧ cfin = q.2.2) ↔
          (r.role = .responder ∧ r.key.isNone = true ∧ cfin = q.2.2) := by
        rw [hro, isNone_eq_of_isSome_eq hk]
      by_cases hg : r.role = .responder ∧ r.key.isNone = true ∧ cfin = q.2.2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hg),
          ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 hg))]
        exact hrel_appKeys _ _ _ _ (.ret ⟨hs, rfl⟩) fun k k' =>
          .ret ⟨kSetKey_stEq hs x k k' _ _, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg),
          ite_eq_right_of_eq_false _ _ (eq_false fun h2 => hg (hiff.1 h2))]
        exact .ret ⟨hs, rfl⟩

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem stEq_poll {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') :
    StEq { s with st := (pollStep s.st).1 } { s' with st := (pollStep s'.st).1 } ∧
      (pollStep s'.st).2 = (pollStep s.st).2 := by
  have hn : s'.st.notices[s'.st.cursor]? = s.st.notices[s.st.cursor]? := by
    rw [hs.notices, hs.cursor]
  unfold pollStep
  rw [hn]
  cases s.st.notices[s.st.cursor]? with
  | none => exact ⟨hs, rfl⟩
  | some n =>
    refine ⟨⟨hs.lt, hs.eph, hs.srv, hs.log, hs.cnt, hs.done, hs.corrupt, hs.notices, ?_,
      hs.recs⟩, rfl⟩
    simp [hs.cursor]

theorem kAdv_rel (f : Bool) {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (e : TEv W Tr Sig Sec) :
    HRel strict LR (kAdv (Hs := Hs) A a0 f s e) (kAdv (Hs := Hs) A a0 f s' e) := by
  cases e with
  | idle => exact .ret ⟨hs, rfl⟩
  | poll =>
    simp only [kAdv]
    obtain ⟨h1, h2⟩ := stEq_poll hs
    exact .ret ⟨h1, by simp [h2]⟩
  | kdf z => exact .ret ⟨hs, rfl⟩
  | pub q =>
    simp only [kAdv]
    exact hrel_ltProg hs q fun l s₁ s₁' h1 => .ret ⟨h1, rfl⟩
  | corrupt q =>
    simp only [kAdv]
    rw [stEq_kPending hs q]
    split_ifs
    · exact .ret ⟨hs, rfl⟩
    · refine hrel_ltProg hs q fun l s₁ s₁' h1 => .ret ⟨⟨h1.lt, h1.eph, h1.srv, h1.log, h1.cnt,
        h1.done, ?_, h1.notices, h1.cursor, h1.recs⟩, rfl⟩
      simp [corruptStep, h1.corrupt]
  | hello sid pid => exact kHello_rel hs (sid, pid)
  | srvRecv sid pid X => exact kSrvRecv_rel A a0 hs (sid, pid) X
  | cliRecv sid pid Y sg sf => exact kCliRecv_rel A a0 f hs (sid, pid) Y sg sf
  | srvFin sid pid cfin => exact kSrvFin_rel A a0 hs (sid, pid) cfin

theorem addSession_none {K : Type} (t : St K) (x : Inst) (peer : PartyId) (role : Role)
    (h : t.recs x = none) :
    addSession t x peer role = { t with
      recs := Function.update t.recs x (some ⟨peer, role, .fresh, none⟩),
      notices := t.notices ++ [⟨x.1, x.2, peer, role⟩] } := by
  simp [addSession, h]

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHon_rel {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (h : HEv) :
    StEq (kHon s h).2 (kHon s' h).2 ∧
      OutEq (W := W) (VK := VK) (SK := SK) (Sig := Sig) (Sec := Sec) (.inl (kHon s h).1)
        (.inl (kHon s' h).1) := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    refine ⟨?_, Or.inl (by split_ifs <;> rfl)⟩
    cases hx : s.st.recs (sid, pid) with
    | none =>
      have hx' := stEq_recs_none hs hx
      have h2 : (s'.st.recs (sid, pid)).isNone = true := by simp [hx']
      have h1 : (none : Option (Rec (TKey Sec))).isNone = true := rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      simp only [addSession_none _ _ _ _ hx, addSession_none _ _ _ _ hx']
      refine ⟨hs.lt, hs.eph, hs.srv, hs.log, hs.cnt, hs.done, hs.corrupt, ?_, hs.cursor, ?_⟩
      · simp [hs.notices]
      · intro y
        by_cases hy : y = (sid, pid)
        · subst hy; simp [RecEq]
        · simp only [Function.update_of_ne hy]; exact hs.recs y
    | some r =>
      obtain ⟨r', hx', -⟩ := stEq_recs_some hs hx
      have h2 : ¬ (s'.st.recs (sid, pid)).isNone = true := by simp [hx']
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)),
        ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact hs
  | getKey sid pid =>
    simp only [kHon]
    exact ⟨hs, Or.inr ⟨_, _, (stEq_keyOf hs (sid, pid)).symm, rfl, rfl⟩⟩

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem HRel.bind' {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    {P : HProg W Tr Hs VK SK Sig Sec α} {P' : HProg W Tr Hs VK SK Sig Sec β}
    (h : HRel strict R P P') {f : α → HProg W Tr Hs VK SK Sig Sec γ}
    {g : β → HProg W Tr Hs VK SK Sig Sec δ} (hf : ∀ a b, R a b → HRel strict R' (f a) (g b)) :
    HRel strict R' (P.bind f) (P'.bind g) := by
  induction h with
  | ret hab => exact hf _ _ hab
  | ask _ ih => exact .ask fun a a' ha => ih a a' ha
  | keygen _ ih => exact .keygen fun l => ih l
  | sign _ ih => exact .sign fun s => ih s
  | fin hk _ ih => exact .fin hk fun v => ih v

/-- **No handler reads a key value except through `keyOf`, `done` and the Finished value.** An
activation of the handshake from two states that agree up to the values of the stored keys runs
the same program up to the answers to the reads of the keys at CAT, SAT, EAM, RM, CHT and SHT,
which differ in the key value only: it asks the same queries, generates and signs the same, and
continues from a Finished value in the same way whatever traffic secret the value was computed
under (a `fin` node takes any key, unless `strict` holds, when it takes equal keys). The values
of the keys at the four application-key names
reach the state through `kSetKey` alone, and the output through `getKey` alone. The states
returned agree up to the stored keys, and the outputs are equal except at `getKey`. -/
theorem hsStep_rel (f : Bool) {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s')
    (e : TOEv W Tr Sig Sec) :
    HRel strict (fun r r' => StEq r.1 r'.1 ∧ OutEq r.2 r'.2) (hsStep (Hs := Hs) A a0 f s e)
      (hsStep (Hs := Hs) A a0 f s' e) := by
  rcases e with h | e
  · exact .ret (kHon_rel hs h)
  · exact (kAdv_rel A a0 f hs e).bind' fun p p' hp => .ret ⟨hp.1, Or.inl (by rw [hp.2])⟩

end ReadingHandlers

section ReadingRuns

variable {W Tr Hs VK SK Sig Sec : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- **The reading property at run level.** Two activation programs related by `HRel True R`,
run against two oracles whose answers to the same query are coupled for `AnsEq True` and a
relation `T` of the oracle states, have coupled runs: the results are related by `R` and the
final oracle states by `T`.

The premise on the oracles holds at equal answers to every query but a read of the key at one of
the four application-key names (CAT, SAT, EAM, RM), and the premise on the programs is the one
step form with equal Finished values (`strict` is `True`): the answers to the reads of CHT and
SHT are equal, so the Finished values, which are computed from them, are equal. -/
theorem run_toAdv_rel {α β S S' : Type} {R : α → β → Prop} (T : S → S' → Prop)
    (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (O' : S' → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S'))
    (hO : ∀ g g' q, T g g' → CatCrypt.XDijkstra.Couples (O g q) (O' g' q)
      (fun x y => AnsEq True q x.1 y.1 ∧ T x.2 y.2))
    {P : HProg W Tr Hs VK SK Sig Sec α} {P' : HProg W Tr Hs VK SK Sig Sec β}
    (hP : HRel True R P P') (g : S) (g' : S') (hg : T g g') :
    CatCrypt.XDijkstra.Couples (OracleAdv.run O (P.toAdv A) g) (OracleAdv.run O' (P'.toAdv A) g')
      (fun x y => R x.1 y.1 ∧ T x.2 y.2) := by
  induction hP generalizing g g' with
  | ret h =>
    simp only [HProg.toAdv, OracleAdv.run_ret]
    exact CatCrypt.XDijkstra.Couples_pure ⟨h, hg⟩
  | ask _ ih =>
    simp only [HProg.toAdv, OracleAdv.run_query]
    exact CatCrypt.XDijkstra.Couples_bind (hO g g' _ hg) fun x y hxy =>
      ih x.1 y.1 hxy.1 x.2 y.2 hxy.2
  | keygen _ ih =>
    simp only [HProg.toAdv, OracleAdv.run_rand]
    refine CatCrypt.XDijkstra.Couples_bind (CatCrypt.XDijkstra.Couples_same _) fun b b' hb => ?_
    obtain rfl : b = b' := hb
    exact ih b g g' hg
  | sign _ ih =>
    simp only [HProg.toAdv, OracleAdv.run_rand]
    refine CatCrypt.XDijkstra.Couples_bind (CatCrypt.XDijkstra.Couples_same _) fun b b' hb => ?_
    obtain rfl : b = b' := hb
    exact ih b g g' hg
  | fin hk _ ih =>
    obtain rfl := hk trivial
    simp only [HProg.toAdv]
    exact ih _ g g' hg

variable [DecidableEq Tr] [DecidableEq Sec]

/-- **An activation of the handshake from two states that agree up to the stored keys**, run
against two oracles related as in `run_toAdv_rel`, has coupled runs: the states agree up to the
stored keys, the outputs agree up to the key that `getKey` answers, and the oracle states are
related by `T`. -/
theorem hsStep_run_rel {S S' : Type} (a0 : Tr) (f : Bool) (T : S → S' → Prop)
    (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (O' : S' → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S'))
    (hO : ∀ g g' q, T g g' → CatCrypt.XDijkstra.Couples (O g q) (O' g' q)
      (fun x y => AnsEq True q x.1 y.1 ∧ T x.2 y.2))
    {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (e : TOEv W Tr Sig Sec) (g : S) (g' : S')
    (hg : T g g') :
    CatCrypt.XDijkstra.Couples
      (OracleAdv.run O ((hsStep (Hs := Hs) A a0 f s e).toAdv A) g)
      (OracleAdv.run O' ((hsStep (Hs := Hs) A a0 f s' e).toAdv A) g')
      (fun x y => (StEq x.1.1 y.1.1 ∧ OutEq x.1.2 y.1.2) ∧ T x.2 y.2) :=
  run_toAdv_rel A T O O' hO (hsStep_rel A a0 f hs e) g g' hg

variable [DecidableEq W] [DecidableEq Hs] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Hs] in
/-- **A step of the handshake over two key-schedule games `G`, `G'` at two keys**, from two joint
states whose handshake states agree up to the stored keys, has coupled outcomes when the two oracles
answer as in `run_toAdv_rel`. The games enter through their oracles only; the premise `hO` is the
only property used. -/
theorem OstOver_rel (a0 : Tr) (G G' : KeyedGame (KQ W Tr Hs Sec) (KA W Tr Hs Sec)) (f : Bool)
    (key : G.Key) (key' : G'.Key) (T : G.State → G'.State → Prop)
    (hO : ∀ g g' q, T g g' → CatCrypt.XDijkstra.Couples
      (G.oracle key g q) (G'.oracle key' g' q) (fun x y => AnsEq True q x.1 y.1 ∧ T x.2 y.2))
    (σ : KRSt W Tr VK SK Sec × G.State) (σ' : KRSt W Tr VK SK Sec × G'.State)
    (hs : StEq σ.1 σ'.1) (hT : T σ.2 σ'.2) (e : TOEv W Tr Sig Sec) :
    CatCrypt.XDijkstra.Couples (OstOver A a0 G f key σ e) (OstOver A a0 G' f key' σ' e)
      (fun x y => OutEq x.1 y.1 ∧ StEq x.2.1 y.2.1 ∧ T x.2.2 y.2.2) := by
  unfold OstOver
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine CatCrypt.XDijkstra.Couples_bind
    (hsStep_run_rel A a0 f T _ _ hO hs e σ.2 σ'.2 hT) fun x y hxy => ?_
  exact CatCrypt.XDijkstra.Couples_pure ⟨hxy.1.2, hxy.1.1, hxy.2⟩

/-- **A step of the filtered or the real handshake over the ideal key-schedule game at two keys**,
from two joint states whose handshake states agree up to the stored keys, has coupled outcomes
when the two oracles of the game answer as in `run_toAdv_rel`. -/
theorem Ost_rel (f : Bool) (key key' : (gksIdeal (tlsInst π)).Key)
    (T : (gksIdeal (tlsInst π)).State → (gksIdeal (tlsInst π)).State → Prop)
    (hO : ∀ g g' q, T g g' → CatCrypt.XDijkstra.Couples
      ((gksIdeal (tlsInst π)).oracle key g q) ((gksIdeal (tlsInst π)).oracle key' g' q)
      (fun x y => AnsEq True q x.1 y.1 ∧ T x.2 y.2))
    (σ σ' : GSt VK SK π) (hs : StEq σ.1 σ'.1) (hT : T σ.2 σ'.2) (e : TOEv W Tr Sig Sec) :
    CatCrypt.XDijkstra.Couples (Ost A π f key σ e) (Ost A π f key' σ' e)
      (fun x y => OutEq x.1 y.1 ∧ StEq x.2.1 y.2.1 ∧ T x.2.2 y.2.2) := by
  exact OstOver_rel A π.F.a0 _ _ f key key' T hO σ σ' hs hT e

end ReadingRuns

/-! ## The state of the functionality against the state of the copy -/

section Link

variable {W Tr Hs VK SK Sig Sec : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- The record of a session of the copy and the record of the same session of the
functionality: same peer and role, key present in both or in neither, equal status while there
is no key, no status `completed` on the copy, and the key of a compromised session of the
functionality is the key of the copy. -/
structure RecLink (r r' : Rec (TKey Sec)) : Prop where
  peer : r'.peer = r.peer
  role : r'.role = r.role
  keyNone : r'.key.isNone = r.key.isNone
  status : r.key.isNone → r'.status = r.status
  copyStatus : r.status ≠ .completed
  compromised : r'.status = .compromised → r'.key = r.key
  keyed : r'.key.isSome → r'.status ≠ .fresh
  copyComp : r.status = .compromised → r.role = .responder

/-- The correspondence of two optional records. -/
def OptLink : Option (Rec (TKey Sec)) → Option (Rec (TKey Sec)) → Prop
  | none, none => True
  | some r, some r' => RecLink r r'
  | _, _ => False


/-- **The invariant of the functionality state against the copy of the simulator.** For a copy `s` of the handshake state and the state `t` of the functionality:
the corrupt parties agree; the record domains agree and the records correspond (`RecLink`); the copy has
a `done` value exactly at the sessions that hold a key; every session has a notice; a session that is
completed in the functionality and whose peer session has no key has neither party corrupt (the
refusal of `corrupt` by `kPending`); a compromised session of the functionality has a corrupt party
or a compromised copy; the `done` value of a client has its share and the `done` value of a server
is its `srv` entry; sessions with equal `done` values and both completed in the functionality hold
one key; and sessions with equal `done` values are compromised in the functionality together. -/
structure Link (s : KRSt W Tr VK SK Sec) (t : St (TKey Sec)) : Prop where
  corrupt : t.corrupt = s.st.corrupt
  recs : ∀ x, OptLink (s.st.recs x) (t.recs x)
  doneKey : ∀ x, (s.done x).isSome = (keyOf s.st x).isSome
  notice : ∀ x r, s.st.recs x = some r → ∃ n ∈ s.st.notices, n.sid = x.1 ∧ n.pid = x.2
  pend : ∀ x r r', s.st.recs x = some r → t.recs x = some r' → r'.status = .completed →
    (keyOf s.st (x.1, r.peer)).isNone → s.st.corrupt x.2 = false ∧ s.st.corrupt r.peer = false
  cert : ∀ x r r', s.st.recs x = some r → t.recs x = some r' → r'.status = .compromised →
    s.st.corrupt x.2 = true ∨ s.st.corrupt r.peer = true ∨ r.status = .compromised
  cli : ∀ x r d, s.st.recs x = some r → r.role = .initiator → s.done x = some d →
    ∃ (pe : ℕ × W) (Y : W) (vk : VK) (sg : Sig) (sf : Sec), s.eph x = some pe ∧
      d.2 = A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) vk) sg) sf
  doneSrv : ∀ x r d, s.st.recs x = some r → r.role = .responder → s.done x = some d →
    ∃ q, s.srv x = some q ∧ d = (q.2.1, q.1)
  partner : ∀ x y rx ry, t.recs x = some rx → t.recs y = some ry → rx.status = .completed →
    ry.status = .completed → s.done x = s.done y → (s.done x).isSome → keyOf t x = keyOf t y
  expo : ∀ x y rx ry, t.recs x = some rx → t.recs y = some ry → s.done x = s.done y →
    (s.done x).isSome → rx.status = .compromised → ry.status = .compromised


theorem optLink_none_left {s : Option (Rec (TKey Sec))} {u : Option (Rec (TKey Sec))}
    (h : OptLink s u) (hs : s = none) : u = none := by
  subst hs; cases u <;> simp [OptLink] at h ⊢

theorem optLink_some {a b : Option (Rec (TKey Sec))} (h : OptLink a b) {r : Rec (TKey Sec)}
    (ha : a = some r) : ∃ r', b = some r' ∧ RecLink r r' := by
  subst ha; cases b <;> simp [OptLink] at h ⊢; exact h

theorem optLink_some' {a b : Option (Rec (TKey Sec))} (h : OptLink a b) {r' : Rec (TKey Sec)}
    (hb : b = some r') : ∃ r, a = some r ∧ RecLink r r' := by
  subst hb; cases a <;> simp [OptLink] at h ⊢; exact h

theorem optLink_none {a b : Option (Rec (TKey Sec))} (h : OptLink a b) (ha : a = none) :
    b = none := by
  subst ha; cases b <;> simp [OptLink] at h ⊢

theorem optLink_none' {a b : Option (Rec (TKey Sec))} (h : OptLink a b) (hb : b = none) :
    a = none := by
  subst hb; cases a <;> simp [OptLink] at h ⊢

theorem optLink_isSome {a b : Option (Rec (TKey Sec))} (h : OptLink a b) :
    a.isSome = b.isSome := by
  cases a <;> cases b <;> simp [OptLink] at h ⊢

theorem RecLink.completed_key {r r' : Rec (TKey Sec)} (h : RecLink r r')
    (hc : r'.status = .completed) : r.key.isSome = true := by
  by_contra hn
  have : r.key.isNone = true := by simpa using hn
  exact h.copyStatus ((h.status this).symm.trans hc)


section LinkHon
variable [DecidableEq Tr] [DecidableEq Sec]

theorem keyOf_addSession_ne (t : St (TKey Sec)) (x y : Inst) (peer : PartyId) (role : Role)
    (hx : t.recs x = none) :
    keyOf (addSession t x peer role) y = keyOf t y := by
  unfold addSession CatCrypt.Crypto.UCTransparent.FAKE.keyOf
  have : ¬ (t.recs x).isSome = true := by simp [hx]
  rw [if_neg this]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [Function.update_of_ne hy]

theorem link_newSession {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t)
    (sid : SessionId) (pid peer : PartyId) (role : Role) :
    Link A (kHon s (.newSession sid pid peer role)).2 (honStep t (.newSession sid pid peer role)).1 := by
  by_cases hc : (s.st.recs (sid, pid)).isNone = true
  · have hs : s.st.recs (sid, pid) = none := by simpa using hc
    have ht : t.recs (sid, pid) = none := optLink_none (hL.recs _) hs
    have hd0 : s.done (sid, pid) = none := by
      have := hL.doneKey (sid, pid)
      simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hs] at this
      simpa using this
    have hkS := fun y => keyOf_addSession_ne s.st (sid, pid) y peer role hs
    have hkT := fun y => keyOf_addSession_ne t (sid, pid) y peer role ht
    simp only [kHon, honStep, if_pos hc]
    have hsA : (addSession s.st (sid, pid) peer role).recs =
        Function.update s.st.recs (sid, pid) (some ⟨peer, role, .fresh, none⟩) := by
      unfold addSession; rw [if_neg (by simp [hs])]
    have htA : (addSession t (sid, pid) peer role).recs =
        Function.update t.recs (sid, pid) (some ⟨peer, role, .fresh, none⟩) := by
      unfold addSession; rw [if_neg (by simp [ht])]
    have hsC : (addSession s.st (sid, pid) peer role).corrupt = s.st.corrupt := by
      unfold addSession; split_ifs <;> rfl
    have htC : (addSession t (sid, pid) peer role).corrupt = t.corrupt := by
      unfold addSession; split_ifs <;> rfl
    have hsN : (addSession s.st (sid, pid) peer role).notices =
        s.st.notices ++ [⟨sid, pid, peer, role⟩] := by
      unfold addSession; rw [if_neg (by simp [hs])]
    have hfr : RecLink (⟨peer, role, .fresh, none⟩ : Rec (TKey Sec)) ⟨peer, role, .fresh, none⟩ :=
      ⟨rfl, rfl, rfl, fun _ => rfl, by simp, fun h => absurd h (by simp), fun h => by simp at h, fun h => by simp at h⟩
    have hOld : ∀ y, y ≠ (sid, pid) →
        (addSession s.st (sid, pid) peer role).recs y = s.st.recs y ∧
        (addSession t (sid, pid) peer role).recs y = t.recs y := fun y hy => by
      rw [hsA, htA]; simp [Function.update_of_ne hy]
    have hNewS : (addSession s.st (sid, pid) peer role).recs (sid, pid) =
        some ⟨peer, role, .fresh, none⟩ := by rw [hsA]; simp
    have hNewT : (addSession t (sid, pid) peer role).recs (sid, pid) =
        some ⟨peer, role, .fresh, none⟩ := by rw [htA]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try dsimp only
    · exact htC.trans (hL.corrupt.trans hsC.symm)
    · intro y
      by_cases hy : y = (sid, pid)
      · subst hy; show OptLink ((addSession s.st _ peer role).recs _) ((addSession t _ peer role).recs _)
        rw [hNewS, hNewT]; exact hfr
      · show OptLink ((addSession s.st _ peer role).recs _) ((addSession t _ peer role).recs _)
        rw [(hOld y hy).1, (hOld y hy).2]; exact hL.recs y
    · intro y; exact (hL.doneKey y).trans (by rw [hkS y])
    · intro y r hy
      by_cases hyx : y = (sid, pid)
      · subst hyx
        refine ⟨⟨sid, pid, peer, role⟩, ?_, rfl, rfl⟩
        rw [hsN]; simp
      · rw [(hOld y hyx).1] at hy
        obtain ⟨n, hn, h1, h2⟩ := hL.notice y r hy
        exact ⟨n, by rw [hsN]; exact List.mem_append_left _ hn, h1, h2⟩
    · intro y r r' hy hy' hcomp hk
      by_cases hyx : y = (sid, pid)
      · subst hyx
        rw [hNewT] at hy'
        obtain rfl := Option.some.inj hy'
        exact absurd hcomp (by simp)
      · rw [(hOld y hyx).1] at hy
        rw [(hOld y hyx).2] at hy'
        have := hL.pend y r r' hy hy' hcomp (by rw [← hkS]; exact hk)
        rw [hsC]; exact this
    · intro y r r' hy hy' hcomp
      by_cases hyx : y = (sid, pid)
      · subst hyx
        rw [hNewT] at hy'
        obtain rfl := Option.some.inj hy'
        exact absurd hcomp (by simp)
      · rw [(hOld y hyx).1] at hy
        rw [(hOld y hyx).2] at hy'
        rw [hsC]; exact hL.cert y r r' hy hy' hcomp
    · intro y r d hy hr hd
      by_cases hyx : y = (sid, pid)
      · subst hyx; exact absurd hd (by simp [hd0])
      · rw [(hOld y hyx).1] at hy; exact hL.cli y r d hy hr hd
    · intro y r d hy hr hd
      by_cases hyx : y = (sid, pid)
      · subst hyx; exact absurd hd (by simp [hd0])
      · rw [(hOld y hyx).1] at hy; exact hL.doneSrv y r d hy hr hd
    · intro x y rx ry hx hy hrx hry hd hsome
      have hxn : x ≠ (sid, pid) := fun h => by subst h; simp [hd0] at hsome
      have hyn : y ≠ (sid, pid) := fun h => by subst h; rw [hd] at hsome; simp [hd0] at hsome
      rw [(hOld x hxn).2] at hx
      rw [(hOld y hyn).2] at hy
      have := hL.partner x y rx ry hx hy hrx hry hd hsome
      simpa [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hxn, hyn, (hOld x hxn).2, (hOld y hyn).2] using this
    · intro x y rx ry hx hy hd hsome
      have hxn : x ≠ (sid, pid) := fun h => by subst h; simp [hd0] at hsome
      have hyn : y ≠ (sid, pid) := fun h => by subst h; rw [hd] at hsome; simp [hd0] at hsome
      rw [(hOld x hxn).2] at hx
      rw [(hOld y hyn).2] at hy
      exact hL.expo x y rx ry hx hy hd hsome
  · have hs : (s.st.recs (sid, pid)).isSome = true := by cases h : s.st.recs (sid, pid) <;> simp_all
    have ht : (t.recs (sid, pid)).isSome = true := by rw [← optLink_isSome (hL.recs _)]; exact hs
    simp only [kHon, honStep, if_neg hc]
    simp only [addSession, ht, if_true]
    exact hL
end LinkHon


section LinkTame
variable [DecidableEq Tr] [DecidableEq Sec]

/-- **A tame step of the copy**: the records, corrupt parties, notices and `done` values are
unchanged, the shares already generated are kept, and the `srv` entry of a responder session
is kept or set from `none`. -/
structure Tame (s s' : KRSt W Tr VK SK Sec) : Prop where
  recs : s'.st.recs = s.st.recs
  corrupt : s'.st.corrupt = s.st.corrupt
  notices : s'.st.notices = s.st.notices
  done : s'.done = s.done
  eph : ∀ x p, s.eph x = some p → s'.eph x = some p
  srv : ∀ y, s'.srv y = s.srv y ∨
    (s.srv y = none ∧ ∃ r, s.st.recs y = some r ∧ r.role = .responder)

theorem Tame.keyOf {s s' : KRSt W Tr VK SK Sec} (h : Tame s s') (x : Inst) :
    keyOf s'.st x = keyOf s.st x := by
  simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h.recs]

theorem Link.tame {s s' : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t)
    (h : Tame s s') : Link A s' t where
  corrupt := h.corrupt ▸ hL.corrupt
  recs x := by rw [h.recs]; exact hL.recs x
  doneKey x := by rw [h.done, h.keyOf]; exact hL.doneKey x
  notice x r hx := by rw [h.recs] at hx; rw [h.notices]; exact hL.notice x r hx
  pend x r r' hx hx' hc hk := by
    rw [h.recs] at hx; rw [h.keyOf] at hk; rw [h.corrupt]; exact hL.pend x r r' hx hx' hc hk
  cert x r r' hx hx' hc := by
    rw [h.recs] at hx; rw [h.corrupt]; exact hL.cert x r r' hx hx' hc
  cli x r d hx hr hd := by
    rw [h.recs] at hx; rw [h.done] at hd
    obtain ⟨pe, Y, vk, sg, sf, he, ht⟩ := hL.cli x r d hx hr hd
    exact ⟨pe, Y, vk, sg, sf, h.eph x pe he, ht⟩
  doneSrv x r d hx hr hd := by
    rw [h.recs] at hx; rw [h.done] at hd
    obtain ⟨q, hq, hdq⟩ := hL.doneSrv x r d hx hr hd
    rcases h.srv x with e | ⟨e, -⟩
    · exact ⟨q, by rw [e]; exact hq, hdq⟩
    · rw [e] at hq; cases hq
  partner x y rx ry hx hy hrx hry hd hs := by
    rw [h.done] at hd hs; exact hL.partner x y rx ry hx hy hrx hry hd hs
  expo x y rx ry hx hy hd hs := by
    rw [h.done] at hd hs; exact hL.expo x y rx ry hx hy hd hs

end LinkTame


section TameHandlers
variable [DecidableEq Tr] [DecidableEq Sec] (a0 : Tr)

theorem Tame.refl (s : KRSt W Tr VK SK Sec) : Tame s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ => Or.inl rfl⟩

theorem Tame.trans {s s' s'' : KRSt W Tr VK SK Sec} (h : Tame s s') (h' : Tame s' s'') :
    Tame s s'' where
  recs := h'.recs.trans h.recs
  corrupt := h'.corrupt.trans h.corrupt
  notices := h'.notices.trans h.notices
  done := h'.done.trans h.done
  eph x p hp := h'.eph x p (h.eph x p hp)
  srv y := by
    rcases h'.srv y with ⟨e⟩ | ⟨e, r, hr, hro⟩
    · rcases h.srv y with e' | ⟨e', r, hr, hro⟩
      · exact Or.inl (e.trans e')
      · exact Or.inr ⟨e', r, hr, hro⟩
    · rcases h.srv y with e' | ⟨e', r, hr', hro'⟩
      · exact Or.inr ⟨e'.symm.trans e, r, by rw [← h.recs]; exact hr, hro⟩
      · exact Or.inr ⟨e', r, hr', hro'⟩

theorem kHello_tame (s : KRSt W Tr VK SK Sec) (x : Inst) :
    AllRet (fun r => Tame s r.1) (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact Tame.refl s
  simp only
  split_ifs
  · rcases he : s.eph x with _ | e
    · refine allOK_askShare _ _ (Tame.refl s) fun X => ?_
      refine ⟨rfl, rfl, rfl, rfl, fun y p hp => ?_, fun _ => Or.inl rfl⟩
      by_cases hy : y = x
      · subst hy; rw [he] at hp; cases hp
      · simpa [Function.update_of_ne hy] using hp
    · exact Tame.refl s
  · exact Tame.refl s
end TameHandlers


section LinkCorrupt
variable [DecidableEq Tr] [DecidableEq Sec]

theorem kPending_of {s : KRSt W Tr VK SK Sec} {pid : PartyId} {n : Notice}
    (hn : n ∈ s.st.notices) {r : Rec (TKey Sec)} (hr : s.st.recs (n.sid, n.pid) = some r)
    (hk : r.key.isSome = true) (hp : n.pid = pid ∨ r.peer = pid)
    (hk2 : (keyOf s.st (n.sid, r.peer)).isNone = true) : kPending s pid = true := by
  unfold kPending
  rw [List.any_eq_true]
  refine ⟨n, hn, ?_⟩
  rw [hr]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨hk, hp⟩, hk2⟩

/-- A step of the copy that corrupts `pid` and nothing else. -/
structure CorruptRel (s s' : KRSt W Tr VK SK Sec) (pid : PartyId) : Prop where
  recs : s'.st.recs = s.st.recs
  corrupt : s'.st.corrupt = Function.update s.st.corrupt pid true
  notices : s'.st.notices = s.st.notices
  done : s'.done = s.done
  srv : s'.srv = s.srv
  eph : s'.eph = s.eph

theorem link_corrupt {s s' : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t)
    (pid : PartyId) (hp : kPending s pid = false) (h : CorruptRel s s' pid) :
    Link A s' (corruptStep t pid) := by
  have hk : ∀ x, keyOf s'.st x = keyOf s.st x := fun x => by simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h.recs]
  have hc : (corruptStep t pid).corrupt = Function.update s.st.corrupt pid true := by
    simp only [corruptStep]; rw [hL.corrupt]
  have hmono : ∀ q, s.st.corrupt q = true → s'.st.corrupt q = true := fun q hq => by
    rw [h.corrupt]; by_cases hqp : q = pid
    · subst hqp; simp
    · simp [Function.update_of_ne hqp, hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc, h.corrupt]
  · intro x; rw [h.recs]; exact hL.recs x
  · intro x; rw [h.done, hk]; exact hL.doneKey x
  · intro x r hx; rw [h.recs] at hx; rw [h.notices]; exact hL.notice x r hx
  · intro x r r' hx hx' hcomp hkey
    rw [h.recs] at hx
    rw [hk] at hkey
    obtain ⟨c1, c2⟩ := hL.pend x r r' hx hx' hcomp hkey
    have hx'' : (corruptStep t pid).recs x = some r' := hx'
    have hkk : r.key.isSome = true := by
      obtain ⟨r0, hr0, hl⟩ := optLink_some' (hL.recs x) (show t.recs x = some r' from hx')
      rw [hx] at hr0; obtain rfl := Option.some.inj hr0
      exact hl.completed_key hcomp
    obtain ⟨n, hn, h1, h2⟩ := hL.notice x r hx
    have hnx : (n.sid, n.pid) = x := Prod.ext h1 h2
    have hkey' : (keyOf s.st (n.sid, r.peer)).isNone = true := by rw [h1]; exact hkey
    have hpp : pid ≠ x.2 ∧ pid ≠ r.peer := by
      constructor
      · intro hpe
        have := kPending_of (s := s) (pid := pid) hn (by rw [hnx]; exact hx) hkk (Or.inl (by rw [h2]; exact hpe.symm)) hkey'
        rw [hp] at this; cases this
      · intro hpe
        have := kPending_of (s := s) (pid := pid) hn (by rw [hnx]; exact hx) hkk (Or.inr hpe.symm) hkey'
        rw [hp] at this; cases this
    rw [h.corrupt]
    exact ⟨by rw [Function.update_of_ne (Ne.symm hpp.1)]; exact c1,
      by rw [Function.update_of_ne (Ne.symm hpp.2)]; exact c2⟩
  · intro x r r' hx hx' hcomp
    rw [h.recs] at hx
    rcases hL.cert x r r' hx hx' hcomp with c | c | c
    · exact Or.inl (hmono _ c)
    · exact Or.inr (Or.inl (hmono _ c))
    · exact Or.inr (Or.inr c)
  · intro x r d hx hr hd
    rw [h.recs] at hx; rw [h.done] at hd; rw [h.eph]; exact hL.cli x r d hx hr hd
  · intro x r d hx hr hd
    rw [h.recs] at hx; rw [h.done] at hd; rw [h.srv]; exact hL.doneSrv x r d hx hr hd
  · intro x y rx ry hx hy hrx hry hd hs
    rw [h.done] at hd hs; exact hL.partner x y rx ry hx hy hrx hry hd hs
  · intro x y rx ry hx hy hd hs
    rw [h.done] at hd hs; exact hL.expo x y rx ry hx hy hd hs
end LinkCorrupt


section LinkImp
variable [DecidableEq Tr] [DecidableEq Sec]

theorem link_setComp {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t) {x : Inst}
    {r r' : Rec (TKey Sec)} (hr : s.st.recs x = some r) (hr' : t.recs x = some r')
    (hk : r.key = none) (hro : r.role = .responder) :
    Link A { s with st := setRec s.st x { r with status := .compromised } }
      (setRec t x { r' with status := .compromised }) := by
  have hl : RecLink r r' := by
    obtain ⟨r0, h0, hl⟩ := optLink_some (hL.recs x) hr
    rw [hr'] at h0; obtain rfl := Option.some.inj h0; exact hl
  have hk' : r'.key = none := by
    have := hl.keyNone; rw [hk] at this; simpa using this
  have hd0 : s.done x = none := by
    have := hL.doneKey x
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hr, hk, Option.bind_some] at this
    simpa using this
  have hkey : ∀ y, keyOf (setRec s.st x { r with status := .compromised }) y = keyOf s.st y := by
    intro y; simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec]
    by_cases hy : y = x
    · subst hy; simp [hr]
    · simp [Function.update_of_ne hy]
  have hkeyT : ∀ y, keyOf (setRec t x { r' with status := .compromised }) y = keyOf t y := by
    intro y; simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec]
    by_cases hy : y = x
    · subst hy; simp [hr']
    · simp [Function.update_of_ne hy]
  have hS : ∀ y, y ≠ x → (setRec s.st x { r with status := .compromised }).recs y = s.st.recs y :=
    fun y hy => by simp [setRec, Function.update_of_ne hy]
  have hT : ∀ y, y ≠ x → (setRec t x { r' with status := .compromised }).recs y = t.recs y :=
    fun y hy => by simp [setRec, Function.update_of_ne hy]
  have hS0 : (setRec s.st x { r with status := .compromised }).recs x =
      some { r with status := .compromised } := by simp [setRec]
  have hT0 : (setRec t x { r' with status := .compromised }).recs x =
      some { r' with status := .compromised } := by simp [setRec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · simpa [setRec] using hL.corrupt
  · intro y
    by_cases hy : y = x
    · subst hy
      show OptLink ((setRec s.st y _).recs y) ((setRec t y _).recs y)
      rw [hS0, hT0]
      exact ⟨hl.peer, hl.role, hl.keyNone, fun _ => rfl, by simp, fun _ => by simp [hk, hk'], fun h => by simp [hk'] at h, fun _ => hro⟩
    · show OptLink ((setRec s.st x _).recs y) ((setRec t x _).recs y)
      rw [hS y hy, hT y hy]; exact hL.recs y
  · intro y; rw [hkey y]; exact hL.doneKey y
  · intro y r0 hy
    by_cases hyx : y = x
    · subst hyx; simpa [setRec] using hL.notice y r hr
    · have : s.st.recs y = some r0 := by rw [← hS y hyx]; exact hy
      simpa [setRec] using hL.notice y r0 this
  · intro y r0 r0' hy hy' hcomp hkk
    by_cases hyx : y = x
    · subst hyx; rw [hT0] at hy'; obtain rfl := Option.some.inj hy'; exact absurd hcomp (by simp)
    · rw [hS y hyx] at hy; rw [hT y hyx] at hy'
      simp only [setRec]
      exact hL.pend y r0 r0' hy hy' hcomp (by rw [← hkey]; exact hkk)
  · intro y r0 r0' hy hy' hcomp
    by_cases hyx : y = x
    · subst hyx; rw [hS0] at hy; obtain rfl := Option.some.inj hy
      exact Or.inr (Or.inr rfl)
    · rw [hS y hyx] at hy; rw [hT y hyx] at hy'
      simpa [setRec] using hL.cert y r0 r0' hy hy' hcomp
  · intro y r0 d hy hr0 hd
    by_cases hyx : y = x
    · subst hyx; rw [hd0] at hd; cases hd
    · rw [hS y hyx] at hy; exact hL.cli y r0 d hy hr0 hd
  · intro y r0 d hy hr0 hd
    by_cases hyx : y = x
    · subst hyx; rw [hd0] at hd; cases hd
    · rw [hS y hyx] at hy; exact hL.doneSrv y r0 d hy hr0 hd
  · intro y z ry rz hy hz hrx hrz hd hs
    have hyx : y ≠ x := fun h => by subst h; simp [hd0] at hs
    have hzx : z ≠ x := fun h => by subst h; rw [hd] at hs; simp [hd0] at hs
    rw [hT y hyx] at hy; rw [hT z hzx] at hz
    have := hL.partner y z ry rz hy hz hrx hrz hd hs
    rw [hkeyT, hkeyT]; exact this
  · intro y z ry rz hy hz hd hs
    have hyx : y ≠ x := fun h => by subst h; simp [hd0] at hs
    have hzx : z ≠ x := fun h => by subst h; rw [hd] at hs; simp [hd0] at hs
    rw [hT y hyx] at hy; rw [hT z hzx] at hz
    exact hL.expo y z ry rz hy hz hd hs
end LinkImp


section LinkImp2
variable [DecidableEq Tr] [DecidableEq Sec]

theorem link_imp {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t) (x : Inst) :
    Link A { s with st := impStepOf srvImp s.st x } (impStepOf srvImp t x) := by
  have hid : { s with st := s.st } = s := rfl
  cases hr : s.st.recs x with
  | none =>
    have ht := optLink_none (hL.recs x) hr
    simp only [impStepOf, hr, ht, hid]; exact hL
  | some r =>
    obtain ⟨r', hr', hl⟩ := optLink_some (hL.recs x) hr
    by_cases hi : srvImp r = true
    · have hi' : srvImp r' = true := by
        simp only [srvImp, decide_eq_true_eq] at hi ⊢; rw [hl.role]; exact hi
      by_cases hc : r.status = .fresh ∧ r.key.isNone = true
      · have hc' : r'.status = .fresh ∧ r'.key.isNone = true :=
          ⟨(hl.status hc.2).trans hc.1, hl.keyNone.trans hc.2⟩
        simp only [impStepOf, hr, hr', hi, hi', if_true, impStep, hc, hc', and_self]
        exact link_setComp A hL hr hr' (by simpa using hc.2) (by simpa [srvImp] using hi)
      · have hc' : ¬ (r'.status = .fresh ∧ r'.key.isNone = true) := fun h =>
          hc ⟨(hl.status (hl.keyNone ▸ h.2)).symm.trans h.1, hl.keyNone ▸ h.2⟩
        simp only [impStepOf, hr, hr', hi, hi', if_true, impStep, hc, hc', if_false]
        exact hL
    · have hi' : ¬ srvImp r' = true := fun h => hi (by
        simp only [srvImp, decide_eq_true_eq] at h ⊢; rw [← hl.role]; exact h)
      simp only [impStepOf, hr, hr', hi, hi', if_false, hid]
      exact hL
end LinkImp2


section LinkComplete
variable [DecidableEq Tr] [DecidableEq Sec]

/-- The share of the client in an impersonated server session: a client share that a server session
compromised by `impersonate` answered. -/
def ImpShare (s : KRSt W Tr VK SK Sec) (c : Inst) (X : W) : Prop :=
  ∃ (z : Inst) (r : Rec (TKey Sec)) (q : Tr × KHd W Tr × Sec) (Y : W) (vk : VK) (sg : Sig)
    (sf : Sec), s.st.recs z = some r ∧ r.status = .compromised ∧ s.srv z = some q ∧ z.1 = c.1 ∧
    r.peer = c.2 ∧ q.1 = A.trSF (A.trCV (A.trCert (A.tr1 z.1 r.peer z.2 X Y) vk) sg) sf

/-- **No client share is the share of an impersonated server**: the predicate that the exclusion
of impersonated partners rests on. It is kept by every event but `hello`; a share that a later
`hello` generates equal to the share an impersonated server answered is a collision. -/
structure ImpClean (s : KRSt W Tr VK SK Sec) : Prop where
  shares : ∀ (c : Inst) (p : ℕ × W), s.eph c = some p → ¬ ImpShare A s c p.2
  compSrv : ∀ (x : Inst) (r : Rec (TKey Sec)), s.st.recs x = some r → r.status = .compromised →
    (s.srv x).isSome = true

theorem kSetKey_recs (s₁ : KRSt W Tr VK SK Sec) (x : Inst) (r : Rec (TKey Sec))
    (hr : s₁.st.recs x = some r) (k : TKey Sec) (h : KHd W Tr) (tr : Tr) :
    (kSetKey s₁ x k h tr).st.recs = Function.update s₁.st.recs x (some { r with key := some k }) ∧
    (kSetKey s₁ x k h tr).st.corrupt = s₁.st.corrupt ∧
    (kSetKey s₁ x k h tr).st.notices = s₁.st.notices ∧
    (kSetKey s₁ x k h tr).done = Function.update s₁.done x (some (h, tr)) ∧
    (kSetKey s₁ x k h tr).srv = s₁.srv ∧ (kSetKey s₁ x k h tr).eph = s₁.eph := by
  simp [kSetKey, hr, setRec]

end LinkComplete


section LinkInj

theorem trSF_inj (hT : TLSSquareGDH.TrInj A.toTrOps) {b c b' c' : PartyId} {X Y X' Y' : W}
    {vk vk' : VK} {sg sg' : Sig} {sf sf' : Sec} {sid sid' : SessionId}
    (h : A.trSF (A.trCV (A.trCert (A.tr1 sid b c X Y) vk) sg) sf =
      A.trSF (A.trCV (A.trCert (A.tr1 sid' b' c' X' Y') vk') sg') sf') :
    sid = sid' ∧ b = b' ∧ c = c' ∧ X = X' ∧ Y = Y' := by
  obtain ⟨h1, -⟩ := hT.2.2.2.1 _ _ _ _ h
  obtain ⟨h2, -⟩ := hT.2.2.1 _ _ _ _ h1
  obtain ⟨h3, -⟩ := hT.2.1 _ _ _ _ h2
  exact hT.1 _ _ _ _ _ _ _ _ _ _ h3

end LinkInj

section LinkClash
variable [DecidableEq Tr] [DecidableEq Sec]

/-- **An impersonated server and a client of the same transcript are excluded.** A server session
`xs` that was compromised by `impersonate` and answered the transcript `q.1` cannot have the
client share of the client session `c` at the same transcript when no client share is a share an
impersonated server answered. -/
theorem imp_clash (hT : TLSSquareGDH.TrInj A.toTrOps) {s : KRSt W Tr VK SK Sec}
    (hIc : ImpClean A s) {xs c : Inst} {rs : Rec (TKey Sec)} (hrs : s.st.recs xs = some rs)
    (hcomp : rs.status = .compromised) {q : Tr × KHd W Tr × Sec} (hq : s.srv xs = some q)
    {X Y : W} {vk : VK} {sg : Sig} {sf : Sec}
    (hform : q.1 = A.trSF (A.trCV (A.trCert (A.tr1 xs.1 rs.peer xs.2 X Y) vk) sg) sf)
    {pe : ℕ × W} (he : s.eph c = some pe) {Y' : W} {vk' : VK} {sg' : Sig} {sf' : Sec}
    {pc : PartyId}
    (htr : A.trSF (A.trCV (A.trCert (A.tr1 c.1 c.2 pc pe.2 Y') vk') sg') sf' = q.1)
    (hc1 : c.1 = xs.1) (hc2 : c.2 = rs.peer) : False := by
  rw [hform] at htr
  obtain ⟨-, -, -, hX, -⟩ := trSF_inj A hT htr
  exact hIc.shares c pe he ⟨xs, rs, q, Y, vk, sg, sf, hrs, hcomp, hq, hc1.symm, hc2.symm,
    by rw [hX]; exact hform⟩

end LinkClash


section LinkComplete2
variable [DecidableEq Tr] [DecidableEq Sec]

theorem role_ne (a b : Role) (h : a ≠ b) (hb : b = .responder) : a = .initiator := by
  subst hb; cases a <;> simp_all

theorem role_ne' (a b : Role) (h : a ≠ b) (hb : b = .initiator) : a = .responder := by
  subst hb; cases a <;> simp_all

/-- **The step of a completion** in the two states: the copy completes the session `x` at the key
`k`, the `done` value `(h, tr)`, and the functionality records the key `kv` and the status
`st'`, which is `compromised` with the table key at an exposed session, and `completed` otherwise,
with the key of every other session of the same `done` value. -/
theorem link_complete (hT : TLSSquareGDH.TrInj A.toTrOps) {s s₁ : KRSt W Tr VK SK Sec}
    {t : St (TKey Sec)} (hL : Link A s t) (hIc : ImpClean A s) (hs₁ : Tame s s₁) {x : Inst}
    {r : Rec (TKey Sec)} (hr : s.st.recs x = some r) (hkr : r.key = none) {k : TKey Sec}
    {h : KHd W Tr} {tr : Tr} (hI' : DoneInv A (kSetKey s₁ x k h tr))
    (hcli : r.role = .initiator → ∃ (pe : ℕ × W) (Y : W) (vk : VK) (sg : Sig) (sf : Sec),
      s.eph x = some pe ∧
        tr = A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) vk) sg) sf)
    (hsrv : r.role = .responder → ∃ q, s.srv x = some q ∧ h = q.2.1 ∧ tr = q.1)
    {r' : Rec (TKey Sec)} (hr' : t.recs x = some r') {kv : TKey Sec} {st' : Status}
    (hst : (st' = .compromised ∧ kv = k ∧ Exposed s.st x r) ∨
      (st' = .completed ∧ ¬ Exposed s.st x r ∧ ∀ z rz, z ≠ x → t.recs z = some rz →
        rz.status = .completed → s.done z = some (h, tr) → keyOf t z = some kv)) :
    Link A (kSetKey s₁ x k h tr) (setRec t x { r' with key := some kv, status := st' }) := by
  have hl : RecLink r r' := by
    obtain ⟨r0, h0, hl⟩ := optLink_some (hL.recs x) hr
    rw [hr'] at h0; obtain rfl := Option.some.inj h0; exact hl
  have hr1 : s₁.st.recs x = some r := by rw [hs₁.recs]; exact hr
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := kSetKey_recs s₁ x r hr1 k h tr
  rw [hs₁.recs] at e1
  rw [hs₁.corrupt] at e2
  rw [hs₁.notices] at e3
  rw [hs₁.done] at e4
  set s' := kSetKey s₁ x k h tr with hs'
  have hsK : ∀ y, y ≠ x → keyOf s'.st y = keyOf s.st y := fun y hy => by
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, e1, Function.update_of_ne hy]
  have hsKx : keyOf s'.st x = some k := by simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, e1]
  have hdx : s'.done x = some (h, tr) := by rw [e4]; simp
  have hdy : ∀ y, y ≠ x → s'.done y = s.done y := fun y hy => by rw [e4, Function.update_of_ne hy]
  have hrs : ∀ y, y ≠ x → s'.st.recs y = s.st.recs y := fun y hy => by
    rw [e1, Function.update_of_ne hy]
  have hrsx : s'.st.recs x = some { r with key := some k } := by rw [e1]; simp
  have hT0 : (setRec t x { r' with key := some kv, status := st' }).recs x =
      some { r' with key := some kv, status := st' } := by simp [setRec]
  have hTy : ∀ y, y ≠ x → (setRec t x { r' with key := some kv, status := st' }).recs y =
      t.recs y := fun y hy => by simp [setRec, Function.update_of_ne hy]
  have hTK : ∀ y, y ≠ x →
      keyOf (setRec t x { r' with key := some kv, status := st' }) y = keyOf t y := fun y hy => by
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hTy y hy]
  have hTKx : keyOf (setRec t x { r' with key := some kv, status := st' }) x = some kv := by
    simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hT0]
  have hd0 : s.done x = none := by
    have := hL.doneKey x
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hr, hkr, Option.bind_some] at this
    simpa using this
  have hst' : st' = .compromised ∨ st' = .completed := by rcases hst with h | h <;> simp [h.1]

  have hpair : ∀ z rz, z ≠ x → t.recs z = some rz → s.done z = some (h, tr) →
      ∃ rzc, s.st.recs z = some rzc ∧ RecLink rzc rz ∧ z = (x.1, r.peer) ∧ rzc.peer = x.2 ∧
        rzc.role ≠ r.role := by
    intro z rz hz hzt hdz
    obtain ⟨rzc, hrzc, hlz⟩ := optLink_some' (hL.recs z) hzt
    have := done_eq_partner A hT s' hI' (x := x) (y := z) (rx := { r with key := some k })
      (ry := rzc) hrsx (by rw [hrs z hz]; exact hrzc) hdx (by rw [hdy z hz]; exact hdz)
    rcases this with he | ⟨h1, h2, h3, h4⟩
    · exact absurd he.symm hz
    · exact ⟨rzc, hrzc, hlz, Prod.ext h1 h3.symm, h2, h4⟩
  have hzst : ∀ z rz rzc, s.st.recs z = some rzc → RecLink rzc rz → s.done z = some (h, tr) →
      rz.status = .compromised ∨ rz.status = .completed := by
    intro z rz rzc hrzc hlz hdz
    have hk := hL.doneKey z
    rw [hdz] at hk
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrzc, Option.bind_some, Option.isSome_some] at hk
    have h2 : rz.key.isSome = true := by
      have := hlz.keyNone
      rcases hk2 : rzc.key with _ | v
      · rw [hk2] at hk; simp at hk
      · rw [hk2] at this; simpa using this
    have := hlz.keyed h2
    cases hh : rz.status <;> simp_all
  have hexpo1 : st' = .compromised → ∀ z rz, z ≠ x → t.recs z = some rz →
      s.done z = some (h, tr) → rz.status = .compromised := by
    intro hc z rz hz hzt hdz
    have hex : Exposed s.st x r := by
      rcases hst with ⟨-, -, e⟩ | ⟨h2, -⟩
      · exact e
      · rw [h2] at hc; cases hc
    obtain ⟨rzc, hrzc, hlz, hzp, hpe, hrole⟩ := hpair z rz hz hzt hdz
    have hz2 : z.2 = r.peer := by rw [hzp]
    have hz1 : z.1 = x.1 := by rw [hzp]
    rcases hzst z rz rzc hrzc hlz hdz with h1 | h1
    · exact h1
    · exfalso
      have hk0 : (keyOf s.st (z.1, rzc.peer)).isNone = true := by
        have : (z.1, rzc.peer) = x := by rw [hz1, hpe]
        rw [this]; simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hr, hkr]
      obtain ⟨c1, c2⟩ := hL.pend z rzc rz hrzc hzt h1 hk0
      rw [hz2] at c1; rw [hpe] at c2
      simp only [Exposed] at hex
      rcases hex with e | e | e
      · rw [e] at c2; cases c2
      · rw [e] at c1; cases c1
      · have hro : r.role = .responder := hl.copyComp e
        have hri : rzc.role = .initiator := role_ne _ _ hrole hro
        obtain ⟨q, hq, hh, htr⟩ := hsrv hro
        obtain ⟨pe, Y, vk, sg, sf, he, ht⟩ := hL.cli z rzc (h, tr) hrzc hri hdz
        have hq' : s'.srv x = some q := by
          rw [e5]; rcases hs₁.srv x with e' | ⟨e', -⟩
          · rw [e']; exact hq
          · rw [e'] at hq; cases hq
        obtain ⟨r0, hr0, X, Y2, vk2, sg2, sf2, hform⟩ := hI'.1 x q hq'
        rw [hrsx] at hr0; obtain rfl := Option.some.inj hr0
        have hcs : cliSrv x { r with key := some k } = (r.peer, x.2) := by
          simp [cliSrv, hro]
        rw [hcs] at hform
        exact imp_clash A hT hIc hr e hq hform he (by rw [← htr]; exact ht.symm) hz1 hz2
  have hexpo2 : ∀ z rz, z ≠ x → t.recs z = some rz → s.done z = some (h, tr) →
      rz.status = .compromised → st' = .compromised := by
    intro z rz hz hzt hdz hcz
    rcases hst with ⟨hc, -⟩ | ⟨hc, hne, -⟩
    · exact hc
    · exfalso
      obtain ⟨rzc, hrzc, hlz, hzp, hpe, hrole⟩ := hpair z rz hz hzt hdz
      have hz2 : z.2 = r.peer := by rw [hzp]
      have hz1 : z.1 = x.1 := by rw [hzp]
      rcases hL.cert z rzc rz hrzc hzt hcz with e | e | e
      · exact hne (Or.inr (Or.inl (by rw [← hz2]; exact e)))
      · exact hne (Or.inl (by rw [← hpe]; exact e))
      · have hrz : rzc.role = .responder := hlz.copyComp e
        have hri : r.role = .initiator := role_ne _ _ hrole.symm hrz
        obtain ⟨q, hq, hdq⟩ := hL.doneSrv z rzc (h, tr) hrzc hrz hdz
        obtain ⟨pe, Y, vk, sg, sf, he, ht⟩ := hcli hri
        have hq' : s'.srv z = some q := by
          rw [e5]; rcases hs₁.srv z with e' | ⟨e', -⟩
          · rw [e']; exact hq
          · rw [e'] at hq; cases hq
        obtain ⟨r0, hr0, X, Y2, vk2, sg2, sf2, hform⟩ := hI'.1 z q hq'
        rw [hrs z hz, hrzc] at hr0; obtain rfl := Option.some.inj hr0
        have hcs : cliSrv z rzc = (rzc.peer, z.2) := by simp [cliSrv, hrz]
        rw [hcs] at hform
        have htq : tr = q.1 := (Prod.mk.injEq _ _ _ _ ▸ hdq).2
        exact imp_clash A hT hIc hrzc e hq hform he (by rw [← htq]; exact ht.symm) hz1.symm hpe.symm
  have hrl : RecLink { r with key := some k } { r' with key := some kv, status := st' } :=
    ⟨hl.peer, hl.role, by simp, fun h => by simp at h, hl.copyStatus,
      fun hc => by
        rcases hst with ⟨-, rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        · exact absurd hc (by simp),
      fun _ => by rcases hst' with h | h <;> simp [h],
      fun h => hl.copyComp h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show t.corrupt = s'.st.corrupt
    rw [e2]; exact hL.corrupt
  · intro y
    by_cases hy : y = x
    · subst hy; show OptLink (s'.st.recs y) ((setRec t y _).recs y)
      rw [hrsx, hT0]; exact hrl
    · show OptLink (s'.st.recs y) ((setRec t x _).recs y)
      rw [hrs y hy, hTy y hy]; exact hL.recs y
  · intro y
    by_cases hy : y = x
    · subst hy; rw [hdx, hsKx]; rfl
    · rw [hdy y hy, hsK y hy]; exact hL.doneKey y
  · intro y r0 hy0
    by_cases hy : y = x
    · subst hy; rw [e3]; exact hL.notice y r hr
    · rw [hrs y hy] at hy0; rw [e3]; exact hL.notice y r0 hy0
  · intro y r0 r0' hy0 hy0' hcomp hkk
    by_cases hy : y = x
    · subst hy
      rw [hrsx] at hy0; obtain rfl := Option.some.inj hy0
      rw [hT0] at hy0'; obtain rfl := Option.some.inj hy0'
      rcases hst with ⟨hc, -⟩ | ⟨-, hne, -⟩
      · exact absurd hcomp (by simp [hc])
      · simp only [Exposed, not_or, Bool.not_eq_true] at hne
        rw [e2]; exact ⟨hne.1, hne.2.1⟩
    · rw [hrs y hy] at hy0; rw [hTy y hy] at hy0'
      have hz : (y.1, r0.peer) ≠ x := fun he => by rw [he, hsKx] at hkk; simp at hkk
      rw [hsK _ hz] at hkk
      rw [e2]; exact hL.pend y r0 r0' hy0 hy0' hcomp hkk
  · intro y r0 r0' hy0 hy0' hcomp
    by_cases hy : y = x
    · subst hy
      rw [hrsx] at hy0; obtain rfl := Option.some.inj hy0
      rw [hT0] at hy0'; obtain rfl := Option.some.inj hy0'
      rcases hst with ⟨-, -, hex⟩ | ⟨hc, -⟩
      · rw [e2]; simpa [Exposed] using hex
      · exact absurd hcomp (by simp [hc])
    · rw [hrs y hy] at hy0; rw [hTy y hy] at hy0'
      rw [e2]; exact hL.cert y r0 r0' hy0 hy0' hcomp
  · intro y r0 d hy0 hr0 hd
    by_cases hy : y = x
    · subst hy
      rw [hrsx] at hy0; obtain rfl := Option.some.inj hy0
      rw [hdx] at hd; obtain rfl := Option.some.inj hd
      obtain ⟨pe, Y, vk, sg, sf, he, ht⟩ := hcli hr0
      exact ⟨pe, Y, vk, sg, sf, by rw [e6]; exact hs₁.eph _ _ he, ht⟩
    · rw [hrs y hy] at hy0; rw [hdy y hy] at hd
      obtain ⟨pe, Y, vk, sg, sf, he, ht⟩ := hL.cli y r0 d hy0 hr0 hd
      exact ⟨pe, Y, vk, sg, sf, by rw [e6]; exact hs₁.eph _ _ he, ht⟩
  · intro y r0 d hy0 hr0 hd
    by_cases hy : y = x
    · subst hy
      rw [hrsx] at hy0; obtain rfl := Option.some.inj hy0
      rw [hdx] at hd; obtain rfl := Option.some.inj hd
      obtain ⟨q, hq, hh, htr⟩ := hsrv hr0
      refine ⟨q, ?_, by rw [hh, htr]⟩
      rw [e5]; rcases hs₁.srv y with e | ⟨e, -⟩
      · rw [e]; exact hq
      · rw [e] at hq; cases hq
    · rw [hrs y hy] at hy0; rw [hdy y hy] at hd
      obtain ⟨q, hq, hdq⟩ := hL.doneSrv y r0 d hy0 hr0 hd
      refine ⟨q, ?_, hdq⟩
      rw [e5]; rcases hs₁.srv y with e | ⟨e, -⟩
      · rw [e]; exact hq
      · rw [e] at hq; cases hq
  · intro y z ry rz hy hz hry hrz hd hs
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx; subst hzx; rfl
    · subst hyx
      rw [hT0] at hy; obtain rfl := Option.some.inj hy
      rw [hTy z hzx] at hz
      have hdz : s.done z = some (h, tr) := by rw [← hdy z hzx, ← hd, hdx]
      rcases hst with ⟨hc, -⟩ | ⟨-, -, hkv⟩
      · exact absurd hry (by simp [hc])
      · rw [hTKx, hTK z hzx]; exact (hkv z rz hzx hz hrz hdz).symm
    · subst hzx
      rw [hT0] at hz; obtain rfl := Option.some.inj hz
      rw [hTy y hyx] at hy
      have hdz : s.done y = some (h, tr) := by rw [← hdy y hyx, hd, hdx]
      rcases hst with ⟨hc, -⟩ | ⟨-, -, hkv⟩
      · exact absurd hrz (by simp [hc])
      · rw [hTKx, hTK y hyx]; exact (hkv y ry hyx hy hry hdz)
    · rw [hTy y hyx] at hy; rw [hTy z hzx] at hz
      rw [hdy y hyx, hdy z hzx] at hd; rw [hdy y hyx] at hs
      rw [hTK y hyx, hTK z hzx]; exact hL.partner y z ry rz hy hz hry hrz hd hs
  · intro y z ry rz hy hz hd hs
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx; subst hzx; rw [hT0] at hy hz; rw [hy] at hz; obtain rfl := Option.some.inj hz; exact id
    · subst hyx
      rw [hT0] at hy; obtain rfl := Option.some.inj hy
      rw [hTy z hzx] at hz
      have hdz : s.done z = some (h, tr) := by rw [← hdy z hzx, ← hd, hdx]
      intro hc
      exact hexpo1 hc z rz hzx hz hdz
    · subst hzx
      rw [hT0] at hz; obtain rfl := Option.some.inj hz
      rw [hTy y hyx] at hy
      have hdz : s.done y = some (h, tr) := by rw [← hdy y hyx, hd, hdx]
      intro hc
      show st' = _
      exact hexpo2 y ry hyx hy hdz hc
    · rw [hTy y hyx] at hy; rw [hTy z hzx] at hz
      rw [hdy y hyx, hdy z hzx] at hd; rw [hdy y hyx] at hs
      exact hL.expo y z ry rz hy hz hd hs
end LinkComplete2


section TameHd0

theorem allOK_mono' {α : Type} (φ φ' : α → Prop) (ψ : PartyId → SK → Prop)
    (P : HProg W Tr Hs VK SK Sig Sec α) (hP : AllOK φ ψ P) (hf : ∀ a, φ a → φ' a) :
    AllOK φ' ψ P := by
  induction P with
  | ret a => exact hf a hP
  | ask q k ih => exact fun a => ih a (hP a)
  | keygen pid k ih => exact fun l => ih l (hP l)
  | sign pid sk t k ih => exact ⟨hP.1, fun s => ih s (hP.2 s)⟩
  | fin h key hon t k ih => exact fun v => ih v (hP v)
end TameHd0

section TameHd
variable [DecidableEq Tr] [DecidableEq Sec] (a0 : Tr)

/-- A tame step that also keeps the `srv` entries. -/
structure Tame0 (s s' : KRSt W Tr VK SK Sec) : Prop extends Tame s s' where
  srvEq : s'.srv = s.srv

theorem Tame0.refl (s : KRSt W Tr VK SK Sec) : Tame0 s s := ⟨Tame.refl s, rfl⟩

theorem Tame0.trans {s s' s'' : KRSt W Tr VK SK Sec} (h : Tame0 s s') (h' : Tame0 s' s'') :
    Tame0 s s'' := ⟨h.toTame.trans h'.toTame, h'.srvEq.trans h.srvEq⟩

theorem kHello_tame0 (s : KRSt W Tr VK SK Sec) (x : Inst) :
    AllRet (fun r => Tame0 s r.1 ∧ ∀ c p, s.eph c = none → r.1.eph c = some p → c = x)
      (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact ⟨Tame0.refl s, fun c p h1 h2 => by rw [h1] at h2; cases h2⟩
  simp only
  split_ifs
  · rcases he : s.eph x with _ | e
    · refine allOK_askShare _ _ ⟨Tame0.refl s, fun c p h1 h2 => by rw [h1] at h2; cases h2⟩
        fun X => ?_
      refine ⟨⟨⟨rfl, rfl, rfl, rfl, fun y p hp => ?_, fun _ => Or.inl rfl⟩, rfl⟩, fun c p h1 h2 => ?_⟩
      · by_cases hy : y = x
        · subst hy; rw [he] at hp; cases hp
        · simpa [Function.update_of_ne hy] using hp
      · by_contra hc
        simp [Function.update_of_ne hc, h1] at h2
    · exact ⟨Tame0.refl s, fun c p h1 h2 => by rw [h1] at h2; cases h2⟩
  · exact ⟨Tame0.refl s, fun c p h1 h2 => by rw [h1] at h2; cases h2⟩

theorem kAdv_rest (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec)
    (hc : ∀ pid, e ≠ .corrupt pid) (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    AllRet (fun r => Tame0 s r.1 ∧ ∀ c p, s.eph c = none → r.1.eph c = some p →
        ∃ sid pid, e = .hello sid pid ∧ c = (sid, pid))
      (kAdv (Hs := Hs) A a0 f s e) := by
  have hno : ∀ c p, s.eph c = none → s.eph c = some p → False := fun c p h1 h2 => by
    rw [h1] at h2; cases h2
  cases e with
  | idle => exact ⟨Tame0.refl s, fun c p h1 h2 => absurd h2 (by rw [h1]; simp)⟩
  | poll =>
    refine ⟨⟨⟨?_, ?_, ?_, rfl, fun _ _ h => h, fun _ => Or.inl rfl⟩, rfl⟩,
      fun c p h1 h2 => absurd h2 (by simp [h1])⟩
    all_goals (unfold pollStep; split <;> rfl)
  | kdf z => exact ⟨Tame0.refl s, fun c p h1 h2 => absurd h2 (by rw [h1]; simp)⟩
  | pub q =>
    simp only [kAdv]
    refine allOK_ltProg _ _ s q fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    exact ⟨⟨⟨by rw [hst], by rw [hst], by rw [hst], hdone, fun x p hp => by rw [heph]; exact hp,
      fun y => Or.inl (congrFun hsrv y)⟩, hsrv⟩, fun c p h1 h2 => absurd h2 (by rw [heph, h1]; simp)⟩
  | corrupt q => exact absurd rfl (hc q)
  | hello sid pid =>
    simp only [kAdv]
    refine allOK_mono' _ _ _ _ (kHello_tame0 s (sid, pid)) fun r hr => ⟨hr.1, fun c p h1 h2 =>
      ⟨sid, pid, rfl, hr.2 c p h1 h2⟩⟩
  | srvRecv sid pid X => exact absurd rfl (hs sid pid X)
  | cliRecv sid pid Y sg sf => exact absurd rfl (hcl sid pid Y sg sf)
  | srvFin sid pid cfin => exact absurd rfl (hf sid pid cfin)

end TameHd


section TameHd2
variable [DecidableEq Tr] [DecidableEq Sec] (a0 : Tr)

theorem tame0_of_lt {s s₁ : KRSt W Tr VK SK Sec} (hst : s₁.st = s.st) (hsrv : s₁.srv = s.srv)
    (heph : s₁.eph = s.eph) (hdone : s₁.done = s.done) : Tame0 s s₁ :=
  ⟨⟨by rw [hst], by rw [hst], by rw [hst], hdone, fun x p hp => by rw [heph]; exact hp,
    fun y => Or.inl (congrFun hsrv y)⟩, hsrv⟩

/-- The outcome of a completing handler: the state is tame, or it is the state of a tame step
with the key set at the session `x`, whose record has no key, with the transcript and the
handle of the handshake secret of the `done` value. -/
def CompOut (s s' : KRSt W Tr VK SK Sec) (x : Inst) : Prop :=
  (Tame0 s s' ∧ s'.eph = s.eph) ∨ ∃ (s₁ : KRSt W Tr VK SK Sec) (k : TKey Sec) (h : KHd W Tr) (tr : Tr)
    (r : Rec (TKey Sec)), Tame0 s s₁ ∧ s₁.eph = s.eph ∧ s' = kSetKey s₁ x k h tr ∧ s.st.recs x = some r ∧
    r.key = none ∧
    (r.role = .initiator → ∃ (pe : ℕ × W) (Y : W) (vk : VK) (sg : Sig) (sf : Sec),
      s.eph x = some pe ∧
        tr = A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) vk) sg) sf) ∧
    (r.role = .responder → ∃ q, s.srv x = some q ∧ h = q.2.1 ∧ tr = q.1)

theorem kCliRecv_out (f : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig) (sf : Sec) :
    AllRet (fun r => CompOut A s r.1 x) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact Or.inl ⟨Tame0.refl s, rfl⟩
  rcases he : s.eph x with _ | pe
  · exact Or.inl ⟨Tame0.refl s, rfl⟩
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s r.peer fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    have ht : Tame0 s s₁ := tame0_of_lt hst hsrv heph hdone
    refine allOK_hsSecrets _ _ _ _ _ (Or.inl ⟨ht, heph⟩) fun hk => ?_
    intro sv
    beta_reduce
    split_ifs
    · intro cf
      refine allOK_appKeys _ _ _ _ _ _ (Or.inl ⟨ht, heph⟩) fun k => ?_
      refine Or.inr ⟨s₁, k, hk.hs, _, r, ht, heph, rfl, hr, ?_, ?_, ?_⟩
      · exact (Option.isNone_iff_eq_none.mp hg.2)
      · intro _
        exact ⟨pe, Y, l.1, sg, sf, he, rfl⟩
      · intro hro; rw [hg.1] at hro; cases hro
    · exact Or.inl ⟨ht, heph⟩
  · exact Or.inl ⟨Tame0.refl s, rfl⟩

theorem kSrvFin_out (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    AllRet (fun r => CompOut A s r.1 x) (kSrvFin (Hs := Hs) A a0 s x cfin) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact Or.inl ⟨Tame0.refl s, rfl⟩
  rcases hs : s.srv x with _ | q
  · exact Or.inl ⟨Tame0.refl s, rfl⟩
  simp only
  split_ifs with hg
  · refine allOK_appKeys _ _ _ _ _ _ (Or.inl ⟨Tame0.refl s, rfl⟩) fun k => ?_
    refine Or.inr ⟨s, k, q.2.1, q.1, r, Tame0.refl s, rfl, rfl, hr, ?_, ?_, ?_⟩
    · exact (Option.isNone_iff_eq_none.mp hg.2.1)
    · intro hro; rw [hg.1] at hro; cases hro
    · intro _; exact ⟨q, hs, rfl, rfl⟩
  · exact Or.inl ⟨Tame0.refl s, rfl⟩

end TameHd2


section TameHd3
variable [DecidableEq Tr] [DecidableEq Sec] (a0 : Tr)

/-- The outcome of `kSrvRecv`: a tame step, and the `srv` entry of `x` is set from `none` to the
transcript of the received share `X`, no other entry changes. -/
structure SrvOut (s s' : KRSt W Tr VK SK Sec) (x : Inst) (X : W) : Prop where
  tame : Tame s s'
  eph : s'.eph = s.eph
  other : ∀ y, y ≠ x → s'.srv y = s.srv y
  new : ∀ q, s'.srv x = some q → s.srv x = some q ∨ (s.srv x = none ∧
    ∃ (rr : Rec (TKey Sec)) (Y : W) (vk : VK) (sg : Sig) (sf : Sec), s.st.recs x = some rr ∧
      q.1 = A.trSF (A.trCV (A.trCert (A.tr1 x.1 rr.peer x.2 X Y) vk) sg) sf)

theorem SrvOut.refl (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) : SrvOut A s s x X :=
  ⟨Tame.refl s, rfl, fun _ _ => rfl, fun q hq => Or.inl hq⟩

theorem kSrvRecv_out (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    AllRet (fun r => SrvOut A s r.1 x X) (kSrvRecv (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact SrvOut.refl A s x X
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s x.2 fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    have ht : Tame0 s s₁ := tame0_of_lt hst hsrv heph hdone
    have ht1 : SrvOut A s s₁ x X := ⟨ht.toTame, heph, fun y _ => congrFun hsrv y,
      fun q hq => Or.inl (by rw [← hsrv]; exact hq)⟩
    refine allOK_askShare _ _ ht1 fun Y => ⟨trivial, fun sg => ?_⟩
    have hT2 : Tame s { s₁ with cnt := s₁.cnt + 1 } := ⟨ht.recs, ht.corrupt, ht.notices, ht.done, ht.eph, ht.srv⟩
    have ht2 : SrvOut A s { s₁ with cnt := s₁.cnt + 1 } x X := ⟨hT2, heph, fun y _ => congrFun hsrv y,
      fun q hq => Or.inl (by rw [← hsrv]; exact hq)⟩
    refine allOK_hsSecrets _ _ _ _ _ ht2 fun hk => ?_
    intro sf cf
    have hsx : s.srv x = none := by
      have := hg.2.2; simpa using this
    refine ⟨⟨by simp [hst], by simp [hst], by simp [hst], hdone, fun y p hp => by simp [heph, hp], fun y => ?_⟩, by simp [heph], fun y hy => ?_, fun q hq => ?_⟩
    · by_cases hy : y = x
      · subst hy; exact Or.inr ⟨hsx, r, hr, hg.1⟩
      · simp [Function.update_of_ne hy, hsrv]
    · simp [Function.update_of_ne hy, hsrv]
    · simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      exact Or.inr ⟨hsx, r, Y, l.1, sg, sf, hr, by simp [hg.1]⟩
  · exact SrvOut.refl A s x X

end TameHd3


section TameHd4
variable [DecidableEq Tr] [DecidableEq Sec] (a0 : Tr)

theorem kCorrupt_out (f : Bool) (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (hp : kPending s pid = false) :
    AllRet (fun r => CorruptRel s r.1 pid)
      (kAdv (Hs := Hs) A a0 f s (.corrupt pid)) := by
  simp only [kAdv, hp, Bool.false_eq_true, if_false]
  refine allOK_ltProg _ _ s pid fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
  refine ⟨?_, ?_, ?_, hdone, hsrv, heph⟩
  · simp [corruptStep, hst]
  · simp [corruptStep, hst]
  · simp [corruptStep, hst]

end TameHd4


section ImpPres
variable [DecidableEq Tr] [DecidableEq Sec]

theorem impShare_of_tame0 {s s' : KRSt W Tr VK SK Sec} (h : Tame0 s s') {c : Inst} {X : W}
    (hs : ImpShare A s' c X) : ImpShare A s c X := by
  obtain ⟨z, r, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨z, r, q, Y, vk, sg, sf, by rw [← h.recs]; exact h1, h2, by rw [← h.srvEq]; exact h3,
    h4, h5, h6⟩

theorem impClean_tame0 {s s' : KRSt W Tr VK SK Sec} (hIc : ImpClean A s) (h : Tame0 s s')
    (hnew : ∀ c p, s.eph c = none → s'.eph c = some p → ¬ ImpShare A s' c p.2) :
    ImpClean A s' where
  shares c p hp := by
    cases he : s.eph c with
    | none => exact hnew c p he hp
    | some p0 =>
      have := h.eph c p0 he
      rw [this] at hp; obtain rfl := Option.some.inj hp
      exact fun hs => hIc.shares c p0 he (impShare_of_tame0 A h hs)
  compSrv x r hx hc := by
    rw [h.srvEq]; rw [h.recs] at hx; exact hIc.compSrv x r hx hc

theorem impClean_corrupt {s s' : KRSt W Tr VK SK Sec} {pid : PartyId} (hIc : ImpClean A s)
    (h : CorruptRel s s' pid) : ImpClean A s' where
  shares c p hp := by
    rw [h.eph] at hp
    intro hs
    obtain ⟨z, r, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := hs
    exact hIc.shares c p hp ⟨z, r, q, Y, vk, sg, sf, by rw [← h.recs]; exact h1, h2,
      by rw [← h.srv]; exact h3, h4, h5, h6⟩
  compSrv x r hx hc := by
    rw [h.srv]; rw [h.recs] at hx; exact hIc.compSrv x r hx hc

theorem impClean_kSetKey {s₁ : KRSt W Tr VK SK Sec} (hIc : ImpClean A s₁) {x : Inst}
    {r : Rec (TKey Sec)} (hr : s₁.st.recs x = some r) (k : TKey Sec) (h : KHd W Tr) (tr : Tr) :
    ImpClean A (kSetKey s₁ x k h tr) := by
  obtain ⟨e1, -, -, -, e5, e6⟩ := kSetKey_recs s₁ x r hr k h tr
  have hrec : ∀ z r0, (kSetKey s₁ x k h tr).st.recs z = some r0 →
      ∃ r1, s₁.st.recs z = some r1 ∧ r1.status = r0.status ∧ r1.peer = r0.peer := by
    intro z r0 hz
    rw [e1] at hz
    by_cases hzx : z = x
    · subst hzx; simp at hz; subst hz; exact ⟨r, hr, rfl, rfl⟩
    · rw [Function.update_of_ne hzx] at hz; exact ⟨r0, hz, rfl, rfl⟩
  constructor
  · intro c p hp hs
    rw [e6] at hp
    obtain ⟨z, r0, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := hs
    obtain ⟨r1, hr1, hs1, hp1⟩ := hrec z r0 h1
    rw [e5] at h3
    exact hIc.shares c p hp ⟨z, r1, q, Y, vk, sg, sf, hr1, by rw [hs1]; exact h2, h3, h4,
      by rw [hp1]; exact h5, by rw [hp1]; exact h6⟩
  · intro y r0 hy hc
    obtain ⟨r1, hr1, hs1, -⟩ := hrec y r0 hy
    rw [e5]; exact hIc.compSrv y r1 hr1 (by rw [hs1]; exact hc)

end ImpPres


section ImpPres2
variable [DecidableEq Tr] [DecidableEq Sec]

theorem impClean_hon {s : KRSt W Tr VK SK Sec} (hIc : ImpClean A s) (h : HEv) :
    ImpClean A (kHon s h).2 := by
  cases h with
  | getKey sid pid => exact hIc
  | newSession sid pid peer role =>
    simp only [kHon]
    by_cases hc : (s.st.recs (sid, pid)).isNone = true
    · rw [if_pos hc]
      have hs : s.st.recs (sid, pid) = none := by simpa using hc
      have hrec : ∀ z r0, (addSession s.st (sid, pid) peer role).recs z = some r0 →
          r0.status = .compromised →
          ∃ r1, s.st.recs z = some r1 ∧ r1.status = .compromised ∧ r1.peer = r0.peer := by
        intro z r0 hz hcomp
        unfold addSession at hz
        rw [if_neg (by simp [hs])] at hz
        by_cases hzx : z = (sid, pid)
        · subst hzx; simp at hz; subst hz; exact absurd hcomp (by simp)
        · simp only [Function.update_of_ne hzx] at hz; exact ⟨r0, hz, hcomp, rfl⟩
      constructor
      · intro c p hp hs'
        obtain ⟨z, r0, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := hs'
        obtain ⟨r1, hr1, hs1, hp1⟩ := hrec z r0 h1 h2
        exact hIc.shares c p hp ⟨z, r1, q, Y, vk, sg, sf, hr1, hs1, h3, h4,
          by rw [hp1]; exact h5, by rw [hp1]; exact h6⟩
      · intro y r0 hy hcomp
        obtain ⟨r1, hr1, hs1, -⟩ := hrec y r0 hy hcomp
        exact hIc.compSrv y r1 hr1 hs1
    · rw [if_neg hc]; exact hIc

end ImpPres2


section ImpPres3
variable [DecidableEq Tr] [DecidableEq Sec]

theorem impStepOf_recs_cases (t : St (TKey Sec)) (x z : Inst) (r0 : Rec (TKey Sec))
    (h : (impStepOf srvImp t x).recs z = some r0) :
    t.recs z = some r0 ∨ (z = x ∧ ∃ r, t.recs x = some r ∧ r0 = { r with status := .compromised }) := by
  unfold impStepOf at h
  cases hx : t.recs x with
  | none => rw [hx] at h; exact Or.inl h
  | some r =>
    rw [hx] at h
    dsimp only at h
    by_cases hi : srvImp r = true
    · rw [if_pos hi] at h
      unfold impStep at h
      rw [hx] at h
      dsimp only at h
      by_cases hc : r.status = .fresh ∧ r.key.isNone = true
      · rw [if_pos hc] at h
        by_cases hzx : z = x
        · subst hzx; simp [setRec] at h; exact Or.inr ⟨rfl, r, rfl, h.symm⟩
        · simp [setRec, Function.update_of_ne hzx] at h; exact Or.inl h
      · rw [if_neg hc] at h; exact Or.inl h
    · rw [if_neg hi] at h; exact Or.inl h

theorem impClean_imp [DecidableEq W] (hT : TLSSquareGDH.TrInj A.toTrOps) {s p : KRSt W Tr VK SK Sec}
    (hIc : ImpClean A s) {x : Inst} {X : W} (ho : SrvOut A s p x X)
    (hk : kImpersonated s x X = true) (hsome : (p.srv x).isSome = true) :
    ImpClean A { p with st := impStepOf srvImp p.st x } := by
  unfold kImpersonated at hk
  cases hr : s.st.recs x with
  | none => rw [hr] at hk; cases hk
  | some r =>
    rw [hr] at hk
    simp only [decide_eq_true_eq] at hk
    obtain ⟨-, -, hsn, hne⟩ := hk
    have hsx : s.srv x = none := by simpa using hsn
    constructor
    · intro c p0 hp hs
      obtain ⟨z, r0, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := hs
      have hp' : s.eph c = some p0 := by rw [← ho.eph]; exact hp
      rcases impStepOf_recs_cases _ _ _ _ h1 with h1 | ⟨hzx, rr, hrr, rfl⟩
      · have hs1 : s.st.recs z = some r0 := by rw [← ho.tame.recs]; exact h1
        have hzx : z ≠ x := fun e => by
          subst e
          have := hIc.compSrv z r0 hs1 h2
          rw [hsx] at this; simp at this
        have h3' : s.srv z = some q := by rw [← ho.other z hzx]; exact h3
        exact hIc.shares c p0 hp' ⟨z, r0, q, Y, vk, sg, sf, hs1, h2, h3', h4, h5, h6⟩
      · subst hzx
        have hrr' : s.st.recs z = some rr := by rw [← ho.tame.recs]; exact hrr
        rw [hr] at hrr'; obtain rfl := Option.some.inj hrr'
        rcases ho.new q h3 with hq | ⟨-, rr', Y', vk', sg', sf', hrr2, hq⟩
        · rw [hsx] at hq; cases hq
        · rw [hr] at hrr2; obtain rfl := Option.some.inj hrr2
          rw [hq] at h6
          obtain ⟨-, -, -, hX, -⟩ := trSF_inj A hT h6
          apply hne
          have hc : c = (z.1, r.peer) := Prod.ext h4.symm (by simpa using h5.symm)
          rw [← hc, hp']; simp [hX]
    · intro y r0 hy hc
      rcases impStepOf_recs_cases _ _ _ _ hy with h1 | ⟨hyx, rr, hrr, rfl⟩
      · have hs1 : s.st.recs y = some r0 := by rw [← ho.tame.recs]; exact h1
        have := hIc.compSrv y r0 hs1 hc
        show (p.srv y).isSome = true
        rcases ho.tame.srv y with e | ⟨e, -⟩
        · rw [e]; exact this
        · rw [e] at this; simp at this
      · subst hyx; exact hsome

end ImpPres3


section Assemble0
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem runKS_support_allRet {β : Type} (φ : KRSt W Tr VK SK Sec × β → Prop) (g : KGSt π)
    (P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β)) (hP : AllRet φ P) :
    ∀ z ∈ (runKS π g (P.toAdv A)).support, φ z.1 := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    exact support_run_toAdv A ((ksCopy π).oracle k) _ _ hP g y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact support_run_toAdv A ((ksCopy π).oracle k) _ _ hP g y hy

theorem simDeliver_tame {s s' : KRSt W Tr VK SK Sec} (h : Tame s s') (x : Inst)
    (o : TOut W VK SK Sig Sec) : simDeliver s s' x o = ((s', none), .inr o) := by
  unfold simDeliver
  split
  · rename_i r k d h1 h2 h3
    by_cases hc : r.key.isNone = true
    · exfalso
      have : keyOf s'.st x = keyOf s.st x := by simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h.recs]
      rw [this] at h2
      simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h1, Option.bind_some] at h2
      rw [h2] at hc; simp at hc
    · rw [if_neg hc]
  · rfl

theorem exposed_iff {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t) {x : Inst}
    {r r' : Rec (TKey Sec)} (hr : s.st.recs x = some r) (hkr : r.key = none)
    (hr' : t.recs x = some r') : Exposed t x r' ↔ Exposed s.st x r := by
  have hl : RecLink r r' := by
    obtain ⟨r0, h0, hl⟩ := optLink_some (hL.recs x) hr
    rw [hr'] at h0; obtain rfl := Option.some.inj h0; exact hl
  have hst : r'.status = r.status := hl.status (by simp [hkr])
  simp only [Exposed, hL.corrupt, hl.peer, hst]

theorem impClean_srvOut {s p : KRSt W Tr VK SK Sec} (hIc : ImpClean A s) {x : Inst} {X : W}
    (ho : SrvOut A s p x X) (hn : ¬ ((∃ r, s.st.recs x = some r ∧ r.status = .compromised) ∧
      (s.srv x).isNone = true)) : ImpClean A p := by
  have hsrv : ∀ y q, p.srv y = some q → s.srv y = some q ∨ (y = x ∧ s.srv x = none ∧
      ∃ (rr : Rec (TKey Sec)) (Y : W) (vk : VK) (sg : Sig) (sf : Sec), s.st.recs x = some rr ∧
        q.1 = A.trSF (A.trCV (A.trCert (A.tr1 x.1 rr.peer x.2 X Y) vk) sg) sf) := by
    intro y q hq
    by_cases hy : y = x
    · subst hy
      rcases ho.new q hq with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h1, h2⟩
    · rw [ho.other y hy] at hq; exact Or.inl hq
  constructor
  · intro c p0 hp hs
    obtain ⟨z, r0, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := hs
    have hp' : s.eph c = some p0 := by rw [← ho.eph]; exact hp
    have h1' : s.st.recs z = some r0 := by rw [← ho.tame.recs]; exact h1
    rcases hsrv z q h3 with h | ⟨rfl, hnone, -⟩
    · exact hIc.shares c p0 hp' ⟨z, r0, q, Y, vk, sg, sf, h1', h2, h, h4, h5, h6⟩
    · exfalso; exact hn ⟨⟨r0, h1', h2⟩, by simp [hnone]⟩
  · intro y r0 hy hc
    have h1' : s.st.recs y = some r0 := by rw [← ho.tame.recs]; exact hy
    have := hIc.compSrv y r0 h1' hc
    rcases ho.tame.srv y with e | ⟨e, -⟩
    · rw [e]; exact this
    · rw [e] at this; simp at this

end Assemble0


section Deliver
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- The state of the functionality after the decision `d` of the simulator and the fresh key
`kf`: a call of the functionality is a step of `F_AKEImp` with unlinked deliveries, an output
leaves it unchanged. -/
def tNext (t : St (TKey Sec)) (d : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) (kf : TKey Sec) :
    St (TKey Sec) :=
  match d with
  | .inl g => (fStepDI srvImp t g kf).1
  | .inr _ => t

end Deliver

section Pair
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- A session that completed at the same `done` value as the session `x` that completes now is
the session of the peer of `x` in the protocol session, with `x` as its peer and the other role. -/
theorem pair_of_done (hT : TLSSquareGDH.TrInj A.toTrOps) {s s₁ : KRSt W Tr VK SK Sec}
    (hs₁ : Tame s s₁) {x : Inst} {r : Rec (TKey Sec)} (hr : s.st.recs x = some r)
    {k : TKey Sec} {h : KHd W Tr} {tr : Tr} (hI' : DoneInv A (kSetKey s₁ x k h tr))
    {z : Inst} {rzc : Rec (TKey Sec)} (hz : z ≠ x) (hzr : s.st.recs z = some rzc)
    (hdz : s.done z = some (h, tr)) :
    z = (x.1, r.peer) ∧ rzc.peer = x.2 ∧ rzc.role ≠ r.role := by
  have hr1 : s₁.st.recs x = some r := by rw [hs₁.recs]; exact hr
  obtain ⟨e1, -, -, e4, -, -⟩ := kSetKey_recs s₁ x r hr1 k h tr
  rw [hs₁.recs] at e1
  rw [hs₁.done] at e4
  have hdx : (kSetKey s₁ x k h tr).done x = some (h, tr) := by rw [e4]; simp
  have hdy : (kSetKey s₁ x k h tr).done z = some (h, tr) := by
    rw [e4, Function.update_of_ne hz]; exact hdz
  have hrsx : (kSetKey s₁ x k h tr).st.recs x = some { r with key := some k } := by
    rw [e1]; simp
  have hrz : (kSetKey s₁ x k h tr).st.recs z = some rzc := by
    rw [e1, Function.update_of_ne hz]; exact hzr
  rcases done_eq_partner A hT _ hI' hrsx hrz hdx hdy with he | ⟨h1, h2, h3, h4⟩
  · exact absurd he.symm hz
  · exact ⟨Prod.ext h1 h3.symm, h2, h4⟩

end Pair


section Deliver2
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

theorem simDeliver_complete {s s₁ : KRSt W Tr VK SK Sec} {x : Inst} {r : Rec (TKey Sec)}
    (hs₁ : Tame s s₁) (hr : s.st.recs x = some r) (hkr : r.key = none) (k : TKey Sec)
    (h : KHd W Tr) (tr : Tr) (o : TOut W VK SK Sig Sec) :
    simDeliver s (kSetKey s₁ x k h tr) x o =
      ((kSetKey s₁ x k h tr, some o), .inl (.inr (
        if Exposed s.st x r then AEv.newKey x.1 x.2 k
        else if ((kSetKey s₁ x k h tr).done (x.1, r.peer)).all (· = (h, tr)) then
          AEv.newKey x.1 x.2 k
        else AEv.newKeyUnlinked x.1 x.2 k))) := by
  have hr1 : s₁.st.recs x = some r := by rw [hs₁.recs]; exact hr
  obtain ⟨e1, -, -, e4, -, -⟩ := kSetKey_recs s₁ x r hr1 k h tr
  have hk : keyOf (kSetKey s₁ x k h tr).st x = some k := by simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, e1]
  have hd : (kSetKey s₁ x k h tr).done x = some (h, tr) := by rw [e4]; simp
  unfold simDeliver
  rw [hr, hk, hd]
  simp [hkr]

theorem link_deliver (hT : TLSSquareGDH.TrInj A.toTrOps) {s s₁ : KRSt W Tr VK SK Sec}
    {t : St (TKey Sec)} (hL : Link A s t) (hIc : ImpClean A s) (hs₁ : Tame s s₁) {x : Inst}
    {r : Rec (TKey Sec)} (hr : s.st.recs x = some r) (hkr : r.key = none) {k : TKey Sec}
    {h : KHd W Tr} {tr : Tr} (hI' : DoneInv A (kSetKey s₁ x k h tr))
    (hcli : r.role = .initiator → ∃ (pe : ℕ × W) (Y : W) (vk : VK) (sg : Sig) (sf : Sec),
      s.eph x = some pe ∧
        tr = A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer pe.2 Y) vk) sg) sf)
    (hsrv : r.role = .responder → ∃ q, s.srv x = some q ∧ h = q.2.1 ∧ tr = q.1)
    (o : TOut W VK SK Sig Sec) (kf : TKey Sec) :
    Link A (kSetKey s₁ x k h tr)
      (tNext t (simDeliver s (kSetKey s₁ x k h tr) x o).2 kf) := by
  obtain ⟨r', hr', hl⟩ := optLink_some (hL.recs x) hr
  have hkr' : r'.key = none := by
    have := hl.keyNone; rw [hkr] at this; simpa using this
  rw [simDeliver_complete hs₁ hr hkr k h tr o]
  have hex := exposed_iff A hL hr hkr hr'
  simp only [tNext, fStepDI, advDI]
  by_cases hE : Exposed s.st x r
  · have hE' : Exposed t x r' := hex.2 hE
    simp only [hE, if_true, newKeyStep, hr', hkr', Option.isNone_none, newKeyVal, hE']
    exact link_complete A hT hL hIc hs₁ hr hkr hI' hcli hsrv hr' (kv := k) (st' := .compromised)
      (Or.inl ⟨rfl, rfl, hE⟩)
  · have hE' : ¬ Exposed t x r' := fun h => hE (hex.1 h)
    by_cases hall : ((kSetKey s₁ x k h tr).done (x.1, r.peer)).all (· = (h, tr)) = true
    · have hkv : ∀ z rz, z ≠ x → t.recs z = some rz → rz.status = .completed →
          s.done z = some (h, tr) → keyOf t z = some (newKeyVal t x r' k kf) := by
        intro z rz hz hzt hcz hdz
        obtain ⟨rzc, hrzc, hlz⟩ := optLink_some' (hL.recs z) hzt
        obtain ⟨hzp, hpe, hrole⟩ := pair_of_done A hT hs₁ hr hI' hz hrzc hdz
        have hkz : rz.key.isSome = true := by
          have := hlz.completed_key hcz
          have h2 := hlz.keyNone
          rcases hk2 : rzc.key with _ | v
          · rw [hk2] at this; simp at this
          · rw [hk2] at h2; simpa using h2
        have hP : Partner x r' rz := ⟨by rw [hlz.peer, hpe], by rw [hlz.role, hl.role]; exact hrole, hcz⟩
        have hpeer : (x.1, r'.peer) = z := by rw [hzp, hl.peer]
        simp only [newKeyVal, hE', if_false, hpeer, hzt, hP, if_true]
        simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hzt, Option.bind_some]
        rcases hk3 : rz.key with _ | v
        · rw [hk3] at hkz; simp at hkz
        · rfl
      simp only [hE, if_false, hall, if_true, newKeyStep, hr', hkr', Option.isNone_none, hE']
      exact link_complete A hT hL hIc hs₁ hr hkr hI' hcli hsrv hr' (kv := newKeyVal t x r' k kf)
        (st' := .completed) (Or.inr ⟨rfl, hE, hkv⟩)
    · have hkv : ∀ z rz, z ≠ x → t.recs z = some rz → rz.status = .completed →
          s.done z = some (h, tr) → keyOf t z = some kf := by
        intro z rz hz hzt hcz hdz
        obtain ⟨rzc, hrzc, hlz⟩ := optLink_some' (hL.recs z) hzt
        obtain ⟨hzp, -, -⟩ := pair_of_done A hT hs₁ hr hI' hz hrzc hdz
        exfalso; apply hall
        obtain ⟨e1, -, -, e4, -, -⟩ := kSetKey_recs s₁ x r (by rw [hs₁.recs]; exact hr) k h tr
        rw [hs₁.done] at e4
        rw [e4, ← hzp, Function.update_of_ne hz, hdz]; simp
      have hallf : ((kSetKey s₁ x k h tr).done (x.1, r.peer)).all (· = (h, tr)) = false := by
        simpa using hall
      simp only [hE, if_false, hallf, Bool.false_eq_true, newKeyFreshStep, hr', hkr',
        Option.isNone_none, hE', if_true]
      exact link_complete A hT hL hIc hs₁ hr hkr hI' hcli hsrv hr' (kv := kf)
        (st' := .completed) (Or.inr ⟨rfl, hE, hkv⟩)

end Deliver2


section WorldStep
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The joint invariant of the simulated world**: the invariant of `done` of the copy, the
correspondence `Link` of the copy and the functionality, and the exclusion of impersonated
partners `ImpClean`. -/
def World (s : KRSt W Tr VK SK Sec) (t : St (TKey Sec)) : Prop :=
  DoneInv A s ∧ Link A s t ∧ ImpClean A s

/-- **The freshness of the client shares** that `ImpClean` needs at a step: a client share that
the step generates is not a share that a server compromised by `impersonate` answered. A step
that violates it draws a share equal to an impersonated server's share, a collision that
`CollKS` records. -/
def FreshImp (s s' : KRSt W Tr VK SK Sec) : Prop :=
  ∀ (c : Inst) (p : ℕ × W), s.eph c = none → s'.eph c = some p → ¬ ImpShare A s c p.2

theorem world_inl (hT : TLSSquareGDH.TrInj A.toTrOps) {s : KRSt W Tr VK SK Sec}
    {t : St (TKey Sec)} (hw : World A s t) (h : HEv) (kf : TKey Sec) :
    World A (kHon s h).2 (fStepDI srvImp t (.inl h) kf).1 := by
  refine ⟨kHon_doneInv A s hw.1 h, ?_, impClean_hon A hw.2.2 h⟩
  cases h with
  | newSession sid pid peer role => exact link_newSession A hw.2.1 sid pid peer role
  | getKey sid pid => exact hw.2.1

end WorldStep


section WorldStep2
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

theorem world_compOut (hT : TLSSquareGDH.TrInj A.toTrOps) {s s' : KRSt W Tr VK SK Sec}
    {t : St (TKey Sec)} (hw : World A s t) {x : Inst} (hco : CompOut A s s' x)
    (o : TOut W VK SK Sig Sec) (hI' : DoneInv A (simDeliver s s' x o).1.1) (kf : TKey Sec) :
    World A (simDeliver s s' x o).1.1 (tNext t (simDeliver s s' x o).2 kf) := by
  rcases hco with ⟨ht, heph⟩ | ⟨s₁, k, h, tr, r, ht, heph, rfl, hr, hkr, hcli, hsrv⟩
  · rw [simDeliver_tame ht.toTame]
    refine ⟨?_, Link.tame A hw.2.1 ht.toTame, impClean_tame0 A hw.2.2 ht fun c p h1 h2 => ?_⟩
    · rw [simDeliver_tame ht.toTame] at hI'; exact hI'
    · rw [heph, h1] at h2; cases h2
  · rw [simDeliver_complete ht.toTame hr hkr k h tr o] at hI' ⊢
    have hIc1 : ImpClean A s₁ :=
      impClean_tame0 A hw.2.2 ht fun c p h1 h2 => by rw [heph, h1] at h2; cases h2
    refine ⟨hI', ?_, impClean_kSetKey A hIc1 (by rw [ht.recs]; exact hr) k h tr⟩
    have := link_deliver A hT hw.2.1 hw.2.2 ht.toTame hr hkr hI' hcli hsrv o kf
    rw [simDeliver_complete ht.toTame hr hkr k h tr o] at this
    exact this

end WorldStep2


section WorldStep3
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The joint invariant over the start of an activation of the simulator**: every outcome of
`simCoreKS`, followed by the step of the functionality that the decision calls with the fresh key
`kf`, keeps `World`. -/
theorem world_tame0 {s s' : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hw : World A s t)
    (ht : Tame0 s s') (hnew : ∀ c p0, s.eph c = none → s'.eph c = some p0 →
      ¬ ImpShare A s' c p0.2) (hDI : DoneInv A s') : World A s' t :=
  ⟨hDI, Link.tame A hw.2.1 ht.toTame, impClean_tame0 A hw.2.2 ht hnew⟩

/-- **A step of the core of the simulator keeps `World`** when the step is fresh. -/
theorem world_simCoreKS (hT : TLSSquareGDH.TrInj A.toTrOps)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hw : World A y.1.1 y.2)
    (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A π y.1 e).support, FreshImp A y.1.1 r.1.1 →
      ∀ kf, World A r.1.1 (tNext y.2 r.2 kf) := by
  intro r hr hF kf
  have hDI := simCoreKS_doneInv A π y.1 hw.1 e r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact world_inl A hT hw h kf
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact hw
      · have hp' : kPending y.1.1 pid = false := by simpa using hp
        simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        have ho := runKS_support_allRet A π (fun r => CorruptRel y.1.1 r.1 pid) y.1.2.1 _
          (kCorrupt_out A π.F.a0 true y.1.1 pid hp') p hp1
        refine ⟨hDI, ?_, impClean_corrupt A hw.2.2 ho⟩
        exact link_corrupt A hw.2.1 pid hp' ho
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => SrvOut A y.1.1 r.1 (sid, pid) X) y.1.2.1 _
        (kSrvRecv_out A π.F.a0 y.1.1 (sid, pid) X) p hp1
      by_cases hc : (kImpersonated y.1.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = true
      · simp only [hc, ↓reduceIte] at hDI ⊢
        have hk := (Bool.and_eq_true_iff.mp hc)
        exact ⟨hDI, link_imp A (Link.tame A hw.2.1 ho.tame) (sid, pid),
          impClean_imp A hT hw.2.2 ho hk.1 hk.2⟩
      · have hc' : (kImpersonated y.1.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = false := by
          simpa using hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte] at hDI ⊢
        refine ⟨hDI, Link.tame A hw.2.1 ho.tame, impClean_srvOut A hw.2.2 ho ?_⟩
        rintro ⟨⟨r0, h1, h2⟩, h3⟩
        have := hw.2.2.compSrv _ r0 h1 h2
        rw [Option.isNone_iff_eq_none] at h3; rw [h3] at this; simp at this
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have hco := runKS_support_allRet A π (fun r => CompOut A y.1.1 r.1 (sid, pid)) y.1.2.1 _
        (kCliRecv_out A π.F.a0 true y.1.1 (sid, pid) Y sg sf) p hp1
      exact world_compOut A hT hw hco p.1.2 hDI kf
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have hco := runKS_support_allRet A π (fun r => CompOut A y.1.1 r.1 (sid, pid)) y.1.2.1 _
        (kSrvFin_out A π.F.a0 y.1.1 (sid, pid) cfin) p hp1
      exact world_compOut A hT hw hco p.1.2 hDI kf
    | idle =>
      have hr0 := hr
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => Tame0 y.1.1 r.1 ∧ ∀ c p0, y.1.1.eph c = none →
          r.1.eph c = some p0 → ∃ sid pid, (TEv.idle  : TEv W Tr Sig Sec) = .hello sid pid ∧ c = (sid, pid))
        y.1.2.1 _ (kAdv_rest A π.F.a0 true y.1.1 _ (by simp) (by simp) (by simp) (by simp)) p hp1
      refine world_tame0 A hw ho.1 (fun c p0 h1 h2 h3 => ?_) hDI
      obtain ⟨sid, pid, he, -⟩ := ho.2 c p0 h1 h2
      cases he
    | poll =>
      have hr0 := hr
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => Tame0 y.1.1 r.1 ∧ ∀ c p0, y.1.1.eph c = none →
          r.1.eph c = some p0 → ∃ sid pid, (TEv.poll  : TEv W Tr Sig Sec) = .hello sid pid ∧ c = (sid, pid))
        y.1.2.1 _ (kAdv_rest A π.F.a0 true y.1.1 _ (by simp) (by simp) (by simp) (by simp)) p hp1
      refine world_tame0 A hw ho.1 (fun c p0 h1 h2 h3 => ?_) hDI
      obtain ⟨sid, pid, he, -⟩ := ho.2 c p0 h1 h2
      cases he
    | pub q =>
      have hr0 := hr
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => Tame0 y.1.1 r.1 ∧ ∀ c p0, y.1.1.eph c = none →
          r.1.eph c = some p0 → ∃ sid pid, (TEv.pub _ : TEv W Tr Sig Sec) = .hello sid pid ∧ c = (sid, pid))
        y.1.2.1 _ (kAdv_rest A π.F.a0 true y.1.1 _ (by simp) (by simp) (by simp) (by simp)) p hp1
      refine world_tame0 A hw ho.1 (fun c p0 h1 h2 h3 => ?_) hDI
      obtain ⟨sid, pid, he, -⟩ := ho.2 c p0 h1 h2
      cases he
    | hello sid pid =>
      have hr0 := hr
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => Tame0 y.1.1 r.1) y.1.2.1 _
        (allOK_mono' _ _ _ _ (kAdv_rest A π.F.a0 true y.1.1 (.hello sid pid) (by simp) (by simp)
          (by simp) (by simp)) fun r hr => hr.1) p hp1
      refine world_tame0 A hw ho (fun c p0 h1 h2 h3 => ?_) hDI
      exact hF c p0 h1 h2 (impShare_of_tame0 A ho h3)
    | kdf z =>
      have hr0 := hr
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => Tame0 y.1.1 r.1 ∧ ∀ c p0, y.1.1.eph c = none →
          r.1.eph c = some p0 → ∃ sid pid, (TEv.kdf _ : TEv W Tr Sig Sec) = .hello sid pid ∧ c = (sid, pid))
        y.1.2.1 _ (kAdv_rest A π.F.a0 true y.1.1 _ (by simp) (by simp) (by simp) (by simp)) p hp1
      refine world_tame0 A hw ho.1 (fun c p0 h1 h2 h3 => ?_) hDI
      obtain ⟨sid, pid, he, -⟩ := ho.2 c p0 h1 h2
      cases he

end WorldStep3


section WorldRuns
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A step of the simulated world as a distribution keeps `World`** when the step is fresh. -/
theorem world_simWorldP (hT : TLSSquareGDH.TrInj A.toTrOps)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hw : World A y.1.1 y.2)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simWorldP A π y e).support, FreshImp A y.1.1 z.1.1.1 → World A z.1.1.1 z.1.2 := by
  intro z hz hF
  simp only [simWorldP, PMF.support_bind, Set.mem_iUnion] at hz
  obtain ⟨r, hr, hz⟩ := hz
  rcases r with ⟨r1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨kf, -, rfl⟩ := hz
    exact world_simCoreKS A π hT y hw e _ hr hF kf
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact world_simCoreKS A π hT y hw e _ hr hF (Classical.arbitrary _)

/-- **A step of the simulated world keeps `World`** when the step is fresh. -/
theorem world_simOrc (hT : TLSSquareGDH.TrInj A.toTrOps)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hw : World A y.1.1 y.2)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simOrc A π y e).support, FreshImp A y.1.1 z.2.1.1 → World A z.2.1.1 z.2.2 := by
  intro z hz hF
  simp only [simOrc, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw', rfl⟩ := hz
  exact world_simWorldP A π hT y hw e w hw' hF

/-- **A flagged run keeps an invariant while the flag is unset.** If every transition that the
flag does not record keeps `W'`, then `W'` holds at the end of every run of `flagWhen bad O`
that ends with the flag unset. -/
theorem run_flagWhen_inv {σ D R β : Type} (O : σ → D → PMF (R × σ))
    (bad : σ → D → R × σ → Prop) [∀ s d x, Decidable (bad s d x)] (W' : σ → Prop)
    (hstep : ∀ s d, W' s → ∀ x ∈ (O s d).support, ¬ bad s d x → W' x.2)
    (B : OracleAdv D R β) (s : σ) (hs : W' s) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad O) B (s, false)).support,
      z.2.2 = false → W' z.2.1 := by
  have h := run_support_inv (OracleAdv.flagWhen bad O) (fun st => st.2 = false → W' st.1)
    (fun st d hst x hx hx2 => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨x₀, h₀, rfl⟩ := hx
      by_cases hb : st.2 = true
      · simp [hb] at hx2
      · have hb' : st.2 = false := by simpa using hb
        simp only [hb', Bool.false_or, decide_eq_false_iff_not] at hx2
        exact hstep st.1 d (hst hb') x₀ h₀ hx2) B (s, false) (fun _ => hs)
  exact fun z hz => h z hz

/-- **The joint invariant along a flagged run of the simulated world**: at the end of a run that
ends with the flag unset, the handshake state and the functionality state satisfy `World`, when
every step that the flag does not record is fresh. -/
theorem run_simOrc_world (hT : TLSSquareGDH.TrInj A.toTrOps) {β : Type}
    (bad : KSimSt π VK SK Sig × St (TKey Sec) → TOEv W Tr Sig Sec →
      TOOut W VK SK Sig Sec × (KSimSt π VK SK Sig × St (TKey Sec)) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hbad : ∀ s d x, ¬ bad s d x → FreshImp A s.1.1 x.2.1.1)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hy : World A y.1.1 y.2) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad (simOrc A π)) B (y, false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 :=
  run_flagWhen_inv (simOrc A π) bad (fun y => World A y.1.1 y.2)
    (fun s d hs x hx hb => world_simOrc A π hT s hs d x hx (hbad s d x hb)) B y hy

end WorldRuns


section WorldInit
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem link_init : Link A (kInit : KRSt W Tr VK SK Sec) (initSt : St (TKey Sec)) where
  corrupt := rfl
  recs x := by simp [kInit, initSt, OptLink]
  doneKey x := by simp [kInit, CatCrypt.Crypto.UCTransparent.FAKE.keyOf, initSt]
  notice x r h := by simp [kInit, initSt] at h
  pend x r r' h := by simp [kInit, initSt] at h
  cert x r r' h := by simp [kInit, initSt] at h
  cli x r d h := by simp [kInit, initSt] at h
  doneSrv x r d h := by simp [kInit, initSt] at h
  partner x y rx ry h := by simp [initSt] at h
  expo x y rx ry h := by simp [initSt] at h

theorem impClean_init : ImpClean A (kInit : KRSt W Tr VK SK Sec) where
  shares c p h := by simp [kInit] at h
  compSrv x r h := by simp [kInit, initSt] at h

theorem world_init : World A (kInit : KRSt W Tr VK SK Sec) (initSt : St (TKey Sec)) :=
  ⟨kInit_doneInv A, link_init A, impClean_init A⟩

/-- **The joint invariant over every flagged run of the simulated world** from the initial state
with the key of the copy put: the copy of the handshake and the functionality at the end of a run
with the flag unset satisfy `World`. -/
theorem run_simOrc_world_putW (hT : TLSSquareGDH.TrInj A.toTrOps)
    {β : Type} (key : (ksCopy π).Key)
    (bad : KSimSt π VK SK Sig × St (TKey Sec) → TOEv W Tr Sig Sec →
      TOOut W VK SK Sig Sec × (KSimSt π VK SK Sig × St (TKey Sec)) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hbad : ∀ s d x, ¬ bad s d x → FreshImp A s.1.1 x.2.1.1)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad (simOrc A π)) B
      (putW π key (simInitW A π), false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 :=
  run_simOrc_world A π hT bad hbad B _ (world_init A)

/-- The same from the initial state without the key put. -/
theorem run_simOrc_world_init (hT : TLSSquareGDH.TrInj A.toTrOps)
    {β : Type}
    (bad : KSimSt π VK SK Sig × St (TKey Sec) → TOEv W Tr Sig Sec →
      TOOut W VK SK Sig Sec × (KSimSt π VK SK Sig × St (TKey Sec)) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hbad : ∀ s d x, ¬ bad s d x → FreshImp A s.1.1 x.2.1.1)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad (simOrc A π)) B
      (simInitW A π, false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 :=
  run_simOrc_world A π hT bad hbad B _ (world_init A)

end WorldInit


section CollisionWire

open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (sodhSource sodhStep SodhSt sortH)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

section SrcList
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The parameters with the source replaced by the salted Diffie-Hellman source of `G`. -/
noncomputable def sodhOf : Par (ℕ × W) Unit W W Tr Hs Sec :=
  { π0 with src := sodhSource G π0.F.xhs π0.u }

/-- The generated exponents of the source in a state of the copy. -/
noncomputable def srcL (st : (ksCopy (sodhOf G π0)).State) : List Sc :=
  (st.2.2.2 (Ix.src KSName.KEM)).2.2.1


theorem sodhStep_inr_fst (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool) (σ : SodhSt Sc W Sec)
    (x : (ℕ × W) × Sec) : ∀ z ∈ (sodhStep G xhs u b σ (Sum.inr x)).support, z.2.1 = σ.1 := by
  intro z hz
  rcases h1 : σ.1[x.1.1]? with _ | e
  · simp only [sodhStep, h1, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  · rcases h2 : σ.1.findIdx? (fun y => decide (G.pub y = x.1.2)) with _ | j
    · simp only [sodhStep, h1, h2, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    · cases b
      · simp only [sodhStep, h1, h2, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        subst hz; rfl
      · rcases h3 : σ.2.2 (sortH G x.1 e j, x.2) with _ | v
        · simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_map, Set.mem_image] at hz
          obtain ⟨v, -, rfl⟩ := hz; rfl
        · simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_pure,
            Set.mem_singleton_iff] at hz
          subst hz; rfl

/-- The instance of the key-schedule game over the Diffie-Hellman source of `G`. -/
noncomputable abbrev IS : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec := tlsInst (sodhOf G π0)

theorem isum_src_own (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (m : KSName) (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    {x : (Σ _ : Ix KSName, CA KSName (ℕ × W) W Tr Hs Sec) ×
      isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))}
    (hx : x ∈ (isumOracle (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) s
      ⟨.src m, c⟩).support) :
    ∃ v, x.2 = Function.update s (.src m) v ∧
      (v.2.2.1 = (s (.src m)).2.2.1 ∨
        (c = .srcOwn () ∧ ∃ e, v.2.2.1 = (s (.src m)).2.2.1 ++ [e] ∧
          x.1 = ⟨.src m, .srcA (G.pub e)⟩)) := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := KSName) (L := String) (SH := ℕ × W) (SQ := Unit)
      (SA := W) (W := W) (A := Tr) (Hs := Hs) (Sec := Sec))
      ((((IS G π0).src m).game ((cfgIdeal (IS G π0)).s m)).oracle k) _ c r).mp hr
  subst hre
  refine ⟨(some k, x'.1.1, x'.2), rfl, ?_⟩
  cases c with
  | srcOwn sq =>
    simp only [srcAdapt] at hx'
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
    obtain ⟨y, hy, hx'⟩ := hx'
    have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) _ (Sum.inl sq)).support := hy
    simp only [sodhStep, PMF.support_map, Set.mem_image] at hy'
    obtain ⟨e, -, rfl⟩ := hy'
    erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    exact Or.inr ⟨rfl, e, rfl, rfl⟩
  | srcXtr sh salt =>
    simp only [srcAdapt] at hx'
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
    obtain ⟨y, hy, hx'⟩ := hx'
    have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) _
        (Sum.inr (sh, salt))).support := hy
    have h1 := sodhStep_inr_fst G π0.F.xhs π0.u _ _ _ y hy'
    left
    rcases hyy : y.1 with a' | r <;> rw [hyy] at hx' <;>
      (erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'; subst hx'; exact h1)
  | _ =>
    simp only [srcAdapt, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    exact Or.inl rfl

/-- The generated exponents of the source in a state of the indexed sum. -/
noncomputable def srcI (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) :
    List Sc := (s (Ix.src KSName.KEM)).2.2.1

/-- **A step of the hub** leaves the generated exponents unchanged, or appends one at an own query
of the source. -/
theorem hubOrc_srcI (o : Option Bool)
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (y : HA KSName (ℕ × W) W Tr Hs Sec ×
      (Option Bool × isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))))
    (hy : y ∈ (hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames) (o, s) q).support) :
    srcI G π0 y.2.2 = srcI G π0 s ∨ (q = ⟨.src .KEM, .srcOwn ()⟩ ∧ ∃ e,
      srcI G π0 y.2.2 = srcI G π0 s ++ [e] ∧ y.1 = ⟨.src .KEM, .srcA (G.pub e)⟩) := by
  rcases hubOrc_cases _ _ _ o s q y hy with ⟨-, x, hx, rfl⟩ | ⟨b, -, rfl⟩
  · obtain ⟨i, c⟩ := q
    rcases i with _ | n | n
    · obtain ⟨r, -, -, h2⟩ := isum_hash_step _ _ _ s c hx
      left
      simp only [srcI, h2]
      rw [Function.update_of_ne (by simp)]
    · obtain ⟨r, -, -, h2⟩ := isum_key_step _ _ _ s n c hx
      left
      simp only [srcI, h2]
      rw [Function.update_of_ne (by simp)]
    · obtain ⟨v, h2, h3⟩ := isum_src_own G π0 s n c hx
      by_cases hn : n = KSName.KEM
      · subst hn
        rcases h3 with h3 | ⟨hc, e, he, hx1⟩
        · left
          simpa [srcI, h2] using h3
        · right
          subst hc
          refine ⟨rfl, e, ?_, hx1⟩
          simpa [srcI, h2] using he
      · left
        simp only [srcI, h2]
        rw [Function.update_of_ne (by simpa [eq_comm] using hn)]
  · left; rfl

end SrcList

section NoOwn

variable {N L SH SQ SA W A Hs Sec : Type}

/-- A query of the source's own. -/
def IsOwn : HQ N L SH SQ W A Hs Sec → Prop
  | ⟨.src _, .srcOwn _⟩ => True
  | _ => False

/-- A program none of whose queries is a query of the source's own. -/
def NoOwn {α : Type} : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) α → Prop
  | .ret _ => True
  | .rand _ k => ∀ x, NoOwn (k x)
  | .query q k => ¬ IsOwn q ∧ ∀ a, NoOwn (k a)

theorem noOwn_refuse : NoOwn (refuse : Pg N L SH SQ SA W A Hs Sec) := trivial

theorem noOwn_setK (h : GH N SH A) (hon : Bool) (v : Sec) :
    NoOwn (setK (SQ := SQ) (SA := SA) (L := L) (W := W) (Hs := Hs) h hon v) :=
  ⟨by simp [IsOwn], fun _ => trivial⟩

theorem noOwn_hasK (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) (hk : NoOwn k) :
    NoOwn (hasK h k) := by
  refine ⟨by simp [IsOwn], fun a => ?_⟩
  beta_reduce
  split
  exacts [hk, trivial]

theorem noOwn_getK (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ s b, NoOwn (k s b)) : NoOwn (getK h k) := by
  refine ⟨by simp [IsOwn], fun a => ?_⟩
  beta_reduce
  split
  exacts [hk _ _, trivial]

theorem noOwn_evalK (h : GH N SH A) (x : DIn L W Hs) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ s b, NoOwn (k s b)) : NoOwn (evalK h x k) := by
  refine ⟨by simp [IsOwn], fun a => ?_⟩
  beta_reduce
  split
  exacts [hk _ _, trivial]

theorem noOwn_digK (a : A) (k : Hs → Pg N L SH SQ SA W A Hs Sec) (hk : ∀ d, NoOwn (k d)) :
    NoOwn (digK a k) := by
  refine ⟨by simp [IsOwn], fun x => ?_⟩
  beta_reduce
  split
  exacts [hk _, trivial]

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] (I : KDInst N L SH SQ SA W A Hs Sec)

theorem noOwn_doXtr (n : N) (h₁ h₂ : GH N SH A) : NoOwn (doXtr I n h₁ h₂) := by
  unfold doXtr
  split <;> (try split) <;> (try split) <;>
    first
    | exact noOwn_refuse
    | exact noOwn_evalK _ _ _ fun _ _ => noOwn_setK _ _ _
    | exact noOwn_getK _ _ fun _ _ => ⟨by simp [IsOwn], fun a => by
        dsimp only
        split
        · exact noOwn_setK _ _ _
        · exact noOwn_refuse⟩

theorem noOwn_doXpd (n : N) (h : GH N SH A) (x : A) : NoOwn (doXpd I n h x) := by
  unfold doXpd
  split <;> (try split) <;>
    first
    | exact noOwn_refuse
    | exact noOwn_hasK _ _ (noOwn_digK _ _ fun _ => by
          first
          | exact noOwn_evalK _ _ _ fun _ _ => noOwn_setK _ _ _
          | (split
             · exact noOwn_evalK _ _ _ fun _ _ => noOwn_setK _ _ _
             · exact noOwn_refuse))
end NoOwn

section SrcList
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A program without queries of the source's own keeps a function of the state that every other
query keeps. -/
theorem run_noOwn {S β α : Type}
    (orc : S → HQ KSName String (ℕ × W) Unit W Tr Hs Sec → PMF (HA KSName (ℕ × W) W Tr Hs Sec × S))
    (f : S → β) (hO : ∀ s q, ¬ IsOwn q → ∀ y ∈ (orc s q).support, f y.2 = f s)
    (P : OracleAdv (HQ KSName String (ℕ × W) Unit W Tr Hs Sec) (HA KSName (ℕ × W) W Tr Hs Sec) α)
    (hP : NoOwn P) (s : S) : ∀ z ∈ (OracleAdv.run orc P s).support, f z.2 = f s := by
  induction P generalizing s with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    rfl
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b (hP b) s z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact (ih y.1 (hP.2 y.1) y.2 z hz).trans (hO s d hP.1 y hy)

/-- A query of the layer of every name is forwarded, or answered by a program without queries of
the source's own. -/
theorem layer_step_cases (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec)
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec) :
    (layer I allN).step () q = fwd q ∨ NoOwn ((layer I allN).step () q) := by
  obtain ⟨i, c⟩ := q
  rcases i with _ | n | n <;>
    rcases c with ⟨h, hon, v⟩ | h | h | ⟨h, x⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | sq | ⟨sh, salt⟩
  all_goals first | exact Or.inl rfl | skip
  · by_cases hd : I.G.derived n = true
    · right
      simp only [layer, allN, hd, Bool.and_self, ↓reduceIte]
      exact noOwn_refuse
    · left
      simp [layer, allN, hd]
  · right
    simp only [layer, allN, ↓reduceIte]
    exact noOwn_doXtr I n h₁ h₂
  · right
    simp only [layer, allN, ↓reduceIte]
    exact noOwn_doXpd I n h a

/-- **A query of the copy of the key-schedule game** leaves the generated exponents of the source
unchanged, or, at an own query of the source, appends one and answers its share. -/
theorem ksCopy_srcL (st : (ksCopy (sodhOf G π0)).State)
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (z : HA KSName (ℕ × W) W Tr Hs Sec × (ksCopy (sodhOf G π0)).State)
    (hz : z ∈ ((ksCopy (sodhOf G π0)).oracle () st q).support) :
    srcL G π0 z.2 = srcL G π0 st ∨ (q = ⟨.src .KEM, .srcOwn ()⟩ ∧ ∃ e,
      srcL G π0 z.2 = srcL G π0 st ++ [e] ∧ z.1 = ⟨.src .KEM, .srcA (G.pub e)⟩) := by
  have hO : ∀ (s : Option Bool × isumState (compF (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames))) q', ¬ IsOwn q' → ∀ y ∈ (hubOrc (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames) s q').support, srcI G π0 y.2.2 = srcI G π0 s.2 := by
    intro s q' hq' y hy
    rcases hubOrc_srcI G π0 s.1 s.2 q' y hy with h | ⟨rfl, -⟩
    · exact h
    · exact absurd trivial hq'
  rcases outL_step_cases (I := IS G π0) q with hq | ⟨hq, -⟩
  · left
    have := ksOracle_refuse (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))
      hq st hz
    simp only [srcL, this]
  · obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames)) hq st hz
    rcases layer_step_cases (IS G π0) q with hl | hl
    · rw [hl, mem_run_fwd] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      rcases hubOrc_srcI G π0 st.2.2.1 st.2.2.2 q x hx with h | ⟨hqe, e, he, hx1⟩
      · left
        simp only [srcL, h2]
        exact h
      · right
        refine ⟨hqe, e, ?_, h1.trans hx1⟩
        simp only [srcL, h2]
        exact he
    · left
      have := run_noOwn _ (fun s => srcI G π0 s.2) hO _ hl st.2.2 w hw
      simp only [srcL, h2]
      exact this

end SrcList

section OwnCount

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- The charge of a query: one for a query of the source's own, zero for every other. -/
def ownC : KQ W Tr Hs Sec → ℕ
  | ⟨.src _, .srcOwn _⟩ => 1
  | _ => 0

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem hsSecrets_own {α : Type} (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (hf : (fail.toAdv A).IsQueryBoundBy ownC n)
    (hk : ∀ hs, ((k hs).toAdv A).IsQueryBoundBy ownC n) :
    ((hsSecrets a0 sh t1 fail k).toAdv A).IsQueryBoundBy ownC n := by
  unfold hsSecrets
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf
    fun _ _ => ?_
  exact hk _

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem appKeys_own {α : Type} (hHS : KHd W Tr) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (hf : (fail.toAdv A).IsQueryBoundBy ownC n)
    (hk : ∀ s, ((k s).toAdv A).IsQueryBoundBy ownC n) :
    ((appKeys a0 hHS tSF tCF fail k).toAdv A).IsQueryBoundBy ownC n := by
  unfold appKeys
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf fun _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [ownC]) (by omega) hf
    fun _ _ => ?_
  exact hk _

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem ltProg_own (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec
      (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec)) {n : ℕ}
    (h : ∀ l s', ((k l s').toAdv A).IsQueryBoundBy ownC n) :
    ((ltProg s pid k).toAdv A).IsQueryBoundBy ownC n := by
  unfold ltProg
  split
  · exact h _ _
  · exact keygen_isQueryBoundBy A _ _ fun l => h _ _

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kHello_own (s : KRSt W Tr VK SK Sec) (x : Inst) :
    ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A).IsQueryBoundBy ownC 1 := by
  unfold kHello
  split
  · split
    · split
      · trivial
      · exact ask_isQueryBoundBy A _ _ (r := 0) (e := 1) (by simp [ownC]) (by omega)
          fun a => by
            beta_reduce
            split
            · trivial
            · trivial
    · trivial
  · trivial

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem kSrvRecv_own (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A).IsQueryBoundBy ownC 1 := by
  unfold kSrvRecv
  split
  · split
    · refine ltProg_own A s _ _ fun l s₁ => ?_
      refine ask_isQueryBoundBy A _ _ (r := 0) (e := 1) (by simp [ownC]) (by omega) fun a => ?_
      beta_reduce
      split
      · refine sign_isQueryBoundBy A _ _ _ _ fun sg => ?_
        refine hsSecrets_own A a0 _ _ _ _ (n := 0) trivial fun hk => ?_
        exact fin_isQueryBoundBy A _ _ _ _ _ (fin_isQueryBoundBy A _ _ _ _ _ trivial)
      · trivial
    · trivial
  · trivial

end OwnCount

section OwnCount2

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem kCliRecv_own (filt : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W)
    (sg : Sig) (sf : Sec) :
    ((kCliRecv (Hs := Hs) A a0 filt s x Y sg sf).toAdv A).IsQueryBoundBy ownC 0 := by
  unfold kCliRecv
  split
  · split
    · refine ltProg_own A s _ _ fun l s₁ => ?_
      refine hsSecrets_own A a0 _ _ _ _ (n := 0) trivial fun hk => ?_
      refine fin_isQueryBoundBy A _ _ _ _ _ ?_
      split
      · refine fin_isQueryBoundBy A _ _ _ _ _ ?_
        exact appKeys_own A a0 _ _ _ _ _ (n := 0) trivial fun _ => trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq Tr] in
theorem kSrvFin_own (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    ((kSrvFin (Hs := Hs) (Sig := Sig) A a0 s x cfin).toAdv A).IsQueryBoundBy ownC 0 := by
  unfold kSrvFin
  split
  · split
    · exact appKeys_own A a0 _ _ _ _ _ (n := 0) trivial fun _ => trivial
    · trivial
  · trivial

/-- **An activation of the adversary port** asks at most one query of the source's own. -/
theorem kAdv_own (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    ((kAdv (Hs := Hs) A a0 filt s e).toAdv A).IsQueryBoundBy ownC 1 := by
  cases e with
  | idle => trivial
  | poll => trivial
  | pub pid =>
    simp only [kAdv]
    exact ltProg_own A s _ _ fun _ _ => trivial
  | corrupt pid =>
    simp only [kAdv]
    split
    · trivial
    · exact ltProg_own A s _ _ fun _ _ => trivial
  | hello sid pid => exact kHello_own A s _
  | srvRecv sid pid X => exact kSrvRecv_own A a0 s _ X
  | cliRecv sid pid Y sg sf => exact (kCliRecv_own A a0 filt s _ Y sg sf).mono (by omega)
  | srvFin sid pid cfin => exact (kSrvFin_own A a0 s _ cfin).mono (by omega)
  | kdf _ => trivial

end OwnCount2

section SrcList2
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A program asking at most `m` own queries of the source** appends at most `m` exponents. -/
theorem run_srcL_le {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (m : ℕ)
    (hP : P.IsQueryBoundBy ownC m) (st : (ksCopy (sodhOf G π0)).State) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      ∃ l, srcL G π0 z.2 = srcL G π0 st ++ l ∧ l.length ≤ m := by
  induction P generalizing m st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b m (hP b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hd, hk⟩ := hP
    rcases ksCopy_srcL G π0 st d y hy with h | ⟨rfl, e, he, -⟩
    · obtain ⟨l, hl, hlen⟩ := ih y.1 (m - ownC d) (hk y.1) y.2 z hz
      exact ⟨l, by rw [hl, h], by omega⟩
    · obtain ⟨l, hl, hlen⟩ := ih y.1 (m - ownC (⟨.src .KEM, .srcOwn ()⟩ : KQ W Tr Hs Sec))
        (hk y.1) y.2 z hz
      refine ⟨e :: l, by rw [hl, he]; simp, ?_⟩
      have : ownC (⟨.src .KEM, .srcOwn ()⟩ : KQ W Tr Hs Sec) = 1 := rfl
      simp only [this] at hd hlen
      simp only [List.length_cons]
      omega

/-- **A step of the copy of the simulator** appends at most one exponent. -/
theorem runKS_srcL_le {α : Type} (g : KGSt (sodhOf G π0))
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (m : ℕ)
    (hP : P.IsQueryBoundBy ownC m) :
    ∀ z ∈ (runKS (sodhOf G π0) g P).support,
      ∃ l, srcL G π0 z.2.2 = srcL G π0 g.2 ++ l ∧ l.length ≤ m := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    exact run_srcL_le G π0 P m hP g y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact run_srcL_le G π0 P m hP g y hy

end SrcList2

section SrcList3
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A step of the core of the simulator** appends at most one exponent to the source. -/
theorem simCoreKS_srcL (y : KSimSt (sodhOf G π0) VK SK Sig) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A (sodhOf G π0) y e).support,
      ∃ l, srcL G π0 r.1.2.1.2 = srcL G π0 y.2.1.2 ++ l ∧ l.length ≤ 1 := by
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨[], by simp, by simp⟩
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨[], by simp, by simp⟩
      · simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        exact runKS_srcL_le G π0 y.2.1 _ 1 (kAdv_own A _ true y.1 _) p hp1
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      obtain ⟨l, hl, hlen⟩ := runKS_srcL_le G π0 y.2.1 _ 1 (kSrvRecv_own A _ y.1 _ X) p hp1
      by_cases hc : (kImpersonated y.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨l, hl, hlen⟩
      · simp only [hc, ↓reduceIte]
        exact ⟨l, hl, hlen⟩
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_srcL_le G π0 y.2.1 _ 1 ((kCliRecv_own A _ true y.1 _ Y sg sf).mono (by omega))
        p hp1
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_srcL_le G π0 y.2.1 _ 1 ((kSrvFin_own A _ y.1 _ cfin).mono (by omega)) p hp1
    | _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_srcL_le G π0 y.2.1 _ 1 (kAdv_own A _ true y.1 _) p hp1
end SrcList3

section SrvDom
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The server sessions that have answered. -/
def SrvDom (s : KRSt W Tr VK SK Sec) : Set Inst := {z | (s.srv z).isSome = true}

theorem kHon_srv (s : KRSt W Tr VK SK Sec) (h : HEv) : (kHon s h).2.srv = s.srv := by
  cases h with
  | newSession sid pid peer role =>
    by_cases hh : (s.st.recs (sid, pid)).isNone = true <;> simp [kHon, hh]
  | getKey sid pid => rfl

theorem kSetKey_srv (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr) (t : Tr) :
    (kSetKey s x k h t).srv = s.srv := by
  unfold kSetKey; rfl

theorem simDeliver_srv (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec) :
    (simDeliver s₀ s₁ x o).1.1.srv = s₁.srv := by
  unfold simDeliver
  split
  · split_ifs <;> rfl
  · rfl

/-- **A step of the core of the simulator adds at most one server session** to those that have
answered: the session of a `srvRecv`. -/
theorem simCoreKS_srv (y : KSimSt π VK SK Sig) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A π y e).support, ∃ z0 : Inst, SrvDom r.1.1 ⊆ insert z0 (SrvDom y.1) := by
  intro r hr
  have key : ∀ (s' : KRSt W Tr VK SK Sec), s'.srv = y.1.srv → ∃ z0 : Inst,
      SrvDom s' ⊆ insert z0 (SrvDom y.1) := fun s' h =>
    ⟨(0, 0), fun z hz => Or.inr (by simpa [SrvDom, h] using hz)⟩
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact key _ (kHon_srv y.1 h)
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact key _ rfl
      · have hp' : kPending y.1 pid = false := by simpa using hp
        simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        have ho := runKS_support_allRet A π (fun r => CorruptRel y.1 r.1 pid) y.2.1 _
          (kCorrupt_out A π.F.a0 true y.1 pid hp') p hp1
        exact key _ ho.srv
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => SrvOut A y.1 r.1 (sid, pid) X) y.2.1 _
        (kSrvRecv_out A π.F.a0 y.1 (sid, pid) X) p hp1
      refine ⟨(sid, pid), fun z hz => ?_⟩
      by_cases hz0 : z = (sid, pid)
      · exact Or.inl hz0
      · right
        have h1 : (p.1.1.srv z) = y.1.srv z := ho.other z hz0
        simp only [SrvDom, Set.mem_setOf_eq] at hz ⊢
        split at hz
        · simpa [h1] using hz
        · simpa [h1] using hz
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have hco := runKS_support_allRet A π (fun r => CompOut A y.1 r.1 (sid, pid)) y.2.1 _
        (kCliRecv_out A π.F.a0 true y.1 (sid, pid) Y sg sf) p hp1
      have hsrv : p.1.1.srv = y.1.srv := by
        rcases hco with ⟨ht, -⟩ | ⟨s₁, k, h, tr, r, ht, -, hp2, -⟩
        · exact ht.srvEq
        · rw [hp2, kSetKey_srv]; exact ht.srvEq
      exact key _ ((simDeliver_srv y.1 p.1.1 _ p.1.2).trans hsrv)
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have hco := runKS_support_allRet A π (fun r => CompOut A y.1 r.1 (sid, pid)) y.2.1 _
        (kSrvFin_out A π.F.a0 y.1 (sid, pid) cfin) p hp1
      have hsrv : p.1.1.srv = y.1.srv := by
        rcases hco with ⟨ht, -⟩ | ⟨s₁, k, h, tr, r, ht, -, hp2, -⟩
        · exact ht.srvEq
        · rw [hp2, kSetKey_srv]; exact ht.srvEq
      exact key _ ((simDeliver_srv y.1 p.1.1 _ p.1.2).trans hsrv)
    | idle | poll | pub _ | kdf _ | hello _ _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => Tame0 y.1 r.1) y.2.1 _
        (allOK_mono' _ _ _ _ (kAdv_rest A π.F.a0 true y.1 _ (by simp) (by simp) (by simp) (by simp))
          fun r hr => hr.1) p hp1
      exact key _ ho.srvEq
end SrvDom

section Psi
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A step of the simulated world, read through its core. -/
theorem simOrc_core (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (z : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (hz : z ∈ (simOrc A (sodhOf G π0) y e).support) :
    ∃ r ∈ (simCoreKS A (sodhOf G π0) y.1 e).support, z.2.1.1 = r.1.1 ∧ z.2.1.2.1.2 = r.1.2.1.2 := by
  simp only [simOrc, simWorldP, PMF.support_map, PMF.support_bind, Set.mem_iUnion,
    Set.mem_image] at hz
  obtain ⟨w, ⟨r, hr, hw⟩, rfl⟩ := hz
  rcases r with ⟨r1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hw
    obtain ⟨kf, -, rfl⟩ := hw
    exact ⟨_, hr, rfl, rfl⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨_, hr, rfl, rfl⟩

/-- The number of shares at risk: the generated exponents and the server sessions that have
answered. -/
noncomputable def Psi (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : ℕ :=
  (srcL G π0 y.1.2.1.2).length + (SrvDom y.1.1).ncard

/-- The server sessions that have answered are finitely many. -/
def FinSrv (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : Prop := (SrvDom y.1.1).Finite

theorem simOrc_Psi (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (hy : FinSrv G π0 y)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simOrc A (sodhOf G π0) y e).support,
      FinSrv G π0 z.2 ∧ Psi G π0 z.2 ≤ Psi G π0 y + 2 := by
  intro z hz
  obtain ⟨r, hr, h1, h2⟩ := simOrc_core A G π0 y e z hz
  obtain ⟨l, hl, hlen⟩ := simCoreKS_srcL A G π0 y.1 e r hr
  obtain ⟨z0, hz0⟩ := simCoreKS_srv A (sodhOf G π0) y.1 e r hr
  have hfin : (SrvDom r.1.1).Finite := (hy.insert z0).subset hz0
  have hc : (SrvDom r.1.1).ncard ≤ (SrvDom y.1.1).ncard + 1 :=
    (Set.ncard_le_ncard hz0 (hy.insert z0)).trans (Set.ncard_insert_le z0 _)
  refine ⟨by simpa [FinSrv, h1] using hfin, ?_⟩
  simp only [Psi, h1, h2, hl, List.length_append]
  omega
end Psi

section SrcOwnDist
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem ksCopy_srcOwn_eq (st : (ksCopy (sodhOf G π0)).State) :
    (ksCopy (sodhOf G π0)).oracle () st ⟨.src .KEM, .srcOwn ()⟩ =
      (hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames) st.2.2
        ⟨.src .KEM, .srcOwn ()⟩).map fun x => (x.1, ((), (), x.2)) := by
  have hk : (IS G π0).G.kind KSName.KEM = .source := by
    simp [IS, tlsInst, tlsGraph, tlsKind]
  change OracleAdv.simOracle (outL (IS G π0)).impl
    (OracleAdv.simOracle (layer (IS G π0) allN).impl
      (hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) st _ = _
  simp only [OracleAdv.simOracle, OProt.impl, outL, layer, allN, fwd, hk, ite_true,
    OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl
end SrcOwnDist

section SrcOwnDist2
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem comp_src_own_ideal
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) :
    (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames) (.src .KEM)).oracle ()
        (s (.src .KEM)).2 (.srcOwn ()) =
      (PMF.uniformFintype Sc).map fun x =>
        (CA.srcA (G.pub x), ((), (srcI G π0 s ++ [x], (s (.src .KEM)).2.2.2))) := by
  show OracleAdv.simOracle srcAdapt.impl
    ((((IS G π0).src .KEM).game ((cfgIdeal (IS G π0)).s .KEM)).oracle ()) (s (.src .KEM)).2
      (.srcOwn ()) = _
  simp only [OracleAdv.simOracle, OProt.impl, srcAdapt, OracleAdv.bind, OracleAdv.run_query]
  have h0 : ((((IS G π0).src .KEM).game ((cfgIdeal (IS G π0)).s .KEM)).oracle ()
      (s (Ix.src KSName.KEM)).2.2 (Sum.inl ())) = (PMF.uniformFintype Sc).map fun x =>
        (Sum.inl (G.pub x), (srcI G π0 s ++ [x], (s (.src .KEM)).2.2.2)) := rfl
  erw [h0, PMF.bind_map, PMF.map_comp]
  rfl

theorem hubOrc_srcOwn_none
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) :
    hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames) (none, s)
        ⟨.src .KEM, .srcOwn ()⟩ =
      (PMF.uniformFintype Sc).map fun x =>
        (⟨.src .KEM, .srcA (G.pub x)⟩, (none,
          Function.update s (.src .KEM) (some (), (), srcI G π0 s ++ [x],
            (s (.src .KEM)).2.2.2))) := by
  unfold hubOrc
  rw [simOracle_latch_none]
  rw [isumOracle]
  rw [PMF.map_comp]
  unfold lazyStep
  have hk : ∀ o : Option (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)
      (.src .KEM)).Key, o.elim (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)
      (.src .KEM)).keyDist PMF.pure = PMF.pure () := fun o => by cases o <;> rfl
  rw [hk]
  erw [PMF.pure_bind]
  erw [comp_src_own_ideal G π0 s]
  erw [PMF.map_comp, PMF.map_comp]
  rfl

end SrcOwnDist2

section HelloFibre
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **An own query of the source against the copy** draws a uniform exponent and answers its
share, or, after the end of the game, answers the end and keeps the state. -/
theorem ksCopy_srcOwn_cases (st : (ksCopy (sodhOf G π0)).State) :
    (∃ stF : Sc → (ksCopy (sodhOf G π0)).State,
      (ksCopy (sodhOf G π0)).oracle () st ⟨.src .KEM, .srcOwn ()⟩ =
        (PMF.uniformFintype Sc).map (fun e => (⟨.src .KEM, .srcA (G.pub e)⟩, stF e)) ∧
      ∀ e, srcL G π0 (stF e) = srcL G π0 st ++ [e]) ∨
    ∃ b, (ksCopy (sodhOf G π0)).oracle () st ⟨.src .KEM, .srcOwn ()⟩ = PMF.pure (deadA b, st) := by
  obtain ⟨u1, u2, o, s⟩ := st
  cases u1; cases u2
  cases o with
  | none =>
    left
    refine ⟨fun e => ((), (), (none, Function.update s (.src .KEM) (some (), (),
      srcI G π0 s ++ [e], (s (.src .KEM)).2.2.2))), ?_, fun e => ?_⟩
    · erw [ksCopy_srcOwn_eq]
      simp only
      rw [hubOrc_srcOwn_none, PMF.map_comp]
      rfl
    · simp [srcL, srcI]
  | some b =>
    right
    refine ⟨b, ?_⟩
    erw [ksCopy_srcOwn_eq]
    simp only
    unfold hubOrc
    rw [simOracle_latch_some, PMF.pure_map]
    rfl
end HelloFibre

section HelloFibre2
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A `hello` draws a share that lies in a given list with probability at most the length of
the list over `|S|`.** -/
theorem hello_fibre (st : (ksCopy (sodhOf G π0)).State) (s : KRSt W Tr VK SK Sec) (x : Inst)
    (L : List W) :
    (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A) st).toOuterMeasure
      {z | ∃ c p, s.eph c = none ∧ z.1.1.eph c = some p ∧ p.2 ∈ L} ≤
        L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
  have hz0 : ∀ z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State,
      z.1.1 = s → z ∉ {z | ∃ c p, s.eph c = none ∧ z.1.1.eph c = some p ∧ p.2 ∈ L} := by
    rintro z hz ⟨c, p, h1, h2, -⟩
    rw [hz, h1] at h2
    cases h2
  have hret : ∀ a : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec, a.1 = s →
      (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
        (OracleAdv.ret a : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) _) st).toOuterMeasure
        {z | ∃ c p, s.eph c = none ∧ z.1.1.eph c = some p ∧ p.2 ∈ L} ≤
          L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
    intro a ha
    rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    rw [if_neg (hz0 _ ha)]
    exact zero_le
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact hret (s, .share none) rfl
  · by_cases hi : r.role = .initiator
    · simp only [hi, ↓reduceIte]
      rcases he : s.eph x with _ | p
      · simp only [he, askShare, HProg.toAdv]
        rw [OracleAdv.run_query]
        rcases ksCopy_srcOwn_cases G π0 st with ⟨stF, h1, h2⟩ | ⟨b, h1⟩
        · rw [h1, PMF.bind_map]
          refine TLSSquareGDH.toOuterMeasure_bind_uniform_le G L _ _ fun e z hz hB => ?_
          simp only [Function.comp, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          obtain ⟨c, p, h3, h4, h5⟩ := hB
          by_cases hc : c = x
          · subst hc
            simp only [Function.update_self, Option.some.injEq] at h4
            subst h4
            exact h5
          · simp only [Function.update_of_ne hc] at h4
            rw [h3] at h4
            cases h4
        · rw [h1, PMF.pure_bind]
          cases b <;> exact hret (s, .share none) rfl
      · simp only [he]
        exact hret (s, .share (some p.2)) rfl
    · simp only [hi, ↓reduceIte]
      exact hret (s, .share none) rfl
end HelloFibre2

section EphNew
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem simDeliver_eph (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec) :
    (simDeliver s₀ s₁ x o).1.1.eph = s₁.eph := by
  unfold simDeliver
  split
  · split_ifs <;> rfl
  · rfl

theorem kHon_eph (s : KRSt W Tr VK SK Sec) (h : HEv) : (kHon s h).2.eph = s.eph := by
  cases h with
  | newSession sid pid peer role =>
    by_cases hh : (s.st.recs (sid, pid)).isNone = true <;> simp [kHon, hh]
  | getKey sid pid => rfl

theorem kSetKey_eph (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr) (t : Tr) :
    (kSetKey s x k h t).eph = s.eph := by
  unfold kSetKey; rfl

theorem simCoreKS_eph_rest (y : KSimSt π VK SK Sig) (e' : TEv W Tr Sig Sec)
    (hc : ∀ pid, e' ≠ .corrupt pid) (hs : ∀ sid pid X, e' ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e' ≠ .cliRecv sid pid Y sg sf) (hf : ∀ sid pid cfin, e' ≠ .srvFin sid pid cfin)
    (hh : ∀ sid pid, e' ≠ .hello sid pid) :
    ∀ q ∈ (runKS π y.2.1 ((kAdv A π.F.a0 true y.1 e').toAdv A)).support,
      ∀ c p, y.1.eph c = none → q.1.1.eph c = some p → False := by
  intro q hq c p h1 h2
  have ho := runKS_support_allRet A π (fun r => ∀ c p, y.1.eph c = none → r.1.eph c = some p →
      ∃ sid pid, e' = .hello sid pid ∧ c = (sid, pid)) y.2.1 _
    (allOK_mono' _ _ _ _ (kAdv_rest A π.F.a0 true y.1 e' hc hs hcl hf) fun r hr => hr.2) q hq
  obtain ⟨a, b, hab, -⟩ := ho c p h1 h2
  exact hh a b hab

/-- **Only a `hello` creates an ephemeral share** in a step of the core of the simulator. -/
theorem simCoreKS_eph (y : KSimSt π VK SK Sig) (e : TOEv W Tr Sig Sec)
    (he : ∀ sid pid, e ≠ .inr (.hello sid pid)) :
    ∀ r ∈ (simCoreKS A π y e).support, ∀ c p, y.1.eph c = none → r.1.1.eph c = some p → False := by
  intro r hr c p h1 h2
  have key : ∀ (s' : KRSt W Tr VK SK Sec), s'.eph = y.1.eph → s'.eph c = some p → False :=
    fun s' h h' => by rw [h, h1] at h'; cases h'
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact key _ (kHon_eph y.1 h) h2
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        rw [h1] at h2; cases h2
      · have hp' : kPending y.1 pid = false := by simpa using hp
        simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨q, hp1, rfl⟩ := hr
        have ho := runKS_support_allRet A π (fun r => CorruptRel y.1 r.1 pid) y.2.1 _
          (kCorrupt_out A π.F.a0 true y.1 pid hp') q hp1
        exact key _ ho.eph h2
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => SrvOut A y.1 r.1 (sid, pid) X) y.2.1 _
        (kSrvRecv_out A π.F.a0 y.1 (sid, pid) X) q hp1
      split at h2
      · exact key _ ho.eph h2
      · exact key _ ho.eph h2
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      have hco := runKS_support_allRet A π (fun r => CompOut A y.1 r.1 (sid, pid)) y.2.1 _
        (kCliRecv_out A π.F.a0 true y.1 (sid, pid) Y sg sf) q hp1
      have heph : q.1.1.eph = y.1.eph := by
        rcases hco with ⟨-, h⟩ | ⟨s₁, k, h, tr, r, ht, h0, hp2, -⟩
        · exact h
        · rw [hp2, kSetKey_eph]; exact h0
      exact key _ ((simDeliver_eph y.1 q.1.1 _ q.1.2).trans heph) h2
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      have hco := runKS_support_allRet A π (fun r => CompOut A y.1 r.1 (sid, pid)) y.2.1 _
        (kSrvFin_out A π.F.a0 y.1 (sid, pid) cfin) q hp1
      have heph : q.1.1.eph = y.1.eph := by
        rcases hco with ⟨-, h⟩ | ⟨s₁, k, h, tr, r, ht, h0, hp2, -⟩
        · exact h
        · rw [hp2, kSetKey_eph]; exact h0
      exact key _ ((simDeliver_eph y.1 q.1.1 _ q.1.2).trans heph) h2
    | hello sid pid => exact absurd rfl (he sid pid)
    | idle =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      exact simCoreKS_eph_rest A π y .idle (by simp) (by simp) (by simp) (by simp) (by simp) q hp1 c p h1 h2
    | poll =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      exact simCoreKS_eph_rest A π y .poll (by simp) (by simp) (by simp) (by simp) (by simp) q hp1 c p h1 h2
    | pub z =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      exact simCoreKS_eph_rest A π y (.pub z) (by simp) (by simp) (by simp) (by simp) (by simp) q hp1 c p h1 h2
    | kdf z =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      exact simCoreKS_eph_rest A π y (.kdf z) (by simp) (by simp) (by simp) (by simp) (by simp) q hp1 c p h1 h2
end EphNew

section Transfer
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem toOuterMeasure_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' a, p a := tsum_le_tsum fun a => Set.indicator_le_self _ _ _
    _ = 1 := p.tsum_coe

/-- **A property of the handshake state is no likelier after a step of the simulated world than
after the core of the step**: the functionality call leaves the handshake state of the core. -/
theorem simOrc_toOuterMeasure_le (y : KSimSt π VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (Q : KRSt W Tr VK SK Sec → Prop) :
    (simOrc A π y e).toOuterMeasure {x | Q x.2.1.1} ≤
      (simCoreKS A π y.1 e).toOuterMeasure {r | Q r.1.1} := by
  rw [simOrc, PMF.toOuterMeasure_map_apply, simWorldP, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun r => ?_
  by_cases hr : Q r.1.1
  · rw [Set.indicator_of_mem (show r ∈ {r : KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕
      TOut W VK SK Sig Sec) | Q r.1.1} from hr)]
    calc _ ≤ (simCoreKS A π y.1 e) r * 1 := by
          gcongr; exact toOuterMeasure_le_one _ _
      _ = _ := mul_one _
  · rw [Set.indicator_of_notMem (show r ∉ {r : KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕
      TOut W VK SK Sig Sec) | Q r.1.1} from hr)]
    refine le_of_eq ?_
    rw [mul_eq_zero]
    right
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro z hz hzB
    apply hr
    rcases hr2 : r.2 with g | o
    · rw [hr2] at hz
      simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨kf, -, rfl⟩ := hz
      exact hzB
    · rw [hr2] at hz
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hzB
end Transfer

section ImpList
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- The client shares that the server session `z` answered while compromised. -/
def ImpAt (s : KRSt W Tr VK SK Sec) (z : Inst) : Set W :=
  {X | ∃ (r : Rec (TKey Sec)) (q : Tr × KHd W Tr × Sec) (Y : W) (vk : VK) (sg : Sig) (sf : Sec),
    s.st.recs z = some r ∧ r.status = .compromised ∧ s.srv z = some q ∧
    q.1 = A.trSF (A.trCV (A.trCert (A.tr1 z.1 r.peer z.2 X Y) vk) sg) sf}

theorem impAt_subsingleton (hT : TLSSquareGDH.TrInj A.toTrOps) (s : KRSt W Tr VK SK Sec) (z : Inst) :
    (ImpAt A s z).Subsingleton := by
  rintro a ⟨r, q, Y, vk, sg, sf, h1, -, h3, h4⟩ b ⟨r', q', Y', vk', sg', sf', h1', -, h3', h4'⟩
  rw [h3] at h3'
  have hq : q = q' := Option.some.inj h3'
  subst hq
  rw [h4] at h4'
  rw [h1] at h1'
  have hr : r = r' := Option.some.inj h1'
  subst hr
  exact (trSF_inj A hT h4').2.2.2.1

theorem impShare_impAt {s : KRSt W Tr VK SK Sec} {c : Inst} {X : W} (h : ImpShare A s c X) :
    ∃ z, (s.srv z).isSome = true ∧ X ∈ ImpAt A s z := by
  obtain ⟨z, r, q, Y, vk, sg, sf, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨z, by simp [h3], r, q, Y, vk, sg, sf, h1, h2, h3, ?_⟩
  rw [h6]

/-- **The impersonated shares are covered by one share per answered server session.** -/
theorem exists_imp_list (hT : TLSSquareGDH.TrInj A.toTrOps) (s : KRSt W Tr VK SK Sec)
    (hfin : (SrvDom s).Finite) :
    ∃ L : List W, L.length ≤ (SrvDom s).ncard ∧ ∀ c X, ImpShare A s c X → X ∈ L := by
  classical
  refine ⟨hfin.toFinset.toList.filterMap fun z =>
      if h : (ImpAt A s z).Nonempty then some h.choose else none, ?_, ?_⟩
  · refine (List.length_filterMap_le _ _).trans ?_
    rw [Finset.length_toList, Set.ncard_eq_toFinset_card _ hfin]
  · intro c X h
    obtain ⟨z, hz, hX⟩ := impShare_impAt A h
    have hne : (ImpAt A s z).Nonempty := ⟨X, hX⟩
    rw [List.mem_filterMap]
    refine ⟨z, by simpa [SrvDom] using hz, ?_⟩
    rw [dif_pos hne]
    congr 1
    exact impAt_subsingleton A hT s z hne.choose_spec hX
end ImpList

section HelloStep
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem toOuterMeasure_bind_le_of_forall {α β : Type} (p : PMF α) (f : α → PMF β) (B : Set β)
    (c : ℝ≥0∞) (h : ∀ a, (f a).toOuterMeasure B ≤ c) : (p.bind f).toOuterMeasure B ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, p a * c := tsum_le_tsum fun a => by gcongr; exact h a
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- **A `hello` of the copy draws a share in a given list with probability at most the length
of the list over `|S|`**, from any state of the copy. -/
theorem runKS_hello_le (g : KGSt (sodhOf G π0)) (s : KRSt W Tr VK SK Sec) (x : Inst) (L : List W) :
    (runKS (sodhOf G π0) g ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A)).toOuterMeasure
      {z | ∃ c p, s.eph c = none ∧ z.1.1.eph c = some p ∧ p.2 ∈ L} ≤
        L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
  have hk : ∀ k : (ksCopy (sodhOf G π0)).Key,
      (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle k) ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A)
        g.2).toOuterMeasure
      {z | ∃ c p, s.eph c = none ∧ z.1.1.eph c = some p ∧ p.2 ∈ L} ≤
        L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := fun k =>
    hello_fibre A G π0 g.2 s x L
  unfold runKS
  rcases g with ⟨_ | k, st⟩
  · simp only
    refine toOuterMeasure_bind_le_of_forall _ _ _ _ fun k => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact hk k
  · simp only
    rw [PMF.toOuterMeasure_map_apply]
    exact hk k
end HelloStep

section CollKS
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The collision of the key schedule's `hello`** on the simulated world: the step gives a
new client session an ephemeral share that is the share of an impersonated server, or the share of
an exponent that the source already generated. -/
def CollKS (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (_e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))) : Prop :=
  ∃ (c : Inst) (p : ℕ × W), y.1.1.eph c = none ∧ x.2.1.1.eph c = some p ∧
    (ImpShare A y.1.1 c p.2 ∨ p.2 ∈ (srcL G π0 y.1.2.1.2).map G.pub)

open Classical in
noncomputable instance (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))) :
    Decidable (CollKS A G π0 y e x) := Classical.propDecidable _

/-- **A step of the simulated world is a collision with probability at most the number of shares
at risk over `|S|`.** -/
theorem collKS_step_le (hT : TLSSquareGDH.TrInj A.toTrOps)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (hy : FinSrv G π0 y)
    (e : TOEv W Tr Sig Sec) :
    (simOrc A (sodhOf G π0) y e).toOuterMeasure {x | CollKS A G π0 y e x} ≤
      Psi G π0 y * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
  have hsub : {x | CollKS A G π0 y e x} = {x | ∃ (c : Inst) (p : ℕ × W), y.1.1.eph c = none ∧
      x.2.1.1.eph c = some p ∧ (ImpShare A y.1.1 c p.2 ∨ p.2 ∈ (srcL G π0 y.1.2.1.2).map G.pub)} :=
    rfl
  refine (simOrc_toOuterMeasure_le A (sodhOf G π0) y e fun s' => ∃ (c : Inst) (p : ℕ × W),
    y.1.1.eph c = none ∧ s'.eph c = some p ∧
      (ImpShare A y.1.1 c p.2 ∨ p.2 ∈ (srcL G π0 y.1.2.1.2).map G.pub)).trans ?_
  by_cases hh : ∃ sid pid, e = .inr (.hello sid pid)
  · obtain ⟨sid, pid, rfl⟩ := hh
    obtain ⟨L1, hL1, hL1m⟩ := exists_imp_list A hT y.1.1 hy
    simp only [simCoreKS, kAdv, PMF.toOuterMeasure_map_apply]
    refine le_trans (MeasureTheory.measure_mono ?_)
      ((runKS_hello_le A G π0 y.1.2.1 y.1.1 (sid, pid) (L1 ++ (srcL G π0 y.1.2.1.2).map G.pub)).trans ?_)
    · rintro z ⟨c, p, h1, h2, h3 | h3⟩
      · exact ⟨c, p, h1, h2, List.mem_append_left _ (hL1m c _ h3)⟩
      · exact ⟨c, p, h1, h2, List.mem_append_right _ h3⟩
    · gcongr
      simp only [List.length_append, List.length_map, Psi]
      omega
  · push Not at hh
    have h0 : (simCoreKS A (sodhOf G π0) y.1 e).toOuterMeasure
        {r | ∃ (c : Inst) (p : ℕ × W), y.1.1.eph c = none ∧ r.1.1.eph c = some p ∧
          (ImpShare A y.1.1 c p.2 ∨ p.2 ∈ (srcL G π0 y.1.2.1.2).map G.pub)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      rintro r hr ⟨c, p, h1, h2, -⟩
      exact simCoreKS_eph A (sodhOf G π0) y.1 e (fun a b => hh a b) r hr c p h1 h2
    rw [h0]
    exact zero_le
end CollKS

section Flagged
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem simInitW_psi :
    FinSrv G π0 (simInitW A (sodhOf G π0) : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) ∧
      Psi G π0 (simInitW A (sodhOf G π0) : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) = 0 := by
  have h1 : SrvDom (kInit : KRSt W Tr VK SK Sec) = ∅ := by
    ext z; simp [SrvDom, kInit]
  have h2 : srcL G π0 (ksCopy (sodhOf G π0)).init = [] := rfl
  refine ⟨?_, ?_⟩
  · show (SrvDom (kInit : KRSt W Tr VK SK Sec)).Finite
    rw [h1]
    exact Set.finite_empty
  · show (srcL G π0 (ksCopy (sodhOf G π0)).init).length +
      (SrvDom (kInit : KRSt W Tr VK SK Sec)).ncard = 0
    rw [h1, h2]
    simp
end Flagged

section FlaggedRun
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The collision flag of the simulated world costs at most `tlsCollBound`.** The number of
shares at risk grows by at most two in a step, a generated exponent of the source and an answered
server session, so the bound is the sum of `2 i / |S|` over the steps, below `n² / |S|`. -/
theorem run_simOrc_collKS_le (hT : TLSSquareGDH.TrInj A.toTrOps) {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) (n : ℕ) (hB : B.IsQueryBound n) :
    (OracleAdv.run (OracleAdv.flagWhen (CollKS A G π0) (simOrc A (sodhOf G π0))) B
      (simInitW A (sodhOf G π0), false)).toOuterMeasure {y | y.2.2 = true} ≤
        TLSSquareGDH.tlsCollBound Sc n := by
  obtain ⟨hf, h0⟩ := simInitW_psi A G π0
  have h := OracleAdv.run_flagWhen_le_sum_of_inv (simOrc A (sodhOf G π0)) (CollKS A G π0)
    (FinSrv G π0) (Psi G π0) 2 (fun L => (L : ℝ≥0∞) * (Fintype.card Sc : ℝ≥0∞)⁻¹)
    (fun a b hab => by simp only; gcongr) (fun s d hs x hx => simOrc_Psi A G π0 s hs d x hx)
    (fun s d hs => collKS_step_le A G π0 hT s hs d) B n hB _ hf
  refine h.trans ?_
  rw [h0]
  unfold TLSSquareGDH.tlsCollBound
  rw [div_eq_mul_inv, ← Finset.sum_mul]
  gcongr
  have hs : ∑ i ∈ Finset.range n, (0 + i * 2) ≤ n * n := by
    simp only [zero_add, ← Finset.sum_mul]
    rw [Finset.sum_range_id_mul_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact_mod_cast hs
end FlaggedRun

section FlaggedWorld
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A step that is not a collision is fresh. -/
theorem freshImp_of_not_collKS (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))
    (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (h : ¬ CollKS A G π0 y e x) : FreshImp A y.1.1 x.2.1.1 :=
  fun c p h1 h2 hI => h ⟨c, p, h1, h2, Or.inl hI⟩

/-- **`World` holds along every run of the simulated world that ends with the collision flag
unset.** -/
theorem run_simOrc_world_collKS (hT : TLSSquareGDH.TrInj A.toTrOps) {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen (CollKS A G π0) (simOrc A (sodhOf G π0))) B
      (simInitW A (sodhOf G π0), false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 :=
  run_simOrc_world A (sodhOf G π0) hT (CollKS A G π0)
    (fun s d x h => freshImp_of_not_collKS A G π0 s d x h) B _ (world_init A)
end FlaggedWorld

end CollisionWire

section WorldOprod
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The joint invariant over a step of the product oracle** when the step is fresh. -/
theorem world_Oprod (hT : TLSSquareGDH.TrInj A.toTrOps)
    (key : (ksCopy π).Key) (x : CSt VK SK π × St (TKey Sec)) (hx : World A x.1.1 x.2)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (Oprod A π key x e).support, FreshImp A x.1.1 z.2.1.1 → World A z.2.1.1 z.2.2 := by
  intro z hz hF
  simp only [Oprod, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hy : World A (((x.1.1, (some key, x.1.2), none) : KSimSt π VK SK Sig),
      x.2).1.1 x.2 := hx
  exact world_simOrc A π hT _ hy e w hw hF

/-- **The joint invariant over every flagged run of the product oracle** from the joint initial
state: the handshake state and the functionality state at the end of a run with the flag unset
satisfy `World`, when every step that the flag does not record is fresh. -/
theorem run_Oprod_world_init (hT : TLSSquareGDH.TrInj A.toTrOps)
    {β : Type} (key : (ksCopy π).Key)
    (bad : CSt VK SK π × St (TKey Sec) → TOEv W Tr Sig Sec →
      TOOut W VK SK Sig Sec × (CSt VK SK π × St (TKey Sec)) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hbad : ∀ s d x, ¬ bad s d x → FreshImp A s.1.1 x.2.1.1)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad (Oprod A π key)) B
      (((kInit, (ksCopy π).init), initSt), false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 :=
  run_flagWhen_inv (Oprod A π key) bad (fun x => World A x.1.1 x.2)
    (fun s d hs x hx hb => world_Oprod A π hT key s hs d x hx (hbad s d x hb)) B _ (world_init A)

end WorldOprod


section LinkApi
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- A compromised session of the functionality that holds a key holds the key of the copy. -/
theorem Link.key_of_compromised {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t)
    {x : Inst} {r r' : Rec (TKey Sec)} (hr : s.st.recs x = some r) (hr' : t.recs x = some r')
    (hc : r'.status = .compromised) : keyOf t x = keyOf s.st x := by
  obtain ⟨r0, h0, hl⟩ := optLink_some (hL.recs x) hr
  rw [hr'] at h0; obtain rfl := Option.some.inj h0
  simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hr, hr', Option.bind_some]
  exact hl.compromised hc

/-- **The linking criterion.** Two distinct sessions with equal `done` values are, in the
functionality, the sessions of the two parties of one protocol session with each other as peer
and the other role; the simulator links them through `simDeliver` by this equality. The
functionality's partner relation further needs the status `completed` of the partner, which
`Link.partner` gives for the equality of the keys and `Link.expo` for the agreement of the
compromised status. -/
theorem Link.done_partner (hT : TLSSquareGDH.TrInj A.toTrOps) {s : KRSt W Tr VK SK Sec}
    {t : St (TKey Sec)} (hL : Link A s t) (hI : DoneInv A s) {x y : Inst}
    {rx ry : Rec (TKey Sec)} (hx : t.recs x = some rx) (hy : t.recs y = some ry)
    (hd : s.done x = s.done y) (hs : (s.done x).isSome = true) (hne : x ≠ y) :
    y = (x.1, rx.peer) ∧ ry.peer = x.2 ∧ ry.role ≠ rx.role := by
  obtain ⟨rxc, hxc, hlx⟩ := optLink_some' (hL.recs x) hx
  obtain ⟨ryc, hyc, hly⟩ := optLink_some' (hL.recs y) hy
  obtain ⟨d, hdx⟩ := Option.isSome_iff_exists.mp hs
  have hdy : s.done y = some d := by rw [← hd]; exact hdx
  rcases done_eq_partner A hT s hI hxc hyc hdx hdy with he | ⟨h1, h2, h3, h4⟩
  · exact absurd he hne
  · refine ⟨Prod.ext h1 ?_, by rw [hly.peer]; exact h2, ?_⟩
    · show y.2 = rx.peer; rw [hlx.peer]; exact h3.symm
    · rw [hly.role, hlx.role]; exact h4

end LinkApi

end Link

/-! ## The keys of the copy against its table -/

section KeyTab

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The key and honesty that the key package at the name of `g` records at `g`, in the state
`st` of the copy of the split key-schedule game. -/
def tabOf (st : (ksCopy π).State) (g : KHd W Tr) : Option (Sec × Bool) :=
  (tabAt (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames) st.2.2.2 g.name).tab g

/-- The table of the copy records the key `k` at the handle `g`. -/
def TabKey (st : (ksCopy π).State) (g : KHd W Tr) (k : Sec) : Prop :=
  ∃ b, tabOf π st g = some (k, b)

/-- **The facts about the split key-schedule game** that the relation of the keys of the copy to
its table uses. A recorded key stays recorded under every query; a `get` that answers a key
leaves that key recorded at its handle; the extract at the name `AS` with the constant input
`ZeroIKM` answers the handle with that input. -/
structure SplitFacts : Prop where
  persist : ∀ st : (ksCopy π).State, SplitInv (tlsInst π) appKeyNames st →
    ∀ (q : KQ W Tr Hs Sec), ∀ z ∈ ((ksCopy π).oracle () st q).support,
      ∀ g k, TabKey π st g k → TabKey π z.2 g k
  get : ∀ (st : (ksCopy π).State) (g : KHd W Tr), SplitInv (tlsInst π) appKeyNames st →
    ∀ z ∈ ((ksCopy π).oracle () st (⟨.key g.name, .get g⟩ : KQ W Tr Hs Sec)).support,
      ∀ k hon, z.1.2 = .key k hon → TabKey π z.2 g k
  xtr : ∀ (st : (ksCopy π).State) (h : KHd W Tr), SplitInv (tlsInst π) appKeyNames st →
    ∀ z ∈ ((ksCopy π).oracle () st
        (⟨.key .AS, .xtr h (.const .ZeroIKM)⟩ : KQ W Tr Hs Sec)).support,
      ∀ g, z.1.2 = .hdl g → g = .xtr .AS h (.const .ZeroIKM)

/-- **The facts about the split key-schedule game hold** for the copy of the simulator: a recorded
entry survives every query (`gksSplit_persist`), a `get` that answers a key finds it recorded at
its handle (`gksSplit_get_recorded`), and the kind of `AS` in `tlsInst π` is the salt extract with
input `ZeroIKM` (`gksSplit_xtr_const`). -/
theorem splitFacts : SplitFacts π where
  persist st _ q z hz g k := fun ⟨b, hb⟩ =>
    ⟨b, gksSplit_persist (I := tlsInst π) appKeyNames q g.name g (k, b) hb hz⟩
  get st g _ z hz k hon hk :=
    ⟨hon, (gksSplit_get_recorded (I := tlsInst π) appKeyNames g hz k hon hk).2⟩
  xtr st h hs z hz g hg :=
    (gksSplit_xtr_const (I := tlsInst π) appKeyNames hs (n := .AS) (s' := .HSalt) (i := .ZeroIKM)
      rfl h hz).2 g hg

/-- The state of the copy satisfies the support invariant, and every entry of `T` is recorded. -/
def KCtx (T : KHd W Tr → Sec → Prop) (st : (ksCopy π).State) : Prop :=
  SplitInv (tlsInst π) appKeyNames st ∧ ∀ g k, T g k → TabKey π st g k

theorem splitInv_step {st : (ksCopy π).State} (hs : SplitInv (tlsInst π) appKeyNames st)
    {q : KQ W Tr Hs Sec} {z} (hz : z ∈ ((ksCopy π).oracle () st q).support) :
    SplitInv (tlsInst π) appKeyNames z.2 :=
  (ksOracle_inv (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)) hs hz).1

theorem KCtx.step (hF : SplitFacts π) {T : KHd W Tr → Sec → Prop} {st : (ksCopy π).State}
    (h : KCtx π T st) {q : KQ W Tr Hs Sec} {z} (hz : z ∈ ((ksCopy π).oracle () st q).support) :
    KCtx π T z.2 :=
  ⟨splitInv_step π h.1 hz, fun g k hT => hF.persist st h.1 q z hz g k (h.2 g k hT)⟩

theorem KCtx.add {T : KHd W Tr → Sec → Prop} {st : (ksCopy π).State} (h : KCtx π T st)
    {g : KHd W Tr} {k : Sec} (ht : TabKey π st g k) :
    KCtx π (fun g' k' => T g' k' ∨ (g' = g ∧ k' = k)) st :=
  ⟨h.1, fun g' k' hh => hh.elim (h.2 g' k') fun ⟨e1, e2⟩ => e1 ▸ e2 ▸ ht⟩

theorem KCtx.mono {T T' : KHd W Tr → Sec → Prop} {st : (ksCopy π).State}
    (hT : ∀ g k, T g k → T' g k) (h : KCtx π T' st) : KCtx π T st :=
  ⟨h.1, fun g k hh => h.2 g k (hT g k hh)⟩

/-- Every outcome of the run of the program `P` from `st` satisfies `Q`. -/
def RunPost {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (P : HProg W Tr Hs VK SK Sig Sec α) (st : S) (Q : α × S → Prop) : Prop :=
  ∀ z ∈ (OracleAdv.run O (P.toAdv A) st).support, Q z

theorem runPost_ret {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S)) (a : α)
    (st : S) (Q : α × S → Prop) (h : Q (a, st)) :
    RunPost (VK := VK) (SK := SK) (Sig := Sig) A O (.ret a) st Q := by
  intro z hz
  simp only [HProg.toAdv, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact h

theorem runPost_ask {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (q : KQ W Tr Hs Sec) (k : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α) (st : S)
    (Q : α × S → Prop) (h : ∀ r ∈ (O st q).support, RunPost A O (k r.1) r.2 Q) :
    RunPost A O (.ask q k) st Q := by
  intro z hz
  simp only [HProg.toAdv, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
  obtain ⟨r, hr, hz⟩ := hz
  exact h r hr z hz

theorem runPost_askHdl_ctx (hF : SplitFacts π) {T : KHd W Tr → Sec → Prop}
    {st : (ksCopy π).State} (hC : KCtx π T st) {α : Type} (q : KQ W Tr Hs Sec)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α)
    (Q : α × (ksCopy π).State → Prop)
    (hfail : ∀ st', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ z ∈ ((ksCopy π).oracle () st q).support, ∀ d, z.1.2 = .hdl d → KCtx π T z.2 →
      RunPost A ((ksCopy π).oracle ()) (k d) z.2 Q) :
    RunPost A ((ksCopy π).oracle ()) (askHdl q fail k) st Q := by
  unfold askHdl
  refine runPost_ask A _ q _ st Q fun r hr => ?_
  have hCr := hC.step π hF hr
  beta_reduce
  split
  · rename_i d hd
    exact hk r hr d hd hCr
  · exact hfail _ hCr

theorem runPost_askKey_ctx (hF : SplitFacts π) {T : KHd W Tr → Sec → Prop}
    {st : (ksCopy π).State} (hC : KCtx π T st) {α : Type} (q : KQ W Tr Hs Sec)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α)
    (Q : α × (ksCopy π).State → Prop)
    (hfail : ∀ st', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ z ∈ ((ksCopy π).oracle () st q).support, ∀ v b, z.1.2 = .key v b → KCtx π T z.2 →
      RunPost A ((ksCopy π).oracle ()) (k v b) z.2 Q) :
    RunPost A ((ksCopy π).oracle ()) (askKey q fail k) st Q := by
  unfold askKey
  refine runPost_ask A _ q _ st Q fun r hr => ?_
  have hCr := hC.step π hF hr
  beta_reduce
  split
  · rename_i v b hv
    exact hk r hr v b hv hCr
  · exact hfail _ hCr


/-- The table of the copy records the keys of CAT, SAT and EAM of a session that completed at the
handle and transcript `d`: the first three components of the key `kk` of the session. -/
def KeysAt (a0 : Tr) (d : KHd W Tr × Tr) (kk : TKey Sec) (st : (ksCopy π).State) : Prop :=
  TabKey π st (appHdl a0 .CAT d) kk.1 ∧ TabKey π st (appHdl a0 .SAT d) kk.2.1 ∧
    TabKey π st (appHdl a0 .EAM d) kk.2.2.1

/-- **The ten queries of `appKeys`** against the copy: a failed query (an answer that is
no handle or no key) ends in `fail`, and after the ten answers the three keys that the program
returns for CAT, SAT and EAM are recorded at `appHdl` of the completion data. Every state on the
way keeps the entries of `T`. -/
theorem appKeys_post (hF : SplitFacts π) (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr) {α : Type}
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    (Q : α × (ksCopy π).State → Prop) (T : KHd W Tr → Sec → Prop) (st : (ksCopy π).State)
    (hC : KCtx π T st)
    (hfail : ∀ st', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ st' kk, KCtx π T st' → KeysAt π a0 (hHS, tSF) kk st' →
      RunPost A ((ksCopy π).oracle ()) (k kk) st' Q) :
    RunPost A ((ksCopy π).oracle ()) (appKeys a0 hHS tSF tCF fail k) st Q := by
  unfold appKeys
  refine runPost_askHdl_ctx A π hF hC _ fail _ Q hfail fun z1 hz1 d1 hd1 hC1 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC.1 .HSalt hHS a0 hz1).2 d1 hd1
  refine runPost_askHdl_ctx A π hF hC1 _ fail _ Q hfail fun z2 hz2 d2 hd2 hC2 => ?_
  obtain rfl := hF.xtr z1.2 _ hC1.1 z2 hz2 d2 hd2
  refine runPost_askHdl_ctx A π hF hC2 _ fail _ Q hfail fun z3 hz3 d3 hd3 hC3 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC2.1 .CAT _ tSF hz3).2 d3 hd3
  refine runPost_askHdl_ctx A π hF hC3 _ fail _ Q hfail fun z4 hz4 d4 hd4 hC4 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC3.1 .SAT _ tSF hz4).2 d4 hd4
  refine runPost_askHdl_ctx A π hF hC4 _ fail _ Q hfail fun z5 hz5 d5 hd5 hC5 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC4.1 .EAM _ tSF hz5).2 d5 hd5
  refine runPost_askHdl_ctx A π hF hC5 _ fail _ Q hfail fun z6 hz6 d6 hd6 hC6 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC5.1 .RM _ tCF hz6).2 d6 hd6
  refine runPost_askKey_ctx A π hF hC6 _ fail _ Q hfail fun y1 hy1 v1 b1 hv1 hD1 => ?_
  have t1 : TabKey π y1.2 (.xpd .CAT (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v1 :=
    hF.get z6.2 _ hC6.1 y1 hy1 v1 b1 hv1
  have hE1 := hD1.add π t1
  refine runPost_askKey_ctx A π hF hE1 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl hg)) fun y2 hy2 v2 b2 hv2 hD2 => ?_
  have t2 : TabKey π y2.2 (.xpd .SAT (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v2 :=
    hF.get y1.2 _ hE1.1 y2 hy2 v2 b2 hv2
  have hE2 := hD2.add π t2
  refine runPost_askKey_ctx A π hF hE2 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl (Or.inl hg))) fun y3 hy3 v3 b3 hv3 hD3 => ?_
  have t3 : TabKey π y3.2 (.xpd .EAM (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v3 :=
    hF.get y2.2 _ hE2.1 y3 hy3 v3 b3 hv3
  have hE3 := hD3.add π t3
  refine runPost_askKey_ctx A π hF hE3 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl (Or.inl (Or.inl hg)))) fun y4 hy4 v4 b4 hv4 hD4 => ?_
  exact hk y4.2 (v1, v2, v3, v4) (hD4.mono π fun g k hg => Or.inl (Or.inl (Or.inl hg)))
    ⟨hD4.2 _ _ (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))),
      hD4.2 _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)), hD4.2 _ _ (Or.inr ⟨rfl, rfl⟩)⟩

/-- **The relation of the keys of the copy to its table.** A session of the copy that has a
`done` value `d` and a key `kk` has its CAT, SAT and EAM components recorded in the table of the copy
at `appHdl` of `d`. The key at RM is outside it: its handle needs the transcript up to client
Finished, which `done` does not record. -/
def AppTab (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State) : Prop :=
  ∀ x d kk, s.done x = some d → keyOf s.st x = some kk → KeysAt π a0 d kk st

/-- The state of the copy satisfies the support invariant, and the keys of the copy are recorded
in its table. -/
def KeyTab (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State) : Prop :=
  SplitInv (tlsInst π) appKeyNames st ∧ AppTab π a0 s st

variable {a0 : Tr} {π} {s s' : KRSt W Tr VK SK Sec} {st st' : (ksCopy π).State}

theorem AppTab.persist (h : AppTab π a0 s st)
    (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) : AppTab π a0 s st' :=
  fun x d kk hd hk => by
    obtain ⟨h1, h2, h3⟩ := h x d kk hd hk
    exact ⟨hp _ _ h1, hp _ _ h2, hp _ _ h3⟩

theorem AppTab.mono (h : AppTab π a0 s st) (hd : ∀ x d, s'.done x = some d → s.done x = some d)
    (hk : ∀ x kk, keyOf s'.st x = some kk → keyOf s.st x = some kk) : AppTab π a0 s' st :=
  fun x d kk h1 h2 => h x d kk (hd x d h1) (hk x kk h2)

theorem AppTab.setKey (h : AppTab π a0 s st) {x : Inst} {r : Rec (TKey Sec)}
    (hr : s.st.recs x = some r) {k : TKey Sec} {hh : KHd W Tr} {tr : Tr}
    (hK : KeysAt π a0 (hh, tr) k st) : AppTab π a0 (kSetKey s x k hh tr) st := by
  intro y d kk hd hk
  obtain ⟨-, -, -, hdn, -, -⟩ := kSetKey_recs s x r hr k hh tr
  obtain ⟨hrn, -⟩ := kSetKey_recs s x r hr k hh tr
  by_cases hy : y = x
  · subst hy
    rw [hdn] at hd
    simp only [Function.update_self, Option.some.injEq] at hd
    subst hd
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrn, Function.update_self,
      Option.bind_some, Option.some.injEq] at hk
    subst hk
    exact hK
  · rw [hdn, Function.update_of_ne hy] at hd
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrn, Function.update_of_ne hy] at hk
    exact h y d kk hd hk

theorem AppTab.tame (h : AppTab π a0 s st) (ht : Tame s s') : AppTab π a0 s' st :=
  h.mono (fun x d hd => by rw [ht.done] at hd; exact hd) (fun x kk hk => by rw [ht.keyOf] at hk; exact hk)


theorem runKS_ctx (hF : SplitFacts π) (g : KGSt π) {β : Type}
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β) (T : KHd W Tr → Sec → Prop)
    (hC : KCtx π T g.2) : ∀ z ∈ (runKS π g P).support, KCtx π T z.2.2 := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    obtain rfl : k = () := rfl
    exact run_support_inv ((ksCopy π).oracle ()) (KCtx π T)
      (fun s d hs x hx => hs.step π hF hx) P g hC y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain rfl : k = () := rfl
    exact run_support_inv ((ksCopy π).oracle ()) (KCtx π T)
      (fun s d hs x hx => hs.step π hF hx) P g hC y hy

theorem runPost_fin {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (h : KHd W Tr) (key : Sec) (hon : Bool) (t : Tr) (k : Sec → HProg W Tr Hs VK SK Sig Sec α)
    (st : S) (Q : α × S → Prop) (hk : RunPost A O (k (A.fin key t)) st Q) :
    RunPost A O (.fin h key hon t k) st Q := hk

theorem runPost_ltProg {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α) (st : S)
    (Q : α × S → Prop)
    (h : ∀ l s₁, s₁.lt pid = some l → s₁.st = s.st → s₁.log = s.log → s₁.srv = s.srv →
      s₁.eph = s.eph → s₁.cnt = s.cnt → s₁.done = s.done → RunPost A O (k l s₁) st Q) :
    RunPost A O (ltProg s pid k) st Q := by
  unfold ltProg
  split
  · rename_i l hl
    exact h l s hl rfl rfl rfl rfl rfl rfl
  · intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact h l { s with lt := Function.update s.lt pid (some l) } (by simp) rfl rfl rfl rfl rfl rfl z hz

theorem runPost_hsSecrets_ctx (hF : SplitFacts π) {T : KHd W Tr → Sec → Prop}
    (hC : KCtx π T st) {α : Type} (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α) (Q : α × (ksCopy π).State → Prop)
    (hfail : ∀ st', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ st' hk', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) (k hk') st' Q) :
    RunPost A ((ksCopy π).oracle ()) (hsSecrets a0 sh t1 fail k) st Q := by
  unfold hsSecrets
  refine runPost_askHdl_ctx A π hF hC _ fail _ Q hfail fun z1 hz1 d1 hd1 hC1 => ?_
  refine runPost_askHdl_ctx A π hF hC1 _ fail _ Q hfail fun z2 hz2 d2 hd2 hC2 => ?_
  refine runPost_askHdl_ctx A π hF hC2 _ fail _ Q hfail fun z3 hz3 d3 hd3 hC3 => ?_
  refine runPost_askHdl_ctx A π hF hC3 _ fail _ Q hfail fun z4 hz4 d4 hd4 hC4 => ?_
  refine runPost_askHdl_ctx A π hF hC4 _ fail _ Q hfail fun z5 hz5 d5 hd5 hC5 => ?_
  refine runPost_askKey_ctx A π hF hC5 _ fail _ Q hfail fun z6 hz6 v6 b6 hv6 hC6 => ?_
  refine runPost_askKey_ctx A π hF hC6 _ fail _ Q hfail fun z7 hz7 v7 b7 hv7 hC7 => ?_
  exact hk z7.2 _ hC7

theorem kSrvFin_keyTab (hF : SplitFacts π) (x : Inst) (cfin : Sec) (hK : KeyTab π a0 s st) :
    RunPost A ((ksCopy π).oracle ()) (kSrvFin (Hs := Hs) A a0 s x cfin) st
      (fun z => KeyTab π a0 z.1.1 z.2) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ hK
  rcases hs : s.srv x with _ | q
  · exact runPost_ret A _ _ _ _ hK
  simp only
  split_ifs with hg
  · refine appKeys_post A π hF a0 q.2.1 q.1 (A.trCF q.1 q.2.2) _ _ _ (fun g k => TabKey π st g k)
      st ⟨hK.1, fun _ _ h => h⟩
      (fun st' hC' => runPost_ret A _ _ _ _ ⟨hC'.1, hK.2.persist hC'.2⟩)
      (fun st' kk hC' hKA => runPost_ret A _ _ _ _
        ⟨hC'.1, (hK.2.persist hC'.2).setKey hr hKA⟩)
  · exact runPost_ret A _ _ _ _ hK

theorem kCliRecv_keyTab (hF : SplitFacts π) (f : Bool) (x : Inst) (Y : W) (sg : Sig) (sf : Sec)
    (hK : KeyTab π a0 s st) :
    RunPost A ((ksCopy π).oracle ()) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) st
      (fun z => KeyTab π a0 z.1.1 z.2) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ hK
  rcases he : s.eph x with _ | pe
  · exact runPost_ret A _ _ _ _ hK
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s r.peer _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    have hA₁ : AppTab π a0 s₁ st := hK.2.mono (fun x d hd => by rw [hdone] at hd; exact hd)
      (fun x kk hk => by rw [hst] at hk; exact hk)
    refine runPost_hsSecrets_ctx A hF (T := fun g k => TabKey π st g k) ⟨hK.1, fun _ _ h => h⟩
      _ _ _ _ _ _ (fun st' hC' => runPost_ret A _ _ _ _ ⟨hC'.1, hA₁.persist hC'.2⟩)
      fun st' hk' hC' => ?_
    refine runPost_fin A _ _ _ _ _ _ _ _ ?_
    split_ifs with hv
    · refine runPost_fin A _ _ _ _ _ _ _ _ ?_
      refine appKeys_post A π hF a0 hk'.hs _ _ _ _ _ (fun g k => TabKey π st g k) st' hC'
        (fun st'' hC'' => runPost_ret A _ _ _ _ ⟨hC''.1, hA₁.persist hC''.2⟩)
        (fun st'' kk hC'' hKA => runPost_ret A _ _ _ _
          ⟨hC''.1, (hA₁.persist hC''.2).setKey (by rw [hst]; exact hr) hKA⟩)
    · exact runPost_ret A _ _ _ _ ⟨hC'.1, hA₁.persist hC'.2⟩
  · exact runPost_ret A _ _ _ _ hK

theorem KeyTab.ctx (hK : KeyTab π a0 s st) : KCtx π (fun g k => TabKey π st g k) st :=
  ⟨hK.1, fun _ _ h => h⟩

theorem KeyTab.step (hK : KeyTab π a0 s st) (hC : KCtx π (fun g k => TabKey π st g k) st')
    (hd : ∀ x d, s'.done x = some d → s.done x = some d)
    (hk : ∀ x kk, keyOf s'.st x = some kk → keyOf s.st x = some kk) : KeyTab π a0 s' st' :=
  ⟨hC.1, (hK.2.mono hd hk).persist hC.2⟩

theorem keyOf_congr_recs {t t' : St (TKey Sec)} (h : t'.recs = t.recs) (x : Inst) :
    keyOf t' x = keyOf t x := by
  simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h]

/-- The honest port keeps the keys of the copy that are recorded in the table. -/
theorem appTab_kHon (hA : AppTab π a0 s st) (h : HEv) : AppTab π a0 (kHon s h).2 st := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split_ifs with hn
    · refine hA.mono (fun x d hd => hd) (fun x kk hk => ?_)
      rw [← keyOf_addSession_ne s.st (sid, pid) x peer role (Option.isNone_iff_eq_none.mp hn)]
      exact hk
    · exact hA
  | getKey sid pid => exact hA

theorem keyOf_impStepOf (t : St (TKey Sec)) (x z : Inst) (kk : TKey Sec)
    (h : keyOf (impStepOf srvImp t x) z = some kk) : keyOf t z = some kk := by
  simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨r0, hr0, hk⟩ := h
  rcases impStepOf_recs_cases t x z r0 hr0 with h1 | ⟨rfl, r, h1, rfl⟩
  · exact ⟨r0, h1, hk⟩
  · exact ⟨r, h1, hk⟩

theorem runKS_post (g : KGSt π) {α : Type} (P : HProg W Tr Hs VK SK Sig Sec α)
    (Q : α × (ksCopy π).State → Prop)
    (h : RunPost A ((ksCopy π).oracle ()) P g.2 Q) :
    ∀ z ∈ (runKS π g (P.toAdv A)).support, Q (z.1, z.2.2) := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    obtain rfl : k = () := rfl
    exact h y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain rfl : k = () := rfl
    exact h y hy

theorem runKS_aux (hF : SplitFacts π) (g : KGSt π) {β : Type}
    (P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × β))
    (φ : KRSt W Tr VK SK Sec × β → Prop) (hP : AllRet φ P)
    {T : KHd W Tr → Sec → Prop} (hC : KCtx π T g.2) :
    ∀ z ∈ (runKS π g (P.toAdv A)).support, φ z.1 ∧ KCtx π T z.2.2 :=
  fun z hz => ⟨runKS_support_allRet A π φ g P hP z hz, runKS_ctx hF g _ T hC z hz⟩

theorem keyTab_rest (hF : SplitFacts π) (y : KSimSt π VK SK Sig)
    (hy : KeyTab π π.F.a0 y.1 y.2.1.2) (e : TEv W Tr Sig Sec)
    (hc : ∀ pid, e ≠ .corrupt pid) (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    ∀ p ∈ (runKS π y.2.1 ((kAdv A π.F.a0 true y.1 e).toAdv A)).support,
      KeyTab π π.F.a0 p.1.1 p.2.2 := by
  intro p hp
  obtain ⟨ho, hC⟩ := runKS_aux A hF y.2.1 _ (fun r => Tame0 y.1 r.1)
    (allOK_mono' _ _ _ _ (kAdv_rest A π.F.a0 true y.1 e hc hs hcl hf) fun r hr => hr.1)
    hy.ctx p hp
  exact hy.step hC (fun x d hd => by rw [ho.done] at hd; exact hd)
    (fun x kk hk => by rw [ho.toTame.keyOf] at hk; exact hk)

/-- **The keys of the copy against its table over the start of an activation of the simulator**:
every outcome of `simCoreKS` from a state with `KeyTab` has it. The completing handlers run
the ten queries of `appKeys` against the table (`appKeys_post`); every other handler keeps
the `done` values and the keys of the copy. -/
theorem keyTab_simCoreKS (hF : SplitFacts π) (y : KSimSt π VK SK Sig)
    (hy : KeyTab π π.F.a0 y.1 y.2.1.2) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A π y e).support, KeyTab π π.F.a0 r.1.1 r.1.2.1.2 := by
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hy.1, appTab_kHon hy.2 h⟩
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact hy
      · have hp' : kPending y.1 pid = false := by simpa using hp
        simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        obtain ⟨ho, hc⟩ := runKS_aux A hF y.2.1 _ _ (kCorrupt_out A π.F.a0 true y.1 pid hp')
          hy.ctx p hp1
        exact hy.step hc (fun x d hd => by rw [ho.done] at hd; exact hd)
          (fun x kk hk => by rw [keyOf_congr_recs ho.recs] at hk; exact hk)
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      obtain ⟨ho, hc⟩ := runKS_aux A hF y.2.1 _ _ (kSrvRecv_out A π.F.a0 y.1 (sid, pid) X)
        hy.ctx p hp1
      split_ifs
      · exact hy.step hc (fun x d hd => by rw [ho.tame.done] at hd; exact hd)
          (fun x kk hk => by
            have := keyOf_impStepOf _ _ _ _ hk
            rw [ho.tame.keyOf] at this
            exact this)
      · exact hy.step hc (fun x d hd => by rw [ho.tame.done] at hd; exact hd)
          (fun x kk hk => by rw [ho.tame.keyOf] at hk; exact hk)
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have := runKS_post A y.2.1 _ _ (kCliRecv_keyTab A hF true (sid, pid) Y sg sf hy) p hp1
      simp only [simDeliver_fst]
      exact this
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have := runKS_post A y.2.1 _ _ (kSrvFin_keyTab A hF (sid, pid) cfin hy) p hp1
      simp only [simDeliver_fst]
      exact this
    | idle =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab_rest A hF y hy .idle (by simp) (by simp) (by simp) (by simp) p hp1
    | poll =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab_rest A hF y hy .poll (by simp) (by simp) (by simp) (by simp) p hp1
    | pub q =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab_rest A hF y hy (.pub q) (by simp) (by simp) (by simp) (by simp) p hp1
    | hello sid pid =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab_rest A hF y hy (.hello sid pid) (by simp) (by simp) (by simp) (by simp) p hp1
    | kdf z =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab_rest A hF y hy (.kdf z) (by simp) (by simp) (by simp) (by simp) p hp1

theorem keyTab_simWorldP (hF : SplitFacts π) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (hy : KeyTab π π.F.a0 y.1.1 y.1.2.1.2) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simWorldP A π y e).support, KeyTab π π.F.a0 z.1.1.1 z.1.1.2.1.2 := by
  intro z hz
  simp only [simWorldP, PMF.support_bind, Set.mem_iUnion] at hz
  obtain ⟨r, hr, hz⟩ := hz
  have hW := keyTab_simCoreKS A hF y.1 hy e r hr
  rcases r with ⟨r1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨kf, -, rfl⟩ := hz
    exact hW
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hW

theorem keyTab_simOrc (hF : SplitFacts π) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (hy : KeyTab π π.F.a0 y.1.1 y.1.2.1.2) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simOrc A π y e).support, KeyTab π π.F.a0 z.2.1.1 z.2.1.2.1.2 := by
  intro z hz
  simp only [simOrc, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact keyTab_simWorldP A hF y hy e w hw

/-- **The keys of the copy against its table along every run of the simulated world**, from any
state with `KeyTab`. -/
theorem run_simOrc_keyTab (hF : SplitFacts π) {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hy : KeyTab π π.F.a0 y.1.1 y.1.2.1.2) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B y).support, KeyTab π π.F.a0 z.2.1.1 z.2.1.2.1.2 :=
  run_support_inv (simOrc A π) (fun y => KeyTab π π.F.a0 y.1.1 y.1.2.1.2)
    (fun s d hs x hx => keyTab_simOrc A hF s hs d x hx) B y hy

/-- The initial state of the handshake and of the copy satisfies `KeyTab`: no session has a
`done` value, and the initial state of the split game has the support invariant. -/
theorem keyTab_init : KeyTab π π.F.a0 (kInit : KRSt W Tr VK SK Sec) (ksCopy π).init :=
  ⟨gksSplit_init (tlsInst π) appKeyNames, fun x d kk hd => by simp [kInit] at hd⟩

/-- The same from the initial state of the simulated world. -/
theorem run_simOrc_keyTab_init {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B (simInitW A π)).support,
      KeyTab π π.F.a0 z.2.1.1 z.2.1.2.1.2 :=
  run_simOrc_keyTab A (splitFacts π) B _ keyTab_init

/-- The same from the initial state of the simulated world with the key `key` of the copy put. -/
theorem run_simOrc_keyTab_putW {β : Type} (key : (ksCopy π).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B (putW π key (simInitW A π))).support,
      KeyTab π π.F.a0 z.2.1.1 z.2.1.2.1.2 :=
  run_simOrc_keyTab A (splitFacts π) B _ keyTab_init

/-- **The keys of the copy against its table over a step of the product oracle.** -/
theorem keyTab_Oprod (hF : SplitFacts π) (key : (ksCopy π).Key)
    (x : CSt VK SK π × St (TKey Sec)) (hx : KeyTab π π.F.a0 x.1.1 x.1.2)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (Oprod A π key x e).support, KeyTab π π.F.a0 z.2.1.1 z.2.1.2 := by
  intro z hz
  simp only [Oprod, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact keyTab_simOrc A hF ((x.1.1, (some key, x.1.2), none), x.2) hx e w hw

/-- **The keys of the copy against its table along every run of the product oracle** from the
joint initial state. -/
theorem run_Oprod_keyTab_init {β : Type} (key : (ksCopy π).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (Oprod A π key) B ((kInit, (ksCopy π).init), initSt)).support,
      KeyTab π π.F.a0 z.2.1.1 z.2.1.2 :=
  run_support_inv (Oprod A π key) (fun x => KeyTab π π.F.a0 x.1.1 x.1.2)
    (fun s d hs x hx => keyTab_Oprod A (splitFacts π) key s hs d x hx) B _ keyTab_init

/-- **The joint invariant and the keys of the copy against its table along every flagged run of
the product oracle**: the handshake state, the state of the game and the functionality state at
the end of a run with the flag unset satisfy `World` and `KeyTab`. -/
theorem run_Oprod_world_keyTab_init (hT : TLSSquareGDH.TrInj A.toTrOps)
    {β : Type} (key : (ksCopy π).Key)
    (bad : CSt VK SK π × St (TKey Sec)  → TOEv W Tr Sig Sec →
      TOOut W VK SK Sig Sec × (CSt VK SK π × St (TKey Sec)) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hbad : ∀ s d x, ¬ bad s d x → FreshImp A s.1.1 x.2.1.1)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad (Oprod A π key)) B
      (((kInit, (ksCopy π).init), initSt), false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 ∧ KeyTab π π.F.a0 z.2.1.1.1 z.2.1.1.2 :=
  run_flagWhen_inv (Oprod A π key) bad (fun x => World A x.1.1 x.2 ∧ KeyTab π π.F.a0 x.1.1 x.1.2)
    (fun s d hs x hx hb => ⟨world_Oprod A π hT key s hs.1 d x hx (hbad s d x hb),
      keyTab_Oprod A (splitFacts π) key s hs.2 d x hx⟩) B _ ⟨world_init A, keyTab_init⟩

end KeyTab











section Assembly

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The remainder of `simGapKS_le_split_one`**: the distance of the acceptance probabilities,
in the game with the four application keys split, of the reduction of the environment through the
split handshake and through the simulated world. -/
noncomputable def splitGapKS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  absDiff ((gksSplit (tlsInst π) appKeyNames).accept
      ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z))
    ((ksCopy π).accept
      ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z))

/-- The cost `8 * (r + 1) ^ 2` of the replacement of the handshake run is at most the number
`(6 * r) ^ 2` of the collision term of `tlsKSVertBound` once `r` is positive. -/
theorem eight_succ_sq_le (r : ℕ) (h : r ≠ 0) :
    (8 * ((r : ℝ≥0∞) + 1) ^ 2) ≤ ((6 * r : ℕ) : ℝ≥0∞) ^ 2 := by
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.2 h
  have : 8 * (r + 1) ^ 2 ≤ (6 * r) ^ 2 := by nlinarith
  exact_mod_cast this

end Assembly

end CatCrypt.Crypto.AKE.TLSSquareKSVert

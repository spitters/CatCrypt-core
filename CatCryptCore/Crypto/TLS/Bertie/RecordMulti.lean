/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordBound
public import CatCryptCore.Crypto.KeySchedule.OutputFresh
public import CatCryptCore.Crypto.TLS.Bertie.RecScheme
public import CatCryptCore.ForMathlib.ListForall2GetElem
public import CatCryptCore.ForMathlib.PMFUniformSnoc

/-!
# The record-layer bound for `q` connections above the Bertie key schedule

An adversary in two phases first asks key queries, reads keys by name (`GET` at the current
handle of a name other than `CAT` and `SAT`) and opens connections, then runs a record schedule
over the opened connections. An open records the current graph handles of `CAT` and
`SAT`; it is refused when a name holds no key or when one of the two handles belongs to an
opened connection. After the first phase the keys of the connections are read by `GET` at the
recorded handles (BDEFKK, ePrint 2021/467, Fig. 11).

`bertie_record_multi` bounds the distance between the real key-schedule game followed by the
record views at the keys read and the ideal key-schedule game followed by the ideal record view
at each connection of two honest keys by the bound of Theorem 4.5 of BDEFKK, a freshness term
and one record bound `recBound` per connection.

## Main definitions

* `nameLQ`, `hubNQ`, `hubIdealQ` — the name layer with opens and reads of connections, and the
  real and ideal key-schedule games under it.
* `multiOracle`, `multiView` — the record oracle and the view of `q` connections.
* `modeOf`, `recRedQ` — the mode of a connection in a hybrid, and the reduction to the
  key-schedule game with connections.
* `recSchQ`, `recDistQ` — the record schedule and the distinguisher of one hybrid step.
* `rdOK`, `notRead` — the queries of an adversary that read neither `CAT` nor `SAT`, and the
  queries of the first phase.
* `Mon`, `liftI`, `oQ`, `ConnInv` — the monitor state, the step of the lift `liftQ`, the oracle
  of `hubNQ` on the pairs of a name-layer state and a game state, and the invariant of the
  connections.
* `modesOf` — the real modes of the connections at given write keys and IVs.

## Main results

* `hubQ_t45` — the bound of Theorem 4.5 at the key interface with connections.
* `rec_hop_q`, `rec_hyb_q` — one step of the record hybrid, and the record hybrid.
* `get_fresh_q` — freshness of the keys read at `CAT` and `SAT`.
* `bertie_record_multi` — the record-layer bound for `q` connections.
* `schemeView_recModel` — the view over the connections of the model scheme is `multiView` of
  the real modes at the keys.
* `hubNQ_inl`, `oQ_open`, `oQ_read`, `oQ_readConns` — a key query, an open, the read of a
  connection and the reads of the first `n` connections in `hubNQ`.
* `modeOf_reads` — the modes of the real game after reads that answer the recorded secrets.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.RecordMulti

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-! ## The name layer with opens and reads of connections -/

/-- The answer of the read of a connection: the keys of both directions with their honesty. -/
abbrev CR (Sec : Type) : Type := Option ((Sec × Bool) × (Sec × Bool))

/-- Queries of the key interface with reads and connections: a query of `PQG` (a key query or the
read of a name), the open of a connection at the current keys of `CAT` and `SAT`, or the read of
the keys of the connection `i`. -/
abbrev PQQ : Type := PQG ⊕ (Unit ⊕ ℕ)

/-- Answers of the key interface with reads and connections. -/
abbrev PAQ (Sec : Type) : Type := PAG Sec ⊕ (Bool ⊕ CR Sec)

/-- The state of the name layer with connections: the state of the name layer and the graph
handles of the opened connections. -/
structure QSt (W Hs : Type) where
  /-- The state of the name layer. -/
  nst : NameSt W Hs
  /-- The graph handles of `CAT` and `SAT` of the opened connections. -/
  conns : List (GH KSName (ℕ × W) Hs × GH KSName (ℕ × W) Hs)

/-- The state of the monitor: the transcript digests of the last successful expand at `CAT` and
at `SAT`, and the digests of the accepted opens. -/
abbrev Mon (Hs : Type) : Type := (Option Hs × Option Hs) × List (Hs × Hs)

variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] [BertieDeps]

/-- **The name layer with reads and connections.** A query of `PQG` is the step of `nameLG`: a key
query, or `GET` at the current graph handle of a name. An open records the current graph handles
of `CAT` and `SAT` and asks no query; it is refused when a name holds no key or one of the two
handles belongs to an opened connection. The read of the connection `i` is `GET` at its two
graph handles (BDEFKK Fig. 11). -/
noncomputable def nameLQ (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) :
    OProt (QSt W Hs) PQQ (PAQ Sec) (HQb W Hs Sec) (HAb W Hs Sec) where
  init := ⟨(nameL e a0).init, []⟩
  step st q :=
    match q with
    | .inl q => ((nameLG e a0).step st.nst q).bind fun x => .ret (⟨x.1, st.conns⟩, .inl x.2)
    | .inr (.inl _) =>
      match st.nst.cur (nm .CAT), st.nst.cur (nm .SAT) with
      | some gc, some gs =>
        if st.conns.any (fun p => decide (p.1 = gc) || decide (p.2 = gs)) then
          .ret (st, .inr (.inl false))
        else .ret (⟨st.nst, st.conns ++ [(gc, gs)]⟩, .inr (.inl true))
      | _, _ => .ret (st, .inr (.inl false))
    | .inr (.inr i) =>
      match st.conns[i]? with
      | some p => .query ⟨.key (nm .CAT), .get p.1⟩ fun a =>
          .query ⟨.key (nm .SAT), .get p.2⟩ fun b =>
            .ret (st, .inr (.inr (match a.2, b.2 with
              | .key k hon, .key k' hon' => some ((k, hon), (k', hon'))
              | _, _ => Option.none)))
      | Option.none => .ret (st, .inr (.inr Option.none))

/-- The real key-schedule game on the key interface with connections. -/
noncomputable def hubNQ (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQQ (PAQ Sec) :=
  (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).over (nameLQ e a0)

/-- The ideal key-schedule game on the key interface with connections. -/
noncomputable def hubIdealQ (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) : KeyedGame PQQ (PAQ Sec) :=
  (gksIdeal (bI G ks zero a0 u O)).over (nameLQ e a0)

omit [BertieDeps] in
/-- **Hop 0: the bound of Theorem 4.5 at the key interface with connections** (BDEFKK,
Theorem 4.5): the bound of `tls_ks_t45` at the reduction `(nameLQ e a0).simRed B`. -/
theorem hubQ_t45 [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs]
    (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQQ (PAQ Sec) Bool) :
    KeyedGame.advantage (hubNQ G ks e zero a0 u O) (hubIdealQ G ks e zero a0 u O) B ≤
      tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
        ((nameLQ e a0).simRed B) := by
  rw [hubNQ, hubIdealQ, KeyedGame.advantage_over]
  exact tls_ks_t45 _ _ _

/-! ## The record oracle of `q` connections -/

section Multi

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- The state of one direction: the sequence numbers and the log of sent records. -/
abbrev DSt (Pt Ct : Type) : Type := (ℕ × ℕ) × List ((ℕ × Pt) × Ct)

/-- How a connection is answered: not opened, at given write keys and IVs, or ideally. -/
inductive CMode (K : Type) where
  /-- No connection: every query is refused. -/
  | off
  /-- The real record layer at the write keys and IVs `kk` of both directions. -/
  | real (kk : K)
  /-- The ideal record layer. -/
  | ideal

/-- The real direction on the state of the ideal direction; the log is not used. -/
noncomputable def realStep (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (kiv : Kt × N) (s : DSt Pt Ct) (x : Pt ⊕ Ct) : PMF (RecA Pt Ct × DSt Pt Ct) :=
  (dirReal D nce hd L kiv (s.1, ()) x).map fun y => (y.1, (y.2.1, s.2))

/-- The record oracle of one connection in the mode `m`. -/
noncomputable def connStep (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (m : CMode ((Kt × N) × (Kt × N))) (s : DSt Pt Ct × DSt Pt Ct) (q : RecQ Pt Ct) :
    PMF (RecA Pt Ct × (DSt Pt Ct × DSt Pt Ct)) :=
  match m with
  | .off => PMF.pure (.pt Option.none, s)
  | .real kk => recOracle (realStep D nce hd L kk.1) (realStep D nce hd L kk.2) s q
  | .ideal => recOracle (dirIdeal L) (dirIdeal L) s q

/-- **The record oracle of the connections**: the query `(j, q)` is the query `q` of the
connection `j`, with one writer and one reader state per direction and connection. -/
noncomputable def multiOracle (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd)
    (L : ℕ) (m : ℕ → CMode ((Kt × N) × (Kt × N))) (s : ℕ → DSt Pt Ct × DSt Pt Ct)
    (q : ℕ × RecQ Pt Ct) : PMF (RecA Pt Ct × (ℕ → DSt Pt Ct × DSt Pt Ct)) :=
  (connStep D nce hd L (m q.1) (s q.1) q.2).map fun x => (x.1, Function.update s q.1 x.2)

/-- The initial state of every connection. -/
def st0 : ℕ → DSt Pt Ct × DSt Pt Ct := fun _ => (((0, 0), []), ((0, 0), []))

/-- The view of a schedule over the connections in the modes `m`. -/
noncomputable def multiView (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd)
    (L : ℕ) (m : ℕ → CMode ((Kt × N) × (Kt × N)))
    (Sch : OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) : PMF V :=
  (OracleAdv.run (multiOracle D nce hd L m) Sch st0).map Prod.fst

end Multi

/-! ## The first phase, the tail and the reductions -/

section Games

variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

omit [Fintype Sec] [Nonempty Sec] in
/-- The step of the lift `liftQ` of an adversary of key queries, reads of names and opens. -/
def liftI (_ : Unit) : PQG ⊕ Unit → OracleAdv PQQ (PAQ Sec) ((PAG Sec ⊕ Bool) × Unit)
  | .inl q => .query (.inl q) fun a =>
      .ret (match a with
        | .inl a => .inl a
        | .inr _ => .inl (.inl (.inl (.error INCORRECT_STATE))), ())
  | .inr _ => .query (.inr (.inl ())) fun a =>
      .ret (match a with
        | .inr (.inl b) => .inr b
        | _ => .inr false, ())

omit [Fintype Sec] [Nonempty Sec] in
/-- The adversary of key queries, reads of names and opens as an adversary of the key interface
with reads and connections; it asks no read of a connection. -/
def liftQ (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) : OracleAdv PQQ (PAQ Sec) β :=
  (X.simulate (liftI (Sec := Sec)) ()).bind fun x => .ret x.1

omit [Fintype Sec] [Nonempty Sec] in
/-- The reads of the connections `0, …, n - 1`. -/
def readConns : ℕ → OracleAdv PQQ (PAQ Sec) (List (CR Sec))
  | 0 => .ret []
  | n + 1 => (readConns n).bind fun l => .query (.inr (.inr n)) fun a =>
      .ret (l ++ [match a with
        | .inr (.inr r) => r
        | _ => Option.none])

omit [Fintype Sec] [Nonempty Sec] in
/-- **The first phase**: the adversary `X` of key queries, reads of names and opens, then the
reads of the connections `0, …, q - 1`. -/
def readRedQ (q : ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) :
    OracleAdv PQQ (PAQ Sec) (β × List (CR Sec)) :=
  (liftQ X).bind fun b => (readConns q).bind fun l => .ret (b, l)

omit [Fintype Sec] [Nonempty Sec] in
/-- The connection `j` holds two honest keys. -/
def honAt (l : List (CR Sec)) (j : ℕ) : Bool :=
  match l[j]? with
  | some (some cs) => cs.1.2 && cs.2.2
  | _ => false

omit [Fintype Sec] [Nonempty Sec] in
/-- **The mode of the connection `j`** after the reads `l`. A connection that was not opened is
off. In the real game (`hyb = none`) an opened connection is real at the keys read. In the
hybrid `i` (`hyb = some i`) a connection `j < q` of two honest keys is ideal when `j < i`;
otherwise it is real, at the fresh secrets `fk j` in place of each honest key read and at the
key read in place of each dishonest key. -/
def modeOf {q : ℕ} (tk : Sec → Kt × N) (hyb : Option ℕ) (l : List (CR Sec))
    (fk : Fin q → Sec × Sec) (j : ℕ) : CMode ((Kt × N) × (Kt × N)) :=
  match l[j]? with
  | some (some cs) =>
    match hyb with
    | Option.none => .real (tk cs.1.1, tk cs.2.1)
    | some i =>
      if h : j < q then
        if cs.1.2 && cs.2.2 && decide (j < i) then .ideal
        else .real (tk (if cs.1.2 then (fk ⟨j, h⟩).1 else cs.1.1),
          tk (if cs.2.2 then (fk ⟨j, h⟩).2 else cs.2.1))
      else .off
  | _ => .off

omit [Fintype Sec] [Nonempty Sec] in
/-- The record view of the second phase at the fresh secrets `fk`. -/
noncomputable def viewQ {q : ℕ} (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (hyb : Option ℕ) (y : β × List (CR Sec)) (fk : Fin q → Sec × Sec) : PMF V :=
  multiView D nce hd L (modeOf tk hyb y.2 fk) (Sch y.1)

/-- The output bit after the first phase. -/
noncomputable def tailQ (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (hyb : Option ℕ) (y : β × List (CR Sec)) : PMF Bool :=
  (PMF.uniformFintype (Fin q → Sec × Sec)).bind fun fk =>
    (viewQ D tk nce hd L Sch hyb y fk).map (dist y.1)

/-- **The reduction to the key-schedule game with connections**: the first phase, then the
record view of the second phase and the output bit. -/
noncomputable def recRedQ (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (hyb : Option ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) :
    OracleAdv PQQ (PAQ Sec) Bool :=
  (readRedQ q X).bind fun y => .rand (tailQ q D tk nce hd L Sch dist hyb y) .ret

omit [Fintype Sec] [Nonempty Sec] in
/-- The simulator of the hybrid `i`: the queries of the connection `i` are forwarded, the other
connections are answered by their record oracles. -/
noncomputable def fwdI (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (m : ℕ → CMode ((Kt × N) × (Kt × N))) (i : ℕ) (s : ℕ → DSt Pt Ct × DSt Pt Ct)
    (q : ℕ × RecQ Pt Ct) :
    OracleAdv (RecQ Pt Ct) (RecA Pt Ct) (RecA Pt Ct × (ℕ → DSt Pt Ct × DSt Pt Ct)) :=
  if q.1 = i then .query q.2 fun a => .ret (a, s)
  else .rand (multiOracle D nce hd L m s q) .ret

/-- **The record schedule of the hybrid `i`**: the result `y` of the first phase is drawn from
`p` and the fresh secrets are drawn; when the connection `i` holds two honest keys the schedule
runs with the connection `i` forwarded, otherwise no record query is asked. -/
noncomputable def recSchQ (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (p : PMF (β × List (CR Sec))) (i : ℕ) :
    OracleAdv (RecQ Pt Ct) (RecA Pt Ct)
      ((β × List (CR Sec)) × (Fin q → Sec × Sec) × Option V) :=
  .rand p fun y => .rand (PMF.uniformFintype (Fin q → Sec × Sec)) fun fk =>
    if honAt y.2 i then
      ((Sch y.1).simulate (fwdI D nce hd L (modeOf tk (some i) y.2 fk) i) st0).bind fun x =>
        .ret (y, fk, some x.1)
    else .ret (y, fk, Option.none)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The distinguisher of the hybrid `i`**: the output bit on the view, and the output bit of
the view at the drawn secrets when the connection `i` does not hold two honest keys. -/
noncomputable def recDistQ (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (i : ℕ)
    (z : (β × List (CR Sec)) × (Fin q → Sec × Sec) × Option V) : SPComp Bool :=
  match z.2.2 with
  | some v => liftPMF (PMF.pure (dist z.1.1 v))
  | Option.none => liftPMF ((viewQ D tk nce hd L Sch (some i) z.1 z.2.1).map (dist z.1.1))

end Games

/-! ## The simulator of one connection -/

section Sim

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct]

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- **A uniform function with one value resampled is uniform.** -/
theorem uniform_bind_update {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) (F : (ι → α) → PMF β) :
    ((PMF.uniformFintype (ι → α)).bind fun f =>
      (PMF.uniformFintype α).bind fun a => F (Function.update f i a)) =
      (PMF.uniformFintype (ι → α)).bind F := by
  set e := Equiv.piSplitAt i (fun _ => α)
  have hU : PMF.uniformFintype (ι → α) =
      (PMF.uniformFintype (α × ({j // j ≠ i} → α))).map e.symm :=
    (PMF.uniformFintype_map_equiv e.symm).symm
  have hupd : ∀ b r a, Function.update (e.symm (b, r)) i a = e.symm (a, r) := by
    intro b r a
    funext j
    by_cases h : j = i
    · subst h
      simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, h]
  rw [hU, PMF.bind_map, PMF.bind_map, uniform_prod_bind, uniform_prod_bind]
  simp only [Function.comp_def, hupd, PMF.bind_const]
  rw [PMF.bind_comm]

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The composite oracle of the simulator `fwdI m i` against an oracle `O` that answers the
connection `i` in the mode `M` up to the state map `g` is the record oracle of the connections
in the modes `m` with `M` at `i`. -/
theorem simOracle_fwdI {U : Type} (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd)
    (L : ℕ) (m : ℕ → CMode ((Kt × N) × (Kt × N))) (i : ℕ) (M : CMode ((Kt × N) × (Kt × N)))
    (O : U → RecQ Pt Ct → PMF (RecA Pt Ct × U)) (g : U → DSt Pt Ct × DSt Pt Ct)
    (hO : ∀ t q, (O t q).map (Prod.map id g) = connStep D nce hd L M (g t) q)
    (z : (ℕ → DSt Pt Ct × DSt Pt Ct) × U) (d : ℕ × RecQ Pt Ct) :
    (OracleAdv.simOracle (fwdI D nce hd L m i) O z d).map
        (Prod.map id fun w => Function.update w.1 i (g w.2)) =
      multiOracle D nce hd L (Function.update m i M) (Function.update z.1 i (g z.2)) d := by
  obtain ⟨s, t⟩ := z
  obtain ⟨j, q⟩ := d
  by_cases h : j = i
  · subst h
    simp only [OracleAdv.simOracle, fwdI, ↓reduceIte, OracleAdv.run_query, OracleAdv.run_ret,
      multiOracle, Function.update_self, ← hO, PMF.map_comp, PMF.map_bind, PMF.pure_map]
    simp [← PMF.bind_pure_comp, Function.comp_def]
  · simp only [OracleAdv.simOracle, fwdI, h, ↓reduceIte, OracleAdv.run_rand, OracleAdv.run_ret,
      multiOracle, Function.update_of_ne h]
    simp [← PMF.bind_pure_comp, Function.comp_def, Function.update_comm h, PMF.bind_bind]

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- **A run of the simulator `fwdI m i`** against an oracle that answers the connection `i` in
the mode `M` is a run of the record oracle of the connections in the modes `m` with `M` at
`i`. -/
theorem run_fwdI {U α γ : Type} (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd)
    (L : ℕ) (m : ℕ → CMode ((Kt × N) × (Kt × N))) (i : ℕ) (M : CMode ((Kt × N) × (Kt × N)))
    (O : U → RecQ Pt Ct → PMF (RecA Pt Ct × U)) (g : U → DSt Pt Ct × DSt Pt Ct)
    (hO : ∀ t q, (O t q).map (Prod.map id g) = connStep D nce hd L M (g t) q)
    (Sch : OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) α) (k : α → γ)
    (s : ℕ → DSt Pt Ct × DSt Pt Ct) (t : U) :
    (OracleAdv.run O ((Sch.simulate (fwdI D nce hd L m i) s).bind fun x => .ret (k x.1)) t).map
        Prod.fst =
      (OracleAdv.run (multiOracle D nce hd L (Function.update m i M)) Sch
        (Function.update s i (g t))).map fun x => k x.1 := by
  have h := OracleAdv.run_map_state _ _ (fun w : (ℕ → DSt Pt Ct × DSt Pt Ct) × U =>
    Function.update w.1 i (g w.2)) (simOracle_fwdI D nce hd L m i M O g hO) Sch (s, t)
  rw [← h, OracleAdv.run_bind, OracleAdv.run_simulate]
  simp only [OracleAdv.run_ret, PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.pure_map,
    PMF.map_comp, Prod.map_fst, id_eq]
  exact PMF.bind_pure_comp _ _

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The real record oracle of core `RecordView` answers a connection in the real mode. -/
theorem recOracle_real (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (kk : (Kt × N) × (Kt × N)) (t : ((ℕ × ℕ) × Unit) × ((ℕ × ℕ) × Unit)) (q : RecQ Pt Ct) :
    (recOracle (dirReal D nce hd L kk.1) (dirReal D nce hd L kk.2) t q).map
        (Prod.map id fun t => ((t.1.1, []), (t.2.1, []))) =
      connStep D nce hd L (.real kk) ((t.1.1, []), (t.2.1, [])) q := by
  rcases q with ⟨d, x⟩ | ⟨d, x⟩ <;> cases d <;>
    simp [connStep, recOracle, RecQ.dir, RecQ.body, realStep, PMF.map_comp, Function.comp_def]

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The ideal record oracle of core `RecordView` answers a connection in the ideal mode. -/
theorem recOracle_ideal (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (t : DSt Pt Ct × DSt Pt Ct) (q : RecQ Pt Ct) :
    (recOracle (dirIdeal L) (dirIdeal L) t q).map (Prod.map id id) =
      connStep D nce hd L .ideal t q := by
  simp only [Prod.map_id, PMF.map_id, connStep]

end Sim

/-! ## The modes of the hybrids -/

section Modes

variable {N Kt : Type}

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The hybrids `i` and `i + 1` agree at every connection other than `i`. -/
theorem modeOf_succ_ne {q : ℕ} (tk : Sec → Kt × N) (l : List (CR Sec)) (fk : Fin q → Sec × Sec)
    (i j : ℕ) (h : j ≠ i) : modeOf tk (some i) l fk j = modeOf tk (some (i + 1)) l fk j := by
  unfold modeOf
  split
  · grind
  · rfl

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The hybrids `i` and `i + 1` agree when the connection `i` does not hold two honest keys. -/
theorem modeOf_nonhon {q : ℕ} (tk : Sec → Kt × N) (l : List (CR Sec)) (fk : Fin q → Sec × Sec)
    (i : ℕ) (h : honAt l i = false) : modeOf tk (some i) l fk = modeOf tk (some (i + 1)) l fk := by
  funext j
  by_cases hj : j = i
  · subst hj
    unfold modeOf
    unfold honAt at h
    split
    · grind
    · rfl
  · exact modeOf_succ_ne tk l fk i j hj

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- At a connection of two honest keys, the ideal mode at `i` in the hybrid `i` is the hybrid
`i + 1`. -/
theorem modeOf_hon_ideal {q : ℕ} (tk : Sec → Kt × N) (l : List (CR Sec))
    (fk : Fin q → Sec × Sec) (i : ℕ) (hi : i < q) (h : honAt l i = true) :
    Function.update (modeOf tk (some i) l fk) i .ideal = modeOf tk (some (i + 1)) l fk := by
  funext j
  by_cases hj : j = i
  · subst hj
    unfold modeOf
    unfold honAt at h
    split
    · grind
    · grind
  · rw [Function.update_of_ne hj]
    exact modeOf_succ_ne tk l fk i j hj

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- At a connection of two honest keys, the real mode at `i` at the secrets `a` in the hybrid
`i` is the hybrid `i` with the fresh secrets of `i` replaced by `a`. -/
theorem modeOf_hon_real {q : ℕ} (tk : Sec → Kt × N) (l : List (CR Sec))
    (fk : Fin q → Sec × Sec) (i : ℕ) (hi : i < q) (h : honAt l i = true) (a : Sec × Sec) :
    Function.update (modeOf tk (some i) l fk) i (.real (tk a.1, tk a.2)) =
      modeOf tk (some i) l (Function.update fk ⟨i, hi⟩ a) := by
  funext j
  by_cases hj : j = i
  · subst hj
    unfold modeOf
    unfold honAt at h
    split
    · grind
    · grind
  · rw [Function.update_of_ne hj]
    unfold modeOf
    split
    · grind [Function.update_of_ne, Fin.ext_iff]
    · rfl

end Modes

/-! ## The record hybrid -/

section Hops

variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- The acceptance of `recRedQ` in a keyed game is the output distribution of the first phase
followed by the coin `tailQ`. -/
theorem accept_recRedQ (K : KeyedGame PQQ (PAQ Sec)) (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (hyb : Option ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) :
    K.accept (recRedQ q D tk nce hd L Sch dist hyb X) =
      ((outDist K (readRedQ q X)).bind (tailQ q D tk nce hd L Sch dist hyb)) true := by
  unfold KeyedGame.accept recRedQ outDist
  simp only [run_bind_rand_fst]
  rw [PMF.bind_bind]

omit [BertieDeps] in
/-- **Hop 3, one step of the record hybrid.** The hybrids `i` and `i + 1` differ in the
connection `i` only, which is real at fresh uniform secrets in the first and ideal in the
second when it holds two honest keys; the difference is the record bound of core `RecordView`
at the schedule `recSchQ` and the distinguisher `recDistQ` (`advantageA_rec_le`). -/
theorem rec_hop_q (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) (q : ℕ)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (i : ℕ) (hi : i < q) :
    absDiff
        ((hubIdealQ G ks e zero a0 u O).accept (recRedQ q D tk nce hd L Sch dist (some i) X))
        ((hubIdealQ G ks e zero a0 u O).accept
          (recRedQ q D tk nce hd L Sch dist (some (i + 1)) X)) ≤
      recBound D tk nce hd L
        (recSchQ q D tk nce hd L Sch (outDist (hubIdealQ G ks e zero a0 u O) (readRedQ q X)) i)
        (recDistQ q D tk nce hd L Sch dist i) := by
  rw [accept_recRedQ, accept_recRedQ]
  generalize outDist (hubIdealQ G ks e zero a0 u O) (readRedQ q X) = p
  have hst : ∀ t : DSt Pt Ct × DSt Pt Ct, t = (((0, 0), []), ((0, 0), [])) →
      Function.update st0 i t = st0 := fun t ht => by
    rw [ht]
    exact Function.update_eq_self i st0
  have eD : outBool (recDistQ q D tk nce hd L Sch dist i) = fun z => match z.2.2 with
      | some v => PMF.pure (dist z.1.1 v)
      | Option.none => (viewQ D tk nce hd L Sch (some i) z.1 z.2.1).map (dist z.1.1) := by
    funext z
    rcases z with ⟨y, fk, _ | v⟩ <;> simp only <;> exact congrFun (outBool_lift _) _
  have hv : ∀ kk, recViewAt D nce hd L (recSchQ q D tk nce hd L Sch p i) kk =
      p.bind fun y => (PMF.uniformFintype (Fin q → Sec × Sec)).bind fun fk =>
        if honAt y.2 i = true then
          (multiView D nce hd L (Function.update (modeOf tk (some i) y.2 fk) i (.real kk))
            (Sch y.1)).map (fun v => (y, fk, some v))
        else PMF.pure (y, fk, Option.none) := by
    intro kk
    unfold recViewAt recSchQ
    simp only [OracleAdv.run_rand, PMF.map_bind]
    refine congrArg _ (funext fun y => congrArg _ (funext fun fk => ?_))
    split_ifs
    · rw [run_fwdI D nce hd L _ i (.real kk) _
        (fun t : ((ℕ × ℕ) × Unit) × ((ℕ × ℕ) × Unit) => ((t.1.1, []), (t.2.1, [])))
        (recOracle_real D nce hd L kk) (Sch y.1) (fun v => (y, fk, some v)), hst _ rfl]
      unfold multiView
      rw [PMF.map_comp]
      rfl
    · simp only [OracleAdv.run_ret, PMF.pure_map]
  have hv2 : (OracleAdv.run (recOracle (dirIdeal L) (dirIdeal L))
      (recSchQ q D tk nce hd L Sch p i) (((0, 0), []), ((0, 0), []))).map Prod.fst =
      p.bind fun y => (PMF.uniformFintype (Fin q → Sec × Sec)).bind fun fk =>
        if honAt y.2 i = true then
          (multiView D nce hd L (Function.update (modeOf tk (some i) y.2 fk) i .ideal)
            (Sch y.1)).map (fun v => (y, fk, some v))
        else PMF.pure (y, fk, Option.none) := by
    unfold recSchQ
    simp only [OracleAdv.run_rand, PMF.map_bind]
    refine congrArg _ (funext fun y => congrArg _ (funext fun fk => ?_))
    split_ifs
    · rw [run_fwdI D nce hd L _ i .ideal _ id (recOracle_ideal D nce hd L) (Sch y.1)
        (fun v => (y, fk, some v)), hst (id _) rfl]
      unfold multiView
      rw [PMF.map_comp]
      rfl
    · simp only [OracleAdv.run_ret, PMF.pure_map]
  have e1 : ((PMF.uniformFintype (Sec × Sec)).bind fun pr =>
      (recViewAt D nce hd L (recSchQ q D tk nce hd L Sch p i) ((tkPRG tk).stretch pr)).bind
        (outBool (recDistQ q D tk nce hd L Sch dist i))) =
      p.bind (tailQ q D tk nce hd L Sch dist (some i)) := by
    simp only [hv, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun y => ?_)
    rw [PMF.bind_comm]
    unfold tailQ viewQ
    by_cases hy : honAt y.2 i = true
    · simp only [hy, ↓reduceIte, PMF.bind_map, eD, Function.comp_def]
      have hs : ∀ a : Sec × Sec, (tkPRG tk).stretch a = (tk a.1, tk a.2) := fun _ => rfl
      simp only [hs, modeOf_hon_real tk y.2 _ i hi hy]
      refine (uniform_bind_update (⟨i, hi⟩ : Fin q) (fun fk =>
        (multiView D nce hd L (modeOf tk (some i) y.2 fk) (Sch y.1)).bind
          fun x => PMF.pure (dist y.1 x))).trans ?_
      exact congrArg _ (funext fun fk => PMF.bind_pure_comp _ _)
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, eD, PMF.bind_const]
      rfl
  have h0 : prTrue (SPComp.bind (SPComp.bind (SPComp.sample (TKey Sec))
      (recRealView D tk nce hd L (recSchQ q D tk nce hd L Sch p i)))
        (recDistQ q D tk nce hd L Sch dist i)) Heap.empty =
      (p.bind (tailQ q D tk nce hd L Sch dist (some i))) true := by
    unfold recRealView
    rw [sample_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF_bind, PMF.bind_bind, ← e1]
    simp only [TKey, uniform_prod_bind, PMF.bind_const]
  have h1 : prTrue (SPComp.bind (recIdealView L (recSchQ q D tk nce hd L Sch p i))
        (recDistQ q D tk nce hd L Sch dist i)) Heap.empty =
      (p.bind (tailQ q D tk nce hd L Sch dist (some (i + 1)))) true := by
    unfold recIdealView
    rw [prTrue_liftPMF_bind, hv2]
    simp only [PMF.bind_bind]
    congr 1
    refine congrArg _ (funext fun y => congrArg _ (funext fun fk => ?_))
    unfold viewQ
    by_cases hy : honAt y.2 i = true
    · simp only [hy, ↓reduceIte, PMF.bind_map, eD, Function.comp_def,
        modeOf_hon_ideal tk y.2 fk i hi hy]
      exact PMF.bind_pure_comp _ _
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, eD, viewQ]
      rw [modeOf_nonhon tk y.2 fk i (by simpa using hy)]
  have hA := advantageA_rec_le D tk nce hd L (recSchQ q D tk nce hd L Sch p i) hn
    (recDistQ q D tk nce hd L Sch dist i)
  refine le_of_eq_of_le ?_ hA
  simp only [AdvantageA, Advantage, absDiff, h0, h1]

omit [BertieDeps] in
/-- **Hop 3, the record hybrid**: from every honest connection real at fresh secrets to every
honest connection ideal, one record bound per connection. -/
theorem rec_hyb_q (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) (q : ℕ)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) :
    absDiff
        ((hubIdealQ G ks e zero a0 u O).accept (recRedQ q D tk nce hd L Sch dist (some 0) X))
        ((hubIdealQ G ks e zero a0 u O).accept (recRedQ q D tk nce hd L Sch dist (some q) X)) ≤
      ∑ i ∈ Finset.range q, recBound D tk nce hd L
        (recSchQ q D tk nce hd L Sch (outDist (hubIdealQ G ks e zero a0 u O) (readRedQ q X)) i)
        (recDistQ q D tk nce hd L Sch dist i) := by
  have key : ∀ m, m ≤ q →
      absDiff
        ((hubIdealQ G ks e zero a0 u O).accept (recRedQ q D tk nce hd L Sch dist (some 0) X))
        ((hubIdealQ G ks e zero a0 u O).accept (recRedQ q D tk nce hd L Sch dist (some m) X)) ≤
      ∑ i ∈ Finset.range m, recBound D tk nce hd L
        (recSchQ q D tk nce hd L Sch (outDist (hubIdealQ G ks e zero a0 u O) (readRedQ q X)) i)
        (recDistQ q D tk nce hd L Sch dist i) := by
    intro m
    induction m with
    | zero => intro _; simp [absDiff]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      exact (absDiff_triangle _ _ _).trans (add_le_add (ih (Nat.le_of_succ_le hm))
        (rec_hop_q G ks e zero a0 u O q D tk nce hd L hn Sch dist X m hm))
  exact key q le_rfl

end Hops

/-! ## The first phase asks no read of a key and the queries it asks -/

section Phases

variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

/-- A query of an adversary of key queries, reads of names and opens that reads neither `CAT` nor
`SAT`. -/
def rdOK : PQG ⊕ Unit → Prop
  | .inl (.inr n) => nm n ≠ .CAT ∧ nm n ≠ .SAT
  | _ => True

/-- A query of the first phase: no read of a connection, and no read of the name `CAT` or
`SAT`. -/
def notRead : PQQ → Prop
  | .inl (.inr n) => nm n ≠ .CAT ∧ nm n ≠ .SAT
  | .inr (.inr _) => False
  | _ => True

/-- The read of a connection. -/
def isRead : PQQ → Prop
  | .inr (.inr _) => True
  | _ => False

/-- The number of queries of the key-schedule game that the name layer with connections asks at
a query: one at a key query or a read of a name, none at an open, two at a read of a
connection. -/
def costQ : PQQ → ℕ
  | .inl _ => 1
  | .inr (.inl _) => 0
  | .inr (.inr _) => 2

omit [DecidableEq Sec] [DecidableEq W] [DecidableEq Hs] [BertieDeps] [Fintype Sec]
  [Nonempty Sec] in
/-- A step of the name layer neither reads nor evaluates a key. -/
theorem nameL_step_clean (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (n : KSName)
    (st : NameSt W Hs) (q : PQ) :
    CatCrypt.Crypto.OracleAdv.AllQ (cleanAt n) ((nameL e a0).step st q) := by
  unfold nameL
  rcases q with q | q <;> cases q <;> dsimp only <;> (repeat' split) <;>
    first
    | trivial
    | exact ⟨fun _ => trivial, fun a => by dsimp only; (try split) <;> trivial⟩

omit [DecidableEq Sec] [DecidableEq W] [DecidableEq Hs] [BertieDeps] [Fintype Sec]
  [Nonempty Sec] in
/-- A step of the name layer asks at most one query. -/
theorem nameL_step_qb (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (st : NameSt W Hs) (q : PQ) :
    ((nameL e a0).step st q).IsQueryBoundBy (fun _ => 1) 1 := by
  unfold nameL
  rcases q with q | q <;> cases q <;> dsimp only <;> (repeat' split) <;>
    first
    | trivial
    | exact ⟨le_rfl, fun a => by dsimp only; (try split) <;> trivial⟩

omit [DecidableEq Sec] [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- **A step of the name layer with connections at a query of the first phase neither reads nor
evaluates a key of `CAT` or `SAT`.** -/
theorem nameLQ_impl_clean (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (n : KSName)
    (hn : n = .CAT ∨ n = .SAT) (s : QSt W Hs) (d : PQQ) (hd : notRead d) :
    AllQ (cleanAt n) ((nameLQ (Sec := Sec) e a0).impl s d) := by
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with (q | m) | _ | i
  · exact AllQ.bind (AllQ.bind (nameL_step_clean e a0 n s.nst q) fun _ => trivial)
      fun _ => trivial
  · refine AllQ.bind ?_ fun _ => trivial
    dsimp only [nameLG]
    split
    · refine ⟨cleanAt_of_ne n _ ?_, fun _ => trivial⟩
      rcases hn with rfl | rfl
      · exact fun h => hd.1 (by injection h)
      · exact fun h => hd.2 (by injection h)
    · trivial
  · dsimp only [nameLQ]
    (repeat' split) <;> trivial
  · exact hd.elim

omit [DecidableEq Sec] [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- A step of the name layer with connections at a read asks `GET` queries only. -/
theorem nameLQ_impl_get (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (s : QSt W Hs) (d : PQQ) (hd : isRead d) :
    CatCrypt.Crypto.OracleAdv.AllQ getQ ((nameLQ (Sec := Sec) e a0).impl s d) := by
  unfold OProt.impl
  refine CatCrypt.Crypto.OracleAdv.AllQ.bind ?_ fun _ => trivial
  rcases d with q | _ | i
  · exact hd.elim
  · exact hd.elim
  · dsimp only [nameLQ]
    split
    · exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
    · trivial

omit [DecidableEq Sec] [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- A step of the name layer with connections asks at most `costQ` queries. -/
theorem nameLQ_impl_qb (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (s : QSt W Hs) (d : PQQ) :
    ((nameLQ (Sec := Sec) e a0).impl s d).IsQueryBoundBy (fun _ => 1) (costQ d) := by
  unfold OProt.impl
  refine OracleAdv.isQueryBoundBy_bind (b := 0) ?_ fun _ => trivial
  rcases d with (q | m) | _ | i
  · exact OracleAdv.isQueryBoundBy_bind (b := 0)
      (OracleAdv.isQueryBoundBy_bind (b := 0) (nameL_step_qb e a0 s.nst q) fun _ => trivial)
      fun _ => trivial
  · refine OracleAdv.isQueryBoundBy_bind (b := 0) ?_ fun _ => trivial
    dsimp only [nameLG]
    split
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
  · dsimp only [nameLQ]
    (repeat' split) <;> trivial
  · dsimp only [nameLQ]
    split
    · exact ⟨by grind, fun _ => ⟨by grind, fun _ => trivial⟩⟩
    · trivial

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The lift of an adversary that reads neither `CAT` nor `SAT` asks queries of the first phase
only. -/
theorem allQ_liftQ {X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β} (hXr : AllQ rdOK X) :
    AllQ notRead (liftQ (Sec := Sec) X) := by
  unfold liftQ
  refine AllQ.bind (AllQ.simulate (P := rdOK) (fun s d hd => ?_) hXr ()) fun _ => trivial
  rcases d with (d | m) | d
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨hd, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The first phase asks queries of the first phase only, before the reads of the
connections. -/
theorem readRedQ_phased (q : ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β)
    (hXr : AllQ rdOK X) :
    Phased notRead isRead (readRedQ (Sec := Sec) q X) := by
  have hl : AllQ notRead (liftQ (Sec := Sec) X) := allQ_liftQ hXr
  have hr : ∀ m, CatCrypt.Crypto.OracleAdv.AllQ isRead (readConns (Sec := Sec) m) := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih =>
      exact CatCrypt.Crypto.OracleAdv.AllQ.bind ih fun _ => ⟨trivial, fun _ => trivial⟩
  unfold readRedQ
  exact Phased.of_allQ_bind hl fun _ => Phased.of_allQ
    (CatCrypt.Crypto.OracleAdv.AllQ.bind (hr q) fun _ => trivial)

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd] in
/-- **The reduction is in two phases**: queries of the first phase, then reads of connections
only. -/
theorem recRedQ_phased (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (hyb : Option ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β)
    (hXr : AllQ rdOK X) :
    Phased notRead isRead (recRedQ q D tk nce hd L Sch dist hyb X) := by
  unfold recRedQ
  exact Phased.bind (readRedQ_phased q X hXr) fun _ _ => trivial

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- **The keys of `CAT` and `SAT` are read only after the first phase**: for an adversary that
reads neither name, the reduction of the name layer with connections neither reads nor evaluates
a key of `n ∈ {CAT, SAT}`, and then asks only `GET` queries. -/
theorem nameLQ_phased (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (n : KSName)
    (hn : n = .CAT ∨ n = .SAT)
    (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (hyb : Option ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β)
    (hXr : AllQ rdOK X) :
    Phased (cleanAt n) getQ ((nameLQ e a0).simRed (recRedQ q D tk nce hd L Sch dist hyb X)) := by
  unfold OProt.simRed
  exact Phased.bind (Phased.simulate (fun s d hd => nameLQ_impl_clean e a0 n hn s d hd)
    (fun s d hd => nameLQ_impl_get e a0 s d hd)
    (recRedQ_phased q D tk nce hd L Sch dist hyb X hXr) _) fun _ => trivial

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The first phase of an adversary of at most `n` queries asks queries of cost at most
`n + 2 q`. -/
theorem readRedQ_qb (q : ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (n : ℕ)
    (hX : X.IsQueryBound n) : (readRedQ (Sec := Sec) q X).IsQueryBoundBy costQ (n + 2 * q) := by
  have hl : (liftQ (Sec := Sec) X).IsQueryBoundBy costQ n := by
    unfold liftQ
    refine OracleAdv.isQueryBoundBy_bind (b := 0)
      (OracleAdv.isQueryBoundBy_simulate _ (fun _ => 1) costQ (fun s d => ?_)
        hX.isQueryBoundBy_one ()) fun _ => trivial
    rcases d with d | d
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  have hr : ∀ m, (readConns (Sec := Sec) m).IsQueryBoundBy costQ (2 * m) := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih =>
      rw [readConns]
      refine (OracleAdv.isQueryBoundBy_bind (b := 2) ih fun _ => ?_).mono (by omega)
      exact ⟨le_rfl, fun _ => trivial⟩
  unfold readRedQ
  exact OracleAdv.isQueryBoundBy_bind hl fun _ =>
    OracleAdv.isQueryBoundBy_bind (b := 0) (hr q) fun _ => trivial

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- **The reduction of the name layer with connections asks at most `n + 2 q` queries** for an
adversary of at most `n` queries. -/
theorem nameLQ_simRed_qb (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (hyb : Option ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (n : ℕ)
    (hX : X.IsQueryBound n) :
    ((nameLQ e a0).simRed (recRedQ q D tk nce hd L Sch dist hyb X)).IsQueryBoundBy (fun _ => 1)
      (n + 2 * q) := by
  have hR : (recRedQ q D tk nce hd L Sch dist hyb X).IsQueryBoundBy costQ (n + 2 * q) := by
    unfold recRedQ
    exact OracleAdv.isQueryBoundBy_bind (b := 0) (readRedQ_qb q X n hX) fun _ _ => trivial
  unfold OProt.simRed
  exact OracleAdv.isQueryBoundBy_bind (b := 0)
    (OracleAdv.isQueryBoundBy_simulate _ costQ (fun _ => 1)
      (fun s d => nameLQ_impl_qb e a0 s d) hR _) fun _ => trivial

end Phases

/-! ## The queries of the reduction to a key package without children -/

section FreshQueries

variable {N' L' SH' SQ' SA' W' A' Hs' Sec' : Type} [DecidableEq N'] [DecidableEq L']
  [DecidableEq SH'] [DecidableEq W'] [DecidableEq A'] [DecidableEq Hs'] [DecidableEq Sec']

omit [DecidableEq L'] [DecidableEq SH'] [DecidableEq W'] [DecidableEq A'] [DecidableEq Hs']
  [DecidableEq Sec'] [BertieDeps] in
/-- A query of no cost at the key package of `p` followed by programs of cost `m`. -/
theorem qb_query0 (p : N') (d : HQ N' L' SH' SQ' W' A' Hs' Sec') (hd : costP p d = 0)
    (f : HA N' SH' SA' A' Hs' Sec' → Pg N' L' SH' SQ' SA' W' A' Hs' Sec') (m : ℕ)
    (hf : ∀ a, (f a).IsQueryBoundBy (costP p) m) :
    (OracleAdv.query d f : Pg N' L' SH' SQ' SA' W' A' Hs' Sec').IsQueryBoundBy (costP p) m := by
  refine ⟨by omega, fun a => ?_⟩
  rw [hd, Nat.sub_zero]
  exact hf a

omit [DecidableEq L'] [DecidableEq W'] [DecidableEq Hs'] [DecidableEq Sec'] [BertieDeps] in
/-- **The extract step of a name that is not a child of `p` asks at most one query of `p`**, its
registration, when `p` is the salt of no name extracted by a source. -/
theorem qb_doXtr_one (I : KDInst N' L' SH' SQ' SA' W' A' Hs' Sec') (p n : N')
    (hns : ∀ s i, I.G.kind n = .xtr s i .src → s ≠ p) (hn : I.G.chld p n = false)
    (h₁ h₂ : GH N' SH' A') : (doXtr I n h₁ h₂).IsQueryBoundBy (costP p) 1 := by
  unfold doXtr
  split
  · rename_i s i hk
    split
    · rename_i hc
      have hi : i ≠ p := by simpa [KDGraph.chld, KDGraph.keyParent, hk] using hn
      refine qb_query0 p _ (costP_ne p _ fun e => hi ?_) _ _ fun a => ?_
      · cases e; exact hc.2.symm.trans (by grind)
      · dsimp only
        split
        · exact qb_fwd p _
        · trivial
    · trivial
  · rename_i s i hk
    split
    · rename_i hc
      have hs : s ≠ p := by simpa [KDGraph.chld, KDGraph.keyParent, hk] using hn
      refine qb_query0 p _ (costP_ne p _ fun e => hs ?_) _ _ fun a => ?_
      · cases e; exact hc.1.symm.trans (by grind)
      · dsimp only
        split
        · exact qb_fwd p _
        · trivial
    · trivial
  · rename_i s i hk
    split
    · split
      · rename_i hc
        refine qb_query0 p _ (costP_ne p _ fun e => hns s i hk ?_) _ _ fun a => ?_
        · cases e; exact hc.1.symm.trans (by grind)
        · dsimp only
          split
          · refine qb_query0 p _ (costP_ne p _ fun e => by cases e) _ _ fun b => ?_
            split
            · exact qb_fwd p _
            · trivial
          · trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq L'] [DecidableEq SH'] [DecidableEq W'] [DecidableEq A'] [DecidableEq Hs']
  [DecidableEq Sec'] [BertieDeps] in
/-- **The expand step of a name that is not a child of `p` asks at most one query of `p`**, its
registration. -/
theorem qb_doXpd_one (I : KDInst N' L' SH' SQ' SA' W' A' Hs' Sec') (p n : N')
    (hn : I.G.chld p n = false) (h : GH N' SH' A') (a : A') :
    (doXpd I n h a).IsQueryBoundBy (costP p) 1 := by
  unfold doXpd
  split
  · rename_i q hk
    split
    · rename_i hc
      have hq : h.name ≠ p := fun e => by
        simp [KDGraph.chld, KDGraph.keyParent, hk, ← hc.1, e] at hn
      refine qb_query0 p _ (costP_ne p _ fun e => hq (by cases e; grind)) _ _ fun x => ?_
      split
      · refine qb_query0 p _ (costP_ne p _ fun e => by cases e) _ _ fun y => ?_
        split
        · split
          · refine qb_query0 p _ (costP_ne p _ fun e => hq (by cases e; grind)) _ _ fun z => ?_
            dsimp only
            split
            · exact qb_fwd p _
            · trivial
          · trivial
        · trivial
      · trivial
    · trivial
  · rename_i q hk
    split
    · rename_i hc
      have hq : h.name ≠ p := fun e => by
        simp [KDGraph.chld, KDGraph.keyParent, hk, ← hc.1, e] at hn
      refine qb_query0 p _ (costP_ne p _ fun e => hq (by cases e; grind)) _ _ fun x => ?_
      split
      · refine qb_query0 p _ (costP_ne p _ fun e => by cases e) _ _ fun y => ?_
        split
        · refine qb_query0 p _ (costP_ne p _ fun e => hq (by cases e; grind)) _ _ fun z => ?_
          dsimp only
          split
          · exact qb_fwd p _
          · trivial
        · trivial
      · trivial
    · trivial
  · trivial

omit [DecidableEq L'] [DecidableEq W'] [DecidableEq Hs'] [DecidableEq Sec'] [BertieDeps] in
/-- **A step of the layer of every name asks at most one query of a name without children.** -/
theorem qb_layer_all (I : KDInst N' L' SH' SQ' SA' W' A' Hs' Sec') (p : N')
    (hch : ∀ m, I.G.keyName m ≠ some p) (d : HQ N' L' SH' SQ' W' A' Hs' Sec') :
    ((layer I allN).impl () d).IsQueryBoundBy (costP p) 1 := by
  unfold OProt.impl
  refine OracleAdv.isQueryBoundBy_bind (b := 0) ?_ fun _ => trivial
  rcases d with ⟨_ | m | m, c⟩
  · exact qb_fwd p _
  swap
  · exact qb_fwd p _
  cases c with
  | set h hon k =>
    simp only [layer]
    split
    · trivial
    · exact qb_fwd p _
  | xtr h₁ h₂ =>
    simp only [layer, allN, ↓reduceIte]
    exact qb_doXtr_one I p m (fun s i hk e => hch m (by simp [KDGraph.keyName, hk, e]))
      (chld_eq_false I p hch m) h₁ h₂
  | xpd h a =>
    simp only [layer, allN, ↓reduceIte]
    exact qb_doXpd_one I p m (chld_eq_false I p hch m) h a
  | _ => exact qb_fwd p _

omit [DecidableEq L'] [DecidableEq SH'] [DecidableEq W'] [DecidableEq A'] [DecidableEq Hs']
  [DecidableEq Sec'] [BertieDeps] in
/-- A step of the adversary's interface asks at most one query. -/
theorem qb_outL (I : KDInst N' L' SH' SQ' SA' W' A' Hs' Sec') (s : Unit)
    (d : HQ N' L' SH' SQ' W' A' Hs' Sec') :
    ((outL I).impl s d).IsQueryBoundBy (fun _ => 1) 1 := by
  unfold OProt.impl
  refine OracleAdv.isQueryBoundBy_bind (b := 0) ?_ fun _ => trivial
  rcases d with ⟨_ | m | m, c⟩
  · cases c <;> exact trivial
  · cases c with
    | set h hon v =>
      cases h with
      | base m' i =>
        simp only [outL]
        split_ifs
        · exact ⟨le_rfl, fun _ => trivial⟩
        · trivial
      | _ => exact trivial
    | get h =>
      simp only [outL]
      split_ifs
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    | xtr _ _ => exact ⟨le_rfl, fun _ => trivial⟩
    | xpd _ _ => exact ⟨le_rfl, fun _ => trivial⟩
    | _ => exact trivial
  · cases c with
    | srcOwn q =>
      simp only [outL]
      split_ifs
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    | _ => exact trivial

omit [DecidableEq L'] [DecidableEq W'] [DecidableEq Hs'] [DecidableEq Sec'] [BertieDeps] in
/-- **The reduction to the key package of a name without children asks at most the queries of
the adversary.** -/
theorem freshRed_isQueryBound (I : KDInst N' L' SH' SQ' SA' W' A' Hs' Sec')
    (K : Ix N' → KeyedGame (CQ N' L' SH' SQ' W' A' Hs' Sec') (CA N' SH' SA' A' Hs' Sec'))
    (n : N') (hch : ∀ m, I.G.keyName m ≠ some n)
    (Y : OracleAdv (HQ N' L' SH' SQ' W' A' Hs' Sec') (HA N' SH' SA' A' Hs' Sec') Bool) (m : ℕ)
    (hY : Y.IsQueryBoundBy (fun _ => 1) m) : (freshRed I K n Y).IsQueryBound m := by
  unfold freshRed CatCrypt.GameLang.isumRed OProt.simRed
  refine isumSim_isQueryBound _ _ _ _ ?_ _
  have h1 := OracleAdv.isQueryBoundBy_simulate _ (fun _ => 1) (fun _ => 1)
    (fun s d => qb_outL I s d) hY ()
  have h2 := OracleAdv.isQueryBoundBy_bind (b := 0) h1
    (f := fun x => (.ret x.1 : OracleAdv (HQ N' L' SH' SQ' W' A' Hs' Sec')
      (HA N' SH' SA' A' Hs' Sec') Bool)) fun _ => trivial
  have h3 := OracleAdv.isQueryBoundBy_simulate _ (fun _ => 1) (costP n)
    (fun _ d => qb_layer_all I n hch d) h2 ()
  have h4 := OracleAdv.isQueryBoundBy_bind (b := 0) h3
    (f := fun x => (.ret x.1 : OracleAdv (HQ N' L' SH' SQ' W' A' Hs' Sec')
      (HA N' SH' SA' A' Hs' Sec') Bool)) fun _ => trivial
  have h5 := OracleAdv.isQueryBoundBy_simulate _ (costP n) (costP n)
    (fun s d => qb_latch endA deadA (costP n) s d) h4 none
  have h6 := OracleAdv.isQueryBoundBy_bind (b := 0) h5
    (f := fun x => (.ret x.1 : OracleAdv (HQ N' L' SH' SQ' W' A' Hs' Sec')
      (HA N' SH' SA' A' Hs' Sec') Bool)) fun _ => trivial
  simp only [Nat.add_zero] at h6
  exact h6

end FreshQueries

/-! ## Freshness of the keys read at `CAT` and `SAT` -/

section Fresh

variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

/-- **The freshness term of the keys read**: `4 (n + 1)² / |Sec|`, the freshness terms of the
names `CAT` and `SAT` at `n` queries. -/
noncomputable def freshTermQ (Sec : Type) [Fintype Sec] (n : ℕ) : ℝ≥0∞ :=
  4 * ((n : ℝ≥0∞) + 1) ^ 2 / Fintype.card Sec

omit [DecidableEq Sec] [BertieDeps] in
/-- Two freshness terms of uniform keys at `n` queries are the freshness term of the keys
read. -/
theorem freshBound_two_uniform (n : ℕ) :
    CatCrypt.Crypto.KeySchedule.freshBound (PMF.uniformFintype Sec) n +
        CatCrypt.Crypto.KeySchedule.freshBound (PMF.uniformFintype Sec) n =
      freshTermQ Sec n := by
  have hc : CatCrypt.Crypto.CryptoVerifLogic.collProb (PMF.uniformFintype Sec) (id : Sec → Sec) =
      (Fintype.card Sec : ℝ≥0∞)⁻¹ := by
    simp only [CatCrypt.Crypto.CryptoVerifLogic.collProb, PMF.map_id, PMF.uniformFintype_apply,
      ciSup_const]
  rw [CatCrypt.Crypto.KeySchedule.freshBound, hc, freshTermQ, div_eq_mul_inv]
  ring

/-- The split key package of the name `n` at the last configuration. -/
noncomputable def splitAt (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (n : KSName) :
    KeyedGame (CQ KSName String (ℕ × W) Unit W Hs Hs Sec) (CA KSName (ℕ × W) W Hs Hs Sec) :=
  splitPkg I.u I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n) .F

/-- **The game with the split key packages at `CAT` and `SAT`**: the last configuration with
the key packages of `CAT` and `SAT` replaced by their split key packages. -/
noncomputable def gksSplit2 (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) :
    KeyedGame (HQb W Hs Sec) (HAb W Hs Sec) :=
  gksOf I (Function.update (Function.update (comp I (cfgIdeal I)) (.key .CAT) (splitAt I .CAT))
    (.key .SAT) (splitAt I .SAT))

omit [DecidableEq Hs] [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- No name of the key schedule is derived under a key of `CAT` or `SAT`. -/
theorem bI_keyName_ne (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (n : KSName) (hn : n = .CAT ∨ n = .SAT) (m : KSName) :
    (bI G ks zero a0 u O).G.keyName m ≠ some n := by
  rcases hn with rfl | rfl <;> cases m <;> simp [KDGraph.keyName, tlsInst, tlsGraph, tlsKind]

omit [DecidableEq Hs] [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- The honest keys of `CAT` and `SAT` are sampled at the last configuration. -/
theorem bI_cfgIdeal_I (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (n : KSName) (hn : n = .CAT ∨ n = .SAT) :
    (cfgIdeal (bI G ks zero a0 u O)).I n = true := by
  rcases hn with rfl | rfl <;> rfl

omit [DecidableEq Hs] [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- `CAT` and `SAT` are output names when `O` says so. -/
theorem bI_out (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (n : KSName) (hn : O n = true) :
    (bI G ks zero a0 u O).G.out n = true := by
  simpa [tlsInst, tlsGraph, bertiePar] using hn

omit [Fintype Sec] [Nonempty Sec] in
/-- The reads `l` with each honest key of the connection `j < q` replaced by the fresh secret
`fk j`; the connections from `q` on are not read. -/
def replKeys (q : ℕ) (l : List (CR Sec)) (fk : Fin q → Sec × Sec) : List (CR Sec) :=
  List.ofFn fun j : Fin q =>
    match l[j.1]? with
    | some (some cs) => some (((if cs.1.2 then (fk j).1 else cs.1.1), cs.1.2),
        ((if cs.2.2 then (fk j).2 else cs.2.1), cs.2.2))
    | _ => Option.none

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [BertieDeps] in
/-- The real modes at the keys of the replaced reads are the modes of the hybrid `0`. -/
theorem modeOf_replKeys {q : ℕ} {Kt N : Type} (tk : Sec → Kt × N) (l : List (CR Sec))
    (fk fk' : Fin q → Sec × Sec) (j : ℕ) :
    modeOf tk Option.none (replKeys q l fk) fk' j = modeOf tk (some 0) l fk j := by
  grind [modeOf, replKeys]

omit [DecidableEq Hd] [SampleableType N] [SampleableType Kt] [BertieDeps] [DecidableEq Sec] in
/-- The tail of the real game after the replaced reads, at a uniform replacement, is the tail
of the hybrid `0`. -/
theorem tailQ_replKeys (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (y : β × List (CR Sec)) :
    (PMF.uniformFintype (Fin q → Sec × Sec)).bind (fun fk =>
        tailQ q D tk nce hd L Sch dist Option.none (y.1, replKeys q y.2 fk)) =
      tailQ q D tk nce hd L Sch dist (some 0) y := by
  have hm : ∀ fk fk' : Fin q → Sec × Sec, modeOf tk Option.none (replKeys q y.2 fk) fk' =
      modeOf tk (some 0) y.2 fk := fun fk fk' => funext (modeOf_replKeys tk y.2 fk fk')
  simp [tailQ, viewQ, hm]

/-- The state of the key-schedule game with connections over the components
`compF I g sp`. -/
abbrev TSt (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) : Type :=
  QSt W Hs × Unit × Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp)

/-- **The oracle of the key-schedule game with connections** over the components
`compF I g sp`. -/
noncomputable def oTop (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) : TSt I g sp → PQQ → PMF (PAQ Sec × TSt I g sp) :=
  OracleAdv.simOracle (nameLQ e a0).impl (oHub I g sp)

/-- The honest keys of the table of `a` sampled afresh in a state of the game with
connections. -/
noncomputable def fillT (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (a : KSName) :
    TSt I g sp → PMF (TSt I g (Function.update sp a true)) :=
  liftF (liftF (liftF (liftF (fillI I g sp a))))

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- **The game with the split key package at `a`, after sampling the honest keys of the table
of `a` afresh, is the game with the key package followed by the sampling**, at `a ∈ {CAT, SAT}`
and a query of the first phase. -/
theorem oTop_fill (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (a : KSName) (ha : a = .CAT ∨ a = .SAT) (hsp : sp a = false)
    (hI : g.I a = true)
    (hP : g.P a = KeySchedule.Pat.F) (hch : ∀ m, I.G.keyName m ≠ some a)
    (x : TSt I g sp) (d : PQQ) (hx : InvI I g sp a x.2.2.2.2) (hd : notRead d) :
    ((fillT I g sp a x).bind fun x' => oTop e a0 I g (Function.update sp a true) x' d) =
      (oTop e a0 I g sp x d).bind fun z => (fillT I g sp a z.2).map fun x' => (z.1, x') := by
  have i0 := isum_inv I g sp a hsp
  have h1 := simOracle_bind_fill (CatCrypt.GameLang.latchProt endA deadA).impl
    (CatCrypt.GameLang.isumOracle (compF I g (Function.update sp a true)))
    (CatCrypt.GameLang.isumOracle (compF I g sp)) (fillI I g sp a) (cleanAt a) (cleanAt a)
    (InvI I g sp a) (fun u d hd => allQ_latch endA deadA _ u d hd)
    (isum_fill I g sp a hsp hI hP) i0
  have i1 := simOracle_inv (CatCrypt.GameLang.latchProt endA deadA).impl
    (CatCrypt.GameLang.isumOracle (compF I g sp)) (cleanAt a) (cleanAt a)
    (InvI I g sp a) (fun u d hd => allQ_latch endA deadA _ u d hd) i0
  have h2 := simOracle_bind_fill (layer I allN).impl _ _ _ (cleanAt a) (cleanAt a)
    (fun y : Option Bool × CatCrypt.GameLang.isumState (compF I g sp) => InvI I g sp a y.2)
    (fun u d hd => layer_impl_clean I a hch u d hd) h1 i1
  have i2 := simOracle_inv (layer I allN).impl _ (cleanAt a) (cleanAt a)
    (fun y : Option Bool × CatCrypt.GameLang.isumState (compF I g sp) => InvI I g sp a y.2)
    (fun u d hd => layer_impl_clean I a hch u d hd) i1
  have h3 := simOracle_bind_fill (outL I).impl _ _ _ (cleanAt a) (cleanAt a)
    (fun y : Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp) =>
      InvI I g sp a y.2.2)
    (fun u d hd => outL_impl_allQ I (cleanAt a) u d hd) h2 i2
  have i3 := simOracle_inv (outL I).impl _ (cleanAt a) (cleanAt a)
    (fun y : Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp) =>
      InvI I g sp a y.2.2)
    (fun u d hd => outL_impl_allQ I (cleanAt a) u d hd) i2
  exact simOracle_bind_fill (nameLQ e a0).impl _ _ _ notRead (cleanAt a)
    (fun y : Unit × Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp) =>
      InvI I g sp a y.2.2.2)
    (fun u d hd => nameLQ_impl_clean e a0 a ha u d hd) h3 i3
    x d hx hd

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- A query of the first phase keeps the invariant of the table and the log of the key package
of `a ∈ {CAT, SAT}`. -/
theorem oTop_inv (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (a : KSName) (ha : a = .CAT ∨ a = .SAT) (hsp : sp a = false)
    (hch : ∀ m, I.G.keyName m ≠ some a)
    (x : TSt I g sp) (d : PQQ) (hx : InvI I g sp a x.2.2.2.2) (hd : notRead d) :
    ∀ z ∈ (oTop e a0 I g sp x d).support, InvI I g sp a z.2.2.2.2.2 := by
  have i0 := isum_inv I g sp a hsp
  have i1 := simOracle_inv (CatCrypt.GameLang.latchProt endA deadA).impl
    (CatCrypt.GameLang.isumOracle (compF I g sp)) (cleanAt a) (cleanAt a)
    (InvI I g sp a) (fun u d hd => allQ_latch endA deadA _ u d hd) i0
  have i2 := simOracle_inv (layer I allN).impl _ (cleanAt a) (cleanAt a)
    (fun y : Option Bool × CatCrypt.GameLang.isumState (compF I g sp) => InvI I g sp a y.2)
    (fun u d hd => layer_impl_clean I a hch u d hd) i1
  have i3 := simOracle_inv (outL I).impl _ (cleanAt a) (cleanAt a)
    (fun y : Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp) =>
      InvI I g sp a y.2.2)
    (fun u d hd => outL_impl_allQ I (cleanAt a) u d hd) i2
  exact simOracle_inv (nameLQ e a0).impl _ notRead (cleanAt a)
    (fun y : Unit × Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp) =>
      InvI I g sp a y.2.2.2)
    (fun u d hd => nameLQ_impl_clean e a0 a ha u d hd) i3
    x d hx hd

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] in
/-- The entry `o` of a table as read through the game: nothing after the end of the game or at
a handle the adversary's interface refuses. -/
def cellG (d : Option Bool) (gt : Bool) (o : Option (Sec × Bool)) : Option (Sec × Bool) :=
  if d = none ∧ gt = true then o else none

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] in
/-- **The read of the connection `j`** as a function of the connections `cs`, the latch `d`,
the output flags of `CAT` and `SAT`, and the tables of their key packages. -/
def rdc (cs : List (GH KSName (ℕ × W) Hs × GH KSName (ℕ × W) Hs)) (d : Option Bool)
    (oC oS : Bool) (TC TS : GH KSName (ℕ × W) Hs → Option (Sec × Bool)) (j : ℕ) : CR Sec :=
  match cs[j]? with
  | Option.none => Option.none
  | some p =>
    (cellG d (decide (p.1.name = KSName.CAT) && oC) (TC p.1)).bind fun x =>
      (cellG d (decide (p.2.name = KSName.SAT) && oS) (TS p.2)).map fun y => (x, y)

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- **A read of a connection is a function of the state**, and keeps the connections, the
latch and the states of the key packages. -/
theorem oTop_read (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (st : QSt W Hs) (u u' : Unit) (d : Option Bool)
    (s : CatCrypt.GameLang.isumState (compF I g sp)) (j : ℕ) :
    ∃ s' : CatCrypt.GameLang.isumState (compF I g sp),
      oTop e a0 I g sp (st, u, u', d, s) (.inr (.inr j)) =
        PMF.pure (.inr (.inr (rdc st.conns d (I.G.out .CAT) (I.G.out .SAT)
          ((s (.key .CAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab
          ((s (.key .SAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab j)),
          (st, u, u', d, s')) ∧
      ∀ m, ((s' (.key m)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec) = (s (.key m)).2 := by
  rcases hj : st.conns[j]? with _ | p
  · refine ⟨s, ?_, fun _ => rfl⟩
    simp [oTop, OracleAdv.simOracle, OProt.impl, nameLQ, hj, rdc, PMF.pure_map]
  · obtain ⟨a, s1, h1, e1, k1⟩ := oHub_get I g sp .CAT p.1 u u' d s
    obtain ⟨b, s2, h2, e2, k2⟩ := oHub_get I g sp .SAT p.2 u u' d s1
    refine ⟨s2, ?_, fun m => (e2 m).trans (e1 m)⟩
    have hC : nm TLSnames.CAT = KSName.CAT := rfl
    have hS : nm TLSnames.SAT = KSName.SAT := rfl
    have k2' := k2
    rw [e1] at k2'
    simp only [oTop, OracleAdv.simOracle, OProt.impl, nameLQ, hj, OracleAdv.bind,
      OracleAdv.run_query, OracleAdv.run_ret, hC, hS, h1, h2, PMF.pure_bind, PMF.pure_map,
      rdc, cellG, Bool.and_eq_true, decide_eq_true_eq]
    rw [← k1, ← k2']
    rcases a with ⟨ia, ca⟩
    rcases b with ⟨ib, cb⟩
    cases ca <;> cases cb <;> rfl

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- **The reads of the connections `0, …, m - 1` are a function of the state.** -/
theorem run_readConns (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (st : QSt W Hs) (u u' : Unit) (d : Option Bool) (m : ℕ) :
    ∀ s : CatCrypt.GameLang.isumState (compF I g sp),
      (OracleAdv.run (oTop e a0 I g sp) (readConns m) (st, u, u', d, s)).map Prod.fst =
        PMF.pure ((List.range m).map (rdc st.conns d (I.G.out .CAT) (I.G.out .SAT)
          ((s (.key .CAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab
          ((s (.key .SAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab)) := by
  suffices h : ∀ s : CatCrypt.GameLang.isumState (compF I g sp),
      ∃ s' : CatCrypt.GameLang.isumState (compF I g sp),
        OracleAdv.run (oTop e a0 I g sp) (readConns m) (st, u, u', d, s) =
          PMF.pure ((List.range m).map (rdc st.conns d (I.G.out .CAT) (I.G.out .SAT)
            ((s (.key .CAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab
            ((s (.key .SAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab),
            (st, u, u', d, s')) ∧
        ∀ k, ((s' (.key k)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec) = (s (.key k)).2 by
    intro s
    obtain ⟨s', hs', -⟩ := h s
    rw [hs', PMF.pure_map]
  induction m with
  | zero => exact fun s => ⟨s, by simp [readConns], fun _ => rfl⟩
  | succ n ih =>
    intro s
    obtain ⟨s1, h1, e1⟩ := ih s
    obtain ⟨s2, h2, e2⟩ := oTop_read e a0 I g sp st u u' d s1 n
    refine ⟨s2, ?_, fun k => (e2 k).trans (e1 k)⟩
    simp only [readConns, OracleAdv.run_bind, h1, PMF.pure_bind, OracleAdv.run_query, h2,
      OracleAdv.run_ret, e1, List.range_succ, List.map_append, List.map_cons, List.map_nil]

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] in
/-- The read `x` with its honest keys replaced by the pair `ab`. -/
def repl1 (x : CR Sec) (ab : Sec × Sec) : CR Sec :=
  x.map fun cs => (((if cs.1.2 then ab.1 else cs.1.1), cs.1.2),
    ((if cs.2.2 then ab.2 else cs.2.1), cs.2.2))

omit [BertieDeps] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- The replaced reads of one more connection. -/
theorem replKeys_snoc (m : ℕ) (l : List (CR Sec)) (hl : l.length = m) (x : CR Sec)
    (f : Fin m → Sec × Sec) (ab : Sec × Sec) :
    replKeys (m + 1) (l ++ [x]) (Fin.snoc f ab) = replKeys m l f ++ [repl1 x ab] := by
  unfold replKeys
  rw [List.ofFn_succ', List.concat_eq_append]
  congr 1
  · congr 1
    funext j
    have hj : (j : ℕ) < l.length := by omega
    simp [List.getElem?_append_left hj]
  · subst hl
    cases x <;> simp [repl1]

omit [BertieDeps] [DecidableEq Sec] in
/-- **The reads after sampling the honest keys of the two tables afresh**: the reads of the
connections `0, …, m - 1` are those at the tables before the sampling with each honest key
replaced by a fresh uniform secret, when the tables agree with the logs and the handles of the
connections are pairwise distinct in each direction. -/
theorem fill_reads (σC σS : KPSt KSName String (ℕ × W) W Hs Hs Sec) (hC : InvK σC)
    (hS : InvK σS) (cs : List (GH KSName (ℕ × W) Hs × GH KSName (ℕ × W) Hs))
    (hc1 : (cs.map Prod.fst).Nodup) (hc2 : (cs.map Prod.snd).Nodup) (d : Option Bool)
    (oC oS : Bool) (m : ℕ) :
    ((fillTab (PMF.uniformFintype Sec) σC).bind fun c =>
        (fillTab (PMF.uniformFintype Sec) σS).map fun t =>
          (List.range m).map (rdc cs d oC oS c.tab t.tab)) =
      (PMF.uniformFintype (Fin m → Sec × Sec)).map fun fk =>
        replKeys m ((List.range m).map (rdc cs d oC oS σC.tab σS.tab)) fk := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.map_nil, replKeys, List.ofFn_zero, ← PMF.bind_pure_comp,
      Function.comp_def, PMF.bind_const]
  | succ n ih =>
    have habs : ∀ (σ : KPSt KSName String (ℕ × W) W Hs Hs Sec), InvK σ →
        ∀ h : GH KSName (ℕ × W) Hs, fillTab (PMF.uniformFintype Sec) σ =
          (fillTab (PMF.uniformFintype Sec) σ).bind fun σ' =>
            (PMF.uniformFintype Sec).map fun a => ovw h ((σ.tab h).map (reV a)) σ' := by
      intro σ hσ h
      refine (fillAt_absorb (PMF.uniformFintype Sec) h _ σ ?_).symm
      by_cases hm : h ∈ σ.log.map Prod.fst
      · exact Or.inl hm
      · exact Or.inr fun x hx => (hm ((hσ h).1 (by simp [hx]))).elim
    have hstar : ((fillTab (PMF.uniformFintype Sec) σC).bind fun c =>
          (fillTab (PMF.uniformFintype Sec) σS).map fun t =>
            (List.range (n + 1)).map (rdc cs d oC oS c.tab t.tab)) =
        ((fillTab (PMF.uniformFintype Sec) σC).bind fun c =>
          (fillTab (PMF.uniformFintype Sec) σS).map fun t =>
            (List.range n).map (rdc cs d oC oS c.tab t.tab)).bind fun l =>
          (PMF.uniformFintype (Sec × Sec)).map fun ab =>
            l ++ [repl1 (rdc cs d oC oS σC.tab σS.tab n) ab] := by
      rcases hm : cs[n]? with _ | p
      · have e : ∀ TC TS : GH KSName (ℕ × W) Hs → Option (Sec × Bool),
            rdc cs d oC oS TC TS n = Option.none := fun TC TS => by simp [rdc, hm]
        simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, e, repl1,
          Option.map_none, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def, PMF.bind_const]
      · have hdet : ∀ (c' t' : KPSt KSName String (ℕ × W) W Hs Hs Sec) (a b : Sec),
            (List.range (n + 1)).map (rdc cs d oC oS
              (ovw p.1 ((σC.tab p.1).map (reV a)) c').tab
              (ovw p.2 ((σS.tab p.2).map (reV b)) t').tab) =
            (List.range n).map (rdc cs d oC oS c'.tab t'.tab) ++
              [repl1 (rdc cs d oC oS σC.tab σS.tab n) (a, b)] := by
          intro c' t' a b
          rw [List.range_succ, List.map_append]
          congr 1
          · refine List.map_congr_left fun j hj => ?_
            have hjn : j < n := List.mem_range.1 hj
            unfold rdc
            rcases hjc : cs[j]? with _ | pj
            · rfl
            · have n1 : pj.1 ≠ p.1 := by
                grind [List.nodup_iff_getElem?_ne_getElem?]
              have n2 : pj.2 ≠ p.2 := by
                grind [List.nodup_iff_getElem?_ne_getElem?]
              simp [ovw, Function.update_of_ne n1, Function.update_of_ne n2]
          · have hx : ∀ (o : Option (Sec × Bool)) (gt : Bool) (v : Sec),
                cellG d gt (o.map (reV v)) = (cellG d gt o).map (reV v) := by
              intro o gt v
              unfold cellG
              split <;> rfl
            simp only [List.map_cons, List.map_nil, rdc, hm, ovw, Function.update_self, hx,
              repl1]
            generalize cellG d (decide (p.1.name = KSName.CAT) && oC) (σC.tab p.1) = X
            generalize cellG d (decide (p.2.name = KSName.SAT) && oS) (σS.tab p.2) = Y
            rcases X with _ | ⟨k, hk⟩ <;> rcases Y with _ | ⟨k', hk'⟩ <;> (try cases hk) <;>
              (try cases hk') <;> simp [reV]
        conv_lhs => rw [habs σC hC p.1]
        conv_lhs => rw [habs σS hS p.2]
        simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def, hdet,
          uniform_prod_bind]
        refine congrArg _ (funext fun c' => ?_)
        rw [PMF.bind_comm]
    rw [hstar, ih, PMF.bind_map, ← PMF.bind_pure_comp, PMF.uniform_snoc]
    refine congrArg _ (funext fun f => ?_)
    simp only [Function.comp_def, List.range_succ, List.map_append, List.map_cons,
      List.map_nil]
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun ab => ?_)
    simp only [Function.comp_def]
    rw [replKeys_snoc n _ (by simp) _ f ab]

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] in
/-- The graph handles of the opened connections are pairwise distinct in each direction. -/
def connsOk (st : QSt W Hs) : Prop :=
  (st.conns.map Prod.fst).Nodup ∧ (st.conns.map Prod.snd).Nodup

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- A query keeps the handles of the opened connections pairwise distinct in each direction:
an open is refused at a handle of an opened connection. -/
theorem oTop_conns (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (x : TSt I g sp) (d : PQQ) (hx : connsOk x.1) :
    ∀ z ∈ (oTop e a0 I g sp x d).support, connsOk z.2.1 := by
  intro z hz
  obtain ⟨st, s⟩ := x
  simp only [oTop, OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind, OracleAdv.run_ret,
    PMF.support_map, Set.mem_image, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨y, ⟨w, hw, rfl⟩, rfl⟩ := hz
  change connsOk w.1.1
  rcases d with q | _ | i
  · simp only [nameLQ, OracleAdv.run_bind, OracleAdv.run_ret, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact hx
  · simp only [nameLQ] at hw
    split at hw
    · split at hw
      · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        exact hx
      · rename_i hany
        simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
        rw [hw]
        simp only [connsOk, List.map_append, List.map_cons, List.map_nil] at hx ⊢
        grind
    · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hx
  · simp only [nameLQ] at hw
    split at hw
    · simp only [OracleAdv.run_query, OracleAdv.run_ret, PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨_, -, _, -, rfl⟩ := hw
      exact hx
    · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact hx

/-- The initial state of the key-schedule game with connections over the components
`compF I g sp`. -/
noncomputable def initT (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) : TSt I g sp :=
  ((nameLQ (Sec := Sec) e a0).init, (), (), Option.none,
    fun i => (Option.none, (compF I g sp i).init))

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- The output distribution of the game over the components `compF I g sp` is that of the run
against `oTop`. -/
theorem outDist_gksOf (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (Y : OracleAdv PQQ (PAQ Sec) β) :
    outDist ((gksOf I (compF I g sp)).over (nameLQ e a0)) Y =
      (OracleAdv.run (oTop e a0 I g sp) Y (initT e a0 I g sp)).map Prod.fst := by
  unfold outDist
  exact PMF.pure_bind _ _

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- Sampling the honest keys of the table afresh keeps the initial state of the game. -/
theorem fillT_initT (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (sp : KSName → Bool) (a : KSName) :
    fillT I g sp a (initT e a0 I g sp) =
      PMF.pure (initT e a0 I g (Function.update sp a true)) := by
  have h1 : fillTab I.u (kpInit (L := String) (W := W) (Hs := Hs) (I.zeroOf a)) =
      PMF.pure (kpInit (I.zeroOf a)) := by
    rcases hz : I.zeroOf a with _ | x
    · simp [fillTab, fillAt, kpInit]
    · have e1 : ∀ v : Sec, reTab x.1 v (kpInit (L := String) (W := W) (Hs := Hs) (some x)) =
          kpInit (some x) := by
        intro v
        simp [reTab, kpInit]
      simp [fillTab, fillAt, kpInit] at e1 ⊢
      simp [e1, PMF.bind_const]
  have h2 : mkSt I g sp a (fun i => (Option.none, (compF I g sp i).init))
      (kpInit (I.zeroOf a)) =
      fun i => (Option.none, (compF I g (Function.update sp a true) i).init) := by
    funext i
    rcases i with _ | n | n
    · rfl
    · by_cases hn : n = a
      · subst hn
        simp [mkSt]
      · simp [mkSt, hn]
    · rfl
  have h3 : fillI I g sp a (fun i => (Option.none, (compF I g sp i).init)) =
      PMF.pure fun i => (Option.none, (compF I g (Function.update sp a true) i).init) := by
    unfold fillI
    change PMF.map _ (fillTab I.u (kpInit (I.zeroOf a))) = _
    rw [h1, PMF.pure_map, h2]
  simp only [fillT, liftF, initT, h3, PMF.pure_map]

omit [BertieDeps] in
/-- **The reads of the connections with the split key packages at `CAT` and `SAT`**, over an
instance with uniform honest keys whose key packages of `CAT` and `SAT` sample honest keys at
pattern `F` and have no child. -/
theorem outDist_compF_split (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (I : KDInst KSName String (ℕ × W) Unit W W Hs Hs Sec) (g : Cfg KSName)
    (hu : I.u = PMF.uniformFintype Sec)
    (hIC : g.I .CAT = true) (hPC : g.P .CAT = KeySchedule.Pat.F)
    (hIS : g.I .SAT = true) (hPS : g.P .SAT = KeySchedule.Pat.F)
    (hchC : ∀ m, I.G.keyName m ≠ some .CAT) (hchS : ∀ m, I.G.keyName m ≠ some .SAT)
    (q : ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (hXr : AllQ rdOK X) :
    outDist ((gksOf I (compF I g (Function.update (Function.update (fun _ => false)
        KSName.CAT true) KSName.SAT true))).over (nameLQ e a0)) (readRedQ q X) =
      (outDist ((gksOf I (compF I g fun _ => false)).over (nameLQ e a0))
        (readRedQ q X)).bind
        fun y => (PMF.uniformFintype (Fin q → Sec × Sec)).map fun fk =>
          (y.1, replKeys q y.2 fk) := by
  have hZ : AllQ notRead (liftQ (Sec := Sec) X) := allQ_liftQ hXr
  have s1 := run_bind_fill₂ (oTop e a0 I g (Function.update (fun _ => false) KSName.CAT true))
    (oTop e a0 I g fun _ => false) (fillT I g (fun _ => false) KSName.CAT) notRead
    (fun x => InvI I g (fun _ => false) KSName.CAT x.2.2.2.2)
    (fun σ d hσ hd =>
      oTop_fill e a0 I g (fun _ => false) .CAT (Or.inl rfl) rfl hIC hPC hchC σ d hσ hd)
    (fun σ d hσ hd => oTop_inv e a0 I g (fun _ => false) .CAT (Or.inl rfl) rfl hchC σ d hσ hd)
    (liftQ X) hZ (initT e a0 I g fun _ => false) (invK_kpInit _)
  rw [fillT_initT, PMF.pure_bind] at s1
  have s2 := run_bind_fill₂
    (oTop e a0 I g (Function.update (Function.update (fun _ => false) KSName.CAT true)
      KSName.SAT true))
    (oTop e a0 I g (Function.update (fun _ => false) KSName.CAT true))
    (fillT I g (Function.update (fun _ => false) KSName.CAT true) KSName.SAT) notRead
    (fun x => InvI I g (Function.update (fun _ => false) KSName.CAT true) KSName.SAT x.2.2.2.2)
    (fun σ d hσ hd => oTop_fill e a0 I g _ .SAT (Or.inr rfl) rfl hIS hPS hchS σ d hσ hd)
    (fun σ d hσ hd => oTop_inv e a0 I g _ .SAT (Or.inr rfl) rfl hchS σ d hσ hd)
    (liftQ X) hZ (initT e a0 I g (Function.update (fun _ => false) KSName.CAT true))
    (invK_kpInit _)
  rw [fillT_initT, PMF.pure_bind] at s2
  have hinv : ∀ z ∈ (OracleAdv.run (oTop e a0 I g fun _ => false) (liftQ X)
      (initT e a0 I g fun _ => false)).support,
      InvI I g (fun _ => false) KSName.CAT z.2.2.2.2.2 ∧
        InvI I g (fun _ => false) KSName.SAT z.2.2.2.2.2 ∧ connsOk z.2.1 :=
    CatCrypt.Crypto.OracleAdv.AllQ.run_inv (oTop e a0 I g fun _ => false)
      (fun x => InvI I g (fun _ => false) KSName.CAT x.2.2.2.2 ∧
        InvI I g (fun _ => false) KSName.SAT x.2.2.2.2 ∧ connsOk x.1) notRead
      (fun x d hx hd z hz =>
        ⟨oTop_inv e a0 I g (fun _ => false) .CAT (Or.inl rfl) rfl hchC x d hx.1 hd z hz,
          oTop_inv e a0 I g (fun _ => false) .SAT (Or.inr rfl) rfl hchS x d hx.2.1 hd z hz,
          oTop_conns e a0 I g (fun _ => false) x d hx.2.2 z hz⟩)
      (liftQ X) hZ (initT e a0 I g fun _ => false)
      ⟨invK_kpInit _, invK_kpInit _, List.nodup_nil, List.nodup_nil⟩
  have hr : ∀ (sp : KSName → Bool) (x : TSt I g sp) (γ : Type)
      (F : List (CR Sec) → PMF γ),
      ((OracleAdv.run (oTop e a0 I g sp) (readConns q) x).bind fun w => F w.1) =
        F ((List.range q).map (rdc x.1.conns x.2.2.2.1 (I.G.out .CAT) (I.G.out .SAT)
          ((x.2.2.2.2 (.key .CAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab
          ((x.2.2.2.2 (.key .SAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec).tab)) := by
    intro sp x γ F
    obtain ⟨st, u, u', d, s⟩ := x
    have h := run_readConns e a0 I g sp st u u' d q s
    calc ((OracleAdv.run (oTop e a0 I g sp) (readConns q) (st, u, u', d, s)).bind
          fun w => F w.1) =
        ((OracleAdv.run (oTop e a0 I g sp) (readConns q) (st, u, u', d, s)).map
          Prod.fst).bind F := (PMF.bind_map _ _ _).symm
      _ = _ := by rw [h, PMF.pure_bind]
  rw [outDist_gksOf, outDist_gksOf]
  unfold readRedQ
  simp only [OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map, s2, s1,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.pure_bind]
  refine PMF.bind_congr_support _ _ _ fun z hz => ?_
  obtain ⟨hzC, hzS, hzc⟩ := hinv z hz
  obtain ⟨b, st, u, u', d, s⟩ := z
  have fr := fill_reads ((s (.key .CAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec)
    ((s (.key .SAT)).2 : KPSt KSName String (ℕ × W) W Hs Hs Sec) hzC hzS st.conns hzc.1 hzc.2 d
    (I.G.out .CAT) (I.G.out .SAT) q
  have fr' := congrArg (PMF.map fun l : List (CR Sec) => (b, l)) fr
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at fr'
  simp only [fillT, liftF, fillI, PMF.bind_map, PMF.map_comp, Function.comp_def, hu]
  rw [hr _ (st, u, u', d, s) _ (fun l => (PMF.uniformFintype (Fin q → Sec × Sec)).map
    fun fk => (b, replKeys q l fk))]
  simp only [hr _ _ _ (fun l : List (CR Sec) => PMF.pure (b, l))]
  simpa [mkSt, ← PMF.bind_pure_comp, Function.comp_def] using fr'

omit [BertieDeps] in
/-- **The reads of the connections in the game with split key packages, at output names `CAT`
and `SAT`**: the output distribution of the first phase in the game with the split key
packages at `CAT` and `SAT` is that in the ideal game with the honest keys read replaced by
fresh uniform secrets. The key packages of output names have pattern `F` in the ideal game. -/
theorem outDist_split2_eq (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true)
    (q : ℕ) (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (hXr : AllQ rdOK X) :
    outDist ((gksSplit2 (bI G ks zero a0 (PMF.uniformFintype Sec) O)).over (nameLQ e a0))
        (readRedQ q X) =
      (outDist ((gks (bI G ks zero a0 (PMF.uniformFintype Sec) O)
          (cfgIdeal (bI G ks zero a0 (PMF.uniformFintype Sec) O))).over (nameLQ e a0))
        (readRedQ q X)).bind
        fun y => (PMF.uniformFintype (Fin q → Sec × Sec)).map fun fk =>
          (y.1, replKeys q y.2 fk) := by
  have h := outDist_compF_split e a0 (bI G ks zero a0 (PMF.uniformFintype Sec) O)
    (cfgIdeal (bI G ks zero a0 (PMF.uniformFintype Sec) O)) rfl
    (bI_cfgIdeal_I G ks zero a0 _ O .CAT (Or.inl rfl))
    (cfgIdeal_P_out _ KSName.CAT (bI_out G ks zero a0 _ O .CAT hO.1))
    (bI_cfgIdeal_I G ks zero a0 _ O .SAT (Or.inr rfl))
    (cfgIdeal_P_out _ KSName.SAT (bI_out G ks zero a0 _ O .SAT hO.2))
    (bI_keyName_ne G ks zero a0 _ O .CAT (Or.inl rfl))
    (bI_keyName_ne G ks zero a0 _ O .SAT (Or.inr rfl)) q X hXr
  rw [compF_update, compF_update, compF_false] at h
  exact h

omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] [BertieDeps] in
/-- **The keys read after the first phase in the game with split key packages, at output names
`CAT` and `SAT`**: the game with the split key packages at `CAT` and `SAT`, followed by the
record views at the keys read, accepts as the ideal game followed by the hybrid `0`, in which
each honest key read is replaced by a fresh uniform secret. -/
theorem fresh_tail_q (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true)
    (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd)
    (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (hXr : AllQ rdOK X) :
    (gksSplit2 (bI G ks zero a0 (PMF.uniformFintype Sec) O)).accept
        ((nameLQ e a0).simRed (recRedQ q D tk nce hd L Sch dist Option.none X)) =
      (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
        (recRedQ q D tk nce hd L Sch dist (some 0) X) := by
  have hid : (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
      (recRedQ q D tk nce hd L Sch dist (some 0) X) =
      ((gks (bI G ks zero a0 (PMF.uniformFintype Sec) O)
        (cfgIdeal (bI G ks zero a0 (PMF.uniformFintype Sec) O))).over (nameLQ e a0)).accept
        (recRedQ q D tk nce hd L Sch dist (some 0) X) := by
    unfold hubIdealQ
    rw [KeyedGame.accept_over, KeyedGame.accept_over, sim_accept_eq]
  rw [hid, ← KeyedGame.accept_over, accept_recRedQ,
    outDist_split2_eq G ks e zero a0 O hO q X hXr, accept_recRedQ]
  simp only [PMF.bind_bind, PMF.bind_map]
  congr 2
  funext y
  exact tailQ_replKeys q D tk nce hd L Sch dist y

omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] [BertieDeps] in
/-- **Hop 2, freshness of the keys read.** In the ideal key-schedule game the keys read at the
honest handles of the opened connections are within the freshness term of independent uniform
keys: the first phase reads neither `CAT` nor `SAT` and no connection, the handles of the
connections are pairwise distinct in each direction, and an output key has no child. -/
theorem get_fresh_q (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true) (q : ℕ)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (hXr : AllQ rdOK X) (n : ℕ)
    (hn : X.IsQueryBound n) :
    absDiff
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist Option.none X))
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some 0) X)) ≤ freshTermQ Sec (n + 2 * q) := by
  set I := bI G ks zero a0 (PMF.uniformFintype Sec) O with hIdef
  set Y := (nameLQ e a0).simRed (recRedQ q D tk nce hd L Sch dist Option.none X) with hYdef
  have hY : ∀ m : KSName, (m = .CAT ∨ m = .SAT) → Phased (cleanAt m) getQ Y := fun m hm =>
    nameLQ_phased e a0 m hm q D tk nce hd L Sch dist Option.none X hXr
  have hqb := nameLQ_simRed_qb e a0 q D tk nce hd L Sch dist Option.none X n hn
  have hchC := bI_keyName_ne G ks zero a0 (PMF.uniformFintype Sec) O .CAT (Or.inl rfl)
  have hchS := bI_keyName_ne G ks zero a0 (PMF.uniformFintype Sec) O .SAT (Or.inr rfl)
  -- the first replacement, at `CAT`
  have h1 := get_fresh I .CAT (bI_out G ks zero a0 _ O .CAT hO.1)
    (bI_cfgIdeal_I G ks zero a0 _ O .CAT (Or.inl rfl)) hchC Y (hY .CAT (Or.inl rfl))
    (n + 2 * q)
    (freshRed_isQueryBound I _ .CAT hchC Y _ hqb)
  -- the second replacement, at `SAT`
  set K1 := Function.update (comp I (cfgIdeal I)) (.key .CAT) (splitAt I .CAT) with hK1
  have hK : K1 (.key .SAT) = keyPkg I.u (I.f .SAT) (I.G.dom .SAT) (I.zeroOf .SAT) true
      ((cfgIdeal I).E .SAT) .F := by
    rw [hK1, Function.update_of_ne (by simp)]
    change keyPkg _ _ _ _ _ _ _ = _
    rw [bI_cfgIdeal_I G ks zero a0 _ O .SAT (Or.inr rfl),
      cfgIdeal_P_out I .SAT (bI_out G ks zero a0 _ O .SAT hO.2)]
  have h2 := get_fresh_of I K1 .SAT ((cfgIdeal I).E .SAT) hK hchS Y (hY .SAT (Or.inr rfl))
    (n + 2 * q) (freshRed_isQueryBound I _ .SAT hchS Y _ hqb)
  have h3 := fresh_tail_q G ks e zero a0 O hO q D tk nce hd L Sch dist X hXr
  have e0 : (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
      (recRedQ q D tk nce hd L Sch dist Option.none X) = (gksIdeal I).accept Y := by
    rw [hubIdealQ, KeyedGame.accept_over]
  unfold KeyedGame.advantage at h1 h2
  rw [e0, ← h3, ← freshBound_two_uniform]
  refine (absDiff_triangle _ ((gksFresh I .CAT).accept Y) _).trans (add_le_add h1 ?_)
  exact h2

omit [BertieDeps] in
/-- **The record-layer bound for `q` connections above the key schedule**, at the key interface
with reads and connections. Let `X` be an adversary of key queries, reads of names other than
`CAT` and `SAT`, and opens, with at most `n` queries, and `Sch` a record schedule over the
opened connections. The acceptance of the real key-schedule game followed by the record views
at the keys read differs from the acceptance of the ideal key-schedule game followed by the
ideal record view at each connection of two honest keys by at most the bound of Theorem 4.5 of
BDEFKK, the freshness term, and the PRG and AEAD advantages of `recBound` at each
connection. -/
theorem bertie_record_multi [Fintype Hs] [Nonempty Hs] (G : DHGroup Sc W)
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec)
    (a0 : Hs) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true) (q : ℕ)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    (X : OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β) (hXr : AllQ rdOK X) (n : ℕ)
    (hX : X.IsQueryBound n) :
    absDiff
        ((hubNQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist Option.none X))
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) X)) ≤
      tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed (recRedQ q D tk nce hd L Sch dist Option.none X)) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O) (readRedQ q X)) i)
          (recDistQ q D tk nce hd L Sch dist i) := by
  have h2 := hubQ_t45 G ks e zero a0 (PMF.uniformFintype Sec) O
    (recRedQ q D tk nce hd L Sch dist Option.none X)
  have h3 := get_fresh_q G ks e zero a0 O hO q D tk nce hd L Sch dist X hXr n hX
  have h4 := rec_hyb_q G ks e zero a0 (PMF.uniformFintype Sec) O q D tk nce hd L hn Sch dist X
  unfold KeyedGame.advantage at h2
  exact (absDiff_triangle _ _ _).trans
    (add_le_add ((absDiff_triangle _ _ _).trans (add_le_add h2 h3)) h4)

end Fresh

/-! ## The record view over the real modes at the keys of the connections -/

section ModelView

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt]

omit [BertieDeps] in
/-- The modes of the connections with the write keys and IVs `keys`: real at the keys of an
entry, off beyond the list. -/
def modesOf (keys : List ((Kt × N) × (Kt × N))) (j : ℕ) : CMode ((Kt × N) × (Kt × N)) :=
  match keys[j]? with
  | some kk => .real kk
  | Option.none => .off

omit [SampleableType N] [SampleableType Kt] [BertieDeps] in
/-- **The view over the connections of the model scheme** is the view `multiView` of the real
modes at the keys. -/
theorem schemeView_recModel (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd)
    (L : ℕ) (keys : List ((Kt × N) × (Kt × N)))
    (Sch : OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) :
    schemeView (recModel D nce hd L) keys Sch = multiView D nce hd L (modesOf keys) Sch := by
  let φ : (ℕ → DSt Pt Ct × DSt Pt Ct) → ℕ →
      Option ((((Kt × N) × ℕ) × ((Kt × N) × ℕ)) × (((Kt × N) × ℕ) × ((Kt × N) × ℕ))) :=
    fun s j => keys[j]?.map fun kk => modelSt kk (((s j).1.1, ()), ((s j).2.1, ()))
  have hO : ∀ s q, (multiOracle D nce hd L (modesOf keys) s q).map (Prod.map id φ) =
      schemeStep (recModel D nce hd L) (φ s) q := by
    intro s q
    rcases hk : keys[q.1]? with _ | kk
    · simp [multiOracle, connStep, modesOf, hk, schemeStep, φ, PMF.pure_map]
    · have hup : ∀ y : DSt Pt Ct × DSt Pt Ct, φ (Function.update s q.1 y) =
          Function.update (φ s) q.1 (some (modelSt kk ((y.1.1, ()), (y.2.1, ())))) := by
        intro y
        funext j
        by_cases hj : j = q.1
        · subst hj
          simp [φ, hk]
        · simp [φ, Function.update_of_ne hj]
      cases hdir : q.2.dir with
      | c2s =>
        simp only [multiOracle, connStep, modesOf, hk, schemeStep, φ, Option.map_some, recOracle,
          hdir, realStep, PMF.map_comp]
        rw [show (recModel D nce hd L).dirOracle
            (modelSt kk (((s q.1).1.1, ()), (s q.1).2.1, ())).1 q.2.body = _ from
          (dirReal_map D nce hd L kk.1 ((s q.1).1.1, ()) q.2.body).symm, PMF.map_comp]
        exact congrArg (fun g => PMF.map g _)
          (funext fun y => Prod.ext rfl (hup ((y.2.1, (s q.1).1.2), (s q.1).2)))
      | s2c =>
        simp only [multiOracle, connStep, modesOf, hk, schemeStep, φ, Option.map_some, recOracle,
          hdir, realStep, PMF.map_comp]
        rw [show (recModel D nce hd L).dirOracle
            (modelSt kk (((s q.1).1.1, ()), (s q.1).2.1, ())).2 q.2.body = _ from
          (dirReal_map D nce hd L kk.2 ((s q.1).2.1, ()) q.2.body).symm, PMF.map_comp]
        exact congrArg (fun g => PMF.map g _)
          (funext fun y => Prod.ext rfl (hup ((s q.1).1, (y.2.1, (s q.1).2.2))))
  have hrun := OracleAdv.run_map_state _ _ φ hO Sch st0
  simp only [schemeView, multiView]
  rw [show schemeInit (recModel D nce hd L) keys = φ st0 from rfl, ← hrun, PMF.map_comp]
  rfl

end ModelView

/-! ## The connections of `hubNQ` -/

section Conns

variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd] [Inhabited Rng]
  [Fintype C] [Nonempty C] {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- The oracle of `hubNQ` on the pairs of a state of the name layer with connections and a state
of the key-schedule game. -/
noncomputable def oQ (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) :
    QSt W Hs × (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State → PQQ →
      PMF (PAQ Sec × (QSt W Hs ×
        (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)) :=
  (hubNQ G ks e zero a0 u O).oracle ()

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A query of `PQG` (a key query or the read of a name) of `hubNQ` is the query of `hubNG`, with
the connections kept. -/
theorem hubNQ_inl (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (qs : QSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) (q : PQG) :
    (hubNQ G ks e zero a0 u O).oracle () (qs, gs) (.inl q) =
      ((hubNG G ks e zero a0 u O).oracle () (qs.nst, gs) q).map fun y =>
        (.inl y.1, ((⟨y.2.1, qs.conns⟩ : QSt W Hs), y.2.2)) := by
  simp only [hubNQ, hubNG, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLQ,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.pure_map]

/-- **The invariant of the connections**: the handles of the opened connections are expand
handles at the recorded digests, and the key tables hold the recorded secrets at them. -/
def ConnInv {zero : Sec} {a0 : Hs} {u : PMF Sec} {O : KSName → Bool} (m : Mon Hs)
    (kl : List (Sec × Sec)) (qs : QSt W Hs) (s : HSt G ks zero a0 u O) : Prop :=
  List.Forall₂ (fun p d => (∃ h, p.1 = .xpd .CAT h d.1) ∧ ∃ h, p.2 = .xpd .SAT h d.2)
      qs.conns m.2 ∧
    List.Forall₂ (fun p cs => (∃ hon, (kp s .CAT).tab p.1 = some (cs.1, hon)) ∧
      ∃ hon, (kp s .SAT).tab p.2 = some (cs.2, hon)) qs.conns kl

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- An open of `hubNQ`: accepted at current handles of `CAT` and `SAT` that belong to no opened
connection. -/
theorem oQ_open (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (qs : QSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) :
    oQ G ks e zero a0 u O (qs, gs) (.inr (.inl ())) =
      PMF.pure (match qs.nst.cur .CAT, qs.nst.cur .SAT with
        | some gc, some gs' =>
          if qs.conns.any (fun p => decide (p.1 = gc) || decide (p.2 = gs')) then
            (.inr (.inl false), (qs, gs))
          else (.inr (.inl true), (⟨qs.nst, qs.conns ++ [(gc, gs')]⟩, gs))
        | _, _ => (.inr (.inl false), (qs, gs))) := by
  have hC : nm TLSnames.CAT = KSName.CAT := rfl
  have hS : nm TLSnames.SAT = KSName.SAT := rfl
  simp only [oQ, hubNQ, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLQ, hC, hS]
  rcases qs.nst.cur .CAT with _ | gc <;> rcases qs.nst.cur .SAT with _ | gs' <;>
    first
      | (simp [OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map]; done)
      | grind [OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map]

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **The read of a connection** at a state under `ConnInv` answers the recorded secrets of the
connection and keeps the states of the key packages. -/
theorem oQ_read (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true) {m : Mon Hs} {kl : List (Sec × Sec)} (qs : QSt W Hs)
    (s : HSt G ks zero a0 u O) (hN : ConnInv m kl qs s) (j : ℕ) :
    ∃ (r : CR Sec) (s' : HSt G ks zero a0 u O),
      oQ G ks e zero a0 u O (qs, ((), (), none, s)) (.inr (.inr j)) =
        PMF.pure (.inr (.inr r), (qs, ((), (), none, s'))) ∧
      (∀ k, kp s' k = kp s k) ∧ r.map (fun x => (x.1.1, x.2.1)) = kl[j]? := by
  have h1 := List.forall₂_getElem? hN.1 j
  have h2 := List.forall₂_getElem? hN.2 j
  rcases hp : qs.conns[j]? with _ | p
  · rw [hp] at h2
    generalize kl[j]? = o at h2
    cases h2
    refine ⟨Option.none, s, ?_, fun _ => rfl, rfl⟩
    simp only [oQ, hubNQ, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLQ, hp,
      OracleAdv.bind]
    erw [OracleAdv.run_ret, PMF.pure_map]
    rfl
  · rw [hp] at h1 h2
    generalize kl[j]? = o at h2
    generalize m.2[j]? = o' at h1
    cases h2 with
    | some h2 =>
    cases h1 with
    | some h1 =>
    rename_i cs d
    obtain ⟨⟨honc, htc⟩, ⟨hons, hts⟩⟩ := h2
    obtain ⟨⟨hc, ec⟩, ⟨hs, es⟩⟩ := h1
    have hg1 := gks_get_tab s (nm .CAT) p.1 (by rw [ec]; rfl) hO.1 cs.1 honc htc
    have hg2 := gks_get_tab (putK s (nm .CAT) (kp s (nm .CAT))) (nm .SAT) p.2 (by rw [es]; rfl)
      hO.2 cs.2 hons (by
        have hk : kp (putK s (nm .CAT) (kp s (nm .CAT))) (nm .SAT) = kp s .SAT := by
          rw [kp_putK]
          rfl
        rw [hk]
        exact hts)
    refine ⟨some ((cs.1, honc), (cs.2, hons)),
      putK (putK s (nm .CAT) (kp s (nm .CAT))) (nm .SAT)
        (kp (putK s (nm .CAT) (kp s (nm .CAT))) (nm .SAT)), ?_, fun k => ?_, rfl⟩
    · simp only [oQ, hubNQ, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLQ, hp,
        OracleAdv.bind]
      erw [OracleAdv.run_query, hg1, PMF.pure_bind, OracleAdv.run_query, hg2, PMF.pure_bind,
        OracleAdv.run_ret, PMF.pure_map]
      rfl
    · simp

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **The reads of the connections `0, …, n - 1`** at a state under `ConnInv` answer the
recorded secrets of the connections. -/
theorem oQ_readConns (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true) {m : Mon Hs} {kl : List (Sec × Sec)} (qs : QSt W Hs)
    (n : ℕ) : ∀ s : HSt G ks zero a0 u O, ConnInv m kl qs s →
      ∃ (l : List (CR Sec)) (s' : HSt G ks zero a0 u O),
        OracleAdv.run (oQ G ks e zero a0 u O) (readConns n) (qs, ((), (), none, s)) =
          PMF.pure (l, (qs, ((), (), none, s'))) ∧
        (∀ k, kp s' k = kp s k) ∧ l.length = n ∧
        ∀ j < n, (l[j]?).bind (Option.map fun x => (x.1.1, x.2.1)) = kl[j]? := by
  induction n with
  | zero =>
    intro s _
    exact ⟨[], s, by simp [readConns]; rfl, fun _ => rfl, rfl,
      fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro s hN
    obtain ⟨l, s1, h1, e1, hl, hj⟩ := ih s hN
    have hN1 : ConnInv m kl qs s1 := by
      simp only [ConnInv, e1]
      exact hN
    obtain ⟨r, s2, h2, e2, hr⟩ := oQ_read (e := e) zero a0 u O hO qs s1 hN1 n
    refine ⟨l ++ [r], s2, ?_, fun k => (e2 k).trans (e1 k), by simp [hl], ?_⟩
    · simp only [readConns, OracleAdv.run_bind, h1, OracleAdv.run_query, OracleAdv.run_ret]
      erw [PMF.pure_bind, h2, PMF.pure_bind]
      rfl
    · intro j hjn
      grind

omit [Fintype Sec] [Nonempty Sec] [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C]
  [SampleableType N] [SampleableType Kt] in
/-- The modes of the real game after reads that answer the secrets `kl` of the connections
`0, …, n - 1` are the real modes at the write keys and IVs of the secrets. -/
theorem modeOf_reads {q : ℕ} (tk : Sec → Kt × N) (l : List (CR Sec)) (kl : List (Sec × Sec))
    (n : ℕ) (fk : Fin q → Sec × Sec) (hl : l.length = n)
    (hj : ∀ j < n, (l[j]?).bind (Option.map fun x => (x.1.1, x.2.1)) = kl[j]?) :
    modeOf tk Option.none l fk = modesOf ((kl.take n).map fun cs => (tk cs.1, tk cs.2)) := by
  funext j
  unfold modeOf modesOf
  by_cases hjn : j < n
  · have h := hj j hjn
    have hm : ((kl.take n).map fun cs => (tk cs.1, tk cs.2))[j]? =
        (kl[j]?).map fun cs => (tk cs.1, tk cs.2) := by
      simp [hjn]
    rw [hm, ← h]
    rcases hlj : l[j]? with _ | (_ | cs) <;> simp
  · grind

end Conns

end CatCrypt.Crypto.TLS.Bertie.RecordMulti

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HPKE.DHKEM
public import CatCryptCore.Crypto.HPKE.BaseCCA
public import CatCryptCore.Crypto.AEAD.NonceBased

/-!
# DHKEM AuthEncap is IND-CCA secure under strong Diffie–Hellman

`AuthEncap` of DHKEM (RFC 9180, §4.1) to the recipient key `pkR` with the sender key
pair `(skS, pkS)` samples an ephemeral scalar `y` and returns `enc = pub y` and the key
`KDF((dh y pkR, dh skS pkR), (enc, pkR, pkS))`; `AuthDecap` of `enc` with `skR` and
`pkS` returns `KDF((dh skR enc, dh skR pkS), (enc, pub skR, pkS))`. The key derivation
is a random oracle on `AuthKDFDom P = (P × P) × (P × P × P)`.

`authDhkem G` is this KEM as a `KEM.Games.ROMScheme` whose key generation samples both
the recipient scalar `x` and the sender scalar `s`. The public key handed to encapsulation
and to the IND-CCA adversary is `(pub x, pub s, s)`: the adversary of
`KEM.Games.romINDCCAGame` for `authDhkem G` knows the sender's secret scalar. Decapsulation
uses `(x, pub s)`. HPKE Auth mode (`HPKE.AuthCCA`) gives its adversary only
`(pub x, pub s)`.

## Main definitions

* `authDhkem` — DHKEM with `AuthEncap` and `AuthDecap` for a sender key pair generated with
  the recipient key pair
* `authKemReduction B` — the IND-CCA adversary against `DHKEM.dhkem G` built from an
  IND-CCA adversary `B` against `authDhkem G`: on `(X, enc*, k)` it samples the sender
  scalar `s`, runs `B` once on `((X, pub s, s), enc*, k)`, answers each random-oracle
  query `((Z₁, Z₂), (enc, pk, pkS))` with `pkS = pub s` and `Z₂ = dh s pk` by the query
  `(Z₁, (enc, pk))` to its own random oracle, answers any other random-oracle query from a
  lazily sampled table, and forwards decapsulation queries

## Main results

* `romINDCCAAdvantage_authDhkem_eq` — `romINDCCAAdvantage (authDhkem G) B =
  romINDCCAAdvantage (dhkem G) (authKemReduction G B)`
* `authDhkem_indcca` — `romINDCCAAdvantage (authDhkem G) B ≤
  stdhAdvantage G (dhkemReduction (authKemReduction G B))`
* `authDhkem_correct` — decapsulation of every encapsulation returns its key

The second Diffie–Hellman value `dh skS pkR` is computed by the reduction from the sender
scalar it samples, so the strong-DH instance is that of `DHKEM.dhkem_indcca`: the reduction
asks at most one DDH query per random-oracle query of `B`.

## Proof outline

With the random oracles sampled eagerly, the function answering `B` in the simulation is
`mixRO s f g`: `f` on the points `ofKDF s d` and `g` elsewhere, for independent uniform
`f` on `KDFDom P` and `g` on `AuthKDFDom P` (`run_mix_eq`). The map
`(f, g) ↦ (mixRO s f g, g ∘ ofKDF s)` is an equivalence (`mixEquiv`), so `mixRO s f g` is
uniform (`uniform_bind_mixRO`), and the challenge and decapsulation points of
`authDhkem G` are points `ofKDF s d` for the corresponding points `d` of `dhkem G`.

## References

* R. Barnes, K. Bhargavan, B. Lipp, C. Wood, *Hybrid Public Key Encryption*,
  RFC 9180, §4.1.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, D. Riepel, *Analysing the
  HPKE Standard*, EUROCRYPT 2021, ePrint 2020/1499, §5.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HPKE.AuthDHKEM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.KEM.Games
open CatCrypt.Crypto.PKE.FOTransformT (keyedRO extDist extDist_map_pair extDist_empty complete)
open CatCrypt.Crypto.HPKE.DHKEM
open CatCrypt.Crypto.HPKE.BaseCCA (roProg run_emptyTable_eq_eager ROMCorrect isQueryBoundBy_zero
  isQueryBound_roProg ccaProg)
open scoped ENNReal

/-! ## The IND-CCA game as one program against the random oracle -/

section Program

variable {PK SK K C D H : Type} [DecidableEq D] [Fintype H] [Nonempty H] [DecidableEq C]
  [Fintype K] [Nonempty K]

/-- The KEM IND-CCA experiment with bit `b` for the key pair `kp` as one program against
the random oracle: encapsulate, sample the independent key, and run the adversary with
`ccaProg`. -/
noncomputable def ccaProgram (S : ROMScheme PK SK K C D H) {qH qD : ℕ}
    (B : ROMINDCCAAdversary PK K C D H qH qD) (b : Bool) (kp : PK × SK) : OracleAdv D H Bool :=
  (S.encaps kp.1).bind fun e => .rand (PMF.uniformFintype K) fun k₁ =>
    OracleAdv.subst (ccaProg S kp.2 e.2) (B.run kp.1 e.2 (if b then e.1 else k₁))

/-- The KEM IND-CCA experiment with an eagerly sampled random oracle. -/
theorem romINDCCAGame_eq_eager [Fintype D] (S : ROMScheme PK SK K C D H) {qH qD : ℕ}
    (B : ROMINDCCAAdversary PK K C D H qH qD) (b : Bool) :
    romINDCCAGame S B b = S.keygen.bind fun kp =>
      (PMF.uniformFintype (D → H)).bind fun f =>
        (OracleAdv.run (keyedRO f) (ccaProgram S B b kp) ()).map Prod.fst := by
  unfold romINDCCAGame
  refine congrArg _ (funext fun kp => ?_)
  rw [← run_emptyTable_eq_eager]
  unfold ccaProgram
  simp only [OracleAdv.run_bind, OracleAdv.run_rand, BaseCCA.run_romCCAOracle_eq, PMF.map_bind]

end Program

variable {Sc P K : Type} [Fintype Sc] [Nonempty Sc] [DecidableEq P] [Fintype K] [Nonempty K]

/-! ## The scheme -/

variable (P) in
/-- The domain of the key derivation of `AuthEncap`: the two shared values and the KEM
context `(enc, pkR, pkS)`. -/
abbrev AuthKDFDom : Type := (P × P) × (P × P × P)

/-- DHKEM with `AuthEncap` and `AuthDecap` over `G`, with the key derivation as a random
oracle. Key generation samples the recipient scalar `x` and the sender scalar `s`; the
public key is `(pub x, pub s, s)` and the secret key is `(x, pub s)`. -/
noncomputable def authDhkem (G : DHGroup Sc P) :
    ROMScheme (P × P × Sc) (Sc × P) K P (AuthKDFDom P) K where
  keygen := (PMF.uniformFintype Sc).bind fun x =>
    (PMF.uniformFintype Sc).map fun s => ((G.pub x, G.pub s, s), (x, G.pub s))
  encaps pk := .rand (PMF.uniformFintype Sc) fun y =>
    .query ((G.dh y pk.1, G.dh pk.2.2 pk.1), (G.pub y, pk.1, pk.2.1)) fun k => .ret (k, G.pub y)
  decaps sk c := .query ((G.dh sk.1 c, G.dh sk.1 sk.2), (c, G.pub sk.1, sk.2)) fun k =>
    .ret (some k)

omit [Fintype K] [Nonempty K] [DecidableEq P] in
/-- **Correctness of `AuthEncap`.** For every generated key pair and every random-oracle
function, decapsulation of an encapsulation returns its key. -/
theorem authDhkem_correct (G : DHGroup Sc P) : ROMCorrect (authDhkem (K := K) G) := by
  intro kp hkp f e he
  simp only [authDhkem, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hkp
  obtain ⟨x, -, s, -, rfl⟩ := hkp
  simp only [authDhkem, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, keyedRO,
    PMF.pure_bind, PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at he
  obtain ⟨y, -, rfl⟩ := he
  simp [authDhkem, keyedRO, PMF.pure_map, G.dh_comm]

/-! ## The reduction -/

/-- The random-oracle point `a` of `authDhkem` belongs to the sender scalar `s`: its sender
key is `pub s` and its second shared value is `dh s pk` for its recipient key `pk`. -/
def IsSenderPoint (G : DHGroup Sc P) (s : Sc) (a : AuthKDFDom P) : Prop :=
  a.2.2.2 = G.pub s ∧ a.1.2 = G.dh s a.2.2.1

instance (G : DHGroup Sc P) (s : Sc) (a : AuthKDFDom P) : Decidable (IsSenderPoint G s a) := by
  unfold IsSenderPoint; infer_instance

/-- The point of `dhkem` read off a point of `authDhkem`: the first shared value, the
encapsulation and the recipient key. -/
def toKDF (a : AuthKDFDom P) : KDFDom P := (a.1.1, (a.2.1, a.2.2.1))

/-- The point of `authDhkem` for the sender scalar `s` and a point of `dhkem`. -/
def ofKDF (G : DHGroup Sc P) (s : Sc) (d : KDFDom P) : AuthKDFDom P :=
  ((d.1, G.dh s d.2.2), (d.2.1, d.2.2, G.pub s))

variable [Fintype P]

/-- The program of `authKemReduction` answering one query of an adversary against
`authDhkem G` on the table `T`, for the sender scalar `s`: a random-oracle query at a point
of the sender is forwarded to the random oracle of `dhkem G` at `toKDF`; any other
random-oracle query is answered from the table; a decapsulation query is forwarded. -/
noncomputable def authProg (G : DHGroup Sc P) (s : Sc) (T : AuthKDFDom P → Option K) :
    AuthKDFDom P ⊕ P →
      OracleAdv (KDFDom P ⊕ P) (K ⊕ Option K) ((K ⊕ Option K) × (AuthKDFDom P → Option K))
  | .inl a => if IsSenderPoint G s a then .query (.inl (toKDF a)) fun r => .ret (r, T)
      else (roProg K T a).bind fun r => .ret (.inl r.1, r.2)
  | .inr c => .query (.inr c) fun r => .ret (r, T)

omit [Fintype Sc] [Nonempty Sc] [Fintype P] in
theorem authProg_cost (G : DHGroup Sc P) (s : Sc) (cH cD : ℕ) (T : AuthKDFDom P → Option K)
    (q : AuthKDFDom P ⊕ P) :
    (authProg G s T q).IsQueryBoundBy (Sum.elim (fun _ => cH) fun _ => cD)
      (Sum.elim (fun _ => cH) (fun _ => cD) q) := by
  cases q with
  | inl a =>
    simp only [authProg]
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · unfold roProg
      split
      · trivial
      · exact fun _ => trivial
  | inr c => exact ⟨le_rfl, fun _ => trivial⟩

/-- The IND-CCA adversary against `dhkem G` built from an IND-CCA adversary `B` against
`authDhkem G`: on the public key `X`, the challenge `enc*` and the key `k`, sample the
sender scalar `s` and run `B` once on `((X, pub s, s), enc*, k)`, answering its queries
with `authProg G s` from the empty table. It asks at most as many random-oracle and
decapsulation queries as `B`. -/
noncomputable def authKemReduction (G : DHGroup Sc P) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) :
    ROMINDCCAAdversary P K P (KDFDom P) K qH qD where
  run X c k := .rand (PMF.uniformFintype Sc) fun s =>
    (OracleAdv.simulate (authProg G s) (B.run (X, G.pub s, s) c k) emptyTable).bind
      fun y => .ret y.1
  isQueryBoundH X c k s := by
    simpa using OracleAdv.isQueryBoundBy_bind (b := 0)
      (OracleAdv.isQueryBoundBy_simulate _ _ _ (authProg_cost G s 1 0)
        (B.isQueryBoundH (X, G.pub s, s) c k) emptyTable)
      (f := fun y => .ret y.1) fun _ => trivial
  isQueryBoundD X c k s := by
    simpa using OracleAdv.isQueryBoundBy_bind (b := 0)
      (OracleAdv.isQueryBoundBy_simulate _ _ _ (authProg_cost G s 0 1)
        (B.isQueryBoundD (X, G.pub s, s) c k) emptyTable)
      (f := fun y => .ret y.1) fun _ => trivial

/-! ## Mixing two random functions -/

/-- The random-oracle function of `authDhkem` answered by `f` on the points of the sender
scalar `s`, read through `toKDF`, and by `g` elsewhere. -/
def mixRO (G : DHGroup Sc P) (s : Sc) (f : KDFDom P → K) (g : AuthKDFDom P → K) :
    AuthKDFDom P → K :=
  fun a => if IsSenderPoint G s a then f (toKDF a) else g a

omit [Fintype Sc] [Nonempty Sc] [DecidableEq P] [Fintype K] [Nonempty K] [Fintype P] in
theorem isSenderPoint_ofKDF (G : DHGroup Sc P) (s : Sc) (d : KDFDom P) :
    IsSenderPoint G s (ofKDF G s d) :=
  ⟨rfl, rfl⟩

omit [Fintype Sc] [Nonempty Sc] [DecidableEq P] [Fintype K] [Nonempty K] [Fintype P] in
theorem ofKDF_toKDF (G : DHGroup Sc P) (s : Sc) {a : AuthKDFDom P} (h : IsSenderPoint G s a) :
    ofKDF G s (toKDF a) = a := by
  obtain ⟨⟨z₁, z₂⟩, ⟨e, pk, pks⟩⟩ := a
  obtain ⟨h₁, h₂⟩ := h
  simp only at h₁ h₂
  simp [ofKDF, toKDF, h₁, h₂]

omit [Fintype Sc] [Nonempty Sc] [Fintype K] [Nonempty K] [Fintype P] in
theorem mixRO_ofKDF (G : DHGroup Sc P) (s : Sc) (f : KDFDom P → K) (g : AuthKDFDom P → K)
    (d : KDFDom P) : mixRO G s f g (ofKDF G s d) = f d := by
  simp [mixRO, isSenderPoint_ofKDF]
  rfl

/-- The pair of a function on `KDFDom P` and a function on `AuthKDFDom P` is equivalent to
their mix together with the second function on the points of the sender. -/
def mixEquiv (G : DHGroup Sc P) (s : Sc) :
    (KDFDom P → K) × (AuthKDFDom P → K) ≃ (AuthKDFDom P → K) × (KDFDom P → K) where
  toFun p := (mixRO G s p.1 p.2, fun d => p.2 (ofKDF G s d))
  invFun p := (fun d => p.1 (ofKDF G s d),
    fun a => if IsSenderPoint G s a then p.2 (toKDF a) else p.1 a)
  left_inv p := by
    obtain ⟨f, g⟩ := p
    refine Prod.ext (funext fun d => mixRO_ofKDF G s f g d) (funext fun a => ?_)
    by_cases h : IsSenderPoint G s a
    · simp only [h, ite_true, ofKDF_toKDF G s h]
    · simp only [h, ite_false, mixRO]
  right_inv p := by
    obtain ⟨f', h'⟩ := p
    refine Prod.ext (funext fun a => ?_) (funext fun d => ?_)
    · by_cases h : IsSenderPoint G s a
      · simp only [mixRO, h, ite_true, ofKDF_toKDF G s h]
      · simp only [mixRO, h, ite_false]
    · simp only [isSenderPoint_ofKDF, ite_true]
      rfl

omit [Fintype Sc] [Nonempty Sc] in
/-- **Mixing preserves uniformity.** For independent uniform `f` and `g`, the function
`mixRO G s f g` is uniform. -/
theorem uniform_bind_mixRO (G : DHGroup Sc P) (s : Sc) {β : Type}
    (F : (AuthKDFDom P → K) → PMF β) :
    ((PMF.uniformFintype (KDFDom P → K)).bind fun f =>
      (PMF.uniformFintype (AuthKDFDom P → K)).bind fun g => F (mixRO G s f g)) =
      (PMF.uniformFintype (AuthKDFDom P → K)).bind F := by
  have h₁ : ((PMF.uniformFintype (KDFDom P → K)).bind fun f =>
      (PMF.uniformFintype (AuthKDFDom P → K)).bind fun g => F (mixRO G s f g)) =
      ((PMF.uniformFintype ((KDFDom P → K) × (AuthKDFDom P → K))).map (mixEquiv G s)).bind
        fun p => F p.1 := by
    rw [PMF.bind_map, PMF.uniform_prod_eq_bind, PMF.bind_bind]
    simp only [PMF.bind_map]
    rfl
  rw [h₁, PMF.uniformFintype_map_equiv, PMF.uniform_prod_eq_bind, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, PMF.bind_const]

/-! ## The simulation against eagerly sampled random oracles -/

section Simulation

variable (G : DHGroup Sc P) (x s : Sc) (cstar : P)

/-- The oracle answering an adversary against `authDhkem G` in the simulation of
`authKemReduction`, inside the IND-CCA game of `dhkem G` for the secret scalar `x` and the
challenge `enc*` with the random-oracle function `f`. -/
noncomputable def simO (f : KDFDom P → K) :
    (AuthKDFDom P → Option K) × Unit → AuthKDFDom P ⊕ P →
      PMF ((K ⊕ Option K) × ((AuthKDFDom P → Option K) × Unit)) :=
  OracleAdv.simOracle (authProg G s)
    fun u d => OracleAdv.run (keyedRO f) (ccaProg (dhkem (K := K) G) x cstar d) u

/-- The oracle answering an adversary in the IND-CCA game of `authDhkem G` for the secret
key `(x, pub s)` and the challenge `enc*` with the random-oracle function `f'`. -/
noncomputable def authO (f' : AuthKDFDom P → K) :
    Unit → AuthKDFDom P ⊕ P → PMF ((K ⊕ Option K) × Unit) :=
  fun u d => OracleAdv.run (keyedRO f') (ccaProg (authDhkem (K := K) G) (x, G.pub s) cstar d) u

omit [Fintype P] in
theorem simO_inl_sender(f : KDFDom P → K) (T : AuthKDFDom P → Option K) (a : AuthKDFDom P)
    (h : IsSenderPoint G s a) :
    simO G x s cstar f (T, ()) (.inl a) = PMF.pure (.inl (f (toKDF a)), (T, ())) := by
  simp [simO, OracleAdv.simOracle, authProg, h, ccaProg, keyedRO, PMF.pure_map]

omit [Fintype P] in
theorem simO_inl_table(f : KDFDom P → K) (T : AuthKDFDom P → Option K) (a : AuthKDFDom P)
    (h : ¬ IsSenderPoint G s a) :
    simO G x s cstar f (T, ()) (.inl a) =
      (roOracle T a).map fun r => (.inl r.1, (r.2, ())) := by
  simp only [simO, OracleAdv.simOracle, authProg, h, ite_false]
  rw [OracleAdv.run_bind, BaseCCA.run_roProg_query, PMF.bind_map]
  simp only [Function.comp_def, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

omit [Fintype P] in
theorem simO_inr(f : KDFDom P → K) (T : AuthKDFDom P → Option K) (c : P) :
    simO G x s cstar f (T, ()) (.inr c) =
      if c = cstar then PMF.pure (.inr none, (T, ())) else
        PMF.pure (.inr (some (f (G.dh x c, (c, G.pub x)))), (T, ())) := by
  by_cases hc : c = cstar
  · simp [simO, OracleAdv.simOracle, authProg, hc, ccaProg, PMF.pure_map]
  · simp [simO, OracleAdv.simOracle, authProg, hc, ccaProg, dhkem, keyedRO, PMF.pure_map,
      OracleAdv.bind]

omit [Fintype K] [Nonempty K] [Fintype P] in
theorem authO_inl(f' : AuthKDFDom P → K) (a : AuthKDFDom P) :
    authO G x s cstar f' () (.inl a) = PMF.pure (.inl (f' a), ()) := by
  simp [authO, ccaProg, keyedRO]

omit [Fintype K] [Nonempty K] [Fintype P] in
theorem authO_inr(f' : AuthKDFDom P → K) (c : P) :
    authO G x s cstar f' () (.inr c) =
      if c = cstar then PMF.pure (.inr none, ()) else
        PMF.pure (.inr (some (f' ((G.dh x c, G.dh x (G.pub s)), (c, G.pub x, G.pub s)))),
          ()) := by
  by_cases hc : c = cstar
  · simp [authO, hc, ccaProg]
  · simp [authO, hc, ccaProg, authDhkem, keyedRO, OracleAdv.bind]

omit [Fintype Sc] [Nonempty Sc] [Fintype K] [Nonempty K] [Fintype P] in
theorem mixRO_decaps (f : KDFDom P → K) (g : AuthKDFDom P → K) (c : P) :
    mixRO G s f g ((G.dh x c, G.dh x (G.pub s)), (c, G.pub x, G.pub s)) =
      f (G.dh x c, (c, G.pub x)) := by
  have h : IsSenderPoint G s ((G.dh x c, G.dh x (G.pub s)), (c, G.pub x, G.pub s)) :=
    ⟨rfl, G.dh_comm x s⟩
  simp only [mixRO, h, ite_true]
  rfl

/-- **The simulation of `authKemReduction` against eager random oracles.** Inside the
IND-CCA game of `dhkem G` with the random-oracle function `f`, the simulation from the
table `T` has the output distribution of the IND-CCA game of `authDhkem G` with the
function `mixRO G s f g` for `g` drawn uniformly among the functions agreeing with `T`. -/
theorem run_mix_eq (f : KDFDom P → K) {α : Type}
    (W : OracleAdv (AuthKDFDom P ⊕ P) (K ⊕ Option K) α) (T : AuthKDFDom P → Option K) :
    (OracleAdv.run (simO G x s cstar f) W (T, ())).map Prod.fst =
      (extDist T).bind fun g =>
        (OracleAdv.run (authO G x s cstar (mixRO G s f g)) W ()).map Prod.fst := by
  induction W generalizing T with
  | ret a => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
    exact PMF.bind_comm _ _ _
  | query q k ih =>
    cases q with
    | inl a =>
      by_cases hs : IsSenderPoint G s a
      · simp only [OracleAdv.run_query, simO_inl_sender G x s cstar f T a hs, authO_inl,
          PMF.pure_bind, ih]
        refine congrArg _ (funext fun g => ?_)
        simp only [mixRO, hs, ite_true]
      · have hmix : ∀ g, mixRO G s f g a = g a := fun g => by simp [mixRO, hs]
        simp only [OracleAdv.run_query, simO_inl_table G x s cstar f T a hs, authO_inl,
          PMF.pure_bind, PMF.bind_map, Function.comp_def, hmix]
        cases hT : T a with
        | some h =>
          simp only [roOracle, hT, PMF.pure_bind, ih]
          simp only [extDist, PMF.bind_map, Function.comp_def, complete, hT, Option.getD_some]
        | none =>
          simp only [roOracle, hT, PMF.bind_map, Function.comp_def, PMF.map_bind, ih]
          have hp := extDist_map_pair T a hT
          calc _ = (PMF.uniformFintype K).bind fun r =>
                ((extDist (Function.update T a (some r))).map fun g => (r, g)).bind fun p =>
                  (OracleAdv.run (authO G x s cstar (mixRO G s f p.2)) (k (.inl p.1))
                    ()).map Prod.fst := by
                simp only [PMF.bind_map, Function.comp_def]
            _ = ((extDist T).map fun g => (g a, g)).bind fun p =>
                  (OracleAdv.run (authO G x s cstar (mixRO G s f p.2)) (k (.inl p.1))
                    ()).map Prod.fst := by
                rw [hp, PMF.bind_bind]
            _ = _ := by simp only [PMF.bind_map, Function.comp_def]
    | inr c =>
      by_cases hc : c = cstar
      · simp only [OracleAdv.run_query, simO_inr, authO_inr, hc, ite_true, PMF.pure_bind, ih]
      · simp only [OracleAdv.run_query, simO_inr, authO_inr, hc, ite_false, PMF.pure_bind, ih,
          mixRO_decaps]

/-- The run of `authKemReduction G B` in the IND-CCA game of `dhkem G` with the
random-oracle function `f`: the sender scalar is uniform and `B` runs in the IND-CCA game
of `authDhkem G` with the function `mixRO G s f g` for a uniform `g`. -/
theorem run_authKemReduction (f : KDFDom P → K) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) (k : K) :
    (OracleAdv.run (fun u d => OracleAdv.run (keyedRO f) (ccaProg (dhkem (K := K) G) x cstar d) u)
        ((authKemReduction G B).run (G.pub x) cstar k) ()).map Prod.fst =
      (PMF.uniformFintype Sc).bind fun s =>
        (PMF.uniformFintype (AuthKDFDom P → K)).bind fun g =>
          (OracleAdv.run (authO G x s cstar (mixRO G s f g)) (B.run (G.pub x, G.pub s, s) cstar k)
            ()).map Prod.fst := by
  simp only [authKemReduction, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [← extDist_empty, ← run_mix_eq, OracleAdv.run_bind, OracleAdv.run_simulate, PMF.bind_map,
    PMF.map_bind]
  simp only [Function.comp_def, OracleAdv.run_ret, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  rfl

end Simulation

/-! ## The IND-CCA advantage -/

omit [Fintype Sc] [Nonempty Sc] [DecidableEq P] [Fintype K] [Nonempty K] [Fintype P] in
/-- Two pairs of independent samples commute. -/
theorem bind_comm₄ {α β γ δ ε : Type} (p : PMF α) (q : PMF β) (r : PMF γ) (t : PMF δ)
    (F : α → β → γ → δ → PMF ε) :
    (p.bind fun a => q.bind fun b => r.bind fun c => t.bind fun d => F a b c d) =
      r.bind fun c => t.bind fun d => p.bind fun a => q.bind fun b => F a b c d :=
  calc _ = p.bind fun a => r.bind fun c => q.bind fun b => t.bind fun d => F a b c d :=
        congrArg _ (funext fun _ => PMF.bind_comm _ _ _)
    _ = p.bind fun a => r.bind fun c => t.bind fun d => q.bind fun b => F a b c d :=
        congrArg _ (funext fun _ => congrArg _ (funext fun _ => PMF.bind_comm _ _ _))
    _ = r.bind fun c => p.bind fun a => t.bind fun d => q.bind fun b => F a b c d :=
        PMF.bind_comm _ _ _
    _ = _ := congrArg _ (funext fun _ => PMF.bind_comm _ _ _)

omit [Fintype P] in
theorem ccaProgram_authDhkem_run(G : DHGroup Sc P) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) (b : Bool) (x s : Sc)
    (f' : AuthKDFDom P → K) :
    (OracleAdv.run (keyedRO f') (ccaProgram (authDhkem G) B b ((G.pub x, G.pub s, s), (x, G.pub s)))
        ()).map Prod.fst =
      (PMF.uniformFintype Sc).bind fun y => (PMF.uniformFintype K).bind fun k₁ =>
        (OracleAdv.run (authO G x s (G.pub y) f')
          (B.run (G.pub x, G.pub s, s) (G.pub y)
            (if b then f' (ofKDF G s (G.dh y (G.pub x), (G.pub y, G.pub x))) else k₁))
          ()).map Prod.fst := by
  unfold ccaProgram
  simp only [authDhkem, OracleAdv.run_bind, OracleAdv.run_rand, OracleAdv.run_query, keyedRO,
    PMF.pure_bind, OracleAdv.run_ret, PMF.map_bind, PMF.bind_bind, OracleAdv.run_subst]
  rfl

omit [Fintype P] in
theorem ccaProgram_dhkem_run(G : DHGroup Sc P) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) (b : Bool) (x : Sc)
    (f : KDFDom P → K) :
    (OracleAdv.run (keyedRO f) (ccaProgram (dhkem G) (authKemReduction G B) b (G.pub x, x))
        ()).map Prod.fst =
      (PMF.uniformFintype Sc).bind fun y => (PMF.uniformFintype K).bind fun k₁ =>
        (OracleAdv.run
          (fun u d => OracleAdv.run (keyedRO f) (ccaProg (dhkem (K := K) G) x (G.pub y) d) u)
          ((authKemReduction G B).run (G.pub x) (G.pub y)
            (if b then f (G.dh y (G.pub x), (G.pub y, G.pub x)) else k₁))
          ()).map Prod.fst := by
  unfold ccaProgram
  simp only [dhkem, OracleAdv.run_bind, OracleAdv.run_rand, OracleAdv.run_query, keyedRO,
    PMF.pure_bind, OracleAdv.run_ret, PMF.map_bind, PMF.bind_bind, OracleAdv.run_subst]

/-- **The IND-CCA game of `authDhkem` is the IND-CCA game of `dhkem` against the
reduction**, for both challenge bits. -/
theorem romINDCCAGame_authDhkem_eq (G : DHGroup Sc P) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) (b : Bool) :
    romINDCCAGame (authDhkem G) B b = romINDCCAGame (dhkem G) (authKemReduction G B) b := by
  rw [romINDCCAGame_eq_eager, romINDCCAGame_eq_eager]
  have hkA : (authDhkem (K := K) G).keygen = (PMF.uniformFintype Sc).bind fun x =>
      (PMF.uniformFintype Sc).map fun s => ((G.pub x, G.pub s, s), (x, G.pub s)) := rfl
  have hkD : (dhkem (K := K) G).keygen =
      (PMF.uniformFintype Sc).map fun x => (G.pub x, x) := rfl
  rw [hkA, hkD, PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun x => ?_)
  simp only [PMF.bind_map, Function.comp_def, ccaProgram_authDhkem_run, ccaProgram_dhkem_run,
    run_authKemReduction]
  calc _ = (PMF.uniformFintype Sc).bind fun s =>
        (PMF.uniformFintype (KDFDom P → K)).bind fun f =>
          (PMF.uniformFintype (AuthKDFDom P → K)).bind fun g =>
            (PMF.uniformFintype Sc).bind fun y => (PMF.uniformFintype K).bind fun k₁ =>
              (OracleAdv.run (authO G x s (G.pub y) (mixRO G s f g))
                (B.run (G.pub x, G.pub s, s) (G.pub y)
                  (if b then f (G.dh y (G.pub x), (G.pub y, G.pub x)) else k₁))
                ()).map Prod.fst := by
        refine congrArg _ (funext fun s => ?_)
        rw [← uniform_bind_mixRO G s]
        simp only [mixRO_ofKDF]
    _ = (PMF.uniformFintype (KDFDom P → K)).bind fun f =>
        (PMF.uniformFintype Sc).bind fun s =>
          (PMF.uniformFintype (AuthKDFDom P → K)).bind fun g =>
            (PMF.uniformFintype Sc).bind fun y => (PMF.uniformFintype K).bind fun k₁ =>
              (OracleAdv.run (authO G x s (G.pub y) (mixRO G s f g))
                (B.run (G.pub x, G.pub s, s) (G.pub y)
                  (if b then f (G.dh y (G.pub x), (G.pub y, G.pub x)) else k₁))
                ()).map Prod.fst := PMF.bind_comm _ _ _
    _ = _ := congrArg _ (funext fun f => bind_comm₄ _ _ _ _ _)

/-- The IND-CCA advantage of `B` against `authDhkem G` is the IND-CCA advantage of
`authKemReduction G B` against `dhkem G`. -/
theorem romINDCCAAdvantage_authDhkem_eq (G : DHGroup Sc P) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) :
    romINDCCAAdvantage (authDhkem G) B = romINDCCAAdvantage (dhkem G) (authKemReduction G B) := by
  unfold romINDCCAAdvantage
  rw [romINDCCAGame_authDhkem_eq, romINDCCAGame_authDhkem_eq]

/-- **DHKEM AuthEncap is IND-CCA secure under strong Diffie–Hellman in the random-oracle
model** (Alwen–Blanchet–Hauck–Kiltz–Lipp–Riepel, EUROCRYPT 2021, §5). For every
Diffie–Hellman group `G` and every IND-CCA adversary `B` against `authDhkem G`, which
receives the recipient public key, the sender key pair, the challenge encapsulation and the
real or an independent key, and has the random oracle and a decapsulation oracle refusing
the challenge,

`romINDCCAAdvantage (authDhkem G) B ≤ stdhAdvantage G (dhkemReduction (authKemReduction G B))`.

The strong-DH adversary runs `B` once and asks at most one DDH query per random-oracle
query of `B`. -/
theorem authDhkem_indcca (G : DHGroup Sc P) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (P × P × Sc) K P (AuthKDFDom P) K qH qD) :
    romINDCCAAdvantage (authDhkem G) B ≤ stdhAdvantage G (dhkemReduction (authKemReduction G B)) :=
  (romINDCCAAdvantage_authDhkem_eq G B).trans_le (dhkem_indcca G _)

end CatCrypt.Crypto.HPKE.AuthDHKEM

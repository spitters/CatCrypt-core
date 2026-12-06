# CatCrypt Core

Machine-checked foundations and concrete security proofs for cryptography in Lean 4. The foundations are
sub-distributions, a stateful-probabilistic program monad, probabilistic relational Hoare logic,
state-separated packages, proof automation, forking lemmas and Montgomery-curve mathematics. On them
stand the game language [GameLang](CatCryptCore/GameLang/README.md), universal-composability statements
with time certificates, key schedules, TLS 1.3 over the extracted Bertie handshake, and the
[Signal stack](CatCryptCore/Crypto/Signal/README.md) from the extracted double ratchet, X3DH and PQXDH
to a secure-messaging functionality.

📖 **Documentation:** [hosted API reference](https://spitters.github.io/CatCrypt-core/) ·
[blueprint](https://spitters.github.io/CatCrypt-core/blueprint/) ([dependency graph](https://spitters.github.io/CatCrypt-core/blueprint/dep_graph_document.html)) ·
[design & influences](DESIGN.md) · [The Joy of Cryptography in CatCrypt](JoyOfCrypto.md)

Module names live under the `CatCryptCore.*` root (single entry point:
`import CatCryptCore`), so the library coexists with any package that has its
own `CatCrypt.*` module tree. Declared *namespaces* are `CatCrypt.*`:
`open CatCrypt.Core`, `CatCrypt.Core.SPComp`, etc. Paths in the table below
are relative to `CatCryptCore/`.

## Contents

| Layer | Modules |
|---|---|
| Probability | `Prob/*` — sub-distributions, couplings, support, birthday bound, Schwartz–Zippel |
| Core | `Core/*` — typed heap (finite- and countable-typed locations), `SPComp` stateful-probabilistic monad, `SPTree` syntactic trees |
| Relational | `Relational/*` — pRHL judgment, sync/frame/reorder rules |
| Non-uniform | `NonUniform/*` — sampling from an arbitrary sub-distribution, conditioning, products, the unbounded `while` loop and its pHL / pRHL rules |
| Package | `Package/*` — interface-based package algebra |
| Category | `Category/*` — Kleisli of SPComp, family bicategory, cocartesian / affine structure |
| Graded WP kernel | `XDijkstra/*` — graded predicate transformers extending `Std.Do` with a grade, a frame rule, relational triples and transfer along monad morphisms; the `xmvcgen` tactics ([guide](CatCryptCore/XDijkstra/README.md)) |
| Deep embedding | `Deep/*` — syntactic package calculus with semantic evaluation, `SPComp` → `RawCode` reflection |
| Bridge | `Bridge/*` — deep-to-shallow semantic bridge |
| Tactics | `Tactics/*` — pRHL automation (sync, invariant, WP/SP, ProofFrog, lazy sampling, remember/forget, triangle chaining, …) |
| Crypto foundation | `Crypto/{Game,Advantage,SDist,SecurityDefs,Encryption,HybridArgument,NomAdvantage}.lean` |
| Forking | `Crypto/ForkingLemma.lean`, `Crypto/GeneralForkingLemma.lean` — Pointcheval–Stern and Bellare–Neven |
| Algebraic group model | `Crypto/AGM.lean`, `Examples/Commitments/KZG/{Def,KnowledgeSoundness,KnowledgeSoundnessTimed}.lean` — representations of group elements over the basis of the structured reference string, checked by the game (`AGMRepr.Valid`); knowledge soundness of KZG for every algebraic adversary `A` that receives the G₁ powers of the reference string and not the verification key in G₂, bounded by `(t + 1)` times the advantage of the reduction `ks_to_tSDH A` in the t-SDH game on the G₁ powers (`KZG_knowledge_sound`), with its time certificate: time of `A` plus the costs of polynomial arithmetic, root finding and one exponentiation, and `2t + 10` steps (`ks_to_tSDH.tree.timeBound_timed`) |
| Up-to-bad | `Crypto/BadEvent.lean` — identical-until-bad / fundamental lemma of game-playing, bad-event union bounds, hybrid + up-to-bad, and lazy/eager sampling (`Tactics/UpToBad.lean` drives it) |
| Complexity | `Crypto/{UCAdmClass,MonadCostModel,QueryBoundedUC,SizeBoundedUC,CTAdmClass,UCLevels,DummyAdversary,CompUCEquivalence,ConcreteReductions,RCL3,TraceRelating}.lean`, `Unary/ExpectedCost.lean` — admissibility classes from query cost, total size and constant-time shape; the computational distance over admissible distinguishers and three levels of UC emulation; the dummy-adversary and constructive-cryptography equivalences at a bounded class; negligible functions; expected cost with the geometric-retry bound ([guide](CatCryptCore/Crypto/Complexity.md)) |
| Query counts and provenance | `Crypto/{OracleQueryVec,OracleProfile}.lean`, `Tactics/{QueryBound,QueryFold}.lean` — a query bound as a bound on the cost fold of the adversary's tree at a charge, with per-oracle counts, total counts and provenance as charges (`isQueryBoundBy_iff_cost_le`, `MayOnlyCall`, `IsQueryProfile`); the query profile, the set of pairs (multiset of queries, result) over the paths of an adversary, of which these notions are evaluations at nonempty answer types (`isQueryBoundBy_iff_profile`, `mayOnlyCall_iff_profile`, `cost_eq_iSup_profile`); the laws of the profile under simulation and substitution, stated on traces (`mem_profile_simulate_iff`, `mem_profile_subst_iff`), with the Diller–Nahm composite when each program asks a fixed multiset of queries for each answer (`profile_subst_of_demand`, `demandLens_comp`); the budget-passing fold `Within`, with an equation at every constructor and at `bind` (`within_bind`, `isQueryBoundBy_iff_within`); the tactics `query_bound` and `query_fold` ([registry](CatCryptCore/Tactics/AGENTS.md)) |
| Time of UC reductions | `Crypto/{UCConcreteTimed,UCSimulatorCostMono}.lean` — costed forms of the joint run and of the view of a strategy against a reactive system, and of the environment reductions `envReduction` and `sysEnvTree`, whose time is the time of the environment, the graded step bounds of the strategy and the system over its activations (`StratRunBound`, `SysRunBound`), the reset to the environment's heap and a constant per activation (`envReduction.tree.timeBound_timed`, `sysEnvTree.timeBound_timed`); a costed simulator at other views, with its erasure and time bounds (`Simulator.Timed.mono`, `Simulator.mono.erase_timed`, `Simulator.mono.timeBound_timed`); potential certificates of simulators, a step cost at most `a + b·Φ(s)` with the potential growing by at most the import of the event (Canetti's notion of polynomial time), their composition and the environment reduction through a certified simulator (`Crypto/{UCSimulatorCostPot,UCSimulatorCostPotComp,UCPullbackCostPot}.lean`: `PotentialBound`, `TimeBoundPot`, `ImportPullback`) ([guide](CatCryptCore/Crypto/ConcreteSecurity.md)) |
| Time bounds as charge folds | `ForMathlib/PFunctorChargeUnder.lean`, `Core/SPTreeTimedFree.lean`, `Crypto/{OracleAdversaryFree,OracleAdversaryFreeBridge}.lean`, `Crypto/Signatures/OracleProgTimedFree.lean`, `Quantum/{QTreeKindFree,QROM/QAdvTreeKindFree}.lean`, `Complexity/TimeBoundCharge.lean` — each costed tree is a tree of a free monad of PolyFun with tick nodes after its step costs, and the time bound of each registered tree kind is the bound on the worst-case charge fold of that tree: oracle adversaries ([`OracleAdv.Timed.timeBound_iff_wpFold_charge`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/OracleAdversaryFree.lean)), computation trees, whose sampling nodes are charged over the support of their distribution only ([`SPTree.Timed.timeBound_iff_wpFold_chargeUnder`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Core/SPTreeTimedFree.lean), [`OpSpec.chargeUnder`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/ForMathlib/PFunctorChargeUnder.lean)), oracle programs ([`OracleProg.Timed.timeBound_iff_wpFold_charge`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/Signatures/OracleProgTimedFree.lean)), quantum instruments ([`QInstrT.timeBound_iff_wpFold_charge`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QTreeKindFree.lean)) and QROM circuits ([`QAdvT.timeBound_iff_wpFold_charge`, `QAdvMRT.timeBound_iff_wpFold_charge`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QROM/QAdvTreeKindFree.lean)); the time bound of each kind is also PolyFun's charge bound of the ticked image (`OracleAdv.Timed.timeBound_iff_isChargeBound`, `SPTree.Timed.timeBound_iff_isChargeBoundUnder`, `PFunctor.FreeM.isChargeBound_nat_iff_sub`); along this translation the substitution and simulation of oracle adversaries are interpretations by handlers, and a query bound is the same fold at the query charge ([`OracleAdv.toFreeM_subst`, `OracleAdv.toFreeM_simulate`, `OracleAdv.isQueryBoundBy_iff_wpFold_charge`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/OracleAdversaryFreeBridge.lean)) ([guide](CatCryptCore/Crypto/ConcreteSecurity.md)) |
| Containers and type theory | `Container/{DillerNahm,CwF,CwFPi}.lean` — the Diller–Nahm category of containers (Moss and von Glehn), in which a first-order costed function is a linear morphism (`Costed.equivIsLinear`), costs with use counts compose as `c₂ + n₂ * c₁` (`Clocked.toDN_comp`) and query counts add (`VecCosted.toDN_comp`); the polynomial model of type theory over `Type` as a category with families (Cavallo and Höfer, §3), with dependent sums, dependent products (`Tm.lamEquiv`), identity types with empty positions (`nonempty_tm_eq_iff`), coproducts and the reflective modality (`Tm.modalEquiv`); the Diller–Nahm predicate (`DNSound`), which over pairs of runs is agreement soundness (`dnSound_runPair_iff`), and the category of objects with an agreement and sound morphisms (`RunObj`, `RunHom`) |
| Linear structure and logic of the Diller–Nahm category | `Container/{DNBang,GodelFibration,DialecticaCat,DNGraded,DNLogic,ExpectedDNOp}.lean` — the multiset comonad `bang` on lenses, whose co-Kleisli category is the Diller–Nahm category (`dnCokleisliEquiv`), with weakening, contraction, the Seely isomorphisms and the exponential with weights in a semiring (`bangW`); the Gödel fibration of Dialectica predicates (`DPred`) with the quantifier and implication adjunctions and the principles prenex form, choice, independence of premise, the Diller–Nahm form of Markov's principle and contraction (`DPred.prenex`, `choice`, `ip`, `markovDN`, `contr`); de Paiva's Dialectica category on dependent lenses, symmetric monoidal closed over the closed parallel product (`TensorCat.instMonoidalClosed`), with the currying bijection of the Diller–Nahm category (`dnCurry`); the graded exponential of bounded linear logic (`bangLE`) and count matrices, of which the composition laws of use counts and query counts are matrix products (`DNLens.countMat`, `clockMat`); natural deduction with `∨`, `⊥` and ex falso, with the realizer of a derivation (`Deriv.realize`), the bound of the demand on a hypothesis by its use count (`Deriv.card_back_le`), hereditary demands of formulas under which a cut multiplies counts by the demand of the function it applies (`Form.Dem`, `Deriv.bounds_resp`) and the query bound of the program of a derivation; the expected time of the retry loop `retryN` and of the threshold extractor `collectN` (`ecost_retryN_le_retryClocked_time`, `ecost_collectN_le`) |
| Extractors and rewinding in the Diller–Nahm logic | `Container/{DNLogicSigma,DNLogicShares,SchnorrDN,GodelFibrationW,GodelFibrationWIter,DNLogicForking}.lean` — extractors as realizers of derivations: special soundness with two uses of the prover, the Schnorr and Chaum–Pedersen extractors, threshold reconstruction and rewinding derivations (`ssDeriv`, `rewindDeriv`); the Schnorr extraction followed through derivation, Diller–Nahm morphism, composition and price; the weighted Gödel fibration, whose derivations carry expected use counts bounding the expected demand (`WDeriv`, `mass_back_le`); iteration as powers of affine count matrices (`affMat_pow`, `wuseCount_iterD_eq_mulVec`) and the retry rule with expected count `c + k/p` (`wuseCount_retryCollect`); the geometric-retry bound as an expected use count (`ecost_retryN_le_mul_wuseCount`); the rewinding Fiat–Shamir extractor, sound, with expected cost at most `(B + tChk) / (acc²/(q+1) − acc/|Ch|)` for `B` the time bound of the timed extraction and `tChk` the price of the witness check (`forkExtractor_sound`, `ecost_forkExtractorTimed_le_timeBound`) |
| Proof mining in the Diller–Nahm logic | `Container/{DNLogicNeg,DNLogicMono,DNLogicMonoClassical}.lean` — classical derivations with reductio ad absurdum, classically sound (`CDeriv.eval`); the Gödel–Gentzen translation into the logic, with stability of translated formulas (`Form.negT`, `Deriv.stab`, `CDeriv.translate`); from a classical derivation of a `Π⁰₂` statement, through the translation and Markov's principle, a function whose values satisfy it (`CDeriv.extract_spec`); the monotone interpretation, with witnesses majorized hereditarily along sizes and realized axioms entering through majorants of their realizers (`Form.maj`, `Deriv.bnd_sound`); bound extraction as a cost majorant `M` with a witness of size at most `M (size x)` (`Deriv.allEx_costMaj`, `Deriv.exists_le_pi2Bound`), for classical derivations from majorant data built on the classical derivation (`CDeriv.exists_le_extract_pi2Bound'`) |
| Relations of containers and parametricity | `Container/{DNRel,PolyRel,RGraphCwF,PolyRGraph,RGraphUniverse}.lean`, `ForMathlib/Difunctional.lean` — squares of Diller–Nahm morphisms over signature relations, with the relation lifting of the multiset functor (`SigRel.DNSquare`, `SigRel.dnSquare_iff_square_bang`), under which the exponential, the Seely isomorphism and the graded exponential are squares, related prices give equal prices of related demands (`SigRel.DNSquare.price_eq`) and use bounds transfer along the heterogeneous lift of the free monad (`HFreeRel.useBound`); relations of containers as subobjects of the product (`PolyRel`), compared with signature relations by an adjunction `Ψ ⊣ Φ` (`PolyRel.square_toSigRel_iff`) whose counit is invertible exactly at difunctional position relations (`SigRel.toPolyRel_toSigRel_iff`), from the Galois connection between relations and equivalence relations on a sum (`Relation.gc_corel_across`, `Relation.across_corel_iff_difunctional`); the reflexive-graph category with families over `Type` of Atkey, Ghani and Johann, in which every term preserves the relational interpretation (`Tm.abstraction`) and every closed term of `Π (X : U). X → X` is the identity (`Tm.polyId_eq`); the polynomial model over the reflexive-graph model, with the forgetful morphism into the polynomial model over `Type` (`Ctx.forget`, `Ty.forget`, `Tm.forget`) and, over the walking edge, the relations of containers: every signature relation arises from a type (`Ty.edgeRel`, `Ty.ofSigRel`, `Ty.edgeRel_ofSigRel`); relativity of the universe (`relativity`), function extensionality along edges (`Ty.pi_E_iff`, `Tm.pi_ext`) and the free theorems of the polymorphic identity and of choice (`Tm.polyId_unique`, `Tm.polyChoice_eq`) |
| Assumptions | `Crypto/Assumptions/*` — DDH, CDH, GapDH, DL, t-SDH, q-SDH, CoCDH, ODH, CR, OWF, PRP, RSA, AEAD, MAC |
| Curve math | `Crypto/KeyAgreement/{MontgomeryLadder,MontgomeryAsWeierstrass,MontgomeryXOnly,Curve25519}.lean` — the base point `u = 9` of Curve25519 has the prime order `l`, and the Montgomery ladder at it is correct for scalars below `l` ([base point](CatCryptCore/Crypto/KeyAgreement/Curve25519BasePoint.lean)) |
| Fujisaki–Okamoto | `Crypto/PKE/{Games,FOTransformT}.lean`, `Crypto/KEM/{Games,FOTransformU,FOTransform,FIPS203KEM,FIPS203Security}.lean` — PKE and KEM games, the T and U transforms with their classical reductions, the FIPS 203 KEM |
| Quantum foundations | `Quantum/{Instrument,TraceNorm,UnitaryChannel,CPMap,Measurement,TensorProduct,KroneckerPSD,ChoiKraus,PartialTrace,Stinespring}.lean` — instruments and channels on finite matrices, trace norm, completely positive maps, measurements, tensor products, positivity of Kronecker products, the Choi characterisation and Kraus form of completely positive maps, partial trace, Stinespring dilation and purification |
| Quantum distances | `Crypto/UCMonad/{QuantumUC,DiamondNorm,DiamondNormStates,DiamondDominates,DiamondTensorStable,DiamondEmulation,LocalOpFunctorial,QIndistDiamond}.lean`, `Quantum/{ClassicalEmbed,ClassicalLift,ClassicalDiamondLift,QRHL}.lean` — the `UCMonad` instance of quantum instruments with the distinguishing distance `qdist`, the diamond norm `qdistDiamond` (a metric, above `qdist` and the CP-distinguisher distance, stable under local operations); diamond-distance emulation `QUCEmulatesDiamond` is a preorder with additive error, preserved by sequential composition on either side and by tensoring with a fixed instrument, and gives `UCEmulates` with the adversary as simulator; the embedding of classical subdistributions with equality of the classical and quantum distances, and quantum relational Hoare logic |
| Quantum systems and quantum UC | `Quantum/{SubInstrumentOrder,QSysCat,QSysCatTensor,QSysCatPrivate,QSysCatOpenTheory,ClassicalLiftSys,ClassicalLiftFunctor,QRealizes,QRealizesMem,QOTPReactive,QOTPInsecure}.lean`, `Crypto/{OpenTheoryObs,UCTransport}.lean` — Selinger's order on subinstruments, an ω-complete partial order in which sequencing is ω-continuous; the traced symmetric monoidal category of quantum reactive systems (`⊕` traced by the ω-supremum of the feedback runs, `⊗` of registers by framing), its variant with registers private to morphisms, and its Int construction as an open theory with quantum emulation closed under composition; the classical lift of reactive systems as a traced braided monoidal functor, with statistical transport of realization bounds; transport of realization along observation-preserving maps; realization of quantum reactive systems with simulators holding quantum registers, and the quantum one-time pad realizing the secure quantum channel and, over an insecure channel, the confidential channel with Pauli tampering ([guide](CatCryptCore/Quantum/README.md)) |
| Composition law | `Crypto/{UCPullback,UCPullbackSemantics,UCPullbackTimed,UCPullbackCost,UCParallelTimed,UCCascadeEnrichedPar}.lean`, `Category/ProtBicatPullback.lean`, `Quantum/{QPullback,QPullbackCascade,QPullbackPar,QPullbackFeedback,QPullbackAdversary,ClassicalLiftPullback}.lean` — realization is preserved along environment pullbacks: a pullback is a map on systems with a map on environments in the opposite direction such that the advantage of an environment against the images equals the advantage of its reduced environment against the sources, and it maps a realization with bound `b` to a realization of the images with bound `b ∘ pull`; a context with two holes is two pullbacks and transitivity ([`EnvPullback.realizes_map`, `EnvPullback.realizes_twoHole`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullback.lean)). Contexts are instances: open systems (among them feedback), hybrids, multi-call hybrids (among them parallel composition) and either side of the cascade ([`Open.toEnvPullback`, `Hybrid.toEnvPullback`, `MultiHybrid.toEnvPullback`, `EnvPullback.seqLeft`, `EnvPullback.seqRight`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullback.lean)). Adversary absorption is a pullback ([`AdvSys.toEnvPullback`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullback.lean)) and an action on environments up to advantage, under which the forwarding adversary acts as the identity ([`AdvSys.adv_absorb_absorb`, `AdvSys.adv_absorb_dummy`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackSemantics.lean)). A change of semantics is a pullback between advantage theories ([`AdvPullback.realizes_rel`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackSemantics.lean)): step equivalence, with the compilation of party diagrams as an instance, and the oracle-game semantics of a protocol ([`stepEqPullback`, `compilePullback_rel`, `OProt.toAdvPullback`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackSemantics.lean)); the protocol bicategory in systems, as a rounds-graded pullback whose bound is the number of rounds times the one-shot statistical distance and whose relation carries horizontal composition and identities ([`AdvPullbackRounds.realizes_rel`, `UCMonad.statelessPullback_rel_hcomp`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Category/ProtBicatPullback.lean)); and the classical lift into quantum systems, which also reflects realization ([`ClassicalLiftSys.liftPullback`, `AdvPullback.realizes_of_rel`, `ClassicalLiftSys.cpDist_qview_liftQSys`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/ClassicalLiftPullback.lean)). Costed pullbacks carry time certificates of the reduced environments over whole runs: an environment with given per-activation costs, activation count and distinguisher cost reduces to one whose costs grow by constants of the pullback, with the hybrid, absorption and cascade contexts as instances ([`CostedPullback.pull_envTimeBound`, `CostedPullback.realizes_twoHole`, `realizes_seq_timed`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackCost.lean); [`Hybrid.Timed.reduce_timeBound`, `Strat.absorb_timeBound`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackTimed.lean)); multi-call hybrids are costed pullbacks whose reduced environments make `fuel + 1` activations per activation, and parallel composition holds against environments of bounded time, each component realizing against environments whose activation cost grows by the activation cost of the other component ([`MultiHybrid.toCostedPullback`, `realizes_par_timed`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCParallelTimed.lean)). The realization distance is non-expansive for parallel composition and feedback of classes idle at given events ([`Cell1.dist_par_le`, `Cell1.dist_loopback_le`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCCascadeEnrichedPar.lean)). The quantum analogue, with diamond distances bounded by functions of the environment ([`QRealizesB`, `QEnvPullback.realizes_map`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullback.lean)), covers the cascade with private registers ([`QRealizesQB.cascade`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullbackCascade.lean)), parallel composition ([`QRealizesQB.par`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullbackPar.lean)), feedback ([`QRealizesQB.loopback`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullbackFeedback.lean)), simulator absorption ([`QRealizesSimB_iff_attach`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullback.lean)) and quantum adversary systems with the dummy-adversary theorem ([`qucEmulatesSysB_of_realizes`, `QUCEmulatesSysB.realizes_dummy`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullbackAdversary.lean)) ([guide](CatCryptCore/Quantum/README.md#composition-law-for-quantum-realization)) |
| Party language | `Crypto/Party/*` — classical and quantum party programs in `do` notation, denoted as reactive systems; parallel composition and loops agree with the Int construction on systems; the category of wiring diagrams with a faithful traced monoidal denotation functor; subroutine calls as multi-call hybrids; qubit ports with linear ownership; port typing, opacity, a relational program logic whose judgment is the relator of programs at exact couplings ([`Prog.relTriple_iff_relProg`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/Party/RelatorRelational.lean)), refinement, time certificates and quantum weakest preconditions derived from programs (`party_derive`); F_AKE, X3DH and PQXDH as programs ([guide](CatCryptCore/Crypto/Party/README.md)) |
| Quantum random oracles | `Quantum/QROM/*` — semi-classical one-way to hiding for every mixed initial state (`O2HTheorem.o2h_semiclassical_mixed`) and for multi-round adversaries whose local operations are arbitrary completely positive trace-preserving maps (`O2HGeneral.o2h_semiclassical_gen`, through a unitary dilation that keeps the acceptance probability), completely positive instruments (`Quantum/CPInstrument`), measure-and-reprogram for a single reprogrammed point (`MeasureReprogram.measure_reprogram`), Zhandry's compressed oracle with equality of output probabilities against the standard oracle and at most `q` database entries after `q` queries (`CompressedOracle.prOut_compressed_eq`, `CompressedOracleLocal.runCmp_database_le`), the search bound, quantum KEM games with classical decapsulation queries, normal form of adversaries, and the game hops of the Fujisaki–Okamoto proof with implicit rejection |
| ML-KEM | `Crypto/MLKEM/*` — the FIPS 203 specification over `Z/3329Z` with its NTT (`Spec/`, `Crypto/Lattice/*`), the module-LWE PKE, and IND-CCA security of ML-KEM-512 against quantum adversaries in the QROM, with a bound in the query counts, proved numbers, the correctness error δ of the scheme (a defined quantity, which enters as `√δ` times the query count) and quantum module-LWE and extended module-LWE advantages of explicit reductions ([proof structure](CatCryptCore/Crypto/MLKEM/QROM.md)) |

## Refinement by weakest preconditions

[Refinement](CatCryptCore/Refinement/README.md) between programs of different languages is the
refinement weakest precondition of [refinement-wp](https://github.com/spitters/refinement-wp).

A quantum channel has a weakest precondition on observations of states, the functions from
positive semidefinite matrices to `ℝ≥0∞`, by
[precomposition](CatCryptCore/Refinement/RRelWRPQuantum.lean). One channel refines another along
the identity exactly when the two are equal
([`channelRefines_iff`](CatCryptCore/Refinement/RRelWRPQuantum.lean)), and refinements compose by
pasting ([`ChannelRefines.trans`](CatCryptCore/Refinement/RRelWRPQuantum.lean)). In the
[CatCrypt compiler](https://github.com/spitters/catcrypt-compiler), a pass of the quantum optimizer
that preserves channels is thereby a refinement in both directions. On expectations of effects,
refinement up to an error ε composes additively
([`ChannelRefinesUpTo.trans`](CatCryptCore/Refinement/RRelWRPQuantumUpTo.lean)), and two unitary
channels whose matrices differ by at most ε in operator norm, up to a global phase, refine each
other up to 2ε
([`unitaryChannel_refinesUpTo_of_norm_sub_smul_le`](CatCryptCore/Refinement/RRelWRPQuantumUpTo.lean)),
by the trace-norm bound
[`traceNorm_mul_mul_conjTranspose_sub_le`](CatCryptCore/ForMathlib/Matrix/TraceNormConj.lean).

## Separation logic for stateful programs

A monad with a weakest precondition on predicates of total states has a separation logic over the
heap propositions of [Iris-Lean](https://github.com/leanprover-community/iris-lean): the weakest
precondition is lifted to partial states and closed under frames, in the frame-quantified style of
Yang and O'Hearn, and the result satisfies the frame rule for every program
([`ownFWP_frame`](CatCryptCore/Crypto/Bridges/IrisBridge/OwnWP.lean)). This applies to `StateT`
over any such monad and to free monads of a polynomial functor through a handler
([instances](CatCryptCore/Crypto/Bridges/IrisBridge/OwnWPInstances.lean)).

For `SPComp` the construction gives [`slWP`](CatCryptCore/Crypto/Bridges/IrisBridge/SLWP.lean),
whose frame rule [`slWP_frame`](CatCryptCore/Crypto/Bridges/IrisBridge/SLWP.lean) holds for every
computation. It is of partial correctness: it constrains the outcomes in the support. Its total
variant excludes failure
([`slWPTotal_noFail`](CatCryptCore/Crypto/Bridges/IrisBridge/SLWP.lean)). The separating
refinement [`swrp`](CatCryptCore/Crypto/Bridges/IrisBridge/SepWRP.lean) composes with frames
([`swrp_frame`](CatCryptCore/Crypto/Bridges/IrisBridge/SepWRP.lean)). At return relations that do
not read the heap, closed separating refinement is refinement in the sense of
[refinement-wp](https://github.com/spitters/refinement-wp)
([`emp_entails_swrp_iff_refines`](CatCryptCore/Crypto/Bridges/IrisBridge/SepWRP.lean)), and at
persistent concretizations `swrp` entails `wrp`
([`swrp_entails_wrp`](CatCryptCore/Crypto/Bridges/IrisBridge/SepWRP.lean)).

## Time certificates

A concrete security theorem bounds the advantage of every adversary `A` by advantages of
explicit reductions `B A`; it says something about efficient adversaries only if `B A` runs in
time close to that of `A`. Every reduction and every simulator therefore carries a time
certificate, in the form of the cost judgment of EasyCrypt (Barbosa et al., CCS 2021):

- a costed form `B.timed`, a program in which each node also carries the cost of computing the
  next one;
- an erasure theorem `B.erase_timed`, checked by the kernel, stating that removing the costs
  gives `B`;
- a time theorem bounding the time of the costed form by the time of the costed adversary plus
  a constant; a simulator bounds each step by `a + b·Φ(s)` for a potential `Φ` on its state that
  each event `e` raises by at most `c·|e|`, so that its time is polynomial in the number of
  activations and in its import, the notion of polynomial time of universal composability
  (Canetti); a constant, `a + b·i` at activation `i` and `b·|e|` are instances.

The certificates rest on five results.

1. A cost translation proved sound once. `derive_timed` and `derive_reduction` translate a
   program into its costed form by a call-by-value translation: a function type `A → B` becomes
   `A → ℕ × B̂`, a closure carries the cost of its body, and an effect tree carries the cost of
   each step as a tick; an operation without a registered price is refused, never priced at
   zero. On the deep language `D`, whose cost model is that of the weak call-by-value λ-calculus
   L of Forster and Kunze (ITP 2019), reasonable for time (Forster, Kunze and Roth, POPL 2020),
   the same charges form a translation `Tm.dt` of terms, and one theorem relates it to `D`'s
   step count for every term of the fragment: the step count is at most the derived time plus
   an allowance fixed by the syntax, and erasing the costs gives the term's denotation
   ([`Tm.dt_timedSim`, `Tm.cost_le_dt`, `Tm.dt_erase`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Complexity/D/TranslateDt.lean);
   the cost reading of `D`'s trees is a morphism of trees,
   [`CTree.costTree_bind`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Complexity/D/Translate.lean)).
   A condition is charged the cost of the procedure that decides it, an instance method is a
   cost companion of its class argument, and a reduction valued in distributions is reflected
   into an oracle tree whose output distribution is the reduction's, checked by the kernel
   ([`DerivePMF`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Tactics/DerivePMF.lean)).
   The erasure theorem makes each certificate a statement about the named program, the
   property that calf (Niu, Sterling, Grodin and Harper, POPL 2022) obtains from its
   extensional phase.
2. One cost semantics for interaction trees. Sampling programs, oracle adversaries, oracle
   programs, quantum instruments and QROM circuits are free monads over polynomial functors
   with tick operations, and the time bound of each is the charge fold of PolyFun over its tree,
   for steps, binds and `AllRet`
   ([SPTree](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Core/SPTreeTimedFree.lean),
   [oracle adversaries](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/OracleAdversaryFree.lean),
   [oracle programs](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/Signatures/OracleProgTimedFree.lean),
   [quantum](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QTreeKindFree.lean)).
   At a sampling node the fold ranges over the support of the distribution: it is the charge
   fold of the program restricted along the inclusion of the sub-container of allowed answers
   ([`PFunctor.restrict`, `wpFold_chargeUnder_eq_restrict`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/ForMathlib/PFunctorRestrict.lean),
   [`SPTree.Timed.timeBound_iff_wpFold_charge_restrict`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Core/SPTreeTimedFree.lean)).
   Substitution and simulation of an oracle adversary are interpretations by handlers
   ([`toFreeM_subst`, `toFreeM_simulate`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/OracleAdversaryFreeBridge.lean)),
   so EasyCrypt's rule for a program run against oracle implementations, its own time plus its
   queries times the cost of one answer (Barbosa et al., CCS 2021), is the transfer of a charge
   bound along a handler
   ([`wpFold_chargeUnder_liftM_le`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/ForMathlib/PFunctorChargeVec.lean),
   [`OracleAdv.Timed.timeBound_simulate`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/OracleAdversaryTimed.lean)).
3. Composition of certificates by use counts. A certificate is a vector bound with one
   component for each resource of a program: its own ticks, each adversary, each oracle and each
   certified callee. Implementing a resource by a certified program composes the bounds as
   morphisms of the Diller–Nahm category of containers (Moss and von Glehn, LICS 2018): uses
   multiply, and the cost of a composite is `c₂ + n₂·c₁`
   ([`useBound_liftM`, `useBound_liftM_clocked`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Container/DNCert.lean),
   [`Clocked.toDN_comp`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Container/DillerNahm.lean)).
   The derivation tactics use a certified callee through its certificate instead of deriving
   it again at each call site
   ([certified callees](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Tactics/DeriveReduction.lean)).
4. Realization indexed by budgets. Realization against environments of bounded time is a
   relation indexed by budgets (the time of an activation, the number of activations, the time
   of the distinguisher and the import), and a context acts on budgets by a monotone affine map:
   if `X` realizes `Y` at the budget that a context assigns, the context applied to `X` realizes
   it applied to `Y`, sequentially and in parallel, classical and quantum
   ([`realizesTime_map`, `realizes_map_comp`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackCost.lean),
   [`realizes_par_timed`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCParallelTimed.lean),
   [`QRealizesQB.cascade_timed`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QPullbackCost.lean)).
   Potential certificates of simulators compose by the constructors of a simulator, the
   potentials adding and the import created between two composed simulators counted at every
   activation
   ([`PotentialBound`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCSimulatorCostPot.lean),
   [`Simulator.comp.timeBoundPot_timed`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCSimulatorCostPotComp.lean)),
   and a reduction of an environment through such a simulator stays within a budget whose
   import component bounds the simulator's work
   ([`MultiHybrid.toImportPullback`, `potCert_comp_runBound_import`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/UCPullbackCostPot.lean)).
5. Symbolic and concrete closing of bounds. `time_bound`, `derive_time_bound` and
   [`derive_time_rec`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Tactics/DeriveTimeRec.lean)
   close bounds that stay symbolic in the adversary's time and query counts, from registered
   costs and length bounds; PolyFun's `cost_bound` closes concrete programs over finite answer
   types; both prove the same charge-fold predicate.
   [`derive_simulator`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Tactics/DeriveSimulator.lean)
   and `derive_hybrid_time` assemble the certificate of a simulator from the bounds of its
   steps, and two ratchets keep the number of uncertified reductions and of hand-written costed
   forms from rising.

The conventions, the laws of the costed trees and the comparison with other cost analyses are
in the [guide](CatCryptCore/Crypto/ConcreteSecurity.md); the language `D` is described in its
[README](CatCryptCore/Complexity/D/README.md).

## Secure messaging

X3DH and PQXDH realize key-exchange functionalities behind simulators, the double ratchet and the triple
ratchet have concrete corruption and authenticity bounds in the construction of Alwen, Coretti and Dodis,
and their composition realizes a secure-messaging functionality. The Rust double ratchet, X3DH and PQXDH
are extracted by hax and related to the scheme records by hom records, and extracted operations that keep
keys in handle stores meet the handle contract. The
[Signal README](CatCryptCore/Crypto/Signal/README.md) states these results and the end-to-end theorem on
the extracted ratchet at the X25519 specification.

## Key schedules

A key schedule is a key-derivation graph in the sense of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok and Kohlweiss ([ePrint 2021/467](https://eprint.iacr.org/2021/467)): names with extract and expand parents and labels. The game, the hop chain and the simulator are generated from the graph, and TLS 1.3 is an instance.

For every adversary of the key-schedule game of TLS 1.3 at one resumption level, the advantage between the real game and the ideal game with the simulator is at most the sum of the modular hop games at explicit reductions, which is Theorem C.1 of that paper ([`tls_ks_modular`](CatCryptCore/Crypto/KeySchedule/TLS.lean)). For a handshake source with one dishonest representative per value, the advantage is at most the collision-search advantages of the hash, extract and expand functions at explicit collision finders, the source term, the hop terms of the nodes and of the output names, and the probability of a win at the early salt, which has the shape of Theorem 4.5 ([`tls_ks_t45`](CatCryptCore/Crypto/KeySchedule/TLS.lean)). When the output names are expanded names and the hop reductions ask at most `q` queries, the hop term of the outputs is a pre-image advantage of the expand functions at sampled targets plus a collision term of `q²` times the collision probability of the sampler ([`tls_ks_t45_out`](CatCryptCore/Crypto/KeySchedule/OutputTLS.lean)).

A protocol over a key schedule realizes the package of its output keys behind a simulator that runs the protocol, the adversary's interface and the components that are not output keys; the distance for an environment is the modular bound at the protocol's reduction ([`ks_realizes`](CatCryptCore/Crypto/KeySchedule/UC.lean)).

The names computable from a set of revealed names form a closure of the graph. Revealing a set and sampling a name computed from it is distinguished from the real game with advantage at least one minus the inverse of the size of the key space ([`leak_tight`](CatCryptCore/Crypto/KeySchedule/LeakTight.lean)).

## TLS 1.3 over the extracted Bertie handshake

The Rust implementation Bertie of the TLS 1.3 handshake and record layer is extracted to Lean ([`Extraction.lean`](CatCryptCore/Crypto/TLS/Bertie/Extraction.lean)). A hom record `BertieHom` relates the operations of the extracted code to the group, hash, key-derivation and signature operations of the TLS 1.3 model ([`Hom.lean`](CatCryptCore/Crypto/TLS/Bertie/Hom.lean)). For key operations of the extracted code under the provider contract of the extraction and an adversary over `q` connections, the probability that the extracted key operations followed by Bertie's record layer output `true` differs from the acceptance of the ideal key-schedule game followed by ideal record views by at most the number of scalar draws times the statistical distance of the coin map, the bound of Theorem 4.5 of [Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok and Kohlweiss](https://eprint.iacr.org/2021/467) at an explicit reduction, a term for keys read twice, and the PRG and AEAD advantages of explicit reductions at each connection ([`tls_bertie_e2e`](CatCryptCore/Crypto/TLS/Bertie/EndToEnd.lean)). At the specification dependencies of libcrux-specs (X25519, HKDF-SHA-256, AES-128-GCM) the coin term is at most `nd · 2^-126` and the term for keys read twice is `4 (n + 2q + 1)² / 2^256` ([`tls_bertie_e2e_spec_num`](CatCryptCore/Crypto/TLS/Bertie/EndToEnd.lean)).

The extracted key derivation reads keys by handle from a store. Under the [handle contract](CatCryptCore/Crypto/Signal/README.md#handle-contract), each whole message function of the handshake is the run of a program over the interface of the contract: `derive_finished_key` and `derive_aead_key_iv` depend on the store through the value under their handle only, and the expand queries of the key-derivation program have guards that hold when every SHA-256 output encodes a digest ([`HandleWhole.lean`](CatCryptCore/Crypto/TLS/Bertie/HandleWhole.lean)).

## Game language

`GameLang` is a first-order game language for the oracle calculus of CryptoVerif, SSProve packages with
imports and Squirrel protocols. A game denotes a program over a memory handler and an interaction tree,
every pass is proved sound against these semantics, and a sequence of passes proved by the checker
realizes its first game by its last within the sum of the bounds of its steps. Reductions by linking
carry time certificates. The [GameLang README](CatCryptCore/GameLang/README.md) states the passes, the
library of equivalences and the examples.

## CryptoVerif games

The semantic model of CryptoVerif games, with replicated oracles, events, collision and up-to-bad bounds
and the uniform choice of `find`, is in [`CryptoVerif/`](CatCryptCore/CryptoVerif/Game.lean) and
described in the
[GameLang README](CatCryptCore/GameLang/README.md#the-semantic-model-of-cryptoverif-games).

## Build

See [BUILDING.md](BUILDING.md) for building the library and the documentation.

## Dependencies

Pinned in `lakefile.lean` and `lake-manifest.json`; the toolchain is in `lean-toolchain`:

- [Mathlib](https://github.com/leanprover-community/mathlib4)
- [nominal-lean](https://github.com/spitters/nominal-lean) — the nominal-sets layer (`Nominal/`)

## Documentation

- **API reference:** [doc-gen4](https://spitters.github.io/CatCrypt-core/)
- **Blueprint:** [hosted blueprint](https://spitters.github.io/CatCrypt-core/blueprint/) and its
  [dependency graph](https://spitters.github.io/CatCrypt-core/blueprint/dep_graph_document.html) (leanblueprint; sources in
  [`blueprint/src/`](blueprint/src/)). It states the foundation layers and every worked
  scheme in `CatCryptCore/Examples/`, each statement linked to its Lean declaration in
  the API reference.
- **The Joy of Cryptography:** [JoyOfCrypto.md](JoyOfCrypto.md) maps the chapters of
  Rosulek's textbook to the worked schemes in `CatCryptCore/Examples/`.
- **Graded weakest preconditions:** [CatCryptCore/XDijkstra/README.md](CatCryptCore/XDijkstra/README.md)
  relates the kernel to `Std.Do` and `mvcgen`;
  [`Demo.lean`](CatCryptCore/XDijkstra/Demo.lean) is the tutorial.
- **Proof automation:** [CatCryptCore/Tactics/README.md](CatCryptCore/Tactics/README.md)
  documents `catcrypt_auto` and `catcrypt_auto?`, their goal shapes and arms, and how a
  library registers shapes and arms for its own goals, with the VCVio registrations as
  the worked example.
- **Design and influences:** [DESIGN.md](DESIGN.md) ·
  **Changelog:** [CHANGELOG.md](CHANGELOG.md) ·
  **Contributing:** [CONTRIBUTING.md](CONTRIBUTING.md)

To build the manual, the API reference or the blueprint locally, see [BUILDING.md](BUILDING.md).

## Relation to SSProve

The program logic, package algebra, and the `ssprove_*` tactic family port
the design of [SSProve](https://github.com/SSProve/ssprove), the Coq/Rocq
framework for modular cryptographic proofs:

> P. G. Haselwarter, E. Rivas, A. Van Muylder, T. Winterhalter, C. Abate,
> N. Sidorenco, C. Hriţcu, K. Maillard, B. Spitters.
> *SSProve: A Foundational Framework for Modular Cryptographic Proofs in Coq.*
> ACM Transactions on Programming Languages and Systems 45(3), 2023.
> [doi:10.1145/3594735](https://doi.org/10.1145/3594735)

## Related projects

- [hax-lean](https://github.com/spitters/hax-lean) — a partially verified version
  of [hax](https://github.com/hacspec/hax), a tool for high-assurance translation of
  a large subset of Rust into formal languages.

## Citing

See `CITATION.cff`. The accompanying paper:

> B. Spitters. *CatCrypt: From Rust to Cryptographic Security in Lean.*
> Cryptology ePrint Archive, Paper 2026/604.
> <https://eprint.iacr.org/2026/604.pdf>

## License

MIT. See `LICENSE`.

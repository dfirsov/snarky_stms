# Guide to the EasyCrypt proofs

The [theorem index](README.md#paper-theorems-in-easycrypt) links the five
paper results to their public EasyCrypt declarations. The tables below locate
the underlying games and reductions. Paper references use the manuscript’s
LaTeX labels.

## Component games and modular reductions

| File | Paper | Contents |
|------|-------|----------|
| [MultiSig.eca](proof/MultiSig.eca) | [sec:preliminaries-overview], [sec:ms-component] | projected MS syntax; Game MS with SIG-CORR, AGG-CORR, AVK-CORR, BATCH, INDV-UF, PROJ-UF, AGG-UF, PROJ-UNIQUE, PROJ-PRED |
| [HashScheme.eca](proof/HashScheme.eca) | [sec:hashing-schemes] | keyed hashing scheme; collision resistance |
| [VectorCommitment.eca](proof/VectorCommitment.eca) | [app:primitive-details] (VC) | abstract static VC; correctness, position binding; perfect correctness gives zero correctness advantage (`corr_perfect`) |
| [ProofSystem.eca](proof/ProofSystem.eca) | [sec:proof-system-syntax] | relation schemes, proof systems; completeness; straight-line extraction from the H_PS trace |
| [STMSDef.eca](proof/STMSDef.eca) | [sec:stms-model], [app:stms-model-details] | generic STMS syntax; adaptive game with α-UF-CMA, β-AGG-CORR, AVK-CORR, AVK-CR |
| [STMSConstruction.eca](proof/STMSConstruction.eca) | [sec:stms-construction], [app:stms-construction-conventions], [sec:hashing-unpredictable-outputs], [sec:lottery-game] | `STMS[MS, Hash, VC, PS]`, relation `RS_STMS`, RandExt, UnGrind, commitment binding |
| [STMSAvk.eca](proof/STMSAvk.eca) | [thm:stms-modular-security] (i), (iv), [lem:akey-commitment] | AVK-CORR from VC correctness (`avk_corr`), zero under perfect VC correctness (`stms_modular_security_i`, [eq:stms-avk-corr-vc]); AVK-CR from VC binding (`stms_modular_security_iv`), using [lem:threshold-injective] (`threshold_injective`, in `proof/STMSConstruction.eca`); commitment binding from AVK-CR and from VC binding (`akey_commitment`, `akey_commitment_vc`) |
| [STMSUF.eca](proof/STMSUF.eca) | [thm:stms-modular-security] (iii) | α-UF-CMA from extraction, AVK-CR, VC binding, BATCH, AGG-UF, UnGrind (`stms_modular_security_iii`) |
| [STMSCorr.eca](proof/STMSCorr.eca) | [thm:stms-modular-security] (ii) | β-AGG-CORR from AVK-CR, hash randomness and the coverage tail under perfect VC correctness and PS completeness (`stms_modular_security_ii`, [eq:stms-modular-aggregate-correctness]); with VC-correctness and PS-completeness terms otherwise (`stms_aggcorr`) |
| [STMSCorrBudget.eca](proof/STMSCorrBudget.eca) | correctness-budget normalization | Passive real-experiment KGen counting, universal budget wrapper, probability-preserving transfer, and `stms_modular_security_ii_real_budget` with unchanged constants |
| [STMSCorrAbort.eca](proof/STMSCorrAbort.eca) | correctness game adaptation | Absorbing failed-check game, public-interface adapter, its composition with budget normalization, and forwarded-call bounds; uses the formal SIGN domain check |
| [STMSPaperGames.eca](proof/STMSPaperGames.eca) | paper-game fidelity | Paper SIGN exposure, exact aggregate/AVK correctness transfers, UF containment with the paper's `mdom` check, UnGrind abort transfer, budget composition, and forwarded-call bounds |
| [MSPaperGames.eca](proof/MSPaperGames.eca) | paper-game fidelity | Abort-to-continuation transfers for aggregate/individual/projection UF, projection prediction, and projection uniqueness |
| [Consistency.ec](proof/Consistency.ec) | — | models of all global axioms, every axiom proved: `LotteryBounds` and `SchnorrMS` separately, and `SchnorrSTMSFinal` (the combined Schnorr STMS chain), in which `combined_end_to_end` also discharges every premise of the final theorem |

## Hashing, lottery games, and counting

| File | Paper | Contents |
|------|-------|----------|
| [HashRandRO.eca](proof/HashRandRO.eca) | [thm:ro-hash-unpredictable-outputs], [sec:stms-lottery-lemmas] | the component oracle split into the lottery oracle H and the family Ω; RandExt (with the algorithms as oracles, `RandExtA`) from PROJ-PRED when `Hash.Eval(hk, z) = H(<hk, z>)` (`ro_hash_unpredictable_outputs`); part (ii) composed with it (`stms_aggcorr_ro_perfect`, `stms_aggcorr_ro`) |
| [HashRandBudget.eca](proof/HashRandBudget.eca) | [thm:ro-hash-unpredictable-outputs] | `ro_hash_unpredictable_outputs_real_budget` applies the bound from a distinct-query cap in the real RandExt game |
| [LotteryFixSelector.eca](proof/LotteryFixSelector.eca) | [def:com-fixing], [thm:lottery-ro-fixing] | deterministic paper-prefix experiment and conditional transfer to every paper selector. `LotteryBounds.lottery_ro_fixing_paper_prefix` applies it to the lottery bound |
| [LotteryRO.eca](proof/LotteryRO.eca) | [def:com-fixing], [lem:fixing-from-binding] | Game Fix with a resumable adversary; the binding adversary C that replays from a saved declaration; fixing from binding (`fixing_from_binding`) |
| [Chernoff.ec](proof/Chernoff.ec) | [eq:stms-honest-coverage-tail] | the lower Chernoff tail of the binomial (`binomial_lower_tail`) and the independence, per-index probability and product bounds for independent uniform rows; `STMSCorr.coverage_tail` is proved from them |
| [LotteryCount.ec](proof/LotteryCount.ec) | [eq:public-cumulative-lottery] | the counting game: an adversary adaptively places capped binomial lottery queries; total win probability `<= Q · bt(n, φ(α), t)` (`public_cumulative_lottery`) |
| [LotteryOracleBounds.eca](proof/LotteryOracleBounds.eca) | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Sampled four-term bounds with generic oracle-dependent commitments, MS membership and signature projection. The query and position budgets are measured on the public source game. |
| [LotteryPaperSource.eca](proof/LotteryPaperSource.eca) · [LotteryPaperBounds.eca](proof/LotteryPaperBounds.eca) | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Both bounds for aborting UnGrind and ProjPred. The source budgets count declared positions and distinct lottery queries through final verification. |
| [LotteryBounds.eca](proof/LotteryBounds.eca) | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Game UnGrind with a stoppable adversary run by `Drive`, equal to the step-machine game `UGS` (`ungrind_ugs_pr`), whose table of H holds exactly the lottery queries of Game UnGrind (`ungrind_ugs`); the fixing adversary B_fix, B_can, B_pp; hops G1 (fixing, `hop_fix`), G2 (canonicity, `hop_canon`), G3 (projection prediction, `hop_pred`: a guessed signer and lottery query, coupled step by step with Proj-Pred(B_pp)) and G4 (counting, `hop_count`, through the counting adversary of `LotteryCount.ec`); B_fix declares at most Q_lot contexts (`bfix_qdec`); `lottery_ro_fixing` and `lottery_ro_bounds` for Game UnGrind |
| [FixMath.ec](proof/FixMath.ec) | [lem:fixing-from-binding] | probability facts of that proof: a most likely opening exists, b² ≤ d, Jensen, Cauchy–Schwarz |

## Schnorr and group assumptions

| File | Paper | Contents |
|------|-------|----------|
| [SchnorrMS.eca](proof/SchnorrMS.eca) | [sec:schnorr-ms], [thm:schnorr-ms-security] (i), (ii), (viii) | the compact Schnorr-style MS on a prime-order cyclic group, with H_1, H_2 keyed hashes on one component oracle; perfect individual correctness and the honest projection `enc(H_1(m)^sk)` (`schnorr_sig_corr`, `schnorr_sig_proj`), perfect aggregate correctness (`schnorr_agg_corr`) and perfect batch soundness (`schnorr_batch`), for every oracle function. The computational parts (iii)–(vii) are in `SchnorrROM.eca` |
| [SchnorrROM.eca](proof/SchnorrROM.eca) | [thm:schnorr-ms-security] (iii)–(vii) | H_1, H_2 as a lazily sampled random oracle (`SRO`; H_1 uniform on G \ {1}, H_2 uniform on Z_q); Chaum–Pedersen uniqueness (`cp_unique`: a false statement has at most one accepting challenge); projection uniqueness `Adv^Proj-Unique <= (Q_chal + 2)/q` (`schnorr_proj_unique`); individual unforgeability under DDH, `Adv^Indv-UF <= (Q_chal + 1 + Q_sign (Q_chal + Q_sign))/q + Q_gen (Adv^DDH + (Q_chal + 2)/q)` (`schnorr_indv_uf`); projection unforgeability `Adv^Proj-UF <= Adv^Indv-UF(A) + Adv^Proj-Unique(C_uniq)` ([lem:ms-projection-security] (i), `schnorr_proj_uf_red`) and with both bounds substituted (`schnorr_proj_uf`); aggregate unforgeability with the bound of (iii), via a reduction to Indv-UF that selects the constituent and PROM's `RO_LRO` (`schnorr_agg_uf_red`, `schnorr_agg_uf`); projection unpredictability under DDH, `Adv^Proj-Pred <= Q_sign (Q_chal + Q_sign)/q + Q_gen (Adv^DDH + 3/q)` (`schnorr_proj_pred`) |
| [SchnorrPaperGames.eca](proof/SchnorrPaperGames.eca) | paper-game fidelity | Exact abort-to-continuation transfer for the existing Schnorr canonicity game |
| [DDHGapAveraging.ec](proof/DDHGapAveraging.ec) | generated-group lifting arithmetic | Signed-gap expectation bounds and the square-root binding term; the connection to uniform generated-group executions is described in COMPOSITION.md |
| [SchnorrCanon.eca](proof/SchnorrCanon.eca) | [lem:ms-projection-canonicity] (ii) | Schnorr canonicity for lists of adversarial keys, bound `(Q_chal + k)/q`; equivalence with an oracle-only finalizer |
| [SchnorrOracle.eca](proof/SchnorrOracle.eca) | composition support | Whole-experiment finite eager/lazy oracle equivalence; aggregate-unforgeability, projection-prediction, and canonicity bounds for `Fixed` |

## STMS execution model

| File | Paper | Contents |
|------|-------|----------|
| [Resumable.ec](proof/Resumable.ec) | composition support | Explicit-state bounded execution, exact snapshots, ordinary/resumable execution equivalence, and termination including resumed execution |
| [STMSMachines.eca](proof/STMSMachines.eca) | composition support | Typed ordinary runners for explicit-state adversary, PS, and extractor models; `MachineBlot` instantiation and termination lemmas; the `Blot`/`Drive` equivalence is proved for Schnorr in `SchnorrSTMSExecution` |
| [STMSMachineBridge.eca](proof/STMSMachineBridge.eca) | composition support | Concrete nested scheduler, kernel refinements and rewindability; lottery-reduction oracle forwarding; full Schnorr execution equivalence proved in SchnorrSTMSExecution |
| [STMSMachineSigning.eca](proof/STMSMachineSigning.eca) | composition support | Signing-slot and complete signing-row refinements, with registry and trace preservation |
| [STMSMachineRelation.eca](proof/STMSMachineRelation.eca) | composition support | Complete raw-oracle relation-evaluation refinement |
| [STMSMachineTermination.eca](proof/STMSMachineTermination.eca) | composition support | Inactive driver phases halt; signing-row and relation-evaluation termination |
| [STMSMachineScheduler.eca](proof/STMSMachineScheduler.eca) | composition support | Phase/rank progress and all-memory termination of scheduler `advance`, `init`, and `next` |
| [STMSMachineRun.eca](proof/STMSMachineRun.eca) | composition support | Global progress across scheduler suspensions and responses |
| [STMSMachineDriver.eca](proof/STMSMachineDriver.eca) | composition support | Driver progress and losslessness, including the weight handshake and finalizer |
| [STMSMachineFixing.eca](proof/STMSMachineFixing.eca) | composition support | All-memory termination of the actual fixing-game loop, supplying the scheduler's `As_ll` premise |
| [STMSMachineExecution.eca](proof/STMSMachineExecution.eca) | composition support | Exact extractor-kernel execution equivalence with the scheduler's raw-query/resumption helpers, including traces and fuel exhaustion |
| [STMSMachineExtractor.eca](proof/STMSMachineExtractor.eca) | composition support | Extractor phases through actual scheduler control steps, setup-to-adversary initialization, extraction result decoding, and emitted requests/output |
| [STMSMachineWeights.eca](proof/STMSMachineWeights.eca) | composition support | Weight-selection queries, complete kernel execution, weight validation, adversary/registry state correspondence, and emitted weights |
| [STMSMachineSetup.eca](proof/STMSMachineSetup.eca) | composition support | Original `MachineBlot.setw` equivalent to initialized scheduler setup and weight selection with one adversary initialization |
| [STMSMachineForge.eca](proof/STMSMachineForge.eca) | composition support | Forge-stage key-generation and corruption requests through actual scheduler control steps, including registry and continuation frames |
| [STMSMachineSigningFixed.eca](proof/STMSMachineSigningFixed.eca) | composition support | Signing-row refinement with a shared fixed oracle, including continuation frames and concrete Schnorr applicability |
| [STMSMachineForgeStep.eca](proof/STMSMachineForgeStep.eca) | composition support | All adversary request types, complete forge kernel loop, initialization, and equivalence with the ordinary runner |
| [STMSMachineFinalize.eca](proof/STMSMachineFinalize.eca) | composition support | Actual forge/verification exits and extraction from the existing initialized snapshot |

## End-to-end Schnorr composition

| File | Paper | Contents |
|------|-------|----------|
| [SchnorrSTMSVerify.eca](proof/SchnorrSTMSVerify.eca) | composition support | Concrete verification, relation queries, extraction, and final submission |
| [SchnorrSTMSCompose.eca](proof/SchnorrSTMSCompose.eca) | composition support | Original `MachineBlot.forge` equivalent to the complete phase runner |
| [SchnorrSTMSUnGrind.eca](proof/SchnorrSTMSUnGrind.eca) | composition support | Complete original UnGrind game equivalent to the proof-only phase adapter; full Drive bridge proved in SchnorrSTMSExecution |
| [SchnorrSTMSTermination.eca](proof/SchnorrSTMSTermination.eca) | composition support | Concrete Schnorr fixing-loop termination from kernel and key-sampling losslessness |
| [SchnorrSTMSBatch.eca](proof/SchnorrSTMSBatch.eca) | composition support | Exact pending outputs, batched output invariant, request servicing, and `Drive.forge` refinement to the batched runner |
| [SchnorrSTMSFlat.eca](proof/SchnorrSTMSFlat.eca) | composition support | Asynchronous proof flattening batched scheduler loops into individual steps, preserving request order and final output |
| [SchnorrSTMSRotation.eca](proof/SchnorrSTMSRotation.eca) | composition support | Loop rotation placing request servicing after each individual step, proved equivalent to the actual batched runner |
| [SchnorrSTMSMicro.eca](proof/SchnorrSTMSMicro.eca) | composition support | Raw, generation, and corruption phase handlers equivalent to individual scheduler steps, including suspended responses and exact transition-budget consumption |
| [SchnorrSTMSMicroSign.eca](proof/SchnorrSTMSMicroSign.eca) | composition support | Complete signing request refinement to scheduler steps, including rejected requests, all row slots, trace preservation, and signing entry/exit |
| [SchnorrSTMSMicroForge.eca](proof/SchnorrSTMSMicroForge.eca) | composition support | Complete adversary phase through scheduler steps, preserving registry/oracle state and consuming one adversary transition per request |
| [SchnorrSTMSMicroRelation.eca](proof/SchnorrSTMSMicroRelation.eca) | composition support | Complete verification relation-evaluation request through scheduler steps, including the slot loop, suspended hashes, and return to the verification kernel |
| [SchnorrSTMSMicroVerify.eca](proof/SchnorrSTMSMicroVerify.eca) | composition support | Complete verification phase through scheduler steps, covering raw queries, setup, relation evaluation, and exact verification transition-budget consumption |
| [SchnorrSTMSMicroExtract.eca](proof/SchnorrSTMSMicroExtract.eca) | composition support | Extractor loops for setup and final extraction through scheduler steps, preserving state and exact extractor budget consumption |
| [SchnorrSTMSMicroCompose.eca](proof/SchnorrSTMSMicroCompose.eca) | composition support | Original MachineBlot forging equivalent to composed scheduler-step phases through verification and extraction |
| [SchnorrSTMSStateLoop.eca](proof/SchnorrSTMSStateLoop.eca) | composition support | State-based stopping loop equivalent to flat and batched scheduler execution, preserving decoded forgery output from pending states |
| [SchnorrSTMSMicroProgress.eca](proof/SchnorrSTMSMicroProgress.eca) | composition support | Signing-step frame and progress facts transported through checked refinements, for flattening structured phase loops |
| [SchnorrSTMSSigningLoop.eca](proof/SchnorrSTMSSigningLoop.eca) | composition support | Checked flattening of signing slots and the complete signing row, with asynchronous coupling by slot-index increments |
| [SchnorrSTMSSigningRequestLoop.eca](proof/SchnorrSTMSSigningRequestLoop.eca) | composition support | Every adversary request equivalent to a flat step loop ending on return to the adversary kernel, including exact budget consumption |
| [SchnorrSTMSForgeLoop.eca](proof/SchnorrSTMSForgeLoop.eca) | composition support | Complete adversary phase equivalent to one flat scheduler-step loop, grouped by exact adversary transition-budget decrements |
| [SchnorrSTMSRelationLoop.eca](proof/SchnorrSTMSRelationLoop.eca) | composition support | Relation-slot loop equivalent to individual scheduler steps, grouped by completed slot indices |
| [SchnorrSTMSRelationRequestLoop.eca](proof/SchnorrSTMSRelationRequestLoop.eca) | composition support | Complete relation evaluation equivalent to a flat scheduler loop returning to the verifier kernel |
| [SchnorrSTMSVerificationRequestLoop.eca](proof/SchnorrSTMSVerificationRequestLoop.eca) | composition support | Every verifier request equivalent to a flat scheduler loop with exact transition-budget consumption |
| [SchnorrSTMSVerificationLoop.eca](proof/SchnorrSTMSVerificationLoop.eca) | composition support | Complete verifier phase equivalent to one flat scheduler-step loop, grouped by verifier budget decrements |
| [SchnorrSTMSExtractorLoop.eca](proof/SchnorrSTMSExtractorLoop.eca) | composition support | Final extractor phase equivalent to one flat scheduler-step loop |
| [SchnorrSTMSPhaseExit.eca](proof/SchnorrSTMSPhaseExit.eca) | composition support | Checked terminal states and final-output initialization at each forging-phase boundary |
| [SchnorrSTMSPhaseState.eca](proof/SchnorrSTMSPhaseState.eca) | composition support | Flat phase bodies and complete final extraction equivalent to the scheduler stopping loop |
| [SchnorrSTMSPhaseJoin.eca](proof/SchnorrSTMSPhaseJoin.eca) | composition support | All forging phases joined into the scheduler stopping loop, preserving the final submission |
| [SchnorrSTMSStateForge.eca](proof/SchnorrSTMSStateForge.eca) | composition support | Original Schnorr forging execution equivalent to the resumed flat scheduler, preserving the submission and trace |
| [SchnorrSTMSSetupLoops.eca](proof/SchnorrSTMSSetupLoops.eca) | composition support | Setup extractor loop flattened and weight-selection scheduler progress checked |
| [SchnorrSTMSWeightsLoop.eca](proof/SchnorrSTMSWeightsLoop.eca) | composition support | Complete weight-selection phase equivalent to a flat scheduler loop with exact transition-budget consumption |
| [SchnorrSTMSSetupState.eca](proof/SchnorrSTMSSetupState.eca) | composition support | Setup phase transitions and weight-selection continuation connected to the scheduler stopping loop |
| [SchnorrSTMSSetupJoin.eca](proof/SchnorrSTMSSetupJoin.eca) | composition support | Complete scheduled setup equivalent to initialization followed by the flat scheduler, ending at weight output |
| [SchnorrSTMSSetupSafety.eca](proof/SchnorrSTMSSetupSafety.eca) | composition support | Setup execution preserves its phase states and exposes only raw hash requests before weight output |
| [SchnorrSTMSDriveRotation.eca](proof/SchnorrSTMSDriveRotation.eca) | composition support | Driver setup-loop transition moved to its end by checked loop reordering |
| [SchnorrSTMSDriveSetup.eca](proof/SchnorrSTMSDriveSetup.eca) | composition support | Driver setup requests matched to scheduler batches, with its weight transition delayed to the end |
| [SchnorrSTMSSetupBatches.eca](proof/SchnorrSTMSSetupBatches.eca) | composition support | Driver setup batches and ordinary scheduled setup agree through the weight-output boundary |
| [SchnorrSTMSDriveModel.eca](proof/SchnorrSTMSDriveModel.eca) | composition support | Actual driver setup equivalent to scheduled setup followed by the eager driver transition |
| [SchnorrSTMSPrefetch.eca](proof/SchnorrSTMSPrefetch.eca) | composition support | Original forging execution equivalent to explicit resume/prefetch followed by the batched forging loop |
| [SchnorrSTMSGameAdapters.eca](proof/SchnorrSTMSGameAdapters.eca) | composition support | Whole-game equivalences exposing the same prefetch boundary on the original and driver sides |
| [SchnorrSTMSEagerBoundary.eca](proof/SchnorrSTMSEagerBoundary.eca) | composition support | Eager prefetch commutes with weight installation; whole games on both sides of the boundary are equivalent |
| [SchnorrSTMSExecution.eca](proof/SchnorrSTMSExecution.eca) | composition support | Exact success-probability equality between the original Schnorr MachineBlot game and the scheduler-driven game |
| [SchnorrSTMSModular.eca](proof/SchnorrSTMSModular.eca) | composition support | Concrete modular security inequality with the checked driver game, derived runner termination, and zero Schnorr batch error |
| [SchnorrSTMSRegistryBound.eca](proof/SchnorrSTMSRegistryBound.eca) | composition support | Driven UnGrind registry size bounded by the configured maximum through checked weight validation |
| [SchnorrSTMSBudget.eca](proof/SchnorrSTMSBudget.eca) | composition support | Local kernel caps preserved through scheduler execution, with a bounded decreasing potential |
| [SchnorrSTMSQueryBound.eca](proof/SchnorrSTMSQueryBound.eca) | composition support | Complete driven lottery-game query count derived from local kernel caps, including the finalizer |
| [SchnorrSTMSLottery.eca](proof/SchnorrSTMSLottery.eca) | composition support | Concrete lottery-security theorem with execution, query, registry, and termination premises discharged |
| [SchnorrSTMSComposed.eca](proof/SchnorrSTMSComposed.eca) | composition support | Checked STMS security inequality composed with the concrete lottery reduction |
| [SchnorrSTMSCanonicalSize.eca](proof/SchnorrSTMSCanonicalSize.eca) | composition support | Canonicity reduction output list bounded by the lottery threshold |
| [SchnorrSTMSPredictionKeys.eca](proof/SchnorrSTMSPredictionKeys.eca) | composition support | Prediction reduction generates at most one game-oracle key |
| [SchnorrSTMSPredictionSigning.eca](proof/SchnorrSTMSPredictionSigning.eca) | composition support | Prediction signing-query count derived from local kernel caps |
| [SchnorrSTMSComponentCounts.eca](proof/SchnorrSTMSComponentCounts.eca) | composition support | Output, signing, and key counts in the exact adapters used by the Schnorr bounds |
| [SchnorrSTMSCoreBudget.eca](proof/SchnorrSTMSCoreBudget.eca) | composition support | Budget preservation and strict progress through lottery reduction cores |
| [SchnorrSTMSCoreTermination.eca](proof/SchnorrSTMSCoreTermination.eca) | composition support | Total core initialization and progress from local losslessness |
| [SchnorrSTMSAggregateCounts.eca](proof/SchnorrSTMSAggregateCounts.eca) | composition support | Aggregate reduction signing and generated-key counts in the exact Schnorr adapter |
| [SchnorrSTMSChallengePrimitives.eca](proof/SchnorrSTMSChallengePrimitives.eca) | composition support | Local query costs for concrete counted Schnorr oracle adapters |
| [SchnorrSTMSRelationSize.eca](proof/SchnorrSTMSRelationSize.eca) | composition support | Reachable scheduler relation verification lists bounded by the threshold |
| [SchnorrSTMSStrictSteps.eca](proof/SchnorrSTMSStrictSteps.eca) | composition support | Strict progress of internal scheduler steps |
| [SchnorrSTMSSchedulerQueries.eca](proof/SchnorrSTMSSchedulerQueries.eca) | composition support | Concrete challenge costs of scheduler operations |
| [SchnorrSTMSSchedulerCredit.eca](proof/SchnorrSTMSSchedulerCredit.eca) | composition support | Whole-scheduler challenge accounting by decreasing potential |
| [SchnorrSTMSCanonicalQueries.eca](proof/SchnorrSTMSCanonicalQueries.eca) | composition support | Complete canonicity adapter challenge count |
| [SchnorrSTMSAggregateQueryPrimitives.eca](proof/SchnorrSTMSAggregateQueryPrimitives.eca) | composition support | Local aggregate-reduction challenge costs including both relation checks |
| [SchnorrSTMSAggregateQueries.eca](proof/SchnorrSTMSAggregateQueries.eca) | composition support | Complete aggregate adapter challenge count |
| [SchnorrSTMSPredictionQueries.eca](proof/SchnorrSTMSPredictionQueries.eca) | composition support | Complete prediction adapter challenge count |
| [SchnorrSTMSAggregateTermination.eca](proof/SchnorrSTMSAggregateTermination.eca) | composition support | Aggregate adapter losslessness from local kernel contracts |
| [SchnorrSTMSPredictionTermination.eca](proof/SchnorrSTMSPredictionTermination.eca) | composition support | Prediction adapter losslessness from bounded progress |
| [SchnorrSTMSEndToEnd.eca](proof/SchnorrSTMSEndToEnd.eca) | composition support | Original STMS game bounded by instantiated Schnorr DDH terms and lottery security |
| [SchnorrSTMSBinding.eca](proof/SchnorrSTMSBinding.eca) | composition support | Direct registry-commitment collision reduction to VC binding |
| [SchnorrSTMSFinal.eca](proof/SchnorrSTMSFinal.eca) | composition support | Final end-to-end PS, VC, DDH and lottery bound |
| [SchnorrSTMS.eca](proof/SchnorrSTMS.eca) | concrete instantiation | Schnorr STMS types and oracle adapter; deterministic algorithms, projections, trace separation, termination, statelessness, and zero batch error |
| [SchnorrSTMSGames.eca](proof/SchnorrSTMSGames.eca) | concrete component security | Whole STMS aggregate, prediction, and canonicity games connected to product-oracle security bounds under their explicit query/output-count premises |
| [SchnorrProduct.eca](proof/SchnorrProduct.eca) | composition support | Independent auxiliary-oracle product; whole-experiment equivalence and concrete aggregate, prediction, and canonicity bounds |

The final sampled-group corollary is
[`sampled_schnorr_paper_end_to_end`](proof/SchnorrSTMSGeneratedFinal.eca#L28).
Its [composition proof](COMPOSITION.md) gives the bound and the assumptions
on the group sampler and program budgets.

## Modeling decisions

The modular construction uses a topic signature for lottery eligibility
and a full-message signature for the body. The registry commits
to verification keys and thresholds. Positions are one-based. The proofs
treat the security parameters and budgets as explicit constants.
[Construction](proof/STMSConstruction.eca) · [Hypotheses](HYPOTHESES.md)

The component games include both operator-based and oracle-aware interfaces.
In the oracle-aware modular theorem, VC setup, commitment, opening and
verification may use the shared oracle. Randomized auxiliary data and openings
are compatible with a deterministic commitment value. The paper-facing
games implement the paper’s failed-check conventions.
[Oracle-aware construction](proof/STMSOracleVCScheme.eca) · [Game correspondence](EASYCRYPT_PAPER_STATEMENTS.md)

The lottery binding reduction saves the adversary’s state at a declaration and
restores it for replay. The hash and lottery games give the adversary access
to the public algorithms through their oracle interfaces.
[Lottery bounds](proof/LotteryPaperBounds.eca) · [Hash games](proof/HashOracleGames.eca)

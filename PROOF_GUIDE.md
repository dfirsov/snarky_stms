# Guide to the EasyCrypt proofs

The [theorem index](README.md#paper-theorems-in-easycrypt) lists the
EasyCrypt lemma that states each paper result. This guide describes the games and assumptions of those
lemmas and links to selected proofs of resource bounds. The file inventory
covers every EasyCrypt source under `proof/`. Paper references use the
manuscript’s LaTeX labels.

The development also contains earlier formulations of the same theorems,
for example over a fixed group or with games that continue after a failed
check. They are used internally and are listed under
[Earlier formulations](#earlier-formulations). The statements that
correspond to the paper are the ones in the theorem index.

## Paper theorems

### `thm:stms-modular-security`

| Part | Lemma | Notes |
|------|-------|-------|
| (i) | [`stms_modular_avk_correctness`](proof/STMSOracleVCScheme.eca#L193) | AVK-Corr is zero if VC setup yields valid parameters and commitment to each admissible vector returns its prescribed value with probability one. [VC premises](proof/STMSOracleVCScheme.eca#L180) |
| (ii) | [`stms_modular_aggregate_correctness`](proof/STMSOracleVCModularCorrectness.eca#L137) | AVK-CR, `Q_gen·\|2·Pr[RandExt]−1\|` and `exp(−η·n)`. The generation bound and perfect PS completeness are premises stating that two auxiliary games have success probability zero. |
| (iii) | [`stms_modular_unforgeability`](proof/STMSOracleVCLottery.eca#L1154) | All six component terms with the paper’s coefficients. The extractor also receives the H_PS trace. |
| (iv) | [`stms_modular_avk_collision_resistance`](proof/STMSOracleVCScheme.eca#L250) | AVK-CR from VC binding. In [`PaperAvkCR`](proof/STMSPaperSecurity.eca#L22) the adversary receives the public parameters and the random oracle, without the other STMS game oracles. |

The VC, MS membership and projection may query the shared random oracle.
The component hypotheses are the `declare axiom`s of the enclosing sections:
deterministic and stateless component procedures, the correctness contracts
of the components on admissible inputs, losslessness, and termination of the
adversary on lossless oracles. Source games: [STMSOracleVCPaper.eca](proof/STMSOracleVCPaper.eca),
[STMSPaperSecurity.eca](proof/STMSPaperSecurity.eca).

**Selected resource lemmas**

- [`modular_iv_direct_calls`](proof/STMSOracleVCBindingCosts.eca#L93): calls made by the (iv) reduction and its binding challenger.
- Part (ii) bounds the reveals, challenges, reference signatures and hash evaluations of the RandExt reduction. [`coverage_randext_calls`](proof/STMSOracleVCCoverageCosts.eca#L118) · [`coverage_terminal_reduction`](proof/STMSOracleVCCoverageCosts.eca#L269)
- The RandExt and collision reductions each call the adversary’s weight-selection procedure once and its output procedure at most once. [`randext_single_run`](proof/STMSOracleVCCoverageCosts.eca#L311) · [`collision_single_run`](proof/STMSOracleVCCoverageCosts.eca#L322)
- [`forgery_handle_calls`](proof/STMSOracleVCHandleCosts.eca#L88): handle calls of the aggregate-UF reduction of (iii).
- The batch accounting counts coefficient-oracle inputs seen before the batch test, then adds only new inputs seen during the test. [`logged_input`](proof/STMSOracleVCBatchBudget.eca#L51) · [`total_distinct`](proof/STMSOracleVCBatchBudget.eca#L58)
- A distinct-query cap on the recorded modular lottery game transfers to the recorded native lottery game. [`native_query_budget`](proof/STMSOracleVCLotteryQueries.eca#L213)

[STMSOracleVCRepresentedComposition.eca](proof/STMSOracleVCRepresentedComposition.eca)
substitutes the four-term lottery bound into (iii). It assumes that the
lottery reduction of (iii) has a rewindable implementation of its two phases.

### `thm:ro-hash-unpredictable-outputs`

| Lemma | Notes |
|-------|-------|
| [`ro_hash_randomness_from_projection_unpredictability`](proof/HashOracleSecurity.eca#L50) | `\|2·Pr[RandExt]−1\| ≤ Q_lot·Pr[ProjPred]`. The real RandExt budget counts distinct lottery-hash queries and excludes internal challenge evaluations. [HashOracleGames.eca](proof/HashOracleGames.eca). |

MS membership and projection are public procedures that may query the
auxiliary oracle. Hypothesis (a) has two parts. For a fixed key, message and
projection, defined encodings at distinct indices are distinct (`inner_distinct`).
Decoding any defined encoding recovers the projection (`decodes`).
[Distinct indices](proof/HashRandKeyed.eca#L187) · [Decoder premise](proof/HashOracleSecurity.eca#L20)

The STMS instantiation discharges `inner_distinct` using the construction
axiom `enc_lot_distinct` and assumes decoder recovery as `dec_enc`.
[STMS instantiation](proof/HashRandRO.eca#L40) · [Decoder assumption](proof/HashRandRO.eca#L213)

### `thm:lottery-ro-bounds` and `thm:lottery-ro-fixing`

| Theorem | Lemma | Notes |
|---------|-------|-------|
| `thm:lottery-ro-bounds` | [`lottery_ungrindability_from_binding`](proof/LotteryPaperBounds.eca#L139) | `sqrt(Q_lot·Binding) + ProjCanon + N·Q_lot·ProjPred + Q_lot·Bin(n, φ(α)) tail`. |
| `thm:lottery-ro-fixing` | [`lottery_ungrindability_from_fixing`](proof/LotteryPaperBounds.eca#L80) | The first term is the formal Fix game for an arbitrary formal selector; see below. |

Both lemmas use the paper’s aborting UnGrind game ([LotteryPaperSource.eca](proof/LotteryPaperSource.eca)),
a generic deterministic commitment, and an auxiliary oracle drawn from an
arbitrary lossless law. The position bound and the bound on distinct lottery
queries, finalization included, are hoare premises on that game.

The adversary is a step machine: each step asks one query or returns its
output. Both lemmas require its state to be readable (`snapshot`). The binding
lemma also requires exact state restoration (`As_rew`) and termination of the
replay loop of its reduction (`replay_ll`).

**Fixing transcript.** In the formal Fix game ([LotteryCommitFix.eca](proof/LotteryCommitFix.eca))
the transcript records `Sample` and `Declare` queries. The selector receives
the non-lottery oracle, the commitment parameters, and the saved prefix,
which includes the adversary state at the declaration. The reduction samples
lottery values internally. In `def:com-fixing` the adversary is deterministic,
draws its randomness from `Coin` and `Sample`, and its prefix logs these calls
and its auxiliary-oracle queries. [`paper_fix_selector_transfer`](proof/LotteryCommitSelector.eca#L166)
and [`lottery_ro_fixing_paper_prefix`](proof/LotteryBounds.eca#L5165) relate the
two selector classes under two premises: the projected paper prefix has the
same joint law with the valid opening as the formal observation, and the
remaining history carries no further information about the opening. Both are
stated for the formulation in `LotteryBounds.eca`. The binding bound does not
use a selector.

Checked resource lemma: [`paper_prediction_query_counts`](proof/LotteryPredictionBudget.eca#L210).
The prediction reduction makes at most one Gen query and no more Sign queries
than the source issues Reveal requests, and its finalizer adds at most one
signing call.

### `thm:schnorr-ms-security`

| Part | Lemma | Notes |
|------|-------|-------|
| (i) | [`schnorr_individual_correctness`](proof/SchnorrPaperPerfect.eca#L59) | Zero Sig-Corr for every adversary. The honest projection is [`uniform_sig_proj`](proof/SchnorrGeneratedPerfect.eca). |
| (ii) | [`schnorr_aggregate_correctness`](proof/SchnorrPaperPerfect.eca#L236) | Zero Agg-Corr. Zero Avk-Corr is [`paper_avk_corr_zero`](proof/SchnorrPaperPerfect.eca#L221). |
| (iii) | [`schnorr_individual_unforgeability`](proof/SchnorrGeneratedSecurity.eca#L43) | DDH over the same sampled group. |
| (iv) | [`schnorr_projection_unforgeability`](proof/SchnorrOptionGames.eca#L274) | Gen returns an optional key, as in the paper. |
| (v) | [`schnorr_aggregate_unforgeability`](proof/SchnorrGeneratedAggregate.eca#L272) | Same bound as (iii). |
| (vi) | [`schnorr_projection_uniqueness`](proof/SchnorrGeneratedROM.eca#L234) | `(Q_chal + 2)/q`. The budget counts H₂ queries made before the finalizer ([`UniqueLimit`](proof/SchnorrGeneratedROM.eca#L205)). |
| (vii) | [`schnorr_projection_unpredictability`](proof/SchnorrGeneratedSecurity.eca#L108) | DDH over the same sampled group. |
| (viii) | [`schnorr_batch_soundness`](proof/SchnorrPaperPerfect.eca#L187) | Zero batch error. |

Setup samples the group description from `grpgen`, and the DDH experiments
sample from the same generator ([SchnorrGeneratedDDH.eca](proof/SchnorrGeneratedDDH.eca)).
H₁ and H₂ are one lazily sampled random oracle, `UniformRO`. The paper games
abort on a rejected signing query ([MSPaperGames.eca](proof/MSPaperGames.eca)).
Parts (iii), (v) and (vii) assume finite support of `grpgen` and a terminating
adversary. The budgets are hoare premises on the real paper session.

Part (iv) uses explicit reductions. The uniqueness reduction forwards
queries to the game oracles rather than signing with local keys. Checked
resource lemmas:

- [`projection_target_budgets`](proof/SchnorrProjectionBudget.eca#L124) and [`paper_projection_target_budgets`](proof/SchnorrProjectionSecurity.eca#L252): both targets stay within the source’s generation, signing and H₂ bounds.
- [`indv_calls_once`](proof/SchnorrProjectionBudget.eca#L190), [`unique_calls_once`](proof/SchnorrProjectionBudget.eca#L197): each reduction runs the adversary once.
- [`paper_projection_uf_to_ddh`](proof/SchnorrProjectionSecurity.eca#L195): (iv) composed with (iii) and (vi), from one budget on the original adversary.

### End-to-end Schnorr STMS corollary

[`sampled_schnorr_paper_end_to_end`](proof/SchnorrSTMSGeneratedFinal.eca#L28)
bounds the original paper UF game for the Schnorr instantiation with a
sampled group. It composes the earlier modular formulation
(`stms_modular_security_iii`, `stms_modular_security_iv`) with the lottery and
Schnorr bounds, for bounded programs with fixed per-phase budgets.

## Additional assumptions and scope

- **Adversary classes.** The lottery theorems quantify over step machines with readable state; the binding version also needs restorable state and a terminating replay. Several theorems assume that the adversary terminates on lossless oracles.
- **Finite domains.** The hash theorem assumes a finite lottery-oracle input type (`hin`) and leaves the auxiliary-oracle input type (`oin`) unrestricted. Schnorr parts (iii), (v) and (vii) assume finite support of `grpgen` at the fixed security parameter. [Oracle types](proof/HashRandKeyed.eca#L13)
- **Budgets.** Query bounds are stated as hoare triples or as zero-probability overflow events on the paper’s real game.
- **Resource clauses.** The theorem entries highlight selected checked query and invocation counts. Polynomial running time and some further resource bounds in the paper remain outside the mechanization.
- **Global axioms.** Outside sections, axioms constrain abstract parameters: sizes and bounds, properties of encodings and message domains, and group laws.
  - [Consistency.ec](proof/Consistency.ec) gives models for the global axioms reached through `LotteryBounds`, `SchnorrMS` and `SchnorrSTMSFinal`.
  - The axioms of [SchnorrGenerated.eca](proof/SchnorrGenerated.eca#L26) and [LotteryConditioned.eca](proof/LotteryConditioned.eca#L20) are not modelled there.

## Earlier formulations

| File | Lemmas | Difference from the paper-facing statement |
|------|--------|---------------------------------------------|
| [STMSAvk.eca](proof/STMSAvk.eca), [STMSCorr.eca](proof/STMSCorr.eca), [STMSUF.eca](proof/STMSUF.eca) | `stms_modular_security_i`–`iv` | Operator VC and games that continue after a failed check. Part (ii) states the RandExt term as `qgen·(2·Pr[RandExt]−1)`, without the absolute value. The end-to-end Schnorr corollary uses parts (iii) and (iv). |
| [HashRandRO.eca](proof/HashRandRO.eca), [HashRandKeyed.eca](proof/HashRandKeyed.eca) | `ro_hash_unpredictable_outputs` (line 2149), `ro_hash_unpredictable_outputs_real_budget` (line 2446) | Membership and projection are operators. [HashOracleSecurity.eca](proof/HashOracleSecurity.eca#L38) reuses the name `ro_hash_unpredictable_outputs` for its oracle-aware version. |
| [LotteryBounds.eca](proof/LotteryBounds.eca) | `lottery_ro_fixing`, `lottery_ro_bounds`, `lottery_ro_fixing_paper_prefix` | Fixed oracle and the non-aborting `LotUnGrind` game. |
| [SchnorrMS.eca](proof/SchnorrMS.eca), [SchnorrROM.eca](proof/SchnorrROM.eca) | `schnorr_sig_corr`, `schnorr_agg_corr`, `schnorr_batch`, `schnorr_proj_unique`, `schnorr_indv_uf`, `schnorr_proj_uf`, `schnorr_agg_uf`, `schnorr_proj_pred` | One fixed group, games that continue after a failed check, and budget hypotheses quantified over all oracles. The sampled-group DDH reductions use these fixed-group proofs. Individual correctness, aggregate correctness and batch soundness are proved directly for the sampled-group scheme. [Sampled-group proofs](proof/SchnorrGenerated.eca#L215) |

## Files

### Component games and modular reductions

| File | Paper | Contents |
|------|-------|----------|
| [MultiSig.eca](proof/MultiSig.eca) | [sec:preliminaries-overview], [sec:ms-component] | Projected MS syntax; Game MS with Sig-Corr, Agg-Corr, Avk-Corr, Batch, Indv-UF, Proj-UF, Agg-UF, Proj-Unique, Proj-Pred |
| [HashScheme.eca](proof/HashScheme.eca) | [sec:hashing-schemes] | Keyed hashing scheme; collision resistance |
| [VectorCommitment.eca](proof/VectorCommitment.eca) | [app:primitive-details] (VC) | Abstract static VC; correctness and position binding |
| [ProofSystem.eca](proof/ProofSystem.eca) | [sec:proof-system-syntax] | Relation schemes and proof systems; completeness; straight-line extraction from the H_PS trace |
| [STMSDef.eca](proof/STMSDef.eca) | [sec:stms-model], [app:stms-model-details] | Generic STMS syntax; game with α-UF-CMA, β-Agg-Corr, AVK-Corr, AVK-CR |
| [STMSConstruction.eca](proof/STMSConstruction.eca) | [sec:stms-construction], [sec:lottery-game] | `STMS[MS, Hash, VC, PS]`, relation `RS_STMS`, RandExt, UnGrind, commitment binding |
| [STMSAvk.eca](proof/STMSAvk.eca) | (i), (iv), [lem:akey-commitment] | Earlier formulation of (i) and (iv); commitment binding from AVK-CR (`akey_commitment`, `akey_commitment_vc`) |
| [STMSUF.eca](proof/STMSUF.eca) | (iii) | Earlier formulation of (iii) |
| [STMSCorr.eca](proof/STMSCorr.eca) | (ii), [eq:stms-honest-coverage-tail] | Earlier formulation of (ii); the coverage tail |
| [STMSCorrBudget.eca](proof/STMSCorrBudget.eca) | (ii) | Real-experiment key-generation counting for the earlier (ii) |
| [STMSCorrAbort.eca](proof/STMSCorrAbort.eca) | (ii) | Aborting correctness game and its adapter, for the earlier (ii) |
| [STMSPaperGames.eca](proof/STMSPaperGames.eca) | paper games | Paper Sign exposure, correctness transfers, UF containment, UnGrind abort transfer |
| [STMSPaperSecurity.eca](proof/STMSPaperSecurity.eca) | (i), (iv) | Paper source games for (i) and (iv), including `PaperAvkCR` |
| [STMSPaperUFKernel.eca](proof/STMSPaperUFKernel.eca) · [STMSPaperUFRun.eca](proof/STMSPaperUFRun.eca) | paper UF game | Public checks of the paper UF adapter compiled into the query machine of the end-to-end reductions, with the step budget preserved |
| [STMSMSTargets.eca](proof/STMSMSTargets.eca) | composition | Construction and MS games use separate MS challengers with related parameters and registries |
| [STMSLotteryTarget.eca](proof/STMSLotteryTarget.eca) | composition | Target reductions answer invalid UnGrind requests locally from public information |
| [STMSAggregateTermination.eca](proof/STMSAggregateTermination.eca) | composition | Termination of the aggregate reduction |
| [MSPaperGames.eca](proof/MSPaperGames.eca) | paper games | Aborting MS games and transfers to the continuing games |
| [MSPaperTargets.eca](proof/MSPaperTargets.eca) | paper games | Simulation of the continuing MS interface for reductions in aborting games |
| [Consistency.ec](proof/Consistency.ec) | — | Models of the global axioms of `LotteryBounds`, `SchnorrMS` and `SchnorrSTMSFinal`; `combined_end_to_end` discharges the premises of the earlier combined Schnorr corollary |

### Oracle-aware modular construction (paper-facing (i)–(iv))

| File | Contents |
|------|----------|
| [STMSOracleVC.eca](proof/STMSOracleVC.eca) | Oracle-aware VC: commitment value fixed by the oracle table; auxiliary data and openings may be randomized |
| [STMSOracleVCScheme.eca](proof/STMSOracleVCScheme.eca) | Signing and proof algorithms with an oracle-aware registry; parts (i) and (iv) |
| [STMSOracleVCPaper.eca](proof/STMSOracleVCPaper.eca) | Paper source games for the oracle-aware construction |
| [STMSOracleVCBinding.eca](proof/STMSOracleVCBinding.eca) · [STMSOracleVCBindingCosts.eca](proof/STMSOracleVCBindingCosts.eca) | VC-binding reduction and its call counts |
| [STMSOracleVCRegistry.eca](proof/STMSOracleVCRegistry.eca) | Registration collisions found by evaluating the public commitment |
| [STMSOracleVCCorrectness.eca](proof/STMSOracleVCCorrectness.eca) · [STMSOracleVCCompleteness.eca](proof/STMSOracleVCCompleteness.eca) · [STMSOracleVCCorrectnessLottery.eca](proof/STMSOracleVCCorrectnessLottery.eca) | Part (ii): correctness finalizer factored at the PS witness; PS completeness term; registration collisions separated before randomizing eligible rows |
| [STMSOracleVCCoverage.eca](proof/STMSOracleVCCoverage.eca) · [STMSOracleVCCoverageHybrid.eca](proof/STMSOracleVCCoverageHybrid.eca) · [STMSOracleVCGenerationRank.eca](proof/STMSOracleVCGenerationRank.eca) · [STMSOracleVCRankedScore.eca](proof/STMSOracleVCRankedScore.eca) · [STMSOracleVCEagerHistory.eca](proof/STMSOracleVCEagerHistory.eca) | Part (ii): terminal coverage and the hybrid replacing honest rows in generation order |
| [STMSOracleVCReservation.eca](proof/STMSOracleVCReservation.eca) · [STMSOracleVCReserved.eca](proof/STMSOracleVCReserved.eca) · [STMSOracleVCReservedRow.eca](proof/STMSOracleVCReservedRow.eca) · [STMSOracleVCPrefixOracles.eca](proof/STMSOracleVCPrefixOracles.eca) · [STMSOracleVCCoupledPrefix.eca](proof/STMSOracleVCCoupledPrefix.eca) | Part (ii): the reserved key accessed through RandExt reveals |
| [STMSOracleVCRandExt.eca](proof/STMSOracleVCRandExt.eca) · [STMSOracleVCEligibleChallenge.eca](proof/STMSOracleVCEligibleChallenge.eca) · [STMSOracleVCEvaluatedRows.eca](proof/STMSOracleVCEvaluatedRows.eca) · [STMSOracleVCRowAssembly.eca](proof/STMSOracleVCRowAssembly.eca) · [STMSOracleVCNativeRows.eca](proof/STMSOracleVCNativeRows.eca) · [STMSOracleVCAdjacentRows.eca](proof/STMSOracleVCAdjacentRows.eca) · [STMSOracleVCMatrixGame.eca](proof/STMSOracleVCMatrixGame.eca) | Part (ii): the RandExt challenger and the coupling of its challenge rows with the scored matrix |
| [STMSOracleVCCoverageReduction.eca](proof/STMSOracleVCCoverageReduction.eca) · [STMSOracleVCFixedCoverage.eca](proof/STMSOracleVCFixedCoverage.eca) · [STMSOracleVCCoveragePair.eca](proof/STMSOracleVCCoveragePair.eca) · [STMSOracleVCCoverageDifference.eca](proof/STMSOracleVCCoverageDifference.eca) · [STMSOracleVCCoverageAverage.eca](proof/STMSOracleVCCoverageAverage.eca) · [STMSOracleVCCoverageConclusion.eca](proof/STMSOracleVCCoverageConclusion.eca) · [STMSOracleVCRandExtBound.eca](proof/STMSOracleVCRandExtBound.eca) | Part (ii): the coverage reduction and the telescoping over registration ranks |
| [STMSOracleVCCoverageCosts.eca](proof/STMSOracleVCCoverageCosts.eca) | Part (ii): calls of the coverage reduction to the RandExt challenger |
| [STMSOracleVCModularCorrectness.eca](proof/STMSOracleVCModularCorrectness.eca) | Part (ii) |
| [STMSOracleVCExtraction.eca](proof/STMSOracleVCExtraction.eca) · [STMSOracleVCAggregation.eca](proof/STMSOracleVCAggregation.eca) · [STMSOracleVCOpening.eca](proof/STMSOracleVCOpening.eca) | Part (iii): shared prefix of the UF source and extractor; aggregation witness; VC position binding |
| [STMSOracleVCBatch.eca](proof/STMSOracleVCBatch.eca) · [STMSOracleVCBatchBudget.eca](proof/STMSOracleVCBatchBudget.eca) | Part (iii): batch reduction and its coefficient-oracle inputs |
| [STMSOracleVCAggregateUF.eca](proof/STMSOracleVCAggregateUF.eca) · [STMSOracleVCHandleCosts.eca](proof/STMSOracleVCHandleCosts.eca) | Part (iii): aggregate-UF reduction and its handle calls |
| [STMSOracleVCLottery.eca](proof/STMSOracleVCLottery.eca) | Part (iii) |
| [STMSOracleVCLotteryBinding.eca](proof/STMSOracleVCLotteryBinding.eca) · [STMSOracleVCLotteryRO.eca](proof/STMSOracleVCLotteryRO.eca) · [STMSOracleVCLotterySource.eca](proof/STMSOracleVCLotterySource.eca) · [STMSOracleVCLotteryExtracted.eca](proof/STMSOracleVCLotteryExtracted.eca) · [STMSOracleVCLotteryQueries.eca](proof/STMSOracleVCLotteryQueries.eca) · [STMSOracleVCLotteryComposition.eca](proof/STMSOracleVCLotteryComposition.eca) · [STMSOracleVCLotteryMachine.eca](proof/STMSOracleVCLotteryMachine.eca) · [STMSOracleVCLotteryMachineBounds.eca](proof/STMSOracleVCLotteryMachineBounds.eca) · [STMSOracleVCRepresentedComposition.eca](proof/STMSOracleVCRepresentedComposition.eca) | Part (iii) with the lottery term: registry commitment as a commitment, the sampled source, and the four-term bound under a rewindable implementation |

### Hashing

| File | Paper | Contents |
|------|-------|----------|
| [HashRandKeyed.eca](proof/HashRandKeyed.eca) · [HashRandRO.eca](proof/HashRandRO.eca) · [HashRandBudget.eca](proof/HashRandBudget.eca) | [thm:ro-hash-unpredictable-outputs] | Earlier formulation with operator membership and projection; the real-game budget corollary is in `HashRandKeyed.eca`, and `HashRandBudget.eca` re-exports it |
| [HashOracleInterface.eca](proof/HashOracleInterface.eca) · [HashOracleGames.eca](proof/HashOracleGames.eca) | [thm:ro-hash-unpredictable-outputs] | Oracle-aware membership and projection; RandExt and Proj-Pred games |
| [HashOracleSource.eca](proof/HashOracleSource.eca) · [HashOraclePrediction.eca](proof/HashOraclePrediction.eca) · [HashOraclePorts.eca](proof/HashOraclePorts.eca) · [HashOracleLift.eca](proof/HashOracleLift.eca) · [HashOracleBound.eca](proof/HashOracleBound.eca) | [thm:ro-hash-unpredictable-outputs] | Source and prediction challengers on public oracle calls, and the lift of the reduction to them |
| [HashOracleSecurity.eca](proof/HashOracleSecurity.eca) | [thm:ro-hash-unpredictable-outputs] | The theorem |

### Lottery games and counting

| File | Paper | Contents |
|------|-------|----------|
| [LotteryCommitFix.eca](proof/LotteryCommitFix.eca) | [def:com-fixing], [def:com-binding] | Formal Fix and Binding games with a stoppable adversary and its saved state |
| [LotteryRO.eca](proof/LotteryRO.eca) · [FixMath.ec](proof/FixMath.ec) · [LotteryExpectation.ec](proof/LotteryExpectation.ec) | [lem:fixing-from-binding] | Replay from a saved declaration; fixing from binding; the square-root averaging |
| [LotteryRegisters.ec](proof/LotteryRegisters.ec) | — | Saved registers of the lottery reduction |
| [LotteryCount.ec](proof/LotteryCount.ec) · [Chernoff.ec](proof/Chernoff.ec) | [eq:public-cumulative-lottery] | Counting game, `≤ Q·bt(n, φ(α), t)`; binomial tail |
| [LotteryBounds.eca](proof/LotteryBounds.eca) | both lottery theorems | Earlier formulation: hops G1–G4, B_fix, B_can, B_pp; conditional paper-prefix corollary |
| [LotteryFixSelector.eca](proof/LotteryFixSelector.eca) · [LotteryCommitSelector.eca](proof/LotteryCommitSelector.eca) | [def:com-fixing] | Paper-prefix experiment and the conditional selector transfer |
| [LotteryConditioned.eca](proof/LotteryConditioned.eca) · [LotteryOracleCore.eca](proof/LotteryOracleCore.eca) · [LotteryOracleExperiments.eca](proof/LotteryOracleExperiments.eca) · [LotteryOracleFamily.eca](proof/LotteryOracleFamily.eca) · [LotteryOracleSource.eca](proof/LotteryOracleSource.eca) · [LotteryOracleTargets.eca](proof/LotteryOracleTargets.eca) · [LotteryOracleCanonicity.eca](proof/LotteryOracleCanonicity.eca) · [LotteryOraclePrediction.eca](proof/LotteryOraclePrediction.eca) · [LotteryOracleReductions.eca](proof/LotteryOracleReductions.eca) · [LotteryOracleReplay.eca](proof/LotteryOracleReplay.eca) · [LotteryOraclePointwise.eca](proof/LotteryOraclePointwise.eca) · [LotteryOracleMixture.eca](proof/LotteryOracleMixture.eca) · [LotteryOracleBounds.eca](proof/LotteryOracleBounds.eca) | both lottery theorems | Bounds at a fixed auxiliary table, then averaged over its law, with public reductions fixed before the draw |
| [LotteryPointwise.eca](proof/LotteryPointwise.eca) · [LotteryEnvironmentFamily.eca](proof/LotteryEnvironmentFamily.eca) · [LotteryEnvironmentBounds.eca](proof/LotteryEnvironmentBounds.eca) · [LotterySharedReductions.eca](proof/LotterySharedReductions.eca) · [LotterySharedCanonicity.eca](proof/LotterySharedCanonicity.eca) · [LotterySharedPrediction.eca](proof/LotterySharedPrediction.eca) · [LotterySharedBounds.eca](proof/LotterySharedBounds.eca) | both lottery theorems | One source adversary and the same reductions at every auxiliary environment |
| [LotterySampledGames.eca](proof/LotterySampledGames.eca) · [LotterySampledBudget.eca](proof/LotterySampledBudget.eca) · [LotterySampledBounds.eca](proof/LotterySampledBounds.eca) | both lottery theorems | Sampled games, with both source budgets charged on the sampled experiment |
| [LotteryPaperSource.eca](proof/LotteryPaperSource.eca) · [LotteryPaperMonitor.eca](proof/LotteryPaperMonitor.eca) | both lottery theorems | The paper’s aborting UnGrind and the checked step adversary |
| [LotteryPaperBounds.eca](proof/LotteryPaperBounds.eca) | both lottery theorems | The two theorems |
| [LotteryPredictionBudget.eca](proof/LotteryPredictionBudget.eca) | [thm:lottery-ro-bounds] | Gen and Sign counts of the prediction reduction |

### Schnorr multisignature

| File | Contents |
|------|----------|
| [SchnorrMS.eca](proof/SchnorrMS.eca) · [SchnorrROM.eca](proof/SchnorrROM.eca) | Earlier fixed-group formulation; Chaum–Pedersen uniqueness (`cp_unique`) |
| [SchnorrGenerated.eca](proof/SchnorrGenerated.eca) | Schnorr with sampled public group descriptions and native group operations |
| [SchnorrGeneratedDDH.eca](proof/SchnorrGeneratedDDH.eca) | DDH over the same group sampler |
| [SchnorrGroupGames.eca](proof/SchnorrGroupGames.eca) · [SchnorrGroupInstance.eca](proof/SchnorrGroupInstance.eca) · [SchnorrGroupReduction.eca](proof/SchnorrGroupReduction.eca) · [SchnorrGroupBudget.eca](proof/SchnorrGroupBudget.eca) | Transport of the fixed-group proofs to sampled groups through exponent coordinates; the distinguishers use native elements only |
| [SchnorrNativeReduction.eca](proof/SchnorrNativeReduction.eca) · [SchnorrNativeBudget.eca](proof/SchnorrNativeBudget.eca) · [SchnorrRealBudget.eca](proof/SchnorrRealBudget.eca) | DDH reductions in the sampled group; budgets measured on the real paper run |
| [SchnorrGeneratedSecurity.eca](proof/SchnorrGeneratedSecurity.eca) | Parts (iii) and (vii) |
| [SchnorrGeneratedAggregate.eca](proof/SchnorrGeneratedAggregate.eca) | Part (v); `LazyTrial` and `EagerTrial` |
| [SchnorrGeneratedUnique.eca](proof/SchnorrGeneratedUnique.eca) · [SchnorrGeneratedROM.eca](proof/SchnorrGeneratedROM.eca) | Part (vi) and the common lazy oracle for all quantitative parts |
| [SchnorrGeneratedPerfect.eca](proof/SchnorrGeneratedPerfect.eca) · [SchnorrPaperPerfect.eca](proof/SchnorrPaperPerfect.eca) | Parts (i), (ii), (viii) in the common oracle and the paper games |
| [SchnorrGeneratedProjUF.eca](proof/SchnorrGeneratedProjUF.eca) · [SchnorrPaperSecurity.eca](proof/SchnorrPaperSecurity.eca) · [SchnorrOptionGames.eca](proof/SchnorrOptionGames.eca) | Part (iv): explicit two-game reduction; optional-key Gen interface |
| [SchnorrProjectionBudget.eca](proof/SchnorrProjectionBudget.eca) · [SchnorrProjectionSecurity.eca](proof/SchnorrProjectionSecurity.eca) | Part (iv): target budgets, single runs, composition down to DDH |
| [SchnorrGeneratedCanonical.eca](proof/SchnorrGeneratedCanonical.eca) · [SchnorrCanon.eca](proof/SchnorrCanon.eca) | Projection canonicity, `(Q_chal + k)/q` |
| [SchnorrPaperGames.eca](proof/SchnorrPaperGames.eca) · [SchnorrOracle.eca](proof/SchnorrOracle.eca) · [SchnorrProduct.eca](proof/SchnorrProduct.eca) · [DDHGapAveraging.ec](proof/DDHGapAveraging.ec) | Canonicity transfer, eager/lazy oracle equivalence, product oracles, DDH-gap averaging |

### STMS execution model

| File | Contents |
|------|----------|
| [Resumable.ec](proof/Resumable.ec) | Explicit-state bounded execution, exact snapshots, termination including resumed execution |
| [STMSMachines.eca](proof/STMSMachines.eca) · [STMSMachineBridge.eca](proof/STMSMachineBridge.eca) | Runners for explicit-state adversary, PS and extractor; the nested scheduler and its rewindability |
| [STMSMachineSigning.eca](proof/STMSMachineSigning.eca) · [STMSMachineSigningFixed.eca](proof/STMSMachineSigningFixed.eca) · [STMSMachineRelation.eca](proof/STMSMachineRelation.eca) | Signing-row and relation-evaluation refinements |
| [STMSMachineTermination.eca](proof/STMSMachineTermination.eca) · [STMSMachineScheduler.eca](proof/STMSMachineScheduler.eca) · [STMSMachineRun.eca](proof/STMSMachineRun.eca) · [STMSMachineDriver.eca](proof/STMSMachineDriver.eca) · [STMSMachineFixing.eca](proof/STMSMachineFixing.eca) | Progress and termination of the scheduler, driver and fixing loop |
| [STMSMachineExecution.eca](proof/STMSMachineExecution.eca) · [STMSMachineExtractor.eca](proof/STMSMachineExtractor.eca) · [STMSMachineWeights.eca](proof/STMSMachineWeights.eca) · [STMSMachineSetup.eca](proof/STMSMachineSetup.eca) · [STMSMachineForge.eca](proof/STMSMachineForge.eca) · [STMSMachineForgeStep.eca](proof/STMSMachineForgeStep.eca) · [STMSMachineFinalize.eca](proof/STMSMachineFinalize.eca) | Phase-by-phase equivalence of the ordinary runner and the scheduler |
| [STMSMachineBudget.eca](proof/STMSMachineBudget.eca) · [STMSMachineWork.eca](proof/STMSMachineWork.eca) | Budgets of the scheduler and its lottery driver |

### End-to-end Schnorr composition

The `SchnorrSTMS*` files prove that the original STMS game for the Schnorr
instantiation equals the scheduler-driven game, count its queries, and
compose the bounds. The `SchnorrSTMSGenerated*` files do the same with group
generation inside setup and end in `sampled_schnorr_paper_end_to_end`.

| File | Contents |
|------|----------|
| [SchnorrSTMS.eca](proof/SchnorrSTMS.eca) · [SchnorrSTMSGames.eca](proof/SchnorrSTMSGames.eca) | Schnorr STMS types, oracle adapter and component games |
| [SchnorrSTMSVerify.eca](proof/SchnorrSTMSVerify.eca) · [SchnorrSTMSCompose.eca](proof/SchnorrSTMSCompose.eca) · [SchnorrSTMSUnGrind.eca](proof/SchnorrSTMSUnGrind.eca) · [SchnorrSTMSTermination.eca](proof/SchnorrSTMSTermination.eca) · [SchnorrSTMSBatch.eca](proof/SchnorrSTMSBatch.eca) · [SchnorrSTMSFlat.eca](proof/SchnorrSTMSFlat.eca) · [SchnorrSTMSRotation.eca](proof/SchnorrSTMSRotation.eca) | Verification, forging and UnGrind phases; batched and flattened scheduler loops |
| [SchnorrSTMSMicro.eca](proof/SchnorrSTMSMicro.eca) · [SchnorrSTMSMicroSign.eca](proof/SchnorrSTMSMicroSign.eca) · [SchnorrSTMSMicroForge.eca](proof/SchnorrSTMSMicroForge.eca) · [SchnorrSTMSMicroRelation.eca](proof/SchnorrSTMSMicroRelation.eca) · [SchnorrSTMSMicroVerify.eca](proof/SchnorrSTMSMicroVerify.eca) · [SchnorrSTMSMicroExtract.eca](proof/SchnorrSTMSMicroExtract.eca) · [SchnorrSTMSMicroCompose.eca](proof/SchnorrSTMSMicroCompose.eca) · [SchnorrSTMSMicroProgress.eca](proof/SchnorrSTMSMicroProgress.eca) | Each phase as individual scheduler steps |
| [SchnorrSTMSStateLoop.eca](proof/SchnorrSTMSStateLoop.eca) · [SchnorrSTMSSigningLoop.eca](proof/SchnorrSTMSSigningLoop.eca) · [SchnorrSTMSSigningRequestLoop.eca](proof/SchnorrSTMSSigningRequestLoop.eca) · [SchnorrSTMSForgeLoop.eca](proof/SchnorrSTMSForgeLoop.eca) · [SchnorrSTMSRelationLoop.eca](proof/SchnorrSTMSRelationLoop.eca) · [SchnorrSTMSRelationRequestLoop.eca](proof/SchnorrSTMSRelationRequestLoop.eca) · [SchnorrSTMSVerificationRequestLoop.eca](proof/SchnorrSTMSVerificationRequestLoop.eca) · [SchnorrSTMSVerificationLoop.eca](proof/SchnorrSTMSVerificationLoop.eca) · [SchnorrSTMSExtractorLoop.eca](proof/SchnorrSTMSExtractorLoop.eca) | Flat step loops for each phase |
| [SchnorrSTMSPhaseExit.eca](proof/SchnorrSTMSPhaseExit.eca) · [SchnorrSTMSPhaseState.eca](proof/SchnorrSTMSPhaseState.eca) · [SchnorrSTMSPhaseJoin.eca](proof/SchnorrSTMSPhaseJoin.eca) · [SchnorrSTMSStateForge.eca](proof/SchnorrSTMSStateForge.eca) | Phases joined into the stopping loop |
| [SchnorrSTMSSetupLoops.eca](proof/SchnorrSTMSSetupLoops.eca) · [SchnorrSTMSWeightsLoop.eca](proof/SchnorrSTMSWeightsLoop.eca) · [SchnorrSTMSSetupState.eca](proof/SchnorrSTMSSetupState.eca) · [SchnorrSTMSSetupJoin.eca](proof/SchnorrSTMSSetupJoin.eca) · [SchnorrSTMSSetupSafety.eca](proof/SchnorrSTMSSetupSafety.eca) · [SchnorrSTMSDriveRotation.eca](proof/SchnorrSTMSDriveRotation.eca) · [SchnorrSTMSDriveSetup.eca](proof/SchnorrSTMSDriveSetup.eca) · [SchnorrSTMSSetupBatches.eca](proof/SchnorrSTMSSetupBatches.eca) · [SchnorrSTMSDriveModel.eca](proof/SchnorrSTMSDriveModel.eca) | Setup and weight selection |
| [SchnorrSTMSPrefetch.eca](proof/SchnorrSTMSPrefetch.eca) · [SchnorrSTMSGameAdapters.eca](proof/SchnorrSTMSGameAdapters.eca) · [SchnorrSTMSEagerBoundary.eca](proof/SchnorrSTMSEagerBoundary.eca) · [SchnorrSTMSExecution.eca](proof/SchnorrSTMSExecution.eca) | Success-probability equality of the original and scheduler-driven games |
| [SchnorrSTMSModular.eca](proof/SchnorrSTMSModular.eca) · [SchnorrSTMSRegistryBound.eca](proof/SchnorrSTMSRegistryBound.eca) · [SchnorrSTMSBudget.eca](proof/SchnorrSTMSBudget.eca) · [SchnorrSTMSQueryBound.eca](proof/SchnorrSTMSQueryBound.eca) · [SchnorrSTMSLottery.eca](proof/SchnorrSTMSLottery.eca) · [SchnorrSTMSComposed.eca](proof/SchnorrSTMSComposed.eca) | Modular inequality, registry and query bounds, lottery theorem with its premises discharged |
| [SchnorrSTMSCanonicalSize.eca](proof/SchnorrSTMSCanonicalSize.eca) · [SchnorrSTMSPredictionKeys.eca](proof/SchnorrSTMSPredictionKeys.eca) · [SchnorrSTMSPredictionSigning.eca](proof/SchnorrSTMSPredictionSigning.eca) · [SchnorrSTMSComponentCounts.eca](proof/SchnorrSTMSComponentCounts.eca) · [SchnorrSTMSCoreBudget.eca](proof/SchnorrSTMSCoreBudget.eca) · [SchnorrSTMSCoreTermination.eca](proof/SchnorrSTMSCoreTermination.eca) · [SchnorrSTMSAggregateCounts.eca](proof/SchnorrSTMSAggregateCounts.eca) · [SchnorrSTMSChallengePrimitives.eca](proof/SchnorrSTMSChallengePrimitives.eca) · [SchnorrSTMSRelationSize.eca](proof/SchnorrSTMSRelationSize.eca) · [SchnorrSTMSStrictSteps.eca](proof/SchnorrSTMSStrictSteps.eca) · [SchnorrSTMSSchedulerQueries.eca](proof/SchnorrSTMSSchedulerQueries.eca) · [SchnorrSTMSSchedulerCredit.eca](proof/SchnorrSTMSSchedulerCredit.eca) · [SchnorrSTMSCanonicalQueries.eca](proof/SchnorrSTMSCanonicalQueries.eca) · [SchnorrSTMSAggregateQueryPrimitives.eca](proof/SchnorrSTMSAggregateQueryPrimitives.eca) · [SchnorrSTMSAggregateQueries.eca](proof/SchnorrSTMSAggregateQueries.eca) · [SchnorrSTMSPredictionQueries.eca](proof/SchnorrSTMSPredictionQueries.eca) · [SchnorrSTMSAggregateTermination.eca](proof/SchnorrSTMSAggregateTermination.eca) · [SchnorrSTMSPredictionTermination.eca](proof/SchnorrSTMSPredictionTermination.eca) | Output, key, signing and challenge counts and termination of the reductions |
| [SchnorrSTMSEndToEnd.eca](proof/SchnorrSTMSEndToEnd.eca) · [SchnorrSTMSBinding.eca](proof/SchnorrSTMSBinding.eca) · [SchnorrSTMSFinal.eca](proof/SchnorrSTMSFinal.eca) · [SchnorrSTMSPaperUF.eca](proof/SchnorrSTMSPaperUF.eca) | Fixed-group end-to-end bound |
| [SchnorrSTMSGenerated.eca](proof/SchnorrSTMSGenerated.eca) · [SchnorrSTMSGeneratedOracle.eca](proof/SchnorrSTMSGeneratedOracle.eca) · [SchnorrSTMSGeneratedStages.eca](proof/SchnorrSTMSGeneratedStages.eca) · [SchnorrSTMSGeneratedProjection.eca](proof/SchnorrSTMSGeneratedProjection.eca) | Composed experiment with group generation in setup |
| [SchnorrSTMSGeneratedBounded.eca](proof/SchnorrSTMSGeneratedBounded.eca) · [SchnorrSTMSGeneratedSource.eca](proof/SchnorrSTMSGeneratedSource.eca) · [SchnorrSTMSGeneratedReduction.eca](proof/SchnorrSTMSGeneratedReduction.eca) · [SchnorrSTMSGeneratedTargets.eca](proof/SchnorrSTMSGeneratedTargets.eca) · [SchnorrSTMSGeneratedDDH.eca](proof/SchnorrSTMSGeneratedDDH.eca) · [SchnorrSTMSGeneratedPrediction.eca](proof/SchnorrSTMSGeneratedPrediction.eca) · [SchnorrSTMSGeneratedCanonicity.eca](proof/SchnorrSTMSGeneratedCanonicity.eca) | Bounded paper adversary, aggregate and prediction reductions, DDH and canonicity targets |
| [SchnorrSTMSGeneratedChallenges.eca](proof/SchnorrSTMSGeneratedChallenges.eca) · [SchnorrSTMSGeneratedCore.eca](proof/SchnorrSTMSGeneratedCore.eca) · [SchnorrSTMSGeneratedFuel.eca](proof/SchnorrSTMSGeneratedFuel.eca) · [SchnorrSTMSGeneratedHandles.eca](proof/SchnorrSTMSGeneratedHandles.eca) · [SchnorrSTMSGeneratedSigning.eca](proof/SchnorrSTMSGeneratedSigning.eca) · [SchnorrSTMSGeneratedScheduler.eca](proof/SchnorrSTMSGeneratedScheduler.eca) · [SchnorrSTMSGeneratedLotteryCaps.eca](proof/SchnorrSTMSGeneratedLotteryCaps.eca) · [SchnorrSTMSGeneratedPredictionCounts.eca](proof/SchnorrSTMSGeneratedPredictionCounts.eca) | Challenge, key and signing limits of the reductions |
| [SchnorrSTMSGeneratedModular.eca](proof/SchnorrSTMSGeneratedModular.eca) · [SchnorrSTMSGeneratedLottery.eca](proof/SchnorrSTMSGeneratedLottery.eca) · [SchnorrSTMSGeneratedFinal.eca](proof/SchnorrSTMSGeneratedFinal.eca) | Modular and lottery bounds for the sampled-group scheme; the final corollary. The execution equality is generated in `_build/` by `tools/instantiate_execution.py` |

## Modeling decisions

The modular construction uses a topic signature for lottery eligibility
and a full-message signature for the body. The registry commits
to verification keys and thresholds. Positions are one-based. The proofs
treat the security parameters and budgets as explicit constants.
[Construction](proof/STMSConstruction.eca)

In the oracle-aware modular theorem, VC setup, commitment, opening and
verification may use the shared oracle. Randomized auxiliary data and openings
are compatible with a deterministic commitment value. The paper-facing
games implement the paper’s failed-check conventions.
[Oracle-aware construction](proof/STMSOracleVCScheme.eca) · [Paper games](proof/STMSPaperGames.eca)

The lottery binding reduction saves the adversary’s state at a declaration and
restores it for replay. The hash and lottery games give the adversary access
to the public algorithms through their oracle interfaces.
[Lottery bounds](proof/LotteryPaperBounds.eca) · [Hash games](proof/HashOracleGames.eca)

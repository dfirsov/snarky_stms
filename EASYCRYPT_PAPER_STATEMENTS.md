# Paper and EasyCrypt fidelity

Paper: Overleaf `a494677` · EasyCrypt base `15a2eee` with the subsequent checked milestones described below. Five theorems, compared at the level of probability bounds. Paper sources are cited by their path in the Overleaf project, which is not part of this repository.

## Consolidated gap summary

| Scope | Proved | Open for fidelity to the paper |
|---|---|---|
| Modular STMS | All four probability bounds cover the oracle-aware VC. Part (ii) proves the three paper terms on the paper correctness game under perfect PS completeness. Part (iii) proves all six component terms with the stated coefficients. | The generic MS interface restriction below applies to part (iii). |
| Generic MS interface | Modular (iii) allows oracle-dependent signature projection. The concrete Schnorr tests and projection use public inputs alone. | Generic message membership is still an operator. The full generic lottery and hash bounds also use an oracle-free projection. |
| Standalone Schnorr (i)–(viii) | All in-scope probability bounds use a sampled group, a common lazy oracle, and paper games. | Closed. |
| Both lottery theorems | Both cover a generic commitment whose setup and evaluation query the shared auxiliary oracle. The source and reductions sample the oracle, with the original four terms and coefficients. | The generic MS interface restriction above applies to both. |
| Lottery fixing only | The bound holds for every formal selector. A transfer lemma covers the paper selector under two premises. | For the actual reduction, prove that projecting the paper prefix preserves its joint law with the valid opening, and that further prefix history gives no additional information about that opening given the formal observation. |
| Separate Schnorr STMS end-to-end corollary | The full fixed-group bound is proved on paper UF, with signed and absolute DDH versions. The signed-gap averaging inequality is checked. | For bounded programs with fixed per-phase fuel, the sampled source reaches generated-group DDH for aggregate UF with zero query overflow. The sampled-group lottery bound is proved for the driver. Its connection to the original lottery adversary and the final component bounds remain open. |

The hash theorem’s key-dependent encoding, finite uniform range, normalization, and real-game budget are covered. Its remaining restriction is the shared MS interface above. Modular (iii) scores the extractor and the oracle-aware VC binding reduction in their component games.

The paper also states costs for the reductions in modular (iii) and Schnorr (iv). EasyCrypt proves the probability inequalities and relevant source-game budgets. A complete accounting of the reductions’ executions, oracle calls, and final verifications is outside the agreed comparison scope.

**Reading the game transfers.** A paper source game can use a one-sided bound when the goal is an upper bound on its success. A reduction on the right needs its own transfer. The Schnorr projection-UF and modular STMS corollaries now provide those target transfers explicitly. The reductions check publicly visible query conditions locally and forward admissible queries. [MS target transfers](proof/MSPaperTargets.eca) · [Modular STMS corollaries](proof/STMSPaperSecurity.eca)

**Shared interface restriction.** The generic MS component represents message membership and projection by operators on public inputs. The paper also permits them to consult the shared oracle. This matters for the generic modular, lottery and hash theorems. Schnorr’s concrete tests and projection use public inputs alone. The newer oracle-aware STMS relation and signer take projection as an oracle procedure. [Generic MS interface](proof/MultiSig.eca) · [Oracle-aware relation](proof/STMSOracleVCOpening.eca)

## Modular STMS security · `thm:stms-modular-security`

**What maps.**

- Part (i), `paper_modular_security_i`, gives zero error in the paper Avk-Corr game.
- Part (ii), `paper_oracle_vc_modular_ii`, bounds paper aggregate-correctness error by paper AVK-CR, $Q_{\mathrm{gen}}$ times the absolute RandExt advantage $|2\Pr[\mathrm{win}]-1|$, and the coverage tail. The generation budget counts actual key generations in the real signing experiment with the paper adapter. Membership and signature projection can both query the shared oracle. [Three-term theorem](proof/STMSOracleVCModularCorrectness.eca)
- Part (iii), `paper_oracle_vc_modular_iii`, bounds paper aggregate unforgeability by PS extraction, oracle-aware VC binding, paper AVK-CR, twice paper MS batch soundness, paper MS aggregate UF, and paper lottery ungrindability. The signer, extractor, and reductions use the same oracle. The VC may randomize auxiliary data and openings. [Six-term theorem](proof/STMSOracleVCLottery.eca) · [Extraction](proof/STMSOracleVCExtraction.eca) · [Binding](proof/STMSOracleVCBinding.eca)
- Part (iv), `paper_modular_security_iv`, bounds paper AVK-CR by VC binding with coefficient one. Its finalizer explicitly rejects a missing aggregate key and stops at the first failed check.

The four corollaries use perfect VC correctness on admissible entries, a standing hypothesis of the paper. For (i) and (iv), `scheme_modular_i` and `scheme_modular_iv` prove the bounds for the oracle-aware STMS construction. They allow VC setup, commitment, opening and verification to access the shared random oracle. Only the commitment value and verification decision are fixed by the oracle table and public inputs. Auxiliary data and openings may be randomized. The part (iv) reduction opens each registry with its own honest auxiliary data and submits the two openings to the VC binding game. [Oracle-aware construction and theorems](proof/STMSOracleVCScheme.eca) · [Key reductions](proof/STMSOracleVC.eca)

Paper: `appendix/appendixD-stms-security-details.tex` · [Parts i and iv](proof/STMSAvk.eca) · [Part ii](proof/STMSCorrBudget.eca) · [Part iii](proof/STMSUF.eca)

Part (iii) still uses the generic MS message-membership operator. Part (ii) evaluates membership and projection through public oracle procedures, and requires lottery encoding only at the challenged topic. [Paper correctness theorem](proof/STMSOracleVCModularCorrectness.eca)

For (ii), `correctness_shortfall_ps` bounds the actual oracle-aware aggregate-correctness error by the sum of two probabilities. One is a lottery shortfall among eligible honest rows in an execution with the real signer. The other is failure in the standard PS completeness experiment on the selected witness. The lemma `paper_oracle_vc_shortfall_ps` proves this decomposition directly on the paper source game. The lemma `shortfall_consistent_registries` charges a collision in the real signing log to paper AVK-CR with coefficient one. The difference between the first and last hybrid probabilities is exactly $Q_{\mathrm{gen}}(2\Pr[\mathrm{RandExt}]-1)$ for the public reduction. [Exact hybrid identity](proof/STMSOracleVCRandExtBound.eca) The first coverage hybrid has exactly the consistent-registry shortfall probability. The last hybrid has probability at most $\exp(-\eta n)$ when the real execution respects the generation budget. [Correctness collision reduction](proof/STMSOracleVCCorrectnessLottery.eca) · [Coverage hybrid endpoints](proof/STMSOracleVCCoverageHybrid.eca) For (iii), `paper_oracle_vc_uf` transfers the paper source to the internal UF experiment with the same oracle-aware signer and verifier. [Correctness decomposition](proof/STMSOracleVCCompleteness.eca) · [Paper source transfers](proof/STMSOracleVCPaper.eca)

For (iii), `paper_uf_extraction` bounds paper UF by the actual PS extraction game plus the probability of a verified candidate whose extracted witness satisfies the executable oracle-aware relation. The extraction adversary runs the real registration and signing oracles. The extractor receives the trace through the final PS verification. [UF extraction proof](proof/STMSOracleVCExtraction.eca)

The lemma `paper_uf_consistent_openings` also charges inconsistent positions to the actual shared-oracle VC binding game, with coefficient one. Its reduction uses the challenger's VC parameters for the real extraction, then recomputes an honest opening with fresh auxiliary data at the first discrepancy. It uses domain separation for VC setup queries so the PS extractor receives the same trace. [Binding reduction and paper bound](proof/STMSOracleVCBinding.eca)

The lemma `paper_uf_consistent_registries` also charges a different signed registry with the same aggregate key to paper AVK-CR. The reduction searches the signing log and submits the two registries to the paper challenger. The residual event has both consistent openings and no such collision. [Registry reduction and paper bound](proof/STMSOracleVCRegistry.eca)

The lemma `paper_uf_individual_signatures` charges a failed individual verification to twice the success probability in the paper MS batch game. The reduction uses the challenger’s MS setup and oracle. A fair coin selects the topic or full-message signatures from the extracted witness. The remaining candidates pass both individual checks on every share. [Batch reduction and paper bound](proof/STMSOracleVCBatch.eca)

The lemma `paper_uf_counted_signatures` adds the paper aggregate-UF term with coefficient one. The reduction forwards the real signer’s key generation, corruption, and signing calls to the MS challenger. If an extracted position is uncounted, its honest key never signed the extracted topic, and the challenger accepts the aggregate signature. The remaining event has individually verifying shares at counted positions only. [Aggregate UF reduction and paper bound](proof/STMSOracleVCAggregateUF.eca)

For the last term of (iii), `reveal_candidate` couples the signer’s reveal calls to the lottery challenger’s log. The lemma `real_lottery_ungrindability` charges the remaining all-counted witnesses to this reduction with coefficient one. This completes the oracle-aware UF bound. [Lottery reduction and final theorem](proof/STMSOracleVCLottery.eca)

## Lottery from binding · `thm:lottery-ro-bounds`

**What maps.** `lottery_ro_bounds` has all four terms, including the square-root binding loss `sqrt(Q_lot · Adv^Binding)`. Q_lot counts the distinct raw lottery queries of the real game, finalization included (`ug_qlot`), as in the paper.

Paper: `appendix/appendixF-lottery-games.tex` · [Proof](proof/LotteryBounds.eca)

Both bounds cover $M\ge1$. `CommitmentBounds.lottery_ro_bounds` takes a commitment setup distribution, an arbitrary digest type, a deterministic map on key lists and stakes, and the context encoding. A defined commitment must produce a valid context. Instantiating these parameters with `VC.dsetup` and `STMS.AKey` recovers the STMS games. [Generic binding game](proof/LotteryCommitFix.eca) · [Registry game equivalence](proof/STMSMachineBridge.eca)

The stronger `lottery_sampled_bounds` lets commitment setup and evaluation query the shared auxiliary oracle. The binding reduction restores a saved declaration and evaluates both openings with that same oracle. The final bound has $\sqrt{Q_{\mathrm{lot}}\Pr[\mathrm{Binding}]}$, where the probability includes sampling the oracle. The theorem permits any lossless auxiliary-oracle distribution. [Sampled binding theorem](proof/LotterySampledBounds.eca) · [Square-root averaging](proof/LotteryExpectation.ec)

The binding proof uses adversary snapshots and termination of the replay loop from every state. The reference replay can be initialized with any commitment table. Its termination transfers to each conditional proof, and the same public reduction runs in every environment. The remaining generic MS restriction is listed in the summary table. [Replay transfer](proof/LotteryEnvironmentFamily.eca) · [Conditional bound](proof/LotteryPointwise.eca)

## Lottery from fixing · `thm:lottery-ro-fixing`

**What maps.** `lottery_sampled_fixing` permits commitment setup and evaluation to query the shared auxiliary oracle. All games sample from the same arbitrary lossless auxiliary-oracle law. The reductions are fixed before sampling. The real source budgets include finalization, and the proof conditions them on supported environments. [Sampled fixing theorem](proof/LotterySampledBounds.eca) · [Budget transfer](proof/LotterySampledBudget.eca)

`lottery_ro_fixing` has the four terms and the paper's order of quantifiers. The reductions B_fix, B_can and B_pp are fixed modules, and the bound holds for every formal selector. Q_lot is counted as in the binding theorem.

Paper: `appendix/appendixF-lottery-games.tex` · [Proof](proof/LotteryBounds.eca) · [Selector transfer](proof/LotteryCommitSelector.eca)

**Gaps.** The formal fixing transcript records `Sample` and `Declare`. The reduction samples lottery values internally. The paper’s deterministic reduction calls `Sample(M)`, and its selector sees the logged coins, samples, and auxiliary-oracle queries before the declaration.

The paper-selector corollary, `lottery_ro_fixing_paper_prefix`, remains conditional on two facts about the same logged implementation of `BFix`.

1. Projecting its prefix to the formal observation reproduces the joint distribution of observations and valid openings in the formal game.
2. Given that observation, the extra transcript history gives no further information about the opening.

These obligations belong to the fixing theorem. The binding bound eliminates the selector term.

## Schnorr multisignature · `thm:schnorr-ms-security`

**What maps.** The fixed-group and generated-group results below use the same prime order at a given security parameter. Part (ii) here covers aggregate-signature correctness.

- In (i), `schnorr_sig_proj` proves the honest-projection equation and `schnorr_sig_corr` proves zero correctness error. In (ii), `schnorr_agg_corr` proves zero aggregate-signature error. In (viii), `schnorr_batch` proves zero batch error. The same three zero-error results and the projection equation now also hold when setup samples the public group description, with description-dependent hash keys and native group operations. [Generated-group proofs](proof/SchnorrGenerated.eca)
- In (iv), `paper_schnorr_proj_uf` bounds paper Proj-UF by paper Indv-UF plus paper Proj-Unique. Both reduction adversaries are explicit. `generated_proj_uf` proves the same inequality when the scheme samples the group description. [Fixed-group reduction](proof/SchnorrPaperSecurity.eca) · [Generated-group reduction](proof/SchnorrGeneratedProjUF.eca)
- For (iii), (v), (vi), and (vii), the `paper_schnorr_*_real_budget` corollaries give the paper coefficients. The budget is checked only in the real paper interaction. Repeated adversarial $H_2$ queries each count, signing calls count once, and only fresh original-key generations count. For (iii), (v), and (vii), both signed and absolute DDH versions are checked in the fixed group. [Individual UF, aggregate UF and prediction](proof/SchnorrRealBudget.eca) · [Uniqueness](proof/SchnorrPaperSecurity.eca)

For (iii) and (vii), `generated_uf` and `generated_pred` prove the bounds for the paper games using the same group sampler as ordinary DDH. The absolute value is outside both sampled-group experiments. The reductions receive group elements, and the budget is measured on the real paper interaction. The finite support of group generation is explicit at a fixed security parameter. [Generated-group security theorems](proof/SchnorrGeneratedSecurity.eca)

For (v), `generated_agg_uf` gives the same DDH bound as (iii) for a paper aggregate forgery. The reduction selects an honest, unsigned constituent, uses the signature at its position in the submitted list, and preserves the three real-game budgets. The comparison samples the shared oracle eagerly over the bounded input domain during the proof. [Generated aggregate theorem](proof/SchnorrGeneratedAggregate.eca)

For (vi), `generated_proj_unique` proves the same $(Q_{\mathrm{chal}}+2)/q$ bound directly in the paper experiment with a sampled group. The uniqueness proof uses an eager $H_1$ table on the bounded input domain and a lazy $H_2$. [Generated-group uniqueness](proof/SchnorrGeneratedUnique.eca)

All five quantitative parts (iii)–(vii) also hold in one generated-group model with both oracles lazy. The lemma `same_rom` transfers any Boolean experiment between the two oracle implementations, including the experiment that measures the uniqueness budget. The paper-game corollaries for (iv) and (vi) are `uniform_proj_uf` and `uniform_proj_unique`. [Common oracle and corollaries](proof/SchnorrGeneratedROM.eca)

Parts (i), (ii), and (viii) also check with the same `UniformRO`. The lemma `uniform_sig_proj` identifies the projection with the power of the actual cached $H_1$ answer, and `uniform_sig_corr`, `uniform_agg_corr`, and `uniform_batch` give zero error. [Common-oracle correctness and batch proofs](proof/SchnorrGeneratedPerfect.eca)

The two hash keys are sampled independently from separately specified lossless distributions, which include uniform bit-string samplers as a special case.

Paper: `appendix/appendixD-schnorr-ms-proofs.tex` · [Scheme](proof/SchnorrMS.eca) · [Bounds](proof/SchnorrROM.eca)

**Standalone paper games.** `paper_sig_corr_zero`, `paper_agg_corr_zero`, and `paper_batch_zero` give zero error for any adversary in the paper’s abort-on-failed-signing-query experiments. On a legal run, the adapter preserves the output and all oracle answers. After a failed check it suppresses the final test in the comparison game, yielding equality of success probabilities. [Paper-game theorems](proof/SchnorrPaperPerfect.eca)

**End-to-end STMS corollary.** `schnorr_paper_end_to_end_vc_ddh_security` proves the full fixed-group bound on the paper UF experiment. Its signed version keeps the orientation of each DDH gap. The source uses the original bounded adversary. The concrete reductions run its compiled adapter with the same step budget, including failed queries and the all-empty signing row for out-of-domain messages. The remaining composition gap is the sampled group. For the native sampled-group construction, `sampled_paper_uf` identifies success in the actual paper game with the expectation of the conditional source scores. Only the outer group description is fixed in each conditional run. Any further setup requested by the proof system still samples normally. `sampled_modular_vc_uf` bounds this native paper-UF game by PS extraction, two VC-binding scores, native aggregate UF, and lottery ungrindability. Native batch error is zero. The aggregate-UF and projection-prediction reductions can run directly in the native Schnorr paper games. They sample the independent auxiliary and lottery tables themselves, and share the challenger’s ordinary Schnorr oracle. For the bounded programs, `sampled_compiled_modular` now connects the original paper adversary to the concrete native aggregate reduction and the concrete lottery adversary. Termination of the actual proof verifier follows from the individual program transitions. The theorem `sampled_aggregate_ddh` replaces the aggregate-UF term by the generated-group DDH advantage, the Schnorr numerical error, and the probability that the concrete aggregate reduction exceeds the selected query bounds on its actual paper-game run. The concrete reduction generates at most one key per registry position. If the chosen generation bound covers the maximum registry size, `sampled_overflow_inputs` reduces overflow exactly to exceeding the challenge or signing bound. Each forge step can use at most two signing calls per lottery slot. When the signing limit covers this cost times the original forge budget, `sampled_overflow_challenge` reduces overflow exactly to exceeding the challenge bound. For input-dependent fuel, `measured_challenge_fuel` bounds challenge overflow using the actual phase inputs on the same execution. For fixed per-phase budgets, `sampled_bounded_aggregate_ddh` removes the overflow term entirely. With nonnegative adversary, proof-system, and extractor budgets $A,P,X$, sufficient limits are $Q_{\rm gen}\ge n_{\max}$, $Q_{\rm sign}\ge 2\max(0,n)A$, and $Q_{\rm chal}\ge 2A+2X+\max(1,2\max(0,t))P$. The sampled-group bound still contains lottery ungrindability for the original reduction, `Blot`. For the scheduler `Drive`, `sampled_driver_lottery` gives the four lottery terms and proves the registry and query bounds from its execution. The driver’s commitment term further reduces to VC position binding, and its prediction term is scored in the native paper projection-prediction game. Connecting the driver to `Blot` and bounding its canonicity and prediction terms remain open. [Sampled-group driver theorem](proof/SchnorrSTMSGeneratedLottery.eca) [Bounded paper-UF theorem](proof/SchnorrSTMSGeneratedBounded.eca) · [Real-execution challenge bound](proof/SchnorrSTMSGeneratedFuel.eca) [Signing bound](proof/SchnorrSTMSGeneratedSigning.eca) [Registry count and exact overflow event](proof/SchnorrSTMSGeneratedHandles.eca) [Sampled aggregate DDH bound](proof/SchnorrSTMSGeneratedDDH.eca) [Compiled sampled-group source](proof/SchnorrSTMSGeneratedSource.eca) [Native target game equalities](proof/SchnorrSTMSGeneratedTargets.eca) [Sampled modular bound](proof/SchnorrSTMSGeneratedModular.eca) [Sampled source and conditioning proof](proof/SchnorrSTMSGenerated.eca) [Paper-UF corollaries](proof/SchnorrSTMSPaperUF.eca) · [Full-game adapter equivalence](proof/STMSPaperUFRun.eca) · [Averaging inequality](proof/DDHGapAveraging.ec)

## RO hash unpredictability · `thm:ro-hash-unpredictable-outputs`

**What maps.** `KeyedHash.ro_hash_unpredictable_outputs_real_budget` proves the paper’s normalized RandExt bound $|2\Pr[\mathrm{win}]-1|\le Q_{\mathrm{lot}}\Pr[\mathrm{ProjPred}]$. Its query budget counts distinct adversarial hash inputs in the real execution and excludes the challenger’s internal evaluations. Both the inner encoding and its public applicability test take the verification key. The decoder recovers the projection, and different indices need distinct encodings only for a fixed key, message and projection. The oracle and ideal challenge use the same sampler on an arbitrary output type. Taking it uniform gives the paper’s finite range. [General theorem and reduction](proof/HashRandKeyed.eca)

The eager oracle table uses the finite set of possible input strings at a fixed security parameter under the paper’s length bounds. The STMS corollary specializes the theorem to its own encoding and the integer lottery range. [STMS specialization](proof/HashRandRO.eca)

Paper: `appendix/appendixA-primitive-details.tex`

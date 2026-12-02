# Paper and EasyCrypt fidelity

The baseline paper revision is Overleaf `908a98e`. The standalone Schnorr comparison also covers the revised theorem at `a494677`. The README indexes the public EasyCrypt statements for all five probability bounds against Overleaf revision `e3770ab`. [Theorem index](README.md#paper-theorems-in-easycrypt) Paper sources are cited by their path in the Overleaf project, which is not part of this repository.

## Consolidated gap summary

| Scope | Proved | Open for fidelity to the paper |
|---|---|---|
| Modular STMS | All four probability bounds cover the oracle-aware VC. Part (ii) gives the three paper terms under perfect PS completeness. Part (iii) gives all six component terms with the stated coefficients. Both use encoding admissibility at setup-valid MS parameters, and (ii) uses aggregate correctness on admissible messages. | The local perfect-correctness contracts are assumed at fixed oracle tables. Their derivation from zero-error PPT games is a separate representation question. |
| Modular (iii) combined with the RO lottery bound | The concrete reduction transfers to the ordinary sampled lottery source with the same win bit and query set, and uses at most `nmax` positions. A single corollary substitutes all four RO terms into (iii) for a rewindable implementation satisfying the two phase contracts and its budgets. | For arbitrary paper PPT adversaries, the existence of a rewindable implementation preserving the reduction’s interaction is an explicit representation assumption. The separate Schnorr corollary uses its own transfer. |
| Generic MS interface | Modular (ii) and (iii), both standalone lottery bounds, and the standalone hash bound allow MS membership and projection to query the shared oracle. | Closed for membership and projection. |
| Standalone Schnorr (i)–(viii) | All eight parts have their probability statements in the sampled-group model with a common lazy oracle. Part (ii) includes Avk-Corr. Parts (iii), (iv) and (vi) compose to DDH from the original Proj-UF budget. | Closed for probability bounds. The reductions in (iv) and (v) use the implementations described below. |
| Both lottery theorems | Both cover a generic commitment, including oracle-dependent setup and evaluation. The same public reductions work for every sampled auxiliary table, with all four coefficients from the paper. | Closed for source and prediction game conventions and both source budgets. |
| Lottery fixing only | The bound holds for every formal selector. A transfer lemma covers the paper selector under two premises. | For the actual reduction, prove that projecting the paper prefix preserves its joint law with the valid opening, and that further prefix history gives no additional information about that opening given the formal observation. |
| Separate Schnorr STMS end-to-end corollary | The original paper UF game is bounded by PS extraction, VC binding, two generated-group DDH advantages, numerical errors and the lottery tail. | Closed for the bounded programs with fixed per-phase budgets. |

The hash theorem’s key-dependent encoding, finite uniform range, normalization, and real-game budget are covered. Membership and projection can query the auxiliary oracle in both the source and prediction games. Modular (iii) scores the extractor and the oracle-aware VC binding reduction in their component games.

The comparison covers probability bounds. The paper also specifies reductions’ executions and oracle calls in modular (ii)–(iv), polynomial running times in the theorem’s closing paragraph, and implementation costs in the Schnorr reductions. A proof of all those clauses is outside the agreed scope. Modular (i) has no separate reduction. Source-game budgets are explicit where the bounds use them. Applying a downstream theorem still requires a budget for the constructed adversary in that theorem’s game. For example, modular (ii) uses a real key-generation bound, while the standalone hash theorem needs a bound on distinct lottery-hash queries throughout the RandExt game, excluding internal challenge evaluations. The paper’s count of terminal hash evaluations is only one contribution to that bound.

**Reading the game transfers.** A paper source game can use a one-sided bound when the goal is an upper bound on its success. A reduction on the right needs its own transfer. The Schnorr projection-UF and modular STMS corollaries now provide those target transfers explicitly. The reductions check publicly visible query conditions locally and forward admissible queries. [MS target transfers](proof/MSPaperTargets.eca) · [Modular STMS corollaries](proof/STMSPaperSecurity.eca)

**Standalone game conventions.** The hash and lottery proofs establish that every signing request forwarded to `ProjPred` uses an honest handle and an admissible message. In the lottery source, a failed `SetW`, `Gen`, `Corrupt` or `Reveal` check ends the interaction. An in-range corruption before key generation can legally return an empty key. The source transfer preserves the success probability and the distinct lottery-query log, including final verification. It also accounts for the length of an invalid first weight declaration. [Hash signing proof](proof/HashOraclePrediction.eca) · [Lottery signing proof](proof/LotteryOraclePrediction.eca) · [Source and budget transfers](proof/LotteryPaperSource.eca)

## Modular STMS security · `thm:stms-modular-security`

**What maps.**

- Part (i), `paper_modular_security_i`, gives zero error in the paper Avk-Corr game.
- Part (ii), `paper_oracle_vc_modular_ii`, bounds paper aggregate-correctness error by paper AVK-CR, $Q_{\mathrm{gen}}$ times the absolute RandExt advantage $|2\Pr[\mathrm{win}]-1|$, and the coverage tail. The generation budget counts actual key generations in the real signing experiment with the paper adapter. Membership and signature projection can both query the shared oracle. [Three-term theorem](proof/STMSOracleVCModularCorrectness.eca)
- Part (iii), `paper_oracle_domain_modular_iii`, bounds paper aggregate unforgeability by PS extraction, oracle-aware VC binding, paper AVK-CR, twice paper MS batch soundness, paper MS aggregate UF, and paper lottery ungrindability. The signer, extractor, and reductions use the same oracle. The VC may randomize auxiliary data and openings. [Six-term theorem](proof/STMSOracleVCLottery.eca) · [Extraction](proof/STMSOracleVCExtraction.eca) · [Binding](proof/STMSOracleVCBinding.eca)
- Part (iv), `paper_modular_security_iv`, bounds paper AVK-CR by VC binding with coefficient one. Its finalizer explicitly rejects a missing aggregate key and stops at the first failed check.

Part (iv) also has a direct-call bound. In the actual binding game the challenger runs VC setup once, the reduction completes setup and calls the collision adversary once, and the reduction makes at most two commitments and two openings. The finalizer makes at most two verification calls. The counter-instrumented experiment preserves the result. [Part (iv) call counts](proof/STMSOracleVCBindingCosts.eca)

The four corollaries use perfect VC correctness on admissible entries, a standing hypothesis of the paper. For (i) and (iv), `scheme_modular_i` and `scheme_modular_iv` prove the bounds for the oracle-aware STMS construction. They allow VC setup, commitment, opening and verification to access the shared random oracle. Only the commitment value and verification decision are fixed by the oracle table and public inputs. Auxiliary data and openings may be randomized. The part (iv) reduction opens each registry with its own honest auxiliary data and submits the two openings to the VC binding game. [Oracle-aware construction and theorems](proof/STMSOracleVCScheme.eca) · [Key reductions](proof/STMSOracleVC.eca)

The paper states perfect component correctness as zero error for every PPT adversary in the prescribed games. EasyCrypt uses local correctness contracts for a fixed oracle table with explicit validity conditions. The formalization does not derive all these contracts from the game statements. In (ii) and (iii), MS setup establishes `pp_ok`, which is carried to each use of `app_domain`. In (ii), `agg_ok` requires `domain_at` on the message, as checked by the paper’s Agg-Corr finalizer. The witness proof discharges that premise separately for the encoded topic and full message. Appendix A explicitly requires VC verification to reject positions outside the one-based capacity, which justifies `positive_position` in (iii). [Correctness contracts](proof/STMSOracleVCModularCorrectness.eca) · [Aggregation proof](proof/STMSOracleVCAggregation.eca) · [Part (iii) contracts](proof/STMSOracleVCLottery.eca)

Paper: `appendix/appendixD-stms-security-details.tex` · [Parts i and iv](proof/STMSAvk.eca) · [Part ii](proof/STMSCorrBudget.eca) · [Part iii](proof/STMSUF.eca)

In part (iii), the batch, aggregate-UF and lottery challengers evaluate MS membership against the same oracle as the signer. The reductions submit topic or full-message encodings of admissible application messages. Membership on other messages can vary with the table. Part (ii) also evaluates membership and projection through public oracle procedures, and requires lottery encoding only at the challenged topic. [Paper correctness theorem](proof/STMSOracleVCModularCorrectness.eca)

For (ii), `correctness_shortfall_ps` bounds the actual oracle-aware aggregate-correctness error by the sum of two probabilities. One is a lottery shortfall among eligible honest rows in an execution with the real signer. The other is failure in the standard PS completeness experiment on the selected witness. The lemma `paper_oracle_vc_shortfall_ps` proves this decomposition directly on the paper source game. The lemma `shortfall_consistent_registries` charges a collision in the real signing log to paper AVK-CR with coefficient one. The difference between the first and last hybrid probabilities is exactly $Q_{\mathrm{gen}}(2\Pr[\mathrm{RandExt}]-1)$ for the public reduction. [Exact hybrid identity](proof/STMSOracleVCRandExtBound.eca) The first coverage hybrid has exactly the consistent-registry shortfall probability. The last hybrid has probability at most $\exp(-\eta n)$ when the real execution respects the generation budget. [Correctness collision reduction](proof/STMSOracleVCCorrectnessLottery.eca) · [Coverage hybrid endpoints](proof/STMSOracleVCCoverageHybrid.eca) For (iii), `paper_oracle_vc_uf` transfers the paper source to the internal UF experiment with the same oracle-aware signer and verifier. [Correctness decomposition](proof/STMSOracleVCCompleteness.eca) · [Paper source transfers](proof/STMSOracleVCPaper.eca)

For (iii), `paper_uf_extraction` bounds paper UF by the actual PS extraction game plus the probability of a verified candidate whose extracted witness satisfies the executable oracle-aware relation. The extraction adversary runs the real registration and signing oracles. The extractor receives the trace through the final PS verification. [UF extraction proof](proof/STMSOracleVCExtraction.eca)

The lemma `paper_uf_consistent_openings` also charges inconsistent positions to the actual shared-oracle VC binding game, with coefficient one. Its reduction uses the challenger's VC parameters for the real extraction, then recomputes an honest opening with fresh auxiliary data at the first discrepancy. It uses domain separation for VC setup queries so the PS extractor receives the same trace. [Binding reduction and paper bound](proof/STMSOracleVCBinding.eca)

The lemma `paper_uf_consistent_registries` also charges a different signed registry with the same aggregate key to paper AVK-CR. The reduction searches the signing log and submits the two registries to the paper challenger. The residual event has both consistent openings and no such collision. [Registry reduction and paper bound](proof/STMSOracleVCRegistry.eca)

The lemma `paper_uf_individual_signatures` charges a failed individual verification to twice the success probability in the paper MS batch game. The reduction uses the challenger’s MS setup and oracle. A fair coin selects the topic or full-message signatures from the extracted witness. The remaining candidates pass both individual checks on every share. [Batch reduction and paper bound](proof/STMSOracleVCBatch.eca)

The lemma `paper_uf_counted_signatures` adds the paper aggregate-UF term with coefficient one. The reduction forwards the real signer’s key generation, corruption, and signing calls to the MS challenger. If an extracted position is uncounted, its honest key never signed the extracted topic, and the challenger accepts the aggregate signature. The remaining event has individually verifying shares at counted positions only. [Aggregate UF reduction and paper bound](proof/STMSOracleVCAggregateUF.eca)

For modular (ii), the instrumented RandExt reduction makes at most $2n$ reveals per source signing request and at most $n$ challenges in the run. Its terminal stage uses at most one reference signature and $n$ direct lottery evaluations per actual key generation. Here the prefix proves that the number of selected honest positions is bounded by the generation counter. Both the AVK and RandExt reductions start the adversary’s weight phase once and enter its output phase at most once. These clauses describe direct calls. The standalone hash theorem additionally needs a distinct-query bound for the complete RandExt experiment. [Modular (ii) call bounds](proof/STMSOracleVCCoverageCosts.eca)

In the `forge` interaction shared by the aggregate-UF and lottery reductions, `forgery_handle_calls` maintains one target generation per fresh source position and at most $2n$ target signing calls per source signing request. The fresh-position test excludes repeated and previously corrupted handles. In the lottery instantiation, `RevealMS` forwards a target signing call to `reveal`. [Forwarding counts](proof/STMSOracleVCHandleCosts.eca)

Both concrete reductions in the coefficient-budget clause can also run with a log on the shared oracle. The batch game includes constituent checks in the prefix and enters the designated test at `ListVer`. The aggregate-UF game enters at the final `AKey`. The two score equalities preserve their respective win probabilities. A supplied predicate identifies coefficient queries, and `total_distinct` adds only inputs first seen during the designated test. The applicable numerical cap is a bound on the resulting prefix set. [Batch and aggregate-UF accounting](proof/STMSOracleVCBatchBudget.eca)

The theorem `modular_iii_sampled_lottery` applies modular (iii) and substitutes the concrete lottery equivalence. Its left-hand side is the original paper UF experiment. The extraction, binding, AVK-CR, batch and aggregate-UF terms keep their coefficients. Separate public membership and projection implementations supply the standalone lottery’s combined tests interface. [Six-term sampled-source corollary](proof/STMSOracleVCLotteryComposition.eca)

The lemma `extracted_lottery_source` proves equality of the ordinary games for the **actual** `HandleUG(ExtractedSlots(...,PaperUFAdapter(A)))` in modular (iii). The inner UF and outer lottery adapters keep separate abort states. The proof couples the registered keys, weights, PS trace and trapdoor, reveals, candidate, extraction and final checks. It assumes the same honestly sampled VC parameters and stateless VC setup. The game-level lemma `source_position_limit` proves $N\le N_{\max}$, including on rejected declarations. [Concrete source and position proofs](proof/STMSOracleVCLotteryExtracted.eca) · [Ordinary source coupling](proof/STMSOracleVCLotterySource.eca)

The lemma `ordinary_query_transfer` equates the probability of **any event** on the win bit and the distinct lottery-query set across the two ordinary games. It logs raw lottery reads of the extracted reduction after the abort check, including augmented PS setup, verification and extraction. The union includes the finalizer’s hash inputs. This is the paper’s complete log when MS, commitment and hash key generation use only auxiliary oracles, and lottery evaluation makes the keyed random-oracle query. The corollary `native_query_budget` transfers any $Q_{\mathsf{lot}}$ upper bound on this log. [Ordinary query-budget proof](proof/STMSOracleVCLotteryQueries.eca)

For an adversary already supplied as a rewindable step program, the ordinary abort monitor has the same outcome as the standalone checked driver. Their lottery-query sets agree, and the standalone declared-position bound counts the first proposed weights even when rejected. The proof covers an empty reveal response and in-range corruption before generation separately. [Checked-driver monitor proof](proof/LotteryPaperMonitor.eca)

For every supplied step program, `machine_ungrind_win` proves that the modular and standalone paper games give it the same success probability. The position and distinct-query budgets also transfer from the modular game. The theorem `modular_ungrind_ro_bounds` therefore gives the modular game the standalone four-term bound under the paper lottery component and rewindability hypotheses. [Game and budget equivalence](proof/STMSOracleVCLotteryMachine.eca) · [Four-term bound for the modular lottery game](proof/STMSOracleVCLotteryMachineBounds.eca)

**Representation assumption for modular (iii).** For every paper PPT adversary $A$ and every admissible choice of components, the constructed lottery reduction $B_{\mathrm{lot}}(A)$ has a PPT implementation in the rewindable lottery interface. Its forward execution can be coupled to the ordinary reduction through both the weight and forgery phases, with the same declarations, submissions, observable oracle interaction and aborts. This includes the first proposed position count even on rejection, and the set of distinct lottery queries through final verification. At each replay point the implementation can save and restore its private state and resume with the prescribed oracle interfaces.

EasyCrypt takes this implementation as the module `As`. Given the phase contracts, rewindability, budgets and component hypotheses, `represented_modular_iii_ro_bounds` bounds the original paper UF experiment by the first five modular terms plus the four RO terms, with the replay collision charged to paper AVK-CR. Applying the corollary to every paper PPT adversary uses the representation assumption above. The original reduction still has to satisfy the claimed $N$ and $Q_{\mathrm{lot}}$ bounds. [Combined theorem and phase contracts](proof/STMSOracleVCRepresentedComposition.eca)

The lemma `lottery_binding_avk` constructs the AVK adversary and equates its win probability to that of a lottery binding adversary with separate private state. It runs full STMS setup and the paper’s two AVK checks. In `modular_ungrind_ro_avk_bounds`, the binding adversary is the exact `SharedReplay` used by the four-term RO theorem. The bound expresses its term as $\sqrt{Q_{\mathsf{lot}}\Pr[\mathrm{AVK\text{-}CR}]}$. This version assumes that completing full STMS setup terminates and preserves the state the replay reads, including the public component state it shares with setup. [Binding-to-AVK proof](proof/STMSOracleVCLotteryBinding.eca) · [RO bound with the paper AVK game](proof/STMSOracleVCLotteryMachineBounds.eca)

For the last term of (iii), `reveal_candidate` couples the signer’s reveal calls to the lottery challenger’s log. The lemma `real_lottery_ungrindability` charges the remaining all-counted witnesses to this reduction with coefficient one. This completes the oracle-aware UF bound. [Lottery reduction and final theorem](proof/STMSOracleVCLottery.eca)

The RO instantiation uses the same independently sampled lottery and auxiliary tables on both sides. Its commitment is the modular registry key, and the standalone source’s full final verification agrees with the modular finalizer from the same state and submission. [Oracle setup, commitment, and final verification](proof/STMSOracleVCLotteryRO.eca)

The existing Schnorr instantiation applies an earlier lottery theorem to its own scheduler. [Standalone source and hypotheses](proof/LotteryPaperBounds.eca) · [Schnorr lottery instantiation](proof/SchnorrSTMSGeneratedLottery.eca)

## Lottery from binding · `thm:lottery-ro-bounds`

**What maps.** `lottery_ro_bounds` has all four terms, including the square-root binding loss `sqrt(Q_lot · Adv^Binding)`. Q_lot counts the distinct raw lottery queries of the real game, finalization included (`ug_qlot`), as in the paper.

Paper: `appendix/appendixF-lottery-games.tex` · [Proof](proof/LotteryBounds.eca)

Both bounds cover $M\ge1$. `CommitmentBounds.lottery_ro_bounds` takes a commitment setup distribution, an arbitrary digest type, a deterministic map on key lists and stakes, and the context encoding. A defined commitment must produce a valid context. Instantiating these parameters with `VC.dsetup` and `STMS.AKey` recovers the STMS games. [Generic binding game](proof/LotteryCommitFix.eca) · [Registry game equivalence](proof/STMSMachineBridge.eca)

The paper-game statement is `LotteryPaperBounds.paper_lottery_ro_bounds`. Both membership and projection query the shared auxiliary oracle. Commitment setup and evaluation use the same oracle, including when the binding reduction restores a saved declaration and evaluates the two openings. For any lossless auxiliary-oracle distribution, the checked inequality is

$$
\Pr[\mathrm{UnGrind}]\le
\sqrt{Q_{\rm lot}\Pr[\mathrm{Binding}]}
+\Pr[\mathrm{ProjCanon}]
+NQ_{\rm lot}\Pr[\mathrm{ProjPred}]
+Q_{\rm lot}\,\mathrm{BT}(n,\phi(\alpha),t).
$$

Each probability includes the auxiliary-oracle draw. The budget counts distinct lottery queries in the source, including final verification. The binding proof uses adversary snapshots and termination of the replay loop used by the public reduction. EasyCrypt transfers that termination to each conditional proof. [Paper-game binding theorem](proof/LotteryPaperBounds.eca) · [Replay and budget transfer](proof/LotteryOraclePointwise.eca) · [Square-root averaging](proof/LotteryExpectation.ec)

**Prediction reduction budgets.** In each run of the sampled Proj-Pred target, the reduction makes at most one target Gen query and no more target Sign queries than the embedded lottery adversary issues Reveal requests. The finalizer adds at most one signing call. A pending Reveal counts as soon as the source emits it, even if the reduction stops before answering. The paper’s abort checks can discard requests and cannot introduce a Reveal. For any cap $R$, the probability of exceeding the resulting target budgets is at most the probability that this invocation of the source issues more than $R$ Reveal requests. The instrumented game has the same success probability as the Proj-Pred term in the four-term theorem. [Resource bounds, overflow and game equality](proof/LotteryPredictionBudget.eca)

## Lottery from fixing · `thm:lottery-ro-fixing`

**What maps.** `LotteryPaperBounds.paper_lottery_ro_fixing` replaces the square-root binding term above with $\Pr[\mathrm{Fix}^{E}]$. All three reductions are fixed before the oracle draw, and the inequality holds for every formal selector $E$. Membership, projection, commitment setup and commitment evaluation have the same oracle access as in the binding bound. [Paper-game fixing theorem](proof/LotteryPaperBounds.eca) · [Aborting source and budgets](proof/LotteryPaperSource.eca)

Paper: `appendix/appendixF-lottery-games.tex` · [Proof](proof/LotteryBounds.eca) · [Selector transfer](proof/LotteryCommitSelector.eca)

**Gaps.** The formal fixing transcript records `Sample` and `Declare`. The reduction samples lottery values internally. The paper’s deterministic reduction calls `Sample(M)`, and its selector sees the logged coins, samples, and auxiliary-oracle queries before the declaration.

The paper-selector corollary, `lottery_ro_fixing_paper_prefix`, remains conditional on two facts about the same logged implementation of `BFix`.

1. Projecting its prefix to the formal observation reproduces the joint distribution of observations and valid openings in the formal game.
2. Given that observation, the extra transcript history gives no further information about the opening.

These obligations belong to the fixing theorem. The binding bound eliminates the selector term.

## Schnorr multisignature · `thm:schnorr-ms-security`

**What maps.** The fixed-group and generated-group results below use the same prime order at a given security parameter. Part (ii) covers both aggregate-key and aggregate-signature correctness.

- In (i), `schnorr_sig_proj` proves the honest-projection equation and `schnorr_sig_corr` proves zero correctness error. In (ii), `schnorr_agg_corr` proves zero aggregate-signature error. In (viii), `schnorr_batch` proves zero batch error. The same three zero-error results and the projection equation now also hold when setup samples the public group description, with description-dependent hash keys and native group operations. [Generated-group proofs](proof/SchnorrGenerated.eca)
- In (iv), `paper_schnorr_proj_uf` bounds paper Proj-UF by paper Indv-UF plus paper Proj-Unique. Both reduction adversaries are explicit. `generated_proj_uf` proves the same inequality when the scheme samples the group description. [Fixed-group reduction](proof/SchnorrPaperSecurity.eca) · [Generated-group reduction](proof/SchnorrGeneratedProjUF.eca)
- For (iii), (v), (vi), and (vii), the `paper_schnorr_*_real_budget` corollaries give the paper coefficients. The budget is checked only in the real paper interaction. Repeated adversarial $H_2$ queries each count, signing calls count once, and only fresh original-key generations count. For (iii), (v), and (vii), both signed and absolute DDH versions are checked in the fixed group. [Individual UF, aggregate UF and prediction](proof/SchnorrRealBudget.eca) · [Uniqueness](proof/SchnorrPaperSecurity.eca)

The paper returns an optional verification key from Gen. `option_projection_split` states (iv) with that interface for the source and both targets. For any adversary output type, `to_core_session` and `from_core_session` preserve the output, challenger state and shared oracle in both directions. Corrupting a never-generated handle makes subsequent Gen calls return `None`. Corrupting an already-generated handle preserves its original key. [Oracle correspondence and part (iv)](proof/SchnorrOptionGames.eca)

In (iv), `projection_target_budgets` transfers all three bounds from the original real Proj-UF session to both explicit targets. Fresh generations and adversarial $H_2$ queries agree exactly. The target forwards at most as many signing calls because its guard can filter the rejected call. Each reduction invokes the adversary once. The uniqueness budget is taken before the two terminal verifications. [Resource transfers](proof/SchnorrProjectionBudget.eca)

**Composing (iv) with (iii) and (vi).** `paper_projection_uf_to_ddh` takes one budget hypothesis on the original optional-Gen adversary in `OptionProjectionSession`. Write $G=Q_{\rm gen}$, $S=Q_{\rm sign}$, and $C=Q_{\rm chal}$. For the explicit reduction $B$ defined by `ProjectionDDH`, EasyCrypt proves

$$
\Pr[\mathsf{Proj\text{-}UF}(A)] \le
\frac{C+1+S(C+S)}q
+G\left(\operatorname{Adv}^{\mathsf{DDH}}(B)+\frac{C+2}q\right)
+\frac{C+2}q.
$$

The final term comes from projection uniqueness. The DDH advantage is the absolute difference of the real and random probabilities with the same group sampler as the source. The theorem assumes injective encoding on group members, finite sampler support at the chosen security parameter, and adversary termination on lossless oracles. `paper_projection_target_budgets` also states the three budget bounds directly for both optional-interface targets. [Composed theorem and target budgets](proof/SchnorrProjectionSecurity.eca)

For (iii) and (vii), `generated_uf` and `generated_pred` prove the bounds for the paper games using the same group sampler as ordinary DDH. The absolute value is outside both sampled-group experiments. The reductions receive group elements, and the budget is measured on the real paper interaction. The finite support of group generation is explicit at a fixed security parameter. [Generated-group security theorems](proof/SchnorrGeneratedSecurity.eca)

For (v), `generated_agg_uf` gives the same DDH bound as (iii) for a paper aggregate forgery. The reduction selects an honest, unsigned constituent, uses the signature at its position in the submitted list, and preserves the three real-game budgets. The comparison samples the shared oracle eagerly over the bounded input domain during the proof. [Generated aggregate theorem](proof/SchnorrGeneratedAggregate.eca)

For (vi), `generated_proj_unique` proves the same $(Q_{\mathrm{chal}}+2)/q$ bound directly in the paper experiment with a sampled group. The uniqueness proof uses an eager $H_1$ table on the bounded input domain and a lazy $H_2$. [Generated-group uniqueness](proof/SchnorrGeneratedUnique.eca)

All five quantitative parts (iii)–(vii) also hold in one generated-group model with both oracles lazy. The lemma `same_rom` transfers any Boolean experiment between the two oracle implementations, including the experiment that measures the uniqueness budget. The paper-game corollaries for (iv) and (vi) are `uniform_proj_uf` and `uniform_proj_unique`. [Common oracle and corollaries](proof/SchnorrGeneratedROM.eca)

Parts (i), (ii), and (viii) also check with the same `UniformRO`. The lemma `uniform_sig_proj` identifies the projection with the power of the actual cached $H_1$ answer, and `uniform_sig_corr`, `uniform_agg_corr`, and `uniform_batch` give zero error. [Common-oracle correctness and batch proofs](proof/SchnorrGeneratedPerfect.eca)

**Reduction implementations.** In (iv), the paper’s uniqueness reduction generates local keys and signs locally. EasyCrypt’s reduction forwards admissible calls to the honest challenger and records the answers. In (v), the paper’s reduction runs the terminal aggregate checks after it selects a constituent. EasyCrypt proves that aggregate acceptance implies acceptance of the selected constituent, then uses its individual verifier in the DDH reduction. The probability bounds and the budgets used in composition hold for these explicit reductions. Uniform polynomial running time and low-level per-entry sampling costs remain outside the mechanized claims. [Projection reduction](proof/SchnorrGeneratedProjUF.eca) · [Constituent selection](proof/SchnorrGeneratedAggregate.eca)

The two hash keys are sampled independently from separately specified lossless distributions, which include uniform bit-string samplers as a special case.

Paper: `appendix/appendixD-schnorr-ms-proofs.tex` · [Scheme](proof/SchnorrMS.eca) · [Bounds](proof/SchnorrROM.eca)

**Standalone paper games.** `paper_sig_corr_zero`, `paper_avk_corr_zero`, `paper_agg_corr_zero`, and `paper_batch_zero` give zero error for any adversary in the paper’s abort-on-failed-signing-query experiments. On a legal run, the adapter preserves the output and all oracle answers. After a failed check it suppresses the final test in the comparison game, yielding equality of success probabilities. [Paper-game theorems](proof/SchnorrPaperPerfect.eca)

**End-to-end STMS corollary.** `sampled_schnorr_paper_end_to_end` bounds the original paper UF adversary against a Schnorr scheme that samples its group at setup. Each of the two DDH reductions runs in the ordinary generated-group experiment. The right-hand side contains PS extraction, three VC-binding probabilities (one under a square root), the aggregate and projection-prediction DDH advantages, explicit Schnorr errors, and the lottery binomial tail. The equality `sampled_blot_driver` connects the actual lottery adversary to the scheduler whose calls were counted. [Final statement and execution equality](proof/SchnorrSTMSGeneratedFinal.eca)

The corollary assumes finite support for group generation at the chosen security parameter, a common scalar order $q$, and fixed budgets for the adversary, proof system and extractor. With nonnegative phase budgets $A,P,X$, the aggregate reduction needs $Q_{\rm gen}\ge n_{\max}$, $Q_{\rm sign}\ge 2\max(0,n)A$, and $Q_{\rm chal}\ge 2A+2X+\max(1,2\max(0,t))P$. Write $D=\mathtt{budget\_stride}$ and $C=(2\max(0,t)+2)(7D+2)$. The lottery reductions need $Q_{\rm chal}\ge C$, $Q_{\rm sign}^{\rm pred}\ge7D$, $Q_{\rm lot}\ge7D+\max(0,t)$ and $n_N\ge n_{\max}$. These limits discharge all query-overflow terms. The final statement also specifies the component correctness, encoding and setup hypotheses. The fixed-group corollaries remain available in signed and absolute forms. [Aggregate counts](proof/SchnorrSTMSGeneratedBounded.eca) · [Lottery counts](proof/SchnorrSTMSGeneratedLotteryCaps.eca) · [Fixed-group corollaries](proof/SchnorrSTMSPaperUF.eca)

## RO hash unpredictability · `thm:ro-hash-unpredictable-outputs`

**What maps.** `KeyedHash.ro_hash_unpredictable_outputs_real_budget` proves the paper’s normalized RandExt bound $|2\Pr[\mathrm{win}]-1|\le Q_{\mathrm{lot}}\Pr[\mathrm{ProjPred}]$. Its query budget counts distinct adversarial hash inputs in the real execution and excludes the challenger’s internal evaluations. Both the inner encoding and its public applicability test take the verification key. The decoder recovers the projection, and different indices need distinct encodings only for a fixed key, message and projection. The oracle and ideal challenge use the same sampler on an arbitrary output type. Taking it uniform gives the paper’s finite range. [General theorem and reduction](proof/HashRandKeyed.eca)

The stronger `HashOracleSecurity.ro_hash_unpredictable_outputs` proves the same normalized inequality when both MS membership and projection consult the shared auxiliary oracle. The source and the explicit prediction reduction receive ordinary queries and public parameters. For the proof, a second experiment carries the auxiliary table with the MS parameters. EasyCrypt proves equality of source success, the real-game query-budget event, and prediction success across the two experiments. [Public theorem](proof/HashOracleSecurity.eca) · [Source and budget transfers](proof/HashOracleSource.eca) · [Prediction transfer](proof/HashOraclePrediction.eca)

The eager oracle table uses the finite set of possible input strings at a fixed security parameter under the paper’s length bounds. The STMS corollary specializes the theorem to its own encoding and the integer lottery range. [STMS specialization](proof/HashRandRO.eca)

Paper: `appendix/appendixA-primitive-details.tex`

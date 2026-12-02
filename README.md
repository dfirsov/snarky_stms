# Snarky STMS — EasyCrypt formalization

Machine-checked formalization in [EasyCrypt](https://github.com/EasyCrypt/easycrypt)
of the modular stake-based threshold multisignature (STMS) construction from the
manuscript *Every Draw Counts: Implementing and Formally Proving Modular and
Adaptively Secure Stake-Based Threshold Multisignatures* (earlier titles: *Snarky Stakes*, and *Modular
Stake-Based Threshold Multisignatures with Adaptive Security*).

## Paper theorems in EasyCrypt

The table uses the manuscript’s LaTeX labels at Overleaf revision `e3770ab`.
Each link opens the EasyCrypt declaration for that probability statement.
In the bounds, `let adv_…` identifies the game and the concrete reduction whose
advantage appears in the final inequality. The enclosing sections supply the
component contracts and adversary hypotheses.

| Paper theorem | Part | EasyCrypt lemma |
| --- | --- | --- |
| `thm:stms-modular-security` | (i) | [`stms_modular_avk_correctness`](proof/STMSOracleVCScheme.eca#L193) |
|  | (ii) | [`stms_modular_aggregate_correctness`](proof/STMSOracleVCModularCorrectness.eca#L137) |
|  | (iii) | [`stms_modular_unforgeability`](proof/STMSOracleVCLottery.eca#L1154) |
|  | (iv) | [`stms_modular_avk_collision_resistance`](proof/STMSOracleVCScheme.eca#L250) |
| `thm:lottery-ro-bounds` | — | [`lottery_ungrindability_from_binding`](proof/LotteryPaperBounds.eca#L139) |
| `thm:lottery-ro-fixing` | — | [`lottery_ungrindability_from_fixing`](proof/LotteryPaperBounds.eca#L80) |
| `thm:schnorr-ms-security` | (i) | [`schnorr_individual_correctness`](proof/SchnorrPaperPerfect.eca#L59) |
|  | (ii) | [`schnorr_aggregate_correctness`](proof/SchnorrPaperPerfect.eca#L236) |
|  | (iii) | [`schnorr_individual_unforgeability`](proof/SchnorrGeneratedSecurity.eca#L43) |
|  | (iv) | [`schnorr_projection_unforgeability`](proof/SchnorrOptionGames.eca#L274) |
|  | (v) | [`schnorr_aggregate_unforgeability`](proof/SchnorrGeneratedAggregate.eca#L272) |
|  | (vi) | [`schnorr_projection_uniqueness`](proof/SchnorrGeneratedROM.eca#L234) |
|  | (vii) | [`schnorr_projection_unpredictability`](proof/SchnorrGeneratedSecurity.eca#L108) |
|  | (viii) | [`schnorr_batch_soundness`](proof/SchnorrPaperPerfect.eca#L187) |
| `thm:ro-hash-unpredictable-outputs` | — | [`ro_hash_randomness_from_projection_unpredictability`](proof/HashOracleSecurity.eca#L50) |

For Schnorr (i), one lemma gives both the honest-signature projection and zero
individual correctness error. Part (ii) gives zero error in both aggregate
correctness games. The DDH advantages in (iii), (v), and (vii) use the same
group generator as the signature scheme.

The lottery fixing result quantifies over selectors of the formal observation.
Using an extractor on the paper’s full prefix requires the two selector-transfer
premises. Uniform polynomial running times and some reduction cost clauses are
outside these probability statements. The comparison records the precise
hypotheses and the separately proved query bounds.
[Paper and EasyCrypt comparison](EASYCRYPT_PAPER_STATEMENTS.md)

## Installation

The proofs are checked in this configuration (Linux, x86-64):

| Tool | Version |
|------|---------|
| OCaml | 5.2.1 (opam switch) |
| EasyCrypt | tag `r2026.09` |
| Why3 | 1.8.2 (installed with EasyCrypt) |
| Alt-Ergo | 2.6.3 |
| Z3 | 4.12.6 |
| CVC4 | 1.8 |

The tested EasyCrypt build is commit `311ba5d`. It differs from `r2026.09`
only in EasyCrypt's Dockerfile.

The proofs call `smt` without naming a prover, so EasyCrypt runs its
default provers: Z3, CVC4 and Alt-Ergo, and also E and Yices if they are
installed. CVC5 is not among them, so these proofs need CVC4, even though
EasyCrypt's own README recommends CVC5. Other solver versions, or only
some of the three solvers, may make `smt` calls fail.

```sh
# OCaml switch
opam switch create ec ocaml-base-compiler.5.2.1
eval $(opam env --switch=ec)

# EasyCrypt r2026.09 and Alt-Ergo 2.6.3
opam pin -yn add easycrypt https://github.com/EasyCrypt/easycrypt.git#r2026.09
opam install alt-ergo.2.6.3 easycrypt

# Z3 4.12.6 (the z3-solver package installs the z3 binary)
uv tool install z3-solver==4.12.6.0   # or: pipx install z3-solver==4.12.6.0

# CVC4 1.8: download cvc4-1.8-x86_64-linux-opt from
# https://github.com/CVC4/CVC4/releases/tag/1.8 and put it on PATH as cvc4

# Register the solvers with Why3
easycrypt why3config
easycrypt config   # should list Alt-Ergo@2.6.3, CVC4@1.8.0, Z3@4.12.6
```

The rewinding library in `deps/rewinding` (Firsov and Unruh; see its
README) is vendored, with a small change for `r2026.09`. It is used for
[lem:fixing-from-binding].

## Checking

```
make check                          # easycrypt on PATH
make check EC=/path/to/easycrypt    # otherwise
```

`make check` compiles the vendored dependencies and proofs in Makefile order.
To check the sampled-group Schnorr execution proof and final paper-UF
corollary on their own, run `make check-sampled-schnorr`. Python 3 assembles
the execution stages under `_build/`. EasyCrypt checks the same proof scripts
against the fixed-group and sampled-group implementations. For interactive use,
`easycrypt.project` includes the generated source directory on the load path.

The two generated-group DDH advantages appear directly in the
[sampled-group corollary](proof/SchnorrSTMSGeneratedFinal.eca). The fixed-group
signed variants and their averaging arithmetic are described in
[COMPOSITION.md](COMPOSITION.md).

## Scope (from the paper)

The lottery and end-to-end Schnorr bounds cover explicit bounded machines.
The generic lottery bounds allow commitment setup, commitment evaluation,
MS message membership and signature projection to query the shared auxiliary
oracle. Modular STMS permits an oracle-aware VC. The standalone hash and lottery reductions use aborting
prediction challengers. Both lottery theorems measure their budgets on the
aborting source. The comparison records the scope of the fixing selector.
[EASYCRYPT_PAPER_STATEMENTS.md](EASYCRYPT_PAPER_STATEMENTS.md)

- **STMS syntax and games** ([sec:stms-model], [app:stms-model-details]): adaptive game with `SetW`, `Gen`,
  `Corrupt`, `Sign`; finalizers `α-UF-CMA`, `β-AGG-CORR`, `AVK-CORR`, `AVK-CR`.
- **Modular construction** `STMS[MS, Hash, VC, PS]` ([sec:stms-construction]): projected
  multisignature, keyed lottery hash, vector commitment to the registry,
  proof system for the eligibility relation `RS_STMS`.
- **Component notions** ([app:primitive-details]): MS correctness, batch soundness, AGG-UF,
  PROJ-UNIQUE / PROJ-PRED, hash randomness (RandExt), VC binding,
  straight-line PS extraction.
- **Main reductions** ([thm:stms-modular-security] (i)–(iv)) and the lottery grinding
  resistance notion `α-UnGrind` ([app:lottery-games]). Parts (i) and (ii) are proved
  both as stated, under the standing perfect VC correctness and PS
  completeness ([sec:component-correctness]), and without these
  assumptions, with a VC-correctness and a PS-completeness term.
- **Hash randomness in the random-oracle model** ([thm:ro-hash-unpredictable-outputs]):
  `Adv^RandExt <= Q_lot · Adv^PROJ-PRED`, with the reduction B explicit,
  for adversaries that run the public MS and Hash algorithms; and part (ii)
  with this bound plugged in ([sec:stms-lottery-lemmas]): the correctness term
  `Q_gen · Q_lot · Adv^PROJ-PRED`.
- **Lottery grinding in the random-oracle model** ([thm:lottery-ro-fixing],
  [thm:lottery-ro-bounds]): Game UnGrind is bounded by the fixing (or
  binding) advantage, Proj-Canon, `N · Q_lot · Adv^Proj-Pred`, and the
  counting term `Q_lot · Pr[Bin(n, phi(alpha)) >= t]`
  ([eq:public-cumulative-lottery]), with the budgets `Q_lot` and `N`
  stated on Game UnGrind itself. Both are mechanized for the commitment
  `Com = STMS.AKey` and for adversaries that are stoppable machines run by
  `Drive`.
- **Schnorr multisignature** ([thm:schnorr-ms-security] (i)–(viii)): the
  perfect parts (i), (ii), (viii) for every oracle function, and the
  computational parts (iii)–(vii) in the random-oracle model, with the
  paper's bounds term for term. The group is fixed and the DDH advantage
  is the absolute difference of the two DDH experiments.
- **End-to-end Schnorr composition:** `SchnorrSTMSFinal.schnorr_end_to_end_vc_ddh_security`
  combines the original STMS game, its concrete scheduler execution, lottery
  security, and all three Schnorr component bounds. It derives the exact
  reduction query counts and termination from explicit local kernel contracts.
  The resulting bound uses PS extraction, VC binding, DDH, and the lottery
  tail. Its scope is ordinary runners of explicit resumable models; VC and PS
  remain abstract. See [`COMPOSITION.md`](COMPOSITION.md) for the formula,
  hypotheses, and validation status.
- **Commitments in the lottery** ([app:lottery-games]): the aggregate key as a
  commitment is binding from AVK-CR and VC position binding ([lem:akey-commitment]),
  and commitment fixing follows from binding by rewinding,
  `Adv^FIX <= sqrt(Q_dec · Adv^BINDING)` ([def:com-fixing], [lem:fixing-from-binding]).

## Layout

| File | Paper | Contents |
|------|-------|----------|
| `proof/MultiSig.eca` | [sec:preliminaries-overview], [sec:ms-component] | projected MS syntax; Game MS with SIG-CORR, AGG-CORR, AVK-CORR, BATCH, INDV-UF, PROJ-UF, AGG-UF, PROJ-UNIQUE, PROJ-PRED |
| `proof/HashScheme.eca` | [sec:hashing-schemes] | keyed hashing scheme; collision resistance |
| `proof/VectorCommitment.eca` | [app:primitive-details] (VC) | abstract static VC; correctness, position binding; perfect correctness gives zero correctness advantage (`corr_perfect`) |
| `proof/ProofSystem.eca` | [sec:proof-system-syntax] | relation schemes, proof systems; completeness; straight-line extraction from the H_PS trace |
| `proof/STMSDef.eca` | [sec:stms-model], [app:stms-model-details] | generic STMS syntax; adaptive game with α-UF-CMA, β-AGG-CORR, AVK-CORR, AVK-CR |
| `proof/STMSConstruction.eca` | [sec:stms-construction], [app:stms-construction-conventions], [sec:hashing-unpredictable-outputs], [sec:lottery-game] | `STMS[MS, Hash, VC, PS]`, relation `RS_STMS`, RandExt, UnGrind, commitment binding |
| `proof/STMSAvk.eca` | [thm:stms-modular-security] (i), (iv), [lem:akey-commitment] | AVK-CORR from VC correctness (`avk_corr`), zero under perfect VC correctness (`stms_modular_security_i`, [eq:stms-avk-corr-vc]); AVK-CR from VC binding (`stms_modular_security_iv`), using [lem:threshold-injective] (`threshold_injective`, in `proof/STMSConstruction.eca`); commitment binding from AVK-CR and from VC binding (`akey_commitment`, `akey_commitment_vc`) |
| `proof/STMSUF.eca` | [thm:stms-modular-security] (iii) | α-UF-CMA from extraction, AVK-CR, VC binding, BATCH, AGG-UF, UnGrind (`stms_modular_security_iii`) |
| `proof/STMSCorr.eca` | [thm:stms-modular-security] (ii) | β-AGG-CORR from AVK-CR, hash randomness and the coverage tail under perfect VC correctness and PS completeness (`stms_modular_security_ii`, [eq:stms-modular-aggregate-correctness]); with VC-correctness and PS-completeness terms otherwise (`stms_aggcorr`) |
| `proof/HashRandRO.eca` | [thm:ro-hash-unpredictable-outputs], [sec:stms-lottery-lemmas] | the component oracle split into the lottery oracle H and the family Ω; RandExt (with the algorithms as oracles, `RandExtA`) from PROJ-PRED when `Hash.Eval(hk, z) = H(<hk, z>)` (`ro_hash_unpredictable_outputs`); part (ii) composed with it (`stms_aggcorr_ro_perfect`, `stms_aggcorr_ro`) |
| `proof/HashRandBudget.eca` | [thm:ro-hash-unpredictable-outputs] | `ro_hash_unpredictable_outputs_real_budget` applies the bound from a distinct-query cap in the real RandExt game |
| `proof/LotteryFixSelector.eca` | [def:com-fixing], [thm:lottery-ro-fixing] | deterministic paper-prefix experiment and conditional transfer to every paper selector. `LotteryBounds.lottery_ro_fixing_paper_prefix` applies it to the lottery bound |
| `proof/LotteryRO.eca` | [def:com-fixing], [lem:fixing-from-binding] | Game Fix with a resumable adversary; the binding adversary C that replays from a saved declaration; fixing from binding (`fixing_from_binding`) |
| `proof/Chernoff.ec` | [eq:stms-honest-coverage-tail] | the lower Chernoff tail of the binomial (`binomial_lower_tail`) and the independence, per-index probability and product bounds for independent uniform rows; `STMSCorr.coverage_tail` is proved from them |
| `proof/LotteryCount.ec` | [eq:public-cumulative-lottery] | the counting game: an adversary adaptively places capped binomial lottery queries; total win probability `<= Q · bt(n, φ(α), t)` (`public_cumulative_lottery`) |
| [LotteryOracleBounds.eca](proof/LotteryOracleBounds.eca) | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Sampled four-term bounds with generic oracle-dependent commitments, MS membership and signature projection. The query and position budgets are measured on the public source game. |
| [LotteryPaperSource.eca](proof/LotteryPaperSource.eca) · [LotteryPaperBounds.eca](proof/LotteryPaperBounds.eca) | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Both bounds for aborting UnGrind and ProjPred. The source budgets count declared positions and distinct lottery queries through final verification. |
| `proof/LotteryBounds.eca` | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Game UnGrind with a stoppable adversary run by `Drive`, equal to the step-machine game `UGS` (`ungrind_ugs_pr`), whose table of H holds exactly the lottery queries of Game UnGrind (`ungrind_ugs`); the fixing adversary B_fix, B_can, B_pp; hops G1 (fixing, `hop_fix`), G2 (canonicity, `hop_canon`), G3 (projection prediction, `hop_pred`: a guessed signer and lottery query, coupled step by step with Proj-Pred(B_pp)) and G4 (counting, `hop_count`, through the counting adversary of `LotteryCount.ec`); B_fix declares at most Q_lot contexts (`bfix_qdec`); `lottery_ro_fixing` and `lottery_ro_bounds` for Game UnGrind |
| `proof/SchnorrMS.eca` | [sec:schnorr-ms], [thm:schnorr-ms-security] (i), (ii), (viii) | the compact Schnorr-style MS on a prime-order cyclic group, with H_1, H_2 keyed hashes on one component oracle; perfect individual correctness and the honest projection `enc(H_1(m)^sk)` (`schnorr_sig_corr`, `schnorr_sig_proj`), perfect aggregate correctness (`schnorr_agg_corr`) and perfect batch soundness (`schnorr_batch`), for every oracle function. The computational parts (iii)–(vii) are in `SchnorrROM.eca` |
| `proof/SchnorrROM.eca` | [thm:schnorr-ms-security] (iii)–(vii) | H_1, H_2 as a lazily sampled random oracle (`SRO`; H_1 uniform on G \ {1}, H_2 uniform on Z_q); Chaum–Pedersen uniqueness (`cp_unique`: a false statement has at most one accepting challenge); projection uniqueness `Adv^Proj-Unique <= (Q_chal + 2)/q` (`schnorr_proj_unique`); individual unforgeability under DDH, `Adv^Indv-UF <= (Q_chal + 1 + Q_sign (Q_chal + Q_sign))/q + Q_gen (Adv^DDH + (Q_chal + 2)/q)` (`schnorr_indv_uf`); projection unforgeability `Adv^Proj-UF <= Adv^Indv-UF(A) + Adv^Proj-Unique(C_uniq)` ([lem:ms-projection-security] (i), `schnorr_proj_uf_red`) and with both bounds substituted (`schnorr_proj_uf`); aggregate unforgeability with the bound of (iii), via a reduction to Indv-UF that selects the constituent and PROM's `RO_LRO` (`schnorr_agg_uf_red`, `schnorr_agg_uf`); projection unpredictability under DDH, `Adv^Proj-Pred <= Q_sign (Q_chal + Q_sign)/q + Q_gen (Adv^DDH + 3/q)` (`schnorr_proj_pred`) |
| `proof/FixMath.ec` | [lem:fixing-from-binding] | probability facts of that proof: a most likely opening exists, b² ≤ d, Jensen, Cauchy–Schwarz |
| `proof/STMSCorrBudget.eca` | correctness-budget normalization | Passive real-experiment KGen counting, universal budget wrapper, probability-preserving transfer, and `stms_modular_security_ii_real_budget` with unchanged constants |
| `proof/STMSCorrAbort.eca` | correctness game adaptation | Absorbing failed-check game, public-interface adapter, its composition with budget normalization, and forwarded-call bounds; uses the formal SIGN domain check |
| `proof/STMSPaperGames.eca` | paper-game fidelity | Paper SIGN exposure, exact aggregate/AVK correctness transfers, UF containment with the paper's `mdom` check, UnGrind abort transfer, budget composition, and forwarded-call bounds |
| `proof/MSPaperGames.eca` | paper-game fidelity | Abort-to-continuation transfers for aggregate/individual/projection UF, projection prediction, and projection uniqueness |
| `proof/SchnorrPaperGames.eca` | paper-game fidelity | Exact abort-to-continuation transfer for the existing Schnorr canonicity game |
| `proof/DDHGapAveraging.ec` | generated-group lifting arithmetic | Signed-gap expectation bounds and the square-root binding term; the connection to uniform generated-group executions is described in COMPOSITION.md |
| `proof/Consistency.ec` | — | models of all global axioms, every axiom proved: `LotteryBounds` and `SchnorrMS` separately, and `SchnorrSTMSFinal` (the combined Schnorr STMS chain), in which `combined_end_to_end` also discharges every premise of the final theorem |
| `proof/SchnorrCanon.eca` | [lem:ms-projection-canonicity] (ii) | Schnorr canonicity for lists of adversarial keys, bound `(Q_chal + k)/q`; equivalence with an oracle-only finalizer |
| `proof/SchnorrOracle.eca` | composition support | Whole-experiment finite eager/lazy oracle equivalence; aggregate-unforgeability, projection-prediction, and canonicity bounds for `Fixed` |
| `proof/Resumable.ec` | composition support | Explicit-state bounded execution, exact snapshots, ordinary/resumable execution equivalence, and termination including resumed execution |
| `proof/STMSMachines.eca` | composition support | Typed ordinary runners for explicit-state adversary, PS, and extractor models; `MachineBlot` instantiation and termination lemmas; the `Blot`/`Drive` equivalence is proved for Schnorr in `SchnorrSTMSExecution` |
| `proof/STMSMachineBridge.eca` | composition support | Concrete nested scheduler, kernel refinements and rewindability; lottery-reduction oracle forwarding; full Schnorr execution equivalence proved in SchnorrSTMSExecution |
| `proof/STMSMachineSigning.eca` | composition support | Signing-slot and complete signing-row refinements, with registry and trace preservation |
| `proof/STMSMachineRelation.eca` | composition support | Complete raw-oracle relation-evaluation refinement |
| `proof/STMSMachineTermination.eca` | composition support | Inactive driver phases halt; signing-row and relation-evaluation termination |
| `proof/STMSMachineScheduler.eca` | composition support | Phase/rank progress and all-memory termination of scheduler `advance`, `init`, and `next` |
| `proof/STMSMachineRun.eca` | composition support | Global progress across scheduler suspensions and responses |
| `proof/STMSMachineDriver.eca` | composition support | Driver progress and losslessness, including the weight handshake and finalizer |
| `proof/STMSMachineFixing.eca` | composition support | All-memory termination of the actual fixing-game loop, supplying the scheduler's `As_ll` premise |
| `proof/STMSMachineExecution.eca` | composition support | Exact extractor-kernel execution equivalence with the scheduler's raw-query/resumption helpers, including traces and fuel exhaustion |
| `proof/STMSMachineExtractor.eca` | composition support | Extractor phases through actual scheduler control steps, setup-to-adversary initialization, extraction result decoding, and emitted requests/output |
| `proof/STMSMachineWeights.eca` | composition support | Weight-selection queries, complete kernel execution, weight validation, adversary/registry state correspondence, and emitted weights |
| `proof/STMSMachineSetup.eca` | composition support | Original `MachineBlot.setw` equivalent to initialized scheduler setup and weight selection with one adversary initialization |
| `proof/STMSMachineForge.eca` | composition support | Forge-stage key-generation and corruption requests through actual scheduler control steps, including registry and continuation frames |
| `proof/STMSMachineSigningFixed.eca` | composition support | Signing-row refinement with a shared fixed oracle, including continuation frames and concrete Schnorr applicability |
| `proof/STMSMachineForgeStep.eca` | composition support | All adversary request types, complete forge kernel loop, initialization, and equivalence with the ordinary runner |
| `proof/STMSMachineFinalize.eca` | composition support | Actual forge/verification exits and extraction from the existing initialized snapshot |
| `proof/SchnorrSTMSVerify.eca` | composition support | Concrete verification, relation queries, extraction, and final submission |
| `proof/SchnorrSTMSCompose.eca` | composition support | Original `MachineBlot.forge` equivalent to the complete phase runner |
| `proof/SchnorrSTMSUnGrind.eca` | composition support | Complete original UnGrind game equivalent to the proof-only phase adapter; full Drive bridge proved in SchnorrSTMSExecution |
| `proof/SchnorrSTMSTermination.eca` | composition support | Concrete Schnorr fixing-loop termination from kernel and key-sampling losslessness |
| `proof/SchnorrSTMSBatch.eca` | composition support | Exact pending outputs, batched output invariant, request servicing, and `Drive.forge` refinement to the batched runner |
| `proof/SchnorrSTMSFlat.eca` | composition support | Asynchronous proof flattening batched scheduler loops into individual steps, preserving request order and final output |
| `proof/SchnorrSTMSRotation.eca` | composition support | Loop rotation placing request servicing after each individual step, proved equivalent to the actual batched runner |
| `proof/SchnorrSTMSMicro.eca` | composition support | Raw, generation, and corruption phase handlers equivalent to individual scheduler steps, including suspended responses and exact transition-budget consumption |
| `proof/SchnorrSTMSMicroSign.eca` | composition support | Complete signing request refinement to scheduler steps, including rejected requests, all row slots, trace preservation, and signing entry/exit |
| `proof/SchnorrSTMSMicroForge.eca` | composition support | Complete adversary phase through scheduler steps, preserving registry/oracle state and consuming one adversary transition per request |
| `proof/SchnorrSTMSMicroRelation.eca` | composition support | Complete verification relation-evaluation request through scheduler steps, including the slot loop, suspended hashes, and return to the verification kernel |
| `proof/SchnorrSTMSMicroVerify.eca` | composition support | Complete verification phase through scheduler steps, covering raw queries, setup, relation evaluation, and exact verification transition-budget consumption |
| `proof/SchnorrSTMSMicroExtract.eca` | composition support | Extractor loops for setup and final extraction through scheduler steps, preserving state and exact extractor budget consumption |
| `proof/SchnorrSTMSMicroCompose.eca` | composition support | Original MachineBlot forging equivalent to composed scheduler-step phases through verification and extraction |
| `proof/SchnorrSTMSStateLoop.eca` | composition support | State-based stopping loop equivalent to flat and batched scheduler execution, preserving decoded forgery output from pending states |
| `proof/SchnorrSTMSMicroProgress.eca` | composition support | Signing-step frame and progress facts transported through checked refinements, for flattening structured phase loops |
| `proof/SchnorrSTMSSigningLoop.eca` | composition support | Checked flattening of signing slots and the complete signing row, with asynchronous coupling by slot-index increments |
| `proof/SchnorrSTMSSigningRequestLoop.eca` | composition support | Every adversary request equivalent to a flat step loop ending on return to the adversary kernel, including exact budget consumption |
| `proof/SchnorrSTMSForgeLoop.eca` | composition support | Complete adversary phase equivalent to one flat scheduler-step loop, grouped by exact adversary transition-budget decrements |
| `proof/SchnorrSTMSRelationLoop.eca` | composition support | Relation-slot loop equivalent to individual scheduler steps, grouped by completed slot indices |
| `proof/SchnorrSTMSRelationRequestLoop.eca` | composition support | Complete relation evaluation equivalent to a flat scheduler loop returning to the verifier kernel |
| `proof/SchnorrSTMSVerificationRequestLoop.eca` | composition support | Every verifier request equivalent to a flat scheduler loop with exact transition-budget consumption |
| `proof/SchnorrSTMSVerificationLoop.eca` | composition support | Complete verifier phase equivalent to one flat scheduler-step loop, grouped by verifier budget decrements |
| `proof/SchnorrSTMSExtractorLoop.eca` | composition support | Final extractor phase equivalent to one flat scheduler-step loop |
| `proof/SchnorrSTMSPhaseExit.eca` | composition support | Checked terminal states and final-output initialization at each forging-phase boundary |
| `proof/SchnorrSTMSPhaseState.eca` | composition support | Flat phase bodies and complete final extraction equivalent to the scheduler stopping loop |
| `proof/SchnorrSTMSPhaseJoin.eca` | composition support | All forging phases joined into the scheduler stopping loop, preserving the final submission |
| `proof/SchnorrSTMSStateForge.eca` | composition support | Original Schnorr forging execution equivalent to the resumed flat scheduler, preserving the submission and trace |
| `proof/SchnorrSTMSSetupLoops.eca` | composition support | Setup extractor loop flattened and weight-selection scheduler progress checked |
| `proof/SchnorrSTMSWeightsLoop.eca` | composition support | Complete weight-selection phase equivalent to a flat scheduler loop with exact transition-budget consumption |
| `proof/SchnorrSTMSSetupState.eca` | composition support | Setup phase transitions and weight-selection continuation connected to the scheduler stopping loop |
| `proof/SchnorrSTMSSetupJoin.eca` | composition support | Complete scheduled setup equivalent to initialization followed by the flat scheduler, ending at weight output |
| `proof/SchnorrSTMSSetupSafety.eca` | composition support | Setup execution preserves its phase states and exposes only raw hash requests before weight output |
| `proof/SchnorrSTMSDriveRotation.eca` | composition support | Driver setup-loop transition moved to its end by checked loop reordering |
| `proof/SchnorrSTMSDriveSetup.eca` | composition support | Driver setup requests matched to scheduler batches, with its weight transition delayed to the end |
| `proof/SchnorrSTMSSetupBatches.eca` | composition support | Driver setup batches and ordinary scheduled setup agree through the weight-output boundary |
| `proof/SchnorrSTMSDriveModel.eca` | composition support | Actual driver setup equivalent to scheduled setup followed by the eager driver transition |
| `proof/SchnorrSTMSPrefetch.eca` | composition support | Original forging execution equivalent to explicit resume/prefetch followed by the batched forging loop |
| `proof/SchnorrSTMSGameAdapters.eca` | composition support | Whole-game equivalences exposing the same prefetch boundary on the original and driver sides |
| `proof/SchnorrSTMSEagerBoundary.eca` | composition support | Eager prefetch commutes with weight installation; whole games on both sides of the boundary are equivalent |
| `proof/SchnorrSTMSExecution.eca` | composition support | Exact success-probability equality between the original Schnorr MachineBlot game and the scheduler-driven game |
| `proof/SchnorrSTMSModular.eca` | composition support | Concrete modular security inequality with the checked driver game, derived runner termination, and zero Schnorr batch error |
| `proof/SchnorrSTMSRegistryBound.eca` | composition support | Driven UnGrind registry size bounded by the configured maximum through checked weight validation |
| `proof/SchnorrSTMSBudget.eca` | composition support | Local kernel caps preserved through scheduler execution, with a bounded decreasing potential |
| `proof/SchnorrSTMSQueryBound.eca` | composition support | Complete driven lottery-game query count derived from local kernel caps, including the finalizer |
| `proof/SchnorrSTMSLottery.eca` | composition support | Concrete lottery-security theorem with execution, query, registry, and termination premises discharged |
| `proof/SchnorrSTMSComposed.eca` | composition support | Checked STMS security inequality composed with the concrete lottery reduction |
| `proof/SchnorrSTMSCanonicalSize.eca` | composition support | Canonicity reduction output list bounded by the lottery threshold |
| `proof/SchnorrSTMSPredictionKeys.eca` | composition support | Prediction reduction generates at most one game-oracle key |
| `proof/SchnorrSTMSPredictionSigning.eca` | composition support | Prediction signing-query count derived from local kernel caps |
| `proof/SchnorrSTMSComponentCounts.eca` | composition support | Output, signing, and key counts in the exact adapters used by the Schnorr bounds |
| `proof/SchnorrSTMSCoreBudget.eca` | composition support | Budget preservation and strict progress through lottery reduction cores |
| `proof/SchnorrSTMSCoreTermination.eca` | composition support | Total core initialization and progress from local losslessness |
| `proof/SchnorrSTMSAggregateCounts.eca` | composition support | Aggregate reduction signing and generated-key counts in the exact Schnorr adapter |
| `proof/SchnorrSTMSChallengePrimitives.eca` | composition support | Local query costs for concrete counted Schnorr oracle adapters |
| `proof/SchnorrSTMSRelationSize.eca` | composition support | Reachable scheduler relation verification lists bounded by the threshold |
| `proof/SchnorrSTMSStrictSteps.eca` | composition support | Strict progress of internal scheduler steps |
| `proof/SchnorrSTMSSchedulerQueries.eca` | composition support | Concrete challenge costs of scheduler operations |
| `proof/SchnorrSTMSSchedulerCredit.eca` | composition support | Whole-scheduler challenge accounting by decreasing potential |
| `proof/SchnorrSTMSCanonicalQueries.eca` | composition support | Complete canonicity adapter challenge count |
| `proof/SchnorrSTMSAggregateQueryPrimitives.eca` | composition support | Local aggregate-reduction challenge costs including both relation checks |
| `proof/SchnorrSTMSAggregateQueries.eca` | composition support | Complete aggregate adapter challenge count |
| `proof/SchnorrSTMSPredictionQueries.eca` | composition support | Complete prediction adapter challenge count |
| `proof/SchnorrSTMSAggregateTermination.eca` | composition support | Aggregate adapter losslessness from local kernel contracts |
| `proof/SchnorrSTMSPredictionTermination.eca` | composition support | Prediction adapter losslessness from bounded progress |
| `proof/SchnorrSTMSEndToEnd.eca` | composition support | Original STMS game bounded by instantiated Schnorr DDH terms and lottery security |
| `proof/SchnorrSTMSBinding.eca` | composition support | Direct registry-commitment collision reduction to VC binding |
| `proof/SchnorrSTMSFinal.eca` | composition support | Final end-to-end PS, VC, DDH and lottery bound |
| `proof/SchnorrSTMS.eca` | concrete instantiation | Schnorr STMS types and oracle adapter; deterministic algorithms, projections, trace separation, termination, statelessness, and zero batch error |
| `proof/SchnorrSTMSGames.eca` | concrete component security | Whole STMS aggregate, prediction, and canonicity games connected to product-oracle security bounds under their explicit query/output-count premises |
| `proof/SchnorrProduct.eca` | composition support | Independent auxiliary-oracle product; whole-experiment equivalence and concrete aggregate, prediction, and canonicity bounds |

Every hypothesis of these theorems, with its source in the paper and the
reason the proof needs it, is listed in [`HYPOTHESES.md`](HYPOTHESES.md).

## Modeling decisions

- **Oracles.** All components share one random oracle `in_t -> out_t` with
  domain separation ([sec:random-oracle-model]). The proof-system oracle `H_PS` is the slice
  selected by `ps_dom`; `PS.Traced` records exactly that slice for the extractor.
  The adversary gets the whole oracle. For [thm:ro-hash-unpredictable-outputs], `HashRandRO.eca`
  fixes the oracle domain and range to disjoint unions: the lottery oracle H
  (finite domain, uniform on `[0, M)`) and an independent family Ω drawn
  from an arbitrary distribution (the definition of `dh`). The proof turns the eager H
  into a lazy one with `PROM.FinEager`.
- **Vector commitment** stays abstract and standard-model: setup is a
  distribution, `commit`/`vopen`/`verify` are operators (commitment and openings
  deterministic). Hence STMS `AKey`/`ACheck` are operators too.
- `MS.Msp`, `MS.Proj`, the encodings `<·>_T`, `<·>_B`, `<·>_L` and `φ` are
  operators; all other component algorithms are procedures over the oracle.
  Determinism of verifiers, aggregation and the relation is a theorem
  hypothesis, not part of the syntax.
- **Concrete security**: `n`, `t`, `Nmax`, `M`, `α`, `β`, `φ` are theory
  constants; there is no asymptotic layer.
- **Game conventions**: in the STMS, MS, VC and UnGrind games an oracle
  query whose check fails returns `None` and changes nothing; the run
  continues, where the paper's game returns 0. This is sound in both
  directions (see "Modelling conventions" in [`HYPOTHESES.md`](HYPOTHESES.md)). In the guessing game
  RandExt a failed check ends the run as if the adversary had output
  `b' = 0` ([sec:basic-conventions]): an absorbing flag `REO.fl` silences the oracles and
  the finalizer returns `[b = 0]`. The proof of (ii) works with a local
  variant that continues after a failed check and shows that the two agree
  on B_rand, which makes no failing query (`RandExt_C`). "SetW once, first"
  is enforced by a two-stage adversary whose first stage only queries the
  random oracle. Guessing games count a failed final check as `b' = 0`.
- The construction is the **two-signature** variant of [sec:stms-construction] (topic signature for
  eligibility, full-message signature for the body).
- **Registry and lottery inputs** ([sec:stms-construction]): registry
  entries are `(vk, theta)` with `theta = floor(M phi(w/W))`; the stakes are
  not committed, and AKey, Sig and SetW check `0 < W <= W_max`. The
  lottery value hashes `<x, j, z>_L` (encoded topic, index, projection),
  without the key.
- **Share parsing and aggregation order** ([app:stms-construction-conventions], "Registry and shares"
  and "Enumeration in aggregation"): a share is well formed when
  `theta_I in {0..M}` (`share_ok`). The relation rejects a
  witness with a malformed share, and aggregation skips malformed shares.
  Aggregation scans the distinct well-formed shares by index, then by the
  lexicographic order of their canonical encodings, an abstract total
  order (`enc_lex`).
- Positions are one-based, as in the paper.
- **Message space.** Sign checks that the message is well formed
  (`msp pp m`); in the paper, the algorithms other than Msp implicitly
  reject inadmissible messages. The AGG-CORR finalizer checks
  `mdom pp avk m`, the paper's `Msp(pp, m, avk)`. The UF-CMA
  finalizer checks only `msp pp m`, which is weaker than the paper's
  `Msp(pp, m, avk)`, so `stms_modular_security_iii` also bounds the paper's game; see
  "Notes on the paper" in [`HYPOTHESES.md`](HYPOTHESES.md).

Projection canonicity ([def:ms-projection-canonicity]) is defined with the
lottery bounds (`ProjCanon`, `proof/LotteryBounds.eca`). The Merkle VC and
proof-system instantiations are out of scope.

**Rewinding.** [lem:fixing-from-binding] replays the fixing adversary from a saved
declaration. Its adversary is therefore a stoppable machine (each step asks
one query or stops) with `getState`/`setState`, as in the Firsov–Unruh
forking lemma, and the game runs the loop. The probabilistic core
(reflection of procedures into distributions, Jensen) uses the vendored
rewinding library `deps/rewinding`.

**Adversaries that run the public algorithms.** Adversaries are modules
whose state is disjoint from the scheme, so they cannot call the scheme's
procedures directly. Where the paper's adversary runs MS or Hash itself,
the game hands it these algorithms as oracles: `RandExtA` gives the
hash-randomness adversary MS and Hash. This is how B_rand of part (ii)
becomes an adversary of [thm:ro-hash-unpredictable-outputs] (`Brand2`). See
[`HYPOTHESES.md`](HYPOTHESES.md).

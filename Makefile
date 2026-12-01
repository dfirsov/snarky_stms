EC ?= easycrypt
DEPS := deps/rewinding/RandomFacts.ec deps/rewinding/RewBasics.ec \
        deps/rewinding/Reflect.ec deps/rewinding/SquareConvex.ec \
        deps/rewinding/FiniteApproximation.ec deps/rewinding/JensensInf.ec \
        deps/rewinding/RewWithInit.ec proof/FixMath.ec proof/DDHGapAveraging.ec
EXECUTION_STAGES := proof/SchnorrSTMSVerify.eca proof/SchnorrSTMSCompose.eca \
       proof/SchnorrSTMSUnGrind.eca proof/SchnorrSTMSBatch.eca proof/SchnorrSTMSFlat.eca \
       proof/SchnorrSTMSRotation.eca proof/SchnorrSTMSMicro.eca proof/SchnorrSTMSMicroSign.eca \
       proof/SchnorrSTMSMicroForge.eca proof/SchnorrSTMSMicroRelation.eca proof/SchnorrSTMSMicroVerify.eca \
       proof/SchnorrSTMSMicroExtract.eca proof/SchnorrSTMSMicroCompose.eca proof/SchnorrSTMSStateLoop.eca \
       proof/SchnorrSTMSMicroProgress.eca proof/SchnorrSTMSSigningLoop.eca proof/SchnorrSTMSSigningRequestLoop.eca \
       proof/SchnorrSTMSForgeLoop.eca proof/SchnorrSTMSRelationLoop.eca proof/SchnorrSTMSRelationRequestLoop.eca \
       proof/SchnorrSTMSVerificationRequestLoop.eca proof/SchnorrSTMSVerificationLoop.eca proof/SchnorrSTMSExtractorLoop.eca \
       proof/SchnorrSTMSPhaseExit.eca proof/SchnorrSTMSPhaseState.eca proof/SchnorrSTMSPhaseJoin.eca \
       proof/SchnorrSTMSStateForge.eca proof/SchnorrSTMSSetupLoops.eca proof/SchnorrSTMSWeightsLoop.eca \
       proof/SchnorrSTMSSetupState.eca proof/SchnorrSTMSSetupJoin.eca proof/SchnorrSTMSSetupSafety.eca \
       proof/SchnorrSTMSDriveRotation.eca proof/SchnorrSTMSDriveSetup.eca proof/SchnorrSTMSSetupBatches.eca \
       proof/SchnorrSTMSDriveModel.eca proof/SchnorrSTMSPrefetch.eca proof/SchnorrSTMSGameAdapters.eca \
       proof/SchnorrSTMSEagerBoundary.eca proof/SchnorrSTMSExecution.eca
SAMPLED_EXECUTION := _build/SchnorrSTMSGeneratedExecution.eca
SRC := proof/MultiSig.eca proof/MSPaperGames.eca proof/MSPaperTargets.eca proof/HashScheme.eca proof/VectorCommitment.eca \
       proof/ProofSystem.eca proof/STMSDef.eca proof/STMSConstruction.eca \
       proof/STMSAvk.eca proof/STMSUF.eca proof/Resumable.ec \
       proof/STMSPaperUFKernel.eca proof/STMSMachines.eca proof/Chernoff.ec proof/STMSCorr.eca \
       proof/STMSCorrBudget.eca proof/STMSCorrAbort.eca proof/STMSPaperGames.eca proof/STMSPaperUFRun.eca \
       proof/STMSLotteryTarget.eca proof/STMSMSTargets.eca proof/STMSPaperSecurity.eca proof/STMSOracleVC.eca proof/STMSOracleVCOpening.eca proof/STMSOracleVCScheme.eca proof/STMSOracleVCBindingCosts.eca proof/STMSOracleVCCoverage.eca proof/STMSOracleVCAggregation.eca proof/STMSOracleVCCorrectness.eca proof/STMSOracleVCCompleteness.eca \
       proof/HashRandKeyed.eca proof/HashOracleInterface.eca proof/HashOracleGames.eca proof/HashOracleLift.eca proof/HashOracleBound.eca proof/HashOraclePorts.eca proof/HashOracleSource.eca proof/HashOraclePrediction.eca proof/HashOracleSecurity.eca proof/HashRandRO.eca proof/HashRandBudget.eca proof/LotteryCount.ec proof/LotteryCommitFix.eca proof/LotteryRO.eca \
       proof/LotteryCommitSelector.eca proof/LotteryFixSelector.eca proof/LotteryBounds.eca proof/STMSMachineBridge.eca \
       proof/STMSMachineSigning.eca proof/STMSMachineRelation.eca \
       proof/STMSMachineTermination.eca \
       proof/STMSMachineScheduler.eca \
       proof/STMSMachineRun.eca proof/STMSMachineDriver.eca \
       proof/STMSMachineFixing.eca proof/STMSMachineExecution.eca \
       proof/STMSMachineExtractor.eca \
       proof/STMSMachineWeights.eca proof/STMSMachineSetup.eca proof/STMSMachineForge.eca \
       proof/STMSMachineSigningFixed.eca proof/STMSMachineForgeStep.eca \
       proof/STMSMachineFinalize.eca proof/STMSMachineBudget.eca proof/STMSMachineWork.eca proof/STMSAggregateTermination.eca \
       proof/SchnorrMS.eca proof/SchnorrROM.eca proof/SchnorrPaperSecurity.eca proof/SchnorrRealBudget.eca \
       proof/SchnorrGenerated.eca proof/SchnorrGeneratedUnique.eca proof/SchnorrGeneratedProjUF.eca proof/SchnorrGeneratedDDH.eca proof/SchnorrNativeReduction.eca proof/SchnorrNativeBudget.eca proof/SchnorrGroupInstance.eca \
       proof/SchnorrGroupGames.eca proof/SchnorrGroupReduction.eca proof/SchnorrGroupBudget.eca proof/SchnorrGeneratedSecurity.eca proof/SchnorrGeneratedAggregate.eca proof/SchnorrGeneratedROM.eca proof/SchnorrGeneratedPerfect.eca proof/SchnorrGeneratedCanonical.eca proof/SchnorrPaperPerfect.eca proof/SchnorrOptionGames.eca proof/SchnorrProjectionBudget.eca proof/SchnorrProjectionSecurity.eca \
       proof/SchnorrCanon.eca proof/SchnorrPaperGames.eca \
       proof/SchnorrOracle.eca proof/SchnorrProduct.eca \
       proof/SchnorrSTMS.eca proof/SchnorrSTMSGames.eca proof/SchnorrSTMSTermination.eca \
       $(EXECUTION_STAGES) proof/SchnorrSTMSModular.eca \
       proof/SchnorrSTMSRegistryBound.eca proof/SchnorrSTMSBudget.eca proof/SchnorrSTMSQueryBound.eca \
       proof/SchnorrSTMSLottery.eca proof/SchnorrSTMSComposed.eca proof/SchnorrSTMSCanonicalSize.eca \
       proof/SchnorrSTMSPredictionKeys.eca proof/SchnorrSTMSPredictionSigning.eca proof/SchnorrSTMSComponentCounts.eca \
       proof/SchnorrSTMSCoreBudget.eca proof/SchnorrSTMSCoreTermination.eca proof/SchnorrSTMSAggregateCounts.eca \
       proof/SchnorrSTMSChallengePrimitives.eca proof/SchnorrSTMSRelationSize.eca proof/SchnorrSTMSStrictSteps.eca \
       proof/SchnorrSTMSSchedulerQueries.eca proof/SchnorrSTMSSchedulerCredit.eca proof/SchnorrSTMSCanonicalQueries.eca \
       proof/SchnorrSTMSAggregateQueryPrimitives.eca proof/SchnorrSTMSAggregateQueries.eca proof/SchnorrSTMSPredictionQueries.eca \
       proof/SchnorrSTMSAggregateTermination.eca proof/SchnorrSTMSPredictionTermination.eca proof/SchnorrSTMSEndToEnd.eca \
       proof/SchnorrSTMSBinding.eca proof/SchnorrSTMSFinal.eca proof/SchnorrSTMSPaperUF.eca proof/SchnorrSTMSGenerated.eca proof/SchnorrSTMSGeneratedModular.eca proof/SchnorrSTMSGeneratedProjection.eca proof/SchnorrSTMSGeneratedOracle.eca proof/SchnorrSTMSGeneratedTargets.eca proof/SchnorrSTMSGeneratedDDH.eca proof/SchnorrSTMSGeneratedHandles.eca proof/SchnorrSTMSGeneratedSigning.eca proof/SchnorrSTMSGeneratedChallenges.eca proof/SchnorrSTMSGeneratedFuel.eca proof/SchnorrSTMSGeneratedBounded.eca proof/SchnorrSTMSGeneratedLottery.eca proof/SchnorrSTMSGeneratedCanonicity.eca proof/SchnorrSTMSGeneratedPrediction.eca proof/SchnorrSTMSGeneratedPredictionCounts.eca proof/SchnorrSTMSGeneratedScheduler.eca proof/SchnorrSTMSGeneratedCore.eca proof/SchnorrSTMSGeneratedLotteryCaps.eca proof/SchnorrSTMSGeneratedStages.eca $(SAMPLED_EXECUTION) proof/SchnorrSTMSGeneratedFinal.eca proof/Consistency.ec \
       proof/STMSOracleVCLottery.eca proof/STMSOracleVCCoverageHybrid.eca proof/STMSOracleVCReserved.eca \
       proof/STMSOracleVCModularCorrectness.eca proof/LotterySampledBounds.eca \
       proof/LotteryOracleSource.eca proof/LotteryOracleReductions.eca proof/LotteryOracleCore.eca \
       proof/LotteryOracleReplay.eca proof/LotteryOracleTargets.eca proof/LotteryOracleCanonicity.eca \
       proof/LotteryOraclePrediction.eca proof/LotteryOracleFamily.eca proof/LotteryOracleExperiments.eca \
       proof/LotteryOraclePointwise.eca proof/LotteryOracleMixture.eca proof/LotteryOracleBounds.eca \
       proof/LotteryPaperSource.eca proof/LotteryPaperMonitor.eca proof/LotteryPaperBounds.eca proof/LotteryPredictionBudget.eca proof/STMSOracleVCCoverageCosts.eca proof/STMSOracleVCHandleCosts.eca proof/STMSOracleVCBatchBudget.eca proof/STMSOracleVCLotteryRO.eca proof/STMSOracleVCLotterySource.eca proof/STMSOracleVCLotteryExtracted.eca proof/STMSOracleVCLotteryQueries.eca proof/STMSOracleVCLotteryBinding.eca proof/STMSOracleVCLotteryComposition.eca \
       proof/STMSOracleVCLotteryMachine.eca proof/STMSOracleVCLotteryMachineBounds.eca proof/STMSOracleVCRepresentedComposition.eca

.PHONY: check
check: $(SAMPLED_EXECUTION)
	@for f in $(DEPS) $(SRC); do echo "== $$f"; $(EC) compile -I deps/rewinding -I proof -I _build $$f || exit 1; done

# The two Schnorr instances use the same execution proofs. Select the native
# base and keep each stage's declarations and proof scripts verbatim.
$(SAMPLED_EXECUTION): $(EXECUTION_STAGES) tools/instantiate_execution.py
	@mkdir -p $(@D)
	@python3 tools/instantiate_execution.py $@ $(EXECUTION_STAGES)

.PHONY: check-sampled-schnorr
check-sampled-schnorr: $(SAMPLED_EXECUTION)
	$(EC) compile -I deps/rewinding -I proof -I _build $(SAMPLED_EXECUTION)
	$(EC) compile -I deps/rewinding -I proof -I _build proof/SchnorrSTMSGeneratedFinal.eca

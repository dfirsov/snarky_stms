EC ?= easycrypt
DEPS := deps/rewinding/RandomFacts.ec deps/rewinding/RewBasics.ec \
        deps/rewinding/Reflect.ec deps/rewinding/SquareConvex.ec \
        deps/rewinding/FiniteApproximation.ec deps/rewinding/JensensInf.ec \
        deps/rewinding/RewWithInit.ec proof/FixMath.ec
SRC := proof/MultiSig.eca proof/HashScheme.eca proof/VectorCommitment.eca \
       proof/ProofSystem.eca proof/STMSDef.eca proof/STMSConstruction.eca \
       proof/STMSAvk.eca proof/STMSUF.eca proof/STMSCorr.eca \
       proof/HashRandRO.eca proof/LotteryCount.ec proof/LotteryRO.eca \
       proof/LotteryBounds.eca proof/SchnorrMS.eca proof/SchnorrROM.eca \
       proof/Consistency.ec

.PHONY: check
check:
	@for f in $(DEPS) $(SRC); do echo "== $$f"; $(EC) compile -I deps/rewinding -I proof $$f || exit 1; done

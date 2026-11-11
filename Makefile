EC ?= easycrypt
SRC := proof/MultiSig.eca proof/HashScheme.eca proof/VectorCommitment.eca \
       proof/ProofSystem.eca proof/STMSDef.eca proof/STMSConstruction.eca \
       proof/STMSAvk.eca proof/STMSUF.eca proof/STMSCorr.eca

.PHONY: check
check:
	@for f in $(SRC); do echo "== $$f"; $(EC) compile -I proof $$f || exit 1; done

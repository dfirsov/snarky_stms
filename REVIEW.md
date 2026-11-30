# Fidelity review — 2026-11-25

Reviewed EasyCrypt commit `77b5ef6` against the checked-out, active Overleaf
sources at `1b9e455`. Only files reached from `main.tex` were treated as the
paper; obsolete alternative appendices were excluded. `HYPOTHESES.md` also
mentions a review of `178485c`, but that is not the paper revision checked
out here. The original review below used that revision. The dated updates identify later revisions separately.

## Current fidelity review of the five compared theorems — paper `908a98e`

The [Obsidian comparison](EASYCRYPT_PAPER_STATEMENTS.md) records individual verdicts for all four modular STMS conclusions, both lottery theorems, the eight Schnorr conclusions, and hash unpredictability. This update compares the active paper sources with the proof working tree based on `aeeb902`. It supersedes older findings below for those five theorems. This was a source and statement audit.

| Affected results | Current finding |
|---|---|
| Modular STMS (i)–(iv) | All four now require pointwise perfect VC correctness only for admissible entries. The STMS instance proves admissibility for registries produced from valid stakes. In the checked model with $M=4$, the VC rejects threshold 5 and satisfies perfect correctness. [Witness](proof/Consistency.ec) Pure, oracle-free commitment and opening operations also exclude paper-permitted components with randomized auxiliary data or oracle access. The revised paper explicitly includes empty keys in its required domain. |
| Modular STMS (ii)–(iv) | The signed RandExt inequality in (ii) implies the paper bound. Real-experiment fresh-generation normalization and the construction’s signing/exposure transfers are proved. The generic probability lemmas do not export the full paper cost accounting, including the $2nQ_{\rm sign}$ signing/reveal budgets in (ii)–(iii) and the linear scan in (iv). Part (iii) uses source-game containment. Its six coefficients agree. |
| Both lottery bounds | The EasyCrypt bounds apply to STMS.AKey, stoppable adversaries with explicit state, and $M\ge2$. The standalone paper admits any deterministic commitment and $M=1$. Whole-game raw-query accounting includes finalization on both sides. The binding reduction has explicit restore/termination premises. Its time and storage claims are outside the probability theorem. |
| Lottery from fixing | There is an additional game-interface difference. The paper logs Coin/Sample answers and uses a deterministic fixing adversary. EasyCrypt can sample internally, uses Sample(1) steps, and includes a saved state in the selector prefix. The same formal reduction works for all formal selectors. A direct transfer to the paper’s transcript-based fixing advantage still needs a correspondence between these experiments. The final binding theorem eliminates this fixing term. |
| Schnorr (i)–(viii) | The typed fixed-group results have the stated losses. Setup samples both hash keys independently from one distribution, while the paper names separate hash key generators. The perfect parts (i), (ii), and (viii) hold for arbitrary fixed oracle functions. No additional loss or part-specific gap was found there. |
| Schnorr (iii)–(vii) | The ROM counters in (iii), (v), (vi), and (vii) constrain the adversary under replacement oracles. An actual-game-only cap needs justification. The direct two-term reduction (iv) has no such counter premise. Signed DDH averaging is mechanized for (iii), (v), and (vii) at probability level. The identification with uniform execution under GrpGen and polynomial runtime remains external. |
| Hash unpredictability | The paper now tests public encodability and permits unencodable signable messages. The remaining formal specializations are key-independent, jointly injective lottery encoding, a key-independent test, an integer output range, and the oracle and budget contracts. The formal reducer caches the encodability test on the first target and uses one decoder expression at finalization, matching the paper’s one-call limits by construction. |

**Validation.** The repository’s 122-target `make check` passed with the revised VC domain and cached hash reduction, through `SchnorrSTMSFinal` and the concrete consistency witness. The security bounds are unchanged.

**Next decision on fixing.** Dropping the saved-state field from `fpre` would still leave an incompatible transcript. The paper records random draws inside local algorithms, including repeated calls. The formal `BFix.getState` saves the lottery table and machine state, and the formal transcript records `FSample 1` ticks. A past draw discarded by the machine need not be recoverable from either. For an exact paper-game corollary one would need either a deterministic logged execution of the intended machine and its components with a coupling at declaration boundaries, or a proof comparing the conditional opening distributions given the two prefixes. The needed direction is that for each paper selector there is a formal selector whose fixing advantage is at most its paper counterpart, with corresponding reductions. No direct projection proving this was identified. This is a separate proof project for the standalone fixing theorem. The binding result already eliminates this term. [Paper prefix and randomness convention](papers/overleaf/appendix/appendixF-lottery-games.tex) · [Formal prefix](proof/LotteryRO.eca) · [Fixing reduction](proof/LotteryBounds.eca)

**Reduction costs.** The next targeted count is the $2nQ_{\rm sign}$ full-signature reveals of the generic modular correctness reduction. Its correctness probability and fresh-key budget normalization are already proved. Broader component interfaces and all-PPT representation remain wider coverage goals.

Evidence for the game and cost differences is in the [fixing prefix and transcript](proof/LotteryRO.eca), [lottery sampler and replay](proof/LotteryBounds.eca), [hash adversary and budget premise](proof/HashRandRO.eca), [Schnorr setup](proof/SchnorrMS.eca), and [Schnorr counters and reductions](proof/SchnorrROM.eca). The current [paper hash theorem](papers/overleaf/appendix/appendixA-primitive-details.tex) and [registry domain](papers/overleaf/appendix/appendixD-stms-security-analysis.tex) resolve the corresponding paper-side items in historical F2 and F4. The literal lemma declarations and matched paper references are in the [part-by-part comparison](EASYCRYPT_PAPER_STATEMENTS.md).

## Resolution update — 2026-11-26

The findings below describe the reviewed revision. The signing-domain
exposure discrepancy and the F5 game-transfer obligations for the existing
STMS construction and Schnorr security path now have checked adapters in
`STMSPaperGames.eca`, `MSPaperGames.eca`, and `SchnorrPaperGames.eca`.
This includes exact correctness/AVK-correctness transfers, UF containment
with the paper's `mdom` check, UnGrind and MS abort transfers, and Schnorr
canonicity. The earlier `STMSCorrBudget.eca` extension handles correctness
budget normalization. See HYPOTHESES.md, "Paper-game transfers", for the
precise scope and explicit termination inputs.

The 122-target regression build passed. These changes add no axioms,
admitted proofs, new cryptographic instantiations, or new numerical losses.
The bounded-runner/PPT representation limitation and component-interface
restrictions remain; this update does not claim full paper generality or
resolve the paper corrections assigned to the team. The paper revision
checked remains `1b9e455`.

## Assessment

The formalization is representative of the construction's reduction structure
and of the concrete Schnorr security bounds. I found no new discrepancy in
the numerical security terms, the factor two for batch verification, the
threshold-injectivity condition, or the final Schnorr composition. The main
remaining fidelity limitations concern the generality of the statements,
the component interfaces, and unmechanized transfer arguments.

It is too broad to say that the first five named paper theorems have been
proved in their full paper generality. The accurate claim is: their concrete
security bounds are mechanized for the documented formal interfaces, with
STMS-specific specializations of the lottery and hash-randomness theorems,
and a completed bounded-machine Schnorr composition.

This is a source-level fidelity audit, not a new proof-checking run or a
line-by-line rederivation of every proof script. No proof sources were changed.
The earlier 115-target result predates the newly added coverage-tail work;
this review does not reuse that result as validation of the current revision.

## Findings, ordered by impact on fidelity

### F1. The generic lottery theorems are proved only for the aggregate-key commitment

**Classification:** substantive scope restriction; already documented, still present.

Paper: `appendix/appendixF-lottery-games.tex:29`, `:547`, and `:974` quantify
over a lottery with an arbitrary deterministic commitment `Com`, with its
own setup. EasyCrypt `proof/STMSConstruction.eca:842` defines `ComBinding`
using `VC.dsetup` and the specific `akey` operation. `LotteryRO` and
`LotteryBounds` inherit that construction; the final bounds are
`proof/LotteryBounds.eca:5131` and `:5239`.

Consequently, these are not proofs of the generic paper theorems for every
`Com`. They do cover the commitment needed by STMS, and this restriction does
not leave a hole in the completed Schnorr STMS composition.

**Action:** describe these as the `Com = STMS.AKey` instances in coverage
claims. Generalize the commitment interface only if full generic theorem
coverage is intended.

### F2. Hash randomness is specialized, and the paper's application has an encodability gap

**Classification:** substantive scope restriction plus an unresolved paper-side premise.

Paper: `appendix/appendixA-primitive-details.tex:1007` allows an arbitrary
finite range and an encoding `enc(vk,m,j,pi)` that may depend on the key.
It requires distinct encodings across indices for a fixed `(vk,m,pi)` and
encodability of every honest signature on every admissible MS message.
EasyCrypt uses the key-independent `enc_lot`, the integer range `[0,M)`,
and joint injectivity in `(message,index,projection)`
(`proof/STMSConstruction.eca:167`). Thus
`proof/HashRandRO.eca:2096` is a construction-specific theorem, not the full
generic theorem stated in the paper.

There is also a concrete applicability issue in the paper: its construction
requires lottery encoding to fail on inputs other than encoded topics
(`appendix/appendixD-stms-security-analysis.tex:168`), while full-message
encodings are also signed as admissible MS messages. The hash theorem's
all-admissible-messages encodability premise therefore does not apply directly
to that construction. EasyCrypt deliberately uses the weaker, appropriate
public encodability contract `enc_pub` (`proof/HashRandRO.eca:478`), with
encodability determined by `encp`.

**Action:** amend the paper theorem/application to permit a public subset of
encodable challenge messages, preserving full-message signature reveals.
This needs an explicit game/hybrid explanation; restricting all MS messages
to topics would remove reveals that the construction needs. Keep the
specialization visible in formalization coverage claims.

### F3. The final composition covers explicit bounded runners, including the PS and extractor

**Classification:** substantive scope restriction; already documented, still present.

Paper: `cor:public-ro-revisited`
(`appendix/appendixF-lottery-games.tex:1197`) quantifies over PPT adversaries
with the chosen component PS/extractor. EasyCrypt's final left-hand side
explicitly uses `T.Adversary` and `T.MachinePS`
(`proof/SchnorrSTMSFinal.eca:25`); the extractor is `T.Extractor`.
`proof/STMSMachines.eca:64`, `:131`, and `:188` implement those runners.
The final theorem assumes uniformly capped local budgets and lossless local
transition distributions (`SchnorrSTMSFinal.eca:6`).

This is not merely a restriction on the attacker: an arbitrary existing
EasyCrypt PS implementation is not automatically an instance of `MachinePS`.
The snapshot/execution bridge is proved for these runners, but no compiler or
representation theorem connects arbitrary modules to them. Further, a bounded
number of calls to arbitrary lossless distributions does not itself prove
polynomial-time computation of those distributions.

**Action:** retain the explicit bounded-runner scope. To apply the result to a
particular PS implementation, supply its kernel realization and equivalence,
in addition to its extraction guarantee. Do not describe the final result as
an unrestricted mechanization for every PPT component implementation.

### F4. The VC interface is narrower than the paper's interface

**Classification:** component-model restriction; already documented, still present.

Paper: `appendix/appendixA-primitive-details.tex:1225` makes VC algorithms
PPT and expressly permits randomized auxiliary opening information, while
requiring a deterministic commitment value for a fixed oracle table.
EasyCrypt `proof/VectorCommitment.eca:34`–`:43` uses deterministic,
oracle-free `commit`, `vopen`, and `verify` operators. Its perfect-correctness
predicate (`:77`) ranges over every value of the entry type; after cloning
for STMS this includes arbitrary integer thresholds and optional keys,
without a separate entry-domain predicate.

Thus the result cannot be applied directly to arbitrary oracle-using VCs,
randomized opening algorithms, or VCs whose correctness is only specified
on the paper's narrower entry domain. In particular, the ROM Merkle fixing
instantiation is not supplied by the abstract VC model. The abstract
VC-binding terms in the final theorem are not proofs of Merkle security.

The paper also says the committed registry includes empty keys, but its
entry-domain requirement only explicitly names well-typed keys and thresholds
(`appendix/appendixD-stms-security-analysis.tex:123`). It should explicitly
include empty-key entries as well.

**Action:** keep the VC restriction in the coverage statement; formalize a
more general interface if those instances are required. Clarify the paper's
entry domain to include empty registry positions.

**Historical entry-domain gap (now resolved) in `thm:stms-modular-security` (i), confirmed against paper revision `908a98e`.** Both statements assume perfect VC correctness and conclude zero aggregate-key correctness failure. EasyCrypt is less general in the VC assumption. The paper requires correctness for valid vectors over its declared entry domain. EasyCrypt requires correctness at every valid position of every typed vector of admissible length. The STMS entry type permits arbitrary integer thresholds. A VC that is correct on the declared domain but rejects a typed entry outside it can satisfy the paper’s premise and fail the EasyCrypt premise. [Paper VC correctness](papers/overleaf/appendix/appendixA-primitive-details.tex) · [EasyCrypt predicate](proof/VectorCommitment.eca) · [STMS entry type](proof/STMSConstruction.eca)

The current predicate restricts correctness to admissible entries and the STMS construction proves registry admissibility. See the current review above.

### F5. Game equivalence to the paper is sometimes informal rather than literal

**Classification:** lower-priority transfer-proof gap; not a demonstrated security failure.

The formal MS/STMS/UnGrind oracles generally return `None` after invalid
queries and allow execution to continue. The paper terminates on failed
checks. The formal UF finalizer also checks `msp`, not the paper's
aggregate-key-dependent `Msp(pp,m,avk)`
(`proof/STMSDef.eca:264`; paper `3-stake-based-threshold-multisignature.tex:102`).
For the concrete construction, `STMSc.aver` checks `mdom a m` itself
(`STMSConstruction.eca:588`), so the outer message-domain discrepancy does
not admit a malformed-topic winning forgery in this instance. For the generic
game it enlarges the winning event. Invalid-query continuation can be handled
by normalizing the adversary. These are not evidence that the formal UF bound
is too strong. However, the general paper-to-formal wrapper/containment argument
is documented in prose rather than supplied as a separate checked transfer
lemma for the original paper games.

Likewise, the correctness query premise `A_qgen`
(`proof/STMSCorr.eca:1051`) quantifies over arbitrary replacement oracles and
leaves `CntO.nn` unconstrained. That is stronger than counting fresh key
generations in the actual paper game. Fresh-generation counting itself is
now correct (`STMSCorr.eca:870`); the remaining issue is the scope of the
premise and the normalization argument, not repeated GEN calls.

**Action:** for exact paper-game fidelity, add small wrapper/containment
lemmas and a resource-preserving adversary normalization theorem. This is
lower priority than correcting generic-coverage claims.

### F6. Fixed-parameter bounds do not mechanize all asymptotic/efficiency claims

**Classification:** expected formal-methods boundary, but material to “fully proved.”

Schnorr fixes a cyclic group in `proof/SchnorrMS.eca:19` and gives concrete
probability bounds. The paper also quantifies over security-parameter
families, generated group descriptions, and uniform PPT reductions
(`appendix/appendixD-schnorr-ms-proofs.tex:27`). The eager-oracle bridge uses
a finite input enumeration (`proof/SchnorrOracle.eca:13`). There is no
formal security-parameter-indexed runtime analysis or general lifting proof
from the fixed-group DDH bounds to the paper's group-generation experiment.

This is not a numerical discrepancy in the bounds. It means the asymptotic
and efficiency interpretation still needs a mathematical argument outside
EasyCrypt. Finite oracle sampling should not itself be advertised as an
efficient implementation of the random oracle.

## Positive checks and resolved historical findings

- The modular unforgeability bound has PS extraction, AVK collision,
  VC binding, **two** batch terms, aggregate forgery, and UnGrind, matching
  the paper (`STMSUF.eca:2553`). Part (iv) retains `phi_exp`, perfect VC
  correctness, and `wmax <= f*(1-f)*M` (`STMSAvk.eca:154`).
- The compact Schnorr signature is `(u,c,s)`; verification reconstructs
  both commitments. Aggregate verification checks nonempty aligned lists
  and every constituent, retaining repetitions (`SchnorrMS.eca:132`–`:189`).
  The individual, aggregate, uniqueness and prediction bound terms match
  the paper. No correction to absolute-value normalization is needed.
- The final composition derives query counts and reduction termination;
  it does not assume the execution equality or final security inequality.
  Prediction now has its own signing capacity and **one generated key**
  (`SchnorrSTMSEndToEnd.eca:8`–`:23`). The conservative shared challenge
  capacity can loosen constants; it does not change the reduction structure.
- RandExt has an absorbing failure flag and the fixed-guess final outcome
  (`STMSConstruction.eca:617`–`:700`): the old failure-handling finding is resolved.
- Share threshold bounds and canonical tie-breaking are enforced through
  `share_ok`, `cand_le`, and `candidates` (`STMSConstruction.eca:320`–`:365`).
- Repeated GEN calls no longer increase the fresh-generation count.
- The signed RandExt term in correctness implies the paper's absolute-
  advantage bound; it is not a missing-absolute-value bug.
- `coverage_tail` is now a proved lemma (`STMSCorr.eca:437`), supported by
  `Chernoff.ec`, not an assumed mathematical fact.
- `Consistency.ec:457` instantiates the final theorem in a combined model
  satisfying its premises. This addresses the former separate-model gap;
  it establishes satisfiability, not a useful cryptographic parameter set.
- SNARK-wrapper, Merkle-VC, BLS and Plain-PS security remain outside the
  concrete mechanized instantiations. Abstract PS/VC interfaces are not
  proofs of those realization theorems.

## Recommended coverage wording

> We mechanize the concrete modular STMS reduction bounds, the
> aggregate-key-commitment instances of the lottery bounds, the
> construction-specific hash-randomness reduction, and all eight Schnorr
> security bounds for a fixed prime-order group. We also prove their
> end-to-end Schnorr unforgeability composition for explicit bounded
> adversary, proof-system and extractor runners. The development retains
> abstract deterministic oracle-free vector commitments, explicit component
> hypotheses, and the documented game-model restrictions. Uniform-PPT and
> security-parameter-family interpretations are outside the mechanized scope.

---

## Historical review below — superseded, not current findings

The following 2026-11-11 report is preserved for provenance. Its statements
about unresolved bugs, axiom coverage, and implemented scope are obsolete;
use the dated review above for current status.

# EasyCrypt formalization review

Reviewed against `papers/Snarky_STMS.pdf` on 2026-11-11. Paper page references
below use printed page numbers, not PDF viewer page numbers.

## Assessment

The main reduction structure matches Theorem C.1, including the two
batch-verification checks and their factor-two contribution to unforgeability.
All nine EasyCrypt source files passed a fresh compilation in a temporary copy
with the repository's `.eco` caches removed.

The findings below concern correspondence between the formal definitions and
the paper, and the exact correctness bound. They are not failed proof
obligations or demonstrated attacks on the construction. The initial review
assigned P2 to all four definition discrepancies; that uniform rating was too
coarse. The priorities below distinguish theorem-statement fixes from less
urgent algorithm-fidelity work.

## Findings

### 1. The correctness bound counts all GEN queries instead of fresh generations

**Location:** `proof/STMSCorr.eca`, `CntO.gen` (line 779), `A_qgen`
(line 948), and `stms_aggcorr` (line 4002).

`CntO.gen` increments its counter on every query. Theorem C.1 explicitly
counts only GEN queries that execute key generation (p. 32). For example,
repeated queries to one generated position count once in the paper but once
per query in the formal premise.

This strengthens the adversary restriction for a fixed `qgen`, or forces a
larger `qgen` and therefore a looser correctness bound. It does not establish
the paper's bound for the same generation budget without an additional
argument.

**Recommendation:** Count actual generations, or prove a normalization lemma
that removes redundant queries while preserving the adversary's view. The
reduction already tracks fresh generations through `GR.gc`.

**Priority:** Fix first; this directly affects the theorem statement.

### 2. RandExt continues after checks that terminate the paper's game

**Location:** `proof/STMSConstruction.eca`, `REO.reveal`, `REO.challenge`
(line 453), and `RandExt.main` (line 479).

Invalid queries and encoding failures return `None` and allow the adversary
to continue. Appendix B.5 says a failed check ends the run as if the adversary
had output `b' = 0` (p. 22). The formal finalizer handles target revelation
this way, but does not remember earlier failed oracle checks.

The deviation is documented in `README.md`. However, encoding failure may
depend on the hidden signature projection, so the usual normalization for
publicly decidable invalid queries does not alone establish equivalence.
The `enc_ok` premise protects the current correctness reduction's honest
challenges; it does not make the standalone games identical.

**Recommendation:** Model an absorbing failure flag: after failure, subsequent
calls have no effects and finalization evaluates the fixed guess `b' = 0`.
Alternatively, prove the precise connection needed between the two games.

**Priority:** Fix before transferring the paper's hash-randomness results to
this game.

### 3. Share parsing omits numeric domain restrictions

**Location:** `proof/STMSConstruction.eca`, `share` (line 80),
`RS.eligible` (line 251), `RS.eval`, and `STMSc.asig`.

Share stakes and thresholds are unrestricted integers. Neither candidate
selection nor relation evaluation checks `s_w >= 0` and `0 <= s_th <= M`.
Appendix C.1 requires these restrictions during share parsing (p. 31).
The abstract VC verification interface does not enforce them either.

Consequently, the formal relation can admit malformed witnesses that the
paper rejects. This broadens the modeled relation; it does not by itself
invalidate the security reduction, which separately uses registry and
opening consistency.

**Recommendation:** Introduce a share-validity predicate and enforce it at
aggregation and relation entry, or use types that enforce the restrictions.

**Priority:** Important for exact relation fidelity, especially before
connecting the formalization to a circuit or implementation.

### 4. Aggregation does not use the canonical tie-break

**Location:** `proof/STMSConstruction.eca`, `candidates` (line 201).

Candidates are sorted only by lottery index, with ties following enumeration
order. Appendix C.1 requires sorting by index and then lexicographically by
canonical share encoding (p. 31).

With multiple valid candidates at the same index, the formal aggregator can
select a different witness and signer list from the paper. The reduction
appears to need only deterministic selection of valid shares at distinct
indices, so this discrepancy is less urgent mathematically.

**Recommendation:** Model the canonical secondary order, or explicitly state
and prove the theorem for arbitrary deterministic tie-breaking and connect
the paper's algorithm to that generalization.

**Priority:** Lower; relevant to exact algorithm correspondence and
reproducible witness selection.

### 5. The final correctness bound uses an absolute advantage

**Location:** `proof/STMSCorr.eca`, `hop_short` (line 3957) and
`stms_aggcorr` (line 4011).

The bound uses `qgen * abs(2 * Pr[RandExt wins] - 1)`, whereas equation (2)
uses the signed advantage defined in Definition B.10. This is a weaker
bound for the specified reduction when its signed advantage is negative.

**Recommendation:** Retain the signed advantage in the final statement.
The telescoping identity already established inside `hop_short` appears
sufficient to derive the sharper bound; this proposed adjustment has not
been implemented or checked.

**Priority:** Fix alongside finding 1; likely a contained theorem-statement
change.

## Scope and validation

- The coverage tail is an explicit axiom (`coverage_tail`), not a
  machine-checked derivation of the Chernoff bound. This is documented scope.
- The VC model uses deterministic, oracle-free commitment and opening
  operators. This narrows the paper's general component interface and is
  documented in the repository.
- Projection canonicity, commitment fixing, and the ROM/Schnorr
  instantiations remain outside the implemented scope, as stated in
  `README.md`.
- Both the normal `make check` and a fresh `make check` in a temporary copy
  without repository proof caches completed successfully for all nine files.
- No proof or implementation files were changed during the review. The
  proposed fixes still require implementation and proof rechecking.

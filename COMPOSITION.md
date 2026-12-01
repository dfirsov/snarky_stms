# End-to-end Schnorr STMS composition

The sampled-group theorem `sampled_schnorr_paper_end_to_end` bounds the original paper UF game with group generation inside setup. It reaches two ordinary generated-group DDH advantages directly, using the checked equivalence between the actual lottery reduction and its scheduler. The bound assumes finite group-description support, a common scalar order, and fixed per-phase program budgets. [Theorem and hypotheses](proof/SchnorrSTMSGeneratedFinal.eca) · [Query limits](EASYCRYPT_PAPER_STATEMENTS.md#schnorr-multisignature--thmschnorr-ms-security)

The fixed-group theorem described below is
`SchnorrSTMSFinal.schnorr_end_to_end_vc_ddh_security`. It bounds the success
probability of the original STMS unforgeability game instantiated with Schnorr,
the lottery hash, and the explicit proof-system/adversary/extractor runners.
Its right-hand side contains PS extraction failure, three explicit VC-binding
reductions (one under a square root), two DDH advantages, concrete Schnorr
error terms, and the lottery binomial tail.

`SchnorrSTMSEndToEnd.schnorr_end_to_end_security` is the intermediate theorem
that retains aggregate-key collision resistance and registry-commitment
binding as separate terms. The final theorem eliminates both using VC binding
and the paper's threshold-injectivity condition.

## Quantitative bound

Write `q` for the Schnorr group order, `C = qchal`, `S = qsign`, `G = qgen`,
`S' = qsign_pred`, `k = kout`, `L = qlot`, and `N = nN`. Let

```
Agg(d)  = (C + 1 + S*(C+S))/q + G*(d + (C+2)/q)
Pred(d) = S'*(C+S')/q + d + 3/q.
```

`Agg` is the bound of [thm:schnorr-ms-security] (v) at the aggregate
reduction's capacities. `Pred` is the bound of (vii) at the prediction
reduction's capacities, with `Q_gen = 1` (`S.qgen_pred`, fixed by the
clone), as in the paper.

The final bound has the form

```
Pr[STMS.UF] <= Pr[PS.Extract]
            + Pr[VC.Binding(BBind(BAvk))]
            + Pr[VC.Binding(BVC)]
            + Agg(AdvDDH_aggregate)
            + sqrt(L * Pr[VC.Binding(RegistryBindingVC(CFix(BFix)))])
            + (C+k)/q
            + N*L*Pred(AdvDDH_prediction)
            + L*bt(n, phi(alpha), t).
```

The theorem specifies the exact reduction modules; each DDH advantage is the
absolute difference between its two experiment probabilities. The Schnorr
batch-verification error is proved zero.

## Explicit hypotheses and scope

The theorem retains the existing group, encoding, distribution, VC, and PS
contracts of the component theories. Its additional premises are:

- Losslessness of lottery-key sampling and the six local `start`/`step`
  distributions of the adversary, proof-system, and extractor kernels.
- A nonnegative uniform `kernel_cap` bounding all three local runner budgets.
- Lottery-query decoding, validity of encoded topics in the multisignature
  message domain, and the paper's exponential lottery distribution `phi_exp`.
- The PS setup/setup-plus simulation equivalence and perfect VC correctness.
- For the final VC-only corollary, `wmax <= f*(1-f)*M`.
- The explicit numerical capacity inequalities below.

The agreed scope is the ordinary runners of explicit resumable models.
This is not a representation theorem for arbitrary EasyCrypt modules.
The proof system and the extractor are such models too (`MachinePS`,
`Extractor` in `STMSMachines`): stateless kernels that make one query per
step, with budgets at most `kernel_cap`. For the PS this restricts the
scheme itself, not only the adversary; the paper allows an arbitrary PS
and extractor. The VC and the PS's kernel transition functions remain
abstract. Cryptographic hardness remains
expressed as reduction advantages; the theorem does not assert that those
advantages are zero. The honest-coverage bound `coverage_tail`, now a
proved lemma, belongs to correctness and is not used by this
unforgeability composition.

## Looseness relative to the paper

The bound has the terms of [cor:public-ro-revisited], with every MS
term replaced by its Schnorr bound. It is weaker only in its constants:

- The H_2 capacity `C` and the output bound `k` are shared by the
  aggregate, canonicity and prediction reductions; the signing and
  key-generation capacities are per reduction. Sharing `C` costs nothing
  on `Pred` and the canonicity term, because the prediction and
  canonicity requirement `K*(7*D+2)` always exceeds the aggregate one
  `(4+P)*B`; it only gives `Agg` a larger `C`. (`C` is shared because the
  key oracles of the (iii) proof, reused by (vii), test it.)
- The capacities below are explicit polynomials that bound the
  reductions' counts, not the reductions' actual counts.
- The original DDH terms are fixed-group advantages. Signed variants and
  checked averaging arithmetic now support the generated-description
  argument below, whose uniform-program interpretation remains external.

## Signed DDH gaps and generated group descriptions

The original absolute-advantage theorems remain available with unchanged
statements. Signed variants now propagate through `SchnorrROM`,
`SchnorrOracle`, `SchnorrProduct`, `SchnorrSTMSGames`, and the complete
composition. In particular,
`SchnorrSTMSFinal.schnorr_end_to_end_vc_ddh_security_signed` replaces each
absolute DDH advantage by the signed difference `Pr[DDH1] - Pr[DDH0]`
for the very same reduction. The conventional final theorem is a corollary.
No nonnegativity premise on either signed gap is added.

Fix a security parameter and let `d` be the lossless distribution of public
group descriptions. Its support is finite under the paper's description-length
bound. For a description `g`, write `Delta_A(g)` and `Delta_P(g)` for the
aggregate and prediction reductions' signed gaps. Use common capacities
`C,S,S',G,k,L,N` for all descriptions. The paper fixes `q` at this security
parameter; the distribution of descriptions need not be a point mass.
Let `b(g)` be the third VC-binding reduction's success probability and let
`err(g)` collect the PS and other two VC probabilities, the numerical Schnorr
errors, the canonicity error, and the lottery tail. The signed final theorem
has the shape

```
p(g) <= err(g) + sqrt(L*b(g)) + G*Delta_A(g) + N*L*Delta_P(g).
```

`DDHGapAveraging.composed_gap_average` proves the probability-level lift:

```
E[p] <= E[err] + sqrt(L*E[b])
        + G*abs(E[Pr[DDH1_A|g]] - E[Pr[DDH0_A|g]])
        + N*L*abs(E[Pr[DDH1_P|g]] - E[Pr[DDH0_P|g]]).
```

The lemma uses finite-support expectation linearity, nonnegative common
coefficients, and `E[sqrt(L*b)] <= sqrt(L*E[b])` for `0 <= b <= 1`.
`constant_error_average` gives the corresponding one-gap component result;
`signed_gap_average` also permits errors varying with the description.
Averaging absolute gaps first would give the generally larger quantity
`E[abs(Delta)]`; that invalid substitution is not used.

To interpret this as the paper's generated-group experiment, use the same
uniform reduction code on the supplied group description in both DDH branches,
with the same `GrpGen` distribution and the paper's conditional oracle/setup
sampling. The law of total probability identifies its branch success
probabilities with the displayed expectations. No sign-dependent output flip,
choice of reduction, or advice about the sampled group is permitted. Common
query capacities must hold conditionally for every supported description.
If the group order varies across descriptions, retain reciprocal-order errors
inside the expectation or establish a common lower bound; do not silently
replace them by one fixed `q`.

**Mechanization boundary:** the signed concrete bounds and the abstract
expectation/Jensen arithmetic are machine-checked. The assignment of each
fixed-group theory to its conditional execution of one uniform generated-group
algorithm is a mathematical interpretation outside EasyCrypt. We have not
introduced a runtime representation of heterogeneous groups or proved a
universal PPT representation theorem. The component-interface restrictions
listed above continue to apply.

## Derived counts

Let `B = kernel_cap`, `D = budget_stride` (defined in
`SchnorrSTMSBudget`), `K = 2*max(0,t)+2`, and `P = 4*max(0,t)+1`.
The final theorem requires:

| Capacity | Sufficient bound |
| --- | --- |
| `qchal` | at least `(4+P)*B` and `K*(7*D+2)` |
| `qsign` (aggregate) | at least `2*max(0,n)*B` |
| `qsign_pred` (prediction) | at least `7*D` |
| `qgen` (aggregate) | at least `B` and `1` |
| `qgen_pred` (prediction) | fixed to `1` |
| `kout` | at least `max(0,t)` |
| `qlot` | at least `7*D+max(0,t)` |
| `nN` | at least `nmax` |

Challenge/signing/output capacities are nonnegative. These conservative
counts include forwarded simulation reads, signing, both aggregate checks
inside relation evaluation, extraction, and finalization. They are proved
for the exact reduction adapters, not assumed as whole-game query bounds.
The registry-size bound follows from weight validation. Whole-reduction
termination follows from local losslessness and bounded progress.

## Proof chain

- `SchnorrSTMSExecution.schnorr_machine_driver_probability` proves equality
  between the original `UnGrind(MachineBlot)` and the concrete scheduler
  `Drive` experiment, including setup and the eager weight boundary.
- `SchnorrSTMSModular`, `SchnorrSTMSLottery`, and `SchnorrSTMSComposed`
  apply modular security and the complete-game lottery bound.
- `SchnorrSTMSComponentCounts` through `SchnorrSTMSPredictionQueries`
  establish the exact adapters' key, signing, output, and challenge counts.
- `SchnorrSTMSAggregateTermination` and `SchnorrSTMSPredictionTermination`
  prove the reduction losslessness required by Schnorr security.
- `SchnorrSTMSEndToEnd` substitutes all three concrete Schnorr bounds.
- `SchnorrSTMSBinding` directly turns a registry-commitment collision into
  a VC position-binding violation, preserving the adversary's existing
  oracle state. `SchnorrSTMSFinal` applies this and the AVK-to-VC reduction.

No execution equality, whole-game query bound, whole-reduction losslessness,
or final security inequality is introduced as an axiom. Section-local
`declare axiom` declarations are generalized hypotheses of the resulting
lemmas, as listed above.

## Validation

All files are registered in `make check`, which checks proof bodies directly.
The complete 116-target `make check` regression passed with exit status 0
using EasyCrypt r2026.09 on 2026-11-25, including the final VC/DDH theorem
and `Consistency.ec` with the combined model. No admitted proofs occur in the new
Schnorr composition files.

`Consistency.ec` clones `SchnorrSTMSFinal` with concrete parameters,
proves all of its global axioms, and discharges every premise of the
final theorem in that model (`combined_end_to_end`): the exponential
`phi`, `wmax <= f*(1-f)*M`, perfect VC correctness, the count and
capacity inequalities, and the kernel, budget and PS setup-simulation
premises. The model is small (group order 2), so it shows that the
axioms and premises are jointly satisfiable, not that the bound is
meaningful there. `git diff --check` passes.

The build retains the existing OCaml 5.2.1 garbage-collector warning and
the existing `BrandK.guess` uninitialized-local warning. Neither is a new
proof failure.

### Signed-gap extension validation

On 2026-11-26, the signed core bounds, oracle adapters, composition and
averaging arithmetic passed individual checks. The full 117-target regression
(`make check EC=/home/aneto/.opam/ec/bin/easycrypt`) also passed with exit
status 0, including the combined consistency model. Existing theorem statements
are unchanged; no axioms or admitted proofs were added. `git diff --check`
passes. The earlier 116-target result above refers to the preceding revision.

### Correctness-budget extension validation

On 2026-11-26 the complete 119-target build passed with exit status 0,
including `STMSCorrBudget.eca` and `STMSCorrAbort.eca`. These add a
real-experiment budget corollary for generic aggregate correctness and an
abort-on-failed-check adapter; they do not change the Schnorr unforgeability
bound above. See HYPOTHESES.md, "Real-experiment generation budgets", for
the statements. The following extension closes the signing-domain and
security-game transfer obligations for the existing formal interfaces.

### Paper-game transfer validation

On 2026-11-26 the complete 122-target build passed with exit status 0.
`STMSPaperGames.eca` proves the paper SIGN exposure transfer, correctness
and AVK-correctness equalities, UF containment with the paper's final
message-domain check, and UnGrind abort normalization. It also composes the
correctness transfer with the existing budget normalization and proves
forwarded GEN/CORRUPT/SIGN call inequalities.

`MSPaperGames.eca` supplies the abort transfers for the five existing MS
computational security games. `SchnorrPaperGames.eca` supplies the
canonicity-game transfer. The transfer theories are included through
`SchnorrMS`, `SchnorrOracle`, and `HashRandRO`, preserving the MS/STMS game
state identities used in the existing final composition. These bridges
leave the numerical security
bounds and cryptographic hypotheses unchanged. They do not enlarge the
bounded-machine Schnorr theorem to arbitrary EasyCrypt modules, mechanize
PPT representation, or add a Schnorr correctness theorem. See
HYPOTHESES.md, "Paper-game transfers", for the exact statements and
termination premises. The paper comparison remains against local revision
`1b9e455`; no paper source was changed for this extension.

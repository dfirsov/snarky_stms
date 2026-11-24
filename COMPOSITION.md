# End-to-end Schnorr STMS composition

The final theorem is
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
`k = kout`, `L = qlot`, and `N = nN`. Let

```
Agg(d)  = (C + 1 + S*(C+S))/q + G*(d + (C+2)/q)
Pred(d) = S*(C+S)/q + G*(d + 3/q).
```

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
advantages are zero. The honest-coverage correctness axiom is not needed for
this unforgeability composition.

## Looseness relative to the paper

The bound is sound but weaker than [cor:public-ro-revisited]:

- One set of capacities (`S.qchal`, `S.qsign`, `S.qgen`) bounds both the
  aggregate and the prediction reductions. `Pred` therefore multiplies
  its DDH and `3/q` parts by `G >= kernel_cap`, although
  `SchnorrSTMSComponentCounts.schnorr_prediction_key_count` proves that
  the prediction reduction generates at most one key; the paper uses
  `Q_gen = 1` there. Its `S*(C+S)/q` part also uses the shared counts.
- The capacities below are explicit polynomials that bound the
  reductions' counts, not the reductions' actual counts.

## Derived counts

Let `B = kernel_cap`, `D = budget_stride` (defined in
`SchnorrSTMSBudget`), `K = 2*max(0,t)+2`, and `P = 4*max(0,t)+1`.
The final theorem requires:

| Capacity | Sufficient bound |
| --- | --- |
| `qchal` | at least `(4+P)*B` and `K*(7*D+2)` |
| `qsign` | at least `2*max(0,n)*B` and `7*D` |
| `qgen` | at least `B` and `1` |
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
The complete 115-target `make check` regression passed with exit status 0
using EasyCrypt r2026.09 on 2026-11-24, including the final VC/DDH theorem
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

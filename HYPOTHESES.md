# Hypotheses of the formalized theorems

This file lists every hypothesis (EasyCrypt `declare axiom` inside a
section, which becomes a premise of the generalized theorem, or a global
`axiom`) of the formalization of [thm:stms-modular-security],
[thm:ro-hash-unpredictable-outputs], [lem:akey-commitment],
[lem:fixing-from-binding], [eq:public-cumulative-lottery],
[thm:lottery-ro-fixing], [thm:lottery-ro-bounds] and
[thm:schnorr-ms-security], and of the end-to-end Schnorr STMS theorem,
with the place in the paper it comes from and the reason the proof
needs it. Theorems are named after their labels
(`stms_modular_security_i` to `_iv`, `ro_hash_unpredictable_outputs`,
`akey_commitment`, `fixing_from_binding`, `public_cumulative_lottery`,
`lottery_ro_fixing`, `lottery_ro_bounds`, `schnorr_*` for the Schnorr
parts), except the end-to-end theorem
`schnorr_end_to_end_vc_ddh_security` (see `COMPOSITION.md` and
"Completed Schnorr end-to-end instantiation"). The global axioms have a
model (see "Global axioms").

Paper references are LaTeX labels of the paper source (its Overleaf
project), written `[label]`. The model
follows Overleaf commit e6d7938, rechecked against 1b9e455 (2026-11-23)
and 178485c (2026-11-25), neither of which changes a mechanized statement; "Notes on the paper" lists the
remaining differences.

## Scope of the mechanization

The theorems listed above are mechanized with the following
restrictions. None of them changes a bound; each narrows the class of
schemes or adversaries a theorem covers.

- **Specialized, not generic.** [thm:ro-hash-unpredictable-outputs],
  [lem:fixing-from-binding], [thm:lottery-ro-fixing] and
  [thm:lottery-ro-bounds] are stated in the paper for a generic hashing
  scheme, commitment and MS. `HashRandRO`, `LotteryRO` and `LotteryBounds`
  extend (`clone include`) the theory of the construction, so they are
  proved for its MS, its lottery encoding (premise `enc_pub`, see "Notes
  on the paper") and the commitment `Com = STMS.AKey`. MS, Hash and VC
  remain abstract.
- **Adversary class of the lottery theorems.** They cover UnGrind
  adversaries of the form `Drive(MSc, As)` (stoppable machines), not every
  module of the interface (see "The adversary").
- **End-to-end Schnorr theorem.** It covers the ordinary runners of
  explicit resumable kernels. The proof system and the extractor are such
  kernels too: stateless, one query per step, with budgets at most
  `kernel_cap`. For the PS this restricts the scheme, not only the
  adversary (see "End-to-end ROM scope" and `COMPOSITION.md`).
- **VC class.** VC operators query no oracle (see "VC class"), so the
  random-oracle Merkle VC of [cor:public-ro-merkle] is not covered.
- **Unrestricted.** Parts (i)–(iv) of [thm:stms-modular-security],
  [lem:akey-commitment], [eq:public-cumulative-lottery] and the parts of
  [thm:schnorr-ms-security] quantify over all adversary modules of their
  interfaces, subject to their stated query budgets.
- **Running time.** EasyCrypt has no notion of polynomial time. The
  reductions are explicit modules and the query counts of the end-to-end
  theorem are derived, but running times are not formalized.

Oracle model throughout: the component oracle is a fixed function `FO.h`
drawn once from an arbitrary distribution `dh` ([sec:basic-conventions], [sec:random-oracle-model]).

## Global axioms

Global axioms are assumed by every theorem, so the file
`proof/Consistency.ec` checks that they have a model. It gives three:

- `Model` clones `LotteryBounds`, the top theory of the generic STMS
  chain, with degenerate parameters (`n = t = Nmax = 1`, `M = 2`, `phi`
  the identity, a VC that never commits).
- `SModel` clones `SchnorrMS` over the cyclic group Z_2 (see the Schnorr
  section); `SInputModel` gives the finite Schnorr-input enumeration of
  `SchnorrOracle`.
- `Combined` clones `SchnorrSTMSFinal`, the top of the end-to-end Schnorr
  STMS chain. It contains `SchnorrProduct` (hence `SchnorrMS`) and
  `STMSMachineFinalize` (hence `LotteryBounds`) over shared types, with
  the encoding axioms that relate them, so it subsumes the other two.
  Parameters: group Z_2, `n = t = Nmax = W_max = 1`, `M = 4`, and the
  paper's `phi(r) = 1 - (1-f)^r` with `f = 1/2`; commitments, openings,
  topic tags and bodies are unit, so the MS message type is finite.

`Combined` also satisfies every premise of the final theorem
`schnorr_end_to_end_vc_ddh_security`: `phi_exp`, `W_max <= f(1-f)M`, a
perfectly correct VC, lottery-encoding parsing, the topic domain,
`schnorr_count_parameters` and the `qlot`/`nN` capacities, and, for
explicit kernels that stop at once, losslessness, the budget cap and the
PS setup/setup-plus simulation. `combined_end_to_end` is the theorem
instantiated in this model with no premise left, so its premises are
jointly satisfiable. The models show consistency only: the group has
order 2, so the instantiated bound is trivial. The coverage tail is a
proved lemma, not an axiom, so it needs no model (see "Coverage tail").

Each clone uses `proof *`, which turns every axiom into an obligation,
and EasyCrypt refuses any later declaration while one is open. Every
clone in `Consistency.ec` is followed by further declarations, so a
missing `realize` fails compilation. (Only at the end of a file would an
open obligation pass silently; `easycrypt cli` lists open obligations as
"Remaining lemmas to prove".)

The other section hypotheses (`declare axiom`) are premises of
individual theorems, not global axioms. Apart from those of the final
theorem, `Consistency.ec` does not show them jointly satisfiable.

### Constraints on the parameters

| Axiom | File | Why |
|---|---|---|
| `ge1_t`, `t_le_n` | STMSDef, STMSConstruction | `1 <= t <= n` ([sec:stms-model]): a certificate has at least one share, and at most one per lottery index |
| `ge1_nmax` | VectorCommitment, STMSDef, STMSConstruction | `Nmax >= 1`: the registry capacity |
| `ge1_wmax` | STMSDef, STMSConstruction | `W_max >= 1`: the public bound on the total stake ([sec:stms-model]) |
| `ge2_M` | STMSConstruction (given by `M_ge2` in HashRandRO) | the hash range `[0..M-1]` has at least two values |
| `phi_range` | STMSConstruction | the stake function maps `[0,1]` to `[0,1]` ([sec:stms-construction], "Fix a stake function phi : [0,1] -> [0,1]"); honest thresholds `floor(M phi(w/W))` therefore lie in `{0..M}` and pass share parsing |
| `alpha_bounds`, `beta_bounds` | STMSDef, STMSConstruction | `0 <= alpha < 1`, `0 < beta <= 1` ([sec:stms-model]) |
| `ge1_n`, `t_bnd`, `ge1_M` | LotteryCount (theory `Counting`) | `1 <= t <= n`, `M >= 1` for the counting bound; `LotteryBounds` discharges them where it clones `Counting` (from `ge1_t`, `t_le_n`, `ge2_M`) |
| `ge1_qgen` | STMSCorr | `Q_gen >= 1` in [eq:stms-modular-aggregate-correctness] |
| `op [lossless] VC.dsetup` | VectorCommitment | VC setup terminates |
| `op [lossless] dO` | HashRandRO | the auxiliary oracles Omega are always defined |

### Interfaces of abstract operators

| Axiom | File | Why |
|---|---|---|
| `enc_top_inj`, `enc_full_inj`, `enc_top_full` | STMSConstruction | valid topics (`1 <= N <= Nmax`, `0 < W <= Wmax`) and their full messages have unique encoding preimages; the topic/body tags are disjoint. Malformed integer fields may share a rejection encoding |
| `enc_lot_idx`, `enc_lot_inj` | STMSConstruction | the lottery encoding `<x, j, z>_L` (encoded topic, index, projection; no key) fails outside `j in [1..n]` and is injective where defined ([app:stms-construction-conventions], "Encodings") |
| `mdom_msp` | STMSDef | messages admissible for an aggregate key are in the message space ([sec:stms-model]); `STMSConstruction` discharges it, since its `mdom` is defined to imply `msp` |
| `app_msp_ms` | STMSConstruction | encoded application messages are admissible MS messages |
| `enc_lex_total`, `enc_lex_anti`, `enc_lex_trans` | STMSConstruction | the lexicographic order on canonical share encodings is a total order; the canonical encoding is injective on the tuple of share fields (`share_fields`), so the order is stated on these tuples. It breaks ties among candidates at the same index ([app:stms-construction-conventions], "Enumeration in aggregation") |
| `VC.commit_size`, `VC.verify_pos` | VectorCommitment | Commit takes vectors of length `1..Nmax`; Verify rejects positions outside `[1..Nmax]` ([app:primitive-details] (VC)) |
| `HinFin.enum_spec` (clone of `FinType`) | HashRandRO | the domain of the lottery oracle H is finite (see "The split oracle") |
| `InputFin.enum_spec` (clone of `FinType`) | SchnorrOracle | the complete Schnorr oracle input type is finite, corresponding to bounded messages and hash keys; `Consistency.ec` constructs an enumeration for the Schnorr model |
| `dAux_ll` | SchnorrProduct | the independent auxiliary-oracle function sampler is lossless; no security property of the auxiliary oracle is assumed |

### Mathematical facts

None. The coverage bound of part (ii) ([eq:stms-honest-coverage-tail],
the lower Chernoff tail, with the product bound before it) was a global
axiom and is now the proved lemma `coverage_tail` (see "Coverage tail"
below). Like every proof here, it relies on EasyCrypt's standard
library, whose exponential and logarithm (`RealExp`) are axiomatized
there (`exp0`, `expD`, `exp_mono`, `le_ln_up`, ...).

The oracle distribution of [thm:ro-hash-unpredictable-outputs] is a definition, not an axiom:
`dh = dmap (dH * dO) combine` in `HashRandRO` (lemma `dh_split`), and its
losslessness `dh_ll`, an axiom of `STMSUF`, is proved there.

## Common to parts (ii) and (iii): determinism (Step 0)

| Hypothesis | Statement | Why |
|---|---|---|
| `ver_det`, `akey_det`, `asig_det`, `aver_det` | `MSc(FO).ver/akey/asig/aver` terminate, return `ver_f/akey_f/asig_f/aver_f FO.h ...`, and leave `glob MSc` unchanged | the paper's "deterministic for fixed parameters and oracle" ([sec:ms-component]); lets finalizers and reductions recompute verification and aggregation as operators |
| `eval_det` | `H(FO).eval` terminates and returns `eval_f FO.h k x`, `glob H` unchanged | Hash.Eval is deterministic ([sec:hashing-schemes]) |

## Part (iv): aggregate-key collision resistance (`stms_modular_security_iv`, `proof/STMSAvk.eca`)

```
Pr[AvkCR(A)] <= Pr[VC-Binding(B_bind(A))]                        (stms_modular_security_iv)
```

This is [eq:stms-avk-cr-binding]. The registry commits to the keys and
the thresholds `theta_I = floor(M phi(w_I/W))`, not to the stakes, so
two different stake vectors with the same total give different
registries only if the thresholds separate the stakes. Premises:

| Premise | Statement | Paper |
|---|---|---|
| `VC.perfectly_correct` | as in part (i) | [sec:component-correctness] |
| `phi_exp` | `0 < f < 1` and `phi = fun r => 1 - exp (r * ln (1 - f))` | hypothesis of part (iv) |
| `W_max <= f(1-f)M` | as reals | hypothesis of part (iv) |

The last two give [lem:threshold-injective] (`threshold_injective`,
`proof/STMSConstruction.eca`): `0 <= w' < w <= W` and
`1 <= W <= f(1-f)M` imply `theta w' W < theta w W`. It is proved, with
`ln(1-f) <= -f` and `1 + x <= exp x`, as in the paper. Hence equal
registries under equal totals have equal stakes (`registry_inj`).

## Part (iii): aggregate-signature unforgeability (`stms_modular_security_iii`, `proof/STMSUF.eca`)

The reductions `BBatch`, `BMS` and `Blot` (and their helpers `SigF`,
`FwdO`, `SigU`, `FwdU`) send every oracle query to their oracle
parameter `O` and run `SimR`, the simulator without the analysis flags.
The flags (`GF.ext`, `GF.creg`, `GF.copen`, `GF.ind`, `GF.cnt`) read
`FO.h`, so only the analysis game (`Sim`) computes them; the lemma
`Sim_runR_eq` relates the two simulators. `BVC` samples its own oracle,
as the VC games have none.

| Hypothesis | Statement | Why |
|---|---|---|
| `setup_plus_sim` | the augmented PS setup outputs the honest PS parameters with the same component state | [def:ps-knowledge-soundness] (simulation of setup by the extractor's setup). The extractor `X` cannot access `glob P` (module restriction), so the hypothesis also makes `P.setup` leave `glob P` unchanged: the PS keeps no state between its algorithms. This is the paper's syntax, in which PS.Setup outputs `pp` and Prove and Verify receive it as input ([sec:proof-system-syntax]) |
| `setup_tr`, `gen_tr`, `msig_tr`, `hgen_tr` | `MSc.setup/gen/sig` and `H.gen` on the traced oracle leave the PS trace unchanged | domain separation of H_PS ([sec:random-oracle-model]): the MS/AGG-UF/BATCH/UnGrind challengers run these algorithms untraced, while the analysis game runs them traced |
| `extract_ll`, `verify_ll` | the extractor and the PS verifier terminate | PPT |
| `VC.perfectly_correct` | premise of `stms_modular_security_iii` | a standing assumption of [thm:stms-modular-security]: perfect VC correctness ([sec:component-correctness]; [def:vc-correctness]) |

Global axioms used: `VC.verify_pos` (Verify rejects positions outside
`[1..Nmax]`, [app:primitive-details] (VC)), `VC.commit_size`, the encoding axioms of the
construction (`enc_top_inj`, `enc_full_inj`, `enc_top_full`,
`enc_lot_idx`, `enc_lot_inj`, `app_msp_ms`).

## Part (i): aggregate-key correctness (`avk_corr`, `stms_modular_security_i`, `proof/STMSAvk.eca`)

```
Pr[AvkCorr(A)] <= Pr[VC-Corr(B_VCkey(A))]                        (avk_corr)
Pr[AvkCorr(A)]  = 0          if VC.perfectly_correct             (stms_modular_security_i)
```

The second line is [eq:stms-avk-corr-vc] of [thm:stms-modular-security](i). The paper assumes
perfect VC correctness for all of [thm:stms-modular-security] ([sec:component-correctness]). `VC.perfectly_correct` is that assumption as a property of
the operators: for parameters in the support of Setup and every vector of
length in `[1..Nmax]`, Commit succeeds and every position opens and
verifies. It makes the VC correctness advantage zero for every adversary
(`VC.corr_perfect`). No other hypotheses.

## Part (ii): aggregate-signature correctness (`stms_aggcorr`, `stms_modular_security_ii`, `proof/STMSCorr.eca`)

```
Pr[AggCorr(A)]  <=  Pr[AVK-CR(B_avk)]
                  + Q_gen * (2 Pr[RandExt(B_rand)] - 1)
                  + exp(-eta n)                                  (stms_modular_security_ii)
```

This is [eq:stms-modular-aggregate-correctness] of [thm:stms-modular-security](ii). It follows from `stms_aggcorr`,
which holds without perfect VC correctness and PS completeness and has
two more terms, `Q_open Pr[VC-Corr(B_VCcorr)] + Pr[PS-Complete(B_PS)]`
(the bound of the earlier paper version). `stms_modular_security_ii` has
two more premises than `stms_aggcorr` (see "Premises of
`stms_aggcorr`" below):

| Premise | Statement | Paper |
|---|---|---|
| `VC.perfectly_correct` | as in part (i) | [sec:component-correctness] |
| perfect PS completeness | `forall (B <: PS.Adv_Complete {-P, -FO}), hoare[PS.Complete(RS(MSc, H), P, FO, B).main : true ==> !res]` | [sec:component-correctness], and [sec:proof-system-syntax]: "zero rejection for every output of the two setups, every random-oracle table, and every admissible pair (x, z)". The adversary may be unbounded. It does not touch the prover state or the oracle table, which it reaches only through its oracle parameter |

### Honest parameters and valid key pairs

`pp_ok h pms` (abstract) means that `pms` are honest MS parameters for the
oracle `h`, e.g. in the support of MS.Setup. `kp_valid h pms sk vk`
(abstract) means a valid key pair.

| Hypothesis | Statement |
|---|---|
| `msetup_ok` | `hoare [MSc(FO).setup : true ==> pp_ok FO.h res]` |
| `dgen_valid` | `pp_ok h pms => k \in dgen h pms => kp_valid h pms k.1 k.2` |
| `kp_pp` | `kp_valid h pms s v => pp_ok h pms` |

*Paper:* the correctness notions ([def:ms-correctness]) are over honestly
generated parameters and keys.

*Why:* `sig_ok`, `enc_ok` and `agg_ok` below are needed only for honest
parameters and valid keys. Restricting them this way keeps them
satisfiable by a scheme whose verification rejects malformed parameters.
An instantiation can take
`kp_valid h pms s v = pp_ok h pms /\ (s, v) \in dgen h pms`, which makes
`dgen_valid` and `kp_pp` immediate. `kp_pp` is used once, in the GEN
oracle of the hybrid coupling, to recover `pp_ok` from the validity of the
reserved key.

### Key generation is stateless sampling

`gen_dist`: `MSc(FO).gen` is equivalent to sampling `dgen FO.h pms`, and
leaves `glob MSc` unchanged. `dgen_ll`: `dgen` is lossless. Both hold for
all parameters: a PPT algorithm terminates on any input, and statelessness
is a property of the code.

*Paper:* proof of (ii), reduction B_rand,k: "generating the reserved key
before its position is requested preserves the honest distribution".

*Why:* the hash-randomness game RandExt generates its key at
initialization, before the adversary runs, whereas in the correctness
game the K-th key is generated at the K-th GEN query. Moving the
generation earlier is an eager-sampling argument, which needs key
generation to be a sampling independent of the scheme's state. This holds
for Schnorr, List-Schnorr, BLS and List-BLS.

### `sig_ok`: perfect individual correctness and honest-projection uniqueness

```
phoare [MSc(FO).sig : arg = (pms, s, x) /\ kp_valid FO.h pms s v /\ MS.msp pms x
        ==> ver_f FO.h pms v x res /\ MS.proj pms res = projf FO.h pms s x] = 1%r
```

For a valid key pair (hence honest parameters, by `kp_pp`) and an
admissible message, honest signing terminates and returns a signature that

1. verifies under the public key: *perfect individual correctness*
   ([def:ms-correctness]). The final game of the proof needs every terminal
   share of a position in T to pass the two individual checks of ASig's
   scan and the relation's eligibility test.
2. has projection `projf h pms sk x`, an operator of the key and message
   only: *honest-projection uniqueness* ("the same projection for all
   honest signatures of an honestly generated key on an admissible
   message", hypothesis of [thm:stms-modular-security](ii)). It is used three times:
   - the event Short is defined with reference rows `lrow` computed from
     `projf`, so the analysis needs no extra signing call (the paper
     signs once more after the output of A);
   - the lottery values of the terminal shares, signed with fresh coins
     in `sign_row`, equal the reference rows, so `|J| >= t` means that
     the terminal shares win at at least t indices;
   - in the hybrid, the signature computed inside RandExt's CHALLENGE and
     the signatures B_rand computes for later generations give exactly
     `lrow`, whatever their coins and the scheme state.

### `enc_ok`: honest projections of encoded topics encode at every lottery index

```
kp_valid h pms s v => MS.msp pms (enc_top tp) => 1 <= j <= n =>
  projf h pms s (enc_top tp) <> None
  /\ enc_lot (enc_top tp) j (oget (projf h pms s (enc_top tp))) <> None
```

In the model, both the projection (`MS.proj`, returning `sproj option`)
and the lottery encoding `<x, j, sigma_f>_L` (`enc_lot`, returning
`lin option`) may fail. `enc_ok` says that neither fails for a valid key,
an admissible encoded topic `x = <tp>_T`, and an index in `[1..n]`. It
says nothing about other messages: the lottery encoding takes an encoded
topic and "fails on any other input" ([app:stms-construction-conventions]), so the hypothesis is
stated for encoded topics only.

*Paper:* proof of (ii), B_rand,k: "Each challenge uses a valid encoded
input, so total hash evaluation ensures that it returns a range value"
(the check `v <> ⊥` of CHALLENGE in RandExt never fires).

*Why:*
- hybrid step: in H_K the row of generation K is uniform in
  `[0..M-1]^n`. If the encoding failed at an index j, the real attempt
  loses at j and CHALLENGE returns ⊥ in both worlds instead of a uniform
  value, so B_rand would not bridge H_{K-1} and H_K;
- tail bound: `coverage_tail` is stated for rows with every entry uniform,
  which gives the per-index covering probability b-; an honest row losing
  by encoding failure invalidates that premise.

It holds for the Jubjub/Schnorr prototype, whose encoding is total on
encoded topics.

### `agg_ok`: perfect aggregate correctness

`pp_ok h pms => l <> [] => all (individually valid) l => listver_f h pms x l`.

*Paper:* a standing assumption of [thm:stms-modular-security] ([sec:component-correctness]); the proof of (ii) uses it as "Perfect aggregate MS
correctness covers such lists of valid signatures and makes both
batches of the relation accept". The scan of ASig may select
shares supplied by the adversary in the response family; the relation
requires the topic and full-message batches of the selected shares to
aggregate and verify.

### Termination of the components

`msig_ll`, `prove_ll`, `verify_ll`: MS signing, the PS prover and the PS
verifier terminate (PPT). The analysis drops the part of the game after
the share selection (terminal signing, selection, proving, verifying) when
bounding events fixed before it (badVC, Short, Cons); in pRHL this needs
that part to terminate.

`hgen_ll`, `msetup_ll`, `psetup_ll`: Hash.Gen, MS.Setup and PS.Setup
terminate (PPT). The hybrid step computes the advantage of B_rand as
`Pr[b' = 0 | b = 0] - Pr[b' = 0 | b = 1]`, using
`Pr[b' = 1 | b = 1] = 1 - Pr[b' = 0 | b = 1]`, which needs the whole
hash-randomness game RandExt(B_rand) to terminate.

### Adversary

| Hypothesis | Statement | Why |
|---|---|---|
| `A_setw_ll`, `A_find_ll` | A terminates given terminating oracles | PPT; B_rand cannot answer the corruption of the reserved key (it does not know the key), so the coupling of B_rand with the hybrids is up to that event, which in pRHL requires termination of the remaining execution; also needed for termination of RandExt(B_rand) |
| `A_qgen` | in the find stage, A makes at most `qgen` counted fresh GEN queries against every replacement oracle and every counter bound `CntO.nn` | This is the original, stronger premise used internally by the hybrid proof. `STMSCorrBudget.stms_modular_security_ii_real_budget` now derives it for an explicit wrapper from a budget on the actual correctness experiment; see below. |

### Real-experiment generation budgets (2026-11-26)

`proof/STMSCorrBudget.eca` exports
`stms_modular_security_ii_real_budget`. It has the original adversary on
its left-hand side and the original numerical bound. Its explicit AVK and
hash-randomness reductions use `Normalize(A)`. All component hypotheses
are the existing correctness hypotheses; their required termination facts
are derived in `construction_termination`.

The replacement budget premise is

```
hoare [Experiment(STMSc(MSc,H,P),Observe(A)).main :
       true ==> Watch.used <= qgen]
```

This is a bound on the full real experiment (for all initial memories),
not on arbitrary replacement oracles. `Observe` passively instruments the
adversary; `observe_game` and `experiment_eq` preserve the correctness
experiment. `observe_registry` and `observe_fresh_count` establish that the
counter increments exactly when the real GEN executes KGen: the index is
in range and has not previously been generated or corrupted. A legitimate
CORRUPT returning `None` still marks its position. Repeated GEN calls do
not count again. The existing standing requirement `1 <= qgen` remains.

`Normalize` records the registry size from SetW, filters out-of-range GEN
and CORRUPT requests, and caps fresh GEN forwarding at `qgen`. Its counters
are reset at Find. `normalized_qgen` proves the original universal premise
for every permitted replacement oracle and arbitrary `CntO.nn`.
`normalized_correctness` proves equality of correctness-failure probabilities
under the real-experiment budget. `cap_forwards_no_more` proves that the
wrapper forwards no more GEN, CORRUPT or SIGN calls than requested; it adds
no random-oracle calls.

`proof/STMSCorrAbort.eca` separately supplies an absorbing failed-check
game, `AbortingExperiment`, and a public-interface adapter `StopInvalid`.
`aborting_correctness` proves equality with the continuation-style game
using that adapter; `aborting_normalized_correctness` composes the adapter
with the budget wrapper. Failed checks suppress subsequent oracle calls
and force a losing output. The adapter does not mistake legitimate `None`
responses to GEN/CORRUPT for failed checks. `stop_forwards_no_more` checks
the corresponding GEN/CORRUPT/SIGN call inequalities. The adapter's
termination follows from the existing adversary termination contract.

The formal-check adapter above remains useful independently. The paper's
SIGN rule and the other game transfers are handled by the following
extension; no admissible-signing-query convention is required.

### Paper-game transfers

`proof/STMSPaperGames.eca` uses the checked local paper source `1b9e455`.
Its `PaperO` checks the honest position and matching key, calls all `n`
signing positions, and records exposure even for out-of-domain messages.
This is the paper's SIGN rule; the core `STMSO` definition is unchanged.

For the concrete modular construction `STMSc`, `invalid_sign` and
`invalid_row` prove that a message outside `app_msp` returns only bottom
shares and leaves component and oracle state unchanged. The public adapter
simulates this row and tracks the exposure omitted by `STMSO`. It tracks
GEN/CORRUPT through the public interface, including corrupt-before-generate
and legitimate `None` responses. `exposure_union` relates the two exposure
maps throughout execution.

| Result | Checked transfer |
|---|---|
| `paper_correctness` | Exact equality of paper AGG-CORR failure probability with formal AGG-CORR against `PaperCorrectnessAdapter(A)`. Removing the extra exposure from the final participant set makes the finalizer's eligible set identical (`exposure_filter`). |
| `paper_avk_correctness` | Exact equality for AVK-CORR using `PaperAvkCorrAdapter`. |
| `paper_unforgeability` | Paper UF probability is at most formal UF against `PaperUFAdapter`. The paper's exposure set is larger, stakes are nonnegative, and its final `mdom a m` implies `app_msp m`. |
| `paper_ungrind` | Exact equality between absorbing failed-check UnGrind and formal UnGrind against `PaperUGAdapter`. |
| `paper_normalized_correctness` | Composes the correctness transfer with the existing budget normalizer, with a fresh-generation budget on the actual adapted experiment. |
| `paper_forwards_no_more`, `paper_uf_forwards_no_more` | The public signing adapter forwards no more GEN, CORRUPT, or SIGN requests than the adversary makes. It introduces no RO calls. |

`proof/MSPaperGames.eca` supplies explicit absorbing paper games and
public-interface adapters for MS aggregate UF, individual UF, projection
UF, projection prediction, and projection uniqueness. Each paper success
probability is bounded by the existing continuation-style game against its
adapter. `proof/SchnorrPaperGames.eca:paper_canonicity` gives an exact
probability equality for the existing Schnorr canonicity game, with an
empty final list after failure.

The transfer theories are included in the existing composition chain:
`SchnorrMS` instantiates `MSPaperGames` over its original `MS.MSO` state,
`SchnorrOracle` includes `SchnorrPaperGames`, and `HashRandRO` includes
`STMSPaperGames`. Thus the final Schnorr theory inherits the transfers over
the same MS/STMS games used by its security proofs, rather than an unrelated
copy of their registry state.

These are checked game transfers, not new security assumptions or new
component instantiations. One-sided UF/MS transfers take explicit
losslessness inputs for their terminal algorithms: STMS `aver`; MS
`akey`/`aver`, `sig`, or `ver` as applicable. These are the existing
termination contracts, not new axioms. Correctness budget composition
likewise uses the existing component and adversary termination contracts;
`paper_find_ll` and `paper_setw_ll` preserve the adversary contracts.

The transfers cover typed games and the existing construction interfaces.
They do not mechanize a byte-level parsing model or a representation theorem
for arbitrary PPT programs in the bounded Schnorr runner. The bounded-runner
scope, component-interface restrictions, and the paper team's theorem
corrections remain separate. This adds no Schnorr correctness instantiation.

Validation: on 2026-11-26 the three paper-transfer files passed direct
checks, and the full 122-target
`make check EC=/home/aneto/.opam/ec/bin/easycrypt` build exited with status 0.
The paper-transfer extension adds no axiom declarations or admitted proofs.
The earlier correctness-budget extension passed its 119-target build.
Existing theorem statements are unchanged.

### Coverage tail (lemma `coverage_tail`, `proof/STMSCorr.eca`)

Independent uniform rows `dlist (dlist [0..M-1] n) |T|` for a set T of at
most Nmax positions with stakes summing to at least `beta W`, thresholds
`floor(M phi(w/W))`, `phi(r) = 1 - (1-f)^r`, `0 < f < 1`, nonnegative
stakes, `W > 0`, and
`t/n < b- := phi(beta) - Nmax/M`: the number of covered indices is below
t with probability at most `exp(-eta n)`, `eta = (b- - t/n)^2/(2 b-)`.

This is [eq:stms-honest-coverage-tail] of the paper and the product bound
before it, combined. It was a global axiom; it is now proved, with the
same statement, from the generic lemmas of `proof/Chernoff.ec`:

| Step | EasyCrypt | Content |
|---|---|---|
| Independence across indices | `covered_dist` (with `dlist_dprod`) | the covered indices of the rows are i.i.d. Bernoulli(p), p = Pr[a column is hit] |
| Per-index probability | `colhit_prob`, `mu_ge_thr` | p = 1 - prod_i (1 - theta_i/M) |
| Product bound | `prod_perturb`, `prod_exp_nth` | prod_i (1 - theta_i/M) <= prod_i (1-f)^(w_i/W) + |T|/M <= (1-f)^beta + Nmax/M, so p >= b- |
| Lower Chernoff tail | `binomial_lower_tail` (`bt_lower_mgf`, `expN_quad`) | Pr[Bin(n, p) < t] <= e^(l t) (1 - p + p e^(-l))^n <= exp(-eta n) for p >= b-, with l = 1 - t/(n b-) |

The last step uses `e^(-l) <= 1 - l + l^2/2` for `l >= 0`, derived from
`e^l >= (1 + l/m)^m` and the Archimedean property, since the standard
library has only first-order bounds on `exp`.

### Advantage of B_rand

The term `qgen * (2 Pr[RandExt(B_rand)] - 1)` omits the absolute value
of [def:hash-projection-extraction] (`Adv^RandExt = |2 Pr[RandExt] - 1|`). The signed
quantity is at most `Adv^RandExt`, so this bound implies the paper's. The
hybrid argument proves the identity
`Pr[H_0] = Pr[H_qgen] + qgen * (2 Pr[RandExt(B_rand)] - 1)`.

### Premises of `stms_aggcorr`

`1 <= qopen`, `0 < f < 1`, `phi = (fun r => 1 - (1-f)^r)`,
`t/n < bminus`.

The VC term is proved with factor 1: Commit, Open and Verify are
deterministic public operators in the model, so B_VCcorr finds the
failing terminal attempt itself after the output of A. The earlier
paper version had a factor Q_open (guessing the failing attempt), needed
only for randomized openings; the bound with any `Q_open >= 1` follows.
The current paper drops the term, since VC correctness is perfect.

## [thm:ro-hash-unpredictable-outputs]: hash randomness in the random-oracle model (`ro_hash_unpredictable_outputs`, `proof/HashRandRO.eca`)

```
|2 Pr[RandExtA(MSc, H, FO, A)] - 1|  <=  Q_lot * Pr[PROJ-PRED(MSc, FO, BA(MSc, H, A))]
```

The left-hand side is the advantage of [def:hash-projection-extraction], for the
RandExt game of the construction (lottery encoding `enc_lot`, topic
projections, full-signature reveals).

**Specialization.** The paper states the theorem for any projected MS,
hash domain, finite range R and encoding `enc(vk, m, j, pi)` that may
depend on vk and need only be injective across indices for fixed
`(vk, m, pi)`. The formal theorem is the instance the paper uses
([sec:stms-lottery-lemmas]): the construction's `enc_lot`, which ignores
vk and is injective jointly (`enc_lot_inj`), and R = `[0, M)`. The proof
uses injectivity only across indices for a fixed message and projection
(`HashRandRO.eca`, the single use of `enc_lot_inj`), so generalizing the
encoding would not change it, but the clone parameters would have to.
The encodability hypothesis is generalized instead (`enc_pub`, see
below).

`RandExtA` is RandExt in which the adversary also receives the public
algorithms as oracles: `MA` (the eight procedures of MS) and `HA`
(`Hash.Gen`, `Hash.Eval`), implemented by the scheme under attack. In the
paper the adversary runs these algorithms itself, and their queries to H
count towards `Q_lot` ("distinct queries to H in the complete game"). An
adversary of the original game is the special case that ignores `MA` and
`HA` (`RandExt_Ign`). The oracles are what makes B_rand of part (ii) an
adversary of this theorem (see "Composition with part (ii)" below).

`BA` is the reduction of the paper:
- one GEN query and no CORRUPT;
- reveals forwarded to SIGN;
- challenges answered with uniform values;
- H sampled lazily; A's `Hash.Eval` calls are answered as queries to it;
- A's MS algorithm calls run on the prediction game's oracle (they do not
  query H);
- one of the at most `Q_lot` recorded queries parsed and decoded.

It outputs bottom when there is no target, no recorded query, or a parse
or decoding failure. Bottom is modeled as the handle `h0 + 1`, which B
never generates, so the PROJ-PRED finalizer rejects it.

`BA` runs the MS procedures of the module `MSc`, so it shares `glob MSc`
with the PROJ-PRED challenger. For stateless MS (the paper's MS is a
tuple of algorithms) this is local execution of public code. For an
`MSc` with mutable state the PROJ-PRED term would be for an adversary that
can touch that state. `sig_proj` already requires signing to be
stateless; the other procedures are not constrained.

### The split oracle (global, in `proof/HashRandRO.eca`)

The theory clones `STMSCorr` with the component oracle's domain and range
fixed to disjoint unions: `in_t = HQ of hin | OQ of oin` and
`out_t = HR of int | OR of oout`. Queries `HQ a` go to the lottery
oracle H, queries `OQ b` go to the auxiliary family Omega.

| Axiom or definition | Statement | Why |
|---|---|---|
| `HinFin` (clone of `FinType`) | the domain `hin` of H is finite | H is evaluated on bounded-length strings. The proof replaces the eager H (part of the fixed function `FO.h`) by a lazily sampled one with `PROM.FinEager`, which needs a finite domain |
| `dh` (definition, lemma `dh_split`) | `dh = dmap (dH * dO) combine`: the H part is uniform on `[0, M)` at every point (`dH`, the uniform function distribution), independent of the Omega part, which is drawn from an arbitrary lossless `dO` | "Fix a random oracle H with range R and a family Omega of public auxiliary random oracles sampled independently of H" |

### Section hypotheses (premises of `ro_hash_unpredictable_outputs`)

| Hypothesis | Statement | Paper |
|---|---|---|
| `hpar_hq` | `hpar (hq k z) = Some (k, z)` | the outer encoding `<hk, z>` is injective, with parsing |
| `dec_enc` | `enc_lot x j z = Some l => dec l = Some z` | the decoder `dec` inverts the lottery encoding |
| `eval_ro` | `H(FO).eval(k, x)` terminates, returns `hval FO.h (hq k x)` (the H part at `HQ <k, x>`), state unchanged | `Hash.Eval(hk, z) = H(<hk, z>)` |
| `hgen_noH`, `setup_noH`, `gen_noH`, `sig_noH`, `check_noH`, `ver_noH`, `akey_noH`, `asig_noH`, `aver_noH` | `H.gen` and each of the eight MS procedures give the same result and state on two oracles with the same Omega part | "Hash.Gen does not query H"; "the algorithms of MS do not query H" |
| `msetup_ok`, `mgen_ok` | setup outputs honest parameters (`pp_ok`); key generation under honest parameters outputs a valid pair (`kp_valid`) | "for every honestly generated (pp, sk, vk)" |
| `sig_proj` | for a valid key pair and an admissible message, signing terminates, its projection is `projf FO.h pms s x`, and it leaves `glob MSc` unchanged | common-projection hypothesis; MS algorithms are stateless |
| `enc_pub` | for a valid key pair, an admissible `x` and `j` in `[1..n]`: `projf <> None /\ enc_lot x j (oget projf) <> None` holds exactly when `encp pms x` | see below |
| `msig_ll`, `msetup_ll`, `mgen_ll`, `hgen_ll`, `mcheck_ll`, `mver_ll`, `makey_ll`, `masig_ll`, `maver_ll` | the algorithms terminate | PPT |
| `A_ll` | A terminates for terminating oracles (all thirteen procedures of `RO`, `O`, `MA`, `HA`) | PPT |
| `ge0_qlot`, `A_qlot` | `0 <= Q_lot`; with `MA` the scheme, `Hash.Eval` made a query `HQ <hk, z>` to A's oracle (`HAo`), and the queries counted by the wrapper `QH` (any `RO`, `O`), A makes at most `Q_lot` distinct queries to H | "Q_lot on distinct queries to H in the complete game, excluding internal challenge evaluations": internal challenge evaluations are excluded and MS and Hash.Gen ignore H |

The corollary `ro_hash_unpredictable_outputs_real_budget` replaces the uniform `A_qlot` premise with a bound on the observed source experiment. Its counter stops on a failed check and combines direct public queries with calls through the public hash evaluator. The proof constructs a uniformly capped adversary and proves that substituting it preserves source success under the real-game bound. [Budget transfer](proof/HashRandBudget.eca)

*Why the hypotheses are needed:*

- `noH`: the proof keeps an independent "phantom" H part in `FO.h` for the
  MS and Hash.Gen calls and gives the adversary and the challenges a
  separate H (first eager, then lazy). This step is only sound if those
  algorithms ignore H. The adversary may call any MS procedure through
  `MA`, hence one hypothesis per procedure.
- `sig_proj`: B cannot sign the target. The proof removes the signature
  computed at the first challenge (game G2) and recomputes its projection
  from `projf`. The prediction finalizer signs the target once more, after
  the run. Both steps need every honest signature to have projection
  `projf`, and need signing not to change the scheme state that later
  reveals use. `projf` is the same operator as in part (ii).
- `enc_pub`: paper revision `908a98e` tests lottery encodability publicly.
  The STMS instantiation uses the key-independent predicate `encp pms x`.
  Encoded topics are encodable and other admissible MS messages may still be
  revealed. The reduction evaluates the test when setting its target, caches
  the Boolean for subsequent challenges and finalization, and decodes its
  selected lottery query once. The proof invariant identifies the cached
  Boolean with `encp` whenever the target is present.
- `A_ll`: three steps are up-to-bad arguments, which need the adversary to
  terminate:
  - stopping the run when a reveal names the target, or the first
    challenge names a revealed message (`RandExt_GE`);
  - replacing H by an independent H' in the challenges (`D_G1`);
  - the eager-to-lazy switch.

## Composition with part (ii) (`stms_aggcorr_ro`, `stms_aggcorr_ro_perfect`, `proof/HashRandRO.eca`)

```
Pr[AggCorr]  <=  Adv^AVK-CR
               + Q_gen * Q_lot * Pr[PROJ-PRED(MSc, FO, BA(MSc, H, Brand2(P, A)))]
               + exp(-eta n)                                     (stms_aggcorr_ro_perfect)
```

This is [eq:stms-modular-aggregate-correctness] of [thm:stms-modular-security](ii) with the hash-randomness term
bounded by [thm:ro-hash-unpredictable-outputs], as in [sec:stms-lottery-lemmas]. It has the two perfect-correctness
premises of `stms_modular_security_ii`. `stms_aggcorr_ro` is the same without
them, with the terms `Q_open Adv^VC-Corr + Adv^PS-Complete` added.

`Brand2(P, A)` is B_rand of part (ii) with MS and Hash taken from the
algorithm oracles `MA`, `HA` (the forwarding functors `MSF`, `HF`), so it
does not use the modules `MSc` and `H`. B_rand itself does, which
EasyCrypt's module restrictions do not allow for an adversary of `ro_hash_unpredictable_outputs`
with the same `MSc` and `H`. In `RandExtA` the oracles are the scheme, so
`RandExt(B_rand)` and `RandExtA(Brand2)` have the same success
probability (`RandExt_Brand2`).

The premises are those of part (ii) and of [thm:ro-hash-unpredictable-outputs], with these
changes:

| Hypothesis | Statement | Why |
|---|---|---|
| `psetup_gen_ll` | `P(R, RO).setup` terminates for every terminating relation `R` and oracle `RO` (replaces `psetup_ll` of part (ii), which follows) | the up-to-bad steps of B.1 need the adversary to terminate for arbitrary oracles; Brand2 runs `P.setup` on the relation built from `MA`, `HA` |
| `Brand_qlot` | with its queries counted by `QH`, `Brand2(P, A)` makes at most `Q_lot` distinct queries to H (`Hash.Eval` counted as above) | [sec:stms-lottery-lemmas]: "Q_lot counts the distinct lottery-hash queries of the complete reduction outside the challenge evaluations". The count covers A's queries, the proof system's setup, and B_rand's own `Hash.Eval` calls; it is a hypothesis on the reduction, not derived from bounds on A |
| `mcheck_ll` | `MSc.check` terminates | `A_ll` of [thm:ro-hash-unpredictable-outputs] for Brand2 (the other termination premises of that theorem follow from those of part (ii): `mgen_ll` from `gen_dist` and `dgen_ll`, `mver_ll`..`maver_ll` from the determinism hypotheses, `eval_ll` from `eval_ro`) |

`A_ll` of [thm:ro-hash-unpredictable-outputs] is proved for Brand2 (`Brand2_ll`).

Both `eval_det` (part (ii)) and `eval_ro` ([thm:ro-hash-unpredictable-outputs]) are premises. They are
consistent exactly when `eval_f h k x = hval h (hq k x)`.

## [lem:akey-commitment]: the aggregate key as a commitment (`akey_commitment`, `proof/STMSAvk.eca`)

```
Pr[ComBinding(B)] <= Pr[AVK-CR(STMS, B')]                (akey_commitment)
Pr[ComBinding(B)] <= Pr[VC-Binding(B_bind(B'))]           (akey_commitment_vc, with [thm:stms-modular-security](iv))
```

`ComBinding` is [def:com-binding] for `Com(ppVC, VK, w) = STMS.AKey(VK, w)`
and `Com.Setup = VC.Setup`. `B'` (`BCom`) runs B on the VC parameters of
the STMS parameters and submits `AKey(VK, w)` of B's first opening.

| Hypothesis | Statement | Paper |
|---|---|---|
| `ro_init_ll`, `msetup_ll`, `hgen_ll`, `psetup_ll` | the rest of STMS.Setup terminates | "the setup convention of [sec:preliminaries-overview] ensures that the other setup calls succeed" |

`akey_commitment_vc` also needs the premises of `stms_modular_security_iv` ([thm:stms-modular-security](iv)): VC perfect correctness, `phi_exp` and `W_max <= f(1-f)M`.

## [lem:fixing-from-binding]: fixing from binding (`fixing_from_binding`, `proof/LotteryRO.eca`)

```
exists E,  Pr[Fix(B).main(E)]  <=  sqrt (Q_dec * Pr[ComBinding(C(B))])
```

**Specialization (also for [thm:lottery-ro-fixing] and
[thm:lottery-ro-bounds]).** The paper's lottery `(Hash, Com, MS)` takes any
deterministic commitment Com. The formal lemma and theorems fix
`Com = STMS.AKey` over the abstract VC (`akey` in `ComBinding`, in the win
check of Fix, and in the contexts of UnGrind), with `Com.Setup = VC.Setup`;
this is the instance part (iii) of [thm:stms-modular-security] uses, the
only use in the paper. The proofs never unfold `akey`: they use only that
it is a deterministic operator that queries no oracle. A generic Com
would need its own types in the clone chain, which is why it is not done.

### Game Fix ([def:com-fixing])

- **Adversary.** A stoppable machine: `init(ppVC)` and `next(answer)`
  return either one query or the submission `FIX(l, VK, w)`, plus
  `getState`/`setState` (interface `Adv_Fix`). The game runs the loop
  (`FRun`), so a saved state can be resumed at a declaration. This is the
  form of the Firsov–Unruh forking lemma; it is semantically every
  interactive algorithm.
- **Queries.** `SAMPLE(m)` (uniform on `[0, m)`; `m <= 0` ends the run with
  output 0), `DECLARE(c)`, and the declared oracle family O. All calls and
  answers are recorded in the transcript T.
- **Oracle model.** O is Omega, the non-lottery part of the component
  oracle `FO.h`; `env = (Omega, ppVC)`. The lottery oracle H is not part of
  O or env.
- **Selector.** `pre[k] = (ppVC, k, decl[k], T, s)` where s is B's state
  when `DECLARE` returns ok. The minimum over E of the paper becomes an
  existential: the lemma exhibits one E (a most likely valid opening of the
  continuation from each saved state) with the bound.

Differences from the paper's definition:

- **No `COIN`.** B may sample internally. For a deterministic B its state
  is a function of the transcript, so E sees exactly the paper's
  information and the advantage is the paper's. For a B that samples its
  coins in advance, E sees them; [lem:fixing-from-binding] holds for every saved state, so
  it is proved for this larger class. [thm:lottery-ro-fixing] needs only that E does
  not see later lottery answers, which come from `SAMPLE` after the
  declaration.
- **Stoppable form.** In EasyCrypt, "every adversary" is every module of
  the interface. The composition with [thm:lottery-ro-fixing] takes the UnGrind
  adversary stoppable and rewindable in the same way, because B_fix
  declares at a lottery query inside A's run and the replay resumes there.
- **Saved-state type.** Saved states have the type
  `fstate = ustate * bvars` (`LotteryRO.eca`), and `B_rew` requires B's
  state to be encoded into it. `ustate` is fixed to the scheduler record
  `blot_state` of the explicit composition (`STMSMachines.eca`), which is
  generic only through its abstract adversary-state field (`astate`).
  The proofs never inspect `ustate`, so they would hold for any type, but
  the stated `fixing_from_binding`, `lottery_ro_fixing` and
  `lottery_ro_bounds` are for this type. Since `B_rew` restores `g` from
  `f g`, B's state must embed injectively into `fstate`. `astate` is a
  clone parameter, so any state can be embedded by choosing it; the
  generality now comes from that parameter rather than from `ustate`.
- **B_fix samples H itself.** The paper's B_fix answers each distinct
  lottery query with `SAMPLE(M)`. The formal B_fix (`LotteryBounds.eca`,
  `HL`) samples the answers internally, lazily, one per distinct query,
  and issues `SAMPLE(1)` ticks. Its saved state therefore holds only past
  lottery answers, so the selector E learns nothing about later ones; the
  term `Adv^Fix(B_fix, E)` of `lottery_ro_fixing` is for this B_fix, and
  E sees at least the information of the paper's E.

### Hypotheses (premises of `fixing_from_binding`)

| Hypothesis | Statement | Why |
|---|---|---|
| `B_rew` | `getState` returns an encoding `f (glob B)` and leaves the state unchanged; `setState (f g)` sets the state to `g`; `setState` terminates | "the replay restores the adversary state". The form is the `RewProp` hypothesis of the rewinding library |
| `B_qdec` | B makes at most `Q_dec` declarations | the bound `Q_dec` of the lemma |
| `B_ll` | the interaction loop with B terminates from any state | PPT. C replays from the declaration B submitted to, the proof's second continuation from a fixed declaration l. When these differ both runs lose, but relating two unrelated runs in pRHL needs them to terminate |
| `0 <= qdec` | | |

### Proof

C runs B once, saving `pre[k]` at each declaration. If B submits a valid
opening y to a declaration l, C restores the saved state of l and runs one
continuation; a second valid opening y' differs from y with the
probability the paper computes. The proof splits each run at the l-th
declaration and turns the prefix and the continuation into distributions
with the reflection lemma of the rewinding library. For each saved state,
with E the most likely valid opening, `b^2 <= d`
(`b2_le_d`, `proof/FixMath.ec`). Then Jensen (`E_sq_le`) and
Cauchy–Schwarz (`sum_sqrt_le`) give the bound, as in the paper.

## [eq:public-cumulative-lottery]: the counting bound (`public_cumulative_lottery`, `proof/LotteryCount.ec`)

```
Pr[Count(A) : LotWin] <= Q · Pr[Bin(n, zeta) >= t]
```

Game `Count` is the counting experiment of the paper: the adversary
queries a lazily sampled oracle on cells `(x, j, z)` with values in
`[0, M)`, at most `Q` distinct cells, and fixes a cap map for a context
with its first query there. It wins on its output context x when the
product of `1 - p_{x,z}` over the queried rows is at least `1 - zeta` and at
least t indices have a queried cell below its cap. The proof follows the
paper's finite induction: rows are sampled whole at their first query,
and the paper's potential is a supermartingale (expectation Hoare logic),
by the binomial thinning identity.

The theory parameters `n`, `t`, `M` carry the axioms `1 <= n`,
`1 <= t <= n` and `1 <= M` (a model: the instance in
`proof/LotteryBounds.eca`, `LC`, discharges them from the STMS
parameters).

| Hypothesis | Statement | Why |
|---|---|---|
| `ge0_Q` | `0 <= Q` | |
| `zb_bnd` | `0 <= zeta < 1` | the binomial tail with success probability zeta; in [thm:lottery-ro-fixing], zeta = phi(alpha) with `alpha < 1` |
| the oracle bound | `CO.h` answers 0 and samples nothing once `Q` distinct cells are queried | the budget `Q` of the paper, enforced by the game |

## [thm:lottery-ro-fixing] and [thm:lottery-ro-bounds]: lottery grinding in the random-oracle model (`lottery_ro_fixing`, `lottery_ro_bounds`, `proof/LotteryBounds.eca`)

Both theorems bound the paper's game `UnGrind(MSc, H, FO, Drive(MSc, As))`
([def:lottery-notions]) with the paper's terms:

- [thm:lottery-ro-fixing]: `Adv^Fix` of B_fix (for every selector E),
  `Adv^Proj-Canon` of B_can, `N · Q_lot · Adv^Proj-Pred` of B_pp, and
  `Q_lot · Pr[Bin(n, phi(alpha)) >= t]`.
- [thm:lottery-ro-bounds]: the same, with the fixing term replaced by
  `sqrt(Q_lot · Adv^BINDING)` of the binding adversary C
  ([lem:fixing-from-binding] with `Q_dec = Q_lot`).

The versions for the step-machine game, `lottery_ro_fixing_ugs` and
`lottery_ro_bounds_ugs`, are the same bounds for `UGS`; `ungrind_ugs_pr`
shows that the two games have the same winning probability.

### The adversary

- **Stoppable adversary.** As in [lem:fixing-from-binding], the adversary
  is a stoppable machine `As` (`Adv_UGS`: `init`, `next`, `getState`,
  `setState`): each step asks one oracle query, outputs the weight vector
  (`USetW`) or the forgery (`UForge`). B_fix declares at a lottery query
  inside the adversary's run, so the replay of [lem:fixing-from-binding]
  must resume there.
- **`Drive`** runs `As` as an adversary of Game UnGrind. In the SetW stage
  only H answers (Gen, Corrupt and Reveal answer `None`, as the paper's
  SetW stage has no other oracles). When `As` stops asking with a valid
  weight vector, `Drive` returns it and takes the first step of the forge
  stage at once; this step carries no information (`URGo`), so the
  adversary's view is the paper's. A run that ends without a forgery
  submits an empty key list, which the game rejects.
- **`UGS`** is the same game as a step machine (`UCore`), with H a
  separately sampled function `HE.f` and MS and Hash.Gen run on Omega.
  `ungrind_ugs_pr` splits the component oracle `dh` into its H part and
  Omega ([sec:random-oracle-model]), uses that MS and Hash.Gen do not
  query H, and couples the two loops step by step.
- **Adversary class.** The theorems cover the UnGrind adversaries of the
  form `Drive(MSc, As)`, not every module of the interface `Adv_UnGrind`.
  That every interactive algorithm can be written as a stoppable machine
  with `getState`/`setState` is the usual meta-level argument (as for
  [lem:fixing-from-binding]); it is not mechanized.
- **Query budgets on the paper's game.** `ug_qlot` and `ug_nN` are stated
  on `UnGrind(MSc, HLog(H), FO, Drive(MSc, As))`, the paper's game with two
  ghost logs: `Drive.qs`, the H queries of the adversary, and `HLog.q`,
  the raw lottery inputs `<hk, l>` of the finalizer's `Hash.Eval` calls
  (`HLog` wraps the hash scheme and changes nothing else, `ungrind_hc`).
  Their union is the paper's Q_lot count, "distinct raw lottery-hash
  queries in the complete game (including finalization)"; MS and Hash.Gen
  do not query H. The coupling `ungrind_ugs` proves that the table of H in
  `UGS` holds exactly these queries and that the two games have the same
  N, so the budgets `ugs_qlot`, `ugs_nN` the proof uses are derived.
  Failed oracle checks do not end the formal game (see "Modelling
  conventions"), so queries after a failed check also count; a paper
  adversary is first wrapped to stop at the first `None`.

### Hypotheses (section `Bounds`)

| Hypothesis | Statement | Why |
|---|---|---|
| module restrictions | MSc, H and As do not share state with the games and reductions | the games and reductions keep their own variables |
| `hpar_hq` | the outer lottery encoding `<hk, .>` is injective | "the lottery encoding is efficiently decodable"; B_fix and B_pp decode lottery inputs |
| `eval_ro` | `Hash.Eval(hk, l) = H(<hk, l>)` | the lottery hash is the random oracle H |
| `*_noH` | MS and Hash.Gen give the same results on component oracles with the same Omega part | "the algorithms of MS, Com and Hash.Gen do not query H" |
| `ms_st`, `h_st` | the algorithms of MS and Hash.Gen leave their module state unchanged | stateless component oracles; the reductions run them locally |
| `ver_det` | `MS.Ver` is the deterministic function `ver_f` | the finalizer verifies slot 1 before the declaration and the others after; also Game UnGrind and the step machine verify at different points |
| `msetup_ok`, `mgen_ok` | honest parameters and key pairs are valid (`pp_ok`, `kp_valid`) | hop G3: an honest signature of B_pp's guessed key |
| `sig_proj`, `projf_val` | an honest signature projects to `val` | canonical projections of MS w.r.t. `val` ([def:ms-projection-canonicity]); hop G3 |
| `ctx_msp` | every context is in the message space | B_pp's signing query on the guessed context is well formed |
| `msig_ll`, `msetup_ll`, `mgen_ll`, `mver_ll`, `hgen_ll` | the algorithms terminate | PPT |
| `ge0_qlot`, `ge0_nN` | `0 <= Q_lot`, `0 <= N` | |
| `ug_qlot`, `ug_nN` | in Game UnGrind with `Drive(MSc, As)`, the complete game makes at most `Q_lot` distinct raw lottery-hash queries (`Drive.qs ∪ HLog.q`), and SetW fixes at most `N` positions (`UGO.nn`) | the bounds `Q_lot` and `N` of the paper, stated on the paper's game with ghost logs (see "Query budgets" above) |
| `hphi` | `phi(r) = 1 - (1 - f)^r` | the counting bound [eq:public-cumulative-lottery] |
| `As_get` | `getState` leaves the adversary's state unchanged | B_fix saves the state at each declaration |
| `As_rew`, `As_ll` | `As` is rewindable (`RewProp`); the loop of B_fix terminates from any memory | only for [thm:lottery-ro-bounds]: the premises `B_rew`, `B_ll` of `fixing_from_binding` for B_fix. Termination from every memory, including unreachable ones, holds for a machine with a step clock; "PPT" alone does not give it |

## [thm:schnorr-ms-security] (i), (ii), (viii): the perfect parts for Schnorr (`proof/SchnorrMS.eca`)

The scheme follows [sec:schnorr-ms]. Parameters are the two hash keys;
the group family is fixed (a cyclic group of prime order with generator
g, EasyCrypt's `CyclicGroup` and `PowZMod`), as the theorem fixes q by
the family. The DDH terms of (iii)–(v) and (vii) are therefore
`|Pr[DDH1] - Pr[DDH0]|` for this one group. The paper's GrpGen also
draws the group description; averaging the EasyCrypt bound over
descriptions gives the expected absolute difference, which can exceed
the paper's absolute expected difference. Signed variants are now exported
for individual, projection and aggregate
unforgeability and prediction (`schnorr_*_signed`), and carried through the
oracle adapters to `schnorr_end_to_end_vc_ddh_security_signed`. Existing
absolute-advantage statements follow without changing their premises.
`DDHGapAveraging` checks signed expectation averaging and the square-root
binding-term inequality for finite-support description distributions. The
same uniform reductions and common conditional capacities give the paper's
generated-description interpretation by the law of total probability;
that interpretation is not a mechanized heterogeneous-group experiment.
See `COMPOSITION.md`, "Signed DDH gaps and generated group descriptions".

`Hash_i.Eval(hk_i, x)` queries the component oracle at
`<hk_i, x>`, with the two domains separated (`Q1`, `Q2`).

| Hypothesis | Statement | Why |
|---|---|---|
| `prime_order` | the group order is prime | exponents form the field Z_q |
| `enc_inj` | the projection encoding is injective | [sec:eval-realizations]; not used by the perfect parts |
| `dhk1`, `dhk2`, `dh` lossless | Independently sampled keys for Hash₁ and Hash₂, and the oracle distribution | The two key distributions may differ |

The three parts hold for every oracle function (no random-oracle
assumption): verification recomputes the commitments of the signer
(`cp_eq`), and list verification checks every pair (`listver_spec`).
The projection half of part (i), that every honest signature has the
projection `enc(H_1(m)^sk)`, is `schnorr_sig_proj`. The group is fixed
rather than drawn by `GrpGen`. `proof/Consistency.ec` instantiates the
theory axioms with the additive group Z_2, both alone and inside the
combined Schnorr STMS theory.

## [thm:schnorr-ms-security] (vi): projection uniqueness (`schnorr_proj_unique`, `proof/SchnorrROM.eca`)

```
Pr[ProjUnique(Schnorr, SRO, A)]  <=  (Q_chal + 2) / q
```

The random oracle is `SRO`, lazily sampled: an H_1 entry `<hk_1, m>` is
uniform on G \ {1}, an H_2 entry `<hk_2, T>` uniform on Z_q ("Model H_1
and H_2 as independent random oracles"). The proof follows the paper: an
H_2 entry of a false Chaum–Pedersen statement (`u != h^(log vk)`) has at
most one accepting challenge (`cp_unique`); signing creates only entries
of true statements (`sig_inv`); two accepted signatures with different
projections need an accepting entry of a false statement; a union bound
over the H_2 queries of the adversary and of the two final verifications
(`fel`).

| Hypothesis | Statement | Why |
|---|---|---|
| `ge0_qchal` | `0 <= Q_chal` | |
| `A_qchal` | A makes at most `Q_chal` queries to H_2, against any oracle and game oracles | the bound Q_chal of the theorem ("adversarial H_2 queries", including those of public algorithms, which A runs through its oracle). Signing entries are not counted, as in the paper |

## [thm:schnorr-ms-security] (iii): individual unforgeability under DDH (`schnorr_indv_uf`, `proof/SchnorrROM.eca`)

```
Pr[IndvUF(Schnorr, SRO, A)]
  <=  (Q_chal + 1 + Q_sign (Q_chal + Q_sign)) / q
      + Q_gen ( |Pr[DDH1(B(A))] - Pr[DDH0(B(A))]| + (Q_chal + 2) / q )
```

This is the bound of [app:schnorr-ms-proofs] (iii). `DDH1`/`DDH0` are
Game DDH ([def:ddh]) with x, y uniform in Z_q^* and Z = g^(xy) or Z
uniform in G. `B(A)` is the reduction of the paper; it runs A once,
without rewinding. The proof follows the paper's hops:

| Hop | EasyCrypt | Bound |
|---|---|---|
| G_0 -> G_1: the final transcript is a true statement | `hop_false` (`uf1_fel`) | (Q_chal + 1)/q |
| G_1 -> G_2: H_1 entries encoded as Y^a g^b (a != 0), keyless signing by programming H_2 | `hop_prog` (`uf1_uf2`, `uf2_fel`) | Q_sign (Q_chal + Q_sign)/q |
| G_2 -> G_3: guess the generation J of the forged key | `hop_guess` | factor Q_gen |
| G_3 = Game DDH with b = 1 | `uf3_eager` (PROM `FinEager` for the eager key), `uf3_B` | equality |
| b = 0: Z uniform | `ddh0_bound` (`b_win`, `b_z`, `b_fel`) | (Q_chal + 2)/q |

In the last hop, the invariant `binv` of B's run shows that a winning
output has Z = g^(xy) (probability 1/q) or an unprogrammed H_2 entry of a
false statement with an accepting answer (`badf`, at most
(Q_chal + 1)/q by `fel`); `binv_final` is the algebraic step.

| Hypothesis | Statement | Why |
|---|---|---|
| `ge0_qchal`, `A_qchal` | as in (vi) | the bound Q_chal |
| `ge0_qsign`, `A_qsign` | A makes at most `Q_sign` signing calls, against any oracle bundle `P` (`POr`: random oracle and game oracles in one module, which may share state) | the bound Q_sign |
| `ge1_qgen`, `A_qgen` | A makes at most `Q_gen` fresh original-key generations (`CntG.ng`, counted once per handle), against any oracle bundle `P` | the bound Q_gen |
| `A_ll` | A terminates when its oracles do | PPT; needed by the up-to-bad steps |

The adversary may not read the game's own state (the restriction on
`A`). The ghost counter `RS.cq` duplicates `Cnt.c` because `A_qchal`
forbids game oracles from reading `Cnt.c`.

`A_qsign` and `A_qgen` quantify over one bundle `P` rather than over a
separate random oracle `O` and game oracles `Go`. The two forms say the
same thing, since any pair (O, Go) can be bundled. EasyCrypt cannot
relate two runs of A that make the same calls to aliased abstract
modules O and Go. With one module it can: (v) moves the counter past
the logging layer of its reduction (`cao_cntg`), and (iii) moves its
own oracles into a bundle (`pk_eq`).

## [thm:schnorr-ms-security] (iv): projection unforgeability (`schnorr_proj_uf_red`, `schnorr_proj_uf`, `proof/SchnorrROM.eca`)

```
Pr[ProjUF(Schnorr, SRO, A)]
  <=  Pr[IndvUF(Schnorr, SRO, A)] + Pr[ProjUnique(Schnorr, SRO, CU(A))]
```

This is the statement of [app:schnorr-ms-proofs] (iv), via the case split
of [lem:ms-projection-security] (i), proved for Schnorr. The case is
whether the handle i signed m.
- **C_ind is A itself.** Indv-UF and Proj-UF have the same adversary class
  and oracles.
- **C_uniq is `CU(A)`.** It forwards A's queries to the oracles of the
  Proj-Unique game and logs the answers. It outputs the key of i, the
  first logged signature on (i, m), and the forgery.
- **Deviation in the form of C_uniq, not in the bound.** The paper's
  C_uniq simulates the oracles with local keys. Forwarding gives A the
  same view. It also keeps the signing H_2 queries out of C_uniq's count,
  which the paper's proof of (iv) needs for (vi) to apply with A's count
  Q_chal (`cu_qchal`).
- **Perfect correctness.** The paper's step "every logged signature
  verifies" (perfect correctness, through a union over signing positions)
  is the invariant `uinv` of the Proj-UF game. Every logged signature of
  an honest handle verifies on oracle entries that are already in the
  table (`sver`, `sig_sver`), so the first verification of C_uniq's
  finalizer accepts and leaves the oracle unchanged (`ver_sver`).

`schnorr_proj_uf` substitutes the bounds of (iii) and (vi):

```
Pr[ProjUF(Schnorr, SRO, A)]
  <=  (Q_chal + 1 + Q_sign (Q_chal + Q_sign)) / q
      + Q_gen ( |Pr[DDH1(B(A))] - Pr[DDH0(B(A))]| + (Q_chal + 2) / q )
      + (Q_chal + 2) / q
```

The hypotheses are those of (iii). The reduction `schnorr_proj_uf_red`
needs none of them, only that A does not read the game state or the log
`CUL` of C_uniq.

## [thm:schnorr-ms-security] (v): aggregate unforgeability (`schnorr_agg_uf_red`, `schnorr_agg_uf`, `proof/SchnorrROM.eca`)

```
Pr[AggUF(Schnorr, SRO, A)]  <=  Pr[IndvUF(Schnorr, SRO, CA(A))]
                            <=  (Q_chal + 1 + Q_sign (Q_chal + Q_sign)) / q
                                + Q_gen ( |Pr[DDH1(B(CA(A)))] - Pr[DDH0(B(CA(A)))]| + (Q_chal + 2) / q )
```

This is the bound of [app:schnorr-ms-proofs] (v).
- **Selection, as in the paper.** The constituent is fixed from the
  output and the logs before terminal verification. It is the first
  honest handle (in the order of `elems`) that never signed m and whose
  key is listed (`selh`), at the first occurrence of its key.
- **C_agg (`CA(A)`) is a reduction to Indv-UF.** It forwards the queries
  of A, keeps the game logs, and outputs the selected constituent. The
  paper instead repeats the hops of (iii) on the Agg-UF game. Both routes
  give the same bound, because C_agg makes the queries of A and no
  others (`ca_qchal`, `ca_qsign`, `ca_qgen`, `ca_ll`).
- **The reduction `schnorr_agg_uf_red`:**

| Step | EasyCrypt |
|---|---|
| Aggregate verification accepts only if every constituent verifies; stop at the selected one | `agg_g1` |
| The game as a PROM distinguisher; the earlier constituents become H_1 reads and H_2 samplings | `g1_d1` |
| Remove the samplings (PROM `RO_LRO`) | `d1_lro` |
| Back to the lazy oracle `SRO`; H_1(m) read before verification | `lro_d2` |
| H_1 reads do not change verification (`lr_ver`); coupling with Indv-UF of C_agg | `d2_ind` |

The paper's "no list-length factor" corresponds to `RO_LRO`. The terminal
H_2 entries of the other constituents are dummy samplings and do not
enter the count. The hypotheses are those of (iii).

## [thm:schnorr-ms-security] (vii): projection unpredictability under DDH (`schnorr_proj_pred`, `proof/SchnorrROM.eca`)

```
Pr[ProjPred(Schnorr, SRO, A)]
  <=  Q_sign (Q_chal + Q_sign) / q
      + Q_gen ( |Pr[DDH1(BP(A))] - Pr[DDH0(BP(A))]| + 3 / q )
```

This is the bound of [app:schnorr-ms-proofs] (vii). `BP(A)` is the
reduction of (iii) with the guarded Proj-Pred finalizer. That finalizer
compares the prediction with enc(Z^a X^b) for the exponents (a, b) of the
H_1 entry of the message.

| Hop | EasyCrypt | Bound |
|---|---|---|
| G_0 -> G_1: encoded H_1 entries and keyless signing; the finalizer keeps only H_1(m) (the honest projection is enc(H_1(m)^x), part (i)) | `hop_prog` (`pp_pp2`, `pp2_fel`) | Q_sign (Q_chal + Q_sign)/q |
| G_1 -> G_2: guess the generation J of the target handle | `hop_guess` | factor Q_gen |
| G_2 = Game DDH with a real tuple | `pp3_eager`, `pp3_B` | equality |
| Random tuple | `e_eq`, `e_lro`, `e_bound` | 1/q + 1/(q-1) <= 3/q |

The last row follows the paper's final argument, in three steps:
1. **Representation change (`e_eq`).** In the random-tuple world, an H_1
   entry is sampled as h = g^w. The exponent a of its encoding goes to a
   PROM oracle `ARO`, with b = w - y a.
2. **Lazy sampling (`e_lro`).** `RO_LRO` delays the sampling of a to its
   first use: signing under generation J, or the final test.
3. **The bound (`e_bound`).** A winning prediction needs the handle of J
   never to have signed m (invariant `einv`), so a is fresh at the test.
   If z = xy, which has probability 1/q, the test may succeed. Otherwise
   the test value X^w g^((z - xy) a) is injective in a, and a fresh a
   matches the prediction with probability at most 1/(q-1)
   (`pred_fresh`).

The hypotheses are those of (iii), with the signing and key-generation
budgets of the Proj-Pred adversary: in EasyCrypt they are the separate
constants `qsign_pred` and `qgen_pred` (premises `ge0_qsign`, `A_qsign`,
`ge1_qgen`, `A_qgen` of this section), while `Q_chal` is the shared
`qchal`. A composition can therefore apply (iii)–(v) and (vii) to
different adversaries with their own counts. Q_chal stays shared because
the key oracles of (iii), reused here, test it.

## Modelling conventions

### New composition building blocks

`SchnorrCanon.schnorr_proj_canon` and `schnorr_proj_canon_oracle` prove
`Pr[ProjCanon] <= (Q_chal + k)/q` for Schnorr's lazy oracle. Their section
premises are `Q_chal >= 0`, `k >= 0`, an adversarial H2-query bound
`A_qchal`, and an output-list-size bound `A_kout`, both against arbitrary
oracle bundles of the specified interfaces. The adversary cannot access
the challenger or analysis state. There is no adversary losslessness
premise for this upper bound. The canonical value is
`enc(H1(m)^(log vk))`; its discrete logarithm is used only in the security
finalizer. No canonicity probability bound is assumed.

`SchnorrOracle` adds the finite-input enumeration premise
`InputFin.enum_spec`. Its `Fixed` oracle samples the independent product
distribution `dS` specified by `dout` (H1 uniform on the nonidentity group
elements, H2 uniform on the exponent field). The eager/lazy equivalence
is proved using PROM. Experiments cannot read the internal oracle tables
or function directly. The fixed-oracle aggregate-forgery and prediction
bounds use exactly the existing query-budget and losslessness premises
of their lazy-oracle counterparts; fixed-oracle canonicity uses the
premises above. The finite-domain assumption has a witness in
`Consistency.ec`, using unit messages, Boolean hash keys, and the group Z_2.

`SchnorrProduct` adds a lossless distribution `dAux` on auxiliary oracle
functions. It samples this independently of `dS`, as required by the
domain-separated oracle model. The product-oracle bounds use the same
challenge, signing, and distinct-key budgets as the original Schnorr
bounds, now stated on the explicit `*WithAux` reductions. Those reductions
sample the auxiliary function themselves, including inside the final DDH
experiments. No inequality about an average of absolute DDH advantages
is assumed. `SchnorrSTMSEndToEnd` instantiates these component bounds
with the actual STMS reductions and proves their count and termination
premises (see "Completed Schnorr end-to-end instantiation").

`Resumable` has no new global axioms. `start` and `step` are abstract
transition distributions. Their losslessness and the handler's
losslessness are section premises for termination, not for
`direct_run` or exact snapshot restoration. Execution bounds count
post-initialization transitions; at most `max(0, budget)` handler
requests are possible. `resume_ll` also covers exhausted or negative
saved fuel.

`STMSMachines` clones these models for the adversary, PS, and extractor.
Its termination premises are lossless start/step distributions and
terminating external handlers. The PS and extractor have no persistent
mutable state. The adversary keeps its explicit state between SetW and
Forge. The code instantiates `MachineBlot`. The Schnorr execution bridge
and final composition are proved in `SchnorrSTMSExecution` and
`SchnorrSTMSFinal`. PS setup simulation remains an explicit premise;
Schnorr component bounds and their reduction counts are discharged.
See `COMPOSITION.md`.

`STMSMachineBridge` implements a scheduler whose sole local global is the
complete `blot_state` record. It proves the actual rewindability interface
and kernel-step refinements, without a serialization axiom. The lottery
hash uses `lottery_keys`; losslessness of this distribution is an explicit
section premise for its termination lemma. The scheduler's full execution
equivalence is proved for Schnorr in `SchnorrSTMSExecution`
(`schnorr_machine_driver_probability`), and the whole-game query counts in
`SchnorrSTMSComponentCounts` through `SchnorrSTMSPredictionQueries`. Its raw-oracle forwarding versions of the lottery component
reductions are needed so challenge counters see the simulation's reads
of the auxiliary oracle; the original `OmO` reads bypass that interface.

`STMSMachineSigning` proves slot and complete-row refinements under the
explicit section premise `lottery_not_ps`: lottery queries do not belong
to the PS query domain. `STMSMachineRelation` proves raw-oracle relation
evaluation equivalence; this does not discharge domain separation for
the PS-traced execution. `STMSMachineTermination` proves inactive driver
phases halt without losslessness assumptions. Invalid phases are now
mapped to the stopped phase, repairing an obstruction to the existing
all-memory termination premise.
The local relation termination theorem assumes lossless raw-oracle reads
and public `akey`, `asig`, and `aver` calls. Signing termination assumes
lossless raw-oracle reads and reveal calls; the complete row additionally
uses trace correspondence and the signing domain-separation premise.
These are explicit section premises, not assumptions of a
whole-scheduler bridge or final security inequality.

`STMSMachineScheduler` proves all-memory losslessness of the scheduler's
`advance`, `init`, and `next` procedures. Its section premises require
lossless AM/PM/XM initialization and transition distributions, lottery-key
sampling, raw-oracle reads, and public setup/aggregate operations.
External oracle and algorithm modules must not modify `BlotScheduler.s`.
The proof uses five monotone phases and decreasing local ranks; it adds
no uniform upper bound on the state-dependent kernel budgets. The
stronger premise `As_ll`, termination of the complete fixing-game loop
across repeated scheduler calls, is proved separately in `STMSMachineFixing`.

`STMSMachineRun` and `STMSMachineDriver` prove progress across responses,
driver peeking, and finalization. `STMSMachineFixing.scheduler_fixing_loop_ll`
establishes all-memory losslessness of `FRun(AL, BFix(BlotScheduler)).loop`.
Besides the kernel and lottery-key distribution premises, it assumes
lossless public setup, key generation, signing, verification, and aggregate
operations. Public algorithms cannot directly access scheduler, driver,
fixing-game, or registry state; oracle access is through their interface.
The registry handler may access its own state while preserving driver
control state. The fixing answer and finalizer loops are proved lossless;
neither their termination nor the complete game's termination is assumed.
`machine_As_ll` specializes this result to the exact `ALI(MSc, H)`
wrapper used in `lottery_ro_bounds`.

`STMSMachineExecution.extractor_execution` proves equality of the ordinary
traced extractor kernel and a runner using the actual scheduler's `raw`
and `resume` helpers, in both extractor phases. It preserves the full
trace and all unrelated scheduler fields, including when fuel runs out.
The oracle is the existing fixed-function `FO`; `typed_oracle_dh` derives
both response-tag conditions from membership in `dh`. No new oracle,
losslessness, or execution-equivalence axiom is introduced. This is a
kernel bridge: the surrounding scheduler phase transitions and the
complete `MachineBlot`/`Drive` game equivalence are now proved for Schnorr
in `SchnorrSTMSExecution`.

`STMSMachineExtractor` lifts this kernel bridge to repeated calls to the
actual `advance_step` control procedure. `setup_phase` couples ordinary
extractor setup followed by `AM.start` with the scheduler's setup exit;
`extraction_phase` couples ordinary extraction with its scheduler exit.
The latter requires the incoming witness field to be `None`, matching
the reduction's initialization before verification. The proofs include
fuel exhaustion and unexpected result constructors, preserve the trace
and unrelated state, and add no losslessness assumptions. Separate
lemmas check the suspended hash request and final forgery output.
These phase runners do not by themselves prove equivalence of the whole
`Drive` execution or its batching of control steps through `advance`;
`SchnorrSTMSExecution` proves both for Schnorr.

`STMSMachineWeights.weights_phase` connects ordinary `Adversary.setw`
and `STMSO.setw` calls to a scheduler phase runner. It covers all four
query constructors, kernel initialization and exhaustion, wrong result
constructors, the saved adversary state, weight validation, and registry
weight totals. Its initial scheduler weight vector is empty, as in
`Blot.setw`; initial registry size and total only need to agree across
the two executions. Oracle typing is again derived from `dh`, with no
new axioms or losslessness premises. The setup and weight-selection
wrappers each initialize their kernels for their respective local proofs;
their composition must share the adversary snapshot initialized at the
setup exit, not run adversary initialization twice.

### Existing game conventions

- **Failed oracle checks continue the run.** In the paper, a failed check
  makes the game return 0 ([sec:basic-conventions]). In `MSO`, `STMSO` and
  `UGO`, a failed check returns `None` and the run continues (RandExt
  uses an absorbing flag instead, as the paper does). Every check is
  decidable from the adversary's view. So on the left-hand side of a
  bound the formal game is at least as easy to win (an adversary that
  stops at the first `None` wins exactly as in the paper), and on the
  right-hand side a reduction that makes failing queries has the same
  advantage as one that skips them and simulates `None`. Query budgets
  stated as properties of the adversary (`A_qgen`, `A_qlot`, `ug_qlot`)
  count queries after a failed check too, so they are at least as strict
  as the paper's counts.
- **VC class.** `commit`, `vopen` and `verify` are operators that query no
  oracle, and `aux` is deterministic. Perfect correctness quantifies over
  lists of admissible entries. In the STMS instance these have a typed optional key and a threshold in [0,M]; `registry_admissible` establishes the premise from valid stakes. The position-binding game accepts unrestricted adversarial entries. This covers the Merkle
  VC over keyed hashing schemes of [thm:merkle-vc-security], but not a VC
  that queries a random oracle or has randomized `aux`. In particular it
  does not cover the Merkle VC with random-oracle hashes of
  [lem:merkle-fixing] and [cor:public-ro-merkle].
- **MS projection and message space.** `MS.Proj` and `MS.Msp` are
  operators ("deterministic relative to the public parameters and
  oracle" in the paper); this holds for Schnorr and BLS.
- **Shared state in reductions.** Reductions run the scheme's own modules
  (`BA`, `Brand`, `BPS`, `BAvk`, `BBatch` call `MSc(RO)`, `H(RO)` or
  `STMSc`), so they share `glob MSc` and `glob H` with the challenger. The
  paper's MS and Hash are tuples of algorithms, which corresponds to
  stateless modules. The lottery theorems assume this (`ms_st`, `h_st`);
  parts (ii), (iii) and [thm:ro-hash-unpredictable-outputs] use
  hypotheses that fix the state only where the proofs need it (`sig_proj`,
  `gen_dist`, the `*_det` axioms). For a stateful `MSc` the Proj-Pred and
  RandExt terms would be success probabilities of reductions that may
  change the challenger's state; for stateless instantiations nothing
  changes.
- **End-to-end ROM scope.** The generic part (iii) uses `Blot`, whereas
  the lottery theorem uses the stoppable `Drive(MSc, As)` interface.
  `SchnorrSTMSExecution` proves the complete bridge for the ordinary runners
  of explicit resumable models. `SchnorrSTMSFinal` composes these theorems
  with the concrete Schnorr bounds and derives the necessary whole-game
  counts. This does not claim a representation theorem for arbitrary
  EasyCrypt adversary, PS, or extractor modules.

## Notes on the paper

- The model follows the paper at Overleaf commit e6d7938 (2026-11-20),
  rechecked against 1b9e455 (2026-11-23) and 178485c (2026-11-25):
  registry entries `(vk, theta)`, the stake bound `W_max`, the lottery
  encoding without the key, and the premises of part (iv). Remaining
  differences:
  - Both PS games of the paper run the augmented setup `PS.Setup+`; the
    model's completeness game runs `PS.Setup`. The public parameters
    have the same distribution (`setup_plus_sim`), and perfect
    completeness quantifies over all of them, so the notions agree.
  - The proof of [eq:public-cumulative-lottery] is now a finite
    induction with a binomial thinning identity (the Poisson coupling is
    gone), so it can be mechanized for [thm:lottery-ro-fixing].
- Message space. In the current paper, the algorithms other than Msp
  do not call it but implicitly reject inadmissible messages, and the
  UF-CMA and AGG-CORR finalizers check `Msp(pp, m, avk)`. The model
  checks `msp pp m` (well formed) in Sign and in the UF-CMA finalizer,
  and `mdom pp avk m` (the paper's `Msp(pp, m, avk)`) in the AGG-CORR
  finalizer.
  - Sign and AGG-CORR: as in the paper.
  - UF-CMA finalizer: the paper's check is stronger, on the same
    execution, so its winning event is contained in the model's, and
    `stms_modular_security_iii` bounds it as well.
- Game UnGrind's SetW has no capacity check `N <= Nmax`; the reduction
  B_lot of (iii) performs the STMS check before forwarding, as the paper
  says, so the proof is unaffected.
- Proof of [thm:ro-hash-unpredictable-outputs] ([sec:hashing-unpredictable-outputs]):
  - The formal proof fixes the hidden bit instead of comparing G0 and G1
    with a random bit:
    `2 Pr[G0] - 1 = Pr[G0, b = 0 : b' = 0] - Pr[G0, b = 1 : b' = 0]`.
    The b = 1 game equals the game with uniform challenges; the b = 0
    game differs from that game only after the bad event, in both
    directions (lemma `adv_GU`). The result is the paper's bound,
    `|2 Pr[G0] - 1| <= Pr[bad] <= Q_lot * Adv^PROJ-PRED`.
  - The claim "in the case b = 1 the challenges return uniform values in
    both games, so the two games coincide" needs a lazy-sampling step. In
    G0 the discarded evaluation H(y_j) still fixes H at y_j. The formal
    proof makes this evaluation a `sample` of the lazy oracle, which is a
    no-op (`PROM.RO_LRO`).
- Historical points sent to the authors (paper revision `908a98e` resolves P1 and P2):
  - **P1.** Part (iii) of [thm:stms-modular-security] assumes the
    projection hypothesis of part (ii) and `phi(r) = 1 - (1-f)^r`; the
    mechanized (iii) uses neither (its only premise is perfect VC
    correctness). They are needed only to bound the UnGrind term with
    [thm:lottery-ro-bounds].
  - **P2.** [thm:ro-hash-unpredictable-outputs] assumes
    `enc(vk, m, j, Proj(sigma)) != ⊥` for every admissible m, but the
    construction's lottery encoding fails on everything except encoded
    topics, and encoded full messages are admissible MS messages. The
    formal theorem uses `enc_pub` instead: encodability coincides with a
    public predicate `encp` of the message, and the challenge oracle
    accepts only such messages.
  - **P3.** The proofs use that `<x>_T` and `<m>_B` are admissible MS
    messages, but "Encodings" does not require it; the formalization
    assumes it as `app_msp_ms`.
  - **P4.** The VC commits `vec(reg)` including empty positions `(⊥, θ)`,
    while 𝒴 is only said to contain pairs of a well-typed key and a
    threshold. Part (i) needs `(⊥, θ) ∈ 𝒴`; the formalization types
    entries as `vk option * int`.

### Bounded encodings in the combined Schnorr instantiation

The separate consistency examples did not justify combining unrestricted
STMS topic injectivity with `SchnorrOracle.InputFin`: topics contain arbitrary
integers, whereas `InputFin` makes the Schnorr message domain finite. Their
unrestricted combination would be inconsistent. `enc_top_inj` and
`enc_full_inj` now require only that the target topic has valid registry-size
and total-weight fields. A valid encoding still has a unique preimage even
against malformed inputs. `akey_topic_valid` derives these bounds from
accepted vector commitments and stake vectors. `dec_top` decodes only valid
topics. The modular unforgeability, correctness, and lottery security theorem
statements are unchanged, and their proofs check under this weaker encoding
assumption.

`SchnorrSTMS` supplies concrete Schnorr types, operations, and an adapter to
the STMS lottery/auxiliary split. The auxiliary distribution is the proved
independent Schnorr/product distribution. The proof-system query domain is
restricted to the remaining auxiliary branch, making Schnorr and lottery
queries disjoint from it by construction. Algorithm determinism,
statelessness, oracle separation, projection agreement, and batch soundness
are proved, not assumed. Algorithm termination is proved for any lossless
supplied oracle.

`SchnorrSTMSGames` connects the actual STMS component security games to the
Schnorr product experiments, including challenger registry calls and
finalizers. The aggregate and prediction DDH reductions include independent
lottery and auxiliary sampling. Its component bounds retain explicit
challenge-query, signing-query, generated-key, output-size, and termination
premises for the lifted adversaries. For the complete STMS reductions
these premises are proved in `SchnorrSTMSComponentCounts` through
`SchnorrSTMSPredictionTermination`, and `SchnorrSTMSEndToEnd` applies the
bounds; no STMS security inequality is assumed.

## Forge-execution composition checkpoint

`STMSMachineForgeStep.forge_phase_execution` is a proved relational
execution equivalence for the ordinary adversary forge kernel, including
initialization and exhausted budgets. Its premises are the initial
registry/continuation correspondence, equal fixed oracles with
`typed_oracle`, and lottery/PS domain separation. The shared-oracle registry
interface permits reads of that same fixed oracle, with disjoint private
registry and scheduler state. No per-game probability equality is assumed.

`SchnorrSTMS.schnorr_forge_execution` discharges domain separation for
Schnorr and instantiates the registry with `UGO(Schnorr, FO)`. The generic
signing lemma's stronger oracle-disjointness restriction is avoided by the
proved fixed-oracle signing refinement. The later `SchnorrSTMSExecution`
and count lemmas supply batched-driver equivalence and the query bounds
required by `SchnorrSTMSFinal`.

`STMSMachineFinalize`, `SchnorrSTMSVerify`, and `SchnorrSTMSCompose` now
prove decoding, verification, extraction, and the complete original
`MachineBlot.forge` equivalent to the composed phase runner.
`SchnorrSTMSUnGrind.machine_ungrind_phases` composes setup and forging in
the complete UnGrind experiment, including its original finalizer.
These execution results add no axioms. The proof-only `PhaseBlot` adapter
is specialized to the fixed oracle and concrete Schnorr registry; it is
connected to batched `Drive` by the later execution lemmas.

The concrete fixing-loop termination theorem in `SchnorrSTMSTermination`
now discharges the public Schnorr algorithm losslessness premises. Its
explicit premises are only lossless lottery-key sampling and the six local
kernel initialization/transition distributions. The batching and loop
rotation proofs (`SchnorrSTMSBatch`, `SchnorrSTMSFlat`, and
`SchnorrSTMSRotation`) add no execution-equality, query-budget, or
whole-game losslessness axiom. Their adapters are proof-only specializations
of the fixed-oracle experiment. The phase-to-flat and weight-boundary
correspondences are now proved and used by `SchnorrSTMSExecution`, so
the lottery bound applies to the original reduction.


## Completed Schnorr end-to-end instantiation

`SchnorrSTMSFinal.schnorr_end_to_end_vc_ddh_security` composes the original
STMS unforgeability game with lottery security and the concrete Schnorr bounds.
The exact count capacities and theorem formula are in `COMPOSITION.md`.
The additional uniform `kernel_cap` bounds all three local runner budgets;
it is an explicit resource assumption. Whole-game lottery and challenge counts,
signing/key/output counts, and reduction losslessness are derived, not assumed.
The final VC-only corollary requires the existing threshold-injectivity condition
`wmax <= f*(1-f)*M`, `phi_exp`, and perfect VC correctness. Local kernel
losslessness, lottery encoding/topic validity, and PS setup simulation remain
explicit premises. No execution equality or security inequality is axiomatized.
The scope is the ordinary runners of explicit resumable kernels, with abstract
VC and PS implementations, rather than all possible EasyCrypt modules.
The PS and the extractor are also such kernels (`MachinePS`, `Extractor`):
stateless, one query per step, budgets at most `kernel_cap`. For the PS this
restricts the scheme, not only the adversary.

The aggregate and prediction reductions have separate signing and
key-generation capacities (`S.qsign`/`S.qgen` and `S.qsign_pred`). The
clone fixes the prediction key budget `S.qgen_pred = 1`, the paper's
`Q_gen = 1`, which `schnorr_prediction_key_count` justifies. Two
differences from [cor:public-ro-revisited] remain (see "Looseness
relative to the paper" in `COMPOSITION.md`):

- The H_2 capacity `S.qchal` and the output bound `S.kout` are shared by
  the aggregate, canonicity and prediction reductions.
- The capacities are explicit polynomials in `kernel_cap`, `n` and `t`
  that bound the reductions' counts, not the counts themselves.

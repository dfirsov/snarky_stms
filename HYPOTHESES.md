# Hypotheses of the formalized theorems

This file lists every hypothesis (EasyCrypt `declare axiom` inside a
section, which becomes a premise of the generalized theorem, or a global
`axiom`) of the formalization of [thm:stms-modular-security], [thm:ro-hash-unpredictable-outputs], [lem:akey-commitment] and [lem:fixing-from-binding], with the place in
the paper it comes from and the reason the proof needs it. The global
axioms have a model (see "Global axioms").

Paper references are LaTeX labels of the paper source (the Overleaf
project cloned at `papers/overleaf`), written `[label]`. The model
follows Overleaf commit 92c15a7; "Notes on the paper" lists the later
changes that it does not yet follow.

Oracle model throughout: the component oracle is a fixed function `FO.h`
drawn once from an arbitrary distribution `dh` ([sec:basic-conventions], [sec:random-oracle-model]).

## Global axioms

Global axioms are assumed by every theorem, so the file
`proof/Consistency.ec` checks that they have a model. It clones the top
theory `LotteryRO`, which includes all the others, with concrete
parameters, and proves every axiom below for them. The model is
degenerate (`n = t = Nmax = 1`, `M = 2`, `phi` the identity) and shows
consistency only. In particular, the premise `t/n < phi(beta) - Nmax/M`
of `coverage_tail` fails in it, so it does not test the Chernoff bound.
EasyCrypt does not report the axioms that a clone leaves unproved, so the
list was compiled by hand from `proof/*` and from the library theories
they clone (only `FinType` contributes one).

### Constraints on the parameters

| Axiom | File | Why |
|---|---|---|
| `ge1_t`, `t_le_n` | STMSDef, STMSConstruction | `1 <= t <= n` ([sec:stms-model]): a certificate has at least one share, and at most one per lottery index |
| `ge1_nmax` | VectorCommitment, STMSDef, STMSConstruction | `Nmax >= 1`: the registry capacity |
| `ge1_wmax` | STMSDef, STMSConstruction | `W_max >= 1`: the public bound on the total stake ([sec:stms-model]) |
| `ge2_M` | STMSConstruction (given by `M_ge2` in HashRandRO) | the hash range `[0..M-1]` has at least two values |
| `phi_range` | STMSConstruction | the stake function maps `[0,1]` to `[0,1]` ([sec:stms-construction], "Fix a stake function phi : [0,1] -> [0,1]"); honest thresholds `floor(M phi(w/W))` therefore lie in `{0..M}` and pass share parsing |
| `alpha_bounds`, `beta_bounds` | STMSDef, STMSConstruction | `0 <= alpha < 1`, `0 < beta <= 1` ([sec:stms-model]) |
| `ge1_qgen` | STMSCorr | `Q_gen >= 1` in [eq:stms-modular-aggregate-correctness] |
| `op [lossless] VC.dsetup` | VectorCommitment | VC setup terminates |
| `op [lossless] dO` | HashRandRO | the auxiliary oracles Omega are always defined |

### Interfaces of abstract operators

| Axiom | File | Why |
|---|---|---|
| `enc_top_inj`, `enc_full_inj`, `enc_top_full` | STMSConstruction | the tagged encodings `<x>_T`, `<m>_B` are injective and the tags separate them ([app:stms-construction-conventions], "Encodings") |
| `enc_lot_idx`, `enc_lot_inj` | STMSConstruction | the lottery encoding `<x, j, z>_L` (encoded topic, index, projection; no key) fails outside `j in [1..n]` and is injective where defined ([app:stms-construction-conventions], "Encodings") |
| `app_msp_ms` | STMSConstruction | encoded application messages are admissible MS messages |
| `enc_lex_total`, `enc_lex_anti`, `enc_lex_trans` | STMSConstruction | the lexicographic order on canonical share encodings is a total order; the canonical encoding is injective on the tuple of share fields (`share_fields`), so the order is stated on these tuples. It breaks ties among candidates at the same index ([app:stms-construction-conventions], "Enumeration in aggregation") |
| `VC.commit_size`, `VC.verify_pos` | VectorCommitment | Commit takes vectors of length `1..Nmax`; Verify rejects positions outside `[1..Nmax]` ([app:primitive-details] (VC)) |
| `HinFin.enum_spec` (clone of `FinType`) | HashRandRO | the domain of the lottery oracle H is finite (see "The split oracle") |

### Mathematical facts

| Axiom | File | Why |
|---|---|---|
| `coverage_tail` | STMSCorr | the coverage bound of part (ii): [eq:stms-honest-coverage-tail], the lower Chernoff tail, with the product bound before it. See "Coverage tail" below |

The oracle distribution of [thm:ro-hash-unpredictable-outputs] is a definition, not an axiom:
`dh = dmap (dH * dO) combine` in `HashRandRO` (lemma `dh_split`), and its
losslessness `dh_ll`, an axiom of `STMSUF`, is proved there.

## Common to parts (ii) and (iii): determinism (Step 0)

| Hypothesis | Statement | Why |
|---|---|---|
| `ver_det`, `akey_det`, `asig_det`, `aver_det` | `MSc(FO).ver/akey/asig/aver` terminate, return `ver_f/akey_f/asig_f/aver_f FO.h ...`, and leave `glob MSc` unchanged | the paper's "deterministic for fixed parameters and oracle" ([sec:ms-component]); lets finalizers and reductions recompute verification and aggregation as operators |
| `eval_det` | `H(FO).eval` terminates and returns `eval_f FO.h k x`, `glob H` unchanged | Hash.Eval is deterministic ([sec:hashing-schemes]) |

## Part (iv): aggregate-key collision resistance (`avk_cr`, `proof/STMSAvk.eca`)

```
Pr[AvkCR(A)] <= Pr[VC-Binding(B_bind(A))]                        (avk_cr)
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

## Part (iii): aggregate-signature unforgeability (`stms_uf`, `proof/STMSUF.eca`)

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
| `VC.perfectly_correct` | premise of `stms_uf` | a standing assumption of [thm:stms-modular-security]: perfect VC correctness ([sec:component-correctness]; [def:vc-correctness]) |

Global axioms used: `VC.verify_pos` (Verify rejects positions outside
`[1..Nmax]`, [app:primitive-details] (VC)), `VC.commit_size`, the encoding axioms of the
construction (`enc_top_inj`, `enc_full_inj`, `enc_top_full`,
`enc_lot_idx`, `enc_lot_inj`, `app_msp_ms`).

## Part (i): aggregate-key correctness (`avk_corr`, `avk_corr_perfect`, `proof/STMSAvk.eca`)

```
Pr[AvkCorr(A)] <= Pr[VC-Corr(B_VCkey(A))]                        (avk_corr)
Pr[AvkCorr(A)]  = 0          if VC.perfectly_correct             (avk_corr_perfect)
```

The second line is [eq:stms-avk-corr-vc] of [thm:stms-modular-security](i). The paper assumes
perfect VC correctness for all of [thm:stms-modular-security] ([sec:component-correctness]). `VC.perfectly_correct` is that assumption as a property of
the operators: for parameters in the support of Setup and every vector of
length in `[1..Nmax]`, Commit succeeds and every position opens and
verifies. It makes the VC correctness advantage zero for every adversary
(`VC.corr_perfect`). No other hypotheses.

## Part (ii): aggregate-signature correctness (`stms_aggcorr`, `stms_aggcorr_perfect`, `proof/STMSCorr.eca`)

```
Pr[AggCorr(A)]  <=  Pr[AVK-CR(B_avk)]
                  + Q_gen * (2 Pr[RandExt(B_rand)] - 1)
                  + exp(-eta n)                                  (stms_aggcorr_perfect)
```

This is [eq:stms-modular-aggregate-correctness] of [thm:stms-modular-security](ii). It follows from `stms_aggcorr`,
which holds without perfect VC correctness and PS completeness and has
two more terms, `Q_open Pr[VC-Corr(B_VCcorr)] + Pr[PS-Complete(B_PS)]`
(the bound of the earlier paper version). `stms_aggcorr_perfect` has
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
- tail bound: `coverage_tail` assumes every entry of every row uniform,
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
| `A_qgen` | in the find stage, A makes at most `qgen` GEN queries that run key generation, against any oracle | the bound Q_gen of [eq:stms-modular-aggregate-correctness], which counts only GEN queries that run KGen ([thm:stms-modular-security]). The counter `CntO` counts GEN(i) when `1 <= i <= N` and i was not queried before to GEN or CORRUPT; starting from an empty registry, these are exactly the GEN queries on which the game runs KGen. The counter keeps its own record of the queried positions, so the hypothesis is a property of A's query pattern and does not depend on the oracle's state. The proof shows that the number of generations in the hybrids is at most this count |

### Coverage tail (global axiom `coverage_tail`)

Independent uniform rows `dlist (dlist [0..M-1] n) |T|` for a set T of at
most Nmax positions with stakes summing to at least `beta W`, thresholds
`floor(M phi(w/W))`, `phi(r) = 1 - (1-f)^r`, `0 < f < 1`, nonnegative
stakes, `W > 0`, and
`t/n < b- := phi(beta) - Nmax/M`: the number of covered indices is below
t with probability at most `exp(-eta n)`, `eta = (b- - t/n)^2/(2 b-)`.

This is [eq:stms-honest-coverage-tail] of the paper and the product bound before it,
combined: each index is
covered with probability at least `1 - prod(1 - p_i) >= b-`, independently
across indices, so coverage dominates Bin(n, b-), and the lower Chernoff
tail applies. It is a true statement of probability theory, axiomatized
to avoid formalizing the Chernoff bound (agreed scope decision).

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

## [thm:ro-hash-unpredictable-outputs]: hash randomness in the random-oracle model (`B1`, `proof/HashRandRO.eca`)

```
|2 Pr[RandExtA(MSc, H, FO, A)] - 1|  <=  Q_lot * Pr[PROJ-PRED(MSc, FO, BA(MSc, H, A))]
```

The left-hand side is the advantage of [def:hash-projection-extraction], for the
RandExt game of the construction (lottery encoding `enc_lot`, topic
projections, full-signature reveals).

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

### Section hypotheses (premises of `B1`)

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
| `ge0_qlot`, `A_qlot` | `0 <= Q_lot`; with `MA` the scheme, `Hash.Eval` made a query `HQ <hk, z>` to A's oracle (`HAo`), and the queries counted by the wrapper `QH` (any `RO`, `O`), A makes at most `Q_lot` distinct queries to H | "Q_lot on distinct queries to H in the complete game, excluding internal challenge evaluations": the challenges, MS and Hash.Gen do not query H |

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
- `enc_pub`: the paper assumes `enc(vk, m, j, Proj(sigma)) <> bot` for
  every admissible `m`, so the check `v <> bot` of a challenge never
  fails, and B does not need the hidden projection to answer it.
  - The lottery encoding of [app:stms-construction-conventions] takes encoded topics only. For an
    admissible MS message that is not an encoded topic, the literal
    hypothesis does not hold.
  - `enc_pub` generalizes it: the check fails exactly off a public
    predicate `encp`. The paper's case is `encp = MS.msp`; for the
    construction, `encp = tmsp` (admissible encoded topics), as in
    `enc_ok` of part (ii).
  - B then evaluates the check as `encp`.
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
premises of `stms_aggcorr_perfect`. `stms_aggcorr_ro` is the same without
them, with the terms `Q_open Adv^VC-Corr + Adv^PS-Complete` added.

`Brand2(P, A)` is B_rand of part (ii) with MS and Hash taken from the
algorithm oracles `MA`, `HA` (the forwarding functors `MSF`, `HF`), so it
does not use the modules `MSc` and `H`. B_rand itself does, which
EasyCrypt's module restrictions do not allow for an adversary of `B1`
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

## [lem:akey-commitment]: the aggregate key as a commitment (`com_binding`, `proof/STMSAvk.eca`)

```
Pr[ComBinding(B)] <= Pr[AVK-CR(STMS, B')]                (com_binding)
Pr[ComBinding(B)] <= Pr[VC-Binding(B_bind(B'))]           (com_binding_vc, with [thm:stms-modular-security](iv))
```

`ComBinding` is [def:com-binding] for `Com(ppVC, VK, w) = STMS.AKey(VK, w)`
and `Com.Setup = VC.Setup`. `B'` (`BCom`) runs B on the VC parameters of
the STMS parameters and submits `AKey(VK, w)` of B's first opening.

| Hypothesis | Statement | Paper |
|---|---|---|
| `ro_init_ll`, `msetup_ll`, `hgen_ll`, `psetup_ll` | the rest of STMS.Setup terminates | "the setup convention of [sec:preliminaries-overview] ensures that the other setup calls succeed" |

`com_binding_vc` also needs the premises of `avk_cr` ([thm:stms-modular-security](iv)): VC perfect correctness, `phi_exp` and `W_max <= f(1-f)M`.

## [lem:fixing-from-binding]: fixing from binding (`fixing`, `proof/LotteryRO.eca`)

```
exists E,  Pr[Fix(B).main(E)]  <=  sqrt (Q_dec * Pr[ComBinding(C(B))])
```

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
  the interface. Composing with [thm:lottery-ro-fixing] will require the UnGrind
  adversary to be stoppable and rewindable in the same way, because B_fix
  declares at a lottery query inside A's run and the replay resumes there.

### Hypotheses (premises of `fixing`)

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

## Notes on the paper

- The model follows the paper at Overleaf commit e6d7938 (2026-11-20):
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
- Message space. In the current paper, Sign only parses `m`, and the
  UF-CMA and AGG-CORR finalizers check `Msp(pp, m, avk)`, that is
  `m ∈ M_avk`. The model checks `msp pp m` (well formed) in Sign and in
  the UF-CMA finalizer, and `mdom pp avk m` (= `m ∈ M_avk`) in the
  AGG-CORR finalizer.
  - Sign and AGG-CORR: as in the paper.
  - UF-CMA finalizer: the paper's check is stronger, on the same
    execution, so its winning event is contained in the model's, and
    `stms_uf` bounds it as well.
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

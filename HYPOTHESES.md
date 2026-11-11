# Hypotheses of the formalized theorems

This file lists every hypothesis (EasyCrypt `declare axiom` inside a
section, which becomes a premise of the generalized theorem, or a global
`axiom`) of the formalization of Theorem C.1, with the place in the paper
it comes from and the reason the proof needs it.

Oracle model throughout: the component oracle is a fixed function `FO.h`
drawn once from an arbitrary distribution `dh` (App. B.1, B.2).

## Global parameters and distributions

| Axiom | File | Why |
|---|---|---|
| `ge1_t`, `t_le_n` | STMSDef, STMSConstruction | `1 <= t <= n` (Sec. 3): a certificate has at least one share, and at most one per lottery index |
| `ge1_nmax` | VectorCommitment, STMSDef, STMSConstruction | `Nmax >= 1`: the registry capacity |
| `ge2_M` | STMSConstruction | the hash range `[0..M-1]` has at least two values |
| `alpha_bounds`, `beta_bounds` | STMSDef, STMSConstruction | `0 <= alpha < 1`, `0 < beta <= 1` (Sec. 3) |
| `ge1_qgen` | STMSCorr | `Q_gen >= 1` in bound (2) |
| `op [lossless] dh` | STMSUF | the oracle distribution is lossless (the oracle is always defined) |
| `op [lossless] VC.dsetup` | VectorCommitment | VC setup terminates |

All are satisfiable constraints on abstract constants.

## Common to parts (ii) and (iii): determinism (Step 0)

| Hypothesis | Statement | Why |
|---|---|---|
| `ver_det`, `akey_det`, `asig_det`, `aver_det` | `MSc(FO).ver/akey/asig/aver` terminate, return `ver_f/akey_f/asig_f/aver_f FO.h ...`, and leave `glob MSc` unchanged | the paper's "deterministic for fixed parameters and oracle" (App. B.4); lets finalizers and reductions recompute verification and aggregation as operators |
| `eval_det` | `H(FO).eval` terminates and returns `eval_f FO.h k x`, `glob H` unchanged | Hash.Eval is deterministic (App. B.3) |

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
| `setup_plus_sim` | the augmented PS setup outputs the honest PS parameters with the same component state | Definition B.14 (simulation of setup by the extractor's setup) |
| `setup_tr`, `gen_tr`, `msig_tr`, `hgen_tr` | `MSc.setup/gen/sig` and `H.gen` on the traced oracle leave the PS trace unchanged | domain separation of H_PS (App. B.2): the MS/AGG-UF/BATCH/UnGrind challengers run these algorithms untraced, while the analysis game runs them traced |
| `extract_ll`, `verify_ll` | the extractor and the PS verifier terminate | PPT |
| `VC.perfectly_correct` | premise of `stms_uf` | assumed in Theorem C.1(iii) |

Global axioms used: `VC.verify_pos` (Verify rejects positions outside
`[1..Nmax]`, App. B.6), `VC.commit_size`, the encoding axioms of the
construction (`enc_top_inj`, `enc_full_inj`, `enc_top_full`,
`enc_lot_idx`, `enc_lot_inj`, `app_msp_ms`).

## Part (ii): aggregate-signature correctness (`stms_aggcorr`, `proof/STMSCorr.eca`)

### Honest parameters and valid key pairs

`pp_ok h pms` (abstract) means that `pms` are honest MS parameters for the
oracle `h`, e.g. in the support of MS.Setup. `kp_valid h pms sk vk`
(abstract) means a valid key pair.

| Hypothesis | Statement |
|---|---|
| `msetup_ok` | `hoare [MSc(FO).setup : true ==> pp_ok FO.h res]` |
| `dgen_valid` | `pp_ok h pms => k \in dgen h pms => kp_valid h pms k.1 k.2` |
| `kp_pp` | `kp_valid h pms s v => pp_ok h pms` |

*Paper:* the correctness notions (Definition B.2) are over honestly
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
   (Definition B.2). The final game of the proof needs every terminal
   share of a position in T to pass the two individual checks of ASig's
   scan and the relation's eligibility test.
2. has projection `projf h pms sk x`, an operator of the key and message
   only: *honest-projection uniqueness* ("the same projection for all
   honest signatures of an honestly generated key on an admissible
   message", hypothesis of Theorem C.1(ii)). It is used three times:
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
  /\ enc_lot v (enc_top tp) j (oget (projf h pms s (enc_top tp))) <> None
```

In the model, both the projection (`MS.proj`, returning `sproj option`)
and the lottery encoding `<vk, x, j, sigma_f>_L` (`enc_lot`, returning
`lin option`) may fail. `enc_ok` says that neither fails for a valid key,
an admissible encoded topic `x = <tp>_T`, and an index in `[1..n]`. It
says nothing about other messages: the lottery encoding takes an encoded
topic and "fails on any other input" (App. C.1), so the hypothesis is
stated for encoded topics only.

*Paper:* proof of (ii), B_rand,k: "Each challenge uses a valid encoded
input, so total hash evaluation ensures that it returns a range value"
(the check `v <> ⊥` on line 16 of RandExt never fires).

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

*Paper:* hypothesis of (ii), "perfect aggregate correctness, which covers
adversarially supplied valid signatures". The scan of ASig may select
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
| `A_qgen` | in the find stage, A makes at most `qgen` GEN queries that run key generation, against any oracle | the bound Q_gen of (2), which counts only GEN queries that run KGen (Theorem C.1). The counter `CntO` counts GEN(i) when `1 <= i <= N` and i was not queried before to GEN or CORRUPT; starting from an empty registry, these are exactly the GEN queries on which the game runs KGen. The counter keeps its own record of the queried positions, so the hypothesis is a property of A's query pattern and does not depend on the oracle's state. The proof shows that the number of generations in the hybrids is at most this count |

### Coverage tail (global axiom `coverage_tail`)

Independent uniform rows `dlist (dlist [0..M-1] n) |T|` for a set T of at
most Nmax positions with stakes summing to at least `beta W`, thresholds
`floor(M phi(w/W))`, `phi(r) = 1 - (1-f)^r`, `0 < f < 1`, nonnegative
stakes, `W > 0`, and
`t/n < b- := phi(beta) - Nmax/M`: the number of covered indices is below
t with probability at most `exp(-eta n)`, `eta = (b- - t/n)^2/(2 b-)`.

This is equations (6) and (8) of the paper combined: each index is
covered with probability at least `1 - prod(1 - p_i) >= b-`, independently
across indices, so coverage dominates Bin(n, b-), and the lower Chernoff
tail applies. It is a true statement of probability theory, axiomatized
to avoid formalizing the Chernoff bound (agreed scope decision).

### Advantage of B_rand

The term `qgen * (2 Pr[RandExt(B_rand)] - 1)` uses the signed advantage
of Definition B.10, not its absolute value. The hybrid argument proves the
identity `Pr[H_0] = Pr[H_qgen] + qgen * (2 Pr[RandExt(B_rand)] - 1)`.

### Premises of `stms_aggcorr`

`1 <= qopen`, `0 < f < 1`, `phi = (fun r => 1 - (1-f)^r)`,
`t/n < bminus`.

The VC term is proved with factor 1: Commit, Open and Verify are
deterministic public operators in the model, so B_VCcorr finds the
failing terminal attempt itself after the output of A. The paper's
Q_open factor (guessing the failing attempt) is needed only for
randomized openings; the stated bound with any `Q_open >= 1` (the paper
takes `Q_open = n (Q_sign + Nmax)`) follows.

## Notes on the paper

- Game UnGrind's CORRUPT listing (App. D.1, lines 18-19) omits the updates
  of the corrupted set C and the honest set H. The model
  (`proof/STMSConstruction.eca`, `UGO.corrupt`) follows the prose, which
  moves the position from H to C.
- Game UnGrind's SetW has no capacity check `N <= Nmax`; the reduction
  B_lot of (iii) performs the STMS check before forwarding, as the paper
  says, so the proof is unaffected.

# Snarky STMS — EasyCrypt formalization

Machine-checked formalization in [EasyCrypt](https://github.com/EasyCrypt/easycrypt)
of the modular stake-based threshold multisignature (STMS) construction from the
manuscript *Every Draw Counts: Modular and Adaptively Secure Stake-Based
Threshold Multisignatures* (earlier titles: *Snarky Stakes*, and *Modular
Stake-Based Threshold Multisignatures with Adaptive Security*,
`papers/Snarky_STMS.pdf`).

References to the paper are the LaTeX labels of its source, written in
brackets, e.g. `[thm:stms-modular-security](ii)` or
`[eq:stms-modular-aggregate-correctness]`. Labels stay fixed when the
numbering changes. The source is the Overleaf project, cloned (gitignored)
at `papers/overleaf`. The model follows the paper at Overleaf commit
e6d7938 (2026-11-20); the remaining differences are listed under
"Notes on the paper" in [`HYPOTHESES.md`](HYPOTHESES.md).

## Scope (from the paper)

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
- **Not mechanized as one statement:** the end-to-end α-UF-CMA bound in
  the ROM, i.e. part (iii) with its UnGrind term bounded by
  [thm:lottery-ro-bounds]. The UnGrind adversary of part (iii) (`Blot`)
  is not a stoppable machine. See "Modelling conventions" in
  [`HYPOTHESES.md`](HYPOTHESES.md).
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
| `proof/LotteryRO.eca` | [def:com-fixing], [lem:fixing-from-binding] | Game Fix with a resumable adversary; the binding adversary C that replays from a saved declaration; fixing from binding (`fixing_from_binding`) |
| `proof/LotteryCount.ec` | [eq:public-cumulative-lottery] | the counting game: an adversary adaptively places capped binomial lottery queries; total win probability `<= Q · bt(n, φ(α), t)` (`public_cumulative_lottery`) |
| `proof/LotteryBounds.eca` | [thm:lottery-ro-fixing], [thm:lottery-ro-bounds] | Game UnGrind with a stoppable adversary run by `Drive`, equal to the step-machine game `UGS` (`ungrind_ugs_pr`), whose table of H holds exactly the lottery queries of Game UnGrind (`ungrind_ugs`); the fixing adversary B_fix, B_can, B_pp; hops G1 (fixing, `hop_fix`), G2 (canonicity, `hop_canon`), G3 (projection prediction, `hop_pred`: a guessed signer and lottery query, coupled step by step with Proj-Pred(B_pp)) and G4 (counting, `hop_count`, through the counting adversary of `LotteryCount.ec`); B_fix declares at most Q_lot contexts (`bfix_qdec`); `lottery_ro_fixing` and `lottery_ro_bounds` for Game UnGrind |
| `proof/SchnorrMS.eca` | [sec:schnorr-ms], [thm:schnorr-ms-security] (i), (ii), (viii) | the compact Schnorr-style MS on a prime-order cyclic group, with H_1, H_2 keyed hashes on one component oracle; perfect individual correctness and the honest projection `enc(H_1(m)^sk)` (`schnorr_sig_corr`, `schnorr_sig_proj`), perfect aggregate correctness (`schnorr_agg_corr`) and perfect batch soundness (`schnorr_batch`), for every oracle function. The computational parts (iii)–(vii) are in `SchnorrROM.eca` |
| `proof/SchnorrROM.eca` | [thm:schnorr-ms-security] (iii)–(vii) | H_1, H_2 as a lazily sampled random oracle (`SRO`; H_1 uniform on G \ {1}, H_2 uniform on Z_q); Chaum–Pedersen uniqueness (`cp_unique`: a false statement has at most one accepting challenge); projection uniqueness `Adv^Proj-Unique <= (Q_chal + 2)/q` (`schnorr_proj_unique`); individual unforgeability under DDH, `Adv^Indv-UF <= (Q_chal + 1 + Q_sign (Q_chal + Q_sign))/q + Q_gen (Adv^DDH + (Q_chal + 2)/q)` (`schnorr_indv_uf`); projection unforgeability `Adv^Proj-UF <= Adv^Indv-UF(A) + Adv^Proj-Unique(C_uniq)` ([lem:ms-projection-security] (i), `schnorr_proj_uf_red`) and with both bounds substituted (`schnorr_proj_uf`); aggregate unforgeability with the bound of (iii), via a reduction to Indv-UF that selects the constituent and PROM's `RO_LRO` (`schnorr_agg_uf_red`, `schnorr_agg_uf`); projection unpredictability under DDH, `Adv^Proj-Pred <= Q_sign (Q_chal + Q_sign)/q + Q_gen (Adv^DDH + 3/q)` (`schnorr_proj_pred`) |
| `proof/FixMath.ec` | [lem:fixing-from-binding] | probability facts of that proof: a most likely opening exists, b² ≤ d, Jensen, Cauchy–Schwarz |
| `proof/Consistency.ec` | — | a model of all global axioms: `LotteryBounds` (the top of the STMS chain) and `SchnorrMS` cloned with concrete parameters, every axiom proved |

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
  (`msp pp m`), as the paper's Sign parses it; the AGG-CORR finalizer
  checks `m ∈ M_avk` (`mdom`), the paper's `Msp(pp, m, avk)`. The UF-CMA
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

## Checking

```
make check
```

Developed against EasyCrypt `r2026.09`. `make check` also compiles the
rewinding library in `deps/rewinding` (Firsov and Unruh; see its README),
used for [lem:fixing-from-binding].

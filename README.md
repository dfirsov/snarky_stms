# Snarky STMS — EasyCrypt formalization

Machine-checked formalization in [EasyCrypt](https://github.com/EasyCrypt/easycrypt)
of the modular stake-based threshold multisignature (STMS) construction from the
manuscript *Snarky Stakes: Modular Stake-Based Threshold Multisignatures and
Certificate Chains*.

References to the paper (theorem, definition, appendix, equation and
algorithm line numbers) follow its current source, the Overleaf project
(gitignored clone at `papers/overleaf`, commit 92c15a7 of 2026-11-12).
`papers/Snarky_STMS.pdf` is the earlier version *Modular Stake-Based
Threshold Multisignatures with Adaptive Security* (Overleaf commit
ad4fc2e), with the same theorem, definition and appendix numbering.

## Scope (from the paper)

- **STMS syntax and games** (Sec. 3, App. C.2): adaptive game with `SetW`, `Gen`,
  `Corrupt`, `Sign`; finalizers `α-UF-CMA`, `β-AGG-CORR`, `AVK-CORR`, `AVK-CR`.
- **Modular construction** `STMS[MS, Hash, VC, PS]` (Sec. 4): projected
  multisignature, keyed lottery hash, vector commitment to the registry,
  proof system for the eligibility relation `RS_STMS`.
- **Component notions** (App. B): MS correctness, batch soundness, AGG-UF,
  PROJ-UNIQUE / PROJ-PRED, hash randomness (RandExt), VC binding,
  straight-line PS extraction.
- **Main reductions** (Theorem C.1 (i)–(iv)) and the lottery grinding
  resistance notion `α-UnGrind` (App. D). Parts (i) and (ii) are proved
  both as stated, under the standing perfect VC correctness and PS
  completeness (Section 2, "Component correctness"), and without these
  assumptions, with a VC-correctness and a PS-completeness term.
- **Hash randomness in the random-oracle model** (Theorem B.1):
  `Adv^RandExt <= Q_lot · Adv^PROJ-PRED`, with the reduction B explicit,
  for adversaries that run the public MS and Hash algorithms; and part (ii)
  with this bound plugged in (App. C.4): the correctness term
  `Q_gen · Q_lot · Adv^PROJ-PRED`.
- **Commitments in the lottery** (App. D): the aggregate key as a
  commitment is binding from AVK-CR and VC position binding (Lemma D.1),
  and commitment fixing follows from binding by rewinding,
  `Adv^FIX <= sqrt(Q_dec · Adv^BINDING)` (Def. D.3, Lemma D.3).

## Layout

| File | Paper | Contents |
|------|-------|----------|
| `proof/MultiSig.eca` | §2, App. B.4 | projected MS syntax; Game MS with SIG-CORR, AGG-CORR, AVK-CORR, BATCH, INDV-UF, PROJ-UF, AGG-UF, PROJ-UNIQUE, PROJ-PRED |
| `proof/HashScheme.eca` | App. B.3 | keyed hashing scheme; collision resistance |
| `proof/VectorCommitment.eca` | App. B.6 | abstract static VC; correctness, position binding; perfect correctness gives zero correctness advantage (`corr_perfect`) |
| `proof/ProofSystem.eca` | App. B.7 | relation schemes, proof systems; completeness; straight-line extraction from the H_PS trace |
| `proof/STMSDef.eca` | §3, App. C.2 | generic STMS syntax; adaptive game with α-UF-CMA, β-AGG-CORR, AVK-CORR, AVK-CR |
| `proof/STMSConstruction.eca` | §4, App. C.1, B.5, D.1 | `STMS[MS, Hash, VC, PS]`, relation `RS_STMS`, RandExt, UnGrind, commitment binding |
| `proof/STMSAvk.eca` | Thm. C.1 (i), (iv), Lemma D.1 | AVK-CORR from VC correctness (`avk_corr`), zero under perfect VC correctness (`avk_corr_perfect`, eq. (1)); AVK-CR from VC binding (`avk_cr`); commitment binding from AVK-CR and from VC binding (`com_binding`, `com_binding_vc`) |
| `proof/STMSUF.eca` | Thm. C.1 (iii) | α-UF-CMA from extraction, AVK-CR, VC binding, BATCH, AGG-UF, UnGrind (`stms_uf`) |
| `proof/STMSCorr.eca` | Thm. C.1 (ii) | β-AGG-CORR from AVK-CR, hash randomness and the coverage tail under perfect VC correctness and PS completeness (`stms_aggcorr_perfect`, bound (2)); with VC-correctness and PS-completeness terms otherwise (`stms_aggcorr`) |
| `proof/HashRandRO.eca` | Thm. B.1, App. C.4 | the component oracle split into the lottery oracle H and the family Ω; RandExt (with the algorithms as oracles, `RandExtA`) from PROJ-PRED when `Hash.Eval(hk, z) = H(<hk, z>)` (`B1`); part (ii) composed with it (`stms_aggcorr_ro_perfect`, `stms_aggcorr_ro`) |
| `proof/LotteryRO.eca` | Def. D.3, Lemma D.3 | Game Fix with a resumable adversary; the binding adversary C that replays from a saved declaration; fixing from binding (`fixing`) |
| `proof/FixMath.ec` | Lemma D.3 | probability facts of that proof: a most likely opening exists, b² ≤ d, Jensen, Cauchy–Schwarz |
| `proof/Consistency.ec` | — | a model of all global axioms: `LotteryRO` cloned with concrete parameters, every axiom proved |

Every hypothesis of these theorems, with its source in the paper and the
reason the proof needs it, is listed in [`HYPOTHESES.md`](HYPOTHESES.md).

## Modeling decisions

- **Oracles.** All components share one random oracle `in_t -> out_t` with
  domain separation (App. B.2). The proof-system oracle `H_PS` is the slice
  selected by `ps_dom`; `PS.Traced` records exactly that slice for the extractor.
  The adversary gets the whole oracle. For Theorem B.1, `HashRandRO.eca`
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
- **Game conventions**: in the STMS, MS and VC games an oracle query whose
  check fails returns `None` and changes nothing. In the guessing game
  RandExt a failed check ends the run as if the adversary had output
  `b' = 0` (App. B.1): an absorbing flag `REO.fl` silences the oracles and
  the finalizer returns `[b = 0]`. The proof of (ii) works with a local
  variant that continues after a failed check and shows that the two agree
  on B_rand, which makes no failing query (`RandExt_C`). "SetW once, first"
  is enforced by a two-stage adversary whose first stage only queries the
  random oracle. Guessing games count a failed final check as `b' = 0`.
- The construction is the **two-signature** variant of §4 (topic signature for
  eligibility, full-message signature for the body).
- **Share parsing and aggregation order** (App. C.1, "Registry and shares"
  and "Enumeration in aggregation"): a share is well formed when
  `w_I >= 0` and `theta_I in {0..M}` (`share_ok`). The relation rejects a
  witness with a malformed share, and aggregation skips malformed shares.
  Aggregation scans the distinct well-formed shares by index, then by the
  lexicographic order of their canonical encodings, an abstract total
  order (`enc_lex`).
- Positions are one-based, as in the paper.
- **Message space.** The model keeps the earlier interface `Msp(pp, m)`
  in Sign and in the UF-CMA finalizer, together with the domain
  `m ∈ M_avk` (`mdom`) in the AGG-CORR finalizer. The current paper uses
  `Msp(pp, m, avk)`, which is `m ∈ M_avk`, in all three. The bounds still
  apply; see "Notes on the paper" in [`HYPOTHESES.md`](HYPOTHESES.md).

Not yet defined (needed only for the ROM bounds of App. D): projection
canonicity (Def. D.4). The Merkle VC and proof-system instantiations are
out of scope.

**Rewinding.** Lemma D.3 replays the fixing adversary from a saved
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
becomes an adversary of Theorem B.1 (`Brand2`). See
[`HYPOTHESES.md`](HYPOTHESES.md).

## Checking

```
make check
```

Developed against EasyCrypt `r2026.09`. `make check` also compiles the
rewinding library in `deps/rewinding` (Firsov and Unruh; see its README),
used for Lemma D.3.

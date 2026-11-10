# Snarky STMS — EasyCrypt formalization

Machine-checked formalization in [EasyCrypt](https://github.com/EasyCrypt/easycrypt)
of the modular stake-based threshold multisignature (STMS) construction from the
manuscript *Modular Stake-Based Threshold Multisignatures with Adaptive Security*
(`papers/Snarky_STMS.pdf`).

## Scope (from the paper)

- **STMS syntax and games** (Sec. 3, App. C.2): adaptive game with `SetW`, `Gen`,
  `Corrupt`, `Sign`; finalizers `α-UF-CMA`, `β-AGG-CORR`, `AVK-CORR`, `AVK-CR`.
- **Modular construction** `STMS[MS, Hash, VC, PS]` (Sec. 4): projected
  multisignature, keyed lottery hash, vector commitment to the registry,
  proof system for the eligibility relation `RS_STMS`.
- **Component notions** (App. B): MS correctness, batch soundness, AGG-UF,
  PROJ-UNIQUE / PROJ-PRED / PROJ-CANON, hash randomness (RandExt), VC binding,
  straight-line PS extraction.
- **Main reductions** (Theorem C.1 (i)–(iv)) and the lottery grinding
  resistance notion `α-UnGrind` (App. D).

## Layout

- `papers/` — the manuscript.
- `proof/`  — EasyCrypt sources.

## Checking

```
easycrypt compile -p proof/<File>.ec
```

Developed against EasyCrypt `r2026.09`.

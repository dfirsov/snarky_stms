# EasyCrypt formalization of stake-based threshold multisignatures

This repository contains the game-based security proofs for *Every Draw Counts:
Implementing and Formally Proving Modular and Adaptively Secure Stake-Based
Threshold Multisignatures*. It covers the modular STMS construction, the
random-oracle hash and lottery bounds, and the Schnorr multisignature.

## Paper theorems in EasyCrypt

Each link opens the lemma for the indicated part of the paper. The declarations
name the games and reductions. Their enclosing sections give the component
assumptions and adversary hypotheses.

| Paper theorem | Part | EasyCrypt lemma |
| --- | --- | --- |
| `thm:stms-modular-security` | (i) | [`stms_modular_avk_correctness`](proof/STMSOracleVCScheme.eca#L193) |
|  | (ii) | [`stms_modular_aggregate_correctness`](proof/STMSOracleVCModularCorrectness.eca#L137) |
|  | (iii) | [`stms_modular_unforgeability`](proof/STMSOracleVCLottery.eca#L1154) |
|  | (iv) | [`stms_modular_avk_collision_resistance`](proof/STMSOracleVCScheme.eca#L250) |
| `thm:lottery-ro-bounds` | — | [`lottery_ungrindability_from_binding`](proof/LotteryPaperBounds.eca#L139) |
| `thm:lottery-ro-fixing` | — | [`lottery_ungrindability_from_fixing`](proof/LotteryPaperBounds.eca#L80) |
| `thm:schnorr-ms-security` | (i) | [`schnorr_individual_correctness`](proof/SchnorrPaperPerfect.eca#L59) |
|  | (ii) | [`schnorr_aggregate_correctness`](proof/SchnorrPaperPerfect.eca#L236) |
|  | (iii) | [`schnorr_individual_unforgeability`](proof/SchnorrGeneratedSecurity.eca#L43) |
|  | (iv) | [`schnorr_projection_unforgeability`](proof/SchnorrOptionGames.eca#L274) |
|  | (v) | [`schnorr_aggregate_unforgeability`](proof/SchnorrGeneratedAggregate.eca#L272) |
|  | (vi) | [`schnorr_projection_uniqueness`](proof/SchnorrGeneratedROM.eca#L234) |
|  | (vii) | [`schnorr_projection_unpredictability`](proof/SchnorrGeneratedSecurity.eca#L108) |
|  | (viii) | [`schnorr_batch_soundness`](proof/SchnorrPaperPerfect.eca#L187) |
| `thm:ro-hash-unpredictable-outputs` | — | [`ro_hash_randomness_from_projection_unpredictability`](proof/HashOracleSecurity.eca#L50) |

The lottery bounds allow a generic deterministic commitment. For lottery fixing,
the checked bound uses a reduced transcript. Applying it to the paper’s full
prefix requires two additional premises. The Schnorr DDH bounds sample the
group using the same generator as the signature scheme. See the comparison for
the precise scope of each probability bound and its query accounting.
[Paper and EasyCrypt comparison](EASYCRYPT_PAPER_STATEMENTS.md)

The end-to-end Schnorr corollary bounds success in the STMS unforgeability
game by proof-system extraction, VC binding, two DDH advantages, and explicit
error terms. It assumes fixed per-phase budgets for the adversary and the
other programs in the game. [Checked corollary](proof/SchnorrSTMSGeneratedFinal.eca#L28)
· [Bound and assumptions](COMPOSITION.md)

## Checking the proofs

Run these commands from the repository root with EasyCrypt on your path.

```sh
make check                  # Full formalization
make check-sampled-schnorr  # Sampled-group execution proof and final corollary
```

Set `EC=/path/to/easycrypt` on either command to select another executable.
The build uses Python 3 to assemble the sampled-group execution proof in
`_build/`. The load paths for interactive use are in [easycrypt.project](easycrypt.project).

## Installation

The tested Linux x86-64 configuration uses OCaml 5.2.1, EasyCrypt
`r2026.09`, Why3 1.8.2, Alt-Ergo 2.6.3, Z3 4.12.6, and CVC4 1.8.
The tested EasyCrypt commit, `311ba5d`, differs from the tag only in its
Dockerfile. The proofs use EasyCrypt’s default SMT prover selection.

<details>
<summary>Install the tested toolchain</summary>

```sh
opam switch create ec ocaml-base-compiler.5.2.1
eval $(opam env --switch=ec)
opam pin -yn add easycrypt https://github.com/EasyCrypt/easycrypt.git#r2026.09
opam install alt-ergo.2.6.3 easycrypt
uv tool install z3-solver==4.12.6.0
```

Install the Linux binary `cvc4-1.8-x86_64-linux-opt` on your path as
`cvc4`. [CVC4 1.8 release](https://github.com/CVC4/CVC4/releases/tag/1.8)

```sh
easycrypt why3config
easycrypt config
```

Check that the configuration lists Alt-Ergo 2.6.3, CVC4 1.8 and Z3 4.12.6.

</details>

## Proof documentation

- [Proof guide](PROOF_GUIDE.md) — files implementing the games, reductions, and Schnorr composition.
- [Hypotheses](HYPOTHESES.md) — component assumptions, game conventions, and where the proofs use them.
- [Rewinding library](deps/rewinding/README.md) — the Firsov–Unruh library used in the reduction from commitment fixing to binding.

# Rewinding

Rewinding library of Firsov and Unruh, taken from the copy in the forking
lemma formalization `fsec` (directory `deps/rewinding`, commit 2e63eb2),
which contains the parts of
[easycrypt-rewinding](https://github.com/dfirsov/easycrypt-rewinding/tree/5e57664019caca9e0e2fdc25f3d969ffe4b83578)
needed for the forking theory.

Used by the replay argument of Lemma D.3 (fixing from binding).

Local changes for EasyCrypt r2026.09:

- `JensensInf.ec`, lemma before `Jensen_inf`: the last `smt()` step,
  `(d - c) * (eps / (d - c)) = eps`, is now proved with `field`.

# The weak Tits alternative for CAT(0) groups

What is in this repository:

- [`lean/`](lean/README.md): Lean 4 formalization of Theorems 1.1–1.5 and Proposition 6.1 of version 1 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25537970](https://doi.org/10.5281/zenodo.25537970)), stated as seven compared Lean declarations. Proposition 6.1 is proved with no external results assumed. Theorem 1.3, Theorem 1.5, and the irreducible minimal specialization of Theorem 1.1 (`theorem_1_1_irreducible`) are proved given cited external mathematical inputs passed as explicit theorem parameters (with zero Section 2.4 adaptations). Theorems 1.4, 1.1, and 1.2 are proved given cited external mathematical inputs and three Section 2.4 steps of this paper's own proof adapting Cavallucci–Lytchak–Stadler (`CLS26NonDiscreteCore`), all passed as explicit theorem inputs (no custom Lean axioms).

Copyright (C) Dave Goel 2026–now. The files in `lean/` are licensed under the Apache License 2.0; see `LICENSE`.

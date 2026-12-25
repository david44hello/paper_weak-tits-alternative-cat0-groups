# The weak Tits alternative for CAT(0) groups

What is in this repository:

- [`lean/`](lean/README.md): Lean 4 formalization for version 1 of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25537970](https://doi.org/10.5281/zenodo.25537970)). Four statements that use no open step of this paper's own proof are compared with Comparator: Proposition 6.1 (unconditional), Theorem 1.3 (given cited `AdamsBallmannCaprace`), Theorem 1.5 (given cited `SphericalBuildingWeylTheory`), and the irreducible minimal specialization of Theorem 1.1 (`theorem_1_1_irreducible`, given cited external inputs including `[CLS26b, Theorem 1]`). Theorems 1.4, 1.1, and 1.2 are proved in the library given cited external inputs and three Section 2.4 adaptations (`CLS26NonDiscreteCore`), and are openly kept outside the Palomar comparison (zero custom Lean axioms).

Copyright (C) Dave Goel 2026–now. The files in `lean/` are licensed under the Apache License 2.0; see `LICENSE`.

<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems (Theorems 1.3 and 1.5, plus Proposition 6.1) are proved, given cited theorems from the literature (listed below; no custom Lean axioms), with scope exceptions listed below.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's own kernel checked every proof | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-tits-alternative-cat0-groups/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean 4 formalization: The weak Tits alternative for CAT(0) groups

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups).

This folder proves Proposition 6.1, Theorem 1.3, and Theorem 1.5 of version 1 of *The weak Tits alternative for CAT(0) groups*, together with concrete consistency witnesses for the defined structures and external input predicates.

- **Proposition 6.1 (`WeakTitsCAT0.proposition_6_1`).** Proved with no external results assumed. Let a group `G` act by isometries on a CAT(0) space `X` with base point `o`, and let `μ` be a finitely supported symmetric probability distribution on `G` whose random-walk drift `ℓ = lim_{n → ∞} (1/n) 𝔼[d(o, w_n • o)]` exists and is strictly positive (`0 < ℓ`). Then for every `N : ℕ`, there exist `a, b : G` such that no nontrivial reduced word of length at most `N` in `a^{±1}, b^{±1}` fixes `o`.
- **Theorem 1.3 (`WeakTitsCAT0.theorem_1_3`).** Proved given one cited external hypothesis (`AdamsBallmannCaprace`). Let `Γ` act geometrically (properly discontinuously and cocompactly by isometries) on a nonempty proper CAT(0) space `X`. For every subgroup `H ≤ Γ`: (1) if `H` is not virtually abelian, then for every `N : ℕ` there exist `a, b : H` such that no nontrivial reduced word of length at most `N` in `a^{±1}, b^{±1}` represents `1`; (2) in particular, if `H` satisfies a nontrivial group law, then `H` is virtually abelian.
- **Theorem 1.5 (`WeakTitsCAT0.theorem_1_5`).** Proved given one cited external hypothesis (`SphericalBuildingWeylTheory`). Let `X` be a proper CAT(0) space with base point `o` whose Tits boundary `(∂X, ∠_T)` is a thick spherical building in the metric atlas sense of Kleiner–Leeb §3.2 (nonempty and without round-sphere join factors), and let `G` act by isometries on `X` with full limit set `∂X`. Then `G` fixes a point of `∂X` or contains a nonabelian free subgroup.

**What is assumed.** There are no custom Lean axioms, and no arguments of this paper are assumed. Two external mathematical inputs (published literature results) are passed as theorem inputs (and are not formalized here):

1. `AdamsBallmannCaprace` (hypothesis of `theorem_1_3`): every amenable subgroup of a group acting geometrically on a nonempty proper CAT(0) space is virtually abelian (Adams–Ballmann 1998, Corollary B; Caprace 2009, Corollary 1.3).
2. `SphericalBuildingWeylTheory` (hypothesis of `theorem_1_5`): the classical structure of a Kleiner–Leeb §3.2 thick spherical building, comprising its Coxeter system, fundamental chamber geometry, type map, Weyl-distance axioms `(WD1)–(WD3)`, thickness, panel/face/opposition correspondence (Abramenko–Brown 2008, Chapter 5, Theorem 5.134; Bourbaki, *Lie Groups and Lie Algebras*, Ch. IV–VI), the apartment antipode distance formula (Caprace–Monod 2015, Lemma 2.10, combined with the triangle inequality), and isometry rigidity of thick spherical buildings (Kleiner–Leeb 1997, Proposition 3.7.1 and Corollary 3.7.4; Caprace–Monod 2015, Lemma 3.1).

For Theorem 1.3, instead of assuming Kesten's theorem or Kingman's subadditive ergodic theorem, Lean proves the required `ℓ²` convolution contraction for non-amenable groups (`WeakTitsCAT0/Proofs/ContractingSum.lean`) and elementary block-averaging drift concentration (`WeakTitsCAT0/Proofs/DriftConcentration.lean`), as well as the deterministic broken-geodesic argument for Proposition 6.1 (`WeakTitsCAT0/Proofs/BrokenGeodesic.lean`), an exponential upper bound on orbit counts, and the two-variable law reduction (`WeakTitsCAT0/Proofs/VolumeAndLaw.lean`). For Theorem 1.5, starting from the explicitly listed classical building inputs in `SphericalBuildingWeylTheory`, Lean proves `(B1)`, `(B2)`, the thickness descent half of `(B3)`, common opposites for any pair of chambers (`Tits 1974`, Proposition 3.30), parabolic residue gate projections `(B5)`, and parabolic coset decompositions (`Abramenko–Brown 2008`, §2.3) in `WeakTitsCAT0/Proofs/WeylBuilding.lean`; proves Lemma 3.2 (`π`-convergence on a proper CAT(0) space without proper discontinuity or discreteness of the action) in `WeakTitsCAT0/Proofs/VisualBoundary.lean`; and proves Lemma 3.1(1), the compactness, Hausdorffness, first-countability, and evaluation-continuity assertions of Lemma 3.1(2) (metrizability and general independence of the chosen interior type `t` are not separately formalized and are not needed for Theorem 1.5), Lemma 3.1(3)–(4), Lemmas 3.3, 3.4, 3.6, Proposition 3.5, and Theorem 1.5 in `WeakTitsCAT0/Proofs/BuildingTopology.lean` and `WeakTitsCAT0/Proofs/BuildingTitsAlt.lean`.

**Consistency witnesses.** `WeakTitsCAT0/NonVacuity.lean` proves concrete witnesses showing that the defined structures and external input predicates are jointly satisfiable:
- `Multiplicative ℤ` acting by translations on `ℝ` satisfies all ambient hypotheses of `theorem_1_3` (`IsCAT0`, `ProperSpace`, `Nonempty`, `IsGeometricAction`, `AdamsBallmannCaprace`), the `SatisfiesNontrivialLaw` branch of `theorem_1_3`, `HasFullLimitSet`, and carries a nontrivial symmetric `FinSuppProb` (whose drift is `0`, so this example does not exercise the `0 < ℓ` premise of `proposition_6_1` or the non-virtually-abelian branch of `theorem_1_3`).
- The 3-ray metric tripod `Tripod3` satisfies `IsCAT0`, `ProperSpace`, `IsThickSphericalBuilding (GeodesicRay Tripod3.origin) titsAngle` (including the ambient triangle inequality on `titsAngle`), and all clauses of `SphericalBuildingWeylTheory` on a genuine CAT(0) Tits boundary (every isometry of `Tripod3` fixes its unique branch point, so `Tripod3` does not carry an isometric action with `HasFullLimitSet`; `HasFullLimitSet` is witnessed separately by `Multiplicative ℤ` on `ℝ`).

**What is not in Lean.** Theorems 1.4, 1.1, and 1.2 of the paper are not formalized in Lean. Theorem 1.4 extends the rank rigidity theorems of Cavallucci, Lytchak, and Stadler (`[CLS26a, CLS26b]`, December 2026) to non-discrete cocompact actions, and Theorems 1.1 and 1.2 depend on Theorem 1.4; we do not assume Theorem 1.4 as an input. The short remark after Theorem 1.3 deducing finiteness of torsion subgroups via Bridson–Haefliger Corollary II.2.8 and Theorem II.7.8 is also not formalized.

All proved theorems use only Lean's three standard axioms. The one file with open proofs is `RegistryChallenge.lean`, which states the three compared theorems (`WeakTitsCAT0.proposition_6_1`, `WeakTitsCAT0.theorem_1_3`, `WeakTitsCAT0.theorem_1_5`) for independent checking with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
lake build WeakTitsCAT0 RegistrySolution && lake env lean PrintAxioms.lean
```

The build must complete with zero errors and zero warnings, and `PrintAxioms.lean` must print only Lean's three standard axioms for `WeakTitsCAT0.proposition_6_1`, `WeakTitsCAT0.theorem_1_3`, and `WeakTitsCAT0.theorem_1_5`. To verify that `RegistrySolution` proves the exact statements in `RegistryChallenge.lean`, run:

```bash
lake comparator
```

The final line must be `Your solution is okay!`. The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

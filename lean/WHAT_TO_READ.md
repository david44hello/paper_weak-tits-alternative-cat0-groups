# What to read

This guide explains what the Lean files prove about version 1 of *The weak Tits alternative for CAT(0) groups* and where to look.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The short version

1. The three compared statements stand in `RegistryChallenge.lean`, after all definitions that they use, with open proofs. The library proves them under the exact same names in `WeakTitsCAT0/Paper/Statements.lean`, re-exported by `RegistrySolution.lean`. To trust the compared statements, read `RegistryChallenge.lean`; Lean and `lake comparator` check the rest.
2. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every numbered main theorem of the paper and each formalized supporting lemma or proposition to its Lean declaration and scope status.
3. `WeakTitsCAT0.proposition_6_1` is proved with no external results assumed. `WeakTitsCAT0.theorem_1_3` takes one cited external hypothesis (`AdamsBallmannCaprace`). `WeakTitsCAT0.theorem_1_5` takes one cited external hypothesis (`SphericalBuildingWeylTheory`). No custom Lean axioms and no arguments of this paper are assumed; the Section 3 proof of Theorem 1.5 (Lemma 3.1(1), the compactness, Hausdorffness, first-countability, and evaluation-continuity assertions of Lemma 3.1(2) — metrizability and general independence of the chosen interior type `t` are not separately formalized and are not needed for Theorem 1.5 — Lemma 3.1(3)–(4), Lemmas 3.2–3.4 and 3.6, Proposition 3.5, and Theorem 1.5) is proved from the explicitly listed classical building inputs in `SphericalBuildingWeylTheory`.
4. `WeakTitsCAT0/NonVacuity.lean` proves concrete consistency witnesses for the definitions and external inputs: `Multiplicative ℤ` on `ℝ` (ambient hypotheses and group-law branch of Theorem 1.3, `HasFullLimitSet`, and a nontrivial symmetric `FinSuppProb` — the simple symmetric random walk on `ℤ`, whose drift is mathematically `0`; the witness file formalizes the distribution and its symmetry) and the 3-ray metric tripod `Tripod3` (`IsCAT0`, `ProperSpace`, `IsThickSphericalBuilding` with ambient triangle inequality, and `SphericalBuildingWeylTheory`; `Tripod3` has a unique branch point fixed by all isometries, so it does not witness `HasFullLimitSet`).

## The words of the statements

| Word | Meaning |
| --- | --- |
| `IsCAT0 X` | Geodesic metric space satisfying full two-parameter Euclidean triangle comparison (equivalent to the Bruhat–Tits midpoint CN inequality) |
| `IsGeometricAction Γ X` | Isometric action of `Γ` on a CAT(0) space `X` that is properly discontinuous (`{g : g • K ∩ K ≠ ∅}` finite for every compact `K`) and cocompact (some compact `K` has translates covering `X`) |
| `IsVirtuallyAbelian G` | `G` contains a finite-index subgroup that is abelian |
| `IsAmenableGroup G` | Existence of a positive normalized complex-linear left-invariant mean on bounded complex-valued functions on `G` (equivalent to the real-valued formulation) |
| `AdamsBallmannCaprace Γ X hact` | Cited external input (Adams–Ballmann 1998, Cor. B; Caprace 2009, Cor. 1.3): every amenable subgroup of `Γ` is virtually abelian |
| `SatisfiesNontrivialLaw H` | There exist `k : ℕ` and a nontrivial word `w : FreeGroup (Fin k)` that vanishes under every homomorphism `FreeGroup (Fin k) →* H` |
| `FinSuppProb G`, `walkExpectedDist` | Finitely supported probability measure on `G` and expected displacement `𝔼[d(o, w_n • o)]` of its `n`-step random walk |
| `GeodesicRay o`, `titsAngle` | Unit-speed geodesic rays from `o` (visual boundary `∂X`) and their Tits angle `∠_T(ξ, η) = sup_{t > 0} ∠̃_o(ξ(t), η(t)) ∈ [0, π]`, where `∠̃_o(ξ(t), η(t)) = 2 arcsin(d(ξ(t), η(t)) / (2t))` is the Euclidean comparison angle |
| `HasFullLimitSet G o` | Every visual boundary ray is the limit in the cone topology of a sequence `g_n • o` with `g_n ∈ G` |
| `IsKleinerLeebThickAtlas dZ W A` | Kleiner–Leeb §3.2 thick spherical building atlas: dimension `d ≥ 1`, finite reflection group `W` without nonzero fixed vectors, nonempty family `A` of isometric charts `S^{d-1} → Z` that is `W`-invariant, every pair of points lies in a common apartment, chart overlaps are spherically convex with transitions in `W`, thickness at every panel (at least 3 chambers per panel, or at least 3 points when `d = 1`), and ambient triangle inequality on `dZ` |
| `IsThickSphericalBuilding Z dZ` | Existence of `(d, W, A)` forming a Kleiner–Leeb thick atlas on `(Z, dZ)` |
| `SphericalBuildingWeylTheory Z dZ` | Cited classical building theory bridging a Kleiner–Leeb thick atlas to its Coxeter system, fundamental chamber geometry, type map `θ`, Weyl-distance axioms `(WD1)–(WD3)`, thickness, panel/face/opposition correspondence, apartment antipode distance formula (with triangle inequality), and isometry rigidity |
| `FixesBoundaryPoint G o` | There exists a ray `ξ : GeodesicRay o` fixed by every `g ∈ G` (up to bounded distance) |
| `ContainsFreeSubgroup2 G` | Existence of an injective homomorphism `FreeGroup (Fin 2) →* G` |

## The compared statements

| Paper (version 1) | Lean declaration | External inputs |
| --- | --- | --- |
| Proposition 6.1 | `WeakTitsCAT0.proposition_6_1` | None |
| Theorem 1.3 | `WeakTitsCAT0.theorem_1_3` | `AdamsBallmannCaprace` |
| Theorem 1.5 | `WeakTitsCAT0.theorem_1_5` | `SphericalBuildingWeylTheory` |

## How the proof is organized

| Step | Main result | File in `WeakTitsCAT0/` |
| --- | --- | --- |
| Shared definitions | CAT(0), geometric action, random walks, visual boundary, Kleiner–Leeb thick atlas, external input predicates | `Defs.lean` |
| Consistency witnesses | `Multiplicative ℤ` on `ℝ` and 3-ray metric tripod `Tripod3` witnesses | `NonVacuity.lean` |
| Deterministic broken geodesics | Explicit CAT(0) CN-inequality recursion for broken geodesics without ultralimits | `Proofs/BrokenGeodesic.lean` |
| Drift concentration & Prop. 6.1 | Block averaging, Chebyshev concentration, word bookkeeping, and proof of Proposition 6.1 | `Proofs/DriftConcentration.lean` |
| Contracting convolution | Self-contained proof of `ℓ²` convolution contraction and exponential return-probability decay for non-amenable groups | `Proofs/ContractingSum.lean` |
| Exponential volume & Thm. 1.3 | Packing volume bound, positive drift via contracting sum, many-variable to 2-variable law reduction, and proof of Theorem 1.3 | `Proofs/VolumeAndLaw.lean` |
| Weyl-distance building theory | Proof of `(B1)`, `(B2)`, `(B3)` descent half, Exchange Condition, AB08 §2.3 parabolic cosets, Tits 1974 Prop. 3.30 (common opposite for any pair of chambers), and `(B5)` gate projections from `(WD1)–(WD3)` + thickness | `Proofs/WeylBuilding.lean` |
| Visual boundary & Lemma 3.2 | CAT(0) segment uniqueness, cone topology, compactness and first-countability of `∂X`, Tits angle lower semicontinuity, and Lemma 3.2 (`π`-convergence on a proper CAT(0) space without proper discontinuity or discreteness of the action) | `Proofs/VisualBoundary.lean` |
| Building topology & Lemmas 3.1, 3.3 | Ping-pong lemma, spherical barycenter fixed point, finite-index type-preserving subgroup `G₀`, Lemma 3.1 (1), (2) [compactness, Hausdorffness, first-countability, and evaluation continuity; metrizability and general `t`-independence not separately formalized], (3)–(4), and Lemma 3.3 (1)–(2) | `Proofs/BuildingTopology.lean` |
| Minimal set & Thm. 1.5 | Lemma 3.4, Proposition 3.5 (Steps 1–5), Lemma 3.6, and ping-pong assembly proving Theorem 1.5 | `Proofs/BuildingTitsAlt.lean` |
| Public statements | Re-exports `proposition_6_1`, `theorem_1_3`, `theorem_1_5` matching `RegistryChallenge.lean` | `Paper/Statements.lean` |

## Where the Lean proof differs from the paper

1. **Proposition 6.1 without ultralimits.** The paper passes to an asymptotic cone (ultralimit) to show that a broken geodesic with small turning errors has positive linear end-to-end distance. The Lean proof (`Proofs/BrokenGeodesic.lean`) proves this directly and quantitatively from the CAT(0) midpoint CN inequality via the finite recursion `a_{j+1}^2 ≥ 2 a_j^2 - a_{j-1}^2 + 2 ℓ^2 - err`.
2. **Theorem 1.3 without Kesten's theorem or Kingman's subadditive ergodic theorem.** Instead of taking Kesten's theorem and Kingman's theorem as external assumptions, `Proofs/ContractingSum.lean` (adapting the Apache-2.0 contracting-average core from [`openai/math`](https://github.com/openai/math), see `NOTICE`) proves directly from non-amenability that a finitely supported symmetric convolution operator contracts on `ℓ²` (`exists_contracting_sum` and `exists_symmetric_walk_kesten`), and `Proofs/DriftConcentration.lean` uses elementary block averaging, `Subadditive.tendsto_lim`, and Chebyshev concentration in place of Kingman's theorem.
3. **Weyl-distance consequences proved from `(WD1)–(WD3)` and thickness.** While `SphericalBuildingWeylTheory` supplies the Coxeter system, type map, `(WD1)–(WD3)`, thickness, ascent rule, panel/face/opposition correspondence, apartment antipode distance formula, and isometry rigidity, `Proofs/WeylBuilding.lean` proves `(B1)`, `(B2)`, the thickness descent half of `(B3)`, common opposites for any pair of chambers (Tits 1974, Proposition 3.30), parabolic residue gate projections `(B5)`, and parabolic coset decompositions (`Abramenko–Brown 2008`, §2.3) directly in Lean from `(WD1)–(WD3)` and thickness.

None of these alternate proof routes weakens any statement of the theorems.

## Verification and independent checkers

All proofs build cleanly in Lean `v4.35.0` with Mathlib `v4.35.0` as the sole external dependency, zero `sorry` in the library or solution, no custom axioms, and zero compiler warnings. The package has been checked with:

- **Lean 4 (`v4.35.0`):** full `lake build WeakTitsCAT0 RegistrySolution` and `lake env lean PrintAxioms.lean`.
- **Comparator (`lake comparator` and `lake comparator --paranoid`):** confirms that `RegistrySolution` proves the exact types declared in `RegistryChallenge.lean` using only the permitted standard axioms, and replays the exported proof terms through `leanchecker-paranoid`, `lean4lean`, bundled `nanoda`, `con-leche`, and `con-ron`.
- **Standalone `nanoda` (`0.4.32`):** independent Rust kernel replay of the Comparator export for all three compared theorems.

## What is not here

- **Theorem 1.4** (non-discrete boundary alternative) extends the rank rigidity proofs of Cavallucci, Lytchak, and Stadler (`[CLS26a, CLS26b]`, December 2026) to non-discrete actions by modifying their internal arguments; it is not formalized and is not assumed as an input.
- **Theorem 1.1** (weak Tits alternative for CAT(0) groups) and **Theorem 1.2** (cocompact isometry groups) depend on Theorem 1.4 and therefore remain unformalized.
- The short remark following Theorem 1.3 deducing finiteness of torsion subgroups from Bridson–Haefliger Corollary II.2.8 and Theorem II.7.8.
- The expository remarks, examples, and introduction discussion of the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

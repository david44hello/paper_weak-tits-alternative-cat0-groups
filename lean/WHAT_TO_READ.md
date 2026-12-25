# What to read

This guide explains what the Lean files prove about version 1 of *The weak Tits alternative for CAT(0) groups* and where to look.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The short version

1. The four compared statements that rest on no open step of this paper's own proof (`proposition_6_1`, `theorem_1_3`, `theorem_1_5`, `theorem_1_1_irreducible`) stand in `RegistryChallenge.lean`, after all definitions that they use, with open proofs. The library proves them under the exact same names in `WeakTitsCAT0/Paper/Statements.lean` and `WeakTitsCAT0/Paper/Stage2Statements.lean`, re-exported by `RegistrySolution.lean`. Theorems 1.4, 1.1, and 1.2 remain proved in `WeakTitsCAT0/Paper/Stage2Statements.lean` (zero `sorry`, standard axioms only) given `CLS26NonDiscreteCore`, and are openly left outside the comparison in `RegistryChallenge.lean` and `comparator.json`. To trust the compared statements, read `RegistryChallenge.lean`; Lean and `lake comparator` check the rest.
2. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps every numbered main theorem of the paper and each formalized supporting lemma or proposition to its Lean declaration and scope status.
3. `WeakTitsCAT0.proposition_6_1` is proved with no external results assumed. `WeakTitsCAT0.theorem_1_3` takes one cited external hypothesis (`AdamsBallmannCaprace`). `WeakTitsCAT0.theorem_1_5` takes one cited external hypothesis (`SphericalBuildingWeylTheory`). `WeakTitsCAT0.theorem_1_1_irreducible` (the irreducible minimal specialization of Theorem 1.1) takes only cited external hypotheses (`BoundaryPublishedInputs`, `Section4PublishedInputs`, `CLS26bTheorem1Discrete X o`, `SphericalBuildingWeylTheory`) and zero Section 2.4 non-discrete adaptations. `WeakTitsCAT0.theorem_1_4`, `WeakTitsCAT0.theorem_1_1`, and `WeakTitsCAT0.theorem_1_2` take cited external hypotheses together with `CLS26NonDiscreteCore` (three Section 2.4 steps of this paper's own proof adapting `[CLS26a, CLS26b]`, passed as an explicit theorem parameter; no custom Lean axioms).
4. `WeakTitsCAT0/NonVacuity.lean` and `WeakTitsCAT0/Stage2NonVacuity.lean` prove concrete witnesses showing that selected defined predicates are non-vacuous and distinguish positive from negative examples (`Multiplicative ℤ` on `ℝ`, `Tripod3`, `ℝ²` spherical join and transverse projection `ℝ² → ℝ`, and `⊥ ≤ Is(ℝ)` amenable closure).

## The words of the statements

| Word | Meaning |
| --- | --- |
| `IsCAT0 X` | Geodesic metric space satisfying full two-parameter Euclidean triangle comparison (equivalent to the Bruhat–Tits midpoint CN inequality) |
| `IsGeometricAction Γ X` | Isometric action of `Γ` on a CAT(0) space `X` that is properly discontinuous (`{g : g • K ∩ K ≠ ∅}` finite for every compact `K`) and cocompact (some compact `K` has translates covering `X`) |
| `IsCocompactAction G X` | Isometric action of `G` on `X` with a compact fundamental set `K` (`G • K = X`), without assuming discreteness or closedness |
| `IsMinimalAction G X` | `X` has no proper nonempty closed geodesically convex `G`-invariant subset |
| `IsIrreducibleMetric X` | `X` does not split as an `ℓ²` metric product `Y₁ × Y₂` of two nontrivial metric spaces |
| `IsBoundaryMinimal X o` | No proper nonempty closed geodesically convex subset of `X` has the full visual boundary `∂X` |
| `IsRankOneIsometry X g` | `g` translates a complete unit-speed geodesic line that bounds no isometrically embedded Euclidean half-plane `ℝ × ℝ≥0` |
| `IsVirtuallyAbelian G` | `G` contains a finite-index subgroup that is abelian |
| `IsAmenableGroup G` | Existence of a positive normalized complex-linear left-invariant mean on bounded complex-valued functions on `G` (discrete topology) |
| `HasAmenableClosure G` | The closure of `G ≤ Is(X)` in the compact-open topology on `Is(X)` is an amenable topological group (`IsTopologicalGroup` + left-invariant mean on `C_b`) |
| `AdamsBallmannCaprace Γ X hact` | Cited literature input (Adams–Ballmann 1998, Cor. B; Caprace 2009, Cor. 1.3): every amenable subgroup of `Γ` is virtually abelian |
| `SatisfiesNontrivialLaw H` | There exist `k : ℕ` and a nontrivial word `w : FreeGroup (Fin k)` that vanishes under every homomorphism `FreeGroup (Fin k) →* H` |
| `FinSuppProb G`, `walkExpectedDist` | Finitely supported probability measure on `G` and expected displacement `𝔼[d(o, w_n • o)]` of its `n`-step random walk |
| `GeodesicRay o`, `titsAngle` | Unit-speed geodesic rays from `o` (visual boundary `∂X`) and their Tits angle `∠_T(ξ, η) = sup_{t > 0} ∠̃_o(ξ(t), η(t)) ∈ [0, π]` |
| `HasFullLimitSet G o` | Every visual boundary ray is the limit in the cone topology of a sequence `g_n • o` with `g_n ∈ G` |
| `FixesBoundaryPoint G o` | There exists a ray `ξ : GeodesicRay o` fixed by every `g ∈ G` (up to bounded distance) |
| `ContainsFreeSubgroup2 G` | Existence of an injective homomorphism `FreeGroup (Fin 2) →* G` |
| `IsNontrivialSphericalJoin Z dZ` | `(Z, dZ)` is the spherical join `A * B` of two nonempty subsets with the exact spherical cosine distance formula (relative to the supplied angular metric `dZ`, applied here to `titsAngle`) |
| `IsKleinerLeebThickAtlas dZ W A` | Kleiner–Leeb §3.2 thick spherical building atlas with ambient triangle inequality |
| `IsThickSphericalBuilding Z dZ`, `IsThickIrreducibleSphericalBuilding Z dZ` | Existence of a Kleiner–Leeb thick atlas (and, for irreducible buildings of dimension `≥ 1`, `2 ≤ d` and irreducible reflection group `W`) |
| `SphericalBuildingWeylTheory Z dZ` | Cited classical building theory bridging a Kleiner–Leeb thick atlas to its Coxeter system, fundamental chamber geometry, type map `θ`, `(WD1)–(WD3)`, thickness, panel/face/opposition correspondence, apartment antipode formula, and isometry rigidity |
| `BoundaryPublishedInputs` | Cited literature inputs for §2.1–2.3: closing lemma (`[Bal95, Lem. III.3.2]` / `[Lin18, Lem. 3.7]`, supplying Lemma 2.2), boundary-minimality (`[CM09, Prop. 1.5]` / `[Kle99, Thm. C]`), Ricks's circumradius bound (`[Ric20, Thm. 8]`), and rank-one line from no `π/2`-midpoint (`[BH99, Prop. II.9.21]`) |
| `Section4PublishedInputs` | Cited literature inputs for §4: canonical product splitting (`[Kle99, Thm. C]` / `[CM09, Prop. 1.5, Thm. 1.9]`), factor fixed-point exclusion (`[CM13, Thm. M]`), rank-one north-south dynamics (`[Bal95, Lem. III.3.3]`), antipode existence (`[CM15, Lem. 2.16]`), minimal convex core splitting (`[CM09, Prop. 3.6]`), and Bieberbach's theorem (with finite-kernel extension) |
| `TransverseSpaceInputs X` | Cited literature inputs for §5 (`[CM13, Prop. 3.3, Thm. F]`), local to a nonempty proper CAT(0) root space `X` with cocompact isometry group (supplied by `hcat` and `hcoc` in `theorem_1_2`): depth bound, existence/preservation of CAT(0) and cocompactness along refining sequences `RefiningSequence X k H Y act` of isometric transverse spaces `Y_ξ`, and amenability of closures of flat-preserving cocompact subgroups |
| `CLS26bTheorem1Discrete X o` | Principal boundary-alternative implication of the printed discrete rank-rigidity preprint `[CLS26b, Theorem 1]` (`arXiv:2612.35211v1`, §1) |
| `CLS26NonDiscreteCore` | Three Section 2.4 steps of this paper's own proof (`prop_2_5_antipodal`, `prop_2_6_minimal`, and `prop_2_8_symmetric` — the geometric version of Proposition 2.8 combined with the final dimension `≥ 1` and `[CM15, Lem. 3.2]` thickness/irreducibility upgrade) adapting internal arguments of `[CLS26a]` (`arXiv:2612.31289v1`) and `[CLS26b]` (`arXiv:2612.35211v1`) |

## The compared statements (and library-only main theorems)

| Paper (version 1) | Lean declaration | Compared | Theorem inputs |
| --- | --- | --- | --- |
| Proposition 6.1 | `WeakTitsCAT0.proposition_6_1` | yes | None |
| Theorem 1.3 | `WeakTitsCAT0.theorem_1_3` | yes | `AdamsBallmannCaprace` |
| Theorem 1.5 | `WeakTitsCAT0.theorem_1_5` | yes | `SphericalBuildingWeylTheory` |
| Theorem 1.1 (irreducible minimal) | `WeakTitsCAT0.theorem_1_1_irreducible` | yes | `BoundaryPublishedInputs`, `Section4PublishedInputs`, `CLS26bTheorem1Discrete`, `SphericalBuildingWeylTheory` |
| Theorem 1.4 | `WeakTitsCAT0.theorem_1_4` | no (library only) | `BoundaryPublishedInputs`, `CLS26NonDiscreteCore` |
| Theorem 1.1 | `WeakTitsCAT0.theorem_1_1` | no (library only) | `BoundaryPublishedInputs`, `Section4PublishedInputs`, `CLS26NonDiscreteCore`, `SphericalBuildingWeylTheory` |
| Theorem 1.2 | `WeakTitsCAT0.theorem_1_2` | no (library only) | `BoundaryPublishedInputs`, `Section4PublishedInputs`, `TransverseSpaceInputs`, `CLS26NonDiscreteCore`, `SphericalBuildingWeylTheory` |

## How the proof is organized

| Step | Main result | File in `WeakTitsCAT0/` |
| --- | --- | --- |
| Shared definitions (§§1–6) | All definitions appearing in the compared and library statements: CAT(0), geometric/cocompact/minimal actions, irreducibility, rank-one lines, random walks, visual boundary, spherical joins, Kleiner–Leeb thick atlas, compact-open topological amenability, transverse spaces & `RefiningSequence`, and all cited external and §2.4 input structures (`Stage2Defs.lean` re-exports `Defs.lean`) | `Defs.lean`, `Stage2Defs.lean` |
| Consistency & predicate witnesses | `Multiplicative ℤ` on `ℝ`, `Tripod3`, `ℝ²` spherical join and transverse projection `ℝ² → ℝ`, `⊥ ≤ Is(ℝ)` amenable closure | `NonVacuity.lean`, `Stage2NonVacuity.lean` |
| Deterministic broken geodesics | Explicit CAT(0) CN-inequality recursion for broken geodesics without ultralimits | `Proofs/BrokenGeodesic.lean` |
| Drift concentration & Prop. 6.1 | Block averaging, Chebyshev concentration, word bookkeeping, and proof of Proposition 6.1 | `Proofs/DriftConcentration.lean` |
| Contracting convolution | Self-contained proof of `ℓ²` convolution contraction and exponential return-probability decay for non-amenable groups | `Proofs/ContractingSum.lean` |
| Exponential volume & Thm. 1.3 | Packing volume bound, positive drift via contracting sum, many-variable to 2-variable law reduction, and proof of Theorem 1.3 | `Proofs/VolumeAndLaw.lean` |
| Weyl-distance building theory | Proof of `(B1)`, `(B2)`, `(B3)` descent half, Exchange Condition, AB08 §2.3 parabolic cosets, Tits 1974 Prop. 3.30, and `(B5)` gate projections | `Proofs/WeylBuilding.lean` |
| Visual boundary & Lemma 3.2 | CAT(0) segment uniqueness, cone topology, compactness and first-countability of `∂X`, Tits angle lower semicontinuity, and Lemma 3.2 | `Proofs/VisualBoundary.lean` |
| Building topology & Lemmas 3.1, 3.3 | Ping-pong lemma, spherical barycenter fixed point, finite-index type-preserving subgroup `G₀`, Lemmas 3.1 and 3.3 | `Proofs/BuildingTopology.lean` |
| Minimal set & Thm. 1.5 | Lemma 3.4, Proposition 3.5 (Steps 1–5), Lemma 3.6, and ping-pong assembly proving Theorem 1.5 | `Proofs/BuildingTitsAlt.lean` |
| Local half-plane transfer | Direct proof that any flat half-plane bounded by a line in a full-boundary closed convex subset lies inside that subset | `Proofs/ParallelHalfPlane.lean` |
| Boundary alternative (§2) | Dual-set properties, sequential pointwise `π`-convergence and radius consequence, Lemma 2.3 reductions, product-boundary irreducibility, Proposition 2.4 (`TitsDiameterLeThreePiHalves` and `ConnectedSpace` via AM-GM bisection), non-Euclideanity, and Theorem 1.4 assembly | `Proofs/BoundaryAltCore.lean` |
| Minimal core & splitting (Lemma 4.1) | Bounded CAT(0) circumcenter, cocompact full limit set, and one-factor canonical splitting reduction with finite-index fixed-point transfers | `Proofs/SplittingReduction.lean` |
| Rank-one ping-pong (Lemma 4.2) | Reduced-word injectivity, Neumann coset cover avoidance, and free subgroup `F₂` from the external north-south dynamics input | `Proofs/RankOnePingPong.lean` |
| Join splitting (Lemma 4.3) | CAT(0) Busemann functions, horoball intersection, 1-Lipschitz nearest-point estimate, and the nontrivial metric reducibility consequence (`¬ IsIrreducibleMetric Y`) | `Proofs/JoinSplitting.lean` |
| Main theorems (§§4–5) | Compact-open topological group `Is(X)`, finite-index closure amenability, Proposition 4.4, Theorem 1.1, `theorem_1_1_irreducible`, Proposition 5.1, and Theorem 1.2 | `Proofs/MainTheorems.lean` |
| Public statements | Exports the four compared declarations matching `RegistryChallenge.lean` (`proposition_6_1`, `theorem_1_3`, `theorem_1_5`, `theorem_1_1_irreducible`) and the three library-only theorems (`theorem_1_4`, `theorem_1_1`, `theorem_1_2`) | `Paper/Statements.lean`, `Paper/Stage2Statements.lean` |

## Where the Lean proof differs from the paper

1. **Proposition 6.1 without ultralimits.** `Proofs/BrokenGeodesic.lean` proves linear end-to-end growth directly from the CAT(0) midpoint CN inequality via a finite recursion, avoiding asymptotic cones.
2. **Theorem 1.3 without Kesten's theorem or Kingman's theorem.** `Proofs/ContractingSum.lean` (adapting the Apache-2.0 contracting-average core from [`openai/math`](https://github.com/openai/math), see `NOTICE`) proves `ℓ²` convolution contraction directly from non-amenability, and `Proofs/DriftConcentration.lean` uses elementary block averaging and Chebyshev concentration in place of Kingman's theorem.
3. **Half-plane transfer proved locally.** Instead of invoking `[CM15, Lemma 2.8]` for the parallel-set splitting in Lemma 2.3, `Proofs/ParallelHalfPlane.lean` proves directly by CAT(0) triangle comparison and closedness that the entire flat half-plane lies inside the full-boundary closed convex core.
4. **Connectedness in Proposition 2.4 via exact AM-GM bisection.** `Proofs/BoundaryAltCore.lean` proves `ConnectedSpace (GeodesicRay o)` directly from an elementary AM-GM angle-halving estimate on CAT(0) midpoints without constructing the full Tits path-metric topology on `∂_T X`.
5. **Irreducible minimal specialization of Theorem 1.1.** `theorem_1_1_irreducible` invokes the printed discrete `[CLS26b, Theorem 1]` directly (bypassing `CLS26NonDiscreteCore`), deriving the finite-index boundary fixed-point exclusion internally from `cm13_no_factor_fixed_point` in the `m = 0, k = 1` case.

## Verification and independent checkers

All proofs build cleanly in Lean `v4.35.0` with Mathlib `v4.35.0` as the sole external dependency, zero `sorry` in the library or solution, no custom axioms, and zero compiler warnings. The package is verified with:

- **Lean 4 (`v4.35.0`):** full `lake build WeakTitsCAT0 RegistrySolution` and `lake env lean PrintAxioms.lean`.
- **Comparator (`lake comparator`):** confirms that `RegistrySolution` proves the exact types declared in `RegistryChallenge.lean` using only the three permitted standard axioms.
- **Standalone `nanoda` (`0.4.32`):** independent Rust kernel replay of the Comparator export for all four compared theorems (and the full library).

## What is not here

- The three Section 2.4 adaptations packaged in `CLS26NonDiscreteCore` (`prop_2_5_antipodal`, `prop_2_6_minimal`, `prop_2_8_symmetric`), whose underlying `[CLS26a, CLS26b]` machinery is absent from Mathlib; they are passed explicitly as theorem parameters to `theorem_1_4`, `theorem_1_1`, and `theorem_1_2` (and are not used by `proposition_6_1`, `theorem_1_3`, `theorem_1_5`, or `theorem_1_1_irreducible`).
- The six cited external mathematical input packages (`AdamsBallmannCaprace`, `SphericalBuildingWeylTheory`, `BoundaryPublishedInputs`, `Section4PublishedInputs`, `TransverseSpaceInputs`, `CLS26bTheorem1Discrete`).
- The standalone same-closure / limit-operator semigroup formulation of Lemma 2.1(1), standalone topological density of the countable subgroup in Lemma 2.3, the standalone geometric dimension bound `n ≥ 2` in Proposition 2.4, the metrizability and general `t`-independence sub-claims of Lemma 3.1(2), the simultaneous all-factor identification in Lemma 4.1, the prescribed factor-boundary identification in Lemma 4.3, Corollary 4.5, and the short remark after Theorem 1.3 on finiteness of torsion subgroups (Bridson–Haefliger Corollary II.2.8 and Theorem II.7.8).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.

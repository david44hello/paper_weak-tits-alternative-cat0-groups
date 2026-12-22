# The weak Tits alternative for CAT(0) groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/TNMLC.MDGSW](https://mathpreprints.org/TNMLC.MDGSW)
**Zenodo (v1):** [https://doi.org/10.5281/zenodo.25537970](https://doi.org/10.5281/zenodo.25537970) (all versions: [https://doi.org/10.5281/zenodo.25537969](https://doi.org/10.5281/zenodo.25537969))
**GitHub (v1):** [https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/v1](https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/v1)

## Abstract

It is a well-known open problem whether CAT(0) groups satisfy the Tits alternative. We solve it for the group itself: every group acting properly discontinuously and cocompactly by isometries on a proper CAT(0) space is virtually abelian or contains a nonabelian free subgroup. Whether all of its subgroups satisfy the same alternative remains open. The theorem was known, among other cases, for Hadamard manifolds, for cube complexes, for type-preserving actions on buildings by Karpinski, Osajda and Przytycki, and, by an argument of Caprace in their paper, for products of spaces with rank rigidity. We treat all proper CAT(0) spaces, geodesically complete or not. More generally, we show that a group of isometries acting cocompactly on a proper CAT(0) space, discrete or not, contains a nonabelian free subgroup or has amenable closure in the isometry group. The proofs rest on the rank rigidity theorems of Cavallucci, Lytchak and Stadler, whose alternative for the Tits boundary we extend to actions that are not discrete, and on a free subgroup theorem for spaces whose Tits boundary is a thick spherical building. For arbitrary subgroups of CAT(0) groups we show that a subgroup satisfying a nontrivial group law is virtually abelian.

## Contents

- `paper/weak_tits_alternative_cat0_groups_v1.pdf`: compiled PDF (`18` pages, v1).
- `paper/weak_tits_alternative_cat0_groups.tex`: standalone LaTeX source (self-contained bibliography, no external figures).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps) committed immediately upon publication.
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode weak_tits_alternative_cat0_groups.tex
pdflatex -interaction=nonstopmode weak_tits_alternative_cat0_groups.tex
pdflatex -interaction=nonstopmode weak_tits_alternative_cat0_groups.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 18:01:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981203** (`2026-12-22 18:05:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

All rights reserved. Copyright (C) 2026 Dave Goel.

# The weak Tits alternative for CAT(0) groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/TNMLC.MDGSW  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679258  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25537969

## Abstract

It is a well-known open problem whether CAT(0) groups satisfy the Tits alternative. We solve it for the group itself: every group acting properly discontinuously and cocompactly by isometries on a proper CAT(0) space is virtually abelian or contains a nonabelian free subgroup. Whether all of its subgroups satisfy the same alternative remains open. The theorem was known, among other cases, for Hadamard manifolds, for cube complexes, for type-preserving actions on buildings by Karpinski, Osajda and Przytycki, and, by an argument of Caprace in their paper, for products of spaces with rank rigidity. We treat all proper CAT(0) spaces, geodesically complete or not. More generally, we show that a group of isometries acting cocompactly on a proper CAT(0) space, discrete or not, contains a nonabelian free subgroup or has amenable closure in the isometry group. The proofs rest on the rank rigidity theorems of Cavallucci, Lytchak and Stadler, whose alternative for the Tits boundary we extend to actions that are not discrete, and on a free subgroup theorem for spaces whose Tits boundary is a thick spherical building. For arbitrary subgroups of CAT(0) groups we show that a subgroup satisfying a nontrivial group law is virtually abelian.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/main/lean

## Contents

- `paper/weak_tits_alternative_cat0_groups_v2.pdf`: the paper (v2, 18 pages).
- `paper/weak_tits_alternative_cat0_groups_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 18:01:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981203** (`2026-12-22 18:05:54 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:20:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981815** (`2026-12-27 08:49:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

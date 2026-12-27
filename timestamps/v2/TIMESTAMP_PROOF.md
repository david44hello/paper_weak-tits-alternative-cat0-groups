# Cryptographic Timestamp Proof — paper_weak-tits-alternative-cat0-groups (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weak-tits-alternative-cat0-groups (v2)`
- **Proof Package Generated:** `2026-12-27 08:20:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `85ce1f0cf222baca7809d26d57988733c05c36433fa93e3a53ff0a349b5de7fa`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 08:20:22 UTC** (signed by DigiCert, serial `0x66B612C0B4C35AC85B83A026E69BDB37`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 08:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weak_tits_alternative_cat0_groups_v2.pdf` | 522,134 | `c0543047da2ce367bd1a3eadbb8cbf1c7a33a36a8d6778b3c040ece0f8db34d6` |
| `weak_tits_alternative_cat0_groups_v2.tex` | 80,844 | `593867cfa91ddc66b0ecd22cc6049c7c9b491f3c963f47bf170c366292ad291e` |
| `weak_tits_alternative_cat0_groups_v2_source.zip` | 25,458 | `8dd280ae9c5ec741f31ba39b243f88310a78008ee8cd3452fa67b9bf39f53b30` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `85ce1f0cf222baca7809d26d57988733c05c36433fa93e3a53ff0a349b5de7fa`) at **`2026-12-27 08:20:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weak_tits_alternative_cat0_groups_v2.pdf.tsr` certifies `weak_tits_alternative_cat0_groups_v2.pdf` (SHA-256 `c0543047da2ce367bd1a3eadbb8cbf1c7a33a36a8d6778b3c040ece0f8db34d6`) at **`2026-12-27 08:20:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `85ce1f0cf222baca7809d26d57988733c05c36433fa93e3a53ff0a349b5de7fa`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weak_tits_alternative_cat0_groups_v2.pdf.ots` certifies `weak_tits_alternative_cat0_groups_v2.pdf` (SHA-256 `c0543047da2ce367bd1a3eadbb8cbf1c7a33a36a8d6778b3c040ece0f8db34d6`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679258
- **GitHub:** https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679258`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_weak-tits-alternative-cat0-groups (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weak_tits_alternative_cat0_groups_v2.pdf` and `weak_tits_alternative_cat0_groups_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

# Cryptographic Timestamp Proof — paper_weak-tits-alternative-cat0-groups (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_weak-tits-alternative-cat0-groups (v1)`
- **Proof Package Generated:** `2026-12-22 18:01:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d516ea90651baf98926383373dfc96e23e9d24046858f5863920814538b0372e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 18:01:14 UTC** (signed by DigiCert, serial `0x7E8CCE2ABBA4EF99DC9CF1C3AED3C72F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 18:01 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `weak_tits_alternative_cat0_groups_v1.pdf` | 521,667 | `fe1aedac3758e59f9b4a057c88f47c7d80056db6aa3b6e76863950696e6ba41f` |
| `weak_tits_alternative_cat0_groups.tex` | 80,409 | `18daaa58c136cd30431b09aee46a390d7d44888eb2e478f9a77a1c1c5ce69a25` |
| `weak_tits_alternative_cat0_groups_v1_source.zip` | 25,333 | `e31f4522252189dee906dcfa34e9c0bfaf2984f9775bd0ff048b86618cbde0d9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d516ea90651baf98926383373dfc96e23e9d24046858f5863920814538b0372e`) at **`2026-12-22 18:01:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `weak_tits_alternative_cat0_groups_v1.pdf.tsr` certifies `weak_tits_alternative_cat0_groups_v1.pdf` (SHA-256 `fe1aedac3758e59f9b4a057c88f47c7d80056db6aa3b6e76863950696e6ba41f`) at **`2026-12-22 18:01:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d516ea90651baf98926383373dfc96e23e9d24046858f5863920814538b0372e`) — **Pending Bitcoin confirmation — submitted 2026-12-22 18:01 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `weak_tits_alternative_cat0_groups_v1.pdf.ots` certifies `weak_tits_alternative_cat0_groups_v1.pdf` (SHA-256 `fe1aedac3758e59f9b4a057c88f47c7d80056db6aa3b6e76863950696e6ba41f`) — **Pending Bitcoin confirmation — submitted 2026-12-22 18:01 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25537970
- **GitHub:** https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25537970`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_weak-tits-alternative-cat0-groups`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_weak-tits-alternative-cat0-groups (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `weak_tits_alternative_cat0_groups_v1.pdf` and `weak_tits_alternative_cat0_groups_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

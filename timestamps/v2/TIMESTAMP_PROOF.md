# Cryptographic Timestamp Proof — paper_bruck-left-reversibility-radon-nikodym (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bruck-left-reversibility-radon-nikodym (v2)`
- **Proof Package Generated:** `2026-12-23 01:45:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8b725e5d41b99610892af9725fc7ba47883072bdf4f3852a5736e1dbc4f1684b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:45:27 UTC** (signed by DigiCert, serial `0xC953AEDAE1C55115B75D48109B608414`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981260 at 2026-12-23 02:16:05 UTC** (block hash `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bruck_left_reversibility_v2.pdf` | 905,277 | `c2d7c8b6104548a10be90994fb80d0b49503070f4d0268a5c048bacb4997c5d0` |
| `bruck_left_reversibility_v2_source.zip` | 138,225 | `69719477451ae7d2fbfed471ae640a3f859476a22e4b38e90e754d74686cd8e9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8b725e5d41b99610892af9725fc7ba47883072bdf4f3852a5736e1dbc4f1684b`) at **`2026-12-23 01:45:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bruck_left_reversibility_v2.pdf.tsr` certifies `bruck_left_reversibility_v2.pdf` (SHA-256 `c2d7c8b6104548a10be90994fb80d0b49503070f4d0268a5c048bacb4997c5d0`) at **`2026-12-23 01:45:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8b725e5d41b99610892af9725fc7ba47883072bdf4f3852a5736e1dbc4f1684b`) — **Confirmed in Bitcoin block #981260 at `2026-12-23 02:16:05 UTC`** (block `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`).
- **OpenTimestamps (`.ots`):** `bruck_left_reversibility_v2.pdf.ots` certifies `bruck_left_reversibility_v2.pdf` (SHA-256 `c2d7c8b6104548a10be90994fb80d0b49503070f4d0268a5c048bacb4997c5d0`) — **Confirmed in Bitcoin block #981260 at `2026-12-23 02:16:05 UTC`** (block `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548482
- **GitHub:** https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548482`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bruck-left-reversibility-radon-nikodym (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bruck_left_reversibility_v2.pdf` and `bruck_left_reversibility_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

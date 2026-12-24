# Cryptographic Timestamp Proof — paper_bruck-left-reversibility-radon-nikodym (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_bruck-left-reversibility-radon-nikodym (v3)`
- **Proof Package Generated:** `2026-12-24 04:54:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `45f016bac6d92c185ac410be05f5d0f468755a0ab6d3622f3c5a56f3f51a3542`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:54:12 UTC** (signed by DigiCert, serial `0xFC6B27B6EBAFA20B4F540F31E8190514`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981394 at 2026-12-24 04:56:01 UTC** (block hash `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bruck_left_reversibility_v3.pdf` | 934,604 | `8d4bda048af5ebad5ca59b0afc28222899d03b39f22fab3c0eaa996cbfd3ba10` |
| `bruck_left_reversibility_v3.tex` | 155,004 | `8d89a528d6b0540a0840b1a15afe4e903c005f1591d51b974f523b8c6e40a853` |
| `bruck_left_reversibility_v3_source.zip` | 138,087 | `629f477740e3e28bc33a1d18827ec57d28106a096de7e1dbe7ef39e9ff2a7d39` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `45f016bac6d92c185ac410be05f5d0f468755a0ab6d3622f3c5a56f3f51a3542`) at **`2026-12-24 04:54:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bruck_left_reversibility_v3.pdf.tsr` certifies `bruck_left_reversibility_v3.pdf` (SHA-256 `8d4bda048af5ebad5ca59b0afc28222899d03b39f22fab3c0eaa996cbfd3ba10`) at **`2026-12-24 04:54:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `45f016bac6d92c185ac410be05f5d0f468755a0ab6d3622f3c5a56f3f51a3542`) — **Confirmed in Bitcoin block #981394 at `2026-12-24 04:56:01 UTC`** (block `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`).
- **OpenTimestamps (`.ots`):** `bruck_left_reversibility_v3.pdf.ots` certifies `bruck_left_reversibility_v3.pdf` (SHA-256 `8d4bda048af5ebad5ca59b0afc28222899d03b39f22fab3c0eaa996cbfd3ba10`) — **Confirmed in Bitcoin block #981394 at `2026-12-24 04:56:01 UTC`** (block `00000000000000000001f2cb93f06db41198bf63f5c566388cdc0786e625f829`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25565869
- **GitHub:** https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25565869`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_bruck-left-reversibility-radon-nikodym`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_bruck-left-reversibility-radon-nikodym (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bruck_left_reversibility_v3.pdf` and `bruck_left_reversibility_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

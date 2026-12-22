# Cryptographic Timestamp Proof — paper_goluskin-bottom-heat-loss-conjecture (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_goluskin-bottom-heat-loss-conjecture (v3)`
- **Proof Package Generated:** `2026-12-22 22:34:06 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `192efb3de36713df07c58153c9004a4ed49c16df1d0833ae8db96fbb1bdd4e37`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 22:34:00 UTC** (signed by DigiCert, serial `0x20CC851A4A368EEE8FD6BCA9BFC4AFE5`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 22:34 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goluskin_bottom_heat_loss_conjecture_v3.pdf` | 703,492 | `3a0c108289900bace6134876effad0fa1c3b5268aee806b9cb028dbf7fd629bd` |
| `source.zip` | 34,470 | `6f5262d819b9f33fccae7d28828d79f2a5d82631071c28804593fd69295a4072` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `192efb3de36713df07c58153c9004a4ed49c16df1d0833ae8db96fbb1bdd4e37`) at **`2026-12-22 22:34:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goluskin_bottom_heat_loss_conjecture_v3.pdf.tsr` certifies `goluskin_bottom_heat_loss_conjecture_v3.pdf` (SHA-256 `3a0c108289900bace6134876effad0fa1c3b5268aee806b9cb028dbf7fd629bd`) at **`2026-12-22 22:34:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `192efb3de36713df07c58153c9004a4ed49c16df1d0833ae8db96fbb1bdd4e37`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goluskin_bottom_heat_loss_conjecture_v3.pdf.ots` certifies `goluskin_bottom_heat_loss_conjecture_v3.pdf` (SHA-256 `3a0c108289900bace6134876effad0fa1c3b5268aee806b9cb028dbf7fd629bd`) — **Pending Bitcoin confirmation — submitted 2026-12-22 22:34 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25545665
- **GitHub:** https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25545665`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_goluskin-bottom-heat-loss-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goluskin_bottom_heat_loss_conjecture_v3.pdf` and `goluskin_bottom_heat_loss_conjecture_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

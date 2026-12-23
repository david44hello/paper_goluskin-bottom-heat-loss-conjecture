# Cryptographic Timestamp Proof — paper_goluskin-bottom-heat-loss-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_goluskin-bottom-heat-loss-conjecture (v4)`
- **Proof Package Generated:** `2026-12-23 02:38:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5138c5b187994feaecb36124bb7deb8dfc316da3a4546a0bd579da0a70bf910e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:38:14 UTC** (signed by DigiCert, serial `0x01F814A46FB557B904B8E0189B23A2DB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:38 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goluskin_bottom_heat_loss_conjecture_v4.pdf` | 703,609 | `4f3a401524f06d7b5f9f97bb7db1d3928e3f758b51cef3f37674d17c342ab69d` |
| `goluskin_bottom_heat_loss_conjecture_v4.tex` | 109,389 | `cd587da1e837ae41f147884a98087717d6eb999027c48f90a6b05efc17bee9a6` |
| `source.zip` | 34,498 | `8e8defd361c4a75eef0d0d1f16c07305e12ff708df9a136b31136345ea614eaa` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5138c5b187994feaecb36124bb7deb8dfc316da3a4546a0bd579da0a70bf910e`) at **`2026-12-23 02:38:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goluskin_bottom_heat_loss_conjecture_v4.pdf.tsr` certifies `goluskin_bottom_heat_loss_conjecture_v4.pdf` (SHA-256 `4f3a401524f06d7b5f9f97bb7db1d3928e3f758b51cef3f37674d17c342ab69d`) at **`2026-12-23 02:38:14 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5138c5b187994feaecb36124bb7deb8dfc316da3a4546a0bd579da0a70bf910e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goluskin_bottom_heat_loss_conjecture_v4.pdf.ots` certifies `goluskin_bottom_heat_loss_conjecture_v4.pdf` (SHA-256 `4f3a401524f06d7b5f9f97bb7db1d3928e3f758b51cef3f37674d17c342ab69d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:38 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548848
- **GitHub:** https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548848`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_goluskin-bottom-heat-loss-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_goluskin-bottom-heat-loss-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goluskin_bottom_heat_loss_conjecture_v4.pdf` and `goluskin_bottom_heat_loss_conjecture_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```

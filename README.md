# SHRINCS Scheme

A study of **SHRINCS** (_Shrunken SPHINCS_), a proposed post-quantum hash-based signature scheme for Bitcoin relying solely on SHA-256. The repository contains a Lean 4/Mathlib formalization of the scheme's algebraic components and wire formats, along with visual notes.

This study is based on the [SHRINCS draft specification](https://github.com/SHRINCS/shrincs-bip/blob/ab78e53e09736576adc53a76a0e6aa0efbc8b6b7/SHRINCS.md) and its [Python reference implementation](https://github.com/SHRINCS/shrincs-bip/blob/ab78e53e09736576adc53a76a0e6aa0efbc8b6b7/impl/shrincs.py) in [`SHRINCS/shrincs-bip`](https://github.com/SHRINCS/shrincs-bip) (commit `ab78e53`), alongside the companion security analysis documents in [`SHRINCS/Security-Analysis`](https://github.com/SHRINCS/Security-Analysis/tree/ef5230361221be1e97eb795f908719cf6c61ea98) (commit `ef52303`).

All theorems in the library are formally proved in Lean 4/Mathlib with zero `sorry`s and zero custom axioms, using only Lean's standard axioms. Rather than assuming idealized hash injectivity, soundness properties are stated as axiom-free contrapositive extraction theorems producing explicit collision witnesses or strict hash-chain preimages.

## Theorems

- `Shrincs.Params`, `Shrincs.Address`, `Shrincs.Types`: Concrete SHRINCS parameters, 12 typed `ADRS` domains, abstract hash primitives, and shared hash chains.
- `Shrincs.WotsTw`, `Shrincs.WotsC`: Stateless checksummed WOTS-TW (`32 + 3` chains) and stateful constant-sum grinding WOTS+C (`32` chains summing to `240`), with completeness and forgery extraction.
- `Shrincs.Xmss`, `Shrincs.Fxmss`: Height-9 balanced XMSS trees and stateful Flexible XMSS (`BXMSS` & `UXMSS`, root height `255`) with a shape-agnostic verifier and Merkle binding proofs.
- `Shrincs.Fors`, `Shrincs.Hypertree`, `Shrincs.SlhDsa`: `10 × 13` FORS, 5-layer XMSS hypertree (`2^45` leaves), and standalone SLH-DSA with preimage and convergence extraction.
- `Shrincs.Scheme`: Composite SHRINCS combining stateful FXMSS and stateless SLH-DSA with cross-binding roots and end-to-end completeness.
- `Shrincs.Wire`: Big-endian encoding, 22-byte `ADRS` and `base_2b` injectivity, FIPS-205 `_alt` equivalence, and signature size bounds.

See [THEOREMS.md](THEOREMS.md) for the headline theorems and [`Examples/WotsTwExample.lean`](Examples/WotsTwExample.lean) for an executable symbolic trace.

## Infographs

> **Work in progress.** Charts on FXMSS (balanced and unbalanced stateful trees), the stateless hypertree, and FORS are still to come.

### SHRINCS overview

SHRINCS pairs a compact stateful Flexible XMSS tree for normal Bitcoin spends with a stateless SLH-DSA hypertree and FORS fallback in case wallet state is lost or exhausted. Both Merkle roots sit alongside a shared public salt under a single 48-byte public key, with each path built from Winternitz (WOTS) and Lamport-style hash-based primitives.

[![SHRINCS overview](assets/00_shrincs_overview.png)](assets/00_shrincs_overview.png)

### Winternitz signatures

Winternitz one-time signatures (WOTS) hash secret keys along one-way chains, revealing intermediate steps for each 4-bit message nibble so the verifier can finish the remaining steps to recover the public key. To prevent forward-walk forgeries, SHRINCS uses checksummed **WOTS-TW** (`32 + 3` chains, 560 B) in the stateless hypertree and constant-sum grinding **WOTS+C** (`32` chains summing to `240`, 514 B) in stateful FXMSS—while strict one-time use remains essential because reusing a key lets an attacker mix-and-match earlier chain nodes.

[![Winternitz signatures](assets/01_winternitz_signatures.png)](assets/01_winternitz_signatures.png)


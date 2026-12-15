# SHRINCS Scheme

A study of **SHRINCS** (_Shrunken SPHINCS_), a proposed post-quantum hash-based signature scheme for Bitcoin relying solely on SHA-256. The repository contains a Lean 4/Mathlib formalization of the scheme's algebraic components and wire formats, along with visual notes.

This study is based on the [SHRINCS draft specification](https://github.com/SHRINCS/shrincs-bip/blob/ab78e53e09736576adc53a76a0e6aa0efbc8b6b7/SHRINCS.md) and its [Python reference implementation](https://github.com/SHRINCS/shrincs-bip/blob/ab78e53e09736576adc53a76a0e6aa0efbc8b6b7/impl/shrincs.py) in [`SHRINCS/shrincs-bip`](https://github.com/SHRINCS/shrincs-bip) (commit `ab78e53`), alongside the companion security analysis documents in [`SHRINCS/Security-Analysis`](https://github.com/SHRINCS/Security-Analysis/tree/ef5230361221be1e97eb795f908719cf6c61ea98) (commit `ef52303`).

All theorems in the library are formally proved in Lean 4/Mathlib with zero `sorry`s and zero custom axioms, using only Lean's standard axioms. Rather than assuming idealized hash injectivity, soundness properties are stated as axiom-free contrapositive extraction theorems producing explicit collision witnesses or strict hash-chain preimages.

## Theorems

The modules of the SHRINCS formalization:

- `Shrincs.Params`, `Shrincs.Address`, `Shrincs.Types`: Official concrete SHRINCS parameters (`n = 16`, `w = 16`, `32 + 3`, `240`, `5 × 9`, `10 × 13`, `255`), 12 typed `ADRS` domains, abstract hash primitives, and shared one-way hash chains.
- `Shrincs.WotsTw`: Stateless checksummed Winternitz OTS (`32 + 3` chains) with completeness, incomparability, and forgery extraction.
- `Shrincs.WotsC`: Stateful constant-sum grinding Winternitz OTS+C (`32` chains summing to `240`) with grinding soundness/minimality, constant-work verification, and forgery extraction.
- `Shrincs.Xmss`: Shared Merkle climbing and stateless height-9 balanced XMSS trees over WOTS-TW.
- `Shrincs.Fxmss`: Stateful Flexible XMSS (`BXMSS` & `UXMSS`) anchored at root height `255` with a shape-agnostic verifier and uniform completeness/binding proofs.
- `Shrincs.Fors`: Forest of Random Subsets (`10` trees of height `13` with forest-wide indexing), completeness, and secret-preimage extraction.
- `Shrincs.Hypertree`, `Shrincs.SlhDsa`: 5-layer XMSS hypertree (`2^45` bottom leaves), multi-layer convergence extraction, and standalone custom-parameter SLH-DSA.
- `Shrincs.Scheme`: Composite SHRINCS combining stateful FXMSS and stateless SLH-DSA with cross-binding roots and unified end-to-end completeness.
- `Shrincs.Wire`: Big-endian byte serialization, 22-byte `ADRS` injectivity, `base_2b` nibble injectivity, FIPS-205 `_alt` equivalence, and wire signature size bounds.

See [THEOREMS.md](THEOREMS.md) for the headline completeness, binding, forgery-extraction, and wire-format theorems, and [`Examples/WotsTwExample.lean`](Examples/WotsTwExample.lean) for an executable symbolic trace.

## Infographs

### SHRINCS overview

SHRINCS pairs a compact stateful Flexible XMSS tree for normal Bitcoin spends with a stateless SLH-DSA hypertree and FORS fallback in case wallet state is lost or exhausted. Both Merkle roots sit alongside a shared public salt under a single 48-byte public key, with each path built from Winternitz (WOTS) and Lamport-style hash-based primitives.

[![SHRINCS overview](assets/00_shrincs_overview.png)](assets/00_shrincs_overview.png)

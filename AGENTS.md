# AGENTS.md

## Repository Overview

This repository is a Lean 4 formalization of the **SHRINCS** (_Shrunken SPHINCS_) post-quantum hash-based signature scheme, structured into its constituent cryptographic components for study and formal verification.

### External Reference Repositories (Optional Local Clones, Read-Only)
The upstream SHRINCS reference repositories are **not** tracked in git (ignored via `.gitignore`), but may be cloned locally at the workspace root for offline reference:
- `shrincs-bip/` ([`SHRINCS/shrincs-bip`](https://github.com/SHRINCS/shrincs-bip), formalized against `ab78e53`) — Canonical specification (`SHRINCS.md`) and reference Python implementation (`impl/shrincs.py`). Treat this as the source of truth for algorithms, parameters, and wire formats; if present locally, do not modify files inside it unless explicitly asked.
- `shrincs-security-analysis/` ([`SHRINCS/Security-Analysis`](https://github.com/SHRINCS/Security-Analysis), commit `ef52303`) — Companion security analysis documents (`SHRINCS-Security-Analysis.pdf`, `ITSR-Classical.pdf`, `Undetectability.pdf`). Probabilistic game-based security reductions are intentionally separate from the current algebraic formalization unless explicitly requested.

## Toolchain & Verification Commands

- **Toolchain**: Lean `v4.30.0-rc1` (`lean-toolchain`) with `mathlib` (`lakefile.toml`).
- **Lean options**: `autoImplicit = false` and `relaxedAutoImplicit = false` are enabled globally in `lakefile.toml`; bind all variables explicitly.
- **Full build**:
  ```bash
  lake build
  ```
- **Single-module build** (fast iteration):
  ```bash
  lake build Shrincs.<Module>
  ```
- **Axiom & `sorry` audit**: Every theorem must compile with zero warnings, zero `sorry`s, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — no `sorryAx`, no `Lean.ofReduceBool`, no custom `axiom`s). Verify via:
  ```bash
  lake env lean --stdin <<< 'import Shrincs
  #print axioms Shrincs.shrincs_complete'
  ```

## Architecture & Module Map

The `Shrincs` library (`Shrincs.lean`) follows SHRINCS's bottom-up component DAG and deliberately separates the **structured algebraic core** from **wire-level byte encodings**:

```
Shrincs/Params.lean     — Official concrete SHRINCS constants (`n = 16`, `w = 16`, `32+3`, `240`, `5×9`, `10×13`, `255`), wire sizes, `shrincs_sf_lt_sl_sig_size`
Shrincs/Address.lean    — `FxmssShape`, `FxmssStructure`, 12 typed `ADRS` variants, role-scoped sums (`FAdrs`, `HAdrs`, `PrfAdrs`), `Adrs.InBounds`
Shrincs/Types.lean      — Explicit domain newtypes (`Hash`, `PkSeed`, `SkSeed`, `SkPrf`, `Randomizer`, `OptRand`, `SlRoot`, `SfRoot`, `MsgDigest`, `GrindCounter`, `LeafPos`), cross-binding wrappers, `CoreHashSystem`, `SlhMsgPrimitives`, `HashSystem`, collision witnesses, shared `chainSteps`/`chainIter`
Shrincs/WotsTw.lean     — Stateless Winternitz OTS with 3-nibble checksum (`wotsTw_*`, completeness, incomparability, forgery extraction)
Shrincs/WotsC.lean      — Stateful Winternitz OTS+C with 16-bit constant-sum grinding (`wotsC_*`, grinding soundness/minimality, constant-work `= 240`, forgery extraction)
Shrincs/Xmss.lean       — Shared `siblingIndex`/`merkleClimb`/`merkleClimb_collision` + stateless height-9 balanced XMSS over WOTS-TW (`xmss_*`, Merkle binding, forgery extraction)
Shrincs/Fxmss.lean      — Stateful Flexible XMSS (`BXMSS` & `UXMSS`, `sfLeafSelect`, `ValidFxmssLeaf`, shape-agnostic verifier, uniform completeness & extraction)
Shrincs/Fors.lean       — Forest of Random Subsets (`10` trees of height `13` with forest-wide indexing, `fors_*`, completeness & preimage/binding extraction)
Shrincs/Hypertree.lean  — 5-layer XMSS hypertree (`hypertree_*`, completeness & multi-layer convergence extraction)
Shrincs/SlhDsa.lean     — Standalone custom-parameter SLH-DSA polymorphic over message type `M`
Shrincs/Scheme.lean     — Composite SHRINCS (`shrincsKeygen`, `shrincsSign`, `shrincsVerify`, cross-binding, unified completeness)
Shrincs/Wire.lean       — Big-endian byte serialization, 22-byte `ADRS` packing & injectivity, `base_2b`, FIPS-205 `_alt` equivalence, wire signature size bounds
```

## Design Rules & Conventions

1. **Abstract hashes with explicit domain newtypes**:
   - Keep hash primitives abstract inside `CoreHashSystem` / `SlhMsgPrimitives` / `HashSystem` rather than hardcoding SHA-256 in core components.
   - Always use the explicit newtypes from `Shrincs/Types.lean` (`PkSeed`, `SkSeed`, `SlRoot`, `SfRoot`, `Hash`, `MsgDigest`, etc.) rather than bare `F → F → F` or raw `ByteArray`, so seeds, roots, and nodes cannot be conflated.
   - Keep core cryptographic modules on structured types (`XmssSig`, `FxmssSig`, `ForsSig`, `ShrincsSig`, typed `Adrs`). Place byte-level serialization, bit-unpacking, and wire-length invariants in `Shrincs/Wire.lean`.

2. **No custom `axiom`s for hash assumptions**:
   - Do **not** add global `axiom`s asserting injectivity or collision resistance of compressing hashes (which are inconsistent if the hash carrier `α` is finite).
   - State soundness results as **axiom-free contrapositive extraction theorems**: e.g., any forgery yields an explicit collision witness (`FCollision`, `HCollision`, `TslCollision`, `TsfCollision`, `TkCollision`, `HGrindIndexCollision`) or a strict chain preimage.
   - If idealized symbolic properties are needed for corollaries, pass them as `Prop` hypothesis bundles (like `CoreHashSystem.CollisionFree`).

3. **Concrete SHRINCS parameters & shared primitives**:
   - Use the fixed official SHRINCS constants from `Shrincs/Params.lean` directly (`n = 16`, `w = 16`, `32 + 3 = 35` WOTS-TW chains, `32` WOTS+C chains summing to `240`, `5 × 9` hypertree, `10 × 13` FORS, `fxmssHeight = 255`), matching `SHRINCS.md`'s single-parameter-set design.
   - Reuse shared primitives (`chainSteps`/`chainIter` in `Shrincs/Types.lean`, `merkleClimb` in `Shrincs/Xmss.lean`) and specialize them by `ADRS` context rather than duplicating recursion/collision boilerplate.
   - Follow `SHRINCS.md`'s refinement-integer semantics: use `Nat` inside recursive tree/chain algorithms and state fixed-width bounds separately (e.g., `Adrs.InBounds`) for wire-encoding proofs.

4. **Lean 4.30 style & cleanliness**:
   - Keep builds warning-free (no unused variables, unused simp args, or unused section variables; place `omit [...] in` before docstrings when needed).
   - Use `push Not` instead of deprecated `push_neg`.
   - Always cross-check any new definition or constant against `SHRINCS.md` and `impl/shrincs.py` from `SHRINCS/shrincs-bip` (via the local `shrincs-bip/` clone if present).

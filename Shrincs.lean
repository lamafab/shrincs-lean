import Shrincs.Params
import Shrincs.Address
import Shrincs.Types
import Shrincs.WotsTw
import Shrincs.WotsC
import Shrincs.Xmss
import Shrincs.Fxmss
import Shrincs.Fors
import Shrincs.Hypertree
import Shrincs.SlhDsa
import Shrincs.Scheme
import Shrincs.Wire

/-!
# SHRINCS in Lean 4

A modular, component-by-component formalization of the **SHRINCS** (_Shrunken SPHINCS_)
post-quantum hash-based signature scheme specified in `SHRINCS.md`
(<https://github.com/SHRINCS/shrincs-bip>).

## Architecture & Module Guide

```
  Shrincs.Params       — Parameters, derived constants, and official SHRINCS table checks
  Shrincs.Address      — 12 typed ADRS variants (7 SL_*, 5 SF_*), FxmssStructure
  Shrincs.Types        — Explicit domain newtypes, abstract HashSystem, collision witnesses
       ├── Shrincs.WotsTw     — Stateless Winternitz OTS with checksum
       │     └── Shrincs.Xmss       — Fixed-height balanced XMSS Merkle tree
       │           └── Shrincs.Hypertree — d-layer XMSS hypertree
       ├── Shrincs.Fors       — Forest of Random Subsets (few-time signatures)
       │     └── Shrincs.SlhDsa     — Custom-parameter SLH-DSA (stateless path)
       └── Shrincs.WotsC      — Stateful Winternitz OTS+C (constant-sum grinding)
             └── Shrincs.Fxmss      — Flexible XMSS (BXMSS & UXMSS, shape-agnostic verify)
  Shrincs.Scheme       — Full SHRINCS keygen, leaf selection, cross-binding, sign & verify
  Shrincs.Wire         — Big-endian encoding, 22-byte ADRS injectivity, base_2b, size bounds
```

Every theorem is proved with **zero `sorry`s** and **zero custom axioms** — hash
primitives remain abstract in `HashSystem`, and soundness properties are stated as
axiom-free contrapositive collision/preimage extractions.
-/

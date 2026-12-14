# Theorems

Index of core formal results in `Shrincs`. Every theorem below is proved with zero `sorry`s and zero custom axioms, using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Soundness results are formulated as axiom-free contrapositive extractions yielding explicit collision witnesses (`FCollision`, `HCollision`, `TslCollision`, `TsfCollision`, `TkCollision`, `HGrindIndexCollision`) or strict chain preimages.

## One-Time Signatures

### WOTS-TW ([WotsTw.lean](Shrincs/WotsTw.lean))

- **Completeness:** Signing any 16-byte hash and completing all 35 chains recovers the WOTS-TW public key.<br>
  `wotsTw_complete`

- **Checksum incomparability:** Distinct 32-nibble message vectors yield incomparable 35-nibble checksum-extended vectors, ruling out forward-only chain forgeries.<br>
  `wotsTw_incomparable`

- **Forgery extraction:** Two signatures on distinct nibble vectors recovering the same public key yield a `T_sl` collision, an `F` collision, or a strict earlier-chain preimage.<br>
  `wotsTw_forgery_extraction`

### WOTS+C ([WotsC.lean](Shrincs/WotsC.lean))

- **Grinding soundness and minimality:** Any counter returned by bounded grinding maps the digest to 32 nibbles summing to `240`, and no smaller 16-bit counter succeeds.<br>
  `wotsCGrind_sound`

- **Constant-sum incomparability:** Any two distinct index vectors with equal sum are incomparable.<br>
  `constant_sum_incomparable`

- **Constant-work verification:** Every valid WOTS+C signature executes exactly `240` calls to `F` during chain recovery (`32 × 15 − 240 = 240`).<br>
  `wotsC_verify_constant_work`

- **Completeness:** Whenever grinding succeeds, recovering the public key from `wotsCSign` returns `some (wotsCPubkeyGen ...)`.<br>
  `wotsC_complete`

- **Forgery extraction:** Two signatures on distinct `(digest, counter)` pairs recovering the same public key yield an `H_grind`, `T_sf`, or `F` collision, or a strict earlier-chain preimage.<br>
  `wotsC_forgery_extraction`

## Merkle Trees

### Stateless XMSS ([Xmss.lean](Shrincs/Xmss.lean))

- **Shared Merkle binding:** Two climbs from distinct starting nodes at the same tree position reaching the same ancestor hash yield an explicit `H` collision (reused across XMSS, FXMSS, and FORS).<br>
  `merkleClimb_collision`

- **Completeness:** Signing at any leaf index `< 512` recovers the height-9 XMSS tree root.<br>
  `xmss_complete`

- **Leaf binding and forgery extraction:** Any signature verifying to `xmssRoot` yields an `H` collision or recovers the authentic WOTS-TW leaf; two distinct messages at the same leaf extract an `H`, `T_sl`, or `F` collision, or a WOTS-TW chain preimage.<br>
  `xmss_leaf_binding`, `xmss_forgery_extraction`

### Stateful FXMSS ([Fxmss.lean](Shrincs/Fxmss.lean))

- **Valid, collision-free leaf selection:** Every counter `< fxmssLeafBudget` (`2^d` for BXMSS, `d + 1` for UXMSS) selects a valid FXMSS leaf, and distinct counters never map to the same leaf.<br>
  `sfLeafSelect_valid`, `sfLeafSelect_injective`, `sfLeafSelect_isSome_iff`

- **Shape-agnostic completeness:** Signing at any valid leaf recovers `fxmssRoot` uniformly for both BXMSS and UXMSS without the verifier knowing the tree shape.<br>
  `fxmss_complete`

- **Leaf binding and forgery extraction:** Verifying against `fxmssRoot` binds the leaf to the authentic WOTS+C public key up to an `H` collision; two distinct `(digest, counter)` signatures at the same leaf extract an `H`, `H_grind`, `T_sf`, or `F` collision, or a WOTS+C chain preimage.<br>
  `fxmss_leaf_binding`, `fxmss_forgery_extraction`

## Stateless Fallback & Composite Scheme

### FORS ([Fors.lean](Shrincs/Fors.lean))

- **Completeness:** Signing any 10-tuple of 13-bit indices (`m₀ … m₉`) recovers the compressed FORS public key.<br>
  `fors_complete`

- **Binding and preimage extraction:** Any FORS signature recovering `forsPubkeyGen` yields a `T_k`, `H`, or `F` collision, or reveals the authentic secret preimage at the indexed leaf in every one of the 10 trees.<br>
  `fors_binding_extraction`

### Hypertree and SLH-DSA ([Hypertree.lean](Shrincs/Hypertree.lean), [SlhDsa.lean](Shrincs/SlhDsa.lean))

- **Hypertree completeness:** Signing any 16-byte message at any valid bottom-layer leaf `(treeIndex < 2^36, leafIndex < 2^9)` verifies against `hypertreeRoot`.<br>
  `hypertree_complete`

- **Multi-layer forgery extraction:** Two hypertree signatures on distinct bottom messages at the same `(treeIndex, leafIndex)` verifying to the same `slRoot` force a collision in `toNibbles`, `H`, `T_sl`, or `F`, or a strict WOTS-TW preimage at some layer `0..4`.<br>
  `hypertree_two_sig_extraction`

- **SLH-DSA completeness:** Any signature produced by `slhDsaSign` (deterministic or hedged) passes `slhDsaVerify`.<br>
  `slhDsa_complete`

### Composite SHRINCS ([Scheme.lean](Shrincs/Scheme.lean))

- **Unified end-to-end completeness:** For any seed, valid FXMSS structure (BXMSS or UXMSS, any depth), message, context, state counter (`none` or `some ctr`), and optional randomness, every signature returned by `shrincsSign` passes `shrincsVerify`.<br>
  `shrincs_complete`

- **Depth-0 stateless fallback:** Depth-0 FXMSS keys hold no usable stateful leaf and always sign statelessly via SLH-DSA.<br>
  `shrincs_depth_zero_always_stateless`

- **Indicator disjointness:** Every verified stateful signature has `leafHeight < 255`, staying disjoint from the stateless indicator byte `255`.<br>
  `shrincs_stateful_indicator_lt_height`

## Domain Separation & Wire Format

### Address & Parameter Invariants ([Address.lean](Shrincs/Address.lean), [Params.lean](Shrincs/Params.lean), [Wire.lean](Shrincs/Wire.lean))

- **Complete 22-byte `ADRS` domain separation:** Stateful and stateless type flags are disjoint, distinct in-bounds addresses never serialize to the same 22-byte string, and `H_grind`'s 10-byte prefix already uniquely separates `WotsCGrind`.<br>
  `Adrs.stateful_stateless_flag_disjoint`, `Wire.adrsToBytes_injective`, `Wire.wotsCGrind_prefix10_disjoint`

- **Nibble-extraction injectivity:** `base_2b(x, 4, 32)` is injective on 16-byte hashes, so distinct 16-byte hashes always produce distinct 32-nibble WOTS vectors.<br>
  `Wire.base2b_four_16bytes_injective`

- **FIPS-205 checksum equivalence:** SHRINCS's simplified `wots_tw_message_to_indexes` agrees with FIPS-205's `wots_tw_message_to_indexes_alt` on every byte string.<br>
  `Wire.wotsTwIndexesSpec_eq_fipsAlt`

- **Wire signature size bounds:** Stateful wire lengths are strictly monotone in leaf depth, lie in `[548, 4619]` bytes for all `leafHeight < 255`, and remain strictly shorter than the `5777`-byte stateless signature.<br>
  `shrincs_sf_lt_sl_sig_size`, `Wire.statefulWireSigSize_strictAnti`, `Wire.shrincs_statefulWireSigSize_bounds`

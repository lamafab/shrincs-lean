/-!
# SHRINCS Concrete Parameters and Constants

Official SHRINCS parameter set from `shrincs-bip/SHRINCS.md` (NIST Security
Category 1, SHA-256, `n = 16`, `w = 16`). Because SHRINCS intentionally fixes a
single parameter set, all core modules use these concrete constants directly
rather than threading a generic parameter record.
-/

namespace Shrincs

/-- Ceiling division `(a + b - 1) / b` for natural numbers (matches `ceildiv` in `shrincs.py`). -/
def ceildiv (a b : Nat) : Nat :=
  (a + b - 1) / b

theorem le_mul_ceildiv {a b : Nat} (hb : 0 < b) : a ≤ b * ceildiv a b := by
  unfold ceildiv
  have h1 : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod _ _
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

/-! ### Core Cryptographic Parameters -/

/-- Byte length of truncated hash outputs (`n = 16`, 128-bit security parameter). -/
abbrev hashBytes : Nat := 16

/-- Winternitz chain bit width (`4` bits per nibble) and base (`w = 16`, max index `15`). -/
abbrev wotsChainBits : Nat := 4
abbrev wotsBase      : Nat := 16
abbrev wotsMaxIdx    : Nat := 15

/-- Stateless WOTS-TW chain counts (`len1 = 32` message + `len2 = 3` checksum = `35`). -/
abbrev wotsTwLen1        : Nat := 32
abbrev wotsTwLen2        : Nat := 3
abbrev wotsTwLen         : Nat := 35
abbrev wotsTwChecksumMax : Nat := 480

/-- Stateful WOTS+C chain count (`32` nibbles, no checksum) and constant target sum (`240`). -/
abbrev wotsCLen : Nat := 32
abbrev wotsCSum : Nat := 240

/-- Stateless SLH-DSA hypertree parameters (`d = 5` layers of height `h' = 9`, total height `45`). -/
abbrev sphxLayers      : Nat := 5
abbrev sphxXmssHeight  : Nat := 9
abbrev sphxTreeIdxBits : Nat := 36
abbrev sphxTotalHeight : Nat := 45

/-- Stateless FORS parameters (`k = 10` trees of height `a = 13`). -/
abbrev sphxForsHeight : Nat := 13
abbrev sphxForsCount  : Nat := 10

/-- Stateful FXMSS parameters (fixed root height `255`, BXMSS max depth `64`, 64-bit indices). -/
abbrev fxmssHeight    : Nat := 255
abbrev bxmssMaxDepth  : Nat := 64
abbrev fxmssIndexBits : Nat := 64

/-! ### Wire Signature Size Constants (Bytes) -/

abbrev wotsTwChainsSize    : Nat := wotsTwLen * hashBytes                                       -- 560
abbrev wotsCChainsSize     : Nat := wotsCLen * hashBytes                                        -- 512
abbrev sphxXmssSigSize     : Nat := wotsTwChainsSize + hashBytes * sphxXmssHeight               -- 704
abbrev hypertreeSigSize    : Nat := sphxLayers * sphxXmssSigSize                                -- 3520
abbrev forsDigestSize      : Nat := ceildiv (sphxForsCount * sphxForsHeight) 8                  -- 17
abbrev forsSigSize         : Nat := hashBytes * sphxForsCount * (sphxForsHeight + 1)            -- 2240
abbrev sphxDigestTreeSize  : Nat := ceildiv sphxTreeIdxBits 8                                   -- 5
abbrev sphxDigestLeafSize  : Nat := ceildiv sphxXmssHeight 8                                    -- 2
abbrev sphxDigestPrefix    : Nat := forsDigestSize + sphxDigestTreeSize + sphxDigestLeafSize    -- 24
abbrev sphxSigSize         : Nat := hashBytes + forsSigSize + hypertreeSigSize                  -- 5776
abbrev shrincsSlSigSize    : Nat := 1 + sphxSigSize                                             -- 5777

abbrev fxmssSigSizeMin     : Nat := 2 + wotsCChainsSize + hashBytes                             -- 530
abbrev fxmssSigSizeMax     : Nat := 2 + wotsCChainsSize + hashBytes * fxmssHeight               -- 4594
abbrev shrincsSfSigSizeMin : Nat := 1 + hashBytes + 1 + fxmssSigSizeMin                         -- 548
abbrev shrincsSfSigSizeMax : Nat := 1 + hashBytes + ceildiv fxmssIndexBits 8 + fxmssSigSizeMax  -- 4619

/-- Every valid stateful SHRINCS signature is strictly shorter than a stateless signature,
    so the two paths are distinguishable by length alone. -/
theorem shrincs_sf_lt_sl_sig_size : shrincsSfSigSizeMax < shrincsSlSigSize := by decide

end Shrincs

import Shrincs.WotsTw
import Examples.Utils

/-!
# WOTS-TW Worked Example (Official SHRINCS Parameters)

Demonstrates stateless Winternitz OTS with checksum (`Shrincs.WotsTw`) on real
SHRINCS parameters (`w = 16`, `32` message nibbles + `3` checksum nibbles = `35`
chains of length `15`) using the symbolic hash system from `Examples.Utils`.

Run `lake env lean Examples/WotsTwExample.lean` or hover `#eval` in VS Code.
-/

namespace Examples.WotsTwExample

open Shrincs
open Examples.Utils

/-! ### 1. Sample 16-Byte (32-Nibble) Messages -/

/-- Message 1: nibbles `0..15` repeated twice (sum = 240, checksum = 240 = `(0, 15, 0)₁₆`). -/
def msg₁ : Hash String := ⟨"0123456789abcdef0123456789abcdef"⟩

/-- Message 2: raises nibble 0 (`0 → 1`) and keeps nibbles `1..31` identical
    (sum = 241, checksum = 239 = `(0, 14, 15)₁₆`). Checksum chain 33 drops `15 → 14`. -/
def msg₂ : Hash String := ⟨"1123456789abcdef0123456789abcdef"⟩

def idx₁ := wotsTwMessageToIndexes symHashSystem msg₁
def idx₂ := wotsTwMessageToIndexes symHashSystem msg₂

/-! ### 2. Keygen, Sign, and Verify -/

def pk         := wotsTwPubkeyGen symHashSystem demoSkSeed demoPkSeed 0 0 0
def sig₁       := wotsTwSign symHashSystem msg₁ demoSkSeed demoPkSeed 0 0 0
def recPkOk    := wotsTwPubkeyFromSig symHashSystem sig₁ msg₁ demoPkSeed 0 0 0
def recPkWrong := wotsTwPubkeyFromSig symHashSystem sig₁ msg₂ demoPkSeed 0 0 0

/-! ### 3. Interactive `#eval` Trace -/

#eval s!"msg₁ indices (32 msg + 3 checksum): {vecToList idx₁}"
#eval s!"msg₂ indices (32 msg + 3 checksum): {vecToList idx₂}"

-- Inspect chain 0 (msg nibble 0) and chain 33 (middle checksum nibble) in `sig₁`:
#eval formatChain idx₁ sig₁.chains ⟨0, by decide⟩
#eval formatChain idx₁ sig₁.chains ⟨33, by decide⟩

#eval s!"Verify sig₁ on msg₁ (expect true):  {recPkOk == pk}"
#eval s!"Verify sig₁ on msg₂ (expect false): {recPkWrong == pk}"

/-! ### 4. Formal Checks -/

/-- Completeness via `wotsTw_complete`. -/
theorem demo_complete : recPkOk = pk :=
  wotsTw_complete symHashSystem msg₁ demoSkSeed demoPkSeed 0 0 0

/-- Concrete witness of `wotsTw_incomparable`: raising nibble 0 (`0 → 1`) forces
    checksum chain 33 down (`15 → 14`), blocking any forward-walk forgery. -/
theorem demo_checksum_drop :
    (idx₁ ⟨0, by decide⟩).val < (idx₂ ⟨0, by decide⟩).val ∧
    (idx₂ ⟨33, by decide⟩).val < (idx₁ ⟨33, by decide⟩).val := by
  decide

end Examples.WotsTwExample

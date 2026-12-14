import Shrincs.Types

/-!
# Shared Utilities for Symbolic SHRINCS Examples

Provides a lightweight symbolic `CoreHashSystem` using `String` as the abstract
hash carrier (`α = String`, `δ = String`), so examples can `#eval` and inspect
exact hash-call traces (`PRF`, `F`, `H`, `T_sl`, `T_sf`, `T_k`) on real SHRINCS
32-nibble hex messages.
-/

namespace Examples.Utils

open Shrincs

/-- Parse a hex nibble (`'0'..'9'`, `'a'..'f'`, `'A'..'F'`), defaulting to `0`. -/
def hexCharToNibble (c : Char) : Fin 16 :=
  match c with
  | '1' => ⟨1, by decide⟩  | '2' => ⟨2, by decide⟩  | '3' => ⟨3, by decide⟩
  | '4' => ⟨4, by decide⟩  | '5' => ⟨5, by decide⟩  | '6' => ⟨6, by decide⟩
  | '7' => ⟨7, by decide⟩  | '8' => ⟨8, by decide⟩  | '9' => ⟨9, by decide⟩
  | 'a' | 'A' => ⟨10, by decide⟩ | 'b' | 'B' => ⟨11, by decide⟩
  | 'c' | 'C' => ⟨12, by decide⟩ | 'd' | 'D' => ⟨13, by decide⟩
  | 'e' | 'E' => ⟨14, by decide⟩ | 'f' | 'F' => ⟨15, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Interpret a 32-character hex `Hash String` as 32 4-bit nibbles (`Fin 32 → Fin 16`). -/
def parseHexNibbles (h : Hash String) : Fin 32 → Fin 16 :=
  let chars := h.val.toList
  fun i => hexCharToNibble (chars.getD i.val '0')

/-- Symbolic `CoreHashSystem` formatting each tweakable hash / PRF call as a string. -/
def symHashSystem : CoreHashSystem String String where
  T_sl _ _ chains :=
    let tips := (List.finRange wotsTwLen).map fun i => (chains i).val
    ⟨"T_sl[" ++ String.intercalate " | " tips ++ "]"⟩
  T_sf _ _ chains :=
    let tips := (List.finRange wotsCLen).map fun i => (chains i).val
    ⟨"T_sf[" ++ String.intercalate " | " tips ++ "]"⟩
  T_k _ _ roots :=
    let rs := (List.finRange sphxForsCount).map fun i => (roots i).val
    ⟨"T_k[" ++ String.intercalate " | " rs ++ "]"⟩
  F _ adrs x :=
    match adrs with
    | .wotsTwHash a => ⟨s!"F({a.chainIndex},{a.hashIndex}; {x.val})"⟩
    | .wotsCHash  a => ⟨s!"Fc({a.chainIndex},{a.hashIndex}; {x.val})"⟩
    | .forsTree   a => ⟨s!"Ffors({a.treeIndex}; {x.val})"⟩
  H _ _ l r := ⟨s!"H({l.val}, {r.val})"⟩
  H_grind _ _ digest ctr := ⟨s!"grind({digest.val}, c={ctr.val})"⟩
  PRF _ _ adrs :=
    match adrs with
    | .wotsTwPrf a => ⟨s!"sk[{a.chainIndex}]"⟩
    | .wotsCPrf  a => ⟨s!"skc[{a.chainIndex}]"⟩
    | .forsPrf   a => ⟨s!"skf[{a.treeIndex}]"⟩
  toNibbles := parseHexNibbles

def demoSkSeed : SkSeed String := ⟨"sk_seed"⟩
def demoPkSeed : PkSeed String := ⟨"pk_seed"⟩

/-- Convert a `Fin n → Fin w` index vector into a printable `List Nat`. -/
def vecToList {n w : Nat} (v : Fin n → Fin w) : List Nat :=
  (List.finRange n).map fun i => (v i).val

/-- Format chain `i`'s index and symbolic hash string for display. -/
def formatChain {n w : Nat} (idxs : Fin n → Fin w)
    (chains : Fin n → Hash String) (i : Fin n) : String :=
  s!"chain {i.val} (idx={(idxs i).val}): {(chains i).val}"

end Examples.Utils

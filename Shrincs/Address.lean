import Shrincs.Params

/-!
# SHRINCS Typed Addresses (`ADRS`) and FXMSS Tree Structures

Every tweakable hash and PRF invocation in SHRINCS is domain-separated by a
22-byte address (`ADRS`). This module defines:

- `FxmssShape` and `FxmssStructure` (balanced BXMSS vs unbalanced UXMSS).
- All 12 concrete `ADRS` record types (7 stateless `SL_*`, 5 stateful `SF_*`),
  exposing only the meaningful fields for each role.
- Role-scoped sum types (`FAdrs`, `HAdrs`, `PrfAdrs`) matching the exact domains
  of `F`, `H`, and `PRF` in `shrincs-bip/impl/shrincs.py`.
- The unified `Adrs` inductive and its `InBounds` refinement predicate matching
  the fixed-width unsigned integer refinements (`UInt8`, `UInt32`, `UInt64`).

Byte-level 22-byte serialization (`Adrs.toBytes`) and its injectivity proof live
in `Shrincs.Wire`.
-/

namespace Shrincs

/-! ### FXMSS Tree Shape and Structure -/

/-- Shape of the stateful FXMSS Merkle tree (`FXMSS_SHAPE_UNBALANCED = 0`,
    `FXMSS_SHAPE_BALANCED = 1`). -/
inductive FxmssShape where
  | unbalanced
  | balanced
  deriving DecidableEq, Repr

namespace FxmssShape

def toFlag : FxmssShape → Nat
  | .unbalanced => 0
  | .balanced   => 1

def isBalanced : FxmssShape → Bool
  | .unbalanced => false
  | .balanced   => true

theorem toFlag_injective : Function.Injective toFlag := by
  intro a b h
  cases a <;> cases b <;> simp [toFlag] at h ⊢

end FxmssShape

/-- Two-byte FXMSS tree structure specification: a shape and a depth `d`. -/
structure FxmssStructure where
  shape : FxmssShape
  depth : Nat
  deriving DecidableEq, Repr

namespace FxmssStructure

/-- Validity predicate for an FXMSS structure:
    - `depth ≤ fxmssHeight` (`255`), and
    - for balanced (BXMSS) trees, `depth ≤ bxmssMaxDepth` (`64`). -/
def Valid (s : FxmssStructure) : Prop :=
  s.depth ≤ fxmssHeight ∧ (s.shape = .balanced → s.depth ≤ bxmssMaxDepth)

instance instDecidableValid (s : FxmssStructure) : Decidable s.Valid :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem depth_lt_256 {s : FxmssStructure} (h : s.Valid) : s.depth < 256 :=
  Nat.lt_of_le_of_lt h.1 (by decide)

end FxmssStructure

/-! ### ADRS Type Constants -/

namespace AdrsType
  def slWotsTwHash : Nat := 0
  def slWotsTwPk   : Nat := 1
  def slXmssTree   : Nat := 2
  def slForsTree   : Nat := 3
  def slForsRoots  : Nat := 4
  def slWotsTwPrf  : Nat := 5
  def slForsPrf    : Nat := 6

  def sfWotsCHash  : Nat := 16
  def sfWotsCPk    : Nat := 17
  def sfFxmssTree  : Nat := 18
  def sfWotsCPrf   : Nat := 21
  def sfWotsCGrind : Nat := 22
end AdrsType

/-! ### Stateless (`SL_*`) Address Types -/

/-- `SL_WOTS_TW_HASH` (type 0): iterating WOTS-TW hash chains. -/
structure WotsTwHashAdrs where
  layer        : Nat
  treeAddress  : Nat
  keypairIndex : Nat
  chainIndex   : Nat
  hashIndex    : Nat
  deriving DecidableEq, Repr

/-- `SL_WOTS_TW_PRF` (type 5): generating WOTS-TW secret preimages. -/
structure WotsTwPrfAdrs where
  layer        : Nat
  treeAddress  : Nat
  keypairIndex : Nat
  chainIndex   : Nat
  deriving DecidableEq, Repr

/-- `SL_WOTS_TW_PK` (type 1): compressing WOTS-TW chain tips into a public key. -/
structure WotsTwPkAdrs where
  layer        : Nat
  treeAddress  : Nat
  keypairIndex : Nat
  deriving DecidableEq, Repr

/-- `SL_XMSS_TREE` (type 2): combining Merkle child nodes in an SLH-DSA XMSS tree. -/
structure XmssTreeAdrs where
  layer       : Nat
  treeAddress : Nat
  treeHeight  : Nat
  treeIndex   : Nat
  deriving DecidableEq, Repr

/-- `SL_FORS_TREE` (type 3): hashing FORS leaves (`treeHeight = 0`) and internal nodes. -/
structure ForsTreeAdrs where
  layer        : Nat
  treeAddress  : Nat
  keypairIndex : Nat
  treeHeight   : Nat
  treeIndex    : Nat
  deriving DecidableEq, Repr

/-- `SL_FORS_ROOTS` (type 4): compressing `k` FORS tree roots into a FORS public key. -/
structure ForsRootsAdrs where
  layer        : Nat
  treeAddress  : Nat
  keypairIndex : Nat
  deriving DecidableEq, Repr

/-- `SL_FORS_PRF` (type 6): generating FORS leaf secret preimages. -/
structure ForsPrfAdrs where
  layer        : Nat
  treeAddress  : Nat
  keypairIndex : Nat
  treeIndex    : Nat
  deriving DecidableEq, Repr

/-! ### Stateful (`SF_*`) Address Types -/

/-- `SF_WOTS_C_HASH` (type 16): iterating WOTS+C hash chains. -/
structure WotsCHashAdrs where
  nodeHeight : Nat
  nodeIndex  : Nat
  chainIndex : Nat
  hashIndex  : Nat
  deriving DecidableEq, Repr

/-- `SF_WOTS_C_PRF` (type 21): generating WOTS+C secret preimages.
    Binds the FXMSS tree structure (shape + depth) into `word1`. -/
structure WotsCPrfAdrs where
  nodeHeight    : Nat
  nodeIndex     : Nat
  treeStructure : FxmssStructure
  chainIndex    : Nat
  deriving DecidableEq, Repr

/-- `SF_WOTS_C_PK` (type 17): compressing WOTS+C chain tips into a leaf public key. -/
structure WotsCPkAdrs where
  nodeHeight : Nat
  nodeIndex  : Nat
  deriving DecidableEq, Repr

/-- `SF_WOTS_C_GRIND` (type 22): grinding WOTS+C message digests to constant sum. -/
structure WotsCGrindAdrs where
  nodeHeight : Nat
  nodeIndex  : Nat
  deriving DecidableEq, Repr

/-- `SF_FXMSS_TREE` (type 18): combining Merkle child nodes in the stateful FXMSS tree. -/
structure FxmssTreeAdrs where
  nodeHeight : Nat
  nodeIndex  : Nat
  deriving DecidableEq, Repr

/-! ### Role-Scoped Address Sums -/

/-- Exact address domain accepted by the tweakable hash `F`. -/
inductive FAdrs where
  | wotsTwHash (a : WotsTwHashAdrs)
  | wotsCHash  (a : WotsCHashAdrs)
  | forsTree   (a : ForsTreeAdrs)
  deriving DecidableEq, Repr

/-- Exact address domain accepted by the tweakable Merkle hash `H`. -/
inductive HAdrs where
  | xmssTree  (a : XmssTreeAdrs)
  | fxmssTree (a : FxmssTreeAdrs)
  | forsTree  (a : ForsTreeAdrs)
  deriving DecidableEq, Repr

/-- Exact address domain accepted by the pseudorandom function `PRF`. -/
inductive PrfAdrs where
  | wotsTwPrf (a : WotsTwPrfAdrs)
  | wotsCPrf  (a : WotsCPrfAdrs)
  | forsPrf   (a : ForsPrfAdrs)
  deriving DecidableEq, Repr

/-- Unified sum of all 12 SHRINCS `ADRS` variants. -/
inductive Adrs where
  | wotsTwHash (a : WotsTwHashAdrs)
  | wotsTwPrf  (a : WotsTwPrfAdrs)
  | wotsTwPk   (a : WotsTwPkAdrs)
  | xmssTree   (a : XmssTreeAdrs)
  | forsTree   (a : ForsTreeAdrs)
  | forsRoots  (a : ForsRootsAdrs)
  | forsPrf    (a : ForsPrfAdrs)
  | wotsCHash  (a : WotsCHashAdrs)
  | wotsCPrf   (a : WotsCPrfAdrs)
  | wotsCPk    (a : WotsCPkAdrs)
  | wotsCGrind (a : WotsCGrindAdrs)
  | fxmssTree  (a : FxmssTreeAdrs)
  deriving DecidableEq, Repr

namespace Adrs

/-- The 1-byte type tag of an address. -/
def typeFlag : Adrs → Nat
  | .wotsTwHash _ => AdrsType.slWotsTwHash
  | .wotsTwPk   _ => AdrsType.slWotsTwPk
  | .xmssTree   _ => AdrsType.slXmssTree
  | .forsTree   _ => AdrsType.slForsTree
  | .forsRoots  _ => AdrsType.slForsRoots
  | .wotsTwPrf  _ => AdrsType.slWotsTwPrf
  | .forsPrf    _ => AdrsType.slForsPrf
  | .wotsCHash  _ => AdrsType.sfWotsCHash
  | .wotsCPk    _ => AdrsType.sfWotsCPk
  | .fxmssTree  _ => AdrsType.sfFxmssTree
  | .wotsCPrf   _ => AdrsType.sfWotsCPrf
  | .wotsCGrind _ => AdrsType.sfWotsCGrind

/-- Whether an address belongs to the stateless (`SL_*`) or stateful (`SF_*`) path. -/
def isStateful : Adrs → Bool
  | .wotsTwHash _ | .wotsTwPrf _ | .wotsTwPk _ | .xmssTree _
  | .forsTree _ | .forsRoots _ | .forsPrf _ => false
  | .wotsCHash _ | .wotsCPrf _ | .wotsCPk _ | .wotsCGrind _ | .fxmssTree _ => true

/-- Width refinement matching `UInt8`, `UInt32`, `UInt64` in `SHRINCS.md`. -/
def InBounds : Adrs → Prop
  | .wotsTwHash a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧
      a.keypairIndex < 2^32 ∧ a.chainIndex < 2^32 ∧ a.hashIndex < 2^32
  | .wotsTwPrf a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧
      a.keypairIndex < 2^32 ∧ a.chainIndex < 2^32
  | .wotsTwPk a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧ a.keypairIndex < 2^32
  | .xmssTree a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧
      a.treeHeight < 2^32 ∧ a.treeIndex < 2^32
  | .forsTree a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧
      a.keypairIndex < 2^32 ∧ a.treeHeight < 2^32 ∧ a.treeIndex < 2^32
  | .forsRoots a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧ a.keypairIndex < 2^32
  | .forsPrf a =>
      a.layer < 2^8 ∧ a.treeAddress < 2^64 ∧
      a.keypairIndex < 2^32 ∧ a.treeIndex < 2^32
  | .wotsCHash a =>
      a.nodeHeight < 2^8 ∧ a.nodeIndex < 2^64 ∧
      a.chainIndex < 2^32 ∧ a.hashIndex < 2^32
  | .wotsCPrf a =>
      a.nodeHeight < 2^8 ∧ a.nodeIndex < 2^64 ∧
      a.treeStructure.depth < 2^8 ∧ a.chainIndex < 2^32
  | .wotsCPk a =>
      a.nodeHeight < 2^8 ∧ a.nodeIndex < 2^64
  | .wotsCGrind a =>
      a.nodeHeight < 2^8 ∧ a.nodeIndex < 2^64
  | .fxmssTree a =>
      a.nodeHeight < 2^8 ∧ a.nodeIndex < 2^64

/-- Stateful and stateless addresses have disjoint type flags (stateful flags are ≥ 16,
    stateless flags are ≤ 6). -/
theorem stateful_stateless_flag_disjoint {a b : Adrs}
    (ha : a.isStateful = true) (hb : b.isStateful = false) :
    a.typeFlag ≠ b.typeFlag := by
  cases a <;> cases b <;> simp [isStateful, typeFlag, AdrsType.slWotsTwHash,
    AdrsType.slWotsTwPk, AdrsType.slXmssTree, AdrsType.slForsTree,
    AdrsType.slForsRoots, AdrsType.slWotsTwPrf, AdrsType.slForsPrf,
    AdrsType.sfWotsCHash, AdrsType.sfWotsCPk, AdrsType.sfFxmssTree,
    AdrsType.sfWotsCPrf, AdrsType.sfWotsCGrind] at ha hb ⊢

end Adrs

end Shrincs

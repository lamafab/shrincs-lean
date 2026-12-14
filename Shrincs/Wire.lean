import Mathlib.Tactic.Ring
import Shrincs.Address
import Shrincs.WotsTw

/-!
# SHRINCS Wire-Level Encodings and Format Invariants

This module bridges the clean algebraic types used throughout the cryptographic
components with the exact byte-level formats defined in `shrincs-bip/SHRINCS.md`
and `shrincs-bip/impl/shrincs.py`:

1. **Big-endian integer serialization** (`natToBytesBE`, `bytesToNatBE`) and its
   exact round-trip injectivity proof.
2. **22-byte `ADRS` serialization** (`adrsToBytes`) for all 12 address types,
   together with **`adrsToBytes_injective`** (proving complete wire-level domain
   separation across all `InBounds` addresses) and `wotsCGrindPrefix10_injective`
   (the 10-byte prefix used by `H_grind`).
3. **`base_2b`** (exact port of `shrincs-bip`'s bounded-loop algorithm), with
   output-length, range, nibble-extraction, and 16-byte injectivity proofs.
4. **Equivalence of `wots_tw_message_to_indexes` and FIPS-205
   `wots_tw_message_to_indexes_alt`** for all messages.
5. **Stateful vs. stateless wire signature size bounds** proving strict monotonicity
   in leaf depth, exact range `[548, 4619]`, and disjointness from the stateless
   signature size `5777`.
-/

namespace Shrincs
namespace Wire

/-! ### Fixed-Width Big-Endian Byte Serialization -/

/-- Serialize a natural number `n` into exactly `width` big-endian bytes. -/
def natToBytesBE : (width n : Nat) → List UInt8
  | 0, _         => []
  | width + 1, n => natToBytesBE width (n / 256) ++ [UInt8.ofNat (n % 256)]

/-- Parse a big-endian byte list into a natural number. -/
def bytesToNatBE (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

@[simp]
theorem natToBytesBE_length : ∀ (width n : Nat), (natToBytesBE width n).length = width
  | 0, _         => rfl
  | width + 1, n => by simp [natToBytesBE, natToBytesBE_length width]

theorem bytesToNatBE_foldl_shift (bs : List UInt8) :
    ∀ acc : Nat,
      bs.foldl (fun a b => a * 256 + b.toNat) acc =
      acc * 256 ^ bs.length + bytesToNatBE bs := by
  induction bs with
  | nil => intro acc; simp [bytesToNatBE]
  | cons b tl ih =>
      intro acc
      simp only [List.foldl_cons, bytesToNatBE, List.length_cons]
      rw [ih (acc * 256 + b.toNat), ih (0 * 256 + b.toNat)]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.pow_succ']
      ring

theorem bytesToNatBE_append (xs ys : List UInt8) :
    bytesToNatBE (xs ++ ys) = bytesToNatBE xs * 256 ^ ys.length + bytesToNatBE ys := by
  unfold bytesToNatBE
  rw [List.foldl_append]
  exact bytesToNatBE_foldl_shift ys _

@[simp]
theorem bytesToNatBE_singleton (b : UInt8) : bytesToNatBE [b] = b.toNat := by
  simp [bytesToNatBE]

theorem uint8_ofNat_toNat_eq {k : Nat} (hk : k < 256) : (UInt8.ofNat k).toNat = k := by
  change (BitVec.ofNat 8 k).toNat = k
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

/-- Round-trip identity: `bytesToNatBE (natToBytesBE width n) = n` for all `n < 256 ^ width`. -/
theorem bytesToNatBE_natToBytesBE :
    ∀ (width n : Nat), n < 256 ^ width → bytesToNatBE (natToBytesBE width n) = n
  | 0, n, h => by
      simp only [Nat.pow_zero] at h
      have hn : n = 0 := by omega
      subst hn; rfl
  | width + 1, n, h => by
      unfold natToBytesBE
      rw [bytesToNatBE_append, bytesToNatBE_singleton]
      simp only [List.length_singleton, Nat.pow_one]
      have hdiv : n / 256 < 256 ^ width := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
        rwa [← Nat.pow_succ]
      rw [bytesToNatBE_natToBytesBE width (n / 256) hdiv]
      rw [uint8_ofNat_toNat_eq (Nat.mod_lt n (by decide))]
      have := Nat.div_add_mod n 256
      omega

/-- Injectivity of fixed-width big-endian serialization on `[0, 256 ^ width)`. -/
theorem natToBytesBE_injective {width m n : Nat}
    (hm : m < 256 ^ width) (hn : n < 256 ^ width)
    (heq : natToBytesBE width m = natToBytesBE width n) : m = n := by
  have h := congrArg bytesToNatBE heq
  rw [bytesToNatBE_natToBytesBE width m hm, bytesToNatBE_natToBytesBE width n hn] at h
  exact h

/-! ### 22-Byte `ADRS` Serialization and Injectivity -/

/-- Unpacked 6-field representation of a 22-byte SHRINCS `ADRS`. -/
structure AdrsFields where
  height   : Nat
  index    : Nat
  adrsType : Nat
  word1    : Nat
  word2    : Nat
  word3    : Nat
  deriving DecidableEq, Repr

/-- Field width bounds for a valid 22-byte `ADRS`. -/
def AdrsFields.InBounds (f : AdrsFields) : Prop :=
  f.height < 2^8 ∧ f.index < 2^64 ∧ f.adrsType < 2^8 ∧
  f.word1 < 2^32 ∧ f.word2 < 2^32 ∧ f.word3 < 2^32

/-- Pack `AdrsFields` into exactly 22 big-endian bytes:
    `height (1B) || index (8B) || type (1B) || word1 (4B) || word2 (4B) || word3 (4B)`. -/
def packAdrs (f : AdrsFields) : List UInt8 :=
  natToBytesBE 1 f.height ++
  natToBytesBE 8 f.index ++
  natToBytesBE 1 f.adrsType ++
  natToBytesBE 4 f.word1 ++
  natToBytesBE 4 f.word2 ++
  natToBytesBE 4 f.word3

theorem packAdrs_length (f : AdrsFields) : (packAdrs f).length = 22 := by
  simp [packAdrs]

/-- `packAdrs` is injective on all `InBounds` `AdrsFields`. -/
theorem packAdrs_injective {f₁ f₂ : AdrsFields}
    (h₁ : f₁.InBounds) (h₂ : f₂.InBounds)
    (heq : packAdrs f₁ = packAdrs f₂) : f₁ = f₂ := by
  rcases f₁ with ⟨a₁, b₁, c₁, d₁, e₁, g₁⟩
  rcases f₂ with ⟨a₂, b₂, c₂, d₂, e₂, g₂⟩
  obtain ⟨ha₁, hb₁, hc₁, hd₁, he₁, hg₁⟩ := h₁
  obtain ⟨ha₂, hb₂, hc₂, hd₂, he₂, hg₂⟩ := h₂
  unfold packAdrs at heq
  simp only [List.append_assoc] at heq
  have ⟨ea, r1⟩ := List.append_inj heq (by simp)
  have ⟨eb, r2⟩ := List.append_inj r1 (by simp)
  have ⟨ec, r3⟩ := List.append_inj r2 (by simp)
  have ⟨ed, r4⟩ := List.append_inj r3 (by simp)
  have ⟨ee, eg⟩ := List.append_inj r4 (by simp)
  have hA := natToBytesBE_injective (width := 1) (by omega) (by omega) ea
  have hB := natToBytesBE_injective (width := 8) (by omega) (by omega) eb
  have hC := natToBytesBE_injective (width := 1) (by omega) (by omega) ec
  have hD := natToBytesBE_injective (width := 4) (by omega) (by omega) ed
  have hE := natToBytesBE_injective (width := 4) (by omega) (by omega) ee
  have hG := natToBytesBE_injective (width := 4) (by omega) (by omega) eg
  subst hA; subst hB; subst hC; subst hD; subst hE; subst hG
  rfl

/-- Encode `FxmssStructure` into `word1` of `WotsCPrf`:
    `(tree_balanced << 24) + (tree_depth << 16)`. -/
def packFxmssWord1 (s : FxmssStructure) : Nat :=
  s.shape.toFlag * 2 ^ 24 + s.depth * 2 ^ 16

theorem packFxmssWord1_lt {s : FxmssStructure} (hd : s.depth < 2^8) :
    packFxmssWord1 s < 2 ^ 32 := by
  unfold packFxmssWord1
  cases s.shape <;> simp [FxmssShape.toFlag] <;> omega

theorem packFxmssWord1_injective {s₁ s₂ : FxmssStructure}
    (hd₁ : s₁.depth < 2^8) (hd₂ : s₂.depth < 2^8)
    (heq : packFxmssWord1 s₁ = packFxmssWord1 s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨sh₁, d₁⟩
  rcases s₂ with ⟨sh₂, d₂⟩
  dsimp only at hd₁ hd₂
  cases sh₁ <;> cases sh₂ <;> simp [packFxmssWord1, FxmssShape.toFlag] at heq ⊢ <;> omega

/-- Map any typed SHRINCS `Adrs` to its 6 wire fields. -/
def adrsToFields : Adrs → AdrsFields
  | .wotsTwHash a => ⟨a.layer, a.treeAddress, AdrsType.slWotsTwHash,
                       a.keypairIndex, a.chainIndex, a.hashIndex⟩
  | .wotsTwPrf  a => ⟨a.layer, a.treeAddress, AdrsType.slWotsTwPrf,
                       a.keypairIndex, a.chainIndex, 0⟩
  | .wotsTwPk   a => ⟨a.layer, a.treeAddress, AdrsType.slWotsTwPk,
                       a.keypairIndex, 0, 0⟩
  | .xmssTree   a => ⟨a.layer, a.treeAddress, AdrsType.slXmssTree,
                       0, a.treeHeight, a.treeIndex⟩
  | .forsTree   a => ⟨a.layer, a.treeAddress, AdrsType.slForsTree,
                       a.keypairIndex, a.treeHeight, a.treeIndex⟩
  | .forsRoots  a => ⟨a.layer, a.treeAddress, AdrsType.slForsRoots,
                       a.keypairIndex, 0, 0⟩
  | .forsPrf    a => ⟨a.layer, a.treeAddress, AdrsType.slForsPrf,
                       a.keypairIndex, 0, a.treeIndex⟩
  | .wotsCHash  a => ⟨a.nodeHeight, a.nodeIndex, AdrsType.sfWotsCHash,
                       0, a.chainIndex, a.hashIndex⟩
  | .wotsCPrf   a => ⟨a.nodeHeight, a.nodeIndex, AdrsType.sfWotsCPrf,
                       packFxmssWord1 a.treeStructure, a.chainIndex, 0⟩
  | .wotsCPk    a => ⟨a.nodeHeight, a.nodeIndex, AdrsType.sfWotsCPk,
                       0, 0, 0⟩
  | .wotsCGrind a => ⟨a.nodeHeight, a.nodeIndex, AdrsType.sfWotsCGrind,
                       0, 0, 0⟩
  | .fxmssTree  a => ⟨a.nodeHeight, a.nodeIndex, AdrsType.sfFxmssTree,
                       0, 0, 0⟩

/-- 22-byte wire serialization of any typed SHRINCS `Adrs`, matching `impl/shrincs.py`. -/
def adrsToBytes (a : Adrs) : List UInt8 :=
  packAdrs (adrsToFields a)

theorem adrsToBytes_length (a : Adrs) : (adrsToBytes a).length = 22 :=
  packAdrs_length _

theorem adrsToFields_inBounds {a : Adrs} (ha : a.InBounds) : (adrsToFields a).InBounds := by
  cases a with
  | wotsTwHash x =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ha
      refine ⟨h1, h2, ?_, h3, h4, h5⟩; simp [adrsToFields, AdrsType.slWotsTwHash]
  | wotsTwPrf x =>
      obtain ⟨h1, h2, h3, h4⟩ := ha
      refine ⟨h1, h2, ?_, h3, h4, ?_⟩ <;> simp [adrsToFields, AdrsType.slWotsTwPrf]
  | wotsTwPk x =>
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨h1, h2, ?_, h3, ?_, ?_⟩ <;> simp [adrsToFields, AdrsType.slWotsTwPk]
  | xmssTree x =>
      obtain ⟨h1, h2, h3, h4⟩ := ha
      refine ⟨h1, h2, ?_, ?_, h3, h4⟩ <;> simp [adrsToFields, AdrsType.slXmssTree]
  | forsTree x =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ha
      refine ⟨h1, h2, ?_, h3, h4, h5⟩; simp [adrsToFields, AdrsType.slForsTree]
  | forsRoots x =>
      obtain ⟨h1, h2, h3⟩ := ha
      refine ⟨h1, h2, ?_, h3, ?_, ?_⟩ <;> simp [adrsToFields, AdrsType.slForsRoots]
  | forsPrf x =>
      obtain ⟨h1, h2, h3, h4⟩ := ha
      refine ⟨h1, h2, ?_, h3, ?_, h4⟩ <;> simp [adrsToFields, AdrsType.slForsPrf]
  | wotsCHash x =>
      obtain ⟨h1, h2, h3, h4⟩ := ha
      refine ⟨h1, h2, ?_, ?_, h3, h4⟩ <;> simp [adrsToFields, AdrsType.sfWotsCHash]
  | wotsCPrf x =>
      obtain ⟨h1, h2, h3, h4⟩ := ha
      refine ⟨h1, h2, ?_, packFxmssWord1_lt h3, h4, ?_⟩ <;> simp [adrsToFields, AdrsType.sfWotsCPrf]
  | wotsCPk x =>
      obtain ⟨h1, h2⟩ := ha
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> simp [adrsToFields, AdrsType.sfWotsCPk]
  | wotsCGrind x =>
      obtain ⟨h1, h2⟩ := ha
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> simp [adrsToFields, AdrsType.sfWotsCGrind]
  | fxmssTree x =>
      obtain ⟨h1, h2⟩ := ha
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;> simp [adrsToFields, AdrsType.sfFxmssTree]

theorem adrsToFields_injective {a b : Adrs}
    (ha : a.InBounds) (hb : b.InBounds)
    (heq : adrsToFields a = adrsToFields b) : a = b := by
  cases a <;> cases b <;>
    simp only [adrsToFields, AdrsFields.mk.injEq,
      AdrsType.slWotsTwHash, AdrsType.slWotsTwPrf, AdrsType.slWotsTwPk,
      AdrsType.slXmssTree, AdrsType.slForsTree, AdrsType.slForsRoots, AdrsType.slForsPrf,
      AdrsType.sfWotsCHash, AdrsType.sfWotsCPrf, AdrsType.sfWotsCPk,
      AdrsType.sfWotsCGrind, AdrsType.sfFxmssTree] at heq
  all_goals try (rcases heq with ⟨_, _, hne, _⟩; exact absurd hne (by decide))
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y
    rcases heq with ⟨e1, e2, _, e3, e4, _⟩
    have es := packFxmssWord1_injective ha.2.2.1 hb.2.2.1 e3
    cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all
  · rename_i x y; cases x; cases y; simp_all

/-- Complete wire-level domain separation: distinct `InBounds` SHRINCS addresses
    NEVER serialize to the same 22-byte string. -/
theorem adrsToBytes_injective {a b : Adrs}
    (ha : a.InBounds) (hb : b.InBounds)
    (heq : adrsToBytes a = adrsToBytes b) : a = b :=
  adrsToFields_injective ha hb
    (packAdrs_injective (adrsToFields_inBounds ha) (adrsToFields_inBounds hb) heq)

/-- The 10-byte prefix of `adrsToBytes` (`height || index || type`) used by `H_grind`
    already separates `WotsCGrind` from every other address type and uniquely determines
    `(nodeHeight, nodeIndex)`. -/
theorem wotsCGrind_prefix10_disjoint {g : WotsCGrindAdrs} {b : Adrs}
    (hg : (Adrs.wotsCGrind g).InBounds) (hb : b.InBounds)
    (heq : (adrsToBytes (.wotsCGrind g)).take 10 = (adrsToBytes b).take 10) :
    b = .wotsCGrind g := by
  have htake : ∀ f : AdrsFields,
      (packAdrs f).take 10 =
      natToBytesBE 1 f.height ++ natToBytesBE 8 f.index ++ natToBytesBE 1 f.adrsType := by
    intro f
    unfold packAdrs
    have hlen : (natToBytesBE 1 f.height ++ natToBytesBE 8 f.index ++ natToBytesBE 1 f.adrsType).length = 10 := by
      simp
    have hassoc :
        natToBytesBE 1 f.height ++ natToBytesBE 8 f.index ++ natToBytesBE 1 f.adrsType ++
          natToBytesBE 4 f.word1 ++ natToBytesBE 4 f.word2 ++ natToBytesBE 4 f.word3 =
        (natToBytesBE 1 f.height ++ natToBytesBE 8 f.index ++ natToBytesBE 1 f.adrsType) ++
          (natToBytesBE 4 f.word1 ++ natToBytesBE 4 f.word2 ++ natToBytesBE 4 f.word3) := by
      simp [List.append_assoc]
    rw [hassoc, List.take_left' hlen]
  unfold adrsToBytes at heq
  rw [htake, htake] at heq
  simp only [List.append_assoc] at heq
  have ⟨eh, r1⟩ := List.append_inj heq (by simp)
  have ⟨ei, et⟩ := List.append_inj r1 (by simp)
  obtain ⟨hfb1, hfb2, hfb3, _, _, _⟩ := adrsToFields_inBounds hb
  obtain ⟨hfg1, hfg2, hfg3, _, _, _⟩ := adrsToFields_inBounds hg
  have hH := natToBytesBE_injective (width := 1) (by omega) (by omega) eh
  have hI := natToBytesBE_injective (width := 8) (by omega) (by omega) ei
  have hT := natToBytesBE_injective (width := 1) (by omega) (by omega) et
  cases b <;>
    simp only [adrsToFields,
      AdrsType.slWotsTwHash, AdrsType.slWotsTwPrf, AdrsType.slWotsTwPk,
      AdrsType.slXmssTree, AdrsType.slForsTree, AdrsType.slForsRoots, AdrsType.slForsPrf,
      AdrsType.sfWotsCHash, AdrsType.sfWotsCPrf, AdrsType.sfWotsCPk,
      AdrsType.sfWotsCGrind, AdrsType.sfFxmssTree] at hH hI hT
  all_goals try exact absurd hT (by decide)
  rename_i y
  cases g; cases y; simp_all

/-! ### `base_2b` (Exact Port of `shrincs-bip`'s Bounded-Loop Algorithm) -/

/-- One refill step in `base_2b`: shift in the next byte (or `0` past the end of `x`). -/
def base2bRefill (x : List UInt8) : (count j bits total : Nat) → Nat × Nat × Nat
  | 0, j, bits, total => (j, bits, total)
  | count + 1, j, bits, total =>
      let byte := (x[j]?.map UInt8.toNat).getD 0
      base2bRefill x count (j + 1) (bits + 8) (total * 256 + byte)

/-- Loop body of `base_2b` producing `remaining` `b`-bit groups. -/
def base2bLoop (x : List UInt8) (b : Nat) :
    (remaining j bits total : Nat) → List Nat
  | 0, _, _, _ => []
  | remaining + 1, j, bits, total =>
      let need := if b > bits then ceildiv (b - bits) 8 else 0
      let (j', bits', total') := base2bRefill x need j bits total
      let bits'' := bits' - b
      let digit := total' / 2 ^ bits''
      let total'' := total' % 2 ^ bits''
      digit :: base2bLoop x b remaining j' bits'' total''

/-- `base_2b(x, b, out_len)` from `shrincs-bip/impl/shrincs.py`: decomposes the leading
    `out_len * b` bits of `x` (zero-padded on the right if short) into `out_len`
    unsigned `b`-bit integers. -/
def base2b (x : List UInt8) (b outLen : Nat) : List Nat :=
  base2bLoop x b outLen 0 0 0

theorem base2bLoop_length (x : List UInt8) (b : Nat) :
    ∀ (remaining j bits total : Nat), (base2bLoop x b remaining j bits total).length = remaining
  | 0, _, _, _ => rfl
  | remaining + 1, j, bits, total => by
      simp [base2bLoop, base2bLoop_length x b remaining]

@[simp]
theorem base2b_length (x : List UInt8) (b outLen : Nat) :
    (base2b x b outLen).length = outLen :=
  base2bLoop_length x b outLen 0 0 0

theorem base2bRefill_spec (x : List UInt8) :
    ∀ (count j bits total : Nat),
      total < 2 ^ bits →
      let res := base2bRefill x count j bits total
      res.2.1 = bits + 8 * count ∧ res.2.2 < 2 ^ res.2.1
  | 0, j, bits, total, hlt => by simp [base2bRefill, hlt]
  | count + 1, j, bits, total, hlt => by
      unfold base2bRefill
      dsimp only
      have hbyte : ((x[j]?.map UInt8.toNat).getD 0) < 256 := by
        cases x[j]? with
        | none => decide
        | some b => exact b.toNat_lt
      have hlt' : total * 256 + ((x[j]?.map UInt8.toNat).getD 0) < 2 ^ (bits + 8) := by
        rw [Nat.pow_add]
        have h256 : (2 : Nat) ^ 8 = 256 := by decide
        rw [h256]
        have : (total + 1) * 256 ≤ 2 ^ bits * 256 := Nat.mul_le_mul_right 256 hlt
        omega
      obtain ⟨hbits, htot⟩ :=
        base2bRefill_spec x count (j + 1) (bits + 8)
          (total * 256 + ((x[j]?.map UInt8.toNat).getD 0)) hlt'
      exact ⟨by omega, htot⟩

theorem base2bLoop_lt (x : List UInt8) (b : Nat) :
    ∀ (remaining j bits total : Nat),
      total < 2 ^ bits →
      ∀ d ∈ base2bLoop x b remaining j bits total, d < 2 ^ b
  | 0, _, _, _, _, _, hd => by cases hd
  | remaining + 1, j, bits, total, hlt, d, hd => by
      unfold base2bLoop at hd
      dsimp only at hd
      set need := if b > bits then ceildiv (b - bits) 8 else 0
      obtain ⟨hbits', htot'⟩ := base2bRefill_spec x need j bits total hlt
      set res := base2bRefill x need j bits total
      have hge : b ≤ res.2.1 := by
        rw [hbits']
        dsimp only [need]
        split_ifs with hgt
        · have := le_mul_ceildiv (a := b - bits) (b := 8) (by decide)
          omega
        · omega
      simp only [List.mem_cons] at hd
      rcases hd with rfl | htail
      · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))]
        have hexp : b + (res.2.1 - b) = res.2.1 := by omega
        rw [← Nat.pow_add, hexp]
        exact htot'
      · exact base2bLoop_lt x b remaining res.1 (res.2.1 - b) (res.2.2 % 2 ^ (res.2.1 - b))
          (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))) d htail

/-- Every element output by `base2b x b outLen` lies strictly in `[0, 2 ^ b)`. -/
theorem base2b_lt (x : List UInt8) (b outLen : Nat) :
    ∀ d ∈ base2b x b outLen, d < 2 ^ b :=
  base2bLoop_lt x b outLen 0 0 0 (by decide)

/-! ### Nibble Extraction (`b = 4`) & Injectivity on 16-Byte Hashes -/

/-- Direct nibble expansion of a byte list: each byte `b` yields `[b / 16, b % 16]`. -/
def toNibbles : List UInt8 → List Nat
  | []      => []
  | b :: bs => b.toNat / 16 :: b.toNat % 16 :: toNibbles bs

theorem base2bLoop_nibble_step (x : List UInt8) (k j : Nat)
    (hj : j + k ≤ x.length) :
    base2bLoop x 4 (2 * k) j 0 0 = toNibbles ((x.drop j).take k) := by
  induction k generalizing j with
  | zero => simp [base2bLoop, toNibbles]
  | succ m ih =>
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2m]
      have hjlt : j < x.length := by omega
      have hget : x[j]? = some x[j] := List.getElem?_eq_getElem hjlt
      have hdrop : (x.drop j).take (m + 1) = x[j] :: (x.drop (j + 1)).take m := by
        rw [List.drop_eq_getElem_cons hjlt, List.take_succ_cons]
      rw [hdrop, toNibbles]
      conv_lhs => unfold base2bLoop
      dsimp only
      have hneed1 : (if 4 > 0 then ceildiv (4 - 0) 8 else 0) = 1 := by decide
      rw [hneed1]
      simp only [base2bRefill, hget, Option.map_some, Option.getD_some, Nat.zero_mul, Nat.zero_add]
      have hstep2 :
          base2bLoop x 4 (2 * m + 1) (j + 1) (8 - 4) (x[j].toNat % 2 ^ (8 - 4)) =
          x[j].toNat % 16 :: base2bLoop x 4 (2 * m) (j + 1) 0 0 := by
        conv_lhs => unfold base2bLoop
        dsimp only
        have hneed2 : (if 4 > 8 - 4 then ceildiv (4 - (8 - 4)) 8 else 0) = 0 := by decide
        rw [hneed2]
        simp only [base2bRefill, show (8 : Nat) - 4 - 4 = 0 by decide, Nat.pow_zero,
          Nat.div_one, Nat.mod_one, show (2 : Nat) ^ (8 - 4) = 16 by decide]
      rw [hstep2, ih (j + 1) (by omega)]
      simp

/-- For `b = 4` (as used by both WOTS-TW and WOTS+C in SHRINCS), `base2b x 4 (2 * x.length)`
    extracts the exact high and low nibbles of every byte of `x`. -/
theorem base2b_four_eq_toNibbles (x : List UInt8) :
    base2b x 4 (2 * x.length) = toNibbles x := by
  unfold base2b
  rw [base2bLoop_nibble_step x x.length 0 (by simp)]
  simp

theorem toNibbles_injective : Function.Injective toNibbles := by
  intro x
  induction x with
  | nil =>
      intro y h
      cases y with
      | nil => rfl
      | cons _ _ => simp [toNibbles] at h
  | cons a xs ih =>
      intro y h
      cases y with
      | nil => simp [toNibbles] at h
      | cons b ys =>
          simp only [toNibbles, List.cons.injEq] at h
          obtain ⟨hhi, hlo, htl⟩ := h
          have hab : a = b := by
            apply UInt8.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            change a.toNat = b.toNat
            have ha := Nat.div_add_mod a.toNat 16
            have hb := Nat.div_add_mod b.toNat 16
            omega
          rw [hab, ih htl]

/-- Injectivity of `base_2b(x, 4, 32)` on 16-byte hashes:
    distinct 16-byte hashes ALWAYS produce distinct 32-element WOTS-TW message index lists. -/
theorem base2b_four_16bytes_injective {x y : List UInt8}
    (hx : x.length = 16) (hy : y.length = 16)
    (heq : base2b x 4 32 = base2b y 4 32) : x = y := by
  have hx' : base2b x 4 32 = toNibbles x := by
    have := base2b_four_eq_toNibbles x
    rwa [hx] at this
  have hy' : base2b y 4 32 = toNibbles y := by
    have := base2b_four_eq_toNibbles y
    rwa [hy] at this
  rw [hx', hy'] at heq
  exact toNibbles_injective heq

/-! ### Equivalence of `wots_tw_message_to_indexes` and FIPS-205 `_alt` -/

/-- Direct port of `wots_tw_message_to_indexes` for SHRINCS (`w = 16, len1 = 32, len2 = 3`). -/
def wotsTwIndexesSpec (msg : List UInt8) : List Nat :=
  let msgIdx := base2b msg 4 32
  let checksum := 480 - msgIdx.sum
  msgIdx ++ [(checksum / 256) % 16, (checksum / 16) % 16, checksum % 16]

/-- Direct port of FIPS-205 `wots_tw_message_to_indexes_alt` for SHRINCS
    (`SPHX_WOTS_CHECKSUM_SHIFT = 4`, `SPHX_WOTS_CHECKSUM_BYTE_LEN = 2`). -/
def wotsTwIndexesFipsAlt (msg : List UInt8) : List Nat :=
  let msgIdx := base2b msg 4 32
  let checksum := (480 - msgIdx.sum) * 16
  let checksumBytes := natToBytesBE 2 checksum
  msgIdx ++ base2b checksumBytes 4 3

/-- Exact equivalence of SHRINCS's simplified `wots_tw_message_to_indexes` and the
    FIPS-205 `wots_tw_message_to_indexes_alt` for every byte string `msg`. -/
theorem wotsTwIndexesSpec_eq_fipsAlt (msg : List UInt8) :
    wotsTwIndexesSpec msg = wotsTwIndexesFipsAlt msg := by
  unfold wotsTwIndexesSpec wotsTwIndexesFipsAlt
  dsimp only
  congr 1
  set c := 480 - (base2b msg 4 32).sum
  have hc : c ≤ 480 := Nat.sub_le _ _
  have hbytes : natToBytesBE 2 (c * 16) =
      [UInt8.ofNat (c / 16), UInt8.ofNat ((c % 16) * 16)] := by
    have h1 : (c * 16) / 256 = c / 16 := by omega
    have h2 : (c * 16) % 256 = (c % 16) * 16 := by omega
    have h3 : (c / 16) % 256 = c / 16 := Nat.mod_eq_of_lt (by omega)
    simp [natToBytesBE, h1, h2, h3]
  rw [hbytes]
  have hb0 : (UInt8.ofNat (c / 16)).toNat = c / 16 := uint8_ofNat_toNat_eq (by omega)
  have hb1 : (UInt8.ofNat ((c % 16) * 16)).toNat = (c % 16) * 16 := uint8_ofNat_toNat_eq (by omega)
  unfold base2b base2bLoop
  dsimp only
  simp only [show (if 4 > 0 then ceildiv (4 - 0) 8 else 0) = 1 by decide,
    base2bRefill, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    Nat.zero_mul, Nat.zero_add, hb0]
  unfold base2bLoop
  dsimp only
  simp only [show (if 4 > 8 - 4 then ceildiv (4 - (8 - 4)) 8 else 0) = 0 by decide,
    base2bRefill]
  unfold base2bLoop
  dsimp only
  simp only [show (if 4 > 8 - 4 - 4 then ceildiv (4 - (8 - 4 - 4)) 8 else 0) = 1 by decide,
    base2bRefill, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.map_some, Option.getD_some, hb1]
  unfold base2bLoop
  simp only [List.cons.injEq, and_true]
  refine ⟨by omega, by omega, by omega⟩

/-! ### Stateful vs. Stateless Wire Signature Length Bounds -/

/-- Exact wire byte size of a stateful SHRINCS signature at `leafHeight < 255`:
    `1 (indicator) + 16 (R) + ceildiv(min(depth, 64), 8) + (2 + 512 + 16 * depth)`. -/
def statefulWireSigSize (leafHeight : Nat) : Nat :=
  let leafDepth := fxmssHeight - leafHeight
  let leafIdxSize := ceildiv (min leafDepth fxmssIndexBits) 8
  1 + hashBytes + leafIdxSize + (2 + wotsCChainsSize + hashBytes * leafDepth)

/-- `statefulWireSigSize` is strictly decreasing in `leafHeight` (strictly increasing in
    `leafDepth`), so the wire byte length uniquely determines `leafHeight` and `leafDepth`. -/
theorem statefulWireSigSize_strictAnti {h₁ h₂ : Nat}
    (hlt : h₁ < h₂) (h₂le : h₂ ≤ fxmssHeight) :
    statefulWireSigSize h₂ < statefulWireSigSize h₁ := by
  unfold statefulWireSigSize hashBytes fxmssHeight fxmssIndexBits wotsCChainsSize wotsCLen
  dsimp only
  have hceil : ceildiv (min (255 - h₂) 64) 8 ≤ ceildiv (min (255 - h₁) 64) 8 := by
    unfold ceildiv
    exact Nat.div_le_div_right (by omega)
  unfold fxmssHeight at h₂le
  omega

/-- Every valid stateful leaf height `h < 255` produces a wire signature size in
    `[548, 4619]`, strictly below the stateless size `5777`. -/
theorem shrincs_statefulWireSigSize_bounds {leafHeight : Nat}
    (h : leafHeight < fxmssHeight) :
    shrincsSfSigSizeMin ≤ statefulWireSigSize leafHeight ∧
    statefulWireSigSize leafHeight ≤ shrincsSfSigSizeMax ∧
    statefulWireSigSize leafHeight < shrincsSlSigSize := by
  have hlt255 : leafHeight < 255 := h
  have hmin_eq : statefulWireSigSize 254 = shrincsSfSigSizeMin := by decide
  have hmax_eq : statefulWireSigSize 0 = shrincsSfSigSizeMax := by decide
  have hle_max : statefulWireSigSize leafHeight ≤ statefulWireSigSize 0 := by
    by_cases hz : leafHeight = 0
    · rw [hz]
    · exact Nat.le_of_lt (statefulWireSigSize_strictAnti (by omega) (by omega))
  have hge_min : statefulWireSigSize 254 ≤ statefulWireSigSize leafHeight := by
    by_cases hm : leafHeight = 254
    · rw [hm]
    · exact Nat.le_of_lt (statefulWireSigSize_strictAnti (by omega) (by decide))
  rw [hmin_eq] at hge_min
  rw [hmax_eq] at hle_max
  exact ⟨hge_min, hle_max, Nat.lt_of_le_of_lt hle_max shrincs_sf_lt_sl_sig_size⟩

end Wire
end Shrincs

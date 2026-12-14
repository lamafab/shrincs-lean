import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Shrincs.Types

/-!
# WOTS-TW: Checksummed Winternitz One-Time Signatures (Stateless Path)

Stateless Winternitz OTS (`w = 16`, `32` message nibbles + `3` checksum nibbles = `35`
chains) used inside the SLH-DSA hypertree XMSS trees. Reuses `chainIter` from
`Shrincs.Types` with `WotsTwHashAdrs` tweaks.
-/

namespace Shrincs

open scoped BigOperators

section WotsTw

variable {α δ : Type}

/-- Domain-separated `FAdrs` tweak for one WOTS-TW hash-chain step. -/
abbrev wotsTwHashAdrs (layer treeAddress keypairIndex chainIndex step : Nat) : FAdrs :=
  .wotsTwHash ⟨layer, treeAddress, keypairIndex, chainIndex, step⟩

/-- Iterate a WOTS-TW hash chain from `start` to `stop` (`start ≤ stop`). -/
abbrev wotsTwChainIter (hs : CoreHashSystem α δ) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex chainIndex : Nat)
    (node : Hash α) (start stop : Nat) : Hash α :=
  chainIter hs pkSeed (wotsTwHashAdrs layer treeAddress keypairIndex chainIndex) node start stop

/-! ### Checksum and Message-to-Indexes Mapping -/

/-- WOTS-TW checksum `480 - ∑ dᵢ` across the 32 message nibbles. -/
def wotsTwChecksum (msgIdx : Fin 32 → Fin 16) : Nat :=
  wotsTwChecksumMax - ∑ i : Fin 32, (msgIdx i).val

/-- Append the 3 big-endian base-16 checksum digits `[c / 256, (c / 16) % 16, c % 16]`
    onto the 32 message nibbles to obtain all 35 WOTS-TW chain indices. -/
def wotsTwExtendIndexes (msgIdx : Fin 32 → Fin 16) : Fin 35 → Fin 16 :=
  let c := wotsTwChecksum msgIdx
  Fin.append msgIdx fun j : Fin 3 =>
    match j with
    | ⟨0, _⟩ => ⟨(c / 256) % 16, Nat.mod_lt _ (by decide)⟩
    | ⟨1, _⟩ => ⟨(c / 16) % 16,  Nat.mod_lt _ (by decide)⟩
    | ⟨2, _⟩ => ⟨c % 16,         Nat.mod_lt _ (by decide)⟩

/-- Full WOTS-TW message map (`wots_tw_message_to_indexes`). -/
def wotsTwMessageToIndexes (hs : CoreHashSystem α δ) (message : Hash α) : Fin 35 → Fin 16 :=
  wotsTwExtendIndexes (hs.toNibbles message)

/-- Fundamental WOTS-TW incomparability: if two 32-nibble message vectors differ,
    their 35-nibble checksum-extended vectors are incomparable (at least one chain
    strictly decreases). -/
theorem wotsTw_incomparable {msg₁ msg₂ : Fin 32 → Fin 16} (hne : msg₁ ≠ msg₂) :
    ∃ i : Fin 35, (wotsTwExtendIndexes msg₂ i).val < (wotsTwExtendIndexes msg₁ i).val := by
  by_contra h
  push Not at h
  have hmsg_le : ∀ i : Fin 32, (msg₁ i).val ≤ (msg₂ i).val := fun i => by
    have := h (Fin.castAdd 3 i)
    simpa [wotsTwExtendIndexes, Fin.append_left] using this
  have hstrict : ∃ i₀ : Fin 32, (msg₁ i₀).val < (msg₂ i₀).val := by
    by_contra hnone
    push Not at hnone
    exact hne (funext fun i => Fin.ext (Nat.le_antisymm (hmsg_le i) (hnone i)))
  obtain ⟨i₀, hi₀⟩ := hstrict
  have hsum_lt : (∑ i : Fin 32, (msg₁ i).val) < (∑ i : Fin 32, (msg₂ i).val) :=
    Finset.sum_lt_sum (fun i _ => hmsg_le i) ⟨i₀, Finset.mem_univ _, hi₀⟩
  have hsum₂_le : (∑ i : Fin 32, (msg₂ i).val) ≤ 480 := by
    calc (∑ i : Fin 32, (msg₂ i).val)
        ≤ ∑ _i : Fin 32, 15 := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (msg₂ i).isLt
      _ = 480 := by decide
  have hc_lt : wotsTwChecksum msg₂ < wotsTwChecksum msg₁ := by
    unfold wotsTwChecksum wotsTwChecksumMax; omega
  have hc₁_le : wotsTwChecksum msg₁ ≤ 480 := Nat.sub_le _ _
  have hchk0 := h (Fin.natAdd 32 (⟨0, by decide⟩ : Fin 3))
  have hchk1 := h (Fin.natAdd 32 (⟨1, by decide⟩ : Fin 3))
  have hchk2 := h (Fin.natAdd 32 (⟨2, by decide⟩ : Fin 3))
  simp only [wotsTwExtendIndexes, Fin.append_right] at hchk0 hchk1 hchk2
  omega

/-! ### Keygen, Sign, and Verify -/

/-- Structured WOTS-TW signature: 35 intermediate chain hashes. -/
structure WotsTwSig (α : Type) where
  chains : Fin 35 → Hash α

/-- `wots_tw_pubkey_gen`: hash all 35 secret chains `0 → 15` and compress with `T_sl`. -/
def wotsTwPubkeyGen (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) : Hash α :=
  hs.T_sl pkSeed ⟨layer, treeAddress, keypairIndex⟩ fun i =>
    let sk := hs.PRF pkSeed skSeed (.wotsTwPrf ⟨layer, treeAddress, keypairIndex, i.val⟩)
    wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val sk 0 wotsMaxIdx

/-- `wots_tw_sign`: advance each of the 35 secret chains from `0` to `indexes[i]`. -/
def wotsTwSign (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) : WotsTwSig α :=
  let indexes := wotsTwMessageToIndexes hs message
  ⟨fun i =>
    let sk := hs.PRF pkSeed skSeed (.wotsTwPrf ⟨layer, treeAddress, keypairIndex, i.val⟩)
    wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val sk 0 (indexes i).val⟩

/-- `wots_tw_pubkey_from_sig`: finish each signature chain from `indexes[i] → 15`
    and compress with `T_sl`. -/
def wotsTwPubkeyFromSig (hs : CoreHashSystem α δ) (sig : WotsTwSig α) (message : Hash α)
    (pkSeed : PkSeed α) (layer treeAddress keypairIndex : Nat) : Hash α :=
  let indexes := wotsTwMessageToIndexes hs message
  hs.T_sl pkSeed ⟨layer, treeAddress, keypairIndex⟩ fun i =>
    wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
      (sig.chains i) (indexes i).val wotsMaxIdx

/-! ### Completeness and Forgery Extraction -/

/-- WOTS-TW completeness: signing then recovering reproduces `wotsTwPubkeyGen`. -/
theorem wotsTw_complete (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) :
    wotsTwPubkeyFromSig hs
      (wotsTwSign hs message skSeed pkSeed layer treeAddress keypairIndex)
      message pkSeed layer treeAddress keypairIndex
    = wotsTwPubkeyGen hs skSeed pkSeed layer treeAddress keypairIndex := by
  unfold wotsTwPubkeyFromSig wotsTwSign wotsTwPubkeyGen
  dsimp only
  congr 1; funext i
  exact chainIter_split hs pkSeed _ _ (Nat.zero_le _) (Nat.le_of_lt_succ (wotsTwMessageToIndexes hs message i).isLt)

/-- Axiom-free WOTS-TW forgery extraction: two signatures on distinct nibble vectors
    recovering the same public key yield a `T_sl` collision, an `F` collision, or a
    strict earlier-chain preimage. -/
theorem wotsTw_forgery_extraction (hs : CoreHashSystem α δ)
    (pkSeed : PkSeed α) (layer treeAddress keypairIndex : Nat)
    (m₁ m₂ : Hash α) (sig₁ sig₂ : WotsTwSig α)
    (hne : hs.toNibbles m₁ ≠ hs.toNibbles m₂)
    (hpk : wotsTwPubkeyFromSig hs sig₁ m₁ pkSeed layer treeAddress keypairIndex =
           wotsTwPubkeyFromSig hs sig₂ m₂ pkSeed layer treeAddress keypairIndex) :
    hs.TslCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∃ i : Fin 35,
      let idx₁ := wotsTwMessageToIndexes hs m₁
      let idx₂ := wotsTwMessageToIndexes hs m₂
      (idx₂ i).val < (idx₁ i).val ∧
      wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
        (sig₂.chains i) (idx₂ i).val (idx₁ i).val = sig₁.chains i := by
  let rec₁ : Fin 35 → Hash α := fun i =>
    wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
      (sig₁.chains i) (wotsTwMessageToIndexes hs m₁ i).val wotsMaxIdx
  let rec₂ : Fin 35 → Hash α := fun i =>
    wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
      (sig₂.chains i) (wotsTwMessageToIndexes hs m₂ i).val wotsMaxIdx
  by_cases hchains : rec₁ = rec₂
  · obtain ⟨i, hlt⟩ := wotsTw_incomparable hne
    have hlt' : (wotsTwMessageToIndexes hs m₂ i).val < (wotsTwMessageToIndexes hs m₁ i).val := hlt
    have htip : rec₁ i = rec₂ i := congrFun hchains i
    have hle₁ : (wotsTwMessageToIndexes hs m₁ i).val ≤ wotsMaxIdx :=
      Nat.le_of_lt_succ (wotsTwMessageToIndexes hs m₁ i).isLt
    dsimp only [rec₁, rec₂] at htip
    unfold wotsTwChainIter at htip
    rw [← chainIter_split hs pkSeed _ (sig₂.chains i) (Nat.le_of_lt hlt') hle₁] at htip
    let midNode := wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
      (sig₂.chains i) (wotsTwMessageToIndexes hs m₂ i).val (wotsTwMessageToIndexes hs m₁ i).val
    by_cases hmid : midNode = sig₁.chains i
    · exact Or.inr (Or.inr ⟨i, hlt', hmid⟩)
    · exact Or.inr (Or.inl (chainSteps_collision hs pkSeed _ (Ne.symm hmid) htip))
  · exact Or.inl ⟨⟨layer, treeAddress, keypairIndex⟩, rec₁, rec₂, hchains, hpk⟩

end WotsTw
end Shrincs

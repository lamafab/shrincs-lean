import Shrincs.Xmss

/-!
# Hypertree: 5-Layer XMSS Certification Tree (Stateless Path)

Stacks `5` layers (`sphxLayers`) of height-`9` XMSS trees (`sphxXmssHeight`),
giving `2^45` bottom-layer leaves certified up to `sl_root = xmssRoot ... 4 0`.
-/

namespace Shrincs

section Hypertree

variable {α δ : Type} [DecidableEq α]

/-- Structured hypertree signature: one `XmssSig` per layer `0 .. 4`. -/
structure HypertreeSig (α : Type) where
  layers : Fin sphxLayers → XmssSig α

/-- Root hash of the stateless hypertree (top layer `4`, tree `0`). -/
def hypertreeRoot (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α) : Hash α :=
  xmssRoot hs skSeed pkSeed (sphxLayers - 1) 0

/-- Recursively sign `remaining` hypertree layers starting from `startLayer`. -/
def hypertreeSignLayers (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α) :
    (remaining startLayer : Nat) → Hash α → Nat → Nat → (Fin remaining → XmssSig α)
  | 0, _, _, _, _ => fun j => Fin.elim0 j
  | remaining + 1, startLayer, msg, treeIdx, leafIdx =>
      let layerSig := xmssSign hs msg skSeed pkSeed startLayer treeIdx leafIdx
      let nextMsg := xmssPubkeyFromSig hs leafIdx layerSig msg pkSeed startLayer treeIdx
      let tail := hypertreeSignLayers hs skSeed pkSeed remaining (startLayer + 1)
                    nextMsg (treeIdx / 2 ^ sphxXmssHeight) (treeIdx % 2 ^ sphxXmssHeight)
      Fin.cons layerSig tail

/-- `hypertree_sign`: certify a 16-byte message (FORS public key) through all 5 XMSS layers. -/
def hypertreeSign (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (treeIndex leafIndex : Nat) : HypertreeSig α :=
  ⟨hypertreeSignLayers hs skSeed pkSeed sphxLayers 0 message treeIndex leafIndex⟩

/-- Recursively evaluate `remaining` hypertree layers starting from `startLayer`. -/
def hypertreeEvalLayers (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) :
    (remaining startLayer : Nat) →
    Hash α → Nat → Nat → (Fin remaining → XmssSig α) → Hash α
  | 0, _, msg, _, _, _ => msg
  | remaining + 1, startLayer, msg, treeIdx, leafIdx, sigs =>
      let layerSig := sigs ⟨0, Nat.zero_lt_succ remaining⟩
      let nextMsg := xmssPubkeyFromSig hs leafIdx layerSig msg pkSeed startLayer treeIdx
      hypertreeEvalLayers hs pkSeed remaining (startLayer + 1)
        nextMsg (treeIdx / 2 ^ sphxXmssHeight) (treeIdx % 2 ^ sphxXmssHeight) (fun j => sigs j.succ)

/-- Recover the top-layer XMSS root from a hypertree signature. -/
def hypertreeComputeRoot (hs : CoreHashSystem α δ) (message : Hash α)
    (sig : HypertreeSig α) (pkSeed : PkSeed α) (treeIndex leafIndex : Nat) : Hash α :=
  hypertreeEvalLayers hs pkSeed sphxLayers 0 message treeIndex leafIndex sig.layers

/-- `hypertree_verify`: check whether the recovered hypertree root equals `slRoot`. -/
def hypertreeVerify (hs : CoreHashSystem α δ) (message : Hash α)
    (sig : HypertreeSig α) (pkSeed : PkSeed α)
    (treeIndex leafIndex : Nat) (slRoot : SlRoot α) : Bool :=
  decide (hypertreeComputeRoot hs message sig pkSeed treeIndex leafIndex = slRoot.val)

/-! ### Completeness & Multi-Layer Forgery Extraction -/

omit [DecidableEq α] in
theorem hypertreeEvalLayers_complete (hs : CoreHashSystem α δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α) :
    ∀ (remaining startLayer : Nat) (msg : Hash α) (treeIdx leafIdx : Nat),
      0 < remaining →
      leafIdx < 2 ^ sphxXmssHeight →
      treeIdx < 2 ^ (sphxXmssHeight * (remaining - 1)) →
      hypertreeEvalLayers hs pkSeed remaining startLayer msg treeIdx leafIdx
        (hypertreeSignLayers hs skSeed pkSeed remaining startLayer msg treeIdx leafIdx)
      = xmssRoot hs skSeed pkSeed (startLayer + remaining - 1) 0
  | 0, _, _, _, _, hrem, _, _ => absurd hrem (Nat.lt_irrefl 0)
  | 1, startLayer, msg, treeIdx, leafIdx, _, hleaf, htree => by
      simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero] at htree
      have htree0 : treeIdx = 0 := by omega
      subst htree0
      simp only [hypertreeSignLayers, hypertreeEvalLayers, show startLayer + 1 - 1 = startLayer by omega]
      exact xmss_complete hs msg skSeed pkSeed startLayer 0 leafIdx hleaf
  | k + 2, startLayer, msg, treeIdx, leafIdx, _, hleaf, htree => by
      unfold hypertreeSignLayers hypertreeEvalLayers; dsimp only; simp only [Fin.cons_succ]
      have hpos : 0 < 2 ^ sphxXmssHeight := by decide
      have hnextTree :
          treeIdx / 2 ^ sphxXmssHeight < 2 ^ (sphxXmssHeight * ((k + 1) - 1)) := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        have hexp : sphxXmssHeight * (k + 2 - 1) = sphxXmssHeight * (k + 1 - 1) + sphxXmssHeight := by
          have : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
          rw [this, Nat.mul_add, Nat.mul_one]
        rwa [hexp, Nat.pow_add] at htree
      have ih := hypertreeEvalLayers_complete hs skSeed pkSeed (k + 1) (startLayer + 1)
        (xmssPubkeyFromSig hs leafIdx (xmssSign hs msg skSeed pkSeed startLayer treeIdx leafIdx)
          msg pkSeed startLayer treeIdx)
        (treeIdx / 2 ^ sphxXmssHeight) (treeIdx % 2 ^ sphxXmssHeight)
        (Nat.zero_lt_succ k) (Nat.mod_lt treeIdx hpos) hnextTree
      rwa [show startLayer + 1 + (k + 1) - 1 = startLayer + (k + 2) - 1 by omega] at ih

omit [DecidableEq α] in
theorem hypertreeComputeRoot_complete (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {treeIndex leafIndex : Nat}
    (htree : treeIndex < 2 ^ sphxTreeIdxBits) (hleaf : leafIndex < 2 ^ sphxXmssHeight) :
    hypertreeComputeRoot hs message
      (hypertreeSign hs message skSeed pkSeed treeIndex leafIndex)
      pkSeed treeIndex leafIndex
    = hypertreeRoot hs skSeed pkSeed := by
  unfold hypertreeComputeRoot hypertreeSign hypertreeRoot
  simpa only [Nat.zero_add] using
    hypertreeEvalLayers_complete hs skSeed pkSeed sphxLayers 0 message treeIndex leafIndex
      (by decide) hleaf htree

theorem hypertree_complete (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    {treeIndex leafIndex : Nat}
    (htree : treeIndex < 2 ^ sphxTreeIdxBits) (hleaf : leafIndex < 2 ^ sphxXmssHeight) :
    hypertreeVerify hs message
      (hypertreeSign hs message skSeed pkSeed treeIndex leafIndex)
      pkSeed treeIndex leafIndex ⟨hypertreeRoot hs skSeed pkSeed⟩ = true := by
  unfold hypertreeVerify
  rw [hypertreeComputeRoot_complete hs message skSeed pkSeed htree hleaf]; simp

omit [DecidableEq α] in
theorem xmss_same_root_extraction (hs : CoreHashSystem α δ)
    (pkSeed : PkSeed α) (layer treeAddress keypairIndex : Nat)
    (m₁ m₂ : Hash α) (sig₁ sig₂ : XmssSig α)
    (hroot : xmssPubkeyFromSig hs keypairIndex sig₁ m₁ pkSeed layer treeAddress =
             xmssPubkeyFromSig hs keypairIndex sig₂ m₂ pkSeed layer treeAddress) :
    (hs.toNibbles m₁ = hs.toNibbles m₂) ∨
    hs.HCollision pkSeed ∨
    hs.TslCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∃ i : Fin 35,
      let idx₁ := wotsTwMessageToIndexes hs m₁
      let idx₂ := wotsTwMessageToIndexes hs m₂
      (idx₂ i).val < (idx₁ i).val ∧
      wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
        (sig₂.wotsSig.chains i) (idx₂ i).val (idx₁ i).val = sig₁.wotsSig.chains i := by
  by_cases hidx : hs.toNibbles m₁ = hs.toNibbles m₂
  · exact Or.inl hidx
  · let leaf₁ := wotsTwPubkeyFromSig hs sig₁.wotsSig m₁ pkSeed layer treeAddress keypairIndex
    let leaf₂ := wotsTwPubkeyFromSig hs sig₂.wotsSig m₂ pkSeed layer treeAddress keypairIndex
    by_cases hleaf : leaf₁ = leaf₂
    · exact Or.inr (Or.inr (wotsTw_forgery_extraction hs pkSeed layer treeAddress keypairIndex
        m₁ m₂ sig₁.wotsSig sig₂.wotsSig hidx hleaf))
    · exact Or.inr (Or.inl (merkleClimb_collision hs pkSeed
        (fun h idx => .xmssTree ⟨layer, treeAddress, h, idx⟩)
        sphxXmssHeight 0 keypairIndex leaf₁ leaf₂ sig₁.authPath sig₂.authPath hleaf hroot))

omit [DecidableEq α] in
theorem hypertreeEvalLayers_convergence (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) :
    ∀ (remaining startLayer : Nat) (m₁ m₂ : Hash α) (treeIdx leafIdx : Nat)
      (sigs₁ sigs₂ : Fin remaining → XmssSig α),
      m₁ ≠ m₂ →
      hypertreeEvalLayers hs pkSeed remaining startLayer m₁ treeIdx leafIdx sigs₁ =
      hypertreeEvalLayers hs pkSeed remaining startLayer m₂ treeIdx leafIdx sigs₂ →
      ∃ (layer treeAddr leaf : Nat) (x₁ x₂ : Hash α) (xs₁ xs₂ : XmssSig α),
        x₁ ≠ x₂ ∧
        xmssPubkeyFromSig hs leaf xs₁ x₁ pkSeed layer treeAddr =
        xmssPubkeyFromSig hs leaf xs₂ x₂ pkSeed layer treeAddr
  | 0, _, _, _, _, _, _, _, hne, heq => absurd heq hne
  | remaining + 1, startLayer, m₁, m₂, treeIdx, leafIdx, sigs₁, sigs₂, hne, heq => by
      unfold hypertreeEvalLayers at heq; dsimp only at heq
      let xs₁ := sigs₁ ⟨0, Nat.zero_lt_succ remaining⟩
      let xs₂ := sigs₂ ⟨0, Nat.zero_lt_succ remaining⟩
      let next₁ := xmssPubkeyFromSig hs leafIdx xs₁ m₁ pkSeed startLayer treeIdx
      let next₂ := xmssPubkeyFromSig hs leafIdx xs₂ m₂ pkSeed startLayer treeIdx
      by_cases hnext : next₁ = next₂
      · exact ⟨startLayer, treeIdx, leafIdx, m₁, m₂, xs₁, xs₂, hne, hnext⟩
      · exact hypertreeEvalLayers_convergence hs pkSeed remaining (startLayer + 1)
          next₁ next₂ (treeIdx / 2 ^ sphxXmssHeight) (treeIdx % 2 ^ sphxXmssHeight)
          (fun j => sigs₁ j.succ) (fun j => sigs₂ j.succ) hnext heq

/-- Axiom-free hypertree two-signature extraction. -/
theorem hypertree_two_sig_extraction (hs : CoreHashSystem α δ)
    (pkSeed : PkSeed α) (treeIndex leafIndex : Nat)
    (m₁ m₂ : Hash α) (sig₁ sig₂ : HypertreeSig α) (slRoot : SlRoot α)
    (hne : m₁ ≠ m₂)
    (hver₁ : hypertreeVerify hs m₁ sig₁ pkSeed treeIndex leafIndex slRoot = true)
    (hver₂ : hypertreeVerify hs m₂ sig₂ pkSeed treeIndex leafIndex slRoot = true) :
    (∃ x₁ x₂ : Hash α, x₁ ≠ x₂ ∧ hs.toNibbles x₁ = hs.toNibbles x₂) ∨
    hs.HCollision pkSeed ∨
    hs.TslCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∃ (layer treeAddr leaf : Nat) (x₁ x₂ : Hash α) (xs₁ xs₂ : XmssSig α) (i : Fin 35),
      let idx₁ := wotsTwMessageToIndexes hs x₁
      let idx₂ := wotsTwMessageToIndexes hs x₂
      (idx₂ i).val < (idx₁ i).val ∧
      wotsTwChainIter hs pkSeed layer treeAddr leaf i.val
        (xs₂.wotsSig.chains i) (idx₂ i).val (idx₁ i).val = xs₁.wotsSig.chains i := by
  unfold hypertreeVerify hypertreeComputeRoot at hver₁ hver₂
  simp only [decide_eq_true_eq] at hver₁ hver₂
  obtain ⟨layer, treeAddr, leaf, x₁, x₂, xs₁, xs₂, hxne, hroot⟩ :=
    hypertreeEvalLayers_convergence hs pkSeed sphxLayers 0 m₁ m₂
      treeIndex leafIndex sig₁.layers sig₂.layers hne (hver₁.trans hver₂.symm)
  rcases xmss_same_root_extraction hs pkSeed layer treeAddr leaf x₁ x₂ xs₁ xs₂ hroot with
    hidx | hH | hT | hF | ⟨i, hpre⟩
  · exact Or.inl ⟨x₁, x₂, hxne, hidx⟩
  · exact Or.inr (Or.inl hH)
  · exact Or.inr (Or.inr (Or.inl hT))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hF)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨layer, treeAddr, leaf, x₁, x₂, xs₁, xs₂, i, hpre⟩)))

end Hypertree
end Shrincs

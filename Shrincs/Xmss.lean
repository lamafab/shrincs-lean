import Shrincs.WotsTw

/-!
# Shared Merkle Climbing and Stateless XMSS (Height 9 over WOTS-TW)

Defines the shared Merkle utilities (`siblingIndex`, `merkleClimb`,
`merkleClimb_collision`) reused by `Xmss`, `Fxmss`, and `Fors`, followed by the
stateless fixed-height (`h' = 9`, 512 leaves) XMSS component of the SLH-DSA hypertree.
-/

namespace Shrincs

/-! ### Shared Merkle Tree Utilities (Reused by XMSS, FXMSS, and FORS) -/

/-- Sibling node index at the same Merkle tree layer (matches `n ^ 1` in Python). -/
def siblingIndex (n : Nat) : Nat :=
  if n % 2 = 0 then n + 1 else n - 1

theorem siblingIndex_even {n : Nat} (h : n % 2 = 0) : siblingIndex n = 2 * (n / 2) + 1 := by
  unfold siblingIndex; rw [if_pos h]; omega

theorem siblingIndex_odd {n : Nat} (h : n % 2 = 1) : siblingIndex n = 2 * (n / 2) := by
  unfold siblingIndex; rw [if_neg (by omega)]; omega

theorem siblingIndex_eq_xor_one (n : Nat) : siblingIndex n = n ^^^ 1 := by
  unfold siblingIndex
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [if_pos he]
    cases i with
    | zero =>
        have hadd : (n + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, he, hadd]
    | succ k =>
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        simp [Nat.testBit_succ, hdiv]
  · rw [if_neg (by omega)]
    cases i with
    | zero =>
        have hsub : (n - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, ho, hsub]
    | succ k =>
        have hdiv : (n - 1) / 2 = n / 2 := by omega
        simp [Nat.testBit_succ, hdiv]

section MerkleClimb

variable {α δ : Type}

/-- Climb `steps` levels up any binary Merkle tree starting from `node` at `(startHeight, startIdx)`,
    combining with sibling hashes `auth 0, ..., auth (steps - 1)` using `mkAdrs parentHeight parentIdx`. -/
def merkleClimb (hs : CoreHashSystem α δ) (pkSeed : PkSeed α) (mkAdrs : Nat → Nat → HAdrs) :
    (steps : Nat) → (startHeight startIdx : Nat) → Hash α → (Fin steps → Hash α) → Hash α
  | 0, _, _, node, _ => node
  | steps + 1, startHeight, startIdx, node, auth =>
      let sibling := auth ⟨0, Nat.zero_lt_succ steps⟩
      let parentIdx := startIdx / 2
      let adrs := mkAdrs (startHeight + 1) parentIdx
      let parentNode :=
        if startIdx % 2 = 1 then
          hs.H pkSeed adrs sibling node
        else
          hs.H pkSeed adrs node sibling
      merkleClimb hs pkSeed mkAdrs steps (startHeight + 1) parentIdx parentNode
        (fun j => auth j.succ)

/-- Shared Merkle binding: if two climbs from distinct starting nodes (`node₁ ≠ node₂`)
    at the same position reach the same ancestor hash, there is an explicit `H` collision. -/
theorem merkleClimb_collision (hs : CoreHashSystem α δ) (pkSeed : PkSeed α)
    (mkAdrs : Nat → Nat → HAdrs) :
    ∀ (steps startHeight startIdx : Nat) (node₁ node₂ : Hash α)
      (auth₁ auth₂ : Fin steps → Hash α),
      node₁ ≠ node₂ →
      merkleClimb hs pkSeed mkAdrs steps startHeight startIdx node₁ auth₁ =
      merkleClimb hs pkSeed mkAdrs steps startHeight startIdx node₂ auth₂ →
      hs.HCollision pkSeed
  | 0, _, _, _, _, _, _, hne, heq => absurd heq hne
  | steps + 1, startHeight, startIdx, node₁, node₂, auth₁, auth₂, hne, heq => by
      unfold merkleClimb at heq
      dsimp only at heq
      let s₁ := auth₁ ⟨0, Nat.zero_lt_succ steps⟩
      let s₂ := auth₂ ⟨0, Nat.zero_lt_succ steps⟩
      let adrs := mkAdrs (startHeight + 1) (startIdx / 2)
      let p₁ := if startIdx % 2 = 1 then hs.H pkSeed adrs s₁ node₁ else hs.H pkSeed adrs node₁ s₁
      let p₂ := if startIdx % 2 = 1 then hs.H pkSeed adrs s₂ node₂ else hs.H pkSeed adrs node₂ s₂
      by_cases hp : p₁ = p₂
      · dsimp only [p₁, p₂] at hp
        split_ifs at hp with hodd
        · exact ⟨adrs, s₁, node₁, s₂, node₂, fun hpair => hne (congrArg Prod.snd hpair), hp⟩
        · exact ⟨adrs, node₁, s₁, node₂, s₂, fun hpair => hne (congrArg Prod.fst hpair), hp⟩
      · exact merkleClimb_collision hs pkSeed mkAdrs steps (startHeight + 1) (startIdx / 2)
          p₁ p₂ (fun j => auth₁ j.succ) (fun j => auth₂ j.succ) hp heq

end MerkleClimb

/-! ### Stateless XMSS (Height 9 over WOTS-TW) -/

section Xmss

variable {α δ : Type}

/-- `xmss_node`: Merkle node at `(nodeHeight, nodeIndex)` in XMSS tree `(layer, treeAddress)`. -/
def xmssNode (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress : Nat) : (nodeHeight nodeIndex : Nat) → Hash α
  | 0, nodeIndex =>
      wotsTwPubkeyGen hs skSeed pkSeed layer treeAddress nodeIndex
  | h + 1, nodeIndex =>
      let lchild := xmssNode hs skSeed pkSeed layer treeAddress h (2 * nodeIndex)
      let rchild := xmssNode hs skSeed pkSeed layer treeAddress h (2 * nodeIndex + 1)
      hs.H pkSeed (.xmssTree ⟨layer, treeAddress, h + 1, nodeIndex⟩) lchild rchild

/-- Root hash of the XMSS tree at `(layer, treeAddress)` (height `9`, index `0`). -/
def xmssRoot (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress : Nat) : Hash α :=
  xmssNode hs skSeed pkSeed layer treeAddress sphxXmssHeight 0

/-- Structured XMSS signature: one WOTS-TW signature plus `9` sibling hashes. -/
structure XmssSig (α : Type) where
  wotsSig  : WotsTwSig α
  authPath : Fin sphxXmssHeight → Hash α

/-- `xmss_sign`: sign `message` with WOTS-TW at `keypairIndex` and attach its 9-node auth path. -/
def xmssSign (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) : XmssSig α :=
  ⟨wotsTwSign hs message skSeed pkSeed layer treeAddress keypairIndex,
   fun j => xmssNode hs skSeed pkSeed layer treeAddress j.val (siblingIndex (keypairIndex / 2 ^ j.val))⟩

/-- `xmss_pubkey_from_sig`: recover the XMSS tree root from a signature on `message`. -/
def xmssPubkeyFromSig (hs : CoreHashSystem α δ) (keypairIndex : Nat)
    (sig : XmssSig α) (message : Hash α) (pkSeed : PkSeed α)
    (layer treeAddress : Nat) : Hash α :=
  let leaf := wotsTwPubkeyFromSig hs sig.wotsSig message pkSeed layer treeAddress keypairIndex
  merkleClimb hs pkSeed (fun h idx => .xmssTree ⟨layer, treeAddress, h, idx⟩)
    sphxXmssHeight 0 keypairIndex leaf sig.authPath

/-! ### Completeness & Forgery Extraction -/

theorem xmssClimb_complete (hs : CoreHashSystem α δ) (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress : Nat) :
    ∀ (steps startHeight startIdx : Nat),
      merkleClimb hs pkSeed (fun h idx => .xmssTree ⟨layer, treeAddress, h, idx⟩)
        steps startHeight startIdx
        (xmssNode hs skSeed pkSeed layer treeAddress startHeight startIdx)
        (fun j => xmssNode hs skSeed pkSeed layer treeAddress
          (startHeight + j.val) (siblingIndex (startIdx / 2 ^ j.val)))
      = xmssNode hs skSeed pkSeed layer treeAddress
          (startHeight + steps) (startIdx / 2 ^ steps)
  | 0, _, _ => by simp [merkleClimb]
  | steps + 1, startHeight, startIdx => by
      unfold merkleClimb
      dsimp only
      have hparent :
          (if startIdx % 2 = 1 then
            hs.H pkSeed (.xmssTree ⟨layer, treeAddress, startHeight + 1, startIdx / 2⟩)
              (xmssNode hs skSeed pkSeed layer treeAddress (startHeight + 0) (siblingIndex (startIdx / 2 ^ 0)))
              (xmssNode hs skSeed pkSeed layer treeAddress startHeight startIdx)
          else
            hs.H pkSeed (.xmssTree ⟨layer, treeAddress, startHeight + 1, startIdx / 2⟩)
              (xmssNode hs skSeed pkSeed layer treeAddress startHeight startIdx)
              (xmssNode hs skSeed pkSeed layer treeAddress (startHeight + 0) (siblingIndex (startIdx / 2 ^ 0))))
          = xmssNode hs skSeed pkSeed layer treeAddress (startHeight + 1) (startIdx / 2) := by
        simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one]
        split_ifs with hodd
        · rw [siblingIndex_odd hodd]
          conv_lhs => rhs; rw [show startIdx = 2 * (startIdx / 2) + 1 by omega]
          rfl
        · rw [siblingIndex_even (by omega)]
          conv_lhs => lhs; rw [show startIdx = 2 * (startIdx / 2) by omega]
          rfl
      rw [hparent]
      have htail :
          (fun j : Fin steps =>
            xmssNode hs skSeed pkSeed layer treeAddress
              (startHeight + j.succ.val) (siblingIndex (startIdx / 2 ^ j.succ.val)))
          =
          (fun j : Fin steps =>
            xmssNode hs skSeed pkSeed layer treeAddress
              ((startHeight + 1) + j.val) (siblingIndex ((startIdx / 2) / 2 ^ j.val))) := by
        funext j
        rw [show startHeight + j.succ.val = (startHeight + 1) + j.val by simp [Fin.val_succ]; omega,
            Fin.val_succ, Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [htail, xmssClimb_complete hs skSeed pkSeed layer treeAddress steps (startHeight + 1) (startIdx / 2),
          show startHeight + 1 + steps = startHeight + (steps + 1) by omega,
          Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- XMSS completeness: `xmssPubkeyFromSig` applied to `xmssSign` at `keypairIndex < 512`
    recovers `xmssRoot`. -/
theorem xmss_complete (hs : CoreHashSystem α δ) (message : Hash α)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) (hidx : keypairIndex < 2 ^ sphxXmssHeight) :
    xmssPubkeyFromSig hs keypairIndex
      (xmssSign hs message skSeed pkSeed layer treeAddress keypairIndex)
      message pkSeed layer treeAddress
    = xmssRoot hs skSeed pkSeed layer treeAddress := by
  unfold xmssPubkeyFromSig xmssSign xmssRoot
  dsimp only
  rw [wotsTw_complete]
  have hclimb := xmssClimb_complete hs skSeed pkSeed layer treeAddress sphxXmssHeight 0 keypairIndex
  simp only [Nat.zero_add] at hclimb
  rw [show wotsTwPubkeyGen hs skSeed pkSeed layer treeAddress keypairIndex =
        xmssNode hs skSeed pkSeed layer treeAddress 0 keypairIndex from rfl,
      hclimb, Nat.div_eq_of_lt hidx]

/-- XMSS leaf binding: any signature verifying to `xmssRoot` at `keypairIndex < 512`
    either yields an `H` collision or recovers the authentic WOTS-TW leaf public key. -/
theorem xmss_leaf_binding (hs : CoreHashSystem α δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) (hidx : keypairIndex < 2 ^ sphxXmssHeight)
    (sig : XmssSig α) (message : Hash α)
    (hver : xmssPubkeyFromSig hs keypairIndex sig message pkSeed layer treeAddress =
            xmssRoot hs skSeed pkSeed layer treeAddress) :
    hs.HCollision pkSeed ∨
    wotsTwPubkeyFromSig hs sig.wotsSig message pkSeed layer treeAddress keypairIndex =
      wotsTwPubkeyGen hs skSeed pkSeed layer treeAddress keypairIndex := by
  let recLeaf := wotsTwPubkeyFromSig hs sig.wotsSig message pkSeed layer treeAddress keypairIndex
  let trueLeaf := wotsTwPubkeyGen hs skSeed pkSeed layer treeAddress keypairIndex
  by_cases hleaf : recLeaf = trueLeaf
  · exact Or.inr hleaf
  · refine Or.inl ?_
    have hclimb_true := xmssClimb_complete hs skSeed pkSeed layer treeAddress sphxXmssHeight 0 keypairIndex
    simp only [Nat.zero_add] at hclimb_true
    rw [Nat.div_eq_of_lt hidx] at hclimb_true
    exact merkleClimb_collision hs pkSeed (fun h idx => .xmssTree ⟨layer, treeAddress, h, idx⟩)
      sphxXmssHeight 0 keypairIndex recLeaf trueLeaf sig.authPath _
      hleaf (hver.trans hclimb_true.symm)

/-- Axiom-free XMSS forgery extraction at a fixed leaf `keypairIndex < 512`. -/
theorem xmss_forgery_extraction (hs : CoreHashSystem α δ)
    (skSeed : SkSeed α) (pkSeed : PkSeed α)
    (layer treeAddress keypairIndex : Nat) (hidx : keypairIndex < 2 ^ sphxXmssHeight)
    (m₁ m₂ : Hash α) (sig₁ sig₂ : XmssSig α)
    (hne : hs.toNibbles m₁ ≠ hs.toNibbles m₂)
    (hver₁ : xmssPubkeyFromSig hs keypairIndex sig₁ m₁ pkSeed layer treeAddress =
             xmssRoot hs skSeed pkSeed layer treeAddress)
    (hver₂ : xmssPubkeyFromSig hs keypairIndex sig₂ m₂ pkSeed layer treeAddress =
             xmssRoot hs skSeed pkSeed layer treeAddress) :
    hs.HCollision pkSeed ∨
    hs.TslCollision pkSeed ∨
    hs.FCollision pkSeed ∨
    ∃ i : Fin 35,
      let idx₁ := wotsTwMessageToIndexes hs m₁
      let idx₂ := wotsTwMessageToIndexes hs m₂
      (idx₂ i).val < (idx₁ i).val ∧
      wotsTwChainIter hs pkSeed layer treeAddress keypairIndex i.val
        (sig₂.wotsSig.chains i) (idx₂ i).val (idx₁ i).val = sig₁.wotsSig.chains i := by
  rcases xmss_leaf_binding hs skSeed pkSeed layer treeAddress keypairIndex hidx sig₁ m₁ hver₁ with hH | hpk₁
  · exact Or.inl hH
  · rcases xmss_leaf_binding hs skSeed pkSeed layer treeAddress keypairIndex hidx sig₂ m₂ hver₂ with hH | hpk₂
    · exact Or.inl hH
    · exact Or.inr (wotsTw_forgery_extraction hs pkSeed layer treeAddress keypairIndex
        m₁ m₂ sig₁.wotsSig sig₂.wotsSig hne (hpk₁.trans hpk₂.symm))

end Xmss
end Shrincs
